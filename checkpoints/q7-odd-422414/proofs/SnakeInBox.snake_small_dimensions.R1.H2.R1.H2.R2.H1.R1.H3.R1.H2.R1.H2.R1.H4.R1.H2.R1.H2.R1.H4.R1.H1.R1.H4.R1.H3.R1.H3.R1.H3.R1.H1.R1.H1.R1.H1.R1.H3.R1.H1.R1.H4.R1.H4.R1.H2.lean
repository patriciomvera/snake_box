import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s2394477 : Store4 := (node (node (node (node (node (lf 548871) (lf 8120639543) (lf 57731273482279) (lf 3359083)) (node (lf 47832446984211) (lf 127007486189767) (lf 139104127639757) (lf 113259898847256)) (node (lf 127005875314855) (lf 1071971074416656582) (lf 16577650871) (lf 13825065027)) (node (lf 1071953480082833550) (lf 1108003719927611542) (lf 3326245) (lf 1071953480082833550))) (node (node (lf 13355901063) (lf 4094058539) (lf 1908841) (lf 3391859)) (node (lf 7969822190145161576584) (lf 7047028807) (lf 16040943791) (lf 827420)) (node (lf 89464347826477860678582280) (lf 16174948559) (lf 136904835801273) (lf 138552290541646)) (node (lf 132503030833297) (lf 16711885013) (lf 3522871) (lf 132503030833297))) (node (node (lf 43431850270727) (lf 16912982196) (lf 136905372803241) (lf 3391869)) (node (lf 352291) (lf 12175328511995280900106) (lf 1085498367919587536) (lf 1876003)) (node (lf 7181000715) (lf 14363033811) (lf 139104597409980) (lf 16912449637)) (node (lf 7852171315) (lf 1810645) (lf 3260741) (lf 7852171315))) (node (node (lf 82209907429036952849072136) (lf 1679561) (lf 1071986469458493610) (lf 100065222246416)) (node (lf 1876149) (lf 15906480331) (lf 8389566517) (lf 15369355310)) (node (lf 15906349229) (lf 48934106587159) (lf 3227907) (lf 15906349229)) (node (lf 1396146674501828646) (lf 14497218720) (lf 3473751) (lf 1396146674501828646)))) (node (node (node (lf 1105927) (lf 66524279119897) (lf 1612345848116068390) (lf 3539307)) (node (lf 14429659287) (lf 127008023109831) (lf 132507057627309) (lf 126454038577176)) (node (lf 127005875298439) (lf 1071970524325265550) (lf 66528306077785) (lf 15435874371)) (node (lf 3288719401) (lf 66526426882073) (lf 3359023) (lf 3288719401))) (node (node (lf 9740205152083657170950) (lf 21072592938) (lf 66527500755017) (lf 3277173)) (node (lf 10805764239) (lf 14564270279) (lf 8855513644349823500462) (lf 16107044892)) (node (lf 15637749927) (lf 14027432081) (lf 9187586568371679461560) (lf 128657222615126)) (node (lf 1080961228892078224) (lf 14564270233) (lf 3473723) (lf 1080961228892078224))) (node (node (lf 9731956871) (lf 4094042145) (lf 1925227) (lf 3539325)) (node (lf 1400995) (lf 15772278987) (lf 1085497268139327664) (lf 15704809578)) (node (lf 128654538793122) (lf 7852433491) (lf 1056863) (lf 136354877866086)) (node (lf 12416622771) (lf 16980353229) (lf 3342663) (lf 12416622771))) (node (node (lf 7674638256168252850316) (lf 1876173) (lf 68727060930667) (lf 15369109520)) (node (lf 56628003282983) (lf 14832738445) (lf 139104933028021) (lf 136351119769646)) (node (lf 26941189349415) (lf 47834326425623) (lf 3416479) (lf 26941189349415)) (node (lf 101717107859607) (lf 126459139874978) (lf 3514795) (lf 101717107859607)))) (node (node (node (lf 2617434119) (lf 101717107974297) (lf 128108608413863) (lf 3285391)) (node (lf 118209782145159) (lf 1035945575865450695) (lf 9298226494919463764140) (lf 138548666662936)) (node (lf 1384489) (lf 44535523123217) (lf 13872528070710125199448) (lf 16912449603)) (node (lf 3288702993) (lf 136903762043093) (lf 3522863) (lf 3288702993))) (node (node (lf 900812294652502150) (lf 499741) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 2214830105) (lf 14027399305) (lf 13577380161132188991536) (lf 11678277678)) (node (lf 15637881001) (lf 132505178546321) (lf 68726792364093) (lf 15435874405)) (node (lf 434227) (lf 14832787659) (lf 3408193) (lf 434227))) (node (node (lf 113811198713999) (lf 1441222253529727008) (lf 1630361895557480490) (lf 3441023)) (node (lf 1384611) (lf 6241755211) (lf 203417436569650) (lf 16644333688)) (node (lf 4094042157) (lf 14832836821) (lf 8658067577) (lf 138554169589866)) (node (lf 12685090997) (lf 14832836817) (lf 3440975) (lf 12685090997))) (node (node (lf 29139004497941) (lf 47834058006599) (lf 68727060930637) (lf 136349106503696)) (node (lf 56628003266567) (lf 12322785372643846045710) (lf 1135043461982748852) (lf 117659958689846)) (node (lf 1360113478899417102) (lf 12617996332616565440534) (lf 3383707) (lf 1360113478899417102)) (node (lf 1107986675685277846) (lf 860261) (lf 3359079) (lf 1107986675685277846)))) (node (node (node (lf 10134610055) (lf 136901614280857) (lf 8781695141208057757862) (lf 3457393)) (node (lf 101715631349897) (lf 1035945575865442438) (lf 16175194319) (lf 12214255644)) (node (lf 3825606697) (lf 14027448525) (lf 136905775554793) (lf 126457662455886)) (node (lf 7583703057) (lf 14564384921) (lf 3408183) (lf 7583703057))) (node (node (lf 5033517067) (lf 4094074909) (lf 132506789404841) (lf 3473785)) (node (lf 1319065) (lf 8560262142083443769480) (lf 132507192074449) (lf 13825064995)) (node (lf 7181017131) (lf 5839167571) (lf 14020102025498287898684) (lf 16107044965)) (node (lf 417811) (lf 14765670602) (lf 3547567) (lf 417811))) (node (node (lf 13892968591) (lf 614467) (lf 129207851638955) (lf 83572547584016)) (node (lf 1482921) (lf 7315628109) (lf 8389599349) (lf 11677491246)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 1056889) (lf 12684992683)) (node (lf 16443220149) (lf 14765719760) (lf 3162451) (lf 16443220149))) (node (node (lf 30238247673875) (lf 56630151012359) (lf 110016824881924623227781164) (lf 10939990040)) (node (lf 88859811120682653817520134) (lf 114912858300615) (lf 16712130775) (lf 128655075131446)) (node (lf 97318524477583) (lf 1108004270019068102) (lf 3195173) (lf 97318524477583)) (node (lf 1515577) (lf 1908965) (lf 3506535) (lf 1515577))))) (node (node (node (node (lf 9518817198302440800262) (lf 66524279136281) (lf 57731273252903) (lf 3391851)) (node (lf 47832446984199) (lf 113812943986823) (lf 139104127639725) (lf 117657945423896)) (node (lf 100617059360903) (lf 936862535504150670) (lf 1117028512710705334) (lf 14362001475)) (node (lf 1071952929991475342) (lf 1777753) (lf 3162407) (lf 1071952929991475342))) (node (node (lf 13356032135) (lf 172627352502314) (lf 66528037642343) (lf 3424627)) (node (lf 7969822190145161560200) (lf 5973352521) (lf 16040911055) (lf 1875996)) (node (lf 11879653543) (lf 14027448465) (lf 1121531563521933528) (lf 14362124374)) (node (lf 797232803100295312) (lf 14564368537) (lf 3359035) (lf 797232803100295312))) (node (node (lf 43433863553039) (lf 16912982188) (lf 8855486620552901755048) (lf 3416479)) (node (lf 417827) (lf 13893214411) (lf 1085498367919587504) (lf 1876131)) (node (lf 129204361732267) (lf 1744981) (lf 139104597278908) (lf 16913309820)) (node (lf 4094107701) (lf 1810637) (lf 3293509) (lf 4094107701))) (node (node (lf 88520417992841) (lf 1745097) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 1026919682631073954) (lf 14832771277) (lf 68727329169461) (lf 126455514972206)) (node (lf 15906218125) (lf 52232775721031) (lf 3293443) (lf 15906218125)) (node (lf 1396146674501828630) (lf 1859683) (lf 3490135) (lf 1396146674501828630)))) (node (node (node (lf 1543626759) (lf 8120639529) (lf 1612345298024710182) (lf 3178861)) (node (lf 12282159239) (lf 118211393151111) (lf 139104127393965) (lf 128653061865496)) (node (lf 6715398561535624495238) (lf 1712209) (lf 66528306077753) (lf 15704342595)) (node (lf 3288719377) (lf 66526426865689) (lf 3408175) (lf 3288719377))) (node (node (lf 110511187370119) (lf 1548349) (lf 66527500754985) (lf 3309941)) (node (lf 10738647182) (lf 15638012103) (lf 1974385) (lf 16643981340)) (node (lf 12416589993) (lf 132505178579089) (lf 1121531562716496056) (lf 131955757547606)) (node (lf 1466419) (lf 16711884953) (lf 3522875) (lf 1466419))) (node (node (lf 96216999387271) (lf 3825606689) (lf 1630362445917470794) (lf 3359103)) (node (lf 1466531) (lf 128656686547147) (lf 7852548147) (lf 16107044899)) (node (lf 1417261) (lf 7852499029) (lf 25636634718) (lf 138553901154406)) (node (lf 12685058227) (lf 16980353237) (lf 3162443) (lf 12685058227))) (node (node (lf 7674638256168252833928) (lf 1876181) (lf 62129722712141) (lf 126453501706256)) (node (lf 56628540153895) (lf 1695823) (lf 136905641074869) (lf 138550143057966)) (node (lf 26941189316623) (lf 12617996333166656897094) (lf 3449251) (lf 26941189316623)) (node (lf 135801968320663) (lf 128658163130530) (lf 3162467) (lf 135801968320663)))) (node (node (node (lf 4765048839) (lf 136901614297269) (lf 135805189808295) (lf 3375473)) (node (lf 1253401) (lf 963883583378350214) (lf 9298240007367613317292) (lf 286748)) (node (lf 3288670247) (lf 62127843434513) (lf 13872528070710125199416) (lf 117661569302606)) (node (lf 7583703085) (lf 119311441764505) (lf 3391797) (lf 7583703085))) (node (node (lf 900812294652559497) (lf 1024061) (lf 108807751488355205353373736) (lf 3408249)) (node (lf 2214830097) (lf 15638143177) (lf 13577380161132188794928) (lf 12214255651)) (node (lf 15637749897) (lf 16174948497) (lf 14020102025498824900700) (lf 15436914790)) (node (lf 3691405331) (lf 1810643) (lf 3440961) (lf 3691405331))) (node (node (lf 11745222791) (lf 1441222253529661472) (lf 131407546245323) (lf 3473791)) (node (lf 1417379) (lf 7315497035) (lf 203417436438578) (lf 16912449571)) (node (lf 7315267629) (lf 16443449557) (lf 8658067569) (lf 136355548954736)) (node (lf 12416622741) (lf 14832836769) (lf 3457359) (lf 12416622741))) (node (node (lf 46732801155093) (lf 56630151028807) (lf 68727060930605) (lf 138548129792016)) (node (lf 56628540137479) (lf 12322848423588720623630) (lf 1117027413064843444) (lf 12214640694)) (node (lf 1360113478899384334) (lf 119311441748167) (lf 3227913) (lf 1360113478899384334)) (node (lf 9076626847213796245654) (lf 893029) (lf 3408231) (lf 9076626847213796245654)))) (node (node (node (lf 11208351879) (lf 136901614182553) (lf 9076843046387410583718) (lf 3482023)) (node (lf 7969714099905612644488) (lf 1646665) (lf 16175194287) (lf 548892)) (node (lf 7046832169) (lf 132505178595533) (lf 136905775554777) (lf 128656685744206)) (node (lf 132503030849709) (lf 136903762043081) (lf 3424567) (lf 132503030849709))) (node (node (lf 13691388045) (lf 8389107765) (lf 136904835915977) (lf 3187075)) (node (lf 1319057) (lf 1663051) (lf 132507057856721) (lf 13825761358)) (node (lf 3154468875) (lf 5839151123) (lf 139104664527069) (lf 16108003440)) (node (lf 12081062050) (lf 1810525) (lf 3178821) (lf 12081062050))) (node (node (lf 927837190414786694) (lf 680003) (lf 1071986469458690250) (lf 9663905808)) (node (lf 1876137) (lf 7315496973) (lf 8121131093) (lf 113261375242286)) (node (lf 15906218155) (lf 1761367) (lf 1056881) (lf 15906218155)) (node (lf 1499191) (lf 120960776274080) (lf 3277139) (lf 1499191))) (node (node (lf 30238247673863) (lf 98530627489893313900199942) (lf 139104396091627) (lf 95667712540696)) (node (lf 100617059377319) (lf 131405666967755) (lf 16712130743) (lf 131953610063926)) (node (lf 792729753094504590) (lf 972895731106496662) (lf 3227941) (lf 792729753094504590)) (node (lf 3825655861) (lf 1941733) (lf 3211625) (lf 3825655861))))) (node (node (node (node (lf 1335431) (lf 3825639449) (lf 1612345848116297798) (lf 3441003)) (node (lf 10268893319) (lf 127008023060679) (lf 139104396091597) (lf 10201374744)) (node (lf 127005875364007) (lf 1071971074416656526) (lf 2039929) (lf 827459)) (node (lf 1450033) (lf 66526426882133) (lf 3211559) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 21072674866) (lf 62129454243913) (lf 3473779)) (node (lf 1319063) (lf 7047159881) (lf 16040911023) (lf 15435874332)) (node (lf 12416524455) (lf 132505178595473) (lf 1121531563521933496) (lf 15369683030)) (node (lf 1080961229026328720) (lf 136903762026649) (lf 3391803) (lf 1080961229026328720))) (node (node (lf 43433863536651) (lf 4094107697) (lf 9150634525732254580904) (lf 3441021)) (node (lf 811043) (lf 129206509478091) (lf 1085498367919390896) (lf 15435874339)) (node (lf 95669055742114) (lf 5973385299) (lf 139104060407996) (lf 128658296356966)) (node (lf 7852204085) (lf 2072797) (lf 3342661) (lf 7852204085))) (node (node (lf 114908697059465) (lf 1876169) (lf 1071985919098699946) (lf 117657408552976)) (node (lf 1368103) (lf 15906513101) (lf 112434676557187076642734132) (lf 128654538260526)) (node (lf 8707709976289488486540) (lf 52232775720983) (lf 3326211) (lf 8707709976289488486540)) (node (lf 1396146674501730326) (lf 7181492323) (lf 3539287) (lf 1396146674501730326)))) (node (node (node (lf 2617368583) (lf 8120639513) (lf 135805324288227) (lf 3244397)) (node (lf 14429642887) (lf 127007486173319) (lf 9298240007368016167116) (lf 131951596797976)) (node (lf 8486285992611741450374) (lf 62127843434573) (lf 70926621024345) (lf 16107044931)) (node (lf 7583703087) (lf 66526426767385) (lf 3440943) (lf 7583703087))) (node (node (lf 756688309946753158) (lf 499765) (lf 66528037642313) (lf 3342709)) (node (lf 1318945) (lf 14564335817) (lf 62129722695729) (lf 16912449564)) (node (lf 15637815465) (lf 16174948553) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 3691421747) (lf 136903761928345) (lf 3350935) (lf 3691421747))) (node (node (lf 11745239183) (lf 1441184869865881632) (lf 1630362445917470762) (lf 3383707)) (node (lf 1859747) (lf 1679437) (lf 7852417075) (lf 16107462768)) (node (lf 4094009387) (lf 14564368595) (lf 2023663) (lf 131957099724906)) (node (lf 12148170901) (lf 16980353229) (lf 3244363) (lf 12148170901))) (node (node (lf 3422740499) (lf 125358554317000) (lf 62129722712109) (lf 128652524994576)) (node (lf 30239724199943) (lf 52232104534087) (lf 139104664330421) (lf 12214362166)) (node (lf 25841409253391) (lf 12617996333166656897046) (lf 3482023) (lf 25841409253391)) (node (lf 828762948696850582) (lf 1876069) (lf 3309923) (lf 828762948696850582)))) (node (node (node (lf 9597689991) (lf 136901614297257) (lf 9076870068535266394310) (lf 3408241)) (node (lf 48932092846103) (lf 1035941177416278150) (lf 16175194347) (lf 1335324)) (node (lf 3825541159) (lf 62127843418129) (lf 13872528070710125068344) (lf 13825253454)) (node (lf 3288670225) (lf 14564384969) (lf 3424565) (lf 3288670225))) (node (node (lf 2885804043) (lf 8389107757) (lf 136905372803303) (lf 3424633)) (node (lf 2214797329) (lf 14564270217) (lf 13577380161131920359472) (lf 12215148598)) (node (lf 1400875) (lf 8855378520966094717072) (lf 14020102025498824900668) (lf 15704342629)) (node (lf 450611) (lf 1810635) (lf 3473729) (lf 450611))) (node (node (lf 13892706439) (lf 1441222253261226016) (lf 130307900334283) (lf 3506559)) (node (lf 1482915) (lf 6241787981) (lf 203416228479026) (lf 16912769148)) (node (lf 7315365933) (lf 16443482325) (lf 1056893) (lf 138554572243056)) (node (lf 16443187381) (lf 14832771233) (lf 3490127) (lf 16443187381))) (node (node (lf 14228553877) (lf 56630687948871) (lf 110016382146554406048989228) (lf 10200776728)) (node (lf 88858040197222780681601030) (lf 12322848423588720590862) (lf 1135041811574325428) (lf 15369420854)) (node (lf 1360112928808026126) (lf 135804250415315) (lf 3457297) (lf 1360112928808026126)) (node (lf 1107986675685179542) (lf 958565) (lf 3424615) (lf 1107986675685179542)))) (node (node (node (lf 13355835527) (lf 833265998702641304) (lf 9076870068535266164902) (lf 3539313)) (node (lf 7969822190145161576596) (lf 5436416071) (lf 16040943847) (lf 13825064988)) (node (lf 7046897705) (lf 14027448521) (lf 136905641238745) (lf 131955220676686)) (node (lf 132503030849705) (lf 119311441666201) (lf 3473719) (lf 132503030849705))) (node (node (lf 1171471) (lf 8389107741) (lf 136904835915945) (lf 3219847)) (node (lf 10805780625) (lf 58829174317131) (lf 132507057660081) (lf 14362001443)) (node (lf 7181033515) (lf 12470386349580669698066) (lf 139104664527037) (lf 16643981413)) (node (lf 3825639475) (lf 68725718556701) (lf 3195205) (lf 3825639475))) (node (node (lf 44533509398543) (lf 811075) (lf 1071986469458690218) (lf 10939924496)) (node (lf 1482925) (lf 14027432139) (lf 8121131061) (lf 117659421818926)) (node (lf 12685025453) (lf 52232775721043) (lf 3162371) (lf 12685025453)) (node (lf 31339772796967) (lf 14765719712) (lf 3408215) (lf 31339772796967))) (node (node (lf 47830433718279) (lf 98531217821732469624815622) (lf 132507057873101) (lf 100065759117336)) (node (lf 96218610196615) (lf 114912858300559) (lf 16577781975) (lf 136351656640566)) (node (lf 1071953480082866342) (lf 1108004270019068054) (lf 3260709) (lf 1071953480082866342)) (node (lf 3825655849) (lf 2007269) (lf 3309929) (lf 3825655849))))) (node (node (node (node (lf 1327238) (lf 8120639541) (lf 1612345848116297766) (lf 3457387)) (node (lf 12282175639) (lf 118210990497927) (lf 139104396091565) (lf 15369175064)) (node (lf 127005338427527) (lf 1071971074416623758) (lf 70926621122649) (lf 1876035)) (node (lf 3288719405) (lf 66526426882121) (lf 3424553) (lf 3288719405))) (node (node (lf 22541666230281) (lf 21072674858) (lf 62129454243881) (lf 3539315)) (node (lf 1319055) (lf 14027399367) (lf 16040714415) (lf 15704342556)) (node (lf 11342766217) (lf 16174948557) (lf 1121531563521802424) (lf 126458199326806)) (node (lf 1080961229026295952) (lf 16711885001) (lf 3440955) (lf 1080961229026295952))) (node (node (lf 43433863536647) (lf 4094107681) (lf 9150666052578913616040) (lf 3473789)) (node (lf 1368227) (lf 15772262603) (lf 1085498367650955440) (lf 15436374118)) (node (lf 128654404575394) (lf 6241820755) (lf 1139544861982818492) (lf 131956831289446)) (node (lf 93091568025198314593337364) (lf 16980353237) (lf 3211591) (lf 93091568025198314593337364))) (node (node (lf 97317584773263) (lf 1745101) (lf 1941613) (lf 9664503824)) (node (lf 30239724216359) (lf 15906611405) (lf 139104933028053) (lf 131953073193006)) (node (lf 1433647) (lf 52232641470487) (lf 3350935) (lf 1433647)) (node (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 3318163) (lf 1396146124410372118)))) (node (node (node (lf 4764852231) (lf 66524279021593) (lf 131407277777095) (lf 3342701)) (node (lf 14429905047) (lf 127008023044231) (lf 8855504637150434525356) (lf 136349643374616)) (node (lf 8486322021408760414342) (lf 62127843434569) (lf 66527500640313) (lf 16643981379)) (node (lf 62125695688721) (lf 14564384981) (lf 3457327) (lf 62125695688721))) (node (node (lf 900812294115631238) (lf 499757) (lf 66528037642281) (lf 3252619)) (node (lf 18143888220177) (lf 15638077641) (lf 13577380161132188991568) (lf 11677319203)) (node (lf 12416524425) (lf 14027399313) (lf 2072701) (lf 138552827412566)) (node (lf 3557187603) (lf 9150562459341049888920) (lf 3375425) (lf 3557187603))) (node (node (lf 13892722831) (lf 1441222253529727024) (lf 1630362445917274154) (lf 3408255)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 203417436569682) (lf 16643981347)) (node (lf 7315234859) (lf 16443416787) (lf 2015470) (lf 136355146301546)) (node (lf 16443154611) (lf 6376054863) (lf 3359055) (lf 16443154611))) (node (node (lf 5570453523) (lf 1630279) (lf 68726792478765) (lf 131951059927056)) (node (lf 56628540203047) (lf 12322848423588720623686) (lf 1135043461982748884) (lf 113261912113206)) (node (lf 1360113478899417126) (lf 12617996333166656798742) (lf 3547567) (lf 1360113478899417126)) (node (lf 1107986675685277862) (lf 827491) (lf 3342691) (lf 1107986675685277862)))) (node (node (node (lf 11208302727) (lf 136901614297241) (lf 9076870068535266394278) (lf 3441009)) (node (lf 101715631349911) (lf 1035945575462789254) (lf 16175194343) (lf 11677319196)) (node (lf 7046766631) (lf 62127843385361) (lf 13872528070709319761976) (lf 15369617486)) (node (lf 7583703081) (lf 16711885015) (lf 3359031) (lf 7583703081))) (node (node (lf 5033287691) (lf 8389107741) (lf 132506789404873) (lf 3449251)) (node (lf 10805780625) (lf 15638012041) (lf 132507192107217) (lf 548899)) (node (lf 3154485291) (lf 1728595) (lf 14020102025498824769596) (lf 15705350250)) (node (lf 3691405331) (lf 1728715) (lf 3522881) (lf 3691405331))) (node (node (lf 113811198697607) (lf 581699) (lf 130307900137643) (lf 3539327)) (node (lf 1417385) (lf 7315529805) (lf 2007157) (lf 100067235512366)) (node (lf 11879686315) (lf 14832803989) (lf 8658034801) (lf 138555109113976)) (node (lf 12685058197) (lf 14564335777) (lf 3539279) (lf 12685058197))) (node (node (lf 1237015) (lf 47834057990151) (lf 110016824868412175078228012) (lf 10200834072)) (node (lf 88859811084653856798556166) (lf 12322848423038629232654) (lf 16712130791) (lf 126456051843126)) (node (lf 97318524510351) (lf 118211661586583) (lf 3178789) (lf 97318524510351)) (node (lf 1107986125593821334) (lf 1876195) (lf 3457383) (lf 1107986125593821334)))) (node (node (node (lf 11208417415) (lf 1116994424494424216) (lf 9076870067985174806694) (lf 3359091)) (node (lf 7969822186296669536392) (lf 5973286983) (lf 16040943823) (lf 14362001436)) (node (lf 7046766601) (lf 132505178595529) (lf 136905641107641) (lf 136353267253326)) (node (lf 132503030849681) (lf 136903762043033) (lf 3506487) (lf 132503030849681))) (node (node (lf 43431850270731) (lf 12685050028) (lf 136905372803273) (lf 3375485)) (node (lf 319523) (lf 12175202411205714526218) (lf 132506789224625) (lf 14362632278)) (node (lf 58827026554891) (lf 14430150867) (lf 139104597410012) (lf 16644874360)) (node (lf 4094074931) (lf 68725718491165) (lf 3227973) (lf 4094074931))) (node (node (lf 82209907429036952849072140) (lf 11953940565911115726914) (lf 8781713157805590528170) (lf 95667175669776)) (node (lf 1876141) (lf 14832738507) (lf 8389566549) (lf 11677769774)) (node (lf 15906250925) (lf 48934106587207) (lf 3187075) (lf 15906250925)) (node (lf 31339772796951) (lf 14765654176) (lf 3424599) (lf 31339772796951))) (node (node (lf 47832447000599) (lf 118211393167559) (lf 132507057873069) (lf 10201096216)) (node (lf 100616656707719) (lf 113813078204559) (lf 16577781943) (lf 138550679928886)) (node (lf 1071953480082866318) (lf 1108004270018969750) (lf 3309861) (lf 1071953480082866318)) (node (lf 3825655833) (lf 1892455) (lf 3342697) (lf 3825655833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d660cc818d0cbd 0x1d6e12b825d0809 0x12d23aec2ad04d9 0x19342f8475f8eb2) (w 0x1d8e32685ae8ec3 0x18d22dbc56f0b6d 0x1d9e2d987658c6e 0x185e31a86370c2d)) (q (w 0x9b231ac19904a9 0x19342c4439d873a 0x1dae21185108ed3 0x1db62b8864b0a95) (w 0x192a3b7c64d0c61 0x19342d147718c9a 0x17de2b685f68ee7 0x1dc431847758816))) (q (q (w 0x16223bbc54b0ee3 0x1dbc2cb45898ec6 0x1de616483b88edf 0xc1a3bdc129088d) (w 0xb743ae477d8032 0x184a3bfc3070ebb 0x1e0e32587818c9a 0x18323c2c54b096a)) (q (w 0x11de23b857b0c5e 0x184a3c3c0ef02dd 0x63412a47898ed2 0x195632a854a8f17) (w 0x7da3c6c2310d51 0x214055478f81ca 0x1dfe3bf83088f23 0x5c23afc4230ebd)))) (q (q (q (w 0x143c25a4793827a 0x1e5e19183068f2b 0x7823ccc0bb0155 0x8cc127479b8402) (w 0x6340b785890f3b 0xa9c156837e8f3f 0x17c63c085f08f43 0x13023c0c7730b5d)) (q (w 0x41420b47a388f6 0x1e9e280854e8f4b 0xf823d4c3a907c1 0x13f42a747ab8642) (w 0x1ebe04480aa8f5b 0x26a3d8c6bf000d 0x1a3d9c3990112 0x15c431f46b58d6a))) (q (q (w 0x174e30d85d28f6b 0x17523dbc32d07c1 0x15ac2cd45d58bd2 0x190432185b08b37) (w 0x16923ddc2530f73 0x1b5400347bd8c86 0x97c2b385c48f7f 0xc7413647c18b02)) (q (w 0xf841e683cb0f87 0xa2418047c587ba 0x1f0e1e187c28f8f 0xf7a328c6510a95) (w 0xe8c13683cd0632 0x9b23e4c7c50752 0xe723e5c3cd0796 0x1f2438943938726))))) (q (q (q (q (w 0x1f362b6858e873b 0x1eca3e7c5b502e6 0xc6413647b38172 0x1b0e36180068fa3) (w 0xf3c3d847d384da 0x1f5e32685968fab 0x16ba3ecc7670a29 0x1f760f287db8fae)) (q (w 0x14fa3efc50103e1 0x1d743f0c3fb07fa 0x1f8e1e283df0772 0x194a2efc6370bbd) (w 0x5cc2a5858f0c36 0x16462b785908b1f 0x1f9637882010e59 0x79a3f3c10503ed))) (q (q (w 0x190c32047e9836a 0x1fb61e0826c8fd7 0x1afe39286bf01c5 0x15023f7c5bb04bd) (w 0x38a3f8c3fb07fa 0x160236ac7430daa 0x134a2b3c0cf0ace 0x7da2c0c5690c42)) (q (w 0x153a3f9c0c70196 0x11dc06747f5894e 0x1fde3de859888ef 0x6d411247f9844a) (w 0x1ff63e782528ff7 0xf622e7c64d0b9d 0x10fc3e5826d064e 0x1ffe293852b09ce)))) (q (q (q (w 0x1d52400c5590e59 0x1782401c7210642 0x10dc3e548058bee 0x174631b85d0900f) (w 0x202611982310d59 0x152c12987630c95 0x1a92405c23d0c97 0x8f4375480d8462)) (q (w 0x108c204480f8d2e 0x17c62f884b49023 0x1a358c6b1000d 0x1d23f9c5010fe6) (w 0x1aec003435786ae 0x436063810c8d77 0x131426182af0889 0x20560e781ba9027))) (q (q (w 0x205e1fc83fd0a49 0x206615682b3098d 0x118240dc56d0c31 0x180240ec15902c2) (w 0x2086318881f8c9a 0x208e25786170a2d 0x952412c28d060d 0x1f3c12a48278316)) (q (w 0x188a3e7c5490316 0x20ae2d388298c6e 0x16bc326c64d0c3d 0x9443b18600905b) (w 0x1d8e26c85368c03 0x942417c12b0345 0x20ce29b88318f72 0x18fa41ac0ef0f9d)))))) (q (q (q (q (q (w 0x187a41bc44b103e 0xa2c18447b58f6a 0x20ee31885169073 0x208a41ec3fb0921) (w 0x208e2a484690846 0x78a41fc7eb0c65 0x16bc1284841836a 0x21163c082249087)) (q (w 0x21260da884784a2 0x16bc2b885971081 0x212e11982510b2f 0x15dc426c63b0ab9) (w 0x1452427c0cf0006 0x190c310485189b6 0x16402a86b090a7 0x215e326863090ab))) (q (q (w 0x166428a836503c5 0x18842b885690c62 0x145230fc5490c3e 0xd9c1ae81e30ede) (w 0x6d42a4861f09a6 0x209a30fc4d906cf 0x190c2f9476f8b5e 0x13f439646218c42)) (q (w 0x13e439348278e92 0x94a413c82709ee 0x8cc42cc1710b12 0x7b242dc5490316) (w 0x4f442d485d8356 0x157c2ae800290b7 0x157e15382968abb 0x134a30ac7eb0c29)))) (q (q (q (w 0x6d4111485f89b2 0x162c2b485a510c3 0xc242af830490c7 0x21960ab81468abf) (w 0x16bc2b885a30ff5 0x1694321858a90cf 0x60c432818090d3 0x7fc2a4884a90d7)) (q (w 0x31c06481829097 0x1534435486d8a9a 0x804347486b90da 0x1e04113486f83fe) (w 0x152411982510f03 0x21ce09e86e890e3 0x134243ac2010dad 0xc7c1364877836a))) (q (q (w 0x21ee0da822890f3 0x1c7a2b7c56f0b55 0x1a0a2d5c71309f2 0x80438f487d83fe) (w 0x20e602c883890ff 0x220606683f707d1 0x952441c0550155 0x108c28b48858402)) (q (w 0x222623d845c910f 0x602445c56d0b69 0x8c4423488d8046 0x222c30c488f8a92) (w 0x150a445c2550c33 0x223a448c4d70456 0x225634e8893836a 0x14fa44bc7f703c1))))) (q (q (q (q (w 0x13dc1f4489988f6 0x227627f83e89137 0xee244fc5af04a9 0xd4c27948a18f96) (w 0x9443ed81e29147 0x229e3fb8222914b 0x16a4454c61b0c0d 0x15140ec853e9157)) (q (w 0x56c0af817e915b 0x5740bf48af8a9a 0x1534457854502b2 0x22c6091817e915f) (w 0x60c091801f021d 0x13ca459c54d02fe 0x22d62a2853f03b2 0x22ae22788ab044d))) (q (q (w 0x180a45bc4670a7d 0x22ee2cc88b98c86 0xd02455c13d1155 0xc7c18348bd869e) (w 0x8ac2338544917f 0x188c31b86049183 0x88a311c4cf0896 0x1e240b848c38ade)) (q (w 0x231607284188f13 0x522463c3550a89 0x18ec2ec41498192 0xcf4464c5bb0bb3) (w 0x108420248cb84be 0x16ec31d85ca919b 0x1c8215fc25f057e 0xf043e145cb89b2)))) (q (q (q (w 0x233e1ee83e10f87 0xf14468c32107b1 0x1e4602a879091a7 0x19ba31ac5490c69) (w 0x63446ac6e70316 0x1d6446a48d782ce 0x221e2a4888691ab 0x9b246cc4690a71)) (q (w 0x236e1c783950586 0xe041be82a90529 0xe5413f837e91bb 0x1144176840a91bf) (w 0x15a42b586030bea 0x4f40ba858b0b1a 0x11a425942ed87ca 0x163631b85f48ad7))) (q (q (w 0x9b2301c4a30f8d 0xf0c1dc47c78786 0x7c011838091c3 0x23961a8826c91c7) (w 0x239e02c84a70609 0x23a600d80230605 0x1112475c0dd0351 0x23b626084c5025a)) (q (w 0x23be1c7839504d9 0x153a478c15d047d 0xa2c1c048f38932 0xb74153826c8703) (w 0x131247ac3d906fe 0xe9c13648f78642 0x23ee477837a91f3 0x23f629c86150961))))))) (q (q (q (q (q (q (w 0x23fe16f83b111f5 0x136428a885709a5 0x118c24e888090af 0x240e1e188ee9203) (w 0x148c29581d509e9 0x5bc200844c920b 0x184c2c586070962 0x16a42b885690ada)) (q (w 0x11a411385a30b4a 0x15a609e8549046e 0x14522b6c3c10f8d 0x35c0d245718712) (w 0x1fdc0f141a5834e 0x108426b8522834f 0x7e4210852a8b47 0x149c09884428b4b))) (q (q (w 0xb2418045a98a46 0x152441b85388c0f 0x1f4618e87d08fef 0x20de25380590611) (w 0x241e24c83210601 0x69a33cc679000d 0x16ea0d3c87b036a 0x16ee12f8003109a)) (q (w 0x108c07785f1080d 0x34400345f18a92 0x2136196826c81a3 0x153429183fd1209) (w 0xf8417183dc9213 0x1c941e787169217 0x243e3ea86ba921b 0x13223e0c7c1019d)))) (q (q (q (w 0xab41ee4911830a 0x24561e2891387be 0xee248bc3530a7d 0xf3c3944919869a) (w 0xf3c331491b8e36 0xf3c36e491d8cca 0xf3c38e491f8db6 0x165c12a49218e56)) (q (w 0x62c48f45978a92 0x248e46a8499123a 0x1264331818b0db5 0x7fc33d492591aa) (w 0x211412949278dae 0x24ae24f86069253 0x149a496c3c50a85 0x952497c5230262))) (q (q (w 0x14523edc1e30fb6 0x13643b8c54b0ee2 0xfa627e83e89263 0x14fa499c39706f9) (w 0xb2c1dc493582c2 0x155411e82508597 0x15643ec8250926f 0x124617384909273)) (q (w 0x131a49dc4690895 0xe8c136493d886a 0x1084263493f8752 0x83412a8517030a) (w 0x23e61d088f89283 0x1242426c3271099 0x250e26384c102be 0x1ac03480150061))))) (q (q (q (q (w 0x129c45881828063 0x22c6240845a80d3 0x2dc0554945858a 0x2526327854a928f) (w 0x190632086430c9d 0x252e299864f8a96 0x14d22e2c5c504bd 0x1ee429c494d8c7e)) (q (w 0x253e25d85228f73 0x14e22f1c5e90bc5 0xcd22f4c54b0c82 0x19061ee83d90176) (w 0x2e41ee4951892a 0x25562b7865692a7 0x12ba4abc54b0452 0x168230bc76b0c2e))) (q (q (w 0x78c32b85a18b72 0x8dc34b45b98a96 0x256e18584ae92b3 0x861bc802106f9) (w 0x2576182801d0601 0xa541bc495f8642 0x257414b49618042 0xe5c1ec49638602)) (q (w 0x1dde3bb876a92cb 0x7bc0f8801f0219 0xb9c17283d892cf 0x23e41a785a892d3) (w 0x1e0c2a5496b84da 0x25b605e867a8f07 0x12c428b8759041a 0x10124b7c6130c62)))) (q (q (q (w 0x2f432f49718846 0x105c092852a92e7 0x40420b4975887a 0x16fe2df825e92ef) (w 0x105420b80230525 0x10543bd841e8527 0x25e621a85228ef7 0x23824bdc34f0a45)) (q (w 0x170c12f48e1858e 0x83405882508b87 0x102c08b843292fb 0xe5c4b0497f880a) (w 0x2326464825e9303 0x1b9a4aac9550a95 0x23b24c1c6e30eee 0x2c44474985892a))) (q (q (w 0x25564aa8224930f 0xc2c189897307b5 0x17462e885f487b7 0x1baa2fac3c10ef1) (w 0xd441f049738a7e 0x1084288498987be 0x263614483789317 0x24e24c7c4350981)) (q (w 0x8c0fb4991841a 0x26560ff82549327 0x265e18583230ebd 0x42a0ddc0cb0375) (w 0xff4277410b818e 0x13ce1fe84f289df 0xfaa27ac3fd09e9 0x3240a243eb819a)))))) (q (q (q (q (q (w 0x51e0648146828b 0x13c2087c0c7021d 0xfec24744f187fa 0x110e1fc8442891f) (w 0x124a223c3f9088d 0xfec246449387f6 0x11161fc8444891b 0x228a40ac0cb1029)) (q (w 0x33444d48a387fa 0x219606488649137 0xfa244ec0cd1139 0x13dc4bc43e9819a) (w 0x1dae2ab876a92f3 0x9f2218c3f10861 0x964160427d84ae 0x10ce1f884328583))) (q (q (w 0x3d2272c3f509c9 0xfcc23c40f5817e 0x11d61f9847488f3 0x3e219ec25b0679) (w 0x2fc07b40f9817e 0x9ee12b827a81ef 0x22ca1f3c0c507cd 0x1b44003486d90da)) (q (w 0x22ce27b89748da3 0x1ffa3cfc55b0f3d 0x155440547ff902e 0x158e2b180029017) (w 0xa2b2c5650005 0x15dc06740038ac2 0x15de2bc80ce8ac3 0x33a2bcc57b019d)))) (q (q (q (w 0x15fc067457b8afa 0x4862c38120819f 0x71a2bec593038d 0x16f412f41c78b2a) (w 0x97e2e0825e8aff 0x152a2c3c6570a95 0x190c2be454b8ca6 0x48631b81208afb)) (q (w 0x15d20e3c637038d 0x18ec2f545758c36 0x160e31d85828b27 0x15fa2bbc63d0aed) (w 0x18bc2b9457f8c7a 0xe31780028ae7 0x16fa2bcc62f0af1 0x18442bd45958c5e))) (q (q (w 0x97e308825e8af7 0x170a2b1c5e70ac5 0x16b42b245bd8bce 0x31e06380068acb) (w 0x1a06ac0d5000d 0x32400340cd819a 0x32e06580068193 0x1a069c0d3000d)) (q (w 0x1b3400345ad8d8e 0x170634a80068b7f 0x1a2e1c6c9000d 0x1407140078cba) (w 0xfbc12e83e6800b 0xf9e1fb83ea81c7 0x1e721f5c49912bd 0x155c3af45e78aaa))))) (q (q (q (q (w 0x184640284048bd7 0x186e1c383850b79 0x19ea317c26f0601 0x111426346378172) (w 0x18ee41e815f01ae 0x914289463d91da 0x1fac31884b10a6a 0x152c4a4876d1036)) (q (w 0x194e00d81f68c87 0x131232bc23104a1 0xa8c3e0465d85ce 0x1b1e41f876a8d2b) (w 0x10a6214842b0f81 0x16ba364c9590a6d 0x186425946cd8eda 0xf6405c83ae8ebf))) (q (q (w 0xb0c4b1479d87be 0x20fe2d081e2900b 0x153a4acc48511d9 0x125c2a7495f8946) (w 0x131c0af883c92eb 0x22a42a549998982 0x266e37286e71276 0x150c4cec161091d)) (q (w 0x26863ac84b2933f 0x94a4d1c30b0646 0x94a4d2c759101e 0x9424d3c2330c32) (w 0xe244a049a9841a 0x206c25949ab8cf6 0x26be3668254935b 0x94a3dcc7b904a5)))) (q (q (q (w 0x1d6411e83130ebe 0x1d7e05680bb0cbe 0x94a493c927135d 0x1d9c28b49b18b5e) (w 0x61421089b384aa 0x1ac24dac4c50982 0x11a42f449b7800a 0x192a2f4c6e50dce)) (q (w 0x24dc34b49b991aa 0x26f605886969377 0x26e24ddc20d1376 0x26fe05680bb101e) (w 0xbd24e0c2dd0771 0x153a020c04104f2 0x193c29b49c3893a 0x271e3668250938b))) (q (q (w 0x1fb24e4c2371389 0x127c2a747ed8dc2 0x27360ad84929397 0x268a4e7c45b08ca) (w 0x16bc30982531182 0x230619187590eda 0x24c24e8c01b018d 0x8ac4e349d3841a)) (q (w 0x135c26749d58a86 0x27662de85fc93af 0x1baa4edc853099d 0x13fc2a749d593aa) (w 0x27524efc49713bb 0x27724eac20d13a6 0x12405549e1893a 0x1dac410893a93c7)))))))) (q (q (q (q (q (q (q (w 0x26ea410c4d907ca 0x84358493b8d9a 0x19063f6864093cb 0x2b437388c1137d) (w 0xb2424f83089183 0xf64460864093cf 0x2792320c7ed07ba 0x257435848c1867e)) (q (w 0xe244c849e5876e 0x2e440789e98cf6 0x27ae056852f09b2 0x8ac26b80b913d1) (w 0x1bac23d85450a7e 0x2b446882cb13d6 0x27524f4c7ed07ba 0xd3c05c867b0712))) (q (q (w 0x2b4370826d13d2 0x271a4eac7ed07ba 0x140443a86970462 0x2b44ea86dd1182) (w 0x1b84136864107ba 0x271a320c6e90fda 0x1bac496822b137a 0xf7a43ac20d1276)) (q (w 0x1f644dd493b8616 0x226437584d9041a 0x21d433d47d98596 0x19041d183531377) (w 0x190637486e104da 0x1b5a3d7c0b90f5d 0x19ec280820d1126 0x247c05c88c10d2e)))) (q (q (q (w 0x6b40f049bd815a 0x13fc2b380e50dae 0x10bc4af85c50832 0x11b42358421085a) (w 0x265c4d184b50dc6 0x16bc2da87d71036 0x2e433d820d0c6a 0x197c37283e70eb2)) (q (w 0x1de417d82f90dce 0xee44de88d10646 0xd0c35786d90dbe 0xf6418583dd015a) (w 0x25ce2338972932f 0x206c28a89a309b2 0x18d42d985b50eca 0x197c373820d0712))) (q (q (w 0x2e405d88d10cf6 0xd3c19f86dd123e 0xf741ec80ad132e 0x26f604580aa932f) (w 0x2bc10688930dae 0x1ba41ef83230cbe 0x22dc22540af923e 0x16bc26c881f0dd6)) (q (w 0x223c12889390996 0x2bc056820d0462 0x215434b82bb0dd2 0x17d433d86e50d62) (w 0xe8c1a9891f0772 0x265c1c1838f069a 0x1fb4370826d0c82 0x83431b40af8dd2))))) (q (q (q (q (w 0x1db42d7823304a2 0x11c43e044cb815a 0x1fac29a45f588e6 0x83411989388c6f) (w 0x22de11e89908c83 0xf724c8c783095d 0x9b405783a10fda 0x12e44bd49978dc2)) (q (w 0xee24e3c2cb12f7 0x25ae25182fb12d6 0x139c4cfc99f0a7d 0x2bc1d0895093ab) (w 0x153c370826d0fda 0x12bc49b897292a3 0x153c25c86e70d2e 0x1fb41ec830b015a))) (q (q (w 0x148c210852703f2 0x1b8413680af0742 0xd3c3b685af0c26 0x1fb44cb89510596) (w 0xf624a8c6e104da 0x9b41d088d112d6 0x25ce273853e92d7 0x25444b5c96b0a9d)) (q (w 0x254605786e10fda 0x265e19b82bb0771 0x177c2ea837105de 0x19ec03f86510caa) (w 0xc2c36d827512a6 0x13dc37183a107b2 0x13e436e84fb0dae 0x273e16489ce93d3)))) (q (q (q (w 0x273c37284691345 0x1b9c297876d0c26 0xb240a284649347 0x150c29f8161091e) (w 0x23444d186eb09ce 0x25442a6889b13d2 0x2bc1d087ed07b2 0x149a4a8c6e104da)) (q (w 0x268e29b81f909ae 0x12d24f4c2330c95 0x27b612a89eb8c32 0x247c460c4f91181) (w 0x27be370826d0742 0x27ba4f5c9eb04a5 0x2bc4a886e112d6 0x1fc2cb496b8fda))) (q (q (w 0x2e433d875903fe 0x13ec27c86d70dba 0x234419186e712d6 0xf741ec80ad13de) (w 0x1fb405783a112a2 0x15122cbc6e104da 0x76427947ed83b2 0x26da4a8c53f0a8a)) (q (w 0x3c13e496b8dc2 0x10840728416801f 0x26de2db85d684fb 0x245a4f7c5670c1d) (w 0x27c64a8891786a2 0x144a300c6010895 0x27ce21784b50232 0x11d24fac4690a65)))))) (q (q (q (q (q (w 0x13f447644758c1a 0xa9c260460d8a9a 0xabc26149f78556 0x2241bf49f9898a) (w 0xbcc00782ee93f7 0xdbc00582f6801f 0x1214165400b84ee 0x54429a42f388f6)) (q (w 0x6f406784730966 0x16f42f680e309a2 0x24c44f98511085a 0x19443b2882909b2) (w 0x152c40d89490fd6 0x1abc36c86df0892 0x1b5c27f81f0837b 0x1dc26981ab03be))) (q (q (w 0x1bc19e41df83f2 0x116a19ec4d1099e 0x1e8a4fec47d058e 0xb4422547a3892a) (w 0x77c1b649ff85b2 0x159601f856483bf 0xcf2500c28506f1 0x13644fa48c99192)) (q (w 0x107c155841693eb 0x281627e89c29407 0x281e27e828f06fd 0x1e8a504c28704d9) (w 0x2382505c2ad0566 0x19ea506c2670682 0xf641c183a90fb2 0x1f6613186e1109a)))) (q (q (q (w 0x6f419784711341 0x19ec49f83db07b2 0x152c40d86e110ea 0x19443b284d90ed6) (w 0x1ba405787d90dce 0x1dc40ef833905d6 0x20a42ef84d91306 0x1b7405787d90ca2)) (q (w 0x14d20dec2eb0dd2 0x186c2b38471046a 0x38c0d885ed0bde 0x9d41af84cf09a6) (w 0x19ec1ed82ef13e6 0x1b6436f83830712 0x206c0de84d90d5e 0x20a43b287eb0baa))) (q (q (w 0x19444a486550a96 0xee415d87d90dce 0x112437486dd05d6 0x272434b41bd815e) (w 0x77e37484d90776 0xea411ac9d30cf5 0x1b8442683d90706 0x6f21edc2630dd2)) (q (w 0x98c27781df0682 0x6f63758a0d015e 0x132c0efc84d07bd 0x132e37486e104ce) (w 0x2be26583db015d 0x11a41edc2330a69 0x1ba426c80af0dce 0x2be37289490fd6))))) (q (q (q (q (w 0x136405783bb0d91 0x6f44a487eb0dd2 0x82c2f340af8dd6 0x203c29b41bd832e) (w 0xea44dd44cb8776 0x25243f584cb07b2 0x202a265c6eb09b2 0x25f230dc6970eb2)) (q (w 0x2692364c697101e 0x1f6632f86970166 0x1b263ec86c912d9 0xf723ecc193019d) (w 0x8d243ac1df071e 0x165a11ac3830732 0x25b61ec832d064e 0x25b437386c907b9))) (q (q (w 0x2bc2c385b7046a 0x2712057c6e90dd6 0x136405783bb101e 0x2662057c6e90dd6) (w 0x8d61308497086e 0x254221bc33709a5 0xf7c2cb82e504ce 0x1b2605783c51226)) (q (w 0x9542de84dd0fb1 0x10bc21688510ee2 0x1b6436f896f041a 0x1d943b680ad0d5e) (w 0x19ec2c385b70ca2 0xf641c183410732 0x121417283b90dce 0x2bc4a8846705c2)))) (q (q (q (w 0xb3413386c90dd2 0x206c4d047d98b2e 0x1b9c185832f0a96 0x2544233896d07b2) (w 0x25be3ec8263015e 0x24b24bec3410595 0x9444d0c4d70456 0x161c2db820d0ee2)) (q (w 0x2b405786e9134b 0x25bc1c183a90cf6 0x2bc1e287d90d92 0x1d603a80a2815f) (w 0x28e3b8889104a1 0x270a364c4f70a9d 0xb9c4e647d989ee 0x153a448c45b08ca))) (q (q (w 0x234503496f892a 0x271615589049377 0x42a4e4c4f712e9 0x121429f49cd8046) (w 0x105c4e6841493a7 0x7d40e481ba939b 0x28460848a0f83ee 0x10fc1364a138116)) (q (w 0xe6c1c8826c942b 0x285e21d84148737 0x9b250cc091140d 0x24121d2c3ad074a) (w 0x13dc4bc83ad86aa 0x10fc4824a1b886a 0x11f42604a1d84c6 0x288621d8904943f))))))) (q (q (q (q (q (q (w 0x15121a0c3410771 0x94240ec483103a 0x8cc1294a238466 0x4940f4810a944b) (w 0x42e1bf841b003e 0x289e27482130a49 0x1b9a458c2c71161 0x28a6210843f095e)) (q (w 0x186a515c7d90dc5 0x241230dc0ad0176 0xd02516c263055e 0x165c17782630576) (w 0x28be36e8a0d04ea 0x1b9c1ee861b0dd5 0x13dc5104a3192da 0xf8430d86e69443))) (q (q (w 0x1bac3708a2d143a 0x2e40c289268c37 0x21343db84c7015a 0x2242493c6e1087e) (w 0xf040578927076a 0x153427d83c30b2e 0x165c51088810c36 0x2bc51883c10786)) (q (w 0x8dc2f4461b8dc2 0x241427d89270bd3 0x9d420284211212 0x163434b83bb0dd6) (w 0x1b8c37283e50ca2 0xf041e185971442 0x249e37080af1462 0xf8437384690ebd)))) (q (q (q (w 0x1b7427c8a2d143a 0x165c34b86eb124e 0x1b840578a310786 0x118a30dc61b0dca) (w 0x8fc50381591102 0xb1c50686b1014a 0x120429f854509d2 0x186c1e280af07ba)) (q (w 0x17545178a2a8ebf 0xf141ec830b0caa 0x1e82493c0af0c36 0x165c49384f9014a) (w 0x2bc1ec83dd0ebe 0x12a23afc61b078a 0x294358854f140e 0x99c16e834109f2))) (q (q (w 0x2bc1ec83dd05d6 0x1d7c30d83c512da 0x194441484ce924f 0x42c37183e512db) (w 0x13e4291852b09ae 0xabc153833712fa 0x249c2cb82cb04c6 0xf643af86e507ce)) (q (w 0x2bc175861b078a 0x9d41f288cc8217 0x27240c286e30992 0x163434b89bf1016) (w 0x2b437586e50ca2 0x1d7417080af07be 0x28341e183a10682 0xe5c36e86e111f2))))) (q (q (q (q (w 0x94a30dc0af0216 0x2b405d89b91222 0x14fc2a2851d0456 0xd043ae82e107be) (w 0xf0c3b685af0c36 0x42c47c83a1072e 0x14aa057c0af0dc2 0x125422084c30256)) (q (w 0x55c0d1410b88f6 0x98c13385968c37 0x23364d384b48ebf 0x244622180d909e9) (w 0x86c33d807f0dad 0x21343d14927842a 0x26e64268a1e934f 0x8d24e4c8b31399))) (q (q (w 0xb841dc4a07855a 0x121c2a04a1f85ce 0x18be15d862e9457 0x273c44882670681) (w 0x28be1a683409123 0x11f41364a318ef2 0x128c14484149467 0x137c01c82be946b)) (q (w 0x258a01cc533089a 0x1de215fc3010552 0xb0c1a04a37869a 0x28ee0ad81449473) (w 0x1df6145877d06fd 0x28f613184e70b51 0x133c26a81c109c9 0x29060ca8566947f)))) (q (q (q (w 0x290e1aa834f0ef1 0x28e24eac9d504d9 0x11a401c4a4584ce 0x2bc36c86df1336) (w 0x252445c876d0c7e 0x9b201cc6e70dca 0x28a236fc7cb12e6 0xb2444842cf859e)) (q (w 0x25ce40787b89123 0x28a6136848112a1 0x119251bc351146d 0xb2451dc45b1476) (w 0x27943bc4a47893e 0x15fc2e34779893e 0x64c0cb85668b8f 0x239616f88e49493))) (q (q (w 0x21e2525c2e10981 0x10fc4cc48798636 0x293624c826d063e 0x11ec505891704d9) (w 0x18ee170863a949f 0x23b2525ca4b1331 0xacc3bd463b8c76 0x12144a8477b882a)) (q (w 0x86c2954a5184ce 0x285a21ec4f7087a 0x257a50bc4a30502 0xb944ce4a5389ee) (w 0xee24cec5430a7e 0x27ea4f2c2c313ca 0x13644c149fb8726 0x295626c89389307)))))) (q (q (q (q (q (w 0x23bc16188550609 0x2bc36d875f0fa2 0x13bc2654a578dc2 0x165c47c84cb8dd2) (w 0x1b6c3af87d10786 0xf7a277c6e1015e 0x1d7c3e884ef137e 0x13be37080af0db6)) (q (w 0xacc15486071331 0x1b843af87d10b2e 0x26fe1e18a388c0f 0x1d7c52b84ef0c0e) (w 0x23fa277c0af0db6 0x9fc18383010152 0x2bc36d875f0fa2 0x181e1e185970dc2))) (q (q (w 0x1a5c44088910bd1 0xf841ec86070776 0x1b6c370875f0fa2 0x17a637584ef015e) (w 0x165c2f48a210995 0x1f4427783d90786 0x2bc36d86e10ebe 0x119c0c289728997)) (q (w 0x1bac21f84c1098e 0x16dc3b289aa8bd3 0x14cc32486450172 0xb2418089f708ce) (w 0x2b4370875f0fa2 0xd7c28848ff89b2 0x20a43b28405099e 0x10841f286510b1a)))) (q (q (q (w 0x1b9411a89430dc6 0x17a437484d911fe 0x165c26586070dba 0xf6405683bb0786) (w 0x1d7c3e884ef07c2 0x1bac37080af0db6 0xe5c1e1834086bf 0x260c37444cb91f2)) (q (w 0x1d7c37083830996 0x1b8c1f2899b0576 0x1bac24f86e50946 0x2bc36d835f0932) (w 0x2424167803889df 0x27d42cb86e90536 0x13bc1ec83bb0786 0x152c4cd87eb1036))) (q (q (w 0x1d7c3e883e51292 0x11a425186e30dc2 0x1264373849f0dca 0x1bac05786db06be) (w 0xb3e3e58a288073 0x192a1afc1ab03dd 0x61428e85470456 0xf7c26284c1015a)) (q (w 0xe9c47c87cb090a 0xe4370875f0fa2 0x13be05786db0932 0x3740b084f31259) (w 0xf1447c8951091e 0xdcc42a83028b2f 0x165c16183410772 0xe41e2877907b2))))) (q (q (q (q (w 0x1b6c370875f0fa2 0x269433d4597815e 0x13bc4f286e9127e 0xf641c185970932) (w 0xe41e283df015a 0x1b6c370875f0fa2 0x13a42934039815e 0x13be1aa826c815f)) (q (w 0xf841ef83a70f95 0x17a64ed85dc8b2f 0xb2a303c56f044d 0x11ec1368779869a) (w 0x23c426448ff890a 0x13a428e855b0dce 0xd0417085450a7e 0x1b8447c83970742))) (q (q (w 0xe42aa86eb078a 0x1b8447f89f09213 0x156437448ff878a 0x260e01c890912e7) (w 0xe5c1d082dd0681 0x155c373499b91f2 0xab44cd86e911fe 0x155437583c51306)) (q (w 0x23e247fc0390dc2 0x1b8448489838632 0x23fe01c897311fe 0xe4484c5550dd5) (w 0x23fc1ec83c51337 0x26ae2ad86e6934b 0x158c31549db8072 0x10451f81b7007e)))) (q (q (q (w 0x174c42981e305ea 0x17942f085dd0b42 0x1b5c4b5892706e2 0xf9419b81f903a2) (w 0xb2c29684fb04ea 0x12ec4a786e30dca 0x24b444c86dd090e 0x230436f865f12f2)) (q (w 0xccc196834309ce 0xf144ed884d064e 0x1b84282899b0a5e 0x1b6c47f86af0db2) (w 0xe44b989a50616 0xf641e28908807f 0x10419089aa8083 0xe601c88ff007e))) (q (q (w 0x153a01fc35309e9 0x21c055404189f6 0x177627d852a836f 0xdfa2f2c01f018d) (w 0xe641bf462b8516 0x1abe10686fc8cbf 0x14e236cc23d0dfd 0x10bc2fa46e5846e)) (q (w 0x18642b548c1885a 0x242626c86fc91ff 0x8ee103823b04a1 0x249e0c381890ac1) (w 0x25ce11987811449 0x266e116820504a1 0x61e0c38189019d 0x26963b682311361))))))))) (q (q (q (q (q (q (q (q (w 0x1a624d5c3cb0a89 0x133a36cc3cd0db2 0x64452049b189b2 0x279600286b493b7) (w 0x60a510c19b02fd 0x60a034c069021e 0xb245184a298046 0x1f1e1a887c69463)) (q (w 0x21960c088650305 0x28e61d089b911f1 0xc1a520c19f0301 0x1bd44f24a5780b2) (w 0x63421189b293cb 0x104e209810e9367 0x1ac09982b70061 0x5740af85448063))) (q (q (w 0xade094810e8267 0x13ca52cc15d0989 0x3940c14a5b869e 0x20fe03b883e94bb) (w 0x148a52fc3e7083d 0x24442d443ad875a 0x18842674911920a 0x14a626b85288c43)) (q (w 0xdfa530c4670965 0x66c4094a638bca 0x5a4226419b81ae 0x17dc45484b1080e) (w 0x1e22532c5491036 0x191a3c4c56b027a 0x1e041294a6794ca 0x15240ff88a494d3)))) (q (q (q (w 0x1f6a535c231114b 0x1f7412a47db83fe 0x43c06b814694db 0x942537c86500d2) (w 0x53442747dd8fba 0x29ce118869c94e3 0x28923edc5490fb5 0x153a47fc19911fe)) (q (w 0x4140fa4a758936 0x29e60da87da94ef 0x1f762a4886f0fb9 0x29ee06480c70305) (w 0x78253ec1ff14d9 0x21a41134a7f836a 0x8c4059825290d3 0x2a0e05a86349503))) (q (q (w 0x22924dec0551379 0x128c41248a5836a 0x225e44b8224904b 0x1a7a542c289083d) (w 0xb242324a878462 0x4940dd81f09513 0x436507810d01b2 0x213e07880e9109d)) (q (w 0x1eee11e87bb11b1 0x134a545c3e5099d 0x1524536482b9056 0x2a3640b873e94db) (w 0x9ea22fc88108bd 0x17c213dc2570b8e 0x16440b745c7831e 0xfe451a87328be3))))) (q (q (q (q (w 0x6344ca4a8f87ee 0x16262c4816e932b 0x2a4615982ab06fd 0x2a4e2d787d703c1) (w 0x149c49781d10439 0x43400d8a0e952b 0x2a6626c8512952f 0x1ec254dc18b1449)) (q (w 0xc2c2594a9d8116 0x88c072835e953f 0xd7e2c8856f02de 0x7d40f7808b0195) (w 0x2a8e11e8a549543 0xa0e24c8283117d 0xc7c4cc82ab060d 0x10d420b48bf8932))) (q (q (w 0x2a9e18f8296954b 0x2d42a4807f14f9 0x2aae02a88249553 0x28ca556c9830b2d) (w 0xf7a519c4c51032 0x29aa4c1c3dd1306 0xaa414b4a6b836a 0x9543b38886852f)) (q (w 0x2abe2a4820d0712 0x1302558c3e509a1 0x2ad624c8ab3887e 0x2ade22e82e108c9) (w 0x12d217ac27505e9 0x11fc22e4ab98626 0x156c3aa4abb892a 0x230e4618586957b)))) (q (q (q (w 0x14c0554abf8466 0x27440be4ac1810a 0x126c0cd49d182fe 0x131c172883c8337) (w 0x4940be483d8986 0x2dc4f14ac38256 0x231e46384f2816f 0x2b160c1814310c9)) (q (w 0xf9a0cdc4870335 0x2b1e20e841b093a 0x2aa278c8c709e1 0x11fc40948c78172) (w 0x23c3f94ac981be 0x2b3642684c69597 0x283a567c4a50a9d 0x11ec2614ad18206))) (q (q (w 0x2b560e8892c95a7 0x2b5e029804d000d 0x2b6604780490fe5 0x134a56dc49d0839) (w 0x136433944d38c9a 0x2b7e1f286f695bb 0xf72570c38307c1 0x2b961dd8ae38706)) (q (w 0x93a573c1070301 0xeac1ee4a939526 0xca4197826c95d3 0x6400f818095d7) (w 0x2bbe3e5854495db 0x2aea510c4a11441 0xb5434a4abb8286 0x12bc0a881190386)))))) (q (q (q (q (q (w 0x154c25885350a66 0x8241c685f48233 0x51c5614151841e 0x108c258420981ae) (w 0x8d216ac18d041f 0x226211ac263109a 0x130a34ac47b0fda 0x11123f6c435092e)) (q (w 0x111626284c9092e 0x1772561c84d07b1 0x11ec2a04af1842a 0x2bd625d853e95e7) (w 0x1012198c33104d9 0x188420245d18ba2 0x154c23489908c43 0x4c415984469323))) (q (q (w 0x4f422645218a42 0x2be6164830495ef 0x2bee19180510609 0x90a57ec499098d) (w 0x152a120c24101ba 0x1a0a121c3e50eea 0x19f23bac67d0a02 0xcd257fc6fd0712)) (q (w 0x111a580c059009a 0xe243684b03855e 0x40c0124b058cf2 0x13ba583c0530116) (w 0xf8448583dd055e 0x2c2e21f856c9613 0xcd2586c4a10a9d 0x7c2587c26304ce)))) (q (q (q (w 0x1ed429a4b11902a 0xde415589608f6b 0x2c560dd81ee9627 0x99c1e5848f0a8d) (w 0x98449f87b6962f 0x4b409481809633 0x22fe13088be9637 0xf8241ec4411079)) (q (w 0x13b41364b1d91de 0xf3c48186f089db 0x21435a4b1f8dea 0x2c8e11f85449643) (w 0x226a592c0bb07bd 0xfdc44e489b87ee 0xfa61fb83e8913b 0x28d2248c3fb0921))) (q (q (w 0x12544fe4a3589fa 0x289e27d8a2693fb 0x263a50bc4f7142d 0x23c54e498f892e) (w 0x104e0118412953b 0x2c8257dc4a715f5 0x15545124b21810e 0x15ae2a9856a944b)) (q (w 0x1d8a18fc31f1569 0x154c46c47638aa2 0x2de04280b691b3 0x28820cdc0df0335) (w 0x125456941438286 0x2a162518a849443 0x8ea50ec2651439 0x155c16a423b8aa2))))) (q (q (q (q (w 0x260627c898085ab 0x28f2306c4f90c19 0x125451c4a3d84d6 0x1a625380689473) (w 0x29aa47fc55b11fd 0xfe45844a6b8162 0x2b2606b8ac8956b 0x1dda41ec0d71079)) (q (w 0x154449847778aae 0x2e1e7800a9263 0x27ca402c2611009 0x155441949f38aae) (w 0x272627b89c89067 0x23324dcc4951371 0xfcc2fa48cd8aa6 0x23061f888c08beb))) (q (q (w 0x213a448c49f1121 0xfc4214484f817e 0x132e1d084ca8853 0x190a537c4a714dd) (w 0x15644da46438aa2 0x25062ac8940936b 0x2a124c6c4fd1319 0x127c4e74a8589fa)) (q (w 0x27d62ab89f4939f 0x25ca509c4ff1425 0x155454d49738aaa 0x26562ad89949537) (w 0x27a2564c4951591 0x155455f49e98aaa 0x26ce2ad89b2957f 0x2bea3c4c5530f11)))) (q (q (q (w 0x8f44194ad38592 0x2c9e50688f89613 0x1eb2594c01f0155 0xf942034b2b894a) (w 0x11b423587c0965b 0x8c20882b68f83 0x104600980f4856f 0x56e0be815b028d)) (q (w 0x20de4738aa7106d 0x130a553c103018d 0x1d2a597c3f907f6 0x2b3a598c72104ea) (w 0x280c2234acf89fe 0xeec49d4a03882e 0x1d2c21187569277 0x4060808b149667))) (q (q (w 0xa0a59ac14508b9 0xe5c1a04b3780aa 0x2cee5538aa09673 0x7b259ec08b14f5) (w 0x1343cc4b3f8376 0x29de27f8a768f33 0x124e22e8ab70925 0x2d0639f80050da1)) (q (w 0x150a5a1c4d90e5d 0x13c45154b458f96 0xe2c13d4b47890e 0x5461c581509693) (w 0x2d2e39f84d90e85 0x1436884d90f7d 0xec0b24b4d9696 0x14066403b891a))))))) (q (q (q (q (q (q (w 0x13643aa416587ee 0x15c4468308891b 0x2bfe57f86f0911b 0xd025a7c3e512e1) (w 0x15344464b518742 0x2d4e2118512911b 0x2d562e284e10acd 0x185646c86150ad5)) (q (w 0x11825abc81b0ad5 0x640fa49019202 0xab429540198036 0x126c0204b59855e) (w 0x1544327876296b7 0x23041c385108c9f 0x14d25aec5510bea 0x154c26c842314ce))) (q (q (w 0x1ed42684a6788d2 0x155411981b50f6b 0x1364437851496bf 0x1a3c2a884ff0cfa) (w 0x250a5b0c4a3082a 0x1a24211868d0932 0x1a0449583e716c2 0x23bc1548683079e)) (q (w 0xe0c34383c30f8e 0x1084297850507a2 0x8f40c688fc96c3 0x1a3433d842308d2) (w 0x23f62a88499094e 0x1a2447e83b5057d 0x1a04495868b0776 0xf8247ec683079e)))) (q (q (q (w 0x8f412980ad16c2 0x12c4259830b0aa2 0x1d940c68b618aa2 0x191c32285b71036) (w 0x11a41dd89f50c92 0xaec3e188e696c7 0x6140bf8135089e 0x206c3b2805916c2)) (q (w 0x191433d85b7103e 0x2d8c324863f0c8e 0x128c1dd868713ea 0x191e345867508d2) (w 0x1a3a4fac6870f85 0x8d4346864714a6 0x9b434882811256 0x27d41e083c3078a))) (q (q (w 0x15433c46478d0e 0x8f40cc87b893eb 0x2ec346865908d2 0x27d41f088bf015a) (w 0x15241dd82c90d16 0x1a1c1e0826d0cea 0x1ee61e286910786 0x117c34684690d15)) (q (w 0x1fac29c84670982 0x216412981350b62 0xf84056823d0316 0xaac01e804f0cb2) (w 0x239c18083050cf6 0x191c2a483bb0f72 0x1a1c1e0826d0cea 0x117e1e286910786))))) (q (q (q (q (w 0x2b405d87590f75 0x127c1f0868d0d16 0xeec22f8499094e 0xf1434886750a92) (w 0xaa447e868e88bf 0x19d4323845f11f2 0xf0c34383c104da 0x2c7222fc3c50d22)) (q (w 0xed418046478786 0x9b422f827f0f73 0x1eee1e186870782 0x23f61d880a90605) (w 0x1eec2a688df06f2 0x117c477827f0c8e 0x1a1c1e083c304da 0x21bc584867488bf))) (q (q (w 0x1dd41f080ad09b2 0x6644f546478d1e 0x1dd62a480b3047a 0x117e34387c308bd) (w 0x23ec3ddc08d0cf1 0x20ca47dc6830d0e 0x23ea4f5c23d10de 0xf0413682a70766)) (q (w 0x1a041e786870786 0x13e432348fb88be 0x2b44f546478d06 0x27ae34784d907c2) (w 0x135c0fc80ad1611 0x27ac291852b07c2 0xdf4155808f0cfa 0x23ec32383b306f2)))) (q (q (q (w 0x19d413688ef0d22 0xf041e183c50d06 0x1a1c22f8681079e 0x24d42a1445f8776) (w 0xcdc41582288c8f 0x142e1482b8772 0x1406448fb8e6e 0x1c5c00286ba926b)) (q (w 0x273621a89cc93d7 0x27d629183d10a7d 0x27d41fe84e71099 0x1f2c1ee49f58992) (w 0x2bdc45d81e094a7 0x22ee0da83e501de 0x10cc169834913b1 0x135426882a10236))) (q (q (w 0x5bc203840b08a2 0x1f341f2813d1176 0x214c2ce88a90bee 0x3bc0da81e10b32) (w 0x22ee24a88888b33 0x5fa4ecc13d0df1 0x16b25b0c01b028e 0x29fa5b1c733000a)) (q (w 0xaec2274b6581de 0x161a5b4c46716cf 0x3bc3a445f18be2 0x125c20b4b6b8dfa) (w 0x5bc01a8a70882f 0x222c16a4a7182e6 0x634129488b831a 0x6ce0d981e696db)))))) (q (q (q (q (q (w 0xeac2938ab50a55 0xba5b7c0b9156b 0x148a017c2b100ca 0x1d12032c3fd07f2) (w 0x5cc3c986f901de 0x2dce2f3875096e3 0x2dd62ad85590ea5 0x26ba5bbc46915ed)) (q (w 0x12840a249af8402 0x1ea2231c45b08c6 0x127c57c47a98172 0x3f607e818095f3) (w 0x28925bcc5550a71 0x8dc5bc86490b6e 0x6144fb84670d3e 0xf840568ac30776))) (q (q (w 0x9b415584c70552 0x241e392884d120e 0x1daa4fbc4d90a69 0x2de62d9876509b2) (w 0x3e25bdc0dd0925 0x360b78171001a 0x1afa07bc01101ed 0x160c00640f981f6)) (q (w 0xd1c465400d8ac2 0x25c420884069197 0x15843b085830846 0x18de31b85b08823) (w 0x23225bec1030301 0xb241f548c98c9a 0x11d62bc847496ff 0x241a303c6070b0d)))) (q (q (q (w 0x241e190896304c6 0x20cc1c183bb11a1 0x2e062978b4314aa 0x20dc22d84bd1119) (w 0x2e0e02c82c915f2 0x2ae25c2c0b907c1 0x14c3d84b878332 0x21ac00f87b09713)) (q (w 0x2e361dd83d89717 0x6d41198555108d 0x22425c7c6f1108f 0x5fa5c1c8811706) (w 0x27a45c8c135030a 0x2b043ea4b93957e 0x2e245c98b958172 0x153c2978b830e26))) (q (q (w 0x2e245c588c69707 0x1a0c0da854f1706 0x2e0e3788b8f03fe 0x2d7c26b83ab0a4d) (w 0x1cac394846907ca 0x2e0c2a6849b0942 0x7e43f281ff0d06 0x2d7e39386f1171e)) (q (w 0x1ec40d38ac110f9 0x2ac03b886d026a 0x2b4378854f1712 0x1a0c0ff8840834f) (w 0x1f542d38ac10b36 0x2ac03b8955044a 0x69c2538b890e26 0x8cc2aa8b5f015a))))) (q (q (q (q (w 0x211a0d3c6f1036a 0x2102423c8270402 0x2e2405580770ff2 0x209c1008847015a) (w 0x12940da82330a9e 0x69e37881a707fe 0x1a7a3fccaed0f61 0xc6440248478166)) (q (w 0x21f613389be90db 0x24fa4dfc93f07b9 0x1f441ec4b5f85ca 0x2e2624288f89707) (w 0x1392574cae90e59 0x160c2b043498692 0x2e2e0da86f089cb 0x2b3221bc4d7086d))) (q (q (w 0xe841ee4acd887e 0x1fe40554b8f83be 0x1dcc3fd86f08ff3 0x1a7c11882530b5e) (w 0x15645744b93830a 0x2baa574c0b91726 0x2e4e1ee83df0746 0x2e5e05688470cca)) (q (w 0x932574c72515d2 0x2c437881ff10ce 0x1a7c1188ae90d06 0x6d44aa4ae9830a) (w 0x8fc06c810e9733 0x2d860b0815b16c2 0x2e434181ff1091 0x212634f82310de2)))) (q (q (q (w 0x2b044aa87d50739 0x224c4aa439d8e4a 0x6d41ce868303fe 0x69c39786f11092) (w 0x130a1cec69f0462 0x2d8229ec53d0a32 0x13dc29e853f1132 0x2b0a29ec49b0a9e)) (q (w 0x150c2a784e70a36 0x1cb4395849b0a7a 0x1cbc39285590ab6 0x1a0a29ecae9034e) (w 0x211c05886651726 0x1c9429e839d015a 0xed4182439d8d3e 0x69c1e2872e8a7b))) (q (q (w 0x14ec29141a7873a 0x211e2ab8b52873b 0xf82424c18d13d1 0x8cc3fd4ae9817a) (w 0x102c150843296c3 0x6d45494433880e 0x2e6e07782330aaa 0xccc4c48a3307c1)) (q (w 0x1cac33284950176 0x1c940c2818d0316 0x2e7643385e69467 0x8cc36e86f11466) (w 0x2e7e3f281a70e5e 0x9b25d0c5890bcd 0x131440c8ba385ce 0x1ac0b184909033)))))))) (q (q (q (q (q (q (q (w 0x1f1c15982b50992 0xccc4c481df07c2 0x62c332806b8176 0x1e7c3958ba1030a) (w 0x4f4397872501de 0x1dcc43041638e52 0x4f411985e70b5e 0x26245d181de8923)) (q (w 0x8d405d8333098a 0x62c3958665092e 0x1c9c2488185031a 0x1f945cf872902c6) (w 0x1cbc36e86f10e4a 0x218c0b74163834e 0x21861e0884c8f3f 0x2e41ee83e10e4a))) (q (q (w 0x226c5bd807490c7 0x9b45ac82b10a9a 0x1e7c09a88630782 0xeac48583e107ba) (w 0x7e40ff86830172 0x8cc39280ef1736 0x21da03aca330e5e 0x272429183e309ae)) (q (w 0x1bc439284351472 0x2e743784877893a 0x2dbc34149c98466 0x27245b7c1f903fe) (w 0x1bc45198075104e 0x1e7a03ac5050e5e 0xc4264479f8466 0x23e41d582e705d2)))) (q (q (q (w 0x2ec19983e107be 0x6340c5872b0cca 0x2dba018c725030a 0x1e7c0778491104e) (w 0x1d4394813d0062 0x1b7437881630a0a 0x78203ac72f034e 0x4f43944163914e)) (q (w 0x13041c1898a85d3 0x14d41dd846711a2 0x1dcc3b2863f0ec6 0x124619082230b4e) (w 0x119c23488f70e55 0x229e1e188f88f3f 0x1eda461c13d1185 0x23e41f048f791f2))) (q (q (w 0x272619983e09317 0xd26268834909a9 0x159c2c9862d01c6 0x13742684b6f8ac2) (w 0x17b62f680cf01c6 0x13125bdc13702dd 0x1994199847b092a 0x6140c6818b0e56)) (q (w 0x2a4c0b182e91737 0x58e0778559036a 0xba605d833307bd 0x6340c5872b0cca) (w 0x58e54381629527 0x1ca45cd8845049d 0x201c1ef48458ab2 0x199424b8333098e))))) (q (q (q (q (w 0x6340c580ad0e56 0x16bc1278251030a 0x211409e82230ee6 0x1c9c2ac87251716) (w 0x1d439687e502c6 0x58e37881a70dba 0x1f961c180ad07b9 0x20620b1ca8702c5)) (q (w 0x2d7c4f8480786a2 0x21161e283df07ba 0x19925afc321098d 0x2b405a85970666) (w 0x219c1274b8b8e4a 0x2e458c8a5290cf 0x21dc3944b9d8756 0x3bc09e8727104e))) (q (q (w 0x1dcc3268a7f0446 0x2e2c12685af0fae 0x156c3958b9d0d06 0xc4282872510ce) (w 0x2a1c37881b50dba 0x2e41e283dc90cf 0x1a0c5c5c3ab10ef 0x69c378886703fe)) (q (w 0xd0203ac16300ea 0x85435f41638eba 0x57c23041a78426 0x122450a446182ae) (w 0xcc2244c4c5098e 0x88a195c4890656 0x2bb40654331827a 0x12260828a7703de)))) (q (q (q (w 0x131e394813d0c0d 0x1d207cc0f91629 0xacc29348678082 0x13ec51384e90886) (w 0x13fc0988976942b 0x22260a288888263 0x11e24bbc9ef08f1 0x63432549ef85a6)) (q (w 0x2e76543864a944f 0xd225cfca8704a5 0x213c2b381b90c5a 0x1e4c0b78115006e) (w 0x214c3e6825508a2 0x25242a585af1172 0x1c8c38183e50eda 0x8bc116813d0d7a))) (q (q (w 0x141429787270c96 0xde394872b031a 0x2aa3c2c4230f09 0x2e862c88793007a) (w 0xf944a488b908a1 0x3ee07d8b149747 0x14d416c815308e9 0x9441058b430c9e)) (q (w 0x1db42d7863f0476 0x1af439184ab13d2 0x112439782330aaa 0x193c5728776974b) (w 0x8343418b43017a 0x6642d789370cca 0x1cac4f4876d0d3e 0x1cbc1198555174a)))))) (q (q (q (q (q (w 0x9cc2024ae58e4e 0x1c4c06784290b7a 0x133c3cf846f068e 0x193c1f2853513fe) (w 0x8ec128820b1686 0x18fc45c88530b1a 0x252432881850b5e 0x2b9439489e90eda)) (q (w 0x1af439187030e4e 0x1cb439782330aaa 0x6140fc848895cb 0x8cc2aa8a2504a2) (w 0x155457286cd09fe 0x25ca572c0750e5e 0x2e96440845d026a 0x108423a82070a25))) (q (q (w 0x54c40984c30222 0x119c16c8ba5030a 0x1fac3b287630a6a 0x1c9439185b10b66) (w 0x1cb411985550d7a 0x218a088c4ab0892 0x8343418a0d127e 0x1554392811104a2)) (q (w 0x1a0a088c72d0466 0xe0c0a883dd0172 0x14d43b585130776 0x16cc3f587650ec6) (w 0x1af439187030b62 0x21c3cc41518846 0x66410686650d06 0x1cac0a88a2504a2)))) (q (q (q (w 0x8cc2aa8b430222 0x1c9c03a872d0e5e 0x101414f85108223 0x27fc23784291196) (w 0x14d41a3806f0362 0x1d945458ab10ec6 0x1d8440f864d0fd6 0xf942d785b10b66)) (q (w 0xaec1dd87f680df 0x1e7c49f890711a2 0x1c4a0a9c72510da 0x8343418153172a) (w 0x1bc5128251030a 0x1c8c3818b4307ca 0x1cbc11985550d7a 0x1ca43938ae50e5a))) (q (q (w 0x64c20841538222 0x8ec51281bd0c7e 0x2d0c1f2806f0a6a 0x1ca40a9872b08d2) (w 0x1c8c38187270222 0x8cc2aa81db0d7a 0x1b7403a872d0e5e 0x27da088c07513ba)) (q (w 0x199419984c508ce 0x6140c6818b0e56 0x15543b689e90c7e 0x444397872d0466) (w 0x289430c82d482a7 0x2b220dec18d08d2 0xa7e59a845d02ae 0x19242db8a331449))))) (q (q (q (q (w 0x155414f84670a6a 0xb5644081670466 0x1cac0c681511449 0x8cc2aa872705aa) (w 0x1cb45a181110e5e 0xf820a8c07513ba 0x2f41ef89891032 0x199410683330d06)) (q (w 0x2a6c128872b030a 0xf940378a67144a 0x1af439287230e06 0x1ec2037c2330aaa) (w 0x7e40d581ef0212 0x8cc2aa8b810922 0x1f5216ac07509fe 0x4f416a87131426))) (q (q (w 0x544394806f0e4e 0x1cb408881531686 0x2892037c0750e5e 0x1cac0c684690c6e) (w 0x2d0c0a8872900de 0x8cc2aa872d0222 0x2ec3fc406f8e5e 0x1040374111809a)) (q (w 0x168c29a406f80ea 0x2a7456887b082a3 0x15645cf415380ea 0x664088866485ab) (w 0x2c8a16cc72b0223 0x11ec0cd84118d2a 0xb540c282d908df 0x13fc1e2876d0b5e)))) (q (q (q (w 0x1bc39685590a9e 0x15645ce42d980ea 0x1c4c13c82428923 0x5f42ae805901ca) (w 0x4e40dc856102fe 0x82c10381350282 0x2a1c1288227044a 0x25243de8491030a)) (q (w 0x156435e87230e06 0x13fc393876d0b5e 0x1d416c87290a9e 0x1b320a0c72d0ab2) (w 0xb520bfc72d0ab2 0x22f429f42799736 0x2bdc15d84670772 0x1c9c45c83e51746))) (q (q (w 0x1d42a784ff1292 0x5fc13c8729027a 0x15640a086dd078a 0xd020a0c06f0e5a) (w 0x1514273846716ce 0x1ffa0bfc3c5125a 0x121424388f9034e 0x50213cc4fb0e4a)) (q (w 0x69c07c414190ce 0x39458a40f980ea 0x13fc1e2846e834f 0xb2a16cc0750a9e) (w 0x2544468846f869e 0xf144f8853f14a2 0xbf458742d985b2 0xee411f88af009a))))))) (q (q (q (q (q (q (w 0x25441ec81d9069e 0xf144f885450a7e 0xb6603782d90a9e 0x296c468829f0595) (w 0x277c4f88a51113a 0x14fc0ec80750a9e 0x17aa14fc3c50a8a 0xf74393830b0176)) (q (w 0x153c4f884ff07b2 0x63412985b51036 0x1514115829f0e56 0x1d416c86dd078a) (w 0x1cb40a0854900de 0xb6630c820e853f 0x18142db87651281 0xaec341844b0c12))) (q (q (w 0x23441c182bf127e 0x56a17ec7250642 0xd341ec84bd154e 0xf9417e82cb12fa) (w 0x1cb423d84850e52 0x1c9c1e2829f08ce 0x1d4037854f09fe 0x4460c2811082b7)) (q (w 0x83c30e85b7173d 0x1c9c0ad872b0222 0x152403a854f09fe 0xa7c233872d0282) (w 0x1c9c1f282fc8223 0x8ac4d4868282b7 0x182449688630b6e 0x25f457b834f069a)))) (q (q (q (w 0x1c9c0ad83e50596 0x11ec242872913be 0x1cb40a0854900ea 0x1bc1e2829f08ce) (w 0x21120adc1110dba 0x222c10686830172 0x1cac2a784ff0e4e 0x119c08886dd02b6)) (q (w 0x1d4392872d053e 0x1be0a0854900de 0x21f427388f91705 0x1d4020806e8223) (w 0x129451386dc80df 0x1b720a0c2330aaa 0x155424d8495098e 0x2f449d415b8466))) (q (q (w 0x1ca434188d91322 0x199412884a1041a 0x6642d7863f0dba 0x108c4f4876d1092) (w 0x56c39581410e4e 0x1cb4119855500de 0x56e05d86648283 0x25cc0c2806b1245)) (q (w 0x125436e8729027a 0x1ae39787250936 0x1b7439381bd0e51 0x6f625384a3093e) (w 0xa7e2aa82d91449 0xb663cc808b0fa9 0x11a414f81990cca 0x129425087270e52))))) (q (q (q (q (w 0x1bc0de871300ea 0x2ec5708b78853f 0x233455c830b0cca 0x206c24e87270846) (w 0x289409e85b50e52 0xa7c36e818d12e6 0x1ac39581bd0e26 0x1554037872d0282)) (q (w 0xc44b941418e5e 0x125436e8729027a 0x1bc39781410936 0xf7c45383e08063) (w 0x23e41e083dc837b 0x2ec0de832915d6 0x27a4397429f8cca 0xca60cc829e85fb))) (q (q (w 0x1c94018872b05fa 0x56c0de40318282 0x1ca42b5830b0626 0x1c9425384a10e26) (w 0x1cc0d781c682b7 0xc014820509c6 0x17342b985790b2a 0x100c16d82f10582)) (q (w 0x12cc212842701e2 0x2e1c0b9806100be 0x8cc2aa80430626 0x16bc2e787690b66) (w 0x28942da85751036 0x25cc09d8137053e 0x127c24e87130e4e 0x1c9439187030e52)))) (q (q (q (w 0x206c0ad86dd0d7a 0x25ca001ca250b6a 0x56c36e8003027a 0xca451285b51036) (w 0x504018806b0e56 0xe03787250e5e 0xa6395855b006d 0x2e4a018c4910e59)) (q (w 0x26842894037817a 0xdc341820d04a2 0x1db433285af0c62 0x1cac39381990846) (w 0xf14392849b094a 0x1b7202fc72d0ab2 0x1bc018805f1526 0x1142018c003078a))) (q (q (w 0x147c15d835f0c12 0x139c1f28ac30682 0x151429f813d0456 0x9e436e87270e52) (w 0x1c9424d8497092a 0x17e1e2854d00ea 0x3e2035c55b0c95 0x139c274897d0916)) (q (w 0x1ac115892d0a8a 0xf142a684a70942 0xc018805f0e56 0x114c1a0407380de) (w 0x8ac496854509ce 0x17c395806b078a 0x1ae03780030062 0x2f63928043053d)))))) (q (q (q (q (q (w 0x162c11588b902fd 0x1c4c05e879310b2 0x1ca4014813d0946 0x156c03986dd00d6) (w 0xc037805f0e56 0x14741ec40298062 0x9e44fa853f0972 0xca4395405f8a9a)) (q (w 0xc4014818500be 0x1bc03a8725078a 0x2a1c42c40298006 0x4f417486650086) (w 0x1b743898729078a 0x152424d8499092a 0xc2c59286648063 0x206c02fc4b5170e))) (q (q (w 0x1c4c39385b50846 0x127c24e806b85aa 0xf14018872b0a92 0x1294253806a80e7) (w 0x2a1c534406b8a92 0x1ca403586dd027a 0xc4395854900e6 0xc0378029078a)) (q (w 0x1ce09e8a6880d7 0x8ac078c1111259 0x127c36e872900e6 0x1ce1e28725094e) (w 0xbc207cc54d02a5 0xf641a0830b0576 0x1c9c47c8403147a 0x5cc394849d141a)))) (q (q (q (w 0x3e436e80bd0f26 0x1da42e7881b00be 0x2a1c12985af0b6a 0x1ac39680730e26) (w 0x1c94018872b078a 0x1524001806f0a9a 0xf1417440318052 0x1c4a02fc49b1246)) (q (w 0x199436e84a705b2 0x17c3958199031a 0x1bc00180290062 0x21a43c9400380ea) (w 0x2bac3d44029827a 0x2c405986830cca 0xf041e1869f04da 0x2d5c2da40318e4a))) (q (q (w 0x1ae3928b9680bf 0x1ac34180b10d3d 0x20ca001c0030062 0x110437d403189b2) (w 0x96c1b8406b93ca 0x60401c406f84ae 0x61401e80e502d6 0x2f602b8ae680e7)) (q (w 0x3e60b0815d0fd9 0x1dba088c0570305 0x1abc33e41418eda 0x3bc2c7415390de) (w 0x62c021885882b7 0x19c4100866082d7 0x94c128818b02ff 0x6f606381ee835f))))) (q (q (q (q (w 0x71e354823d0ea9 0x7d213cc55d0c15 0x5cc12a80e503f2 0xb0621a852a853f) (w 0xb56128878b038d 0x6f216cc005000d 0x76411f41bd8196 0x62c33042db8a7e)) (q (w 0xbf6439874e85e3 0x26ba194c2310cb5 0x289a1afc559031a 0x9d420544038ab6) (w 0x1c6c234871c88a7 0x130e43f86ee8923 0x131e4f282011681 0x16fa271c0050b81))) (q (q (w 0x6d444b4573800a 0x162e19c85ba8af3 0x24d22c7c485131d 0x16643a7459582ae) (w 0x1d3a2d1c70f0e7a 0x1cec2b945bb827a 0x173613a87468ae7 0xb62057c213015d)) (q (w 0x124439042d98cd2 0x181624a88888b9f 0x107a304c4ff12bd 0xdfa0f4c1e906ee) (w 0xd5427a43778ef6 0x13d6498875486ab 0xdde1448a8f06ed 0xdda305c5e51405)))) (q (q (q (w 0x8c086437787fe 0x13fc0804619941e 0xa241bf410181b2 0x192600280c68c6f) (w 0x108c332c76d1075 0xa24251877e8d5f 0x13cc245846e8d7b 0x2ae2237c5430a8a)) (q (w 0x259a245c18f0f06 0x11a44a546cd8376 0x1c8e06484648dbb 0x2a82271c6a309c5) (w 0x278a394c1bd0212 0x23c055476f8116 0x10c38f477b95b2 0x5401747838ce2))) (q (q (w 0x1e2e04487ba805f 0x1e9211ac2650469 0xf3c17a479f894a 0x1e962ad8b8685eb) (w 0x26e2088c4a70221 0x129424447bb84d2 0x83e2ab820e8913 0x28b23eacb2f1025)) (q (w 0x3745a347ed84ca 0x1fe627b89cc8fef 0x2b3223ac3f308e9 0xfcc4bb481384c6) (w 0xcae06f832a87e7 0x1e7a40cc4a714ad 0x99458c479f89fe 0x122627f84889077)))))))))) (q (q (q (q (w 0x1fe23f6c2ad0fd9 0x15644d747f9892e 0x201e597880690b3 0xdda0d0c1a10655) (w 0x1204231432b89fa 0x118e27e860a86ef 0x1c7438c85cb0ed5 0x182e27f87288903)) (q (w 0x1d4c395848d0ae1 0x3940f648638d1a 0x21a60dd87de90cf 0x2ac28080190fe5) (w 0xf141ec4019811e 0xf645218b0e8fe7 0xf1449688a309e6 0xf844c483ae89e7))) (q (q (w 0x19944988b3290e7 0x58e0b183de90ff 0x22261ee83a303bd 0x1c7c445c31305e9) (w 0x225e33887490f06 0x1c0a3c4c3130f11 0xf141ef406f80de 0x13d643f84f4914f)) (q (w 0x13fc08284a51405 0x22f61c4868c90ff 0x1172465c4d90d21 0x4c13d48cd8942) (w 0xf943da4013880e 0xd2c5aa427b89b2 0x8dc372853513fe 0x3ee06c80fa8697)))) (q (w 0x118a08cc5f50231 0x28d4542832b0252 0x63c3c441298946 0xcae500826c831f) (w 0x5f2231c50111e5 0x119c4a84147828e 0x1c6038857c82fb 0x249c0c90925))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1753174),(2,1026919682631073927),(3,9664774160),(5,103375480398456633684475911),(6,411078048925814595148352666896638757109794),(7,6775131975356348764950071230414920),(9,487301631484064890391735115939970007236679),(12,118209849516192),(16,1108004270019068039),(20,481918148699086862),(23,114910240563337),(24,4612231004563861602336),(27,125359090770065),(28,11677712430),(29,5111761502068765495178037701197968),(31,138554908549300),(32,16712057015),(47,11843372707404541722672),(50,136905708314840),(52,69520872399639044158505094),(53,75264229273503114548084790),(55,1540348726613663766),(56,1032477053826637493076628840473),(57,1071908391649337359),(58,14362787926),(81,6490997537324055928356931486810144),(87,9335174032858675601589),(91,10268844167),(94,8781690624410935222407),(99,1368198),(100,1400966),(101,1466502),(102,1859718),(103,14905419600110310195234),(104,1384582),(105,1417350),(106,1482886),(113,194620672491619),(120,76473745596115678339391676),(122,10846928735012546469894),(123,10847144907794660253719),(124,1121528813870096557),(125,1107986675685253289),(126,8781442908838773768327),(128,127005942538409),(133,76473745677192017913512105),(134,9076834012796386721926),(135,1035927981128999046),(136,932341341542989959),(140,2329668603827925542803029412029136331589442111276283396130),(144,127243279689435022388150280),(148,9150666051479267893455),(152,8781690634856899731625),(153,139102986313901),(160,4722789852024097996817),(161,1085496714558021774),(162,11678351531),(163,8781704118167319969958),(164,15704899755),(168,7707932217884106356745871052054588),(169,136351656902713),(173,38689426680315922522431502),(177,8412706208840951693472),(178,124806650757288),(181,38688541083473598684069905),(190,1139547059932266605),(191,1116992772810154000),(195,14905419600110645796898),(199,37783101309046414060429326),(205,9335169526511208620205),(208,9187564047073665196177),(210,131953275027600),(211,1107986675685294119),(215,792356585258722914493660520480),(217,1396146123604934675),(219,100616052613262),(221,1474739),(222,135252279746694),(227,138554572144701),(239,1085492869287542944),(244,4990062091780815744757958134128791),(260,1071985366591201449),(263,13577348635934797389872),(282,1135039612953878729),(285,1441220608355901472),(288,2064573),(289,4722848424660931493926),(303,14794739153262386675778),(316,13466420430076284846086),(317,316950433453518820964137664562),(318,9076870067985174044711),(321,1085481323139809415),(329,609138438975003871660595593416),(331,1035947225669755014),(335,53175245728218750939874488272816439310),(347,128106460790951),(351,71939572746743123132670154),(352,9187586566722344911032),(357,1053963273178300620),(359,9335169523212539822280),(362,96723363809117766662086688),(364,810742502202146832),(365,1139540462862311596),(372,16175038609),(374,32342566131855913054945294),(376,819734300642910255),(377,9335137999114122969294),(378,12322888959833724805134),(382,1117021362126258219),(399,1121528814205788361),(404,9664176144),(405,609136323207178033428004749516),(408,1414189110893363247),(414,13652112894997371207764),(416,120960642089162),(420,112443752373287389384572978),(421,284382826461062935280402038254222096182568417323401245),(426,138554908582068),(427,14832533653),(431,4464621024276342235168),(435,4464634535627127717943),(443,9335110971468038095020),(448,9076766473647597731975),(457,1026940026482163865),(461,1121521666105204940),(462,76473745677189818688970968),(466,1121521666105114777),(470,76171514222283412347789528),(493,1711438235534524524),(499,1917155),(500,16577749207),(501,132505044336775),(505,307042983687456028022492430370),(513,508958438966288416),(520,9335137998565373870252),(521,1112498521582665895),(523,9076883579334148505766),(532,2454431560583041301546289728946210),(536,13282160193960348811304),(537,891425031574052344718489354278),(539,203426094538802),(542,1121523315305160857),(545,1080992019110232232),(546,74962293209714411527602344),(547,1117024664621220008),(553,13208332681419566997542),(559,121506236194840),(560,1071985917487882413),(561,132505581248695),(567,626472621913285657784195907757),(570,277331515939561726010775109666),(571,2515288693821595256373964144181282),(572,13429788193594314162220),(576,931007080724714784914846449742),(580,1040432681274704047),(581,38689795660254835544285201),(582,1135039055613829232),(583,1080994218401956012),(584,8855491110951476633678),(585,76171182144862937689718918),(609,1117005969499996217),(611,9150404814659709632569),(613,136904500256970),(617,227056936435762),(625,98967590600732),(626,10884029392041627942946),(630,9335156008563756302517),(631,1103507267864068296),(632,1117027413601517748),(633,76473708756678971040891024),(634,5111781310923741751129993231663160),(656,131957033476281),(660,9187586561773535690869),(670,1071978221309386894),(677,28455207006),(686,14351864145614343323654),(687,71939572733228475556675718),(688,14315123789751604543522),(689,14942159955973048975366),(690,1012658830855501803807421095942),(691,15089887040847405711394),(692,309519165923816336764453642269),(693,13577366650333239574576),(694,15302631624),(695,3547451),(696,113643749955257344492765209),(697,1080962878159519856),(698,3481873),(699,14499591230488700059682),(700,32989107380262),(701,14794739135668052885538),(703,14499591248083033849922),(704,229255959691314),(705,3186983),(707,28992077918),(708,1445681871819456550),(709,16617114722467984875198678134427828230),(710,3449191),(711,9335174030110903369933),(712,3547439),(713,3187043),(714,1026919682966642856),(715,1139547610224918688),(716,2434166483349566530422012528484399),(717,3449143),(720,3547447),(721,614088986073719109633851187247),(722,1121531561641844793),(724,616568497505117774933978185928),(725,1112502365711941710),(726,15436136550),(731,3547457),(732,4722789852024635015190),(733,1117021358501781547),(734,14942313105852063088706),(735,16107225200),(736,1097756),(737,15704572010),(738,15052993570294320398402),(739,2454451367624186462040841685164049),(741,1135020363916157006),(742,8855473044873370263623),(743,9298240005716868702286),(744,1508763056686776390),(745,3481935),(746,3514703),(748,3187027),(750,1121523865061097655),(751,3449175),(753,3514711),(754,1368215),(755,175930249510960),(756,188574029594706),(757,111227595520068409375907920),(758,67133518578305132504567109716080394274),(760,4722789847626051567654),(762,2535581007851665260734022372622370),(763,3481959),(768,316945295002231570585176440864),(769,1040449725382910154),(770,9335137998015013699756),(771,70375052902442),(772,15503843511),(773,15503655095),(774,74660061754821750357098696),(776,1544791853705740358),(778,37783101309053563100954672),(779,2596448045819939095722619451408464),(780,9076834021593083920534),(781,797232803033186448),(783,4612231006214940983351),(784,4280113056093288677446),(785,4280131072690821414986),(789,9076770979996004171911),(791,1071971074415616071),(794,11806425166162566578193),(795,9076838534540707881110),(797,41875712501565594266667604023073923272),(798,41875712501565594266667604023073931464),(800,4612231017759879987225),(801,37783396497502685851615326),(803,139104597278893),(804,1026919682631073959),(805,576512433376854048),(806,3383667),(807,563016480183779388),(808,28186771550),(809,9076622340863510569095),(810,28723642462),(811,1441222253261094941),(814,8892402621749313249456),(815,1108003719121936534),(818,4722911475605470642232),(828,10201645080),(842,1139543212648267957),(855,38690090848697360352739384),(856,11678040110),(858,12214911030),(861,13825523790),(862,69823878775441777262977166),(863,963869287847886934),(865,1876102),(867,14056963983500848717912),(868,16712057063),(870,74357424237336549469307048),(872,16644096120),(874,1135006073687965820),(876,995408229805039670),(878,38690238436166247341867100),(879,9335174027361922941128),(913,1071985919098699910),(916,135255433871543),(940,95667176218673),(941,196819561537603),(942,1026940026280878283),(943,117109666349102),(944,3383655),(945,1711436585998450748),(946,3449209),(947,3088705),(948,3383599),(949,13872496542763753201752),(950,27717009502),(951,100616052547719),(952,4722911482202540408888),(953,3383611),(954,37783101295544413486030865),(955,4464634545523806421080),(956,8634067137725399154892),(957,118209782218897),(958,74357719529374510963351687),(959,71939498959765728715653262),(960,21542436906),(961,9150512881256066572303),(962,38690090848697360352673840),(963,11142297321521979711530),(965,14429642776),(966,16107044925),(967,1107986125593690151),(968,113810192146567),(969,1360145914559586318),(970,911162559004888571988586995760),(971,1071970524056395918),(972,11745280145),(973,1396182408629731366),(974,9150575970139932065992),(975,1044962122311065775),(976,1108003719860527254),(977,1139543212648366288),(978,1657386792259280913),(979,15973671095),(980,13960290457),(981,132505648357536),(982,15973802199),(983,14429659278),(984,14362394710),(985,118207768854664),(987,132505648308384),(988,1071978221309386950),(989,1085496718383546573),(990,3416379),(991,16912531580),(992,18777556488058129388781529378379333666),(993,125359158337743),(994,1139536064547512480),(995,125359158403272),(996,1139536063943147673),(997,139103523545288),(998,3481903),(999,28714054462873773724016654),(1000,125358554357967),(1001,116561924391046),(1002,74962293218737005958398120),(1003,3383607),(1004,16712032487),(1005,28714017582901922745229334),(1006,614064202171845592480181649430),(1007,968375087236792470),(1008,16980418780),(1009,1139530016965148832),(1010,14764679201),(1011,9076838516396282732694),(1012,170427993604118),(1013,3416445),(1014,1135044011805515977),(1015,14315123807345938333762),(1016,16980418748),(1017,16980312272),(1018,16510476463),(1019,1139547061341356205),(1020,75264524642109965081100456),(1021,21072674871),(1022,38687840053155601924227086),(1023,9335174032860353593528),(1024,136353804197974),(1025,1135022013384884302),(1026,8781686124661746294989),(1027,8892402621749917253808),(1028,2064445),(1029,563001633689305117),(1030,15435874365),(1031,138550142541870),(1032,13208413754460270542886),(1033,9187564047074739167408),(1034,2007219),(1035,136905708314808),(1036,114363102445743),(1037,3481969),(1038,9335124487215729164461),(1039,3383659),(1040,37783396483988588098945098),(1041,2535600816102068336287974356025400),(1042,1040445877024571527),(1043,135797739929686),(1044,3449203),(1045,990902976480952362),(1046,3039553),(1047,833263249520951440),(1048,1715941830799327264),(1049,4612208486565724749856),(1050,255044362147287244147764895758),(1051,72846267097939447437975686),(1052,8781618566818642124935),(1053,132504641339545),(1054,76171514199768713148104873),(1055,1950141655537868850),(1056,170428060852246),(1057,1855553419247812640),(1058,1139547060468711577),(1059,13872496542763753201720),(1060,563012082136899616),(1061,4612113890630705553430),(1062,132506453704913),(1063,2089335797133173826439968242941962),(1064,13872528070708245995576),(1065,3416435),(1066,13892706350),(1067,38690238458670499905339442),(1068,544987235649716256),(1069,37782879894056740824686606),(1070,828762947891413043),(1071,1666400589724663858),(1072,132506453778641),(1073,7626810007715084128178996790558776),(1074,1071985365920039054),(1075,828762948696719399),(1076,968375087236808854),(1077,1112517762566373518),(1078,1071983169514365133),(1079,136349642858551),(1080,563002183982071840),(1081,9150548945242827260056),(1082,1085492869287567520),(1083,16980312217),(1084,1085492868750647503),(1085,21072633898),(1086,14362992845),(1087,74962256293718160435437736),(1088,1884387),(1089,113810192121991),(1090,11806492734450561318944),(1091,113643491664804369251631160),(1092,1085492869287116953),(1093,100949475365900790123339790),(1094,9113623928597871190151),(1095,427872754281480221),(1096,9298240006267967553743),(1097,427872754617024541),(1098,7600486443217647493152),(1099,6774938895399978805198602399047727),(1100,1139544862318485724),(1101,16712130787),(1102,16577749175),(1103,1855553418979311648),(1104,1139536064144818376),(1105,136355885293748),(1106,3505151620221174489110),(1107,16980246688),(1108,3481963),(1109,486447588594647087),(1110,139104060407989),(1111,9335165011363018154126),(1112,1139541563380875469),(1113,9187550532427432263849),(1114,9335169523762295701716),(1115,37783396497488936855379993),(1116,3416427),(1117,1139543212648317098),(1118,8855121769051915493463),(1119,9298244509316563935374),(1120,2535600816102142132265419658395682),(1121,4722848419710847303727),(1122,8781695141208057757735),(1123,10268885134),(1124,8376922398624015532873920360808514),(1125,1134990677102207000),(1126,1062978719843737770),(1127,125358822776992),(1128,132505916866767),(1129,139104395919567),(1130,131953073455153),(1131,131951059410991),(1132,14020088508102268911676),(1133,1026940026482188491),(1134,74357424376962983069401222),(1135,1108003719726309526),(1136,15772303565),(1137,1108003719927357575),(1138,1026942225639629000),(1139,114363102478511),(1140,936862535503896711),(1141,1080963428250878096),(1142,614091106047893552814687387848),(1143,125358889951436),(1144,12685050033),(1145,16510755023),(1146,609135416217665417276770836630),(1147,9187564041575570415776),(1148,136904500256972),(1149,1053941280395296874),(1150,66800936996569902568710295),(1151,4612194984014521827345),(1152,129758144315562),(1153,125359158403287),(1154,76171514222283412347748564),(1156,1116992771535577142),(1157,14497194144),(1158,125908444364895),(1159,117661569695839),(1160,5111783788617578445619955035177160),(1161,14765596832),(1162,16980189344),(1163,139104060383445),(1164,120960843423946),(1165,1053959974374162527),(1166,963883579619401744),(1167,963883581632667694),(1168,1080981572138434655),(1169,8818507533220599029809),(1170,1076455978117480497),(1171,14315123789751940145186),(1172,576493741008093216),(1173,129206576603334),(1174,16980541628),(1175,1121531563521802409),(1176,563016480183746616),(1177,1121531561575596182),(1178,1026919682631098536),(1179,1441220603993653277),(1180,4464634531777025081376),(1182,9187564047074940551344),(1183,125358889861273),(1184,7626978365444732941555844298047513),(1185,623994626362167588914137374928),(1186,9335124487216131858637),(1187,84122707042446),(1188,27918336094),(1189,4722929496601989464156),(1190,15200693646216236204092),(1191,75264709168105747360973009),(1192,1139547061006074068),(1193,14765719705),(1194,70375052902450),(1195,70375052820522),(1196,5132063720829920483788770644697288),(1197,13577744960948678787176),(1198,1071971074416656519),(1200,74357424381469331744735432),(1201,71939572733229025648525512),(1202,136903963369680),(1203,74357424237336549335089320),(1204,15906570445),(1205,810743601982406702),(1206,576524530555273298),(1207,16510755051),(1208,13208413754460270772294),(1210,16510755047),(1212,1121530463808970968),(1213,616568497394432799194505437393),(1214,8634067136076064604364),(1215,7302553858654636807934968194465862),(1216,9187514494833246453960),(1217,1121521666306465952),(1218,614091105974102072920221810888),(1219,427872754281455641),(1221,1121521665501135008),(1222,1040450275608510671),(1223,1121528814205984976),(1225,9076694401208206672007),(1226,11806425144171730042905),(1227,14764630091),(1228,76171219038350535755956428),(1229,1441222253059768345),(1230,9335151511563212128465),(1231,9335151511563212128460),(1233,7707932217884106356745869977944121),(1234,576512432571416605),(1235,9335137998015416795348),(1237,139104060350652),(1238,15680308985535077679152),(1240,1666400589724794962),(1241,36574175471422334782791712),(1242,596759038729620380977033838624),(1243,2744641),(1245,127008090284167),(1246,113811735707783),(1247,1026941675011047577),(1248,120960373629133),(1249,16510705895),(1250,623997044508927692956908462279),(1251,338962116102777616321721872754704551362764),(1252,132505647972497),(1253,16510705871),(1255,9298240006267967496396),(1256,130853696299178),(1257,1139544862318362829),(1258,626472924366164552817562976456),(1259,203426093613138),(1260,1053942371987087403),(1261,15089887040847741206545),(1263,16175128759),(1264,15772475575),(1265,87970997739655),(1267,129206509420686),(1268,68725785362464),(1269,927840490828922958),(1270,38689795660247137419395104),(1271,13429788193594314154028),(1272,1139547061006074073),(1273,113652604392412726822567977),(1276,1085498367919333552),(1277,9076825023191331684505),(1278,132506923581645),(1281,614092617278964055144869986470),(1282,15772475607),(1283,9298244509318174679241),(1284,8412683688093364576391),(1285,1139543212648243401),(1286,15772336333),(1287,135252212498582),(1288,1108012514208301191),(1289,15503646855),(1290,626472924366146514227314466984),(1291,1121523315976560841),(1292,1040450275608289415),(1293,76171514199764864455123160),(1294,9298280544712934490313),(1295,15906521293),(1296,1139543212648366256),(1297,1441222257891803168),(1300,8781546491630270398599),(1301,1139544862318100653),(1303,990911229396148426),(1304,1058466873275498703),(1306,1044962122311327951),(1307,129207180632271),(1308,9187564045425740382425),(1309,1071985919098699950),(1310,76473745677191467822153941),(1311,112443752373287389384835154),(1312,8892402596457726746766),(1313,134705946730703),(1314,120960642048205),(1315,129207784562862),(1316,15089945614031377539106),(1317,76171219038350535755956427),(1318,623997044324487280414646984908),(1319,9335137998015148269772),(1320,1139547061341618381),(1321,1139536064547455136),(1322,4612231002364838346784),(1324,8892402629995650326701),(1326,1071952929991278631),(1327,9076870069634777792678),(1328,13577871061738244931632),(1329,1108004270018969767),(1330,8620303888645783627377463232553007),(1332,576493740873826336),(1333,427872203116322838),(1334,28714054498908068703895574),(1335,70730646882074903283089542),(1336,3367548648892260790728930442054176270729756678),(1337,13825065021),(1338,16510754991),(1339,1040432681274695830),(1340,3505129098374746939414),(1341,130853628919942),(1342,38687655585709916623675414),(1343,170428060852262),(1344,1441222252724199441),(1345,11806425166162566520849),(1346,1040455773166624934),(1348,1071985919098740906),(1349,1666395640982986834),(1350,135255299653752),(1352,1108013615867830422),(1354,75264709168092000244121752),(1355,9076834012796386721935),(1356,13872528072909483999288),(1357,1441220603389673489),(1359,13577744960948678787120),(1361,4612231002364569714717),(1362,75264709154593298808848550),(1364,28715198197040638696038417),(1365,127007553347719),(1366,9335174022963138257056),(1367,299615645461923308780518637593),(1369,9187564047075276095689),(1370,1121531559494811801),(1371,1071985919098724522),(1373,1085496717980590253),(1374,138554572284028),(1375,68725785378858),(1376,96218006102151),(1377,1085492869287575764),(1378,1071952930192801934),(1379,1108013067185733798),(1381,14429905030),(1383,15503646895),(1384,1107986125392363655),(1385,129206509232273),(1386,139104596992181),(1387,11745222672),(1389,9076856557736384053414),(1390,1134986279055695888),(1391,1035927977034801206),(1393,14765260889),(1396,118761215697041),(1397,125358554357905),(1398,1071953480082710663),(1399,1139540463399272636),(1400,1121523865061089449),(1401,1139544862318485692),(1402,9335151512112900833489),(1403,1630362445917470767),(1404,129206576603278),(1405,113813010899089),(1406,1085495067505451184),(1407,9150548930945954291766),(1408,8855378519866314449039),(1409,1117024664621293736),(1410,1116976279464910935),(1411,891813343278465159),(1412,4612208486565456117789),(1413,1121528814004633821),(1414,16510705839),(1415,1080981022584717456),(1416,1108020210857074838),(1417,74357535124984718876623054),(1418,1107986675685294246),(1419,76473561182725833286451372),(1421,1071984816164249742),(1422,1026938926500774048),(1423,8154438261760695328822),(1424,10268893238),(1425,1139540462862237868),(1426,14765654161),(1427,1121525515134116054),(1428,91819959500935),(1429,15503909039),(1430,1612347497450889254),(1431,132507124932784),(1432,9298194954321929101383),(1433,9298276032309361516649),(1435,132505044328583),(1436,1121517268058669258),(1437,135252279746735),(1438,1071957328373407886),(1439,828762948831068310),(1440,1116991675178483832),(1442,1139544861445783740),(1444,20106601897586539520666268628722851846),(1445,138555109974133),(1446,9298276004824792498293),(1447,13208413754460539248710),(1448,1121517268058685642),(1449,113643749955257346237980728),(1452,1121531561172869304),(1453,136905372393647),(1454,4192710258614144095408718211193115768867061794),(1455,1085498367650947248),(1456,21073207351),(1457,1035926881885814886),(1458,1396172513092231215),(1460,1630433370859986986),(1461,9150620988537844391975),(1462,11806492730052850343968),(1463,503638508511075218679651362702857299361826),(1464,91282533493058971835424782),(1465,11807051242930184847408),(1466,16644964481),(1467,13356005721448725102639),(1469,1360113478899441702),(1470,8781474434586323828871),(1471,132506923425927),(1474,14497218713),(1476,9335174030111306186969),(1477,16980582553),(1478,14497218653),(1479,1121528813669023904),(1480,1071952928111468587),(1484,70375052902455),(1488,15975601026243404103727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394477,get4 s2394477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc33c820d1365 0x83433c457d8b5a 0x1e260c6816e8dcb 0x94a3dac04d128d) (w 0x15340fa45898b12 0xc26253830883eb 0x157e164849f0abd 0x241e06180c509a9)) (q (w 0x9b249dc18b0f25 0x24ec32c494792b2 0x5643fb493b8d16 0x251a3fbc6051176) (w 0x28a18dc2670636 0x1812051c76d0b5e 0x18ea4acc8bb02b2 0x257e13582630a9a))) (q (q (w 0x219a4b9c1d1047d 0xcec2c5486783f2 0x25de1cb8a188b17 0xa3420f89cb07cd) (w 0x262608484fb0946 0xf3c34e89870d01 0x85c0fb80030356 0x2624394808b03f2)) (q (w 0x25de27d810912ee 0x261e27d8b110a4d 0xf6201dc2410075 0xec1e289d5063a) (w 0x23e44c38213000a 0x283c07f89cb0292 0x22c44180bb034a 0x1d0a01dc4fb0fea)))) (q (q (q (w 0x1cdc11f85410ad2 0x1b8439d87330d46 0x3841fe80df07f6 0x1264492887d0076) (w 0x1fd417589770082 0x220c05d84fb1396 0x1524494403b8116 0x48421389208293)) (q (w 0x7e4067802712de 0x4dc0f885631236 0x6c40dc813d0276 0x5242c485b30356) (w 0x198c118818b04a6 0x1c0438c869d0d72 0x1a0405680bb0e2a 0x39446380ab079e))) (q (q (w 0x15245078a970006 0x22c4bb84fb0012 0x1dba013c03b123e 0x2b44013403b8176) (w 0x2992013c4fb0116 0x16c42da87eb02a2 0x152411e846904a6 0x25a45774121831a)) (q (w 0x546561826d1222 0xe5c1bf8023141d 0x9e27d80270122 0x7dc3b981ab0661) (w 0x162412980e50b5e 0x23e20d2c13d0a92 0x194c46345418586 0x2abc0a486810356))))) (q (q (q (q (w 0x128424a89231242 0xf3c38f803b0116 0x231c3404569804e 0x12a40cc8053155e) (w 0x16261e787191242 0x126c48f89230349 0x2cc2b4891b0b12 0x1c7c34e87190462)) (q (w 0x9c2a78003079e 0x15a601d891d0116 0xf3c34e80b3111d 0x7dc0fc81ab0006) (w 0x22c2b481090e52 0x10222b4c03b123a 0x10ac105851706c6 0x4dc2b1884f019e))) (q (q (w 0x1d843b282270276 0x16cc0d881b90ee6 0x62c54081490b5e 0x6e605982310a92) (w 0x4d4215c7811501 0x14c0c08183030a 0x8c40dc891f0206 0x1c0435c87190d3a)) (q (w 0xc1e7871f0e2a 0x247401380090a92 0x15a427f854d0076 0x1a2c557874c8ad3) (w 0x19d22c4c74f0e8a 0x8c435586a9155e 0x6962c481a5101a 0x194e00189230932)))) (q (q (q (w 0x2aba394caaf0dcd 0x1ba4371867b1246 0x153c24c86530dce 0x9c507802313ce) (w 0x220c05688c70076 0x22c2b480550006 0x194e2b487f51426 0x1b9e3ab8aaf0d21)) (q (w 0x19c435582310855 0x6e433a47818a92 0x19fc33b86850cb2 0x213e09e8781155e) (w 0x1d4c35481b90cdd 0x213c365870d0e72 0x203409e842a8373 0x15240dc866b0d4a))) (q (q (w 0x1b8c394867a8373 0x23542c481b90dd2 0x72c0e881ec8373 0x245c4968161047e) (w 0x8c1d7835312be 0xc841da830707b2 0x291c0dc8b3707d6 0x231c01d80270012)) (q (w 0x1540018883015a 0x13fc44e854d0116 0x13ca004c5690ca6 0x22440d480d9047e) (w 0x2b1443282c907d6 0x227400481030302 0x15a402a86530a9a 0x2202004c0270076)))))) (q (q (q (q (q (w 0x127c4f38a3b051a 0xd8c31041b98592 0x129c43241cb86ba 0x28221aec10300ae) (w 0x23bc010837f067e 0xf5c1db830286c7 0xe0402a888306fe 0x2404885010516)) (q (w 0x2442808ad08703 0x12a43d3800887d7 0x10ae004838107d6 0x21a2279c4630011) (w 0x202413d4569843e 0x9ee2a4868b0d22 0x215c2c4c88f0d59 0x9ec34446538a92))) (q (q (w 0x1e0213dc653041a 0x19c417e86e90316 0x19cc02182ec85fb 0x2952176c7510e42) (w 0x2952176c2ed0466 0x21c2329c6eb101e 0xbb43a2874b027a 0x6ac3ef81f90ca6)) (q (w 0x294423382fd04f6 0x3840d18363088a 0xe0c1ca856901ba 0xdfc1d980ad07ae) (w 0x8c46380ab066e 0x2a5c07280ff11c6 0x13cc0488027141e 0x14042158a750076)))) (q (q (q (w 0x14840fa40ff8012 0xf9c20f841b092e 0x3fc0848a19051e 0x3fe00480910a02) (w 0x16440b980e5141d 0x108c02187a50c3a 0x1ccc39d86690e2e 0xe04013873f0dc2)) (q (w 0x140404883eb11aa 0x5220fac03b0012 0x10c56e41499012 0x194c240851502e6) (w 0x16cc3b285af0ed2 0x9ee46a854904aa 0x1c7c37480430f9d 0x1f7c0fc827b0ce2))) (q (q (w 0xe0c05681490356 0x2a5c1bf80e50156 0x99c1678619141e 0x23540fa836304c2) (w 0x9c01d838107d6 0x24280809101fe 0x2428080ff12de 0x3640dd81f28077)) (q (w 0xe544b784470a42 0x42450c828f15b6 0x140404880ff0076 0x145a004c0270012) (w 0x1d843b284051692 0xc5418b85af0b66 0x108c0cc89ed0c6a 0x217a013c20d0a92))))) (q (q (q (q (w 0x2024198403b905a 0x42605985c081ff 0x129c0a4c05914f5 0x7d6404883283e7) (w 0x1524211820d13d9 0xc563e583d884f7 0xc5e12886350651 0x123c06e816108dd)) (q (w 0xf14165833f12a2 0xcc601682b88653 0x25821b1c39700c9 0x8340fa4381867e) (w 0xafc40d895a83eb 0x20843b582bb0c72 0x108c23485490706 0x2d2c2348616883f))) (q (q (w 0x108c2a487370e86 0x584451892c8857 0x5861e289f101ba 0x27c40b08a31091d) (w 0x6920b0c87d078a 0x1fd4491875f014a 0x2e405685490a9e 0xc1ec87d10176)) (q (w 0xf143f08161119e 0x19642db8a80834b 0x17ac557861d0cea 0x15340a485490eb2) (w 0x2b40048003034a 0x1f8446780bb0172 0xf140b083d90616 0x157a0a4c0090b5a)))) (q (q (q (w 0x233c0a481a5814e 0xf143f0800902c2 0x111e0048aca8293 0x2436881490b7d) (w 0xbec1a04149888e 0x13ec0208a3d07b2 0x111c43e814911f2 0xd020a4c3c50fc2)) (q (w 0x1a0217dc26705c2 0xf3c340446f955e 0x123e1e7871e8903 0x2448744f38e5a) (w 0x524565890e8a43 0x24fc10f41498012 0x1b0c06a80d1037a 0x136420f455f8012))) (q (q (w 0x16fc36885c30b5a 0x2244004854d0f7e 0x21f42af88810292 0x7dc043821e883f) (w 0x34406380cb037a 0x2c14411421f81aa 0x1b442e185ad0dca 0x2e43df85bf0f62)) (q (w 0x107c1ec83dd0616 0x22040a488910012 0xf940e586c6883f 0x136423485330846) (w 0x1ec436885c30b5a 0x242a487bf0b7e 0xeec44081491122 0x72e0048acb083e))))))) (q (q (q (q (q (q (w 0xf3c38c846f0e3d 0x2b2c0e58520883f 0x48427141cb8012 0x35406886b1015a) (w 0x1fd447c898301a6 0x170c1f286c310fa 0x1efc2df85ad1396 0x72c27d81490012)) (q (w 0x18fc40f8b768243 0x1fd4358823d11b2 0x17041f289cb0b86 0x1efc2df85c30b5a) (w 0x484237c3bb1396 0x72c27d81490012 0x1484090c0091596 0xcfc4e282948a67))) (q (q (w 0xe5c46e806506fe 0x13ec0908533011e 0x48600481490396 0x5263a5880d14a9) (w 0x251a0e5c549062d 0x292a14ac38f072a 0x18f218bc63b07f2 0xa52299c99907f2)) (q (w 0xa5624c8321072e 0xa5c2afc0a7060d 0x241e288d107be 0x15a609084990642) (w 0xb2418b82b31495 0x22fa2f5c499057e 0x1eac4368533014e 0x12642b480410bd6)))) (q (q (q (w 0x1eac0d281210642 0xc8400480410bd6 0x118c2b481210932 0xfec26040098242) (w 0x24290412187f2 0x1a7426c88b68013 0xf3c390871f0d02 0x69605680b90006)) (q (w 0x6940018389091d 0x69605c80030902 0x87a004c4470011 0x334542446389fe) (w 0x27c2240c28914c6 0x123e1cb88ef05ca 0x7a4293453387ba 0x263425184ff0252))) (q (q (w 0x111e223852083d3 0x111a080c1310201 0x106a004c0090c12 0x20c429a413181ca) (w 0xcdc26944478a92 0x23bc28a88e10c62 0xb2a269c5490706 0x25a419445219382)) (q (w 0x4d4480432992a2 0x15a616e89691056 0x9b4313883f0f41 0x13640da856910be) (w 0x6d401d85e68ad3 0xdd450f403b8402 0x182627c88ef13e2 0x187a194c84d0651))))) (q (q (q (q (w 0x10ac39d46178402 0x66401d442b8e66 0x18e6281854e8077 0x23ba31dc2c511dd) (w 0x180c476863d88fa 0x127c46883950c76 0xe5439f826c8c77 0x2dac3fe46b1872e)) (q (w 0x1d5c35586e9047a 0x117a363c0090a92 0xe0c49f85150406 0x8f446c46e38a92) (w 0x24ac50385ea8dcb 0x5243a445eb8552 0x168c07782ec8e53 0x1b5a176c0bb015a))) (q (q (w 0x1bfc37c866110b6 0x10c05d80ad0012 0x2437786610dae 0xbb432945a38176) (w 0xbf42d1886f0e52 0x126c24b80bb015a 0xe0c4778a510a9e 0xbb625583df0732)) (q (w 0x484222849b0345 0xbb406d80df07f6 0x23fa176c3df0176 0x1bbc37c86610626) (w 0x24e2222c6fb0dfe 0x1d7e056848d038e 0x168a0c7c043031d 0x63c3a94761836a)))) (q (q (q (w 0x1d5c3a786710dd2 0x13642c4418f8e3e 0x1d940c785150ec2 0x168c43782550b66) (w 0x2ec46a80ad0a92 0x72a0c7c3990706 0x2b43af88870ece 0x224c35545898176)) (q (w 0x21bc39485890b47 0x2ec0568009088a 0xe0c0c784a50ec3 0x8c4014418f8732) (w 0x1be433086d70086 0x1d4a3b3c6ef0d32 0x106c21085170962 0x1d9440d8a7f01ca))) (q (q (w 0x16bc2d985b50fae 0x23543b3886f04aa 0x2b400485490952 0x9ea254c3e70176) (w 0x198433e81990626 0x1bec37786fd0dee 0x12c605d80ad0012 0x1d9e05688930d51)) (q (w 0x1da605688930d49 0x1d943b488870b45 0x21bc3b381cb0b66 0xdcc25484a50962) (w 0x63c45a8467143e 0xe641c188ef0a9e 0x63e05d80ad071e 0x1d9428a87e11695)))))) (q (q (q (q (q (w 0x19a426386350b66 0x36c06f873b0e7e 0x1524176818f01c2 0x2ec05683830012) (w 0x6644d6418f87be 0x172c56e85b50626 0xbb62a4893904a2 0x278a254c0b30cb1)) (q (w 0x18f44da4769811a 0x18f61c184950242 0x2b43b5c5890291 0x1e061c1854f093a) (w 0x1ff61c787e1059d 0xf7c056863d0f01 0x168e2d186fc8f03 0xf7c05687fd0f02))) (q (q (w 0x241cc818f02a6 0x18243068760831f 0xe0c1658269143e 0xdd41ef84fd0732) (w 0x18f43b5460d831e 0x238435880ad0706 0x13f41c7860d0ffa 0x63c1ef815306ea)) (q (w 0x1bba0c7c0090732 0x24e2306c009163e 0x2d2c351823d0162 0xe0c3e3863d8e86) (w 0xe6422f8203078a 0x1d861c783c30d62 0x54a0c7c18f0c1a 0x2a8a3b5c009170a)))) (q (q (q (w 0x13743e04781815a 0x10b428a88510966 0x27b43b2881b085e 0x2a0c18985b30b6a) (w 0x1d0433987210332 0x1e043a886d30e22 0x2ec05685490ebe 0x11a4071833c89bb)) (q (w 0x1fbc22385930bb2 0x17661f885090846 0x17623afc5491531 0xc4c02f45d98e16) (w 0x19d435381991506 0x1aa4356869d0cb6 0x1fbe0c783d88f83 0x14242e587a515b9))) (q (q (w 0x2ec05682ed088e 0x207e052837c85db 0x8f441980ad07c1 0x9b43a186a31696) (w 0x1fbc1dd83c30782 0x63c3f9818f0ed6 0x24342b6879c831f 0x664557476b831e)) (q (w 0x1fbe1e787208f3b 0xf643b582670ef1 0x1dae0c7890d0ada 0x1d41e788950ddd) (w 0xf7c49f80ad02a6 0x2834486800907b2 0x63c486856d0ed6 0x2c405a865a831f))))) (q (q (q (q (w 0x2e40a989368ed7 0x29ea3bcc009015a 0x129c02c88190516 0x3cc03d8a7c9043) (w 0x1a1c3348199004e 0x152405680b90176 0x9e00486f507da 0x1a32079c4a90ce9)) (q (w 0x196a254c66f016a 0x208e56e86731612 0xa2e145808d06f5 0x2c22249c0d30925) (w 0x1bd43a1886f1696 0x15b405680b90d46 0x1fcc1ec83e10776 0x29c181482b8012))) (q (q (w 0xf7c1dc83731063 0x20ac0c788db0f8e 0x68c57e873a86e7 0x1cdc41083e5004e) (w 0x37c06d835b05d6 0xfdc1fc8a350e66 0xf7c31e87fd0176 0x1bd434382030ec2)) (q (w 0xe0c1cc83730e7e 0xdce0c780091056 0x1ad43d8861f0f7d 0x2e400481531556) (w 0x63c2b6837307be 0x1d8600483730c72 0x1aac3d8c07f14d5 0x1cb437e868f0f8f)))) (q (q (q (w 0x15b41ef80b90ec2 0xbf23b0c3730012 0x2ec0a987290b12 0xe0c00480ad0172) (w 0xbf449f887285fb 0x128c24f84a710fa 0xdcc0c787610932 0xa3428142fd9056)) (q (w 0x153c11f830701aa 0x150c24c8487014e 0x28dc48b8353133e 0xf7c05c83af04ce) (w 0x63c00482fd078a 0x1b0a17ec82b06e6 0x9ac1d780b90f22 0xdcc0c7882b05fa))) (q (q (w 0x31c0688a02831f 0x1ba45b58a6c81a3 0x185217ec0090dfa 0x123429b43738332) (w 0x19c21d7c755038e 0x8f401845899046 0xd6c41386a50e96 0x1ca61d9837a8c2b)) (q (w 0x1d861ca82ab014a 0xdec4358287018d 0x29405383950766 0x108c3d285ce8ffb) (w 0x1fac41183af041e 0x9542da881b0b62 0x1e0c36345cf8a92 0x1ff446a85cf0dd2)))))))) (q (q (q (q (q (q (q (w 0x1d844a1854f0c2a 0x2ec05687f304ca 0xeec00480b902a6 0x63c1ca83d90f5a) (w 0x1b1e02188348c2b 0xecc53d828706f5 0x28ea143c395014e 0x18542a783e9076a)) (q (w 0x18560c7839507b2 0x185213dc19904f5 0xe541ec80a5050e 0x3342494287831e) (w 0xe5414383e08927 0x1fbc3974287831e 0x69614381a48c2b 0x1d8634f83cf0d39))) (q (q (w 0x1bbc3408aa90e25 0x16d440d84b30626 0x248407281990c6a 0x119c23d84550832) (w 0xd044f8897d0a06 0x98c13085490a9e 0x54c05d891d015a 0xacc1e280090172)) (q (w 0x63c0d287f30552 0x1b8c30641a5850e 0x1d941f0826504c2 0x1d8411e87630c8a) (w 0x13640d2818f0776 0x6941ef828709e6 0x69448a82870c2a 0x172c58441a5831e)))) (q (q (q (w 0x1a92143c0ad0d3a 0x20cc11e880f0d8e 0x2ec056882309b2 0x1a644848b0888ab) (w 0x1152306c0ad0012 0x1e92322c49b092e 0x16d4284848d1036 0x8f43bc84dd1066)) (q (w 0xa1c30686450f82 0x2b400481531046 0x1b1c3a5460d8176 0x1bfc24d84970dd6) (w 0x49c01646458012 0x106c1bf82b9003e 0x27b43a58421050a 0x1d540cc83130b9e))) (q (q (w 0xf9c30687210c8a 0x208c22f854d0a92 0x2b41dd800902a6 0xe543f983d90176) (w 0x49e0c781a50f52 0x1e92142c455050d 0xebc14287211666 0x16c42da87eb1036)) (q (w 0x128425888d504aa 0x208c093849d092a 0x2b400481530a92 0x1fcc1ec83bb0176) (w 0x63c0d287a9072a 0x1d243c18834824f 0x2b424d84970dd2 0x2ec33880090dfa))))) (q (q (q (q (w 0x109c24e8748850b 0x23643d285f50e9e 0x206c29c82850ea6 0x16d426f84e10fd6) (w 0x8f43bc88330b62 0x1c3c3ab86710d56 0xeec093871f0d9e 0x15241ca87f307b2)) (q (w 0x63c3d481530536 0x2ec0568009034a 0x1d8c1c18b8c824f 0x1de42d887eb14aa) (w 0x1ea40a98615047a 0x13cc0568009031e 0x1c9a142c1270ec2 0x135c4cf849d083e))) (q (q (w 0x16cc3b28515110e 0x152449081990c6a 0xa1e279800902a6 0xe0c143849512f9) (w 0x247414283c50fe6 0x98405680bb024e 0x6940c787a904c6 0x2c44048a54824f)) (q (w 0x117c27987610c2a 0x244c1c18395078a 0x1ea40a9812707c2 0xf62093c18f0012) (w 0xc1c054837b0762 0x49c13f83950602 0x23f41ec40a9831e 0x2a42a688df06f2)))) (q (q (q (w 0x63c093827f072a 0x2a60c7839507c2 0x71c34f879d0d49 0x8f432d80ad047a) (w 0x66437341a58176 0x1ee213fc74b0eaa 0x18e4093818f0502 0xc2142c0a90012)) (q (w 0x2e40a980ad034a 0x9fc39740318012 0x2ec05688230062 0xc600480b902a6) (w 0xaa40d2c0a70efd 0xa141ec826504c6 0x1f6a13fc127031e 0x1fc17e428580fe))) (q (q (w 0x54c39686fd0d1e 0xc422f42878012 0x522018c0b90776 0xf641c18149910e) (w 0x1d9424c88630062 0x240a982550b66 0x2ec49282870a92 0x9fc25184a705d6)) (q (w 0x2a405680b9024e 0x5860b087f28063 0x49c13f84990062 0xf142f540318152) (w 0x99413181df0f56 0xc40548127031e 0x10640a483ae84ff 0x16cc07287eb0eca)))))) (q (q (q (q (q (w 0x194c12a87cf0b62 0xf9c3b588d51046 0x24ac40c803d009e 0xe0c15982a90efe) (w 0x63c13282630a92 0xc41f0827f024e 0x1f1c37e41498776 0x240a981490e5a)) (q (w 0xc41ef845f0152 0x49c1da83028293 0xc41f082a91226 0x1542374287831e) (w 0x15342518913050e 0xc4093818f0292 0x584093403184fe 0xc2054c27f0152))) (q (q (w 0xc60c780a90f52 0x2437883cf0ddd 0x1a041e786828153 0x36c10e8816824f) (w 0x294548414981c2 0xf140a483ad0ada 0x58600480b907a6 0x1bbc33087a50df5)) (q (w 0x17d40758aa8831f 0x1ae438c871301d7 0x1fac18985390e02 0x13842d881990eea) (w 0x20cc128892109be 0x7fc14d8a1d0876 0x1854054856d047a 0x10840b08761123a)))) (q (q (q (w 0x242a48149075a 0xf4c1dd80bb015a 0x5861e280b908be 0x1ae42d580eb0e31) (w 0x1d2075c1990e02 0x2acc49080eb079e 0x16c43f5853908ce 0x20cc12884df09c2)) (q (w 0x15b411e81ff0536 0x1d8448e86150152 0x153427c84f7121a 0xeec22f83c502c2) (w 0xc428280090a92 0x3ae05d80b9015a 0x2a400487b100e9 0x9fe3b0812702c3))) (q (q (w 0x2e401880eb12ca 0x2444155883081d7 0x272c52684a3075a 0xf0c1e080090292) (w 0x2e401883d3078a 0xa1e1da80eb0a9e 0x14f214dc1211499 0x3ac143854d014e)) (q (w 0xa160568284850f 0x10d420b81231079 0x15041a041238ff2 0x3ac05c80090292) (w 0xa1c1ec83a112ca 0xf9430042fd8062 0x1b5411e81ff08d2 0x1cdc3f087330e76))))) (q (q (q (q (w 0x1bd435186870242 0x150407080db01be 0x153427b83410576 0x2b4004854905fa) (w 0xe844b280eb0172 0xbf6018828707b2 0xe8417e82c90681 0x3ac143896507b2)) (q (w 0x24342b640eb8062 0xf841d3839707be 0x15b2143c03101d6 0xe9c1ef80090292) (w 0xc407583e10756 0x13dc1da89628293 0xf7c14381490a9a 0x3ac1f083a7072e))) (q (q (w 0x4bc01740318062 0x2243d787b3013a 0x27601883d107aa 0x3ae018830b04f5) (w 0x4be01883d10e51 0xc2c0cc805f1505 0x9f428b405f8062 0x16cc3eb876514fe)) (q (w 0x254a0a4c5490b5e 0x253c2a3427b8732 0x2442684e7152a 0x3ac3a2427d8062) (w 0x27b4599805f0e9e 0xc418585490332 0x2d4004809302a6 0x23bc21586b08127)))) (q (q (q (w 0xc641858383071e 0xc419083e70252 0xc418585c681d7 0xa1e47787c48253) (w 0x7fc17ec23d0ce9 0x18742db863504a6 0xc418585490ad6 0xcfc29043018332)) (q (w 0xf541d8c84d0607 0x1ec2b2441b8062 0x47c3ee806100f2 0x17f42188117032a) (w 0x144c1df85bd0b8a 0x12341d7838d0716 0x1fac3b2857509ba 0x1de42d885b30b6a))) (q (q (w 0x1ce435481c70d1a 0x1bec3a986cb0e1a 0xc2c2a4841b0e3a 0x2405c8153015a) (w 0x19ba030c03107fe 0xf5405d80610762 0xe0442640618062 0x1e601883d7065a)) (q (w 0x2c242d783bf1191 0x1de41f2838d0716 0x1a343a384dd091a 0x1d4c38687390d52) (w 0x2b41ad806100f2 0x18600480b902a6 0xf5403083b10e99 0x31c20b40618062))))))) (q (q (q (q (q (q (w 0xcf41f287331376 0xe3412f864d0bb6 0x18f41de83bf0b5e 0x1a8c3438b090ef2) (w 0x1cfc39b873b1696 0x1841f683f90e0e 0x2e41eb815307ce 0xd6c0188009015a)) (q (w 0xcb42b6887480c3 0x2cc58440798062 0x2bac354866f00f7 0x47e01883bb0782) (w 0x2bac25481c714a9 0xf741c18399071e 0x1d4c100848d023e 0xc400480790df6))) (q (q (w 0x1ec351425f80c2 0x2d4320407b8776 0xf7413d83830d0e 0xccc5a5866900f6) (w 0x37c39f873b098e 0x18412f80e101b6 0x207a030c0310012 0x213403c88ef067e)) (q (w 0x1843a18755064e 0x20b43bc40618062 0x1d1c354848d1516 0xcfc42687530e9a) (w 0xc41ea8521066e 0x148212fc06109fa 0x47c19ec3dd06ea 0x1bec3a98201091a)))) (q (q (q (w 0xc4004825f00f2 0xf04181407980c2 0xc403c8755109a 0x2a2c416825480f3) (w 0x14843438337016a 0x614334807b04f6 0x2d2c39984c70666 0x1cdc3a1873b165e)) (q (w 0x1e407080db01be 0x1524030854d09fa 0xde2030c0310012 0xef42ec4079854e) (w 0x1d8c216847108d2 0x2b43af878105da 0x2ec05c87c1047a 0xc04338407b8956))) (q (q (w 0x2b4222807b0e9e 0x16c43f585af0c9a 0x16d440d85b30eca 0x240a987c10ef2) (w 0xd6c25580bb0172 0x1fac1ed407b80c2 0x152426c85150c66 0x17c347425f88d2)) (q (w 0x240a9825f0ce2 0x17c26c874e85db 0x1dac3e085891612 0xa9c4fd845f02a6) (w 0xb8c1e0856d15d6 0x12ac01880090776 0x2b8c12f430380c2 0x1be401d866c84bf))))) (q (q (q (q (w 0x9ec0a9403b8012 0x97c01d43758012 0x2cc47f403b86ea 0xec3a786710d56) (w 0x148419b833f15d6 0x1ec018830b0606 0x4c4049403b80c2 0x27ec03b845f0fba)) (q (w 0x1e8433980b31012 0x2bac35682af054e 0xc417183c10ada 0x1c2098c0090dfe) (w 0x17142b381ad0472 0x1424259846d08d6 0x16d44f6881b085e 0xe340cc838b0b62))) (q (q (w 0x1a4433984dd1506 0x2b405c80bb0d5a 0x12ac018830b0a92 0x1d0438886d30ea2) (w 0x1c600486ff0402 0x1dcc25280ff0dd5 0x2a0c04985af0292 0xe0c1c78aeb0ce6)) (q (w 0xc413d83dd0d22 0x4c43ab82010ea2 0xf9c00486ff036a 0x18401d875700e2) (w 0x24c3b585888077 0x4bc044845f02a6 0xf042b68aeb054e 0xcf401880090776)))) (q (q (q (w 0x184018807b0127 0x24a03dc03b09fa 0x13f4030803100e2 0xee03d87570076) (w 0xcd405d87690d85 0x12ac01d826504d2 0xca201dc03100c2 0x1f84290833f091e)) (q (w 0xee018803b078a 0x16fa030c7c30061 0x9b4477833f0516 0xc418e83210632) (w 0xdf405288ce80e3 0xc6413688ef067e 0x1a03dc031063a 0x1efc2e1867900be))) (q (q (w 0x24075828b02a6 0xcfc13d80710646 0xc418e831904da 0xa1a038c03b00c2) (w 0x1c4304837b014a 0x9b419f83b905f2 0xc7418c806100f6 0x29ba030c0310076)) (q (w 0x1b8402c80ab011a 0x1ccc1f280270252 0x1cdc39d8669146a 0xfdc1fc873f0dea) (w 0xbac190832300c2 0xd6c01880090076 0xf143f6856c804f 0x13e41cb80650062)))))) (q (q (q (q (q (w 0xf7427c881e8077 0x1962030c3970076 0x2941ee40719096 0x1ee013803b072e) (w 0x1ec1bf840f0a9d 0x1944268911120a 0xc43f68061067e 0x186013839709f2)) (q (w 0x8744dd84430a55 0x76411f80d701a6 0x27541728aef0a7e 0x18413e807b0f42) (w 0xe5c032803b04f6 0xc4004802709f2 0x18611e8372804f 0x21345758921123a))) (q (q (w 0x1d8448d890d0c2a 0xc41dd80270616 0x9b203dc3c1078a 0x18435140938e76) (w 0x18639b86690e86 0xc8c18e80930f86 0xf141e0807b0642 0xc418583bb05c6)) (q (w 0xf7405c827e81a7 0xc44268521069a 0x3ae013890d01a6 0x1d401386170151) (w 0x4a601384f30012 0x16d440d817d0965 0x24745878a830332 0x2e405d812710de)))) (q (q (q (w 0x2484054830b0a92 0xc4094861501d6 0x58a075c0d3004e 0x148407583dd069a) (w 0x34c0138031121a 0xc8410086fa81d7 0x187c094c0090062 0x9c39582eb1006)) (q (w 0xc8400486fb0ea6 0xd9a098c03101d6 0x4c44cf812909ae 0x2439587530df6) (w 0xc8418c80d3004e 0x1d2094c03101d6 0x80400480270c3e 0x19d405983008263))) (q (q (w 0x21bc02f41498cb2 0x2bfc17686f882fb 0xc8c01380090262 0x6b6094803101d6) (w 0x2e409886f5137d 0x3ac18c8009035a 0x1a3a098c0d30062 0x2437e812902fa)) (q (w 0xc8c09886710e9e 0x1e420bec03101d6 0x1b440be81ad8172 0x29e2098c0eb0262) (w 0x19cc0948199016a 0x1fc07580310646 0x4c437f802700ea 0x6b409886910012))))) (q (q (q (q (w 0x4c607581310f7e 0x145433e83651081 0x168c00485490ae2 0x16bc2d987d70eca) (w 0x2e40a981cb00ea 0x135c1a983dd015a 0x4c43f0899f0fa2 0xc6419083230252)) (q (w 0xc400480d301d6 0x1fc45240d3804e 0x2437d868d038e 0x52434540eb815a) (w 0x6640da82848253 0x1d4094807f00e2 0x1c60568009004e 0x1c437c88ff0cc1))) (q (q (w 0x2b4018830b0012 0x1a443d886ac80e3 0x1d407580710dfe 0xc8c1908009004e) (w 0x17e0ff805e80e3 0xf3c09381610d39 0x9e004802700ea 0xc2075c7c31305)) (q (w 0x3aa038c02700e2 0xc419080d30e76 0xfe410e852c81d7 0x4a607080db07fa) (w 0x241e883c10fa2 0x4c6013803101a6 0x19a43a1805f0d0d 0x4c44c186f50e6e)))) (q (q (q (w 0x9c191807101d6 0x17e06980310012 0x2752038c1610ec1 0xc418c8321063a) (w 0x9c1e280d30fc2 0x1ec1ee402780be 0x9c05c80d30756 0x3ac03088ce80bf)) (q (w 0xeec1e2805f0646 0x9c05c83ab07ba 0x9e018830b01a6 0x1d4c3aa848d023d) (w 0x17e01883c1109a 0xa9c1e883b306f1 0x322030c0310ada 0xfa4097845d011a))) (q (q (w 0xa9c01380610a9a 0x206c53080310ada 0x72c2c485b50332 0x1524575805f0ed6) (w 0x117c1dd80310616 0x17e1e0800902a6 0x2d2c35180b103e9 0x1c402f873f0e86)) (q (w 0x187a02fc45f0776 0x185403a84f30406 0x1c2030c0090152 0xee22f805f0076) (w 0x15a202fca05004d 0xf5c40f833f066e 0x135203dc0270062 0x1dd40da8a7f0802))))))))) (q (q (q (q (q (q (q (q (w 0x1d2433886ab0ea6 0x213402f84b100f6 0xc2c40f8337067e 0xf5c05d80610076) (w 0x16bc32687d70062 0x2b42a4823304a2 0x242203dc00902a6 0x117423384470ff6)) (q (w 0x15341f48871026a 0x9442d7877300f6 0x18401385490466 0x1ee056800902a6) (w 0x2a637f88930d59 0x240a980ad00f6 0x4d443880a880f7 0x2bac17289010ed6))) (q (q (w 0xf741c788ef0eba 0xec013803100f6 0x186004815300c2 0x6d4056888f0d45) (w 0x18f203dc0090dea 0x1cfc03d83dd0706 0xec004815300c2 0x2b4447867480c3)) (q (w 0x9c0a984d307ba 0x6d434784d90d0e 0x49c34880090cfa 0x542030c03b00c2) (w 0x207c02f8241067e 0xe5c27c83dd0fda 0x1c6038805f8062 0x243435884f90a45)))) (q (q (q (w 0xff4134826b07f2 0x1c4093407b8a0a 0xec030807b00be 0x15414689e68077) (w 0x127c4e788810926 0xec1908319004e 0x17e13d803b8062 0xdec1ab801d01a9)) (q (w 0x22446383b3013a 0x17e01d805f0732 0x26c05081d306ad 0x15b415886bb010a) (w 0xc4506893f07ba 0x243401d80b9004e 0x2402f8075079e 0xc843c8849280bf))) (q (q (w 0xec05c805f093e 0xc201dc0270062 0x240202fc03b0a66 0x544172837702b2) (w 0x1e8447a82cf066a 0x2ec0188b0f091e 0x9c1e287e100be 0x270c05288810076)) (q (w 0xf143f0805f12de 0x8fa030c03b004e 0x11ec3fb84f10336 0x9c01d88990d2a) (w 0x119409a887a80e3 0x72c2d783b70ee6 0x2ec05680270ece 0xdec01d83c500e2))))) (q (q (q (q (w 0x1c42588335054e 0x13f405d8031091e 0x54c2a683e91162 0x184052800909f2) (w 0x9c1e287e100be 0xf72004c27f0076 0x2e413d8845164e 0xec1e287e10012)) (q (w 0x6040dc4009804e 0x36406a80230352 0x24b4053823f13ce 0x1f4451b8a4307ba) (w 0xb241e2881d0fc2 0x2424f83210646 0x2601880270076 0x1db2013c76b01e5))) (q (q (w 0x15443aa40318012 0x154c3a9403b8aae 0xb8c32e405f8aa2 0xb8c173898480c3) (w 0xb7c230806080e3 0x1ee2208af080c3 0x1e9204ec0650b51 0xcbc57440a98846)) (q (w 0x3ae2ac871e81a7 0x3ce23d849513f1 0x93a08fc2070ac1 0xe543e54127831a) (w 0x4c60a98254825f 0x5262aa85590ead 0x1bea0a8c5551579 0x1820b0c74701de)))) (q (q (q (w 0x2ec1f04061892a 0x11ec577417d865e 0x1c7a0d6c7f10337 0x241b541c78b96) (w 0x766004836e8397 0xdb20fac00906e1 0x2417742038012 0x90600482f68473)) (q (w 0x24c212fc0091015 0x242dc427b8012 0x9fe004877084fb 0x161a142c0090c85) (w 0x2432842878012 0xb8e00489488517 0x152a176c0090ca9 0x2400742ef8012))) (q (q (w 0xbde0048956801f 0x27a201cc0090071 0x2455f42f98012 0x90e00482428603) (w 0x2692181c00912d9 0x243bb43198012 0xcbe004894a8653 0x255219ec0090c9d)) (q (w 0x2442c43658012 0xdae00488c286cf 0x192a1b6c0091091 0x242f8436f8012) (w 0x56e004815a86e3 0x181a039c00900e5 0x241af43738012 0xdd6004840286bf)))))) (q (q (q (q (q (w 0x13d21bbc0091731 0x2435743798012 0xebe00486dc8703 0x19921d8c0090915) (w 0x2403743cf8012 0x506004814080df 0x28a1edc0090f09 0x263c4b140098012)) (q (w 0x2e2426440a385ce 0x7621f4c84d1586 0x155439744018bc6 0x1d2c30881ca8807) (w 0x4842a0440f9662 0xe5c24c8321057e 0x106e2aa86fe882f 0x1d2a20fc5550d21))) (q (q (w 0x15543a144278aaa 0x1d4440480288857 0x1c8402186728863 0x174412044458aaa) (w 0x1554390444784ea 0x117e2aa875088ab 0xae214cc2990661 0x15b2198c01d002a)) (q (w 0x99c4e34461943a 0x15340328ac307b2 0xf62235c4950932 0x28e4296446f8ada) (w 0x123616186028917 0x163a258c1d50439 0x122401c44d3864e 0xcd2244c1f9030a)))) (q (q (q (w 0xf8226ec54512d2 0x24431544df900e 0x5be08a816e8123 0x2962270c4971279) (w 0x139c4bc44f1890e 0x263c0af84e089e7 0x360b7800c82bf 0x5be2db8591053d)) (q (w 0x33c0fd822d049d 0x3b409b813b0ac6 0x16440b9817101ce 0xd5c04d40ed8b6e) (w 0xb94480429f87ba 0xd5e09e82f685cb 0x13d615682a91255 0x57a28bc4a50d91))) (q (q (w 0x28e44bc45218642 0x15040a44533886a 0x36401f45398856 0x13dc41781a30a4a) (w 0x239c21a852109c2 0xf4c174853912c6 0x23e419383a7072e 0x54424c842b0292)) (q (w 0x77c16f80a2807f 0xe9c1cb8499007e 0x52447c83270742 0x52201fc1510856) (w 0x10c2051c42b0996 0xba433984450316 0xe9c472849b0072 0x5240a8842b0146))))) (q (q (q (q (w 0x9e423c42df807e 0x112c228814f006a 0x17542f188b90016 0x111c19d85f90be6) (w 0x1304210840f080a 0x12ac3a883e505be 0x1c4436982cd0706 0x2cc43a582bb08aa)) (q (w 0xc9c05182e1131e 0x100c0a8842b11f2 0x283401f8149072e 0x10ac0a488f9072e) (w 0xd54245400b8aaa 0x186a01ac0d90256 0x2be4232806702ee 0x250c01a803f8592))) (q (q (w 0x126419087ab16be 0x10ac4688a1b1102 0x2c2c0a481510016 0x5240a8842b11a2) (w 0x2e420f40a38016 0x7fc20f414f80fe 0x169c2cd88410172 0x220423281350452)) (q (w 0x100c1f0814f1436 0x287427d841b036a 0x2c1ec842b0ada 0xae20bbc14902a2) (w 0x5e08780170826 0x2c1f080bb0345 0x60c22b8176821f 0x11fc01a8017021e)))) (q (q (q (w 0x10fc559881309f6 0xf6450d856d143a 0x5240a8800b0856 0xf645858942802f) (w 0x5240a8800b0856 0x19c05c8298821f 0x10fc4098331006a 0x286c08780170ada)) (q (w 0x54421583e107b2 0x5e051800b0292 0x544196842b0ad9 0x19c05383dc80cf) (w 0x5cc01c40678016 0x19e0338016821f 0x10ac0a88861002d 0x8e44cb81f482ef))) (q (q (w 0x16742cf85d30bc6 0x24d4275848a8453 0x2aec0c1819d097e 0x39407780390302) (w 0x8a442081e703f2 0xc2c0518455036a 0x19c2158017109a 0x5443ec8881084e)) (q (w 0x153c27d841b029e 0x2c0bb83dd0292 0x1f640a440678806 0x100c0338275084e) (w 0x29ea033c0a308aa 0x50e0a18177800a 0x10426a81b50835 0x214c2b682cb066e))))))) (q (q (q (q (q (q (w 0x9d41f284050be6 0x10ac2108435084e 0x28c22a84030292 0x54400b832d064e) (w 0x210213cc06708be 0x13ec20d814f0452 0xd3c296852303f2 0x5242b682cb07ba)) (q (w 0x28c22a84030016 0x213419683270616 0x19c0a880170856 0x13dc149414f84f2) (w 0x9e40a78275084e 0x5c196806707ce 0x1154201814902a2 0xeb423540178146))) (q (q (w 0x5c2a6800b0856 0x11ba033c14902a2 0x153450e80670972 0x5240a8842b002e) (w 0x25ec1ec40178016 0x125c4b0856d1586 0x28742a784f90932 0x524005801709f2)) (q (w 0x1fca005c1510856 0x2dd403280178fa2 0x2c5a033c8f30016 0x7a410e8a9501ba) (w 0x149c04b892f07ce 0x18dc13587c509ce 0x272c5ba800b147a 0xe5c033c06711e6)))) (q (q (q (w 0x28e0bc8a5e812f 0x37427888a30a8d 0x130421c80a30346 0x1af431d8485098a) (w 0x251c3e5826d0512 0xe3c1ca84990242 0x19c04b8b750642 0xa5446940678016)) (q (w 0x13e45ba83210242 0x2c033854d09fa 0x2c4698b7480cf 0x28e2ad8092812f) (w 0x37606c81a91119 0x12640a4c3210241 0x11040958afc829f 0x23442ad857282a3))) (q (q (w 0x24bc293864703a2 0x2c27383c70a86 0xc7c21f839c82f3 0x5a0d1c0650f96) (w 0x5e005806502f2 0x3240a280dd047d 0xb24241854308ca 0x28c4ea86df09ce)) (q (w 0xf6443687e1063a 0x13dc2a6800b078a 0x25c03380171136 0x11040a8852c802f) (w 0x75c1db8358812f 0x2c469801681bb 0x5161d38b74802f 0x126413282630349))))) (q (q (q (q (w 0xab41ef82a9028a 0x54600b800b078a 0x2d020bcc5590e9d 0x157c1ef41a58ab2) (w 0x53c3e584990642 0x21920d4c00b02a2 0x22ac06a80390046 0x245c2338179047e)) (q (w 0x2c1a985430456 0x7a60c1803883af 0x6a417f83a103ad 0x1f2c1368917090e) (w 0x54400b8499029e 0xb2416182bb0016 0xf143f088f88353 0x5c16181a916ea))) (q (q (w 0xf145a841a98016 0x2c00b806716ea 0x28bc45041d78352 0x54400b80670f96) (w 0x75c0a781a90016 0x19e2ad86a8802f 0x1caa0a7c55b0d19 0x2c9400b41518ab6)) (q (w 0x5e19180168353 0x5c00583c50351 0x6a653a8038802f 0xd340ebca4f0595) (w 0x2c13581d684f3 0x75e19383d1002e 0x75a144c7e10015 0xf44144884d069a)))) (q (q (q (w 0x1a3c03f86fc83af 0xd4413c42898ab2 0x5c005826b04ce 0xa561e2897c8527) (w 0xa6600b800b11de 0x38406d80df0349 0xab61e68a50834b 0xa62161c5590df9)) (q (w 0x2c0d282ad149e 0xa5400542998526 0xa641cb8293002e 0x147447883e885bf) (w 0x22b42a289d304d2 0xb7c0058485079a 0x2262149c2930532 0x1e8c1fc851d0f96))) (q (q (w 0xe9c0eb800b0526 0x15643a441d78532 0xa662ad87468527 0xb7e05d8aeb07bd) (w 0x28c00583cd1671 0x75c5ba83a1028a 0x1514115802885ff 0x235c02182ff05c2)) (q (w 0x2c1e682df0cde 0xe840a280a304d2 0x72a014c1d716ea 0x7fc2bc42ff8bd2) (w 0x2cec0bd86fb01ca 0x8ac0ac815d014e 0x151411f851f0a36 0xb842cb88ad0a7e)))))) (q (q (q (q (q (w 0x9a41d5814f05ba 0xf342ad80290072 0x2dd41d081450146 0xe5c1a081d70016) (w 0x2dd41d080a3079a 0xa600581d7028a 0x57600b855b0e39 0xe5c2ad8a0d0e99)) (q (w 0x5145ba83a10146 0xa60eb815d0052 0x28e05d817d14a5 0x2b2a0a2c4e915a9) (w 0x23c1bf81bb1326 0x2dd400581450052 0x5ec05c821c82f7 0x2dd40a2802907ba))) (q (q (w 0x26dc17a41458016 0x235414c8043049a 0x8c458687d90072 0xd0416e897d00ce) (w 0x5c0fc814502a2 0xf74056830b16ea 0xf6439d8aeb0cde 0x16fa033c55b0052)) (q (w 0x110c16e83411376 0x19c2958b59066a 0x1cec5758b75002e 0x19e2ad802907b2) (w 0x2d6419a89691645 0x3641ec80170436 0x2dd4005802901ae 0x8fc3d084dc828b)))) (q (q (q (w 0xf741ec8017014a 0x35c06c800b0052 0xa41ec873b15d6 0xe20bdc0670ab6) (w 0x8a40f28b0d01de 0x2b6c03f829904ea 0x2bc40fc81250df6 0x25f415382af16b2)) (q (w 0x5441a082dd0126 0x19c0a2814f02f6 0x1cec5ba801715d6 0xa41ec830b0ab6) (w 0x191c4b9852680cf 0x2c03384e7125a 0x2c3a033cb750052 0xf741ec80170176))) (q (q (w 0x1fc42040938052 0x168405c814f03fe 0xd0415d82390bae 0xa640a882750126) (w 0x13ec27b84f90df6 0xf641ee830b00ce 0xf142ad8b750052 0x1edc52940678016)) (q (w 0x2b0c29d84c08127 0x15342738519109a 0x288420687d4828b 0x56406b81331176) (w 0x25bc34a89ab047e 0xb74165847b092a 0xf141dc8ac307b2 0xa400b800b034a))))) (q (q (q (q (w 0xf5444c82ca8267 0x4cc0a28017064e 0xa40338093066e 0x2c01487f30016) (w 0x53e1e287e0828b 0x153a0a2c00b028a 0xa40a283c508d6 0x19c19b81330016)) (q (w 0x5464b9852c828b 0xfec21f84bb0629 0x139c0a8892c82f7 0x121c0bd83c51586) (w 0x19c005802907f6 0x139c1e5853e82a3 0x14fc1fe8ac282f7 0xa400583c502f6))) (q (q (w 0x21320a8c15100ce 0x23120bdc98f07fa 0xa240fa81e504de 0x166c2ef82c302a6) (w 0x17dc2fd897e8377 0x96415e86250afe 0x133c1f8850d054a 0x9d431082ff0c46)) (q (w 0x5b40f441d787ca 0x113401e80e5026a 0x17dc45482f50816 0x9320f4c2750ba6) (w 0x28fc04a862d13b6 0x30c0e0868f0ce2 0x7d40e584d50a0e 0x7a42da85e10c4a)))) (q (q (q (w 0x9d41f281d707ea 0x28c0a284ab0a5e 0x69404980b9015a 0x2c014806702a2) (w 0x6ec2d387fa812b 0x25414989df0586 0xf9c23384bb096e 0x14fc400822b02f2)) (q (w 0xd3c19f892d1132 0xf64561830b0686 0x2e40a283c50266 0x19c0a881a50126) (w 0xf9a033c00b0052 0x13dc24b88b30216 0x25e4279817a812b 0x74457a852c8187))) (q (q (w 0x42e27483d90a86 0xf64193832d0dbd 0x3ac014800b0e2e 0x4ce033815d002e) (w 0x7e42cc82090071 0x27ac29684fb0dde 0x121c25d84b7129e 0x226438c871b0266)) (q (w 0x2b0c08584e709e6 0x1564380871507b2 0x5c38b80eb0ab6 0x2c014806702ba) (w 0x30a005c00b078a 0x13a404a89eb090e 0x285c3e9401792f2 0x263c0b28005090a)))))))) (q (q (q (q (q (w 0x13a400b887902be 0x25e4279809507fa 0xa6018889e802f 0x1304291853b11a1) (w 0x18bc22540678932 0xb8c2c688b9080a 0x23ec5b183e50516 0x2c233848708f6)) (q (w 0x19c22084210932 0x95405687c48187 0x3bc03581bd03f2 0xa2c2d7858d080e) (w 0x1084005896b0062 0x170c53a83e5000a 0x1449a8b631176 0x110409084ab02ca))) (q (q (w 0x30c262818500ce 0x68c2a2406b8932 0x30c24c806b09e2 0x149c0e88b4480d7) (w 0x19c21f806b09d2 0x90a033c4990242 0x16b42e186b501de 0x9b4273809680d7)) (q (w 0x12640908283000a 0x29ec0358038800b 0x2c183826f000a 0x19c27c880509f6) (w 0x56a002c47b0932 0x16b435a80070316 0x15402780390016 0x13ec002803d00b2)))) (q (q (q (w 0x354002c01700ce 0x1f2c06e8b4480d7 0x1ac59b895d04da 0x2014090800509d2) (w 0x126400b806709f2 0x1ae18f86de800b 0x201403584870009 0x48400b806709f2)) (q (w 0xc442140058932 0x12035c00b00cf 0x2d40a040058642 0x2be27d80ae812f) (w 0x2c4515822b00cd 0x7e410b86810d3a 0x2bc4f584fb0a4e 0x25c33140c380f6))) (q (q (w 0x125455d81a10db6 0x6240748370812f 0x2bdc22882d307e6 0x35617188b9027a) (w 0x68434e876b0cad 0x6c406a86db0936 0x25c38d83e509a2 0xc414585af1052)) (q (w 0x52c35c84ab0a5e 0x30c26b84e71102 0x1ec05789eb0e32 0x1840ac8544812f) (w 0x1b6a030c4871176 0x1c6c1f280d514ea 0x177421f826d00c2 0x14bc04b81f9040a))))) (q (q (q (q (w 0x1c6438b86b90956 0x2204273814b09f6 0x2bc4f5800b0186 0x25e00b800500f6) (w 0xa2c2c681a7080d 0x9b4030871b07ca 0x85c2ee8421087e 0x1c6438b80970d02)) (q (w 0x1ec05789eb09f6 0x5c061888109ce 0x14fa030c0050016 0x135c19b83c505e6) (w 0x20a40da84d109aa 0x1403086ef0516 0x1438c83e50016 0xf1444c4097802e))) (q (q (w 0x2be00280970e36 0x5644f58441134d 0x13a427383c50a8a 0x11ec38b88bb015e) (w 0x220400280970e36 0x206c3ca4005802e 0x7d200bc2ef0052 0x2c17640978bc6)) (q (w 0x30e0c68028815f 0xdba06ac58105c5 0x174c17740dd8016 0x148c258852a81d3) (w 0x42e45482ee81d7 0x11a42a980311299 0x51605c87c88267 0x1f2c069c3a901a5)))) (q (q (w 0x156c061414b806e 0x54600580308187 0x10ca088c1070221 0xc4318415983ba) (w 0x5762b683dc82b7 0x4d409e89d10dad 0x8c418c8227030a 0x2b437c82870ade)) (q (w 0x18c44a0415f8a9a 0xc342e241798b5e 0x2c6c581417b861e 0x15343ec8419097e) (w 0x313 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753174),(2,1139547611097399374),(3,9664774160),(4,76472675234545006165819424),(5,129),(6,411078048925822023393198867443441444667426),(7,827042477460455760500823244872),(9,487301631484064890391735115939970007236679),(11,38690090848689662831493152),(12,118209849516192),(16,1108004270019068039),(19,10201727009),(20,70372502667296),(23,114910240563337),(24,3383424),(26,5111783787106236712668131061276841),(27,125359090770065),(28,1425454),(29,138554572284025),(31,589330491430608554166540632225),(32,16712057015),(47,136355549028477),(48,9335174030109896532046),(50,136905708314840),(51,70372771168288),(52,69520872399639044158505094),(53,4026990624),(55,188030850195478),(56,614091105937186065674684440776),(57,130845172359183),(58,14362787926),(60,9076770979996205981897),(61,1121528812863414441),(72,9076770979996004442247),(73,1139543212178473120),(74,9335174030110903435433),(75,1932092074401251350),(78,75264709168105197135397064),(81,139103523504273),(84,13577348635934461648913),(87,428),(91,10268844167),(94,8781690624410935222407),(97,62126165450784),(99,1368198),(100,1400966),(101,1466502),(102,1859718),(103,14905419600110310195234),(104,74962477695186041887801478),(105,13490135185),(106,70376529477682),(110,4026925088),(113,194620672491619),(116,2744448),(117,75264709114048804245799064),(118,71947061667895796197190565478015320078),(120,76473745596115678339391676),(121,1139543212648112304),(122,10846928735012546469894),(123,10847144907794660253719),(124,1121528813870096557),(125,1107986675685253289),(126,8781442908838773768327),(127,1414268828640493615),(128,1071983720075288745),(132,8992858129),(133,2973824),(134,9076834012796386721926),(135,1360182748199043086),(136,1040445325121503367),(140,2329668603827925542803029412029136331589442111276283396130),(143,117270269065076169429549090),(144,132507124932816),(145,41875732796355505153148510329858605230),(147,11806492730052850417711),(148,1121522215793639576),(151,1139536064883138775),(152,96723215973969597569564704),(153,563013732679901244),(160,576491541783379985),(161,596759038692816997263594553486),(162,139103523430553),(163,8781704118167319969958),(164,132507124932815),(165,139103522988177),(167,2072805),(168,413),(169,136351656902713),(172,59822521210098784730594229708680224808),(173,3088512),(174,125358822719648),(175,74659803257173499066105885),(176,8855473083357954695207),(177,8412706208840951693472),(178,124806650757288),(181,38688541083473598684069905),(183,8782892480194392547742951521124366),(187,71939498793112199188775054),(188,1020135438933372122259253362713),(189,123314603015258981840576578),(190,14497161361),(191,1116992772810154000),(195,14905419600110645796898),(196,41044681308112745888739416997310546062),(199,111230030769542853118722102),(205,9335137998015148130492),(212,16510754862),(214,1139543212648104124),(215,792356585258722914493660520480),(217,1396146123604934675),(219,100616052613262),(220,1058459723563647111),(227,1135043459364593742),(229,1540279456911474758),(236,1540279456911376406),(239,1085492869287542944),(249,13892968582),(257,1540279456911474710),(263,13577348635934797389872),(271,136355952124038),(282,1135039612953878729),(284,1504246261309063238),(285,1441220608355901472),(288,1504245711217672206),(289,576519583088295974),(303,68722698223645),(316,626470506071740409347617439948),(317,68727597629496),(318,576491542320398358),(319,576527280542253112),(322,4612231017761558331496),(323,3539072),(325,3440768),(330,9335106461271810752716),(331,1035947225669755014),(333,5111783787106347402130975608135884),(335,7969804175746652094600),(342,139104865886413),(347,128106460790951),(351,71939572746743123132670154),(352,9187586566722344911032),(357,1053963273178300620),(359,9335169523212539822280),(362,96723363809117766662086688),(364,810742502202146832),(365,1139540462862311596),(367,125359091253393),(369,3408000),(370,1058460825156141226),(372,16175038609),(374,3506304),(375,3473536),(376,819734300642910255),(378,12322888959833724805134),(379,8590344234),(380,8389001248),(381,130306893594829),(382,83571272818712),(384,8389017642),(385,70376529608786),(388,932356186829086862),(395,5111781311226268831380321414504648),(397,5132063720829920483788770577588424),(404,544999334170386520),(405,609136323207178033428004749516),(407,576529479565672540),(414,68727597662268),(416,120960642089162),(420,112443752373287389384572978),(421,284382826461062935280402038254222096182568417323401245),(427,70375925235759),(430,1053956124540526727),(431,544997681010171936),(433,136905708314839),(434,8590426162),(435,66524144861216),(437,576519580202450991),(438,68727060422688),(439,70372771102752),(441,8590426154),(442,62126433886240),(443,8590426167),(444,623996742056120819229735452728),(448,4722911480553876947000),(457,1026940026482163865),(461,1121521666105204940),(466,1121521666105114777),(470,76171514222283412347789528),(471,4722929496602325114972),(472,4722875446807444709393),(487,576527279736946744),(493,4722911480553876881456),(499,1917155),(501,118209782341767),(512,1932092624492609558),(520,9335137998565373870252),(523,1121528813803217103),(532,2454431560583041301546289728946210),(537,891425031574052344718489354278),(539,203426094538802),(542,1121523315305160857),(553,13208332681419566997542),(560,76171514222288360150114520),(561,136354945491078),(565,1121528814407221464),(567,125358822785224),(570,277331515939561726010775109666),(571,2515288693821595256373964144181282),(576,9076838534540707881094),(580,1040432123062132782),(582,1040449725382910157),(583,9335079442972917031121),(584,8855491110951476633678),(585,1135039063466532998),(596,1080947483117223969),(609,1117005969499996217),(611,9150404814659709632569),(617,1139547611097522381),(623,8892402621749313011872),(624,1121528813870252208),(625,98967590600732),(626,10884029392041627942946),(630,9335156008563756302517),(631,1103507267864068296),(634,129207180583113),(651,16711999663),(660,9187586561773535690869),(665,9187577559523358728420),(672,1121521666105139403),(686,14351864145614343323654),(688,14315123789751604543522),(689,14942159955973048975366),(691,15089887040847405711394),(694,15302631624),(695,3547451),(699,14499591230488700059682),(701,14794739135668052885538),(702,594280737700024120413256015904),(705,3186983),(709,2028456387020017684960776139390982),(710,3449191),(712,3547439),(713,3187043),(714,1026919682966642856),(715,1139547610224918688),(717,3449143),(720,3547447),(722,1121531561641844793),(726,15436136550),(731,3547457),(733,1117021358501781547),(734,14942313105852063088706),(735,16107225200),(736,1097756),(737,15704572010),(738,15052993570294320398402),(742,8855473044873370263623),(745,3481935),(746,3514703),(751,3449175),(753,3514711),(754,1368215),(755,175930249510960),(758,67133518578305132504567109716080394274),(763,3481959),(769,1040449725382910154),(770,9335137998015013699756),(773,15503655095),(780,9076834021593083920534),(797,614091105937177054076980560079),(804,1026919682631073959),(811,1441222253261094941),(815,1108003719121936534),(828,10201645080),(842,1139543212648267957),(858,12214911030),(861,13825523790),(863,963869287847886934),(870,74357424237336549469307048),(872,16644096120),(874,1135006073687965820),(876,995408229805039670),(879,9335174027361922941128),(882,14020088508102268911645),(913,1071985919098699910),(940,95667176218673),(941,196819561537603),(945,1711436585998450748),(946,3449209),(951,100616052547719),(957,118209782218897),(958,74357719529374510963351687),(961,9150512881256066572303),(963,11142297321521979711530),(964,1360149213027319846),(965,14429642776),(966,16107044925),(967,1107986125593690151),(969,1360145914559586318),(971,1071970524056395918),(972,11745280145),(973,1396182408629731366),(975,1044962122311065775),(977,1139543212648366288),(978,1657386792259280913),(979,15973671095),(981,132505648357536),(983,14429659278),(986,96217536315537),(989,1085496718383546573),(990,3416379),(991,16912531580),(994,1139536064547512480),(997,139103523545288),(998,3481903),(1000,125358554357967),(1001,116561924391046),(1002,74962293218737005958398120),(1004,16712032487),(1007,968375087236792470),(1008,16980418780),(1009,1139530016965148832),(1010,14764679201),(1011,9076838516396282732694),(1012,170427993604118),(1013,3416445),(1014,1135044011805515977),(1018,16510476463),(1019,9335169526511544582318),(1021,21072674871),(1023,9335174032860353593528),(1028,2064445),(1030,15435874365),(1032,13208413754460270542886),(1034,2007219),(1035,136905708314808),(1037,3481969),(1042,1040445877024571527),(1044,3449203),(1051,72846267097939447437975686),(1052,8781618566818642124935),(1053,132504641339545),(1056,170428060852246),(1059,13872496542763753201720),(1062,132506453704913),(1066,13892706350),(1070,828762947891413043),(1071,1666400589724663858),(1072,132506453778641),(1074,1071985365920039054),(1075,824256598410469415),(1076,968375087236808854),(1077,1112517762566373518),(1079,136349642858551),(1081,9150548945242827260056),(1082,1085492869287567520),(1083,16980312217),(1087,74962256293718160435437736),(1088,1884387),(1090,11806492734450561318944),(1092,1085492869287116953),(1093,100949475365900790123339790),(1094,9113623928597871190151),(1096,9298240006267967553743),(1099,6774938895399978805198602399047727),(1101,16712130787),(1105,136355885293748),(1107,16980246688),(1108,3481963),(1111,9335165011363018154126),(1114,9335169523762295701716),(1116,3416427),(1117,1139543212648317098),(1118,8855121769051915493463),(1119,9298244509316563935374),(1120,2535600816102142132265419658395682),(1123,10268885134),(1125,1134990677102207000),(1126,1062978719843737770),(1128,132505916866767),(1129,139104395919567),(1130,131953073455153),(1131,131951059410991),(1136,15772303565),(1138,1026942225639629000),(1140,936862535503896711),(1141,1080963428250878096),(1142,614091106047893552814687387848),(1143,125358889951436),(1144,12685050033),(1147,9187564041575570415776),(1148,136904500256972),(1153,125359158403287),(1155,24830951459),(1156,1116992771535577142),(1157,14497194144),(1161,14765596832),(1164,120960843423946),(1171,14315123789751940145186),(1174,16980541628),(1177,1121531561575596182),(1179,1441220603993653277),(1181,91282533141757310112301070),(1183,125358889861273),(1185,623994626362167588914137374928),(1186,9335124487216131858637),(1193,14765719705),(1196,9335137998015013822638),(1198,1071971074416656519),(1200,74357424381469331744735432),(1201,71939572733229025648525512),(1202,136903963369680),(1203,74357424237336549335089320),(1207,16510755051),(1208,13208413754460270772294),(1210,16510755047),(1214,8634067136076064604364),(1215,7302553858654636807934968194465862),(1216,9187514494833246453960),(1220,1121523314701295751),(1221,1121521665501135008),(1223,1121528814205984976),(1226,11806425144171730042905),(1229,1441222253059768345),(1230,9335151511563212128465),(1231,9335151511563212128460),(1233,7707932217884106356745869977944121),(1240,1666400589724794962),(1245,127008090284167),(1246,113811735707783),(1249,16510705895),(1252,132505647972497),(1253,16510705871),(1255,9298240006267967496396),(1257,1139544862318362829),(1258,626472924366164552817562976456),(1259,203426093613138),(1260,1053942371987087403),(1263,16175128759),(1264,15772475575),(1271,13429788193594314154028),(1272,1139547061006074073),(1273,113652604392412726822567977),(1278,132506923581645),(1282,15772475607),(1285,1139543212648243401),(1286,15772336333),(1287,135252212498582),(1288,1108012514208301191),(1289,15503646855),(1290,626472924366146514227314466984),(1294,9298280544712934490313),(1295,15906521293),(1297,1441222257891803168),(1300,8781546491630270398599),(1307,129207180632271),(1308,9187564045425740382425),(1309,1071985919098699950),(1312,8892402596457726746766),(1314,120960642048205),(1315,129207784562862),(1316,15089945614031377539106),(1319,9335137998015148269772),(1320,1139547061341618381),(1326,1071952929991278631),(1332,576493740873826336),(1336,3367548648892260790728930442054176270729756678),(1337,13825065021),(1338,16510754991),(1339,1040432681274695830),(1343,170428060852262),(1348,1071985919098740906),(1350,135255299653752),(1357,1441220603389673489),(1359,13577744960948678787120),(1362,75264709154593298808848550),(1366,9335174022963138257056),(1370,1121531559494811801),(1371,1071985919098724522),(1376,96218006102151),(1377,1085492869287575764),(1378,1071952930192801934),(1379,1108013067185733798),(1381,14429905030),(1383,15503646895),(1384,1107986125392363655),(1385,129206509232273),(1387,11745222672),(1391,1035927977034801206),(1397,125358554357905),(1398,1071953480082710663),(1401,1139544862318485692),(1404,129206576603278),(1405,113813010899089),(1406,1085495067505451184),(1408,8855378519866314449039),(1410,1116976279464910935),(1411,891813343278465159),(1414,16510705839),(1416,1108020210857074838),(1417,74357535124984718876623054),(1418,1107986675685294246),(1422,1026938926500774048),(1424,10268893238),(1428,91819959500935),(1429,15503909039),(1430,1612347497450889254),(1431,132507124932784),(1435,132505044328583),(1438,1071957328373407886),(1439,828762948831068310),(1446,9298276004824792498293),(1447,13208413754460539248710),(1449,113643749955257346237980728),(1453,136905372393647),(1454,4192710258614144095408718211193115768867061794),(1456,21073207351),(1457,1035926881885814886),(1458,1396172513092231215),(1460,1630433370859986986),(1461,9150620988537844391975),(1462,11806492730052850343968),(1463,503638508511075218679651362702857299361826),(1464,91282533493058971835424782),(1465,11807051242930184847408),(1469,1360113478899441702),(1470,8781474434586323828871),(1471,132506923425927),(1477,16980582553),(1479,1121528813669023904),(1480,1071952928111468587),(1488,15975601026243404103727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2394477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c434c823114d1 0x614042867d0016 0x7c0c1813515da 0x7e2a686990d6a) (w 0x8c4005819906dd 0x1bec23d8410810b 0x1a641e288af010a 0x15340ce80fc8343)) (q (w 0xbe45c8837281fb 0x8c40af81a10dfe 0x2ac05686990a9a 0x7c00587990cc2) (w 0x57e11880dc803f 0x100417641a18166 0x8dc19e41a384ea 0x7c02986b4834b))) (q (q (w 0x69e0cc82f8803f 0x47a0d8c4d9065d 0x94c1288191032a 0x6ee2b68964823f) (w 0x18c00a80990059 0xae420e8307024a 0x10ec14083e10a56 0xb625184f7074e)) (q (w 0x1142031c4ff0fcd 0x2c01440998216 0x49627b82c08217 0x35e06b84870fa9) (w 0x120dec1b505ed 0xac04f41d1949e 0x27e0cc8a9e8057 0x75e1d183a9059d)))) (q (q (q (w 0xb920f4caad0f89 0x125c55241f585ba 0x86e20080ae8413 0x87614e82a1095d) (w 0x2b0a114c321114d 0x58a11bc3c511de 0xf744538353091e 0x93619b82ca82c7)) (q (w 0x242140c2670f75 0xc7401640918a02 0xa0e2aa8a22805b 0x2f2144c55b16d9) (w 0xb9c17d40bd8946 0xa6609089428527 0xeb2090c12111d9 0xc8431d429d80ca))) (q (q (w 0x1c613080708543 0xeba0ebc3ab03ad 0x155c1ed42a58aa6 0xabe24c831a854f) (w 0x50a091c4f70245 0x96c2c54143892a 0xa6e24c829a8573 0xde201fc49f007d)) (q (w 0x4b401a403b8076 0x262ac8008806b 0xe02096c00b04a5 0x13f424042bd8aae) (w 0x1c613480708583 0x28520d8c5510361 0x125c09142138426 0xee282803a8247))))) (q (q (q (q (w 0xb2a11bc33f046d 0xc9c13c42c394a2 0x9e645387e103be 0x222a169c0430cdd) (w 0x66400b40e981d2 0x1bec1008752802f 0xb9613a81ca85c3 0xb9e090839507b1)) (q (w 0x28e401684ef07b1 0x10d419082810a66 0xa062e6871c805b 0x80c37b807f0d11) (w 0x83c37e42f385ca 0xdba17bc6fb0dee 0x23c0f842fb91aa 0x15b217fc50103f2))) (q (q (w 0x4ca18ac03701a6 0x105c237431989b2 0x1be4442874e8637 0xc7e11886a6863b) (w 0x26a197c275169d 0x1f2a04dc0a103a6 0x62c0d041d38d46 0x5e61c481788663)) (q (w 0x1a9219dc13d06e5 0xd3635486ab0652 0xb021a8c18d0965 0x1012160c4fd0efa) (w 0x52c33840138026 0x1cfc05880b30d1e 0xd56106867486a7 0x7f44938b7b0ac1)))) (q (q (q (w 0x2040d9435983f6 0xdc649f88768367 0xdce08e8115080d 0x1e1a1bccadf0df1) (w 0x13d41364381827a 0x2c143439d946e 0xeb62ea82408753 0xfa1d7c54d1511)) (q (w 0x272c57e889b006a 0x15b41e2829b087e 0x23e41e087d107c2 0x129c5be40358786) (w 0xa646a8028807f 0x24214dc0bb1379 0x23a45074091872e 0xf5c27d808b0a82))) (q (q (w 0x6640d043d3937a 0xf4c33486a30e76 0xf4e14d8989082e 0xfe0c2803f11a9) (w 0x8ac40483c501e1 0x154005803f06de 0x26f405680910536 0xfe27d83d300ca)) (q (w 0x19401f803511a1 0x57201ac4fb07a6 0x364475403f81a6 0x82c287811880cb) (w 0x22c2e04091840e 0x23040df85ec81e3 0x155c2898b53085e 0x16f4048847309b2)))))) (q (q (q (q (q (w 0x184c31f882908e2 0xc4145833d0362 0x155c34d86930d42 0xcaa08cc4d9054a) (w 0x1a7c470839309fa 0x38c18183370672 0x23042b383430bde 0xcf40d881c308e6)) (q (w 0x1a6c34986a10d46 0x136415286a70aae 0x1454288811d06aa 0x56c26c83290aae) (w 0x13642ab84ab069a 0x91425a415b8d56 0x155c21682a30a26 0x164c05480e282bb))) (q (q (w 0x196c4f9869d0ac2 0xf8401f830b0fa2 0x2e434986a10d46 0x19d406a8303037e) (w 0x4641a1838b068a 0x184c318847302ba 0xe0c018833d0362 0x13642ab82a502b6)) (q (w 0x27c32d403f8d56 0x14c4351803707be 0x155c01886130776 0xe64506409f8172) (w 0x4cc35383dd127e 0x2e41dd86a3013e 0x27e35584d9007e 0xc8c168800f0d39)))) (q (q (q (w 0x292432d85c90b8a 0x76c09880170476 0x16bc34d86930d42 0xe341c582ed0baa) (w 0x155c018863116a6 0xc2c1ee80ad09b2 0xeec33a838907b2 0xd5413d8383007e)) (q (w 0x1e7a007c6ab013e 0xb544f0869707ce 0xf74056800f0d32 0x144c35283830842) (w 0x27c1aa8b5304f6 0x12ac01885af0c62 0x1aac26c852f0aae 0x1b42007c03f0776))) (q (q (w 0x6643364017811a 0x19240b28208807f 0x1e603c8960813f 0x2a63df836d0b7d) (w 0xdda071c4fb0da1 0x17e11984ab00be 0x46641d856d1111 0x2e3c1e188f70ad9)) (q (w 0x57626f83de82b7 0x153c18484590311 0xa340838111104a 0x15e2508057017a) (w 0x290205ec2d708ed 0x3cc0cd41658936 0x66e0e480628313 0x7260c082b7060d))))) (q (q (q (q (w 0x82625082c91071 0x2211dc3c51585 0xf3a004c20d0712 0x235c3c9428d8016) (w 0xb3c46583288537 0x1a24151c68f0d0e 0xe541c182c50c06 0xe5c1c7868711de)) (q (w 0x119c45a42a58d02 0x4c4b887cb043a 0x136c30985f70d22 0xca401882ef09b2) (w 0xd6c34285570846 0x23bc16683950706 0xe5c347838f0d0e 0x70c0a684288027))) (q (q (w 0x22a42888535089a 0xbbc1a386310c7e 0x9ec0d883030062 0x1a4423384d90aa2) (w 0x19dc24c82af0242 0x1a3c16686870cfe 0x1a320d8c68907ca 0x1a241f281b10026)) (q (w 0x23bc1cb83950706 0xe3c34386810fa2 0xe3c3e8848d0d16 0x4e34388ef0d02) (w 0x1a320d8c0710541 0xb1430181b1054a 0xe5c34087d10026 0x4e1c7868711de)))) (q (q (q (w 0xe3c1ca83830545 0xb9a0d8c3970d12 0x1254426807108fa 0x23bc1cb81b10d1a) (w 0x6c6502838f0d0e 0x87619d8b2b0071 0x1a2c10e82310ce9 0x25d4346421d8362)) (q (w 0xe5c347821d0aae 0x4e4226421d89fa 0x9cc2e2856708da 0xdcc26d88a912e2) (w 0xca4177858d038a 0x108c1f2828b079e 0x19fc33b868d0aae 0x23bc16683830d0a))) (q (q (w 0x4c0d8868b0d0e 0xe5c347821d0d12 0x7163e58a508027 0x712139c49b0071) (w 0x4c1cb88ef072a 0x6ac17f40138d0e 0x9fc41483e509a2 0x154434586890516)) (q (w 0x9fa0e2c68f0d22 0x1a442a881c502a6 0x6c410e83830d1e 0x1a4426c83970026) (w 0x4e1cb868f0026 0x1e20d8c4d90d1d 0x62c32c41c5867e 0x2b41998253043b))))))) (q (q (q (q (q (q (w 0x14dc1dd83dd07b2 0x16bc31f82fd0026 0x14da129c67b0062 0x1a442a883bb05fa) (w 0x24dc3d3815284ff 0x9fc1ee80ad0cea 0xa1c01885b70c7e 0x6c4129849b0026)) (q (w 0xc6348868f0aa2 0x1a1c4b281c51585 0x118401884f90026 0xc427c80130d0e) (w 0xc6c27c8a1c8363 0x1a1c01881b10642 0xc8416040318026 0x281411a41b1892e))) (q (q (w 0xc434383d90ada 0x281416541c58026 0xc40d8856d067e 0xcb4343884d0026) (w 0x8ec018c1c5064e 0x50a0d8c0130d0e 0x19e43fb869501fa 0xb2c4b08981014e)) (q (w 0x22043438093067e 0xf2c468826704c6 0x29e00980310362 0x2b0c19f80210cf1) (w 0xc40098687078a 0x19e2009c0a709fa 0x1e2c05d80ab0092 0x6640d086748043)))) (q (q (q (w 0x4c34680210cb2 0x860cc86588027 0xc6005815300cd 0x19e11989a30505) (w 0x88a053c4ff14e9 0x92c0da8a7f02d2 0x4bc43a40fd8492 0xf1413c412f8126)) (q (w 0x24ca049c2290126 0xc84182414389f2 0x20a45b741b18932 0x8ee1e28694838b) (w 0x49a129c33302b9 0xb4c38e41278016 0x956005825484f3 0x1442127c00b049d))) (q (q (w 0x2c259427f8016 0xa860058534850f 0x12d2128c00b04a1 0x2c13e42a38016) (w 0xa2e005828a84fb 0xbba152c00b05c5 0x2c4cd42af8016 0x90e0058242856f)) (q (w 0xd92160c00b0605 0x2c1b542c58016 0x5ae005816a859f 0xd2a168c00b06ed) (w 0x2c1d842d38016 0x506005814085ab 0x5ba098c00b0261 0x2c076416f8016))))) (q (q (q (q (w 0x6f600581bc81db 0x6ba16bc00b0cad 0x2c08f41af8016 0x68e00581a2823f) (w 0x35204cc00b0131 0x2c07440d58016 0xb8e00582fa81d3 0xc72173c00b06ad)) (q (w 0x2c19d42ed8016 0xa6005802885df 0x19a17dc00b06a1 0x1d64087400b8016) (w 0x19c405b86d080cf 0x21bc10086ab0342 0x43e118806a816f 0x170217ec1ff00d5))) (q (q (w 0x23404480130162 0x14c0848ad68113 0x22605680890156 0x13b2084c1b504f9) (w 0x3842a28543090a 0xc0e2c883a885ff 0x84a182c4231659 0x6d4173421381b2)) (q (w 0x151407c82da863b 0x2c403540f9890a 0xe5c1cc801302a6 0xd0216dc6990462) (w 0xf241a0432b9232 0x19f2163c267058e 0x27c40048293127e 0xb6c03a86f50dfa)))) (q (q (q (w 0xedc195433b878a 0xb8a1a2c2db078a 0x3e435a8ac7020e 0xbcc115851b0a3a) (w 0x151429f80ad0176 0x150414987e30dde 0x1bd447c83a10756 0x9bc05785e30706)) (q (w 0xcac03a8369068a 0xcea07cc2db078a 0x24fc33e86990162 0xb6c1e289f10526) (w 0x3e607c81078dea 0x8ac330805d0259 0x2b405d82390482 0xa4c3f186ef0a8a))) (q (q (w 0x41c47c83a10a82 0x178c07c81cb066e 0x54405785af0baa 0xaec03a83830dea) (w 0x17616d83c50656 0xe409f804502e9 0x2b1c15c84a501ca 0x9dc13884150406)) (q (w 0x1bdc2f1859104de 0x147405783a90436 0x1be41f381a30a36 0xa4c16386ef0a7e) (w 0x41c47c8541059a 0x1bcc1e2832b00ba 0x1d41c186f50d66 0xadc524405d85b6)))))) (q (q (q (q (q (w 0x17144c786fb02be 0x1bbc0d182710dee 0xcac1498a4505ba 0x16bc37686b30de6) (w 0x80c19c821b02a2 0xeac33e80b1059a 0x178c37a88f90786 0xb6c03a8383015e)) (q (w 0x3d421940f98d32 0x160c2fd86f706f2 0x15842bb832709c2 0x62c0c882050df6) (w 0x24dc0c28199032a 0xb7c058866104be 0x1acc37983c3141a 0x5442d786990dea))) (q (q (w 0x1f4282828b0b1a 0x23e41d083ab0cfa 0x17437f86f501f2 0x1bea03ec2db00ea) (w 0xeec1de81df16ba 0x8f410387630542 0x1acc0a983a30172 0x18fc34c86f50dda)) (q (w 0x544318827f023a 0x9ec16d80751212 0x17437f807d0dfa 0x2e40a9405d8706) (w 0x3e60a885ae80fb 0xc5433e4107849e 0x1a6405986610162 0x8ac168411d8dea)))) (q (q (q (w 0x4fe1e284870a8a 0x151a0efc3530d55 0x8c416841d383a6 0x17fc0ac83488437) (w 0x7f42bd85670c52 0x3dc0f0415983f6 0x2cc27140f783c6 0x2cc35541e385b2)) (q (w 0x147c45142418ce2 0x4d452e81e0849f 0x166c3fd81bd048e 0x6d415287bd0516) (w 0x9c6414828a84bf 0x2dba0ecc07703b1 0x8340a04277845e 0x25604a80ea84ff))) (q (q (w 0x2ba075c20104a1 0x15340a44097812e 0x2b449b86a28293 0x231c017829e8527) (w 0xa4c1f0810900ee 0x7e427d86f50252 0x1b541fe83f90a5a 0x36c07083a90b6e)) (q (w 0x258a017c14f01be 0x112c15d83b907a2 0x1cec39b846907ca 0x80c0a489cf066e) (w 0x68c2ef88b90e2e 0x53c36a828b054a 0xe0c1d5868700fe 0x2d8c03a86f5005e))))) (q (q (q (q (w 0x38427b84f909f6 0x37c06d826507ee 0x1a8a017c54d04d2 0xbc39f833d047a) (w 0x37c06d86d50776 0x804423407f81c2 0x4d408887d28213 0x224439b8469089e)) (q (w 0x1b54134826507ee 0x38415288b90956 0xd0415d80df01b6 0x4d40de411184d6) (w 0x4444be812988ba 0xfec135826907ee 0xd6c281807f0a9a 0x9ea088c1db005e))) (q (q (w 0x38426380c30fca 0xbc39f80df01b6 0x1fc36a81110072 0x37c06d80e103b6) (w 0x13f40848b628223 0xa2c3b281110e4a 0x37c06d80e1169a 0x211a084c02f0e7e)) (q (w 0x206c1c283870122 0xabc19487650fd6 0x2d8c35f828b054a 0x1bd427f8501169a) (w 0x1c1c36083ed0212 0x36c36a802f0e7e 0x8e2048c0e101be 0x9d42e983410576)))) (q (q (q (w 0x38427f8b63055e 0x1fc13580df01b6 0xfe42a684c10616 0x1cec0a4871707f6) (w 0x179a084c35b0122 0x15345978185016e 0x1b5401783a90b6e 0x1cec07080df01b6)) (q (w 0x2de08486f50122 0x15341fd83f70251 0xb02084c5010dea 0x42439b83e5049a) (w 0x1c9427e8b63169a 0x24439d8149016e 0x37c06d80e100fe 0xbe0a7802f04d2))) (q (q (w 0x6605681f90031 0x1fe0c680dd024e 0x8cc11881d30e85 0xfec1fe82650456) (w 0x1fe07c807e8123 0x19a40cc81a10d45 0x24403f80390f32 0x7e4083407f811e)) (q (w 0x126c597818510d2 0xb6205bc0e10122 0x6140c584c90666 0xfe406f80db01c2) (w 0x6406e40f987f6 0xe200cc0f9020e 0x1fc39d8019016e 0xd8a00cc08f0122)))))))) (q (q (q (q (q (q (q (w 0x3e439d407f805e 0x9cc59740b7831a 0x131a07cc185016e 0x36c07081f9102e) (w 0x1aa084c02f01be 0x1cfc10081118122 0x6437a407f80fe 0x424088401980fe)) (q (w 0xbc546407f83b6 0x9d456987168223 0x44418288110e6e 0x1cec072819905b2) (w 0x7e42c680f9162a 0x2d8c035828b01ba 0xbc1fc83f70f3e 0x1afc048807f0dea))) (q (q (w 0x36c07080df0032 0xe405b80dc8033 0x1a8a00cc0910032 0x1cdc4be83bb0dca) (w 0x9a42a787f50942 0x1b5415287eb04d6 0x38406f80db029e 0xbe0178a750e76)) (q (w 0xbe01780890031 0x2dc0848091020d 0x87a017c02f0072 0x1dbc3e9407f8ede) (w 0x36c13280e103c6 0x2b4135826901be 0x52c00cc02f0032 0x83407181ee805f)))) (q (q (q (w 0x64136408983f2 0x2de00c87ca8123 0x213206dc01911dd 0x6447c40df8032) (w 0x38e00c893e81c3 0xe6a07cc0190dbd 0x644ea41098032 0x4a600c8a4e8223)) (q (w 0x165a0a4c01910e9 0x641d2414b8032 0x74e00c8aea829f 0x23920f1c0191585) (w 0x6401b41ef8032 0x80e00c856c806f 0x28a0bbc01902ed 0x6416f40a38032))) (q (q (w 0x8f600c8b1c843f 0x16520a2c0190289 0x640dd424d8032 0x99600c88608377) (w 0x58a0e8c01903a1 0x640f441638032 0x75e00c81d683d3 0xdc211bc019046d)) (q (w 0x6418d42698032 0xb600c802c84d7 0x27a0c4c0190311 0x6408c409f8032) (w 0x56e00c815a8233 0x4ba136c0190739 0x6418a412f8032 0x24e00c809284f7))))) (q (q (q (q (w 0x240a149c0191315 0x9744d840198032 0xade145882904b6 0x96401c813d0131) (w 0x8c434d425984ba 0x1354313856f0ff6 0xae612d825d036a 0x3ac0c2822b0311)) (q (w 0x462163c20104aa 0x17dc15741198172 0x9c613884d4859b 0x98c1e28a0b03c5) (w 0x4461e3811085b3 0x9c216dc0ad00d5 0x1c2a138c25b04ba 0x1bb427f89c304b2))) (q (q (w 0x23c3c742598572 0xa2c0d5858d0816 0x1c2412e825704e2 0xae4376850104b2) (w 0x1084291870e85bb 0x72c3ad83830a12 0xa2c2f184d70b1a 0x97412b80af0582)) (q (w 0x1c0c12c870904b6 0x14243ad42df85ba 0xa2c2f1858d0396 0x13ec38780af0582) (w 0x1c2416e870305be 0x96c12e825704b2 0x4ba12cc2b90dda 0x15dc381822f05b6)))) (q (q (q (w 0x142438685850396 0x25c408b80f50a16 0x1634388840b0eb6 0xa2c15b85e30382) (w 0x95c05782710582 0x435b870504ba 0x9640b382b904b6 0x962000c70f0e12)) (q (w 0x45e15c86ed159e 0xe5c03740018002 0x10840fb852300ee 0x1634205875b01ca) (w 0xa2c2f181ab09ae 0x1c2405782710582 0x96c12e8257022e 0xae4376800109f6))) (q (q (w 0x1be29d83d88003 0x1aa08bc0b105ad 0x5442d7828905c2 0x1c7426180c2825f) (w 0xdc36c80908383 0x63c069c34301a6 0x159c153842302f6 0x5341b386f30dee)) (q (w 0x5c405f811516d6 0xabc3e6881b02e6 0x7040c6812f0386 0x45600080c302a6) (w 0xc3418780d30b79 0x55410582a7019e 0x1bcc17b86fd0dee 0x634157881b0d66)))))) (q (q (q (q (q (w 0x33e00081530386 0x54c017836d0ead 0x10c0bf80cf06be 0x70409780c3022a) (w 0x11c022855c819f 0x8840ba40458002 0x1b40df8927008a 0xb840f281e106ce)) (q (w 0x1b2c37d81610ea6 0x166c0e080cf0e72 0x4bc15787cd0516 0x13ec10a80fa808f) (w 0x31422986c480db 0x1e3403540c5817e 0x1d341818792819f 0x3ee0ff811681a7))) (q (q (w 0x45611e83cd07bd 0x1572097c0010ac5 0x4538414d8002 0x5d600082d282e7) (w 0x1aa2000c00101d9 0x75412740ed8166 0x27e27b809e82f7 0x283a0dfc4a70391)) (q (w 0x13fc50841c18a9a 0x72e0c581708393 0x374128819902fd 0x1c8a0bfc3a90b6e) (w 0x10c0b841d5819a 0xb3459640438316 0x79640482d083c3 0x2172025c04b02c9)))) (q (q (q (w 0x596128822503f2 0x60459f812b02ed 0x5dc3cc806482ef 0x12840298181158a) (w 0xaa401241f78206 0x8561f08873056a 0x115c09082b30981 0xca11ec3d90656)) (q (w 0xcb414880250232 0x12c06c8183047a 0x283c28084fb0392 0x1284562817716fe) (w 0x960fb810300a6 0x38c0f681cd0055 0x372015c1030422 0x20240158215015a))) (q (q (w 0x8ec01282650406 0x283c27d8501141a 0x614562817703ee 0x40c25080530302) (w 0xb240ea40258116 0x12e59481f28057 0x36613a83ad015d 0x1aa2071c19b14ed)) (q (w 0xa7a007c6ad001e 0x2b404680150732 0x40c1cc809a8207 0x2ac00a808d015a) (w 0x2aa00ac08d015a 0x2d4338409b815a 0xe5c2108153051a 0x12400d8ac70026))))) (q (q (q (q (w 0x26ec1c180150136 0x284c04684fd051e 0xdec1d983dc8027 0x7d41ef4015811a) (w 0x52446b8171026a 0x2b41d485910032 0x283a04dc0db007a 0xf40468b710a02)) (q (w 0x235c02980390036 0x16441ca82030292 0x14c01c809b0752 0x124056801d002a) (w 0x23405680ab0026 0x5643280388027 0x6040c1812b0499 0x170410d811c8037))) (q (q (w 0x1d5a009c0131596 0x14401c401d80be 0x1460cf80388093 0xd6409b81dd0445) (w 0x91c00080450ac2 0x164412581fd03f6 0x2360fc806a80bf 0x21fa04dc2450ff5)) (q (w 0x9dc09640db8202 0xa943de8b608203 0x6e00d8a768207 0x6a07bc4e501ed) (w 0x45a00dc10501c6 0x2d843ab40e3841a 0x2c3401c41178dfa 0x6e252801a8257)))) (q (q (q (w 0x1a62006c13d0019 0x40c3ab410f821e 0x4de06d8038825b 0x127406d80570199) (w 0x1ac01b815280af 0x1a6437d823102fe 0x36e2528038806f 0x1b2a09cc1390445)) (q (w 0x229a0a4c0bf0f12 0xf140498163133a 0xb84100801c82c7 0x5de5688038803b) (w 0x1d1439886c50019 0x3942298002801b 0x2620c1c1ed0fbe 0xd24110844d13de))) (q (q (w 0x8bc2b3860f0c5a 0x2661458829045a 0x26408d811303c1 0x46e1f2806b0216) (w 0xab41e282370595 0x143c00881a28337 0x9d4121840501ea 0x55405e401187ca)) (q (w 0x82c122820f0546 0x1a8405ec423040e 0x1a9407ac78d0d26 0x35c11f41558892) (w 0x8ec24a81ad11e2 0x2f406140d785b2 0xbc33540bd86ea 0xaac090419f8d12))))))) (q (q (q (q (q (q (w 0xe20e4c47b0f46 0xe0c15e41cd86ba 0x126418b81b083ab 0x9520d8c321117e) (w 0x6220eec1fd032e 0x256445d860502ae 0xcfc1c8896082af 0x78628b80388313)) (q (w 0x1d420f6c5a50809 0xc043a541f58206 0x83e19b89d683ef 0x27627c8961013a) (w 0xcdc4cf8a1f0a7d 0x84626884d509ae 0x8561ef89130669 0x129c1848a2900d1))) (q (q (w 0x86e159829880d3 0x129c02c804b10c9 0x16656086d08097 0x32211bc7f50071) (w 0x272c52383af0412 0x128456084928193 0x34606680d08413 0xe211dc4a10071)) (q (w 0x59c02d405380a6 0x6060c0803880b7 0xe20cec19d0071 0x13401c4105820a) (w 0x8f62538038809b 0x28ea11fc86b0071 0x59c086424b82ce 0x93e5608038821b)))) (q (q (q (w 0xe2128cb070071 0x2cf401c425595f6 0x966576803884af 0xe212dc88d0071) (w 0x1e6401c425d906e 0x9c60b3896684cb 0x1b32144cb010071 0x59c30c428d82ce)) (q (w 0xa664668038851f 0x6e214fc167148d 0x59c0ab41b982ce 0x48e0b3812282af) (w 0xe200fc01f0071 0x1ed401c406380c6 0xa9e0b382e28547 0xe2014c1670051))) (q (q (w 0x29c01c41bf837e 0x19e0b38066814f 0xe20b3c25f0071 0x51c01c41f383e6) (w 0x960128038828f 0xe212fcb5b0071 0x16401c406d80da 0x6e00d803880b3)) (q (w 0xe2025c04b0071 0x15c01c406980d2 0xaa61f5803880af 0xa01cc2090071) (w 0x140c09542098026 0xace05681628557 0x42c07281850301 0xad61d485a114fe))))) (q (q (q (q (w 0xad40cc804d0ce1 0x72418342b78216 0x72624a8325009e 0x17a097c083025d) (w 0x220414f405f8366 0x804404806a8573 0x1a409a8226857b 0x75440640698592)) (q (w 0x1aa40cc865b0146 0x8041b3806b05ae 0x16bc16381510b5e 0x2e401c41d582a2) (w 0x7560ea82bc8073 0x1eac1ef807104d9 0x2c40cf40718642 0x76c155419f8166))) (q (q (w 0x2d92113c1d50026 0x89c10083a90b42 0x9b40cf86a484db 0x217c3a5419f83aa) (w 0x6d442080ef06c2 0xea42d0803b14fe 0x89c100828b1052 0xee0ea8209033e)) (q (w 0xaae077820114fd 0x62c0ae83330cd5 0x1d2c1198107030a 0x754056820104da) (w 0xec24a8227033e 0x28415882888077 0x1ebc1cc81151216 0x7e4437807d002e)))) (q (q (q (w 0x1d4c0ed82b70a06 0xec0ef812b0476 0x11c0a28130802f 0x76c00b818d03be) (w 0xec0a885af0ea6 0xc403e8058802f 0x5442d781db0506 0x96436840318466)) (q (w 0x6140cc867104ca 0x179c02c886e808f 0x8ec01880ad008e 0xc60a885af0ea6) (w 0x6cc0a680830fd1 0x49c09d820906b2 0xc45b5878906da 0x168400b87570466))) (q (q (w 0x5441d485af0b22 0x1d4c39e86cf03b6 0xec09680d70076 0x61403e8252802f) (w 0x8cc17c8283035e 0x149c21b8b128063 0x4aa01dc4f90a56 0x20c0b9405989f2)) (q (w 0x1e1c0f381b30182 0x41e110808381de 0x8bc04186c516dd 0x77406181c3036a) (w 0x5442d7818d06ea 0x20a41d485a10b22 0xfbc26840838516 0x39c5b7411587ea)))))) (q (q (q (q (q (w 0x6d41178a7f045a 0x39e0938b650d8a 0x58438e805f14fd 0x664026865a80bf) (w 0x8ec08582d7056a 0x19d2093c1510b5e 0x26c06e82311716 0xea42b7812703fe)) (q (w 0x1a3405c824e824f 0x16fc02982b503fe 0x49e11d8017024e 0x4d414384670531) (w 0x220416881bd0492 0x91c112412d8616 0x16fc02981668263 0x52c0a88613025a))) (q (q (w 0x8ec00b8127015a 0x1d41cb803a824f 0x76c061808303f2 0xa2c41481150a0a) (w 0x2dc158814a8077 0xeac4a980b90142 0x7e40ff80770d1a 0xec0b08a7f03ce)) (q (w 0x11240ed82b9036a 0x49c1d485a10a5e 0x4c4073403b802e 0x17a050c1b5022a) (w 0x4540f480a10d96 0xec0568209036a 0x14bc282844903b6 0x15bc2d081510b5e)))) (q (q (q (w 0x49c14588290752 0x1084294403b802e 0x9bc19b840901aa 0x79c03b837f06fa) (w 0xa2c2c683a90b42 0x134339405f89f2 0x2de08582b50332 0x1d402fc39f00bd)) (q (w 0x20c34880ef01ab 0xdb44ca81f90e96 0x16bc28281db0186 0xa2c414811502a2) (w 0x40c3aa4127836a 0x2843aa4127824e 0x15bc2d081510b5e 0x40c14588290752))) (q (q (w 0x7fc01c86908263 0xec0818755016e 0x74c25440b78476 0xe41ee812d0782) (w 0x2b450680e10526 0x2dc0a886130026 0x89205bc03b002e 0x1124093412d8466)) (q (w 0x4c400b80b70076 0x5c2828449016e 0x2024034403b8076 0x1a61d4856f10aa) (w 0xbac24a894503a1 0x76c14f888100d2 0x1a600b803b1102 0x1e1c0e181fd020d))))) (q (q (q (q (w 0x16842c880dd0216 0x12f412d40b78752 0x32457c825d08b6 0x215424a812b0592) (w 0x8ac2748af28193 0x3cc111819d049a 0x11ec45d80f9026a 0x62404840f393fa)) (q (w 0x24627c8109143a 0x29fc0d9804506b1 0x1b4c3a580ef01b2 0x4bc0f340458e42) (w 0x4ec0b481870366 0xc0417c81fb0182 0x6d408a80450506 0x16842c881510b5e))) (q (q (w 0xaec14588290752 0x27f404880750496 0xbf2022c49503b6 0x56c05c86911012) (w 0x15bc0da80f30206 0xec44080170752 0xec0ab80448123 0x5c03480911102)) (q (w 0x1a6056815a808b 0x5e00b803b008a 0x8b408980bf01ed 0x1ac0858a7f045e) (w 0x20a408a83a90b42 0x40201dc1b50516 0x7f40fd809b0d9e 0x454081803b0402)))) (q (q (q (w 0xa2c2d7856f1052 0x11240da81510752 0xf72022c01707fe 0xb1440483c503ae) (w 0x9f403b8265004e 0x2460da80ad0402 0x15bc04881df022d 0x11602281db0752)) (q (w 0x19ca048c1d710ed 0x33a059c6ad0166 0x33e022835f0402 0x7f40fd822f0389) (w 0x30c1b683750516 0x33c367873d0ea6 0x11400b83ff0892 0x5b400040cf836a))) (q (q (w 0x2fc16281bd0492 0x20a40408a7f022a 0xea4145827d0b42 0x804000c1b50412) (w 0x412382c48103 0x33e02280cf036a 0x366163880901d5 0x4a411880a3035d)) (q (w 0xc43ab82ad0d56 0x76c0a885af01b2 0x33c0228017093a 0x3ae02a81b881b3) (w 0x135c579822b0589 0x6d4145882909a2 0x33c022815707c6 0x2040968756819f))))))))) (q (q (q (q (q (q (q (w 0x33c0da83a90ade 0x5c3ec80d9008a 0x7740fd8276802f 0x27a022c0c306ea) (w 0x53c092843d0432 0x27e13181108103 0x33e34580fb0d4d 0xf9401d81ff0d11)) (q (w 0xf1410880b9019e 0x20a40a885af02c6 0x7940da80170516 0x1d2c0d3866a819f) (w 0x2b400b816281b3 0x19b2067c0cf01e7 0x3a638d874501d2 0x352067c0cf03c9))) (q (q (w 0x1a2c04180ef03f2 0x76c3a6874501ce 0x4542d081510b5e 0xa2c0678829036a) (w 0x1d3c28280170752 0x16bc3a6835f132a 0x20e00b80cf02a2 0x3bc1c0824514fd)) (q (w 0x203406ac1b5059e 0x16440da8083059e 0x14bc06783a90b42 0x1d1415580a08107) (w 0x16840a885af0e9a 0xa2c41483a90ade 0x20c29780cf002e 0x7da041c0cf063a)))) (q (q (q (w 0x2860da813d01aa 0x6d4050812d0ea1 0x16842b780cf0106 0x20e00b83a90b22) (w 0x80416882310d55 0x78401dc3ff0076 0x1e9432c40a18106 0x79407980a0819f)) (q (w 0x30606081488143 0xc743a6818d05d9 0x39e0a885af03b6 0x5442d780450e99) (w 0xa2c41481b5022a 0xc741d485910182 0x14bc1ff80e70a0a 0x11600b80a10106))) (q (q (w 0x6d402280ff03e9 0x5c05083a90ade 0x1a2a073c0f3008b 0x740ff84f7156a) (w 0x20c0ed8b7303f2 0x2b400b81510b5e 0x28418e80e7008a 0x16842b7804501fa)) (q (w 0x1a4200ec0a10752 0x19ba022c673016a 0x6140a3408381da 0x1e6c1b380a181ca) (w 0x2d600e8273002e 0x1d241f281590235 0x8bc05a874f0d9e 0x4fc29784ab05a2))))) (q (q (q (q (w 0x22e42c683a90b42 0xa2c4148115054a 0xec00e8017036a 0xec05680928077) (w 0x5a40de403b803a 0xd9c1d485a114fe 0x1d3a05ac2010076 0x5c05a80e7863a)) (q (w 0x401d40b58076 0xec0738201016a 0x4e40ac4001802e 0x29fc050810a8077) (w 0xea42d0813f002e 0xea050c01d04e6 0xea42b783e50132 0x45415288b90b1a))) (q (q (w 0x7f41458829036a 0xec40687fa8077 0x15bc282852f0956 0x28400e80010752) (w 0x2dc12282248077 0x354345805f00ea 0x16842c881db01de 0x6d408a83a90ade)) (q (w 0x7fc0fc828b1052 0x17c173874480bf 0x3bc406806a80bf 0xea42d08a7f0142) (w 0x13e41cb87fe8133 0x26c18f80dc8143 0x79a04dc3a90ade 0x241c362824306d2)))) (q (q (q (w 0x1d404d803b017e 0x168400e81db0142 0x7e414588290752 0x5c00081b50132) (w 0x5c0da809900be 0x20404a40178002 0x13dc21a84d301c2 0x7409f81db002e)) (q (w 0x60f280f30002 0x57200bc0bb0cb1 0x76139833300a2 0xee000801f0255) (w 0x8f4028c01f0a9d 0xfc17c405f8002 0x99c04f403f8ea2 0x206056804a80eb))) (q (q (w 0x25601d802503e5 0x9bc22584ad0809 0x95402487970576 0x163445c81990cc2) (w 0xf9414582a502be 0x1be434c86f7047a 0x12604a80010df6 0x12404cc1cd03e5)) (q (w 0x12604a8081012a 0xec087807d0095 0xc8c0df403b8002 0x6140cc852b0cc2) (w 0x17408780dd03f2 0x215434c82310df6 0xee01d8001003e 0x1243ec804900ae)))))) (q (q (q (q (q (w 0x15e1f381368097 0x12c00ac8550029 0x12411e803b020a 0x41404a80148077) (w 0x4024803b023a 0x26444080c9047a 0x13fc11b401580be 0x2f200ac01500be)) (q (w 0xae400a403b86da 0x1404047810c8093 0x54066829e8097 0x1bfc0a2815280bf) (w 0x47437d836d0186 0x1d12040c0150002 0x184c39a874d0076 0xea42c880c102a2))) (q (q (w 0xa40af83548077 0x2ac46380bb11ae 0x266582857c812b 0x12c0018095010e) (w 0x1aaa04dc0150102 0x26c3a9818d02be 0x1e4c01d409b802a 0x13c46b81710b76)) (q (w 0x1644024809b007a 0x1e2201dc0150752 0x5204dc0c310ce 0x2040458055012a) (w 0x6ac04d40958076 0x1d4c2dd874f05ce 0x164401d808b012a 0x20402480150752)))) (q (q (q (w 0xf4027829a8077 0xbbc11880f0812b 0x542e180ad0156 0x25402480810076) (w 0x1241d485910b86 0xec05689bd002a 0x8c4177403b8102 0x1be400a80010d32)) (q (w 0x1bfa02fc00100be 0x6bc54d822b035a 0xc437f40818cc2 0x16bc24c80810392) (w 0x482018cb3702a2 0xc8424c895d16d2 0x2cdc01889d90df2 0x4152805f1172))) (q (q (w 0x234a018c03b002a 0x6c4183804b052e 0x12401d84990642 0x196a025c0150062) (w 0x16bc10680e30282 0x72c338405f82a2 0x46449d40818b76 0xf4027808100be)) (q (w 0xec1d485910096 0x1aaa025c0150092 0x17e0c5804f8342 0x20601d8b7f0095) (w 0x1ba04ac3210075 0x8ac2a182ff1146 0x4841da802302ca 0x2cdc04a895d060e))))) (q (q (q (q (w 0xec24c80550116 0x15bc0a885af0096 0x2040d880310752 0x8e025803b00aa) (w 0x8c05680710075 0xafc10d81ee8063 0xc843d5822907be 0x8c05680130062)) (q (w 0xaa009c03b0932 0x4c251801501d6 0x4c50984628047 0x284c27f80d08057) (w 0x572018c0130946 0x1ac190818500fa 0x8c41ba86fb02be 0x128c00a80010d32))) (q (q (w 0x5a015c02b0026 0x6140c5815d0172 0x5e0a880dd02f2 0x401580310239) (w 0x8d410183de8063 0x8c01883210452 0x4e009802b015a 0x8e34c823106e9)) (q (w 0x1741f380050245 0x9ac0308a1c800b 0xc8427d82eb082e 0x401186fa8057) (w 0x170a018c0150047 0x2c540728789027a 0xd42df80c303f2 0x1644018821309f6)))) (q (q (q (w 0x12400980150752 0xd405480148077 0xd601d80130062 0xd425180410061) (w 0x2ec17840318026 0x1a643d5823101ba 0xd400a800100ba 0xae01a80130056)) (q (w 0x5400080410009 0xac175802d0946 0x2ad2002c0310026 0x13ec4e5402b842e) (w 0xbbc11885c0805b 0xb405689bd0b86 0x4c0028001023a 0xaa45654005802a))) (q (q (w 0x5604382a28027 0x6c03180530195 0x1d8c05186fe8037 0x18fc1dd8231031e) (w 0xdc34c84230c26 0x17437b86fd02a2 0xb600280010df6 0xc638f80090d01)) (q (w 0xd62118009019d 0xde023804f0ce1 0xf1413480350061 0x37407180208077) (w 0x16bc01c8809001e 0x24344400f82a2 0x3c1e282690076 0xc11d8a0d006e))))))) (q (q (q (q (q (q (w 0xb400981510c26 0xd4344400f800a 0x21435540218012 0x2e401880210ce2) (w 0x54430983c502c6 0x1c8424882848043 0x17dc211832f038e 0x69c3ab4035855e)) (q (w 0x36401f80350ce2 0xc002800f0042 0x68a007c02d0026 0x22c2d686bb160a) (w 0x3c132801500ee 0xb400280130006 0x5601285be801f 0x860c080530b7d))) (q (q (w 0x19408581f9167d 0x9940e08021030a 0x21c45e81a28043 0x90c072802100ee) (w 0xc14080150e9a 0x1438e802d0026 0x3e00787530e8e 0x1fb403c820f133d)) (q (w 0xe5c04e826107b2 0x1bfa00ac28b1052 0x18fc1dd83c50016 0xde40a880150b5e) (w 0xe5c00984f900b2 0x2e00780050002 0x4ac16b837903d9 0x1bbc00f869904ea)))) (q (q (q (w 0x17dc002800100ba 0x561d485b7055e 0xb1409984cd012d 0x170c40487bf04ea) (w 0x1dc04581630d76 0x7e00282650176 0x198c0cc8a7301b9 0x9440034021800a)) (q (w 0x8e414880330626 0xd0414a82bb04c2 0x174c1e28b8b00ea 0x13ec095806d055e) (w 0x1e002800304ea 0x19cc21284ad02e9 0x66420286670cb6 0x3741f281970326))) (q (q (w 0x9d40038809007e 0x4ac00f8021018a 0x17dc001801509f6 0x54431f82af1152) (w 0x16b2003c00f0016 0x372005c2650116 0x2c3358199101a 0x1e00080070dee)) (q (w 0x13ec2df808b02ed 0x400780070df6 0x262005c023000f 0x1b4400180a9005e) (w 0x2c05d877b0ede 0xd543c1400f800e 0x14040b7828f0cbe 0x235c0058005011e))))) (q (q (q (q (w 0xcbc07a4015800e 0x554006401f8d56 0x4010801f0e92 0x1f340a8861305f2) (w 0x8bc0e182af0bee 0xa9c11880150006 0xea400388d70216 0x1c00782a70f1a)) (q (w 0x3e05d807e801b 0x32c2df80890185 0x9ec3b78679018e 0x17940f840158176) (w 0x24b41098815162a 0xa9c0fc822b1012 0x3427d80150052 0x15a003c00b000e))) (q (q (w 0x2e27f80db0256 0x5fc0a98b2104c9 0x1bec34c823100d6 0x2c003400d8002) (w 0x784003400b801a 0x36011800b8016 0x1c06181f90c15 0x34a00ac00b001a)) (q (w 0x1c46b827913c2 0x1dbc2df4007800a 0x5400380bb003f 0xf72003c00d0016) (w 0x2e05d817d0406 0xe841d38203043d 0x8ec12b400b8016 0x8fa006c04d04ca)))) (q (q (q (w 0x134006800f03d6 0x4003811d04ca 0x119c18582fa801b 0x28c1e289f107be) (w 0x15342494015815a 0xabc40d8015001e 0x1c08e80ad0ede 0x1a00ac00d0002)) (q (w 0x2e842e140218566 0x1c08e80ad010e 0x8345b940238002 0x1efa014c74f0d16) (w 0x8c01482ef0466 0x5441d485af0042 0x1c08e80ad0ede 0x54006818d0002))) (q (q (w 0x560488026801b 0x1c00680270072 0x3a418c82408043 0x82405681b7007a) (w 0xacc0598233004e 0x4003811d000a 0x852010c00d0042 0x7041258ab7076a)) (q (w 0x19c0b880e5026a 0x1404381b7007a 0x4003811d015a 0x108c16a402391ae) (w 0x83434486590d02 0x225c01180450bce 0x5443e685d30b5e 0x8244408015055e)))))) (q (q (q (q (q (w 0x3446b8007000a 0xf407440158042 0x9c04381b71742 0x47410480ad0752) (w 0x235c00380050002 0x560068021002a 0x6e01380870035 0x2b40db8a1300b5)) (q (w 0x47400a801b000a 0x5600680070002 0x540068027000d 0x474056801e801b) (w 0x1c0418001000e 0x56005800d801a 0x5401384fb0055 0x1c08e80ad001a))) (q (q (w 0x122406e40078002 0x97c003400d80d6 0xf1421f829c802b 0xcfc06f81e30376) (w 0x50c27c8397000e 0x9cc00080508037 0x6ac0c1401f800e 0x1a9c071868a8043)) (q (w 0x19b419886a68047 0x198c198869c8053 0x88c0fc80208057 0x196c1f2823105ae) (w 0x4f401580430cd6 0x16440a885af0052 0xabc2fb83a90ade 0x9fc3314021800a)))) (q (q (q (w 0x5c00140298d02 0x642a688090da2 0x74174800f0126 0x1dbc003833307c2) (w 0xccc1f0805d0176 0x3e00380010176 0x5e0008153021d 0x1c00280d70585)) (q (w 0xb5c28784048033 0x19d413a83e505ca 0xcdc00480310d12 0x35c00c80030046) (w 0x6a41e280a70a02 0x1c08c8017000a 0xabc2fb81510b5e 0x11d200ec0af0bc6))) (q (q (w 0x160c15083bf0022 0x47c0c884d9034a 0x1a0432c86910006 0x4c34286890cee) (w 0x81c105820d06aa 0x202403580dd001a 0x16bc31f85f7003a 0x140008151055e)) (q (w 0x46400b800f0956 0x4f40b54011800e 0x2449686590456 0x66c4be8003069e) (w 0x277c06b80190046 0xa400b82ad078a 0x440038119001e 0x260a885af000a))))) (q (q (q (q (w 0x1ac06e820d0439 0x4400780091012 0x1b42004c0070232 0xc4417a4011804a) (w 0xf94121897f00e6 0x9d42ff80110e9e 0x4c3a485670006 0x17dc0ca8191040a)) (q (w 0x684035800d0ba6 0x1b3c39e84ab055e 0x3c33880050e3e 0x1aac11882730d1e) (w 0x240038119002e 0x3c004867100be 0x3608c80068013 0xf14404833d0f7d))) (q (q (w 0x9c00382e90776 0x9a006c009001a 0x2b4003876f0232 0x1a3a007c001023a) (w 0x3435580b10232 0x260038009001e 0x360048015003d 0x62c33080bb1391)) (q (w 0x17434c823101ba 0x340038001023a 0x9c40e7828c801f 0x13ec003807b0a4e) (w 0x4e0bd8b108023 0x3c004808f0035 0x274c0528012802b 0xf142a7846b01c2)))) (q (q (w 0x24003815b09f6 0x841c181d88027 0x19ac331801104ea 0x374035818b03f2) (w 0x5400180131012 0x13ec003800b12de 0x2405785e3001e 0x240348005001a)) (q (w 0x2340924003800e 0x402e86990462 0x277c0014001800e 0x240018001000e) (w 0x3800900d2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h29 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h112 h125 h128
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u78 := (R u109 (R u79 (R u77 Z648 77) 79) 109)
  have u73 := (R u109 (R u79 (R u77 Z657 77) 79) 109)
  have u69 := (R u109 (R u79 (R u77 Z659 77) 79) 109)
  have u93 := (R u109 (R u79 (R u77 Z660 77) 79) 109)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u29 Z1557 29) 32) 63)
  have good : Claims4 f s2394477 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1401 32),Z2598,Z3801⟩,⟨Z528,Z1778,Z2787,Z3928⟩,⟨Z952,(R Z2005 u111 111),(R u127 Z3063 127),Z4079⟩,⟨(R Z1180 u95 95),(R Z2222 u111 111),Z3496,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1452 29),Z2647,Z3835⟩,⟨Z616,(R u34 Z1802 34),(R u127 Z2847 127),(R Z3953 u78 78)⟩,⟨Z995,(R u112 Z2045 112),Z3117,Z4113⟩,⟨Z1224,(R u112 Z2261 112),Z3579,Z1224⟩⟩,⟨⟨Z307,(R (R (R Z1549 u78 78) u93 93) u96 96),Z2691,Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u45 45),(R Z2906 u128 128),Z4002⟩,⟨(R u29 Z1043 29),(R (R (R Z2114 u73 73) u97 97) u121 121),(R (R Z3225 u125 125) u128 128),Z4151⟩,⟨(R u18 Z1297 18),(R u112 (R u109 Z2356 109) 112),Z3637,(R u18 Z1297 18)⟩⟩,⟨⟨Z378,(R u98 Z1735 98),(R Z2750 u125 125),Z3901⟩,⟨(R u82 Z914 82),(R u98 Z1937 98),(R u57 Z2972 57),Z4027⟩,⟨(R u82 Z1120 82),Z2174,Z3321,(R u82 Z1120 82)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3721,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z1410,(R (R Z2619 u55 55) u59 59),Z3809⟩,⟨(R u79 Z545 79),Z1789,Z2795,Z3934⟩,⟨Z963,(R Z2010 u111 111),Z3085,Z4091⟩,⟨(R u32 Z1187 32),Z2233,Z3536,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z165 u2 2),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),Z2655,Z3847⟩,⟨(R u79 Z755 79),(R u98 Z1827 98),Z2855,(R Z3957 u78 78)⟩,⟨(R u82 Z1000 82),(R u112 Z2052 112),Z3121,Z4119⟩,⟨(R Z1234 u96 96),(R u112 Z2267 112),Z3594,(R Z1234 u96 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1620 32),Z2700,Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),(R u109 Z1892 109),(R Z2911 u128 128),Z4008⟩,⟨(R (R Z1075 u69 69) u93 93),(R u34 Z2125 34),(R u63 Z3235 63),Z4156⟩,⟨(R u82 Z1316 82),(R u109 Z2363 109),Z3651,(R u82 Z1316 82)⟩⟩,⟨⟨Z403,(R u98 Z1740 98),Z2755,Z3911⟩,⟨Z924,(R u98 Z1949 98),Z3004,Z4032⟩,⟨Z1130,Z2185,Z3331,Z1130⟩,⟨Z1375,(R (R Z2538 u97 97) u121 121),Z3763,Z1375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1423,Z2630,Z3823⟩,⟨Z558,(R Z1793 u97 97),Z2804,Z3939⟩,⟨Z970,Z2018,(R Z3092 u59 59),Z4101⟩,⟨(R u32 Z1196 32),Z2252,Z3543,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 (R u29 Z1503 29) 32),Z2670,Z3858⟩,⟨(R u32 Z789 32),(R u98 Z1838 98),(R Z2881 u55 55),Z3982⟩,⟨(R u82 Z1011 82),Z2056,Z3197,Z4141⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u109 Z2307 109),Z3615,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨Z336,(R u32 (R Z1629 u31 31) 32),(R (R Z2726 u55 55) u61 61),Z3883⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4014⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),(R u63 Z3265 63),Z4161⟩,⟨(R u82 Z1325 82),(R u112 Z2472 112),Z3683,(R u82 Z1325 82)⟩⟩,⟨⟨Z471,Z1751,Z2767,Z3916⟩,⟨Z936,(R Z1981 u55 55),(R Z3013 u121 121),Z4039⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2196 u59 59),Z3341,(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1390 u95 95),(R u34 (R u18 Z2557 18) 34),Z3784,(R Z1390 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1436,Z2643,Z3829⟩,⟨Z608,(R Z1798 u97 97),(R u127 Z2840 127),(R Z3944 u78 78)⟩,⟨(R u18 Z981 18),(R u112 Z2039 112),Z3099,Z4108⟩,⟨(R u32 Z1202 32),(R u112 Z2256 112),Z3574,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1512 32),Z2680,Z3862⟩,⟨(R u112 (R u79 Z810 79) 112),Z1850,Z2891,Z3993⟩,⟨(R u29 Z1032 29),(R u57 Z2067 57),(R Z3201 u61 61),Z4145⟩,⟨(R u57 (R u29 Z1254 29) 57),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3620,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R u79 Z346 79),(R u34 (R u1 Z1666 1) 34),Z2745,Z3895⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),(R u57 Z2966 57),Z4020⟩,⟨(R u82 Z1107 82),Z2166,(R u63 (R u32 Z3271 32) 63),(R u82 Z1107 82)⟩,⟨(R u82 Z1332 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3697,(R u82 Z1332 82)⟩⟩,⟨⟨Z515,Z1765,Z2779,Z3921⟩,⟨Z941,Z1985,(R u127 Z3050 127),Z4045⟩,⟨Z1161,(R Z2217 u111 111),Z3489,Z1161⟩,⟨Z1394,(R u98 (R u82 Z2583 82) 98),Z3791,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1404,Z2604,Z3803⟩,⟨Z532,Z1779,Z2788,Z3929⟩,⟨Z960,(R Z2006 u111 111),(R Z3068 u121 121),Z4081⟩,⟨(R Z1181 u95 95),Z2223,Z3498,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2652,Z3837⟩,⟨Z617,(R u34 Z1810 34),(R u127 Z2849 127),(R Z3954 u78 78)⟩,⟨(R u82 Z997 82),(R u112 Z2046 112),(R Z3118 u128 128),Z4116⟩,⟨(R Z1229 u96 96),(R u112 Z2262 112),Z3589,(R Z1229 u96 96)⟩⟩,⟨⟨Z310,(R (R (R Z1550 u78 78) u93 93) u96 96),Z2696,Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1880 109),(R Z2907 u128 128),Z4004⟩,⟨Z1053,Z2117,(R (R Z3226 u125 125) u128 128),Z4152⟩,⟨(R u18 Z1299 18),(R u112 (R u109 Z2357 109) 112),Z3639,(R u18 Z1299 18)⟩⟩,⟨⟨Z384,(R u98 Z1736 98),(R Z2751 u125 125),Z3906⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),Z2984,Z4028⟩,⟨(R u82 Z1121 82),Z2175,Z3325,(R u82 Z1121 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2488,Z3722,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1412 32),(R (R Z2620 u55 55) u59 59),Z3810⟩,⟨(R u79 Z555 79),Z1790,Z2799,Z3935⟩,⟨Z964,Z2011,Z3086,Z4093⟩,⟨(R u32 Z1190 32),Z2239,Z3538,(R u32 Z1190 32)⟩⟩,⟨⟨Z176,Z1500,Z2656,Z3848⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u98 Z1828 98),Z2859,(R Z3959 u78 78)⟩,⟨(R u82 Z1007 82),Z2053,(R Z3122 u128 128),Z4120⟩,⟨Z1235,(R u112 Z2268 112),Z3596,Z1235⟩⟩,⟨⟨Z332,(R u32 Z1623 32),(R (R Z2721 u55 55) u61 61),Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1901 u69 69) u97 97),(R u57 Z2921 57),Z4009⟩,⟨Z1076,(R u34 Z2134 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4157⟩,⟨(R u82 Z1319 82),(R u112 Z2367 112),Z3661,(R u82 Z1319 82)⟩⟩,⟨⟨Z405,(R u98 Z1742 98),Z2756,Z3912⟩,⟨Z926,Z1958,Z3007,Z4033⟩,⟨Z1135,(R Z2191 u59 59),Z3333,Z1135⟩,⟨Z1387,(R (R Z2539 u97 97) u121 121),Z3765,Z1387⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1424,Z2640,Z3826⟩,⟨Z565,(R Z1794 u97 97),Z2805,(R Z3941 u78 78)⟩,⟨(R u18 Z971 18),Z2021,(R Z3093 u59 59),Z4103⟩,⟨(R u32 Z1197 32),Z2253,Z3564,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z193 u66 66),(R u32 (R u29 Z1504 29) 32),Z2673,Z3859⟩,⟨(R u32 Z791 32),(R u98 Z1839 98),(R Z2883 u55 55),Z3983⟩,⟨(R u82 Z1012 82),(R u112 Z2057 112),(R Z3198 u61 61),Z4142⟩,⟨(R u29 Z1247 29),(R u109 (R u77 Z2309 77) 109),Z3616,(R u29 Z1247 29)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 (R Z1630 u31 31) 32),Z2729,Z3884⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4015⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),(R u63 Z3266 63),Z4163⟩,⟨(R u82 Z1328 82),(R u112 Z2474 112),Z3684,(R u82 Z1328 82)⟩⟩,⟨⟨Z475,Z1752,Z2768,Z3917⟩,⟨Z937,(R Z1982 u55 55),(R Z3015 u121 121),Z4042⟩,⟨(R (R Z1154 u31 31) u55 55),Z2198,Z3353,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1391,(R u34 (R u18 Z2560 18) 34),Z3786,Z1391⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1440,Z2644,Z3830⟩,⟨Z613,Z1799,(R u127 Z2841 127),(R Z3947 u78 78)⟩,⟨(R u18 Z983 18),Z2040,Z3100,Z4109⟩,⟨Z1212,Z2257,Z3575,Z1212⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),(R u32 Z1513 32),Z2681,Z3866⟩,⟨(R u112 (R u79 Z812 79) 112),Z1852,Z2897,Z3994⟩,⟨(R u29 Z1037 29),(R u57 Z2080 57),Z3220,Z4146⟩,⟨(R (R (R Z1286 u73 73) u93 93) u121 121),Z2329,Z3632,(R (R (R Z1286 u73 73) u93 93) u121 121)⟩⟩,⟨⟨(R Z349 u69 69),(R u34 (R u1 Z1668 1) 34),(R Z2747 u125 125),(R Z3896 u78 78)⟩,⟨(R u82 Z909 82),(R u34 Z1924 34),(R u57 Z2968 57),Z4022⟩,⟨(R u82 Z1109 82),Z2170,(R u63 (R u32 Z3273 32) 63),(R u82 Z1109 82)⟩,⟨Z1341,(R u112 (R Z2483 u111 111) 112),Z3703,Z1341⟩⟩,⟨⟨Z520,Z1768,Z2781,Z3922⟩,⟨Z948,Z1987,(R u127 Z3051 127),Z4046⟩,⟨(R Z1176 u95 95),(R Z2218 u111 111),Z3491,(R Z1176 u95 95)⟩,⟨(R u32 Z1395 32),(R u98 (R u82 Z2586 82) 98),Z3794,(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1406 32),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R u79 Z543 79),Z1780,Z2793,Z3932⟩,⟨Z961,(R Z2008 u111 111),Z3071,Z4087⟩,⟨Z1182,Z2226,Z3500,Z1182⟩⟩,⟨⟨Z139,(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),Z2653,Z3839⟩,⟨(R u79 (R u77 Z751 77) 79),(R u34 Z1813 34),(R u127 Z2850 127),(R Z3955 u78 78)⟩,⟨(R u82 Z998 82),Z2047,(R Z3119 u128 128),Z4117⟩,⟨(R Z1232 u96 96),Z2265,Z3591,(R Z1232 u96 96)⟩⟩,⟨⟨Z316,(R u32 Z1617 32),Z2697,Z3876⟩,⟨(R u18 (R u1 Z840 1) 18),Z1881,(R Z2909 u128 128),Z4005⟩,⟨(R (R Z1070 u69 69) u93 93),(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128),Z4153⟩,⟨(R u18 Z1303 18),(R u112 (R u109 Z2358 109) 112),Z3641,(R u18 Z1303 18)⟩⟩,⟨⟨Z386,(R u98 Z1737 98),(R Z2752 u125 125),Z3907⟩,⟨Z917,(R u98 Z1943 98),Z2991,Z4029⟩,⟨Z1126,Z2177,Z3327,Z1126⟩,⟨(R (R Z1366 u31 31) u59 59),(R u57 Z2499 57),Z3724,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1413 32),Z2622,Z3813⟩,⟨(R u79 Z556 79),Z1791,Z2800,Z3936⟩,⟨Z966,Z2014,Z3088,Z4095⟩,⟨(R u32 Z1191 32),Z2243,Z3539,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z188 u66 66),(R u32 (R u29 Z1501 29) 32),Z2664,Z3849⟩,⟨Z777,(R u98 Z1836 98),Z2872,(R Z3960 u78 78)⟩,⟨(R u82 Z1009 82),(R u112 Z2054 112),(R Z3123 u128 128),Z4122⟩,⟨(R u57 Z1239 57),Z2269,Z3613,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 (R Z1627 u31 31) 32),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R u57 Z2922 57),Z4010⟩,⟨(R u18 Z1081 18),(R u98 Z2145 98),(R u127 Z3257 127),Z4158⟩,⟨(R u82 Z1322 82),(R u112 Z2369 112),Z3665,(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2757,Z3913⟩,⟨Z934,Z1969,Z3010,Z4036⟩,⟨Z1141,(R Z2193 u59 59),Z3335,Z1141⟩,⟨(R Z1388 u95 95),Z2541,Z3773,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1429,Z2641,Z3827⟩,⟨Z575,(R Z1795 u97 97),(R u127 Z2834 127),(R Z3942 u78 78)⟩,⟨(R u18 Z972 18),Z2027,(R Z3094 u59 59),Z4106⟩,⟨(R u32 Z1199 32),(R u112 Z2254 112),Z3566,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u29 Z1509 29),Z2678,Z3860⟩,⟨(R u32 Z794 32),(R u98 Z1840 98),(R Z2884 u55 55),Z3984⟩,⟨Z1023,Z2060,(R Z3199 u61 61),Z4143⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u109 (R u77 Z2311 77) 109),Z3617,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨(R u79 Z344 79),(R u32 (R Z1631 u31 31) 32),Z2732,Z3885⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4016⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),(R u63 (R u32 Z3268 32) 63),Z4164⟩,⟨(R u82 Z1329 82),(R u112 Z2476 112),Z3686,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z1763,Z2776,(R Z3918 u78 78)⟩,⟨Z938,(R Z1983 u55 55),(R Z3016 u121 121),Z4043⟩,⟨(R (R Z1155 u31 31) u55 55),Z2199,Z3395,(R (R Z1155 u31 31) u55 55)⟩,⟨(R Z1392 u95 95),(R u34 (R u18 Z2561 18) 34),Z3787,(R Z1392 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1441 u96 96),Z2645,Z3832⟩,⟨Z614,(R u34 Z1800 34),(R u127 Z2843 127),(R Z3949 u78 78)⟩,⟨(R u18 Z985 18),(R u112 Z2042 112),Z3111,Z4110⟩,⟨Z1215,Z2258,Z3577,Z1215⟩⟩,⟨⟨Z300,(R u32 Z1516 32),Z2682,Z3868⟩,⟨(R u112 Z821 112),Z1855,Z2901,Z3995⟩,⟨(R u29 Z1038 29),(R Z2086 u45 45),Z3221,Z4149⟩,⟨(R u18 Z1290 18),Z2348,Z3633,(R u18 Z1290 18)⟩⟩,⟨⟨Z363,(R u34 (R u1 Z1669 1) 34),(R Z2748 u125 125),Z3899⟩,⟨(R u82 Z910 82),(R u98 Z1932 98),(R u57 Z2969 57),Z4023⟩,⟨(R u82 Z1113 82),Z2171,Z3317,(R u82 Z1113 82)⟩,⟨Z1343,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3718,Z1343⟩⟩,⟨⟨Z521,Z1770,Z2782,Z3923⟩,⟨Z949,Z1988,(R u127 Z3061 127),Z4048⟩,⟨(R Z1177 u95 95),(R Z2219 u111 111),Z3493,(R Z1177 u95 95)⟩,⟨(R u32 Z1399 32),(R u98 (R u82 Z2587 82) 98),Z3799,(R u32 Z1399 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u32 Z1407 32),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R u79 Z544 79),Z1781,Z2794,Z3933⟩,⟨Z962,(R Z2009 u111 111),Z3083,Z4088⟩,⟨(R u32 Z1184 32),Z2231,Z3510,(R u32 Z1184 32)⟩⟩,⟨⟨Z158,(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),Z2654,Z3841⟩,⟨(R u79 (R u77 Z752 77) 79),(R u98 Z1826 98),(R u127 Z2852 127),(R Z3956 u78 78)⟩,⟨(R u82 Z999 82),(R u112 Z2051 112),(R Z3120 u128 128),Z4118⟩,⟨(R Z1233 u96 96),(R u112 Z2266 112),Z3593,(R Z1233 u96 96)⟩⟩,⟨⟨Z319,(R u32 Z1618 32),Z2699,Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1886 109),(R Z2910 u128 128),Z4006⟩,⟨(R (R Z1074 u69 69) u93 93),(R u34 Z2122 34),(R Z3229 u128 128),Z4154⟩,⟨Z1311,(R u109 Z2361 109),Z3644,Z1311⟩⟩,⟨⟨Z387,(R u98 Z1739 98),Z2753,Z3910⟩,⟨Z922,(R u98 Z1948 98),Z3003,Z4030⟩,⟨Z1129,Z2183,Z3328,Z1129⟩,⟨(R (R Z1367 u31 31) u59 59),Z2511,Z3756,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1414,Z2626,Z3817⟩,⟨(R u79 Z557 79),Z1792,Z2802,Z3938⟩,⟨Z967,Z2017,Z3091,Z4099⟩,⟨Z1192,(R u112 Z2250 112),Z3540,Z1192⟩⟩,⟨⟨(R Z190 u66 66),(R u32 (R u29 Z1502 29) 32),Z2665,Z3854⟩,⟨Z788,(R u98 Z1837 98),(R Z2880 u55 55),Z3981⟩,⟨(R u82 Z1010 82),(R u112 Z2055 112),Z3177,Z4123⟩,⟨(R u29 Z1241 29),Z2273,Z3614,(R u29 Z1241 29)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 (R Z1628 u31 31) 32),(R (R Z2724 u55 55) u61 61),Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4013⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128),Z4160⟩,⟨(R u82 Z1323 82),(R u63 Z2399 63),Z3680,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1746,Z2762,Z3914⟩,⟨Z935,(R Z1979 u55 55),(R Z3012 u121 121),Z4038⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2195 u59 59),Z3339,(R (R Z1151 u31 31) u55 55)⟩,⟨(R Z1389 u95 95),(R u34 (R u18 Z2551 18) 34),Z3774,(R Z1389 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1430,Z2642,Z3828⟩,⟨Z597,(R Z1796 u97 97),(R u127 Z2837 127),(R Z3943 u78 78)⟩,⟨(R u18 Z974 18),Z2030,(R Z3096 u59 59),Z4107⟩,⟨(R u32 Z1200 32),(R u112 Z2255 112),Z3572,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z207 1),(R u29 Z1510 29),Z2679,Z3861⟩,⟨(R u79 Z808 79),(R u98 Z1841 98),Z2888,Z3989⟩,⟨(R u29 Z1025 29),Z2064,(R Z3200 u61 61),Z4144⟩,⟨(R u57 Z1251 57),(R u109 (R u77 Z2320 77) 109),Z3619,(R u57 Z1251 57)⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1663 1) 34),Z2736,Z3886⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z2965,Z4017⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),(R u63 Z3269 63),Z4167⟩,⟨(R u82 Z1331 82),(R u112 Z2479 112),Z3688,(R u82 Z1331 82)⟩⟩,⟨⟨Z512,Z1764,Z2778,Z3920⟩,⟨Z940,(R Z1984 u55 55),(R u127 Z3049 127),Z4044⟩,⟨Z1158,Z2211,Z3488,Z1158⟩,⟨(R Z1393 u95 95),(R u98 (R u82 Z2577 82) 98),Z3789,(R Z1393 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1446 u96 96),Z2646,Z3833⟩,⟨Z615,(R u34 Z1801 34),(R u127 Z2846 127),(R Z3950 u78 78)⟩,⟨(R u18 Z986 18),Z2043,Z3113,Z4112⟩,⟨Z1218,Z2259,Z3578,Z1218⟩⟩,⟨⟨Z304,(R (R (R Z1547 u78 78) u93 93) u96 96),Z2690,Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1874 u45 45),Z2904,Z3996⟩,⟨Z1039,(R u109 Z2091 109),(R (R Z3224 u125 125) u128 128),Z4150⟩,⟨(R u18 Z1293 18),Z2349,Z3635,(R u18 Z1293 18)⟩⟩,⟨⟨Z377,(R u34 (R Z1729 u2 2) 34),Z2749,Z3900⟩,⟨(R u82 Z912 82),(R u98 Z1936 98),(R u57 Z2971 57),Z4026⟩,⟨(R u82 Z1115 82),Z2172,Z3318,(R u82 Z1115 82)⟩,⟨Z1344,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3719,Z1344⟩⟩,⟨⟨Z522,Z1777,Z2783,Z3926⟩,⟨Z951,Z1997,(R u127 Z3062 127),Z4049⟩,⟨(R Z1179 u95 95),(R Z2221 u111 111),Z3495,(R Z1179 u95 95)⟩,⟨(R u32 Z1400 32),Z2594,Z3800,(R u32 Z1400 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
