import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2577436 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369617486) (lf 90119) (lf 90119)) (lf 106114751783057) (lf 50033618214931) (lf 3309861)) (node (lf 1204243) (lf 66524279136281) (lf 1810525) (lf 3424615)) (node (lf 12550627467) (lf 103916399665309) (lf 7047274537) (lf 105563317338136)) (node (lf 3288670247) (lf 7047094345) (lf 133605831098546) (lf 14631157850))) (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 102816619585683) (lf 696403) (lf 3391803)) (node (lf 14161436819) (lf 136901614280857) (lf 139103053652125) (lf 3482023)) (node (lf 1237135) (lf 1441187618913452080) (lf 1630361895557480490) (lf 102265050841116)) (node (lf 58827831861259) (lf 99739700883462732043010058) (lf 139104933028021) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 133056342933606) (lf 1138699) (lf 1138699)) (lf 12685058227) (lf 118211661586583) (lf 3260741)) (node (lf 100615582834823) (lf 1414163272302936090) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 811043) (lf 630857) (lf 139104127639725) (lf 12214255651)) (node (lf 4094042157) (lf 7315628109) (lf 2072701) (lf 138550948364346))) (node (node (lf 43431850270727) (lf 101717107957911) (lf 1794139) (lf 3359067)) (node (lf 828746454143238280) (lf 68723839311931) (lf 57731273482279) (lf 13087408144)) (node (lf 1368103) (lf 56630151012359) (lf 202317387923504) (lf 15436374118)) (node (lf 11745452199) (lf 936862535504150670) (lf 3285391) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 136353267253326) (lf 1335431) (lf 1335431)) (lf 63225610018867) (lf 102158438002440724053245970) (lf 3326247)) (node (lf 3422773267) (lf 66524816023593) (lf 6241869853) (lf 3359083)) (node (lf 120409073868939) (lf 139100906021021) (lf 136904835915977) (lf 117657945423896)) (node (lf 7046897705) (lf 13490512009) (lf 68727329415253) (lf 15704899690))) (node (node (node (lf 11208351879) (lf 138553095848026) (lf 11208351879) (lf 11208351879)) (lf 6863008549520194945170) (lf 696341) (lf 3277117)) (node (lf 10182981059645284720658) (lf 136901614182553) (lf 1135028616763637916) (lf 3539315)) (node (lf 1581213) (lf 12953559225) (lf 15772442827) (lf 113260167282716)) (node (lf 96218878664843) (lf 120410282221707) (lf 2039929) (lf 138550679928886))) (node (node (node (lf 2885902347) (lf 136355146301546) (lf 2885902347) (lf 2885902347)) (lf 16443187381) (lf 14430027926) (lf 3211591)) (node (lf 14429642899) (lf 103916399583387) (lf 8929278099347788546210) (lf 3441023)) (node (lf 1859747) (lf 1745091) (lf 1925327) (lf 12885426211)) (node (lf 11879686315) (lf 15906513101) (lf 1711436585663037500) (lf 117660629778496))) (node (node (lf 113809185431687) (lf 101167352135830) (lf 12765570287955625000986) (lf 3244381)) (node (lf 50031738724379) (lf 68723570860077) (lf 1612345848116068390) (lf 9664503824)) (node (lf 10847144904496058220550) (lf 118211393167559) (lf 64329148424243) (lf 16241680498)) (node (lf 35737416605713) (lf 5436465225) (lf 3449251) (lf 1876163)))) (node (node (node (node (lf 1597579) (lf 15369683030) (lf 1597579) (lf 1597579)) (lf 63225610002451) (lf 133605361377491) (lf 3309873)) (node (lf 10403094675) (lf 136901614297269) (lf 8389369933) (lf 3178861)) (node (lf 10478164998020038606868) (lf 139101174472861) (lf 1049465172316979368) (lf 128653061865496)) (node (lf 15637749927) (lf 1663051) (lf 112434528969722038816768052) (lf 102266795671606))) (node (node (node (lf 13356032135) (lf 15705350250) (lf 13356032135) (lf 13356032135)) (lf 4094074931) (lf 16443482325) (lf 3408193)) (node (lf 1237015) (lf 9150449853405433495704) (lf 778319) (lf 3252619)) (node (lf 10537345169) (lf 581699) (lf 1941613) (lf 15369207836)) (node (lf 129205167055019) (lf 8634058124478226456770) (lf 1693419988130267192) (lf 117660227125306))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 1499191) (lf 991319) (lf 3244363)) (node (lf 14429905047) (lf 103366643826842) (lf 893029) (lf 83572547584016)) (node (lf 1482915) (lf 1876173) (lf 1695919) (lf 13825761358)) (node (lf 15906250925) (lf 44535523139655) (lf 139104597410012) (lf 126456722931776))) (node (node (lf 13892706443) (lf 35737953558581) (lf 121510733439131) (lf 3473761)) (node (lf 14698127515) (lf 68723839311917) (lf 15638257863) (lf 136349106503696)) (node (lf 127005875314855) (lf 127008023109831) (lf 1666395641519685682) (lf 16912769148)) (node (lf 4362477609) (lf 663625) (lf 3383707) (lf 16241279043)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 102816619602099) (lf 8929206034056162730178) (lf 3359031)) (node (lf 12013723795) (lf 136901614297257) (lf 139103053766869) (lf 3375473)) (node (lf 14832607389) (lf 9298010295745849426076) (lf 58830516477995) (lf 10469269532)) (node (lf 15637749897) (lf 58829979639883) (lf 136905641320629) (lf 117659958689846))) (node (node (node (lf 110511187370119) (lf 16644874360) (lf 110511187370119) (lf 110511187370119)) (lf 7852204085) (lf 5839151175) (lf 3547567)) (node (lf 100615582834835) (lf 33539064422427) (lf 761937) (lf 3187075)) (node (lf 105563586494608) (lf 1630403) (lf 68726792478765) (lf 136349911810076)) (node (lf 8633913991695749628042) (lf 5436448843) (lf 16712106168) (lf 126456320278586))) (node (node (lf 7453250302387237781643) (lf 1396146674501828630) (lf 991305) (lf 3162451)) (node (lf 1677910025) (lf 1548349) (lf 1941733) (lf 11678122000)) (node (lf 1482925) (lf 56630151028807) (lf 7315529777) (lf 14631067738)) (node (lf 97318524510351) (lf 114912858300559) (lf 3129438) (lf 138551351017536))) (node (node (lf 13892968591) (lf 35737953558553) (lf 120960977617050) (lf 3162467)) (node (lf 120407060603019) (lf 106115557187765) (lf 1044962122311188646) (lf 10939990040)) (node (lf 6715398561535624495238) (lf 1646665) (lf 133605898215603) (lf 1425475)) (node (lf 106114751783085) (lf 50033618231379) (lf 3522845) (lf 16913031292))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 126457662455886) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 797232803100295312) (lf 63227757748243) (lf 3326245)) (node (lf 5570207763) (lf 35737953542169) (lf 6241869909) (lf 3457383)) (node (lf 14698111115) (lf 139100906021045) (lf 8121032777) (lf 10201096216)) (node (lf 3825541159) (lf 860233) (lf 2007157) (lf 1425509))) (node (node (node (lf 4765048839) (lf 128657491050586) (lf 4765048839) (lf 4765048839)) (lf 133603213631667) (lf 7852433491) (lf 3440955)) (node (lf 7748434236364146507923) (lf 106115288604825) (lf 1135028616763703500) (lf 3391859)) (node (lf 10335993998) (lf 175926223011896) (lf 15906726115) (lf 105563585773596)) (node (lf 10994520700901422022666) (lf 99740291233316286277107722) (lf 9150688575524852891828) (lf 128655075131446))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 12148170901) (lf 14430126278) (lf 3293509)) (node (lf 118207768879239) (lf 1414162721943142426) (lf 106994141370980030466244642) (lf 3359103)) (node (lf 1368227) (lf 11953940565911115726914) (lf 1135037413930598604) (lf 12215148598)) (node (lf 3288702989) (lf 14832738507) (lf 68727329366109) (lf 12885450816))) (node (node (lf 96216999387275) (lf 100617327796375) (lf 51133398278219) (lf 3391835)) (node (lf 1269787) (lf 33539064504349) (lf 56631493189671) (lf 113259361976336)) (node (lf 56628540153895) (lf 56630687883271) (lf 202317119488048) (lf 15704342563)) (node (lf 11745452175) (lf 1712209) (lf 3293443) (lf 14630469699)))) (node (node (node (node (lf 1597575) (lf 138552290541646) (lf 1597575) (lf 1597575)) (lf 63225878454323) (lf 120410953392339) (lf 3162411)) (node (lf 5570256915) (lf 66524816023577) (lf 68725718605853) (lf 3391851)) (node (lf 8043618171440365453450) (lf 139101174472885) (lf 136904835915945) (lf 119856968712216)) (node (lf 11879653543) (lf 15638077641) (lf 68727329415221) (lf 16241770610))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 8929043885775664726162) (lf 7852499029) (lf 3326269)) (node (lf 954848893111279762) (lf 7084382990303170461848) (lf 1135028616360984732) (lf 3277173)) (node (lf 1253521) (lf 12953559217) (lf 15772442795) (lf 117658213859356)) (node (lf 102815948431499) (lf 129207314800843) (lf 8121131113) (lf 105565599039546))) (node (node (node (lf 5033385995) (lf 138554169589866) (lf 5033385995) (lf 5033385995)) (lf 16443220149) (lf 118211594469526) (lf 3293511)) (node (lf 118209782145171) (lf 102816351084699) (lf 1876069) (lf 3473791)) (node (lf 10773348927599370633250) (lf 1679561) (lf 1925295) (lf 12886237248)) (node (lf 12684992683) (lf 15906611405) (lf 1711436585662906428) (lf 119859653066816))) (node (node (lf 11745239183) (lf 101167352037526) (lf 12765570287955624935450) (lf 3318163)) (node (lf 10537361555) (lf 68723570860061) (lf 1612345298024710182) (lf 126453501706256)) (node (lf 100617059377319) (lf 113812943986823) (lf 63228563054643) (lf 16643981347)) (node (lf 4362477613) (lf 663631) (lf 3482023) (lf 15436636262)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 63225878437907) (lf 120410953375891) (lf 3162419)) (node (lf 12013707411) (lf 106115288719529) (lf 6241755165) (lf 3244397)) (node (lf 10478164998020038606860) (lf 139100905971869) (lf 1117020815994978472) (lf 133051108442136)) (node (lf 12416589993) (lf 50033081294923) (lf 112434676543674628493180980) (lf 105565330604086))) (node (node (node (lf 7305658333200028598407) (lf 16241279077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7852171315) (lf 14832803989) (lf 3473729)) (node (lf 30238247673863) (lf 9150449853405299277976) (lf 6376087639) (lf 3375481)) (node (lf 12953297049) (lf 614467) (lf 8389501035) (lf 126454307012636)) (node (lf 129205167022219) (lf 8043708269824413548682) (lf 136905641238713) (lf 119859250413626))) (node (node (lf 11476885643) (lf 31339772796967) (lf 712729) (lf 3359055)) (node (lf 118209782145159) (lf 103366643761306) (lf 958565) (lf 85771570872336)) (node (lf 1417385) (lf 1876181) (lf 128658297176238) (lf 14362001443)) (node (lf 15906349229) (lf 12322848423588720623686) (lf 139104597409980) (lf 128655746220096))) (node (node (lf 113811198697611) (lf 31339772813337) (lf 121510733373595) (lf 3490145)) (node (lf 102814874558611) (lf 68723839311901) (lf 15638257831) (lf 138548129792016)) (node (lf 100617059360903) (lf 118211393151111) (lf 1666395090623021106) (lf 12215238710)) (node (lf 3288670225) (lf 663569) (lf 3457297) (lf 16241942642)))) (node (node (node (node (lf 1543626759) (lf 138552827412566) (lf 1543626759) (lf 1543626759)) (lf 100617462112403) (lf 8043744303020015894674) (lf 3408183)) (node (lf 14161207443) (lf 136901614297241) (lf 139103053766861) (lf 3408241)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 1630362445917470794) (lf 10940022812)) (node (lf 8560118009301034123400) (lf 50033081278475) (lf 139104664576213) (lf 119858981978166))) (node (node (node (lf 756688309946753158) (lf 16912449637) (lf 756688309946753158) (lf 756688309946753158)) (lf 7852236853) (lf 5839151127) (lf 3178821)) (node (lf 10268893319) (lf 32439015923739) (lf 193520355475536) (lf 3219847)) (node (lf 319523) (lf 1663171) (lf 8389501005) (lf 138548935098396)) (node (lf 1417261) (lf 6241755211) (lf 136905574121656) (lf 128655343566906))) (node (node (lf 918820095555379338) (lf 1396146674501730326) (lf 598041) (lf 3424599)) (node (lf 3825410069) (lf 35738222026805) (lf 2007269) (lf 100065222246416)) (node (lf 1876141) (lf 56630687899719) (lf 7047094321) (lf 1876003)) (node (lf 11879702699) (lf 13893198023) (lf 3162371) (lf 13825065027))) (node (node (lf 7600842263877932630150) (lf 66524816023607) (lf 120960977551514) (lf 3309923)) (node (lf 120409073885339) (lf 106115557187757) (lf 1908841) (lf 11678187544)) (node (lf 8486285992611741450374) (lf 598087) (lf 134156727894226) (lf 1597614)) (node (lf 97318524526737) (lf 63227757764691) (lf 3178789) (lf 117661569302606))))) (node (node (node (node (node (lf 1138823) (lf 128656685744206) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 63228026183699) (lf 3162407)) (node (lf 3422740499) (lf 66524816023605) (lf 6241869901) (lf 3309929)) (node (lf 14698373275) (lf 103916399599773) (lf 8121032745) (lf 13087473688)) (node (lf 3825606697) (lf 14027399367) (lf 68727597867123) (lf 1876142))) (node (node (node (lf 13355786375) (lf 133055537627226) (lf 13355786375) (lf 13355786375)) (lf 133602945163411) (lf 761941) (lf 3473723)) (node (lf 15944596496403) (lf 136902151184553) (lf 995415378645057692) (lf 3424627)) (node (lf 1286297) (lf 175926223011888) (lf 15906726059) (lf 10469531676)) (node (lf 10994736873683535806474) (lf 120410416455883) (lf 9298262528114529304756) (lf 133053121708086))) (node (node (node (lf 2885804043) (lf 138553901154406) (lf 2885804043) (lf 2885804043)) (lf 16443154611) (lf 14430126230) (lf 3342661)) (node (lf 118209782161559) (lf 103916399648939) (lf 8634112179769926238370) (lf 3383707)) (node (lf 1400995) (lf 1646787) (lf 1067481769849749676) (lf 12482723875)) (node (lf 7315267629) (lf 15906480331) (lf 68727329366077) (lf 13087801408))) (node (node (lf 113809185431691) (lf 828762948696850582) (lf 51133398212635) (lf 3473755)) (node (lf 32437539397651) (lf 68723570860085) (lf 1612345848116297798) (lf 117657408552976)) (node (lf 56628540137479) (lf 98530627489893313900199942) (lf 1990771) (lf 15704809578)) (node (lf 792729753094504590) (lf 5436465229) (lf 3326211) (lf 14631329882)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 32439284424723) (lf 133605092925651) (lf 3195179)) (node (lf 5570453523) (lf 106115288719541) (lf 8389369941) (lf 3441003)) (node (lf 1286173) (lf 106115557073053) (lf 136904835670185) (lf 10201374744)) (node (lf 12416524455) (lf 15638012041) (lf 68727597867093) (lf 16644423800))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 8929061900174174208146) (lf 14832804051) (lf 3350935)) (node (lf 954862087250813074) (lf 9150449853405433594008) (lf 778331) (lf 3309941)) (node (lf 1581209) (lf 12953526449) (lf 129207851638955) (lf 119857237147676)) (node (lf 129205167038635) (lf 120410416439435) (lf 8121131065) (lf 13087752250))) (node (node (node (lf 5033517067) (lf 136355683172466) (lf 5033517067) (lf 5033517067)) (lf 16443154581) (lf 712789) (lf 3342663)) (node (lf 12282159239) (lf 846779546229620890) (lf 827491) (lf 3506559)) (node (lf 1384611) (lf 1745097) (lf 1892559) (lf 1597603)) (node (lf 15906218155) (lf 14832738445) (lf 1711436585126035516) (lf 12885729344))) (node (node (lf 13892722831) (lf 100617260679318) (lf 12765570287405265141786) (lf 3375457)) (node (lf 10537361547) (lf 35738221977629) (lf 15638257891) (lf 128652524994576)) (node (lf 96218610196615) (lf 127008023060679) (lf 1666395641519816786) (lf 16644333688)) (node (lf 3288702993) (lf 5436465169) (lf 3514795) (lf 15704342595)))) (node (node (node (node (lf 1597587) (lf 128657222615126) (lf 1597587) (lf 1597587)) (lf 92487031301390908245950482) (lf 133605092909203) (lf 3277107)) (node (lf 14161191059) (lf 106115288719513) (lf 8389369885) (lf 3342701)) (node (lf 14832345243) (lf 139100905906333) (lf 1925227) (lf 136349643374616)) (node (lf 15637815465) (lf 58829174317131) (lf 112434676557187076642734132) (lf 13087719478))) (node (node (node (lf 92918464454791) (lf 16242221170) (lf 92918464454791) (lf 92918464454791)) (lf 4094107701) (lf 16443416725) (lf 3506497)) (node (lf 47832446984211) (lf 1531963) (lf 6376087631) (lf 3424633)) (node (lf 12953297041) (lf 680003) (lf 7315742797) (lf 128653330300956)) (node (lf 8633859947400709554314) (lf 8634004080183119200394) (lf 16712106216) (lf 12483076154))) (node (node (lf 13624369291) (lf 31339772796951) (lf 991317) (lf 3457359)) (node (lf 7896026202252887867526) (lf 846779546229620890) (lf 1876195) (lf 9663963152)) (node (lf 1482921) (lf 1026937276964864194) (lf 7315726417) (lf 14362632278)) (node (lf 8707709976289488486540) (lf 12322848423588720623630) (lf 139104597278908) (lf 133053792796736))) (node (node (lf 11745222791) (lf 66524279136309) (lf 120410684874907) (lf 3514795)) (node (lf 120407060603027) (lf 95507501207548606221221916) (lf 15504007367) (lf 85772107743256)) (node (lf 127005875364007) (lf 127008023044231) (lf 134706483716307) (lf 12483674170)) (node (lf 4362477585) (lf 114912858284177) (lf 3522835) (lf 16643981379)))) (node (node (node (node (lf 2617368583) (lf 14630559834) (lf 2617368583) (lf 2617368583)) (lf 133602945179827) (lf 8929188018558074372242) (lf 3424567)) (node (lf 12013756563) (lf 106115288703129) (lf 139103053766813) (lf 3441009)) (node (lf 1269911) (lf 1581121) (lf 1630362445917470762) (lf 11678220316)) (node (lf 1400875) (lf 58829174300683) (lf 139104664576181) (lf 12214640694))) (node (node (node (lf 900812294115631238) (lf 16913309820) (lf 900812294115631238) (lf 900812294115631238)) (lf 93091568025198314593337364) (lf 5839052823) (lf 3195205)) (node (lf 12282175639) (lf 1414163272303001642) (lf 1859683) (lf 3375485)) (node (lf 352291) (lf 1728707) (lf 8389500973) (lf 1425443)) (node (lf 3288703019) (lf 6241787981) (lf 16712007864) (lf 133053390143546))) (node (node (lf 918828891648401546) (lf 1396146124410372118) (lf 991257) (lf 3490135)) (node (lf 12416393367) (lf 35738222026797) (lf 1892455) (lf 102264245534736)) (node (lf 1876149) (lf 56629748359175) (lf 202317388120144) (lf 1876131)) (node (lf 11879702695) (lf 113813078204559) (lf 3187075) (lf 13826023502))) (node (node (lf 1187857) (lf 31339772715033) (lf 990912328639266970) (lf 3342691)) (node (lf 12550627475) (lf 106115557187741) (lf 8121032807) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 7047028807) (lf 134156727894194) (lf 13825851470)) (node (lf 106114751783081) (lf 63228026200147) (lf 3227941) (lf 119860592590926))))) (node (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 32439284441139) (lf 102157552558725185994768402) (lf 3309863)) (node (lf 5570224147) (lf 35737953443865) (lf 8389369947) (lf 3342697)) (node (lf 120409073868947) (lf 139100906021037) (lf 108807751456828358694338600) (lf 113259898847256)) (node (lf 7046832169) (lf 15638012103) (lf 66528306159669) (lf 15436464230))) (node (node (node (lf 10134610055) (lf 136354072559706) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 958549) (lf 3522875)) (node (lf 29139004497941) (lf 136902151184537) (lf 1135028616763703452) (lf 3473779)) (node (lf 1286289) (lf 175926222979120) (lf 130307900334251) (lf 13087506460)) (node (lf 102816082665643) (lf 129207314784459) (lf 9298276040562678857908) (lf 136351656640566))) (node (node (node (lf 5033287691) (lf 133056611369066) (lf 5033287691) (lf 5033287691)) (lf 12685090997) (lf 118211594469526) (lf 3162439)) (node (lf 12282159251) (lf 103916399648923) (lf 8929260084949279064226) (lf 3408255)) (node (lf 1466531) (lf 1679555) (lf 1925351) (lf 12483584058)) (node (lf 7315365933) (lf 14832771277) (lf 1711436585663037532) (lf 113262583201856))) (node (node (lf 96216999387271) (lf 101167352135846) (lf 12765570287955625001034) (lf 3490139)) (node (lf 32437539397643) (lf 33539064438813) (lf 1612345848116297766) (lf 119856431841296)) (node (lf 10846928731713944436742) (lf 98531217821732469624815622) (lf 64329148555315) (lf 16241279011)) (node (lf 1450033) (lf 5436465229) (lf 3350935) (lf 1876035)))) (node (node (node (node (lf 1335435) (lf 14362124374) (lf 1335435) (lf 1335435)) (lf 63225878470707) (lf 133605361361107) (lf 3244331)) (node (lf 82814444134824463330082835) (lf 101717107974297) (lf 6241820701) (lf 3457387)) (node (lf 51131384569869) (lf 139101174472877) (lf 1117020816129425608) (lf 126454038577176)) (node (lf 11342766217) (lf 1044949476249747592) (lf 68727597867061) (lf 16912859260))) (node (node (node (lf 13355901063) (lf 15704342629) (lf 13355901063) (lf 13355901063)) (lf 3825639475) (lf 16443416787) (lf 3375425)) (node (lf 954862087519248530) (lf 9150418326558640242840) (lf 778327) (lf 3342709)) (node (lf 1581201) (lf 106115490054320) (lf 1062978719843958954) (lf 10469810204)) (node (lf 102816082649227) (lf 129207314768011) (lf 8121032761) (lf 113262180548666))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 9002857885867424759956) (lf 712777) (lf 3162443)) (node (lf 14429642887) (lf 103366643826858) (lf 860261) (lf 3539327)) (node (lf 1417379) (lf 1745101) (lf 1892527) (lf 13825064995)) (node (lf 12685025453) (lf 1695823) (lf 139104664395965) (lf 15369502784))) (node (node (lf 11745222795) (lf 1515577) (lf 121510733439179) (lf 3408225)) (node (lf 12550643867) (lf 68723839311925) (lf 128108608643271) (lf 133050571571216)) (node (lf 100616656707719) (lf 118210990497927) (lf 1666395641519816754) (lf 16912449571)) (node (lf 35737416572945) (lf 663629) (lf 3547567) (lf 15705071722)))) (node (node (node (node (lf 873787397950750854) (lf 133055269191766) (lf 873787397950750854) (lf 873787397950750854)) (lf 92487031319405306755432466) (lf 133605361344659) (lf 3391797)) (node (lf 10403111059) (lf 136902151184567) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 12684861581) (lf 7084401006900703232156) (lf 59930565173291) (lf 138548666662936)) (node (lf 15637881001) (lf 58829979623499) (lf 139104933028083) (lf 113261912113206))) (node (node (node (lf 92919001325703) (lf 16643981413) (lf 92919001325703) (lf 92919001325703)) (lf 3825639445) (lf 1761367) (lf 3522881)) (node (lf 10268893331) (lf 33539064487979) (lf 6376054863) (lf 3449251)) (node (lf 12953264273) (lf 811075) (lf 7315742765) (lf 133051376877596)) (node (lf 8633913990596238000266) (lf 1679437) (lf 136905574121656) (lf 15369453626))) (node (node (lf 13624500363) (lf 1396146674501828646) (lf 696345) (lf 3490127)) (node (lf 1253401) (lf 102816283967642) (lf 1908965) (lf 10939924496)) (node (lf 1876137) (lf 1630279) (lf 7315726385) (lf 14630469667)) (node (lf 97318524510375) (lf 12322848423588720590862) (lf 139104060407996) (lf 136352327729216))) (node (node (lf 13892706439) (lf 35737953558569) (lf 120960977617098) (lf 3539297)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 15504007335) (lf 10200834072)) (node (lf 127005875298439) (lf 8486430125394151096454) (lf 134706483585203) (lf 12886327360)) (node (lf 11215908654132547092496) (lf 1728595) (lf 3277077) (lf 16644595832)))) (node (node (node (node (lf 4764852231) (lf 15369715802) (lf 4764852231) (lf 4764852231)) (lf 133603213615283) (lf 8929206032956583854226) (lf 3522871)) (node (lf 14161240211) (lf 136902151184565) (lf 139103053717661) (lf 3457393)) (node (lf 1269903) (lf 35738222010417) (lf 1630362445917274154) (lf 100066027552796)) (node (lf 58827831877675) (lf 58829979607051) (lf 139104933028053) (lf 15369420854))) (node (node (node (lf 900812294652559497) (lf 128658296356966) (lf 900812294652559497) (lf 900812294652559497)) (lf 12416622771) (lf 12617996332616565440534) (lf 3227973)) (node (lf 14429659287) (lf 1414163272303001626) (lf 63229100089443) (lf 3391869)) (node (lf 417827) (lf 1859779) (lf 110016824868412175078228012) (lf 1425571)) (node (lf 4094009387) (lf 7315529805) (lf 136905574121656) (lf 136351925076026))) (node (node (lf 1171471) (lf 101717107957927) (lf 12691900401952093700120) (lf 3211609)) (node (lf 10268876937) (lf 35738222026781) (lf 57731273482311) (lf 105562780467216)) (node (lf 1026919682631073954) (lf 56630687948871) (lf 202317388120112) (lf 15435874339)) (node (lf 96218744414351) (lf 13893197967) (lf 3227907) (lf 14362001475))) (node (node (lf 10035389090457605734408) (lf 66524279136297) (lf 120410617757850) (lf 3359079)) (node (lf 14698111123) (lf 139101174472891) (lf 7047274569) (lf 102264782405656)) (node (lf 1384489) (lf 663625) (lf 134156727763122) (lf 14362722390)) (node (lf 97318524493969) (lf 63228026216531) (lf 3260709) (lf 13825253454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa429c4110885 0x7d43bb485589a2 0xf4a42cc6d910af 0x21761f5885b8962) (w 0x217e198833709c9 0x218609d814109cd 0x19fa431c1f50de1 0x1174387467f8d8a)) (q (w 0xb42433c4fd10cb 0x17bc31b4869812e 0x219643288428c6f 0xc9a35ac6b70d69) (w 0x1b342ec486b83ea 0x17622f6c5ed0d9b 0x1b0a2f8c5f10d86 0x21b62ec866d0d8a))) (q (q (w 0x1802437c3f30dd5 0xd0c0a586430cd6 0x21ce2f5868290e3 0x634134487589d6) (w 0x21e6208847690ef 0x1b0e36186c50d31 0x14fc31f86b10d25 0x88c167453f8686)) (q (w 0x21ee06184488d27 0xc9c43ec5af0ac5 0x5a43fc62f0d32 0x184a440c147044e) (w 0x52c10a85fb0d72 0x184e0688122842b 0x169a441c2e10641 0xb942e448858492)))) (q (q (q (w 0xe1422448878b1e 0x222e11f82289113 0x22360e581cd0ba5 0x19ba447c29d02bd) (w 0x19be25d86bf0d82 0x22463f08755002d 0x1952339c6750ce5 0x19d432b48938d42)) (q (w 0x22562f4861c8caf 0x19b4330c6c50cc1 0x22663608620912f 0x1d663f28759002d) (w 0x5a44dc6610d79 0x5a44ec7710ff2 0x5a44fc7c50e96 0x17fa3a3c7ad0e8e))) (q (q (w 0x2a40a585f70d2e 0x17de36485d88153 0x1f1a364c2a3111d 0x12bc3e447ad875a) (w 0x2286257877e911f 0x228e3e385510eed 0x5a3aec75d002d 0x11da452c0ff0206)) (q (w 0x1862453c33b067a 0x96c30cc62f0d8a 0x136426d85d09153 0x196e35b865a9157) (w 0xc94456c5f10c5d 0x1e543a18016915f 0x22c635086ca8e87 0x1f243cc827b1031))))) (q (q (q (q (w 0x22d624d83549167 0x9a245bc6c10d7d 0x1dc436448b98536 0x22ee17d82ff107a) (w 0x1dc43c781f902bd 0x178430a48bd907a 0x1e3a10bc5ff042e 0x57a2f0c8bd03fa)) (q (w 0xd0a30ac8110eaa 0x51c16747558c76 0x136c2e948bd828a 0x22f436488bf89b2) (w 0x20f43b8815e8d93 0xa7415186c90ee3 0x52c2f38602853b 0x179e2cb85b88547))) (q (q (w 0x1354301c4db0af9 0x22f617f82d08d93 0xb5a460c86d0975 0x414091404f809e) (w 0x231620984449187 0x9b2463c071113d 0x1d62464c143028e 0x232e082810101fa)) (q (w 0x404466c06f0245 0x231e46387c6919f 0x234619c833d0895 0x15f2469c0790245) (w 0x81416848d58b2e 0x194e362865291af 0x16d2331c6c10cc5 0xeb423b48d98b2e)))) (q (q (q (w 0x21041ff882091b7 0xb8416f873a91bb 0x1cdc16f87bc91bf 0x1f2c1ff87d491c3) (w 0x1c74179878e91c7 0x1cd4179884a91cb 0x23a627e84e891cf 0x23ae39f877b002d)) (q (w 0x232646888c9002d 0x1d463ee8751002d 0x15ea121c243015d 0x5ea476c4d509b6) (w 0x864167417b8286 0x136c2db48ef85f2 0x88413448f189ae 0x23d62f5869e91e7))) (q (q (w 0x23de3bf84510f19 0xab2344c6c50d11 0xaba156c2b102aa 0x1a92158c15302b2) (w 0x1b0430d46a58d6e 0x32400b461b8d46 0x91c16846c5819e 0x72c0da48f9847e)) (q (w 0x176a47dc2d105ae 0xc2fd88fd8d72 0x1b0435148ff8296 0x15bc30d82588d47) (w 0x15bc30d825c9203 0x1f1c09687068c37 0x17742ed80029207 0x17762c285708bb7)))))) (q (q (q (q (q (w 0x1b92482c42d0955 0x9ec38a4907824e 0x12c4403490984f2 0x243625887969217) (w 0x202a487c4b11011 0x41423c49118962 0x12b425887fc9227 0x245e10782c2922b)) (q (w 0x172a2f7c5ef0c4d 0x135426346278b0a 0x12542e344c78292 0x246e27082569233) (w 0x18ca48ec4af0ff5 0x160c2e845eb8bd6 0x17ae2f5869e923f 0x1a7e2c182d90ba9))) (q (q (w 0x24863e2827b0fed 0x1f7224cc4991169 0x12c448e48b58962 0xc8c30c8258923b) (w 0x15b4298891e9247 0x24960838478923f 0x1a3a493c3690931 0x92c2d1468f8d42)) (q (w 0xafa494c5d70ba2 0x1b04345492b841e 0x24b625887508d17 0x175a497c42f0839) (w 0x17bc15e49318a62 0x17a430e82569267 0x187608282d68bd3 0x24d619d833d08fd)))) (q (q (q (w 0x240a49bc4b11005 0x243c13d82810962 0x196635c86589207 0x1ae432749398c76) (w 0xd0c1d0863b0c9f 0x1dc03c88ea8743 0xb5c0a288fa9277 0x24f617f85d491f7)) (q (w 0x227a49fc5330b99 0x11dc23d809f0206 0xa0614087d69283 0x1f1a4a1c02d0245) (w 0x104423f49458962 0x25262998560928f 0x5ea340c6b70d01 0x12b43e546b790ee))) (q (q (w 0x252e175872290ef 0x253601680310895 0x1de3e38077118d 0x11e21edc3db1289) (w 0x3fc09148c78786 0x12c43d687ca929f 0x112c44747ad895a 0x27c22587c892a3)) (q (w 0x254e3e5810b0966 0x1544a9847512a1 0x3c443b43db87b6 0xf6c082887692a3) (w 0xf6e1ef812312a2 0x1da1efc20504d9 0x1de25687cb0826 0x25124a8c1530565))))) (q (q (q (q (w 0x112444743db87b6 0x16f412485a4928b 0x90418b49538b6a 0x48c03b847e92ab) (w 0x1f143a58373114a 0x1f1c25687cb07b6 0x1de44789450962 0x1f5a1edc0cf1281)) (q (w 0x4e424e895308ba 0xf1c1aa838b07ea 0x1f3c220842d07c2 0x251c05f870100e2) (w 0x1b143d683db0206 0x12c43e3874b0f8a 0x1eb4081847f00ee 0x1dc3a587c50d8a))) (q (q (w 0x1f4425f87d280ef 0xf6e48f851a878f 0x21da362c23f0555 0x65c288407780ee) (w 0x223a3a5c5b50b72 0x1a3c28f407780ee 0x1f1635b826c8f5b 0x1be638286f9002d)) (q (w 0xd0c00188fd0c75 0x153c2a584c48c77 0x81c10688fe8e0b 0x173c12585a690ef) (w 0x5360a68016911f 0x23f62da84db12a5 0xb5a47fc22304d9 0xbec169491f8446)))) (q (q (q (w 0x2034074872a9283 0x143628685b4928b 0x255e2e7824b0635 0x2012262c4d50989) (w 0x12c43be49598962 0x129c1a784a892b7 0x12a62088444894f 0x257624d83a708f5)) (q (w 0x11e44afc4310af5 0x65c2dc4961881e 0x186419341978b6a 0x17543c7461984b2) (w 0x85e10b814a92c7 0x1602463c8c708fd 0x198c36349658446 0x25a62ec846712cf))) (q (q (w 0x25ae1c9839b0c75 0x11e423b80550769 0x25be179832292db 0x25c612285770b45) (w 0x15ca4b9c10505a1 0xb5a15dc5210576 0x14b6082847f0a5a 0x18ea4bac5330a35)) (q (w 0x199a1fcc40107f2 0x92c16744018bda 0x102c1d945ed848a 0x21c24bbc33b06aa) (w 0x157a4bcc3fb0412 0x18040a5850103e2 0xbc41a186430cd6 0x171c2e684270476))))))) (q (q (q (q (q (q (w 0x15f24bdc6990d7a 0xfc42ae497d8446 0x4ac36c497f89fe 0xfac2ae498187da) (w 0x26160d9891e9307 0x1b044c3c6c70bb1 0x171c4c5c6bf1313 0x1e3c184871c931b)) (q (w 0x258c4c7c4870912 0x1b1a4b1c481090e 0xd0a35fc6bf0d82 0x22c434146458c8a) (w 0x1a0e27e84e50bb2 0x1a84363c6cb0bb1 0x1a0e34187868d97 0x12ea458c3e30975))) (q (q (w 0x19d432e49918cda 0x176435f85cc8cbb 0x264e0d988808d7f 0x176416185ef0d9d) (w 0x1cfc3bd88a4932b 0x187e31c861e8e7f 0x22962ec82590d9e 0xbe221802f0889)) (q (w 0x110a4cbc2eb057d 0x12ea4ccc02f06ee 0x49c38e499b87d6 0x9a4016817a933b) (w 0xfcc25d499f84ce 0x19be33785cc9343 0x17624d1c5490ef9 0x13f427246c38d86)))) (q (q (q (w 0x269e22986fa934b 0x9a24d4c29304cd 0x18fc1a149ab8136 0x18864c486208c7f) (w 0x165c2e849898582 0x26be0c88510935b 0x190c1a149b18b7a 0x26ce25e857a8c87)) (q (w 0x15ec2c082450b4d 0x14fe0e2853e936b 0x1dda49cc9390685 0x19d433349b7864a) (w 0x19d6084847e8ccf 0xafa32ac6cb0ca9 0x120446046218c42 0x17644b384688d97))) (q (q (w 0x26e61af83d292cf 0x110a4ddc35f10b9 0x584273437186e2 0x26fe0678448937b) (w 0xf5a03dc07b0245 0xa5c2dc49c186ae 0x131e19f84c69387 0x1312121c0930485)) (q (w 0x51c11644c58292 0x5e60a18178845b 0x168a20dc33d0835 0x136c2d245a389b6) (w 0x13260a484c88b4b 0x107a115c1470455 0x5140db441f867a 0x6d60a281b4836f))))) (q (q (q (q (w 0x10621d9c33b0765 0xcf420e4419867a 0x5f60a1817c883b 0x8a21bbc33906ed) (w 0x136c4424229828e 0x169e26d85a6910b 0x15120dcc1450371 0xcec1da454589b2)) (q (w 0xec619d83b0876b 0x1442287c4d70a1d 0x135c289451189ae 0x150e26c85428a27) (w 0x24ea445c1471115 0xcf4497407180e2 0x1c160a48704925f 0x223a49dc4db12e1))) (q (q (w 0x4f40d2488f8862 0x164e2698592834b 0xe8a1b3c33106cd 0x133c28343a38666) (w 0x165626985948a0f 0x59a2c8c4d30b21 0xcd420341678276 0x102619a8408880f)) (q (w 0x5a20d1c13d0345 0xcc41b241698276 0x13060a084c086cb 0xa72261c1410985) (w 0x4fc10a429d9176 0x22ee199896a842b 0x25e21fcc33507f1 0x178c001496b866a)))) (q (q (q (w 0x17962f280028bc7 0x23a001c5df0005 0x17ec0a5408f8bea 0x17d62fe814a8bbf) (w 0x52a2fdc5ff0295 0x185c11e414b8c02 0x17f631e8342847b 0x17621a1c6410685)) (q (w 0x1b0411e45d98d9e 0x17ce35085f2847b 0x23a2fcc6390bf1 0x1ae433c408f8c72) (w 0x180635c86468bff 0x182a302c6b90c09 0x1aec306460b8d72 0x17f635d85fc8c1b))) (q (q (w 0x17d2001c6b10005 0x1ac431f45f58d62 0x17ee34b85fa8c2f 0x192a1a1c6970685) (w 0x19ac2f146398cd6 0x18f633586428bc7 0x18aa304c62d0c11 0x18b42f2462b8c5a)) (q (w 0x50e0a180168bcb 0x5a0a8c151002d 0x51400b41498292 0x51e0a38016828b) (w 0x5a0a7c14f002d 0x1da400b462d8ec2 0x190638d80168c7f 0x5a321c76d002d)))))) (q (q (q (q (q (w 0x1b5c00b46478eca 0x26004815e802f 0x57a007c00f02bd 0x1d340af40138026) (w 0x130619b84c082bf 0x1302261c3370985 0x133426144c1899a 0x192e3f4875c8987)) (q (w 0x1322335c33f0989 0x135438244c989aa 0x1a5e217893a8cf3 0x522350c4db111d) (w 0x1fa40af4149867e 0x18b63f5862c82bf 0x190231fc7f30c7d 0x1fdc32146418e4e))) (q (q (w 0x191e3f786468c87 0x25aa00bc6e1002d 0xe644dc46b1827e 0x1aee07489968d73) (w 0x16c2360c2611115 0x1acc2af85c9063e 0x261c2f888f5116e 0x240a346cf8d8e)) (q (w 0xb7c19146d7801e 0x1c161cc89688dc3 0x1c6e20d80a10af9 0x6d2393c37f10e1) (w 0x27c47d474d80a6 0x1b0c2b0475d801a 0x1d9630f82588ec3 0x16023b4c42d12bd)))) (q (q (q (w 0x1df23b6c57d085e 0x1a3c36347e98a9a 0x15123f5c78912ea 0x223e2ea87ef83a6) (w 0x157249dc2f10545 0xfdc4d9495f8d86 0x25ae456832692d3 0x23aa32ac65507a9)) (q (w 0x25c600780130012 0x11224bcc3f70afd 0x67c438499781a2 0x1e2429986be9367) (w 0x26e617f85d68d7f 0x99a3b0c5330ec1 0xd841eb49c58316 0x22b4191406180c2))) (q (q (w 0x272616c88ae938f 0x1a124e5c5830ad9 0xd5c4cb46858c7a 0x2736082847a932f) (w 0x1114017809711d5 0x11dc23c8055139f 0x21c24e9c40b13a3 0x15724eac53d0a76)) (q (w 0x223c2e849d78a66 0x16e24edc59f13b3 0xb8445749dd8b06 0x235e07188d693bf) (w 0x25c24f0c3570895 0x24e420449718f0a 0x12044c785d68813 0x263e00f83669273))))) (q (q (q (q (w 0xfac4f1c3d510ba 0x279e191877693cb 0x10c00f85e50c99 0x21741ea89e5080a) (w 0x10e1f5846708d6 0xd52326c0bf0889 0x11b24f4c49f0942 0x19244c742bb8576)) (q (w 0x12e42fe83d507a6 0x6142d8498f88b2 0x171a4f5c5050ac6 0x216443f49ed8a66) (w 0x1bec09981310eee 0x12ec244845d0e3a 0x27c61fb844293df 0x217423389f386ae))) (q (q (w 0x27de0c0814a93eb 0x1b342f8867313dd 0x107a4f7c78d07d6 0x27e622484430136) (w 0x117437d89810975 0x26063c686cd0ce6 0x23024fdc1250e39 0x2fc22449fd87d6)) (q (w 0x2806193877693ff 0x1122501c37510f5 0x16742be4a05818a 0xef41dd83d2940f) (w 0x11c00d85e49413 0x11e2505c3d707a6 0xc4c4b84a0d81e2 0x185c3348496941f)))) (q (q (q (w 0x15b40468406892f 0xebc4e746698ade 0x23aa508c47708f2 0x11dc23d841301f2) (w 0xf4c02383a281f3 0x10445064a1387ae 0x283624a871d0902 0xd54475836d10f5)) (q (w 0x1e143bd83a7075e 0xe4450180f8942b 0x1de43c18787131e 0x117437d8455086e) (w 0x104c4754a038902 0x285e1d78a1110f6 0x112450b80c301f1 0x12fc3c48a1306ae))) (q (q (w 0x185c32884b91406 0x116422a87790f06 0x1e04240845d0df6 0x19a424a871d0922) (w 0x17dc36686a50cae 0x12442c287550cb2 0x116421b87790f06 0x41b340c388aa)) (q (w 0x192432883a31426 0x11642fe8617131e 0x3e2000c4b908aa 0x282438e835710f6) (w 0x104c50a80010926 0x1de43c185151422 0x274c22e86fb086e 0x624087810f0e)))))))) (q (q (q (q (q (q (q (w 0x2fc22483750e7d 0x1e0c4c7839108f6 0x115421b84810ef2 0x1b3432b845d0df6) (w 0x82c0d140f98f0e 0x6f42b8860d0296 0x14143248639008a 0x278c28f83f70b56)) (q (w 0x25b42ae856107aa 0x3e41db83c10776 0x1e0c3bd80010f12 0x116421b83cf0e7a) (w 0x1a2c2fb86a50972 0x23d43668657130e 0x120447b878d0d8e 0x14fa000c9ef0f02))) (q (q (w 0x1162ae85630782 0x1e0c28a80f989fa 0x146a0d1c78d0ef2 0x27da1b3c3c10776) (w 0x139c2ae85630a6e 0x196433485870b56 0x12fc1b3863d0eaa 0x23d400081a30f12)) (q (w 0x1b1c34086a50d16 0x1e0c06185f7130e 0x23dc21b873d0ef2 0x12e422a845913de) (w 0x10444e840018f1a 0x30c000878a8187 0x27bc3c0848111ee 0x68e15186868003)))) (q (q (q (w 0x26021d1c58513d9 0x90c07040018002 0xf0617f82d28487 0x8aa1bac3750891) (w 0xb5c169853f8482 0x167410f857c8c1b 0x3de07b82d28c73 0x1a1e23d809f0839)) (q (w 0x220a4c0c98b0b95 0x1d724c7c1f10512 0x1e1a3aec41d0142 0x7ac0a549d18a8e) (w 0xa240f8832093a7 0x172c2c7858d13aa 0x14ec2ae43218b9a 0x15c24f7c3e713db))) (q (q (w 0xed423d49f787ee 0x284611182669407 0x1bea50ac30712e1 0x12ec229849513f6) (w 0x1e3c1f586cd0ce6 0x17d430781a493f7 0xdd606783748beb 0x25dc475836f137d)) (q (w 0x104c1d3860f875e 0x1c74078847908f6 0x1b3433984bb092a 0x1e3c1e7878507d6) (w 0x25de24089fc874f 0xe9e4fd877f074e 0x193e509864f0ea9 0x26ec227835f0776))))) (q (q (q (q (w 0x183a4dfc42507d6 0x11e423d895d0826 0x84c2b8460f8f0a 0x11c32885830006) (w 0x21741eb8a130e96 0x11241fb835706de 0x33c01784930eea 0x3c400c871d020a)) (q (w 0x26fc3bf860f0e7e 0x224c33983eb0976 0x17dc36386cd0d4a 0x1e0c3c285470f0e) (w 0x1e2c1e7873d0ef2 0x25dc00085150f02 0x141a001c781074e 0x123424880198d0a))) (q (q (w 0x158425d81870706 0x1b3447a86730aba 0xa5c19740478d8e 0xfac29980468427) (w 0x16a43bc878309ba 0x11e3c787890002 0x27721d3c5c30a35 0x23944b785cb04de)) (q (w 0x18dc4c388b70f1e 0x1dda2e1c71d0bb2 0x12e409385c3025e 0x170e00083ed0db2) (w 0xfdc1c883a70ad9 0x1c74078847908f6 0x170c25d43a7892a 0x1a2c33983a70b87)))) (q (q (q (w 0x17dc4c386cd0d4a 0x1e040238787097e 0x19ba023c78f0f12 0x1e2a1d3c49505d6) (w 0xf6a023c003008e 0x11e423d83f70722 0x216429a856087b7 0x4340938129092e)) (q (w 0x16e2307c7790f06 0x114c49786fb01ba 0x1d5430089e5086e 0x26c307871d0926) (w 0xf541bd805f0246 0x11e423d839110ba 0x109426e87790f06 0x8fc116460f8f02))) (q (q (w 0x5dc337c26d04d6 0xe0c4384685819a 0x14c42ae8561030e 0xb6417382e30bae) (w 0x1a143b9820f057e 0x3c43ba871d0926 0x38c082873f01fe 0x19cc25d84250c1e)) (q (w 0x1b3444c889311ea 0x1de43c189870d8e 0x1e042e0878b0e7a 0xd7c3bf42e78002) (w 0x58401884eb0892 0x83c3b980cd04da 0x1a7c2b7460f840a 0x1cfc3ba860f057e)))))) (q (q (q (q (q (w 0x1a2c1ed80e3020a 0x261c34086a51132 0xb9c3c384bf0bee 0x1e043c4878b07d6) (w 0x170a001c003008e 0x1bea023c6cd0ce6 0xc9a173c777054e 0x25dc00145c384de)) (q (w 0x112402f89c08007 0x10c44a9460f8246 0x1a1e34384768d0b 0x25c234fc24712e1) (w 0x16d42de85a10552 0x113c37d804509f6 0x1e0c25d842508a6 0x16f2497c5c10ef2))) (q (q (w 0xb84191495d854e 0x660c3801892ef 0xc9207ac0f508f1 0xa442db49c185c2) (w 0xc0c2ea49e58b42 0x27411549fb8b42 0x157250bc2cf05a6 0x151c2634a1989f6)) (q (w 0xd341c58952898f 0x28761c886869437 0x15b250fc5590b99 0x27f2510c5f70d4a) (w 0x1e3c0018a23890e 0x289e110826c944b 0x28a62a083150bad 0x283e2ea8197141d)))) (q (q (q (w 0x16f44f2829912e1 0x14c42a0855d09f6 0x142c14c85bc93cb 0x8c448d856e9457) (w 0x1ddc0f583230296 0x13ec2de826f054a 0x15842ae87730c7a 0x1e0c29889e512fe)) (q (w 0x246e0bf873d0ef2 0x119430581a50581 0x215442e86910736 0x13ec022855d06b2) (w 0xc9413781eb0b7a 0x12143bc87830646 0xc443bb83eb0906 0x24e42eb877505b2))) (q (q (w 0x16844b883eb1236 0x1c745148a0f0b06 0x120424284830912 0x289400085c10a2a) (w 0x195c2f886990c5e 0x17dc35288950d9a 0x1e2c00189871132 0x19b44cd85470f0e)) (q (w 0x5542d240458be2 0xc544b841a58a22 0x1c742eb860b8626 0x10a348c4810912) (w 0x1a4438283ff06f6 0xfac42e855d0a62 0x1cf43bc84dd0a16 0x13ec51283990002))))) (q (q (q (q (w 0x199c32b85f10d32 0xc02287890d9a 0x10142f240438f16 0x19143ba82bb0342) (w 0x1e0c24284831272 0x14c4290873d0ef2 0x27c438242bb8a36 0xd841ac877f0576)) (q (w 0x12fc272835706be 0x1a9434580430f0e 0x17dc4c386670d02 0x1e241cc878b0d9a) (w 0x13ec5128003008a 0x15741be80188087 0x14c41f5885d0ac2 0x13742d487790f06))) (q (q (w 0x1a440c684f88033 0x16f400c885d06ae 0x279a00cc483090a 0xadc1078773052e) (w 0x16f42c1826f0ade 0x14c449c87750b6a 0x1e1c25f851b0a42 0x195c352868b0032)) (q (w 0x17dc4c3862f0d32 0x13243c585f10d9a 0x1143c483990ef6 0x10c0008a250006) (w 0xffc4fa877e8033 0x1b3438286570cce 0x1143c483990f16 0x1c72001c0190006)))) (q (q (q (w 0x6624084891452 0x10e11181ad059d 0x27d2022c1d30ba9 0x174a15bc6530cc2) (w 0xf1423b437d8a62 0xa6c4d343c58796 0x1a4611182d08993 0x15fa48dc3eb13ad)) (q (w 0xb4a49cc599043e 0x288c3c74971820a 0x2796299878893af 0x27424f3c2ef0645) (w 0x26fc3c349d186be 0x1e0c48d87890a8e 0x17c434c878f0ef2 0x30c3bf86cd0cae))) (q (q (w 0x275c3c080470902 0x185a4dfc4fb0006 0x27445098651089e 0x185e3bc87830a2a) (w 0x1ddc0e082ef0545 0x16f42c182a70b92 0x19140c386fb0b6a 0x14cc1c1856108a6)) (q (w 0xfac30b87891236 0x1a6439e87790f06 0x1b3432b85f10d7a 0x1dfc3c78491091a) (w 0x402384810186 0x26fc00189d70f02 0x174c18484a4808f 0x285230bc597135a))))))) (q (q (q (q (q (q (w 0x74c34f4651848e 0x27f424089ad0baa 0x11c2cb81970b72 0x15ea000c0010006) (w 0xbec19740038e36 0x1a7e074899c808f 0x1624026c04d0741 0x13921d0c5c70a3a)) (q (w 0x21c238dc357097e 0x6fc2c4858b0302 0x157c4bf855d0772 0x1fac273851d0b8e) (w 0x1e1c35f84bf0a66 0x1a2c2a4854d0f12 0x261c34c86bd0d02 0x1de43c185f10bee))) (q (q (w 0x1e2c000877d0e7a 0x27920dfc78f09f6 0x17c435e85c70a92 0x160c3c780010efa) (w 0x1d2a0dfc1bf0b6a 0x1dca2cfc34d0b3e 0xa5c2f2899d82ca 0xc9c28d8777073e)) (q (w 0x191425d855b0aaa 0x15b413783fd080a 0x13fc1db85830b7a 0x13ac1aa874b09f6) (w 0x27e41ab836909ca 0x1e243c384bf0b3e 0x1a9434585490a9a 0x261c317866d0d02)))) (q (q (q (w 0x1e143bd85f10bee 0x1df439e87790f06 0x6fc3c584610002 0x1a403288ea837f) (w 0x13ec1b184e480cb 0x160c04485b50bb6 0x1a625f856d0ae6 0x15b42b982330b29)) (q (w 0xe5c03487548467 0x15242a687890f0e 0x1a9423384690096 0x113c22686670d02) (w 0x1de43c186cd0bee 0xffc000877d0e7a 0xa9c500404b8f16 0x15042e9406984de))) (q (q (w 0x6fc025877e86c7 0x6fe00087e88097 0xe821cbc9db06a9 0x1de43c187eb0a66) (w 0x1a2c2f886bd0002 0x17f21cfc789130e 0xfdc324856d084e 0xd5c011844306ca)) (q (w 0x1de43c184e509ce 0x1a94340877f0002 0x249c23b43a18bee 0xe442b683f70886) (w 0x15542da851b0b06 0xe7c3c783a109f6 0x1a2c25d83ef07e2 0x17dc4c3866d0d4a))))) (q (q (q (q (w 0x15243c484bf0be2 0x1df43c2877b0efe 0xe863c587810002 0xa9c2ac82d9136d) (w 0x18bc2dc89910ba6 0xee450c44058a62 0x25fc2c1839f0b6a 0x12fc3f585330b8e)) (q (w 0x1e1c2f886bd0d32 0x268436c439f8f12 0x43be83e100da 0x15561ab85f10cda) (w 0x10162f88405134d 0x99c3b981630d61 0x16cc2b6856f040a 0x14d429b84050b06))) (q (q (w 0x5842aa83910a36 0x13ec27284e706b6 0x1a9434084bf0f06 0x1e2c4c3868b0bee) (w 0x114c19382e686b7 0x19b431784bb0ab6 0x1554272826f0be2 0x1dca173c5f70d02)) (q (w 0x139428086b10992 0x14d429b83790872 0xe441d2851b06aa 0x160c2b6856f05ce) (w 0x167c1ad85b50b7a 0x1e143bd839f0f1e 0x1a9434084bf0f06 0x1e244c3868b0bee)))) (q (q (q (w 0x1e043c383a10a92 0x22c43c580010efa 0x12c0df85f10cda 0x160c13785ba8097) (w 0xd6e00089a285cf 0x1a0c1cfc35713fd 0x1bec3c58787097e 0x1e2447b878d08ba)) (q (w 0x10162fe86488743 0x12c1ad81bf0741 0xe861a684a48097 0x13260f581f10545) (w 0x8522aac2ff059d 0x1ab42c8455b845e 0x223c4d645bb8c7a 0x11be2cb83a508de))) (q (q (w 0x1ac611d84270b75 0x1fa620a80cb0889 0x1ac62e686b10b8d 0x1aac28081c10bf5) (w 0xfbc2c8855d0ac2 0x171c35884270476 0x1afc34c86bd12fe 0xd6c3c485330be2)) (q (w 0x1e0c3c781bf0f0e 0x12c2b2873d0ef2 0x11bc23387808d7f 0x1b6403283e10722) (w 0x1b344c8866707e6 0xfdc000877d0be2 0xe2c2bd857d0142 0x6fc3a584c5070e)))))) (q (q (q (q (q (w 0x1afc2cb85b506b6 0x12c3c2877b0f1a 0x25ec09b877688df 0x15741f983ef0db2) (w 0x1e2429985f10d32 0x1de43c1878f06b6 0x117437d84590e7a 0x11bc0df878709fa)) (q (w 0x139c0118364826f 0xf8422081228d7f 0x119c03280e30722 0x19341fb841508d2) (w 0x23041f183f30db2 0x117437d86cd0cce 0x43be85a911ee 0x214c49380c280cb))) (q (q (w 0x1e02447c7850ef6 0x23dc09b888f00ca 0x43be846f0b52 0x1054222404b8096) (w 0x14744bf804c80cb 0x1b1c3f5868b11ea 0x1de43c184bf130e 0x1363c485330002)) (q (w 0x13409bc54d0f0d 0x1234000877d06b6 0x1e2c02584870922 0x684290404d8f1e) (w 0x1e04506804c8343 0x11be025878f090e 0x216207ac41701e9 0x15844ae838f07ea)))) (q (q (q (w 0x17c429986991432 0x23ac1aa836b0072 0xeb41d2840f0f12 0x1dec23d84790756) (w 0x43be878f0f0a 0x23dc22986fb01e2 0x11bc3bf80f50972 0x12543c0871d009a)) (q (w 0x12c240878f090e 0x12e422c80f88073 0xaec068899c809b 0x15b41fb8463088a) (w 0x13ec1c185b50b06 0x1a0c27284eb0f1a 0x199c25f80390096 0x261c351868b0d9a))) (q (q (w 0x3d63c385f70d02 0x139c27e89f10465 0x180435683650046 0xd5c1bd87550c7a) (w 0x17043bc878301ea 0x12c24184850072 0x1a8c25f80010efe 0x1e1c2fb8681130e)) (q (w 0x1df41ad87890a9a 0x3d63c0878b0002 0xc94236869f10b1 0x17c4366862f0cce) (w 0xaa42de42bb8eee 0x1a64497435b8a16 0x145400c85f10cda 0x8ca00cc04b0072))))) (q (q (q (q (w 0x1e2425f89870d46 0x1ab40df87870032 0x114447b844f0c7a 0x3d421b83ff0972) (w 0x1e0c3c084850906 0xe42e0804b0ef2 0x3fc03840198f16 0xdae46d89ce81eb)) (q (w 0x1e321d2c6bf09c9 0xd5c1b486830e96 0x11d42b683e10b06 0x1df43c2836b07ee) (w 0x1a42de43f58002 0x10e427284fb0aae 0x1ab41c882330a36 0x167c31e86fb0d0e))) (q (q (w 0x23dc228844f08a6 0x1de43c187850efe 0x1e1c3c584bf0b82 0x17441e487ee80d3) (w 0xfdc2b685830baa 0x3d4034836b07ea 0x1a8c340836707b6 0x261c2fb862f0d16)) (q (w 0x15243c484bf0be2 0x640df8787084a 0x1204000877d0f16 0x59a00cc0390096) (w 0x19fc1d240698a02 0x114402684c30d32 0xa8a026c4fd08b2 0x5fc3bb85b1050a)))) (q (q (q (w 0x174430583110b06 0x157429885370bae 0x17dc2f886b50d32 0x439e84fd009a) (w 0x642b285c10902 0x12e4244871d0072 0x18042ff87870c8a 0x1e0c3bc84590eaa)) (q (w 0x13602584850906 0xaec44c8465057d 0x1dd41fb8205130e 0x15ec2be82d90622) (w 0x6424085d512c6 0x12c244871d0072 0x1e3207ac77b098a 0x6401c8597009a))) (q (q (w 0x5fe1a78544809b 0x15242a6804d01e9 0x63c080010efa 0x6402584810185) (w 0x74c18b40018002 0x182c15082a70ca2 0x65c2dc86fb0baa 0x23dc2298597135a)) (q (w 0xe400c80010efe 0xb42000c04b0902 0xda422140199102 0x16842dc40398822) (w 0x1362d085d48097 0x1dd4354820f0ec9 0xfdc11582d10ada 0x110c05880c9023a))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc3c583851112 0x3d60e885d28187 0x27520dfc24b0b6d 0x11a215dc58f0b1a) (w 0x114c3bf431781d2 0xb404d814286d3 0xe16067812286d7 0x16021b9c3730891)) (q (w 0x49c36d43a58a5a 0x6bc16943c98e3e 0x8dc04180a887b7 0x6140e180db0852) (w 0xc94089811108d2 0x18dc2fc86610646 0x20e16f86770cda 0x11fa054c2df115d))) (q (q (w 0x36e209844b07ba 0x1732088c28b0f4d 0x14144ea411385d6 0x17ac4a441c38a06) (w 0xa2e14289e6846f 0xa0e16d82830645 0xb5a1fac10508fd 0x48a207c2d30482)) (q (w 0x11da214c0ff016e 0xb3a21cc47b013e 0x3f43a14465843e 0x89c168446f8202) (w 0x6460c8817c88eb 0xb3a262c96912e9 0xe3a04ec2d3013a 0x11fc1da83dd07b2)))) (q (q (q (w 0xe3e23c84990936 0x1d2a1ecc6850b69 0x8aa0d2c953034a 0xdac22443dd848a) (w 0x3244a7436b8886 0x142e13c89228937 0x73c18dc2410635 0x163616f850a8a5b)) (q (w 0x18622c7c26305ad 0x22a419345eb84f2 0x182e04c81468bf3 0x16042bd82450451) (w 0x194629c85c88c33 0x1d409088c51259 0x154448e891500de 0x19fe20885808cc3))) (q (q (w 0x10442bd82450b01 0x1a16017891c8d07 0x112c2ea836f0931 0x15cc2b783f70b06) (w 0x8a42c0444b897e 0x8b2341c4110d06 0x1a7e067826d0952 0x147422585331221)) (q (w 0x1894311868f0d4a 0x72c25f820f122e 0x24dc4ac81b71216 0x19e42a7854b0d06) (w 0x1412888b51002 0x4143d780e3000e 0x12bc3fd80cf0246 0x674258891500ea))))) (q (q (q (q (w 0xb7c19780768c4b 0x95c15f826f05b2 0x15cc354861f0bde 0x5840ee894d07ee) (w 0x11c449846bf841e 0xfcc34288f50ac2 0x4bc22586e30d4e 0xb7c17580771016)) (q (w 0x1ebc45a880105b2 0x48c0788729020a 0x1d425787fb019e 0x112e0f384b1122a) (w 0x1a942b983f70d09 0x79422582bf0c46 0x242c25f820f0d7e 0x1894341893712b2))) (q (q (w 0x1ca433c854f0a96 0x38c08280f10f5e 0x1c03a80cf0246 0x245425784b10ff6) (w 0x240a225c251116a 0x9642b7826f13ba 0x3a312c8950d4a 0x240c0fc81fd0b42)) (q (w 0x160c2c6890100ee 0x14c424e85d30e52 0xe444ba851b1016 0x2fc383847f08f2) (w 0x48c05886250d1a 0x198424d87510206 0x256425f89150896 0x1fec2a789370a96)))) (q (q (q (w 0x16362588801095e 0x4bc2b183f30dc5 0x9e42de807709f6 0x187c12c826f1206) (w 0x16341fb85730d52 0x67416c81e503ce 0x2fc38382c3057e 0x2c431286230d3a)) (q (w 0x126c3a881030246 0x12fc48a844b0cc2 0x153c49b854b12b2 0xb0e25884af0ff6) (w 0x178c2b181ed0295 0x1ca437180e507e6 0x1dc27d8129025e 0x9cc13c81650b7a))) (q (q (w 0x974137890304fa 0x15cc354861f04b2 0x1d3c3ed87ff07ee 0x1fec05f87070162) (w 0x1da13ec4b1095e 0xae42c6850b0656 0xe4402b852103ca 0x104161827d08fe)) (q (w 0x1a7434680bf0e0e 0x40c09180b10c4a 0x112c330849b0ea2 0x152c4ac84bf122a) (w 0x12bc3fd854f126e 0x6bc306427d8962 0x1ebc107827c8587 0x126c3a881030586)))))) (q (q (q (q (q (w 0x12bc25887fb0cc2 0x242c2258251122a 0x163606488c484fb 0x231c44083a50769) (w 0x255c2bd43a5820a 0x19e40e7832b0232 0x1440d781e505a6 0x4144a38479074a)) (q (w 0x19e434143a58822 0x3242224623801a 0x10441288623125a 0x22d4225827d074a) (w 0x12bc25887fb122a 0x40c07f892c84fb 0x8dc4e043a5922a 0x16340a1423783ea))) (q (q (w 0x245425784b10ff6 0x188e225827d116a 0x160c2db845d121d 0x12fc0c6820f0c36) (w 0x24dc0c8817d1216 0x256433c854f0d06 0x3412888b5122a 0x1fec05f87070f5e)) (q (w 0x1bc09180b1095e 0xe9413e81610c46 0x6462a584b10896 0xbfc255867912c1) (w 0x231c285811900ee 0x104410282d908f2 0x6bc16182d705a6 0x2c405f87070322)))) (q (q (q (w 0x188c006806f0246 0x1fec128844b074a 0x22d448a84af0962 0x9ac11f869e8323) (w 0x4141d2817304da 0x2454330849b0246 0x1fec0c8890d01a2 0x6462a884af0962)) (q (w 0x8aa13ec2790bf1 0xe9616982d705f2 0x1be2225c3f30dc9 0xd52257c7090192) (w 0x12b43c0436d86da 0x186e0c8873f0bf3 0x1292311c1910bf1 0x12962ea85d30796))) (q (q (w 0xdce08e83730c35 0xd9230dc8f11071 0x1dd21b2c331080a 0x17340ce82eb074a) (w 0x1a6c34488b70a3a 0xf6423d44058d32 0x12fc202855d09f6 0xeb429989470f16)) (q (w 0x15243c288eb0f12 0x3240c8810d0272 0xfcc03e80cf017e 0x52c29e856080fb) (w 0x58c31985e311ea 0x1e2c104821102ca 0x17ac13c827d10d6 0xeb403b8857128e))))) (q (q (q (q (w 0x1cf447581290082 0x1f43c187790e3a 0x324058819107e6 0x6cc3c4407d819e) (w 0x1dd445b893f05ae 0x25bc102820f0c62 0x251c13c850b0f16 0xeb403b871d11ca)) (q (w 0x1b64475812f024e 0x324058819100fa 0x13ec2734077819e 0x1dc37d407d8b7a) (w 0x23aa03bc0bf0322 0x1dc240847b075a 0x33c06486130322 0x1de31183730246))) (q (q (w 0x1e32104c1910f1d 0x1de10480770322 0x2fc03b845d0df5 0x1de1b981910246) (w 0x102c1f08a1b0349 0x11743d3847f0882 0xeb44a3879f09ba 0x1d0c37e84ad0f36)) (q (w 0x1dc06480bf019e 0xdcc09183730c26 0x696351857080ef 0x16842e7826f0185) (w 0x1e342da85bd0b06 0x126425f838b08ba 0x1e1437d878b0f12 0xf842a480bf0322)))) (q (q (q (w 0x251c23d847f0882 0x1dc1b98613075a 0x23ac0c885f90022 0x1de0c880c9019e) (w 0x48a061c20f04ad 0x4da03bc37300ee 0x112203bc0770322 0x6444ad4137870e)) (q (w 0xaaa03bc0770413 0x16e40cb82470652 0x9f62c285b08423 0x1c21b9c1370a1d) (w 0x48408f862301b6 0x2282038c0770412 0x48a038c0710322 0x15ea03bc0ff0136))) (q (q (w 0x31c44840db8b2e 0x3406a4191819a 0xfcc4a44209800a 0xeb622b86448717) (w 0x9ac13380cd0c15 0x81c17282bc87b3 0xf7e0b083de880b 0x15ba220c5330b91)) (q (w 0x165c4be4499897e 0x150418385d28a17 0x222c11f84d70dae 0x2842dc81970b6a) (w 0x165c2be857b067a 0x178e1af83d68a1f 0x17ae1f983eb0dc5 0xaaa2fcc0710001))))))) (q (q (q (q (q (q (w 0x24cc2ec4623817e 0x2431f462585c2 0x22318c835001e 0x1b5a330c1fd03f2) (w 0x6da342c1fd03f2 0x243a346898396 0x5f2346c7b7001e 0x25b20bec1e50a9e)) (q (w 0x4c346469b8aa2 0x1a7608082d28d1b 0x1a7e238842d083d 0x175c2e984310b45) (w 0x1aa6009889e8d4f 0x1f3c0d381af0012 0x2400786a88d7f 0x30413646a98f9e))) (q (q (w 0x1db444240c182e6 0x1d444f46d98afa 0x40444f471d80de 0xd7c3e4473d81fa) (w 0x91c167473f8fa2 0x1dce04f857e8ecb 0x1dd631e81f30295 0x106a3bdc307142d)) (q (w 0x1e41da477d885a 0x15123c0c47f118e 0x17542e987838796 0x15123c3c88d0f0b) (w 0x10c42eb8545839a 0x17423c3c787069e 0x8fc3b24045808a 0x64c0c681e48ecb)))) (q (q (q (w 0x121c244873a8f13 0x1934208810a8f1f 0x1c060822d024a 0x19e42be40c1851e) (w 0x1ce422e86f4851f 0x209c22e870a8f9f 0xf4e1cc83d28fd7 0x1d4035806f002d)) (q (w 0x11fc46383b48fdf 0x215e03a8122876b 0x1e0424d4859819e 0x24d442c81450826) (w 0x126e0d881af020a 0x9b23c0c0d11191 0x8ac168486b82e6 0x1ee305807a910b))) (q (q (w 0x20a2442c8f91109 0x22263c7872d092a 0x174a447c585108d 0x12fc3d048a18b2e) (w 0xe6c1c983f89153 0xe6e0ed87648727 0x17542e981b10f05 0x1e0e18182ce87f3)) (q (w 0x25e2458c1fd02bd 0x1dcc23a48b58b06 0x5b403381e48ee7 0xd344d841ff83fe) (w 0x1c9a472c5b90b4a 0x7040c28235077a 0x157c2e485c70aba 0x23de2cb841e8e4f))))) (q (q (q (q (w 0xcba480c4fd0abd 0xe6432a490385fe 0xa944814655896a 0x22b603888ac9217) (w 0x11aa486c5a10ba1 0x1c1bb490f8732 0x257a488c41f13f2 0x12042eb49158a66)) (q (w 0x247614b8046922f 0x1b1a491c27912d5 0x139a43ac4bf10ea 0x114c38a492782ce) (w 0x1174384492d88a2 0x15dc050822c925f 0x24bc40c4933848a 0x212a496c92d125f))) (q (q (w 0x114c3fd49378732 0x914133494d8e0e 0x254e4648890929f 0x26624abc1dd065d) (w 0x1c424acc443070e 0x114c389495b88a6 0x7e4187832e92bb 0x99c04c822c92bf)) (q (w 0x3f44a9496384d6 0x25a606886130202 0x25e622183870b79 0x16d2479c0c711e5) (w 0x15824bdc4db09ae 0x1e5a498c4811262 0xcfc33c499187d6 0x1a7e04f869e8cf3)))) (q (q (q (w 0x64226bc4d7135d 0x4c36b419181a2 0x21ae069886a8daf 0x25b235cc4b50d71) (w 0x23b44da496d914e 0x102619a8408933b 0x16ea2cfc3530b3d 0x152c34d45bb89a6)) (q (w 0x268626889d48d37 0xaea0e1c4cf0385 0x57c36b42bb89a2 0x12c6258899a8daf) (w 0xb0a3b9c2270ee5 0x12d438242c3801a 0x30600280c08e0b 0x11a041c0e90105))) (q (q (w 0x1edc346499b8562 0x1db42d3857c8d1b 0x268e0b9866e8b4f 0x11e2344c68903c9) (w 0xac419749a78902 0x59e0118166935f 0x26c6146830b065d 0x227a4dac28d065d)) (q (w 0x206a4dbc011002a 0x11124dfc72b074e 0x1c0bd49cf8142 0xddc224417b845a) (w 0x2756013826a93a3 0x89435481a9029d 0x5120a7c9b7043a 0x13f442841a9818e)))))) (q (q (q (q (q (w 0x68c28349b7908a 0xf640b981428347 0x210427e884c87b3 0x20fc27e88488a0f) (w 0x3c009862c93af 0x276e0fe81f90cc2 0x2400780130c85 0x64446849dd9072)) (q (w 0x11b24f2c00b1122 0xe6429049e78732 0x27d612f82ce93e3 0xb42500c16b04c9) (w 0x564477874d8e9a 0x3141344a0d85f2 0x1b6611186d8941f 0x20e441a85851079))) (q (q (w 0x22742c28630907b 0x2400780130c86 0x16c0ea4a13907a 0x27d40f2405b8a86) (w 0x3c009814883ab 0x1b5a26ac4d50012 0x4c0a145438432 0x28560af800f13eb)) (q (w 0x209a023c1f9008d 0xcba50cc7390916 0x75e17c88ef03ae 0xcba2fdc5fb0c51) (w 0x16c2314c2a503fa 0x10442bd4a1b89fa 0x2896208802e9447 0x19d2514c5831445)))) (q (q (q (w 0xc141694675875e 0x14ba516c2d70a86 0x150c13444c7898e 0x1912016c02d02de) (w 0x5fc2d14a2f8992 0x9240bfc7850d4e 0xa601489d49463 0x169611182190b49)) (q (w 0x27560bf81d10d4d 0x150a519c0cb04d1 0x28d6134826b02e2 0x172a313c98b0c4d) (w 0x199c35e8469116a 0x96245ac6cd0be2 0xa6426a4a37841e 0xc0c1684a398522))) (q (q (w 0x28f615585b89477 0x12be21b80cf095d 0x28fe06380cd0df1 0x4c00780090c8d) (w 0x69c04e4a419062 0x4c00481449487 0x3c0048750948b 0x16da523c8010026)) (q (w 0xbfc2e94a498b2e 0x293622e86fe9497 0x293e32084890eb1 0x3c00980090c59) (w 0x4c3184a51905a 0x294e1c388528c63 0x20fa52ac29704cd 0xf5c1ea835f0732))))) (q (q (q (q (w 0x25ae13d896a94af 0xcfc19e83491339 0x296e111857e94b3 0x17c24a8c15912a1) (w 0x123431e4a5d80e2 0x24ee177893a94bf 0x27b2530c071138d 0x116431e49ed87de)) (q (w 0x4bc3724a6388aa 0x299e26486ae94cb 0x16c422a823b0b26 0x14d4531423b8646) (w 0x298e36388f50aba 0x191250fca1f1181 0x1642534c491091a 0x297a533c23914ce))) (q (q (w 0x15944b14a5f8922 0x86010816894d7 0x5a613f82750545 0x139a13fc4171249) (w 0x59e27e89a502ce 0x249611289ab0b01 0x12ea4d5c68f0a39 0x12543954a6d890e)) (q (w 0x29be16c82fd127e 0x1b1a538c1290e55 0x1af2539c5331356 0x29de2e48a7594ba) (w 0x1db62c0876d0835 0x79253cca5f0295 0xa7c2dc4a7b82c2 0xfcc53645998b32)))) (q (q (q (w 0xfcc24a88c094db 0x1b945388a7d80e2 0x8dc40a4a7f825e 0x1b94540c54b07e6) (w 0x271a541c7c90256 0x1c4541870904f2 0x1ec43e482e10f32 0xc5430a49c794fe)) (q (w 0x14c448b43158626 0x23d433985610976 0xc5a319c6330c6a 0x108c2ca43178912) (w 0x181630285de8b2b 0x18d625f854f1025 0x27da48bc1d312a9 0x27de23c89558b06))) (q (q (w 0x298253fc597051d 0x2a163848a8384f2 0xc9a543c0710bb1 0x2a260f388ad915a) (w 0x1c437281f51245 0x1e640928709024e 0xfcc2b04a8b8f92 0x1cac0fa80a8951b)) (q (w 0x1c43e487b11516 0x26b2547c12b0dca 0x2a1248bca7f122e 0x1cac16f8799151e) (w 0x29fe3e487b11516 0x251435289f70ba9 0x251631085f701c6 0x18824fbc5970ba9)))))))) (q (q (q (q (q (q (q (w 0x4b44974a85841e 0x132545ca7f125f 0x7f40fc86150616 0x2a3e1f988c0809b) (w 0x972548c4891181 0x153c059881302ca 0x24ac07380e50bca 0x179c3228817041e)) (q (w 0x225422d84570926 0x261c2fb88c11132 0xfcc3a9880f0fbe 0xa9409787090dca) (w 0xc4430a872b025a 0x2ce16c830b061e 0x43c171877500fd 0x17cc22d84570926))) (q (q (w 0x1b1c460894501b2 0x1d4c40787df114a 0x205c10783f30e56 0x185438481bb13ee) (w 0x4b4137829f0dca 0xcbc09786290252 0x1343cc80710166 0x271c40d8a7f1516)) (q (w 0xdf42b0404d8f62 0x4bc54786e480ff 0x29fc026848100e2 0x130c273404d8efe) (w 0x13ec1378a488167 0x15bc2ca857281b3 0x13042c3856e81cf 0xe5a087c67b0296)))) (q (q (q (w 0xa961a6834f0ed2 0x117a188c0a10451 0x277a1bec5fd0cbe 0x2242ad439780e2) (w 0x1caa044c2c1057a 0x49c4df42c1824e 0x205437283eb0a66 0x15442a58a810ff6)) (q (w 0x1dfc3d8881b00e2 0x914472445f8f92 0x91c2e9455b8b72 0x12fc2b942498492) (w 0x8ee11d83268b0f 0x22422cac62f0d66 0x18140b340b98172 0x12fc0f881eb05b6))) (q (q (w 0x165434083270646 0x13f42f885f70c5e 0x9443a9880f1026 0x59e3d88819009a) (w 0x1344b1816100f9 0x1f640985f70d02 0x5642d082410f09 0x174e03889c88b2b)) (q (w 0x164a2f2c21d140d 0xa2c9c5b1084e 0x165c15289f7093a 0xa962d087848007) (w 0x274a2f9c54b0efd 0x22bc144828514c6 0x1fec0b383eb09fa 0x1dfc2a785511026))))) (q (q (q (q (w 0x20643a9880f0fbe 0x17c418f887e8cbf 0x15443fd816707d6 0x197c40c877f0a9e) (w 0x1c42f988150b82 0x1f42d0807e82cf 0x205c2f886350d32 0x18cc193826f0bce)) (q (w 0x258a03fc3eb1392 0xc4c14c816b0bce 0x1f2189c04d062a 0x16e403ec6350b42) (w 0xc8c48b826f102e 0x17c4460862f0902 0xfac2a788150fc2 0x15443fd831305b2))) (q (q (w 0x1f2403885f302ce 0x1f440b431388be 0xc8c4fb85d504de 0x17c4460862f0902) (w 0x1f84408800280fb 0x14c44bf86448007 0xb6c1b385d70992 0x1a643458481084a)) (q (w 0x18d44c388c100fa 0x203c3ef88170be2 0x1f640987b10ea6 0x23d419180d91305) (w 0xb7c33b86710c6e 0x14c4240872b0962 0x1f445089f70006 0x1fec1f5807f0626)))) (q (q (q (w 0x1ec433c854f0aa2 0x59c03885f3102a 0xe3bf87c908be 0x1f6120824704cd) (w 0x209a03fc16b12c5 0x3da06cc851090e 0x17ec17b40f7835e 0xbde179872882cf)) (q (w 0x1bf201ec38d0079 0x1c02088c9090222 0x2912140c9090502 0x20d2189c15f001e) (w 0x1d34167431591da 0x17ee41a863088bf 0x1b6a318c5eb1181 0x99a319c6f104f6))) (q (q (w 0x10d4057465f8286 0x121c37340af8122 0x123c32244358de6 0x1c143f646718926) (w 0x188233bc3350fc6 0xee4235474d840a 0x12144c388c10cc6 0x3c2a18a3a8eeb)) (q (w 0x245e49d8a689213 0x197a495c2450dad 0x1214438465f828e 0x26fe0028376928b) (w 0x17222ddc3810b75 0x16942dc49c78472 0x27261af84ea8b4b 0x20224e9c5331009)))))) (q (q (q (q (q (w 0xa8a522c79704f6 0x4c3204a4984e2 0x208a531c00f0012 0x1b5a53fc84b090e) (w 0xfdc23e4a81860e 0xfee1fd863a88fb 0xc4a2e3c89b0b8d 0xbfc0bf463b8392)) (q (w 0x20fc50d88489137 0xc3c18584d49517 0xc2e1858784951f 0x90c5074a9382b2) (w 0x5641014243818a 0x11744044a9582aa 0x11743df4a978e0e 0x2a6e148804a9533))) (q (q (w 0x150c54ec3130aa9 0x11744284a9f917e 0x2a6437f4aa18e2e 0x2a8e24a87389533) (w 0x2a9639484951015 0x2a9e38b84531035 0x2a5a551caa310a1 0x21b4554c4bb07d6)) (q (w 0x2aae229870e90db 0xc62556c07d12c5 0x274c2e643198252 0x186c36b49d39016) (w 0x2ac636b88d4955f 0xeb61f783f10759 0x27d2506c2191419 0x57e007815f0012)))) (q (q (q (w 0xd8a07ac0f50f09 0x744101430f861e 0x2a5412582128407 0x23c4472896286c7) (w 0x10340c7824293eb 0x90e062844504d6 0x5ee4cf817b12c5 0x1102447c533111d)) (q (w 0x2114420883f0b0a 0x2a56299898c8883 0xf02531c73114c5 0x2a343784ab3822a) (w 0x2ade1f986d2956b 0x1ec24adc95b1029 0x1caa3d8c6ff08a6 0x2ba55cc6f508a6))) (q (q (w 0x2fc25740af849a 0x12be05e8a3e849b 0x276a4f2c01113c9 0x10dc4b449db905a) (w 0x12de25b85e292d3 0xc5a1e9c4b507a5 0x2644344317895a 0x12b62568a6c8bc7)) (q (w 0x295a0d1c4cf0345 0x4fc43b44b38966 0x21de47888e490d3 0x27922adc8f10ab5) (w 0x12d448748e5802a 0x75e14681d6896b 0x12da487c3ed07a9 0x160c4c049e587da))))) (q (q (q (q (w 0x14cc48c49818e96 0x29043b88a1314c6 0x284e096892c9233 0x280a0d4c0cd0351) (w 0xed420e842d069e 0x1b9c24486d2883b 0x28fe0ca85bc9407 0x2a7252bc1cd0625)) (q (w 0x148c3354a638dae 0x2a76200831694db 0x1a9c1e081cd1135 0xbe44ee489b85fe) (w 0xd7c41042fb85f6 0x2af629989009577 0xd1c55fc221028d 0x47c03a805b059a))) (q (q (w 0x16e0d381d500de 0x206a560c7270b61 0x26f41334ac388a2 0x139c0118364937b) (w 0x8640b589188047 0xd96023826904d6 0xcb4194805b1231 0x4bc1b2828d0526)) (q (w 0x17c435e80d10252 0x110a02dc0011426 0x2af452043298672 0x7e40fe81e713b6) (w 0x78447785a686cb 0x16c36c82231422 0x16e000854b0cd6 0xd962f086c306c9)))) (q (q (q (w 0x86c06881dd0cdd 0xd9602d83651426 0xd942f0c0d104d1 0x2ad21b2ca130002) (w 0x21242f885330d32 0x79c100836510a2 0x278427443658002 0x8b40b082630142)) (q (w 0x1784120c24112c6 0x11042fb868109fa 0x110616c85f10d7a 0x17dc34082411379) (w 0x212c42289b7097e 0x13fc4384241909e 0x2ab40b084e70a02 0x162c2c48367033e))) (q (q (w 0x1a3c2e485cd0a3a 0x14cc25f86bd10e6 0x1efc42485f10d8e 0x1dac3fa88371086) (w 0xb641208441109a 0xd94509805b065e 0x161422e87128483 0xd962f886b30b62)) (q (w 0x212c25f89971349 0x284c27e8365109e 0x9bc2fb8681052a 0x90414a88650482) (w 0x10ac2c5887086cb 0xbac08985c906ce 0x19642c586688883 0xd9c52f87550296))))))) (q (q (q (q (q (q (w 0x12b41f984571182 0x110439c81350de2 0x1fd43b5850109fe 0x6ec25f8533106e) (w 0x1a3c2f886bd0cda 0x4d64c386a30d8e 0xf44220c5511011 0x146c09a891509ca)) (q (w 0x14cc25f88730d1e 0x21243c689dd0d8e 0x214442187150f7e 0xa541498365109a) (w 0x284c21b8241051a 0x222449f413580b6 0x160c511812905b2 0x79c19782d90b92))) (q (q (w 0x90650985331202 0x2a821b2c21d0bc1 0x4b438843d1825a 0x1174388458988ba) (w 0xf4412085888bc3 0x19ac2f886990d7a 0xd944ed4241826a 0x121c41043658002)) (q (w 0x24fc2e485831446 0x1af41b2832f05b2 0x211441f85330be2 0x4d43358a130482) (w 0x90414a8a988483 0x44c3e7436580b6 0x288c29981291112 0x1acc35e85b10b06)))) (q (q (q (w 0x19ac50983650be2 0x90414a826f026a 0x90414a85e109fa 0x219412082951542) (w 0x2862120c241052a 0xbac08985c91452 0x17c435e81290e72 0x212429987bf1426)) (q (w 0x19ac09a824110a2 0x152c000405b80b6 0x1fa02dc05b026b 0x7e4197407f82aa) (w 0x26843934241861a 0xd962a78000861b 0xa4c03f405b80b6 0x295c08f81d487a3))) (q (q (w 0x26d414986a71136 0xa4e17f88bf1206 0x28ec0eb811d04c9 0x7e40fe89d50a86) (w 0xbfc45f8293065a 0x42a5800100b6 0x69c4d48a9e84cb 0x1a4c3358a0703c2)) (q (w 0x4132854b0446 0x267a132c05b05fe 0x11444ee4293938a 0x1224413432d8c2a) (w 0x1c4c38d87108b13 0x1b0e068812d0892 0x1c6e1ab816111d1 0x31414a844904d6))))) (q (q (q (q (w 0x117427e86c290e3 0x2942361c5f70d02 0x11144af86970616 0x21940628295141e) (w 0x284c2a583d10d86 0xc2e132805b0002 0x230435584930685 0xfcc22b845b0466)) (q (w 0x1bc439c871507ee 0x4bc094812d088a 0x1a8c41b87f501a2 0xf7c2754697930e) (w 0x11241fb83570ae6 0x12fc34b43df888a 0xc2c421884d1092 0x4509854b0b82))) (q (q (w 0x257c346430b80b6 0x1bfc14a81330486 0x145c030892689d7 0x16c44f5808903ee) (w 0x160c16c86070c22 0x14dc2e885d70c7a 0x12042b185310a6a 0x2a5c55483eb1306)) (q (w 0x21c442f87110e1a 0x17bc35a868111ea 0x17dc36386570ce6 0x116427586cd0bb2) (w 0xc74128845d08aa 0x16c2a885650a96 0x257c36b408989fa 0xa540998a0f0486)))) (q (q (q (w 0x1b5a099c82d10ca 0x294c1c486850336 0x98c1bb833912be 0x214c476844504c2) (w 0x1794208867f144a 0x4a439c41f78fd2 0x202441383eb1522 0x12d2044c5510112)) (q (w 0x1224121c4b1112e 0x7dc044429581d2 0xc2c2f285510266 0x284c2a5866b04ca) (w 0x16e1b2805b0002 0xc4a044c2211465 0xcf41944133834e 0x99625f83de83ef))) (q (q (w 0x1acc38984fd04f9 0x17c422e88651542 0xc2e06588c484fb 0x17b218ec3eb096d) (w 0x1b642d38a1103c2 0x29641118679051e 0x88c35b88fe83c3 0x1c4429987268653)) (q (w 0x2a8442f88610e1a 0x16b422e845510ca 0x1a6435e86810b5e 0x4d42f885f704fa) (w 0x78406887c484fb 0x9f6496827d0446 0x19144ef828b0991 0x17c447a862f13da)))))) (q (q (q (q (w 0x1bdc38187010d8e 0x2a6455088670e1a 0x9f422e845508b2 0x1fb44d0427d80b6) (w 0x3144a943658ec6 0x16142998ac08713 0x1f643ea87d309fa 0x1f0c3e687490fa2)) (q (w 0x2104517890087bf 0x223c4f687670fe2 0x115426985ab0b0a 0x14cc36744eb88b2) (w 0x204c40a84fd0a2f 0x141c28b88468a6f 0x132453483a28a2f 0x283c13783271516))) (q (q (w 0x50419b84cd040a 0xfdc28b856d0ae2 0x13ac29b80c5088a 0x18bc22c84510516) (w 0x17c435e86b30d32 0x99219bc9870d46 0x213c561884b018a 0x152c1ef8337108a)) (q (w 0x1acc34c845500b6 0x261c35185f10d7a 0x9f400085f70d02 0x78405e832884cb) (w 0x19ba0f0c27d04ca 0x17aa194c26d0142 0x1c1445143378256 0x1f643e587d3090e)))) (q (q (q (w 0x9ac26485c28747 0x27b426681610c8a 0x217c43084e511d2 0x24fa145c28b09fa) (w 0x208441f82e1090e 0x1af4340828b0f72 0x17c42fb862f0d32 0x11241ab845908aa)) (q (w 0x16c2288003018a 0x202c1f583d28517 0x20a436686570aa2 0x152c1d1828b1096) (w 0x11241ab83f70002 0xc06284450822 0x9f40f0826508a2 0xc1c48441e180b6))) (q (q (w 0x28ec35f426585a6 0x1ac09c427d85ae 0xe8e22e87008517 0x99613281ab1211) (w 0xb4c16882210289 0x2e606280b887bf 0x13ae07e80ef0c81 0xa28bc1310dd5)) (q (w 0x232229bc451088a 0x1be22b6c0ff0322 0x24b22e1c0970172 0x1bc0918613017a) (w 0x5e58002 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425502),(1,117660630597718),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(12,73449401725068866288173190),(16,1324114368224616471),(17,487301631484064890391735115939970007236679),(20,101167351849095),(22,68915671629080378624761991),(23,14430126215),(28,1094495120404373705),(30,1049431081818857606),(33,8966176069101918019757),(34,139104597278893),(35,869297544769167533),(37,139104932528309),(38,117660227911766),(39,842270997189091467),(45,136352395354206),(48,100949106390483070995275783),(50,133605092409491),(52,10847158449930563280902),(56,95),(59,120410684416142),(61,510089935692546072168654520454),(62,103916131229862),(63,8929061902373466005673),(65,7159938206510048107425011870220317),(68,968376736571383955),(71,130869245464505973024653331),(78,103366643761299),(84,423374103060545565),(87,134700644655253),(89,108211921663782136115421222),(92,6752197464743073595478),(96,532370438769445160685260710023),(97,11437499272096421175334),(108,1135043460169924701),(109,1139547611231699154),(115,921139219441970303187357696050),(122,1139544861848338609),(123,846779546028187787),(124,500916249595990120877827675837286534676546),(135,549957784193497929607120731413282958934050),(136,1116992773347090489),(137,14020088505352482938909),(153,8412557569709665771688),(154,1925214),(155,128107534688406),(161,873790146729820294),(162,873792345753075846),(163,873796743799586950),(164,124804368777350),(165,14905419600110310195234),(166,873791246241448070),(167,4929100957977402469016370397888576),(168,873797843311214726),(175,1026919682631073959),(179,2515266397298923014271456770277404),(180,123617129618052973334986786),(188,819750800968704134),(189,599232499111769452597506064552),(190,55012618834602977764950150),(191,76473708765685620539818156),(200,100615448510550),(203,16712106153),(208,13355924648406880313355),(209,297137347494716228791800496162),(210,1878064824006098994),(212,873798944500670602),(218,1053937981860438154),(219,1053944578930204810),(220,1053944579064422538),(223,1121523863249158325),(225,309521583849251543470790049826),(234,465521978879489530049099808910),(235,7121285486199667286183),(240,76171477256710726546825310),(251,1761475),(255,788223404620783751),(257,1067450430144184464),(260,963870386017198219),(264,1121530460318908568),(265,1121502422705299632),(266,282280554095039643588122443794),(267,2312442300355490579888528234397714),(276,837769598330101906),(277,1089971177462849682),(278,1089973376486105234),(281,921139219441970303187357958226),(283,4612167947572344217617),(285,62480206480009918516158323808073613346),(286,126034796609696959604080660),(288,869295894897729693),(289,481935743771074586),(292,139104060121269),(294,118207634554904),(306,76472970648196653763477643),(318,626455695217627941818929987648),(319,1094495670428459155),(320,1116998270905163831),(321,1441187618846318617),(325,864787346192793743),(327,1099011912761753775),(329,8486331036855090684078),(330,481935193209790493),(334,7121285487298574753916),(337,15089887040847405711394),(338,9335174026259726770348),(342,1116998273120780440),(344,1116994424628682904),(347,124829523398551106010865738),(349,309521584144417456451582492706),(352,117657475661852),(353,8929066404873044705419),(371,136904767873081),(379,7600761188634916823101),(381,9150454359204419666040),(389,120410953146515),(390,34714767393885933318021882538747938401839449702434),(391,1139544861915488429),(392,950361788171845811),(393,1026919682631098536),(394,15369650290),(395,1558295504352665629),(396,9298028311794029068460),(397,9298023808193931870364),(398,1504258906229694478),(400,517282369375258673271751436169384236122146),(404,8929174493463661822102),(406,1117010367413059752),(411,13825679441),(417,14794739153262386675778),(429,136904701190297),(433,75264672044902129350328464),(434,579393721339288561628003860520),(435,1630361895557636173),(436,14362722329),(437,968382784556294282),(438,69823878766432928203858114),(440,127008023134415),(441,1117020816129319062),(442,15503908999),(443,1035941177416278150),(446,297135835747199956538173702168),(450,118207835914375),(452,64986515001748312434982998),(453,1657393389530120209),(455,344404639948950028715756341033483958829192),(457,2028466291749516073564784185065478),(459,68723839295536),(461,842274847292006575),(463,14429659207),(464,995415378108162204),(465,105563317805120),(466,73147133372170714242826386),(467,4612172458869559615517),(470,1837523628984909849),(472,1053962173398221003),(473,981897982156300426),(474,8634062630277010899082),(480,1139516821147566234),(482,130306826453197),(483,8634112159971199967296),(484,100059182235664),(488,8929093428670369226921),(489,12322906976431257542726),(492,7158165463547801387146),(493,846779546028163211),(494,1103514961828012178),(495,58639839069354975732777094),(506,120410617757883),(508,76473560948512811589664939),(509,156546505898354161178027518096747805097990),(512,2842718),(514,11585118260682304167978),(515,12470404365078758055954),(516,282280555275775397087943393298),(519,102816485294234),(524,1089990970954121427),(525,981902380739747986),(526,599233709255209296722970951818),(527,1089990970819895442),(532,120406792102030),(538,1135026962529230864),(540,120960977551507),(544,136351186878542),(549,117657408553041),(559,8633923006042299809964),(562,1094478076094881962),(567,842273196279382070),(570,1094478076094660755),(574,990912328102002771),(587,2515266406971510306941989988876316),(588,13651113095330943262770),(589,986406528444915883),(594,9335151499467107565724),(595,138553297944732),(596,133605361377430),(598,193522435842065),(599,100615448510488),(600,23623073871),(601,827014676888993628745944915982),(602,12765628834750780792858),(603,12322888959833724805134),(608,194620672491619),(609,194621209395299),(610,109416789780675346681192522),(611,1090000867967975594),(612,15089887047994768236578),(618,124806650757288),(619,128108541313191),(629,842258351731556380),(643,1117025763930816617),(645,9335174031210079281335),(646,136905573867689),(647,9335174031210683580598),(648,128108541313192),(649,136355079848104),(651,1035914236226486288),(662,9298023808193931911324),(667,945861487347548281),(671,1089975025887764626),(673,8412557571359201657000),(674,130307833036971),(682,1139516821147631786),(685,76171514204267911373545639),(694,66196621548096595644432470),(707,13651108587333000773682),(708,1117012562409136157),(710,14698602643),(711,6899906535768877908119),(712,13724918087124272185396),(713,931043344219167655751412285492),(714,1139547610627350707),(716,136905506693301),(719,139104932905173),(721,1117027414004367540),(722,76171514069136283052466355),(723,9298276039463032750258),(733,2434178864865653283477311055216692),(737,55314075418151553732362264),(739,1562817797959811164),(745,12684107824),(748,3539038),(749,14351864145614343323654),(750,13651153631026661179442),(751,14315123789751604543522),(752,128653061988458),(753,103366643605651),(754,1116993323237728350),(755,139104933011640),(756,1896046233139953702),(757,13825605713),(758,134702725243050),(759,3547451),(760,3383390),(761,15772336214),(762,262473513392650549699564290058),(763,3440734),(764,174),(765,1089970077414260850),(766,14499591248083033849922),(767,3187043),(768,3187015),(769,133606032556210),(770,10884029392041627942946),(772,3350823),(773,873796744135131270),(774,8929066404872709161106),(775,100953238731410043491188815),(777,118209782169742),(778,963869287847886934),(779,626472924476854018960980017339),(780,8966135548799832473746),(781,15369437304),(782,120409074057386),(783,3547447),(784,423371354281492506),(785,64986847187276621310918807),(786,4612109392530448465962),(787,4612231017210527318076),(788,1121502422705234089),(789,3350845),(790,1035908187906162790),(792,113259362107484),(793,9150404794861318774800),(794,7895994656711577985110),(795,3547457),(796,1139544311555645621),(797,1026919682966642856),(798,14942313105852063088706),(799,1089951383434608754),(800,702641815480746012),(801,1116972981198831736),(802,15052993570294320398402),(803,1053922586415644778),(805,125903880405126),(806,14430126233),(807,3724368744495445259213762556098501381221564482),(808,14020088509751536091181),(809,3383631),(810,481935193277063182),(811,3514703),(812,3187027),(813,3449175),(814,3514711),(815,7158165463545855164550),(816,8412584591307564245127),(817,3416411),(819,3514715),(820,916177787583101432530488442964),(821,15705358563),(823,8929061901822569136274),(824,15052993575241854238749),(825,3514721),(826,1058466323049701515),(827,1053962165746786371),(828,1859759),(831,1094498968963571890),(832,3449191),(833,73450582456316567458594962),(834,564559297937638673671957897362),(835,8929215044004330766538),(836,579413066993516285054074077322),(837,3416427),(839,3481963),(840,1094478076094898330),(841,1094478076094898346),(845,8117553796213009563823),(846,103366643761291),(847,133055739748507),(848,136355885326525),(849,3416435),(850,3449203),(851,9335169527061367193780),(852,864790096045736000),(856,63140865398124028221031242143631999042),(860,100949254004974105169363023),(861,11585118278274758623261),(864,837771247530205330),(866,7084382990303103352984),(867,3473502),(868,16309330098),(869,14831829072),(870,3506270),(875,1026919683100868776),(880,1441187618846343197),(892,684627416971264024),(898,481935743771099215),(909,1612398079213772903),(910,864787345521631296),(926,864793943195304000),(927,8486466149785069477952),(929,819735405792378934),(931,837749804301860922),(933,1121530463070748872),(934,806196014372839450),(936,927821796849270862),(938,14315123807345938333762),(940,981864992377716826),(942,73148646126798443791212718),(944,563008783602286640),(946,102816753819818),(948,133605831188693),(950,8966135553199758000274),(952,1135006073687965820),(953,1099011912359174291),(954,51683154042906),(957,76473487157030168680571050),(958,995415378779332754),(960,968374534997622918),(961,1139513522210095274),(962,1139544861848338604),(963,1139539362880913579),(964,833262149740863630),(967,138548934844507),(982,1914089222441615402),(984,117660227665978),(999,136349912072220),(1012,133605092679827),(1013,136354072821850),(1015,96217066496016),(1054,1135043461781430389),(1065,133605361377478),(1066,13429788191944845393964),(1067,96217603424391),(1068,118209245298823),(1069,1504246261309063238),(1070,183623744045126),(1072,196819561537571),(1073,1116971880478679089),(1074,136354878128230),(1076,2028404386284037923462673126735878),(1077,968374537145409671),(1078,1117005967486861404),(1079,126453501706321),(1082,4243233078744483151910),(1083,76171514204267911373553831),(1084,1094495670428688586),(1085,118210788794503),(1086,1657391188694999088),(1087,1855549572299366448),(1088,8965991420966902775942),(1089,11806479192865622130736),(1090,73146948904731627220058258),(1091,14020088512500382261301),(1092,138553096110173),(1093,837771247731761298),(1094,139104596893867),(1096,963850593868234838),(1097,3481935),(1098,3449143),(1099,2892123),(1100,3416379),(1102,1134987379708313724),(1103,864771402066083904),(1104,1139547611231781052),(1106,423369154989801494),(1107,14765744323),(1108,8486321992267675230262),(1109,16980418780),(1110,4362534960),(1111,51681409073200),(1112,7195099482442733838508),(1113,9150548936445525671993),(1114,601692660903777071975251804186),(1115,3416445),(1116,1121496924475826326),(1117,2028466290842674116885172300431366),(1118,1139516821147631770),(1119,16980418748),(1120,6308986960),(1121,120409073827982),(1123,120410617782426),(1125,102814740168794),(1126,96217603424395),(1127,102816082477195),(1128,14430003350),(1129,113811198787734),(1130,1139547611231699122),(1131,103366642786331),(1132,139104933011688),(1133,990912328639307915),(1134,8929260079443331440723),(1135,1134992872366907451),(1136,8929061886975671803965),(1137,8929206021953145167936),(1138,13087727702),(1139,9298212941231439749181),(1140,1612355193964904486),(1141,95667310641286),(1144,16711983288),(1145,102816686727315),(1146,3481969),(1147,76473745672675772358877330),(1148,102816753819802),(1149,8633918497494601515146),(1150,1135044011537268948),(1151,1094477526070509718),(1153,1139516821147680944),(1154,1135028616293875868),(1155,117658280968208),(1157,9335174003719671251113),(1158,1139547610761887925),(1159,12322848423038628798478),(1160,599232500292500700848365093064),(1161,120960977617083),(1162,563008784273490000),(1163,2535548816574497813508442351271970),(1165,1657393389530579023),(1166,9187347846252058771629),(1167,1094477526070542490),(1168,1116999922856960055),(1169,423374102792110105),(1170,1094498966614499475),(1172,76473708765686722736128212),(1173,1103507265045233832),(1174,16644751512),(1175,136353804722262),(1176,13577943152316289515568),(1177,134704335896755),(1178,14698438810),(1179,9298212923638247186507),(1180,1121529911972421813),(1181,123617277192009961460531234),(1182,1139544860908855483),(1183,1711436585058926652),(1184,869297544030929050),(1185,91819556847751),(1186,16617236436735065265426545372020670498),(1187,1094495120404332698),(1188,1657393389530382384),(1189,7084252354570109820987),(1190,117661569843278),(1191,1103483076057931942),(1192,1116998273120706712),(1193,6752183951195412414550),(1194,1666466566462398514),(1195,869298094524981415),(1196,8597218684474540802242),(1197,128657222991978),(1198,133051108442199),(1199,1139516820946280621),(1200,1094498968963555482),(1201,8929061902373466046630),(1202,1094498968359362743),(1203,423388948615282714),(1204,968376736503939206),(1205,544987236320862256),(1206,8634067138824709456076),(1207,1441220604597829661),(1208,120409141239978),(1209,120409141239986),(1210,1630371791766306890),(1211,1441220604597854264),(1212,1121514518809747640),(1213,2040037),(1214,1099011914909311159),(1215,202317388111945),(1216,616563661211363304340124827708),(1217,202317388120143),(1218,8966176068551893532811),(1219,3407966),(1220,423371354281426970),(1221,3121246),(1222,563013732344250460),(1223,11806479223652350386217),(1224,113261912137782),(1225,73450914385104509913620614),(1226,423370803921633306),(1228,8486470663288825381058),(1229,74960522101592658407694488),(1230,9298276039463033012434),(1232,309517956149306867213540851746),(1233,73146875099735434166681735),(1234,1612355193965133894),(1235,120410617364573),(1237,1914089222441812010),(1238,1139547611231781084),(1239,74960522106096258035064984),(1240,1139516820879220912),(1241,145657470096019569166547312004427082432546),(1242,869298094457921712),(1243,1135043460975263849),(1244,1139540462862344379),(1245,1504258906229694538),(1247,1035941177416278155),(1248,1441220604597854256),(1249,136905573802167),(1251,14020088505350335438901),(1252,13208332681419566997542),(1253,1666466560019808338),(1254,120960977551547),(1255,118209513701523),(1256,8486470661089399062662),(1257,114857251076358489888112700),(1259,1117021365884239977),(1260,1139544861848600780),(1262,1116991675178483832),(1263,563001634830377008),(1265,6775131975356348764950071230414920),(1266,12322888959833657188366),(1267,104576031423285595711594522),(1268,9335079443521531822237),(1269,13873608934620693921833),(1271,1657393389329047629),(1272,13355924648408021327914),(1273,14429085767),(1274,623997044361362731071933178036),(1275,1139547611231649980),(1276,1089990971021230278),(1277,1139547609687875765),(1278,6308986959),(1279,14430027929),(1280,6789226075725204103318),(1281,981870490338172944),(1282,118210789040281),(1284,12322848430735546228806),(1285,67963555842068352477073370509482319890),(1286,8633945524040772264110),(1290,8412526040113757872262),(1291,8929070911221921120426),(1293,1693419988130259000),(1294,8929215044004330766411),(1295,14020088497655901552689),(1296,522480785271013458),(1297,1099011914909573335),(1298,133605361377415),(1299,842273746773524627),(1301,136904701305001),(1302,68915671624569631903293594),(1303,2028448957264014187378789700739106),(1304,626472622319213121990771024044),(1305,968375087236792467),(1306,69823878640316744065187990),(1307,11437499272096421175318),(1308,1121521114201645228),(1309,1139513522210095258),(1310,75264635146909832480882840),(1311,136901547139241),(1313,846779546028318867),(1314,9150512902143969075257),(1315,927840490828922958),(1316,1012665177679264895597375979554),(1317,1139544861982597307),(1318,102264782921786),(1319,8043483057952845250653),(1320,1035926881885814886),(1322,1121502422369714342),(1323,1067478468093370536),(1325,1099011913835569335),(1326,413),(1327,14942425704639981224002),(1328,4362567736),(1329,76472970675220451356410024),(1330,117660696887312),(1331,2434178864865468816027776591470626),(1332,15053106169082238533698),(1333,6863017558368784269427),(1334,15906685155),(1335,940899114509532887178367819862),(1336,117660696887324),(1337,563008783870836778),(1338,381),(1339,68727262249020),(1340,2535548816574497813501294384840738),(1341,792729753094307879),(1342,8388845585),(1343,1135035763588415581),(1344,76472970657206052846985384),(1345,35738154885145),(1346,4243174508307478405146),(1347,432),(1348,11878801464),(1349,113648177682804466787369016),(1350,202317387661329),(1351,1139535513248047272),(1352,51683154067485),(1353,1139544861848379573),(1354,563013732277141596),(1355,136353267515470),(1356,136351925338170),(1357,139104932520117),(1358,423388398255300637),(1360,138555109343356),(1361,1135043456009175133),(1362,1135020366264770638),(1363,138552827641980),(1364,12987624833859011199068),(1365,126454038577239),(1366,8929075414271926919334),(1367,6789212565475876470904),(1368,626472924476817994559859818664),(1369,9335047902930104828061),(1371,85771571306524),(1372,117658214400028),(1373,8486484108109022879815),(1375,7158178974346951868550),(1377,138552827412601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577436,get4 s2577436 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577436 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ea303c4890961 0x19bc135856504de 0x23a44d28161099a 0x145a11dc4fd10c2) (w 0x2a743e5451783ea 0x8ea308c7ab0e46 0x17dc31786b30d02 0x20c25d423b8be2)) (q (w 0x2084095848910de 0x20ac3dc88650e66 0xd5c308823b0ebe 0x34429b844907ee) (w 0x3b408184510006 0x1704006805b0202 0x15fa041c5e503c2 0x32c513423b881a))) (q (q (w 0x9f40b584510f92 0x280213ec89f0442 0xc1c191801304de 0xf7c05c8a3b05b2) (w 0x1f8438488110442 0x22432f40b99122 0xf7c16c832304de 0x114422e80b903ee)) (q (w 0x16c2f8862f04fa 0x112438d83288113 0x2e606587e90a6e 0x2e413ec3890df1) (w 0x1a04228845d0006 0x145c39940b98bee 0x199c1378317064e 0x1b3451988210c5e)))) (q (q (q (w 0xfdc05084130be2 0x219400180c50a6e 0x1f4431687b908a2 0x16c04480b98172) (w 0x6041800103c2 0x5340a880d70565 0x10dc0fb827d0cbe 0x11742e189528113)) (q (w 0x404180fd08a2 0x602d80830172 0x1f4c3e589e70f8d 0x140427f89448107) (w 0x49c37840b9884a 0x35e000878c818b 0x5ac1328a2d1545 0x202403184b103ca))) (q (q (w 0x79c0fa85510de2 0xb642f888af0cda 0x16c3eb883905a6 0x18e06b81af0002) (w 0xb64191826f11e5 0x1fdc2f8862f07be 0x18c321805b0fae 0x8bc51740638002)) (q (w 0x1dd431083f10842 0x3a454883170646 0x17c431782df0152 0x287a0a6c6cd0cce) (w 0x1af44ef82e1090e 0x49449641e18be2 0x1efc413814d0e72 0x184c3b587f5106e))))) (q (q (q (q (w 0x1f5c03180d700e6 0x158a039c05b0002 0x20241f584b10172 0x22bc16e82db00e6) (w 0x1f5c41b87f50ed6 0x17c434c866d00b6 0x209c03187bf1086 0x7d406240738002)) (q (w 0x209c0a6873900e6 0x1f5c41b87f50ed6 0x403187bf00b6 0x2e62a880d680e7) (w 0x1444dd86130005 0x146240847b0722 0x12c2117c9c70645 0x1cc05c880900a2))) (q (q (w 0x17c4366866d0cae 0x4031884300b6 0x18e037861280a3 0x10fa039c0c711a5) (w 0x113423188bb0036 0xd7c25b89bb0962 0x2e440483eb089e 0x20441b876b104e)) (q (w 0x19b440c80510c86 0x1b3432e86570be2 0x10a200dc0011086 0xfac25b892d00be) (w 0x195c00d80b91012 0x190c42188190d9a 0x183a00dc00100a2 0x195c039880907d6)))) (q (q (q (w 0x190c00d80cb0d9a 0x6e00080d700a2 0x3b439c40518202 0x1fd43b58827029a) (w 0x14408187bf106e 0x402d87d70036 0x14407e864280a3 0x1ce2039c01b0002)) (q (w 0x1fd43b5814d01d6 0x1f5c41387bf106e 0x6c028864300b6 0x190c07f800100e6) (w 0x600d800100a2 0x6e07e81010c85 0x14620f834d13a1 0x1ce09f81410ae5))) (q (q (w 0x1f4a040c3ff0b0d 0x2e63e887d510ea 0x1112065c1250e25 0x494388405180a2) (w 0x3ae092871681af 0xf7a06bc0d70e69 0x1cfc3e340ed87b6 0x1f6424a8722827f)) (q (w 0xe26081856c84fb 0xe22044c0891121 0x12fc4f84389886e 0x100c1fd43db8f8e) (w 0xfee068844487bf 0xaca11dc59b0475 0xea423b44038f12 0x404027441392da)))))) (q (q (q (q (q (w 0xd92027c9690446 0x126c16b43658a66 0x118e06480648843 0xdb2280c2f3127d) (w 0x15f21b6c85303ee 0x145e2dc81970d8a 0x5740ab82ab11e1 0x2054280881a8a6f)) (q (w 0x5430c45018e56 0x8f219fc33f067a 0x2b2053c0a7040e 0xa043c940ad812a) (w 0x8f649f8822840f 0x9e01580270891 0x344309844906ee 0x15b603884ba8057))) (q (q (w 0x19cc2c3c0710d99 0x170e09484a68b37 0x147c25a82b9127d 0x17c434786670d7a) (w 0x1c429986c70d9a 0x1f2c170823c8573 0x1c43a688b4847b 0x128a2f2c0e90a3f)) (q (w 0x1c12308c34b069a 0x494253462187ee 0x1a5e09287008d1b 0x117430780bf0e01) (w 0xb844e946b580e2 0xe6415c46b78f8e 0x1cd235fc7d30573 0x262c11e42b98572)))) (q (q (q (w 0x18c60388630847b 0x1d8c42484590641 0x173429985cd09a2 0x1adc33b86bf05c2) (w 0x17644c38637116e 0x120411e848100e2 0xbac2f2423d80e2 0x8f62e1823c85d7)) (q (w 0xfac54a85ab1229 0x116415d432180e2 0x16aa2f2c75f0b57 0xccc2f284fd10c2) (w 0x1c44cc83f708ce 0x1f1c1f586b48b57 0x172c07185ab131e 0x176431b851f0b9a))) (q (q (w 0x195c4c388b70cc6 0x1c42fb86810d9a 0x26842e289ea8a3f 0xfac22c898308aa) (w 0x1f1c3e187d109fa 0x147c17082e50e92 0x1c42f886990d66 0x1f5c03881e085cb)) (q (w 0x1204308854705ca 0x105411441e1847a 0x129c09481e08453 0x172c11a85b083c3) (w 0x139c0c082bb1342 0x11543aa85ff0986 0xfac4c184590ac6 0x1a64359868113de))))) (q (q (q (q (w 0x261c2f885f7116e 0x1f8c28a85650902 0x13f43fe8757103a 0x209c11e85471042) (w 0x18c20f0c07103c2 0x22dc35b82b9024e 0x1c4240898705d6 0x1c44c0423d8a8e)) (q (w 0xb8425887c68573 0x10b425183510572 0x1b3433984811332 0x1c40f0823d0c22) (w 0x14cc2e384b483c3 0xae64bd874a847b 0x15ea0f0c5c303c1 0x8a215dc5b509de))) (q (q (w 0x16e42bd857d053e 0x1c436542299386 0x110a175c3eb05cb 0x1c446042bb8576) (w 0x78417587fc8987 0xade03882b683c3 0x7860f082eb1015 0x25d2273c3eb0ff9)) (q (w 0x34430c451f8732 0x21ea2d5c463088a 0x22943c945c386de 0x11222e2c071040e) (w 0xac068810b137e 0x1c142f088488057 0x534394410b8fd6 0x1f6c3a787fd0f8e)))) (q (q (q (w 0x21b22e3c0710ffe 0x27f42e345cb80e2 0xc5c39445c780e2 0x12042e345d98ffa) (w 0x1c40928aa88b8f 0x1c424086cd0ce6 0x2642c045c78b8e 0xe822f0c4450c32)) (q (w 0x13c4224434b8696 0x91c31143a181a2 0x8ec27784a50892 0x179c1d0888b11aa) (w 0x118c2cb81970b6a 0xac445857c8477 0x165c231823b0cd6 0x7842e3834b0bce))) (q (q (w 0x1054360402b856a 0x4dc33589590afa 0xad401589e90a12 0x165c2da897b0bce) (w 0x922015c1e10b8e 0x34428782ab0a46 0x165c1a582b88477 0x27fc11d42498a8e)) (q (w 0x9244f48387026e 0x65c4bd85e70056 0x7842e385970b6a 0x110c27a85aa8057) (w 0x926094802a8477 0x176211dc23b1331 0x42a1c3c0710802 0x8ec1fb8387025a))))))) (q (q (q (q (q (q (w 0xd2c01582b50902 0x42e03881350492 0x13bc1aa842d0885 0x228433583cb0a12) (w 0xa7c26a8a8f061e 0x25ec2da81970452 0xac08585970bce 0xc9a015c1e1056a)) (q (w 0x239419f410b8222 0xae21b82b50056 0x202a0f0c071115d 0x160c262422985ee) (w 0x261c54a87050d16 0x254a11dc0710732 0x13e21b80d1009e 0x92610f81a70dad))) (q (q (w 0xb4200cc0f70031 0x1022124c2d30492 0x34c47f42f788aa 0x514167438782ee) (w 0x3dc00c888101e6 0x3ce2a785f88033 0x88c51c817104cd 0x199447a891a81ef)) (q (w 0x1ee41cc84fd08ce 0x1ebc3dd87c10f7e 0xe120b8c0710902 0x3bc42c438581de) (w 0xe8408c80188743 0x26741fb81710803 0x19ac3b4802b094e 0x5c6079855301e6)))) (q (q (q (w 0x129c0b881250fd5 0x1eec240823a82e3 0x51211dc7c10f5e 0x100411d4409835e) (w 0x3cc2a984a70056 0x22dc27f86b08477 0x20743f18987122a 0xedc03883eb0a66)) (q (w 0x1da42b284810946 0x208c41487fd0b52 0x19ac0b8823b1042 0x1a34526417181e6) (w 0x266211dc02b0f7e 0x14ac2d343b7885a 0xc0616882d70602 0x264c013c0270709))) (q (q (w 0x266418085790a5e 0x128c1e583c301de 0x184411d84a7076e 0x12c211dc1710a8e) (w 0x19b43d783018902 0xe16038802b0be2 0x14bc0d980270289 0x266415c84150aea)) (q (w 0xf0c1e5823b094e 0x151c1db84a3070a 0x28f2013c1710c22 0x10b42188939032e) (w 0x12ec1f282f682e3 0x199c22c84b50116 0x1c142f886cd0cda 0x1ed424084370f7e))))) (q (q (q (q (w 0x22e03887af0f76 0x1eec33586210af5 0x1204045859701e6 0x1ebc3d980270aca) (w 0x1c409a408b8056 0x17da045c08b0477 0x1c44b542f780e2 0x2a5c19b88c0870b)) (q (w 0x1c44fe43cb80e2 0x120417583ca8803 0x1e1407a899a85d7 0x1c44b340f585fe) (w 0xa2e14581228797 0x1292231c1930bcd 0x22c0b885970422 0x12920b8c02705d6))) (q (q (w 0x19ac1db88d51502 0x9c17585970116 0x135455842118696 0x10b4252830708cf) (w 0x65c15082110576 0x22c0b8897b0bce 0x5c601382eb0b2e 0xc0c183819709a9)) (q (w 0x151c1a583b7094a 0x165c0b8850f0116 0xaea0b8c2eb004e 0xd2c25282b9085a) (w 0x165c045817105fe 0x4da0b8c02705d6 0x179c335851701ba 0x8462cb85b50a12)))) (q (q (q (w 0x135410f811505a9 0x84428785410a4e 0x22fc4f485970a1a 0x295c55942118612) (w 0x179c2868211053e 0xc2430b88bf13d2 0x165c0b884a1093e 0x5c6013808b05d6)) (q (w 0x120425882b70cd9 0x1eec3d987af0732 0x14c349402b8056 0xe1c02740538d22) (w 0x222027c1710056 0x25f443586a100a6 0x10dc027866b0aa6 0x1fa40b8802b0446))) (q (q (w 0xae038813502e2 0x16a021c3070085 0x5c4015804f80e2 0xc1c07b84d48057) (w 0xe1c0a480530606 0x165c52d84150a16 0x10c51c85e680a7 0x10e28580530cd6)) (q (w 0x22a029c54b0cd5 0x9c0b8802b0086 0xedc488402783ee 0x11aa015c0271332) (w 0x1c4234404380e2 0x226038843e80b7 0xf52045c07108d9 0x1c41eb40f780e2)))))) (q (q (q (q (q (w 0x5c603888a4826b 0x1b1a108c071130d 0x1c44f1421f80e2 0xaee0388a0a856f) (w 0x18216ac0711329 0x1c4504406180e2 0xede038860e870f 0x193a1d3c071074d)) (q (w 0x1c431243d580e2 0x10fe038891487af 0x2882234c07110e9 0x1c4491446b80e2) (w 0x127e038898c88db 0x29ca250c0710c4d 0x1c43b044a380e2 0x12ee0388a90894f))) (q (q (w 0x2622262c0710ee9 0x1c455444ef80e2 0x2a603880a889e3 0x2a5227fc0711509) (w 0x1c4487450980e2 0x603880008a17 0x20a05cc0710171 0x1c40a6408380e2)) (q (w 0x536333858680e3 0xca286c2690f49 0xd7c0444033807e 0xe642598814807f) (w 0xbfc14f8a168967 0x22fc09945179206 0xbfc4858517053e 0x116c32241339206)))) (q (q (q (w 0x49c377451788ae 0x253c2dc452383ea 0x12142b6452b8522 0x4dc28843e587ca) (w 0xa8c49d822e826f 0x6240d1422f94d2 0x2ec05b863e8313 0x15061f588068a5f)) (q (w 0x24ea2bac1c10545 0x15e619383230302 0x41c2d3c09b0769 0x14b40a9817c820f) (w 0xffc1e5417d8636 0xc4fd86148637 0xece1e183b28a5b 0xa8615482a10625))) (q (q (w 0x81a1e1c765142d 0xc244fb41118222 0x4400a8016840f 0x9960808264802f) (w 0x2222d5c3ff00b5 0x1a9417b45c787fe 0x23d410f45d98ade 0x22b447a887c8bcb)) (q (w 0x135c2de45f1843e 0x22632e808889af 0x84207bc4b301ed 0x224c10f41a5834a) (w 0xeae1d5847e8967 0x6fa2fbc7ad043d 0x81c39541bf848e 0x120424384891036))))) (q (q (q (q (w 0x17fe347821e840f 0x160c307c53314ed 0x185e2a7877e8c23 0xfcc2b6848914e1) (w 0x166e4068a650b36 0x12c21d6c3ad0ad9 0x2841154619890e 0x188e1f9856c8c43)) (q (w 0x96c1188085042d 0x18dc30f832304ae 0x22b454381f103d6 0x1d4c407826f042f) (w 0x1343e482b50f32 0x1d4c407821684b7 0x13ec48d4217856a 0x1a642f385bd1036))) (q (q (w 0x152c3fd881514ba 0x96c10b88b30aa2 0x1343bf8799102e 0xe0452f42178f92) (w 0xbc42b0855f0296 0x160c28485c9063e 0x17cc40a85330b72 0x9bc3ef8753101e)) (q (w 0x1e6413882771166 0x297435e86990f92 0x15443fd425b9036 0xc7e2a8877e85e3) (w 0x14b4234835b1025 0x175c34a830710aa 0x158c29881c50992 0xdf41c1837b1306)))) (q (q (q (w 0x124c18f87fb07d6 0x203c0268481091e 0x9c413d87df0ea6 0x297412d85c10d32) (w 0x1e6413c8709042e 0xbc20e2c8b30f92 0x19b43bf81c50962 0x2a320e2c72b14ba)) (q (w 0x7d41928167038e 0x71408681310dca 0x18bc34c825b0b82 0x9dc138870914ba) (w 0x1e643a9880f04f2 0x7163e4804d056a 0x59c17b82310bd1 0xc8c19381c103e2))) (q (q (w 0x203c0868a5d0c5e 0x59e2e082b50ea6 0x16c1f883fd0c79 0x198c24484c50ada) (w 0x38c082880d0422 0x225412b820505a2 0xbb40f8814b05ee 0xc8c19382d90382)) (q (w 0x1d4c407862f0cda 0x7140b3872b0fbe 0x1343cc87c9042e 0x241c395405b94ba) (w 0x18bc456896f03ea 0x71402d881b14ba 0xbfc4b9405b8f92 0x1254244881b101a)))))))) (q (q (q (q (q (q (q (w 0x59c3118a6482cf 0x95c10281290e56 0x225402d8799009a 0x59e2c3867305ee) (w 0x16841f9887d1031 0x7f410086150dca 0xbfc481878503ce 0x25220e2c26f008e)) (q (w 0xcbc0f382010896 0x20540e2881b14de 0x23d435e816704de 0x1343bf821f14ba) (w 0x81c261405b80b6 0x18a41248105101a 0x29ba0b3c92f1022 0x71617f881b14ea))) (q (q (w 0x16e3bf854b00b5 0x71e02681050b35 0x59e02681670efd 0x4cc31485a10c75) (w 0x29f440d892d0f0a 0x69c2f9881102ce 0x4a4395812d05a6 0x71c09786e507e6)) (q (w 0xc4a0b3c77f009a 0x1e14122817f0c52 0x7140b3417f834e 0x59e2f98815009a) (w 0x1cac40d84950a01 0x204c25f80e6838b 0x18542f3835b102e 0x7142e083070606)))) (q (q (q (w 0x1c2437286af0262 0x9c412981f50992 0x9bc459827904f6 0x13416c8323064a) (w 0x16c3cc8753101e 0x1af431785150f92 0x71e0b382f70d4a 0x1e1440985830931)) (q (w 0x80628a815306b6 0x15b2103c635102d 0x94c24088ad0ab2 0x185429882010bae) (w 0x285c0ce81a70a3a 0x1f2402d877f0f32 0xbdc352821f0d1e 0x80640b8167009a))) (q (q (w 0x80210bc1590549 0x145410b877f040e 0x106c23882488403 0x15ec2cf82a90ee6) (w 0x179c4fb85970cd6 0x1dfc40882010c2e 0x130a026c04d0a2a 0xa8c31e867107de)) (q (w 0x115422c82ed0296 0xe1419181f103d6 0x1d4c40788191166 0x59c3e487990fbe) (w 0xeb422d86708403 0x7c40f582ed0546 0x1c2413c846d0646 0x1d4c4078201009a))))) (q (q (q (q (w 0x59c3e487990fbe 0xb040e3866d0c5e 0xfcc4988622809b 0x1f2402686e503ea) (w 0x71c34c866d02ce 0x71e0fa838a809b 0x7ac1d6845b045d 0x9e4236857903e2)) (q (w 0x71c37281310e12 0x13440d81c50a66 0x1e643ef8753101e 0x14540b387c900b6) (w 0x1af434c866d0c5e 0x17cc40a404d94ba 0x4b4158404d809a 0x4c61cc85f680b7))) (q (q (w 0x10b4238809f0835 0x716471808282cf 0x1912100ca750b99 0x1ae2103c44d089e) (w 0xf9c322422f8966 0x1254261424987d2 0xa960fa81e084b7 0x127a100c2e10401)) (q (w 0x153c00042a98b0a 0xbb62ff85208583 0x1642178c20f05a9 0xb8410085c90856) (w 0xb4a181ca5d0d7a 0x158a18fc30901de 0x6cc34e435b8a0e 0x11ec482847e8367)))) (q (q (q (w 0x14441a685a48717 0x12fc2ec43ad8b7a 0xfa61f584a687cf 0x6460c88453095d) (w 0x201440180810ff5 0x171a1f7c7fd100e 0x17942b143fd86be 0x11fe24c88228897)) (q (w 0xda437d448f904a 0xda62a880bd01a2 0x25344ad891b154d 0x9942de84fb0bca) (w 0x2f406885531456 0xda6130819106d2 0x3b40e78a3f0dad 0xda40d7806f03ca))) (q (q (w 0x1413182610432 0x23c40c881010022 0xffc247436984c2 0x8ec1b4448f8ae2) (w 0x1266217841e86d3 0x153c0f281950759 0x98c13085bd00de 0x156a0c8c191035e)) (q (w 0x1b5c14c826b146a 0x98e1b482190446 0x258a1d6c3eb1299 0xc4a24fc18b08c6) (w 0x244a257c18d11f2 0x183c40244ab8956 0xb642a585511016 0x2abc0fc895f065e)))))) (q (q (q (q (q (w 0x16e40b58583048a 0xa5c2d4826b04d2 0x18442dc4245809e 0x202c16c854b100a) (w 0xa5c0fc895f065e 0x7744da44c5809e 0x5ac2dc8a470496 0x1406262804f052e)) (q (w 0xa5c478852b0d09 0x13c52a80990fba 0x2ab42f383188a23 0x1404288832f00fa) (w 0x9140278297098a 0x2a4a03ec5f90aa2 0xa5c4af8a470b42 0x28342a38292848b))) (q (q (w 0x8664d88219051a 0x154402786290489 0x17e403e82ff0a96 0x5cc0eb8a14848b) (w 0x11c131826702d6 0x13c14b88f10bf2 0x9aa03ec07d048a 0xa5c52a81d786d2)) (q (w 0x12bc26a8602848b 0x634111891f0396 0xcf44b2418d848e 0x1a42131c1450292) (w 0x88c134826d031a 0x9b633c85f8831b 0x1f243ea80810f95 0x1f52146c7d30fa2)))) (q (q (q (w 0xa4e3e987d107ce 0x1dea18cc1050841 0x75c13343e782b2 0x1d4066812283af) (w 0x75a257c1050843 0x13aa0b7c16f0532 0x7dc1b544c58202 0x104e46d841286d7)) (q (w 0x2662083c00d020d 0x7dc4ac44d583ee 0x29e17180a689d7 0xaa171c13d0be9) (w 0xcd41ef402b83ee 0x5fe0d8817e866b 0x29a1efc5a90001 0x2ec42b40a784e6))) (q (q (w 0x1d40b681e48a03 0x148609586dc8a23 0xb4449e81670afd 0xba4328452d85fe) (w 0x22c2b589f08ab7 0x20d401385d08ad7 0x203226cc4db09b2 0x3de07b81351576)) (q (w 0x15c617f88bf14c5 0x5540278297093d 0x2abc0af8266893f 0x13c14b85a90c36) (w 0x57c2f383d082bf 0x99e027829712be 0x57a1e8ca9b009d 0x13c48e821305f2))))) (q (q (q (q (w 0x13ce27985bc8af3 0x26c448182670bf1 0x57a133c04f052e 0x13c14b895f07a2) (w 0xf462fc8267093e 0x62c2d4861b04c9 0x13c133829703ae 0x2740bb88eb07a2)) (q (w 0x186c0ee82190c76 0xa5c0eb818b0b52 0xf4417f8267009e 0x6cc23983b282ef) (w 0x26e40bb8553098e 0x57c1e0869303a2 0x62c0ee82190c76 0x99c1e881d705fe))) (q (q (w 0x16a430d807d079e 0x27d20bbc04f052e 0x153c0bb82970a56 0x62e02782450bf2) (w 0x19840d9c6890425 0x16a430d80290476 0x62c2cc8245052e 0x6ca014c04f0bf2)) (q (w 0x22c20d9c04f048a 0x4840d941dd83f2 0xa42a5865f03ba 0x9ac04c818b0b32) (w 0x17e4027829714aa 0x13c14b89248053 0xfac29983a68243 0x191c3a386410317)))) (q (q (q (w 0x9040238121113a 0xa5c03e859902be 0x5cc0b58177009e 0x17e42a7866b0052) (w 0x16e41258956808f 0x17e42a7804710ee 0x13c14b81770052 0x16e2014c5f90a96)) (q (w 0x34413484451266 0x2ae2023c04f052e 0x4b4090caa704b6 0x1f41e781770bd6) (w 0x2792023c129008e 0xcac2bc415f8966 0x6bc0c8816b059a 0xa5c0eb8177119e))) (q (q (w 0x6460148101009e 0xd8c43b89850aa5 0x75c2dc81010322 0xa5c03e83cf008e) (w 0x4bc0148177009e 0x123c46e402981e6 0x1c2a023c1a50d46 0x15b42298aa7090e)) (q (w 0xc2400c404f886e 0x105411385808033 0x5de49b882880fb 0x1b5a0c8c3ed0985) (w 0x23544fb89ad03a6 0x7760fa85f08367 0x26b2109c3a30fad 0x25da10cc9f703a6))))))) (q (q (q (q (q (q (w 0x121c405424184f6 0x1c8417987c0848b 0x9143fe424b91be 0x40c07f889e848b) (w 0xc014804c84cf 0xa5e1f587c68007 0x182c04b81490b01 0xbc1d7844508f2)) (q (w 0x382166c8790822 0xccc1ea42f3871a 0xb8a184c85b0776 0xafc15e8049037a) (w 0x65e2cb8196837b 0x6920e2c14d0389 0xcae1ff831b11ae 0x9a011c02309c9))) (q (q (w 0x31439c4363928e 0xee41df851a818b 0x25ec1238466871b 0x65e4fb85e7032e) (w 0x91e3eb82810645 0xa063dd84bf0f71 0x1121d1c8a90f45 0xa8c24080a70b06)) (q (w 0x7cc09487370ce2 0x1bbc1f986230ac2 0x1a64108897f025e 0x21043de8a5d0cda) (w 0x1d9c3f887a50e26 0x1160dd83e71066 0xb4c23881150949 0x235421680a11116)))) (q (q (q (w 0x11410c859701b6 0x29b429882ab0562 0x74c0e6815302b2 0x29e4e782d6808b) (w 0x17e20ddc1e30bf1 0x8640cb41d38e3a 0x7ce17c8464832f 0x7cc36b84631215)) (q (w 0xf210cc5970a5a 0x15442fc403d8332 0x11e02382108333 0x632155c0071345) (w 0x25943b6809f0136 0x25c1d5418d8446 0x156410042238136 0xc32158c3970986))) (q (q (w 0xa1614282890b5e 0x17242b082350ae9 0xa40b4871e8513 0xa24391853d02d3) (w 0x12e4534828513d6 0x1a6435986bd08b2 0x1c9438c872f14ba 0x1c8a144c48d0b0a)) (q (w 0x1c8412582e902d2 0x5a62e087190e5e 0x177412c8087080d 0xa8c01482310e3e) (w 0x129c49d81c10e46 0x1a9433484c10c1e 0x141454382f70c3e 0x297435985b11436))))) (q (q (q (q (w 0x297c3aa867b0cb2 0x114422c84b914d2 0x1e3c24684910512 0x170439287190e5e) (w 0x43a0e0c7390b0a 0x286c28281c30462 0x43e29e85850b62 0x8d40b482b505e9)) (q (w 0x18f4315810f050a 0x1a9429e853b0c8a 0x128415486990d7a 0x1c643978a5d05ee) (w 0x1acc2c285090e4a 0x1ce422a845914ba 0x7d43e9410f8382 0x103426a41698dda))) (q (q (w 0x194c42d41c1869a 0x40c0a441c38cda 0x12a446380cf0192 0x7d437942858822) (w 0xf601e85be8513 0x159c154c6af0605 0x101428e83d70992 0x17bc10f868f0a66)) (q (w 0xba6170860f150e 0x25da154c4c90551 0x16ec2af42f584e2 0x14741eb82e90ace) (w 0x87c34788f5080a 0x183c2158a870bde 0x14cc10083bd05c2 0xba41c089b285d3)))) (q (q (q (w 0x129c2af8277077a 0x18dc10f88f51106 0xb84307842b150e 0x1912174c5330402) (w 0x10ac41b87f50706 0x14cc10082e10c1e 0x12fc0d142f98f7e 0x1a3c17c834106ce)) (q (w 0xaa42648201043e 0x1dac0f587bf0a66 0x11020d1c83703e2 0x17e40d1843f0492) (w 0x1fd43b582e90992 0xb84307842b106e 0x1efc42485330402 0x1efc543863705ea))) (q (q (w 0x19cc1f285168347 0x152c3c542018b0e 0x120402285d68493 0x4bc37783f30986) (w 0x85c2fd895f054e 0x1e2c16c86290052 0x22b2022c24909ba 0x257440b42e98a46)) (q (w 0xbe629780cf05eb 0xbd2181c5510f15 0x14bc17c863f0192 0xb5c1b4800085eb) (w 0x34002854f0c1a 0x1e2c17a81af0202 0x18fc04b85a685eb 0xc361f5825a85f3)))))) (q (q (q (q (q (w 0x213c18188070e6e 0xe0617084ee8683 0xd062e081290681 0xd061a083810fa9) (w 0x81405882550a19 0x114427425584de 0xba2022c8410682 0x32c15a88e104f2)) (q (w 0xad402287d511c2 0x8540f888ac808b 0x1f54419808504aa 0x1f52042c7a50052) (w 0x9563d280290a46 0x344046803f102d 0x9bc1438269042a 0x1c4c0428255115a))) (q (q (w 0xb74470865b024a 0x1e9401487d505ee 0x201c4198231008a 0x21041818205056a) (w 0x201a01fc2d509de 0x167c4fc40458aa2 0xf4c15b835709ba 0x201a042c4610732)) (q (w 0x1d5430080850606 0x117422d8817109a 0x211c092871312ba 0x122442787370492) (w 0x20cc3f88487090a 0x130c212821f1126 0xc40ce81e4810b 0x40c3de863f007e)))) (q (q (q (w 0x11ec071878b139a 0x4d41c8805f0872 0x87c449835710ba 0x21441284c30902) (w 0xd9c26f8982807f 0x23a046c535070e 0x176c07280a5041a 0x33c3d282f90082)) (q (w 0xdf43aa849701a2 0x1fc43b3837b06c2 0x20942e084251066 0x1ef40588817100e) (w 0x40c17c404185ea 0x21741c8847b019e 0x112422183f70082 0x12045438817007e))) (q (q (w 0x1544403808d0b52 0x214412854f1082 0x1a3c26188470f16 0x297434c821f1126) (w 0x10dc50e89ba807f 0x21042cf8807007e 0x224c3c5854f0aa2 0x20942618481043e)) (q (w 0x102c494403f810a 0x14c441a839108ee 0x1041cf885c8083 0x297434c85071306) (w 0x130c240821f1126 0x114440b8085104a 0x153c426845d0e26 0x1e2c022803f0f16))))) (q (q (q (q (w 0x183c11c8a60807f 0x1a6a020c4c91276 0x16d447e834f085e 0x2094240878b0fe6) (w 0x10fc26184fb010a 0x116423803f109e 0x114426845d0195 0xfc427825b0e6e)) (q (w 0x153c1ad403f8492 0x79c52e86990f16 0x25244234045807e 0x14c4486884f0492) (w 0x7e40fe85fb0ac2 0x120452e86990f16 0x11401f81e70986 0x16f427d8562810b))) (q (q (w 0x1f54456826f03ce 0xfc0f38045010a 0x150201fca5d0d32 0xfe01f878b0aa2) (w 0x1160b9817507bd 0x216014854f0eed 0x147a046c4b307a5 0x288c013408f897e)) (q (w 0xfa052c5510cf2 0x19fc01f40cb8a1e 0x4d6518878481cb 0xa743c285971259) (w 0xbfc2a5832f0b82 0x27dc0b380da841b 0x59c2bb893c842b 0x250410a805a82cf)))) (q (q (q (w 0xa433c820d034e 0xfe202dc2ff065e 0x7e42b881f30b3a 0x16e17f805b03fa) (w 0x7ce17f854b0f09 0x15c40f981db0bd9 0x6c409a41f383fa 0x7cc19781330786)) (q (w 0x4ce02d82ff0052 0x16c09981a707cd 0xe3c023405b8052 0x1ec01f81230a9a) (w 0x542f1812f0076 0x22f44428205000e 0x160c0d5804d02a6 0x1a9c15385b3117e))) (q (q (w 0xbfc0e4832f02b2 0x7344dc84310eba 0xa41f381ad111a 0x114c385403b80b6) (w 0xfc01d81050656 0x26e42408583009a 0x73435382a7111a 0xf9c0e4832f02b2)) (q (w 0x26ba01dc2ff0052 0xa444681c90b2e 0x2284496404785fe 0xec096890303a2) (w 0x13dc019407b85fe 0x4741a5814909ea 0x4bc4b88101023e 0x250408a809d02a6))))))))) (q (q (q (q (q (q (q (q (w 0x165c06d830f0cd6 0x59c03d82af13ee 0x4b40238941059e 0xa40ac81530076) (w 0x149c10c403385fe 0x165c45087850a1e 0xcc17f88bf0052 0x10cc04880aa8077)) (q (w 0x1ee14f824e808f 0x242c0c981950b7d 0x11c03d80918ae2 0x11e17f812905a2) (w 0x8fc481812f0405 0x292c023809102aa 0x242c0c98a3e808f 0x16c02385a10ae2))) (q (q (w 0x149422f40478066 0x285c4dc805b0066 0xec014804713f6 0x14940da407b85fe) (w 0x285c03d83dd001a 0x11c49e89b913f6 0x16c17f80290076 0x36096892d0066)) (q (w 0xfa019c4db1255 0x21a415e403b8b02 0x16e2ce8a92808f 0x209a03dc57d007d) (w 0x1f5a048c8490caa 0x4ac09686f1054a 0x7f453d409d8412 0x187c088825d05f6)))) (q (q (q (w 0x27405f8a8702e2 0xb5c102891f0f4e 0x2c403782d305b2 0x19c431409d919e) (w 0xbea033c1e703ca 0x2ae41c86610a22 0x1f5c0b6806703c1 0x73c4a181e480cf)) (q (w 0x19c4ee411580ea 0x27444080ab022a 0xb5c20782d305b2 0x108429f40678fee) (w 0x276169800700ce 0x182c04084451031 0x27432180a10fee 0x1a94033803f1086))) (q (q (w 0x209a040c20505ee 0x2844248081076a 0x152c2a8809d0c86 0x27416082c28103) (w 0x19e16b80670102 0x187200dc0750035 0x242040c3b50142 0x17c0f1808107da)) (q (w 0x152c03c88090036 0x1bc403780750c86 0x19401f401b80d6 0x83c13881bc80cb) (w 0xa7c0254079830a 0x246208803e8097 0xfa04ec5650459 0x167401f40ab843a))))) (q (q (q (q (w 0x47e2bd803e822b 0xfa099c5650b45 0x159411541359102 0x59e2b2841e82ab) (w 0x10620b6c597007d 0x105c01f41858aca 0x6ae113803e8327 0xfa0d8c225007d)) (q (w 0x159447e41bd928e 0x7364b0803e8393 0xfa0e7c9ad007d 0x15944fc41d191fe) (w 0x7e63b4803e83e7 0x1a1a0fec853007d 0xe401f42038aca 0x836341803e8073))) (q (q (w 0xe9210ac5650cdd 0x159416142198aca 0x8962b2869e843b 0xfa113c475007d) (w 0xa3c01f422b91aa 0x53e0a7803e845b 0x20f2118ca25007d 0x12a401f42498aca)) (q (w 0x95631c803e849f 0xfa134c5e7007d 0x9fc01f42878eda 0xa3e2b28a1684ff) (w 0x1fa0bdc56502f5 0x159405c407f8aca 0xa762b283288173 0xfa028c56500a1)))) (q (q (q (w 0x178401f4027804e 0xa9e43c803e853f 0xfa157c36d007d 0x159420e42b5867e) (w 0x36e06d803e8587 0x5fa168c8d9007d 0x1594146417f8aca 0xb562b283ee851b)) (q (w 0xfa149c5650525 0x1594306426384c6 0xbd6364803e85d3 0x71217cc5650931) (w 0x6401f41c58aca 0xb36166803e8033 0xfa17dc363007d 0x1f401f41b38366))) (q (q (w 0xaae2b282aa80fb 0x18820cbc197007d 0x70401f43038aca 0xa16142803e8383) (w 0xfa0c6c18d007d 0x16c01f40a5814a 0x97c0ba84d6807f 0x5ec12f84f280b7)) (q (w 0x24c070818f00b6 0x97c10d81b10132 0x24c179405b8442 0x2a6c2de809d00b6) (w 0xc41b5405b8536 0x7d43734031800a 0x239c114809387a6 0x199c04188ad14c2)))))) (q (q (q (q (q (w 0x130a04ec5870cae 0x4141d081759112 0x5ee2a885eb10b2 0x19842b881a703c9) (w 0xbfc02588bf0c52 0x167c47b82b88097 0x1c02581390b86 0x1d442c81050742)) (q (w 0xbc0bd80310a9e 0x2a2c1e987ea8097 0x1984481826f152e 0x22ac2c182f9022a) (w 0x1acc32b888901ea 0xac52e85870986 0x1124222835706de 0xe840038029025a))) (q (q (w 0x4142a5854f019e 0x12c2a885eb10b2 0x2a2c04988ac8057 0x112401280e104de) (w 0x1acc2f58583015e 0x962c3865714ba 0xb1c1a781670459 0x24e2a585d513b2)) (q (w 0x200c5228a1b1011 0x160c2248357004a 0x1c1fb80830126 0x1acc2a880e30016) (w 0x153c2c3866714ba 0xbc44484810a96 0x962a885eb0986 0x112404983570139)))) (q (q (q (w 0x9bc11282f907ee 0x9413581d10c9a 0x17ac025802b0272 0x38c1d0800b000e) (w 0x4142a58551019e 0x100a012c03110b2 0x9ac435823f0596 0x12e54481e48057)) (q (w 0x24222816704a9 0x24e00388bf0f0e 0x24e04988890b95 0xb2404980350335) (w 0x84c02581db034e 0xdcc01582ad0222 0x15442a786790742 0xc442c81050a96))) (q (q (w 0x33c012812f0256 0xbe4017402b80ea 0xbe00387850456 0x139c22283f70795) (w 0xbc2a888890986 0x19e407181a70592 0x6fc004402f8a96 0xb3c0ff81fb026e)) (q (w 0x4141d0802f03ca 0x14dc018854f10b2 0x4ac0158075025e 0x16da017c0cf004a) (w 0x4dc01980090736 0xb2c0f281ff03f6 0x153c42c8537005e 0x94097812b0062))))) (q (q (q (q (w 0xbe0158075019e 0x79c0fd88ad0d51 0x9bc14882cb03ca 0xbc135886b02de) (w 0xc4012812f0056 0x9603a80cf10b2 0xae3e883db0f95 0x1292017c3990ad5)) (q (w 0x7dc09a40318266 0x22fc45e81af02fe 0xce01283c105fe 0xd6113840905a5) (w 0x126c10c821d0101 0x4a40ba854b0052 0x12e019812f0bd6 0x2440a383a90955))) (q (q (w 0x9418c8935037a 0x704335807d02ea 0x17ac025854f0252 0x1544019854b025e) (w 0x12e24582428067 0xc4c1a486290061 0xa414781a7028a 0x2342018c2ff0c96)) (q (w 0xc40a8807d823a 0x1314071804b113a 0x191c08280ef1196 0x4042a887510a96) (w 0xc601980fd004a 0x8f2025c07d0065 0x1ec44e85830916 0x12c20481470aaa)))) (q (q (q (w 0x191c2a887510062 0x40426288cb0292 0x152c01980e301fa 0x5340454031804a) (w 0xe64071803b07ee 0x152c32388cb0ea2 0x940a381490aa2 0x11ba019c0fd0202)) (q (w 0x144068824d1506 0xcc08285510e7a 0x3f4080803105b2 0x51c167854f004a) (w 0x40401280fd0812 0x1114541824c8067 0xcf439e82cf05b2 0x4043c0846f0066))) (q (q (w 0x12e018802501fa 0x2c4126827902e1 0x12c102844500fb 0x1e04019833d08de) (w 0x9407e80310e7a 0x1a3c017404b8202 0x161c10f81710cce 0xec058824d04f2)) (q (w 0x12c0ce82cb11a2 0x232c3a8873d01c6 0x5242a8854b0c8e 0x1e042378033067a) (w 0xc401280fd0202 0x12fc2a7862c805f 0xe64174819d05da 0x15443a88251005e))))))) (q (q (q (q (q (q (w 0x126c1744033804a 0xbc01280330eb2 0x1f4468403384a2 0x512025c205028e) (w 0x12c16b803b067a 0xc444f802f0066 0x191a019c0250292 0xce01280330a96)) (q (w 0x202c0bb850b0de5 0x48c0f180a68097 0xbc019807d8192 0x1f6017807c8067) (w 0xcc03e87810e85 0x173c0524033804a 0x244489811902fa 0x8740378031004a))) (q (q (w 0x6bc16982d700c6 0x171203ec02f0066 0x79c0ca85bd03c2 0x1e4c15286da8103) (w 0x58417b889504ba 0x3c3c4808103ca 0x1642a883b106a2 0x5f40938117060a)) (q (w 0x2fc058806f0062 0x81403e840f119e 0x6bc16982d905ae 0xbc01980630a96) (w 0x29842e24025804a 0x3c3c482690222 0x2c4018855109b2 0x1f4207821d017e)))) (q (q (q (w 0x1bc16c82d7040a 0x941838063119e 0xbc01981af05a6 0x960c887c6801f) (w 0x216446888cd0285 0x87c25f89aa805f 0x1cd423487328067 0x1eec23487b880c7)) (q (w 0x1e4c107829280fb 0x22e24384c28103 0xc8a049c3e30985 0x9436f409d84f6) (w 0x11442c48738804b 0xc400640a58986 0x96401082568063 0x39404c824e8043))) (q (q (w 0x70c2b64099841a 0xe41ab879707d6 0xd54240839103fa 0x73423c81bd118e) (w 0x1e7c33580910f2a 0x26404889128073 0x1d0c33a8038814f 0x2444638231055e)) (q (w 0x1e7c04c80e50356 0x32608280988073 0x29c06481f90071 0x8c407f87428073) (w 0x244153847900aa 0x29e081874280ab 0xdc433583ab0446 0x93c11880390122))))) (q (q (q (q (w 0xbec04b80a68193 0x32427a866b0a52 0x15411881fd049e 0x222431840398072) (w 0x1c8418687ae80ab 0x40410e40978f82 0x32644b856c814f 0x822044c0890b0d)) (q (w 0x1f62072c8cf025a 0x24fa07ac24b1296 0x14cc01940ff94ea 0xbd418883148067) (w 0x34c155411182ba 0x15442008800822b 0x22ac24081178bf2 0x1044bf8a688233))) (q (q (w 0x1f9c3ad84cb0a66 0x5740ab86a903e2 0x152c418411d82b6 0xac44e085f9023a) (w 0x4643b887b70d52 0x1a640ae815b02ae 0x55c5288a5d0c5e 0x17e42a7815d02b6)) (q (w 0x46a08ec5f9001e 0x49402b805d015a 0x25c40938913139a 0xd4c1a8815b02ba) (w 0x25ec196405781f6 0x4740ad815702ba 0x1dc4243811680bb 0x5740ad81570232)))) (q (q (q (w 0x1cc417e8056815b 0x207c08b8481092a 0x4643b8805d015a 0x15e0ae815b02ae) (w 0x221c281855b14f1 0x132c41c82490642 0x61c35e87e70eb6 0x664400898307d2)) (q (w 0x4443db8a5d0d32 0x14cc02e802900ae 0x56c0ab81190ee2 0x20c2056c97b02ba) (w 0x260a07dc0ad0a92 0x1d6c13a85af1342 0x1dc422a879f0fce 0x27ac0ab815d02b6))) (q (q (w 0x92452e86990d66 0xa402b81110232 0x3ec40083eb00ba 0x3ee4bd883908b2) (w 0x3ec50d85471059 0x20e41248a5d0d66 0x444056883112f6 0x46402e802900ae)) (q (w 0x6d40ac815480af 0x214202ec2e911f6 0x92c3d540ad9586 0x10bc15c40f581ea) (w 0x3ee04d841b069a 0x44644481270869 0x45e2d885850159 0x22009c0570025)))))) (q (q (q (q (q (w 0x15c2a1400980ae 0xb602b802c8233 0xa8208dc0570625 0x15c132411d80ae) (w 0x15e02b81b28267 0x29840f0842b14cd 0x65a07fc60f01fe 0xb40eb41398902)) (q (w 0x2702016c1590522 0x1e6170897700f2 0xcc410f889310b9 0x1de20a1c7db0666) (w 0xfea0a1c1430aa2 0x5bc08d414d8122 0x7143e4402d805a 0x3ee07d80da82a3))) (q (q (w 0x4ec0a089c90ebd 0x56e555881282af 0x1e0a0aec4511011 0x3e208cc0090232) (w 0x50c1a140f98286 0x5be0a1863c82cf 0x19120bac1430ea9 0x50c2fe417b8286)) (q (w 0x61e0a185da82ff 0xf520c7c1430575 0x50c52f41918286 0x6c60a18a68832b) (w 0x145a038c14300e1 0x50c1be41b38286 0x6fe0a18206837b 0x245a0e0c1430401)))) (q (q (q (w 0x50c02341c38286 0x39601480e4808f 0x53a060c00f0181 0x7d431941438052) (w 0x2a1c31b81e10646 0x1ea411b86da829f 0x7363d187930f22 0x1f4c3dd82411091)) (q (w 0x20a20edc84b0f46 0xfb4092873b0976 0x2274204805883c7 0x2734280838b079a) (w 0x16621487f9020a 0x7a40f78a49037d 0x212c054839514c2 0x2a63e0876f1076))) (q (q (w 0x11340c883bb0985 0xd7c42d883b089e 0x3d405485151036 0xe440f1846100b2) (w 0x49439d835f10b6 0x2a9c09687d90bf2 0x166259881b07da 0x16402f84b3096d)) (q (w 0xf6202cc81b07da 0x48c14d84290206 0x5dc2288851154e 0x152c054c81b0ff2) (w 0x12dc42d85f900be 0xd7c1f680b10966 0x78e02c87a91036 0x17c0c885150151))))) (q (q (q (q (w 0x216c1c383930bf2 0x130c04484b700c2 0x113c05e844d0966 0x1643d481e3154e) (w 0x206c3b7883b06be 0xe1c0df405987da 0x18605a843d031e 0x682032c0c700c9)) (q (w 0x12415f40a9873a 0x61c2ef4049857a 0x31e2998130816b 0x6e20c3c0e305e1) (w 0x1be20c7c54f0a8e 0x1f720d0c12508a6 0x68452787050a9a 0xcf41fa875907fe))) (q (q (w 0x6b432388e50676 0x6860a2818f04c6 0x6842a785470369 0x5642a781b48343) (w 0x144c27c41598a8e 0x153c0da815302f2 0xce41a281490a8e 0x10a0bcc1a1028a)) (q (w 0x72c07185d70902 0x6d447d86670732 0x15342a785870ea2 0x5542a386470a8a) (w 0x5243ac817901b6 0x6840a28347067a 0xcf41fa8159031e 0x10e0c781450676)))) (q (q (q (w 0x1d4402e81311195 0x17644e86470a66 0xb2c1da81310eb1 0x191c299805d0076) (w 0x15342a3854f0ea2 0x63c0d08043113a 0x51419e8149033a 0x191c06387508087)) (q (w 0x1d642fc854b0aa2 0x34490405d926a 0x175c35980270b62 0x15442a28a5d09fa) (w 0x160c16283470a96 0x36c3fb8935023e 0xec165805d0ff2 0x10c31682630e86))) (q (q (w 0x5140a4833d033a 0xc04453400d8bf2 0xbb433983990fca 0x191c3a884bf0b0e) (w 0x342fc854b0aa2 0x10c3168145033a 0x1fe418085d6801b 0x67452e80330cda)) (q (w 0x15443a880430c5a 0x5141a385450c8e 0x342a581b70396 0x1fe406d82c08067) (w 0xcf401d820507ae 0xcc15a803b0286 0x6742a581b702a6 0x1d1c0a2833d0292)))))))) (q (q (q (q (q (q (w 0x622006c5f9001a 0xc9c11a80338706 0x15ba021c62f064a 0x43c39d405d89c2) (w 0x43e0ca814a818f 0x214208fc0f509fd 0x12ec41141318346 0x51600780988287)) (q (w 0xe4412e84e310b9 0xfdc23d80b10ae6 0x5262098103119a 0x1cd41ab84930321) (w 0x216406780f10892 0x191a067c461105e 0x83c0a480cf0b1a 0x161c32b800f0f76))) (q (q (w 0x2a1c30f82110d46 0x5141f584c30902 0x154433c883f100a 0x115c01487a30a9e) (w 0x4b4388895b08b6 0x50c0948734819f 0x1544067880507d6 0x7c23440cf8bf2)) (q (w 0x69c2fc401d803a 0x50e1af815a803f 0x19a0a2c2dd0649 0x19e32181af0212) (w 0x1e2084c48108f9 0x84444c8a5d0c5e 0x52619a808880f3 0x8ba0a5c2e101fd)))) (q (q (q (w 0x209c421884907d6 0x62c3d141539012 0x5563cb87910e3e 0x820acc4b102b9) (w 0x90440540218c0a 0x1f1c3d788090f2e 0x7d41f9887e82f3 0xfac02185628313)) (q (w 0x62e4f983d28087 0x82021c6990085 0x63e16e82db03e2 0x10e31781450085) (w 0x51626784d11305 0x4c204ec18f0139 0x116407c418f84f6 0x5141f584b108aa))) (q (q (w 0xe1413d809c81f3 0x20ac3af87a1041e 0xbdc44a8a5d0c5e 0x67c29c851c813b) (w 0x2b45028aa08323 0x2c41fb8446815b 0x9ec0b88573022e 0xd5c05687a9041e)) (q (w 0x212c25f89b7134a 0x2974359884510a2 0x2b617b86a50d02 0x9aa08bc37b02f5) (w 0x34c1ef4045808a 0xa8c357859281a7 0xec209814682e3 0x12c424082cc828f))))) (q (q (q (q (w 0x134c26885c8832b 0x1160698044833f 0x34e29a83bd0ab9 0xc9a0d0c5e50289) (w 0xfac3d741a383e2 0x68e13b81a2834f 0xb9a0d6c59f03e5 0x10fc307897709f6)) (q (w 0xa6403f41b585c2 0x14e02980da80ff 0x12043358231028d 0x51e04884b1032a) (w 0x5b40dcc4eb0b69 0x120415341cb8122 0x20bc03c884a83c7 0xae41fb89ca80f3))) (q (q (w 0xf142e841e589aa 0x15cc2c183f713b2 0x128c3b741e98ade 0x4f609e81410ec6) (w 0x1ecc36e84ad0f81 0x172c19b84c283df 0xd7c0a2830883e7 0x113c22683eb0962)) (q (w 0x7e62f582e483ef 0x3660ac845101b1 0x22743a8830d0c81 0x120c22c802283f7) (w 0x202425f84fd090a 0x1a0440187ff0ffa 0x10fc119402385ee 0x6e42da83f709f6)))) (q (q (q (w 0x62c33441ff8b52 0x1aac0ff858308d6 0xde40ba81670cb2 0x12c4212836703ca) (w 0x195c3da8281034e 0xbdc35285870ce6 0x62e21b82110d16 0xe1c1ce801d0291)) (q (w 0xc74258844f00c2 0x1ee40d3835f1376 0x161c33986570f6a 0x18617b868102ae) (w 0x2fc4b6848109e1 0x264048824f050a 0x19cc44484b08123 0x4e426140bf8b0e))) (q (q (w 0x1bcc35d86e68273 0x2adc0f7820f07e6 0x2a1c26186730bde 0x44a0a4c8890b0e) (w 0x1c82089c533092a 0x8063e086dd14fa 0x81e1f981130de5 0x31e063830d1541)) (q (w 0x7a425f80f310c9 0x2a5c10782950fd6 0x4a40968a990f9e 0x120417b86a5019e) (w 0x4bc2f5823b0986 0x3cc40142098332 0x12ec3fe81e9097e 0x4a43d78729041e)))))) (q (q (q (q (q (w 0x120417b86a5019e 0x4bc2f5823b0986 0x62c3d8420d8332 0x14640c3847a8433) (w 0x5fc32482b70722 0x1ccc387849308b6 0x195c0f484bf1556 0x120417b86a50b0e)) (q (w 0x6b20bfc20f084a 0x1cb455c83d306ae 0x160c1fb81b8830f 0x11fc00181ad8ae6) (w 0x1c2c4108453097e 0x83c0bf8187052a 0x1a942c386570432 0x1a640a284c305ee))) (q (q (w 0x4a409680f314ba 0x4bc2f5823b019e 0x5fe10682090332 0x13ec0f2834d0391) (w 0x1cec399843f097e 0x1aac2c181fe830f 0x116c25f81670ade 0x96c2498717108a)) (q (w 0x109417b86a5030e 0x130c55280c70242 0x6cc13982a2830f 0x34c38b86f303da) (w 0x16f427d843f0896 0x28dc12e826f0306 0x7ec08183b70162 0x31c2c6818706ea)))) (q (q (q (w 0x2a9410781a1027a 0x5fc04b81210292 0x17ac094812d0986 0x161c32b80cf025e) (w 0x297434c8a870c3e 0x65204bc23b0332 0x2a5c49687eb056a 0x1f3c25d85870ce6)) (q (w 0x17ac094812d0052 0x31e04b8549025e 0x29b409781f9039d 0x15242a380c70196) (w 0x2222063c0970052 0x4842618481059a 0x4bc09485490bd6 0xa415a80c7025a))) (q (q (w 0xfdc18b40c7812e 0x24b404c829f0fd6 0x2a643e785870cce 0x4b4063866b0052) (w 0x1faa065c0970252 0x24b43e782950122 0x161c3398a971532 0xa409681290a9a)) (q (w 0x32c06380cf012e 0x8ac18880da8123 0x19ac27682d08197 0x31c014803f0196) (w 0xa01fc0970122 0x1cb2048c4530132 0x1b4c55c84ad0132 0x26441440d38e76))))) (q (q (q (q (w 0x81c25d81130242 0x19cc0698a5d0d7a 0x4a410080d38b0e 0xa4335812d025e) (w 0xe440f1872c8207 0x25d425686230242 0x19cc39d86d3156e 0x526108868b0b0e)) (q (w 0x130c44484f503f9 0x12f40a482070242 0x1af4100802901a6 0x4b4097812914ba) (w 0x33c04b803f0206 0xfb412d403f818e 0x1f0436e87210f5e 0x30c02e85b0812f))) (q (q (w 0x7a202ec20f0b0a 0x5ac2fc40c7841e 0x34e0b985f8819f 0x17e203ac0750bf1) (w 0x1bc2fc4103835e 0x1ae03585f880df 0x17e2090c1df0bf1 0x8742fc414983b2)) (q (w 0x30606085f882d7 0x17e20b9c7890bf1 0x1fbc2fc417f90d6 0x61e1ec85f88307) (w 0x17e20caca430bf1 0x3b42fc41a183aa 0x6be46785f881db 0x17e20d9c28b0bf1)))) (q (q (q (w 0x12bc2fc417d82fa 0x73e28085f88393 0x17e20eac8590bf1 0x642fc401b8036) (w 0x76620485f88033 0x17e2017c02f0bf1 0x3c2fc4035806a 0x39607285f8801f)) (q (w 0x17e2053c0a70bf1 0x19c2fc40318062 0x11602285f880cf 0x17e203fc07f0bf1) (w 0x4542fc405380a6 0xa411d87a2822b 0x15a433441df807e 0x19641d1823303d2))) (q (w 0x5bc0ba80390d5a 0x11742408493009a 0x1a9422b845b08a6 0x1c7c3ce82f70986) (w 0x145409686fd0252 0x6643cb83ed03be 0xa401f812f0db6 0x5d607985c108c2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354878382214),(1,14362820694),(4,98967590600839),(6,94018043199622),(7,1761467),(9,98967590600851),(11,107212048482320),(12,9334926302439617380466),(13,136351992373368),(14,517972787932028935),(15,12550774955),(16,51509653890049997393332488773183012898),(17,5030607100017743285593817534349390),(18,927847086019018816),(19,995415378846400626),(20,1581239),(21,7342801794834034060705374474338346),(22,9187320822454533054599),(23,968365739441569938),(24,16980123835),(25,36271648864092855810228258),(26,7158183480143924740210),(28,986406528108871734),(29,124258908258418),(30,9187577528181169660038),(31,12953534519),(32,1012672735015357649503190843426),(33,1020098863909233396537518063650),(34,1035946124144730233),(35,52174227224088951577941800193437548550),(36,1414163272303001611),(37,827020117203327869744820748302),(38,14362787926),(39,12987642854854590390352),(40,569518312461471699435135221875),(41,1139547610359152754),(42,1135026966690496656),(43,76473745587108476802629746),(44,9298122851646505082897),(45,5132066180085239663282941448077427),(46,62481221061005004897964556338986418231),(48,4665464296355363619331330242199607),(49,70730646652354481600380956),(50,118209782112370),(51,74961887304772047755853944),(52,10847158449930563280902),(53,1187983),(55,1171595),(56,3689758678046088642589),(57,203417369329699),(58,1171591),(59,120410684416142),(60,76170960229920369703084087),(61,134155586650226),(62,70730646787462470421659686),(63,1121498574078943347),(64,579425458704555253046377447483),(65,856725237389638869256136818714),(66,15503646784),(68,47834259308566),(69,8389353552),(70,481935193277063238),(71,109412398879115155631464527),(72,8338914711901907599385),(73,1712220),(75,9298086856937903882298),(76,8338914727845095194738),(78,69519949787682791498457147),(82,1117012564825006160),(83,102816552149107),(84,13355924648407215857675),(85,100617462112370),(86,623996741834759888145794736187),(87,134700644655253),(89,108211921663782136115421222),(90,247603725516224686323537100806),(92,70730646814484068185931814),(95,138553096110159),(96,7932933218241887805575),(97,11437499272096421175334),(98,136347495137296),(99,7505118021741274460479367745593399),(100,23287529552),(101,76473745587089785239273586),(103,12282306727),(105,12282290311),(107,128649974218776),(108,12987642871351694966871),(109,1139547610090717298),(114,117660697714827),(115,921139219441970303187357696050),(117,138549002207256),(118,7158183480145871061126),(121,231),(122,1135012671697158205),(123,827014676889565655717609332750),(124,111234162470886656959111247),(125,626472923997193637048391753842),(127,309521281802273096545872609314),(129,12550758539),(131,8634062628076712550547),(132,986399379404070995),(133,11807033199947460124720),(135,309515236398254119927551426594),(136,138553095594000),(137,1711436585058656285),(138,968376186748067955),(139,1837523629186318407),(140,76471457997162163891142791),(141,98967590625448),(142,1121498023584948377),(143,623979815102064580937245974554),(144,11476983951),(152,76171477274726773383766071),(153,1139513522344231051),(154,7158178972145177116786),(155,1049465171444301974),(156,139104931954768),(158,16913350691),(159,8486466157489234174016),(161,8486466127795373858887),(162,24696889423),(163,871579308972177839573624045647),(164,11879669903),(165,309521281802273096545872601122),(166,120410953146482),(167,1116992772810219580),(168,579421832738861276574572347418),(169,74962034928281279789989975),(170,70729761343783771774623798),(171,1612415116274950179),(172,1585403422101438551),(173,126458199736422),(174,136353266982990),(175,463918595676708878),(179,1805998431794724936),(180,1053947875585507377),(181,842273196212314227),(182,139104933027954),(183,1824012830304206920),(184,511805285337479959051515517612377982173218),(185,101716235460750),(186,139102919336122),(187,9298212975317508284491),(188,792357796619792005222221922382),(189,1837523629186318408),(190,5111642646223766930732129627259014),(191,118209782366343),(193,9799065616),(194,981902380739747955),(195,873799495061749898),(196,226507516026897),(197,41376968022170166469985702307890323514),(198,8338910223695779127410),(199,76171477274726769692713015),(200,13356005718149585920045),(201,120410684416114),(202,103366643785875),(203,139104932823154),(204,207),(207,208915598712892),(208,56826413437437686773530766),(209,175926222970921),(210,63779392602162),(211,113262180573242),(212,873798944500670602),(213,102816350888050),(214,7505108117011849831836107779358770),(215,12550586507),(216,1837537374155546696),(217,864776900698112150),(218,96723252610727823995838523),(219,1053944578930204810),(220,9187577553474702426318),(221,1400975),(222,36271464324609369694601240),(223,224307083665484),(224,1837523629656104985),(225,309515236398254127075517857826),(226,579421832443650278667359617050),(227,1657393389530259473),(228,120409074098311),(229,76473745605122327905419378),(230,623992509044666608256260112438),(231,10336018567),(232,842273746773524594),(233,105562915332160),(234,14429667463),(235,1121499123901980838),(236,873801143523885190),(237,792357796619918106011788296298),(238,66525822722065),(239,12953534570),(240,4362567728),(242,916150893189923075180876161122),(244,916152102263339167538985320498),(247,12987642854856872558650),(249,16644685916),(251,911230266709068449122500665423),(257,8117553798412569755763),(264,416),(265,136352327991360),(266,6863013045421294633075),(267,1139547610627408053),(271,424),(277,1139547610090455154),(279,3948067152569081397327),(281,921139219441970303187357958226),(285,235),(290,1135026966689980494),(291,96723216019005593306497079),(301,8389263389),(307,986393881913376832),(308,139104932528242),(310,227),(318,1135012669683376192),(319,990912327095312498),(321,1441187618846318617),(323,8338910223695174844530),(324,1134986279256596529),(326,7505070978810781986962331767668786),(327,6936818044912748806259),(331,113262583226432),(334,7785363769252576936051),(335,8338896710697806643314),(337,15089887040847405711394),(340,20771621605574722358410737808524582946),(344,68725651284027),(353,579422134970316159343226077299),(362,7505070978810781986970028349177906),(369,32040223802813787805122570),(372,6899902032168378056819),(373,16644808910),(379,420),(385,950359589014364275),(389,120410953146515),(395,1558295504352665629),(397,517964540790104090),(398,1504258906229694478),(399,139100771664029),(411,13825679441),(434,70726772624412777812230184),(435,1630361895557636173),(436,1121499123834839191),(443,1035941177416278150),(450,66524816007216),(451,1504253408134668358),(452,986406528176316550),(454,1630361895557537869),(459,68723839295536),(465,8634112154473641828406),(470,117661569843281),(474,8634062630277010899082),(475,12323393399830327459919),(483,8634112159971199967296),(484,100059182235664),(495,126456119214201),(498,193520154042445),(500,68726658031664),(506,120410617757883),(510,103367400792108542871592982),(519,102816485294234),(538,1135026962529230864),(543,68726658236496),(565,63779392733266),(566,35737819283481),(600,23623073871),(602,12765628834750780792858),(605,6107562013),(609,753744),(612,15089887047994768236578),(629,1049465171444646094),(644,68727262240860),(656,102264849514512),(661,136901480063142),(694,23623073872),(707,428),(711,6899906535768877908119),(712,13724918087124272185396),(714,1139547610627350707),(719,139104932905173),(725,12765664863547799822362),(745,12684107824),(757,13825605713),(759,3547451),(771,193520154042397),(772,3350823),(773,873796744135131270),(775,68727262240828),(777,118209782169742),(780,193522435842127),(782,120409074057386),(783,3547447),(801,1116972981198831736),(811,3514703),(814,3514711),(819,3514715),(821,15705358563),(825,3514721),(832,3449191),(837,3416427),(839,3481963),(843,105563652882456),(850,3449203),(880,1441187618846343197),(936,927821796849270862),(940,981864992377716826),(958,995415378779332754),(962,1139544861848338604),(999,136349912072220),(1070,183623744045126),(1092,138553096110173),(1096,963850593868234838),(1102,1134987379708313724),(1110,4362534960),(1116,1121496924475826326),(1121,120409073827982),(1125,102814740168794),(1138,13087727702),(1145,102816686727315),(1165,1657393389530579023),(1174,16644751512),(1181,123617277192009961460531234),(1190,117661569843278),(1192,1116998273120706712),(1194,1666466566462398514),(1197,128657222991978),(1210,1630371791766306890),(1211,1441220604597854264),(1212,1121514518809747640),(1215,202317388111945),(1224,113261912137782),(1235,120410617364573),(1243,1135043460975263849),(1245,1504258906229694538),(1259,1117021365884239977),(1266,12322888959833657188366),(1277,1139547609687875765),(1281,981870490338172944),(1307,11437499272096421175318),(1309,1139513522210095258),(1319,8043483057952845250653),(1326,413),(1328,4362567736),(1333,6863017558368784269427),(1343,1135035763588415581),(1345,35738154885145),(1347,432),(1356,136351925338170),(1357,139104932520117),(1362,1135020366264770638),(1363,138552827641980),(1365,126454038577239),(1375,7158178974346951868550)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577436 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1c7c0ba825b0f51 0x6643cb83ed0252 0xa401f812f0db6 0x122406484b482eb) (w 0xfb40ba879b01d2 0x1b6c0ef81990f2e 0x1e44094812f0e3e 0x2a6201fc029007e)) (q (w 0x1efc52e81890a42 0x5c2064c03f0f56 0x1acc0f881eb05b6 0x9ec52e838514c2) (w 0x16e44aa84ea81d3 0x72c01341298b7a 0x13342b7412f832e 0x4ac387417189a6))) (q (q (w 0x22c3e541758dd6 0x1c8a0e5c7d9052e 0x4ac04b41df8d2e 0x9f40124097824a) (w 0xa8a012c1250256 0xa0c06182dd02c6 0x18bc0e082791506 0x5c4543861f14ba)) (q (w 0x58e10782f70d4a 0x7061cb846d0e2d 0x1f2c25d845d03bd 0x820efc7d7052e) (w 0xb7416d81810276 0x187c53088ad0186 0xbdc3528171150e 0xcdc1d64021841e)))) (q (q (q (w 0x78e09586f28303 0x132087c97f021d 0x9443d780610316 0x3240cc823b0f76) (w 0x130c24081e880c3 0xbdc3528297078e 0x201407c883e8317 0x297434c866d1092)) (q (w 0xbdc35280c681f3 0x27604e8842818f 0x27425f82eb018d 0x62c2e0825101f2) (w 0x8ec030820f0332 0x49c39a41e9807e 0x9bc45686e102d2 0x20fc0fb804d0252))) (q (q (w 0x1a64336862f100a 0x1a942c3865714ba 0x28da094c46105ee 0x134073843b0472) (w 0xdfc0b781b90d5a 0x160c24084c3071a 0x15bc06383f70846 0x2a1c30f82510ae6)) (q (w 0x83c0b882110d16 0x16a42e082f70d4a 0x9e40fa8174818f 0x12fc01088030086) (w 0x16a452e80c70282 0xfc0c581e90252 0x66411d820f04a2 0x6b414640c780c2))))) (q (q (q (q (w 0x1a940ef83c70102 0xb6c05a408185ee 0x4ec0b2808703d6 0x30c51b88ad14c2) (w 0x83c0b88a870c3e 0x18bc0d182f70d4a 0xd64046408794ba 0x16b413c8827037a)) (q (w 0x8c1f580a9010e 0x15bc2b9842302e2 0xd9c10782f70d4a 0x27425f82110d16) (w 0x11440a9402384a2 0x3e40f98023016b 0x58c03880d68047 0x1d8c402883f1046))) (q (q (w 0xbdc352820f02e2 0x1a940dc82d48187 0x5bc35640d785ee 0x9c402680e7089e) (w 0x2a41b380870372 0x108c2c180d70962 0x12fc2b9856f07ee 0x1a2c52e866d04a2)) (q (w 0x1a9410781710422 0x45a043c5a905ee 0x13241f2808d0906 0x208413883eb0962) (w 0x1d7c01088030086 0x5c452e866d010e 0x16a417b86a5041e 0x31c04080230186)))) (q (q (q (w 0x94401f85c10332 0x8e030820f0476 0xfc07180f1023d 0x15cc1c881088103) (w 0x1f4c1e389750962 0x297433687d90f8e 0x84434582f70d4a 0x27402e8130810f)) (q (w 0x1acc128818f015a 0x1a94543861f14ba 0x12c202ec23b05ee 0xfdc52e866d134e) (w 0xbdc35284bf0ae6 0x162c087409d841e 0x202c0c885330562 0x1a6425f856f013a))) (q (q (w 0x83c0b882110d16 0x18bc0d182f70d4a 0x7ac019409d94ba 0x211402182711236) (w 0x4f404e80211006 0x16a403c8a5d0d32 0x2040cc808700ba 0x8ec011803f041e)) (q (w 0x58c075402180c2 0x21144058829017e 0x71c08882b08067 0x297434c813d0066) (w 0x840cc81cb00f2 0x18411d8023007e 0x1f2c04787d28043 0x8e3e887d90f8e)))))) (q (q (q (q (q (w 0x201441f815f0dd9 0x8607980208067 0x94411585950195 0x10e13680210476) (w 0x109c2c8405d8192 0xe0c21f40618a12 0x1abc03081c307e2 0x16a407f82ef1276)) (q (w 0x1eac3da87450192 0x297431781a3007e 0x1eec3e0803f0f56 0x17602e80210476) (w 0x1c8a030c4fd01d1 0x1f2c1fb8125062e 0x117404c829f0e02 0xfc3eb8451009a))) (q (q (w 0x275c074884880f3 0x182040c82f0ec6 0x7d437586e90daa 0x49c3e74061870a) (w 0x9ec37080610256 0x11b2030ca5d0c5e 0xd6437881bd03ea 0x120c39c808d024e)) (q (w 0x7cc03883eb07ca 0x210c3b588271012 0x2640cc8061106e 0x20452e866d009a) (w 0x19ac2c3866700f2 0x8402e85c104a2 0x7d408540618476 0x1c60868125018a)))) (q (q (q (w 0xb7c0a7812b048d 0x94422880710e72 0xfc02e8a5d0c5e 0x174128807900c2) (w 0x161c333866b0042 0x10e02180f30476 0x25dc41d89b701d1 0x4f4010818f0262)) (q (w 0x17411d8a5d0c5e 0x13f448d817880c3 0x1f443ec87d70332 0x18bc34c81db00c2) (w 0x8ec021825114ba 0x72a030c0f3007e 0x49438081990122 0x297435e81130e46))) (q (q (w 0x17401082510cd6 0x10c3ec823b0fa6 0x13a2038c0f3007e 0x155c41f816506ba) (w 0x1234171804706ca 0xac40f582a90296 0x1a0454385ef027a 0xb840cf839705ee)) (q (w 0x25dc13b82710d7a 0xc92023ca5d0c5e 0x4ac07a86f303ea 0x70203cc03f024a) (w 0x2fc09281270512 0x17401082510132 0x202c11d866b00e2 0x2a9a040c0430332))))) (q (q (q (q (w 0x18bc038808100f2 0x2ca03cc04314ba 0x155c33e883f04a6 0xaa4264814b0092) (w 0x2a1c2f7813d008e 0x67c1cb82f70d02 0x25dc13886bd05c2 0x1c403c8a5d0c5e)) (q (w 0x17402180610b52 0x86079823b0042 0xfc36d83f30399 0x4ac37e40438042) (w 0x1263be8196808f 0x20a02ec12703dd 0xedc1fb80e304ce 0x1f1c08a80d1088a))) (q (q (w 0x161c33386570332 0x18601f80210f26 0x1394304801d00d1 0x4fc0df831d0172) (w 0xf1c1b380610006 0x1a04345823b0fa6 0xbdc10884c30cae 0xa5c04287d10b0e)) (q (w 0xfc3e687c70f26 0x1b6a00ec1990042 0x29740c4845d008e 0x11e00e80210f4e) (w 0x1c06980cd0429 0x11e02380f30002 0x22b41fb826f12f1 0xa0c35584c90466)))) (q (q (q (w 0xde40de817b02ce 0x16a41d1836703ca 0x10dc3d1879d0e82 0x1e4452e862f084a) (w 0x84434582f70d4a 0x6d407981990042 0x11c52e84c30c5e 0x264411d87a30f22)) (q (w 0x186010801d0332 0x1ea4021812702a9 0x80a021c1990042 0x26ec3cd80698722) (w 0x3cc3d0859f045e 0x195c24081b50f52 0x29742c384c30c5e 0x8ec3d180610006))) (q (q (w 0x843c887971322 0x186023801d0332 0x1c64a681251549 0x211438b805903c5) (w 0x1ccc0928aaa80b3 0x164045825b03ee 0x19b4261845300e2 0x161c32b8a5d0d32)) (q (w 0xac40938aa480f3 0xfac0d385eb1016 0xe1c37140818332 0x1324031817b024e) (w 0x133410582df03ea 0x2984456807d06f2 0xd5c1bb846b034a 0x16f4224858304de))))))) (q (q (q (q (q (q (w 0x1a9421280730b6a 0x161c17b84c30cae 0x3440cc844507ee 0xc2c1c4802e80c7) (w 0x17ac031402f81a2 0x14404f861300d6 0x4dc14e8161005e 0x11c03f801d088a)) (q (w 0x34408a81990476 0x29aa017c0f300c2 0xa6c05e88b900b6 0x25340388a9b00a3) (w 0x253202dc1990986 0x18402d85eb0256 0x16e0238199005e 0x8bc4dd80690e15))) (q (q (w 0x167c028895b02b6 0x161c32b80f31536 0x102028c3eb0006 0x1641f481b103e2) (w 0x113c240805100f2 0x55c258814508a6 0x1a64340805b07d6 0x3cc52e82f70cda)) (q (w 0x66411d802f0006 0x760308047003a 0x402280c10425 0x1940e986130fae) (w 0xfc3c98085003a 0x3c413e402f8042 0x7409c84c30396 0xbc01f8199052e)))) (q (q (q (w 0x1e4c03281d30c26 0xbe00e8021007e 0x1f5c38081390049 0xbc001845108a6) (w 0x740cc803f052e 0x12ec0ee83c8804b 0xe43cd81991322 0x943d38021003a)) (q (w 0x664097402f8042 0xbc11d804301e6 0x6dc0b9402f803a 0x2ac06089510566) (w 0x75411d817f030e 0x194000800500ea 0x3cc21b88e5007e 0x4e402e88888073))) (q (q (w 0x1ebc0d384b1028e 0x74032843711ca 0x1060cc8a5d0cda 0x10e00e814d005d) (w 0x7d411d839702ed 0x49c1ab843510ba 0x130c12288890892 0x10c01381970102)) (q (w 0x942c386570082 0xbc0cc803901a2 0x1ea2013c0f3003a 0x1e743a0814b0272) (w 0x8ec3d184510f4e 0x66401087911322 0x9c0018025003a 0xb7c07887388043))))) (q (q (q (q (w 0x114453087bf02a6 0x48c137823b0332 0x2c0668075030e 0x940008005000e) (w 0x3cc01080270006 0x127423881b2805f 0x16e414d829900ae 0x9842dc403982da)) (q (w 0x1ec05080490072 0x5b454d80530cd6 0x25c37f40398476 0x114c0388059036a) (w 0x20431784c300f2 0x664001802514ba 0x9c010802f0072 0xe079803f003a))) (q (q (w 0x1c1c36889e50e1d 0x1c2c1fe870e803b 0x12406d40218e0e 0x5ac18183b4804b) (w 0x9e001840f05ae 0xa017c1350005 0x4040014039820a 0x1060778002807f)) (q (w 0xa021c0fd0005 0xb5c001404585a6 0x7e00f8002808f 0xa024c1030005) (w 0xc1c00140518356 0x15e164800280a7 0xa02cc8cb0005 0x27ec001405b83a2)))) (q (q (q (w 0x18651d800280bb 0xa031c1950005 0x684001406584fe 0x1c6076800280d3) (w 0xa039c1af0005 0xa3c001407991e6 0x1fe083800280fb 0xa040c1330005)) (q (w 0xfd40014083863e 0x21e0e48002810b 0xa046c1d70005 0xba4001408f86d2) (w 0x25e0c680028123 0xa00dc01b0005 0x6400140998c3a 0x2760ec80028033))) (q (q (w 0xa01ac0350005 0x394001400f801e 0x2860538002813f 0xa018c0310005) (w 0xb400140a7957e 0x2a62c78002805b 0xa055c8c30005 0x19c00140ad8232)) (q (w 0x19e02980ac8007 0x2b614c80cf0119 0x12c2059c3df0c85 0x46a05cc80514fe) (w 0x2b400f81210a56 0x7c016809c817b 0x4c0298062817f 0x1dc228801a8027)))))) (q (q (q (q (q (w 0x1340cc83b50586 0x3c11d80a10072 0x14e244831a8037 0x3c11d80b50099) (w 0xa00dc01b0332 0x3c228892d039e 0x56424080650072 0x2974336800f009a)) (q (w 0x24b2001c01b0332 0x572031c00f039e 0x18c00c80a507d6 0xc00d800f009a) (w 0x122425a40198332 0x212440487390037 0x38c0208451104e 0x1342c386670032))) (q (q (w 0x8ec0cc8003001e 0x18e05b809c8033 0x297433680d90099 0x3c0cc80030032) (w 0xc04380008007 0x33403a81228033 0x6c39540018002 0x6e40a880d0ff6)) (q (w 0x14e3fe80530e51 0x199c00d80a507d6 0x34c02d823b0b0e 0xfc02180b3019a) (w 0x3c00080e30082 0x600180190332 0x2741da81bb00ed 0x8ec01c80270142)))) (q (q (q (w 0x9a40be40038332 0x264096812501ba 0x2ac03f809d01aa 0x6601c8035001e) (w 0xbc0c9809d0131 0xc00c806f076a 0x66411d80390002 0x2240a1894c8007)) (q (w 0x2ac1fb80b1009a 0x1403a81cf076a 0x3c0cc823b0006 0xf407040038072) (w 0x1604a8185085e 0x15b401581f51405 0x13ec2f580330ac6 0x46c05180df0336))) (q (q (w 0x494091805f00c2 0x3da00cc11d033a 0x6e10282d50bd6 0x52408e80050032) (w 0x3c00f809d0242 0x1ac02f80010062 0x6c02340058246 0x1a64336804d000a)) (q (w 0x1a3c2c3865714ba 0x8ec17b86a5043e 0x17c00780030332 0x72002c12300d6) (w 0x48c002805f00d6 0x66422985870cae 0x11a002c00f009a 0x2c4305802100c6))))) (q (q (q (q (w 0x161c32e80a1000a 0x134001819908a6 0x49402a4005801e 0x48c02f806b003a) (w 0x66422985870cae 0x14007804d0006 0x2dc04e8090800b 0x114c00280b10042)) (q (w 0x3c2c3865d009a 0x2e2002c0030332 0x1ec02585830c1e 0xbc02f806b0456) (w 0xd416c80730246 0x1bc092817c8033 0x274143802f013e 0xea00dc00f016e))) (q (q (w 0x6c06a80510136 0x1401a801901f6 0x29742c3866d0cae 0x8ec335800f0002) (w 0x82002c0030332 0xeb4027401988a6 0x48c0588019004a 0x19740038075039e)) (q (w 0x29742c380050cda 0x40cc823b0cd6 0x16001800f009a 0x38c02c8a4f0b55) (w 0x1e021803f0082 0x6e08e803701c1 0x7637a86070e15 0x1e1400480af0036)))) (q (q (q (w 0x29743368041042e 0x2ec00c400980ae 0x7c00440198162 0x114c02080e300a6) (w 0x197433380070032 0x26007804d0b0e 0x1740fa85d300f9 0x17ac26184811406)) (q (w 0x64095801c8033 0x7140048a5d0cda 0x38c02980010062 0x66411d84530082) (w 0x3c0268003000a 0x1c2c09586e68013 0x2224261831b07da 0x13402984530012))) (q (q (w 0x1402080e30006 0x130a004c00f0332 0x2401288890302 0x3c000823b0cd6) (w 0x1402180410006 0x6a405540038332 0x29a002c049017a 0x1404c808f00e6)) (q (w 0x19c0534005810e 0x4c05f8045008e 0xc05680811536 0x2a409140098002) (w 0x1e40468183017e 0x29840f0826f03ea 0x1c400f802c8027 0x8c00982d9008a)))))))) (q (q (q (q (w 0x66410f868f0052 0x8ec007866b012e 0x240018001000a 0x4e03c81868013) (w 0x1a403a80071121 0x22b433382d903ce 0x6640a8858714c2 0x38c014800f0476)) (q (w 0x1e1378043007e 0x2fc003826d012d 0x2401f80430026 0x40018005001e) (w 0x18643a8400181e6 0x2001c759113a 0xcf400040058016 0x2619c8000800f))) (q (q (w 0x2005c0110001 0xcec000400f802a 0x14007800c8023 0x20c527400d8016) (w 0x1f741f584c30006 0x3404285870ce6 0x1c00780050016 0x1fe2001c0010022)) (q (w 0x24a009ca4f0106 0x1b409383e1149e 0x3c002800b010a 0x1c00880090006) (w 0x22c00984c28007 0x2c00680850fca 0x1c000800f000a 0xc00b83f30022)))) (w 0x50002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h44 h48 h55 h56 h59 h61 h79 h80 h95 h112 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u48 Z3272 48) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577436 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4107,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1216,Z2077,Z3495⟩,⟨Z406,Z1404,Z2329,Z3787⟩,⟨(R u79 Z658 79),Z1532,(R u56 Z2654 56),Z3925⟩,⟨(R u18 Z971 18),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1273,(R u44 (R u34 Z2119 34) 44),Z3591⟩,⟨(R u65 Z452 65),Z1436,Z2375,Z3830⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z1628 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3945⟩,⟨Z1043,Z1874,Z3004,Z4044⟩⟩,⟨⟨⟨Z194,Z4155,Z194,Z194⟩,(R u82 Z1319 82),Z2211,Z3637⟩,⟨Z546,(R (R Z1471 u31 31) u61 61),Z2511,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1719 34),Z2788,Z3983⟩,⟨(R u18 Z1087 18),(R u34 Z1922 34),Z3177,Z4064⟩⟩,⟨⟨Z307,Z1370,Z2276,Z3733⟩,⟨(R Z615 u108 108),Z1504,Z2598,Z3905⟩,⟨Z917,Z1765,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4006⟩,⟨(R u119 Z1168 119),(R Z2006 u111 111),Z3324,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4112,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1239,Z2088,Z3506⟩,⟨(R u1 Z423 1),Z1412,(R u48 Z2333 48),Z3801⟩,⟨Z664,Z1536,Z2681,Z3929⟩,⟨(R u18 Z985 18),(R u98 Z1829 98),Z2971,(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4132,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1282,(R u44 (R u34 Z2132 34) 44),Z3602⟩,⟨(R Z483 u2 2),Z1440,(R Z2379 u112 112),Z3841⟩,⟨(R u80 (R u79 Z806 79) 80),(R u80 Z1644 80),(R u119 Z2738 119),Z3949⟩,⟨Z1052,Z1887,Z3071,Z4049⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4160,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1329 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3644⟩,⟨(R u79 Z551 79),Z1481,Z2539,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1732 98),(R u127 (R u119 Z2846 119) 127),Z3987⟩,⟨(R u82 Z1103 82),(R u98 Z1943 98),(R (R Z3199 u61 61) u64 64),Z4068⟩⟩,⟨⟨Z333,(R (R Z1390 u95 95) u123 123),(R Z2299 u61 61),Z3745⟩,⟨Z628,Z1509,(R (R Z2619 u55 55) u59 59),Z3910⟩,⟨(R Z940 u23 23),Z1777,Z2922,Z4012⟩,⟨Z1196,(R u56 Z2017 56),Z3333,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4117,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1251,Z2102,Z3550⟩,⟨(R u65 Z437 65),Z1424,(R u48 Z2343 48),Z3810⟩,⟨(R Z694 u16 16),Z1542,(R Z2696 u120 120),Z3935⟩,⟨(R u82 Z1000 82),Z1852,Z2989,Z4034⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1293 18),(R u98 Z2160 98),Z3615⟩,⟨Z512,Z1445,(R u63 (R u48 Z2390 48) 63),Z3854⟩,⟨(R u80 Z814 80),(R u34 (R u1 Z1663 1) 34),Z2753,Z3954⟩,⟨Z1064,Z1899,(R (R Z3093 u59 59) u64 64),Z4054⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1341,(R u48 (R u44 Z2229 44) 48),Z3665⟩,⟨(R u79 Z557 79),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3895⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),(R u127 (R u119 Z2852 119) 127),Z3994⟩,⟨(R u82 Z1115 82),Z1959,(R (R Z3224 u125 125) u128 128),Z4073⟩⟩,⟨⟨(R u79 Z341 79),Z1395,Z2309,Z3761⟩,⟨(R u79 Z648 79),Z1515,(R u119 Z2626 119),Z3916⟩,⟨Z952,Z1789,(R (R Z2935 u59 59) u61 61),Z4016⟩,⟨(R u56 Z1200 56),(R u56 (R u48 Z2028 48) 56),Z3341,Z4097⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1262,Z2111,Z3572⟩,⟨(R u65 Z446 65),Z1429,Z2361,Z3826⟩,⟨(R u80 Z713 80),Z1551,Z2719,Z3941⟩,⟨(R u82 Z1012 82),Z1866,Z2995,Z4039⟩⟩,⟨⟨⟨Z176,Z4150,Z176,Z176⟩,(R u18 Z1303 18),(R u44 Z2172 44),Z3620⟩,⟨Z541,Z1455,(R u48 (R u44 Z2446 44) 48),Z3866⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 (R u65 Z1689 65) 98),Z2762,Z3959⟩,⟨Z1075,(R u34 Z1906 34),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4059⟩⟩,⟨⟨Z244,(R (R Z1364 u31 31) u59 59),(R u48 (R u44 Z2240 44) 48),Z3697⟩,⟨(R u44 Z574 44),Z1500,(R u98 (R u82 Z2586 82) 98),(R Z3900 u23 23)⟩,⟨(R u82 Z910 82),Z1752,(R u56 Z2875 56),Z3998⟩,⟨Z1158,Z1988,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4078⟩⟩,⟨⟨(R u79 Z346 79),Z1400,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z653,Z1527,(R Z2644 u123 123),Z3921⟩,⟨Z964,Z1799,Z2958,(R Z4020 u23 23)⟩,⟨Z1210,Z2065,Z3458,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4108,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1231 u120 120),Z2080,Z3496⟩,⟨(R u1 Z415 1),Z1406,(R u48 Z2330 48),Z3789⟩,⟨(R u79 Z659 79),Z1533,(R u56 Z2664 56),Z3926⟩,⟨(R u18 Z972 18),(R u44 (R u34 Z1813 34) 44),Z2965,(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4128,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1274,(R u34 Z2125 34),Z3593⟩,⟨Z455,Z1437,(R Z2376 u112 112),Z3835⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u119 Z2727 119),Z3946⟩,⟨(R Z1044 u23 23),Z1877,Z3015,Z4045⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1322 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3639⟩,⟨Z547,(R (R Z1473 u31 31) u61 61),Z2513,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R Z1729 u2 2) 34),(R Z2800 u120 120),Z3984⟩,⟨(R u18 Z1088 18),(R u98 Z1936 98),Z3194,Z4065⟩⟩,⟨⟨Z329,Z1381,Z2281,Z3735⟩,⟨Z618,Z1506,Z2610,Z3906⟩,⟨Z926,Z1766,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4007⟩,⟨(R u119 Z1171 119),Z2011,Z3325,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4113,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1242,Z2091,Z3517⟩,⟨(R u1 Z424 1),Z1413,Z2339,Z3803⟩,⟨Z669,Z1539,Z2682,Z3930⟩,⟨(R u82 Z997 82),(R u98 Z1837 98),Z2972,(R Z4031 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1285,(R u34 Z2134 34),Z3604⟩,⟨(R Z507 u66 66),Z1441,(R Z2381 u112 112),Z3847⟩,⟨(R u80 (R u79 Z808 79) 80),(R u80 Z1646 80),(R u119 Z2739 119),Z3950⟩,⟨Z1057,Z1892,(R u44 Z3085 44),Z4050⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4161,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1332 82),(R (R Z2222 u111 111) u123 123),Z3649⟩,⟨Z554,Z1490,Z2541,Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),(R u127 (R u119 Z2847 119) 127),Z3988⟩,⟨(R u82 Z1107 82),(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),Z4069⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3756⟩,⟨(R u79 Z645 79),Z1510,(R (R Z2620 u55 55) u59 59),Z3912⟩,⟨Z948,Z1779,Z2932,Z4013⟩,⟨(R u56 Z1197 56),(R u56 (R u48 Z2019 48) 56),Z3335,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1254,Z2103,Z3553⟩,⟨(R u65 Z440 65),Z1425,(R u48 Z2344 48),Z3813⟩,⟨(R Z695 u16 16),Z1545,(R Z2699 u120 120),Z3937⟩,⟨(R u82 Z1007 82),Z1854,Z2990,Z4035⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,(R u18 Z1297 18),(R u98 Z2161 98),Z3617⟩,⟨Z520,Z1446,(R u63 Z2394 63),Z3858⟩,⟨(R u80 Z815 80),(R u34 (R u1 Z1666 1) 34),(R u56 Z2755 56),Z3955⟩,⟨Z1069,Z1900,Z3112,Z4055⟩⟩,⟨⟨(R u65 Z237 65),Z1343,(R u48 (R u44 Z2230 44) 48),Z3680⟩,⟨Z558,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3896⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),(R (R u119 Z2855 119) u120 120),Z3995⟩,⟨(R u82 Z1120 82),(R Z1979 u55 55),(R (R Z3225 u125 125) u128 128),Z4074⟩⟩,⟨⟨Z342,Z1397,Z2311,Z3762⟩,⟨Z650,Z1516,(R u119 Z2627 119),Z3917⟩,⟨Z960,Z1790,(R (R Z2938 u59 59) u61 61),(R Z4017 u23 23)⟩,⟨(R u56 Z1201 56),(R u56 (R u48 Z2031 48) 56),Z3395,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4123,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1264,Z2112,Z3574⟩,⟨(R u65 Z447 65),Z1430,Z2363,Z3827⟩,⟨Z722,Z1552,(R (R Z2721 u55 55) u61 61),Z3942⟩,⟨Z1021,Z1867,Z2997,Z4040⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4151,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1306 18),(R u44 Z2174 44),Z3632⟩,⟨(R u79 Z543 79),Z1464,(R (R u48 (R Z2459 u16 16) 48) u64 64),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1692 65) 98),(R u56 Z2767 56),Z3960⟩,⟨Z1076,(R u34 Z1910 34),(R (R Z3121 u108 108) u123 123),Z4060⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1366 u31 31) u59 59),(R u48 (R u44 Z2241 44) 48),Z3719⟩,⟨(R u44 Z581 44),Z1501,(R u98 (R u82 Z2587 82) 98),Z3901⟩,⟨(R u82 Z912 82),Z1754,(R u56 Z2878 56),Z4002⟩,⟨(R u119 Z1159 119),(R u119 Z1996 119),Z3317,Z4079⟩⟩,⟨⟨Z349,Z1401,(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨Z654,Z1528,Z2647,(R Z3922 u23 23)⟩,⟨Z966,(R u44 (R u34 Z1801 34) 44),(R (R Z2959 u123 123) u125 125),(R Z4021 u23 23)⟩,⟨Z1211,Z2067,Z3488,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4109,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,Z2083,Z3498⟩,⟨(R u1 Z420 1),Z1407,(R u48 Z2331 48),Z3799⟩,⟨(R u79 Z660 79),Z1534,(R u56 Z2665 56),Z3927⟩,⟨(R u18 Z981 18),(R u98 Z1826 98),Z2966,(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1277,(R u44 (R u34 Z2128 34) 44),Z3594⟩,⟨Z460,Z1438,(R Z2377 u112 112),Z3837⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R u119 Z2730 119),Z3947⟩,⟨(R Z1046 u23 23),Z1880,Z3016,Z4047⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4157,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1323 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3641⟩,⟨Z548,Z1478,Z2537,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1730 98),(R Z2802 u120 120),Z3985⟩,⟨(R u18 Z1089 18),(R u98 Z1937 98),Z3195,Z4066⟩⟩,⟨⟨Z330,(R Z1388 u95 95),Z2285,Z3738⟩,⟨Z624,Z1507,(R (R Z2615 u55 55) u59 59),Z3907⟩,⟨Z937,Z1768,Z2912,Z4008⟩,⟨(R Z1176 u95 95),(R u48 Z2013 48),Z3327,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1247,Z2093,Z3519⟩,⟨(R u1 Z426 1),Z1421,(R u48 Z2341 48),Z3805⟩,⟨Z671,Z1540,Z2693,Z3932⟩,⟨(R u82 Z998 82),(R u98 Z1841 98),Z2977,(R Z4032 u23 23)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1286,(R u98 Z2148 98),Z3613⟩,⟨(R Z509 u66 66),Z1443,(R u63 (R u48 Z2385 48) 63),Z3848⟩,⟨(R u80 (R u79 Z809 79) 80),(R u80 Z1649 80),Z2745,Z3951⟩,⟨Z1058,Z1893,(R u44 Z3087 44),Z4052⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4165,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1334 82),(R u48 (R u44 Z2224 44) 48),Z3651⟩,⟨(R u79 Z555 79),(R Z1494 u95 95),(R u34 (R u18 Z2551 18) 34),Z3885⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),(R u127 (R u119 Z2849 119) 127),Z3992⟩,⟨(R u82 Z1109 82),(R u98 Z1949 98),(R (R Z3201 u61 61) u64 64),Z4071⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3758⟩,⟨(R u79 Z646 79),Z1512,(R u119 Z2621 119),Z3913⟩,⟨Z949,Z1780,(R (R Z2933 u59 59) u61 61),Z4014⟩,⟨(R u56 Z1198 56),(R u48 Z2020 48),Z3337,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1259,Z2106,Z3559⟩,⟨(R u65 Z441 65),Z1426,(R u48 Z2345 48),Z3817⟩,⟨(R u80 Z701 80),Z1546,Z2700,Z3938⟩,⟨(R u82 Z1009 82),Z1855,Z2991,Z4037⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u18 Z1299 18),(R u98 Z2163 98),Z3618⟩,⟨Z528,Z1447,(R u63 Z2396 63),Z3860⟩,⟨(R u80 Z817 80),(R u34 (R u1 Z1668 1) 34),(R u56 Z2756 56),Z3956⟩,⟨Z1072,Z1901,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4057⟩⟩,⟨⟨(R u65 Z238 65),Z1344,(R u48 (R u44 Z2235 44) 48),Z3684⟩,⟨Z562,(R Z1498 u125 125),(R u98 (R u82 Z2577 82) 98),Z3898⟩,⟨(R u82 Z907 82),(R u98 (R Z1745 u66 66) 98),(R u56 Z2871 56),Z3996⟩,⟨Z1126,(R Z1982 u55 55),(R (R Z3226 u125 125) u128 128),Z4076⟩⟩,⟨⟨(R u79 Z343 79),Z1398,Z2320,Z3763⟩,⟨Z651,Z1521,(R u119 Z2632 119),Z3918⟩,⟨Z961,Z1792,Z2946,(R Z4018 u23 23)⟩,⟨(R u56 Z1202 56),Z2044,Z3410,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4125,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1265,Z2114,Z3575⟩,⟨(R u65 Z449 65),Z1432,Z2365,Z3828⟩,⟨(R u80 (R u79 Z751 79) 80),Z1606,(R (R Z2722 u55 55) u61 61),(R Z3943 u23 23)⟩,⟨Z1023,Z1868,Z2998,Z4042⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4152,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1311,(R u44 Z2179 44),Z3633⟩,⟨(R u79 Z544 79),(R (R Z1469 u31 31) u61 61),Z2488,Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1694 65) 98),(R u56 Z2768 56),(R Z3981 u23 23)⟩,⟨(R u18 Z1077 18),(R u34 Z1916 34),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4062⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1367 u31 31) u59 59),(R u48 (R u44 Z2242 44) 48),Z3722⟩,⟨(R u80 Z597 80),Z1502,Z2594,Z3902⟩,⟨(R u82 Z914 82),Z1756,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z4004⟩,⟨(R u119 Z1162 119),Z1997,Z3318,Z4080⟩⟩,⟨⟨Z353,Z1402,(R Z2327 u125 125),Z3774⟩,⟨(R u79 Z656 79),Z1529,(R u56 Z2652 56),Z3923⟩,⟨Z967,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),(R Z4022 u23 23)⟩,⟨Z1213,Z2070,Z3491,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,Z2086,Z3505⟩,⟨(R u1 Z421 1),Z1411,(R u48 Z2332 48),Z3800⟩,⟨Z663,Z1535,Z2671,Z3928⟩,⟨(R u18 Z983 18),(R u98 Z1828 98),Z2969,(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4131,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,(R u44 (R u34 Z2131 34) 44),Z3596⟩,⟨Z471,Z1439,(R Z2378 u112 112),Z3839⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2733,Z3948⟩,⟨Z1051,Z1886,Z3017,Z4048⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4159,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1325 82),(R (R Z2220 u108 108) u123 123),Z3642⟩,⟨(R u79 Z550 79),Z1479,Z2538,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1731 98),(R u127 (R u119 Z2843 119) 127),Z3986⟩,⟨(R u18 Z1094 18),(R u98 Z1942 98),(R (R Z3198 u61 61) u64 64),Z4067⟩⟩,⟨⟨Z332,(R (R Z1389 u95 95) u123 123),(R Z2297 u61 61),Z3739⟩,⟨Z626,Z1508,(R (R Z2616 u55 55) u59 59),Z3908⟩,⟨(R Z938 u23 23),Z1770,Z2921,Z4011⟩,⟨Z1182,(R u56 Z2014 56),Z3328,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1248,Z2096,Z3521⟩,⟨Z429,Z1423,(R u48 Z2342 48),Z3806⟩,⟨Z691,Z1541,(R Z2694 u120 120),Z3934⟩,⟨(R u82 Z999 82),(R Z1850 u108 108),Z2978,(R Z4033 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1290 18),(R u98 Z2151 98),Z3614⟩,⟨(R Z510 u66 66),Z1444,(R u63 (R u48 Z2388 48) 63),Z3849⟩,⟨(R u80 (R u79 Z811 79) 80),(R (R Z1654 u95 95) u128 128),(R Z2751 u125 125),Z3953⟩,⟨Z1063,Z1898,(R u44 Z3091 44),Z4053⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1337,(R u48 (R u44 Z2228 44) 48),Z3661⟩,⟨(R u79 Z556 79),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3886⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),(R u127 (R u119 Z2850 119) 127),Z3993⟩,⟨(R u82 Z1113 82),Z1958,Z3222,Z4072⟩⟩,⟨⟨(R u79 Z340 79),Z1394,Z2307,Z3759⟩,⟨(R u79 Z647 79),Z1513,Z2623,Z3915⟩,⟨Z951,Z1781,(R (R Z2934 u59 59) u61 61),Z4015⟩,⟨Z1199,(R u56 (R u48 Z2025 48) 56),Z3339,Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4121,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1260,Z2109,Z3564⟩,⟨(R u65 Z443 65),Z1427,Z2354,Z3823⟩,⟨(R u80 Z711 80),Z1547,Z2707,Z3939⟩,⟨(R u82 Z1011 82),Z1860,Z2992,Z4038⟩⟩,⟨⟨⟨Z175,Z4149,Z175,Z175⟩,(R u18 Z1302 18),Z2170,Z3619⟩,⟨(R u79 Z539 79),Z1452,(R u63 Z2399 63),Z3861⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1669 1) 34),(R u56 Z2757 56),Z3958⟩,⟨Z1074,Z1905,(R (R Z3119 u123 123) u128 128),Z4058⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1363 u31 31) u59 59),(R u48 (R u44 Z2236 44) 48),Z3686⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R u82 Z909 82),Z1746,(R u56 Z2872 56),Z3997⟩,⟨Z1156,(R Z1983 u55 55),(R (R Z3227 u125 125) u128 128),Z4077⟩⟩,⟨⟨(R u79 Z344 79),Z1399,(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨Z652,Z1525,(R u119 Z2633 119),Z3920⟩,⟨Z963,Z1795,Z2948,(R Z4019 u23 23)⟩,⟨(R Z1203 u23 23),Z2064,Z3417,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4126,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1268,Z2115,Z3579⟩,⟨(R u65 Z450 65),Z1433,Z2374,Z3829⟩,⟨(R u80 (R u79 Z752 79) 80),Z1617,(R (R Z2724 u55 55) u61 61),Z3944⟩,⟨Z1032,Z1872,Z3003,Z4043⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4153,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3635⟩,⟨(R u79 Z545 79),(R (R Z1470 u31 31) u61 61),Z2499,Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R u65 Z1695 65) 98),Z2778,(R Z3982 u23 23)⟩,⟨(R u18 Z1081 18),(R u34 Z1917 34),(R (R Z3123 u108 108) u128 128),Z4063⟩⟩,⟨⟨Z300,Z1369,(R u44 Z2247 44),Z3726⟩,⟨(R u80 Z602 80),Z1503,Z2597,Z3903⟩,⟨(R u82 (R Z916 u66 66) 82),Z1763,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4005⟩,⟨Z1167,(R u119 Z2000 119),Z3321,Z4081⟩⟩,⟨⟨(R Z379 u16 16),Z1403,(R (R Z2328 u111 111) u125 125),Z3784⟩,⟨(R u79 Z657 79),Z1530,(R u56 Z2653 56),Z3924⟩,⟨Z970,(R u44 (R u34 Z1810 34) 44),(R (R Z2961 u123 123) u125 125),(R Z4023 u23 23)⟩,⟨Z1214,Z2076,Z3493,Z4106⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
