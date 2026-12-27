import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2209581 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849705) (lf 9150562459341049888920) (lf 3522875)) (node (lf 81605370723237347941498886) (lf 56630687899719) (lf 56631493189671) (lf 3473779)) (node (lf 972865490711134356) (lf 8707854109071898132620) (lf 16175194287) (lf 16107044892)) (node (lf 56628540137479) (lf 5973385299) (lf 2056429) (lf 128656685744206))) (node (node (lf 13355786375) (lf 3691405331) (lf 53332555767837) (lf 3440975)) (node (lf 7674638247921714299016) (lf 1035941177416278150) (lf 62129454243881) (lf 3441023)) (node (lf 1269898) (lf 8781650092566125297806) (lf 70926083956785) (lf 15704809578)) (node (lf 3288670247) (lf 1540279456911474758) (lf 3162371) (lf 15436914790))) (node (node (lf 1138699) (lf 12282282134) (lf 12987084341976316444704) (lf 3440987)) (node (lf 14228299922) (lf 14564270217) (lf 136904835670185) (lf 126453501706256)) (node (lf 2214830097) (lf 101553901350691461298487368) (lf 7852417075) (lf 136351119769646)) (node (lf 32438747488267) (lf 53332287348821) (lf 3457297) (lf 32438747488267))) (node (node (lf 9664831626) (lf 581699) (lf 1013431976446263456) (lf 3211625)) (node (lf 100615582834823) (lf 1679437) (lf 9224444023324234498218) (lf 126454038577176)) (node (lf 417827) (lf 132506252353681) (lf 66528305946681) (lf 827450)) (node (lf 1360113478899417126) (lf 136903762043093) (lf 3309867) (lf 1360113478899417126)))) (node (node (node (lf 1204363) (lf 11879653521) (lf 6241738779) (lf 3195205)) (node (lf 783705509597364358) (lf 56630687883271) (lf 1612345298024710182) (lf 3309941)) (node (lf 1946378259) (lf 1504246261309063238) (lf 16040911055) (lf 12214255651)) (node (lf 96218610196615) (lf 7852499029) (lf 2007261) (lf 14362124374))) (node (node (lf 11208417415) (lf 7852204085) (lf 123160135106764) (lf 3244369)) (node (lf 3422773267) (lf 5973286983) (lf 66528037642281) (lf 3277185)) (node (lf 10478164982626875817996) (lf 53331750412365) (lf 13577380161131920359472) (lf 16644333688)) (node (lf 7046897705) (lf 122610110882003) (lf 3293443) (lf 16108003440))) (node (node (lf 2885902347) (lf 66524279136297) (lf 123710025212113) (lf 3318163)) (node (lf 1677910023) (lf 7181279307) (lf 9150666052578913616040) (lf 10200776728)) (node (lf 6509830161) (lf 114912858316945) (lf 203416228479026) (lf 117659958689846)) (node (lf 90067113590792198824411146) (lf 66526963769431) (lf 3391773) (lf 90067113590792198824411146))) (node (node (lf 1140973579) (lf 630857) (lf 106993846205060452603936802) (lf 3457387)) (node (lf 118209782145159) (lf 6241787981) (lf 1941613) (lf 286748)) (node (lf 1466531) (lf 1728595) (lf 13872528070710125068344) (lf 16107044922)) (node (lf 97318524477583) (lf 123709622509721) (lf 3506479) (lf 97318524477583)))) (node (node (node (lf 1105927) (lf 1080961229026295952) (lf 190221686226970) (lf 3342661)) (node (lf 1187857) (lf 118211393167559) (lf 1071984270166999238) (lf 3424633)) (node (lf 3959660571) (lf 114912858300615) (lf 1974385) (lf 13825064995)) (node (lf 127004935774343) (lf 14295916693) (lf 2056431) (lf 131955757547606))) (node (node (lf 22541666230281) (lf 1396146674501828646) (lf 123160269340878) (lf 3424599)) (node (lf 14161191059) (lf 7047159881) (lf 136905372803303) (lf 10939924496)) (node (lf 1812127759) (lf 62128917192783) (lf 132507057660081) (lf 113261375242286)) (node (lf 11879653513) (lf 122610110881943) (lf 3449251) (lf 131956831289446))) (node (node (lf 13624254603) (lf 32439015923739) (lf 123710025113761) (lf 3539297)) (node (lf 47832447000599) (lf 7181262859) (lf 58830516477995) (lf 100065759117336)) (node (lf 53328528744465) (lf 132506252353743) (lf 13724918087123332661300) (lf 126456051843126)) (node (lf 128654538793122) (lf 66526963769429) (lf 3473695) (lf 128654538793122))) (node (node (lf 3154255887) (lf 1876169) (lf 860261) (lf 3244397)) (node (lf 1253401) (lf 14832738507) (lf 16175177963) (lf 475164)) (node (lf 1876137) (lf 712787) (lf 16712106216) (lf 15704342595)) (node (lf 1071953480082833550) (lf 136904298930389) (lf 3473719) (lf 1071953480082833550)))) (node (node (node (lf 4764917767) (lf 3959857203) (lf 6510321741) (lf 3162443)) (node (lf 97317584773263) (lf 127008023109831) (lf 1071983720075411622) (lf 3416479)) (node (lf 221195) (lf 122609439694991) (lf 70926084186193) (lf 15033172003)) (node (lf 8486285992611741450374) (lf 1761367) (lf 8658034801) (lf 126458870415456))) (node (node (lf 110511187435657) (lf 100617260679318) (lf 70925010313297) (lf 3178841)) (node (lf 7748434236364146507923) (lf 14564335817) (lf 136904835915945) (lf 113259361976336)) (node (lf 157232310435854) (lf 62127843418129) (lf 1085498367919390896) (lf 15369355310)) (node (lf 1400875) (lf 999917878962176150) (lf 3383707) (lf 136355548954736))) (node (node (lf 7453250302387237781643) (lf 172627285327898) (lf 123709622460577) (lf 3424615)) (node (lf 5838659591) (lf 129206375243915) (lf 1630361895557480490) (lf 117657945423896)) (node (lf 15100813457) (lf 123709085556881) (lf 70926621122665) (lf 548922)) (node (lf 7315267629) (lf 66526963769369) (lf 3309861) (lf 7315267629))) (node (node (lf 5301723147) (lf 125358554317000) (lf 1908965) (lf 3457393)) (node (lf 119307817394327) (lf 15906513101) (lf 1080994218402152652) (lf 827420)) (node (lf 56628003282983) (lf 117661972979858) (lf 2056427) (lf 123159127523406)) (node (lf 62125695688749) (lf 123709622395033) (lf 3391803) (lf 62125695688749))))) (node (node (node (node (lf 1138823) (lf 11879702673) (lf 9150593986187708924056) (lf 3350935)) (node (lf 113809185431691) (lf 56630687948871) (lf 1612345848116297798) (lf 3506547)) (node (lf 972861642219094152) (lf 1695823) (lf 16040943847) (lf 16643981340)) (node (lf 88858040197222780681601030) (lf 6241820755) (lf 2056413) (lf 131955220676686))) (node (node (lf 10134610055) (lf 3959840787) (lf 53332555702301) (lf 3457359)) (node (lf 1204243) (lf 1035945575462789254) (lf 66527500755017) (lf 3473791)) (node (lf 10477894764999764770828) (lf 8781650092566125265038) (lf 13577380161132188991568) (lf 16107044899)) (node (lf 3825541159) (lf 1540279456911474710) (lf 3187075) (lf 15704342629))) (node (node (lf 1812062219) (lf 100617260679318) (lf 12987084341976316379168) (lf 3473755)) (node (lf 1237015) (lf 8560262142083443769480) (lf 9150666052579048063144) (lf 128652524994576)) (node (lf 6509830173) (lf 101553901283135817486237712) (lf 203417436569682) (lf 12214288438)) (node (lf 58827831894059) (lf 66526426882133) (lf 3391763) (lf 58827831894059))) (node (node (lf 13691363466) (lf 614467) (lf 1013430876934635680) (lf 3309929)) (node (lf 118207768879239) (lf 5436448843) (lf 9224444023324234301610) (lf 128653061865496)) (node (lf 811043) (lf 8265082710607389065360) (lf 70926621024345) (lf 1876026)) (node (lf 1360113478899417102) (lf 119311441764505) (lf 3408175) (lf 1360113478899417102)))) (node (node (node (lf 1335435) (lf 16174686377) (lf 5570650139) (lf 3227973)) (node (lf 927820697673220230) (lf 98530627489893313900199942) (lf 131407277777063) (lf 3342709)) (node (lf 1946378251) (lf 1504246261309063182) (lf 16040911023) (lf 12215148598)) (node (lf 127005338443943) (lf 14564368595) (lf 1941725) (lf 15369683030))) (node (node (lf 13355901063) (lf 1499191) (lf 15101321431) (lf 3293521)) (node (lf 82814444134824463330082835) (lf 7047028807) (lf 108807456308923179341512744) (lf 3309953)) (node (lf 2214813719) (lf 44535523155985) (lf 132507192107217) (lf 100067235512366)) (node (lf 11879653543) (lf 119311441748167) (lf 3326211) (lf 16643981413))) (node (node (lf 5033385995) (lf 66524279136281) (lf 123710025212065) (lf 3375457)) (node (lf 3691192343) (lf 7181295691) (lf 1925227) (lf 10200834072)) (node (lf 18143888220177) (lf 123709085573321) (lf 2007157) (lf 123157516910646)) (node (lf 90068884532266470469812234) (lf 53332287348761) (lf 3359007) (lf 90068884532266470469812234))) (node (node (lf 25839664226315) (lf 11953940565911115726914) (lf 126459139874978) (lf 3506539)) (node (lf 819738705199775878) (lf 7315529805) (lf 62129722712141) (lf 1335324)) (node (lf 1859747) (lf 5839167571) (lf 13872528070709319761976) (lf 16643981370)) (node (lf 792729753094504590) (lf 136903762043081) (lf 3522863) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 1466419) (lf 190221015138330) (lf 3162439)) (node (lf 44531361882121) (lf 127007486189767) (lf 1071984270166999206) (lf 3449251)) (node (lf 3959644179) (lf 114912858300559) (lf 70926084186217) (lf 13825761358)) (node (lf 100617059360903) (lf 14832836821) (lf 2056415) (lf 136353804124246))) (node (node (lf 40133852274697) (lf 1396146674501828630) (lf 1843297) (lf 3473751)) (node (lf 12013723795) (lf 14027399367) (lf 132506789404873) (lf 95667175669776)) (node (lf 1288047087359016974) (lf 53331750412305) (lf 132506789224625) (lf 117659421818926)) (node (lf 15637815465) (lf 119311441649815) (lf 3482023) (lf 136354877866086))) (node (node (lf 11476787339) (lf 1414162721943142426) (lf 123709890961617) (lf 3309923)) (node (lf 3691175955) (lf 99740291179273090748661770) (lf 1630362445917470794) (lf 10201022488)) (node (lf 10805780625) (lf 123709085573265) (lf 16712114389) (lf 128655075131446)) (node (lf 128654337392778) (lf 53332287332377) (lf 3490079) (lf 128654337392778))) (node (node (lf 5301739535) (lf 1745101) (lf 893029) (lf 3342701)) (node (lf 84628054144109948558278664) (lf 15906480331) (lf 132507057873101) (lf 13825064988)) (node (lf 15302197410) (lf 5839151123) (lf 16712106200) (lf 16107044931)) (node (lf 1071952929991475342) (lf 123709622493337) (lf 3506487) (lf 1071952929991475342)))) (node (node (node (lf 4765048839) (lf 3557187603) (lf 6510321693) (lf 3342667)) (node (lf 114909770817679) (lf 118211393151111) (lf 1908841) (lf 3359103)) (node (lf 483355) (lf 8781650092566125297862) (lf 70926084186161) (lf 15033720928)) (node (lf 8486322021408760414342) (lf 48934106587159) (lf 8658034785) (lf 128657893703776))) (node (node (lf 110512261177481) (lf 12282380454) (lf 53332287299617) (lf 3277145)) (node (lf 15944596496403) (lf 15638077641) (lf 136905372803273) (lf 117657408552976)) (node (lf 157231907782670) (lf 62128917192777) (lf 1085498367650955440) (lf 126455514972206)) (node (lf 32438747504683) (lf 999917878962077846) (lf 3424519) (lf 32438747504683))) (node (node (lf 15944059559947) (lf 1414162721943142426) (lf 1013431976714764496) (lf 3457383)) (node (lf 5838921751) (lf 128656686547147) (lf 130307900334251) (lf 123155503644696)) (node (lf 123156108083344) (lf 132505178579089) (lf 70926621122617) (lf 13825065018)) (node (lf 1433647) (lf 103972048137830297584173128) (lf 3326245) (lf 1433647))) (node (node (lf 3154239495) (lf 1630279) (lf 1941733) (lf 3482023)) (node (lf 119307817394325) (lf 14027432077) (lf 16175194347) (lf 1875996)) (node (lf 30239724199943) (lf 14228807826) (lf 16846332125) (lf 13825253454)) (node (lf 62125695688745) (lf 136904298930329) (lf 3440955) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 16174686383) (lf 6241804363) (lf 3547567)) (node (lf 113811198713999) (lf 47834057990151) (lf 1612345848116297766) (lf 3539315)) (node (lf 972865490711134344) (lf 44535523139655) (lf 16040943823) (lf 11677319203)) (node (lf 88859811120682653817520134) (lf 7852433491) (lf 16443613405) (lf 136353267253326))) (node (node (lf 11208351879) (lf 12013813906) (lf 15101305045) (lf 3490127)) (node (lf 1812127763) (lf 1646665) (lf 66527500754985) (lf 3506559)) (node (lf 85837127537679366701088780) (lf 8781650092016033906830) (lf 13577380161132188991536) (lf 16107462768)) (node (lf 7046766631) (lf 1540279456911376406) (lf 3195139) (lf 15705350250))) (node (node (lf 2885804043) (lf 31339772813337) (lf 12987084341976047943712) (lf 3490139)) (node (lf 1677910035) (lf 1663051) (lf 8855486620552901755048) (lf 131951059927056)) (node (lf 2214797329) (lf 123709085573325) (lf 203417436569650) (lf 12214362166)) (node (lf 58827026554891) (lf 48934106603545) (lf 3424531) (lf 58827026554891))) (node (node (lf 13691388045) (lf 680003) (lf 1859683) (lf 3391851)) (node (lf 118209782161559) (lf 6241755211) (lf 9224435015574619766954) (lf 131951596797976)) (node (lf 1368227) (lf 8855378520966094717072) (lf 70926621024313) (lf 15435874362)) (node (lf 1360113478899384334) (lf 123709622509769) (lf 3440943) (lf 1360113478899384334)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 190221686292554) (lf 3260741)) (node (lf 927837190414786698) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3252619)) (node (lf 3959660571) (lf 1504246261309030414) (lf 16040714415) (lf 475171)) (node (lf 100616656707719) (lf 14832804051) (lf 137455329968348) (lf 126458199326806))) (node (node (lf 13356032135) (lf 31339772796967) (lf 15101321423) (lf 3359063)) (node (lf 10134659219) (lf 5973352521) (lf 108807751456828358694338600) (lf 83572547584016)) (node (lf 2214813711) (lf 53331750412361) (lf 132507057856721) (lf 11677417518)) (node (lf 11342766217) (lf 119311441748119) (lf 3350935) (lf 16644874360))) (node (node (lf 5033517067) (lf 66524279021593) (lf 123710025179345) (lf 3490145)) (node (lf 5838675991) (lf 5302214667) (lf 59930565173323) (lf 10939990040)) (node (lf 53328528777241) (lf 132505178595529) (lf 8121131093) (lf 12214640694)) (node (lf 129204361715851) (lf 66526426882121) (lf 3408159) (lf 129204361715851))) (node (node (lf 1140973575) (lf 1679561) (lf 128658163130530) (lf 3539307)) (node (lf 963853893275631750) (lf 7315628109) (lf 62129722712109) (lf 11677319196)) (node (lf 434221) (lf 696403) (lf 136905641238745) (lf 13825065027)) (node (lf 1071953480082866342) (lf 119311441666201) (lf 3408183) (lf 1071953480082866342)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 1810525) (lf 3211591)) (node (lf 82209907429036952849072140) (lf 113812943986823) (lf 1044962122311188646) (lf 3187075)) (node (lf 221203) (lf 131405666967751) (lf 62129722695761) (lf 14362001443)) (node (lf 127005875364007) (lf 16443449557) (lf 1958111) (lf 15033213024))) (node (node (lf 92918464454791) (lf 1396146674501730326) (lf 53332555800657) (lf 3490135)) (node (lf 14161207443) (lf 14564270279) (lf 132506789404841) (lf 100065222246416)) (node (lf 157232310468630) (lf 62127843434513) (lf 1085498367919587536) (lf 123156980039726)) (node (lf 15637749897) (lf 118211661586583) (lf 3514795) (lf 131957099724906))) (node (node (lf 13624270987) (lf 172627285393450) (lf 123709890961569) (lf 3342691)) (node (lf 5838659603) (lf 129206509478091) (lf 1630362445917470762) (lf 10201096216)) (node (lf 123705863905425) (lf 132505178595473) (lf 136355885383892) (lf 131953610063926)) (node (lf 3288703019) (lf 66526963769417) (lf 3522847) (lf 3288703019))) (node (node (lf 43433863553039) (lf 1876173) (lf 958565) (lf 3285391)) (node (lf 84628054252200188107210772) (lf 13758980237) (lf 15906726093) (lf 14362001436)) (node (lf 1368103) (lf 679955) (lf 16712007896) (lf 16643981379)) (node (lf 1450033) (lf 136903762026649) (lf 3522871) (lf 1450033)))) (node (node (node (lf 79187223900077411688054791) (lf 32439284424723) (lf 6241820701) (lf 3359055)) (node (lf 114910844559497) (lf 127008023044231) (lf 66528037642343) (lf 3383707)) (node (lf 3959644179) (lf 8191291231262545068174) (lf 70926084153425) (lf 15436374118)) (node (lf 8486322024707295297670) (lf 48934106488855) (lf 8657969249) (lf 131956428636256))) (node (node (lf 110512261243017) (lf 12282380438) (lf 12987084341976316444752) (lf 3359067)) (node (lf 29139004497941) (lf 14027399305) (lf 136905372803241) (lf 123154966773776)) (node (lf 1318945) (lf 62127843385361) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 58827026571307) (lf 999917328870719638) (lf 3457291) (lf 58827026571307))) (node (node (lf 24740957921293) (lf 1450145) (lf 1013431976714764448) (lf 3506535)) (node (lf 100615582834835) (lf 113263389532298) (lf 138004481532075) (lf 10201374744)) (node (lf 319523) (lf 132506252353737) (lf 66528306077785) (lf 14362001466)) (node (lf 26941189349415) (lf 103972048106303450790821912) (lf 3309863) (lf 26941189349415))) (node (node (lf 5301723143) (lf 47834058006599) (lf 2007269) (lf 3391859)) (node (lf 119307817394313) (lf 15906611405) (lf 16175194343) (lf 15435874332)) (node (lf 56628540203047) (lf 14363025554) (lf 2056437) (lf 15369617486)) (node (lf 62125695688721) (lf 136903761928345) (lf 3473723) (lf 62125695688721))))) (node (node (node (node (lf 1335431) (lf 132503030849681) (lf 6241804315) (lf 3178821)) (node (lf 113811198697611) (lf 56630151012359) (lf 1612345848116068390) (lf 3277173)) (node (lf 972865490711117960) (lf 43435743043599) (lf 16040943791) (lf 11678277678)) (node (lf 100617059377319) (lf 6241853525) (lf 2007277) (lf 123159664394326))) (node (node (lf 13355835527) (lf 7852171315) (lf 15101305037) (lf 3539279)) (node (lf 5570224147) (lf 5436416071) (lf 66528037642313) (lf 3539327)) (node (lf 10478164982626875818004) (lf 1712209) (lf 13577380161132188794928) (lf 16643981347)) (node (lf 7046832169) (lf 1540278906820018198) (lf 3227907) (lf 16107044965))) (node (node (lf 5033287691) (lf 66524279136309) (lf 123710025212121) (lf 3539291)) (node (lf 30238247673875) (lf 5302231115) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 6509830169) (lf 132505178595533) (lf 203417436438578) (lf 113261912113206)) (node (lf 58827831861259) (lf 53332287348809) (lf 3424537) (lf 58827831861259))) (node (node (lf 1171471) (lf 811075) (lf 7181492323) (lf 3441003)) (node (lf 118209782145171) (lf 7315497035) (lf 9224444022773874507946) (lf 136349643374616)) (node (lf 1400995) (lf 8855446076609772716176) (lf 13872528070710125199448) (lf 15704342586)) (node (lf 1360112928808026126) (lf 136904298930391) (lf 3457327) (lf 1360112928808026126)))) (node (node (node (lf 89070240874630) (lf 16174686353) (lf 190221686292506) (lf 3293509)) (node (lf 927837190414786694) (lf 98531217821732469624815622) (lf 131407143297191) (lf 3375481)) (node (lf 237595) (lf 1504245711217672206) (lf 8855513644349823500462) (lf 1335354)) (node (lf 127005875314855) (lf 16443416787) (lf 3129472) (lf 128657222615126))) (node (node (lf 13745036271623) (lf 30239992635415) (lf 14967038159) (lf 3408215)) (node (lf 12013707411) (lf 5436416009) (lf 108807751488355205353373736) (lf 9663905808)) (node (lf 2214780943) (lf 44535523123217) (lf 132507057856689) (lf 11677491246)) (node (lf 15637749927) (lf 122610110881991) (lf 3416479) (lf 128658296356966))) (node (node (lf 80396297311661228071944203) (lf 11511025036863824265240) (lf 123710025179297) (lf 3514795)) (node (lf 30238247673863) (lf 58829174300683) (lf 59930564976683) (lf 95667712540696)) (node (lf 53328528777233) (lf 114912858284177) (lf 8121131061) (lf 15369420854)) (node (lf 95668988559498) (lf 66526426882073) (lf 3440927) (lf 95668988559498))) (node (node (lf 43431850270727) (lf 1745097) (lf 827491) (lf 3178861)) (node (lf 963870385950048390) (lf 14027432139) (lf 13429734148748914294828) (lf 12214255644)) (node (lf 10773348927599370633250) (lf 5704933395) (lf 136905574121688) (lf 14362001475)) (node (lf 1071953480082866318) (lf 136903762043033) (lf 3424567) (lf 1071953480082866318)))) (node (node (node (lf 4764852231) (lf 3691421747) (lf 6510321749) (lf 3342663)) (node (lf 82209907429036952849072136) (lf 127008023060679) (lf 1071984270166769830) (lf 3219847)) (node (lf 3959644171) (lf 113813078204559) (lf 62129722695729) (lf 14362632278)) (node (lf 6715398561535624495238) (lf 14832803989) (lf 16779165918) (lf 15369764960))) (node (node (lf 92919001325703) (lf 1396146124410372118) (lf 53332555800609) (lf 3539287)) (node (lf 14161436819) (lf 15638012103) (lf 136904835915977) (lf 9664151568)) (node (lf 157232310468622) (lf 62128917192781) (lf 1085498367919587504) (lf 11677769774)) (node (lf 1044931881915957384) (lf 999917878962176198) (lf 3547567) (lf 136355146301546))) (node (node (lf 13624500363) (lf 172627285393434) (lf 123709890896033) (lf 3408231)) (node (lf 3691175943) (lf 113813212455051) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 15100813465) (lf 132506252353741) (lf 2039929) (lf 136351656640566)) (node (lf 7315234859) (lf 53332287234073) (lf 3178789) (lf 7315234859))) (node (node (lf 3154239499) (lf 1876181) (lf 1876195) (lf 3375473)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 16175177933) (lf 15033171996)) (node (lf 30239724216359) (lf 14363033811) (lf 136905574121688) (lf 117661569302606)) (node (lf 26941189365777) (lf 136904298930377) (lf 3326265) (lf 26941189365777)))) (node (node (node (lf 10134560903) (lf 3959873587) (lf 6241755165) (lf 3408207)) (node (lf 7674566190327676371080) (lf 963883583378350214) (lf 62129454243913) (lf 3408255)) (node (lf 1269906) (lf 8781587041621250719886) (lf 70926084153393) (lf 15704342563)) (node (lf 1384489) (lf 47834326425623) (lf 1729453183464243296) (lf 136354475212896))) (node (node (lf 900812294115631238) (lf 100617260679318) (lf 12986944727638820388896) (lf 3391835)) (node (lf 46731190542357) (lf 15638143177) (lf 132506789159081) (lf 15369109520)) (node (lf 2214830105) (lf 62128917192721) (lf 7852548179) (lf 131953073193006)) (node (lf 58827831877675) (lf 1777753) (lf 3244303) (lf 58827831877675))) (node (node (lf 42333143965709) (lf 1441952) (lf 1013431976714698912) (lf 3539303)) (node (lf 118207768879251) (lf 128656552321162) (lf 9224444023324234498250) (lf 15369175064)) (node (lf 352291) (lf 123709085524113) (lf 66528306077753) (lf 15033172026)) (node (lf 25841409253391) (lf 123709622509781) (lf 3162411) (lf 25841409253391))) (node (node (lf 5301985295) (lf 56630151028807) (lf 1892455) (lf 3424627)) (node (lf 7969714099905612644488) (lf 15906480269) (lf 16175194319) (lf 15704342556)) (node (lf 56628003266567) (lf 1744981) (lf 16846266589) (lf 126457662455886)) (node (lf 11879702697) (lf 8265118743802991411352) (lf 3506491) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eee35e81fd0e69 0x120a3dec3310611 0x12123dfc26104ce 0x9e23e0c15d02c6) (w 0xacc19047c38572 0x1a742e547c5864a 0x1f1e34985e48b97 0x12743cf47c98cb2)) (q (w 0xf6437047cb8f32 0x1e741ec86e48f9b 0x46c09a47cf8f72 0x1f4e1a483208fa3) (w 0x1f363d987cd0f31 0x1d7a348c6930d21 0xfb413c47d58236 0x1f5e24e856687db))) (q (q (w 0x4e43ecc5cb0c95 0x16e434d858e8fb7 0x1f7634e864a8b73 0x192c3efc69d0d35) (w 0x11143f1c58f0fc3 0x1ec419f86c08fcb 0x1fa62d9865a8fcf 0x1c436047eb8912)) (q (w 0x1f7e3ef868e8fdb 0x6bc26447ef8b1e 0x1fce01183228fe3 0xc8c3fac2ef0f85) (w 0x1a6c34e86768fef 0x1fee2c785290ff3 0xd261a4834f04f1 0x7821a7c5b70ba9)))) (q (q (q (w 0x106c38047fd82fa 0x2006352858e8fff 0x17542c785b70d4d 0x179c33d85d08bab) (w 0x201606d87d09007 0x8f2403c27b0645 0x46c09b48098186 0x1fde3fb83249017)) (q (w 0x20363d8818f0ea9 0x1492407c1c303c5 0xeea0fdc1fb0952 0x662254c2b30572) (w 0x138a292c02d052e 0x4da408c1ef00aa 0x32c09c48139006 0x13c429a4815828e))) (q (q (w 0x1fd61c587f4902f 0x118240cc3ef0ae9 0xdc41d3481b86a2 0x1936327864c903b) (w 0x1a8c40fc67b0c45 0x1eb41fd85769043 0x97a411c47908fa 0xd7423048258416)) (q (w 0x18963278624904f 0x16c42f748298bd2 0x20ae3ec84428b63 0x192c31ec69d0c79) (w 0x20be2da85fe905b 0x1734418c6990bf1 0x20be41786449067 0x3a41ac71b001d))))) (q (q (q (q (w 0x16b4308470f8e1e 0x9e241bc5db04d6 0x118421384250696 0xa6418d483988ba) (w 0x1a86350858e9077 0x9e4213834508bd 0x10b441c83f907e6 0x20fe2128278907b)) (q (w 0xf8c1f64841884e 0xfb62d985e687c7 0x47e0908009023d 0x17ca090c34504f1) (w 0x174c11a88438b6a 0x11ec23e858c908b 0x18c63498630908f 0x212e1d288498b9e))) (q (q (w 0x173a316c69d0c59 0x1c2c007484d8b62 0x213e33d86a28e17 0x794428c58f0bce) (w 0x17ae2db85ea90a7 0x1d5a42ac6310c41 0x215e3a587490792 0x15ca2dac5b50ba5)) (q (w 0x20f43a3485987de 0x1c5c0b9485b8e9e 0x181c13547178f16 0x5bc2d685da90bb) (w 0x16bc33e85468b5b 0x176e21585968b5f 0x17b242fc1ff02e5 0x8dc12b88619062)))) (q (q (q (w 0x219610f825690c7 0x1872433c42d0b2d 0x18fa30ec64b0d3a 0x18be317869d8d32) (w 0xd5c22d4869881e 0x154c25d884104f2 0xc8a435c5730aea 0xa44191486d8532)) (q (w 0x21c61b8840e90df 0xd441ae877d1081 0x21d640f85d090e7 0x16743cf4877861a) (w 0x166c3ab48798b32 0x1e5c0b9487b8e96 0x1fa4319471b8e36 0x17be3e385ee8c67))) (q (q (w 0x1e5e2ba81b302e5 0x8ea3e3c3e70ae9 0x1e5c43ec16502d2 0x97c2ab83fb1046) (w 0xe5c060479782ae 0x1cc443b8138872f 0x16cc2e881389047 0x15404445e78bce)) (q (w 0x4e243fc3230636 0x2b41cb48819096 0x217e43e885e9107 0x3a43ec49d090d) (w 0x1c4c00748858e0e 0x221e233879a8e27 0x22263cc859b0f65 0x662445c5e703c9)))))) (q (q (q (q (q (w 0x7fc0f8419982ca 0x43437e488d830e 0x193c352488f8eca 0x4e22e9c5d30d4b) (w 0x166c3dc48918baa 0x15c2449c8790f3a 0x14ea44ac47908fa 0x19e244bc2b9057e)) (q (w 0xf243a045b38b66 0x9cc1b346798e66 0x70c12c436784de 0x226e349867e9133) (w 0x227e2a2889d8bf6 0x14da450c2ef05bd 0x1a3c2b548a389d2 0x17be2f781e6914b))) (q (q (w 0x175c453c6950b41 0x714454c16f0002 0x1a6433e41c5837a 0x168c2d080009157) (w 0x168e15982a28b43 0x952456c8310cad 0x168c19048af843e 0x1a642f145a3864a)) (q (w 0x8ca2fcc5f91163 0x70c3a048b3843e 0xd3413c48b58ed6 0x16de2db8600916f) (w 0x11ae0b5847708d5 0x8c2300c4f109c1 0x87c2a4486190c2 0x19f6458867c9173)))) (q (q (q (w 0x17f445dc67b0cd1 0x22fe0d581ee917b 0x135a460c5550b19 0x22f412c48c38386) (w 0x1992462c4d7117b 0x23262f688c78d32 0x199a298c53109f1 0x134c333c67f0d26)) (q (w 0x16dc12a467f8a86 0x199645886649197 0x116a30cc6950c31 0x84c11e48b186a2) (w 0x1434284819c919b 0xee415a82a0919f 0x1a4c32c48d1877a 0x142414c83248cb3))) (q (q (w 0x20ee284883a91a7 0xeea46ac39304f1 0x6cc26347f58fea 0x9e246bc5350a72) (w 0x165a46cc3df07ca 0xa6c1de48db89fe 0x237e1fb827891bb 0x11aa121c2130485)) (q (w 0x9e2470c4e50a06 0x126c2ba48e3871a 0x239e1c6837a91cb 0x482474c1b30ae9) (w 0xd4418d41218696 0x1b3400748eb89fe 0x23b60fa825e8d9b 0x9ac00088a70c0d))))) (q (q (q (q (w 0x2ec019802f0c0f 0x52c07a80f7017e 0x85410e88a8914f 0xee41c6845c842b) (w 0x23be1ae8278843b 0x1172478c38b06f5 0x1632479c46105ee 0x164413c839509f2)) (q (w 0x20de41b816e91eb 0x117247bc21f0e8d 0x163247cc45f0572 0x14ac13c88fb872a) (w 0x1bd2295c59106ae 0x13042b748fd8222 0x5c401d827891ff 0x240619f84448077))) (q (q (w 0x240e39580710d69 0x241609a87d90881 0x1732483c0cd0269 0x20cc09b49098d32) (w 0x5641ac845e9217 0x163c3ef8568921b 0x1f7e3f184408ad3 0x10343f1c69d0d3d)) (q (w 0x93407b490f8b1e 0xb3430340318062 0x20cc12c424d858e 0x244e08689071223) (w 0x8cc48ac84d0271 0x13641288548922f 0x2466105853684a3 0x18fa475c42d11d5)))) (q (q (q (w 0x1644460463f9212 0xdcc1b586069183 0xfe41f9827886d7 0x237e1f888de86e7) (w 0x1042477c35711dd 0x190a484c2cb021e 0x136420686690cf6 0x1f6422246698596)) (q (w 0x246e0398333026e 0x1b2248ec10d0269 0xef248fc6ad0282 0x7ca490c42f0532) (w 0x21fa45fc50d117e 0x4da491c323004a 0x1fc2e9c58f0ba6 0x150c3278682924b))) (q (q (w 0x180c30d49278c8a 0x186e00082d30b56 0x18d2494c4f509bd 0x213411948439086) (w 0x1cfa495c135109b 0x4e2496c59909e2 0x1f7a497c3a31092 0x212c09a49318836)) (q (w 0x1112499c0db1097 0x82412f4935865a 0x24e60d58198926f 0x18d249dc1470d9d) (w 0xe94352c58f0d4a 0x1a7e34f858e927b 0x90249fc41b0dd9 0x18441354941831a))))))) (q (q (q (q (q (q (w 0x163c427865a8c23 0x196e39f849d0906 0x10f241ec1571079 0x18d234dc69b0fba) (w 0x36c49e46358c9e 0x213e2db86a68fbb 0x17d249ec58f04b6 0x8cc35385f58c0a)) (q (w 0x34412586058b1e 0xedc01583b89287 0xc84013831a8057 0x251e2fa8236928b) (w 0x252601582a1076d 0x251618d89450545 0x165421782a3063d 0x25361f3845a9297))) (q (q (w 0x6623f7c7ef0fad 0x253e11d823d0052 0x4d24a8c1490d65 0xe3c2b9495381b6) (w 0x1fe63fc858e92ab 0x97a4abc49d0905 0x18c41d14959841e 0x257605a823c92b7)) (q (w 0x124a4afc4b90ae9 0x9aa4b0c4b9031e 0xb414f460b8c16 0x12624b1c4910926) (w 0x15ba3f8c4910fe2 0x37c49d49658962 0x1312383c707001e 0x3343674967835e)))) (q (q (q (w 0x25ae08d841092d3 0xedc1de80e50805 0x183e307826a92db 0x120c24481a5095d) (w 0x25c61f3894892df 0x1bb234dc69b0b1d 0x83c3594973821e 0x19124bbc14912eb)) (q (w 0x213c2c746458c9e 0x213e3f7873e8c9f 0x1cea32dc65b0e75 0x15c16e484f909e) (w 0x95a4bcc4e109be 0x255c39f464f8c9e 0x1f84221497b8e76 0x1f8c20747e18b1e))) (q (q (w 0xa0c18447e38b1e 0x22c621688b092fb 0x163a4bfc299076d 0x1cc09b48219042) (w 0xc324c1c10f1303 0xeec311898584f6 0x224435180c30cf6 0x4da311c0730b1e)) (q (w 0x1aca4c3c07310ee 0x2bc060498980e6 0x8960b482249317 0x6720cbc165032d) (w 0x11f42aa419d82ca 0x11b60b5846c8aab 0x7420e7c167039d 0x59c0e941d182ce))))) (q (q (q (q (w 0x66e0b2819a83a7 0x130a27cc47b09f1 0x11e426244c388f2 0x132623c84c8898b) (w 0x20ea263c479098d 0x594467483b885e 0x2536215894c919f 0x1f5a292c1650a49)) (q (w 0x11c425547d78b32 0xa3e130828e8957 0x72a169c26305a5 0x11c425641cb82be) (w 0x12be23884ae895b 0x60a2a8c4750aa1 0x11cc277418382ba 0x7260af81c889df))) (q (q (w 0xa320c2c15d0309 0x984145428d84c2 0x11a60b184688517 0x14c246ec42f11b9) (w 0x3844a0453188f6 0x7ee2cc81fa81c3 0x240241cc42d1071 0x98c30d49018b3a)) (q (w 0x7160af81c48c37 0x14aa126c2630499 0x9941b5452b88a6 0x21ae44a886a86d7) (w 0x22d4c5a90001 0x169400045ab8b56 0x62d380008b4b 0x13a00ec5bb0039)))) (q (q (q (w 0x170c055404f8b7a 0x2ae2e280aa8b4f 0x5ba2ddc5d702dd 0x1824135416f8bb2) (w 0x9ae306826a8b7b 0x163a2e1c6a70b1d 0x1aa42cf458f8d46 0x167e355859e8b8b)) (q (w 0x169a2e4c6990b91 0x1a4c2e345a78d32 0x76349801c8b8f 0x1702055c6930155) (w 0x19ec02745c18cf6 0x175e34a8612809f 0x16922ecc6950bbd 0x1a5c2de45a58d2e))) (q (q (w 0x634680008b7b 0x9aa2efc68d0c15 0x1924315426b8cea 0x16a632485a88c13) (w 0x17da305c6490c1d 0x180c2d545f78c06 0x5960b2800e8b57 0x3a0b5c16b001d)) (q (w 0x5a4007416782ce 0x180e38e800e82d3 0x3a306c725001d 0x1ca4007460f8dd6) (w 0x18ae390800e8c27 0x5ca007c6b1001d 0x2c0b94007800e 0x3600681728017)))))) (q (q (q (q (q (w 0x5ce237826708d1 0x14c2234c47708d9 0xd74295446d85f2 0x14c609f89128a57) (w 0x120a324c1491235 0xbc422d46338c66 0x8fe11f872a8ceb 0xc3a33dc27b0635)) (q (w 0x207c20983a70262 0x1a842c7869d0c62 0xb2c4be468d8d3e 0x187e34e861e8d27) (w 0x95a34ac83104ad 0x1c0b446978222 0xbf429c46998016 0x128c25288368d47))) (q (q (w 0x129631f81368947 0x1a542e646a780e6 0x1aa642a830e8d2b 0x235a355c10f12a5) (w 0x21d409b46b189ee 0x43c38ec30f0dd7 0x56435986ed00e6 0x14242cb4721827a)) (q (w 0x1ca627e85968e4b 0xc6c489c05505bd 0x4740e4491b8646 0x182c42e85e10b42) (w 0xa1413e81d705da 0x13642068413008a 0x1914185830909a6 0x163c400881f1176)))) (q (q (q (w 0xb2c382872f0e6e 0x36406a85aa823b 0x129c41b42ed8272 0x250634e869e894f) (w 0xc9c1b089890615 0xde605a837892fb 0x2212485c90b04b1 0x2626005800d000e)) (q (w 0x1cc375c6eb0615 0x1baa4c7c973131b 0x241a4c8c073066a 0x1b3c3768993821e) (w 0x26424cac13d02ae 0xf3c4ad4997828a 0x3a4442495b8b9e 0x1754483499981ce))) (q (q (w 0x20042da81349337 0x1bc143830c933b 0x267e1ba824c80df 0x165a4d0c0cb1339) (w 0x43c3f149a38a06 0x269e39989a586e2 0x266a4d4c3930ae5 0x19724d5c6cf021e)) (q (w 0xa0c241840d0c8a 0x18fc207465d8596 0x55c367810f120e 0x1ce441f49ad827a) (w 0xc1518322907f 0x165a4d7c2df00aa 0x5544d549b18a0a 0x1bb44d8813d06ca))))) (q (q (q (q (w 0x26ae41f845b08ba 0xe823f1c3710fc5 0x364183824d079a 0x16d44ce813701aa) (w 0x1a7420988010c6a 0x23b429343cd8d3e 0x6e427184e91367 0x104c162872d04b2)) (q (w 0x1a7c33b88310d3a 0x118c19389730b72 0x212409949b586e2 0x1bb408783cc8267) (w 0x1cc44da813d136f 0x1cdc4d58595085a 0x1ce413c837f0e0a 0xdc439f8741107e))) (q (q (w 0x116c0ac83649357 0x26d641f842b08ba 0x2672495c21f1255 0x26c44da49b98186) (w 0x26ae4d587330856 0x9ec4ddc7f10e75 0xb2c08e868d08ce 0xc9c399873106e2)) (q (w 0x118c2ca842b085a 0x1ce413c837f08ba 0x26ac234873d107e 0x20042da8994823b) (w 0x26f606183ba9357 0x43c2cb8135062a 0x26d422d813d0dda 0x16d441f89ab0e66)))) (q (q (q (w 0x26da4d5c11d1002 0x10b4399873106e2 0x47409e89ab0856 0x9e41bf87050e6e) (w 0x256a08ec7410e72 0x1b3c1b88995019a 0x84c404495b82ae 0x200431a83a29013)) (q (w 0x1b3c1df89ab819a 0x1ccc1b883f3136b 0x1ce413c89b787be 0x3341d1411d823a) (w 0xa1413e824c937f 0x1bb40a083cc9383 0xdfc382873712e6 0x1ccc1b8873904f2))) (q (q (w 0x182c33149c38e62 0xd844e186b28cc7 0x117423188b10856 0x270e08e8741107e) (w 0x270a4e2c8ab0a85 0x270e39c8279136e 0x174a4e3c4f112f1 0x1bb403989c9821e)) (q (w 0x116c1b086b3027a 0x1cc44ad87330856 0x1cca4e5c83f1162 0x272c1ef89cd92b6) (w 0x1ce413c811d1386 0x154442411d8e82 0xe9403388069387 0x9ec14189ba900f)))))))) (q (q (q (q (q (q (q (w 0x119c39d49bb8e72 0x174440f897c9397 0x17544c0497d9302 0xd844be86b2939f) (w 0x2746193845e92fb 0x97a4e9c145120d 0x256c22e49d58366 0x188c35949d78b26)) (q (w 0xc9c22e813d02b2 0x275c399859308b6 0x1cc441f8741023a 0xa644e5897a93b3) (w 0x196406183bb04f6 0x15e439e86a1133a 0x4f42c986ed021e 0x275c39989d91162))) (q (q (w 0x20fc2c9845d0e82 0x4344c0411d823a 0x25ee23289ba907f 0x1ce413c89b70239) (w 0x97c0fa8528823b 0x84412f455f8abe 0x1a3c2af856a8423 0x157e34785670cee)) (q (w 0x15d24dbc53304bd 0x1fe429149cb8962 0xdc439947f989d2 0x26c621689b093af) (w 0x22424ecc5530ae5 0x185c14649db819a 0x13e42c649dd8b56 0xfc61f889d893bf)))) (q (q (q (w 0x47608e873904f2 0x16324f0c7391081 0x25ec18649e38a96 0x200444d86250a86) (w 0x1acc03989e30d42 0xc9c1ac82f906ae 0x1ccc1b889e108c6 0x23cc2c985950856)) (q (w 0x25724bdc731023a 0x260c359495d816e 0x170c0ac834f1307 0x103a4f0c6ed027a) (w 0x1a7c1e6869d083a 0x1cc21e6c6ed021e 0x19024bdc97b13c2 0x249c20649e19136))) (q (q (w 0x2796165890e924f 0x165431889bb0741 0xbe4234845f0d42 0x47421384f509ee) (w 0x15562aa858c9377 0x10ac39983711375 0x47421382f908be 0x1cec24e855e9377)) (q (w 0x1894184827b0fe2 0xb2c39f88010b72 0x1cf4234832706ae 0x15542c9857908be) (w 0x9cc39c89bb1182 0x1cc408e84270e82 0x13ba4ddc97b077e 0x279e26c84d303ae))))) (q (q (q (q (w 0x10f24c4c7391311 0xcc4400864d127e 0x27ae39889e98e7e 0xa3a4f6c93f0e69) (w 0xcc418587bd002e 0x11403e8606851f 0x9ec184830f065a 0x14fc2b3849b0922)) (q (w 0x13f44b9841306ea 0x134c26b84670e76 0x1c14397873709d2 0x27be26584690596) (w 0x1a6a4f8c4f10e7a 0x6a4255469b8662 0x119c29f85690ace 0x19c44f386a10d22))) (q (q (w 0xdb42de85df0cc2 0x1a7c46382cb13ca 0x13ec4bb85388957 0xca4255873d09e2) (w 0x193421e8327065a 0x1cbc39b88010fbe 0x27b43a0869b0e7e 0x185a29fc7310e6a)) (q (w 0x1242b4c0170b56 0x1ef4185828f06ea 0xb2c4f284d70822 0x189434f88c70d3a) (w 0x15a24f9c3311002 0xc2c14783750086 0xcc420684110f7a 0xc3400c813a851f)))) (q (q (q (w 0xdd4205824d00fa 0x182c32981730a86 0x12744f9828f058e 0x1cbc39b85230aba) (w 0xf441e483d50e0a 0x1a8444d85c3069e 0x2004312869f0d3a 0xa3e19885b90cee)) (q (w 0x110c2b4c1430dd9 0x27ce400864d0662 0x1cf416589730821 0x25d429c49f589e2) (w 0x110c4bac3270666 0x1cf41b489e493ef 0x165427e84fb1292 0x1cfc4fa856913ee))) (q (q (w 0x1a7c34e873113e6 0x19e449f88010c9a 0xc2c096844293eb 0x1a74312864d0822) (w 0x27de165869f1002 0x14fe39a89f50a7d 0x27aa339c5ad0ce5 0x27ba4f5c735077e)) (q (w 0x1a44463843d0652 0x1a7c31286450c9a 0x1cf41bf88010d42 0x1ce427b84f104f2) (w 0x14e24f7c741077e 0x1acc39e84fb041e 0xcb419483330956 0x2004326843d064e)))))) (q (q (q (q (q (w 0x27d6288872f0e6e 0x27d247dc39311f5 0xefc3a0873513de 0x27be29f89eb0e62) (w 0x191434888c713e1 0x2004350869f0c4a 0x27e647d855493e3 0x105c1df874113e2)) (q (w 0x27ac4f784150832 0x14fe39887350a7e 0x181a128c2510825 0x71c128836d06ea) (w 0x9fc29184d909d6 0x1fc439d849d08ce 0x1ef4185827b002e 0x1cdc39c873f0662))) (q (q (w 0xb2c3a087050e5e 0x9ec4ba830884a3 0x46c2094975876e 0xb2c4ba836913d7) (w 0x2004312869f0d3a 0x1ccc1b889ea92eb 0x9442c0897493df 0x2004312858f0b66)) (q (w 0x1644234889b118e 0x1a8434f869d13de 0x1cb42bc873d0596 0xca425549758b26) (w 0x24fc255c43d065a 0x9442888975077e 0x231c312864d0b66 0x20042c7889b0d3a)))) (q (q (q (w 0x11a439686a10d3e 0x14fc2c885790e7a 0x1d0439a872f0e6e 0x10cc18182518e62) (w 0x9ec1b483b68a7f 0x27be214855492eb 0x9b4219873d0af2 0x14fc4fb84e904de)) (q (w 0x1d0434d828f0662 0x2d41bd428f927e 0x27ba29fc3bb076e 0x15e4278826d04de) (w 0x1cfc181843304a2 0x12cc248469b8e7a 0x279a4f7c29709fa 0x9444f7873b08ce))) (q (q (w 0x11a434f88c70e7e 0x19c416583030996 0x1a6c4fb83290bbe 0x1cdc33c83d507a2) (w 0x1d0414784330e5e 0x1a6e27889f484a3 0x94434d84ab0e79 0x1cbc39b88010c9a)) (q (w 0x946147873f0e82 0xa4147c0e5032d 0x1a6e0a686ec8957 0x14d2128c93f04a1) (w 0x14da4f3c2b70566 0x14ea4f7c5390576 0x13ec40b49f1841e 0x1c1c071893a902f))))) (q (q (q (q (w 0x24ee06181348e0f 0x27d6241827b0775 0x124a4fbc98b0205 0xeea4fdc499056e) (w 0xafc40b429d853a 0x37c44249fd8572 0x23bc22f40df81c6 0x27ae16589ea81c7)) (q (w 0x27fe34f869d06e2 0x25ee4dd844f12f5 0x41a500c2830741 0x1172441c1051106) (w 0x280e21580e307be 0x281613782b30a7d 0x281e13782970a7d 0x1bb2504ca0508c1))) (q (q (w 0x26ea4c1c1591306 0xf9450449bb91f2 0x210437689a50e66 0xc0c39c89bb082a) (w 0x260a4ddc2510e6a 0x94439a88010b6a 0x11aa4c1c9bb027a 0x13ec40b89790966)) (q (w 0x12424ddc57909e2 0xa0c231873b057e 0x2794346841504f6 0x26ec39e84690596) (w 0x25ec136859506ba 0x10ac39983710606 0x1a3612887351306 0xe8a4d9c3271365)))) (q (q (q (w 0x25a61df83f912d2 0x155423184e91365 0x25cc20749b384de 0x16cc4b489b3082a) (w 0x20042c786350c8a 0x25ec2c9868d0e7e 0x10ac39983710606 0x1a3612887351306)) (q (w 0xf324b4c9bb0e79 0x1ccc1b8868d027a 0x1c1439b89830856 0x94612887350e82) (w 0x41408380ad0181 0x41e2a58570815b 0x65a1e6c6630959 0x12b62498491005a))) (q (q (w 0xa5e14b83eb0775 0x137a346c3bf0ae5 0xf8413c44f389e6 0xad44b143eb87d6) (w 0xfd413c497b8922 0xbdc3e143f587fa 0x24644c447c38726 0x140c27884b11307)) (q (w 0xac40d383cc9367 0x15d21e6c5230a4e 0x17640e44a098576 0x226c2a145d98b76) (w 0x257c4c44a0b8d42 0x268e2bc89a2941b 0x15d2507c93f13e5 0x1cfa508c989097a))))))) (q (q (q (q (q (q (w 0x1cd44f68a1113e6 0x9cc08e49ed84a2 0x283412849f384de 0x84c117823e941b) (w 0x5d4061854b0a8e 0x126c24383710ae6 0x196444d83a70aea 0xa0c40086a10c6a)) (q (w 0x9441b88a0d0e76 0x23cc09e8622847f 0xc9c1ac86b30856 0xadc08e8841129a) (w 0x27cc215853f0e72 0x94411f873313da 0x188e4778816847f 0x8fe11f857504a1))) (q (q (w 0xa0c399842b0a7d 0x239424149ed84f6 0x267e1b6899e941b 0x27a2508c5790b2d) (w 0x94411f83bf0962 0x283c4d9873e9427 0x25844c449b384a2 0x27a627e89e892c3)) (q (w 0x8fc1df825112c2 0x1cfc193853a92c3 0x9ec0d587bd0612 0x27a42488493095a) (w 0x11a4400862512c2 0x284c11f83bf1346 0xb2c4d1873c8f7b 0xebc24847bd8f7a)))) (q (q (q (w 0x16544d9846912f6 0x8fc1818a130f7a 0x1a6c22043af8e6a 0x1ef61b88a008d37) (w 0x192c39a893f0d35 0x1ccc1f786cf0b72 0x1cec40086350f7a 0x8fc12883bf075e)) (q (w 0x192c34d8734875f 0x1a6e1f786cf0b72 0x1ccc1b883fb1369 0x8fc12883af07ce) (w 0x1b3c1b889aa847f 0x9461f383fb0e66 0x19ea1d7c0cb0269 0x4ac207467b858a))) (q (q (w 0x258631a86450746 0x25ee28482990921 0x26ae18d82b51289 0x1a6a4d9c5051421) (w 0x25843ef469b877e 0x1ccc4b0c3711002 0x1a6e1df87350d36 0x186c30b82690519)) (q (w 0x6402580a50b56 0xe8c1d0840d081e 0x9a62338482814b 0x20ec30dc27b0e76) (w 0x9ec13449b58636 0x25fc30d83b684d3 0x46c207461b86d2 0xeea500c36913d3))))) (q (q (q (q (w 0x9e23f9c29b0fe6 0x186c2064a0f93b2 0x239430dc9b5058a 0x8fc3988a110e7a) (w 0x1a8432c88010c8a 0x14fc13d8a0c936b 0x1cf439d846713b2 0x19644da85050a12)) (q (w 0x26d611f87310d42 0xdfc2eb863907b9 0x9ec154853f0516 0xf7624284830036) (w 0xa6431cc9d90a7d 0x9e41888928941b 0x27642bc8a050a7e 0xc4639c8a0d08d6))) (q (q (w 0x12e41dd84ab0931 0xf72255c29912f6 0x1cec23388e50732 0xc4439e84690956) (w 0x1cc40a386cf0aae 0xc4418a86388623 0x192c32c843d0886 0x26d419385b90d42)) (q (w 0x1cd434d823f0e62 0x217430c82d28623 0x9ec09583a685a7 0x11ac26f412b8636) (w 0x4ac03382ec862b 0x1cc4382872f0642 0xa24241412b847e 0x2a42b785a10936)))) (q (q (q (w 0x119c2a185490a96 0x152411385508153 0x154c13c43dd8a86 0xd1c4b2834d0957) (w 0xf7426683cd0e7e 0x4ac19380a90e76 0x2174308826b0d0e 0x1ce4508873d0592)) (q (w 0x1cc4382872f0e6e 0xf041e38557047e 0x18d42da85b90cee 0x2584350889b0cb2) (w 0x1034207804b058a 0x4ae1b888010c8a 0x1cec16480a910b9 0x4ac28285090e7a))) (q (q (w 0x226c206840f0096 0xf1c1e086450cb2 0x1cdc4b088010d42 0x8fc39887050e5e) (w 0x1cd4188873306e2 0x8842d540a98d36 0x185c2a4872b0082 0xa2c1b480e50e0e)) (q (w 0xaa400d83b70776 0x1cbc241848504f6 0xc8a095c7330e0a 0xa6441d87f31386) (w 0x4dc08582ec8623 0xe8400c828c879b 0x2d41dd44cd8746 0xc464bf82990622)))))) (q (q (q (q (q (w 0x258230bc11b0275 0x155230cc7330cf2 0x18e62bc827909ea 0x1cc2052c3710149) (w 0x14fa34dc23f1366 0x258613789298522 0xc56162847f0629 0xf641dd80df0d9d)) (q (w 0xb5427940df877e 0x2dc11e44f38a0a 0x65c139899912da 0x15401282df110a) (w 0xc4441d8323057e 0xa6424c81af0152 0x1a6c234897b0a12 0x97a188c23f0e62))) (q (q (w 0x1ce44bf83e302b6 0x8fc398872d1402 0x1cd421e864b0c7a 0xd1c1aa8533064e) (w 0x2a428482990fe2 0x11a44bd83110576 0x1ce411f87310d36 0x1b3c001828e8623)) (q (w 0xefc1ec80df0776 0x25ec24c81af0622 0x2a43a087350532 0x1cc4284869b08d2) (w 0x2a439a8619047e 0x6c30a828a81bf 0xcdc2a684850b7a 0x196c427849d0676)))) (q (q (q (w 0x8fc39787370e7e 0xa3e35086590e76 0x103438383690779 0xc6c19182c500aa) (w 0x126c4bb853a8623 0x1cec188827b0906 0x10f4147831189fe 0x119c11f87310fbe)) (q (w 0x200432285b90c96 0x1d0439d86a10cb2 0x25cc49d428f8732 0x127413d812b0776) (w 0x119c11f873f0cb6 0x226c32c88010b6a 0xefc1cc873b0d42 0xee2383c3d90d9e))) (q (q (w 0x134c1b4840b1276 0x235c2ae84e90a86 0x1c1c27f83110c36 0x1ce414783bf12c2) (w 0x16d4233823f0e62 0x226c32c88010c8a 0x1cec34f88c70d42 0xd544a8428f8e82)) (q (w 0x1b3c095849d0e7e 0x10f422183bf07b2 0x1cc41cc828f064e 0x16e43258467047e) (w 0x1cec350889b0cb2 0x4ae39e86190e82 0x4aa147c5bd0c29 0x2a439a869b01be))))) (q (q (q (q (w 0x37e06d81388153 0xdc405283150819 0x29631e862d0996 0x2352095c025032d) (w 0xb543e9431185e2 0x10f61a388b6862b 0x13c44fe88fb04f1 0x20ec48983228abb)) (q (w 0x12d448c46198532 0x104431f813a8c37 0xbc4471462d8236 0xb8c08c82d28c7b) (w 0x110c4a0840d081e 0xf1c1e085b90c96 0x1cbc39b84cb0fbe 0xe9a34dc371047e))) (q (q (w 0xbb42d58131002e 0xcdc16881150c22 0x1914221840d081e 0xf0432585b50c6a) (w 0x1f7c2dc8801078e 0x1c1439787370e7a 0x1ccc34d873f06e2 0x1104052864a8d37)) (q (w 0x11ac2798a0e814b 0xc9c40b84b10976 0x1ce42dc864b0886 0xefc33c823f0e62) (w 0x1c1439784f1014a 0x1a22052c733047e 0x10341ee82c90c16 0x200434f86451156)))) (q (q (q (w 0xf044e5873b08ce 0xefc1e48679078e 0x1a6c052873d0fbe 0x164c397873706e2) (w 0x1cc421787330b2a 0x15a40548735047e 0x2d44bf40a58e6a 0x2a614c842f0776)) (q (w 0xb2624882bf0fe1 0x292279c6350d05 0x1552052c735127e 0x65a2b4c27309ee) (w 0xdc41d146798356 0xa644eb84128d07 0x1a6e1908323058a 0x24ba1d0c3710741))) (q (q (w 0xe9a382c0cd06e2 0x1c1e1b8840d0c5e 0x26624c80991245 0x962397c3711359) (w 0x9440524737905e 0x210431c4251877e 0x117c09e87048c73 0x1ccc1fc86cf077e)) (q (w 0xad4191806707ca 0x2944f98121085a 0x1f4e39c823f0e62 0xb143e98415121d) (w 0xad4399831b06e2 0x484216863907ca 0x1ce411f873113e6 0x196a3e9c251014a))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c13d873b08ce 0x27cc090842d0646 0x1ce411f8731014a 0x1bb4087813700ce) (w 0x10b4420845f027a 0x8fc39889f30242 0x170c1a780a50e72 0x9443a088010c8a)) (q (w 0x9b415a891a8d37 0x10b43e9873d0d36 0x1cc405289f30242 0xc7234dc739047e) (w 0xbcc4b9813700ce 0x210422f88c1027a 0x27cc090842d023a 0x29439c823f0e62))) (q (q (w 0x8ea3e9c5c3069e 0x1524395884f8426 0x1ccc36783710496 0x5d43e983e507f2) (w 0x196c242856b04f6 0x226c3488467093a 0x1a8439e873b0cb2 0x1d0434d85050a12)) (q (w 0x8fc398873f04a2 0x2622128c3bf014a 0x13dc29c85350366 0x1ce44f9812111be) (w 0x8fc39884ff014a 0xa6404c83228ad7 0x27cc0908539085a 0x235c4e684ff0e72)))) (q (q (q (w 0x18e427b845f08d2 0x484216811d1082 0x13fc052873913e6 0x15ac3a0823f0e62) (w 0xad44fe891a8133 0x13fc04c811d84da 0x27cc090842d04a2 0x1ce411f8731014a)) (q (w 0x10544b089a68133 0x26422d86ed1082 0x10b439c89f30242 0x266052823f0e62) (w 0x2622052c25d0a71 0x82c4c4423f897a 0x8fc2b5c53b04a3 0x1cfc32dc59b0e82))) (q (q (w 0xe542b8469b8b3a 0x8fc4c184f704f2 0x166c3a087390572 0xe5634d859d0e7e) (w 0x8fc4c185870aed 0x1cfc2cd8741072a 0x15c21cac7350b3a 0x20b421f469b8b0e)) (q (w 0x1cb4088841b0822 0xefc12f813d0dda 0x1a6c29e8575064e 0x1cf4165823f04a2) (w 0x1d0439f839509f6 0x1cc439a859b0b3a 0x1acc087899684a3 0x55c0ac86cf0dda))))) (q (q (q (q (w 0x117c1fb88408e57 0x13d42c647d388c2 0x15e446f856d08aa 0x20b64f6873a8adb) (w 0x1cac1658a110e79 0x1cc439c87d3110b 0x2642cc874104a2 0x23564ea8988916f)) (q (w 0x1cec3de88550d25 0x15e439e846912c6 0x1c12349c7330e62 0x1a4c2cb490f80e6) (w 0xae41f3845911aa 0x1172489c327077e 0x1cc439c8841110a 0x1cfc2cc87411226))) (q (q (w 0x1cac22e48858132 0x15bc39e857b0596 0x2642cc87410af2 0x245e06589168af7) (w 0x221415d857b0b2d 0x16643a088b71226 0x26412887310e7e 0x1ef423386328af7)) (q (w 0x15b439d873d0506 0x1ccc29a849b0962 0xefc46f83e709ee 0x16142b7456d8e72) (w 0x116c42084bb0a6a 0x1cc439c87d30ada 0x13dc05244bb84a2 0x117c4ad873311b2)))) (q (q (q (w 0x1d0439c82bf1082 0x24244b440a58ad6 0x43c4c085cd0d3a 0x210421386ed0d66) (w 0x116c09e8159082a 0x1ce425d80a508c2 0x15ec04c82510e62 0xb2c0a5898e814b)) (q (w 0x1a4c2ae873d0dda 0xf7c1f986cf136e 0xc9c39883bf08b2 0x1acc39c88ef06ae) (w 0x263a1aec35d06c2 0x16342bc873d0596 0x1acc19387310a5a 0x109422e813d06c2))) (q (q (w 0x12ee39c88ef0aa6 0x15ba296c6250cd5 0x1ce447785530976 0x262425a846a8977) (w 0x24b42bc89791306 0x43c4be82cb0e7a 0x4f425d87410dda 0xd5c212835d08ba)) (q (w 0x1ce42bd80a511de 0x29604c82510e62 0x4f40ac890f0d65 0xf9c1fd87330d9e) (w 0xd761df87390fa6 0xa0c399856911b1 0x1cfc39c845f0e42 0x157604c87410b32)))))) (q (q (q (q (q (w 0xdc432e8559124d 0xf9439982cb08ce 0xb2c2ae84151082 0x13f427d873b0e7a) (w 0xd743a085990e7e 0x94405285910e72 0x261a1aec7310132 0xcd4087873b13da)) (q (w 0x56439e86b30a06 0x118409e872b0596 0xd7422d86ed084a 0x1cc404c8251014a) (w 0x1574435873e8abb 0x157604c825106ba 0x129608784a51211 0x13ec359873d00e6))) (q (q (w 0x1d042cc873f02b2 0x4f420a86ed0aba 0x1cc41ae846108b6 0xd76052809904a2) (w 0x6e42aec5b704b1 0x11ac3de84e50c6e 0x15b62c885030e76 0x15b439e82cb132d)) (q (w 0x1acc39686ed0222 0xbbc1ac87330d9e 0x237c1f383fb05f2 0x14ac39f85990e82) (w 0x14ae04c8739077e 0x1cf428189d91059 0xb2c359810f130e 0x4f439581590dda)))) (q (q (q (w 0x12ec39f832708ba 0x2941ae87310a56 0x210225dc09904a2 0x14ac39c84bb1412) (w 0x26412880a506ba 0x4f44c744bb8e62 0x109435982cb08ba 0x13ec47783610e7a)) (q (w 0x12ec3a085990e7e 0x2941ae83270a56 0x26439c873104a2 0x9e417e8534814b) (w 0x1cfc27f865a84a3 0x154c2b8435d8b3a 0xd1c1a68279047e 0x166c3a0873906ba))) (q (q (w 0x29404c859d0e7e 0xd7639786ec869b 0x26542e78631137d 0x1ccc367845f06e2) (w 0xf9c1fd8841068a 0x29439c83f711be 0x12ee1df834d0e6a 0x235c14c89230931)) (q (w 0x236431c84f708d2 0x1ce44ad873307be 0xd4422f815909fe 0x1d0405285990e7e) (w 0xd3439a80990976 0x47627f811c8a57 0xd4408e88410a55 0x12ec3a085990e7e))))) (q (q (q (q (w 0x1cd405280990e72 0xd7439944bb869a 0x29425d883912c2 0x1cd439c8841082a) (w 0x1cd425d845b069a 0x87c431435d869a 0x16644ec87408a57 0xd741a8873f0242)) (q (w 0x29439c84bb0132 0x237a052c34d0e6a 0xa0c411434d868a 0x1aca1aec731019a) (w 0x26244b9820913a6 0xe8c31b834f04be 0xfec36780cd06e2 0x10ac399844f077e))) (q (q (w 0x29404c8595072a 0x27e4297825e8977 0x1d042cc873f0ad6 0x111c227844d0976) (w 0x16542c98099072a 0x1a6c4c14395814a 0x12e44c4423f847e 0xcd4039835d0e76)) (q (w 0x55c0ac86cf0d66 0x1ccc2168731027a 0x2642ce87350856 0xe542ba88d5014a) (w 0x11364db846286bb 0x16541ae823f0e7d 0x10ac4e6423f814a 0x8fc3a0859b0e6a)))) (q (q (q (w 0x26221aec0a50132 0xd742268841097e 0x166c39a83950e72 0x8fc3a085990e7e) (w 0x504376435d8132 0xd844b986b312fa 0x1cf4165839508c6 0x16541ae8983125a)) (q (w 0x10b439885990e7e 0x8fc3a0859b0e6a 0x1ccc4ad80a50132 0x1d042cd87350856) (w 0xe560528099047e 0x43c0a086a71211 0x27c4376873d0d66 0xe5420a8449102e))) (q (q (w 0x1cfc216873106ba 0x1d042cd85990e6a 0x2640528595047e 0x296088840e8133) (w 0x8fe01480b502c9 0xeea1aec41b0ddd 0x6e40f74395930a 0xeec1c587f6889b)) (q (w 0x16aa25dc8dd0536 0x16a2297c113022e 0x13ba2b5c1150232 0x2c385456d85d6) (w 0x19e22bdc74f001a 0x7b20f4c02503d2 0x1c2bd4585840a 0x22fc0cd81f28af7))))))) (q (q (q (q (q (q (w 0xe841b888688c67 0x197601681f28cb7 0x2202335c1d303e5 0xe2c1bc4679819a) (w 0xa0c35487bc86f3 0x138417982dc8d27 0x1874185469b89ce 0x15ee3a7857a8c3b)) (q (w 0x1a0a353c35308bd 0x4fc37746a98c6a 0x1c860d7819a8ddb 0x4da395c18b03d9) (w 0x5d40f2472f821e 0x8fc1dd47398bd6 0xbbc1b1473b876e 0x1ef605981688e7b))) (q (q (w 0xc8a411c8a10645 0x5940f947f58fea 0x6bc0cb482d82ce 0x8c20cbc4910932) (w 0x17e412c4869843e 0x1d7c0e1879a90d7 0x218643082569103 0x12622fcc5f904a9)) (q (w 0xa640cb48858532 0x2286112823c832f 0x5e60bf81791151 0x1ada45bc21f0ea5) (w 0x87c2a348d583fa 0x243e44a87ac91bb 0xa3e130828f0515 0x1e82489c5eb03c1)))) (q (q (q (w 0x24b623b847912f6 0xa6446987f51241 0xe2c1d587f68feb 0x99c23788a88757) (w 0xafc15b83ba91a7 0x17e62fc81e6925f 0x9e01280270931 0x95449dc175109d)) (q (w 0x24fe2f585b703c2 0x1f4a4a0c17d0f31 0x5d41214951869a 0x256e15a82a28487) (w 0x16e02d805d1151 0x15124b2c5791361 0xcd44c3496988ce 0x25ce3ad86b712db))) (q (q (w 0x25de03f80710d71 0x22424bec2830619 0x25043a5498380fe 0xcc430e8444930b) (w 0x36c1d1498f8b3a 0x1d6c08686f2932b 0x1da408687009333 0x1ec4141830e934f)) (q (w 0x232c2e149ad8f06 0x1d7c3cb876a9197 0x17824d8c6d30e86 0x1a0e4c1c90b52) (w 0x1c38749b583fe 0xc2a4dbc7630016 0x5940f6461f8c3e 0x270e005800702ce))))) (q (q (q (q (w 0x270a4dbc00d136d 0x14040f649c3801a 0x275e4fd829e939b 0x11a24f6c27b0931) (w 0x125624b84950a06 0x27c6199833f0f05 0x1b22438c69d10e1 0x131a4f9c70307b2)) (q (w 0x23bc29d492f925e 0x282605b822493fb 0x28363af841b0de1 0xc22507c4f10a6d) (w 0xb2c1854a138596 0x285e2818496942b 0xdaa50cc4670ea1 0x9e2163c2cd058e))) (q (q (w 0x7c250dc35906be 0x1ef42ca80230052 0x259a3dec2410476 0x259e2b88573057e) (w 0x74a50ec3310885 0x3fa50fc1f100a6 0x131a510c1530072 0x288e29c853d09fa)) (q (w 0x116a512c89b0a91 0xb2c2084a2791de 0x25c621589709453 0xdec29f80050541) (w 0x28ae0e184d48543 0x792516c4b90925 0x165418f4a2f9052 0x13fc29d431d863a)))) (q (q (q (w 0x119c3f5858e863f 0x1dac1e786d28fd7 0x28ce1b880a49463 0x28d61e483cf0db5) (w 0x28d437383cb0f3d 0x1e1c1ec86d8946b 0x28e60ff825e946f 0x28ee137827306c9)) (q (w 0x1e4a51ec3710825 0x8f251aca35146e 0x252251bc3b91412 0x121251fc3b7056e) (w 0x7b2520c6810fd2 0xe3c1bd405380a6 0x2ce05982249487 0x2842522c2410476))) (q (q (w 0x7344084a478a0e 0x14e02981f0839b 0x20461368373104d 0x29261a8836112ed) (w 0xdc434184f30a91 0x6cc0d781f089e7 0x9b416f87c49497 0xebe09f83ae8f8b)) (q (w 0x29361df85751469 0x15ea527c05100c5 0x12743a84a518412 0x295646c846094a7) (w 0x16aa52bc0cd0da1 0xde252cc61100ee 0x54c49b4379875a 0x186e27e861a94b7)))))) (q (q (q (q (q (w 0x28424bfc42f12fd 0x3434c4a1189f6 0x1cae285872a8d33 0x2212507c4fb141d) (w 0xae450248858a12 0x1fce21787f2940b 0x264a4b0c42f12c1 0xae408e4993827e)) (q (w 0x234e0b188d2823b 0x73250ec59d1439 0x10bc30c41cd8a0e 0xb4e13182d28c33) (w 0x1fd2319c50d0c65 0x57c0e447f5885e 0x65e28481968393 0x1fba4b3c89512cd))) (q (q (w 0x5740bc47ef8b32 0x128e23884a282f3 0x23a2afc5990abd 0x1862046c08d0006) (w 0x14243fa408f8a12 0xea61d483aa8c33 0x12ea1d5c26d1375 0x1d418644bb885e)) (q (w 0x2023fac2830666 0x26da000c0010b7e 0x249439640818ec6 0x1cb623384848b7f) (w 0x1c82275c4eb106d 0x7b2390c02d091a 0x237c2b949b7943e 0x297616586929377)))) (q (q (q (w 0x297e13a847b12f1 0x140cc4a6188ee 0x11ec29b4a63844a 0x6544b34a6588f2) (w 0x168e02b85a294cf 0x27ee24989fb0991 0x1cb2534c18f1489 0x15c0e74a6b82ea)) (q (w 0x2912536c4e109be 0xa041b54a6f8356 0x1af419a87788503 0x28ce20a8a3294e3) (w 0x26d4005800d1059 0x34309482d83fe 0x184e3d680070016 0x1e1a4ebc9d70931))) (q (q (w 0xb2c2094a738d06 0x29de16584d894eb 0x137a17fc2ff00c5 0x8f253cc5390626) (w 0x116429e4a7b81ca 0x29fe1b8854294fb 0x1c005800d02d5 0x340b24a8188ee)) (q (w 0x1042542c00b1507 0x14344334a87858a 0x2a2e20585489513 0x16aa546c50b0b2d) (w 0x16aa547c10b0212 0xcfc2214a918192 0x238647084e29527 0x26a254ac3cf0d05))))) (q (q (q (q (w 0xae42ba49a98aa6 0xfec0764a978576 0x141c2734a9987ce 0x2a76073823c9537) (w 0x220a54fc1950475 0x55c12f845d0362 0x2a8e0ab825e9543 0x2a962c484550aed)) (q (w 0x78a433c50910cd 0x343664aa790d6 0x1b7c00386df0016 0x2c003862a8d9b) (w 0x202a554c7a5001a 0x1c0b34aab8baa 0x1c3894aad801a 0x2abe3be800d0016))) (q (q (w 0x82c280818903d9 0x2664038890a8313 0x13dc1b14ab18eb6 0x1d1a559c5370a76) (w 0xa3a55ac77f02fa 0xaac173839f070a 0x135411b85490a8a 0x226c244848509b2)) (q (w 0x17ec3f488bb0b62 0x87c23382550bfa 0x6340c887470efe 0x1d6c3c0877b02ea) (w 0x2ac435c40118022 0x70c00881b7006a 0x74c0c487310eb6 0x12f41058a0f0f02)))) (q (q (q (w 0x1ae40a58aaf0e26 0x6dc01b80350dae 0x62439881c30022 0x1e04379875b0e26) (w 0x82c25e8a0f03a6 0x187421f4011955e 0x295a01ac0750596 0x199c2a2403781b6)) (q (w 0x18020c4c4671456 0x12c425641918af2 0x151433e81e0873f 0x122418384d8887f) (w 0xfb43f488bb03ce 0x5f40e182550bfa 0x180c5548aaf08ce 0x13f427d84ff1312))) (q (q (w 0x41a258c21f0a02 0x226c24285450936 0x17ec233817d0fd2 0xe7c12a86030bfa) (w 0x87c11581db0386 0x41c2c28988820f 0x20425881911552 0x1c0b28a8102ce)) (q (w 0x155c487800d0016 0x41c11d857a820f 0x1a64006800702ca 0x41e2ab890f0016) (w 0x202c2a2889b0b9d 0x1e3c3ae878d08ce 0x70c08686fe8323 0xe7e418825504ae)))))))) (q (q (q (q (q (q (q (w 0x1d92258c80b0b9a 0x1d9c3ad82cb0d26 0x2e410981910962 0x3ec08f897706ee) (w 0xd6c0ad83ef01f2 0x140454b809904f2 0x186c29e88ef087a 0x161c2a983bf1232)) (q (w 0x5c42b885750a96 0x12f412f813d141e 0x1d7205cc1070416 0x3ee3b3876514ba) (w 0x1ebc3cd87f50f1d 0x207c0f381c30d86 0x3ec40585d107da 0x4f408f80590022))) (q (q (w 0x74439e861b0172 0xfbc1df808d141e 0xbec280809912ee 0x5d429e8a9706c6) (w 0x24642ba80fd036e 0x97c0ad85710b0e 0x4608384bd0416 0x14dc2c383f50aed)) (q (w 0x4427f831f068e 0x82c12f817102b6 0x2312008c107097a 0x106c01a40b98386) (w 0x1bc43af86b70eb6 0xb2c3bc40358ece 0x2a5c1ad827881fb 0x5c42c385530a7a)))) (q (q (q (w 0x15c408384bd0416 0x4608384bd0022 0x15c42ba858714f9 0x82c25e825f0022) (w 0x23241184011820e 0x87c233817d1456 0xb9c1c28662820f 0x151415581a7095e)) (q (w 0x121424484d90a92 0x119c0e1810703c2 0x17c445d87e907da 0x87c11885ed1156) (w 0x29944e1410782fa 0x238c01541918a02 0x36c06586d88057 0x1d0c0e1875286b7))) (q (q (w 0x183c20d8834895f 0x2c0068007097b 0x53c0a686ac8aef 0x940e981ee829b) (w 0x43c37845858006 0x8d2300c11b0be3 0x3343ae461d922a 0x3343a446638da6)) (q (w 0x1d1a333c35b0da2 0x14da33ec753142a 0x51c35e46938b02 0x200c4054713828a) (w 0x2c007473183c6 0x3400386028feb 0x1a4a41ac7a10016 0x5f444546938b22))))) (q (q (q (q (w 0x1adc3b280cb00e2 0x292455348c58da6 0xc2a464c1c30236 0x14d2414c1e31052) (w 0x1c436148c99192 0x232455448e38386 0x16442bc80810b02 0x7d410582050132)) (q (w 0x1c439848c98d26 0x82c464871a8e63 0x244c2e148c98d26 0x1d5c0be87b29227) (w 0x1d6c1998034922b 0x1bc435b814f0866 0x1c40a4880a806b 0x1ad20a7c8010b6a))) (q (q (w 0x5d4109821f0476 0x70c08d81e104b6 0x20c42f5814f0d86 0x83c0fa869f0b86) (w 0x524398414f8b36 0x53c3db86c70386 0x264040820f03ea 0x1a4c10582051192)) (q (w 0xc7a0a7c0110af2 0x1fc187469386aa 0x262608683ae9193 0x11d40d1822902dd) (w 0x29762328a7e94af 0x237253ec07f0ef1 0x152c34648dd86e2 0x11f423c856e8d1b)))) (q (q (q (w 0xa0c16587ae88fb 0x1eba553c30d0616 0x794407875302fa 0x1cde39b84108f5f) (w 0x24ae3a486671255 0x46c558c071026d 0x1cc60e18730956f 0x135249ac3d51269)) (q (w 0x21c0f74ab99176 0x2af601389d69577 0x168255fc07f026d 0xfec2b94117822e) (w 0x28b60c58a2c9583 0x228a2aec55d0b85 0xd4c23048a38936 0x46c3274ac3885a))) (q (q (w 0x252563c21f158b 0x5d411b405b80b6 0x19c22640958186 0x165a226c13704b2) (w 0x287c3954ac98a02 0x16dc2264a1f8316 0x50c37a444d869e 0x964419813a9597)) (q (w 0x1aec0a086f4959b 0x2b4606b85a0959f 0x283a569c34506e5 0x18fc4844ad5896a) (w 0x113622685c295af 0x27360dc81751399 0x29256cc12108b5 0x4343274adb8836)))))) (q (q (q (q (q (w 0x87c3ae4add843e 0xfcc50d4adf8e92 0x193a570c45d08be 0x2b963a48ae3843e) (w 0x2b92573c1ff0e2d 0x1bd408687930b36 0x24aa572c75d0f0e 0x1bd409f875d021a)) (q (w 0x2b9c55186d90496 0x24ae3a4879315ca 0x1132574c34f0fa1 0x16744e787770a1a) (w 0x1e440a986bb0f0e 0x97c3c38acb0022 0x11363ae86f5021a 0x1734565c83110c9))) (q (q (w 0x113436c898915d7 0x4344958ae70e92 0x1f82226c75d0dea 0x21943ae492b8836) (w 0x16d44c44aed8e92 0x4343a48aed0bfe 0x113455186d90dea 0x2192226c75d15ce)) (q (w 0x23fc38b4ae78bfe 0x1e2c42083f70b12 0x2bb624d857091ff 0x9e2577c0d70271) (w 0xbf629c889705fa 0x8c2578c20f0d25 0x45a579c24902ee 0x34c56841178226)))) (q (q (q (w 0x5ec0bb821495a3 0x206a57ac1bb0382 0x70c465481b885a 0x251e4a385c29197) (w 0x151257bc8fd0eb9 0x194c0b781730a9e 0x87c2ce8ac48ca7 0x443c887490eba)) (q (w 0x14e2562c78715ca 0xd84572c4f109f6 0x2bee56885ba95f3 0xbf2353c1590d4d) (w 0x175409d42fd8726 0x16a40be865295fb 0x7040dd8af30462 0x17d406b80d30386))) (q (q (w 0x170c302893d1156 0x82c38b46538d3e 0x8cc3338af39546 0x1e4443285fb0b62) (w 0x1d2408d86530b32 0x1e4c3b787890e2a 0x2bfe1a8853a8ca7 0x2bea329c6530e65)) (q (w 0x24f457e81c10376 0x1fc38a87890ede 0x2bcc3c84afb8eee 0x91c08d8afb0b32) (w 0x92c36c883d0492 0x2b7c329878b0f26 0x113439987490eba 0x210422e4247958a))))) (q (q (q (q (w 0x50450d86ba8493 0x1bd4231813713b2 0x55c3bb88ff00fe 0x194e3c583fb107a) (w 0x194c36c83af0de9 0x1d2443285ff0b6a 0x1ccc3ae82470236 0x952123cac5089a)) (q (w 0x30c3e8444d8386 0x14e02987bc8ca7 0x170a3a4c4670a91 0x19cc27747bd95d2) (w 0x23fe0ba8a448ce7 0xff625b83fd0ae9 0x12de34f88c709b1 0x14a256fc1871489))) (q (q (w 0x1fc40548e591ca 0xce019809695d3 0x90204bc4bf04f1 0x126c1344af38186) (w 0x230e16588c284d3 0x2bee42084490755 0x2bca47fc8ff03c9 0x2102579c13902ea)) (q (w 0x5545704b0186be 0x70c435880e95c3 0x97c104871690d7 0x1f6e3ed84449607) (w 0x1a4a582c27b092d 0x200c0f34693896a 0x6e4583c1391007 0x2c2e038888a9613)))) (q (q (q (w 0x9861308265074d 0x2c3606d884d12a5 0x1a0a438c8710b99 0x21c45f4b0f877e) (w 0x2c4e1fa85729623 0x9e458ac4c10ae9 0x2c660388890962f 0x1aac06f80710d5d)) (q (w 0x11043ec872e9637 0x1f6642b86ef1206 0x27c435c83310d89 0x18941ce830c90af) (w 0xe7640087e51122 0x24124f8c82d1385 0x16242b94905821e 0x2c7e03f8138963b))) (q (q (w 0x1a0a556c00b1559 0x2c8e2e78b218c62 0x9e2592c3bf14e5 0xe6c2074b278982) (w 0x1c4362439b8c8a 0x214e0be88529653 0x2172595c1ab0959 0xe04171807715a2)) (q (w 0xd3c20784110e5e 0x170c3ef869d055a 0x106c4ce869f0fc2 0x1ec52c4b2d821e) (w 0x1cbc1ba838105c6 0xab41a7840f0822 0x1f842e187df0d3a 0x2966087841b0d3e))))))) (q (q (q (q (q (q (w 0x2cbe3dc84f10f6d 0x1e8c3b8871f14b1 0x9ec1d0471f8dfe 0x2cce0d7823a9663) (w 0x1f7c400839b1339 0x241620d89048737 0x267431a84070745 0x138259ac8010fbe)) (q (w 0x16542c98a81155a 0x2ce619887e4966f 0xca421083cd0c21 0x170c3f287df069e) (w 0x2cee0b2823a879b 0x211a59ec0070016 0x164c13a82770852 0x2cfe165871c8853))) (q (q (w 0x2cb43794b4180fe 0x1d1c3b687110ef6 0x4dc20d8ad6965b 0x1c044d387b500fe) (w 0x2d0e20d84a495af 0x108e21184210c21 0xe6a39cc7390481 0x1ef435b4b458236)) (q (w 0x264481807101b6 0x1d8452c86f0968f 0x25f25a4c70d0eb2 0x2372517c17d145e) (w 0x267244ec865113a 0xe6a5a5c9831332 0x1ce25a6c11b0836 0x1ce644885c30186)))) (q (q (q (w 0xe6e378810f0735 0xbb41e683c10c21 0x42c19683290b6a 0x1c342df839d1002) (w 0x26403f87610eb2 0xf36109864e85db 0x1ce22dfc1c31279 0x4342e94b4f80e2)) (q (w 0x1e0c572878096a3 0x11d4238856696a7 0x2b6e1b88ada8acf 0x138c57289ef0e79) (w 0x1cf62ca859309e2 0x29ea5aac5d515d1 0xc9c1854b578426 0x1bbc20d87d896b3))) (q (q (w 0xefc21a88e48fb3 0x1a74171841091cb 0x2d6e20c869f0fc2 0x1fd6003800d0fe9) (w 0x253a5aec11b0e85 0x22541fe84c10d32 0xfd42ba85730956 0x6bc52243fd912a)) (q (w 0x2cf25afc5750957 0x5a459d4b3d8d32 0x2d8e45a87b696c3 0x1a4a428c85103cd) (w 0x17bc11b420d841a 0x193c404813a8bdf 0x79a349c8010b6a 0x70c46588099276))))) (q (q (q (q (w 0x9525b2c5c30bd6 0x11944f648099012 0x165407e84d9061e 0x267c20749ed8ef2) (w 0x165455e4b678822 0x16542c9869a957b 0x1c006860e8d37 0x343064b698016)) (q (w 0x15225b5c00b000e 0x20da5b6c21f06e2 0x20de39187a70ee6 0x2c4a5b7c21f1195) (w 0x2c4e44a858709ea 0x2dc62ca859314d9 0x276458b4b7388d6 0xe8c14083a4962f))) (q (q (w 0x242620d89088503 0x2aa45bac21f0899 0x1d925bbc57b0102 0x25dc33e87af10a6) (w 0x7d4105820910ae 0x1d9c48486f08cfb 0x97c09e8b2d15d2 0x1ebc33e8b768f5f)) (q (w 0x17ac34f869d1062 0x163c40f85c3069e 0x13640e1875e8cfb 0x1e6c3cc80fd08ce) (w 0x26434f88c70cfa 0x1ebe0a186f08cfb 0x215c09b839d1331 0xd3c09e815312ee)))) (q (q (q (w 0x5f4396439d8b86 0x2dde2db844c965b 0x2de616584d90cda 0x87c0e184670f06) (w 0x16743b4859d0eaa 0x167400887b10f6a 0x166c5bc878496f7 0x22d443d821f08ce)) (q (w 0x22243db859b0ed6 0x19f404c859b16f6 0x119c5bc87788cfb 0x1d7c3a5821f0386) (w 0x26433e879b0f32 0x70c2338b788cfb 0x2b1c3b34b79843e 0x2dd43784ac78ea6))) (q (q (w 0x1a7441880991212 0x2dd43ad4b7b8d3e 0x1a7c4188ac716f6 0x24243774b7b8132) (w 0x1a7c34e8b7b0e8e 0x43409b4909958e 0x1d7a5bdc143158f 0x1e6c34f883116ea)) (q (w 0x2426484874b0132 0x2dd63da80110f6d 0x1da408881c30e6d 0x1cda5bec7010ffe) (w 0x1c0c45a81110836 0x2645be80110ed6 0x1e0c008878496fb 0x2dd41658b7c96ff)))))) (q (q (q (q (q (w 0x166c5bf859d0b36 0x27b2484c9090b3a 0x207c45d81e702ea 0x1fc22685fd07da) (w 0x1d7c10f81c30ef2 0x264484879b0e96 0x43c4c8467d8cfa 0x2adc36149098596)) (q (w 0x2adc35c49ed8ece 0x1bfc03f8b7a96fb 0x2a025bdc7670f02 0x1cba5bfc25f0416) (w 0x124a415c41b1056 0x165412f81b30356 0x50c0a486ae9703 0x22d4086890a9707))) (q (q (w 0x2644bb876b0e06 0x1da40e187b4916b 0x97c105871a970b 0x2e2608686fa970f) (w 0x84c11e80dd167a 0x78a5c5c25904aa 0x2e2c2fe83ed00fe 0x2abc55480810386)) (q (w 0x29bc5c5c25f03ea 0xccc4154b8d84be 0x1edc36186ff0b36 0x3459e4b8f8f02) (w 0x1bc4176875c967b 0xbb604c8b650eb6 0x27de07289f714f5 0x27dc176859b1169)))) (q (q (q (w 0x6b4559826f112e 0x445c78a45035e 0x2e3409e815312ee 0x16545328b3d0132) (w 0x1ce404c48978cfa 0x203c08688128e73 0x1ce42cd876b0e06 0x445c7889703ea)) (q (w 0x2e340a98977027a 0x287239cc0990cfa 0x19242d9864b11ca 0x7f408685d10b96) (w 0x1bfc5bd8b8f0b3a 0x1d9c3c087b50d86 0x4f4176864992ee 0x2e340a989770e72))) (q (q (w 0x1942176c67d0132 0xd6222803516ee 0xefc08180af0449 0x84c59e81ad006a) (w 0x39453d84290482 0x1ce4324885705da 0x19f45c6813d02a6 0x269c48540358132)) (q (w 0x16743b48b85015f 0x54c39c8977006a 0x26433e8b8d027a 0xbb60a98958806b) (w 0x2662324c07f0eb5 0x70c404473980fe 0x17441f685cd1062 0x17e60e185f89013))))) (q (q (q (w 0x1ae244bc8d50ed1 0x1bda45ac78303fa 0x202446ac13d107e 0x97c0a986bd12ee) (w 0x24dc5c548e58ef2 0x43412c49f782a6 0x203c2f186f71062 0x7d44fb86bd00ea)) (q (w 0x1e6c3af81c311ca 0xd404c867d0ef2 0x19f60a08908806b 0x2dc2472c47b16e1) (w 0x242601a84f116fe 0x2c4c5b4889315b9 0x2a040408b7108f6 0x27de12f893714a2))) (q (q (w 0x28764bb8b831555 0x2874528c82b0de1 0x28764bb8b8310ae 0x1d544d38aeb026d) (w 0x2874559c59d0ed2 0xd44fb8b8312ee 0x7924fbc0991212 0x9ec1f68a171282)) (q (w 0x50409b89870ba2 0x29c435e8075021a 0x1bdc49b81b30356 0x1d2c3af871b0f3a) (w 0x7d401a89f70ef2 0x242604c890904be 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,15302197383),(5,15302197387),(6,15302197395),(7,657604719695413264),(8,2040049),(14,127242025229758921382625287),(19,1071983720074961031),(21,564567761451555793583522513031),(24,693282995252667918627511648273),(25,673463562581079987266189926414),(26,8634085155421973495961),(27,100065759387671),(29,954875282531164297),(39,128451098641342737766514699),(41,8781654582419776725158),(45,203543699298603833271004418297796624095009789440016390),(55,12322888955985366491143),(64,1376314),(70,113261375783055),(71,8634116676221453066444),(74,1396207703839662130),(75,8892380107599735521449),(76,1425454),(82,1558296054108479517),(84,1040450275608486035),(85,127242468005662085500534803),(86,972894078483243144),(87,8854941590977262125070),(89,1466519),(92,3984978645767281827866),(111,1288077325875019790),(112,100616656593031),(113,72846193360510996046315680),(125,70730646913548417185038350),(126,1008919573410086987),(131,19940691831599649017217128282678812719),(139,14351864159359312551942),(142,1085489570551292105),(143,155),(144,1026944424327389391),(149,819750800968704143),(153,1544752266119135246),(166,684626314707345437),(167,16846299368),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(183,14905419600110310195234),(185,194620672491619),(188,2089335797133173826439968242941962),(193,10846928735012546469894),(194,10847144912192706764806),(196,35062833747485956266934319),(200,132502963740840),(203,69823804979453883109982342),(204,1035923583082487942),(205,1035927981128999046),(206,1035927981531652230),(226,2170465435547780508135207559380998),(228,163425616307353245215308726278),(229,10994736881380184383498),(230,9224435015571264102539),(231,11678343306),(232,15704899755),(233,15704875146),(244,100067437764751),(253,13577348635934796931113),(262,1085494517682217105),(264,1080959579356135568),(266,16616688732438838669006218255830958086),(270,68010268680587349425651862),(274,1466514),(287,116009685147786),(289,100615380688935),(291,14362787926),(292,8412728729588001734816),(294,247613398214211335395356065798),(296,596759038582136555363808968904),(304,188022327369750),(308,1612416773058814055),(309,14794739153262386675778),(320,56826586155608937123874756305851858950),(325,12027664488512367419398),(326,12027736546106405347334),(327,247614002861602096447494873094),(331,9187519002281500024982),(334,8523395679932774531207),(336,569519521424225368697598492872),(355,247614305056168015007240699910),(356,614090803816416130059611087046),(361,262473514573395310948597170186),(374,16174489745),(382,72846562308902719162286256),(383,15905955978),(392,1026942225639629000),(394,71939757236698009872507022),(398,936862535504150670),(399,1085495067505451184),(420,1026937277300465809),(422,9187505493132019638479),(423,3547423),(429,117657945169943),(430,100062068449334),(435,1080987070167130256),(437,247614305056154502556540813318),(441,1026944424662892697),(444,14564352151),(458,827011049595584431782963568654),(459,14832279698),(461,4722803382616873975840),(462,594273484477233398206794752047),(463,1878129691433779247),(464,188022394642502),(468,71939498959767378251604110),(469,1085496716772884681),(471,1288059731944095769),(486,98414881103898),(494,13726043988679308509266),(497,1026940026482163865),(501,1121521666105204940),(502,3481903),(504,16711950549),(506,1121521666105114777),(510,1121508469683634329),(529,123314123386407213708361757),(532,15369765087),(542,1085492868750647503),(543,35062464555869065940647974),(550,1414189110826254383),(564,1917155),(565,1884387),(566,130307833077937),(574,16711983320),(586,127558852591782),(593,2454431560583041301546289728946210),(594,3948017606372419149838),(595,164715443065075300034506961113725666656290),(596,999917328803635350),(597,15637864617),(598,71939646596776408078729384),(599,1053942371987087403),(600,8633341966365030088718),(603,576519582752784426),(605,71939498950755776856178823),(606,1008886590141939805),(609,1117024664621465768),(610,1080992019110232232),(611,1117020816129196200),(612,1117024664621220008),(614,846849518089030855946956030024),(629,153825742750172195952898288667683769876514),(631,1639371844329504812),(633,441401147832811542),(636,131957302051020),(658,7933005284633293947047),(661,265742617134972950),(662,2974031),(663,15089733922307694616582),(664,391845605993062425),(671,999917878962192582),(680,1675405039931916340),(682,1126036262123962580),(686,70372703944730),(687,124525262923408076350095440),(691,1693423836756484184),(692,1126036262459506893),(693,1823994135250690054),(694,1639371844329545772),(699,125359359328349),(701,12215189558),(706,8781704118167319928967),(711,3473536),(719,1819525176011653216),(720,14351864145614343323654),(721,4827783005190447963240506927964294),(722,14499438098204019736582),(723,126033542186047456325828627),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,229255959691314),(728,3449143),(729,3481969),(730,3514655),(731,3547451),(732,3383424),(733,14315123789751604543522),(734,14499591248083033849922),(735,4722848400468722704410),(736,3481873),(737,3539072),(738,1801510777502171232),(739,3449113),(740,3416349),(741,3383583),(745,70370891874318),(746,2351232),(747,3187015),(748,2028384577127457100133599765872650),(749,137454927225047),(751,14647165200672710262850),(755,166578159271950),(757,3547439),(759,16624574905800796888285198),(760,475163),(762,3547447),(763,3350841),(764,3947868971642804027406),(768,27),(769,1035908187906162790),(770,576491542320398358),(771,2028448957264014187361744988487686),(772,3318097),(773,14942313105852063088706),(774,1080944184179867760),(775,80273610948636),(776,15052993570294320398402),(777,16644374648),(779,157234122375182),(780,8523422700980246069390),(781,132506990731433),(782,2066283055127843749902),(783,1562793056464879630),(785,8892389116999087431892),(786,3514703),(789,1053922586415644778),(790,414371851607916558),(791,2842967),(792,3449175),(793,69520872399639044158505094),(794,3514711),(796,9150643531831796465864),(798,1026942225236975816),(799,2842911),(802,3514715),(804,113253590360079),(806,3514721),(807,70372704010266),(809,157240296693792),(812,3449191),(813,414379550068752410),(814,8781546491630270398599),(817,117657945194519),(818,2973999),(819,117659959230487),(820,3948044635120364806186),(821,8781704117616959930506),(825,277331515718200797126260490274),(826,8302034751047790600395),(828,3247018808625516978190),(829,8781650092566124257351),(830,508965587066789905),(831,4280131072690821414986),(833,188022394642454),(838,16711065689),(840,3449209),(841,824229104512614414),(842,157783878418458),(843,172627285393437),(844,15302287528),(845,8670987650768647307402),(846,3416411),(847,3408000),(848,3440768),(849,8892402621749313249456),(850,2809984),(851,1013431976714690705),(852,235851150450710),(853,1288077325875019805),(856,614091106047866530116069335240),(870,11275534360),(885,2951834876848168452110),(886,100059182276633),(898,396364598112100366),(899,414378999440523286),(901,819735405792378934),(903,80273610948666),(905,123154966257689),(907,14362673238),(909,15033761888),(910,2914918868503589240846),(911,8633652745528999796768),(912,128106460790951),(914,137454457438415),(916,137455128600798),(917,1040428282691272873),(918,1612347497450889254),(919,157232310493198),(920,3947868970543292350481),(923,414371851608080410),(924,113252851998735),(925,8191327264457341853834),(926,596758131592601412965684822160),(932,1666390692912054322),(971,136904298651801),(983,6510034977),(989,8264925050529462878257),(990,70372703862806),(991,196819561537603),(992,196819561537571),(993,125359158403281),(994,71939720343209862184943754),(995,136904768757975),(996,2941231),(997,9150621011627119288416),(998,9150621011629736509529),(999,9150666047626010296409),(1000,157234122457110),(1001,9187505493132355174560),(1002,15033171995),(1003,13872496542763753201752),(1004,41210611658976959393243732709772541984),(1005,38689205292379183064989710),(1006,576509136654090295),(1007,576514084792107040),(1008,576514084792041504),(1009,70374918905882),(1010,576514084523606048),(1011,8855473062466563088465),(1012,3481959),(1013,576519583088295974),(1014,1035907085977903119),(1015,544999334170386520),(1016,614090803816416130059610947782),(1017,8781623074816718921863),(1018,125355601035280),(1019,589328375662890811123247399054),(1020,1067423488015138896),(1021,576522881690370096),(1022,11142297321521979711530),(1023,131948912320605),(1024,3506304),(1025,1292558934397468686),(1026,1288077326143643680),(1027,6937173411010628892440901508579343),(1028,10589255315868923322382),(1029,157234122457102),(1030,8855198355534348337206),(1031,11142315338119512449038),(1032,72846193360510994770821273),(1033,166578159304718),(1034,1288082823433101326),(1035,132506923630800),(1036,136904768675993),(1037,1085491219751624864),(1038,188022327394326),(1039,3481935),(1040,2744448),(1041,589330189051575192122328989834),(1042,16174620832),(1043,8892344075504450085024),(1044,24181431311148993462222862),(1045,4722803376016112984078),(1046,1071982067519447182),(1047,2842939),(1048,3416379),(1049,2580767),(1050,15436415078),(1051,594245071879327059109264850984),(1052,1026944424595808416),(1053,1040449725382910154),(1054,125359426756761),(1055,10551893426970166534161),(1056,125359426871496),(1057,2810167),(1058,1292563883072208918),(1059,16779092188),(1060,2810143),(1061,3247018808625516986390),(1062,1292563883072307222),(1063,12282282035),(1064,576486593645559822),(1065,4722830383871055749134),(1066,2810191),(1067,1080977169931051089),(1068,136905573982361),(1069,8301854576272678174774),(1070,14315123807345938333762),(1071,125356607938735),(1072,2176968032516785356826),(1073,2176963526167573512214),(1074,172627285434394),(1075,137454457462991),(1076,1396148323836420134),(1077,3947868970543292301326),(1078,71939609662749818444439694),(1079,71939277589827445923061902),(1080,157786093314074),(1081,1085491220087185486),(1082,2744607),(1083,1292577078822617102),(1084,136354475286641),(1085,1117015865105063990),(1086,13208413754460270542886),(1087,589326561757607511420547760262),(1088,1053965464549842987),(1089,995414275643351176),(1090,1040455773166624934),(1091,1053965465020031072),(1092,1117019166458519654),(1093,1771099121151471960078),(1094,1071957328373555342),(1095,15435874331),(1096,70370891841550),(1097,136355549806721),(1098,2040037),(1099,1080943079298834479),(1100,1414189110826229786),(1101,3449203),(1102,522465389490659354),(1103,173180866805810),(1104,12282151058),(1105,1085498363892047977),(1106,15200693644016407478328),(1107,3122240455364105195389349438561857214248787978),(1108,2028404384168011861222355525255174),(1109,3416435),(1110,2941243),(1111,172627285434410),(1112,1085491220020134095),(1113,1396148323836420118),(1114,8855364976073895190575),(1115,1053942375476846643),(1116,1666385743700254775),(1117,3481963),(1118,199565320208410),(1119,932341341543014542),(1120,9150661550628553851092),(1121,13355929156954645553199),(1122,569498362565343814608765706272),(1123,3416427),(1124,1504245711217672239),(1125,576519580135342127),(1126,12282150963),(1127,1076474122610204806),(1128,69521425950599287017750662),(1129,29922832695026112912244742),(1130,86446460968923329737482257),(1131,614091106047893552814687387848),(1132,1026944424662982860),(1133,137455128527055),(1134,1666395639640449079),(1135,1121521666642092236),(1136,1126029664986939562),(1137,8633724777281158995983),(1138,1058471821681877166),(1139,14832787602),(1140,136903694622889),(1141,1085491219147604166),(1142,1310769),(1143,1085492869623087313),(1144,14564352146),(1145,1013431976446238880),(1146,594283460808807674216722301128),(1147,927841584031424563),(1148,1013431976714641568),(1149,137454792941781),(1150,117653516017691),(1151,1360187696001441806),(1152,12987016787981636993041),(1153,819750799357165583),(1154,4722803380414159495190),(1155,1288077324331466777),(1156,67708074074117698718269593),(1157,265735469906739214),(1158,1013431976714674321),(1159,1876088),(1160,157783878352922),(1161,576487143736950822),(1162,9150620988537844391975),(1163,2066283061724913541134),(1164,1085498367919587497),(1165,71939720343210412343918790),(1166,1288061931168702486),(1167,83572547657752),(1168,1040449725517127830),(1169,589326561757607511420547948688),(1170,576504186167099418),(1171,522471439019425866),(1172,8191327264458281705673),(1173,576514083986341917),(1174,125908511481958),(1175,74961998034795331998515350),(1176,576514084523212829),(1177,3247018808627060539418),(1178,106390195037559123547332640),(1179,11342708881),(1180,1035925232752582790),(1181,12281339943),(1182,576493191252230170),(1183,15975704559003095130154),(1185,4722911466257004249113),(1186,589328980125787105439929417928),(1187,576490992228941846),(1188,69521425955105635693084872),(1189,569519823360496332880223518854),(1190,1121520017039089872),(1191,1035928531555958952),(1192,75264044999740254194360480),(1193,1288077325875019802),(1194,136903694917843),(1195,13208413754460270772294),(1196,16174547089),(1197,1035947225669755014),(1198,14161469587),(1199,136904701575337),(1200,118761685901513),(1201,71939646596776410226475208),(1202,15772426447),(1203,1121530463741853863),(1204,1666395640982986802),(1205,190221686227003),(1206,4169319983513975603217),(1207,7302553858654636807934968194465862),(1208,75264118786712700272099528),(1209,62264992881391875540647962),(1210,999917878961135687),(1211,113259361722383),(1212,75566645439072129009696972),(1213,1044962122311327951),(1214,12322888959833724805134),(1215,1040450275608510671),(1216,1288072926284955665),(1217,576504186167099414),(1218,8486511180284925698087),(1219,2951834874649145196561),(1220,1288061932712206361),(1221,14228545685),(1222,2951834876848168452113),(1223,34155733468823776722681870),(1224,4169319985712998858769),(1225,157236001480729),(1226,1540279456911474743),(1227,4169319985712596197393),(1228,13825064987),(1229,576508583206928409),(1230,70370891874326),(1231,30226208005707572233650182),(1232,576490991020883993),(1233,15772475614),(1234,70374918905885),(1235,16107044891),(1236,16711917781),(1237,589328980125800619537413562570),(1238,827016490278240978391219650574),(1239,39549279527968023060174328156261015752),(1240,540484735735349272),(1241,15772401871),(1242,125356205269127),(1243,1071985365987221670),(1244,83021718093850),(1245,1121530462936506572),(1246,999917878962077719),(1247,1540279456911474713),(1248,247614305093061503154592694290),(1249,1071982067452338344),(1250,229255959822418),(1251,75566756128543770521747660),(1252,70370891898894),(1253,136905372786904),(1254,1085464278963937319),(1255,576504185160417297),(1256,1013431976714305617),(1257,1288077323928805393),(1258,15637749920),(1259,71939609680763667063554182),(1260,16711876821),(1261,576508583206920206),(1262,2068998919981883390543564107759622),(1263,9224471047120954818764),(1264,3039579),(1265,137454792966261),(1266,576519582350196815),(1267,1085498367919333575),(1268,190221686292539),(1269,1558304300445851707),(1270,10552591531646619344928),(1271,1085498367919333552),(1272,1071982067385172110),(1273,1116976276981882908),(1274,886432171481282684979732340834),(1276,1126036262123962585),(1277,74962256325246109491724454),(1278,72846562326920966499369136),(1279,576519582014627899),(1280,190229672329275),(1281,8892357587952868188320),(1282,122060220801225),(1283,1040453574210543817),(1284,1728691),(1285,70376529608786),(1286,15033147450),(1287,132506923630768),(1288,16175161566),(1289,1504261104783188038),(1290,1504261104783187982),(1291,1058473471284658342),(1292,1035927977034801206),(1293,1026944424327389329),(1295,8781704148403956867241),(1296,7969898747490334834833),(1297,74962293209714411527602344),(1298,231453774987314),(1299,72846193360510996046348500),(1300,1558304301116940314),(1301,13355929156955920621615),(1302,9187550532427431927977),(1303,255041945181199821217651351566),(1304,1116976276444995642),(1305,1558366972944015389),(1306,1117015867252736089),(1307,999917878961954966),(1308,11745435808),(1309,1080981022584717456),(1310,190221350682650),(1311,70428415494743934782554318),(1312,1670892643272114214),(1313,16443400338),(1314,1499302),(1315,15772401839),(1316,1085491219280551951),(1317,1071984816164249742),(1318,1044958273214808153),(1319,13691871373),(1320,4722803376017857839118),(1321,8486321995566612815926),(1322,68917073752784360993030304),(1323,14905496164052754554914),(1324,316942876781513329819408138269),(1325,11342651537),(1326,203424885801047),(1327,9224444022774076031182),(1328,1126030764498788558),(1329,1035926332264218791),(1330,132507124932784),(1331,9187577558970112794791),(1332,15503646889),(1333,1612380483001057383),(1334,9224444023324234498222),(1335,12282372265),(1336,8265069165717538734161),(1337,12618581870388051640342),(1338,1558304300445851674),(1339,1630361895557521450),(1340,5071199159951647348022712141742223),(1341,118209782366361),(1342,1008919572671488015),(1343,203417436569687),(1344,1859752),(1345,1026913085225517190),(1346,125355601223814),(1347,190229135458330),(1348,137454054662319),(1349,1666385743230418971),(1350,137454457438383),(1351,15089733908563463725062),(1352,123615100178949695544115210),(1353,106390195001530327400448017),(1354,1540297598852866070),(1355,16711819465),(1356,9187491977930661314694),(1357,9224430507025579237546),(1358,118209782366355),(1359,127005875388591),(1360,1013431976445943961),(1361,15100936345),(1362,1121523865665380513),(1363,100953940049923780578500622),(1364,15704850538),(1365,70372703862798),(1366,15302221992),(1367,13825802318),(1368,1288055334098911249),(1369,8855256881437776019470),(1370,8486430115490425069607),(1371,1288061932175360017),(1372,1914089222441812010),(1373,8781582520977380950155),(1374,69823805015486530030190735),(1375,1288072927291637786),(1376,136905574064281),(1377,1013428677307007121),(1378,123159665098838),(1379,1288061931168702478),(1380,137455128527023),(1381,229252134264858),(1382,265735469504053262),(1383,117657408552993),(1384,14351864157160289263626),(1385,8412728726838752960665),(1386,1085496718316142761),(1387,72544182757560736433954848),(1388,68917073752787110309036239),(1389,1558298803223093277),(1391,12282355881),(1392,8412728729588269785233),(1393,70372704051226),(1394,132506923434160),(1395,235299448217626),(1396,1288072928097067040),(1397,157783878459418),(1398,16712106089),(1399,1288059732145324039),(1400,132506722099345),(1401,1288130101359411214),(1402,2028404386284037923464322595741730),(1403,14362001435),(1404,1085496717913489553),(1405,72846451628440476330991822),(1406,70370489188366),(1407,8892402627797768069296),(1408,1026944424931369105),(1409,117658482778198),(1410,1071984270166507591),(1411,1734183115005916004366),(1412,6308998163284021657614),(1413,1771099121151471960081),(1414,3209985700644520198170),(1415,188031051685910),(1416,932341341543014539),(1418,136903694819497),(1419,1121521666038005929),(1420,576486592974340113),(1421,10552186176340652056608),(1422,16711917784),(1423,1288072927291637782),(1424,231453103939606),(1425,157785824878614),(1426,12618581872045237993494),(1427,9187528012779088347305),(1428,1080943082922696719),(1429,589329584920792334981152489639),(1430,13208350699117684908079),(1431,1117023007769755754),(1432,188029843734615),(1433,128105387016361),(1434,4722803380417850507286),(1435,1062978719978348712),(1436,4722875442959758254112),(1437,824256598142697606),(1438,15302320296),(1439,3947959054629460983822),(1440,3947959054630467665946),(1441,3948040124370556002318),(1442,4722803382616873984032),(1443,55012544907991999297355791),(1444,576514082510069792),(1445,927811895136878614),(1446,4722803379866215645213),(1447,6752084818121432760337),(1448,576493190044164110),(1449,7674773372950952099918),(1450,576504186972528672),(1451,118209782161459),(1452,1504317179809054734),(1453,576514083785015322),(1454,12214255643),(1455,136903694672041),(1456,100615112966278),(1457,1117021362126258219),(1459,856684733725530249477381898246),(1460,15302197276),(1461,131956697530480),(1462,1666385744035799095),(1463,576519580135383087),(1464,1062978719844130990),(1465,1062978720112566446),(1466,128650914431082),(1468,3948067145970132377647),(1469,10552591565731480215599),(1470,86445796809565585581400096),(1472,1040455773703184544),(1473,9664471073),(1474,1080992560945946667),(1475,132506184843360),(1476,15368413211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2209581,get4 s2209581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2209581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25dc528811b0ab9 0x24544018ab69283 0x25042cd876b0d8e 0x6e41938a81096a) (w 0x25dc39e8a0f15ca 0x13c45b8825d0022 0x54c01a8099027a 0x202c506473d9212)) (q (w 0x200e40087e10b6a 0x2456405872f0de1 0x2644bb813d1005 0x24240a9873d10ae) (w 0x54c4bb813d1566 0x1cf639e80991212 0x200e42b89771005 0x20c43af88650e95))) (q (q (w 0x1af446a810d0b9a 0x1cf43bc875f0dee 0x200a39ec90902a6 0x4344e748039126) (w 0x1d7c37b86bd11ab 0x2ab2401c8030ef2 0x16542c9869b14be 0x239434c469b9502)) (q (w 0x50437b48e59502 0x239453d84309213 0x1aba472c0350e7a 0x7f44a0c6b7021a) (w 0x224c40149f7934e 0x97c40c813d141e 0x39412081ab035e 0x239452d80350862)))) (q (q (q (w 0x97a01ac73d0132 0x4342ae473d94de 0x70c5b4859b1007 0x20455484290c26) (w 0x2b32472c0110e36 0x70c06d810d00e2 0x23964728098943b 0x434306859d1339)) (q (w 0x2c003800d0286 0x2042148b6901b6 0x2394528c71b0af6 0x239601a842f158a) (w 0x2dc2027c2d1009d 0x239647284f11502 0xd42178a511589 0x1c44e448e591ca))) (q (q (w 0x20aa4e4c6f50d76 0x202a528c33f00e2 0x2d2440085b5168e 0x297e52d8b830132) (w 0x20142e6869d15b5 0x16743b487550e02 0x296c5c1801114be 0xd42178ac511ca)) (q (w 0x16d458d87d894bf 0x2b145c180991002 0x2b545b947d9885e 0x28743634ab389e2) (w 0x21ec3b587030f6e 0x82c55987d90b36 0x2b144728a5b0132 0x287652f8035085e))))) (q (q (q (q (w 0x297c50e88930fb1 0x1f6601a88e514b6 0x1d7a50ec20b1565 0x20c450e879b1132) (w 0x1d2c3ea89530b9a 0x1bdc52d86bd0282 0x257a50ec42f0f0e 0x200252fc42f164a)) (q (w 0x5f43cc8a5f1126 0x18c42da80db1116 0x10bc3c389530b9e 0x1c450e879d0f76) (w 0x1af43ea86f70282 0x26401a87d90e96 0xe6a3ecc8e514b6 0x1674528439b968a))) (q (q (w 0x1ccc37a87910d76 0x23962148b3c8e67 0x2adc3574a1d8fb2 0xe6c2da8a0d0836) (w 0x213a528cb831002 0x20c45078257035e 0x2adc40485cd0f6e 0x1b1c3b5810f00e2)) (q (w 0x2ace5c1859b0e06 0x1d7457b80710d25 0x2645598a510d76 0xd4217820b0022) (w 0x2ace50e8a5b0fb2 0x294650e8a5b14a1 0x269c03888710e5d 0x16743ff86c50e02)))) (q (q (q (w 0x287452d8b8314a2 0x2acc39980991566 0x10bc50e8a5b1706 0x1a4c3af4733806a) (w 0x1f5452d86bd00e2 0x1f6450e87330e6a 0x84c5998a0e8d27 0x1d7c40482570f36)) (q (w 0x28762e688310416 0x5fc14083bf16bd 0x5a452f80410f32 0x90411d80c301ba) (w 0xff40f282e102ea 0x28743ce88930f76 0x173c2e8863107da 0x1af403881410e5e))) (q (q (w 0x1a4c47280e114b6 0x1cd43c387d50dee 0x10bc39987950e32 0x4ea01ac7d9006a) (w 0x1ef436940dd8d2a 0xf2c0668b3481c3 0xa06482870282d3 0xe6a070c16901c1)) (q (w 0x38406686c90836 0xff649886f48737 0xe6e2198a350736 0x10cc0ed803501c1) (w 0x3345a686c881c3 0x76c01a80e10cc6 0xefc1fe842f0866 0xe6c2148b3d16be)))))) (q (q (q (q (q (w 0x10cc0ed8035085e 0x51c0a186c881c3 0x76c01a80e10737 0x13c430d40e18866) (w 0x1a4e3d48b6a87fb 0x2afa38cc4ab0a75 0x10c2399c77715ee 0xf643c244318866)) (q (w 0xb2c5bd47958dae 0x263c2228651069e 0x1bca3eccad70662 0x82c38c49319262) (w 0xc9c19887ff0e33 0x172c3258441088a 0x1654498807f122a 0x24c62198429167a))) (q (q (w 0x2b9459783d90dc5 0xcc43e7820b0a72 0x1fc5a1882b064e 0x2cf449889f30f2a) (w 0x10a40ed80350b2a 0x2664327482b8866 0x1fc3ec464f8eb6 0x161c2358b710c9e)) (q (w 0x8f4120821312ce 0x2d7c53483bf0762 0x10a44158011167a 0xe6c21981db0862) (w 0x10a621981db006a 0x2ba2218c11b0ed5 0xf643b5464f869e 0x20ae57981e48fb3)))) (q (q (q (w 0x95a070c0e10851 0x1fd2214c75d11fa 0x54435747f58d7e 0x1b4a0a6c14d0d92) (w 0x266448341518fb2 0x1c409c47d98dae 0x24c6107869291fb 0x1ab247ec0cd11f9)) (q (w 0x4dc50ec90700e2 0x297e55886ba94a3 0x28a20c2c1a10309 0x1a620d0c1370c7e) (w 0x18c44034ab3921e 0x1f9419386a11122 0x5a60a38168900f 0x29b255bc2830cf1))) (q (q (w 0x11ac536c4fb09e2 0x11aa55fc5790e52 0xb44684ac594d2 0xef2016c241077a) (w 0x4d2247c241091e 0x14e239cc1390e72 0x83c047883b05e6 0xb241dd408f86aa)) (q (w 0x4d4038894095ab 0x51c5a549418272 0x2b6e2ea894095af 0x267256bc0c315ad) (w 0x2df43ad4add95ee 0xeec1c5843c95e7 0x248414c892d1246 0x9dc34c438b88fe))))) (q (q (q (q (w 0xef41dc85250806 0x10f611e8225016e 0x2b52292c07f131d 0x1fc2490c299125a) (w 0xa6449682c9140e 0x12409b492388fe 0x11fc490498f83ce 0x16d42f5898e9243)) (q (w 0x263e03b88010b86 0x1ddc03f83310fb5 0x11e424847db8f22 0x1a4c59c8aae95ab) (w 0x2c6e14c83ba9627 0x2a0e00580071505 0x53c23c8a691679 0x2292592c0e10e52))) (q (q (w 0x23c1c548a58b72 0x2d2a047c4fd110a 0x8ec10581af063e 0x30c05981db129e) (w 0xb421440b3864e 0x66410581af063e 0x84c112800512ba 0xc9c059823d0482)) (q (w 0x2c942e187e50b6e 0x51c0b480e103b6 0xc7e08d89b88167 0xeec3ca827b1681) (w 0x76c08d831f011e 0x1edc2198a35077e 0x38450884690022 0x25bc4ba83dc8717)))) (q (q (q (w 0x16f413586610d0e 0x196426c84d505ce 0x1a7c35088c71156 0x2d8c1c587cd08ce) (w 0xefc28881db02a2 0x1eac3ba8433146a 0x440708a110f6e 0x2cc1e983d707b2)) (q (w 0x78a059c14701e2 0x17ac2ee81e7030a 0x111416786510b52 0x70c03f83310a4a) (w 0x1e3c3bb80c50192 0x1dbc3c887db0eba 0x1bf20c2c1470e2a 0xad420142cf920a))) (q (q (w 0x22921c5c3b9077a 0x122c5224403893a 0x30c5a544298aea 0xdec1bc89d8888b) (w 0xa6428487f686f3 0x192c2bb84408917 0x122c03381390b96 0x39c1bc897f07c2)) (q (w 0x30c21988950e2e 0x2b721bcca6901c2 0x142406183791246 0x384392857908d2) (w 0x2cc0b4814715ae 0xf862be857086f3 0x165c50483bd091a 0x123a246c241047a))))))) (q (q (q (q (q (q (w 0x268c0c2848d1412 0x11fc0b480e10456 0x123e1bc823d0166 0x14963c88b390eed) (w 0x123c1208a690879 0xde4078843303b6 0x11fc07089a3030a 0x61611581690166)) (q (w 0x10f6534848d0e2d 0x29a421e89210e2d 0x61428489a308d2 0x2cc070816906f2) (w 0x10a42be8596830b 0x29a430983bf0ae6 0x616070818507b2 0x8f4016895d0449))) (q (q (w 0x3841bcc445005b 0x89221ec5250853 0x6bc0cc894f000a 0xe52222c575148a) (w 0xcc440080c30c4a 0x28d43ca807f1306 0x11141df84330f9e 0x3840ed843d077e)) (q (w 0x2cc0b4814701e2 0x10841474395830a 0x121424186f502fe 0x196419b8a2b0a2a) (w 0x1f7c233833b118e 0x1e3c34f86a10fca 0x1e243c687910eba 0xc7416b83ea82ff)))) (q (q (q (w 0x224419384bd00ce 0x39c1d987e50fbe 0x225421980c301d2 0x1ec4484421888a) (w 0xe0c30885ab0192 0x151c0b1826708de 0x22ac3ff833b0a8a 0x1a7c3f287df131e)) (q (w 0x152c17082250146 0x84c0ba896707d6 0x5fc210823d0482 0x38444a84451366) (w 0x89618181db028e 0x18442978a8f0de1 0x1fbc3e087bf0712 0xb3c2b3833b093a))) (q (q (w 0x224403d82810ffe 0x19642dc868f133a 0x1f943ef82e90d42 0x19c2588a0c8503) (w 0x2416f88f50642 0x2284148827704e6 0x28241dc83bd0716 0xa04061823d0426)) (q (w 0x1f943ef8327082a 0x38421989b302fe 0x51c07882250606 0x224403d852e82ff) (w 0xda41dc80c3133a 0x182c308868907ba 0x22ac51584d905ce 0x1edc34f8467118e))))) (q (q (q (q (w 0x1dd439387ab16c6 0x26cc51a81510f9a 0xf4c1eb83d9088a 0x384219817f077e) (w 0xe540ed814701e2 0x2ce0598169030a 0x20ec51182f31235 0x2cea0a8c29909fe)) (q (w 0x2bdc52f4169801a 0x43403885d282ff 0x8960e18802830b 0xee408083911315) (w 0x291213bc0e514f6 0x2962140c94f14c6 0xe6c36a86cb0dba 0x662059c0b30d92))) (q (q (w 0x215c1048847000e 0x1f7c3f2825f082a 0x6660ed83c9073a 0x1b1a167c20916d1) (w 0xbb43b58703030a 0x70c38f41858022 0x4c411e8213127a 0x16d440587d10186)) (q (w 0x2d2407089a31002 0x97c0d58ab285db 0x54c1ce817e8713 0x30c11e82410712) (w 0x6144008b4b0b6a 0x3844d984290166 0x233412d418585da 0x70c09880c30713)))) (q (q (q (w 0x1c7c5a4880b0fa2 0x170c2db88010b6a 0x10a20c2c1850717 0xe4607089b305da) (w 0x30c39981990481 0x2cc4008b4b0b6a 0x76c1768185157e 0xe442bc80e11366)) (q (w 0x1bec16740b38716 0x4f40a18b8304be 0x204c0f140b38166 0x61637d8b6881c3) (w 0x666357833f0e01 0xb3e36983cb0eb9 0xbb637f88c30de5 0xda19fc15d14ad))) (q (q (w 0x82449840378456 0xe4621686a68717 0x14a18ac5050629 0x15e453640538b2a) (w 0xe76217848a872b 0x2bd2210c15f0bb1 0x11cc339442982c2 0x8560b08214887b)) (q (w 0x2042222c42f1245 0x166c49a447384e2 0xbf653282fc8917 0x1f7c3f2841b0331) (w 0x1236255892e8333 0x12340a788db0059 0x123e2db8256891b 0x1c441544bd8c8e)))))) (q (q (q (q (q (w 0x14560ed86bd0f76 0x1abc364807113b5 0xd3c528810f0a4b 0x1f5409b45478b86) (w 0x15de40085b5027a 0x28d436d80cd14e5 0x15dc03886bd02a6 0x2cc3c388010c6a)) (q (w 0x16f658c86b68aef 0x2944292810d0cc6 0x55c40085b502fe 0x5fe09e857702b2) (w 0x1b6c06687d51339 0x16d428a452582a6 0x4f42c7880107da 0x2cc0bf80110f3a))) (q (q (w 0x2cc3c3813d0a4a 0x1496066891c8a2b 0x1e5c0ac813d0a8d 0x4f44e4851502fe) (w 0x1b0a0bfc51502b2 0x14560e18b8503fa 0x2384270850505b9 0x15de518875c8a8f)) (q (w 0x1c022e5c1450d5d 0x4fc48e45d3827e 0x19461b984608bb3 0x172e48f813f0b95) (w 0x5a2330c3f301c5 0x5a655980070016 0x97c0598a6f0e35 0x162c4e885268ce7)))) (q (q (q (w 0x5fc39e468789d2 0x2aa42bc89f88d1f 0x157420a81c308ba 0x1a1c1b88111014a) (w 0x16e434f86770d3a 0x1c5c0408693030a 0x97c0fa86730d1e 0x894554467382fe)) (q (w 0x209455f8081030a 0x8960bf81db0ce6 0x97c52281ab1505 0x5fc11288950ce7) (w 0x89619a897c82ff 0x27ea099c10f0265 0x1d7a343c1950a16 0x241a347c75d0792))) (q (q (w 0x1a9e3c886e5134e 0x2c4c066850d100d 0x217a38ac71b0d9a 0x1a1e0ff868708ee) (w 0x1c7e5c189090d79 0x1cce04c820504bd 0x182a3b7c5070b2d 0x142c4db433d867a)) (q (w 0x1b92343c687032a 0x6c147478d8ba6 0x1e564ab828f890a 0x26f23e0c13f0ded) (w 0x6ac14047db84f6 0x70c49f47ff948a 0xce619c833c9007 0x2d3a19ec9f30ded))))) (q (q (q (q (w 0x201e35b8099112e 0x20464d389810d89 0x20421e6c3cd0479 0x1112408c13d02b2) (w 0x236410e44458a12 0x2d5210ec3591436 0xfa413b4813827e 0x2924436897684ef)) (q (w 0x2452415c4fd00ce 0x1c4397485f8b6a 0x8ea436c6f10d6e 0x258442048c3830e) (w 0x1e6c3e5872c919b 0x1572482c79d0f32 0x200e40181c313ee 0x1ed436181fd169d))) (q (q (w 0x24140ac88071006 0x170c35081750cb2 0x264059813d148a 0xde2401c7ff04be) (w 0x5fc40189b3027a 0x1ffc12f43798132 0x200e09f8b508fff 0x1b3455788130309)) (q (w 0xde61bc87fe900f 0x4f451a87150e2d 0x108a38ac37915be 0x68c127833b0bee) (w 0x11042a787bf090a 0x1f5c24e84030fca 0x20d438d84670ace 0x61455486930c26)))) (q (q (q (w 0x196434888010c9a 0xde456f822b0d42 0x184c1e4871a849f 0x3c412783c98e2e) (w 0xde456f813d0e2a 0x20429286cc849f 0x93c0ab8717030a 0x16d409e837915be)) (q (w 0x93e1bc8a471002 0x1daa099c1331529 0x2e0c0cc44038d1e 0x28e438d825f0406) (w 0x28e41e4824f06f2 0x6120ccc379049e 0x157c193845f1466 0x20440085b90c8a))) (q (q (w 0xf2651c8717093a 0xc9c12f81f50ff5 0x6641e483bf08c2 0x1a4c3098835093a) (w 0x6661bc824f1472 0x1f5c233854d0f29 0x93e41a8aa9093a 0x1f9417483310676)) (q (w 0x1a442b3871b0fbe 0x1c0a174c6a10cb2 0x4f43cf87df0836 0xe6409e8adf05d2) (w 0x2b7c349819906f2 0x93a174c379148e 0x157c198833b066e 0x16e423a86910cb2)))))))) (q (q (q (q (q (q (q (w 0x1a4c24e87ef0d42 0x28e438d88350c26 0x664523839905d2 0x29042a4424f86f2) (w 0x904109836902ea 0x12740728a7b0772 0x1d943b386d308ce 0x119c06189f485d3)) (q (w 0xefc19e86e3123a 0x9ec0ba887c866f 0xcf607283bb0482 0x4f41df849d066e) (w 0x196440085b507b2 0x24ac37e43378d42 0xcdc3e681530fce 0x93c1df83d905d2))) (q (q (w 0xde40cc8a47027a 0x9ec32983ba85d3 0x1a842da86590906 0x1e6c3e584671002) (w 0xefc174875f0f32 0x664523813d049e 0x90c24442e986f2 0xeec1b4827b0a92)) (q (w 0x196432982438772 0x1a7c35085b51156 0x1edc3b584671002 0x66452382e90f66) (w 0x4f412783bf06f2 0x9ec0ba87ea85d3 0x1f3c07283bb0482 0x3961df87b10f6a)))) (q (q (q (w 0x1b3435086590679 0x1c6c41a861307b2 0xefc07282e91472 0xde40cc8a47049e) (w 0x29145358aa881cb 0x93e24e86a10cb2 0x20d2174ca4715be 0xba61bc82e915be)) (q (w 0xb5c24481750cd5 0x23643fb832104f6 0x90c033845907be 0x1964061850d026e) (w 0x26743c285b51156 0x273c400869f0d42 0x1c0c3638467021a 0x1eb43d987b70ed6))) (q (q (w 0xde40cc8a4705d2 0x3960728159027a 0x184a0ccc67d0eb5 0x39451c8835049e) (w 0x1a4a072c379148e 0x3961bc80e515be 0x16d409e86530919 0x3940bf875f1002)) (q (w 0x3945c380990166 0x27b2121c0990166 0xd440a7887f04d2 0x284404c84ff11b6) (w 0x26439c8159027a 0x247437e424f827a 0x16d432c85bd049e 0x200435080c301d2))))) (q (q (q (q (w 0x4f404c817f091a 0x93e12180e502b2 0x206c47583b30479 0x11341658213155e) (w 0x20d423384d9058a 0x231c5088aa90386 0x2042e1869f0b6e 0x5fc121824f104a)) (q (w 0x270a121c0e50132 0x8142808a6515be 0x3960728243049f 0x2640598a690e35) (w 0x66435b424381ca 0x6663b487670de2 0x17ac09b89f703c5 0x70c40085c30b6a))) (q (q (w 0x1b0a134c09912ee 0x9a43c086ff11aa 0x268c23484450332 0x90c0ac813d01ca) (w 0x201a0ccc09902fe 0x29a4222808104ee 0x2640bf824308d2 0x1a1c07289a30332)) (q (w 0x1de20ccc0e51346 0xd3c329808f15d2 0x268c234875f0b86 0x66404c817f0166) (w 0x21b2047c13d01ca 0x5644158aab0baa 0x2640bf813d011e 0x280a047c0e50332)))) (q (q (q (w 0x5fc047871b1082 0x11e453480990166 0x664394814f0966 0x8144e1408f81ca) (w 0x53c5348479011e 0x3940cc84fd0e52 0x3960a48900811f 0xc920bfc0cd0dc9)) (q (w 0x2dc54e41998a1a 0x90e2bc8a9a816f 0x104a134c0471479 0x58c2a44277814e) (w 0xdc43a442e982c2 0xcf627f8324866f 0x23421bcc6b104f1 0xd1c1bc40b7816e))) (q (q (w 0x154191434784e6 0xf7c1f283788793 0xde627f835107ce 0xf6623c847b0a69) (w 0x2212164cad50591 0xa64054873b02d6 0x123616a88d88153 0xf622b3c1f503d9)) (q (w 0x2f407a45bd89fe 0x194e13d853e8bef 0x9e2347c2b3076d 0x11ec26f46918f52) (w 0x18fc4f446b188ee 0x1c4c36d47158fa2 0x46c39b414d829a 0x44439b47138596)))))) (q (q (q (q (q (w 0x1c4e0e187128e93 0x1a8a3cac17d10a1 0x23a412f46a385ee 0x1f2e1af84608f7f) (w 0x12b23e6c15508c1 0x12b623b817108f2 0x27ba3e7c8450269 0x96a3ebc4f109f6)) (q (w 0x20cc12d47e78386 0x1e142cc87828fef 0x1edc2cc87b48ff7 0x1de42cd87848fff) (w 0x204e2cd8612900f 0x166c3cd482b8e36 0x20ce04c81c316c6 0x1ec23e5c1590f95))) (q (q (w 0x229a3d9c7b30b32 0x1b1a2b1c5650ac6 0x95a422c599066a 0xf9442048518236) (w 0x1bcc09f86d690db 0x21fe08783ae90fb 0x2346360817d0d69 0x252246ac50b1459)) (q (w 0x1d5246dc38d0726 0x1ad2474c7b102fa 0x1032475c75512da 0xa8230fc2cb0c3e) (w 0x26ba46dc94911b6 0xd4429c894505e6 0xb1431f84109203 0x33442549059326)))) (q (q (q (w 0x24260f780989097 0x1d0a48fc11110d5 0x5f42f748c5918a 0x212642483a69243) (w 0x1d6c3b384a50de1 0x248e0e18530894b 0x1bf2012c0250335 0x66e37087650a62)) (q (w 0xc2c1658aa70f1d 0x24be58e845a9257 0x17c609a87d10be1 0xdea295c17d0a55) (w 0x179c0f1437b92aa 0x24c603982248bcf 0x4e249ac2831039 0x27142e6494580e6))) (q (q (w 0x25560ba888a929f 0x18423edc7db0619 0x20a21e9c3d307ae 0x11821ebc2cb0386) (w 0x1fc18642fd85fa 0xca420c84429053 0xc00480ec8653 0x2de00280b68887)) (q (w 0x14f24aec42f1635 0x10a40f2496d8b16 0x25d61fc87ca92df 0x4ea411c8230331) (w 0xd3c4c9498b9092 0x26be40f8a12931f 0x26e610f810d1619 0x188a4decb210c81))))) (q (q (q (q (w 0x9ec4144097812e 0x1ec425c89628c47 0x9b4165867f08ce 0x13a427c87b508d2) (w 0x13e63c883710f06 0x184a33fc42d15f5 0x271629a85390366 0x16342a58a5d12f1)) (q (w 0x1e4c21685930cfe 0x16544e283570856 0xb2c3db43578f5a 0x22ac40f83570616) (w 0x1cc4c085cd0ba2 0x271419383610d8e 0xd5e21687850b2a 0x264a31fc63f0825))) (q (q (w 0xfec37280cd1646 0x10ac3c88573077e 0x13d427c86928cff 0x237c58a869289f3) (w 0x152c2a984f90d22 0x10b43d485950cfe 0xe408244f98856 0x30c37286c502aa)) (q (w 0xe609a89931302 0x1a440aa835908c5 0xe437286c51082 0xe63d489931302) (w 0xb2c23284df0f69 0x22ac2098543058a 0xfec37241558d3a 0x5542e689930072)))) (q (q (q (w 0xe62a5855306e2 0x202a0aac2f105b9 0x21dc4a24359869e 0x14417f454380e6) (w 0x1e6a028c3210142 0x168a33fc6bd0e62 0x7440e98003010e 0x168e1b8898a83a7)) (q (w 0x18fe087863f0d55 0x10fe0be821f087d 0x962348c8551529 0x109c2b446ab83ae) (w 0x187e1b8861e90ef 0x207c1d182c70615 0x1744142827d0c62 0x1cc09c85430b9e))) (q (q (w 0xa16329898684fb 0x150a163c1111139 0x30407f4543819a 0x3fe41382488183) (w 0x262150c2a106ed 0xa0c2a1437780fe 0x207c5ac845a8a87 0x4dc0d085d1082a)) (q (w 0x17542f846538596 0x137c1778978904f 0xdc44f18a0a92f3 0x14e0c38052938b) (w 0x258e4b182b30921 0x1d1c29381950acd 0x27145b684e909b6 0x16cc350889b08ca))))))) (q (q (q (q (q (q (w 0x1a1c3a344db8b1e 0x7cc033813b01b6 0x159c0dc855c8acf 0x1fec40085b50eb6) (w 0x159c0c58a808acf 0x46c193878309b6 0x129a26dc7fb0eb6 0x153411382e503f2)) (q (w 0x15240fd85270a46 0x1f8c2748a0b0826 0x136c04c89c506e2 0x46c322889b0b66) (w 0x1d6c40086a10b1e 0x1e0c388876d0ef6 0x119419387fb0f0a 0x10b421587770892))) (q (q (w 0x13220fcc5930b2a 0x7e44b182bb13aa 0x1144216842b0b2a 0x13a423389c483f3) (w 0x1e042c785b30a46 0x1fec21587770b26 0x1dfc24e8449064e 0x10b43c2878303f2)) (q (w 0x7ec3fc897883f7 0xc9c3fd85950b26 0x1e0c0fc877f093a 0x7e4235842d0f0a) (w 0x7ee0ac825e83f3 0x1bca253c3710999 0xf3c4df44c9934a 0x1d6c08d83cc899b)))) (q (q (q (w 0xe8c3a380c3085a 0x10ac3bb86a5132a 0x55c23143cd885a 0x1dda1e6c3cd077e) (w 0x1054216842b0992 0x1ddc36b8371079a 0x10b40fc87fb0856 0x200431a8a9483f3)) (q (w 0x1e143bb81f9019a 0x7e621687fb0856 0xf362a4848f0d09 0x2a7c47b448f8236) (w 0xdc4232848f0426 0x2ab40f9448f8eee 0x165424788d5157a 0x10ac3ad81f90efa))) (q (q (w 0x1344169448f885a 0x1141c382a905ca 0x27a4209825b16da 0x22ac09d8995074e) (w 0x16d431a86451062 0x87c11b85f30bda 0x5d40ca874701b6 0x1d6c08d877b091e)) (q (w 0x10b4215877706e2 0xb9423382d2832b 0x2db402283870552 0xe9c4f4841304b6) (w 0x20c4455813b132a 0x17b42da86350c8a 0x36c10f82370be6 0x139a022c3710236))))) (q (q (q (q (w 0x61c2ca8593155a 0x1e0423383cc891f 0x12f420982c5091e 0x1d1c1b8811b0efa) (w 0x1ddc3ad8175008a 0xf36216877b0856 0x8f43cb800d01d9 0x64c0c383cd0426)) (q (w 0x1dec0ba80450e8e 0x1ddc3ad81f90efa 0x64e216877f0856 0x15cc2b883f70989) (w 0x123e08d889c879b 0x10b421587770eb6 0x19c240898a897b 0xf341df8a4b09e6))) (q (q (w 0x12f42a585730ae2 0xdc408d81f90b2a 0x1d6c3bf8045043e 0x10b43bd842b0eee) (w 0x1ddc522874701b6 0x65423581930856 0x2ad40224193885a 0x1163bf877b0e8e)) (q (w 0x6ac5af844f04bd 0x7e40228281148a 0x26421587770eb6 0x2aba022c42d0326) (w 0x64e022842d14d2 0x152c2b884b9155d 0x7e40c98747097a 0x7ea022c045085a)))) (q (q (q (w 0x18d41d341938412 0x7e62d7869e832b 0x25120fdc07f0275 0x55c35786c9019a) (w 0x14e21e6c13d02b2 0x2c0a240c35509fe 0x14ea25ecacf027a 0x136e25a84c989fa)) (q (w 0x30613782b90181 0x960f7802503d9 0x21022b3c04508b5 0x25a22d7cae112ea) (w 0x12cc4fe45b38a96 0xc8a259c841084a 0xdc453a45ed83d2 0x23722f9c7470ea6))) (q (q (w 0x36c4ca88b30ac2 0x226c31886470bea 0x1bba343c3710c82 0x4f40ac86b5107e) (w 0x1db6178831a8d4b 0x7940f38515112d 0xe0402386068ff3 0x2d6c052896b014e)) (q (w 0x16d409b80130c8a 0xab4086899d1002 0x18421c0c7e10fbe 0x242a41fc3c1078e) (w 0xb0a44ec25f027a 0xb0e22b884108aa 0xc8c46ec2b50621 0x80c12f48f78642)))))) (q (q (q (q (q (w 0x1fc362873f12c7 0x2374230496980e6 0x114190832308be 0x19c3d489690f06) (w 0xf3c4d3884a91bb 0xa443c885750f72 0x55c372813d056e 0x1ea4420845504f6)) (q (w 0x134c355856c92d7 0x197c32b85b7118e 0x119c0ba866f0912 0x28c3b4866b0b42) (w 0x1ec416b87b50c1a 0xa6446c848d0536 0xefc4d3884b0f22 0xb1413d896b08b6))) (q (q (w 0x1e0c02283210646 0x1a4039806d0e7e 0x55c36286e500e2 0x1dcc46e813d02b2) (w 0x19c19387a90e46 0x1cfc286878280db 0x564362807100e6 0x1ea415a8840891b)) (q (w 0xb04527809e8adb 0x15b418e82f10622 0x143439f80710d8a 0x118422f80670f52) (w 0x1e0a04fc595091a 0x1b4246809f12d2 0x26f4208406d864e 0xf943c8865b060a)))) (q (q (q (w 0xfe40bf83bf082a 0x5fe3d4886c813f 0xa2417182d106d5 0x1ec43da8411081e) (w 0x173428485050d3a 0x4fc4c987830cf2 0x1b43d38723013e 0x5fc3c883bf082a)) (q (w 0x1c041fc86e5054a 0x11843d4845f1082 0x1c0408783270b2a 0xb0614485a0813f) (w 0xc6a04fc09f0f39 0x20f415a86e5120a 0x1c044d387911082 0x117c230841502fe))) (q (q (w 0x104215ac7a9085a 0x4ca168c415134e 0x33403687010ba6 0xe2c12f436b8f72) (w 0x21c409b81410d8a 0x1c040368415134e 0x38431c8b848717 0x1b140fa873f0282)) (q (w 0x1a4c52d8aa31472 0x118c1f983f9134e 0x1c041b586e50716 0xdae193806d0f52) (w 0x2b041fd858908c5 0x111c3df86928717 0x1e3427c80390b1a 0x1f4c2c989a70716))))) (q (q (q (q (w 0xad43c187010f52 0x118201cc36b064e 0x5fe215845f02fe 0x27c0bf80390f21) (w 0x1da201cc79d064e 0x27e1258917043e 0x20dc45381bf009d 0xb8405f82af0126)) (q (w 0x236401880f501ee 0x1e9c3918773077e 0x24a43c140318f52 0x116c32984251082) (w 0x17dc018404f8f52 0x24ec2424031877e 0xc42ad85650a8a 0x4cc2338791009e))) (q (q (w 0x15e43b489a70f6a 0x22ac2e386590b2e 0x4e42e685cf0ba2 0x1ee404f8755064e) (w 0x1212018c06d0e02 0x84c0ba85450ab2 0x22ac32c823d0482 0x202c23385cd0b9e)) (q (w 0x165c2bc87690f6a 0x27c3aa80310186 0x56436287b90dca 0xc6036813d02ae) (w 0xb243c1827b167d 0x1ed4234804f088a 0x4ca027c9a3134e 0x3d63c8809f819a)))) (q (q (q (w 0xc9c01887b1009e 0x1b94380813d00da 0x3d2018c7b902ae 0x1da2027c7010856) (w 0x30c06587550712 0x173441881570dca 0x3d609e89a7026e 0x269c07a8acd0ed1)) (q (w 0x3d63ce803900da 0x13d44d688d90f21 0x3de3d485030a0a 0xa1c10a88c30ea9) (w 0x1ec43da871d037e 0x143428585070f06 0x84c0cf87a70ee6 0x2e1407b89f88267))) (q (q (w 0x1a4c12b81330e7e 0xc9c168845b0ed2 0x207c2e6869d1062 0x16444d381370ba2) (w 0x158c24340f7827a 0x8f411d80c302ea 0x32c0be87ce8267 0xc1409987550496)) (q (w 0x140c28287b10f06 0x1e9c3918773170a 0x32c2b1417f85c6 0x134409984830eaa) (w 0x1e0c3d887b5060a 0x1cfc286850b0a0e 0x1da412b821302fe 0x4f43d387230ee6))))))))) (q (q (q (q (q (q (q (q (w 0x196407a80f705c6 0x173441885cf0b8e 0x13c01889a7026e 0x1b943dc806d027a) (w 0x564362870102ae 0x1ffa07bc0390f3a 0x7040e3873f0a0e 0xc407a80f70ed2)) (q (w 0x4f403687b9009e 0x1e7401c81570dca 0x2fc1c181248063 0xab41538678809f) (w 0xcac46f856681eb 0x3de19387a905c2 0x3cc1d18093009d 0x3dc30580bf078a))) (q (q (w 0x25343c880cd01ea 0x1e9c3b9859f05a2 0x1c040ac86c5064e 0xc42ab81570dca) (w 0x171c2e6869d0b92 0x4f409b85cf0c62 0x269c3ce803900da 0xdb413585c4809f)) (q (w 0x155c3d38773081e 0x173434e804f05c6 0x1b409e89a7026e 0x116c20a82a50072) (w 0x1e7401883f7064e 0x2fe06685a28127 0x10ac0228791060a 0x13c0ab86e50126)))) (q (q (q (w 0x1e7401c806d134e 0x25341f388da8127 0x2fc3c840f78856 0xc0c18280f7017f) (w 0xc40ab86e5064e 0xe403689a7009e 0x167a07bc0930f3a 0x49607a83410c12)) (q (w 0x4943c888411299 0x1b9419387a901ee 0xb8c018855702ae 0xe4036813d009e) (w 0x1e42049c0930f3a 0xcbc07a87831076 0x4943c840f5864e 0x1b9419387831076))) (q (q (w 0xb14018855702ae 0x1b409e804f05c6 0x3de049879d0072 0x1740d180bd106d) (w 0xf6c09488a701e6 0xbc00e826b0c76 0x103c5b3836d0192 0x2fc1cc894d082a)) (q (w 0x24c07a80f7060a 0xc9c3d387230ee6 0x1b9438081590d8a 0xb14018855702ae) (w 0x1a742e4804f05c6 0x4dc2e785c70b9a 0xe4036813d134e 0xb3407b401d8f3a))))) (q (q (q (q (w 0x10f200ec01d009e 0x3a4306402f85ce 0x36c11b404f81ce 0x1b610f893c80bb) (w 0x3441d288431165 0x134c3b84093879e 0x28205ec26304ce 0xee13c803b0572)) (q (w 0x1ef205fc46b0729 0x6cc40b40c98196 0x1c407040f395ca 0xfcc1fc863881eb) (w 0x36c42480de81ef 0x4a644d8544824b 0x1e643c38ab70db5 0x5fe44387988267))) (q (q (w 0x20e210ac2f5149d 0xd344ec426392a2 0xfd4076426b8242 0x167405942a587d6) (w 0xabe478837a855b 0x232215ac2d911c1 0x1e7215ccb1f10ea 0x98a164c85714e2)) (q (w 0xecc1514263885a 0x16417d831c8547 0xa9413682d70546 0x81453242a38006) (w 0x7fc02942a58b2a 0x1baa166c8e500a7 0x10bc3c342d18596 0xb6609e831e85af)))) (q (q (q (w 0x1b9217ac8cb0f35 0x2cc2ce87910e0a 0x1b6c382878685f7 0x18c01d806705f6) (w 0x243c04c844302b6 0x4f41df80110aae 0x2d7c1ff826d04be 0x1a1201dc2cd006a)) (q (w 0x70c465851b127e 0x1e6c0c4817f0a8a 0x2643af879d0f32 0x119c44f4063859a) (w 0x1ec45c287b504aa 0x18c059859d0ed2 0x26401d823d0426 0xee5348011059a))) (q (q (w 0x1da43c1807f0961 0x62415680628313 0x10bc1d8823d0426 0x161c5628b710076) (w 0x29144b3854b0aa6 0x29a4537825f027a 0x26459e801116be 0xee2ab890f059a)) (q (w 0x1f443bc80cd05ad 0xfb447f406395d2 0x16d456341898ba2 0xbd43af42d780fe) (w 0x200c37b42f58166 0x1de403f86db0ebe 0x1ef2182c099006a 0x10bc3c380cd0f82)))))) (q (q (q (q (q (w 0xd436d875f060a 0x26401d88930166 0x1f0436d4305859a 0xcae1668035063f) (w 0x8ec3cd81af141d 0x95c12c82130386 0x46c182820f0e36 0xcac03185cd1062)) (q (w 0x2643af80350db6 0x56c4124063859a 0x18c01a83050e36 0x2b141ca4063859a) (w 0x2cc2cd87ad167a 0xec166809900c6 0x10bc4034305860a 0x1edc29887130f26))) (q (q (w 0x1c0c20d83051066 0x2cc2cd876b0dce 0xd404c803b00c6 0x25dc445403b859a) (w 0x20cc2cd875e80c7 0x44403430596c6 0xd060ac89628657 0xd3615382ab0a45)) (q (w 0x143454482cd0b2d 0x29140c38aae86d7 0x29142be8a6686f7 0xdae1bd836b011e) (w 0xbbe19282ef0645 0x23c44a81ab1509 0x4f4413437b8052 0xdee1bd80c304be)))) (q (q (q (w 0x25021c4c7bb0cfd 0x24dc54243a38b6a 0xdee1bd8a44874b 0xec60f088e30ff1) (w 0xe7e1d8839f0bc5 0xece04783e7146d 0xf1635b86631615 0x1abc36488fd0de9)) (q (w 0x1aec0fe839e87b7 0x28740f343f58f22 0x17f42ff83ed0b6a 0xe7c28a89f704a6) (w 0x264129c5cb07ea 0x1e5c11e821302ea 0x23c1bd82410766 0xfd649b8ab2873f))) (q (q (w 0x6ac10843f982b2 0x225c1e2448d84be 0x123409e839f078b 0x8f404c855707f2) (w 0x23c3cb824102ea 0xe7e4b2837b0766 0xbd21d9c55707e9 0xdec11e82131366)) (q (w 0x2b1a17ac099073e 0x4f437989770312 0x26417a88b50eb6 0x1234522418986d6) (w 0x6261b5818906f7 0x26644bb8695158d 0x1d6c12f813d0de6 0x56449b8aae873f))))) (q (q (q (q (w 0x2cc17a87790312 0xe920c4c36b0132 0x16743bc82f582b2 0xbd21b5c8950f06) (w 0x8ec11e8029112a 0xe9644a83a485eb 0x47c5b080830545 0x248c3c342a3912a)) (q (w 0x1d7c3cd86f70db6 0xb7c18e806705f6 0xd241ff895b04da 0xefc151800901ce) (w 0x7444b385750aa6 0x61c0c781af0132 0xe9409e8153150a 0xa41b582f51366))) (q (q (w 0x62444a823b047a 0x1a4c2cc86128547 0x224c0ac893705eb 0xa8c44a869885f7) (w 0x259a1b5c18905f6 0x90430c880d0b66 0x4dc2ec80670186 0x17ec2da889b0d4e)) (q (w 0x26cc12b87b50bfe 0x1da43728701134e 0x84c44a822b0f06 0xa8c1d98153027a) (w 0xdae0c482fb06d6 0x259c2a5817f0a89 0x1e1c06182410c32 0x4dc48385d900ce)))) (q (q (q (w 0x17fc2fd85b51136 0x1b6c4d9810d04ae 0x16743bc875f0dee 0x4f40a9815906d6) (w 0x225415182130766 0xf12151c18905f6 0x4f40ad83e704a6 0x55c1c489b084a7)) (q (w 0x2642ab825301e2 0x84c0ba822b027a 0x3c6120848d047a 0x165c0788505073d) (w 0x2644b385750afa 0x6ac0c781af0426 0xa8c120823d030e 0x18a078c1890b3a))) (q (q (w 0x17a2031c13d116a 0x2e436142418746 0xec44fb81fd0a36 0x237c18082c50482) (w 0x116422183c500c2 0x4f4061817107ce 0x18c4d9815b01f2 0x15d42c4858701f2)) (q (w 0x6bc04c848d12ce 0xa8c0ba8187031e 0x291407880c30312 0x3e454c815a80c3) (w 0x39c29887908173 0x1da407c86e50172 0x227c22640b98e02 0x119c05c823d0426))))))) (q (q (q (q (q (q (w 0x259c2ba8b850a96 0x6bc4068099091a 0x29140c3818d031e 0x1e0c3b489b30f6a) (w 0x186151822b00c2 0x2645b181fd01e9 0x1c0c08689b315be 0x1dac363873d027a)) (q (w 0x1c405740b98b32 0x1ffc04c81c3028a 0x20f437289b315be 0x224c05c87690d8a) (w 0x6240b880610ff6 0xbd40c440618546 0x18459e40af80c2 0x1a5a030c0af112a))) (q (q (w 0x2b1c2e68831109e 0x2e656383da815f 0x3c60f285e90b6a 0x2e609c80b90cc5) (w 0x3e635e859b0d8d 0x56e00888251055 0x23a07ac10d01e9 0x53a0c4c0111026)) (q (w 0x8ae2cb818d8956 0x8aa0c4c4ff0312 0x62438d806109fe 0x474420418980c2) (w 0xd441ec883908be 0x2364480422b89fe 0x14e42c084f70e4a 0xf6442088b104ba)))) (q (q (q (w 0x8ac4d984ff06a2 0x1aec398878e8483 0x46c323840e84a7 0x94e129837106b2) (w 0x1b4c3ae85770e09 0x94e033809904a6 0xd3c2db87e713d9 0xa8e08d84110c8e)) (q (w 0xa8c33187070eb9 0x84c1298321058a 0x13fc04c80ed0472 0x2243e240ed86a2) (w 0x24e40fa80ed0012 0xa4c14a82910a76 0x105448d827b056e 0x904136811d1162))) (q (q (w 0x20f4115813d02b2 0x26cc0c4835107b2 0x3b603084ff0022 0x20c44cc88990f01) (w 0x1bcc09e8ac70b9a 0x2640ac89770eb6 0x4760308abf01da 0x18408e8825155d)) (q (w 0xcac059411d81da 0x264076811d0ef2 0x186030824f00c2 0x1f644bb880916a5) (w 0x64c04c813d08a2 0x2abc02988251546 0x10ac3bb875b0a22 0x14e030803b085a))))) (q (q (q (q (w 0x10b4029820b155d 0xea029c0610076 0x14e0308053008a 0x1492030c47b1559) (w 0x13fc57f40ed827e 0x6262ce8a92823b 0x235a0c9c42d0455 0x10bc054422b87b2)) (q (w 0x8e62bc89c68153 0x208a04bc171012d 0x5142a142418a1a 0x94e2158a54849f) (w 0x24a149c4fd0965 0xaf406040938496 0x3de1fd80f68183 0x87214ac50514f1))) (q (q (w 0x13fc1a3421d8856 0xc0628089b68547 0x3c20a8c42f02a1 0x13ec11c40f18b96) (w 0x27e09f809e8473 0x236a05bc0e7016d 0x136c0a840e78856 0xa0c039812482a3)) (q (w 0xc1ce873a824b 0x65c44280270532 0x135c33281e6804f 0x44445e8a76868f) (w 0x1d7c37b8adf1066 0x5fc3cd80530e36 0xc0c23585690472 0xec394808f00a6)))) (q (q (q (w 0xd6601d808e82ff 0xd64449859b02fd 0x224c0c6871a82ff 0x164c047859b06d7) (w 0xdac047417f82fe 0x193c313436b8b26 0x46c0d04389827a 0xb2c09e830b0872)) (q (w 0x184a1c4c38900fe 0x1dac1c4809915be 0x56c1b5859b16ea 0x23c43c88930af2) (w 0xec56480530b26 0x2afc1c487b686d7 0x1e7c3b5836b0e82 0x14c01d808f02b6))) (q (q (w 0x23c166874082b7 0x56c3dc8893055a 0x224c1ac415b8f3e 0x1bdc07e8748855b) (w 0x2afc3af83050f36 0xec047859b06d6 0x56c0bf8415055a 0x14f207ec0530606)) (q (w 0x2114018415b897e 0x269c2cc843082ff 0x1b1c2cc86c4855b 0x10ac1e686f4859b) (w 0x1abc4c785c286b3 0xd621b5c6ad0d76 0xd662ea813d0e5e 0x55c029836b00e6)))))) (q (q (q (q (q (w 0x3f4047842b02b2 0x107c20e860a86d7 0xf3c066827c8713 0xb3437287a70e46) (w 0x3cc59b427d8b32 0x13c45308a1108a2 0x14c181827d09f6 0x3f40ac8157027a)) (q (w 0x97457240f38af2 0x10cc029832702fe 0x3cc13ec0fd02b2 0xc416887b481e7) (w 0x88c3b44031934e 0x93406280bb0b4e 0x9fc4cf8b67083a 0x1a7440f87b300de))) (q (q (w 0x17342e8842b1346 0x260437589870f22 0x1c043d3872301e6 0x14c16689a70dca) (w 0x3f40ac8157027a 0x2cda037c27d0b32 0x8e42358a110c36 0x13ec278887714c2)) (q (w 0x14c181857900de 0x27c366406f81fa 0x2552079c717030a 0x1c64079424d8186) (w 0x55c2ca842b08a2 0x27c37140f381fa 0xbb412c81c30f1e 0x27e407d84e90236)))) (q (q (q (w 0x27e181845b077e 0x27c2c584ab0a79 0x231c40f892b064e 0x2e42e685d11062) (w 0x5640ab813d00a6 0x82c079872901fa 0x27e0378adf0132 0x5d431581c3160d)) (q (w 0x291406180e90e1e 0x16404f802d016e 0x2b7c04c808d03a2 0x3cc394813d023e) (w 0x14c181806f05b6 0x3f40ac887700ca 0x1ca4564828080b3 0x8ea02cc0f300b2))) (q (q (w 0x2a0a032c23d049a 0x53c23c8a45031a 0x1664037803100b2 0x3f409e843300a6) (w 0x2640fe80648063 0x26441628ac51536 0x1ee433e87ff0af2 0x184c0ac86c700a6)) (q (w 0x9640dc88510426 0x1cbc2e688310ed6 0x3f4381810f027a 0xd5c50840598062) (w 0x1c0c087813d09e2 0xcbc1c4406581fa 0x43c16581a1131a 0x1bc03287b680df))))) (q (q (q (q (w 0x1b1c02c85110b3e 0xc43ba87ab0e06 0x56409e843300a6 0xd64047403181fa) (w 0xc602980fd0062 0x1404102888d1385 0x1acc35f836b059a 0xc4033807f00e6)) (q (w 0xc607e805302b2 0x28e402cc0730fe9 0x14c18189770132 0xd0407e40658062) (w 0x196029837700ca 0x7d4040891f1551 0x2a040ed825f072a 0x1ccc4128065030a))) (q (q (w 0x2984005406f8062 0xc41bd408d8d36 0x1654046409f80de 0x24dc04f408d8b26) (w 0x234554409f8062 0x76c04f80530606 0x2044ff8716816f 0x10ac037805305ea)) (q (w 0x76c04f80b701fa 0x1c0c2cc8700813f 0x2e61a08098816f 0x2aaa074c0fd013e) (w 0x2040c287f50282 0x28e4037806505ea 0x3a4018809f0132 0x1da42cc876a813f)))) (q (q (q (w 0xb340a080ae81d3 0xbec074848d016e 0x1bc0188a3900ca 0x23c17a809f011e) (w 0x1fd2018c06f013e 0x19e41df85750956 0x4f402983350d5a 0x1960ac80310f2e)) (q (w 0x14c366824f0fe9 0x26428f81e480df 0x29140ba8187090e 0x18842f5865900de) (w 0x564032897d0c4e 0x14c14180310f2e 0x2643dd81e480cb 0x17ac5228175030e))) (q (q (w 0xc0c538897d0c4e 0x1be2ce871b00a6 0x54c09984ab1499 0x4f4032871b00de) (w 0x11fc1cc859d00a6 0xc42ab890f0ce6 0x1be0c3809880cb 0x23e0ba8a8303ca)) (q (w 0x4e42e883ed148a 0x4f40188557121e 0x2be5348798813f 0x27c52281fd00dd) (w 0x29a436086e1019a 0x155c4878168813f 0x1e5c05740cd8062 0x3342ce8031013e)))))))) (q (q (q (q (q (q (w 0x27c0ac80ae813f 0x33204fc59d019a 0x3ce12f80af94de 0x234a04fc065013e) (w 0x1042438485050e 0x147c0ea82190446 0xa40ba808f16c2 0x2a7411e823b0f32)) (q (w 0x1c6c109819f14d2 0x243c029825704b2 0x16743af80310aae 0x1744418865907da) (w 0x2b1c08685cd0b9e 0x4f42ce875f0f0e 0x7f40784041813e 0x15d41f386bb0eba))) (q (q (w 0x5d40c381af0132 0x1e5c04f80cd148a 0x3cc02081590062 0x29144bb806e8083) (w 0x164029830302b2 0x332037c05302b2 0x1fc39a808f95be 0x1674079806f00a6)) (q (w 0x23c04c40418082 0xad2037c05300fe 0x243c1f5804f1612 0x13e06180310aae) (w 0x14c0278ab70f21 0x151a027c3bf027a 0xffc004826d039e 0x143c027802d1142)))) (q (q (q (w 0x15f456285750b2e 0x259c0d785530b0e 0xc0c3728a4502ea 0x23c04c806f00a6) (w 0x33453487b10076 0x2d5c12b40098062 0x173414188310f22 0x1b1442b8ac7130e)) (q (w 0x1ec40048153134e 0x14c18180cd14d2 0x1e743b4806f027a 0x1f1c3c840098082) (w 0x1ec4522897d035e 0x174440f80cd14d2 0x242198811003a 0x104037803100a6))) (q (q (w 0xf9c37a400981e6 0x6bc37e857500ca 0x1cc01880cd031e 0x56400480530d5e) (w 0x242ce86f701e6 0x2652280090e02 0xf9c4bb8aab0789 0x6bc0c385750132)) (q (w 0x56452280cd02ea 0x1e5c004825f027a 0x2bc02983030062 0x1d7c16b8800805b) (w 0x2404c80b30dee 0x14c016825f027a 0x4405780cd15be 0x5644ac40098062))))) (q (q (q (q (w 0xc614182b8805b 0xc7a01dc50d1575 0x54c01f40418736 0x242a027c1030202) (w 0x3243af40538236 0x1d52032c74b0db6 0xe02037c6e51342 0x14b4185408f8836)) (q (w 0x137c03084e6813f 0xf601e80ac80c3 0x2b61c987c304a1 0x1da2057c009048d) (w 0x15fc29a40b38662 0xf2441d40cd8b22 0xa644bf838d0242 0x20bc43240f18a12))) (q (q (w 0x270c2ca85ae81e7 0x61207dc2031472 0xf442040fd8282 0x109c212817106e6) (w 0x28ba081c211007b 0x131208fc07503fa 0x1d4a099c2bb0a66 0x1d5437786b50cfa)) (q (w 0x1dd427587b682d3 0x1274250849f0e4e 0x61e294852708e2 0x2aba0aac05502a9) (w 0x1bec420418d80b2 0x10ac3f1878a831f 0x3bc1cb8a20839f 0x2400687f5000e)))) (q (q (q (w 0x1640d08aa881df 0x3bc048808d155e 0x111c20a842b085a 0x166420844b007a) (w 0xf6423e82f5039d 0x165401e860100b2 0x111c2258449082a 0xbd415280fa80b3)) (q (w 0x1fc34f80990716 0x28a43fa862d0d3a 0x3f406d80810596 0x234557857b1552) (w 0x91c2248415085a 0xf4300842b0012 0x1bfa02cc44b00b2 0x1b3a048c6c30282))) (q (q (w 0x172c43e807f0682 0x18c409a813b099a 0x103c3238641069e 0x243338247082a) (w 0xdc4216842b00b2 0x3be2158009048e 0x1dac07dc13f0e29 0x3bc1b887030dce)) (q (w 0x91c20a87bf0c02 0x111c02c80090cce 0x3ea077c42b0896 0x1b340c2808106e2) (w 0x24123866701de 0x16602c84150856 0x3be215899b015d 0x1654033807f1211)))))) (q (q (q (q (w 0x25f40bf806e81f7 0x2002037c073044a 0x32435b40fd8f66 0x1bc47582cd0d5a) (w 0x23aa037c0fd0506 0x82c26d40c98506 0x26e4125878481fb 0x1d1c43e86d70022)) (q (w 0x10b437980450eb6 0x686004842b015e 0x245758a950ead 0x17640e7c5cf0c62) (w 0x104c183813a83a3 0xdc40e786870126 0x240e887030dde 0x1b8c57c85ca8127))) (q (q (w 0x2bac34389eb0be2 0x24c36886e706e2 0x243338601015e 0x4455181a10856) (w 0x24cc183863e8127 0x1d0c1b8813f0e0a 0x24c36986f11462 0x2421580af0022)) (q (w 0x24e55181a10c02 0xefc141895f0ec9 0x18c40748683074e 0xdc409f85cf01de) (w 0x180436986f11326 0x10ac0048667015e 0x3be0498aa30342 0x257c57580c90ea1)))) (q (q (q (w 0x4f40ac844f0be2 0x199c30080af04be 0x32621580091546 0x1c0c377821f1285) (w 0x3240e780ed016e 0x2a8c3338601015e 0x2b8a076c42b0012 0x1b9436886e70b32)) (q (w 0x24c07780c901da 0x18040048aa30342 0x5fc3118a168127 0x15d2037c06f0ffe) (w 0x10cc0e1806f161e 0x173c31885b5015e 0x199c09d85d1103e 0x11403f842b0012))) (q (w 0x2314582897280df 0x2d2c2f3806f0ed2 0x10b42ca86670b96 0x1fc21586010012) (w 0x6f808a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1582191371073917348503010435743750),(3,15302197383),(4,183),(5,15302197387),(6,15302197395),(7,657604719695413264),(8,2040049),(14,1080934836585889873),(18,71939572589096243238879400),(19,39549218675788661169020582969810010286),(21,564567761451555793583522513031),(22,16175079569),(23,33853944677216247882252322),(24,31133049944370582357540886),(25,673463562581079987266189926414),(26,123160269013145),(27,83568722632727),(28,1080951879016120401),(29,932341891634380939),(30,1013431423535939737),(32,15033630753),(34,131956496654414),(39,65289373713508319360090246),(40,4827800336350776597638219981504648),(41,32438411853838),(44,15101321437),(45,203543699298603833271004418297796624095009789440016390),(46,1396163716932059174),(48,9224444022773874507944),(49,594273484477192838319001878550),(50,8264961083725534986272),(54,576493191587774490),(55,4868352777064934667055769730809903),(64,1376314),(70,129207583228072),(71,316942876781513336416477904925),(72,128652524994593),(73,123710024843433),(74,1396207703839662130),(75,8892389113149722820777),(76,1425454),(79,1634850650502807566),(82,1558296054108479517),(84,8523368657784717525126),(85,127242468005662085500534803),(86,72846562326920966230974664),(87,1753174),(89,1080917242319331386),(91,136355549028380),(92,15100682286),(94,199027308986435),(95,132506923614382),(96,7711644334306893152402),(102,1130536013192208592),(110,265739867550564366),(111,1288077325875019790),(112,1771099123350495248398),(113,72846193360510996046315680),(114,1585329197751664657),(115,69521536658088626178605256),(116,136355549028410),(120,4685801187111718704443066500636811),(121,190769227292698),(122,17833426938439130822189073),(123,1058471271858905241),(124,1117015862554927120),(125,1004399485336018959),(126,132506654998697),(127,8892357587953002414240),(129,72543851207102105679765648),(131,19940691831599649017217128282678812719),(139,14351864159359312551942),(142,1085495068646301872),(143,279805581928444819058503049233),(144,1026944424327389391),(146,31133049957884130555592721),(148,231454983077938),(149,819750800968704143),(153,1049465171041722536),(166,123155504037921),(167,16846299368),(168,5030634339535233630037563217084592),(170,121509860958351),(173,8892393607402762928297),(178,91819019944070),(179,94018043199622),(180,8855491097758611922998),(181,124804368777350),(183,14905419600110310195234),(185,194620672491619),(188,2089335797133173826439968242941962),(193,10846928735012546469894),(194,1376284),(195,500936854921891544670650188451273482043436),(196,12987016787981905428497),(198,113260973129743),(199,123709890822172),(200,132502963740840),(201,132506252337312),(202,1932092074401251350),(203,69823804979453883109982342),(204,8191286724913870004366),(205,1035911484024741930),(206,1035927981531652230),(226,2170465435547780508135207559380998),(228,163425616307353245215308726278),(229,10994736881380184383498),(230,9224435015571264102539),(233,71939720379246906414063787),(244,100067437764751),(252,70376529477682),(253,1288072927291588630),(262,1085494517682217105),(266,1663117),(270,68917073721255861844885649),(277,74962293218737005958660296),(284,1085496717980844236),(287,116009685147786),(288,70730351734178520023285898),(289,1058470170803429546),(291,14362787926),(292,8412728729588001734816),(297,8412728725739174199456),(304,188022327369750),(305,1121521666642010272),(308,1558293301570953227),(309,1121521666642026703),(315,1558286154745438227),(322,4503229787095226702500020244135953),(325,12027664488512367419398),(326,12027736546106405347334),(327,487301631484064890391735115939970007236679),(329,8892371100401353334960),(330,619042866131243591819385503887),(331,9187519002281500024982),(334,8523395679932774531207),(336,69521425955103986492752072),(337,74962293182703809349656776),(342,136355549028379),(343,16711835794),(348,2914918868504595922966),(352,963148483613934191257938182154),(353,70126110266377529170600072),(355,522465389490659357),(356,1080987069696835665),(358,1117024658647949328),(359,963853889651286074),(361,262473514573395310948597170186),(364,88520820523067),(372,24830951459),(375,8781650092016235233422),(378,136355549347969),(382,596759038323855116733842325664),(383,15905955978),(384,1085496164869333158),(386,9150639026029722607659),(392,1026942225639629000),(394,8670969627573977489550),(398,936862535504150670),(404,12987084341975443939360),(405,1085490669324083278),(411,1666390692912095282),(412,122407908650548009959440401),(414,8892330556458291216526),(415,1819518574713471015),(416,15100928145),(419,32644945066118975328665614),(420,1026937277300465809),(422,13577380161132188737607),(423,3547423),(429,117657945169943),(430,100062068449334),(435,1080987070167130256),(441,1026944424662892697),(444,72846267160999738832773327),(456,123709823770769),(458,132506923581614),(459,14832279698),(462,69823878775441777262977166),(464,188022394642502),(468,71939498959767378251604110),(469,1085496716772884681),(471,1288059731944095769),(489,123314123386405014953541657),(491,32341717509559933328547854),(494,13726043988679308509266),(496,16846364904),(497,1026940026482163865),(501,1121521666105204940),(502,3481903),(504,16711950549),(510,132506923622569),(513,1117015867252219962),(528,247605539200129040543652315146),(529,123314123386407213708361757),(532,247607957310063223079140941863),(542,33853944681719847509622818),(543,287233222569890881542723854378),(546,9150666051479267893455),(550,1414189110826254383),(564,1917155),(565,1884387),(566,130307833077937),(569,8892344075503443116185),(576,1085497266461343889),(581,12987052816778052313120),(583,63777513365559),(586,127558852591782),(593,2454431560583041301546289728946210),(594,8634004018600735932430),(595,103375185313602399407554632),(596,999917328803635350),(598,1071983720276607150),(599,1053942371987087403),(603,576519582752784426),(605,71939498950755776856178823),(606,14362001441),(609,1117024664621465768),(611,1117020816129196200),(612,1085495069048963248),(621,1085494517749383337),(631,1639371844329504812),(633,441401147832811542),(650,72544182901655031775617067),(661,3800295021801906585622),(663,15089733922307694616582),(664,391845605993062425),(671,999917878962192582),(675,75566571647587285265105034),(680,1675405039931916340),(682,1126036262123962580),(686,70372703944730),(687,124525262923408076350095440),(692,1126036262459506893),(693,1823994135250690054),(701,12215189558),(706,8781704118167319928967),(711,3473536),(720,14351864145614343323654),(722,14499438098204019736582),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,1026944424998019217),(728,3449143),(730,3514655),(731,3547451),(732,3383424),(733,14315123789751604543522),(734,132506520781007),(735,4722848400468722704410),(736,3481873),(737,3539072),(740,3416349),(741,10201727009),(747,3187015),(748,1288061930967343126),(749,137454927225047),(751,14647165200672710262850),(755,1771099123350495215630),(757,3547439),(758,589326561757607511421084901543),(759,16624574905800796888285198),(760,19193397270),(761,104580717400733504317603866),(762,3547447),(764,3947868971642804027406),(768,27),(769,1035908187906162790),(770,576491542320398358),(771,2028448957264014187361744988487686),(773,14942313105852063088706),(775,80273610948636),(776,15052993570294320398402),(779,157234122375182),(780,8523422700980246069390),(781,132506990731433),(782,2066283055127843749902),(783,3948017610773687296014),(785,1504311682318065711),(786,3514703),(789,1053922586415644778),(791,2842967),(792,3449175),(793,69520872399639044158505094),(794,3514711),(796,9150643531831796465864),(798,1026942225236975816),(802,3514715),(804,113253590360079),(806,3514721),(808,68917073752780512433537177),(809,557140121030885104059314028558),(812,3449191),(814,8781546491630270398599),(816,596756016009306079611753595033),(818,2973999),(819,117659959230487),(820,3948044635120364806186),(826,8302034751047790600395),(828,3247018808625516978190),(829,8781650092566124257351),(833,188022394642454),(835,1562815596989997111),(838,16711065689),(839,8191327264458147504329),(840,1508772401461272598),(841,16107503728),(846,3416411),(847,3408000),(848,3440768),(849,1085498366912733360),(850,86446497957022803459268662),(852,235851150450710),(856,1126030764498788554),(870,11275534360),(886,100059182276633),(898,396364598112100366),(901,819735405792378934),(903,80273610948666),(909,15033761888),(911,15033565217),(912,128106460790951),(916,137455128600798),(917,1040428282691272873),(918,1612347497450889254),(923,414371851608080410),(924,1288142746280001558),(925,8191327264457341853834),(932,414371851608080413),(950,71939277616849043687317702),(951,137454725873839),(970,4722830383870988599310),(983,6510034977),(985,1117024664419311718),(989,8264925050529462878257),(990,70372703862806),(991,136903694557344),(996,2941231),(997,1013431976446206097),(998,8302034751047790174353),(1001,9187505493132355174560),(1002,15033171995),(1003,132506923376816),(1005,827011049595584393299989028878),(1006,576509136654090295),(1007,576514084792107040),(1008,576514084792041504),(1009,70374918905882),(1010,576514084523606048),(1012,3481959),(1013,576519583088295974),(1014,1035907085977903119),(1015,544999334170386520),(1016,614090803816416130059610947782),(1017,8781623074816718921863),(1018,11275468816),(1019,1292565532004139034),(1021,1117024662808698958),(1022,11142297321521979711530),(1023,1117024664687747178),(1024,3506304),(1026,1288077326143643680),(1031,11142315338119512449038),(1034,1288082823433101326),(1036,136904768675993),(1037,1085491219751624864),(1038,188022327394326),(1039,3481935),(1040,2744448),(1044,1504246261309030447),(1045,136354475606145),(1046,1071982067519447182),(1047,2842939),(1048,3416379),(1050,15436415078),(1052,1026944424595808416),(1053,1040449725382910154),(1054,125359426756761),(1055,123314123386405015691821122),(1056,125359426871496),(1059,16779092188),(1062,1292563883072307222),(1065,4722830383871055749134),(1066,2810191),(1068,136905573982361),(1069,8301854576272678174774),(1070,14315123807345938333762),(1071,28789964814),(1072,2176968032516785356826),(1073,2176963526167573512214),(1074,172627285434394),(1075,137454457462991),(1076,1396148323836420134),(1077,3947868970543292301326),(1078,1026944424931434711),(1079,71939277589827445923061902),(1081,1085491220087185486),(1085,1117015865105063990),(1087,157233853997081),(1088,1053965464549842987),(1089,995414275643351176),(1090,1040455773166624934),(1092,1117019166458519654),(1093,1771099121151471960078),(1095,15435874331),(1096,70370891841550),(1097,136355549806721),(1098,2040037),(1099,1080943079298834479),(1101,3449203),(1102,792665972829011982),(1105,1085498363892047977),(1106,576527279736946744),(1108,2028404384168011861222355525255174),(1109,3416435),(1110,2941243),(1111,172627285434410),(1112,1085491220020134095),(1114,8855364976073895190575),(1115,1053942375476846643),(1116,1666385743700254775),(1117,3481963),(1119,932341341543014542),(1120,9150661550628553851092),(1122,569507429804526140724150132768),(1123,3416427),(1126,8412728729038246043855),(1127,1076474122610204806),(1128,8486322008206566809616),(1129,29922832695026112912244742),(1130,1121523315976298665),(1132,1026944424662982860),(1135,1121521666642092236),(1139,14832787602),(1140,8855473083357954695207),(1142,1310769),(1143,1085492869623087313),(1145,1013431976446238880),(1146,594283460808807674216722301128),(1147,589328375662908828270603133070),(1148,1013431976714641568),(1149,137454792941781),(1153,819750799357165583),(1158,1013431976714674321),(1160,157783878352922),(1161,576487143736950822),(1162,19193397262),(1163,2066283061724913541134),(1164,1085498367919587497),(1165,71939720343210412343918790),(1166,1288061931168702486),(1167,3947868970543292325902),(1168,31131869222130632009891854),(1170,576504186167099418),(1171,522471439019425866),(1174,125908511481958),(1175,1121520017173315792),(1176,12322934004626561294353),(1178,1540287703248658454),(1179,11342708881),(1184,1288108661419540502),(1186,1288072926284922897),(1187,576490992228941846),(1188,69521425955105635693084872),(1189,569519823360496332880223518854),(1190,1121520017039089872),(1191,157787704016978),(1193,1288077325875019802),(1195,13208413754460270772294),(1196,16174547089),(1198,1040450275608486038),(1199,136904701575337),(1200,118761685901513),(1201,11745362065),(1206,1085495068377874608),(1207,50180385245266858240042181398203031566),(1208,75264118786712700272099528),(1210,1013431975439179921),(1211,113259361722383),(1213,1044962122311327951),(1215,1040450275608510671),(1216,1288072926284955665),(1217,576504186167099414),(1218,8486511180284925698087),(1219,2951834874649145196561),(1220,1288061932712206361),(1226,1540279456911474743),(1227,4169319985712596197393),(1228,13825064987),(1230,70370891874326),(1233,15772475614),(1235,16107044891),(1236,16711917781),(1237,589328980125800619537413562570),(1239,1914088670873903174),(1241,15772401871),(1242,125356205269127),(1243,1071985365987221670),(1245,1121530462936506572),(1248,247614305093061503154592694290),(1249,1071982067452338344),(1253,136905372786904),(1254,1085464278963937319),(1255,576504185160417297),(1257,1288077323928805393),(1259,71939609680763667063554182),(1260,16711876821),(1262,2068998919981883390543564107759622),(1263,9224471047120954818764),(1264,3039579),(1266,576519582350196815),(1267,1085498367919333575),(1268,190221686292539),(1269,1558304300445851707),(1272,1071982067385172110),(1280,190229672329275),(1281,8892357587952868188320),(1282,122060220801225),(1283,1040453574210543817),(1286,15033147450),(1287,132506923630768),(1289,1504261104783188038),(1290,1504261104783187982),(1292,1035927977034801206),(1293,1026944424327389329),(1295,8781704148403956867241),(1298,231453774987314),(1299,72846193360510996046348500),(1300,1558304301116940314),(1306,1117015867252736089),(1308,11745435808),(1309,1080981022584717456),(1310,190221350682650),(1311,70428415494743934782554318),(1313,16443400338),(1315,15772401839),(1316,1085491219280551951),(1317,1071984816164249742),(1321,8486321995566612815926),(1325,11342651537),(1339,1630361895557521450),(1342,1008919572671488015),(1343,203417436569687),(1344,1859752),(1345,15302197415),(1347,190229135458330),(1349,1666385743230418971),(1350,137454457438383),(1352,123615100178949695544115210),(1355,16711819465),(1360,1013431976445943961),(1361,15100936345),(1362,1121523865665380513),(1364,15704850538),(1365,70372703862798),(1366,15302221992),(1367,13825802318),(1368,1288055334098911249),(1370,8486430115490425069607),(1372,1914089222441812010),(1376,136905574064281),(1377,1013428677307007121),(1379,1288061931168702478),(1380,137455128527023),(1381,229252134264858),(1382,265735469504053262),(1384,14351864157160289263626),(1385,8412728726838752960665),(1388,68917073752787110309036239),(1389,648588718239907862),(1393,70372704051226),(1394,132506923434160),(1395,235299448217626),(1397,157783878459418),(1398,16712106089),(1399,1288059732145324039),(1400,132506722099345),(1401,10552465430855173922848),(1406,70370489188366),(1408,1026944424931369105),(1411,1734183115005916004366),(1415,188031051685910),(1416,932341341543014539),(1419,1121521666038005929),(1422,16711917784),(1427,9187528012779088347305),(1428,1080943082922696719),(1429,589329584920792334981152489639),(1430,13208350699117684908079),(1432,188029843734615),(1453,576514083785015322),(1454,12214255643),(1455,136903694672041),(1457,1117021362126258219),(1459,856684733725530249477381898246),(1463,576519580135383087),(1466,128650914431082),(1468,3948067145970132377647),(1472,1040455773703184544),(1474,1080992560945946667),(1476,15368413211)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2209581 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a43b283fb12bd 0x36c57e8141024a 0x1bc43a186b706e2 0x20a419384628193) (w 0x125c234827b01ee 0x16442385951702 0x1d42076c1570b26 0x864111874d02f2)) (q (w 0x9840f280ed10ca 0x18c41f6881f04ae 0x17440dd81c11062 0x4ec56685cd0b9e) (w 0x6ac0d9806f0192 0x7fc04c807f03ea 0x24c104820b008a 0x10ac05780090c02))) (q (q (w 0x41407b875281db 0x21ac07680c301b6 0x1fc03781570192 0x6c40d98099008a) (w 0x7fc104820b0356 0x164423809303ea 0x2421580af0b26 0x27844f540458c02)) (q (w 0x180c10f8371066e 0x15ec0408aa913ae 0x234005800d000e 0x16545418a81155e) (w 0x164c02c8847085a 0x114004842b015e 0x16605a837c808b 0x20ec19180550151)))) (q (q (q (w 0xa3c24140558fe6 0xa240c0848880df 0x1a0c31780a4811b 0xbac269409386e2) (w 0x68c24240a585c6 0x119c3b240c98352 0x28643a940ed8ece 0x4162f081ca81df)) (q (w 0x29dc02482870c0d 0x294153837506da 0x27942338a29061e 0x22ec40f82cb142a) (w 0x49640086450b1e 0x5fe1b8868713d1 0x206a0c0c68b0aa1 0x68626184c7057e))) (q (q (w 0x11d42378a7f0f11 0x6a62cd8b748347 0x11720d5c0450b5d 0x17b20d8c45f15a6) (w 0xa644bd88850a66 0xa425d41cb89fa 0x4ae44281970256 0x9a0e7c68f1291)) (q (w 0x1c0a013c92d0a12 0x58c26a41d18222 0x92c426421182be 0x2ac2109c0cb075e) (w 0x243446f42258282 0x1fc029423b88ba 0xfec550423d8386 0xfb44b780f4849b))))) (q (q (q (q (w 0x1842127cac70ba2 0x1f7c3f28417065a 0x2004326832907a6 0x98617e845e84a3) (w 0x191408a82771339 0x55c0d842779002 0x23dc23041b1885a 0x6bc4db427d885a)) (q (w 0x66402b82408503 0x7c439083228507 0x2a2152c53b051f 0x11741b280f10056) (w 0xa92015c8d904a6 0x55c32840a98a02 0x9b427b822a81e3 0x5160a289448457))) (q (q (w 0x177c10d836f0a91 0x10f433786710b42 0x7640d3851709de 0x244c1558047002e) (w 0x170c2f5872d03ce 0x1a7c455858f0fd2 0x11e23384b705ce 0xf7c1f286df0c71)) (q (w 0x13a446041a787ce 0x210413d834d0636 0x19dc3f4806f12ae 0x1fbc2dc858f0a9a) (w 0xe6436e8599093a 0xb841f283bf0856 0x1b7c36b812111b2 0x7661f386e707be)))) (q (q (q (w 0x26210dc6df0545 0x61c0fa81dd03da 0x6e40eb8175054e 0x2304242895709a6) (w 0x1fa445d806f096e 0xb1417882f30cee 0x16e42c7854f0a9a 0x166424e87ef03b2)) (q (w 0x1b84233821b0dca 0xf941df83990dba 0x236417083e70dce 0x1b8c1ef86df0dae) (w 0x54400481e880df 0xf942348445110a 0x484037839d07ce 0x69c36f86d707be))) (q (q (w 0xcd40fe83d680df 0x1b3c03a87290dca 0x69c371806f151a 0x10ac48686ad0da6) (w 0xf9436f884111b2 0x163c13d89ae82a3 0x14442cc83350fe2 0x81411e86ce830f)) (q (w 0x13dc5018539027a 0x11a40c386e511de 0x243435681510b22 0x1b9c1ef88d90856) (w 0x1b4c03786e307ce 0xf9436f8841034e 0x61e234818682a3 0x16b427681bf09a9)))))) (q (q (q (q (q (w 0x22ec4ab827f0c22 0x196411480c90a9a 0x1a8445287ef0b1e 0x166424e84670da6) (w 0x1b7436a86cb0dca 0x1b7c46c82e1077e 0x1b8403781a70dc6 0x1be1f386e702a2)) (q (w 0x210411585910ad1 0xf9c0a888d907ca 0x1b7c1ef806f11de 0xd4414c805480df) (w 0x284a02ac4fd0856 0x4f415c41a79042 0x165c28086cf0596 0x1b5c13d80ff0186))) (q (q (w 0x1b8c29f82b7019a 0x23bc42089610756 0x1b7c037842b144e 0x89c2a684a2819b) (w 0x152437380a503ae 0x15bc509848309a6 0x207c3f488bb1136 0x19a432186410a96)) (q (w 0xee41b4840d124e 0x1b8c23382cb019a 0x9ec15b86d70756 0x1b54365853f12c2) (w 0x210420a88ef0dc2 0x1b7c037842b144e 0x33608786c8814b 0x4f411c86e30ca6)))) (q (q (q (w 0x9cc23586df01fe 0x116c1b086ad00e6 0x109445886d70856 0x1b8a052c06f014a) (w 0x180403986531346 0x15436b80ff027a 0x210422d83610d5a 0x10ac36f80a5140e)) (q (w 0x1f6c4a2405580de 0x43414240a580e6 0x56436486ad1476 0x1bc215845d027a) (w 0x1b4c19380550dae 0x10ac5028364821f 0x1f2c42041d985ee 0x10ac36f810f03b2))) (q (q (w 0xeda087c05500de 0x173413d869d1402 0x1cc0868ac7130e 0x56436486ad066a) (w 0x116c2308415027a 0x1bc21586d7021e 0x43e36980550dca 0x1b7c037845b119a)) (q (w 0x1b7c087826b0856 0x257416c802a821f 0x1b7c1a5834506a6 0x1664369806f0856) (w 0x43c37380550dca 0x28ec0ac82488057 0x1bc21586df04de 0x25424a41d980aa))))) (q (q (q (q (w 0x25615982bb0952 0xd94479813d0149 0x76450d86ad012a 0x20041a785f50c4a) (w 0x10ac36f821f0b86 0x1b9c2cc86d300de 0xc9c00486d1021e 0x154372802b0dae)) (q (w 0x1bc36f88388057 0xac50280e6812b 0x254215806f08ba 0x22fc2868024812b) (w 0x1b403386d70372 0x43456380991302 0x56436486ad03fa 0x14a40fa8095027a))) (q (q (w 0x16e42e18677069e 0xc9c01586e1093a 0x15437285990da6 0x24368810f0dce) (w 0xa442868322804b 0x2ac442080670132 0x1b7c2e1834f158e 0x116c08786e70b32)) (q (w 0x4340ac86ad027a 0x9436984610d92 0x154372842b00de 0xac4e786d68057) (w 0x56436486ad021a 0x16640128461027a 0x1b94369810f0dce 0x96215806f00aa)))) (q (q (q (w 0x16dc43489cd04a9 0x1cda015c21f0bea 0x217202ac1c30596 0x1b92037c4170832) (w 0x166c2ce86e70022 0x2960228596812b 0x39e35a80730e8d 0x43e3aa859d0e95)) (q (w 0x3d204ac0950db5 0x1ad43a987430386 0x22020ecc0990dde 0xc140088b850b3a) (w 0x64c3ff41e98132 0x1b0c1a981590fa6 0x1e9403f80710f02 0x45c06e421b808a))) (q (q (w 0x77c0dd815f0b76 0x1e8c214817b02ee 0x26425781c30ee2 0x16740d440dd8012) (w 0x6a600887b4822f 0x1d4c37f811b0425 0x21b450142138012 0x84a113c04501fe)) (q (w 0x84e0048753043e 0x11cc07f88410cc1 0x11410986e302ae 0x76c3b381a916c6) (w 0x1ed408b879b0f4a 0x37612280dc8353 0x32c127888b122e 0x1bfc36185150436))))))) (q (q (q (q (q (q (w 0x4f40ab81590dc6 0x1e8c004875303b6 0x6a428887670ee2 0x22da109c1170f36) (w 0x8ca115c7670012 0x16c4115823701ba 0x86c06586170b9e 0x1d9c004875303b6)) (q (w 0x37637181170f36 0xfec0d5810308b9 0x1ffc022821301ba 0x45c3cd81a90a22) (w 0x7a206ec1db0f4a 0x4fc378410383b6 0x28520d4c415094a 0x1b4c03a80d10d22))) (q (q (w 0xc9c1b083f30d6e 0x11407f845f01c6 0x89c12381930eb6 0x25b20f4c7630012) (w 0x1d40d44213841e 0xafc36982130d6e 0x109c420845306e6 0x64c07f875b03d2)) (q (w 0x1140ed8b6301d2 0x70c3b18009095e 0x187c12341a981ba 0xacc35b853f00ea) (w 0x109442084531436 0xc9c3b18045082a 0x285442a868283d3 0x1d412386d301a2)))) (q (q (q (w 0x1adc1df83e707f6 0xc9c0f4823b08ba 0x6a413187d30eb6 0x70c00484af0ec6) (w 0x7120d4c04501ba 0x5dc0bd8221042e 0x40a0f4c2350466 0x16c40f441a98352)) (q (w 0x1d5a109c1390b9e 0x86e00487550b32 0xe0c19c80330c15 0x2ac091812700be) (w 0x5bc0e280bb0212 0x6f40af8917048a 0x222c0bd81770b9e 0x17442e085cd0b92))) (q (q (w 0xce03880cb0272 0x16c4019822d03d1 0x1c409c888b0b9e 0x1bc435b88970196) (w 0x2e140ab81590da6 0x12bc3b087590206 0x4f406e81c30012 0x92c10940338352)) (q (w 0x1b4c35b8b6300e2 0x40c0ab81590022 0x70c0ed87610eb2 0xcc0d4813d01ba) (w 0x17e1ba80aa8067 0x1b4a055c0090e85 0xcc065810302ae 0x3740e181a90156))))) (q (q (q (q (w 0x2ae08b879a8067 0x2bb43fe87c91659 0x40e065802481bb 0x245207ac14101e9) (w 0x14a084c6010fee 0x2dc07481178282 0x8414f4123859a 0x4344314021836e)) (q (w 0x1c448186af0d6e 0x49e0ed8009160e 0x1daa09cc9210335 0x1ff20b7c75f0b36) (w 0x9542fe83ed11da 0x24444c4419b843e 0x1c408b41a9821a 0x279c2bf8596822f))) (q (q (w 0x109c42084ff1236 0xa4c55a41b7808a 0x32c2f38b0703ea 0x3fc3e5813d12ee) (w 0x1b5c00487471082 0x21cc022842701e2 0x344049875a837b 0x6f41df886d048e)) (q (w 0x6dc3a386f30dae 0x114019800901e2 0x6de4398427082a 0x21cc0db85bd0ef9) (w 0x11e40a78846836f 0x64c12e811c837b 0x7d42648ab48387 0x25dc06585e7160e)))) (q (q (q (w 0x4f40ab81590dae 0x7a6004874708be 0x1ae437981170eb5 0xcc02281e906c2) (w 0x1d6a0e1c1b70386 0x29244cc8037159a 0x117c071824707e6 0x6f4022822701fe)) (q (w 0x1d6a01bc0090e8e 0x25dc1258917043e 0x4f40ab81590dae 0x243c28747006e) (w 0xde0db80110066 0xde425a84690255 0x22c427f81bd0012 0x18dc1a789408257))) (q (q (w 0x13fc48d827b103a 0x91c333840104e6 0x22c409e82bf0256 0x64c41e83510722) (w 0x6dc0de81c3006e 0x440ed8009008a 0x4ae008882a806f 0x82c095419381fa)) (q (w 0x121c33d8346836f 0x14ec29c849b09d2 0x79c2f28659036e 0xcc0c9888902fa) (w 0x24008887b0156 0x64e01b832b09fe 0x126c27489191055 0x19642338b2d09aa)))))) (q (q (q (q (q (w 0x79c2f185e5118e 0x2ac019888902fa 0xcac27f800910f6 0xdc00880f900e2) (w 0x4430d882a836f 0x5bc08d889c8387 0x6dc01981c308da 0x4407c80710326)) (q (w 0x12d40954193806e 0x5f413d8889092e 0x28d4583867902ea 0x2540a682470cce) (w 0x1c40c98035085e 0x21ec01981db01f2 0x4419584ff0012 0x2bac09a40f9806e))) (q (q (w 0x252a09ac0cb0257 0x14417f82150006 0x32c58380670142 0x296c12f8095027a) (w 0x12fc0da888902fa 0x12041aa882b041a 0xcc07c820f15e2 0x13fc004801110f6)) (q (w 0x95201bc0370656 0x14610f872d115a 0x22240048b7910f5 0xdc055816f0c36) (w 0x27c26b40a18022 0x79c33284d4813f 0x27a07cc17d08ce 0x136c193814d8596)))) (q (q (q (w 0x13a403f80f91112 0xdc019820b0142 0x24008887b0156 0x152050c0111056) (w 0x217c2f440558222 0x32c0d586cc81f3 0x43408b8acd0fea 0x15ec0de819380fe)) (q (w 0x6d60c280810012 0x6140da841500a9 0xdc0198aa90102 0x23bc0ad40558142) (w 0x284212858b1082 0x56e02a820b02e2 0xc9c0be80fd0ec9 0x1924165809f068e))) (q (q (w 0xcc00487670e86 0x27e02a80370606 0x3f622f813d00a5 0xd840a6809100a5) (w 0x27c03f80fd064e 0x28402280370066 0x27e0ad858d09d2 0x27c2c380110aa9)) (q (w 0x194c3b340fd82b6 0x4f40a6c60100a6 0x1fc07e88fb01fe 0xdc019809f0b0e) (w 0x1540b880a1008a 0x116403f814c813f 0x160429c825f027a 0xdc019809f0b22))))) (q (q (q (q (w 0x15410580a1008a 0x225c10f8108806f 0xdc019860101c2 0x1ad40fe81d880ab) (w 0xdc0ed80090eaa 0x1da42ce875e813f 0x1c042ce86f68143 0x135c28c803881c3)) (q (w 0x117201cc2cb0616 0x55c56083fb0b12 0x4f456340fd8b2a 0x16d40f181f504be) (w 0xcc2fe85ff07da 0x43c05080e1115e 0xdc019800901fa 0x2a8c0fa891e81fb))) (q (q (w 0x224c3ff80e9016e 0x1c6a07ec03701fa 0x252084c6930b3a 0x43c05080e10352) (w 0x3f401b80330012 0x7d40108494829b 0x860f381e302ea 0x95410f81110ddd)) (q (w 0x1a0a0adc00904b2 0x56c3a186d301a2 0x178c2f288310c62 0xf9c1fb82470042) (w 0xcc004895f077e 0x16440a6886701fa 0x9ec290830c8043 0xfb440f849503c6)))) (q (q (q (w 0x9542fc85fd02ea 0x15ec5548aaf043e 0x219c01080810d26 0x164401b80330012) (w 0x5f42fc4021829a 0x15ec5548835043e 0x7f447440fd8102 0x240f381e311a2)) (q (w 0x2cb20d4c0370066 0x3b43b284d50a26 0x56c3b487670e86 0x179441888c70cb2) (w 0x16241c881a90bc6 0x24010850f0ae2 0x53401b803303b6 0x56407c81a88043))) (q (q (w 0x3f40d9825f027a 0x3e6010814d0012 0x6142bd8193155d 0x3e443384b90102) (w 0x240a6802108f2 0xb32010c5910066 0x224c0198159022e 0xe43fd40f9806e)) (q (w 0x79c0be87b310ce 0x17f41f6881f1176 0x10cc07c811104b2 0x86c3ff80e9016e) (w 0xdc01980211126 0x1d43fd40218b22 0x224c4868345059a 0x23e422e845f11ea)))))))) (q (q (q (q (q (q (q (w 0x842c88595108e 0x1eca01cc0371126 0xb2c3fd85090336 0x3e401c84150e92) (w 0x1ffc10d803301d2 0x25da01cc037016e 0x974104807584c6 0xe601c81710042)) (q (w 0x1adc065821f024d 0x1c446886ad0d6a 0x4f40ac89770a12 0x2401c825f1546) (w 0x1fd201cc0210066 0xe4010815900e2 0x14240cd883481f3 0x2042bd807f155e))) (q (q (w 0xe401080330012 0x1674594403981f2 0x218a07cc0710d7a 0x3f610f80950196) (w 0x2840708a5b021a 0x29f428489850212 0x8407c8009021e 0x3f2093c0370072)) (q (w 0x1a4c05089a714b6 0x14244748009021e 0x3e4093859d0f06 0xe4004802100fe) (w 0x152c06e4021806e 0x1ec201cc467087e 0x124a06ec7990b3a 0xe43f640fd9656)))) (q (q (q (w 0x49e004813d118a 0x4f409ac11b0269 0x1f4c580823a829b 0x27a0adc04502b2) (w 0x56c00486b50282 0x243a7810f0dde 0x12b43d0409f806e 0x1d8c35f81fd0072)) (q (w 0x76c00487a50f52 0x27c01080370066 0x126431188b48327 0xfb440f81a903c6) (w 0x9542fc85fd02ea 0xdc0198469043e 0x148400e41b58042 0xdc4bb81b503c6))) (q (q (w 0x87c12a85fd07da 0x9c333401d8066 0x2423f83f11282 0x1b02013c04503b6) (w 0x1c4093851f165a 0x4f401381a91652 0x16d400e8263107a 0x17f42ff83ed0fd2)) (q (w 0xdc019821f04aa 0x10cc0c98469013e 0x1c40a08054803b 0x9e04f86f10d6e) (w 0x7437f81170d85 0x234a00ec033004e 0x91400980c700d6 0x8dc0f3854503ee))))) (q (q (q (q (w 0x5d42a581e110d2 0xcc25c84930ae2 0x9e0cf821f0042 0x13540fb8245005d) (w 0x119c01c810709b2 0x1dcc362802701ba 0xdc01987230f4e 0xbe0cf80ab0aae)) (q (w 0x1af401c802701b9 0x76c017859d0f76 0x9e05580370066 0xbe01b80f90351) (w 0xfbc2488b31048d 0xbc4af84b9077e 0x16c444d8027012a 0x17ec1f688bb0c6a))) (q (q (w 0x87c12a85fd0bfe 0x11a400e80a10212 0x8401b80330012 0x296c04a401d813e) (w 0x9542ff85b51312 0x28408480e1043e 0x7404f80370066 0xe428f8050804f)) (q (w 0x1ea43b187a102fa 0xdc019815b0f4a 0xbe013801d013e 0x2401784ad02b5) (w 0x9c00e802103b6 0x9e0b882f4803b 0x36c12381ab0049 0x224c10d80090276)))) (q (q (q (w 0xbe01b801d004e 0x1fec1a9827d0721 0x564017806700fe 0x16d44c48225059a) (w 0xcc156825b0bfe 0x87c01388930042 0x7405b821b01d2 0x862bc801d806e)) (q (w 0x91c03a85cb0e09 0x56c00483bf07ce 0x2c5568546805f 0x11ac01787bf11e6) (w 0x84022801d1346 0x237c2c5845c8043 0x11400e802109ea 0x47c36b4021912a))) (q (q (w 0x98c37083270d5a 0x1144d187d302b6 0x9412380110dca 0x2401086df0da2) (w 0x93c12b4021803a 0x17343698831021a 0x91c03881fd01be 0x9435686c90dca)) (q (w 0x2436886d50dba 0x840088159027a 0xce4d1801c805f 0xde00488971189) (w 0x18a01cc4551639 0xc609e817d0062 0x1dfc360888f132d 0x139416280310f62)))))) (q (q (q (q (q (w 0x4e2018c01d08d6 0x15e410f80310372 0x25dc09e8037003a 0xc60048667048e) (w 0xc427a85871375 0xcc44a801d0a0a 0x840ac8011005e 0x2a5c15081ce8063)) (q (w 0xc401bc94d07ce 0x7428283f10072 0x15e42cb80210066 0x2ec02f4031803a) (w 0xce08680c50446 0x5e2028c21904ad 0x6ec3a687450066 0x7943a180f50382))) (q (q (w 0x76c48186b503fa 0x268c3a840338012 0x20c41f680510066 0x4342e685cf0ba2) (w 0x1bbc4818743158e 0x76c00480310eaa 0x440ac813d003a 0x86022802f0042)) (q (w 0xe52017c5990dc9 0xc600e81db1502 0xce00e80451345 0x1eca017c02f0dcd) (w 0x44410d80330a56 0x32c01080b701d2 0x2fc01780210436 0x740ed80210066)))) (q (q (q (w 0xf407b845c8043 0x55c013804505ea 0x2a8a013c01d0042 0x8401380310416) (w 0x7c1cb8100804f 0x27415e803f000a 0x2a8422e84611106 0xfec0ab825f008a)) (q (w 0x422002c021004e 0x534050401f8982 0x14008810f04be 0x7c15040218012) (w 0x20641f78a3f13b2 0x268c4d98021012a 0x7e00e80050022 0x862ba81b30211))) (q (q (w 0x9142fd88d30251 0x6ec0e080cf018e 0x66c431886104ae 0x3840508111043e) (w 0x44087817d04ba 0x15c42a58009000a 0x42404a819f0366 0x14008802107de)) (q (w 0x744d180dd003e 0x28200fc011000a 0x1804020873915d6 0x24008810f0196) (w 0xd42178005012a 0x7e00281db003e 0x9e44a83eb162d 0x20142e6811b1595))))) (q (q (q (q (w 0x36c08d8862805f 0x284123817d043e 0x14008810f003e 0x119407e40318012) (w 0x42406881b309e6 0x8401a83bf012a 0xc406e85031346 0x7408781db043e)) (q (w 0x7c0508009048e 0x43a010c0050022 0x4f40048247005e 0x7c050802104be) (w 0x20aa00fc011000a 0x7c449801d07fa 0x76c1ca4021800a 0x1400f8893003a))) (q (q (w 0xd6a002c02108d6 0x114523401d8206 0x292c0338052803f 0x224c27181b90ae2) (w 0x1a8c17889c30142 0x2642838275084e 0x162c2c48579000a 0x26a45934021827a)) (q (w 0x14c0b7402f8ae2 0x25c091403180ce 0x19c09e8031084a 0x8435889c3005e) (w 0x1404c85070af2 0xc642cb40338b12 0x141c2bc803302aa 0xce0dc80050132)))) (q (q (q (w 0x11422b828f1549 0xfe00280990012 0xfc050874901c1 0x105428382c505ba) (w 0x2642bc858b039a 0x440dc8021000a 0x1ac401789c2807f 0x26428385790b12)) (q (w 0xcc01f8021000a 0x224c5258a0e807f 0x1404c85071056 0xcc01f801f00a7) (w 0xb0a019c0050132 0x14dc0aa8893062e 0x2a0401781af035a 0x7bc27184e108ee))) (q (q (w 0x15e42c5858903da 0x8400280990a0e 0x4f40188052805f 0x1404c83410372) (w 0x91a018c02f0066 0x2840708531004e 0x25401880110212 0x6e4019834102a6)) (q (w 0x2640048021005e 0xd8a010c25f000a 0x15e42b4846b052a 0x26c3eb84f115ca) (w 0x224c57283fd04be 0x8442389c300a6 0x1404c85070af2 0x147c28e805a805f))))))) (q (q (q (q (q (q (w 0xba018c485011a 0x7e0028099003e 0x19c1f78a4b0ae9 0x254c09b8095048e) (w 0x1404c80091312 0x43c12f813d0b6a 0x28407081110012 0x4445738011008a)) (q (w 0x11408780a101c2 0x270c00f80110ede 0x141c0048021108e 0x7e2bc80050132) (w 0x444432882f1479 0x1842ed82c5048e 0x6142bd80810212 0x7c10281ff1502))) (q (q (w 0x26400485070af2 0x294084401f800a 0x1404c820503fe 0xf9c4eb81328043) (w 0x15c454189b504c6 0x15f444a845d08be 0x2a0417a825d0b06 0x8140ff8109008a)) (q (w 0x8601080050132 0x152c1f382c7048d 0xd94420858d11e6 0x22543e98a9708da) (w 0x11401085910a1a 0x97417a81850212 0x2410281ff0406 0x8600f80050132)))) (q (q (q (w 0x105408880f31451 0x2abc00f8aa9030a 0xbe00280990a1a 0x1c0ad808b03d5) (w 0x211c5568a830016 0x2642c8850d005e 0x270a003c021000a 0x1404c8007112a)) (q (w 0xf842cb40078042 0x1c022801f0502 0x2e00280990042 0x91a017c13d0255) (w 0x242a5848f006e 0x11401c850d0a16 0x1404c802104be 0xba005c00b07e2))) (q (q (w 0x15cc1f386670236 0x24010825f0016 0x1e0228007049a 0x7b4588858502c9) (w 0x1404c850d03a6 0x64417a400b803e 0x2b22017c0050132 0xce2808281029e)) (q (w 0x11400f80050132 0xbe0108007005e 0x2dc00e810d0255 0x1c551813d005e) (w 0x1e010825f0042 0x6fc05382291151 0x15142388019038e 0x135410880bd0a92))))) (q (q (q (q (w 0x22ec44d872d0912 0x218c2fe85fb0fd2 0x13a40cf886510c2 0x2ac233821f02ea) (w 0x14dc4db818b1112 0x7c44985010502 0x20ac00280990042 0x15940e84019800e)) (q (w 0x602017c7e90e5a 0x11d42ad82290b5a 0x15140af81bf070a 0x17f434082550a92) (w 0x134a017c467005e 0xac33686851516 0x87c2338019005e 0x5d4274819f0156))) (q (q (w 0x14dc4db818b1112 0x7c44985010502 0x20ac00280990042 0x216404a4019800e) (w 0x244a98989048e 0x16d444d85450a96 0x38443285ff0bf6 0x87c010825f027a)) (q (w 0x11a446a80dd08ce 0x42405580050132 0x7c00c80070022 0x6400880e10222) (w 0x440874007800e 0xca00cc00910f6 0x242bd81ff003e 0x6402280050132)))) (q (q (q (w 0xda44a781368043 0x2a5c4b880ef01ce 0x24bc4af8ad90a96 0xf9c01c83f10ae6) (w 0x56c022801f048e 0x97c086813d0e9e 0x2640ff80210436 0x1bbc00c857b000a)) (q (w 0x1222015c009000e 0x1440ba85bb0582 0x2c0f680a301de 0x1d4449887470a1a) (w 0x1cac4188659103e 0x6fc2e685cf0ba2 0x274c1cc81b9038e 0x43401586d10a62))) (q (q (w 0x1d5410d815b0d6a 0x640228aa30042 0x15ec377819f03fe 0x1d143a6874f0ea6) (w 0x26400480070e12 0xc2003c01f000a 0x5d42338237042e 0x22fc0f680a300ce)) (q (w 0x1d6c28681d30016 0x7c3b387651262 0x1d6438687610de2 0x11409e8769033e) (w 0x55c00e81590d6e 0x1404c81ff04be 0x1d0c00880a10102 0x16c41cc8009000e)))))) (q (q (q (q (q (w 0x207c2e085cf0cb2 0x142c50f400b8ba2 0x1c04081ff003e 0x22fa00cc0050132) (w 0x1d6c033850d03a6 0xe64005894501be 0x11409e8019003e 0x55c00e81590d6e)) (q (w 0x1404c81ff04be 0x1d0c00880a10102 0x28fa005c009000e 0x15d41368ad90542) (w 0xf9c013803907e2 0x284022800b048e 0x1d8c004801104be 0x1404c808103fe))) (q (q (w 0x1872005c0070032 0x26dc0398175003a 0x47409e824b0eb6 0xa0412f86b70da6) (w 0x1dac280802d1546 0x7fc00580e902de 0x7c00387430102 0x1600280990012)) (q (w 0x2492003c13d04bd 0x144c1400b800a 0x6600288008023 0x273a00fc0051121) (w 0x5742f74021800a 0xc2a013c15f02c2 0x77c4a3402b9382 0xb6002806d043e)))) (q (q (q (w 0x148a017c0050881 0x143ef4031800a 0xde00286048067 0x16e201cc0050fb9) (w 0x142e1403f800a 0x14e00286a080a3 0x163a02ac0050d3d 0x144ce405b800a)) (q (w 0x18600287e480bf 0x1f82031c0050fd5 0x14429406b800a 0x1fe0028b5a80eb) (w 0x2b8a045c0050ab9 0x14555408d800a 0x25e00287bc812b 0xca204dc0050f29))) (q (q (w 0x143f1409d800a 0x1b6002806c813f 0x23a050c005096d 0x1457e408f800a) (w 0x29600281f88147 0x192053c0050b7d 0x140924065800a 0x2de00282508157)) (q (w 0x11a05dc00504ed 0x140d34047800a 0x2fe0028b6e817b 0x2ae2002c00515b5) (w 0x17202dc05b08ce 0x18c3b2405d843e 0x55c00e40c78ece 0x3460a98962819f))))) (q (q (q (q (w 0x1d0a06ec49d0e59 0x37e3b38765165a 0xdc400c86351329 0x29e10f80a681c3) (w 0xca074c111013d 0x1d3c436874b0286 0x3ce37783bf082a 0x3d60a5890d0d69)) (q (w 0x9cc13683e70c71 0x1bbc07980f481f3 0x943a788d90856 0x61c52940f587d2) (w 0x3e446087530abe 0xc9c09082f90e8e 0xefc071845f0eaa 0xfc3ab83df07ca))) (q (q (w 0x3cc48686b507ce 0x38e3a788d90856 0x1d4c07781b90141 0xa6c16282d50c66) (w 0x186428682ef0642 0x2b1c06180671206 0x116435287470bb2 0x3d4079890d01c6)) (q (w 0xfa401280190b6a 0x1bbc3a7842b11b2 0x50c01740258e86 0x1d2c01f864b0836) (w 0x9637783bf004a 0x1bbc1ae80e90e85 0x1ad2017c025048e 0x3dc2f940e38356)))) (q (q (q (w 0x1d0c0888667107a 0x6431a86450d06 0x91c37783bf0e9e 0x96017874b004a) (w 0xbe00c8635161d 0x1d2a074c6a90031 0x1d3c0a1814101c6 0x1bb436840e38dde)) (q (w 0x257433340e381c6 0x283403540f38186 0x3de086808c81eb 0x1d0a07cc07100e9) (w 0xb405140fd812a 0x1bc40bf87028203 0x4fc04986d28207 0x1f2c3e983bf0206))) (q (q (w 0x1142e5813d06be 0x10400480e3003a 0x10420a8841097a 0x1b7c09f86fa8127) (w 0x24c50d82528207 0x10421284270206 0x220a049c13d0b96 0x114c049813d057a)) (q (w 0x50435f41038e3e 0x3c2083c18f1082 0x109c08382710206 0x3c6049871f008a) (w 0x4f401e80f70101 0x25d40c7800901c6 0xf607880450126 0x24e0b9833f0a89))))))))) (q (q (q (q (q (q (q (q (w 0x14a078ca4b13e1 0x2b2c37740f79136 0x15404f8a0d0836 0x41e0ca80188207) (w 0x232084c11b0119 0x1d8c004874f1712 0x3e60fe80f8821b 0x1f32087c10d0355)) (q (w 0x10b41b3411186a6 0x26ca08bc31d064a 0x1b4a08ec059085e 0xa0c01d411f828e) (w 0x10bc0cb81cb010e 0xa0c319412388d2 0x1cec091819d010e 0x65c0ce4123885e))) (q (q (w 0x494101803a824b 0xd9c041832500ae 0xa4467891b0246 0x47423480090e76) (w 0xeb41da853f04e6 0x7ca014c059085e 0xee28680870506 0x4ec207802d1419)) (q (w 0x19142f880e30c02 0xec04c80190b6a 0x10bc1da83690186 0x2408e80590052) (w 0x14c10f8a24805b 0x18ac301870f08ce 0x15e2c889de8077 0x10bc011833d064a)))) (q (q (q (w 0x20c01d870a8107 0x290c1b4802d05be 0x14fc1c68273016a 0x221421783ad076a) (w 0x47423480590052 0x50430740298012 0x8c042800f003e 0x90405a80c300ce)) (q (w 0x3e02c83b5085e 0xb618e867505bd 0xe3416f8057022d 0x4841a88345071e) (w 0x434217802d06a6 0x3ac0888088805b 0x2d4007802d0046 0xed41d6842f0012))) (q (q (w 0x116a007c02900b2 0x1641d6842f11ce 0x222016c0b50052 0xb41a983130486) (w 0x2d4011816702d6 0x7ca011c00f0052 0x13743b7402d8a0a 0x10bc192842f005a)) (q (w 0x4f4002402d8a0a 0x18f4016809908ba 0xc8c192834b06a6 0x8fc00785050046) (w 0xed41d6842f0186 0x16086802900b2 0x6c4230838d0241 0xc075810d02ae))))) (q (q (q (q (w 0xa405a8009000a 0x1602c842f075a 0x3e04c89770145 0x20e2011c10d04f1) (w 0x4344204029821a 0xee08683e2805b 0x3202bc10d11b1 0x434501400d821a)) (q (w 0x20e086861880b3 0xea2043c10d1079 0x4341884089821a 0x3ae08689c2816b) (w 0x872088c10d1059 0x43407f4117821a 0x476086834881ff 0x2b2090c10d04c5))) (q (q (w 0x43413e40ad821a 0x49608681b08247 0x22a078c10d01e1 0xac186408b8372) (w 0x25fc002895c8057 0x99413388b8800b 0x1d1207bc75901ee 0x60a07bc0f70012)) (q (w 0x54c12f410d834a 0x1e408c8136824f 0x3dc0628a908253 0x29434680e88257) (w 0x1b6c065805e814b 0x15e48680568267 0x10c08a801713b9 0x7c02f8107078e)))) (q (q (q (w 0x10e07b837101d2 0x108406b80c90465 0x28426981d70392 0x231c23385410816) (w 0x14c32c85b100aa 0x32607b81150232 0xcb40948ad100dd 0x6403080330b6a)) (q (w 0xaa405e413981ee 0x4fe07b843500de 0xae00c86250055 0x16ac267801b03cd) (w 0x3dc173861105a6 0x4a403483428037 0x1bc2ef8ad10c52 0x7120a3c0f7082e))) (q (q (w 0x3dc2d4414b81ee 0x53e07b85aa829b 0x16820a9c0f710b9 0x3dc2d2415581ee) (w 0x59607b856a82b7 0x7220b3c0f70a5d 0x3dc568416b81ee 0x5c607b842282df)) (q (w 0x23a0bcc0f7107d 0x3dc000408f81ee 0x2ae07b80aa8003 0x11a05bc0f7016d) (w 0x3dc037404781ee 0x3de02280fe80df 0x23a07fc0090d49 0x29c35b408f8286)))))) (q (q (q (q (q (w 0x4dc55889030d86 0x29e04c80190b6a 0x5fe12a804904ad 0x16a0c0c42d0481) (w 0x10dc04f4047808e 0x4be097812d0d06 0x1de43bd808f0de5 0x10bc3ad87110856)) (q (w 0x61e0a780b68307 0x17c03e8115029d 0x1d3405b812b003e 0x642da81290e12) (w 0x1ba408a81868257 0x21fc02f807d0df2 0x4a409580cb102a 0x60c00480190b6a))) (q (q (w 0x4dc03e8b668257 0x33402f8137028e 0x1b2c36e8331065a 0x27400c86450b6a) (w 0x336368803f0c96 0x1ba0a3c41b0d91 0xc2c00b82a902aa 0x61e08a84090612)) (q (w 0x336066814700d5 0x1ac0c18129030d 0x6431285b500c2 0x80c03686b6828f) (w 0x5d40f881f30372 0x10141ee8173090e 0x122c15482b10612 0x1954345806f027e)))) (q (q (q (w 0x19c03c814f02aa 0x4dc4c080d701a6 0xd42ca814700be 0x60c0958009019a) (w 0x16d401f864b0856 0x226c32c80190c4a 0x184035838700a6 0x1e6035800906ba)) (q (w 0x15842a588590e4d 0x58c38482310a8a 0x1d820a3c16102ba 0x11bc3a68545043e) (w 0x226c0a3807908ea 0x14402980610bea 0x60c0958009019a 0xb2452d869280f3))) (q (q (w 0x25452d86b6828f 0x80429d80f100ce 0x3c619983270b2a 0x3c407582070fe9) (w 0xccc01a8595028e 0xf4401940eb8662 0x3ac03c40f182a6 0x60c004812b019a)) (q (w 0x54a03cc42f0856 0x4a40b7813907a2 0x3ea066c0190b6a 0x16d409b806d0372) (w 0x80c35e406d8032 0x4cc04a803500e6 0x1d2a036c11b00da 0x1e40c1806d0012))))) (q (q (q (q (w 0x1e4215875f0856 0x1c7a003c00700db 0x10401a80070406 0x16ea003c06d0856) (w 0x7042a2815508ea 0x1b60af821f0376 0x2d4105883b0341 0x9841f283e7015a)) (q (w 0xd4440d84ff00b2 0xb40204059800e 0x1c1f287ca80f3 0x1c02b845c815b) (w 0x2b409e807900af 0x56c30a40798082 0x1e603c85ca815b 0x1c1f4803d08b9))) (q (q (w 0x28a01ec13d00f2 0x2e403cc1010c92 0x45c0618ac30c02 0x2d600383e908c2) (w 0x1c6a05cc13d126d 0xf405c81850286 0xef201ec03d0e3e 0x22600383bb0112)) (q (w 0x2e60a985d70519 0x18a075c11500bd 0x28200ac015002e 0x1b62025c0490096) (w 0x1b6c1678007091e 0xefc51a8b5f0da2 0x15cc2a586cd000e 0x3ee00383bf146a)))) (q (q (q (w 0x3ec1e58007015d 0x3ec004806481f7 0x16d42f840418082 0x11402040658032) (w 0x10600c86350d06 0x1ba07dcb5d00bd 0xe8415384a70bae 0x6401980610c6a)) (q (w 0x199c02082468067 0x53a020c0070012 0x1fc0bc80d501b2 0x182019c0330086) (w 0x9a404a40d58676 0x1d2c3a18b5d0066 0x22ac17480190c8a 0x1f52019c37100aa))) (q (q (w 0xcc06d89530086 0x16d445581a305d2 0x91c1b8801900aa 0x4f44b1871e8067) (w 0x36c081874a8087 0x1c004824700be 0x10c01a40078c02 0x17c2003c0070082)) (q (w 0x114003403581b6 0x1d0c04786ee800f 0x1063a5874d0e12 0x1dac3a1848b0199) (w 0x64326809d0ec2 0x1db448d40458ebe 0x742f8408f800e 0xf0c05c40cd821e))))))) (q (q (q (q (q (q (w 0x3a409d82a9002e 0x1441a781fb020e 0x64322841305ca 0x4da00bc09f06e2) (w 0xfa4057406980d2 0x47443780228173 0x2cc3ad4023800e 0x1f603e8aee8167)) (q (w 0x55206cc007148d 0x4fc14380bb0252 0x2f403582cb0b6a 0x2cc3b3801900c2) (w 0x1d8438687650eb6 0xfa409a815080c3 0x117406785f08177 0x1c503802d017b))) (q (q (w 0x51406686b68203 0xfa405d8151003a 0x33600c85b50202 0x40406680bb0eb5) (w 0x2ba05dc0190b6a 0x642da80bb006a 0x11743e5802c806b 0x2ee48a80ff01ce)) (q (w 0xd401287470e86 0x1c00480190b6a 0x2f600380bc806b 0x1adc05b80d10da5) (w 0x3ac4a28099029e 0x4a438687610022 0xaba05bc0190b6a 0xee414e804f0162)))) (q (q (q (w 0x1b4c1df829712be 0x36c0658139015e 0x1d6c03e80b70186 0x4243b0870d0ebe) (w 0x1c00c85b5006a 0x55403780f0809f 0x1f4094804501d6 0x1d7c3ad848b013a)) (q (w 0x4243b0870d0ed6 0x6432585b5009e 0x11601a8009007e 0x114020c0090081) (w 0x217c00c4035806a 0x36c057808300ce 0x11603280350186 0x24019815710b5))) (q (q (w 0x14181847f01e6 0x1140048035004a 0x1448e86ee800b 0x11400c85b50e86) (w 0x42407140058012 0x5a019c009000a 0x68c019876b0c02 0x36c23f80531136)) (q (w 0xf425e800901c6 0xc200bc099000a 0x88408c801b0936 0x294051840d0aea) (w 0xf1c1df83c1020e 0xdc4097843b086e 0x1c343b4875f01d2 0x226c2f581a30066))))) (q (q (q (q (w 0x14433b86350c8a 0x36c01f801900a6 0xf425e800901c6 0x5c04c8303000a) (w 0x1409e80170242 0x6e0218004802f 0xd4c0914031802e 0x1bc2019c0850722)) (q (w 0x42401ac6b70282 0x142400b80310066 0x1400480e3027a 0x203c0b9806c802f) (w 0x17ac029889b03c6 0x77412a403180a2 0x5cc11485448067 0x1954019880f0062))) (q (q (w 0x1740bd817702ce 0x226c2f585b7004e 0xdc09681130b62 0x87c03c805300a2) (w 0x2407180db08fe 0x5c002803d097a 0x4541e0802a804f 0x19243af80b301d2)) (q (w 0x1e43b0870d0eb6 0x2407180db004e 0x5c002803d097a 0x5c00d8098802f) (w 0x1054300809e802f 0x5c07483bf08ba 0x2407180db027a 0x1c002803d097a)))) (q (q (q (w 0x53432a8092802f 0x95408981670376 0x87c046844d02fe 0x1442db80531136) (w 0x10c04c817b02ba 0x14c01b85b100ba 0x87c01e84bd01b6 0x11fc002800901c6)) (q (w 0xefc4e584028037 0x2407080e2804f 0x5c00d8027097a 0x3da00dc005007a) (w 0x36c09e80e9077e 0x5c00d800901c6 0x16002803d097a 0x46c05f81fb0f01))) (q (q (w 0x12f400c85b501b6 0x2fc0714017807a 0x1974319401b8012 0x9e003850d0332) (w 0x352015c1090081 0x22c0f7403187aa 0xde451805a8067 0xa2a020c0610ebd)) (q (w 0x1d94063872d0556 0x5ac05040438ece 0x1524064840b02da 0xc0c021822f0a8a) (w 0x34c0ad86150082 0x1c343b080db01ae 0x226c32c87430eca 0x1d9c076804b00a6)))))) (q (q (q (q (q (w 0x1401580408087 0x1bc1ea83dc8083 0x3940c48407082e 0x3ac344800102aa) (w 0x54020830302ca 0x3b40258043003e 0x1d7c3b2870d0ec2 0x226c01f864b0ece)) (q (w 0x1da4002800900a6 0x1ada000c1db0056 0x1b4c3ad802101a2 0x1d0c000805f0196) (w 0x22200ac02b0012 0x7c2010c0c704f6 0x143401081750222 0x2bc02f80c3002a))) (q (q (w 0x4dc033874312a6 0xac00c85b50002 0xa2a000c0050012 0x36c06b80d3015a) (w 0x88410b814a802b 0x16c400f823700f6 0x2064369402180a6 0x8406d80cb015e)) (q (w 0x126c250876b008e 0x1d8406f80c701ba 0x14c32c87670e1a 0x1d94004874302fa) (w 0x1da40008099000a 0xa240a540018056 0x12841108217008e 0x5f406f8237018e)))) (q (q (q (w 0x1d0c3b2870d0ec2 0x14c32c85b10ece 0x8406880988043 0x52408f80db0d6e) (w 0x1da4000803d097a 0xac3af80090e86 0x4640534001800a 0x1c341818af1002a)) (q (w 0x285200ac0090e86 0x192409c80ab086a 0x1c343b080150eb6 0x6431287670ebe) (w 0xaac24d81db0002 0x1d943a1817d018e 0x24029865901be 0x53a00ac02b000a))) (q (q (w 0x16c2698171009a 0x14dc19384e900d6 0x1cb4155849b0a76 0x1bc41808175018e) (w 0x5404c8501040a 0x1c343b080d701a6 0x1d9c3af87430eca 0x15446380530cb2)) (q (w 0x1407680010012 0x2bc435b40158056 0x37c32480710936 0x1cb2010c0050012) (w 0x7bc0ba81b9006e 0x264280820503e2 0x5400f80670042 0x14c32c87670eca))))) (q (q (q (q (w 0x5600080050056 0x4f40a489590d6d 0x1d7c0008015003f 0x53408240018056) (w 0x26c03a804903aa 0x5606980d70262 0x1fc3b5803102a5 0xec011837f13b2)) (q (w 0x192418a816f0a0a 0x5409b806700ee 0x1c343b080f90d6e 0x4265875f0eca) (w 0x1400c85b50ed2 0x32c36980db015e 0x1c01580090e86 0x8406c80988043))) (q (q (w 0x1d7c3d780650002 0x42c03440218056 0x2a419380f48047 0x1d7c102891500ce) (w 0x2400c85b50042 0x41ca80070056 0xc6002802108d6 0x245403981270d6d)) (q (w 0x642da8021040a 0x243a180cb0da6 0xde01580310eb6 0x5604c80150015) (w 0x1c34018875b006e 0xac3a180050eca 0x19400084cb0012 0xac3af8021003e)))) (q (q (q (w 0x4043801c8003 0x17c40048743003f 0x202010c0190b6a 0x243a180cf1472) (w 0x1c3426580150002 0x243a180050eca 0x2641a086b6802b 0x1d6c00a8011128a)) (q (w 0x400c85b50042 0x5600389b28023 0x28e4016800d0181 0xfa423080c3001b) (w 0x8600380cf003a 0x46c00580b515e5 0xfa405e80210132 0x36c00e80cf015e))) (q (q (w 0x642da80110002 0x2ec3a3400b802a 0x642da800b004a 0x5400880010012) (w 0x2e0088097000e 0x4243b289350eb5 0x1400a80190c6a 0x38c01e84bd01b6)) (q (w 0x18ca005c0090016 0x240c082830006 0x36c05c4003800e 0x7c02f4011803a) (w 0x540128028802b 0x7e30080010012 0x3bc031810d0905 0xc0a6827b0bba)))))))) (q (q (q (q (w 0x19c0098903018a 0x1ad43688ab10046 0x1c243a980fd0dde 0x542da86590ea2) (w 0x1400c805300be 0x55c30080090016 0xe00f800102b2 0xe413d8a870639)) (q (w 0x2b0c1c883bf082a 0x28c033813d06a6 0x12f407180db0c02 0x2401e80190c8a) (w 0x74c01340138002 0x264208850d058a 0xd4092801b082a 0x191400985cb0122))) (q (q (w 0x36c051801900ce 0xc01e84bd01c6 0x1400080090c02 0x2ba001c0070016) (w 0x17c00e80db016a 0x199a009c6010002 0x28a4087841500ae 0x3ec00480190c8a)) (q (w 0x2400987530e8e 0x1804001800b0002 0x2f400684608027 0x30c00e8011014e) (w 0x2400c805f0b6a 0x4c300800b0002 0x5a43a3400d800e 0x24009800d0023)))) (q (q (q (w 0x17a00ac0030016 0x4400cc001019e 0x4004801502b2 0x4630080030016) (w 0xd0404c80170c91 0x180425e80db0146 0x400480e3007a 0x5600880030016)) (q (w 0x540078a390319 0x12f407180db0146 0x1804008813d007a 0xd2007c0090006) (w 0x26428082050066 0xc5c4d5401192ee 0x206c22f808f0246 0x1c1a884ff00b2))) (q (q (w 0x1d0c0738094802b 0x24009800d002f 0x2c000800f002a 0xbc230400d800a) (w 0x19c008800706c2 0x12f407180db0146 0x1400a800d007a 0x3c00080090016)) (q (w 0x6400b40058c02 0x1409e81590006 0x80090c02 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h78 h79 h92 h94 h95 h96 h97 h109 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2209581 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1215,Z2273,Z3596⟩,⟨Z323,Z1754,Z2610,Z3839⟩,⟨(R Z614 u92 92),Z1955,(R u127 Z2841 127),(R Z3957 u78 78)⟩,⟨Z937,(R u34 Z2119 34),(R u126 (R u94 Z3212 94) 126),Z4109⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1251 57),Z2342,Z3683⟩,⟨Z402,(R Z1795 u97 97),Z2654,Z3883⟩,⟨(R (R (R (R Z668 u78 78) u79 79) u93 93) u109 109),Z2008,Z2879,Z4008⟩,⟨(R u18 Z971 18),(R (R Z2191 u47 47) u59 59),Z3317,Z4142⟩⟩,⟨⟨Z194,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2458 u47 47),Z3737⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),(R u98 Z1840 98),Z2693,Z3912⟩,⟨(R u15 Z779 15),Z2032,(R u57 Z2922 57),Z4032⟩,⟨Z1037,Z2224,Z3395,Z1037⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R u34 (R u1 Z1663 1) 34),(R Z2486 u128 128),Z3794⟩,⟨Z546,Z1905,Z2748,Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),Z2057,Z3087,(R Z4057 u93 93)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2252,Z3524,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1225 96),(R u45 Z2285 45),Z3633⟩,⟨(R Z347 u79 79),Z1766,(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u15 Z619 15),(R (R Z1979 u47 47) u55 55),(R u127 Z2849 127),Z3983⟩,⟨Z949,(R u34 Z2134 34),(R u126 (R u94 Z3222 94) 126),Z4116⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1303 18),(R (R Z2377 u78 78) u109 109),Z3691⟩,⟨(R u1 Z423 1),(R u34 Z1801 34),Z2665,Z3890⟩,⟨(R Z695 u30 30),Z2013,(R Z2884 u55 55),Z4014⟩,⟨(R u18 Z985 18),Z2197,Z3325,Z4146⟩⟩,⟨⟨(R u1 Z211 1),Z1403,Z2463,Z3756⟩,⟨(R u15 Z517 15),(R u45 Z1860 45),Z2699,(R Z3918 u78 78)⟩,⟨(R u15 Z786 15),Z2041,(R (R (R u57 Z2938 57) u59 59) u61 61),Z4039⟩,⟨Z1044,Z2229,Z3452,Z1044⟩⟩,⟨⟨(R u15 Z302 15),(R u34 Z1719 34),Z2511,Z3806⟩,⟨Z558,(R u34 Z1916 34),Z2753,(R Z3941 u78 78)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,(R Z3094 u59 59),(R Z4061 u93 93)⟩,⟨Z1161,Z2256,Z3542,Z1161⟩⟩⟩,⟨⟨⟨Z88,(R Z1231 u86 86),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3641⟩,⟨Z353,Z1777,(R Z2641 u123 123),Z3860⟩,⟨(R u45 Z628 45),Z1985,Z2859,Z3993⟩,⟨Z953,(R u98 Z2152 98),(R u127 Z3254 127),Z4120⟩⟩,⟨⟨Z158,(R (R Z1363 u31 31) u59 59),(R (R Z2430 u79 79) u109 109),Z3719⟩,⟨(R u65 Z441 65),(R u34 Z1813 34),Z2678,Z3899⟩,⟨(R u15 Z735 15),Z2019,Z2901,Z4022⟩,⟨(R u82 Z1008 82),Z2203,Z3333,Z4154⟩⟩,⟨⟨(R u65 Z227 65),Z1464,Z2470,Z3764⟩,⟨Z522,(R u45 Z1872 45),Z2719,Z3923⟩,⟨Z795,Z2045,(R Z2991 u62 62),Z4044⟩,⟨(R (R Z1071 u86 86) u93 93),Z2235,Z3464,(R (R Z1071 u86 86) u93 93)⟩⟩,⟨⟨(R u15 Z308 15),(R u98 Z1737 98),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z565,(R u98 Z1936 98),(R u126 Z2781 126),(R (R Z3945 u78 78) u93 93)⟩,⟨(R u82 Z909 82),(R u57 (R u45 Z2076 45) 57),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4093⟩,⟨(R Z1180 u95 95),Z2261,Z3577,(R Z1180 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u57 Z1242 57),(R u45 Z2331 45),Z3661⟩,⟨Z387,Z1789,(R Z2646 u123 123),Z3875⟩,⟨(R u45 (R u15 Z633 15) 45),Z1999,Z2873,Z3999⟩,⟨Z966,Z2170,(R u63 Z3269 63),Z4135⟩⟩,⟨⟨Z185,(R (R Z1388 u92 92) u95 95),Z2449,Z3725⟩,⟨Z455,(R u98 Z1836 98),Z2682,Z3906⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2027,(R Z2909 u128 128),Z4027⟩,⟨Z1023,(R Z2219 u123 123),Z3341,Z4163⟩⟩,⟨⟨Z244,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2479,Z3787⟩,⟨(R u15 Z530 15),Z1888,(R (R Z2726 u55 55) u61 61),Z3929⟩,⟨(R u96 Z823 96),Z2052,Z3082,(R Z4051 u93 93)⟩,⟨(R u18 Z1089 18),Z2242,Z3495,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z315 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z598,(R u98 Z1943 98),(R Z2802 u86 86),(R Z3953 u78 78)⟩,⟨Z924,(R (R Z2112 u97 97) u109 109),(R u127 (R u126 Z3152 126) 127),Z4105⟩,⟨Z1186,Z2267,Z3591,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u96 Z1216 96),Z2275,Z3613⟩,⟨Z330,Z1763,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨(R Z615 u92 92),Z1958,(R u127 Z2843 127),(R Z3959 u78 78)⟩,⟨Z938,(R u34 Z2122 34),(R u126 (R u94 Z3213 94) 126),Z4110⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1254 57),Z2344,Z3684⟩,⟨Z406,(R Z1796 u97 97),Z2655,Z3884⟩,⟨(R Z692 u30 30),Z2009,(R Z2880 u55 55),Z4009⟩,⟨(R u18 Z972 18),(R (R Z2193 u47 47) u59 59),Z3318,Z4143⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1393 u95 95) u123 123),(R Z2459 u47 47),Z3738⟩,⟨Z512,Z1850,Z2695,Z3913⟩,⟨(R u15 Z781 15),Z2034,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4034 u93 93)⟩,⟨Z1038,Z2226,Z3403,Z1038⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R u34 (R u1 Z1666 1) 34),(R Z2487 u128 128),Z3799⟩,⟨Z547,(R u34 Z1906 34),Z2750,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),Z2059,Z3088,(R Z4058 u93 93)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2253,Z3538,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 Z1226 96),(R u45 Z2294 45),Z3635⟩,⟨(R Z348 u79 79),Z1768,Z2627,Z3849⟩,⟨(R u15 Z620 15),(R (R Z1982 u47 47) u55 55),(R u127 Z2850 127),Z3984⟩,⟨Z950,(R u98 Z2145 98),(R u126 (R u94 Z3223 94) 126),Z4117⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u127 Z2414 127),Z3694⟩,⟨Z429,(R u34 Z1802 34),Z2670,Z3891⟩,⟨(R u15 Z725 15),Z2015,Z2888,Z4017⟩,⟨(R u82 Z997 82),Z2198,Z3327,Z4149⟩⟩,⟨⟨(R u1 Z212 1),Z1404,Z2465,Z3758⟩,⟨(R u15 Z518 15),(R u45 Z1866 45),Z2700,Z3920⟩,⟨Z788,Z2042,Z2965,Z4041⟩,⟨Z1048,Z2230,Z3460,Z1048⟩⟩,⟨⟨Z303,(R u34 (R Z1729 u2 2) 34),(R (R Z2538 u97 97) u121 121),Z3808⟩,⟨(R Z559 u79 79),(R u34 Z1917 34),Z2756,(R Z3942 u78 78)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u45 Z2065 45),(R Z3096 u59 59),(R Z4063 u93 93)⟩,⟨(R Z1176 u95 95),Z2257,Z3543,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1235,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3642⟩,⟨Z366,Z1778,(R Z2642 u123 123),Z3861⟩,⟨(R u15 Z630 15),Z1988,Z2870,Z3994⟩,⟨Z960,(R u98 Z2154 98),(R u127 Z3255 127),Z4122⟩⟩,⟨⟨Z159,(R (R Z1364 u31 31) u59 59),Z2435,Z3721⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z2679,Z3900⟩,⟨(R (R u15 Z746 15) u47 47),Z2020,Z2904,Z4023⟩,⟨(R u82 Z1009 82),Z2205,Z3335,Z4156⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1468 u30 30) u31 31),Z2472,Z3773⟩,⟨(R u15 Z524 15),Z1875,(R (R Z2721 u55 55) u61 61),(R Z3924 u93 93)⟩,⟨(R u96 Z820 96),Z2046,(R u126 Z3003 126),Z4045⟩,⟨(R (R Z1074 u86 86) u93 93),Z2236,Z3465,(R (R Z1074 u86 86) u93 93)⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1739 98),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z587,(R u98 Z1937 98),Z2782,(R Z3949 u78 78)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),(R u45 Z2077 45),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4095⟩,⟨(R Z1181 u95 95),Z2262,Z3578,(R Z1181 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u57 Z1245 57),(R u45 Z2333 45),Z3670⟩,⟨Z388,Z1790,Z2647,Z3880⟩,⟨(R u45 (R u15 Z634 15) 45),Z2005,Z2874,Z4000⟩,⟨Z967,Z2174,(R u63 Z3270 63),Z4136⟩⟩,⟨⟨Z186,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2453,Z3729⟩,⟨Z460,(R u98 Z1837 98),Z2690,Z3907⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2028,(R Z2910 u128 128),Z4028⟩,⟨Z1025,(R Z2221 u123 123),Z3343,Z1025⟩⟩,⟨⟨Z249,(R (R Z1473 u31 31) u61 61),(R Z2482 u128 128),Z3789⟩,⟨(R u15 Z531 15),(R (R Z1899 u97 97) u109 109),Z2733,Z3931⟩,⟨(R (R Z825 u78 78) u79 79),Z2053,Z3084,(R Z4053 u93 93)⟩,⟨Z1129,Z2244,Z3496,Z1129⟩⟩,⟨⟨(R u15 Z317 15),Z1746,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z604,(R u98 Z1944 98),(R u127 Z2834 127),(R Z3954 u78 78)⟩,⟨Z934,(R (R (R Z2115 u97 97) u109 109) u121 121),(R u126 Z3209 126),Z4106⟩,⟨Z1189,Z2268,Z3593,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1217 96),(R u45 Z2281 45),Z3620⟩,⟨Z336,Z1764,(R (R Z2616 u55 55) u59 59),Z3841⟩,⟨(R Z616 u92 92),Z1959,(R u127 Z2846 127),Z3981⟩,⟨Z941,(R u34 Z2125 34),(R u126 Z3220 126),Z4112⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1286 u90 90) u93 93) u121 121),(R u126 Z2367 126),Z3686⟩,⟨(R u1 Z417 1),Z1799,Z2656,Z3885⟩,⟨Z693,Z2010,(R Z2881 u55 55),Z4010⟩,⟨(R u18 Z974 18),(R (R Z2195 u47 47) u59 59),Z3319,Z4144⟩⟩,⟨⟨(R u1 Z206 1),Z1397,(R Z2460 u47 47),Z3739⟩,⟨(R u15 Z513 15),Z1852,Z2696,Z3914⟩,⟨(R u15 Z782 15),Z2039,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4036⟩,⟨Z1039,Z2227,Z3405,Z1039⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u86 86),(R u34 (R u1 Z1668 1) 34),Z2488,Z3803⟩,⟨Z548,(R u34 Z1910 34),Z2751,Z3936⟩,⟨(R u82 (R u65 Z859 65) 82),Z2060,Z3089,(R Z4059 u93 93)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2254,Z3539,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3637⟩,⟨(R Z350 u79 79),Z1769,Z2630,Z3854⟩,⟨(R u15 Z621 15),(R (R Z1983 u47 47) u55 55),(R u127 Z2852 127),(R Z3985 u93 93)⟩,⟨Z951,(R u98 Z2148 98),(R (R u126 Z3224 126) u128 128),Z4118⟩⟩,⟨⟨(R u65 Z130 65),Z1343,(R u127 Z2416 127),Z3716⟩,⟨(R u65 Z434 65),(R u34 Z1810 34),Z2671,Z3895⟩,⟨(R u15 Z726 15),Z2016,Z2897,(R Z4018 u93 93)⟩,⟨(R u82 Z999 82),Z2200,Z3328,Z4150⟩⟩,⟨⟨(R u1 Z213 1),Z1414,Z2466,Z3762⟩,⟨(R u15 Z519 15),(R u45 Z1867 45),Z2706,Z3921⟩,⟨Z790,Z2043,(R u57 Z2968 57),Z4042⟩,⟨Z1065,Z2231,Z3462,Z1065⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1735 98),(R (R Z2539 u97 97) u121 121),Z3809⟩,⟨(R Z560 u79 79),(R u34 Z1922 34),Z2757,(R Z3943 u78 78)⟩,⟨(R u18 Z894 18),(R u57 (R u45 Z2070 45) 57),Z3111,Z4079⟩,⟨(R Z1177 u95 95),Z2258,Z3574,(R Z1177 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,Z2329,Z3644⟩,⟨Z377,Z1779,(R Z2644 u123 123),Z3866⟩,⟨(R u45 (R u15 Z631 15) 45),Z1990,Z2871,Z3995⟩,⟨Z961,(R u98 Z2157 98),(R u127 Z3260 127),Z4133⟩⟩,⟨⟨Z173,(R (R Z1366 u31 31) u59 59),Z2446,Z3722⟩,⟨(R u65 Z447 65),(R u98 Z1827 98),Z2680,Z3901⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2021,(R Z2906 u128 128),Z4025⟩,⟨(R u82 Z1012 82),Z2211,Z3337,Z4158⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2474,Z3774⟩,⟨(R u15 Z525 15),Z1881,(R (R Z2722 u55 55) u61 61),Z3926⟩,⟨Z821,Z2047,(R (R Z3015 u90 90) u121 121),Z4046⟩,⟨(R u18 Z1077 18),Z2240,Z3467,(R u18 Z1077 18)⟩⟩,⟨⟨Z310,(R u98 Z1740 98),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z588,(R u98 Z1938 98),(R u126 Z2787 126),(R Z3950 u78 78)⟩,⟨Z917,(R u57 (R u45 Z2083 45) 57),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4099⟩,⟨Z1182,Z2265,Z3579,Z1182⟩⟩⟩,⟨⟨⟨Z113,Z1247,(R u45 Z2336 45),Z3680⟩,⟨Z398,Z1792,Z2652,Z3881⟩,⟨(R u45 Z637 45),Z2006,Z2876,Z4006⟩,⟨Z969,Z2179,(R u63 Z3272 63),Z4137⟩⟩,⟨⟨Z187,(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2456 u47 47),Z3733⟩,⟨Z471,(R u98 Z1838 98),Z2691,Z3909⟩,⟨Z777,Z2030,(R Z2911 u128 128),Z4029⟩,⟨Z1027,(R Z2222 u123 123),Z3366,Z1027⟩⟩,⟨⟨Z261,(R u96 (R u94 Z1646 94) 96),(R Z2484 u128 128),Z3791⟩,⟨Z541,(R (R Z1900 u97 97) u109 109),Z2746,Z3932⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,Z3085,(R Z4054 u93 93)⟩,⟨Z1130,Z2247,Z3505,Z1130⟩⟩,⟨⟨(R u15 Z318 15),Z1751,(R u98 (R u82 Z2587 82) 98),Z3835⟩,⟨Z609,(R u98 Z1948 98),(R u127 Z2837 127),(R Z3955 u78 78)⟩,⟨Z935,(R (R (R Z2116 u97 97) u109 109) u121 121),(R u126 (R u94 Z3210 94) 126),Z4107⟩,⟨Z1192,Z2269,Z3594,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1218,(R u45 Z2283 45),Z3632⟩,⟨Z342,Z1765,(R (R Z2619 u55 55) u59 59),Z3847⟩,⟨(R Z617 u92 92),Z1971,(R u127 Z2847 127),Z3982⟩,⟨Z948,(R u34 Z2128 34),(R u126 (R u94 Z3221 94) 126),Z4115⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1297 18),(R u126 Z2369 126),Z3688⟩,⟨(R u1 Z421 1),(R u34 Z1800 34),Z2664,Z3886⟩,⟨(R Z694 u30 30),Z2011,(R Z2883 u55 55),Z4013⟩,⟨(R u18 Z983 18),(R (R Z2196 u47 47) u59 59),Z3321,Z4145⟩⟩,⟨⟨(R u1 Z207 1),Z1398,Z2462,Z3741⟩,⟨Z515,(R u45 Z1854 45),Z2697,Z3916⟩,⟨(R u15 Z784 15),Z2040,(R (R (R u57 Z2935 57) u59 59) u61 61),Z4038⟩,⟨Z1043,Z2228,Z3434,Z1043⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),(R u57 Z2499 57),Z3805⟩,⟨Z554,(R u34 Z1911 34),Z2752,Z3938⟩,⟨(R u82 (R u65 Z862 65) 82),Z2063,(R Z3092 u59 59),(R Z4060 u93 93)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2255,Z3540,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1228 96),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3639⟩,⟨(R Z351 u79 79),Z1770,Z2639,Z3858⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R Z1984 u47 47) u55 55),Z2855,(R Z3986 u93 93)⟩,⟨Z952,(R u98 Z2151 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4119⟩⟩,⟨⟨Z146,Z1355,(R u127 Z2425 127),Z3718⟩,⟨(R u65 Z440 65),(R u34 Z1812 34),Z2673,(R Z3896 u78 78)⟩,⟨(R u15 Z729 15),Z2018,Z2898,Z4020⟩,⟨(R u82 Z1000 82),Z2201,Z3331,Z4153⟩⟩,⟨⟨Z218,(R Z1415 u32 32),Z2468,Z3763⟩,⟨Z520,Z1868,Z2710,Z3922⟩,⟨Z792,Z2044,(R u57 Z2969 57),Z4043⟩,⟨(R (R Z1070 u86 86) u93 93),Z2233,Z3463,(R (R Z1070 u86 86) u93 93)⟩⟩,⟨⟨Z307,(R u98 Z1736 98),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨(R Z564 u79 79),(R u98 Z1932 98),(R Z2779 u62 62),(R Z3944 u78 78)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u57 Z2074 57),(R (R Z3118 u123 123) u128 128),Z4081⟩,⟨(R Z1179 u95 95),Z2259,Z3575,(R Z1179 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u57 Z1239 57),(R u45 Z2330 45),Z3651⟩,⟨Z378,Z1780,(R Z2645 u123 123),Z3868⟩,⟨(R u15 Z632 15),Z1997,Z2872,Z3996⟩,⟨Z964,(R u98 Z2161 98),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4134⟩⟩,⟨⟨Z175,(R (R Z1367 u31 31) u59 59),Z2448,Z3724⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z2681,(R Z3902 u93 93)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2025,(R Z2907 u128 128),Z4026⟩,⟨(R Z1021 u92 92),(R Z2217 u123 123),Z3339,Z4160⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2476,Z3786⟩,⟨(R u15 Z529 15),Z1882,(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R u96 Z822 96),Z2051,Z3071,Z4048⟩,⟨(R u18 Z1083 18),Z2241,Z3488,(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u98 Z1742 98),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z590,(R u98 Z1942 98),(R u126 Z2793 126),(R Z3952 u78 78)⟩,⟨Z922,(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z3123 u92 92) u128 128),Z4103⟩,⟨Z1185,Z2266,Z3587,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u57 Z1248 57),(R u45 Z2338 45),Z3682⟩,⟨Z401,(R Z1794 u97 97),Z2653,Z3882⟩,⟨(R (R (R (R Z667 u78 78) u79 79) u93 93) u109 109),Z2007,Z2877,Z4007⟩,⟨Z970,Z2185,(R (R Z3290 u32 32) u62 62),Z4139⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1391 u92 92) u123 123),(R Z2457 u47 47),Z3735⟩,⟨Z472,(R u98 Z1839 98),Z2692,Z3911⟩,⟨(R u15 Z778 15),Z2031,(R u57 Z2920 57),Z4030⟩,⟨Z1032,Z2223,Z3385,Z1032⟩⟩,⟨⟨Z262,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R Z2485 u128 128),Z3792⟩,⟨Z542,(R (R Z1903 u97 97) u109 109),Z2747,Z3933⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,Z3086,(R Z4056 u93 93)⟩,⟨Z1141,Z2250,Z3517,Z1141⟩⟩,⟨⟨(R u15 Z320 15),Z1752,Z2594,Z3837⟩,⟨Z613,(R u98 Z1950 98),(R u127 Z2840 127),(R Z3956 u78 78)⟩,⟨Z936,Z2117,(R u126 Z3211 126),Z4108⟩,⟨(R u96 Z1213 96),Z2271,Z3595,(R u96 Z1213 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
