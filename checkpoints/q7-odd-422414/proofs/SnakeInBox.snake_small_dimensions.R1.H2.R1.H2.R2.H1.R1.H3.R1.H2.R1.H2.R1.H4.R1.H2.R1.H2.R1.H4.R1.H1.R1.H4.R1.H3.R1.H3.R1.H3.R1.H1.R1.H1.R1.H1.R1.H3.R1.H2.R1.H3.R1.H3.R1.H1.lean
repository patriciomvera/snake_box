import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s2517968 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15369207836) (lf 90119) (lf 90119)) (lf 6715398561535624495238) (lf 62127843434513) (lf 66528306077785)) (node (node (lf 43432789794827) (lf 12214730806) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688749) (lf 66526426882133) (lf 3522841)) (node (lf 47830836387863) (lf 66524279119897) (lf 6510338135) (lf 3359055)) (node (lf 10478164998020038557708) (lf 5973352521) (lf 1630361895557480490) (lf 3424633))) (node (node (node (lf 2617434119) (lf 126454441230366) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 5839167571) (lf 68727329235005)) (node (node (lf 96217938911367) (lf 126457662455886) (lf 96217938911367) (lf 96217938911367)) (lf 11289650596080848748562) (lf 123709622509769) (lf 3260709)) (node (lf 118207768879239) (lf 12013887643) (lf 123709890961617) (lf 3375457)) (node (lf 87421510402190) (lf 58829174300683) (lf 110016824868412175078228012) (lf 3441023))) (node (node (node (lf 40133852274697) (lf 1876003) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 14564368595) (lf 8658067569)) (node (node (lf 10035389090457605750796) (lf 128657893703776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16443154611) (lf 9150593986187708924056) (lf 3277107)) (node (lf 10330428896601853558792) (lf 614467) (lf 1908965) (lf 3309929)) (node (lf 352291) (lf 5436448781) (lf 111225898279994892218925104) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (lf 25841409253391) (lf 52232641470487) (lf 3449251)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 68725987057693) (lf 3350935)) (node (lf 1286299) (lf 98531217785703672605851654) (lf 62129454243913) (lf 3457393)) (node (lf 1876141) (lf 12322848423588720623630) (lf 139104933028053) (lf 15369175064)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 62128917192777) (lf 13872528070710125068344)) (node (node (lf 81605370723237347941498886) (lf 14362001475) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 62125695639569) (lf 66526426882121) (lf 3391773)) (node (lf 47830836371475) (lf 12416639157) (lf 6376054815) (lf 3539279)) (node (lf 1302559) (lf 14027399367) (lf 129758144512170) (lf 3187075))) (node (node (node (lf 9597689991) (lf 138549069316126) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 14430150867) (lf 14020102025498824769596)) (node (node (lf 6420178585566483398790) (lf 138552290541646) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 819754100241744018) (lf 119311441666201) (lf 3162411)) (node (lf 118208171532423) (lf 1392794) (lf 123709823844560) (lf 3490145)) (node (lf 15100797073) (lf 129206509478091) (lf 139104127393965) (lf 83572547584016))) (node (node (node (lf 1812045835) (lf 15704342563) (lf 1812045835) (lf 1812045835)) (lf 7315234859) (lf 14832836821) (lf 8657969249)) (node (node (lf 14027202705) (lf 15435874405) (lf 14027202705) (lf 14027202705)) (lf 1098979476296319124) (lf 14161633435) (lf 3408183)) (node (lf 10330573028832560971784) (lf 1679561) (lf 57731273482311) (lf 3441003)) (node (lf 1400995) (lf 14832738507) (lf 203417436569650) (lf 138548129792016))) (node (node (node (lf 42333143965709) (lf 128654538260526) (lf 42333143965709) (lf 42333143965709)) (lf 11142112670088899641358) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 15944596496403) (lf 138554169589866) (lf 15944596496403) (lf 15944596496403)) (lf 12416639155) (lf 15101305045) (lf 3227973)) (node (lf 10671579275) (lf 127007083520135) (lf 66528037642313) (lf 3359091)) (node (lf 30239724216359) (lf 114912858300559) (lf 1135043461982748884) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 95668115193886) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 114912858316945) (lf 1121530463204868280)) (node (node (lf 96216999387271) (lf 15704342595) (lf 96216999387271) (lf 96216999387271)) (lf 11879702673) (lf 66526426865689) (lf 3408159)) (node (lf 84023517438318590189256710) (lf 16711622839) (lf 53332690051161) (lf 3359063)) (node (lf 10551960965571011592206) (lf 14564335817) (lf 68727060930667) (lf 3416479))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (lf 11745468587) (lf 1744981) (lf 16980541676)) (node (node (lf 44531361898509) (lf 126458199326806) (lf 44531361898509) (lf 44531361898509)) (lf 7852171315) (lf 136904298930377) (lf 3359023)) (node (lf 7896026205551489900690) (lf 68723570745373) (lf 126459139874978) (lf 3309923)) (node (lf 1843357) (lf 129206509461643) (lf 70926084186217) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 7315234829) (lf 9003002018649834406036) (lf 3219847)) (node (node (lf 5570224147) (lf 917605) (lf 5570224147) (lf 5570224147)) (lf 31339772796951) (lf 14765605018) (lf 3522871)) (node (lf 7969822186296669536392) (lf 1876173) (lf 1612345848116068390) (lf 3178861)) (node (lf 10773348927599370633250) (lf 15906513101) (lf 8389599349) (lf 10939990040))) (node (node (node (lf 17043571204107) (lf 12214362166) (lf 17043571204107) (lf 17043571204107)) (lf 97318524477583) (lf 14564384967) (lf 3244303)) (node (lf 810733705035423890) (lf 12282388631) (lf 16980353237) (lf 3162439)) (node (lf 1286173) (lf 963883583378350214) (lf 1117020816129425576) (lf 3539315)) (node (lf 56628540203047) (lf 114363102478478) (lf 2040039) (lf 10940022812)))) (node (node (node (node (lf 4764803079) (lf 117658348077086) (lf 4764803079) (lf 4764803079)) (lf 12416524455) (lf 941365585509941392) (lf 70926889492573)) (node (node (lf 113811198713999) (lf 117661569302606) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 66526426767385) (lf 3522847)) (node (lf 87421443301511) (lf 12416524441) (lf 12987084341976450695256) (lf 3539287)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 68726792478765) (lf 3539325))) (node (node (node (lf 13356032135) (lf 14362001443) (lf 13356032135) (lf 13356032135)) (lf 15772016811) (lf 5704933397) (lf 1056831)) (node (node (lf 44533509398541) (lf 138552827412566) (lf 44533509398541) (lf 44533509398541)) (lf 7852171285) (lf 8265118743802991411352) (lf 3506479)) (node (lf 1253401) (lf 4228243487) (lf 860261) (lf 3424615)) (node (lf 1843345) (lf 6241755211) (lf 13577380161132188991568) (lf 113259361976336))) (node (node (node (lf 10403045515) (lf 100067235512366) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 48934106587159) (lf 3293443)) (node (node (lf 12013707411) (lf 16912449637) (lf 12013707411) (lf 12013707411)) (lf 30239992635415) (lf 68725987057749) (lf 3244349)) (node (lf 1270031589404983306) (lf 47834058006599) (lf 127008828350631) (lf 3285391)) (node (lf 1417385) (lf 44535523139655) (lf 8389566517) (lf 113259898847256))) (node (node (node (lf 25840603766799) (lf 12214640694) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688270) (lf 14430036119) (lf 3178773)) (node (lf 1237015) (lf 66524279136309) (lf 16980353181) (lf 3162443)) (node (lf 51131384569869) (lf 5436416071) (lf 59930565173291) (lf 3342709)) (node (lf 96218610196615) (lf 53331750412365) (lf 1892535) (lf 113260167282716))))) (node (node (node (node (node (lf 155655) (lf 126454307012636) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 62128917192781) (lf 66527500640313)) (node (node (lf 25840603750407) (lf 136351656640566) (lf 25840603750407) (lf 25840603750407)) (lf 26941189333009) (lf 53332287348809) (lf 3244315)) (node (lf 30238247673863) (lf 66524279021593) (lf 6510338127) (lf 3440975)) (node (lf 14832345243) (lf 7047094345) (lf 130307900334251) (lf 3449251))) (node (node (node (lf 4764917767) (lf 128653464518686) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 5704933395) (lf 68726792364093)) (node (node (lf 113810124955783) (lf 128656685744206) (lf 113810124955783) (lf 113810124955783)) (lf 12282405043) (lf 136904298930391) (lf 3309861)) (node (lf 100615985488019) (lf 11946770586) (lf 15101305049) (lf 3408225)) (node (lf 1302685) (lf 12175202411205714526218) (lf 110016824881924623227781164) (lf 3473791))) (node (node (node (lf 9740205152083657170950) (lf 1876131) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288703019) (lf 14832804051) (lf 8658067553)) (node (node (lf 10035389090457605750792) (lf 15033303136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12416622741) (lf 14832787659) (lf 3309875)) (node (lf 10330573011789929414664) (lf 680003) (lf 1941733) (lf 3342697)) (node (lf 417827) (lf 7315628109) (lf 7852548179) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 11677769774) (lf 13624500363) (lf 13624500363)) (lf 34637770711055) (lf 52232641372183) (lf 3482023)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 68725718556701) (lf 3547567)) (node (lf 10671579283) (lf 118211393167559) (lf 62129454243881) (lf 3482023)) (node (lf 1876149) (lf 12322848423588720590862) (lf 139104933028021) (lf 126454038577176)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 62127843385361) (lf 13872528070709319761976)) (node (node (lf 96216999387275) (lf 15033172035) (lf 96216999387275) (lf 96216999387275)) (lf 11215841098488869093392) (lf 66526426882073) (lf 3490077)) (node (lf 30238650327047) (lf 101717107974297) (lf 6375989279) (lf 3162451)) (node (lf 17044242358287) (lf 14564270279) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 11208302727) (lf 11677319203) (lf 11208302727) (lf 11208302727)) (lf 58827026554891) (lf 14295916691) (lf 14020102025498287898684)) (node (node (lf 7600842263877932630150) (lf 123159664394326) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1482805) (lf 136904298930389) (lf 3309867)) (node (lf 118209782210711) (lf 11946770586) (lf 1859683) (lf 3514795)) (node (lf 1843359) (lf 15772262603) (lf 1135037413930598572) (lf 85771570872336))) (node (node (node (lf 1812062219) (lf 15704809578) (lf 1812062219) (lf 1812062219)) (lf 4094042157) (lf 16443449557) (lf 3162371)) (node (node (lf 1204243) (lf 15436914790) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 14765670602) (lf 3424567)) (node (lf 10268893333) (lf 1745097) (lf 57731273252903) (lf 3457387)) (node (lf 1466531) (lf 15906480331) (lf 203417436438578) (lf 85772107743256))) (node (node (node (lf 774704907479523466) (lf 11677859886) (lf 774704907479523466) (lf 774704907479523466)) (lf 11142112669538808283150) (lf 12617996332616565440534) (lf 3408135)) (node (node (lf 29139004497941) (lf 16643981424) (lf 29139004497941) (lf 29139004497941)) (lf 12416639143) (lf 15101305037) (lf 3260741)) (node (lf 1302683) (lf 127008023109831) (lf 66528037642281) (lf 3391859)) (node (lf 30239321546759) (lf 113813078204559) (lf 1135043461982748852) (lf 138548666662936)))) (node (node (node (node (lf 89070240874630) (lf 100066161770526) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 123709085573321) (lf 2072701)) (node (node (lf 113809185431687) (lf 917571) (lf 113809185431687) (lf 113809185431687)) (lf 11879686289) (lf 66526963769417) (lf 3440927)) (node (lf 87421443301523) (lf 101717107875993) (lf 53332690051153) (lf 3424599)) (node (lf 10551960982613777399830) (lf 15638077641) (lf 62129722712141) (lf 3441021))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 11611234443) (lf 5973385299) (lf 16980541660)) (node (node (lf 26939175854089) (lf 128657222615126) (lf 26939175854089) (lf 26939175854089)) (lf 4094107701) (lf 123709622395033) (lf 3408175)) (node (lf 7896026202252887867526) (lf 1423171020843745308) (lf 128658163130530) (lf 3342691)) (node (lf 1253521) (lf 15772246155) (lf 62129722695761) (lf 95667175669776))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 90673421238059478307651596) (lf 1761367) (lf 3227907)) (node (node (lf 5570256915) (lf 1876080) (lf 5570256915) (lf 5570256915)) (lf 34638441930791) (lf 120960373571738) (lf 3178809)) (node (lf 1269787) (lf 1876181) (lf 1612345298024710182) (lf 3244397)) (node (lf 1384611) (lf 15906611405) (lf 8121131093) (lf 95667712540696))) (node (node (node (lf 43431850270731) (lf 113261912113206) (lf 43431850270731) (lf 43431850270731)) (lf 96218744414351) (lf 14430134471) (lf 3457297)) (node (lf 954848893111279762) (lf 828762948696850582) (lf 14832803997) (lf 3211591)) (node (lf 15944730714125) (lf 1035941177416278150) (lf 1049465172316979368) (lf 3178869)) (node (lf 56628540137479) (lf 114363102445710) (lf 2040023) (lf 95667980976156)))) (node (node (node (node (lf 1543626759) (lf 123155906297886) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 1008921229322190992) (lf 70926889492541)) (node (node (lf 96217938911371) (lf 123159127523406) (lf 96217938911371) (lf 96217938911371)) (lf 3691421747) (lf 123709622509781) (lf 3178789)) (node (lf 100615985504407) (lf 16711622825) (lf 12987084341976450695248) (lf 3244381)) (node (lf 10671579279) (lf 1663051) (lf 68727060930637) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 14362632278) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129204361715851) (lf 6241853525) (lf 778303)) (node (node (lf 44533509398537) (lf 15033213024) (lf 44533509398537) (lf 44533509398537)) (lf 93091568025198314593337364) (lf 9150593986187843240088) (lf 3522863)) (node (lf 48929945346069) (lf 1515697) (lf 893029) (lf 3457383)) (node (lf 1008893188419813520) (lf 7315497035) (lf 13577380161132188991536) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 11677491246) (lf 11476787339) (lf 11476787339)) (lf 1433647) (lf 52232775721031) (lf 3326211)) (node (node (lf 10403111059) (lf 16913309820) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 53332555767837) (lf 3277117)) (node (lf 10671595675) (lf 56630687948871) (lf 1044962122311188646) (lf 3375473)) (node (lf 1482921) (lf 44535523139599) (lf 68727597867093) (lf 117657945423896))) (node (node (node (lf 43432789811215) (lf 15369420854) (lf 43432789811215) (lf 43432789811215)) (lf 96768768655502) (lf 972895731106496662) (lf 3277079)) (node (lf 47830433718291) (lf 31339772715033) (lf 139103322218709) (lf 3244363)) (node (lf 10478020865789331144716) (lf 5973286983) (lf 1630362445917470794) (lf 3252619)) (node (lf 127005338443943) (lf 53331750412361) (lf 1761463) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128653330300956) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 8486322021408760414342) (lf 53331750395921) (lf 13872528070710125199448)) (node (node (lf 43432789794823) (lf 138550679928886) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688721) (lf 66526963769431) (lf 3277083)) (node (lf 47832447000599) (lf 11511025036863824265240) (lf 6510338079) (lf 3457359)) (node (lf 14832345237) (lf 7047159881) (lf 130307900137643) (lf 3473785))) (node (node (node (lf 4765048839) (lf 10604118046) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 5839151123) (lf 14020102025498824900700)) (node (node (lf 113811198697607) (lf 13825343566) (lf 113811198697607) (lf 113811198697607)) (lf 12148170899) (lf 123709622509721) (lf 3326245)) (node (lf 118208171532435) (lf 1458346) (lf 15101305041) (lf 3440993)) (node (lf 1302681) (lf 12175328511995280900106) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 756688309946753158) (lf 15435874339) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094009387) (lf 16443416787) (lf 8658034801)) (node (node (lf 10035389090457605734408) (lf 136354475212896) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16443187381) (lf 14832787611) (lf 3522869)) (node (lf 10330573028832560988180) (lf 811075) (lf 2007269) (lf 3359083)) (node (lf 811043) (lf 100344827939109294114947084) (lf 7852417075) (lf 9664593936))) (node (node (node (lf 15944059559947) (lf 15369355310) (lf 15944059559947) (lf 15944059559947)) (lf 11142112670088899674150) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 14161436819) (lf 15704391786) (lf 14161436819) (lf 14161436819)) (lf 101717107957927) (lf 68725718491165) (lf 3178821)) (node (lf 10671579283) (lf 127007486189767) (lf 66527500755017) (lf 3506545)) (node (lf 1026919682631073954) (lf 12322848423038629232654) (lf 136905641074869) (lf 128653061865496)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (lf 7046766631) (lf 62128917192721) (lf 16712114361)) (node (node (lf 113809185431691) (lf 1876035) (lf 113809185431691) (lf 113809185431691)) (lf 11879702701) (lf 66526963769429) (lf 3522845)) (node (lf 47830836371463) (lf 12416639145) (lf 12913153249393488019486) (lf 3277139)) (node (lf 34636696870935) (lf 15638012103) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 13355786375) (lf 11678277678) (lf 13355786375) (lf 13355786375)) (lf 10994466657705893576714) (lf 14430134419) (lf 139104664527069)) (node (node (lf 1187857) (lf 14362124374) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 123709622493337) (lf 3391789)) (node (lf 6715326495144419672198) (lf 11946770586) (lf 7181492323) (lf 3539297)) (node (lf 1286297) (lf 15772278987) (lf 1067481769849749676) (lf 86871082516496))) (node (node (node (lf 2885804043) (lf 917539) (lf 2885804043) (lf 2885804043)) (lf 7315267629) (lf 16443482325) (lf 3187075)) (node (node (lf 1812127763) (lf 15704342629) (lf 1812127763) (lf 1812127763)) (lf 34638441930803) (lf 120960373571738) (lf 3473719)) (node (lf 10268893321) (lf 1876169) (lf 1612345848116297798) (lf 3506539)) (node (lf 1859747) (lf 13758980237) (lf 203416228479026) (lf 86871619387416))) (node (node (node (lf 918828891648401546) (lf 136351119769646) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 119311441748167) (lf 3178761)) (node (node (lf 46731190542357) (lf 16912449648) (lf 46731190542357) (lf 46731190542357)) (lf 12416639127) (lf 16980386013) (lf 3293509)) (node (lf 1269907) (lf 118211393151111) (lf 108807751456828358694338600) (lf 3424627)) (node (lf 56628540153895) (lf 114363102478534) (lf 1117027413064843444) (lf 86871887822876)))) (node (node (node (node (lf 1105927) (lf 10603749406) (lf 1105927) (lf 1105927)) (lf 7046766601) (lf 114912858284177) (lf 70926889558109)) (node (node (lf 96217938927759) (lf 16643981379) (lf 96217938927759) (lf 96217938927759)) (lf 11879653521) (lf 53332287234073) (lf 3473695)) (node (lf 100615582834835) (lf 12416622745) (lf 53332555800657) (lf 3473751)) (node (lf 10551960982613777399822) (lf 14027399305) (lf 62129722712109) (lf 3473789))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 15772000427) (lf 6241820755) (lf 16980476124)) (node (node (lf 26939175837705) (lf 14362214486) (lf 26939175837705) (lf 26939175837705)) (lf 7852204085) (lf 136904298930329) (lf 3440943)) (node (lf 7896026205551489900678) (lf 4228309039) (lf 1876069) (lf 3359079)) (node (lf 15100747921) (lf 1053955576194228362) (lf 62129722695729) (lf 100065222246416))) (node (node (node (lf 5033517067) (lf 16912449571) (lf 5033517067) (lf 5033517067)) (lf 11879686315) (lf 52232775721043) (lf 3260675)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 34638441930775) (lf 14094516378) (lf 3211577)) (node (lf 17044376608787) (lf 125358554317000) (lf 15504007367) (lf 3309933)) (node (lf 1417379) (lf 8707854109071898132620) (lf 8121131061) (lf 100065759117336))) (node (node (node (lf 17043571204103) (lf 117659958689846) (lf 17043571204103) (lf 17043571204103)) (lf 792729753094504590) (lf 118211661586583) (lf 3490065)) (node (lf 954862087250813074) (lf 1515577) (lf 16980353229) (lf 3260743)) (node (lf 51131384569883) (lf 1035945575462789254) (lf 1117020815994978472) (lf 3277173)) (node (lf 88859811084653856798556166) (lf 113813011087502) (lf 2039991) (lf 100066027552796)))) (node (node (node (node (lf 2617368583) (lf 10604027934) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 1008921229187940496) (lf 68727329366109)) (node (node (lf 113810124955787) (lf 13825253454) (lf 113810124955787) (lf 113810124955787)) (lf 3557187603) (lf 136903762043093) (lf 3195173)) (node (lf 118208171548823) (lf 16711622809) (lf 12987084341976450662480) (lf 3293535)) (node (lf 10671546511) (lf 58829174317131) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 15033172003) (lf 13745036271623) (lf 13745036271623)) (lf 15771984011) (lf 7852499029) (lf 210015311609918)) (node (node (lf 10035244958226898321416) (lf 15369764960) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12416622771) (lf 9150562459341049888920) (lf 3211569)) (node (lf 31337759301641) (lf 1507504) (lf 958565) (lf 3178857)) (node (lf 1335331) (lf 6241787981) (lf 13577380161132188794928) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 113261375242286) (lf 13624270987) (lf 13624270987)) (lf 26941189349415) (lf 52232775720983) (lf 3350935)) (node (node (lf 12013723795) (lf 128658296356966) (lf 12013723795) (lf 12013723795)) (lf 11437260579666835947542) (lf 68725987057741) (lf 3309885)) (node (lf 10537361555) (lf 47834057990151) (lf 1908841) (lf 3408241)) (node (lf 1876137) (lf 43435743043599) (lf 68727597867061) (lf 123155503644696))) (node (node (node (lf 43433863553039) (lf 126456051843126) (lf 43433863553039) (lf 43433863553039)) (lf 96218677297294) (lf 1777753) (lf 3375385)) (node (lf 17044108140551) (lf 66524279136297) (lf 139103322218701) (lf 3342667)) (node (lf 10478164998020038606868) (lf 7047028807) (lf 1630362445917470762) (lf 3375481)) (node (lf 100617059360903) (lf 62128917192783) (lf 136354878636214) (lf 123155772080156))))) (node (node (node (node (node (lf 1138823) (lf 10469900316) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 62127843418129) (lf 13872528070710125199416)) (node (node (lf 43433863667727) (lf 13825065027) (lf 43433863667727) (lf 43433863667727)) (lf 62125695672337) (lf 53332287348761) (lf 3375389)) (node (lf 30238650327059) (lf 11511308765289616048152) (lf 6376054863) (lf 3490127)) (node (lf 990878240020267148) (lf 7047028745) (lf 129758144512202) (lf 3539321))) (node (node (node (lf 79187223900077411688054791) (lf 136350046027806) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1400875) (lf 12470386349580669698066) (lf 14020102025498824900668)) (node (node (lf 113811198828687) (lf 136353267253326) (lf 113811198828687) (lf 113811198828687)) (lf 12282388627) (lf 136903762043081) (lf 3309863)) (node (lf 100615985488007) (lf 1458330) (lf 15101272273) (lf 3473761)) (node (lf 1302673) (lf 13893214411) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 900812294115631238) (lf 15436374118) (lf 900812294115631238) (lf 900812294115631238)) (lf 3020251149) (lf 14295916693) (lf 8658034785)) (node (node (lf 11879456911) (lf 138553498501216) (lf 11879456911) (lf 11879456911)) (lf 16443154581) (lf 14832722075) (lf 3359031)) (node (lf 10330573028832560988168) (lf 11953940565911115726914) (lf 1892455) (lf 3391851)) (node (lf 1368227) (lf 14027432139) (lf 203417436569682) (lf 136349106503696))) (node (node (node (lf 24740957921293) (lf 126455514972206) (lf 24740957921293) (lf 24740957921293)) (lf 11142112670088899674126) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107957911) (lf 12839366271999003951132) (lf 3195205)) (node (lf 10671579275) (lf 113812943986823) (lf 66527500754985) (lf 3539313)) (node (lf 1368103) (lf 114912858300615) (lf 139104664330421) (lf 10201464856)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 3825606697) (lf 123709085573325) (lf 16711884985)) (node (node (lf 87420906365063) (lf 15435874371) (lf 87420906365063) (lf 87420906365063)) (lf 11879702697) (lf 53332287332377) (lf 3359007)) (node (lf 47832447049751) (lf 12416639129) (lf 1843297) (lf 3293523)) (node (lf 10551816850382935736334) (lf 13490512009) (lf 1941613) (lf 3391869))) (node (node (node (lf 10134610055) (lf 12214255651) (lf 10134610055) (lf 10134610055)) (lf 10994736873683535806474) (lf 117661972979858) (lf 139104597410012)) (node (node (lf 26939175854093) (lf 15369683030) (lf 26939175854093) (lf 26939175854093)) (lf 4094074931) (lf 136903762026649) (lf 3522861)) (node (lf 7895918115861830975622) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 1286289) (lf 13893197963) (lf 1135037413527748780) (lf 9663963152))) (node (node (node (lf 5033287691) (lf 1335408) (lf 5033287691) (lf 5033287691)) (lf 7315365933) (lf 14832803989) (lf 3195139)) (node (node (lf 3422740499) (lf 15705350250) (lf 3422740499) (lf 3422740499)) (lf 31339772796967) (lf 14765670554) (lf 3506487)) (node (lf 12416393365) (lf 1745101) (lf 1612345848116297766) (lf 3539307)) (node (lf 368681) (lf 14832771277) (lf 2007157) (lf 10200834072))) (node (node (node (lf 1171471) (lf 138550143057966) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 14564384979) (lf 3326217)) (node (node (lf 10182981059645284720658) (lf 138555109113976) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617327796375) (lf 15101304989) (lf 3342661)) (node (lf 1269899) (lf 127007486173319) (lf 108807751488355205353373736) (lf 3473779)) (node (lf 30239724199943) (lf 936862535504150670) (lf 1135041811574325428) (lf 10469269532)))) (node (node (node (node (lf 1543577607) (lf 113260301500446) (lf 1543577607) (lf 1543577607)) (lf 11879653543) (lf 123709085573265) (lf 70926889558077)) (node (node (lf 113810124972175) (lf 16912449603) (lf 113810124972175) (lf 113810124972175)) (lf 797232803100295312) (lf 66526963769369) (lf 3490079)) (node (lf 118207768879251) (lf 16711622837) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 10551960982613777367054) (lf 15638143177) (lf 68726792478797) (lf 3506557))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 11745452171) (lf 7852433491) (lf 1056863)) (node (node (lf 44531361882121) (lf 136353804124246) (lf 44531361882121) (lf 44531361882121)) (lf 7852236853) (lf 136903761928345) (lf 3457327)) (node (lf 7896026205551422750854) (lf 4228309023) (lf 827491) (lf 3408231)) (node (lf 1843353) (lf 5436448843) (lf 62129454063665) (lf 9664225296))) (node (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 48934106587207) (lf 3285391)) (node (node (lf 10403094675) (lf 16644874360) (lf 10403094675) (lf 10403094675)) (lf 34638307680295) (lf 1810525) (lf 3326265)) (node (lf 17044376608779) (lf 1630279) (lf 15504007335) (lf 3342701)) (node (lf 1482915) (lf 1695823) (lf 8389566549) (lf 10201096216))) (node (node (node (lf 43431850270727) (lf 123157516910646) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688294) (lf 14430134423) (lf 3522833)) (node (lf 954862087519248530) (lf 31339772813337) (lf 14832738461) (lf 3342663)) (node (lf 51131384569877) (lf 1646665) (lf 1925227) (lf 3309941)) (node (lf 100617059377319) (lf 1712209) (lf 1892567) (lf 10469531676)))) (node (node (node (node (lf 4764852231) (lf 15369224222) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 1728595) (lf 68727329366077)) (node (node (lf 113811198697611) (lf 15369617486) (lf 113811198697611) (lf 113811198697611)) (lf 3691405331) (lf 119311441764505) (lf 3227941)) (node (lf 100615582834823) (lf 9150418326558640242840) (lf 12987084341976316444752) (lf 3318163)) (node (lf 87421577519247) (lf 58829040082955) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 15033720928) (lf 22541666230281) (lf 22541666230281)) (lf 8633859947400709554314) (lf 6241820693) (lf 8658067577)) (node (node (lf 10035389073414974177288) (lf 126458870415456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12148170901) (lf 9150593986187843141784) (lf 3162419)) (node (lf 48929945346057) (lf 581699) (lf 1876195) (lf 3211625)) (node (lf 319523) (lf 7315529805) (lf 13577380161131920359472) (lf 15369109520))) (node (node (node (lf 11476885643) (lf 117659421818926) (lf 11476885643) (lf 11476885643)) (lf 26941189349391) (lf 52232641470535) (lf 3416479)) (node (node (lf 14161207443) (lf 15435956326) (lf 14161207443) (lf 14161207443)) (lf 11437233557518980268054) (lf 53332555702301) (lf 3326269)) (node (lf 10537361547) (lf 98530627489893313900199942) (lf 66528037642343) (lf 3441009)) (node (lf 1482925) (lf 12322848423588720623686) (lf 112434676557187076642734132) (lf 10201374744))) (node (node (node (lf 25840603750411) (lf 128655075131446) (lf 25840603750411) (lf 25840603750411)) (lf 1450033) (lf 53332287348821) (lf 3490073)) (node (lf 30238650343447) (lf 66524279136281) (lf 9298167940976408625308) (lf 3391821)) (node (lf 10478164998020038606860) (lf 4899528713) (lf 1630362445917274154) (lf 3408249)) (node (lf 127005338427527) (lf 53331750412305) (lf 2039929) (lf 10469810204))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23c63de828510c1 0x23ce1fe850307bd 0xfc247ac39106a9 0x99a47bc3f50712) (w 0x1e7439a48f980f2 0x23f63ce868e91f7 0x231247fc7830d69 0x1f8a480c8bf0abe)) (q (w 0x24162af8903892e 0x23ac46184970fcd 0x242602d80a8920f 0x22fa208c41107e1) (w 0x1e02481c8e11206 0x1e0c3af490b8f06 0x12a41aa490d8f02 0x243e3ce86b08953))) (q (q (w 0x24463c087830e49 0x245630489138a3a 0x18f248bc55f0c09 0x1df248cc6690f36) (w 0x1e743cd491b8f3a 0x247e31e8721123b 0x23ec3be49218a3a 0x248e2af89170a9a)) (q (w 0x249646f840d0f81 0x249e412840d0f59 0x154c494c6630e75 0x247648e877c9257) (w 0x246c363492d8c7a 0x24c61d684ca925f 0x24ce017805d0025 0xfcc49ac3c711e9)))) (q (q (q (w 0x24e63ce875a926f 0x2444304479b8f36 0xfa41ca803a9277 0x24f63338698872b) (w 0x1684374877b0ea5 0x1cac33a45a1868e 0x250611c827c927f 0xca24a1c1f104c9)) (q (w 0x243c3ad4945844e 0x25263d2863c928f 0x1a6431e86670f4d 0x1adc3b186948d33) (w 0x25361ab83f49297 0x14724a7c2391021 0x24dc1fa4951881a 0x180e30185be926f))) (q (q (w 0x68235fc7890d7d 0x24e439a412b8256 0x182c48685ba92a7 0x255e4a5819492ab) (w 0x256619b80ff032d 0x1ba24adc2570c61 0x139c1a3871b0ef6 0x1c6e18a81e489cf)) (q (w 0x25763c787910e45 0x21ca4afc83b0025 0x1ca24b0c859014e 0x1d8c38249638e56) (w 0x1c1e39587068e0b 0x198436549658d72 0x4a4b4c2e112cf 0x4a0aec15d02be))))) (q (q (q (q (w 0x20fc009496b90ae 0xd1c32e86ee92db 0x104c1aa496f8d4a 0x10b4009497189d6) (w 0x1e863d0863c92e7 0x13ee27e84fb06a9 0x134238dc3190e35 0x12a24bac4f5074e)) (q (w 0x198c35b449f893e 0x25b404e889a8953 0x226404e801292ef 0x25de4bb85011076) (w 0x25e628185071155 0x29c430497792ee 0x25cc26a497b9136 0x2264053885e92e7))) (q (q (w 0xd524bec97b0a02 0x142445c497f881e 0x142444c49819052 0x141c40c4983902e) (w 0x4a4c1c9830a16 0x1b1a421c3551086 0x24bc17049858f3a 0x261e46288770c12)) (q (w 0x1a5c17086650d9d 0x18ba4c4c18f0d9f 0x1c4a4c5c5430a8a 0x263634987138f06) (w 0x1e74388498f88d2 0x1a3a4c8c77d0e23 0x259c349468f9272 0x16fc33387669327)))) (q (q (q (w 0x265e4188012932b 0x1adc4ccc7630f45 0x266e13486b78c7a 0x1c0a333c6670d75) (w 0x26761f184690e26 0x220a4cfc4f506a9 0x268643b8875090a 0x1e3a4d1c7110e41)) (q (w 0x199434b49a58f22 0x269e05381a08d2f 0x26a633287290a35 0x7924d5c4e906a9) (w 0x215c43789ad851a 0x263c0c849af91b6 0x26bc147886e9363 0x22bc41d81e4935f))) (q (q (w 0x26d637283469367 0x26de0e481cb0649 0x26e62a185450c61 0x7924dbc9b70e36) (w 0x26dc4ddc8db10ae 0x1a924dec3150632 0x133a32ec1d10cba 0x140440d46a581be)) (q (w 0xa3c4d649bf8a12 0xcf412a8324935b 0x270e0b581a09383 0x2716430823712d9) (w 0x271e04e809b10b9 0x6824e4c23904ed 0x162a4e5c1670136 0xebc00949cd8472)))))) (q (q (q (q (q (w 0x24ee49d851e939f 0x1c844e8c79d0e01 0x275631f882893a7 0x1a524ebc993031d) (w 0x276e1f189d98e0a 0x277632286491189 0x277e43b86471105 0x1f9a47fc8ff0d95)) (q (w 0x65a4f0c7eb0c82 0x276e408885d13b6 0x278e408850910bd 0xfcc1f6805d0151) (w 0x207c28488ae93cb 0x27a64c7819693cf 0x205a4f5c81110be 0x20424f6c819133a))) (q (q (w 0x132a4f7c85d0a16 0x157c2a849f1875e 0x27d6410882513e7 0x27de413850b114d) (w 0x27e64138509116d 0x157c4fa89530b7d 0x4a4fac821104a 0x20dc00949fb905a)) (q (w 0x22ac282881893fb 0x141441049ff937e 0x14b44114a01917e 0x281629688c09407) (w 0x147a503ca030a0a 0x206c3f6882909c2 0x3de15f80f69413 0x282e40f85051179)))) (q (q (q (w 0x283641f8505101d 0x9e24fac9f5104d 0x284604f8a0f846e 0xce4134894b032d) (w 0x80e0e382029427 0x65a3d2c72b0f49 0x191c4754a158d32 0xc924eec9dd1186)) (q (w 0xf1c20e4a178546 0xe461f983f50722 0x16fc50cc6630ec1 0x1842c585329437) (w 0x217c242886c943b 0x150c1e885ae943f 0xd2c1a7841c9443 0x28962e886089447))) (q (q (w 0x16e2513c6610f02 0x1e743a24a299202 0x1f72516c77d1457 0x28c62458a2f834a) (w 0xc9a519c36f07e5 0x28de16e8a358532 0x68407c82ed10ee 0xbd431d86c702d6)) (q (w 0x7640ef831e85db 0x19a43be8a249473 0x6943ee848b05da 0x23144df82f50c6e) (w 0x28da176c501118e 0x28bc43b82f5020a 0x18ec3be86690d8e 0x1822512c501137e))))) (q (q (q (q (w 0x17445128a2f9462 0x23144df82f50c6e 0x28964df81650a02 0xe6c518c41f09a9) (w 0x28f617483269477 0x28c4bb8165144a 0x140444d88c705da 0xbb62298507137e)) (q (w 0xc9419480e10551 0x28fe4a385ba944b 0x1644142890104d6 0x218446181f100f2) (w 0x18dc51282270462 0x22fc43b883f0c76 0x290e3c1876c9483 0xc5438d8a411035))) (q (q (w 0x290645e883f034a 0x291630389011185 0x1da4523c6690efa 0x22fc29686370b92) (w 0x231446385d11182 0x5ac0b081ba9493 0x290646080ad1482 0x13244c3847d08f5)) (q (w 0x9ec1fa81e7006a 0x226c4b6809906da 0x3fc285816d047e 0x6cc40d87dd1472) (w 0x17c52087bd034e 0x292414c8327064a 0xbd431d86370676 0x17ec43b85f7107e)))) (q (q (q (w 0x231c17688ab0ba2 0x24e43a24a41918a 0x29362be85bb1497 0x1da2527c5911185) (w 0x292c2be479d8f3a 0x294e1e483b494a3 0x29c52ac4cf09aa 0x135423983f494af)) (q (w 0x29662828503102e 0x11ea52dc5d10c51 0x13541d383eb093e 0x16e252ec42d022e) (w 0x1d6c52fc5910abe 0x171c3b48669104a 0xfcc23d83f7083e 0x174431b836d0242))) (q (q (w 0x5841964a61893e 0x16042e482270532 0x1df433487450ed2 0x29843e684970c12) (w 0xdb41fa839b074e 0x174428188170c6e 0x28ac3c64a638a0a 0x20942c886250af6)) (q (w 0x4c21684cf09ae 0x57452c839b075e 0x2834505863714c6 0x17dc5008503102e) (w 0x296628289ff0ba2 0x89c531c2990659 0x1da42c085c914cb 0x18243be86690e8a))))))) (q (q (q (q (q (q (w 0x4c52e87cd092e 0x205c31b839b075e 0x2092533c5050a06 0x297e31b83f714be) (w 0x1d6c52f847313c9 0x1da4046809f0cd2 0x107c21685c70026 0x205c0ae8a6709aa)) (q (w 0x279628285d10a06 0x171c534c79d0eb5 0x13541f6841f14be 0xa144124a5f8ba2) (w 0x29ae31d86b104d2 0x11ec1cc842906a9 0x1824303847d0aba 0xfa453586690efa))) (q (q (w 0x29ae0378637074e 0x29b63b587910d91 0x7c4535816114bd 0xa401788110f5a) (w 0x27941b680a50126 0x205c5068a0b14b2 0x28042fd88130a06 0x14144ff85d10bee)) (q (w 0x296614c832493cb 0x9ac16d8a6f844e 0x1dac32f86b30d92 0xf3c27f4a718c76) (w 0x107c23d84cb0892 0xbc1f68a710b8e 0x1bc02c80a906da 0x27fc2fb8a0103e2)))) (q (q (q (w 0x297c23984d494e3 0x24c538881094bf 0x283402c8013014a 0x27fc2fd881302da) (w 0x29ce1b683f494e3 0x5b4538816f0026 0x17dc5008a0d14be 0x29c641489ff0ba2)) (q (w 0x24ea53ac9110a3d 0xfcc3e683f7092e 0x205c31b836d14c2 0x138428285d10a06) (w 0x11ec06e83269277 0x133c27f844914c3 0x24ec009816d085a 0x29c41d78a0b074e))) (q (q (w 0x1fb45068503102e 0x209c17a882313ca 0x27fc2fb8a011406 0x29de52085051052) (w 0x181c53cc55f1049 0x17243b486690efa 0x29dc23c80e70532 0x5b426784ff089e)) (q (w 0x18dc49d8013085a 0xebc2e88a0d1416 0x27943f68a71074e 0x17dc5008a031052) (w 0xbd4413882313fe 0x29042828503102e 0x240b68a6694ef 0x1eb40f88a6a94cf))))) (q (q (q (q (w 0x29404980291022 0xfac53380131266 0x279453883af14ee 0x204c5008a030ba2) (w 0x208c40b85fb0bee 0x27fc5058a0d1052 0x141428182f5104e 0x69418f49339482)) (q (w 0x27400981d303ae 0x29ae2fd89330146 0xfac27f844908f5 0x10b426a84cf074e) (w 0xc9253bc12502ca 0x29dc5354a7b847e 0x29ae49981a31266 0x15fa53ec77d0c15))) (q (q (w 0x8fc1944a7f9496 0x20ec0538a391503 0x29ac4af8165034a 0x24cc04e80a305da) (w 0x29ac4af8165147a 0x24cc176809d0146 0x133c02d8a5294d7 0x107c0b5832d09aa)) (q (w 0x294e2e485c70532 0x1df4303855f1149 0x14b452987690cd2 0x228c2fb88a10ba2) (w 0xbd431b8a6b1132 0x24cc520850305da 0x29ae0b5832694a7 0x19a43b485c90532)))) (q (q (q (w 0x1f6424b86090efa 0x22842e8852d034a 0x18dc44c88a30bee 0x4a541c50305ea) (w 0xebc542c129024a 0xfca543c4d50342 0x5ac5434a8987ee 0x147a545c5c7083e)) (q (w 0x18dc40184e1124a 0x2a3e2c888b4951b 0x18dc3fd84e10c4a 0x2a342968a8a9523) (w 0x2392545ca910bee 0x1f0c270851f081a 0x1c945458637100a 0x197c33087690f1e))) (q (q (w 0x1df43bf87810cd2 0xbd42e886370c12 0x294c54181a70346 0x294e49982ed1482) (w 0xc7a541ca41092e 0x74c0eb883b0bf6 0x2a3615e83269517 0x1894548c9a50efd)) (q (w 0x241c48285910c0e 0x17dc2e88a530a22 0x2a2c54187db0fca 0xbb452082f50c6e) (w 0x21ba482c933034a 0x153c0f381f104f6 0x182c3be86690e6a 0xcec24b88ed0abe)))))) (q (q (q (q (q (w 0xbd431b81a50fd6 0x238c29685fb110a 0x29da529c8e90bee 0x28c4b58a838346) (w 0x22e45298a8b813a 0x140c17689051152 0x4a482c9331482 0x294e04e80a31506)) (q (w 0x2a0e0d08477150d 0xe44543c4c908f5 0x664009836d07ea 0x69c541816502d2) (w 0x214c45388b714a6 0x29042818933120a 0x5ac4ff42ed85da 0x217c1188278920b))) (q (q (w 0x18dc3ad85bd050a 0x19a43638a369267 0x22d420685911266 0x3e40d3833b0f76) (w 0x21d44d989050342 0x18ec45588b91166 0x17cc4ff85f505ea 0x2416176831b062e)) (q (w 0x79c0f8827b10c1 0x154c1cd894c9267 0x198c3a3873b0af6 0xb8436486cd0cbe) (w 0xcec31d8a4f1266 0x226c3ee852d020a 0x231c4608877117e 0xbd418e89050a02)))) (q (q (q (w 0x17cc4bc85f10bea 0x299416d490585da 0x18ec35886c704d6 0x9ac47f82da9267) (w 0x289419382270532 0x4c0b283170c76 0x21d40f8809d0146 0xbd4458883b1132)) (q (w 0x25f403785f10bea 0x28de2f989ff12f2 0x1cec2e6845f0aa5 0x1b3432f86630ed6) (w 0x18ec16d8a418d92 0x25b40b28a351527 0x14b40f8809d0146 0x230443b88bf1136))) (q (q (w 0x24144be8a370a02 0x17c42f9897913fe 0xbb617a82ed0bea 0x192a482ca6b137d) (w 0x1434d89bf8f12 0x8a41158a9583a2 0x29ee4e08a7a952f 0xbb441f832700b2)) (q (w 0x182254cc29904b6 0x16542b74a9b8ba6 0x5222b7c53903a2 0x168c2eb85c70872) (w 0x15bc0e782150ac6 0xe7c1a3848f1536 0x444115857d0b02 0x1d44327867b000a))))) (q (q (q (q (w 0x195c34d86e50e7a 0x1bcc37a864d0ca2 0xdf4011835f0de2 0x153c2a98539067e) (w 0x1dac365873905c2 0x198433e877d0e8e 0x1acc35a86690cbe 0x140c31d86370d62)) (q (w 0x8e29685050a02 0x1eb40b680930025 0x1640b58a0d102e 0x4462828503065a) (w 0x20540548015152d 0xcb402c816b04b6 0x73e11382990386 0xa0c0e78a6b1039))) (q (q (w 0x9a41138111015a 0xa7c14d802304d6 0xa640e1806f0c76 0x208a011ca990a0a) (w 0x8c460850514d6 0x125c30440238532 0x17cc54988aa8223 0x23042a38a490a5a)) (q (w 0x5ac19441cf8046 0x9ac1cfc2270507 0xb6c36586610d6a 0x10e6037863b0046) (w 0x17242b7c5d1104d 0x27fc4148a030be6 0x1dac0e785050872 0x8c16d86c90cbe)))) (q (q (q (w 0x299c53840238c76 0x27c4f285d10026 0x208c4088827014a 0x140c28288171052) (w 0x27fc2f98a0d1416 0x261c23e8a60839f 0x13543ee83eb01fe 0x18ec31b816d14ba)) (q (w 0x17cc46285d10596 0x10e6216850b1136 0x25b2328c7910ed5 0x226c052809f0872) (w 0x231c430881b0a16 0x27fc5058a07039e 0x10b452a44398046 0x26c050896d02ca))) (q (q (w 0x25ec43083d712f2 0x5942168a568caf 0x271c42e80a113fa 0x182449782da8cf7) (w 0x1f4c07384970532 0x29dc52e84cf030a 0x17440b28125085a 0x20b4437886d0026)) (q (w 0x19ec05380a310ca 0x140c4be89c70be6 0x18dc01184390cae 0x1e743be40238c76) (w 0xa6430484398b92 0x6143e980e7092e 0x10b453b8a5d099e 0x14b42e88165024a)))))))) (q (q (q (q (q (q (q (w 0x20b4437886d0026 0x29c051886910ca 0x25f44e385f30cf6 0x39e31b86570a06) (w 0x18ec2e48a6d05b9 0x1f7407f8a35030b 0x23142e88a0b14ba 0x2944b688c70be6)) (q (w 0x206c285889b013e 0x27fc50381cf10c2 0x5b401181f101ce 0x226c052809f12da) (w 0x73c430881b0a16 0x8c0f880e7140e 0x182422e82dc8047 0x19a432f877d0d92))) (q (q (w 0x18ec31b87690ed6 0xb74497860881cf 0x39c2e5846108aa 0x2412073c63b0c6e) (w 0x174407381cf8532 0x17dc2f888ab118a 0x39e01188c7117e 0x280222eca6b13fd)) (q (w 0xa6422e85f714d6 0x211c5298a008deb 0x1cf628185f71142 0x147c497c40d1169) (w 0x107c26784d712f7 0x19843b487250b96 0x18243be87810cd2 0x59404b87bb0c6e)))) (q (q (q (w 0x226404e80a312be 0x1f6a4c3c5010a06 0x299e24b8a61834a 0x22dc4ff8501130e) (w 0x140439e88b10be2 0x1bd601180e70dea 0x22c42e885f1116d 0x1744471473d9172)) (q (w 0x1cf42f985f711c2 0x8c07385010dea 0x21cc52988128047 0x8c073c5fb1062) (w 0x182237ac5050a06 0x140431b877d14ce 0xa6422e498793fe 0x261c33487690b92))) (q (q (w 0x22dc45885d10a5a 0x22e443a85f50bf2 0x8c28086f51166 0xbcc0f385528deb) (w 0x17242e3829908be 0x28ba39ac7350ed2 0x48c39a86690efa 0x226c04e80a312da)) (q (w 0x27fc45585d10a5a 0x17ec46288bf12f2 0x230443b85f50bf2 0x18dc01186f5118e) (w 0xa9c535402385da 0x28c4b685fd0deb 0x27fc4bc889b013a 0x1f7239ac5ff0a8e))))) (q (q (q (q (w 0x28be0d2898785fe 0x18ec2e48a6d05c5 0x73e0e788aa94cf 0x118c32f87370aa5) (w 0x73c2e48a670ed6 0x17d443b81f10a5a 0x22ac4608735118a 0x1cd64ff897912fa)) (q (w 0x1cde3b587910e6d 0x118423185cd0aa6 0x118452082e288c3 0x73c43b81f108c3) (w 0x14b42e888c50bea 0x25f445588c10c76 0x2312231c9ff12f2 0x290643b8a2f945e))) (q (q (w 0x2902231c4630e69 0x118c45f85f90be2 0x1a5c0c7446393fe 0x5454b826b0d72) (w 0xa7c168816d0026 0x222c41e806f0c76 0x1640a9883f1176 0x2a5c359826a8e6b)) (q (w 0x41c0858a418cbe 0x1cd42e48a670ed6 0x222c41e806f0c76 0x5b44b647359176) (w 0x21840f8873494e3 0x14b402c8a71014a 0xcf239ac50b1136 0x2a661348a9384fe)))) (q (q (q (w 0x18ec3b5865f0d66 0x2a7651a85c89537 0x1bc43081f11536 0x25b254dc8c10a5a) (w 0x297454d80a5013e 0x206c285889b0e6a 0xbe417f87dd034a 0x231445f85d105fa)) (q (w 0x17ec2f985f710ee 0x22f446388c108c6 0x4a231c02305da 0x282c50687cd14ba) (w 0x205a39ac0a7013e 0x5b4009467b8cf6 0x27c50687351537 0x96c33d80a7014a))) (q (q (w 0x2a239ac5050a06 0x66c02c87cd0366 0x172414c8a7a953f 0x9a4359865f0ed6) (w 0x20440f8833d04fe 0x18ec54f800b02d6 0x1cd4282806f05da 0xb2c2ff85470bfa)) (q (w 0x164231802305fe 0x68c53b87d88e6b 0x6943e84a77834a 0x1f6253dc9fd14a6) (w 0x29ec04e8a9f834a 0x29744e74a7794ee 0x283440b87cd14be 0xc9a4e7ca771416)))))) (q (q (q (q (q (w 0x54421481ad01ee 0x297c1d3849f08f6 0x140c50588170f9a 0x17fc2a385fd0a0a) (w 0x2a7a07bc52d0596 0xa401780f70146 0x1cd44e780090066 0x118c282850305da)) (q (w 0x17f4296802305fe 0x3de16585ff0a8e 0x3dc4148a8b1151 0x141428185470bfa) (w 0x3de2ff82cb08c6 0x22a442b8a531171 0x211c52988a08e6b 0x280242bca610bee))) (q (q (w 0x3dc42b89ff0bee 0x1404281802305fe 0x17dc45b40f788c6 0x17cc458485791c2) (w 0x290242bc8570be2 0x1724533876b0206 0xbdc17d845d0532 0x257c06581a50fb6)) (q (w 0x20e4051809d03e2 0x22b4444889912fa 0x8c037863b13fe 0x3dc42b852d0a06) (w 0x294a011c4630a02 0x209c3b5c8a710a6 0x141428180230be6 0x208a011c0f708c6)))) (q (q (q (w 0x212c45988a314a6 0x1cd62e8873481ef 0x15bc414476b8ed6 0x1cd43b588b68adf) (w 0x11f44bd47358ade 0x1ce42a7855d0c22 0x1ad433486610e42 0x17fc42b86370d62)) (q (w 0x2a623b5c5010be6 0x25f403782ed0c76 0x118c2f989ff0a06 0x13441cd857a92f7) (w 0x197c26b861d0e8e 0xbb44bd86b30ed6 0x25c3dd88b90b9e 0x274051895f02ca))) (q (q (w 0x118c28085031132 0x14b40f885f313fe 0x17cc42b89ff12fa 0x3dc01187350bfe) (w 0x118c28185010a0a 0x27437a895e8047 0x27fc44c88750146 0x1404282802301ce)) (q (w 0x12011c4630a06 0xdd2073c64d0c96 0xfc42fc80f78712 0x341d7813307ea) (w 0x48c0094463800e 0x95411f464b824e 0xcf2326c33d0652 0x1dae11f873584aa))))) (q (q (q (q (w 0x25ee33487450af9 0x10342de875b0a5a 0x9fc19488b5044e 0x273e547833d0c6e) (w 0xa6433486c705b9 0x125c30483270efa 0x273c39e885705fe 0x69c32587bb10ea)) (q (w 0x18dc0d080f908c6 0x226445982ed0c76 0x20ec0d287db12f2 0x22ac45c802313fe) (w 0x29064d2875c939f 0x273e4ff816b139d 0x17c231c4630341 0x13fc21784ce94a7))) (q (q (w 0xfd41f983a71446 0x294c152896d006e 0x5ac19483270342 0x22f419e81a7135a) (w 0x26b641f81a50346 0x682529c03707e5 0x118a352c1650d4a 0xbb44d6446382d2)) (q (w 0x25e44e785011136 0x172a4d6c02313fe 0xbfc4b44a5d8ba2 0x26b43b5828292d3) (w 0x25e444d81a508c6 0x140441f802313fe 0xfc2176c2ed139e 0x160207bc3f501ee)))) (q (q (q (w 0x118c32549ad8a5a 0x110c27f411b8236 0x7240e5832c88c7 0xbb40118a830c97) (w 0x140c43949cf82d6 0x140c4534a5f90ee 0x140c4634a67918a 0x5ac2674a779152)) (q (w 0x18c13e885c94f7 0x27f426a81e703e2 0x4a4092847705c2 0x19a40d086c701f2) (w 0x125c304877d02d6 0x140c45087d905fe 0x17442fb863b0c6e 0x2a3e03184d49517))) (q (q (w 0x4a4092847712da 0xa640b5832d0342 0x2a2c3ee82ff1492 0x297c5338a77034a) (w 0x17cc2fd8023139e 0x16024e7c2ed0bee 0x1db43308749128a 0xe6c19382990b92)) (q (w 0x293c2bd4a4989aa 0xe6c3308749149f 0x11cc2e383f50eda 0x17cc46285d1083e) (w 0x127c4c386089517 0xe6c527498788fa 0x142c44d836d07ea 0x1f7417f8a44949f))))))) (q (q (q (q (q (q (w 0x1df44c3847b0242 0xe9c52787450cd2 0x5bc4b6836d07ea 0x17dc31b8a4902da) (w 0x23142e885fb10ee 0x142c44d8a8b0be6 0x29161d383f48e8b 0x231c46087451035)) (q (w 0x28045038a0b0046 0x1d1617685f7139e 0x198427087250a3d 0x18244f287810fda) (w 0xfdc24f87cd05fe 0x11c41fa83f3074e 0x205c505863708fa 0x17442fd88130a06))) (q (q (w 0x279628285f3104e 0x24ec527c2ff0f99 0xfd423d83a70242 0x5bc00987ed06da) (w 0x282c524816d02c2 0x205c2fb8a01141a 0x17442fd88130a06 0x279428285f3104e)) (q (w 0x15ec2c888249277 0x1db41cd86610e92 0x107c23985c707ea 0x208c41385d11276) (w 0x140c28288171052 0x273c5008a070e8a 0x8c17685f30bee 0x13440b08a088047)))) (q (q (q (w 0x189426b85130a22 0x174431b87210f1a 0x163c41485f3104e 0x140c40b83ad0b0e) (w 0x282c50685050a62 0xbb601189ff0bee 0x144626883d30b5d 0x253c289c1f104d5)) (q (w 0x1bc17686690d62 0x28042fd88130c76 0x2834298858d044e 0x205c01183ad0bee) (w 0x27fc50585050a06 0xfd41b68a9a85db 0x95c28882ed00be 0xeb429885870b1a))) (q (q (w 0x282c50688170bee 0x1414281802313fe 0x1fe454187fa85db 0xeb405189728e8b) (w 0x25ce1d685869277 0x1fe2088c2ff0221 0x2a3c00949cf8346 0x37c21749e588ee)) (q (w 0x28260d187fa940f 0x10bc524c0e5064d 0x5ac26a84d10886 0x8c44c83ad1517) (w 0x2a3e17685010a06 0x8e454cc1a70155 0x3409281a11276 0x72454780230012))))) (q (q (q (q (w 0x44454f4a9b85da 0x1ac4334877d1543 0x174442e81f104d6 0x29dc45388a10142) (w 0x1bc02d893b0026 0x8c31d86370342 0x17dc2f982270a06 0x2a6c17681c9151e)) (q (w 0x2a8c09489e49547 0xbb40e48a8f1536 0x4424f2c2ed02d6 0x144253ac49714ea) (w 0xeb42c3825702d6 0x17dc43d88730a62 0x279454781c90bf6 0x279617685030046))) (q (q (w 0x14c254dc1f10aa5 0x2a82551c1cd0a7e 0x18dc3c7865f0efe 0x13844e74aa18a06) (w 0x163c31b8aa10c4a 0x17442fd8a5f0b12 0x29dc28185f3114e 0x17dc551858d075a)) (q (w 0x8c4f282ed151e 0x273e270862485db 0x279602f80610b19 0x231253bc3ad07e9) (w 0x29c2547c5f30ba2 0x142c44d89e506da 0x17dc1768aa31036 0x29c6011816b13fe)))) (q (q (q (w 0x95c5388a2107d9 0x226c1d6858d0b0e 0x206c2fb850b1546 0xbb4011816b13fe) (w 0x161c12b851094e3 0x17dc55183ad0b1a 0x2a860d184fe8a23 0x13442c3842907a6)) (q (w 0x206c2fb8aa309aa 0x29c4288889b0a16 0x2a961768023117a 0xcc1b9834b1541) (w 0x197c3bf898708f6 0x135c26186250f1e 0x231c54785f70c6e 0x17cc41f8a85118a))) (q (q (w 0x142c40d85fb10ee 0x22f453885111136 0x8c55283ab05da 0xb6c53685ca86e7) (w 0x28443081f114c6 0x133c20f842d12da 0x18ec2c7858506e6 0x17dc45f88c7151e)) (q (w 0x17ec43b85f3145e 0x144444d850b1036 0xbb401188bd14e2 0x291c3634373954a) (w 0xb6a4c3c8c50c6e 0x2a3c31d8987146a 0x21dc2f98a2f118e 0x226c285881b0bf6)))))) (q (q (q (q (q (w 0x8c45e8a710a22 0x21824c3c5f705da 0x16244c381f10472 0x22fc2fd887706e6) (w 0xbb401185f71546 0x16c02e858c86e7 0x8c2fb8aa306e6 0x261e52484d486e7)) (q (w 0x28c4bb8023075a 0x29c417689791136 0x281a1b9c37313fe 0x142c44d4a0788ee) (w 0x8c4ff881b0a22 0x144653882ed117a 0x13542688443140d 0x29c41b985110342))) (q (q (w 0x2a144bc889a940f 0x68450383b3075a 0x20fc53883730a22 0x2262011c02305da) (w 0xeb4176c89b0a02 0x251c134437392f2 0xa1420681f10b82 0x23c05087b910ba)) (q (w 0x1bc281863b0c6e 0x147c24b8a9e8a23 0x16e43b086630e4e 0x2a6404a87b9081a) (w 0x27f421684cf09ae 0x163c452855f0a22 0x140c45086370b12 0x244430545118bee)))) (q (q (q (w 0x1f6424b82ff0a3e 0x22942af840d034a 0x140c31b80950f72 0x10b426784d71532) (w 0x299c2fd8a5f13fa 0x17dc28188a10be6 0x103414285be8b83 0x18c42e781108ec3)) (q (w 0x19a43be81a50fb2 0x21740f8826b0d62 0x89c2c285c10142 0x2a140d0806f0a22) (w 0x18dc28188371142 0x17dc55180230c76 0x299c2fd8a5f0766 0x14461b983ad0be6))) (q (q (w 0x1ad413488f11185 0x7c416d86cb0cc2 0x28a22e0c63b10c2 0x18dc2c788c30802) (w 0x281e11c8588906f 0x1b1c334875b106e 0x2a8c2f9863b05b6 0x1702514c3730bee)) (q (w 0x17dc45f806f0472 0x291e1b985fb14be 0xb74305813f0185 0x199436387810cea) (w 0x100448086690cc2 0x230c3ad875f0eca 0x162413b883704fe 0x170451481e7148e))))) (q (q (q (q (w 0x18dc0d287dd146a 0x226c5338aa30c76 0x68403785f7117e 0xecc41f8a85145e) (w 0x17ec1d68a5f0be6 0xdce28887bd06e6 0xdca288c9390e01 0x141440b4373834e)) (q (w 0x142c40d45c18a06 0xeb42e0c5c11136 0x19d62e7862e8ccb 0xdca3c0c03904f5) (w 0x16fa1b9c66502d6 0x27449d4665881a 0x17cc43a48379506 0x17c429849398bea))) (q (q (w 0x28a62fc85309277 0x1072523c1cd0a61 0x29b61fa83f106c6 0x20dc55181c90b19) (w 0x29244bb48378bee 0x66c05184d5106e 0x5ac268497786e6 0x16941aa84f114e3)) (q (w 0xfc41c485870a86 0x13c44cf4a8587ea 0x17f2547c4cb133f 0x14fc49d8a290aaa) (w 0x2a161fa8a85039a 0x59427884f51085 0x20dc1b684cb02d2 0xfc41c48a8508e6)))) (q (q (q (w 0xdcc011897707ea 0x25de0b584d4906f 0x11dc0d04a8586e6 0xdcc5388a85098a) (w 0xbb64bc82ec950b 0xc9c2b881db0551 0x23c014841b0732 0x10b4214801306aa)) (q (w 0x150c2d2847308de 0x161c26a81c900b6 0x2a14551819b0b1a 0xbb42fd85f30bee) (w 0x106e1b98023106e 0x21844788a3f04cd 0xcf241bc63b0c6e 0x13540b081bb0e36))) (q (q (w 0x2941378013085a 0x163c1138a0d106e 0x16c03785c10b4e 0x161c46189010b1a) (w 0x8c1b98a0b148e 0x106c4ff85f70be6 0x20de21684d48e37 0x24c0098a3f82da)) (q (w 0x1704506871b150b 0x282c523858d00b6 0xdcc20d89ff0bee 0x2a1602d8a848e37) (w 0x253c289c63b0a25 0x16e43ad86690d62 0x157c54287ad081a 0x14144098827104a))))))))) (q (q (q (q (q (q (q (q (w 0x283431b806f0e36 0x89c50085f30bf6 0x291c2c3858f0b1a 0xdcc4ff85f71416) (w 0xd5238dc41b0b82 0x11cc1b184cb09e2 0x16942e0871b07ea 0x282c2fb8a470b0e)) (q (w 0xdcc011841b13fe 0x106e506801286e7 0x1c6e0ef85ed12b5 0x17b2500c16d09a9) (w 0x16b43184a478896 0xc9c15285ed150b 0x5b426784f10e36 0xdcc0118a01074e))) (q (q (w 0x10b42f985c11416 0x5b41944a0193fe 0x280620d8a011533 0x57627c815d099d) (w 0xbfc07f89d705b9 0x127c08b847a93af 0x2a862d68634953f 0xfb427884f511e9)) (q (w 0x77c54048f58996 0xdcc26383270552 0x2a064ff85fb141a 0x2894552c2c10c65) (w 0x95c11f4a25864a 0xdcc553c635144a 0x23d454085fb141a 0x2940118a0b06da)))) (q (q (q (w 0x11bc50080090b82 0x163c33a48f593fe 0x1c6c11f46758b8e 0x289426283289503) (w 0x23d423d84291502 0x28041b680a5005e 0x283450583730046 0x27fc2f985fb0b82)) (q (w 0x23d602d8328898b 0x2892262c4c500b2 0xfd41d784c31502 0x17cc2fd84730852) (w 0x28962e786329403 0x5b42674aa989ae 0x5b41b6841a9557 0x17044ff84d507ea))) (q (q (w 0x13c4540441b898a 0x2a9a556c4cf0652 0x17ec20d8aad098e 0x17042628a010be6) (w 0xdcc4ff8a0b141a 0xebc26a441b8046 0x8c500841b02de 0x283450589ff06e6)) (q (w 0x267a20dc4c50b82 0x28061fa84cb06c6 0x18ba3a5c7630e95 0x1c6c2f6827904b2) (w 0x10a42618aa103be 0x9e2550c3a70be6 0x2a9e31a825704b2 0xe9c2d686350045))))) (q (q (q (q (w 0x2a9c1b98a0b0b82 0x2a9e01184c50836 0x812557c21704f1 0x9e413e8217006a) (w 0x2ace16085ec9563 0x1c6c2d683270c62 0xfcc49a847b1562 0x13c4263835506c6)) (q (w 0xdcc1d38aa1154e 0x17dc2f985fb141a 0x27fc50585c1098a 0x280220dc41b0046) (w 0x131420d83f508e6 0x8c4ff8a0b0b82 0x297a262c16b0837 0x17ec20d88311506))) (q (q (w 0x85400c8a968b83 0x16042a982b901d2 0x5140a381110c16 0x19f43be87470e76) (w 0x1b34334865f0cc6 0x7c417086c70d92 0x2174296849705fe 0x221c44e88a10fb2)) (q (w 0x1d1453388a3106a 0x18dc2818a8302ba 0x114c1b980230c76 0x11dc07c839b0be6) (w 0x18c55885c1023a 0x68409481250026 0x17ec2fb841b098a 0x15ec2c786308033)))) (q (q (q (w 0x1b242e7865f0e8e 0x28bc29682dd030a 0x6446088bf14c6 0x8c31d801300c6) (w 0xe6c2fb85f306e6 0x684094812501f2 0x6626285c10836 0x6208ec7910e8d)) (q (w 0x135200cc4c50c96 0x5ac0aec1a108ee 0x29c200cc41b0032 0x8c45782b9933e) (w 0xfd41f883890836 0xae2262c01905da 0xe242628501117a 0x106c01183f507e2))) (q (q (w 0x18ca15cc01905da 0x170621784c5888a 0x192e352816b099e 0x8a33ec445085d) (w 0x192e00c841b0c96 0xdcc19482570b59 0x140445e82ed074e 0x6415c864b098e)) (q (w 0x1a9431880228d4b 0x37416082a88d4b 0x68408d86a5064e 0x140441f864b098e) (w 0xae400c82ed0836 0x77c1608a848c97 0x8c19380dd0552 0x46c45783a706e6)))))) (q (q (q (q (q (w 0xae441d816b0342 0x6432582ed0836 0x46e29688568033 0xae63b687830e91) (w 0x25f412d83730c99 0x64176809d12f2 0x39422e464b8836 0x192a326c4cf08bb)) (q (w 0x4c0b288b7146e 0xbb404e883b0146 0x1602325c41b0032 0x1d162e386a58572) (w 0x29d23b6c94704cd 0x1eec4558637125e 0x106c00c82ed012e 0x21d2418c4d70c96))) (q (q (w 0x4c418892f8dea 0xbb404e883b0146 0x16b2418c41b0032 0x18cc21585ed03be) (w 0x17fc41884cf0c6a 0x25d445783730c96 0x20ec051801302ca 0x8c20d8019013a)) (q (w 0x594326464b85da 0x7bc54b464d8836 0x1ac4499826703d2 0xa1428f87210cd2) (w 0x193426b88b5081a 0x25f4037863b0c6e 0x222445688b312f2 0x4c0b280cb1072)))) (q (q (q (w 0x25c3dd809d0146 0x175420d801905da 0xdcc45584970c96 0x17e443a82ff1076) (w 0x13520f7c8571162 0x28c009816508ba 0x64176809d1076 0x5944a2445d8836)) (q (w 0x27441d80a30026 0x147e20d801905da 0x7bc1b9852d1165 0x1acc289892e8c97) (w 0x192c2c087470cbe 0x7bc22e839b0a3e 0x25f41b988b300de 0x20ec051801312f2))) (q (q (w 0x106c00c82ed013a 0xcb20f7c41b14c2 0xa0c20d445d82d6 0x147e22686348a27) (w 0x7844ad82570e36 0x340088a99047e 0x7bc2f983730046 0x77c154464b84b6)) (q (w 0x16c11f816b064e 0x192c28985fb0392 0x6420d837304b6 0x1e24385451383de) (w 0x5942168aac8c97 0x29c41689fb10ca 0x140c33d89c70146 0x7bc2f985130cae))))) (q (q (q (q (w 0x106c0c483730046 0x14b423041ef8032 0x25f431d81f1039e 0x106c283801908a6) (w 0xdcc0f785011182 0x11863c486f8839f 0x144e1a383a30dca 0x4c0e786f510ed)) (q (w 0x27428080a3107e 0x7bc229801905da 0x39455641cf8836 0x22f41b98023120a) (w 0x17c4283897d04b6 0x28c41f801302ca 0x114c00c82ed013a 0x140420d81cf117e))) (q (q (w 0x1744454401983de 0x73e27489708047 0x7be05180a713f5 0x156a176c3ad09a9) (w 0x149426843738aba 0x9fc2de441b87e2 0x195e2c8862a8c9b 0x197e05180350341)) (q (w 0x126c25083a706a9 0x1ac62c885bc8cf7 0xd52359c7830e71 0x13ac26546f989d6) (w 0x1c6e05383f08e17 0x1c0239cc1650341 0xf2426747019236 0x153c2bc85ba8e8f)))) (q (q (q (w 0x12841aa457984ca 0x23fc13247838936 0x12c62588354905b 0x130c418c78308f5) (w 0x1da42e3483b8792 0x1be23b4c52d0cd2 0x122c30446f989d2 0x15ea47fc5d1107f)) (q (w 0x1cec2bc46758cea 0x1984331875b0d6a 0x1b1c36586cd0cd2 0x18dc17f855f05c2) (w 0x15e614281f10c76 0x25fa330c3ad07d9 0x1db42de46638826 0x1b1e05383f48cd3))) (q (q (w 0x4a35dc9950d75 0x26fc37246cb8fa2 0xf4372c347000a 0x51c07680e90082) (w 0x74c009476d828a 0x1f464b781d083a7 0xb8a482c42f0995 0x1cac3b2482d905a)) (q (w 0x24be27686329237 0x2164499c0790f69 0x251e12887d0926b 0x64a3a3c74709a9) (w 0x18224b7c5090202 0x174448ec63d123a 0x247e48f851892e3 0x25e601f8303028d))))))) (q (q (q (q (q (q (w 0xed2298c5f70a61 0x25f626784cb00c2 0x25fe16e8993032d 0x265619c8a6b1025) (w 0x14724dfc5910af5 0xd524e3c4691346 0x12c24ffc4b3095a 0xb0419244b18956)) (q (w 0x125c489860a9417 0xa6c3e849138abe 0x2abc13e4a0d8842 0x18402c83f0946f) (w 0x29862d2858694bf 0x16e2394c91b0e51 0xb7248dc5610812 0x26340cb49939326))) (q (q (w 0xff42dc498d88ce 0x263e4c7819294cf 0x1c5a53ac3fb0a39 0x11a43d2c63d0f4a) (w 0x2a163cf863c9507 0x1e7a550c4e1123d 0x1e3e31e878f0f22 0x1bbc1a3479f8c4a)) (q (w 0x2ab63c68626954f 0x1cea557c33710b1 0x157c2a6863d1332 0x1cac38b473b90d6) (w 0x43c19b8a828e2f 0x245c48685b89333 0x219c435855f1507 0x1b4637186d09563)))) (q (q (q (w 0x2ad631e82dd0f4e 0xfb255bc10505fe 0x204255cc3f10066 0x2ae41ba4097812e) (w 0x128c294437587da 0x24b649689169577 0x14a255ec10f0325 0x204255fc3d307a2)) (q (w 0x6ac4084ac182d6 0x18f2562c3371587 0x157c2a6479b8f36 0x1c943898466958f) (w 0x1ba637483469593 0x2b2e2dc8a410c49 0xbfc566c1b70fa5 0xcdc5604acf90b2))) (q (q (w 0x1c2e1d5870a9583 0x268e23489a30a2d 0x1682376c6ed068d 0x244430245a1849a) (w 0x2b4e0b784d495a3 0x21aa56ac10f05b9 0x1cec4334ad7925a 0x2b5e56b88668e77)) (q (w 0x2042566c48b1599 0x166c1a34aaf955e 0x13a449846ef8dde 0x2b6e112833c95b3) (w 0x216256ec35b11e5 0x6e43d94adf8622 0x652571c07b15c3 0x71c1004ae580f6))))) (q (q (q (q (w 0x17a62a285e88403 0x17ba2f6c5450bd9 0x73429945ef8a8a 0xaa60e582a88a67) (w 0x81211fc1c9047d 0x15142f54205838e 0x16b62a185ac8bd7 0x15ca2b8c5410ae1)) (q (w 0x15042ba45738a82 0x16be2a185ae8aeb 0x7ba2d5c5430b55 0x151452341ef813a) (w 0x24ee0e6893a948f 0x2aca514c1cd1451 0x7342984ab38a8a 0x2b0619a8ac08a63))) (q (q (w 0xe9248bc645122d 0xd041d143a58682 0x8be0e0822e8747 0x177a2b6c5390ad9) (w 0x70c15045df8a7a 0x168e29d85a28543 0x109a2cfc53b0b3d 0x70411644278686)) (q (w 0x7d60df81f4845b 0xd7a1b0c33f06c1 0x714297435f867e 0x141628289588a5f) (w 0xe52088c6470221 0x19244a8439586ce 0x248e322892292a3 0x2af23b5c1c90ed5)))) (q (q (q (w 0x73450e4959866e 0x275e19b89d6943b 0x25fa54bc1c1152d 0x14044e3497f866e) (w 0x268e28089a2938f 0x244a540c1c91501 0x260c4f649138c8e 0x276e4f789da93db)) (q (w 0x28324f5c9e313d5 0x19640024a0d8686 0x196e32d80048cb3 0x12327c64f0009) (w 0x195400246538ca6 0x9e3358026800b 0x74232ac69b03a1 0x1a7c0e8466b8d3a))) (q (q (w 0x1a7635081d08d37 0x94a0e8c6a303a1 0x1abc129469f8d5a 0xaee36282ba84a7) (w 0xd1a350c6e7068d 0x1bfc1e243478dd6 0x143638e850c878b 0x18f2351c7a70c79)) (q (w 0x1e44344463d8f46 0x1a7e3c8869e8d13 0x19ca1e2c7910789 0x1cac33f46738ec6) (w 0x1a2e395868a8cff 0x1a0233bc6e30ced 0x1b8c34646818dc6 0x94e37182528d1b)))))) (q (q (q (q (q (w 0x1cba15dc6e30575 0x1e2437846ad8f12 0x1aa63c486a88d5f 0x19aa327c78b0c9d) (w 0x1e2c350466b8f16 0x194e3bd86528d43 0x1ba234dc77b0d35 0x1d6400246c58ef6)) (q (w 0x1a763ac869c800b 0x1c3a1a3c759068d 0x1c7c32c46e38e3e 0x1b9e38f86ec8cb3) (w 0x19ba286c71f0a19 0x1b8436b466f8dc2 0x1b7e37086de8daf 0x4a32dc6e10cb5))) (q (q (w 0x75c00941c7838e 0x7360e6801283af 0x4a0dec1bd0025 0x72c00941c98392) (w 0x7560ea80128397 0x4a370c8330025 0x211c00946e9901e 0x1bb642780128dd7)) (q (w 0x4a378c7f10025 0x212c00946ff90a6 0x4e3d880128e1f 0x792005c00b03c9) (w 0x440f2400f801e 0x14dc1a2852e8023 0x14be29f853283cb 0x16b2299c4451565)))) (q (q (q (w 0x14244ac471d87a2 0x1cae19a89948e3f 0x2662397c05f1439 0x70c50647598a12) (w 0x1dee56288588ec7 0x72a3c4c35707d9 0x1f423c5c00f0016 0x1b8c36147918702)) (q (w 0x1b8e02f823e8d87 0xfba3d1c0e3064d 0x1e6c2de47a786ae 0x18244c884668f63) (w 0x203e1d383748fe3 0x2042419c6d105b9 0x1d2c31e4847832a 0x212e434886b137e))) (q (q (w 0x43608681090cb5 0x15a43e8484f832e 0x28642de48538ad6 0x264602d823e92b3) (w 0x26562de8a410c4d 0x3c008800b13f5 0x283617f891c9333 0x133a3d8c5910f61)) (q (w 0x2af60a98a1d883e 0x1a5c0c94ac588ce 0x29042dc4ae79292 0xf8452187029483) (w 0x3fc5734ae98b92 0x1fc608287f095d7 0xca419281630551 0x2b7e19b8ade95db))))) (q (q (q (q (w 0x219418b831b1331 0x26ae43289aa95df 0x1f42326c58f0c99 0x95c2d74af18ad6) (w 0x2bd62c3858d15e7 0x216257bc2f50679 0x4142334aeb95d6 0x17442c88ab095f3)) (q (w 0x2bf601881c695f7 0x4044a4871708cd 0x1fc617f87f095ff 0x1d02580c5cf0b8d) (w 0x4044c647418dce 0x17e4433498d8916 0x119a582c8591607 0x1b9c3aa4b078202))) (q (q (w 0x65a2cfc24f0b3e 0x2bec435475580f6 0x173c2c78ab095f7 0x2bec437892f0c6a) (w 0xfdc49888690bf2 0x21a42c789729613 0x17e45148afb1562 0xfdc3bd88650ba2)) (q (w 0x25ce0db87d30916 0x25cc558c92f10dd 0x217c2458b09088a 0x6e429484190bf6) (w 0xd543bd81b70fa6 0xf7a4b9c9ab10ca 0x2c0c1ad89170e02 0x2164265839b10ba)))) (q (q (q (w 0x217420084cf1582 0x245c51689be8e03 0x2c0c516c5d10a5a 0x1744380893110d2) (w 0x132c1cd886b10da 0x2ac42678ac110b2 0x112c42f81b90f66 0x25cc23e849b0882)) (q (w 0x21b44d5886506aa 0xd6c03d89b08897 0x1f4c2fd8aea8e03 0x10640d481b51022) (w 0x20424b9c9ab0a52 0x20c407c819915ce 0x133c0a9897307ce 0x21941aa84290996))) (q (q (w 0x2b0a4b9c9ab0a52 0x6dc3e989b192de 0x133c0a986a3127a 0x2bae1ab8a769563) (w 0x6dc3e98aff1585 0x217c5668ab1083e 0x27ea4b9c9ab12e6 0x2ac62648a5f1572)) (q (w 0x25ce225897310d9 0x2162566c69915c9 0x2b5c5068afb8bf2 0x24f44d84a0d8ba2) (w 0x26c626781530d46 0x1104256885f0fa6 0xd5422589730936 0x27ba225c9ab10ca)))))))) (q (q (q (q (q (q (q (w 0xa5c19e44ad8356 0x3c40ed81df0586 0x7b42ca8a9492e7 0x63c170857b00e2) (w 0xa6c49e86d11456 0x6143c3877d053e 0x25cc22885cf0c0e 0x4b42af852d002a)) (q (w 0x36c4338859159e 0x20c42fb85fb01f2 0x6c40d5881113c6 0x216c4318865036e) (w 0x54c1cd863b1056 0x1ecc43584cb07ce 0x24c44348529082e 0x278a256c4cf095a))) (q (q (w 0x12b421485958356 0x12b424d8594895b 0x26ac43283550896 0x166c3e8444b90da) (w 0x9fc2df44ad8b3a 0x5a40b289fa9063 0x2b3e3cd85b892e7 0x1dea57fc5910b71)) (q (w 0x28523bdc44b0bea 0x1bdc1b04b038202 0x178431946f78cb6 0x2c2e0a984ce9613) (w 0x2c361cd815309a1 0x132a587c5e10c5d 0x2c4e20f8b118736 0x1c4c383846b07be)))) (q (q (q (w 0x1f4c08287a11292 0xfdc42e835b036e 0x17c443384ab0a52 0x17cc42f85f510b2) (w 0x2bd61d68af4962b 0x134440881530e3d 0x14b4425839b0356 0x1a8c49e8af510d2)) (q (w 0x2c244374b178c26 0x216442f8b15162e 0x17d42f9893b10ce 0x112c4d5877b0be2) (w 0x15323bdc86506aa 0x17cc2ca49ab86b6 0x28d2225c44b0ef6 0x21944cc459582a6))) (q (q (w 0x21604286e48ef7 0x181a3abc65d0ead 0x26662b585bf041e 0x172258ac5910c49) (w 0x7942e44b178a56 0x11a400d83e49633 0xf2c1da4b1b86ba 0x2c5e14c8b16963b)) (q (w 0x248258fc9630a39 0x2c8e4358b2187fa 0xb4457d4b25943e 0x35421342d18b96) (w 0xe9257dc5c90b8e 0xe961f183df009e 0x1fcc24b81ad0fa5 0x17dc4334b2789c2))))) (q (q (q (q (w 0x1682595cb251653 0x157c2dc85bf0786 0x216c431857710d6 0x289457d45a190da) (w 0x216c43189b50c96 0xee42bd4b2d8a5a 0x17ec42c4b2f8786 0x290c2298b2c9663)) (q (w 0x14b459788690f42 0x286459585a110d2 0x21bc542863d023a 0x124c59284d7164e) (w 0x21b45918515091a 0xb4616884669647 0x2c523a1c65d0e85 0x26a44a44b258ba2))) (q (q (w 0x21ac1fe8b231353 0x5bc1d984d09647 0x2cae2638326964f 0xc9a564cac90a31) (w 0x138428c4b2d82c2 0x2cd60b087f31667 0x10ba59bc0810dc9 0x1c2c59cc4d101c6)) (q (w 0x2cee1a784eb0756 0x1d5259ec1b70979 0x20443e987b30202 0x217c0d581b70372) (w 0x1a8c49e8b2310c2 0xb4420f89b08eab 0x12cc56b89710fa6 0x290c389852908fa)))) (q (q (q (w 0x2832259c5d10f42 0x21bc0db87d30916 0x1e8e07287a29363 0x2cc2506c2350651) (w 0x1ecc03d8a1501fe 0x6dc0dc88110fa6 0x2c8c43087550356 0x2b5e1cd84d08eab)) (q (w 0x38c591c3b509a1 0x2cc64be842f001a 0xd5259fc4e10a35 0x2bca279c4f709e6) (w 0x13de2c3858d07a6 0x26d2579c5f10ea9 0xee41d2c3a508c2 0xff456e848306b6))) (q (q (w 0x17cc42f44618876 0x146c28e84611683 0x1c144b1886b07fa 0x2bcc433863d1292) (w 0x1d542bb885b10c6 0x1d042b6446190c2 0xe1426c84dd0e83 0x16f428d851d0422)) (q (w 0x252450c89630b72 0x14442de4b438c7a 0x18742bd451187c2 0xffc0d387b28c3b) (w 0xe6c30e85c6968b 0x56c26784d1083e 0x146a0adc4e10fe6 0x258c0ad861d968a)))))) (q (q (q (q (q (w 0x2a144a48a43023a 0x2bcc433852d0f42 0x56e43788691022 0x21824aec95d0c55) (w 0x19d20adc46102b6 0x133c268841f0736 0x2d162fa88588ceb 0x290c08e816b0ce9)) (q (w 0x219c29687a1150a 0x20440ad886915e6 0x258c30e415b88c2 0x118626b88111292) (w 0x56a30ec31d0fa5 0x11aa0adc86108c2 0x2cda084c4250212 0xf9421083fb07f2))) (q (q (w 0x2c6c084846507be 0x12741aa446186b6 0x12bc1aa449d894e 0x2c2c38f44a7896e) (w 0x2164087846b083e 0x1c4c3aa835b0bea 0x2d044a486970f42 0x2bcc433815b0eaa)) (q (w 0x11fc0408084895f 0xd6c084846107ca 0x2852042c3f907f6 0x217c087808507b6) (w 0x218c2fa85f310b2 0x1c4c3aa882b10b6 0x219c31e87050f42 0x258c26b851b15e6)))) (q (q (q (w 0x56c25788611292 0x42659c84ca810b 0x17fc42d88631685 0x4fc0cb415b8a8e) (w 0xeac53044618186 0x12de2d38634895f 0xaa2530c5e30c65 0x3841544af3885a)) (q (w 0x219a585c3250652 0x2b0c0424b1b8be2 0x43c5718a149587 0x17d42f9885910be) (w 0x2163aa80851586 0x1aa632a86a90459 0x112a3aac5f30211 0x2aea561c34b069e))) (q (q (w 0x1b921e4c3c70792 0x1ca428d40498092 0x2cde07f819295c7 0x2ce61e983cb0995) (w 0x2bfa1e7c3cf06a9 0x68c4084aff87fa 0x1e225a3c7f31687 0xd3c08447898736)) (q (w 0x4225a4caf509ee 0x21825a5c9310882 0x144a5a6c47d123e 0xe2c1ba451380aa) (w 0x7bc4234b4f87da 0xe9c0844b5180de 0x54c4b9884696a7 0x1bc232841f09aa))))) (q (q (q (q (w 0xfb41f88ab906ae 0x1af633586bc908f 0x2d56049808d13f5 0x171c2e682b10bbd) (w 0x113422289308563 0x2be62438af896af 0x2d4a584cb0906a9 0x2c3c1aa4b59869e)) (q (w 0x103428d4b0f933e 0x247c243861c96b7 0x2d761fb851a8c3b 0x213e0ca8157109d) (w 0x13540cb89731021 0x2d225afc41f08b2 0x54c5a84b49875a 0x261e0b6898696c3))) (q (q (w 0xfc455c805b13f6 0x26a25b1c3ad0b1a 0x1ca42de4b6587ee 0x2d8a5b4c51b16cf) (w 0x24ec042885d16ca 0x18425b1c86110ca 0x211c30e8b5f1602 0x24f43d08a430e26)) (q (w 0xfc40378ab90d46 0xfb41c6808510ba 0x217c042885d06ea 0x115c3ba82b08c3b) (w 0x16cc23f854d068e 0x2c3c1bb851b0a32 0x15ec437858f0b26 0x18741cd83a71096)))) (q (q (q (w 0x217442d886310ca 0x14b442f85ff010a 0x4743d08a430d66 0x219c48c8721150a) (w 0x17221a3c86b10d2 0xd1a2c9c5d90536 0x2d8c48c872116ba 0x21845a685f10be6)) (q (w 0xd542d28634868f 0x163402d83f08c3b 0x10b45b047758762 0x211e1d6893109a2) (w 0x1dd455c8a3f13f5 0x38c5584775875a 0xeb449884d11563 0x11945a8894c9603))) (q (q (w 0x134420f815301c6 0x14624a6c3ad1262 0x100c3504b0f9222 0x1a8628d835f0de6) (w 0x1c8428d83f70ee9 0x14c4042885d1232 0x1a823bac86110ca 0x1cec2af854f004a)) (q (w 0x21442d886310d6 0x2464390852d08a6 0x123424987a10d66 0x1a862fb8867123e) (w 0x159e2b381ed0a9d 0xc925a6c2cf0c0d 0x2d7e2be8b5d844e 0x21843ba86a110d1))))))) (q (q (q (q (w 0xb72350c34710da 0x43c0cb47758b8a 0x1a8450f891e96c3 0x2c121a3c861068e) (w 0xfc2350c111122e 0x7c1b04b058736 0x54c0b68b5096c7 0x2d961c683ec96a3)) (q (w 0x2d544fd83b107e1 0x2d5420a83f306ce 0xd541d48410882b 0xea6432841516aa) (w 0x10462a7802506bd 0x144a20ac6c10541 0x47450c857d1236 0x14b4542863d1096))) (q (q (w 0x1644042885b10c6 0x2852289c86910d6 0x1e84389846916c6 0x2a9c4da86af021a) (w 0x137426c85150812 0x1b061ab8a88821b 0x1342594c5131651 0x2ca41d68b6382c2)) (q (w 0x1fcc26e84d909ae 0x21841a3886f09c2 0xfd2594c08510ba 0x27ec5aa8b6b86de) (w 0x2a8c071815f1446 0xeb45a484d10212 0x28720afcb011262 0x1abc1b08465166a)))) (q (q (w 0x102408689b50002 0x20ac42d88630a3a 0xd1c26e84d909ae 0x2464390808510c2) (w 0x287a000c9490e2e 0x219c000851502b6 0x57c43485130b22 0x21744358b2910be)) (q (w 0x137426c84d7010a 0x21841a384e10fe6 0x1c444a6400190de 0x14743968721127a) (w 0x135c58083f710c2 0x436042885d068e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,623989486065773527867377172511),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1835103),(17,1135020363916157006),(19,125730867955240634914242567),(36,16617053857906804222867419894030376966),(66,6420043450085575999534),(75,7637735752575106793502),(115,14351864145614343323654),(123,8486466158039661658246),(132,120960642089162),(134,4766920906588738343096746928226350),(136,13872496542762679066649),(141,65977879126102),(142,3416427),(149,968374535870169230),(174,968384981230633102),(194,35062464758535447755767830),(222,80273610948643),(227,91819019944070),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,1026944424931369167),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,194620672491619),(247,932332543839166510),(250,10847144907794660253702),(256,819750800968704134),(257,1035923583082487942),(258,1035927981128999046),(278,1342097980676988938),(279,1342130966025822218),(287,1053937981860438154),(297,130870204740245898366631948),(321,1392799),(336,1378131176279400466),(340,100067639189650),(344,112443752373287389384835154),(348,3039595),(349,130870499888155476302905364),(360,503674732225476187718885390093028809973806),(374,129206710821018),(419,67706265941869320231960622),(431,12027664488512367419398),(441,1040455772025438313),(442,8486466158589753508040),(456,8265118739953760731278),(458,63174011941252126548869255),(463,1302571),(465,1486230763086635018),(466,454634856505791655805331191643960242651202),(468,71032214254187507040264238),(482,126034501605920164077453324),(484,1121520016703463627),(487,1026942225304133832),(520,7261909806448783860371940616765511),(522,1801469541252227090),(525,1013423729169088654),(531,1522263958689046546),(540,207265727266866),(549,8301953677456122576942),(558,11946770591),(560,389328223416177169592833102629515731017742),(561,9298167940976341516444),(590,1121521666105204940),(591,1026940026482163865),(595,1121521666105114777),(596,3481903),(598,20771479616325677961960456857401491490),(599,139103993348301),(600,1121521666642092236),(601,2509133317881590614850586666352687053917372462),(603,139103993299117),(610,139102986608851),(627,247617025508219547944967749660),(633,125359158263965),(635,1135036313882042570),(637,1139536065151606984),(642,10551974489564368805902),(646,14942295097501538697246),(648,2596428236360757788019626344841230),(655,139104664518869),(663,1917155),(664,15302680791),(665,136355885244595),(691,13208413748962376736809),(694,13282196222757367775272),(695,1135043456143368222),(696,136355080093864),(697,128108541313192),(698,136355079848104),(700,20106865613482366968483541180318138385),(713,1666400588180938805),(714,417819),(719,2271899778577775247328590166507581),(720,4103674715687222061401397544894534061587497006),(721,13429788193594314162220),(725,138554371817644),(726,130307833036972),(727,138554371571884),(736,1139531666366816402),(751,13724936103172250435636),(756,138555110105300),(757,138555110105268),(758,136355885252788),(759,138554908508340),(769,911162559004888571988586995760),(782,9335110972568556437704),(798,233105055793214),(805,3187027),(806,13577871088677286715472),(807,14499438098204019736582),(808,3416435),(809,14647012050793696149510),(810,14315123789751604543522),(811,114852675792884724251983932),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,932336942758183047),(816,129206576603334),(817,1026944424327389391),(818,111225898279992692725645329),(819,3547439),(820,2596428236360241198103724942508046),(821,14499591230488700059682),(823,3350793),(825,3481873),(826,111838994896594226715123810),(827,3547409),(829,8412728726839155613899),(830,134704537428114),(831,3514649),(832,3547417),(836,3416349),(837,3514653),(838,3547421),(839,3023135),(843,3514655),(844,157788509290558),(845,14647165183078376472610),(846,14794739135668052885538),(847,126034501461787381667807244),(848,7626616850680985588667554642378777),(849,237503102304318),(850,1670894292203814954),(852,247603725590029681966163705866),(854,3187043),(855,3187015),(856,111225898334040836727767088),(857,3449191),(859,166584602312766),(861,11179303431549678649392),(862,11252964273515818975266),(863,3186995),(864,113808983597127),(865,2777395),(866,14647165200672710262850),(867,932356186829086879),(869,684627416971264024),(871,10588710352276196474902),(872,3547447),(875,3350841),(879,3350845),(880,80273610948675),(881,1053937981860438171),(882,2028448957264014187361744988487686),(883,14942313105852063088706),(884,711649014735487006),(885,1035908187906162790),(886,80273610948720),(887,1010196855158188369478356107330),(888,702641815480746012),(890,12282224787),(891,2068998919981883390543564107759622),(892,125359426871496),(895,1116972981198831736),(896,2089320948503085825950329960841233),(898,3481935),(899,3514703),(901,129207717478605),(903,1053922586415644778),(904,3383639),(905,3449175),(907,3514711),(909,936862535503962271),(910,130307833077932),(911,1288077325875011610),(916,3023201),(917,100067504021551),(919,1062974871619985547),(922,12349448363),(923,3039591),(924,87421241942158),(925,4665385050663646290981949220044846),(926,1135024761694109782),(928,2434149150677748508063339809095720),(929,13318999609771288756258),(930,4280126564142317912106),(931,14094540954),(933,3481963),(938,136903963345098),(939,13466573562360965169186),(940,4722762847470307696671),(944,111225898279992692725637137),(945,2028456387020017684954729966567464),(948,1860050424959918162),(949,1053943479552794762),(950,3122240455364105195389349438561857214248787978),(954,93696067932079866765565974),(957,810743601982406702),(960,896313094615187591),(961,1026944424662982860),(964,114363101438023),(965,8412526043962317013138),(967,209465555796030),(968,16617155289764583561958767352223170594),(973,202868486029374),(974,3383667),(975,38690238436163497690366014),(976,230906032537662),(977,1728659),(978,188574834868286),(979,936862535503691847),(984,316950433158366405036788400176),(1000,2028448957264014187371642338213922),(1016,2596448045819238029366478682644505),(1031,8486466158589753532616),(1046,153521189446297461233054695446),(1048,13577600845760602898512),(1049,15975159621799385645078),(1051,118211057238163),(1053,68917073748280761030066326),(1055,113643749955257344492765209),(1057,7822338331537795268742),(1059,47524667760326205284968088755136610350),(1061,4746514689078400546630328170037294),(1063,67962582286409492337425954336621699086),(1065,20106865608529699711243525526577840162),(1067,8053899350),(1144,8264925050529462878257),(1145,12322934001327489499206),(1146,10335936651),(1147,113813011112078),(1148,91276186993368266130579473),(1149,3383655),(1150,3383583),(1151,113643749973274491781316633),(1152,9150621011627119288416),(1153,9150621011629736509529),(1154,990909579994415250),(1155,1117015863091658841),(1156,6420237140058287759494),(1157,3449209),(1158,3088753),(1159,3383599),(1160,3088737),(1161,299615645461932319830211756057),(1162,316949224343182218854134317112),(1163,13872496542763753201752),(1164,227057741840446),(1165,111225898279994892151955529),(1166,38690090862203211029659704),(1167,4722803383716721393726),(1168,4722803383716452892734),(1169,36574286196931022469922886),(1170,1035907085978312785),(1171,711647912471961630),(1172,3481959),(1173,1914086473058533414),(1174,316949224343254281396377288766),(1175,16980541665),(1176,129207381934287),(1177,6715263390866586460175),(1178,6715398548333900587023),(1179,8412692695292820635790),(1180,16710811702),(1181,16711975139),(1182,3547423),(1183,3514641),(1184,129204361674894),(1185,91277699689437103546294314),(1186,1261611),(1187,18112759891526742782501742838389424141),(1188,235304079048766),(1189,2482463),(1191,1058439931279818782),(1192,12987016787982040104977),(1193,3023207),(1194,316949224232551299505336025136),(1195,11179150281119902154766),(1196,15680308985535077679152),(1197,139104596893867),(1198,13023977845517972111420),(1199,963850593868234838),(1200,6715330993791345016878),(1201,3514721),(1202,2744623),(1203,3449143),(1204,127243906905758974366392342),(1205,1134987379708313724),(1206,1008886590141939808),(1207,10551929457416385806361),(1208,38690238458673798842925112),(1209,783713756739846190),(1210,139102114128026),(1211,14094516383),(1212,84629271881429188815798289),(1213,1860046026913366058),(1214,1053963273178300620),(1215,28411823044005510452002830),(1216,1135024764445753439),(1217,117661569892447),(1218,3383607),(1219,1654931),(1220,153521491862174760834003288078),(1221,16980418780),(1222,299609902473925768393041059854),(1223,232759326963731768409197854742),(1224,1053937981860438159),(1225,10588710352276196573206),(1226,316950433269073898773391310896),(1227,819735405792378934),(1228,931042135440921994812029796393),(1229,38689094494803559316766734),(1230,232759326963776813753937608718),(1231,139103523545288),(1232,9150593984536427307062),(1233,316941969902780279295553617942),(1234,3416445),(1235,932341340804694166),(1236,4722803383716721328190),(1237,13208337187768711700559),(1238,1630361895893024810),(1239,1135006074023149614),(1240,5111724345730895432664888472223790),(1241,963869287847886934),(1242,14315123807345938333762),(1243,139100637462681),(1244,2072805),(1245,1135006073687965820),(1246,101716369547388),(1247,13356005721448725102666),(1248,12349489325),(1249,10671538318),(1250,8264911540831501680686),(1251,38689205292383034577305622),(1252,129204428857510),(1253,96217938968715),(1254,129758144315567),(1255,114852675792886373586575389),(1256,3383631),(1257,2892111),(1258,1134993976173994014),(1259,36572035410387666129330190),(1260,2744607),(1261,4178607229241437088784506452885518),(1262,16644833409),(1263,1117015865105063990),(1264,138548666703896),(1265,963865988372881454),(1266,129207784136843),(1267,125908443971679),(1268,232759326963731768409197821966),(1269,4340866506070945600081263815999502),(1270,4340945734233459909459250606424078),(1271,927837191353917486),(1272,120960373612683),(1273,13208413754460270542886),(1274,5030607081880978141652550280331294),(1275,1117005967889727583),(1276,1117010365936238687),(1278,927821796849270862),(1279,1026944424662892697),(1280,76472970774312289354465422),(1281,1053929181136314398),(1282,1053965465020031072),(1283,129758144512175),(1284,117658415185948),(1285,16443154602),(1286,15772000410),(1287,96768768458891),(1288,113811266068619),(1289,28411527860064937010446350),(1290,4722789855321559056398),(1291,12282405034),(1292,3481969),(1293,15680308985534809243696),(1295,9150548926544216793134),(1296,138554371612844),(1297,123159598211216),(1298,16980344949),(1299,15532735039543343513656),(1300,15302680759),(1301,3383659),(1302,37783396483988588098945098),(1303,9150593954294085918775),(1304,13557252179),(1305,1040445877024571527),(1306,1261619),(1307,96218677321870),(1308,1116994424628682904),(1309,10335445067),(1310,12416639130),(1311,14430060691),(1312,14056995507048637333584),(1313,3449203),(1314,113813212414094),(1315,136355885293748),(1316,14161232019),(1317,3023211),(1318,316946806196440125910934749226),(1319,5829855740959857762334),(1320,1661887643309064234),(1321,936862532081139847),(1322,1053957775351300234),(1323,70729908868184121032171658),(1324,1392691),(1325,14020102025499160313916),(1326,1666400589724663858),(1327,114363102093451),(1328,139104932823221),(1329,11409768499),(1330,10335182891),(1331,111225898279994892219064399),(1332,3039601),(1333,1458335),(1334,67707778930728215499636878),(1335,417835),(1336,14765605023),(1337,968387732895285383),(1338,106390194929471083827028041),(1339,129206509420686),(1340,711635268625293342),(1341,14765670559),(1342,15200693644016407478328),(1343,1661887643308867626),(1344,626472621913321689878810157194),(1345,2596448045819939095722619451408464),(1346,228707009282110),(1347,7969961825376129998998),(1348,113812742193233),(1349,14362951839),(1350,12416622746),(1351,1139536064144818376),(1352,3121529),(1353,1507377),(1354,2028404384168011861222355525255174),(1355,2170465435547780508135207559380998),(1356,1392787),(1357,13208332681418425950255),(1358,203419986853986),(1359,68916704763853643288092819),(1360,38690238350587407786033181),(1361,1884387),(1362,139102986346675),(1363,15052993570294320398402),(1364,16979501149),(1365,14765670547),(1366,15200693646216236204092),(1367,819750800296763438),(1368,7785462861639055532078),(1369,136355885252787),(1370,38689094494807957900247062),(1371,316949223531480426020239458329),(1372,114363102478471),(1373,1121520017039089872),(1374,14764630043),(1375,130307229155533),(1376,95667914006583),(1377,1013427025824710702),(1378,103371274567829975963230230),(1379,13208413754460270772294),(1380,316941969976585270539126980630),(1381,316950433269073898775002185808),(1382,38689094571372448489619473),(1383,38689795678274732618809406),(1384,13023977843319485825112),(1385,14094516363),(1386,93694961032856553415655455),(1387,14765211723),(1388,1058469621786099919),(1389,15637807273),(1390,100949475365906288218857546),(1391,9187311810300160098335),(1392,123706735443984),(1393,13614273640482575450192),(1394,86441664446150300890513425),(1395,4722789855321559089174),(1396,287231711265136999454638227470),(1397,129206508961863),(1398,100067639115935),(1399,1121498023719174190),(1400,164715443065075300034506988143020549177378),(1401,968389930576674995),(1402,1135036313881927884),(1403,1441849),(1404,103366736668787293322403865),(1405,13652112894997371207764),(1406,91819019985034),(1407,911162559152462534475478999119),(1408,8670960620924613017646),(1409,38689094607401245508575246),(1410,114363101986891),(1411,103366625961301253300674585),(1412,9335174022963339559112),(1413,12215287978),(1414,14764564507),(1415,13909421545661928276056),(1416,14765670475),(1417,14764630091),(1418,114852675792886373922201692),(1419,203424886317172),(1420,13652184952591946137650),(1421,136900875436078),(1422,1067481768373346442),(1423,15827882929327721611344),(1424,38689795628729638756933694),(1425,8634067131677480796298),(1426,114852675792889122701271132),(1427,15772385419),(1429,14832722098),(1430,1458333),(1431,1630361895557636173),(1432,8634067136076064604364),(1433,106390195055573523063570461),(1435,86441664369585258934517785),(1436,15906521293),(1437,129207717511373),(1438,9150598489787470610632),(1439,106390195055573523063504925),(1440,136900875305006),(1441,95668048085022),(1442,136900875042862),(1443,95660598870044),(1444,1135036313881985231),(1445,8670960625872885375178),(1446,930969599633468175430514532391),(1447,8486479672687237652682),(1448,708164270802567648516646617134),(1449,990909579994456269),(1451,134705946730703),(1452,120960642048205),(1453,106390195001530327535157265),(1454,1458219),(1455,1630400928891625570),(1456,86441664482179099520131086),(1457,14765605021),(1458,1049453076279804105),(1459,13023977838920902246448),(1460,316946806196395084416700514352),(1461,1040445326933213319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2517968,get4 s2517968 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2517968 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0a0adc5eb08a1 0xd1c27087f30002 0x1812000c86110de 0x2b4428e415f8efa) (w 0x144e204856906c3 0x1e961ab87a508c9 0x24824a6c5f1143d 0xdbc1f989fb87ee)) (q (w 0x1c7c5a8881112e6 0x21842fc88590d32 0x133c0a985f710be 0x21741a384d7083e) (w 0x43c04b4a1d810a 0x1c5c4a884670f66 0x21ac48c89490e42 0x80204bc08510ba))) (q (q (w 0x25c42c4201842e 0x217443083f30bf2 0x28742fb885f010a 0x28742fb885f0f4a) (w 0x17dc4a6886113f6 0x16cc435409790c2 0xfdc1f983570a9a 0x1acc28e8b510af6)) (q (w 0x1e843908697023a 0x14b448c8949150a 0x133c498839b10d2 0xd1c26b88610996) (w 0x25c433808510ba 0x19d41fb8ab08f4b 0x1c8408e86510a3a 0x21a42968919150a)))) (q (q (q (w 0xfd449e8b50929b 0x217c28e84730e5a 0xeb408683f709a2 0xd1c26b88611602) (w 0x25343d2808510ba 0xd1c26b88610f4a 0x219c042885d0002 0x1a3c423410d812e)) (q (w 0x17cc1bb8a6d0b42 0x2d5c33e83550752 0x12bc26880e30c66 0x135c4328931075a) (w 0x4042885d0c26 0x145404b8aa310ce 0xd1c086843b10c2 0x2bec3b18b448753))) (q (q (w 0x192c2e385c910da 0x18bc4da85cf0e76 0x9242c78385041a 0x16042bd854d0aa6) (w 0xfc41f9839b06ae 0x21442e885b10c6 0x2a14328811d0a5a 0x83643387a10d66)) (q (w 0x2bec30084110a99 0x124c4da86af0c96 0x218c42f85f310da 0xe54584424990b6) (w 0x25cc1d381e70232 0x115c40884cb0aa6 0x2164158871f083e 0x1b9c3e985f50eee))))) (q (q (q (q (w 0x12142418487143e 0x2d44106824908a6 0x1acc597867502a6 0x1e8434b811d0ca2) (w 0x21a42968949150a 0x216c43188650752 0x217430984d710c2 0x25c4338001010a)) (q (w 0x61a3810d0876 0x132a04bc34f0b59 0x4361d389751562 0x254408cc7290b7d) (w 0xd9c1f9420d881a 0x4041ab89ea8493 0x128c1d3885f07da 0x204423e88650962))) (q (q (w 0x133434c8b50868f 0xe9c1f683f108da 0x2b0c331878309d6 0x2194042885d0002) (w 0xea64d8886c872b 0x219400084eb0962 0xd1a208c39510be 0x1f4c1f8806f0356)) (q (w 0xd1e25884b5074e 0x21740008ac30cc6 0x2cf222bc865010a 0x16860008ac30692) (w 0x21b42d084b30895 0x2b0c331841108ae 0x2194042885d0002 0xe56437839510be)))) (q (q (q (w 0x2042208c4eb16a5 0x1bc07c819d142a 0xd8c1f983ed1076 0x21442e8ac30cc6) (w 0x4275844b10ca 0xfc45a8832888af 0x212c2be839b044e 0x2d2443485910a5a)) (q (w 0x1a8c542893d023a 0x115c43588671546 0x219456186630a52 0xe54000808510ba) (w 0x17c41d444b390de 0x14a422b885f0966 0x21945618663072a 0xe56000808510ba))) (q (q (w 0x12c425184eb0211 0x115e27d861c8753 0x1e0c42f8b031021 0xfcc03789ff0fa6) (w 0x14a4086844b0716 0x2b0c331839509da 0x4042885d10ca 0x18c2000c0010356)) (q (w 0x3fc4bf40858bc6 0xe563898b06821b 0x4259c64910d5 0x27ac1ad8b1a8b43) (w 0x6ac408807b0202 0x6e442f87d30f66 0x18fc43684a3096a 0x394217461d88fa)))))) (q (q (q (q (q (w 0x4241e586348c5f 0x219425884a30956 0x217430e886f09da 0x16862d088610002) (w 0x1876436864510d5 0x21822d0c0010b42 0xd1e4328643068e 0x128c25584ed16a5)) (q (w 0x21bc25988610962 0x16840008865068e 0x19d620784b0868f 0x19d434cc4b310c1) (w 0x16840008865068e 0x21aa1a3c0010c3a 0x42d0c86f0c82 0x12cc430852909da))) (q (q (w 0x276a357c3470002 0x204442e810106b6 0x1ec2f9885f1636 0x1a6634c80008e77) (w 0x20443e9873b0f65 0x21740d581b70372 0x187434c86af07ee 0x13b42d046998002)) (q (w 0x168625988610a52 0x190443785e1125d 0x21842d0866310d6 0x1a6430e88650966) (w 0x18c2000c001068e 0x257428c434784b2 0x10841d244b389c2 0x17cc42f835b08ca)))) (q (q (q (w 0x218c2f888670ac2 0x16442cd847d10b6 0x2d121d2c3fd10de 0x27441d245a1866e) (w 0x16f42df87210e22 0x11f428e87271432 0xff419e827f0c72 0xe9642e886b0002)) (q (w 0x68c2d0c5a11021 0x2a8c2f98b488c3b 0x158c32e46998be2 0x10242f88aa710ce) (w 0xcbc19885d70806 0x16ec31586250b7a 0x269434c88690b22 0x146439387231432))) (q (q (w 0x218c30e87f309c2 0x21ac31c882b10b6 0xcf413f847d10de 0x2d9c4a845d78002) (w 0x175c1d2461d881a 0x18e44ca43a590c2 0x1a6611a8aec8baf 0x1f421d2c60f0749)) (q (w 0x15ac2ed860f8662 0x189431584030812 0x28644d285bd0b76 0xaac28c87270e46) (w 0xa4c3f9877b09c2 0x18743d98295035e 0x18e4415885b10c6 0x1a82357c27f0002))))) (q (q (q (q (w 0x1ecc3e989511222 0xb42350c1af035a 0x12b42fb885f0842 0x1824197856b10ce) (w 0x242c3148605122e 0x1c94388879d134a 0x138428c87210e46 0x174428986a10fe6)) (q (w 0x18e4415885b10c6 0x144e35782d18002 0x21b423e8861067a 0x108c16682a08d43) (w 0x1afc0f285c70b92 0x12b432e86550e66 0x1a86350886a8d5f 0x254435fca270e49))) (q (q (w 0x431c81af0f66 0x146239dc2f508fa 0x1cec3f984e10d7e 0xbd423e80010c72) (w 0xccc26e862a8e77 0x197425686db154e 0x17742ed82410d3a 0x18243bd856b0ad2)) (q (w 0x242c184830d0c16 0x1c8c3928859134a 0x1ecc4088951066e 0x218c0b881af0346) (w 0x431c882b10b6 0x1cec35045db85ea 0x21bc43583a510da 0x8842ba43a590c2)))) (q (q (q (w 0xf340364397872e 0x15ac2b486ae80db 0x181448b8331065e 0x18a459286250c12) (w 0x1c843ce86390ba2 0x1c944858723134a 0x17441688624879b 0x182a168c0010c72)) (q (w 0x18ae31c856b0606 0x1a7600086390d7d 0x17d4168c2d110d9 0x2694408833710b2) (w 0x431c85190e46 0x2be421084ac8d43 0x217c19785610ac6 0x17c42f9862910ce))) (q (q (w 0x17d430888590b9e 0x1c44415885b10c6 0x1f4c39189a50e42 0x18740d187f3034a) (w 0x1ecc20685bf0aba 0x1c9c50c86a1034e 0xcf413f86390a32 0x269443582d10002)) (q (w 0x431c85190e46 0xb464378861074a 0x2d021d2c5a10001 0x6943e985a1890e) (w 0xcbc31443a5874a 0x16f42b58601095a 0x1c8c50c89a50b7e 0x1ecc206851b0e4e))))))) (q (q (q (q (q (q (w 0x1f4c0d681b30fe6 0x21b42468493092e 0x218c19e827f074a 0x431c882b10b6) (w 0x21bc430886b05a2 0x21b424b851285a3 0xcf419b88590bea 0x6b40d187d31022)) (q (w 0x416884e10fe6 0xb46430886f10d6 0x2bbc2c8869910d1 0x216419b8811062e) (w 0x171416f43a58622 0x4144d18af90a96 0x17c42f9886710be 0xbd41d286250b72))) (q (q (w 0x1cb4368831d0fa6 0x1c9c50c87210e22 0x103428d8723134a 0xcdc40881a70f66) (w 0x431c831110b2 0xb7e18e87d30b42 0x431c869d0a31 0x2aba1d2c2f510de)) (q (w 0x21b2289c1a5061e 0xb4443582df074a 0x21b21d2c86f10c2 0x68c2ed881115be) (w 0x41d284e10fe6 0x21bc43082d110d6 0x138419b8b46874b 0x21b418882df10b2)))) (q (q (q (w 0x144c3e983a5092e 0x21bc435800105a2 0x37c0e342d190c2 0x8dc19442df806a) (w 0x152e11c832c874b 0x29322d0c9d107c5 0x15ac25645db8b22 0x8f419646998ad2)) (q (w 0x1a862e888828d3b 0x265a357c09904f1 0x1afe43d8011001e 0x1ed236dc5d10b8d) (w 0x584194473b87fe 0xc413882008ec7 0x1afe00586be8403 0x6823d2c2390651))) (q (q (w 0x9f2089c1650226 0x2d2a423ca37040a 0x38c265484b875a 0x4044f440e389a2) (w 0x112422084ce929b 0x25ce05383f292bb 0x29f24bfc4b10bf9 0x58c4cb49958e22)) (q (w 0xd2c25f49a382ce 0x21ec35f44bb8976 0x121c49c8882897f 0x26413d46bf892e) (w 0xdc23c81329363 0x24c046899688f3 0x276e0fd8276811b 0x21644b080950e75))))) (q (q (q (q (w 0x220420087b48e77 0x27a605483f092c3 0x27ae1b6809307e5 0x16e24fdc99f099d) (w 0x1cdc2e34a1d94d2 0x289e16082a88e6f 0x28de2c08a4b0b7d 0x15f2526c31b0015)) (q (w 0x1d2c2dd854f04ba 0x97631b8a191252 0x9a2536c66704cd 0x26fc46346bb8d76) (w 0x1ce609287389563 0xf3a561c0dd0395 0xf3e26a84d10886 0x242c30343898712))) (q (q (w 0x2b7e14381d095a3 0x2bb60e481c704f9 0x154a577c40d0f75 0xe241f84b0186ae) (w 0xeb42c6438987ea 0x2c6e29685c6960f 0x29961328a6505c5 0x2a52594c66704c9)) (q (w 0x1732597c3450a6e 0x194451dc5811476 0x15742dd4b35823a 0x59406f81a0967b) (w 0x340d281329683 0x110c2174b43800e 0x2b4c5a3c4d1168b 0x2d461fb85bc95a7)))) (q (q (q (w 0x4ca5aac1a70f75 0x2d525b6c007001a 0x2d045a24b55850a 0x13525a2c4d509a2) (w 0x9642d64b47968e 0x2dc6548862696df 0xd2c27884c513f5 0x13c60518a32898b)) (q (w 0xc924fdc5a90c69 0x19c54a4b738552 0x14b42e44a9580ca 0x16241e5858c96eb) (w 0x1f404387ac96ef 0x205c03c87b896f3 0x27bc0004b7996f2 0x2df61ad83e296f7))) (q (q (w 0x204a5bfc4010b7d 0x28525c0c339066a 0x43c2334b83810e 0x2e1e32085b8970b) (w 0x299a5c4c3fd07c1 0x98c48c4a678c92 0x274447d83e30aa2 0x1964355426386b6)) (q (w 0x135c31a422d845a 0xa3400545518b1e 0xa343c54b8b851e 0x71c13b4b8d851e) (w 0x2e3e007800b0392 0x3c13c809b103d 0x69440f4b91846e 0x11725cac00b1727)))))) (q (q (q (q (q (w 0x2e4437481c90396 0x117625f8337172a 0xcdc22e8b930021 0x8c4585445d897e) (w 0x9dc02c8afc9723 0x2e4422e4afd84f2 0x117618c8315061e 0xc3c0d28b810a25)) (q (w 0xaa4193445d88ba 0x2abe5c08aae8a27 0x72222ec33b08b9 0x2a6457e4b93846e) (w 0x2e3e0088b8e972b 0x8c45cbcb950651 0x2e6e40f8b8f1733 0x207c005800f0dd1))) (q (q (w 0x17b25cec81f0022 0x18d45cfc631089a 0x10e621c86069743 0x2dc631c8b710c0d) (w 0x2b463c9855f15a1 0x2e8e04d80a103ad 0x1352587cb0f0c11 0xba41924ba581ca)) (q (w 0x14ac1cd8ae8974f 0x2ba631d85890b16 0x12de2d38b9f096d 0x17b22d3c8fb0a9d) (w 0x256c12b851f8a3e 0x2ea605081a0973f 0xc925d5c2310651 0x147c2f54bad857a)))) (q (q (q (w 0xffc20688a48a3f 0x2b8e57185be8bd7 0x18ec31c82850c39 0x202424b87ca975f) (w 0x244e20689129763 0x1ecc433886110d6 0xf825d9c86d0fa6 0x244c4404bb593a2)) (q (w 0x17dc1024bb790fa 0x1ac43738ade9773 0x2b7e31c862b0ad2 0x28ea5ddc0e514a9) (w 0x173251dca2b0f3a 0xe6c20f85810572 0x146c26b84d1099e 0x18e42968a3b0e42))) (q (q (w 0x4a45d442b98c76 0x10b452b87389477 0x8dc0b58a3b0392 0xc5c52647398472) (w 0x17ec5d68b729477 0x1ce454c4a4d8e72 0x2ac0d04a4d949a 0x2a342894a579586)) (q (w 0x72402d812b16e7 0x21da095c16b0506 0x220a5d4c861066a 0xcd43da87d5176e) (w 0xa9c5d485f71766 0x117417a863b064e 0x17cc526812b02c6 0x1f22095c1ab034e))))) (q (q (q (q (w 0x18e45874a4d8ba2 0x290c2e54bb78c76 0x5ac2fd8b72977b 0x217a095c12b0012) (w 0x26725dfc875066a 0x18ec1ad840100fa 0xc9c06e8b72933b 0x6ac1684bc18332)) (q (w 0x256a5e1c63b066a 0x2a0411f860d8c1a 0x16c0048a57075a 0x13140d0832716e6) (w 0x69c0b5828309aa 0x2be420f88651782 0x18e428c87210e22 0x2ea40958bbf090e))) (q (q (w 0x117419a87d30356 0x19f24adcbc30c76 0x18cc1938a8181ca 0x1384437816b099e) (w 0xcd43f9895b09ae 0x4ac0d58ba90346 0x133c540863292b7 0x1384442816b0e56)) (q (w 0x21f2395c85909ae 0x16042f88a818a5a 0xe6c11f887f1472 0x39452b84d5075a) (w 0x28ac0d38b730012 0x1fd439585190e42 0x1f5424386390346 0x18ec0d58ba912b6)))) (q (q (q (w 0xca402d8227064e 0x68422e812b177e 0x18e4564405b9782 0xcd43da472b8c76) (w 0xf4c2d6495b8f66 0x2f1606f8a549783 0x2f1e4cb83370dd1 0x12fe5ce8337097d)) (q (w 0x156a5e4c2390b19 0x156c2fe4bcb8a5e 0xcdc43b4bcd8a5e 0xcdc4124bcf9036) (w 0x16444114bd19102 0x18c45e0863297a7 0x2b7a5eac2c51783 0x205a5ebc5b9073a))) (q (q (w 0x2f661fb84011572 0x9ea5edc4970c39 0x2f5c1f04bdd83fe 0x1e4c4e88a191216) (w 0x18ec31c878d0f2a 0x26fa5ebc4010b22 0x267c31a4bdf823a 0xacc1de879097c3)) (q (w 0x18942dc824b041e 0x83e32085bb0c4e 0xc0c18084990959 0x206424289148f23) (w 0x2f961fe851a97c7 0x6ea5f3c55f0b75 0xc6c19e4be989f2 0x2fb60b084ce97d7)))))))) (q (q (q (q (q (q (q (w 0x2b3a39bc7370a99 0x9a2567c6410b22 0x122c3f8496592ca 0x2fbe1a485748fe3) (w 0x2aec25884ab16a5 0x1a040a48303104e 0xfc14485bb0ece 0x5dc198832f0cba)) (q (w 0x14a423e880d103e 0x102c55381b70f9a 0x20540d887ed09c6 0x100440b881d077a) (w 0x135c1fb81b90f5a 0x2fc62fa882696a7 0x52417b83011026 0xa2405d865d01d6))) (q (q (w 0x1a0450c85bb050e 0x2d4c31387990f2a 0x1eb4271840b154e 0x6dc0dc87ed0f9a) (w 0xef4294847d0362 0x207440a880d07ee 0x1040a440bb89ae 0xcf432e82f5154e)) (q (w 0x2ea5a9c27f0512 0x1a0406281490426 0x188c31086410cee 0x2ee01f817902ee) (w 0x20820a4c3ad07e1 0x15ac2b188270be2 0x190405d87670b76 0x16f205dc623104a)))) (q (q (q (w 0x104062893f0eca 0x2ec32e8aa70816 0xcc419781b70f9a 0x203427284e302f2) (w 0x2094320881d102a 0xfc205dc62308fa 0x24ac31e4bf38132 0x287c430492b8a5a)) (q (w 0x21b4245885e943f 0x21643e985f50bf6 0x1f542fd87da97eb 0x2fe60d588aa97ef) (w 0x1f525fdc1ab10ed 0x15d25fec8830916 0x122c3ee4bff8726 0x121c4624c01890a))) (q (q (w 0x1f6a601cc010fd2 0x1f32602c8ab092e 0xe4c2b94c07892e 0xd2c1a784189813) (w 0x4241e38b309817 0x301445b4c0d8a4a 0x121c3f24c0f9806 0xa3419e4c119182)) (q (w 0x1eb42068ae29827 0xcf4412827f0522 0x30561fb852895c7 0x206260bc66307e1) (w 0x17d42fd8827090a 0x1fb42068b3e9833 0x2cfe0d981ad0f5a 0x306e18d83171739))))) (q (q (q (q (w 0x86e110821b04f5 0x208a60ec1250341 0x283a60fc3370356 0xd6c4e34a0f8136) (w 0x59c0b181c69843 0x8dc5614c238342 0x133a612c3270652 0xd643a04c2789ae)) (q (w 0x21ca3a0c539067e 0x2ae44f44c29810e 0x24ee29f893a93d3 0x14c2514c53f1451) (w 0x96438e45318a7e 0x30ae0d580188e3b 0x301202bc05700d9 0x1904358406d9802))) (q (q (w 0x1e2e008878a8d63 0x195a52dc63f14b5 0x14245c246578c82 0x1cbe29f872e970b) (w 0xb42572c50b15c9 0x14245b042d18032 0x7160e28b2e96c3 0x12da597c64917c9)) (q (w 0x192457f44b783be 0x8b60e0822c95ff 0x1d02262c3530989 0x1914496474186b6) (w 0x25c631f8970925b 0x203a565c6411595 0x19144cc480f8692 0x2636284898c9333)))) (q (q (q (w 0x1872256c53b0959 0x14e434c461d8c92 0x2536284894c8d33 0xd825d9c0191765) (w 0x191c5ed43618c8e 0x1c06283870097b7 0x2cfa1d4c4ab0751 0x2409a4b3f8c92)) (q (w 0x192448d41318262 0x246e2808af8826b 0x2e2257cc33716c1 0x140c5974b618a06) (w 0x2c963228b24965f 0x98a59fc1a5167d 0x95c2d642638a0e 0xffc03e83e29713))) (q (q (w 0x2a8a5f2c50106b6 0x28e419e4c018aae 0x1dc1ae83e2980b 0x14b42a740778c76) (w 0x30be1d68388985b 0x1ed24b0c29112c1 0x18e42594c31834e 0xffc3e444b38c76)) (q (w 0xffc3fc4c339152 0x107c2664c358f56 0x30de184833c899b 0x30e61868309171d) (w 0x1dee18683090ef5 0x30ee454835b11c5 0x1c8c61ec9a50cad 0x31061cd84d4987f)))))) (q (q (q (q (q (w 0xd6c2af899508d1 0x30824cac63b0c72 0x310e1fe8c218c72 0x100440d81b90f59) (w 0x1b541824c4587fa 0x13b431a43058cd6 0x238c2af88ee8dab 0x22945be88b4988f)) (q (w 0x5944d34c498c76 0x110c20c852882cb 0x206220cc34b069e 0x2a540624c4b8bf6) (w 0x19543568b18989b 0x1d0e3a1856c8d5b 0x226a58cc5f510d9 0x1ba2627c7bd0802))) (q (q (w 0x294a628c0a5013e 0x17e44104c53814a 0x16245bb85ae98ab 0x3c0088aec96ef) (w 0x315e146828f1716 0x2e2c00780110dd5 0x1bfa62cc28f051a 0x235c005800f0022)) (q (w 0xa34184831118b7 0x174445c4c5d843a 0x3186263858698bf 0xc9a631c239172d) (w 0x18ca632c0dd01b6 0x2a645e34c67933e 0xb96172832498d3 0x77c50b86e3064d)))) (q (q (q (w 0xaee07582ba98d7 0x31b65fa81b7143d 0x31be410833910cd 0x31c6414833910dd) (w 0x1f34639c1b71035 0xc9263ac48b090a 0x2eda63bc2e904ae 0x2bc25dbc49709c2)) (q (w 0x18e430486070932 0x30409f8b5295e3 0x100403d8191017e 0x5dc31340bf8c76) (w 0xdfc07584ad0c4a 0x119c0a381450842 0x18ec31c810108d2 0x1394197885286ff))) (q (q (w 0x189431385bb09c6 0x17ec55748538c72 0x4044bc837e98f3 0x1c444d28c7910be) (w 0x1e1c3be877f0d02 0x204443586390c12 0xdfe3d9885b1056 0xdfa63cc16f0659)) (q (w 0x6c40dc87f317ea 0x4e455782cb18e2 0x6421bfc1b70fa6 0x17ec5a44bf58d1e) (w 0x21b457b837e98f7 0x2aba63ecaaf0bea 0x102c2564c7f8bf2 0x320631c85bb0b7e))))) (q (q (q (q (w 0x189a641c33103a1 0x245c3c884990c1e 0x1d743af89a51216 0x18e427184e51902) (w 0x1e42307c3010abe 0x242c31289170922 0x18e43ae875f134a 0x217463d88688f23)) (q (w 0x1e442dd8b7f0b22 0x1f4c0d887f30c1e 0x20ac31c8207036e 0x157c13f885b10c6) (w 0x31fc551886b18de 0x17d4436837f18fa 0x21a263dcc71155e 0x1e442dd85910b12))) (q (q (w 0x1fcc3e983030c1e 0x95412c81b1036e 0x18e45518c7b052e 0x9fc42d88631056) (w 0x31f463f8c6f0abe 0x31c42fa886d06fe 0x2b84056886b155e 0xdfc2e88b1886ff)) (q (w 0x30e21bfcaaf18e2 0x236a307c33b1732 0x25aa3c8c8d70ba2 0x3c00886ff0ba2) (w 0x9d2570c7910016 0xbac13b42e585ca 0x2b84175c28d0462 0xdfc18683110612)))) (q (q (q (w 0xbae175837e9633 0x235c5cccc5d1871 0x440e64c398622 0x317629f800b001e) (w 0x2d7a307c60f06fd 0x2d2446785910a5a 0x122c0808995113e 0xba43be89b31456)) (q (w 0x232c2af86070bf6 0x2e7458c82f50c72 0x30e4184830d18ba 0x11743f088d305d6) (w 0x17e430788db06fe 0xdfe151878a85d7 0x1e62307c5d111d9 0x19c32b817f0d1a))) (q (q (w 0x9b419e49958662 0x21fa5afca171633 0x29a42dd4c1f983e 0x18e4296855f0b92) (w 0x317612286a89873 0x31be34d86d90665 0x1e743c6862710a6 0x1dbc50c85bb0ad6)) (q (w 0xcdc3fa4c718c72 0x17cc40c4c7b8fda 0x2f6c30e8827090e 0x2f4431d87cd0f5a) (w 0x6c45e781ad035e 0x1f5435f861c98fb 0x2f3c63e83370f6a 0x6bc63fc1ad0362))))))) (q (q (q (q (q (q (w 0x92c2ce833118f6 0xaa2640cbd10c76 0xc9c07283330556 0x1b9c0b08bed0dba) (w 0x125424784d709ba 0x18ec31c89510a36 0x1b76206887910e2 0x2c941bb85d90e85)) (q (w 0x135c27982b90b96 0xa2426a84d1083e 0x15fc35885b90736 0x8e414c887f0b22) (w 0x5841948327044e 0x21ec43c882f0c72 0xadc63742b9881a 0x164435886250512))) (q (q (w 0xae455742b78c72 0x2864390879d1456 0x1b7439189a50e4e 0x6bc3da81ad0faa) (w 0x320463d81b1179e 0x8e43b144f397a2 0xadc3a1c8230dbb 0x1c9c3918a19134a)) (q (w 0x2abc31d86390a36 0x103440e880d1902 0x6bc27983370f5a 0x2f4463d81b1179e) (w 0xed4628827a856f 0x2e740e4834f03f2 0x61c15f80d901ea 0x9fc268805780ae)))) (q (q (q (w 0x8dc11c823118fa 0x188c0b08329064e 0x13cc19b82b709ae 0x2abc63d81af035a) (w 0x15fc5de874881eb 0x89c14c839b083e 0xca419384d1099e 0xade2ae8610830f)) (q (w 0x31c42dd80bb104e 0x1dbc19e8a1904fe 0xaa42e58bad0582 0x2f4431c82990642) (w 0x188c60f818702da 0x320419784d70c42 0x1eb440e880d102a 0x3d42708bcf0372))) (q (q (w 0xa7c0e244f3883e 0x15fc2e5804f007e 0x1e7406080c50afa 0x1d9c3ad86771456) (w 0x18e413f8bd90b7a 0x6dc3e6801517a2 0x89c40981b90f5a 0x74424c86e6807f)) (q (w 0x2864429828916a6 0x1dfc3c28681134a 0x28ec4138af10f0e 0xcbc6408bd105ea) (w 0x18840bb84e309ca 0x203440a881f0c46 0x1eb40db87cd103a 0x3d42708bcf0372))))) (q (q (q (q (w 0x31401f833c818b 0x132427983250462 0x5b45e38aaf083e 0x2f3c60f818702de) (w 0x5e4310862309c2 0x3d4640832f09ae 0x16f405d8c14807f 0x28ac19e875b04fe)) (q (w 0x89c118857f018a 0x135c5e88aaf0c72 0x2f3c0dc87ad0c46 0xed2062c0f509c2) (w 0x14a422883c70cc6 0x2e3405d82c1057e 0x2e5c40f84d704fe 0x132c1cd80c5064a))) (q (q (w 0x6e455787ad007e 0x61c0b7816d178e 0x188c2708bcf183e 0xfe07a84d70c42) (w 0x5b419e8bad0551 0xea415b40bb864a 0x31c450c88830b76 0x132c20f85cb0ede)) (q (w 0x21e441788710c72 0x28cc43e40c590f6 0x21cc1fb852d014a 0x1d2c05f85bd137e) (w 0x24f433b86811432 0x21c431c87710ede 0x71619b8879105e 0xcc1da8bef1799)))) (q (q (q (w 0x9f42fb85f1014a 0x1724296887d03fe 0xb04062839b038a 0x9fc19d828f171a) (w 0x307c19282990176 0x6e43da816d02de 0xcdc43d81b70faa 0xe9c25885288177)) (q (w 0x214c43983f71106 0x1d6c3c680bf0b7a 0x28ac49e86770d02 0x18e41cd857f0e9e) (w 0x21ec43c882f10e2 0x111416440c5866e 0x1d542f441c5888e 0x132c0e280f30592))) (q (q (w 0x9fc19d8b8b018a 0x6e43da81710c26 0xcdc43d81b70faa 0x1e041fa40c5844e) (w 0x21cc1cd81c5814a 0x1a0451580bf0afe 0x1e1c3be893d0cee 0xbd451d888315e2)) (q (w 0x8c419080c5067a 0x1f5443d80bb044e 0x21c441788790f6a 0x5b45e3803f066e) (w 0x2f44557818702de 0x139426b832f1902 0x5d40bc817709c6 0x6dc0dc86230c42)))))) (q (q (q (q (q (w 0x3d42708bcf183e 0x16bc2988b3a807f 0x2ee11c89cd0b1a 0x205c05fc40115d1) (w 0x2fc43940c58f5a 0x2fe06283370f6a 0x1624600827d00de 0x2ec1d683ab0b5e)) (q (w 0xca457e8299051a 0xfc11c83251532 0x13843108bcf0372 0x3d45e88aaf0c26) (w 0x2ee05f8bd0807f 0x2fe35083370add 0x300413e806f0176 0xa342d785891276))) (q (q (w 0x184c1d683ab15fa 0x31614c81b9155e 0x28ac23385c3137d 0x11f4082875b0e22) (w 0x100429488190b7a 0xed440b83c70792 0x16441cd863b0c72 0x18420bac6130ade)) (q (w 0x5e629481779812 0x61e1d384b10be2 0x1eb4409856f02ea 0x6e45e886130f9a) (w 0x14420bacc1f036e 0x61c439840100f6 0x5d419b87b50d42 0xe6c0dc863b0c72)))) (q (q (q (w 0x5d65e88c1f0b22 0x205a15bc96110e5 0x2abc15b8337188a 0x1e0c2fe42b797a2) (w 0x2941d381871466 0x16f41fb8529056e 0x5d431287951432 0x2eb4160833d04fe)) (q (w 0x2abc31c81db03c6 0x5bc5e384c7007e 0xca40628c1f0b22 0xaa45e883251532) (w 0x2fa062c3251532 0x61e51d80bf8c26 0xd441188b8b067a 0x8dc0e48239076a))) (q (q (w 0x61c16443c9955e 0x2aec21741878b9e 0x61c19084cf017e 0x5c40e480f30792) (w 0x189411881b701ea 0xe6c2bf8a2b0f1a 0x2f4460f8591044e 0xd3c1a8803f0c72)) (q (w 0x8e41da84eb078e 0x61e55780c5046e 0x61c0b68a491555 0x8e411b83b509d6) (w 0xcf20c3caaf018a 0x111e18d83c9851e 0x2abc15280bf097e 0x9fc59e861089e7))))) (q (q (q (q (w 0x2dcc0f1833d0962 0x2f4431c80bf0552 0x8c419084f30b9e 0x2f4411c8c1f0b22) (w 0x12c40bc44f3955e 0x111c25f81e3062e 0xc9c26380bf0be2 0x173c0c383a709e6)) (q (w 0x28ac3ad878d0c4a 0x8c460f85910afe 0x18e406282270472 0xe6c01f8bd1155e) (w 0x9fc5a883f0818b 0x5e631c8a11013e 0x61e4398337102d 0x1ed2279cbfd10e9))) (q (q (w 0x2f446228401066e 0x1ec08081908a23 0xcdc3da87d510ea 0x273460f45e98c76) (w 0x1632310c58f0b22 0x422311c2391276 0x26aa255c5230956 0x1d5640c88211406)) (q (w 0x24e443e852d1355 0x18442ae8755066e 0x18942e785f10956 0x1d6c3ae88fb134a) (w 0x18e419e827f0b7a 0x307c5e88621007e 0x144455780c50c46 0x2e4425f44ab8372)))) (q (q (q (w 0x111c25583170f03 0x12ae0c385f3155e 0x2d923c0c781155d 0x2d3a429c5730726) (w 0x9bc60b49398a4e 0x24e43088a0b0bca 0x78c18b833d10a6 0x12ac2f985f10f02)) (q (w 0x12ae0628aaf088e 0x2f1a2f2c33710f9 0x16f413f81c501c6 0x18943ca8a1902f2) (w 0x18e41fb8525017e 0x2f440628621007e 0x2082429c4ab155e 0x157c30345e58bca))) (q (q (w 0x242c2be811b1273 0x18943c687931456 0x2f4431c8453017e 0xcf417a85e50bfa) (w 0x89c11c826f183e 0xfc404f8bc71532 0x188401f88531572 0x12ac5578bd1018a)) (q (w 0x25860528b6a90a7 0x5e44b08987178d 0x2fc31287951432 0x188401f863910a6) (w 0x12ac5578bd1018a 0x122c2fb881890a7 0x209c2af86091042 0x13ca4d5c6390f9a))))))))) (q (q (q (q (q (q (q (q (w 0x157c304887d0bee 0xbd44d583371106 0x242c2de827f067a 0x2b2c3ca87931432) (w 0x6dc01f86390c4a 0x2abc5e880c50c42 0x214c0c385110956 0x31625580bf0372)) (q (w 0x163c2c889cd10fd 0x188654985bc8957 0x1ec5b0839b0956 0x18e40dd87b508ba) (w 0xff407a8171155e 0x1c9c50c872113a2 0x2f3c5e8803f165e 0xa2a255c337018a))) (q (q (w 0x16f4145c2110d7a 0x1af61fe863914ce 0x1af42c88c6310fd 0x21e425580ad0522) (w 0x2e045578337105e 0x286407a832f1902 0x2f4401f8b2f0e4e 0x208a255c0c5179e)) (q (w 0x1af4148859118c6 0x32045c08aaf0f5a 0x1c9c50c80f5065e 0x2f3c5e8803f165e) (w 0x12ac40e880d018a 0xc9458b85888d7b 0x164430f88230472 0x1c843ce8aaf0b1e)))) (q (q (q (w 0x2f3c5e8803f165e 0x117431084ab018a 0x286435e80ad0376 0x18e41fe8b2f0e4e) (w 0xfc07a817117a2 0x1aba255c0c5179e 0x117460d81bb0462 0x2fc357caaf067a)) (q (w 0x5c406284ab030e 0x4443e646bd81ea 0x1e4c4b1890b167e 0x209c35e86250f2e) (w 0x2f4431d86390d5e 0x2f3c01f80f502e2 0x204c2558187018a 0x2cfc2068b668223))) (q (q (w 0x9fc14881bb0f5a 0x2abc31d86390222 0x2f3c07a817117a2 0x10345b44111818a) (w 0x9fc14887b50d5f 0xcf235ec63b0c72 0x3d40b881bb08ba 0x2f3c08883370d7a)) (q (w 0xfc5578bd1018a 0x16f414585b890a7 0xfdc1f8428b8c72 0x21fc2bf839b0516) (w 0x26413c82270472 0x28ac50c8853015a 0x32045c087210e4e 0x21e441780f5065e))))) (q (q (q (q (w 0x2f3c08883370d7a 0x2abc5e8803f018a 0x2ee207ac4ab030e 0x21d444189eb088e) (w 0x9ec3ea8487092e 0x10343da80990366 0x3d428c851b07ee 0x18e408883370d7a)) (q (w 0x2f3c01f8bd10c76 0x2abc2558187018a 0x208c19b887e807f 0x3141d689cc818b) (w 0xfc07ac58f0b22 0x2f4455784ab030e 0x4460ff8aa2807f 0x2a645e380a504fa))) (q (q (w 0x3d45e8428b955e 0x17c405f40f5955e 0x7fc13e806f0176 0x1841488bc71546) (w 0x2a641948b970532 0x27342c480f5064a 0x163c2c880c50472 0x2aba05dcbd1155e)) (q (w 0x4440e340f58c46 0x1bc13e8b7700c2 0x274407a839b07c2 0x175c2de80bf0eb6) (w 0x18e413f828d056e 0xfc5e886130c76 0x2a640c38aaf0176 0x6e45e740f58652)))) (q (q (q (w 0x4465e883fd0a22 0x3d607a8b97155d 0x9f4510855907dd 0xec404f872f1546) (w 0xa345bb83290516 0x184c07a8b97155e 0x14b406240f5955e 0x9e40528c68838f)) (q (w 0x31fa1d8caaf1422 0x9fc05d8bd10c76 0x1af2255caaf0522 0x54372451189c2) (w 0x2f1c03280e901da 0x54c52f817f02fa 0xe0c2038a990652 0x28642de85bb07ee))) (q (q (w 0x195c3cc87950d1a 0x3d4062803f0c72 0x21e4417887104fe 0x6dc3ea82910f6a) (w 0x12ac63d8511179e 0x2abc5e880bb0762 0x5d42eb4559866e 0xe41f983f507ee)) (q (w 0x2f1c052827d02eb 0x2a641948a0b02de 0x14445e7855909ae 0x2ec01f8bd1066e) (w 0x78c19d827f01ea 0x2abc147828d097e 0x14461d884ab18f6 0x5bc13e8175178d)))))) (q (q (q (q (q (w 0x2a641948a0b18a2 0x2f4426b84e1179e 0x9fc07a80bb007e 0xa3425f81e30676) (w 0x12ac63d8aaf051e 0x2f1a0bac5110762 0x297c13e83f30072 0x2abc54c832918a2)) (q (w 0x188e50185e48ab3 0x28642de83f70ab1 0x14440ba86570f2a 0x2f4431c83b104fe) (w 0x3d406280bb007e 0x3ac00a8a9482eb 0x5fc0be8bc701d2 0x2a64194815302de))) (q (q (w 0x3a40758a948763 0x1a12288c17f02fa 0x1f322acc159000a 0x6e40db87ad0762) (w 0x16e45978211179e 0x1a3450c89630b7a 0x195c3cc87950f2e 0x2ec01f8bd10c72)) (q (w 0x61c08880f5018a 0x31ec40e880d02ea 0x2fa342c8150ec6 0x135c07a87551576) (w 0x31ec34284e1179e 0x189c3ad88fb0ec6 0x4442dc875d134a 0x18e45e88175030e)))) (q (q (q (w 0x1af62a380bb007e 0x16f407480b30285 0x1cc3408a190cb6 0x11a44f687190e2a) (w 0x2aec40c81050e82 0x15842b18827154e 0x18ec31c86bd0abe 0x61c08880bb17a2)) (q (w 0x204c40e880d02ea 0x1eb427184e509ae 0x2f3c0db87cd0372 0x1d8c63d868509c2) (w 0xe5c5e640b3902a 0x9f42f885f70066 0x2cc41081ff15fa 0x3d4557852908fa))) (q (q (w 0x1a1426b84e1179e 0x5b40b78bc7002a 0x2ce3b18c7b0652 0x2cc60580f51819) (w 0x1a142708bcf0372 0x2ce0ba876318f6 0x209c2af82ff16e1 0x2ec01f8bd1017e)) (q (w 0x17cc0a1c5e51026 0x1f3405983978bee 0x1a142708bcf036e 0x11aa059c76318f6) (w 0x24f438985e9157a 0x18ec1f187090e06 0x21d408087b500f6 0x5122f4c3370faa))))) (q (q (q (q (w 0x1e6418080eb0d02 0x220c279862717ae 0xd6c43e85f1017e 0x18e443a81010bd2) (w 0x31405d803f17a2 0x21e4417811101ea 0x1ed403d81b70faa 0x135c0ba81870372)) (q (w 0x21c43b18c7b09c6 0x196a180c0b3066e 0x29022f4c15702aa 0x2fc44186270abe) (w 0xc042fb85e50be6 0x2ec01f8bd10c72 0xcdc0ba81870222 0xa241d843018166))) (q (q (w 0x1e543468a190b7a 0x1f5418086570f32 0x18e40dc81b70f6a 0x31405d803f17a2) (w 0x5d40c3811101ea 0x1d8c63d8879105e 0x2ce059833710e2 0x2f3c2708c3f165d)) (q (w 0x61c3b18c7b0166 0x2f4407a80c502ea 0x2fcc3da40b3807e 0xe6c0c383f7081a) (w 0x258c2bf8b2f0a36 0x195c3c687971456 0xfc5e8863b0c72 0x8e406282270176)))) (q (q (q (w 0x15fa07acaaf0166 0x1e34515817595ae 0x1e7450c82b88603 0x1c8439382871456) (w 0xc0435f851d0c3a 0x5843da87d5081a 0x138463d81af035a 0x18ec31c80f509ae)) (q (w 0x31411380bb17a2 0x3d655780b30472 0x220c2ee860115bd 0x16e413f833d1476) (w 0x20bc43886390b7a 0x25fa15cc87b10f2 0x2ae41f983a708e2 0x5b45e380a51466))) (q (q (w 0x21ec11b84d70a52 0x10040c380b307ee 0x3d45e781b90f6a 0x196a180caaf17a2) (w 0x3b40c88aa701fa 0x5f4058806501d2 0x1e6449e868d02fe 0xec6203840b0cae)) (q (w 0xfc31d81530602 0x2abc0598239018a 0x21e441788711026 0x6dc3ea81b118f6) (w 0x2f3c5e881b90f6a 0xe543a4430181ea 0x107c237857f10ea 0x11f426884cf0736))))))) (q (q (q (q (q (q (w 0x2ec31d84d70a52 0x2cc11c80c5044e 0x6dc3ea8813155e 0xc0407a8bcf07ee) (w 0x107c2358874872b 0xfb426a835708e6 0x1c44515857f0736 0x195c1d8878d031a)) (q (w 0x10040c38301072a 0xfc5e8863b07ee 0x8e406282270176 0x21c44098aaf0166) (w 0x6c463d8879105e 0x6dc3ea81b90f6a 0x21f20c6c0f5179e 0x119c2a484f30be2))) (q (q (w 0xc0643a863b08d6 0xe560bf80af0321 0x21d40808a310601 0xc060db87d51026) (w 0xc042fb852d0bc9 0x15fc2dc839b018a 0x1c445158a190afa 0x18e432b878d0f2a)) (q (w 0x89c05d803f17a2 0x2abc0598239018a 0xc060c680f5179e 0x1e3431385f3017d) (w 0xe6c2bf8a2b007e 0x89c18084d709a2 0x2abc0598239018a 0x19721d8c6390176)))) (q (q (q (w 0x119c1bd8aa70bb2 0xec443a810108d6 0x16f43138289050e 0x28ac389875b0f1a) (w 0xe6c20f857f0e92 0x139427184d1099e 0x18ec31c830109ae 0x89c05d803f17a2)) (q (w 0x2abc0598239018a 0x21e441788711026 0x6e43da81b118f6 0x3d45e781b70faa) (w 0x292c3584301831a 0xcf40e3827f0afa 0x2f442f88a3b0bca 0x31411882270176))) (q (q (w 0x63443d8aaf0472 0x1bc0c843b18166 0x1e6413f827b127a 0x17f431385d703fe) (w 0x18ec31c83b1017e 0x2ec01f8bd1155e 0x114c1808153031a 0x2f3c0db87d50202)) (q (w 0x5b45e3881301ea 0x2abc05982370602 0x28641ca85bc8763 0x1e643ca893d0d1a) (w 0xe5631d86390cae 0x1d6c3c682b90c4d 0x15f43a48a2b1216 0x138c0b68bc7038e))))) (q (q (q (q (w 0xfc5e8863909ca 0x8c411b82270176 0x1ed40d88c7b018a 0x6340db87d50372) (w 0xec443a85f70bca 0x8e418080f5179e 0x16f20e3caaf0166 0x1a3450c85110512)) (q (w 0xe543cc879501fa 0xc040a981c70cae 0x31ec3da87d5031a 0x2f3c0d881b9036e) (w 0x21c4417887901ea 0xfc5e886391026 0x2cc11c80c50176 0x40c28840f5955e))) (q (q (w 0x6c40db8c7b0f9a 0x18ec31c851b179e 0xcdc40e880d102a 0x20642fb8622831b) (w 0x2f3c0db87cd020a 0x2abc059823909c2 0x31ea0e3c0f5066e 0x135c0e382b996c6)) (q (w 0x16f41cd8289031a 0x28644b1857d0afe 0x1e543cb868d1456 0x2f4431c87990f1a) (w 0x31411380bb007e 0x3d455780b30472 0x134402b8326831b 0x8dc0d684ab02c2)))) (q (q (q (w 0x2abc05982310472 0x15e26b80f5066e 0x1f3408283971031 0x31ec2708bcf036e) (w 0xfc5e8865700ae 0x2abc0598239018a 0x46a02bc0f5066e 0x5f4288813b0c56)) (q (w 0x1f340e381050206 0x2f3c0d881b718f6 0x28ac485840d0afa 0x1e343c9818d0d1a) (w 0x2f4405680570f32 0x31411380bb007e 0x205455780b30472 0x3d419b881d101a))) (q (q (w 0x1e64346817c815b 0x138425986570276 0x6cc5e78c7b0f9a 0x2b43d681b9035e) (w 0x31405d803f17a2 0xcdc55780b30472 0xf0402440ad81ea 0x1a344b181810a36)) (q (w 0x123c09d87990f2e 0x12cc0818657092a 0x2f3c63d87cd09c2 0x18e40dc81af0366) (w 0x2ec01f8bd10c76 0x2abc0598239018a 0xcdc40e880d102a 0x12605680cd01ea)))))) (q (q (q (q (q (w 0x18ec0db8b3f179d 0x4ee07a833717a2 0x4ec3e681030ab1 0x28ac4b1857f00a6) (w 0x12402b878d0f2e 0x89c05d80ad019a 0x2abc0598239018a 0x3d419b880d102a)) (q (w 0x2dc05a85bc8093 0x19fc31c81410302 0x44435840578d16 0x144403482890746) (w 0x196c37e855902fe 0x1a2c40e880d102a 0x28ac2bf87951432 0x2f4401f86570f1a))) (q (q (w 0x8e406280bb044e 0xcdc3d68aaf0166 0x15241f140ad81ea 0x16f42dc80af0ada) (w 0xd541d183770222 0x13a4275873f0dfa 0xbec268866b0cba 0x19c03482f705fe)) (q (w 0x5f40c0805702a6 0x18ec31c80ad01d2 0x12440e880d103e 0x1e5450c87070d16) (w 0x28ac2bf839b0afa 0x2f4401f86570f1a 0x8e406280bb044e 0xcdc3d68aaf0166)))) (q (q (q (w 0x5c409c81bb01ea 0x14c032817e815b 0x9c169876c816b 0x16e4373837d070a) (w 0xa2405c80af03a2 0x1e5450c89a50c72 0x9a057c069007a 0xfb432e835703d6)) (q (w 0x102c0588187154e 0x2bc35883f7188a 0x265403480ed01d6 0x203440a817f02fa) (w 0x269433f8049103a 0xf41cd87951432 0x28ac2bf80b5015a 0x89c5e886570f1a))) (q (q (w 0x2cc11c80c50176 0x1eb401f868b155e 0x562013c0f5066e 0xbec057c69b0d06) (w 0x5cc033805705ee 0xcdc40e880d17a2 0x15e001868b016a 0x2f441448287015d)) (q (w 0x61a033c81d101a 0xfdc622806f07e2 0x3ac03386b1017a 0xf401380570302) (w 0x1eb405a80ad0006 0x24fc02480f5066e 0xe6c3ca8a190d16 0x195c3c68a2b0afe))))) (q (q (q (q (w 0x2ec1138bd1007e 0x2abc0598239018a 0xfdc5f981868007 0x6e45e7851b165e) (w 0x2f44557863b0c72 0x6c45ad8bce804f 0x9c3d6800318f6 0x1e34515857f0736)) (q (w 0x2f4431d86390cae 0x31411380bb007e 0xcdc55780b30472 0x306c19e400381ea) (w 0x2f3c4a88497104e 0x6bc0d884ab0f5a 0x2cc1188bd10c76 0x9e07a8337155e))) (q (q (w 0x175c2e785f102ed 0xfdc19e844704fe 0x2ec01f8bd11836 0xcdc55780b30462) (w 0x50a01ec52901ea 0x209c24588190bee 0x3d419b847d007a 0x1dfc05f860880af)) (q (w 0x1b9c0e882870d3e 0x51c03280eb0082 0xbfc4bc876d028a 0xfc5e886390bfe) (w 0x205405982270176 0x3d419b881d101a 0x1d6c31040418092 0x15fc0c38a2b0222)))) (q (q (q (w 0x12c41ea839b074e 0x209c60d803d0a4e 0x1eb403580570082 0x13942718bcf0372) (w 0x19fc00184d709c2 0x89c05d8bd10c72 0x8c42d580c5046e 0x184c55780b30472)) (q (w 0x31ec07a8337103e 0xea401e4003804e 0xf607a8337103e 0x135c2708bcf017e) (w 0x15fc32b86270736 0x31ec001874d0f2e 0xfc5e88639004e 0x8e406282270176))) (q (q (w 0x209a001caaf0166 0x1eb402b803d0082 0xcdc0d881b918f6 0xe6c396868101ea) (w 0x1c84515857f0772 0x189c21e84d7044e 0x269432b80bb0c72 0x8e406280030e46)) (q (w 0x2f4401f8aaf0166 0x2f3c27082b8804f 0x195c1cd84d7004e 0x1c8c51589a50afe) (w 0xfc5e880030e42 0x8e406282270176 0x30f2001caaf0166 0x2f3c63d872309c2)))))))) (q (q (q (q (q (w 0x1f340db81ad0276 0x31407a83370006 0x2f4401f80b30472 0x18e45ad4003955e) (w 0xa545ce40278c76 0xfe2fa856e807b 0x106149829506fd 0x245a024c0db0659)) (q (w 0x208441385191222 0x17e42fa8c19007e 0xc309863b0c72 0x1ac202bc81b104a) (w 0x16437440658e52 0x171c219820e80cf 0x1d6c3c686050c0e 0x1d24515890b1486))) (q (q (w 0x2054501855f0afa 0x164431c881d101a 0x17d401f88271046 0x147c318806b9052) (w 0x20945ce823504ae 0x17e4410830d0612 0x77c5ea40ad844e 0xf4c2f68632815f)) (q (w 0xc41485ad069e 0x2e6c0ec8beb1742 0xcec4148c63015e 0xc92058caaf0006) (w 0x2c42fa82e9015a 0x2c631c8438815b 0x6e43f684e11035 0x2eb458540b3835e)))) (q (q (q (w 0x2e8404b85ec816b 0x103448a40979782 0xb1404b40b7892e 0x18e405b40b99782) (w 0xb5c2d340b78c76 0x280c30380b10efa 0x2f4440986390abe 0x20a46098bc10b9e)) (q (w 0x2ee55780ad0006 0x13b431a8b390b59 0x17dc40c87f1083e 0x2dc5e780bb1042) (w 0x204c31d863905fe 0x209c14887ad17a2 0xcf46098bc10b9e 0x8e405680031052))) (q (q (w 0x17dc41040bd955e 0x18ec31c80bb17c6 0x304c5e085cf104e 0x6dc5e7840d0472) (w 0xa443d680bd0f9a 0x2b40018829067a 0xdca05dcaaf17a2 0x12144e3836106ae)) (q (w 0x18ec31c85f71032 0x14bc2e7826d104e 0x103411c8c131782 0x2f43e681b7179e) (w 0x20a419e82910f5a 0x2abc5e880ad0006 0x2fe40980bb05aa 0x280c2df8a690b91))))) (q (q (q (w 0xb3405f85e50abe 0x6dc5e7840d0176 0x2f042e780bd0f9a 0x2f4440986390472) (w 0xa443d68c1304fe 0x2b40018829067a 0xa2a05dc827155e 0x28642de82b702f2)) (q (w 0x2abc5e886390ede 0x282c49740bd84fe 0xcf41478c13097e 0x2abc05680031052) (w 0x18743008ae2817f 0x2f42e480bf179e 0x135c263858d0a56 0x18cc5e082990b1e))) (q (q (w 0x282c19483250c62 0x18ec31c88270176 0x304c25f827f17a2 0xcf414887ad051e) (w 0x2abc05680031052 0x2fc3578bce8177 0x2f042c784d70472 0x2ec2f1808514c2)) (q (w 0xa4414784bf0f5a 0x20a419e8c1304fe 0x18e4557800317a2 0x17d4042c0ad0c76) (w 0x177 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,100066162352191),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,1835103),(17,1135020363916157006),(19,12987016787981905682449),(30,6641625098238087536670),(31,1135007722015465502),(32,1026921332368351377),(36,97867944616083),(43,8264852982488654929950),(45,6826115058072898715711),(50,13023964328121953026096),(51,5829869265508407230494),(53,5111746631372792432263324045230110),(54,1008923974476701785),(59,100948516031621766676881415),(66,100066161844254),(70,7637771781922016583734),(75,1139547060871528620),(86,101715429285918),(87,139103925903541),(88,36574286156395874695446578),(89,711648464106922014),(90,12416630954),(91,299616552525231895232242720785),(92,1139547060871569580),(93,136899801374750),(113,14765605011),(115,14351864145614343323654),(123,8486466158039661658246),(132,120960642089162),(134,28411823044005510452027406),(137,87421443268750),(140,13023977838920633810992),(141,65977879126102),(142,3416427),(149,118209916428351),(152,963870386419859607),(154,13577312604388663763017),(164,129206576603278),(173,623996741318188052621787824276),(174,968384981230633102),(175,15200693644017212915800),(178,932341340804661395),(186,13356433585953380851754),(194,35062464758535447755767830),(222,80273610948643),(226,932356185352691847),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,1026944424931369167),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,194620672491619),(247,932332543839166510),(250,10847144907794660253702),(256,100067437764751),(257,1035923583082487942),(258,1035927981128999046),(262,316946806048821131826755403793),(263,34714767393885933500583382057903757640672481845282),(269,128104850071694),(278,19948973322278186973741062),(279,1342130966025822218),(287,1053937981860438154),(292,936862535436583047),(297,130870204740245898366631948),(302,8620303888645783627377463232553007),(305,1022577161913338461127598268463),(321,1392799),(336,1378131176279400466),(340,100067639189650),(344,112443752373287389384835154),(349,1072091135083769661873400815641),(360,138553498910766),(367,116009685147786),(370,6826119562773111586958),(373,76170628503821354285916206),(374,129206710821018),(386,247605237042488134778759692312),(419,139104596926637),(431,12027664488512367419398),(432,36574286156395327020269648),(442,8486466158589753508040),(447,1026921332368310440),(452,1026934528051200142),(456,8265118739953760731278),(463,1302571),(465,1486230763086635018),(466,11745312907),(482,126034501605920164077453324),(484,12349464745),(486,480499473734250616438069772547065448251421),(487,1026935627563204762),(520,1013427578131308749),(522,1801469541252227090),(524,8302007727800960270480),(525,1013423729169088654),(531,1522263958689046546),(547,16711540905),(549,8301953677456122576942),(555,9335110972568891982024),(558,12416393279),(560,389328223416177169592833102629515731017742),(561,9298167940976341516444),(572,896316391606640786),(590,1121521666105204940),(591,1026940026482163865),(595,1121521666105114777),(596,3481903),(598,2535581007851665260734022372622370),(599,139103993348301),(600,1121521666642092236),(603,139104865837229),(605,1117015867454570648),(607,6715425585332479049791),(610,16980287642),(614,120959836307539),(627,247617025508219547944967749660),(632,1040445877024710791),(635,1135036313882042570),(637,1139536065151606984),(642,10551974489564368805902),(646,14942295097501538697246),(648,3166841946425577600608726120151796729356886022),(649,100067638984850),(663,1917155),(664,1859799),(665,136355885244595),(677,129204563075226),(680,16979435613),(684,19948530537361227068293126),(691,13208413748962376736809),(695,1135043456143368222),(696,136355080093864),(697,128108541313192),(698,136355079848104),(700,20106865613482366968483541180318138385),(713,1666400588180938805),(714,417819),(719,2271899778577775247328590166507581),(720,15237433987234829746190),(721,13429788193594314162220),(726,130307833036972),(727,138554371571884),(736,1139531666366816402),(749,316950433158366410535554383914),(751,13724936103172250435636),(756,123615100178952994481725446),(757,113256207884305),(758,136355885252788),(759,138554908508340),(769,911162559004888571988586995760),(774,1139547607338950827),(775,138546586230896),(782,34156139337734042256015377),(791,117661972979891),(798,233105055793214),(805,3187027),(806,13577871088677286715472),(807,14499438098204019736582),(808,3416435),(809,14647012050793696149510),(810,14315123789751604543522),(811,14020088508102268911676),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,932336942758183047),(816,129206576603334),(817,1026944424327389391),(818,111225898279992692725645329),(819,3547439),(820,2596428236360241198103724942508046),(823,3350793),(825,3481873),(826,9187505493132019638479),(827,3547409),(829,8412728726839155613899),(830,134704537428114),(836,3416349),(838,3547421),(839,3023135),(843,3514655),(844,2535600816102142132265419658395682),(845,14647165183078376472610),(846,129204562903179),(848,1116992771535577142),(849,237503102304318),(850,1670894292203814954),(852,247603725590029681966163705866),(854,61479147827040502342054075154961858594),(856,13577366650333239574576),(857,3449191),(859,166584602312766),(861,2596428235151315378489095767769102),(863,819708464468508697),(864,113808983597127),(865,2777395),(866,14647165200672710262850),(867,932356186829086879),(869,684627416971264024),(871,10588710352276196474902),(872,3547447),(874,16980476129),(875,3350841),(877,1666400589724794962),(878,15772016797),(879,3350845),(880,80273610948675),(881,1053937981860438171),(882,2028448957264014187361744988487686),(883,14942313105852063088706),(884,711649014735487006),(885,1035908187906162790),(886,80273610948720),(887,1010196855158188369478356107330),(888,702641815480746012),(890,12282224787),(891,2068998919981883390543564107759622),(892,125359426871496),(895,1116972981198831736),(896,255042247670909128711262617617),(898,3481935),(899,3514703),(901,129207717478605),(903,1053922586415644778),(904,3383639),(905,3449175),(907,3514711),(909,936862535503962271),(910,130307833077937),(911,1288077325875011610),(916,3023201),(917,29319845722928921511976982),(922,12349448363),(923,4280113056093288677446),(924,118209245438111),(925,55011991501149145550733358),(926,1135024761694109782),(929,788216806745391134),(930,4280126564142317912106),(931,14094540954),(933,3481963),(939,13466573562360965169186),(940,4722762847470307696671),(944,111225898279992692725637137),(945,1392797),(948,1860050424959918162),(949,1053943479552794762),(954,93696067932079866765565974),(957,833266548055834670),(960,819754099503513663),(961,1026944424662982860),(964,114363101438023),(965,1026919683100868776),(967,209465555796030),(968,138555109974133),(973,202868486029374),(974,3383667),(975,38690238436163497690366014),(976,230906032537662),(977,1728659),(978,15772016794),(979,936862535503691847),(984,316950433158366405036788400176),(1000,2028448957264014187371642338213922),(1031,1035945575999725773),(1046,153521189446297461233054695446),(1048,13577600845760602898512),(1049,15975159621799385645078),(1051,118211057238163),(1053,68917073748280761030066326),(1055,113643749955257344492765209),(1057,7822338331537795268742),(1059,8486322025257252274310),(1061,1058466873275498703),(1063,67962582286409492337425954336621699086),(1067,8053899350),(1144,8264925050529462878257),(1145,12322934001327489499206),(1146,10335936651),(1147,113813011112078),(1148,91276186993368266130579473),(1149,3383655),(1150,3383583),(1151,113643749973274491781316633),(1152,9150621011627119288416),(1153,9150621011629736509529),(1154,990909579994415250),(1155,1117015863091658841),(1156,6420237140058287759494),(1157,3449209),(1158,3088753),(1159,3383599),(1161,299615645461932319828600889361),(1162,316949224343182218854134317112),(1163,13872496542763753201752),(1164,227057741840446),(1165,12618009843415447429145),(1166,38690090862203211029659704),(1167,4722803383716721393726),(1168,4722803383716452892734),(1169,36574286196931022469922886),(1170,1035907085978312785),(1171,711647912471961630),(1172,3481959),(1173,38689574294822350798438438),(1174,36574286196931022201487422),(1175,16980541665),(1176,129207381934287),(1177,6715263390866586460175),(1178,6715398548333900587023),(1179,8412692695292820635790),(1180,113643749955257346237980728),(1181,2040035),(1182,3547423),(1183,3514641),(1184,129204361674894),(1185,91277699689437103546294314),(1186,1261611),(1187,18112759891526742782501742838389424141),(1188,235304079048766),(1189,2482463),(1190,26599578080276728162492430),(1191,1058439931279818782),(1192,12987016787982040104977),(1193,3023207),(1194,316949224232551299505336025136),(1195,11179150281119902154766),(1196,15680308985535077679152),(1197,819750799357239312),(1198,14564368538),(1199,963850593868234838),(1200,1040445326933483655),(1201,3514721),(1202,12359597778953730048014),(1203,3449143),(1204,127243906905758974366392342),(1205,1134987379708313724),(1206,1008886590141939808),(1207,10551929457416385806361),(1208,4612231005665252327480),(1209,936862535235526815),(1210,139102114128026),(1211,14094516383),(1213,1860046026913366058),(1214,1053963273178300620),(1216,1135024764445753439),(1217,117661569892447),(1218,3383607),(1219,1654931),(1220,153521491862174760834003288078),(1221,16980418780),(1222,36573216146140614382264334),(1223,232759326963731768409197854742),(1224,1053937981860438159),(1225,10588710352276196573206),(1227,819735405792378934),(1228,113652604392412726822567977),(1229,38689094494803559316766734),(1230,2292167327460309667052344253267985),(1231,139103523545288),(1232,9150593984536427307062),(1233,819742553758810166),(1234,3416445),(1235,932341340804694166),(1236,4722803383716721328190),(1238,1630361895893024810),(1239,1135006074023149614),(1240,932341891634348177),(1241,963869287847886934),(1242,14315123807345938333762),(1243,139100637462681),(1244,2072805),(1245,1135006073687965820),(1246,101716369547388),(1247,13356005721448725102666),(1248,12349489325),(1249,10671538318),(1250,8264911540831501680686),(1251,38689205292383034577305622),(1252,129204428857510),(1253,96217938968715),(1255,114852675792886373586575389),(1256,3383631),(1257,2892111),(1258,1134993976173994014),(1259,36572035410387666129330190),(1260,2744607),(1261,1040428282691272873),(1262,16644833409),(1263,1117015865105063990),(1264,138548666703896),(1265,963865988372881454),(1266,129207784136843),(1267,125908443971679),(1268,62871780481830025683927178),(1269,968388282986668167),(1271,927837191353917486),(1272,120960373612683),(1273,13208413754460270542886),(1274,5030607081880978141652550280331294),(1275,1117005967889727583),(1276,1117010365936238687),(1277,139102986543277),(1278,927821796849270862),(1279,1026944424662892697),(1280,76472970774312289354465422),(1281,1053929181136314398),(1282,1053965465020031072),(1283,129758144512175),(1284,117658415185948),(1285,16443154602),(1286,15772000410),(1287,96768768598155),(1289,28411527860064937010446350),(1290,4722789855321559056398),(1291,12282405034),(1292,3481969),(1293,15680308985534809243696),(1294,13688060625574446301264),(1295,9150593984535890436142),(1296,138554371612844),(1297,123159598211216),(1298,16980344949),(1299,134702389682322),(1300,1859767),(1301,3383659),(1302,37783396483988588098945098),(1303,9150593954294085918775),(1305,1040445877024571527),(1306,1261619),(1307,2596428236058895349062786290679850),(1308,1116994424628682904),(1309,1121521663957368967),(1310,12416639130),(1311,14430060691),(1313,3449203),(1314,113813212414094),(1315,136355885293748),(1318,1134986279055695888),(1319,5829855740959857762334),(1320,1661887643309064234),(1321,936862532081139847),(1322,1053957775351300234),(1323,510085402036187522577743298694),(1324,1392691),(1325,1711436585998450748),(1326,1666400589724663858),(1328,139104932823221),(1329,11409768499),(1330,6288294739461677900262421119156246),(1333,1458335),(1334,15975159617400802197518),(1335,417835),(1336,14765605023),(1337,968387732895285383),(1338,106390194929471083827028041),(1339,129206509420686),(1340,711635268625293342),(1341,14765670559),(1342,15200693644016407478328),(1343,1661887643308867626),(1344,1035927977034801206),(1345,2596448045819939095722619451408464),(1346,228707009282110),(1347,7969961825376129998998),(1348,113812742193233),(1349,14362951839),(1350,12416622746),(1351,1139536064144818376),(1352,3121529),(1353,1507377),(1354,16616688715103144019930474951534026758),(1355,2170465435547780508135207559380998),(1356,1392787),(1357,13208332681418425950255),(1358,203419986853986),(1359,68916704763853643288092819),(1360,38690238350587407786033181),(1361,1884387),(1362,139102986346675),(1363,15052993570294320398402),(1364,16979501149),(1365,14765670547),(1366,15200693646216236204092),(1367,100067236364351),(1368,896344759033901351275193958474),(1369,136355885252787),(1370,38689094494807957900247062),(1371,316949223531480426020239458329),(1372,114363102478471),(1373,1121520017039089872),(1375,130307229155533),(1376,95667914006583),(1377,98416425255046),(1378,103371274567829975963230230),(1379,13208413754460270772294),(1380,316941969976585270539126980630),(1381,37783212016548400826384464),(1382,38689094571372448489619473),(1383,37783101309060161110409278),(1384,115154907229775632706363448),(1385,963881381267652747),(1386,93694961032856553415655455),(1388,1058469621786099919),(1389,15637807273),(1390,100949475365906288218857546),(1392,9298276004824792498293),(1394,10551893428619366842385),(1395,4722789855321559089174),(1397,129206508961863),(1398,788210208669253766),(1399,7895855044022946676817),(1401,968389930576674995),(1402,1135036313881927884),(1403,1441849),(1404,1288077325875011598),(1405,13652112894997371207764),(1406,792729753094414482),(1407,111225787599529900205940815),(1408,1612398074918617126),(1409,38689094607401245508575246),(1410,114363101986891),(1411,129207784562858),(1412,9335174022963339559112),(1413,12215287978),(1414,14764564507),(1415,316949224343182218854402818104),(1416,14765670475),(1417,14764630091),(1418,114852675792886373922201692),(1420,101166815207591),(1421,1666395640982986834),(1422,1067481768373346442),(1423,15827882929327721611344),(1424,38689795628729638756933694),(1425,8634067131677480796298),(1426,14020088512500718198876),(1427,15772385419),(1428,15975159617400802197542),(1429,14832722098),(1430,1458333),(1431,1585329197751697487),(1432,8634067136076064604364),(1433,106390195055573523063570461),(1434,15385278170646830268458),(1435,86441664369585258934517785),(1436,15906521293),(1437,129207717511373),(1440,116009148244110),(1441,963870386486960267),(1442,963881381603262606),(1443,117661301424274),(1444,1135036313881985231),(1445,8670960625872885375178),(1446,930969599633468175430514532391),(1447,8486479672687237652682),(1450,7895922598016618733615),(1451,134705946730703),(1452,120960642048205),(1454,1458219),(1455,828762948898250919),(1456,12322934001327489499150),(1457,14765605021),(1462,963870386017198219),(1463,130307833036977),(1465,101717040644242),(1466,1666395640982986802),(1467,1135036313881641130),(1468,927828394320977935),(1469,927837191353647150),(1470,100949106390486919353589774),(1471,111225898279992691517685777),(1473,38689094571372449563402262),(1474,12617969311018801094687),(1475,13577366650333306880080),(1476,130307833036971),(1477,1026919682966675591),(1478,8412526043962652614802),(1479,8412526042313250930856),(1480,100067639156909),(1481,96218744242310),(1482,96768768688283),(1483,11812593834),(1484,8412548564159678480504),(1486,810742502202261534),(1487,1139547057247592619),(1488,139104865845428),(1489,815247750492995727),(1490,111062688153747),(1491,12416639146),(1492,1008906383766847551),(1493,11745468570),(1495,34156139337730742043402257),(1496,9150287705671201398812),(1497,614087780985101512457100656686),(1498,15237433987234829778958),(1499,309521584107469920160161439769),(1501,8634004066435935133834),(1503,963870387493060671),(1504,139104597393580),(1505,1135002774279807031),(1506,8634004052691838460042),(1508,129207784521903),(1509,1053969871657287846),(1511,1008906382693105727),(1512,100066162245695),(1513,8633787863964255625246),(1516,61056583669714143079022609),(1517,299615645646399760565159534609),(1518,1040428282691043463),(1519,15385147569556775780426),(1520,139104060473544),(1522,100949106403997718168330257),(1523,111225898316026438285582384),(1524,9335061429120203423888),(1525,16711549097),(1526,14765670557),(1528,100615918125086),(1530,13614120481806797160462),(1531,83568655515672),(1532,117658415267926),(1533,100066229223478),(1534,9150404799260976144438),(1535,136355079921832),(1536,1859751),(1537,1117015863091470423),(1538,1116992774958588056),(1539,5829855740962542395422),(1541,117112015798416),(1543,1117015867252736089),(1544,8634085116382599127127),(1545,12349464749),(1546,123709823844433),(1548,824245599737683998),(1549,1121498023584841758),(1550,968361341395034254),(1552,255044967790932805512935759894),(1553,752188559012774022),(1554,96217603432582),(1555,14094123101),(1556,7600878243190485016591),(1557,1302623),(1558,1612347497450889254),(1559,1058471270650429582),(1560,100066228879376),(1561,9298086833846011830353),(1562,7600761199081552486428),(1563,12282405040),(1564,2454458798287105712296378656768048),(1565,9298194954321929101383),(1568,14094123083),(1569,279805582297415733729370300438),(1570,711630868967972894),(1571,9298276032309361516649),(1572,827008631374546424450280579086),(1573,100615917846558),(1574,24846642980786600741089406530492738447876611440646),(1575,8265069165717538734161),(1576,7637740263321761865758),(1577,936862533691826311),(1578,100615917977630),(1579,1026919682966675598),(1580,8486529193589360418918),(1581,1116991675178483832),(1582,247606445894493750965576155146),(1583,1135024761962668118),(1584,1062978719844114587),(1585,15772025007),(1586,1237139),(1587,139104597344456),(1589,1053942930266800302),(1590,9150548926543679635502),(1593,86871687036958),(1594,711635267551420446),(1595,130304544530605),(1596,11946770571),(1601,1000293334364073782189368819741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2517968 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a05ec2a70649 0x164461c4067805e 0x31650b8084817f 0x3a605d8a79104d) (w 0x1644592843b041d 0x25c12c8ba081d7 0x20a407ac33d01db 0x1df43c6891701d6)) (q (w 0x2c43b7879d1432 0x20544118a030b92 0x209c056881d101a 0xc9414c80c50176) (w 0x312a075c0e9104a 0x1d7c485891718ea 0x9fc5d0858f0b76 0x209c0568639067a))) (q (q (w 0x209406280850176 0x9642c440c581d2 0x2b419e80e996ee 0x31407585471546) (w 0x3ae14287ac818b 0x3152081c0ad0679 0x1632062c085018a 0x173c31984c71452)) (q (w 0x214062856f0652 0x2b419e80ed0176 0x3142b783250546 0x1aa062c0850176) (w 0x8c41138825012e 0x20842fa80c50472 0x205a088c0850bf2 0x16041ad839b07ea)))) (q (q (q (w 0x18ec3888a2b08d2 0x27d209dc0c5044e 0x29dc40b835b188a 0x208410188190072) (w 0xa5c06385f90bf6 0x9541368217047e 0x2b431c833d04fe 0x79c41280c5010a)) (q (w 0x107c61340398176 0x267453b88168177 0xa54408823f0f5a 0x3e441280c5051e) (w 0xcf42fc88211382 0x1f34245803700ce 0xc9c06d86e9023e 0x209c2fd881905e6))) (q (q (w 0x21405680390bea 0x6e405980568283 0x20a40358239052e 0x208441280c5044e) (w 0x308202bc0850bf2 0x206c1f98817188a 0x209414b81b90192 0x173c3be89168167)) (q (w 0x208c5e08a030276 0x50402b80b30472 0xdc08f87cd0916 0xcf406d80670dd2) (w 0x20844138819064e 0x17d42fd80f91382 0x2b401c82f30bf2 0xe641280c5010a))))) (q (q (q (q (w 0xdfc1188a0d0ed5 0x31419080ad103e 0x44202bc0850072 0x19e04280390546) (w 0x15c0ec83ad047d 0x2094408899d102e 0x207c08180410f5a 0xe463a85f91042)) (q (w 0x209c2fd8819018a 0x2b603380850bea 0x2ae451084c50cc5 0x267440b80ad0b0e) (w 0x204415386e90642 0x28a402b81d9047e 0x20842af820d1036 0x17ec40c8c750bf2))) (q (q (w 0x1043d685f5104e 0x40c13f8085103e 0xe431c863b104a 0x3132056c067018a) (w 0x181430585d5027a 0x1d9c3af86771216 0xeb440b40b38b7e 0x3ec0598bd90802)) (q (w 0x6dc3f687cd015a 0x157c106881b0362 0x2084413881918ea 0x1eb42fc85f50bf6) (w 0x8fc081827f0082 0x15c0ec820700ce 0xe415386e9002a 0x20744068815103e)))) (q (q (q (w 0x314042863b0c72 0x17c1934039904a 0x208202bc0c50072 0x89c2fc809700d6) (w 0xe4119823d104a 0x15c06280850546 0xe60428bf10bfe 0x15e31f878f14b5)) (q (w 0x19e11c828f13b5 0x1424035cc2b0f99 0x2b0c19340ad8fb6 0x20ec26383af005e) (w 0x2b41b183ed07e6 0x13ac3f084e906aa 0x643f081cf0032 0x1f64285806a815b))) (q (q (w 0x44365406b815a 0x1f8400587e1001e 0x3c005870e815b 0x2a62059c8cf0022) (w 0x2c0e440c58462 0x2c4fe40fb8022 0x40e44f8011001e 0x44645081f110e5)) (q (w 0x3c00581c90649 0x2dca09dc78b0022 0x1f6a09ec3271776 0x25b20a0c10f01fe) (w 0x50e00780110016 0x21d20a2c6471241 0x51e0a087d50202 0x1baa0a1c8bd0285)))))) (q (q (q (q (q (w 0x232c00780110016 0x5c659486a282b3 0x226a0b9c22704c9 0xce401c4177810e) (w 0x5f60ff855a82f3 0x6520c0c1f904f5 0x1e440c418780f2 0x71e26c86e6831b)) (q (w 0x2a9a0f5c403154d 0x16320fcc4dd09b2 0x124c53a42038766 0x71e26e81c6840f) (w 0x1972010c02103e9 0x28ca0fac2fd05f2 0x1bc58240938126 0xa264bd877c84cb))) (q (q (w 0x15f2145c1ff12bd 0xeb407142b78e96 0xb3662f892c8573 0x260a16ac3ad1571) (w 0xfdc38d42d7875a 0xc644d943018736 0xdde207880e86e7 0x10421cac3f71435)) (q (w 0x13844d44397869e 0x190400c88ab081a 0x39a1d8ca090753 0x198c29443b38216) (w 0xf5621b85de8783 0x3ba208c1e705b5 0x13b400c40ef887e 0x10de20685bc8867)))) (q (q (q (w 0x24e221cc1b70fb5 0x7a416d443d8c8a 0x6b43fd41e985fa 0xece08383b2887f) (w 0x1732255c1b90f75 0x109a1eac5c907aa 0x17542e444b381a2 0x13ce39881d103ca)) (q (w 0x147e041807f0cb1 0x99a2a4c1471031 0xb14318456d9296 0x16ae26b891e8b4f) (w 0x16022ebc7570b45 0x17762968a85023a 0x15fa222c44512f9 0x1744405426584ca))) (q (q (w 0x65c4a5826a8bbf 0xcfc1a1846a8bcb 0x18860528bdc8c03 0x188e08789930e3d) (w 0x289a315c47d02a1 0xfec4e3466b81c2 0x285233fc3590906 0x29413e468180f6)) (q (w 0x1a1603c8a148d07 0x17ac3dc83fd0f89 0x21419b88848bd7 0x121447540038006) (w 0x21628d8519081a 0x9e27083cd004d 0x204a1e6c6411185 0x4143e6468b9852))))) (q (q (q (q (w 0x65a34fc453028e 0x1af608086af810e 0x2a9a07dc00f01f5 0x7c44cd46fd8bd2) (w 0x1c264ac86948e07 0x2c7238ac84f154d 0x2cba38cc0630b0a 0x2a9a08cc3fd0232)) (q (w 0x2df226dc4df09b6 0x167a26fc1f112ca 0xefe3128629077e 0x9aa2cfc2c10f15) (w 0x2f9447046b78d6e 0x1cbe4a2857e8e37 0x1cfe45185911149 0x3c00580110de1))) (q (q (w 0x2c00886ec8e83 0x224c3e8400b801e 0xb8a007c84d11a2 0x1b92008c3250532) (w 0x95407d474d8842 0x1d5e0f88c2c8eab 0x20923b6c1df1781 0x9a40ca80eb81d6)) (q (w 0x23b23c7c667127a 0xa5a3cbc6490c86 0x2aba3e8c1db03be 0x163c33447f1834a) (w 0xea43dd4669844e 0x22d43fd88b9101f 0x209c242820c9077 0x3ac41287ad1032)))) (q (q (q (w 0x1a1634287ba90a7 0x229a005c8d30015 0x1ea2488c7d9092e 0x24441ff87c7092e) (w 0x11824a5c5190a36 0x23ba230c93d0cee 0x202233bc7eb092e 0x1384454495989c2)) (q (w 0x1e40cb49658ff2 0x23b4270880692f3 0x1fac24388b892f7 0x25664ac88ee92ff) (w 0x1ea24bcc10112f1 0x264e0ca896f00f2 0x61e3dd81871031 0x146c48883fd120d))) (q (q (w 0x1f8a483c50f0a32 0x1cfc4544995890e 0x26ec4b88c5a9337 0x229448988a0933b) (w 0x244e3ec88a70f72 0x1c6e3e3871b116d 0x1e8457387131589 0x121c2d589ab8202)) (q (w 0x3240a445ab82f2 0x3ec61b8297018e 0x17d451484b70b1a 0x25a4e0c9b9075a) (w 0x27364dc837f18d6 0x18ba4edc3f70cc1 0x13e45f68327098a 0xd3c260462f82c2))))))) (q (q (q (q (q (q (w 0x27d61fe897a93db 0xb3645a82cd1161 0x311a504c97111d9 0x247430585df09c2) (w 0x256450487a11216 0x17d445b45df8a32 0x286e24b8a118bf6 0x23aa510c2a318d5)) (q (w 0x245c4654a319412 0x2c62d837f15c2 0x293448b4a418546 0x29263e389250f8a) (w 0xdfc570892d1195 0x292e151800b18b6 0x17ec2fc82cd1421 0x2ed252fc5ab02f2))) (q (q (w 0x297a533c72107fe 0x29f252fc5ab1436 0xd1c5e04a699232 0x29d62af8a68868f) (w 0x29e645a8b211131 0x18d42f685a90889 0x17ec53c44458c66 0x16a62d58a1b02f2)) (q (w 0x22c445a8a75116d 0x1eec14a89c094f3 0x96c19e827f041a 0xc344d94a7d916a) (w 0x29f625b8a7d0612 0x288453c80ed15ed 0x22c445a855f14fa 0x5e42fd85f51422)))) (q (q (q (w 0x16a450d825b0bf2 0x24b22d4c5ab14be 0x6bc49345ab8ade 0x247c28e84e10fda) (w 0x5e460c894912c6 0xf250dc5a91052 0x18d453087ad04b2 0x247c49084d7081a)) (q (w 0x1c8201ec825067a 0x205c1fe851d04c6 0x27342fd88191382 0x8343d68293052a) (w 0x5e401e88270abe 0x286c412833d04fe 0x16a42fc882104b6 0x209201ec5a91832))) (q (q (w 0x125c2fc882114ea 0xf417a8311104e 0xa5a01ec1790b52 0x163c2c5425984b2) (w 0x162e2af876084c7 0x1f0c3e2859117cd 0x183c5ba45a98f92 0x6cc3e3476191ca)) (q (w 0xf42fa87e8939b 0x297e2c8879e9437 0x273403c84050e29 0xe0434b8a1108fe) (w 0x202448f89a91292 0x225442888d512b2 0x286c0bc81ad0bea 0x1d6c2c587e68e2b))))) (q (q (q (q (w 0x5e40d787a91232 0x2fda2c5c03d0fc6 0x1f2c270891f1806 0x5e428782cb0b16) (w 0xf42fc87eb0bfe 0x1384592458b8e2a 0x25ac37686f10e1e 0x21460e4858c8de3)) (q (w 0x1d0246ac95704cd 0x10344bd47419002 0x1df448f89211492 0x121441d49579232) (w 0x20ee2ff850f12ae 0x255e19e823501d1 0x118e268846309a9 0xd3c1d584f70211))) (q (q (w 0x17ec0d9883a8757 0x162c38a8179035a 0x17d45d0458b8bf2 0xcf412d87d104b2) (w 0x10dc47547158b16 0x2de40ca44378f8e 0xca42c68153075a 0x99c113897b82f2)) (q (w 0x1e43b38667127a 0x9fc0bc87c7086e 0x121445a4437867a 0x1c844e6c51d0b7a) (w 0x1a5447e85eb1432 0x9fc2c6897b075a 0x1d6c4e6497b867a 0x99c35c890f12c6)))) (q (q (q (w 0x27360bc85eb16f2 0x2ae435c83f7163d 0x1e424286ed04ce 0x286e3e288b5130e) (w 0x147403c84850f75 0x1d94333896304ce 0x27a23b2c5bd0ece 0x273450d876507ee)) (q (w 0x25ec1138585047a 0x2e84076858f086e 0x17e455185fb0bea 0x5e412d871503b6) (w 0x10de2c5833d04fe 0x235404389c10fb1 0xc9c510822702a6 0xa5402080ad064a))) (q (q (w 0x9fc21b81b30526 0xf40bc825b067a 0x2e82020c58b1372 0xc34056843798ee) (w 0x104184830f0622 0x214a020c03d0b16 0x17d4413855f0bf6 0x6cc41285f91042)) (q (w 0xf601e80410f9a 0x10661984e11869 0x162e3d5840d100d 0x1c561fb83f30bd5) (w 0x1fea3b2cc111165 0x2aa429c7cb090e 0x1f4453497b8012 0x2740d049cd8f8e)))))) (q (q (q (q (q (w 0x286e0538c5093d3 0x316234fc2cb0d3d 0x141c5be4a759196 0x29f619b8b3694f3) (w 0x273a103c503040d 0x19145f345038c86 0xbae0bc82ea939f 0x1aa220cc4410831)) (q (w 0x70462e46a98382 0x188e19b8622957b 0x1c0a283c5070d79 0x14ec2eb46bd866a) (w 0x1c0e32389148baf 0x83202dc05b155d 0x142c5c1420d8c92 0x2162808084922b))) (q (q (w 0x2b32280c4c70651 0x14244274ac58a16 0x1e3e0bc878e909f 0x7a2103c647040d) (w 0xcdc56a41e9866a 0x4663248118959b 0x2d7a283c3390a0d 0x19043d84ad58612)) (q (w 0x245619c89148f63 0x2b4a26fc33509bd 0x1c6c4534ad780c6 0x2b7e1ff83e08e37) (w 0x2b8e28e80410a31 0x2b4a574c3ff14f1 0x150c3c5405d80ba 0x1e2e50b8589064a)))) (q (q (q (w 0x2bc619e82550651 0x2b843a085910a05 0x2ce059800b1376 0x2bde09381230391) (w 0x22944508023122d 0x16f462488de960b 0xe6c2c3858f162f 0x9fc1338b0507c2)) (q (w 0x2864485833d0e36 0x1c9c392866713a2 0x17ac571872d0e42 0x303c0d381a30146) (w 0x1bc11381a50bea 0xca411e8af70342 0xf428785f91546 0x1c6c5a480aa8e37))) (q (q (w 0xca411e8af70342 0x69c2fc825b1546 0x1d8446f471b807a 0x10345244ae391d6) (w 0xcb456b876a9493 0x96c38d812305e2 0xd3c5914ad7807a 0x110e52a842f0886)) (q (w 0x1dac19681cb0146 0x2b5c0d086f500ba 0x5ac01e825b0e36 0x5ac51e405d807a) (w 0x20fa02ec05d007a 0x1f9c47588b50c1e 0x1762fd805c8deb 0x4c37f8bdb0dd9))))) (q (q (q (q (w 0x2c5c13346cb8d96 0x1c9c33389d11432 0x17ac28e872d0e42 0x68403786cb0146) (w 0x17e411e858f05e2 0xa8c15380971742 0xca4193822704aa 0x303c13f81a700ba)) (q (w 0x1b2e287803d034a 0x1b2a38dca2101d9 0x17d419e803d02d6 0x20fe12b80fa8d97) (w 0xc241888ba10506 0x26e401e86cb061a 0x1f44076403d80ba 0xc462af820c80bb))) (q (q (w 0x8fa365c7d1186d 0x17ec01e4a3d84aa 0x2b5e2c888c0807b 0x164444d8b491181) (w 0x1e1450c89cf16fe 0x28a448088bf0c0a 0x23143de85d10bf2 0x231c45581a51806)) (q (w 0x96c0d388c311e2 0x25b258bc1ab007a 0x49c09182f10d3a 0x161426a41238332) (w 0x5ac2628283085e 0x85c09182f3054e 0xbd419e805d04b2 0x23145d0858f12aa)))) (q (q (q (w 0x1b2c45581a51806 0x230c48081a711e2 0xf412d85f90356 0x109437b405d962e) (w 0x119c234808300fe 0x4042838569032e 0x300c3ee892d0c0a 0x1df441e88c51116)) (q (w 0x1c4c351893d1232 0x122437741238f42 0x213c49689cf0902 0x1ff42fc8079117e) (w 0x6cc0d687bd11e2 0x1a8c3ad893d0246 0x20f4445825b1232 0xf446285d11176))) (q (q (w 0x22ac40d88c71186 0x48e02e8179007a 0x174403c8b030fd5 0x49e0bc856f149a) (w 0x1f9c3e289791049 0x1e4581448182f2 0x141e3e087e30913 0x1f1c3f48489116d)) (q (w 0x3152244c179104e 0x1814240855f0a0e 0x1a8c093877d127a 0xb3424481791232) (w 0x49e24481790bf2 0x172c113815314c5 0x290c22c82671326 0x1e8450a84a9127a)))))))) (q (q (q (q (q (q (q (w 0x1e4142863d0d46 0x1fac3f387a90ba2 0xb360bc848b0f9a 0x3f420386fd030d) (w 0x1a8c3428461127a 0x124424c8079050a 0x1fec40c87bb116a 0x1f6c41c88ad1112)) (q (w 0x5e42448127059a 0x48c0d881b9036e 0x163c4e740fd80ba 0x1b2c07588251742) (w 0x20843cd882704b6 0x206c0dc81790bf2 0x48e02e80fd007a 0x1f741878a2101e9))) (q (q (w 0x2e8207aca150202 0x25d451083291712 0x6cc3ee896f02a6 0x21c03c889b0f7a) (w 0x22ac4a4869701ea 0x25a07ac03d04b6 0x2e84194812784ae 0xcf45c48ba6859b)) (q (w 0x24bc523871b157e 0x61a22cca211742 0x54c4a486971326 0x6e412d8a21059a) (w 0x3f409180f5036e 0x6ea07ac05d02f2 0x54c19441878c5e 0x99c0ca822708c3)))) (q (q (q (w 0x16ec3b38667127a 0x230c5d089010b1e 0xc3c19e827f0fa2 0x96c3de8079030e) (w 0x3f402e8179007a 0x226c57584688903 0x285448a871700de 0x303c3ee81011292)) (q (w 0x5e42fc84810366 0x22ac07a812300ba 0x2d5c605403d807a 0x24bc52385ed0a52) (w 0x48e365805d89da 0x6e407e80f504b6 0x305201ec5f5007a 0x163c36a40f589ae))) (q (q (w 0xe5c5b7863481fb 0x28644e7448189da 0x29a44b88c468913 0x2b424589b28933) (w 0xbd41848c5b133a 0x172e2c889ce8a0f 0x1f92300c6011111 0x245a342c8b30916)) (q (w 0x31b434ec9cf121a 0x21a443385d10b22 0xa3c4d7886b10da 0x17e419e81db04fe) (w 0x1bbe186803d0596 0x16fc1ab89db10b9 0x1c4450c846916fe 0x40448b877d0f0a))))) (q (q (q (q (w 0x219c408848b0abe 0x6dc2fc81ab0fa6 0x21b442f87b30ba2 0x26bc14a886b05a2) (w 0x76c01e827f051e 0x7dc4e446f78dde 0x168238dc2d103ef 0x1df41ad807b0802)) (q (w 0x122c5a4860510ba 0x1f4c40885d10abe 0x21bc42f87b310ce 0x6e40fb886b10da) (w 0x2a8c38d81b70356 0x17e437b86ef007a 0xc8c15381ca8b43 0xb9404d819b0142))) (q (q (w 0x103403243238462 0x23ac47387c7010a 0x19646288b711de 0x236c46980bf1195) (w 0x21614c837f0f22 0x22fc2c885d10d39 0x2fe46388c31182 0x2b8400580b70159)) (q (w 0x9bc57b89c28ddf 0x1bde0dd8283046e 0x2161bf8085119d 0x1f9a38dc161064e) (w 0x292445a88251356 0x247c490877d09ae 0x1bdc0d1871b1232 0xa3413f8c0f017e)))) (q (q (q (w 0x47c37840bf8522 0xc9c179823702da 0x2cc5208ad5142e 0x1c8c39289a51216) (w 0x2ce0d6833d051a 0x138447689510f91 0x2cc28c851d0b16 0x2ce0d6833d0522)) (q (w 0x157c270840d1595 0x22c43fd87bb0b22 0x317c45c88b51166 0xcf414880b3090a) (w 0x47c17940b3835a 0xc9456a816d138a 0x22f40a1837f064e 0xb4419e828d0166))) (q (q (w 0xb4419e85a1017e 0x6b460140b3807a 0x1942c889590c3a 0x23bc47588e70f8e) (w 0xa4405988c5116e 0xf4168833d04fe 0x1bbc3df80fa80cb 0x20ec19182830167)) (q (w 0x2ca05fc2f50376 0x2ce0b083290462 0x2484504877d1491 0xbd405f80b31232) (w 0x2edc3a040b3981e 0x2b657089bb015a 0xb94045809103a9 0xbd40568231018a)))))) (q (q (q (q (q (w 0x177a056c30f0612 0x6bc05689190e42 0xcec18482f50166 0xc92056c30f181e) (w 0x2c414c80b38462 0x17444b889010a5a 0x231c46188c1117e 0xc2417a80ad0286)) (q (w 0x6ea056c30f181e 0x5bc0b081d50122 0x31414182e50652 0xc3c0568c5b0462) (w 0x168403283090676 0x1962fc803d05a2 0xa34056c2390f15 0x31655180bf867a))) (q (q (w 0x1684062833b18c5 0x17e4032803d05a2 0x1e1413f848880cb 0x16442458917067a) (w 0x219c3e985d105d6 0x21b4434886f10be 0x245a062c86b0002 0x242c23385810b86)) (q (w 0x1d6c3af87111456 0x1ac2191c55f0b7e 0x238c2c8848994fe 0xfd41fb839b0646) (w 0xc8e01b80f918a6 0x11a42bf83dd1609 0x1c44515890b0322 0x1d9c3ad875f127a)))) (q (q (q (w 0x1c043e445c3939e 0x170e2e185911152 0x1ec2008bf50b79 0x238c3e088a10b22) (w 0xc8e07c83230b86 0x245c2c8852d0511 0xc8c62f88b91162 0x109400284148513)) (q (w 0x644233876100e2 0x1d2449e87131486 0xfd41cd85810e9e 0x14b41558701114a) (w 0x224c45a800b0f8a 0x3e414488df109a 0x314a144c037002a 0x245c4518785072a))) (q (q (w 0x23742e887010abe 0x239447488b30f86 0x273a144c0f90512 0xc8e296859114a2) (w 0x22c21cac7e30fd6 0xe5424588b90646 0x22d424587e68647 0xa243428323072b)) (q (w 0x54c0b682f3025e 0xc9c113826d04de 0x304c13f8085064a 0xb2c1758039067a) (w 0x2092042c03d018a 0x4bc14488210b56 0x9bc0a9816d05e6 0xc94193822704da))))) (q (q (q (q (w 0xa2613f82cb1496 0x285c4d785cb14e9 0xe5413f8323044e 0xa3419d82890d0a) (w 0xa2648c875b007a 0xc8e458848b0fc5 0x317c24585d10fd5 0x1264191855f0c0e)) (q (w 0xa2419e82f50dea 0x168404289190efa 0x6dc0d580c50372 0x229a042c03d00ca) (w 0x1ac403d83f707e6 0xdc49e875b0322 0x15f4097874f1456 0x9bc179815302da))) (q (q (w 0xc9456a8327044e 0x304c13f8c5b06fe 0x4042c888d7067a 0x64645b88270fd2) (w 0x2854118806f05c9 0x64419d82eb0a0e 0x1f1c413852d0202 0x23ac47388e10fd2)) (q (w 0x31404288b711de 0x6ac0db85a1007a 0xa5a042c0650372 0xbac19e80bf12ae) (w 0x2b41468c62817f 0x31405f8000818b 0x168401e8aa3010a 0x17e403281b90356)))) (q (q (q (w 0x216107860680cb 0x22a461d807b1299 0x22e441487c90fd6 0x102c37340bf8916) (w 0x64640787fa818b 0xa2646384851171 0xbae46f82850f81 0x562191c9530aa5)) (q (w 0x2c57086070abe 0x1962fd8064872b 0x824205c0550d51 0x31620380c48413) (w 0x15f220acbb10ff9 0x28ac2a7857b0412 0x25542ea877d11f6 0xa6424580b10c16))) (q (q (w 0xbd418783250fa6 0x90419e858f107e 0x2e84076852d03b2 0x26e45108869012e) (w 0x21b4435855f10c6 0x287c62188608163 0x270442e420990be 0xe43e981010412)) (q (w 0x1ecc0d381b3052a 0x442f8861041a 0x21b443588670abe 0x6e4091420984fe) (w 0x1dec19e8c6d0412 0x443380b1096e 0x194165803d10be 0x66c172403d8bf6))))))) (q (q (q (q (q (q (w 0xc345d082cd107e 0x2c64dc833d186e 0xc9c56a819905e5 0xa3414780ed06fe) (w 0x2c64dc80b10676 0xc42091c291030d 0x1bac37f8013090a 0x47c4af89c50dda)) (q (w 0x9fc058825b0246 0x36c50b82370522 0xc9c19d8ad505e6 0xa3c146837f01da) (w 0x4e03289b9007a 0x13b45988b390c69 0x36c33e80130902 0xc9c56a85e705e6))) (q (q (w 0xa3c076834706fe 0xf44dc833b051a 0x20fc5d3401380ca 0xcf461b830d1742) (w 0x4e03289b90026 0x12dc056828f03ed 0x2b42fd8012815b 0x4e032803d1546)) (q (w 0x50a01ec2910679 0x1964d98c5b090a 0x23ac45a84851185 0x2c627684ca815b) (w 0x3092009c5f90025 0x3ea091c12f01b6 0x19942d4412f8462 0x7245bb41878abe)))) (q (q (q (w 0x8261fb87a683ef 0x83642488910959 0x9061d684f701c5 0xca419382a70391) (w 0x5bc0b686ec859b 0x107c26b8ac885cb 0x80a187c4d509a2 0x5b437f42038476)) (q (w 0x58c0b386fe8477 0xb361d282cc8623 0xe3e1c5838f02a1 0x186030805901ed) (w 0x22ca240c4250e99 0x198224cc8230a12 0x621e7c3ad079e 0x116c39b445988b2))) (q (q (w 0x1e14302845588aa 0x26042b7859104ba 0x126431b8a0308b2 0x17e4410855f13c6) (w 0x116e284882513f2 0x116a283c4550d39 0x116222dcc2b0bea 0x1b0c15044598bea)) (q (w 0xab421a80d515f6 0x181c2e38b75164a 0x9743c2876f0f2a 0x11644c08c5f0b22) (w 0x22c445a852d0abe 0x27e4165863708b6 0x278c2fc84990bea 0x10cc31a40d59856))))) (q (q (q (q (w 0x157c501850684bb 0x2094410803f0b22 0x176a150c5f90a12 0x22c445a852d0abe) (w 0x2e2412e89810542 0x12642fa89f90c6e 0x89c00c85f906ee 0x7f413d827f0d06)) (q (w 0x30ac4c180d5014a 0x28a44978af481ab 0x2ae4207866316ae 0x279c4c180d5075a) (w 0x227a06ac0191856 0x2282150c81f0a16 0x229222cc8210a16 0x1f6222dc8250a16))) (q (q (w 0x352283c7cd0a16 0x5a44f440d58bf6 0x16860538aec82d3 0x16a6414850b1151) (w 0x16ae4af85090dd1 0x170e45885091041 0x172e45a85091049 0x248c3be845f0ed1)) (q (w 0x97222ac455122e 0x5b4153832d1712 0x16ac00c8983072e 0xfc22a425d81aa) (w 0xfe2af85091406 0x242c3ad878d0109 0x26fc24887491456 0x16442af8637145a)))) (q (q (q (w 0x23ec56340858a5a 0x2c941f6878d06ae 0x6407184d7039e 0x21421c44558a5a) (w 0x22b462f84550736 0x260401f88391112 0x12642fa89f904ba 0x170c00c898313ce)) (q (w 0xfe06a85ab0b96 0xeb45a4843301c5 0x2a8c06a85ab007e 0x5bc569403f9306) (w 0x13a4217425d801a 0x18400c84d509a2 0x35401f800d075e 0x11f460a403f9306))) (q (q (w 0xfe2fd803e80c3 0x18d42d681df0889 0xe6206ac01909da 0x26fa022c571008a) (w 0x16e43ad8a2b0a5a 0x228a219c6370b22 0x2c6a21cc8230a16 0x1d6c265879d083e)) (q (w 0x174421985b90736 0x10e42c886370abe 0x28b43c48922888b 0x115646787910a5a) (w 0x236c3c885911505 0x117e2af8637119e 0x18dc2c88a1d1635 0x77c523892e8923)))))) (q (q (q (q (q (w 0x175442585ac8bab 0x641cb84ed0c6a 0x640d5803e8bb7 0xd3c1e58108807f) (w 0xfe2fc803e8bbf 0x1eb2305c42d1555 0x1eea332c7b90a16 0x172c14280eb0a12)) (q (w 0x204c28588728d0b 0x8e45bd450b807e 0x18d455f80d48d87 0x6dc28340d58032) (w 0x141e285801905fe 0x11bc22d8b111459 0x27dc00c852908fa 0x260c2fb84590be6))) (q (q (w 0x111422d46ef8872 0x17cc4fb86ef07ee 0x11164c185f708b2 0x1e0c31a846f1671) (w 0x11142d480d50032 0x3564c185f30542 0x11163c1846f0e15 0x27bc14281b90cc9)) (q (w 0x16fc2c785890472 0x181c3c28a190b72 0x116431b845b0abe 0x64283852907ee) (w 0x289430346658ba2 0x1bbe31b875f1216 0x1bbc2dc858f0c69 0x116431b845b0abe)))) (q (q (q (w 0x16a4283852907ee 0x6415084450cca 0x14c42fb85f313ee 0x234a06ac0d51306) (w 0x235a150c8cb08be 0x232c46988db08aa 0x17dc00c847d0cf6 0x132c23683ec88ab)) (q (w 0x6455d845508bf 0x19ec22f466581aa 0x35400c86651316 0x1984236893088bf) (w 0x6429480d508be 0x204c284887488bf 0x63c286446d807e 0x2a5c0e8842501a2))) (q (q (w 0xaa452e81e90556 0xd1429b83250532 0x15ec0e08227048a 0x18ec31b86270afe) (w 0x174401f80190a1e 0x1b44515879d134a 0x1d9c3ad875d127a 0x156c342855d0b76)) (q (w 0x1bc052803113c6 0x18dc519809306de 0x54297846d07ae 0x24e24c85cb0b22) (w 0x172c0498a2d0b85 0x12c44fc847d0b56 0x12644c089e7072e 0x3544f8801908be))))) (q (q (q (q (w 0x132c1cd84cf02a6 0x1e8c21740939556 0x24e22f80930882 0x143606a82d71695) (w 0x12c428685db0125 0x35422f839713ce 0x24e00c85290032 0x235c57a85f70541)) (q (w 0x11f425187830a7e 0x21443e42a18032 0x20bc43c87d50d42 0x220443f888510e2) (w 0x1e44c44085807e 0x63a1cbc63b03e2 0x1c3449e800500e2 0x1d142c084270e9e))) (q (q (w 0xe5c435827d044e 0x14b417f8185053e 0x213444987e70f8a 0x18ec46f88e5104a) (w 0x1ac4347818e800b 0x6163e082eb00f2 0x9ec113827f0911 0x16440c2844b04fa)) (q (w 0x18ec31b882111ba 0x286441841858032 0x181c225878504f6 0x1f943e182ff072e) (w 0x6142af84331046 0x6162e880190c6e 0x234c00284310cc5 0x105c1fb85d1030a)))) (q (q (q (w 0x1600c840f0826 0x9ec113827f146d 0x157c2bc844b04fa 0x1fac47687c90a5a) (w 0x18dc00288e911c6 0x103c209841707ee 0x5401a80850032 0x1607c803f025a)) (q (w 0x52c0eb815b1085 0x9ec225414b8242 0x63c358807904fe 0x1d3c515893d0eb6) (w 0x239c08d87c7137e 0xd4475882711de 0x36c0a5812d000a 0xfa41f3847b01f2))) (q (q (w 0x133c26581530736 0xfc31d863713e2 0xa842298413082e 0x24c2fb83f7081e) (w 0x1242002c0d50032 0x1e4446788cb0abe 0x198c46988db11ae 0x17dc002841f0852)) (q (w 0x35400c809307ee 0x10a429f8662800b 0x46e207893115ea 0x24c08d85f30009) (w 0x16b2002c01901aa 0x6dc31a871d180a 0x2b64584811b807e 0x198c214840f0826))))))))) (q (q (q (q (q (q (q (q (w 0x6404980051316 0x5f44f1400581aa 0x1ac42dc86850aba 0x4b62e585910c6e) (w 0x24a0a5c5d11301 0x11420adc0190a4e 0xc941548a0b057e 0x1d6c515857f044e)) (q (w 0xe6c1f385ab025a 0xfc4f884cb1556 0x279c331841707ee 0x172c24c85910a5e) (w 0x35400c8093000a 0xf9c12e85aa82fb 0xebc12e418586de 0xc940ed82a8831f))) (q (q (w 0x99c2ad822717fe 0x278c03780310d0a 0xfc31d896107ea 0x1cba150c019082e) (w 0x28ac150839b0992 0x4b43b3875b0cce 0x5f421581850b56 0x279c331841707ee)) (q (w 0x172c24c85910a5e 0x140c780190126 0x2c4c248412d81aa 0x172c1fb855f0866) (w 0x27e40a589810126 0x4b20bec0050932 0x26040be85c302b6 0x89c131412d800a)))) (q (q (q (w 0x199c50c82670b7a 0x18ec31b87710ede 0x2944f186850b8e 0x6140e68a7700de) (w 0x172c20b83f7164e 0xb5c07180190126 0x354498841f000a 0x4b45a48aa30a56)) (q (w 0x1406a89f90296 0x1eec28487ac825b 0x5f62f8812c82b7 0x1b9c36c84e50665) (w 0xa6c14381d10d36 0x189c31283430386 0x1e3458d8b750d62 0x1d245158a430eb6))) (q (q (w 0x26fc29c85630ac2 0x164431b852d0866 0xb0c0a780f0830b 0x15742e7861108a2) (w 0x5845558433030a 0xfdc26784cb0736 0x198c21885cb08da 0x19d44c0841702b6)) (q (w 0x4b44f380d50126 0x5f42e184990032 0x7144f140f1800a 0x17320a7c27f0d0a) (w 0x28ac3ce857d14de 0x56e2c886b10eb6 0x60451d85730c21 0x278c1f484c91756))))) (q (q (q (q (w 0x56c13f8685029e 0x19f4296818f0b56 0x170c078841f0856 0x104c1fb849902fa) (w 0x260420b86630b96 0x279c06a80930cea 0x3c600c812d000a 0x4b4078893b1691)) (q (w 0x46a078c0d5000a 0x6404980f1081e 0x2d5c319411b81aa 0x144f386630236) (w 0x6407880d50126 0x144f380f11612 0x3540498413081e 0x14243ed40058032))) (q (q (w 0x6417f81b70f9a 0x28ac2bd409388da 0x3c634f854881ab 0x141c08dc5f313ed) (w 0x53e0dc8b78825b 0x116422d8ad11649 0x135c31b85d10bee 0x1421c84ed0b52)) (q (w 0x56e096811b0032 0x18ec0f8814f04d5 0x89c361850b0032 0x2694312858f0b12) (w 0x181c3c3877f0cce 0x17dc22c845b0abe 0x18ec31b85d10a62 0x56c27685a909ae)))) (q (q (q (w 0x46c00c8005025a 0x4b629180188237 0xfc0428a9f132d 0x6dc03540858bfe) (w 0x11ec017808505fe 0xfcc1cd84c3075e 0x13a41aa836307da 0x13ac2768af50bee)) (q (w 0x1f82035c5310032 0x53e17f8085836e 0xfc096806b10f6 0x1ae08d8019000a) (w 0x128c25088d706a9 0x2a41e48044825b 0xbc37f81170372 0xfcc26183af08f6))) (q (q (w 0x235c1aa836307da 0x1ac09685f30bee 0x6400284e909d6 0xfb2035c2f50236) (w 0x2a8c57a847108aa 0x13ac27684a30bee 0x45e002811b0032 0x233c1ca8a911649)) (q (w 0x78446988db11ae 0xcf2096c1e303ba 0xe620adc28f0446 0x114147815b15b6) (w 0xd5400c81b90152 0x18dc26b84ed025a 0x1400c84e909d6 0xfb41d783f3005e)))))) (q (q (q (q (q (w 0x74c2b88398808b 0x11423d8a9f029a 0xebc1f9847b005e 0xd541b183ed0986) (w 0x14c457a812d09d2 0x18dc26b84ed00d6 0x45c08d85f30bee 0x1494002801909d6)) (q (w 0x24c022c0050032 0x156c14c841080d7 0x1ac303855d065a 0x28ac485857f044e) (w 0x1e643c687930da2 0x131c2e585910c4a 0xfb429784990736 0x17f40a583650cc2))) (q (q (w 0xfc31d863713f2 0x13b44c0846d09ae 0x279c1aa8983039e 0x6400284e909d6) (w 0x2c041f6406b808a 0x26fc2e4839b059e 0x1e3447d8a2b0f3a 0x164429686370c4a)) (q (w 0x1d6c54985ba8127 0xfb41cd89bf1456 0x173c308855d071a 0x14b431b82f50126) (w 0x261c2d540938b22 0x2a60228983031e 0x1d3c14c80f11065 0x131c4df8327036e)))) (q (q (q (w 0xd9c05481178736 0x24c296803f0c76 0x172c49d8b490932 0x1ac25885f10b86) (w 0x73c27484eb06aa 0x64276898113ce 0x135c022898308da 0x45c1f640a9800a)) (q (w 0x126429680930152 0x17c42e185cb1692 0x18ec03584b11276 0x260423684d7007e) (w 0xd544c181cf09da 0x1427484eb13ce 0xfba002c0450032 0x164410640198986))) (q (q (w 0x166158004807f 0x682022c1d503ed 0x734022406b96da 0x58c0b386ec808b) (w 0x2a611b88468127 0x4a408bc0a30341 0x4b61e885868237 0x23b20a5c0051231)) (q (w 0x23aa0a6c6450c7e 0x1f220adc63f0c82 0x4a4561417d80f6 0x1f4533851a8303) (w 0x1ada0c2c00507fe 0xb820e1c00503e2 0x20920e2c2fd03da 0x53447741d597a6))))) (q (q (q (q (w 0x7de56b88c2829b 0x83600286cf0325 0x88e40b83fd1049 0x98e45386451149) (w 0xa1e473864511c9 0xa8641386451049 0xb0e470864511bd 0x53216bc4a109f5)) (q (w 0x21c0e1414d82b6 0x1f040f887b486cb 0x228c39f857c86cf 0x7dc463438d9152) (w 0x5ce13f817283ef 0xe5646f81f11101 0x237c44083651049 0x1e5c1e688c686cb))) (q (q (w 0xe66246800e872f 0xf2600289131135 0xf365e083471809 0x2c3a011c023114d) (w 0x140c943d1800a 0x65e00281968327 0x14721f3c00508c9 0x1428c43e9800a)) (q (w 0x656002819487db 0x146a207c00512a1 0x1428b4411800a 0x105e00284688827) (w 0x119a213c00508d5 0x141f0442b800a 0xf8e00283e287c3 0xf921efc00507bd)))) (q (q (q (w 0x1450a43e5800a 0x10ce0028a128863 0x25c221cc005123d 0x1455a444b800a) (w 0x11560028ab688a3 0x1a8a22cc0051239 0x143d0445b800a 0x11960028a8488bf)) (q (w 0x18f2233c0051291 0x145734469800a 0x6002800088d7 0x2482236c0050c39) (w 0x145674489800a 0x1266002892a8923 0x1c0a1b0c00506c1 0x145ed44c3800a))) (q (q (w 0x141e00289a889d3 0x29f2284c0051259 0x143cf450b800a 0x15e00280568a1b) (w 0x1ec20a2c0050289 0x142ee4517800a 0x5c600281708a33 0x137a28dc0050d79)) (q (w 0x1434044df800a 0x1496002894a8a3b 0x1e3a2a4c005120d 0x140864571800a) (w 0x15e600288d4821b 0x297a2d4c0051461 0x142f245ab800a 0x170e0028ade8b73))))))) (q (q (q (q (q (q (w 0x2a822e5c0051665 0x1430045db800a 0x4e00280128bbb 0x263a2f2c0051641) (w 0x143574601800a 0x16002830e8c3b 0x1802187c1f10865 0x105a300c6390202)) (q (w 0x3c440946258e2e 0xc410240f1828e 0xc6c18b8b8e8063 0x21d418788b08c6f) (w 0x6343dd430f9032 0x2c32089ba831b 0x2c2a31dc31b062e 0xcf231ec33d062e))) (q (q (w 0x77c585463b8c76 0xcf44dc86368cc3 0x18ee31e82310c76 0x18f418b82311365) (w 0x4ba332c33d17d6 0x2fac31e83171372 0x1ec0cb412f867a 0x31403880c08ceb)) (q (w 0x1ddc3bc865b152a 0x17341ea8421084a 0x1a5400a86510ce6 0x25bc4b582fb0d22) (w 0x18e40a9816f0c46 0x1c646c889710aa 0x1de41cd86a507a9 0x25bc45485e90836)))) (q (q (q (w 0x5459a86910cea 0xca44b5822704de 0xa641528071074a 0x225c42a827f0c72) (w 0x30ea038c2ab110a 0x16c42a6835707ea 0x1acc2c0857d0736 0x25bc3488693023a)) (q (w 0xc940a9822704de 0x18e42968071064e 0x8e4074407191c6 0x20a445c807111d2) (w 0x23b440587eb0f92 0x3c40dc81b11376 0xa3c14681b70356 0x178c07d8b0a80e3))) (q (q (w 0x17fc03889b9125e 0x24ec31d828f051a 0x185428840718be2 0x1a2432885c90c2e) (w 0x14b417d8691002a 0x2394311896f0396 0x3a414c815302de 0x18e41928a990652)) (q (w 0x2344449884d0c26 0x94c3a740c58c82 0x7442c083310b32 0x106c32c8a950736) (w 0x2294025815505f6 0x19d44b7819705ba 0x2cd400a86910d92 0xa6415283210396))))) (q (q (q (q (w 0x2344449884d0c72 0x94e11382ab0c82 0x14440f682fb0419 0x4742be86190c36) (w 0x2bb434880150d12 0xc9c0a9816d12de 0x8dc472852d04a6 0x314113826f0472)) (q (w 0x1f1445a800b11be 0x224c46888810fce 0x19044268807104a 0x18e449d85f100e2) (w 0x6ac07881b90362 0xa3c146827f036e 0x125455340718c76 0xf0c2de40c5891e))) (q (q (w 0x100c390875b0822 0x30e20680c284a7 0x65a1e1c9d907c5 0xf8e03c83d58ada) (w 0x100e47e872107d1 0x1b9220dc61d07fa 0x1042069c43501a6 0x24f422d442193a6)) (q (w 0x5e414288f88adb 0x92c32e45b18312 0x12615380488c2b 0x31e230bc16d1789) (w 0x12f455f4619846e 0x10444e985c2897b 0x308a30dc63907fe 0x14b4473461d83fe)))) (q (q (q (w 0x18ee5a0842e8c47 0x19d233ec39b14e1 0xf0e31c807b0786 0x972340c27d0001) (w 0xf0a342c23f00c6 0x13b44c543c38202 0xf0e1ad83c28d1f 0x11aa34dc0790329)) (q (w 0x52c3ad469f82a6 0x122c080842a8d47 0x1abe38b84268d4b 0x1aa35bc10f08d5) (w 0x2e5a035c23f1322 0xcf235ec231051a 0x1d2c23446c3862e 0x19040a58aac8d93))) (q (q (w 0xc413b46cf8b22 0x1b44532403184f2 0x18d445c46d98cce 0x16f426b84e10b1e) (w 0x1b6439687670822 0x69c3dd8285081a 0x68c0d087fb01f2 0x1c8236cc64902d6)) (q (w 0x2efc36c46e58296 0x1bc42f887503e2 0x259c14f82e28db3 0x41c0aa850b0d26) (w 0x1bc6368845a8ddf 0xb8c14c8b5d02e1 0x147c0e882810de2 0x22b417b82fb0dde)))))) (q (q (q (q (q (w 0x1fec0f888891072 0xbee0d987db035e 0x12a419e81730651 0x83417081530d9a) (w 0x6340d980f105f6 0x2efc32486d91032 0x5ce42f887503e2 0x217c0dc81ab0319)) (q (w 0xeca0b9c1731156 0x2064187819502ae 0x83643a88891072 0x192440c80f10861) (w 0x6e445581a70366 0x10a17dc173177e 0x30c35d8215070e 0x9a435c893f081a))) (q (q (w 0x6dc4554043850a 0x10e32480428a3f 0x1a5c106866d0a3e 0x2efc0f882690d72) (w 0xc3c07f810b01e2 0xbec3dd828502e6 0x206443a854710be 0x151c18780f1087e)) (q (w 0x217c17d87bb050a 0x19bc553420d82e6 0xe1c09f843b0086 0x103c35d8411002e) (w 0x192420682530186 0x222445681ab1156 0x243c35c8963127e 0x7c43dd828504d2)))) (q (q (q (w 0x10ec4a3401790be 0x10440608215070e 0x30c20786bb0b7a 0x24fc324840d04a6) (w 0x243c3ad86b912c6 0xab45fc828504d2 0x83400b82e105c6 0xa1413486b512ce)) (q (w 0x7c40b982fb0f76 0x21d44448839115a 0x13a200bc85f177e 0x10e45b8ba10b1e) (w 0x1f6c13f87d10be2 0x69c0d2833d0f76 0x6ac45580171162 0x69c1d887ba802f))) (q (q (w 0x2efc0d580171172 0x364315840e802f 0x6dc4b182a91156 0x3e407886b9064e) (w 0xf542d8821f02a6 0x2c2c11387550af2 0x634142833d0fa2 0x217c5df88af0f76)) (q (w 0x2262061c0171032 0xf543b680870292 0xca419382270582 0x32406389b30d3e) (w 0xcf413f82950526 0x3660dc88ab0c92 0x123c04185e903d5 0x11ac283813f8702))))) (q (q (q (q (w 0x22e427085db0862 0x3c432487fb01b2 0x6cc45581af0fb6 0x20e445680c30372) (w 0x206442f8bbf1112 0x3941544017802e 0x36620684108187 0x2d20b9c36f12bd)) (q (w 0x2efc1ea81eb844e 0xa140c4818d002e 0x2d20c6c85f0f76 0xc7418a89bd173e) (w 0x17f44c38172841b 0x63c34283ad14ee 0x217c03780871132 0x22dc51c86450862))) (q (q (w 0x3c400b80b5177e 0x4fc21c41738312 0x1924218846b0a0e 0x6e426b87fb1156) (w 0xc5c41f8635035e 0x3c40c681730636 0x222441c88ad0fb6 0x62442f8bbf115e)) (q (w 0x5c1068017016a 0x83400b413f8c26 0x163c2d341738c26 0x6ac455804309d2) (w 0x5c45b81a70f76 0x20645aa81730fb6 0x2d2021c85f027e 0x135c283417384aa)))) (q (q (q (w 0x95c31e418d8c6a 0x22ac324840d031a 0x69c3dd81730356 0x10c18d83171366) (w 0x5c5df813f1032 0x1eec0d980f08087 0x1b441428b5505c2 0x2efc43a845b02e2)) (q (w 0x190400b82f510be 0xdca09fc0431172 0x2d400b4173862a 0x6dc0d98190831b) (w 0x10c45c8bbf035a 0x16c40d588188323 0xbd4225806d0956 0x116c3338191002e))) (q (q (w 0x22e4320885f177e 0x2d411388570086 0x5c42f887503e2 0x89c0c64017827e) (w 0x7fc3414017802e 0x6b40d180f08087 0xea40d987ba80db 0x3642a885bc827f)) (q (w 0xa443dd818d881a 0x8c44db833d04fe 0x22ac09f88b9064a 0x1fec53580f1036e) (w 0xb6c170829900da 0x117c4b3801710ea 0x119c4b184691432 0x103c30188b680db)))))))) (q (q (q (q (q (q (w 0x26cc3dd85e3081a 0x2f0413f828f0522 0x64617a8c13067a 0x9fc1488aef0d61) (w 0x22cc0c888b9067a 0x1654171419185ea 0x1f6c40c80f10a16 0x22ac43a81b70356)) (q (w 0x1a5c4b1806d0322 0x11a423389671432 0x22da036c01708be 0x192432288ab00e2) (w 0xb045354191802e 0x83619b88191782 0x1384358872901b1 0xa344d9820d1172))) (q (q (w 0x1fec459827f051e 0x69c3dd840d0346 0xcdc40c81ab1156 0x26cc11880b4841b) (w 0x2c9445b8447062e 0x138406c8723134a 0x85600b833d0322 0x22dc1e685cf016d)) (q (w 0xbd410a88b90cca 0x68c3fd88b3067a 0x69c3dd81a50fb6 0xcdc40c81ab1156) (w 0x21d400b8191041a 0x1b60c8806d016f 0x2062033c0671545 0x1bc5d1893d032a)))) (q (q (q (w 0x155c2e489410ee2 0x2a642a3852b0e7a 0xc9414c87a502a6 0x83635e823916ee) (w 0x6640cd861d04f9 0x2a8c1068003042b 0x2c2c3d286bd16ee 0x83600b806d0472)) (q (w 0x85619b82151031 0x59c0cd828b04f9 0x7fc0b7895e843f 0x8e43d28a991282) (w 0x1c8406c88aa8517 0x1bc0ca88fd09da 0xa2c40c84d702a6 0x1eec54c8215043e))) (q (q (w 0x8e43d28b970522 0x87e20e8972842b 0x85455184c70b19 0xc94585820d154a) (w 0x1b411c81910f4a 0x2262036c01710ea 0x64419b8683158a 0x54c02c881912be)) (q (w 0x1e9454c87bb1746 0x9dc14782911366 0x21d411c89410d7a 0x83603681e7002e) (w 0x21d419b81911589 0x24434187bb1132 0x5c19080e112be 0x54c02c806d03ce))))) (q (q (q (q (w 0x191423542159032 0x18dc0b988b701e2 0xc94118826f067a 0x54c00b88af042a) (w 0x5ce43a8819066e 0x18d413e8b591711 0x1ec06c889909ae 0x4fc45c81b30f76)) (q (w 0x6b43fd81b71156 0x1c8434b80f1032a 0x6440a5846708d6 0x21d440c833702e6) (w 0x83403681e7002e 0x3ea036c16b02a6 0x2f041608097088e 0x135c266413f8462))) (q (q (w 0x17c445b8b2514ba 0x15fc296839b1162 0x4fc45c85910afa 0x117c3c6874b1486) (w 0x89c0c8814b08d2 0x1b419383290532 0x2dc4598017115e 0x178c5e04017841a)) (q (w 0x169c5d0406d83be 0x8c431b833c816f 0x64617f845882e7 0x8062ad820107e5) (w 0x17a200bc0171169 0x8360ca81970216 0x85619386e30649 0x209a145c1ab01e1)))) (q (q (q (w 0x1914440429393aa 0x120c55342fb9106 0xd4561430f88fe 0x1f441b9c9410a96) (w 0xaa4513833d068e 0xe0619380dd16e6 0xe04031815d16d9 0x6940d3819d0652)) (q (w 0xa645ba887e80c7 0x1a841948327047a 0x2db42fb85f310fa 0x1ac10f8a5482bb) (w 0x21ca035c74703be 0xdcc1d68859030a 0xe6c27f834b00d6 0x107c26a874714f6))) (q (q (w 0x60423c80170856 0x67407c80dd0552 0x57438881a70f6a 0x1afc2e587210f3a) (w 0x21dc27086430faa 0x22140d187f50356 0xca419381a500c6 0x1ae2b6819480c7)) (q (w 0x4a409283a5132d 0x57603189a681bb 0x61632184e10a0d 0x110a0aec16b02b9) (w 0x14420cec009000e 0x1894233421f89ae 0x22021c3c35b0703 0x5ac5a243a98c92)))))) (q (q (q (q (w 0xf7c53c839b00de 0xec61ad845313a2 0x21dc35f81a50fa9 0x5ac3d2443f8356) (w 0x2a9c2e9836088b3 0xe842ad865b0aba 0xd5c1ac8273073a 0x1bc1f3832d0b86)) (q (w 0x32c5a0841f01ca 0x21fc221852f14aa 0xe940a5807708b2 0x20bc438887902d6) (w 0x220c38889d108a6 0x1c841d8887d0be2 0xea41ff843f07d2 0x57443981ab10ee))) (q (q (w 0x4a44e140779862 0x32e0508077002e 0xd6626b842d14f5 0x27442e1839b106d) (w 0x1ed41ac84110e42 0x684037873b012a 0x268c1d280dd132e 0x96c03b80170196)) (q (w 0x21dc1d4815d10e6 0x174428640778356 0xfa433987268197 0x13b40a640c18182) (w 0x3742fa807081bb 0x57646986f906c6 0x54c1d3895d06a9 0x11c445a435991a6)))) (q (q (q (w 0x11f41c583590c02 0xfcc1ab815d0a52 0x1ec43588a507e2 0x6dc3e287e700f2) (w 0xfdc0d588250372 0x93c10f415d80de 0xedc2c785d70c6a 0x239429685810afa)) (q (w 0x7cc0f8886b0472 0xb840e2822702a6 0x4744b38325064e 0xa6c34886930d12) (w 0x3fc08681970532 0x2344426889305fe 0xf2c1d685ac821b 0x14a431a88a50baa))) (q (w 0x2534276835b0996 0x22d44c6848b083e 0x22041fb88eb0bf6 0x23ac0a6815b021a) (w 0x18e40ae8825100e 0x6dc0dc87c50fce 0x86c1ab0362 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(1,138550680207423),(2,61056436064227560388222998),(5,98967590600816),(7,33853022344527157685223464),(8,11437746971725126746134),(9,16644497536),(11,14362787926),(12,8154411254464099434638),(16,10847144907794660253719),(17,1135043459364593742),(19,170161290326065381124458857642632738480145),(24,8486322025807343861928),(28,10603716638),(30,12349464721),(31,579393721486876025016562384936),(32,76169927396920719559073873),(33,1040445325121503367),(34,1135036308512653446),(36,100616723685523),(43,563016480049315900),(45,833265998299873343),(46,9335169523212338233488),(48,123709822804049),(49,819742553691840566),(50,74961665921321318558793817),(51,129207851409577),(53,576494839244472334),(54,139104932937909),(56,9187491976283474485377),(59,100067303481398),(66,15369773080),(70,7637771781922016583734),(73,87421577379952),(75,1139547060871528620),(84,8486322025255373201542),(86,1117015867252408409),(87,139103925903541),(88,139103322128586),(89,11946811565),(90,12416630954),(91,139104865845433),(92,1139547060871569580),(93,10335526995),(94,12282314899),(95,2810206990353453234079735559823031657971564569),(96,316941969755170276464153182220),(97,116010692018355),(98,123314123386405014953541657),(101,4722929499350768517182),(105,16617236416925606785221221818539524102),(106,1860046026913366090),(108,12987084350772745043985),(110,136354543149185),(113,14765605011),(115,14351864145614343323654),(116,1135036313881682090),(117,711647909250457630),(118,1139547060871528625),(119,10183021592041931055122),(120,963870386419859479),(122,123709554401361),(123,8486466158039661658246),(125,1026919682631098536),(126,16980385901),(129,927840490828922958),(132,120960642089162),(134,9150598441402112991313),(136,8486430115490425069607),(137,87421443268750),(139,932332544376094855),(140,4169432588352093806640),(141,968387730009702535),(142,3416427),(145,7895994680354098307206),(147,9335169524312453841067),(149,118209916428351),(150,1058470171273437386),(151,1139547607137648815),(152,963870386419859607),(154,13577312604388663763017),(157,125356406571176),(158,8634004069736349122698),(159,9335106468966177300651),(160,963853886832238615),(161,1008905284121591904),(162,544988887132012606),(163,963870386016215063),(164,129206576603278),(165,27717009470),(166,16913465473),(167,1031448017846607927),(172,1035926881885814886),(174,1013380842175209487),(175,15200693644017212915800),(178,932341340804661395),(180,113810125013131),(184,4722645732437975711782),(185,1121521663353413803),(186,13356433585953380851754),(187,8265069139324829949967),(188,10603716655),(190,9297807599670978142223),(192,968372336846889098),(194,563003285104476189),(195,61149599552725714812497535337176506416),(198,911230263720794993871383035921),(199,14362992779),(200,38690090862199910749888537),(201,1288063580369010710),(202,1288063580369010702),(203,1288063580368977934),(206,1053959974374555783),(222,80273610948643),(225,38689426536200734379425806),(227,122408351372412926619615298),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,1026944424931369167),(232,14905419600110310195234),(233,92918531571846),(234,1053929182612791326),(235,99515601338502),(242,194620672491619),(244,11437526291494759424041),(245,12416630827),(247,932332543839166510),(250,123617129618052973334986786),(251,1135035763991093344),(252,123315045737123898500644930),(256,574474002033364376239985836209),(257,129207784300683),(258,1035927981128999046),(259,1585333595798102089),(260,932356183070220359),(262,8296213649545568108534862725750798),(263,34714767393885933500583382057903757640672481845282),(266,128654807253164),(269,128104850071694),(273,927828391167139870),(278,19948973322278186973741062),(279,1342130966025822218),(285,1116977929001156728),(287,1053937981860438154),(288,1135036313881927827),(292,936862535436583047),(297,15200693639617891115056),(300,1067450430144184464),(302,14362951819),(305,136353267327054),(306,109415461452963107158966287),(321,1392799),(323,136355146375274),(324,9298167937122211668057),(325,1013427576117592087),(329,1135043456143466526),(336,136350046101534),(340,100067639189650),(344,112443752373287389384835154),(347,1914089222441812010),(348,129207381909651),(349,1072091135083769661873400815641),(353,136354877939814),(358,100617059254406),(360,138553498910766),(362,129206576603271),(363,9335079445721964552407),(367,116009685147786),(370,10402971760),(373,1035907085977919535),(374,129206710821018),(381,136351656714294),(384,932341340804096075),(386,247605237042488134778759692312),(391,123314123386405015691821122),(392,1116980129165262968),(401,1661884893925785638),(419,139104597393585),(431,12027664488512367419398),(434,4665404866771476821635246259036202),(435,8486322008206566809616),(441,8670757929250809036938),(442,8486466158589753508040),(443,1035951623716331725),(447,1026921332368310440),(448,4722762847470307754006),(451,38689426653311919024750614),(452,1026934528051200142),(454,109417084888092659004588074),(455,7416487435122425118868),(456,8265118739953760731278),(458,1035927977369919527),(459,16913268865),(460,2454448889930387034892230185025576),(463,1302571),(465,1486230763086635018),(466,11745312907),(469,1135036313881985229),(473,117570471175457090184601610),(479,4237315833064222388369022851401518292576829506),(480,8412728728488490205391),(481,319419663185576987853664231441),(482,126034501605920164077453324),(484,614087780985245627645176692792),(486,9335169528160744554648),(487,8670996649171406602394),(488,38690090862204860565749816),(490,18740121303150102636052494),(495,1504246261309063238),(496,1504246261309063182),(497,18740121303150102636052497),(498,1504245711217672206),(500,1585337444088873040),(502,1585337444088905816),(513,1292603468309790800),(517,30225912736189258144243752),(519,1585329197751664657),(520,1585337444088905808),(521,12987084341976316444752),(522,9150593952648576835612),(523,1540279456911376406),(524,1013427028308377744),(525,2596428233035990418637564311494678),(528,1508776250423607376),(531,1540278906820018198),(533,1540279456911474710),(536,576494839244439566),(537,1771099121151404851214),(539,9335169495721728966829),(540,576514084792107070),(542,13872496542763753201720),(545,8634040110076361064586),(546,1058471271858905303),(547,16711540905),(549,563016479780880440),(552,4722645736836559159318),(554,38690090731581227435180057),(555,9335110972568891982024),(556,15772016799),(557,28992077886),(558,12416393279),(559,28186771518),(560,1392667),(561,9298167931629888307354),(562,27918336062),(563,28723642430),(564,28455206974),(565,576494839244472342),(566,4169450602750334599185),(572,896316391606640786),(576,2028456387020017684960776139390982),(580,576514084523606078),(584,4612194984016132833342),(588,4722848424659320815654),(590,1121521666105204940),(591,1026940026482163865),(595,1121521666105114777),(596,3481903),(598,2535581007851665260734022372622370),(599,139103993348301),(600,1121521666642092236),(601,1522263958689046551),(603,139104865837229),(605,1117015867454570648),(606,614089896642359503180113969304),(607,6715425585332479049791),(609,4464634536726706651192),(610,16980287642),(621,123314123386407213708361757),(623,255041945181199821217651351566),(627,247617025508219547944967749660),(632,1040445877024710791),(633,67133518578305132504567109716080394274),(635,1135036313882042570),(637,1139536065151606984),(640,14832722090),(641,14020088509751603503133),(642,10551974489564368805902),(643,576514084792041534),(644,4464634545523806371902),(645,1288059732078313497),(646,4722929496601989447742),(649,100067638984850),(651,4612194984014522073136),(652,4722848424659589251114),(653,4722830383871055749134),(654,4722722301327148498961),(658,871584748658467005222938746972),(663,1917155),(664,1859799),(665,136355885244595),(676,106394622638973022024507484),(677,129204563075226),(684,19948530537361227068293126),(691,13208413748962376736809),(695,1135043456143368222),(696,130872049792955087795208206),(697,128108541313192),(698,136355079848104),(700,18740121303150102636085262),(709,702640713217220636),(713,1666400588180938805),(714,417819),(719,1103507265045233832),(720,7637740263871517638790),(721,13429788193594314162220),(724,9298275967435759140920),(725,38690238436166247341850686),(726,130307833036972),(727,138554371571884),(728,11142342353119804121105),(732,18740084387141758056841230),(736,1139531666366816402),(737,12322861933837510909966),(741,12987084357369814777885),(746,1139547060267851949),(747,307042983687456028022492430370),(749,4722929486155286560797),(750,188030850195478),(751,130306893594829),(754,4722875442959758254142),(756,123615100178952994481725446),(757,113259362132049),(758,136355885252788),(759,138554908508340),(773,14765711507),(774,1139547607338950827),(775,138546586230896),(778,123616354679158742884614178),(779,1053955572636999818),(780,11946811531),(781,29319845682389376764616718),(782,8523183983808495141006),(784,1040445325188653191),(785,1117021358502240355),(791,16980295837),(795,9187505471139035340972),(797,963886882651103374),(805,3187027),(806,13577871088677286715472),(807,14499438098204019736582),(808,3416435),(809,14647012050793696149510),(810,14315123789751604543522),(811,14020088508102268911676),(812,14942159955973048975366),(813,15089733908562725388294),(814,15089887040847405711394),(815,932336942758183047),(816,12215230634),(817,1026944424327389391),(819,3547439),(820,4807354490248677042680364276244494),(821,134702389682331),(826,10551893428619366809617),(827,9298275989428407902297),(829,8412728726839155613899),(830,14765252683),(831,4722803379867558158358),(832,765703205648056366),(833,932341341542989959),(834,1053959972227219627),(837,7600878300365559554063),(838,3547421),(839,16980418785),(843,3514655),(844,2535600816102142132265419658395682),(845,10551816859179364335633),(846,36574286196933771584536624),(847,698128315147608086),(848,1116992771535577142),(849,24764219454),(850,12618117929806504124441),(852,30225064158939170161885194),(854,61479147827040502342054075154961858594),(855,1932092074401251350),(856,13577366650333239574576),(857,3449191),(859,4722758330125778149402),(861,2596428235151315378489095767769102),(862,1433773),(863,819708464468508697),(864,113808983597127),(865,16711590064),(866,14647165200672710262850),(867,932356186829086879),(868,24361566270),(869,100617462071440),(871,4612208498113751007292),(872,3547447),(874,16980476129),(875,3350841),(877,1666400589724794962),(878,15772016797),(879,3350845),(880,80273610948675),(882,23690477630),(883,14942313105852063088706),(884,711649014735487006),(885,1035908187906162790),(886,80273610948720),(892,125359426871496),(894,16617053857906804222867422093791944710),(895,1116972981198831736),(898,3481935),(899,3514703),(900,10589007621191241433136),(903,1053922586415644778),(904,3383639),(905,3449175),(906,891791900586811473),(907,3514711),(908,130305953980587),(910,130307833077937),(911,1288077325875011610),(916,3023201),(917,29319845722928921511976982),(922,12349448363),(924,118209245438111),(929,788216806745391134),(931,14094540954),(933,3481963),(939,13208350699117684908079),(940,4722762847470307696671),(945,1392797),(946,8634085150470546735193),(949,1053943479552794762),(950,139104597393589),(954,93696067932079866765565974),(960,819754099503513663),(961,1026944424662982860),(974,3383667),(977,1728659),(978,15772016794),(1000,99517682008208),(1016,100067236323391),(1046,153521189446297461233054695446),(1055,1067478468093370536),(1059,8486322025257252274310),(1064,8670987639219748421766),(1065,7895909108658951888924),(1067,8053899350),(1145,12322934001327489499206),(1146,10335936651),(1147,113813011112078),(1150,3383583),(1151,113643749973274491781316633),(1153,9150621011629736509529),(1154,990909579994415250),(1156,6420237140058287759494),(1157,3449209),(1159,3383599),(1160,9150512885652569923662),(1165,12618009843415447429145),(1170,1035907085978312785),(1171,711647912471961630),(1172,3481959),(1175,16980541665),(1177,6715263390866586460175),(1178,6715398548333900587023),(1179,8412692695292820635790),(1180,113643749955257346237980728),(1181,2040035),(1182,3547423),(1184,129204361674894),(1185,91277699689437103546294314),(1186,1261611),(1190,26599578080276728162492430),(1191,1058439931279818782),(1196,9298275991627162722397),(1197,819750799357239312),(1201,3514721),(1202,9298086840441269624910),(1203,3449143),(1204,127243906905758974366392342),(1206,1008886590141939808),(1211,14094516383),(1213,7600842265527267221642),(1214,1053963273178300620),(1215,9298122867041077305433),(1218,3383607),(1219,1654931),(1222,36573216146140614382264334),(1226,8486186877131357364311),(1227,819735405792378934),(1228,113652604392412726822567977),(1229,1135035762783133774),(1231,139103523545288),(1232,9150593984536427307062),(1234,3416445),(1235,932341340804694166),(1238,1630361895893024810),(1240,932341891634348177),(1241,963869287847886934),(1242,14315123807345938333762),(1243,139100637462681),(1244,2072805),(1245,1135006073687965820),(1247,13356005721448725102666),(1249,10671538318),(1251,38689205292383034577305622),(1252,129204428857510),(1253,96217938968715),(1254,9150512881256066572303),(1255,13577348635934797389872),(1256,3383631),(1259,36572035410387666129330190),(1262,16644833409),(1263,1117015865105063990),(1264,138548666703896),(1266,129207784136843),(1268,932332544376094859),(1269,968388282986668167),(1270,9150593986187239162008),(1273,13208413754460270542886),(1274,9297861628024039546959),(1277,139102986543277),(1278,927821796849270862),(1279,1026944424662892697),(1280,76472970774312289354465422),(1281,1053929181136314398),(1282,1053965465020031072),(1283,129758144512175),(1285,16443154602),(1286,15772000410),(1287,96768768598155),(1288,12281905238),(1291,12282405034),(1292,3481969),(1293,932341339932188702),(1297,123159598211216),(1299,134702389682322),(1303,9150593954294085918775),(1305,1040445877024571527),(1306,1261619),(1308,1116994424628682904),(1310,1053939631262097546),(1311,14430060691),(1313,3449203),(1314,113813212414094),(1315,136355885293748),(1319,5829855740959857762334),(1321,936862532081139847),(1322,1053957775351300234),(1323,510085402036187522577743298694),(1324,1392691),(1325,1711436585998450748),(1326,1666400589724663858),(1328,139104932823221),(1333,1458335),(1334,15975159617400802197518),(1336,14765605023),(1337,968387732895285383),(1341,14765670559),(1344,1035927977034801206),(1347,7969961825376129998998),(1348,113812742193233),(1349,14362951839),(1350,12416622746),(1351,1139536064144818376),(1353,1507377),(1355,2170465435547780508135207559380998),(1356,1392787),(1357,13208332681418425950255),(1358,203419986853986),(1361,1884387),(1362,139102986346675),(1363,15052993570294320398402),(1364,16979501149),(1365,14765670547),(1367,100067236364351),(1368,896344759033901351275193958474),(1369,136355885252787),(1372,114363102478471),(1374,30225396227355194209665034),(1375,130307229155533),(1376,95667914006583),(1377,98416425255046),(1379,13208413754460270772294),(1382,11437373169657520209951),(1386,100617462079655),(1389,15637807273),(1390,100949475365906288218857546),(1392,9298276004824792498293),(1393,111834936590387714158624818),(1394,10551893428619366842385),(1396,100949106403997718168084494),(1398,788210208669253766),(1400,12349448346),(1401,968389930576674995),(1402,1135036313881927884),(1403,824252750724522122),(1404,1288077325875011598),(1405,13652112894997371207764),(1406,792729753094414482),(1407,111225787599529900205940815),(1411,129207784562858),(1413,12215287978),(1414,14764564507),(1418,114852675792886373922201692),(1420,101166815207591),(1426,14020088512500718198876),(1429,14832722098),(1430,1458333),(1431,1585329197751697487),(1436,15906521293),(1437,129207717511373),(1440,116009148244110),(1441,963870386486960267),(1443,117661301424274),(1446,930969599633468175430514532391),(1447,8486479672687237652682),(1454,1458219),(1456,12322934001327489499150),(1457,14765605021),(1465,101717040644242),(1467,1135036313881641130),(1468,927828394320977935),(1471,111225898279992691517685777),(1474,12617969311018801094687),(1475,13577366650333306880080),(1476,130307833036971),(1477,1026919682966675591),(1478,8412526043962652614802),(1480,100067639156909),(1481,96218744242310),(1482,96768768688283),(1483,11812593834),(1484,8412548564159678480504),(1486,810742502202261534),(1488,139104865845428),(1490,111062688153747),(1491,12416639146),(1492,1008906383766847551),(1495,34156139337730742043402257),(1497,614087780985101512457100656686),(1501,8634004066435935133834),(1503,963870387493060671),(1504,139104597393580),(1505,1135002774279807031),(1508,129207784521903),(1509,1053969871657287846),(1511,1008906382693105727),(1512,100066162245695),(1519,15385147569556775780426),(1520,139104060473544),(1524,9335061429120203423888),(1525,16711549097),(1533,100066229223478),(1534,9150404799260976144438),(1535,136355079921832),(1536,1859751),(1539,5829855740962542395422),(1543,1117015867252736089),(1545,12349464749),(1549,1121498023584841758),(1550,968361341395034254),(1555,14094123101),(1558,1612347497450889254),(1559,1058471270650429582),(1561,9298086833846011830353),(1568,14094123083),(1570,711630868967972894),(1571,9298276032309361516649),(1575,8265069165717538734161),(1577,936862533691826311),(1579,1026919682966675598),(1581,1116991675178483832),(1584,1062978719844114587),(1585,15772025007),(1586,1237139),(1587,139104597344456),(1593,86871687036958),(1601,1000293334364073782189368819741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2517968 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b44eb858514b1 0x17541e5888102a6 0x14a431a85f9099e 0x263420f84ed0996) (w 0x43446f85f7116a 0x20940ae863907ee 0x23ac0db87e70356 0xc9a086c8c3029a)) (q (w 0x13b431984cf0a66 0x5763e8833c82b7 0x71619783310ca9 0x7f417281fd0599) (w 0x2f658c80bc83e7 0x18e410fc5f50025 0xb365d382f2849f 0xa9c5c682e90679))) (q (q (w 0xb34172c8d30546 0xc4c00542cd83e6 0x2e42d442e98616 0x8c417487e70916) (w 0x23ac45a82cd0472 0xbcc17a85f50bf6 0x7ce0f9824f05ca 0x2cc184830d0015)) (q (w 0x9d2059c1f305ce 0xc944698059171a 0x2e2c13a42cd8652 0xbbc1668ac3005e) (w 0x234c02483250546 0x454091404983e6 0x2bdc01786ed0bf6 0xf0208ac1f3046e)))) (q (q (q (w 0x179c27688a5126e 0x4343e28bc10786 0xa444ee814d0c8e 0xdc3f38c570026) (w 0x237c06d86ed023e 0x17e41788327116a 0x8c447588d30bf6 0x7cc11b8af7104a)) (q (w 0x9ec02481150472 0x1bb206dc049022a 0x8dc06d81fd017a 0x1262fa80490166) (w 0xca2059c6c90b01 0xda42ad40bd847a 0x1ea417f87c681b7 0xd142bd8890821b))) (q (q (w 0xa1428d41158682 0xcdc01c411f80f2 0x5b43d18a548247 0x85c4a041f3801a) (w 0x10ca0fec23904f2 0x2dfc3d642a380f2 0x281445f42cd904a 0x209457f882885cb)) (q (w 0x1ea2173c823102e 0x2ec21542e9890e 0xbbe22f87130872 0x209441481d50b75) (w 0xbc627e89fa83ab 0xc261f985270721 0xd662f58c4f1185 0x10421b0c4870871))))) (q (q (q (q (w 0x11e44d343698e52 0x25dc5a0816b034a 0xe2e05386c70596 0xe20b9c17304f1) (w 0xebc57642798716 0x13fc53d438b814e 0x288c193863b027e 0x314c1b9827d078e)) (q (w 0xe2c00381290cbe 0x6ac0d181a7014e 0xd4420e43738332 0xe2c1b98c53069a) (w 0x270c63281ab034e 0x9e601c8279014e 0x22a44b283690d61 0xa3c146810300da))) (q (q (w 0x1b645188a504fe 0xc5c08182310505 0x18e4036833d088e 0x226c0d385eb0346) (w 0x2502036c4590356 0x1e940cd81990c3a 0xf3401388a88207 0x1fe441a8887113a)) (q (w 0xbfc26185cf114a 0x244416588a70fb2 0x229c17f83c90206 0x1ee40d185eb00da) (w 0x1f640d5889b034e 0x9e01c8279034a 0x246c20f83ad12ed 0x2ecc2fb806d802e)))) (q (q (q (w 0x1fc43e9886d05fe 0xb2c0d58861034e 0x17cc0364103866a 0x36439087110206) (w 0x21ac3f887d30c72 0x6ac43081a70f66 0x29c2036c3350596 0x1b603684d7075a)) (q (w 0x125c5df85f310d9 0x21843f887d3090e 0xe6c06a41038356 0xfb429683f10e42) (w 0x135c433858f0e3a 0x2a942fb81ef0c62 0x77c10a82a50582 0x218431c85f301da))) (q (q (w 0xcf408188690356 0x16c39a40d58256 0x35456082830d0a 0x9c42e806d1786) (w 0x9e01c82cb066a 0x1b6013824f10b1 0x261a06ac76b0651 0x9c1278873075a)) (q (w 0x93c006805b01aa 0x265c03189e881ab 0x9c127887301aa 0x18c0d040d58072) (w 0x9c43980d50146 0xe40b58039049e 0x9c03b803880c7 0x18d2013c24f00c6)))))) (q (q (q (q (q (w 0xfd438e8063898e 0x75c193803718a6 0x9ec3b682370582 0x356632894104fa) (w 0x315a081c09f132d 0x2a9206ac27b01aa 0xc7a0ccc3250a02 0x117431b80af0432)) (q (w 0x2be1368239067a 0x30040cc858d1781 0x2a645cb8b8d0582 0xc35e80af064a) (w 0x9f454c8102815f 0x1c745f041038d06 0x2e220f7c8f707e2 0x7bc26386350796))) (q (q (w 0x9ec62b82c1064e 0x7be35e82391782 0x9bc19e86370171 0x2bc081823903de) (w 0x62400186bd10f6 0x21cc19b833910b2 0x18e410f8027066e 0x2c3228c5a804f)) (q (w 0x40e0dc89dc815f 0x17d410fc9dd043d 0x9bc06a82f2849f 0xdfc62d832515aa) (w 0x1af446b833d051e 0x4c0a680490c8a 0x191446b86bd1732 0x1242fa801304c6)))) (q (q (q (w 0xc3421b80ae8093 0x4c0a681030d96 0xcf402e80ec81ab 0x40c36580d501db) (w 0x1241278013029a 0x2a9415440498bea 0x2e2433085ac81ab 0x2941b68a448207)) (q (w 0xd2c2f08c66849f 0x9e663281a084c7 0x2165c543107d 0x190c2e5406d80da) (w 0xdce19a894286d3 0x98a06cc64901b1 0xf4c2ef426386a6 0xe2e31f88fe86ff))) (q (q (w 0x185a129c64904a5 0x186c0134391801a 0xe862fa8b0a873b 0x16e21d3c3390af1) (w 0x12bc1d543a98672 0xec632383d08757 0xf521dbc33907c5 0x19042d543c18672)) (q (w 0xf2632185da878f 0x34a1e5c6490835 0xcdc10640d38686 0xf461a18480841b) (w 0x4fa0c3c647030d 0xcd40e1413f8472 0x32e31f80ca8387 0xf2a1e9c6490bc9))))) (q (q (q (q (w 0x5e41b243398672 0xd96043800082f3 0x22e21e5c1b91035 0x18fc3f58639017e) (w 0xf5c0dc81ab036e 0x2fe2fd85f90092 0x37610f80dd0025 0xd6c1e180611299)) (q (w 0x2384508807b0c72 0x1fa406e80490bf2 0x4c0d58293036e 0x2fc10f81b90f8e) (w 0x25f2030c21f0026 0x12dc17883250a66 0x1241eb80af0596 0x18d4319821f0026))) (q (q (w 0x2412009c06101ba 0x179c50b87190bf6 0x18d4319804907ae 0x4c18680ec8093) (w 0x1840ad816d0092 0x1f12009c0dd043e 0x4a024c7c70c8a 0x4ea009c21f0372)) (q (w 0x5f441440619372 0x25fc0c28852817f 0x17d400940dd8912 0x122402084388027) (w 0x4c31980028083 0x208449c882681db 0x18d4326833c8277 0x87e1e988ea82fb)))) (q (q (q (w 0xa149c6e50a91 0x100c0ca430d8026 0x5de0bb881a8787 0xf5641280871149) (w 0x16fc2dd83fd1335 0xf9e1598c8287c7 0xb2e2c382cb0b19 0x100e43e810f1041)) (q (w 0x106e0f381f10d01 0xfb41f483fb03f1 0x10ce2e886ce87f7 0x10de03e828509bd) (w 0x2e1a21fcabf0b59 0x2b943da44598b22 0x119c087869710e6 0x122c3e6445d88d6))) (q (q (w 0x6ac0914471904e 0xbfc00987f488f3 0x229c10f88c48903 0x120624087ca843f) (w 0x12ae235859508a1 0x111627684450a51 0x1c444c287750855 0x12de321850c895f)) (q (w 0x8ba266ca8110fd 0x19a42c6422f8d56 0xffc24444df8b0e 0x23041728ab089d3) (w 0x15bc09d44fd9186 0x1f1403c88248277 0x143638b842a8a03 0x2a2288c02f14a5))))))) (q (q (q (q (q (q (w 0x32a054c007013e 0x52c39084130b66 0x147e0d9858a8827 0x189c2de82b30c29) (w 0x1a6415684f28a4f 0x147c29385910b3a 0x84c2b481f9038e 0x1fbc3ff85090c0a)) (q (w 0x120426c85d10fee 0x52c3c6877d0eb6 0xab6322845f1486 0x167400981f50fe9) (w 0x14540fc89990a4e 0x1df43c682ad0926 0x1fbc3ff814b0eb6 0x7d62e886450fee))) (q (q (w 0xb72156c44b1011 0xabc3fa8a5d0966 0x145c125865d0026 0x290c57d81e50d9e) (w 0x15ac22d845f0da2 0x52c3be86071272 0x71c4da87310c96 0x1214249851503f2)) (q (w 0x136426e81f5055a 0x19143fb87ef0ffe 0x7d63fe88090ba2 0x15ac34c82af09e5) (w 0x174432286071272 0xacc199424b8b3a 0x2a9c37386df0496 0x32c521859d0b36)))) (q (q (q (w 0x1fbc3ff845f00ae 0x17441e386450fee 0x1234249814b0efa 0x7d43fe88090c8a) (w 0x52c209815e8497 0x19143fe81f50496 0x57e0db88090ba2 0x1df449c85f71005)) (q (w 0x1fec2e886450296 0x120422587cb0916 0x20920afc80902be 0x22fa0fac8290922) (w 0x414395424b932a 0x27c37f42ad890e 0x8e40748c62855f 0xcce11383b681d3))) (q (q (w 0x176a1e3c48506d1 0x155455144138c7e 0x10c43a582648903 0x10841f0426588d2) (w 0x1354267839b09ae 0x12460cc8b0a8843 0x12ce00982391792 0x136601a802f1281)) (q (w 0x282a279c3fd0309 0x1b041f4451f8472 0x23f43898721082e 0x108c2e645278d26) (w 0x1d4c07386c5053a 0x16d42d185d70ea2 0x13c00f824d0422 0x30b4135817106fa))))) (q (q (q (q (w 0x11a4494845b0cce 0x2cc1dd84650ca2 0x11f40c8424d8a5a 0x296a14ec613061a) (w 0x133c07384d7038a 0x55c0aa801f083e 0x64c0cb86a502a6 0x1e3449e87170606)) (q (w 0x116c23383810896 0x21c443c87f50296 0x4c23e829d105e 0x1f520e2c613061a) (w 0x18ca14ec4790026 0x173c2e887eb09f6 0x128423e829d0a12 0x128c3f487e70fc2))) (q (q (w 0xe92181c5f70fc6 0x3d4592442382ce 0x2d342e440f588b2 0x3d43f583cd0b9e) (w 0x1e344948a43185a 0x11a422f875b0efa 0xc0c3f2852d0296 0x4c3ea8645053a)) (q (w 0x1fa42fb87e30abe 0xfdc22240f58fce 0x1e414281f10d76 0xa743f084b30fa6) (w 0x14c400987d50c8a 0x1fa42fb87e30abe 0x1f4a14ec0f50fce 0x3d414e80e9023e)))) (q (q (q (w 0x1f542fb85310fc6 0x1f9c3f486450026 0x3d40d587cc81eb 0x3d62f981b90f52) (w 0x47e3ad87210319 0xd2425e418d8296 0x1ec439429d8b5a 0x63c0e5407b8f6a)) (q (w 0x63e55182390086 0x1ed2181c16f0f49 0x2f4409183cd88da 0x1c7a1e1c47d0786) (w 0xf0c43b88c30e12 0x2094236881a8787 0x277423e83c30f5a 0x6ec1ac85f102a2))) (q (q (w 0x1bc0cd802909da 0x72c26c81ff1282 0x12cc551818f0606 0x60c1928a99057e) (w 0x163c3d2823902a6 0x5c31886331782 0xcec148827f0026 0x206a0c7c28f00c2)) (q (w 0x5164138039028a 0x30423682510609 0x1ed403d83b10426 0x46441788791106) (w 0x9c5e88123179e 0x306009814508ba 0x48c22e85071035 0x6ec09c80c11342)))))) (q (q (q (q (q (w 0x60c0b58013002e 0x2f3a060c15309ae 0x11745e88123079a 0x1a8c0be4119828a) (w 0x4644d080ad0246 0x30431a858f02d6 0x4c00b835913ba 0xcec155829104fe)) (q (w 0xc9c0a985e30b9e 0xa3c030818f0582 0x6dc14e86d48183 0x178c2f3851f0182) (w 0x3061478061031e 0x30408cc9b903dd 0x63c505826f04da 0x2e2060c28f00c2))) (q (q (w 0x4c09780b50472 0x1982060c0c1067a 0x30600980c10462 0x11ac3e683611035) (w 0x95c3068ba0825f 0x198412a833d03be 0x13b45f4418f8026 0x63c0308beb052a)) (q (w 0x16144c341ef8bc6 0x4c58582a904a3 0x63c0f78bc10c62 0x16141908b4684ab) (w 0xa740cc858c853b 0x18c449d8255054a 0x9560c781ef1782 0x35e22780d701e5)))) (q (q (q (w 0x6ea079c3170591 0x88414a86110a46 0x3cc0308beb043a 0x954193818301ae) (w 0x25da06bc18f03de 0x4c58580c30b0a 0x962079cbc10c62 0x76c15e833d034e)) (q (w 0x3ce3188a6b01e6 0x8fc0c1c2ed14ad 0x30c1908009001a 0x2c2c0d38a6b144e) (w 0x4c06b80f30bc6 0x42206bc18f0182 0x30410a80f38b0a 0x2c2c31985e10c6a))) (q (q (w 0x63c06b8a610026 0x230c21b889a83b7 0x218445f88770f7a 0x161426941ef86b2) (w 0x30c190800d047e 0x298458581db144e 0x4c06b86330c6a 0x57206bc18f0182)) (q (w 0x76e0098b0b016a 0x87600980d70bf9 0x1a4c11389670021 0x460f881970752) (w 0x8fc0e580e505d9 0x29ac1418169022e 0xeb4342411782d6 0x3040b58283000a))))) (q (q (q (q (w 0x191c00b8bfd031e 0x5a606b80131106 0x23f4390840f1101 0x5a44098935032e) (w 0x5c5fe80c10f6a 0x35c0098873004e 0x25c1608bc084ab 0x149c0c94097842a)) (q (w 0x144c38153011a 0x5a44098097075a 0x191c013801717fa 0x21cc12a80d71106) (w 0x23600980c1031e 0xa140ed83331025 0x1ed442c88810356 0x23443b80c10026))) (q (q (w 0x23443b81b90026 0x45c078408d8026 0x63c439808d01f2 0x2a2a046c0130182) (w 0x1c844e885c30736 0x21dc4ef83ff07d2 0x35c00b8bfd0356 0x304009885900fa)) (q (w 0x191c1f44117811a 0x5a4058887682d3 0x2c620f839b07b2 0x2c41f084011101) (w 0x1a5447e87050e42 0x204c33a894d131a 0x2ff408b8aaf01e2 0x1f5406b8883002e)))) (q (q (q (w 0x304009885900fa 0x2c600987b5011a 0x3c440983391101 0x2c40dc81a710ee) (w 0x5c5fe8859011a 0x23606b80c10026 0x160c2ad83570701 0x277405c80b5016e)) (q (w 0xa5419e8219044a 0x4ba058c013155e 0xb140a9863309ae 0x277403081a7151a) (w 0x16140cc40b78372 0xc9c1528b46822f 0x277434f818f00c2 0xb04595412f81ae))) (q (q (w 0x45e08b86350c62 0x25c08b8aaf025d 0x303c07880b100c2 0x5c06080d7043a) (w 0x6e40d3818f0026 0xfa42578720825f 0xbfc0a482230986 0x4bc3e688271036)) (q (w 0x2dc19e80c70192 0x2c455789dd012e 0x6e40d38c0f01e2 0x30406b821d011a) (w 0x2360c78013002e 0x35c0ed832102b5 0x3ca058c0c1011a 0x24bc36a805d0bce)))))))) (q (q (q (q (q (q (q (w 0x2c410a832509da 0x23406b818f0182 0x1614559863080bb 0x5ac5358a8b098a) (w 0x25c0ed862f0376 0x23406b818f0182 0x85c14b405d80ba 0x63c4db81b3067a)) (q (w 0xfc2046c05d0182 0x16144848371083a 0x25c585855b0b4a 0x137c41240b18bfa) (w 0x2de1138585074e 0x16b44f2816d03a5 0x2092058c0b10692 0x7bc05b83a70c92))) (q (q (w 0x161407b835916f2 0x89c02f8909147a 0x5c05885f10742 0x54c13f87f10002) (w 0x17e14b82210fa2 0x1614265862d0c21 0xdfc51e842f094e 0x1f444dc83a104c6)) (q (w 0x3040d982970442 0x63c02e89b7067a 0x267c2e08a8e8163 0x26e400985fd01b6) (w 0xa5c11085850012 0x17c00380090162 0x6dc0d981a5011a 0x63c4db8013067a)))) (q (q (q (w 0x4c585805d0182 0x6cc19e80c10fa2 0x25c02e818f136e 0x17c00380090162) (w 0x6cc0db833d0026 0x63c4db808d034a 0x852003c05d0182 0x18d4318866b18c2)) (q (w 0x3040c78013000e 0xcf43e88ba0800f 0x3040c789b70366 0x160c0ed405f80ba) (w 0x1c297893b00be 0x1e02e80c10366 0x19242d8890f023d 0x2361b3882c80bf))) (q (q (w 0x206c058c6490319 0x25a05bc7ad104a 0x2342f880c305da 0x1ed408783c116f2) (w 0x89c000801300be 0x17e19382990652 0x2204280810f0781 0x89c000801300be)) (q (w 0x43c1db405f8652 0x2dc02f88770f7a 0x9fc00080130fa2 0x6940038329044e) (w 0x26dc19e81b70366 0x3040c7805d0fe2 0x1f12003c013002e 0x220202ec7c90c82))))) (q (q (q (q (w 0x17e00988850c82 0x23641486411049 0xbea05bc0ff01e9 0x6dc07a40d78026) (w 0xe3c016804681b7 0x167a016c47b02a2 0x17cc00340478a8a 0x238c32088de81e7)) (q (w 0x4be2fb800681ef 0xc7a0adc25b0429 0x4c0b4c33d036e 0x63e0d58812831b) (w 0x17602e80790119 0x64e07a800713c1 0x23407b80ff0021 0x64c079863900ba))) (q (q (w 0x460dc81ab0be2 0x4600880f300bd 0x1f9a02ec0ff0545 0x440a6405f8c8a) (w 0x17e02f87e8811b 0x23aa046c12f0119 0x65c142869312d2 0xa8403c805d01fe)) (q (w 0x7c40dc81ab0092 0x4431c80d70586 0x6dc008805f011a 0x4407983968023) (w 0x40a008c01113ba 0x4c2f689c9069e 0xb140c682190c6a 0x419e89dd0c66)))) (q (q (q (w 0x277427686390022 0x47407e857c8093 0xc9c0a9850b0d22 0x282c023852d044e) (w 0x2a8c2598347050e 0xa8406085f70586 0x6dc02f80d70356 0x2774146828f015e)) (q (w 0x18e400880010092 0x17605b81408093 0x12202fc5f3002d 0x6dc145404981e6) (w 0x2be024814c811b 0x2bc00985f300e1 0x440008049072e 0x146447340118c72))) (q (q (w 0x9c47082270472 0x2941fa839b07ae 0x2a1a024c01106da 0x2bf41fa82910612) (w 0xdb43418035014a 0x8ea01ac0490012 0x1bfa024c5f70152 0x209a038c04302de)) (q (w 0x9c0a9816b0d6e 0x4c441801107ae 0x10c1948035116e 0x4c1388071108e) (w 0xd6194816d15fa 0xd434182af04f9 0x68201ac32902da 0x117442b4071812a)))))) (q (q (q (q (q (w 0x220c19b8547006a 0x209c00980110472 0x2f2408b80e88153 0x4c11c8aa31616) (w 0x1bfc05080910152 0x1e9402c815301c2 0xc4202cc239064a 0x4c44140a98142)) (q (w 0x256415640af8246 0x107c21688b7000e 0x69446287e914aa 0x4c44184790346) (w 0x1bfc057802707ae 0x2bc050809b0152 0x6ac46240af80b2 0x1c06e40b787fe))) (q (q (w 0x6ac0d2842d118a 0x1f1c05b8a550346 0x25405488a70dfe 0x16405380a10136) (w 0x10c204ac011015e 0x220c21688b7021e 0x3452a80110026 0x209c057806f02da)) (q (w 0x1bfa054c059012a 0x1472045c0910116 0x4c44188b7021e 0x3fc06d40b78022) (w 0x2dc00988830a3a 0x229c054808b0f8e 0x440578095104e 0x170c5868ae4816f)))) (q (q (q (w 0x119c26b87050d2e 0x23141ff850708d2 0x209c057806f016e 0x2a404587c7114e) (w 0x3ea045c011012a 0xa9c17983130616 0x43c08088830fd2 0xc9a054c0f911ae)) (q (w 0x2a445b85fb0092 0x8c404f80a50dfe 0xd41398095104e 0x2cc1cd8ba50116) (w 0x1242fb88e10a5a 0x239c05488b70bf6 0x89c04a8827015e 0x1bfc01a82730462))) (q (q (w 0x164045809f014a 0x25441384310022 0x126008806f015e 0x1aa02cc2fd0959) (w 0x119a035c011010e 0x1f4088408b8022 0x13cc414409586ce 0x205c41287ed01e6)) (q (w 0x6bc12d8013155e 0x1bf204fc1b902ee 0x11ac247849504a6 0x2a600883c90296) (w 0x3fc05480f31151 0x20d445287f90fb2 0x21c0418887113a 0x6e40d98177013e))))) (q (q (q (q (w 0x69c557868b035e 0x27e13f801304b6 0x27c054c25b0fa1 0x6445548438813f) (w 0x1f24057c011092e 0x4343d484970896 0x1f44ad87b50f7a 0xec205bc01304b6)) (q (w 0xbfc057802312ca 0x226c011c9110fb2 0x6ac05b802710e6 0x2de44e681a3034a) (w 0x229a05bc09f0026 0x96c0098aaf0046 0x88c24b81448047 0x8c04388270f9a))) (q (q (w 0x8e0bb80130d16 0x8a06bcc07104d 0x69c0d781b90366 0xfa2011c0b7013e) (w 0x441f640b78022 0x386008860881b7 0x181a07bc0110c09 0x442de40fd8022)) (q (w 0x44600885ba8203 0x18a208bc0110821 0x442df41418022 0x5360088430828b) (w 0x10e20c6c011138d 0x4422841938022 0x6660088454832f 0x52a0e9c0110eb1)))) (q (q (q (w 0x4422d414b8022 0x856008845e83b7 0x11a210bc01108c9 0x4423542198022) (w 0x8860088488843b 0x141a111c0110931 0x4428c42258022 0x5c600881708477)) (q (w 0xefa12ac0110a35 0x4433f42598022 0x9c6008852484c7 0x70a002c0110009) (w 0x440bc41c38022 0xa1e008838682f3 0xbba059c0110165 0x441c0428d8022))) (q (q (w 0x37600880dc852f 0x75214ec0110599 0x4402041d58022 0xa86008845c8083) (w 0x12aa149c0110525 0x4458a42a38022 0x6460088190855f 0xf8a161c01107f5)) (q (w 0x440be42c98022 0x4ee008813a82fb 0x13a2166c0110841 0x4413242ef8022) (w 0x936008824c84cb 0x47a0e2c0110389 0x1a7444040118022 0x59c0e58324823f))))))) (q (q (q (q (q (q (w 0x8e4194823902c6 0x5ac39c832882cf 0x86429682b685e7 0x9c45088a3056f) (w 0xc0e0db805c85f7 0x2a22182c55f1859 0x135c0c9430980de 0x21ec16b887708fa)) (q (w 0xf24291887685af 0x1fd423e82d7110a 0xd243f884c085af 0x112418684ff05e6) (w 0x11bc166430b8a46 0x69c3da83ff00fa 0x9c179816b10b2 0x318c51c80b88623))) (q (q (w 0x2abc0dd8291067a 0xc2c29188770622 0x13d424f431185ae 0xb5c43d830b0622) (w 0x21ec27a849c8617 0x111c3c04311800e 0x2ebc3da431385e6 0x18d40d3858f1102)) (q (w 0x21dc1898859155e 0xc4453080070946 0x9744bd431188fa 0xe6c220842f0c76) (w 0x1f4270839d059a 0x6ac3da887707fe 0x9c1eb8859034e 0xc342f9807702d6)))) (q (q (q (w 0xc463fa8311110a 0x12ea18fc0070005 0xc7c03b87f10356 0x274433e83e08643) (w 0xffc03e80b70e42 0x69c0d587b510ee 0x9c23e8859155e 0xcde2fb887c8667)) (q (w 0xb1419e827f0d3a 0x18d42e78a470b1e 0xbcc0018bd101da 0x220c190830b0666) (w 0xcda001c47d0622 0x147c113887f056e 0x18d4523858f1416 0x1b9c1f340ed8c66))) (q (q (w 0x10cc2b484e509c6 0x21fc4408213055e 0x2214438882f10f2 0x14ac52c85c88427) (w 0x3dc109823901d2 0x8543be878d1486 0x2214350844b0296 0xb5c3fa847d01da)) (q (w 0x3b62f988830006 0xf618b803d0375 0x25e22b82f1012d 0x221435085091101) (w 0x1e0c250849b012e 0xc076847d10f6 0x17dc43e85f31106 0x1fd423e8412812f))))) (q (q (q (q (w 0x47a076c8830006 0x163c162833d04fe 0x18cc31a85cf148e 0x220c23e80ed110a) (w 0x17dc43e809710ee 0x25e00182d70be6 0x27b2076c2270165 0xf4c440411f8692)) (q (w 0xabe04b80068427 0x63a145c4b50515 0x107c2678153043a 0x21ec25884eb0856) (w 0x11f4001808b0e2e 0x21da0c7c097002e 0x11f40c782d78792 0xc15788850fea))) (q (q (w 0x1fd423e82d6831f 0xabc0c7828b110a 0x2320c7c003012e 0x11f41e4428b812e) (w 0xc15788850fea 0x1f5216bcbfb0007 0x63c44186a1038a 0x221400188770516)) (q (w 0x204c04b8017055e 0xc43b81b705ae 0x2da04bc1b10007 0x17dc078418f8e42) (w 0x71616785c88363 0xc2145c07904a9 0x5f2018c1d90462 0x8641128a1909ae)))) (q (q (q (w 0xabe179800682fb 0x8616e802105b5 0x6bc3da840d1101 0x25c43b82210006) (w 0x1b7408142cf88fa 0xc3455784f90c6a 0xb3e16780030346 0x25c08f85f30971)) (q (w 0x6b4167834f0692 0xe2c46240038006 0x84c43b40978fba 0x290c10a411f90e6) (w 0x2840ff827c8427 0xb5e17487bc859f 0x58c54c827304f1 0x5ac13c844284e7))) (q (q (w 0xba6357808a85bb 0x2ffa178cb431395 0xa3c11c8bcb0be2 0x13c4021836f03fe) (w 0x29c13c430b8c42 0xbc418585a102c6 0xb3c02241638026 0x9ce11c894104e6)) (q (w 0xbc4139816b0885 0x4ca139c0090026 0x9cc0b581a104f2 0x4c0038163034a) (w 0xb3e0cd832884e7 0xcf20b3c1670a5d 0x66c09e430b857a 0x3a4167826f067a)))))) (q (q (q (q (q (w 0xbc413980a102ce 0x4f600381630026 0x4f40b586850651 0x79430f8a9c82c7) (w 0x1a4399817f078a 0x1cc1e8865b0ab2 0x27443ce835d07c2 0x6341cd84250d1a)) (q (w 0xab439687210e46 0x13841b483ff000a 0x1ecc082848704c6 0x69c3e988610fe6) (w 0x21643f884790346 0x5ac0b185770026 0x216c415886310de 0x4f4000806d10be))) (q (q (w 0x162a38189000e 0x1a632b89a5042d 0x17c4243828702b1 0x7840ee81e3117a) (w 0x102c15b406d8fc2 0x1a42c889bf0662 0x234c2968217023a 0x7b40008a07119e)) (q (w 0x1b4414d82e103e2 0x13bc40081db032e 0x5642a185350a7e 0x7840ee81e31376) (w 0xa64596406989ae 0xd4403484ff032e 0x41417a85f106a6 0x1504308831d0fc2)))) (q (q (q (w 0x14b45ef40698a8a 0xeb446988cf042e 0x17c40ac806d113e 0x7840ee81e31376) (w 0xa8c5ce406d8736 0x1a4084806d0356 0xd4c18e87e1020a 0x150430882f508a6)) (q (w 0x7840ee81e30a8a 0x21ec2f9801700d3 0x11e443d406d8bea 0x1cc347806c80e7) (w 0x14841ba406d8bea 0x14b42bd839b0996 0x107c46988cf0b22 0x47444f842b15ea))) (q (q (w 0x85410b82870e26 0x1f84082868f1376 0x1cc036847d096a 0x17d40ac801710f6) (w 0x14fc0f185f10be6 0xd440f081dd069a 0x235c245808480db 0x644042416380da)) (q (w 0x2b8403688d702c6 0x7840ee81e300da 0x5640a7843c810b 0x242c04288af0bee) (w 0x7740f18ae1042a 0x1b603688d703c2 0x234c036801310f5 0x1b4009807280db))))) (q (q (q (q (w 0x164415b406d8d1e 0x2b7457a889e80e7 0xd4429f82cb0736 0x864382806d117a) (w 0x234c0ee81e31372 0x88423e8068810b 0x26cc4dc806d117a 0x7740f181e10be6)) (q (w 0x227a034c5f510f6 0x26fc1cd83fd06ea 0x234c04288cf0a5a 0x26ec03688bd069a) (w 0x85c08e89b302b2 0x7840ee81e31372 0x17c42f9806907ee 0x12dc159805880d3))) (q (q (w 0x1454246843d14b6 0x85c284890b134a 0x22344208ae1042a 0x7840ee89b91376) (w 0x234c20488d703c6 0x7740ac806d117a 0x16603481e303c2 0x2004042c1ad0fc1)) (q (w 0x2b8403283c90322 0x1b445e80590bee 0x7840ee89b91376 0x21ec03488d703c6) (w 0x125c04240598026 0x235c0c282211002 0x26ec03688bd00d2 0x7740f080591372)))) (q (q (q (w 0xed4538405983c6 0x13fc50382f305e2 0x12fc19a81a310ca 0x78c009806110f6) (w 0xd440f081dd0a7e 0xf5c036854306a6 0xa2a02cc059004e 0x4c18f4061850a)) (q (w 0x2b0c0e4832c80cb 0x1a606f802f013a 0x14a2036c55d0289 0x6dc09840198032) (w 0xd2c20e40858026 0x29140428511085e 0x37c09b8037005e 0x4c09881b30026))) (q (q (w 0x21614488ee805f 0x62017c477005d 0x6602c84290cc6 0x30ba04ec1ab005d) (w 0x288c1f9413180b2 0xdc01780a3013a 0x10bc06f80130266 0xde01780df034e)) (q (w 0xebc2648181064d 0xbc0d28037005e 0x1a402c8389006f 0xdc1fa4069805e) (w 0xbe034802f033e 0xd5c23a82e9002d 0x3e41eb8027005e 0x88a017c013083e))))))))) (q (q (q (q (q (q (q (q (w 0x265c375870f03e2 0x76c04a8a6c806f 0x1641aa406982e2 0x27602c8a00812b) (w 0x12c2051c0590cc5 0x1644ff40df80b2 0x4de02c83888267 0x315a0a2c059039d)) (q (w 0x16407d414f80b2 0x56602c83ce81f7 0x1be20b1c0590cf5 0x16431b416780b2) (w 0x4fe02c813e8303 0x15fa02cc05902e5 0x9fc11385170602 0xb840f3827b04fa))) (q (q (w 0x4741798017020a 0x7dc10a821712ce 0x1f740098877118e 0xf5c01380a7034a) (w 0x5ce15788c11186 0x5ac52a82df0341 0x9b41414189941e 0xb720c4c1730312)) (q (w 0xbcc0c4827d046e 0x394535418982e6 0x66c4b68a55031b 0x5cc0c4809b0142) (w 0x230c1cf80728137 0x2304179813d117e 0x28601382af118e 0x145c08082d30645)))) (q (q (q (w 0x230c0fb835904fe 0x22fc172835b067a 0xbd4179813d002e 0x21dc0d382af118e) (w 0x2841eb809b0026 0x17dc060409b9182 0x3060c080b88143 0x242c09ec5d10879)) (q (w 0x231406088c7042a 0x26c43b81230302 0xbd400988bf1186 0x4c19d80310676) (w 0x2d3a060c33d0063 0x1b3c2e786110be6 0x1cc1cd8055157a 0x23142ae856309fa))) (q (q (w 0x273c08883f706b2 0x22ec46381f70a2e 0x52c3ad82ab117e 0x23044618217023a) (w 0xc140e2843c82e7 0x2f0446285cf05ca 0x1acc521817301e6 0xa440a182151216)) (q (w 0x304c060827f051e 0x26c091825b0062 0x22fc46088c310ee 0xcc427340318026) (w 0x1a9c010829b03a2 0x222c41e83b90dce 0x259c2a3825b1176 0x4c43b8123042a))))) (q (q (q (q (w 0x840f5857e8043 0x3f41c2843b0ad6 0x174406584330896 0x85c08e82151216) (w 0x230c00988770246 0x532010c33d05ea 0x1643ee806f01fe 0xcf401088c5063a)) (q (w 0x206c00988770246 0x231c018809b1182 0xd5c100402183ee 0x12c03a83d105d2) (w 0x5c087871f15f2 0xe0c203852f0bee 0x1ef41ac855d07ee 0x9fc14881110a2e))) (q (q (w 0x52c34b875b0042 0x48c45d883d0116 0x26c40d801310ee 0x231c01888c11186) (w 0x8601880a103ee 0xcf401e8b911835 0xc60098291035e 0x20a401c85170e85)) (q (w 0x3cc13f8825124e 0x1af40dd8c1b067a 0x20a2018c0311036 0xa4449380f3030a) (w 0xc740d687ed067a 0xc640d80390062 0x15bc14c82130b91 0x253c07483250a56)))) (q (q (q (w 0x96c41485171046 0x1eb405888250072 0x9fc1488825124e 0xe6018881b0072) (w 0xf6444810f0bb9 0x290c1a183450db5 0x24a410c4059842a 0x1fdc27082ac8137)) (q (w 0x222c44488970fae 0xbcc15781a50346 0x2861a1812308f2 0x2c61a2833f1535) (w 0x2254447809b158d 0xcfc00385f3025e 0x26e4498335068a 0x1acc05885f1111d))) (q (q (w 0xcd402c8215112a 0x16642d809b112e 0x225416c85f30bb9 0x290c56385530b9a) (w 0xcfc10a87130d66 0x9c4498343068a 0x205204dc88f07ae 0x452058c03d0352)) (q (w 0x79c03785b31282 0x15342a983e507be 0x86435987050e96 0xd141a0833f042a) (w 0x221c449888f00b2 0x28402c409b8136 0x22a04dc09b0143 0x5bc37040c18142)))))) (q (q (q (q (q (w 0x45611c854b0086 0x4544488b5d0165 0x26c05083450682 0x84c2e6411580b2) (w 0xd0c1a281150532 0x3e40b240a18142 0x16401e85dd102a 0x2842fb80c10e2e)) (q (w 0x17dc058403d8136 0xf7c44584010f6e 0xcfc01e888711e6 0x1c1c04d88930682) (w 0x21c201ec0c10e2e 0x231a01ec03d0026 0x4b416a4059800e 0x68204dcaf5075a))) (q (q (w 0x63a047c129011e 0x272050c3e113a2 0x2761d683f508e6 0x27f43748aed06c9) (w 0x7f410240b180de 0x74c00b40c19282 0x5a08ac35706d6 0xdec07b41298bee)) (q (w 0x2f4207bc5650a9a 0x30c535412d8026 0x5ac013807d059a 0x9c1eb835905a2) (w 0x6ac5d481a712b6 0x9e2061c013155e 0x2bcc15482cd00de 0x69c1ac816b064e)))) (q (q (q (w 0x6ac5d4802707ae 0x69c0ae8013155e 0x4ae0098aaf0256 0x4842e3841f0059) (w 0x5b40e481bb0f3a 0x18645968011058e 0x1ed425f8327064a 0xa4414785cf008e)) (q (w 0x304c19e8bc104fe 0x12cc2668003025a 0x17dc00981231546 0x143c09582f3061a) (w 0x2e41628312805b 0x4c05a82311782 0x1b52090c2f3061a 0x304c0168877087e))) (q (q (w 0x17dc55184b30242 0xbcc18681230006 0x1c016c12b0026 0x29540c684428243) (w 0xbc40b5802707ae 0x1e9401680650026 0x9e016806502d6 0x9c02d815d0185)) (q (w 0x4c0d3812102d6 0x18d2013c02d00ca 0x92c458402d8e32 0x196013808a80b7) (w 0x52a061c02703b5 0x121c05b4121804e 0x48e0138220816f 0x9c54c852d01d9))))) (q (q (q (q (w 0xf540498c1c81db 0x9c0cb409380de 0x4b601381848257 0xbd40db80ad01c1) (w 0x183c0cc876b0fce 0x52c3be800d11d6 0x17dc2f88027116a 0x220419480ed11be)) (q (w 0x3860b682ed11ca 0x9ec1f58adb0ab5 0x237a0a1c28f03f6 0x23941cd814301da) (w 0x18c407086bd0016 0xa9c3a382990206 0x14bc15284d50736 0x386072816d05da))) (q (q (w 0x3b619487190c61 0x411380930385 0x283407680e916ee 0x242fb88df1546) (w 0x2954153888109aa 0x5b4072800d01c2 0x69c0c14093804e 0x3b60728009001a)) (q (w 0x3b441283d515f1 0x22e000808b0d2e 0x295415388810472 0x9c0b680e5001a) (w 0x9c0b6808a81db 0x22c03385888117 0x283400585af01da 0xa9c4408747054a)))) (q (q (q (w 0x5b4072800d14aa 0x1c04988b501c2 0xb64213400b8126 0x532033c0270446) (w 0x9c10b408b804e 0x113400385ee8127 0xa9400580e51556 0x11342f98ab281c3)) (q (w 0xc9c00580e10c16 0x14b4472400b82da 0x3960d987c481c3 0x9a2076c0270325) (w 0x9c1334143804e 0x536013826a8297 0xb6a0aec0270329 0x9c1714165804e))) (q (q (w 0x60601e8a9682e7 0x8620c1c0270429 0xf43294185804e 0x63601e86588313) (w 0x1b9a0c7c03d0cb5 0xf45534193807a 0x39e01e80e6832b 0x8720cbc03d0c9d)) (q (w 0x9c5724199804e 0x67e01e84ac8337 0x1a62000c0270001 0xf411641a9807a) (w 0x71601382228377 0x8920e7c03d041d 0xf42f441d3804e 0x776013850883b7))))))) (q (q (q (q (q (q (w 0x15a0e3c03d038d 0xf40fc4057804e 0x78e013851683c3 0x8ea0f5c03d0765) (w 0x9c0b841ed804e 0x7e601e84da82e3 0xf220fec03d04b1 0x9c1e94201804e)) (q (w 0x83e0138674840b 0x832062c03d0189 0x9c065420d807a 0x84e01e830e8197) (w 0xa32059c0270165 0x9c14b4215804e 0x37601380dc842f 0x87a020c0270081))) (q (q (w 0x9c1504219804e 0x87e0138292843b 0xb0a0c8c0270321 0x9c20d4221807a) (w 0x896013869a8447 0x57a0fac02703e9 0x9c177415f804e 0x8ee0138264845b)) (q (w 0x932125c02709e5 0x1aa01ec03d004e 0x9c219406b804e 0x2be01380ae849b) (w 0x1a201bc027006d 0x9c0394069804e 0x5f6013817c80e7 0x47a12cc027056d)))) (q (q (q (w 0x9c058411f804e 0x236009808c804f 0x78a058c083031d 0x3643da426387ee) (w 0x4da132c88110ee 0xfdc0e94267875e 0x99e47a826683a7 0x206c3f6812d1051)) (q (w 0x99e0b7826684d3 0x2142135c10f0331 0x99c0e682670572 0x1f405040e381c6) (w 0x1942e2850c80fb 0xbfc08281910256 0xde41de80d28143 0x2dc076804b003e))) (q (q (w 0x48439085050e3e 0x1c5c082842b0d2e 0x39c32a40b780ca 0xf601e825881a7) (w 0x642139c15302b9 0x65c379427b8ba2 0x202c0af8806832f 0x15e197805682bf)) (q (w 0x1ab2141c4e10195 0x9d400041e983d2 0x26604c800084eb 0x2012142c2990255) (w 0xbf407e4287835a 0x12340fe803f0352 0x4b428184e10926 0x233442485d10402))))) (q (q (q (q (w 0x15c090878d0efa 0x21fc474828709c2 0x2c2a01fc8e70026 0x15e0098ba1024e) (w 0x9fc3e1801111c9 0x15c18a833d0366 0x462f9803f0242 0x22ca01fc1b30f85)) (q (w 0x694411801104d6 0x50202bc01310fe 0x101401f40fd856a 0x2be400e8172824f) (w 0x50608788fd130a 0x82c18383e701f9 0x3f60878acd02e6 0x3f201fc075007d))) (q (q (w 0x1a4c09389670326 0xfc3908af9022e 0x76c51a81410f1a 0x121424181ad100a) (w 0x21fc466884908fe 0x69441181390026 0x4400388e91166 0x1d636b805702a6)) (q (w 0x12c212801f031d 0x1c4457c8b85082e 0x36c3968721127a 0x21fc4248075021e) (w 0x22cc0d288230026 0x3b203ac0570022 0x36e00888b3090a 0x6343698a3501f9)))) (q (q (q (w 0x269457c803f01ce 0x1cb4391893d0da2 0x3b41098127022e 0x6b4402815702aa) (w 0x2334424807501b6 0x208c09c801310fe 0x1c47488b3034a 0xfe02b81530022)) (q (w 0x23a401f84e1050d 0x1d92008c011000e 0x125c473850f0be6 0x208a01fc0110fca) (w 0x85c10a80b702d6 0x41401f88cd1092 0x4c43f80110fca 0x23a201fc5f31166))) (q (q (w 0xa1459640578c66 0x1f9401f88e705fe 0x2014009887f0022 0x3fc0d1882280eb) (w 0x4c43f880500ea 0x15a03ac0110fca 0x3b410085cf09ae 0xfc47384970322)) (q (w 0x1f94009887f00ea 0x7c0e240118022 0x14c059401d803a 0x1af4000401f80a2) (w 0x15e1188000807f 0x203ac55d0539 0xf744df40b78f4a 0x3f65e4800081b7)))))) (q (q (q (q (q (w 0x532082c4090245 0x47a093c1c1037e 0x137408b411f9342 0x1234110413987f2) (w 0x50609c8207032a 0x55e0cc81530429 0x6a62428195821e 0x542098c1530261)) (q (w 0x1c7c08f41338266 0x246048800082a3 0x1f52010c0210001 0x12140ab41bf8366) (w 0x22c184812282af 0x444604115822a 0x2cbc06c80888023 0x6240c7867103c2))) (q (q (w 0x63e1cd81ec8113 0x1ee20f0c3bb0745 0x4120fec7d90366 0x78405941058926) (w 0x65c1af41e184b2 0x65e087810b020e 0x144121818d045d 0x42c0c581c304aa)) (q (w 0x14c5b04051820e 0x23b2029c08102ba 0x2063e48085081e 0x48a105c5f71205) (w 0x2972109c05b124a 0x4b433b40bb8176 0x35c13d41238246 0x2ca06bc7cd104e)))) (q (q (q (w 0x290c2e6841f1882 0xffc13442178306 0x8860d981ad0f5a 0x1eac20a822d0ff1) (w 0x19dc2708270845b 0x303a020c041045a 0x122c050420b8416 0x157c62281f4845b)) (q (w 0x20844138823102e 0xa4400041f5904a 0x8c611c8000845f 0x2052c0a50001) (w 0x96c05541ff83fe 0x8e613b80008157 0x211fc25b047d 0x8dc000426984fa))) (q (q (w 0x9c61478000846f 0x2053c0a70001 0x7ec000426f84de 0x9b6136800083f7) (w 0x213bc8470001 0x2504000427b874a 0xa16223800084fb 0x20a7c14f0001)) (q (w 0x269c00042879436 0xa2e62980008513 0x210dc21b0001 0x80c000428d972a) (w 0xa3e12d86848407 0x203bc0770001 0x4fc00042919362 0xa4e12d8a3c827f))))) (q (q (q (q (w 0x2021c0430001 0x93c00041198232 0x3a60748000849f 0x7ba14bc4d90001) (w 0x12400041ef84b6 0xd601a80008093 0x2038c0710001 0x1684000425b9726)) (q (w 0xa861798000853b 0x2151c4230001 0xe400040318062 0x606080008073) (w 0x30627086bf01d9 0xa9e29e85370b91 0xeb404d84f701c5 0x237a071caa30137))) (q (q (w 0x63c55c40e181c2 0x1664007418f87ee 0x1ea457487e2801f 0x9cc37442ad8fb2) (w 0x1bc54c82738652 0x8c455182030002 0x35606a83248003 0x40048329098e)) (q (w 0x2a8c118858d01d2 0x4c000c0c3127a 0xeb455180fc8407 0x3a4248858c855f) (w 0x66c3e240e99546 0xe41ac817d114a 0x9bc117826d0232 0x2e4193833d02a6)))) (q (q (q (w 0x2e60108057027e 0xc9454c8a271781 0x2e605c81198cc2 0x93c1fa810300c5) (w 0x5b40e4836d014a 0x8340fc4063846e 0x2e209fcb2f07ba 0x2e610180c3127a)) (q (w 0x15fc26b839b16c5 0x238447185910196 0xa6457182170a5a 0x6143a58161165a) (w 0x7220bec1831486 0xd5c1fa8a3f014a 0x14b40598ac70736 0x8dc11381851252))) (q (q (w 0x238c2c8828283f3 0x1cc47741f983f2 0x654414424f91c2 0x5c1e38485110a) (w 0x484390824f03f2 0x3dc1cc4195844e 0x159c14d85970b32 0x2b8c12c860f06d2)) (q (w 0x237c47588ed01c2 0x5f40af81951102 0x1df439080110042 0x290c0c289290242) (w 0x4fa07bc2270306 0x14ec442882910aa 0x1cc1c680b3158e 0x484390852d04b2)))))))) (q (q (q (q (q (q (w 0x1d2c49480c3127a 0x2282082c105030a 0x41409fc8e30496 0x2cc1ed820c820b) (w 0x23b40708141025a 0x213446888a5104a 0x48439081051102 0x23aa082c0c3127a)) (q (w 0x5f40af8105049e 0x3dc11380110042 0x22fc0fb825881ef 0x26413f81868283) (w 0xc140f382690472 0x140c3b1815e8133 0x26447185910ba2 0x29645714099806a))) (q (q (w 0x4843c6875b0132 0x60c52181851252 0x33400f81ba8133 0x9d4037815d0116) (w 0x79c012827f0486 0xc1456382e70592 0x4843ad852d0abe 0x61449480c3127a)) (q (w 0x3a00fc105027e 0x159c14d8503091a 0x183c09c820706d2 0x237c47680e115c6) (w 0x1c8400f8881114a 0x61449481210f1a 0x2cba007c1831486 0x3c45388eb12b2)))) (q (q (q (w 0x8404c876302be 0x3dc09087210022 0x85a007c2030172 0x6bc14c82130a5a) (w 0x7e0b081ad165a 0x2be40a9806f026d 0x1cc1cd88850e3e 0x8ea012c01703da)) (q (w 0x200c2c8812d07ee 0x7c01288e30806 0x4401880c3127a 0x1c00b82030042) (w 0x4b2012c00f0be6 0x237c47686ed031e 0x7c01288070016 0x99c10180210022))) (q (q (w 0x9600785f3000e 0x99204cc4610e3d 0xda42708487037e 0x1d8c04c88850fea) (w 0x5c0038025044e 0x24f409087210be6 0xc410180210186 0x17cc00f4025801e)) (q (w 0x7e11380210022 0x26605f81b30fd5 0x13440a9815d0a16 0x14b426b80b30736) (w 0x221445488e3165e 0x30c49e81210e42 0x92c40140b9844e 0x2e4066c0731142))))) (q (q (q (q (w 0x14143f340b9844e 0x4b41ac83db0366 0x23b407088070166 0x7c05c8881114a) (w 0x30c49e822701e6 0xc410180210022 0x1dca00fc025001e 0x107c0cc82b103d6)) (q (w 0xe6c26884cb02a6 0x14b426b843b0166 0x238c1028b2f00a6 0x1c8444288551152) (w 0x1c14061893d0242 0x3340c18a43030a 0x22a407f809880a7 0x41c0444099910a))) (q (q (w 0x6c3fa87ff0113 0x21cc44e80888173 0x22600d80b90496 0x4d4204812d1005) (w 0x70402685910112 0x4843ad872100a6 0x22607287e680a7 0x220445280ff0336)) (q (w 0x5740cc809900a6 0x1d8c079832902a6 0x440108025003e 0x80c061893d0062) (w 0x20a2007c00f0bfe 0x504460401f80e6 0x34426685cc804b 0x1fd2018c107019e)))) (q (q (q (w 0x14e4418885078e 0x171a007c013001d 0x26626688850d42 0x3ea05cc62311c1) (w 0x2212066c3150632 0xbea067c87d00e6 0xa842fe40d19336 0x16a072c013001e)) (q (w 0x8543a58765135a 0x89c0898017030a 0x99c1508277053a 0x4dc1cd80f9055e) (w 0x3c0b58289014e 0x16c0e9828a80b7 0xa2401784cf09ae 0x2da017c00f02d6))) (q (q (w 0xab202dc00f02d6 0x1bc03b891b034a 0xe4420f8b4100e2 0xca4151825b14aa) (w 0x1c5c383816b002e 0x16c00782a100ca 0xbc02d819d005e 0xbe007816b0542)) (q (w 0x19a038c2af0041 0x89c10b8a55083e 0x5ac19482e50546 0x226c1ad88c110ee) (w 0x19438b88bf002e 0x3c038805b0542 0x3e07285f5005e 0x59c1b18c6508f5)))))) (q (q (q (q (q (w 0x10b451f860b02c6 0xca412d85fd001e 0x640a284ce805f 0x4dc0b1836d07e6) (w 0x3c01780a50bfa 0x13b401684d0805f 0x83c086812a805b 0x6dc193805d0532)) (q (w 0x7d40dc80650d2e 0x26411380d1001e 0x290c20f800f005a 0xca41188a550306) (w 0x252016c02f04f6 0x208a017c0a30492 0xaa200fc821003e 0xdfc081405b8616))) (q (q (w 0x8c4276863500c6 0x21fc067888080c7 0xdb400c847a80cf 0x1c7c02e8017094a) (w 0x19434b819901f2 0x7e00f88248033 0x29403180670032 0x54c007816d04b6)) (q (w 0x18e1188227005a 0x2e2038c16d04b5 0x12942e380f50322 0x2afc20f847d0006) (w 0x173c081837f1672 0x290c2768bc10c6a 0x1cc3e040038306 0x1de05f87c50f86)))) (q (q (q (w 0x6640cd805d036a 0x7c032869702ba 0xe001806701a2 0x15c1138153001e) (w 0x18e1188063005a 0x5b400784ed01a9 0x220204ac02d00c6 0x79c43e887f060a)) (q (w 0x1bc13b82690032 0x24a4032869702ba 0x157c0ea4099830a 0x1d6c04c8821104a) (w 0xd4146827f0242 0x18c0748153001e 0x220201ac095005a 0x220c43f8885049a))) (q (q (w 0x5ec28580ee8133 0x914123809902fe 0x13407381bb0cf2 0x77c15580030382) (w 0x664018801b1616 0x1a1c0a9800f02ba 0x290c03286970242 0x18c07480350306)) (q (w 0xb40b0809502be 0x3a401a809503ea 0xac13e400380c6 0x6d407840298052) (w 0xae00b821d0332 0x1844017834b0ae5 0x11c15e82a503ae 0x1bc142832701f6))))) (q (q (w 0xddc00f80df0116 0x3c2f9808d000e 0x1da016c057044e 0x6e4181808b041e) (w 0x3cc00f806701a2 0x89c01680650d2e 0x9ec05b8003001e 0x1740cc402d8652)) (q (w 0x3cc0db801f00ce 0xc00782270462 0x5ca017c02d02a6 0x204c14382990446) (w 0x3c40cc83251042 0x3c00185f3036e 0x1b440b6802f02a6 0x17c02d0186)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1058472368484368430),(1,1117019163640184878),(2,1040449173210783790),(3,2072790),(5,1204336),(7,15436873774),(8,15705309290),(9,183),(11,14362787926),(12,557135586304840608962486460442),(14,58830784421895),(15,9298212981916859449374),(16,128657893621806),(17,927841040919289871),(18,9298212981921289076778),(19,7600770207383070752783),(20,129201811284014),(21,68009973487628028165218330),(22,1035927980457803822),(23,1035941725963796526),(24,111834272426507666664382483),(27,579425458335458254081504100399),(28,1008903633913626654),(30,2515283741154743727621145616498722),(31,1417262),(32,7140032177226853706167307669209185),(33,1040445324785672238),(34,1135036308512653446),(36,136349039394862),(40,262474420197709230964178378775),(41,871585959133948236627526213686),(43,11611234350),(44,123159664623712),(45,100067572056210),(46,1013393482733314071),(47,16711598166),(48,4169428061659701960721),(50,428),(51,9298212981918470160426),(52,69520835506133846121111594),(53,43433863667738),(54,1657452763560935472),(56,94018647146542),(57,563012083009773610),(58,111229772298932143987752990),(61,7600878292668978028559),(62,29319698112943136233086993),(64,871585959134137419700867399777),(66,9298276029016866521177),(68,7516389392),(69,2080555022),(70,15101247511),(71,968361341395017863),(72,79724190687278),(73,416),(75,931005871208248034624132538424),(77,138554237534415),(78,1139539912771100814),(79,9187406389748275994639),(80,544983939262373913),(82,113809051148334),(84,99517681762351),(85,7600707155339020124207),(86,1117015867252408409),(87,1139477232688226329),(88,123614399202678192780468234),(89,58830449360938),(90,12416630954),(93,13651284237615280922674),(94,15771844747),(96,6715177846113636163609),(97,432),(98,15052993577442018426905),(101,68727597793372),(102,101716369694873),(104,9298212981920080969770),(105,247603725516224686323537100806),(107,74959230671850170397155358),(108,1585329197751697425),(109,896306371543924375888534757391),(110,9298122869241979609168),(112,128658296406115),(113,138554237567183),(117,711647909250457630),(118,6510313560),(121,2072825),(125,98967590625448),(126,129207784521774),(128,1657386792527724592),(132,120960642089162),(136,1657386792527921200),(138,571990866776062484439521026070),(139,193520556802128),(140,139103925878954),(141,968387730009702535),(142,3416427),(143,9150593984538038681654),(144,413),(145,9298275989426595823645),(147,166029410197518),(148,15503638614),(149,30790016974870),(150,68725986951197),(151,2072807),(152,129206508961819),(153,68009604453651418717520008),(155,113813010727054),(157,931007081019862663705383075870),(158,13872514559911041753144),(161,1360113478899384334),(163,963870386016215063),(164,129206576603278),(165,1360113478899417102),(166,1360112928808026126),(167,98967925932078),(168,5801383232611605322589629940228122),(171,544988887064502294),(172,1058459725308936346),(173,128654807236655),(174,157232243359758),(175,138555109376028),(178,1396146674501828646),(180,9150598470543735128232),(184,26391433527334),(185,1396146124410372118),(186,13356433585953380851754),(187,8265069173412978876431),(188,69519949954314326900072490),(192,264949393471234821048244518918),(193,420),(194,424),(196,1787947744971800582),(198,1823976541990764550),(200,544999332492271641),(201,1824012830304206920),(203,193140409412957761349448032266),(204,2080587798),(207,309519165997517732022256468002),(212,544988887064698911),(216,1040431580085157911),(222,80273610948643),(225,463901001343385614),(226,58830784872486),(227,14942425704640249831496),(228,94018043199622),(229,98416089710726),(230,124804368777350),(231,4237642504136466491770432380115204790121078818),(232,14905419600110310195234),(237,15089589791726120427526),(238,544999334170386520),(240,99740328185363323681062922),(241,563012083009585200),(242,194620672491619),(244,33800682143498843775908235369592869467923790790690),(247,569520125518051638359177748527),(249,15705161875),(253,127004935774254),(254,113254932348944),(255,127004801294382),(256,68725987016733),(260,932356183070220359),(261,1117015863091576921),(267,693613173064220714),(268,1117015866715603032),(269,128104447197230),(271,1117005967486885980),(272,76170591488719520159883294),(274,1288055334031802385),(278,66526292402201),(279,11879456814),(280,15771983918),(283,11476754478),(287,1053936882281431087),(288,1135036313881927827),(293,563012082338488349),(295,76171477256676090521149482),(296,130307899875475),(297,1855545175393804336),(298,463901001410535438),(300,59380809392170),(301,94018043166766),(302,14362951819),(305,941321049181347888),(307,1695883),(308,93469629595694),(309,47832447049754),(311,97318255845422),(312,11879653422),(313,86444468707080061974528014),(316,87421510377614),(326,96768433020974),(327,1053959972092993583),(328,932341891030196270),(329,1053939631060500527),(331,129202750808110),(336,14429708334),(339,24831107122),(340,100067639189650),(349,1072091135083769661873400815641),(363,8264825971336050040848),(373,1035907085977919535),(385,123698749366295),(386,13208413754460539248678),(428,123159127916625),(435,8486322008206566809616),(441,11142297321521979711530),(458,1035927977369919527),(469,129207784620237),(483,12987070844371909402653),(485,86871150166046),(524,1013427028308377744),(545,8634040110076361064586),(556,13577366650333239771216),(561,9298167931629888307354),(568,9150296712869919252510),(576,1859783),(596,3481903),(614,1053968768856514614),(638,109417084888105861599985738),(640,711647913478316047),(642,10551974489564368805902),(645,1288059732078313497),(649,100067638984850),(663,1917155),(691,13208413748962376736809),(695,1135043456143368222),(696,130872049792955087795208206),(698,136355079848104),(713,1666400588180938805),(728,11142342353119804121105),(843,3514655),(852,30225064158939170161885194),(857,3449191),(865,16711590064),(872,3547447),(884,711649014735487006),(903,1053922586415644778),(906,891791900586811473),(911,1288077325875011610),(933,3481963),(939,13208350699117684908079),(950,139104597393589),(977,1728659),(1172,3481959),(1177,6715263390866586460175),(1182,3547423),(1186,1261611),(1201,3514721),(1202,9298086840441269624910),(1203,3449143),(1211,14094516383),(1227,819735405792378934),(1247,13356005721448725102666),(1266,129207784136843),(1268,932332544376094859),(1269,968388282986668167),(1273,13208413754460270542886),(1274,9297861628024039546959),(1281,1053929181136314398),(1303,9150593954294085918775),(1305,1040445877024571527),(1311,14430060691),(1313,3449203),(1319,5829855740959857762334),(1326,1666400589724663858),(1337,968387732895285383),(1350,12416622746),(1353,1507377),(1356,1392787),(1357,13208332681418425950255),(1361,1884387),(1377,98416425255046),(1382,11437373169657520209951),(1393,111834936590387714158624818),(1400,12349448346),(1411,129207784562858),(1413,12215287978),(1426,14020088512500718198876),(1437,129207717511373),(1441,963870386486960267),(1443,117661301424274),(1465,101717040644242),(1467,1135036313881641130),(1468,927828394320977935),(1488,139104865845428),(1501,8634004066435935133834),(1509,1053969871657287846),(1535,136355079921832),(1543,1117015867252736089),(1555,14094123101),(1561,9298086833846011830353),(1570,711630868967972894),(1571,9298276032309361516649),(1593,86871687036958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2517968 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6640ae805d00f5 0xaea01ac0650d2e 0xa6c17b832f0bb2 0x84412180550d52) (w 0x280c22c81e3137e 0x20943e68c450fda 0x208c40b801f1052 0xd440e88211026)) (q (w 0x1d2c01781b9036e 0x30c09081850eb6 0x54c001800f01e6 0x6016800102c2) (w 0x4c00081ab001d 0x57400d81988003 0x239a001c0650d2e 0x86c2ba400f849e))) (q (q (w 0x2941f9855b0726 0x110a00dc1ff06de 0xb611b80010bee 0x8bc5e5871500d9) (w 0x7fc1b780a504fe 0x8c4000825b00b6 0x20456680d6805f 0xcf414882f5019a)) (q (w 0x4bc02b81fb04e2 0xd611880210bee 0xbc41281a911d5 0xa6401a80fb054a) (w 0x17dc00b832700ae 0x1b4403289630002 0x84090875b0186 0x2ffc5e5402f8462)))) (q (q (q (w 0xa9412d836f1466 0xcf41378271029e 0x4ac0b982f503ce 0x30c368802f011a) (w 0x42fb83270532 0x2ec592402f8462 0x220c440887f110a 0x60c017878d1486)) (q (w 0x4bc19382990242 0xb4017c2310002 0x8c40178bbb0462 0xb61948327046e) (w 0x220a017c05310ed 0x1c201ac82704d6 0x14bc01680010036 0xac0a8401b8462))) (q (q (w 0xae00b80650d2e 0x132c08481b90831 0x15fc01084d70736 0x20a42c8824b164a) (w 0x208c40b87ed025e 0x5c01a802b104a 0x54c00081610bee 0x1d2c090878d044e)) (q (w 0x8c4016801b030a 0x8609780008037 0x3e40ae806f0075 0xd603281990d2e) (w 0x5b40b781cd01f9 0xb40008043075a 0x4bc022403b8036 0xb40b7816d0002))))) (q (q (q (q (w 0xd601a8038808b 0x15bc23881910f99 0x2cec099802b1026 0xc9405a82bf006a) (w 0x842fb80171616 0xa413480490066 0xa3402281ff052e 0x6c01681530002)) (q (w 0x9ac00b40218076 0x10c2fb89970dd2 0x9e01382728053 0xac5e58075102d) (w 0x17dc13480330122 0x1a5c3ad802703fe 0x9fc01480650242 0x40b6816f051a))) (q (q (w 0x8400d802d02a6 0x42f880010bf2 0xa8401f80048037 0xd9a000c0010036) (w 0x53407583950b62 0x6142548b7900d2 0x95c128823e800b 0x17cc00680011742)) (q (w 0x6e19380070552 0x67c0e7402181c6 0xa65518240804f 0x309c2968b2511c5) (w 0x3c090878d042e 0x440c18a4315c6 0x5a419387a30532 0xa4149823f03b2)))) (q (q (q (w 0x89c0008513001a 0x27d44b2400f8036 0x70a014c21f0246 0xa445f887702ee) (w 0x40dc815f0366 0x89c0d780048053 0x89c01480048057 0x400d800f0056)) (q (w 0xc6c14a833c801f 0x3ec01080050053 0x3c1138001046a 0xbd4566805e800b) (w 0x8fc1938af10532 0x7c033800f04ce 0x60c4b3801b044e 0x110a010c001000a))) (q (q (w 0xe6c2f981f304ba 0x237447185910afe 0x3440bc80870386 0x7c0c2874b0042) (w 0x6c007800500ce 0x161948001044e 0x238c4748c470ead 0x9840b9400f910a)) (q (w 0x22c028815c8037 0x12a40328697024e 0xbe40b24021830a 0x14e40e8402b8536) (w 0x14b43ab818d0ace 0xc4085822b0452 0x22c09381c30042 0x290c0c289290952)))))) (q (q (q (q (q (w 0x60c4b381f10056 0x166402780d28043 0x70c12c80b3003a 0x27ac011401d8302) (w 0x9fc054814b0192 0x8e1138007067a 0x12a4015ca9306e5 0xef40c9402d830a)) (q (w 0x32c3988569086a 0x16740f281010222 0x29740f485c90502 0x259c090875b0ba2) (w 0xce0c18a43054e 0x80412981db0189 0x1f8c45f88030a16 0x6cc0dc81af04fe))) (q (q (w 0x1f0401988e10d86 0x211446f88e30b62 0x1a5c09082ab005a 0xa9c0c284a900ca) (w 0x5600a81831486 0x8c00a802b1041 0x8f414c82a50396 0xca45468327044e)) (q (w 0x40c284a9000a 0x3043fa40158aee 0x6e40d787d510ee 0x1ed401188850366) (w 0x8f415285b10392 0xca45468327044e 0x204c44081850952 0x560008005002a)))) (q (q (q (w 0x77c0ad82c10ed9 0x1f0c0dc80108047 0x1fa2019c0730057 0x440d98035860a) (w 0x16c18180ff0152 0xcac14c82a502e6 0x3c0308033044e 0x60c4b381851252)) (q (w 0x72007c1f10046 0x842b3829f0106 0x23b407088e515c6 0x3c42688d111d6) (w 0x290c0c289290556 0x5d2007c0230306 0x135c2c881850e96 0x237c47188dd164a))) (q (q (w 0x23844a281210f1a 0xdca007c023001e 0x76361827f128a 0x12c0aa80b10189) (w 0x142c10082530a0a 0x238c3f188bf1006 0x7442288c911be 0x2a40d981b9035e)) (q (w 0x8c00786c304fe 0x12a403286970242 0xdf40cb400f830a 0xc1400e88268043) (w 0x2084412882303e2 0x61449484a9001e 0x8c4a28066801f 0x140008015001e))))) (q (q (q (q (w 0x3e0f88170800b 0x560c284a90295 0x763e081b30fc5 0x1fac019c13d0fd1) (w 0xe617a83150fce 0x77c5bb82270059 0x5c00e85f30072 0x1df4551871f01fe)) (q (w 0x1a5c0cc82250242 0x4002815300ca 0xe604d8872805b 0x54c551806b005a) (w 0x27a016c001000a 0x95406380c90292 0xee361827f0152 0x6dc40d848d004d))) (q (q (w 0x77417f837b0f9a 0x4ec2af89f305fa 0x7c401d88270ade 0x20844098829104a) (w 0x24a4016880d103a 0x6143ad877d0f1a 0x9e15580010242 0x1f9a016c09b1141)) (q (w 0x1fac17a83190066 0x3c13f833d0632 0x2c2c113823501f6 0xb42f981210efa) (w 0x2a8c38f80ff002e 0x1a5c0cc806b004e 0x4002815300ca 0x54c551806b0072)))) (q (q (q (w 0x4ea016c001000a 0xa40d98827149e 0x8d400780fb01d6 0x1df44128821044e) (w 0xb44098b0b0242 0x52007c001004e 0x27400b401580de 0x5740378199021e)) (q (w 0x140a980650d2e 0x29cc0e44027801e 0x27940b683ad160e 0x89401381fc8053) (w 0x1940cc869701fe 0x140a9800100d6 0x89c02d8324804f 0xb60a1814d04fe))) (q (q (w 0x70c01682271531 0x2a8c014402d83e2 0x209a014c007000a 0x1f341e580af01e6) (w 0x1bc0148b790366 0x20840c284a9005a 0x9e0078001004e 0x1a5c0ae806f0051)) (q (w 0x54c035806510e6 0x1400780011026 0x89400e400f804e 0x19434b819901fe) (w 0x65a013c1530002 0x1ebc3ab81c50ac2 0x65a014c1f10f86 0xdc3ab837d037a))))))) (q (q (q (q (q (q (w 0xb60c289290e1e 0x6cc00885f30069 0x224014802d0032 0x614494816d02de) (w 0x66407f822500d6 0x5c0ae807f00de 0x54c03286970e3e 0x842a7401983e2)) (q (w 0x24a442680e11536 0x9a016c1f1030a 0x4002800f0032 0x1d5c01081c48033) (w 0x7c400c88a3106a 0x1ac0c28929004e 0x1a5c0ae807f0332 0x140a9800f00ca))) (q (q (w 0x71c08b40198002 0x9542b885b70796 0x258c061800502a6 0x7c40e2837d00ca) (w 0x207400f822903a2 0x290c4148a030b26 0x20942b1880d0306 0x61449488230eae)) (q (w 0x400c8821001e 0x97c13183ee8043 0x26fc1cd802100de 0x6143a58825003e) (w 0x7141ab88291406 0x20840f8800f1046 0x8200fc0010032 0x7c40b882501b6)))) (q (q (q (w 0x20a450181850e96 0x7c40078823038a 0x6600080191042 0x1f3c00fc03d0389) (w 0x6cc11387e50fbe 0xb401180291616 0x3fc30981851252 0x3fc00e81f100fe)) (q (w 0x664112806b02ba 0x4061893d02a6 0x7c1138118803b 0x203440e882303e2) (w 0x64309801d1042 0x660078001000a 0x8c585822703c1 0x1ac43f887d099a))) (q (q (w 0x66401881890df6 0x57403f81831486 0xc41780c3127a 0x54c00080191026) (w 0x154a001c00f000a 0x97c080839b0412 0x19c2c889bf04c2 0x1acc090875b1102)) (q (w 0x1334049811d0306 0x2214037887f10fa 0x1ac0ae88730006 0x30c49e80191026) (w 0x4002800f02a6 0x24f438f81288007 0x4bc00140058186 0x22c0878128801f))))) (q (q (q (q (w 0xa00ec0030033 0x88440d401f8be2 0x206411687cd036e 0x205c00f88270bee) (w 0x760078003003a 0x8b444d81b70fb1 0x17dc3fc8017078e 0xc03281af12c6)) (q (w 0x229c00788a916f2 0x740008087003e 0x20641e383ca8043 0x209c0d785f70fda) (w 0x20a40328963003e 0x400e8b790042 0x1200ec00f0006 0x7e00c806f0262))) (q (q (w 0x1fac0ab81b7118d 0x43c2f888ef045a 0x72010c5f7002e 0x15fa00fc003003e) (w 0xc9c1cd82990036 0x1b440378001026e 0x1644049811d0186 0x62c03c802b02a6)) (q (w 0x8400c801f000a 0x4001800f003a 0x230c05681148037 0x17c400d85010372) (w 0x642fb80050316 0x16001801d0002 0x31cc1e381ad0fd9 0x17c4413822d0f9a)))) (q (q (q (w 0x17dc09088190e42 0x3c00180051052 0x55c0d681b0800b 0x204c2f88883005e) (w 0x17dc00b806512c6 0x51c045401990ee 0x640dc81b71266 0x17dc00788130002)) (q (w 0xe00980050006 0xca2002c233051d 0x2b0c0d0400f8392 0x5200cc0010156) (w 0x561948279044e 0xca415481df047d 0x3a00dc009064e 0x30cc03e401d817a))) (q (q (w 0x231c04288a90f92 0x69c00c8326803f 0x144a00cc003017a 0xa010c0130046) (w 0x1040124023834e 0xca40d185f3044e 0x1944b18003034a 0x6401180010042)) (q (w 0x69c05540218bee 0x8400681250342 0x3a006c0030002 0x160008329000a) (w 0x640f98019001a 0xcf405482a8801b 0x23c009832716e6 0xc00680010012)))))) (q (q (q (q (w 0x86405087dc801f 0xe6c00f812d023e 0x5c0af8c0f168e 0x3740f7401986b2) (w 0x1c1ac80190be2 0x240d18013002e 0x340d381a5001e 0xc0b580030002)) (q (w 0x741d68a3e8013 0x3600180090236 0x85c00a852d05d5 0x89c00082670392) (w 0x69c19382990652 0x17dc00880090006 0x24001811b001a 0x562006c00302d6))) (q (q (w 0x118c1a483ab0902 0x240068007075a 0x27a2007c0030346 0x12008c0131686) (w 0x162002c00d001e 0xbc0768a2f012e 0x1c2a385f10416 0x2a00ac013002e)) (q (w 0x1c8407682d701b2 0x13f400980170242 0x25dc613839b002a 0x69c00381a30f46) (w 0x474090877d0e42 0x694006800f0126 0x4400d8003000a 0x4c0018001001e)))) (w 0xc0b5800d0012 0x40d580028003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h57 h59 h61 h80 h93 h94 h95 h96 h97 h109 h111 h119 h120 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2517968 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3954,(R u1 Z8 1),(R u1 Z8 1)⟩,Z964,Z2021,Z3085⟩,⟨⟨Z315,(R Z4046 u120 120),Z315,Z315⟩,Z1186,Z2226,Z3439⟩,⟨Z519,Z1410,(R u63 Z2388 63),Z3680⟩,⟨(R Z697 u16 16),(R u34 Z1810 34),(R (R Z2726 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3975,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),(R u57 Z2067 57),Z3196⟩,⟨⟨Z343,Z4108,Z343,Z343⟩,(R Z1256 u29 29),Z2254,Z3493⟩,⟨Z547,(R u93 Z1490 93),Z2472,Z3758⟩,⟨(R (R Z776 u95 95) u111 111),Z1868,Z2778,Z3883⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,Z1076,(R u98 Z2145 98),(R u63 Z3266 63)⟩,⟨⟨(R Z377 u16 16),Z4136,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1323 82),Z2275,Z3559⟩,⟨(R Z586 u16 16),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),Z2885,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4025,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1141,Z2183,Z3333⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1366 u59 59),Z2345,Z3613⟩,⟨(R u109 (R u93 Z654 93) 109),Z1769,Z2653,Z3829⟩,⟨(R u82 Z912 82),(R Z1982 u55 55),Z3003,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z2028,(R Z3094 u59 59)⟩,⟨⟨Z323,Z4081,Z323,Z323⟩,Z1201,Z2231,Z3452⟩,⟨Z525,(R u96 Z1421 96),(R u63 Z2401 63),Z3688⟩,⟨Z724,(R u98 Z1826 98),(R (R Z2748 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3980,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u109 Z2091 109),(R Z3200 u61 61)⟩,⟨⟨Z347,Z4113,Z347,Z347⟩,(R Z1285 u121 121),Z2258,Z3517⟩,⟨Z556,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨(R u80 Z812 80),Z1881,Z2799,Z3895⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4007,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1083 18),(R u98 Z2154 98),(R u63 Z3272 63)⟩,⟨⟨(R u80 Z399 80),Z4141,(R u80 Z399 80),(R u80 Z399 80)⟩,(R Z1337 u94 94),(R u109 Z2320 109),Z3574⟩,⟨(R Z591 u16 16),(R u98 Z1735 98),Z2597,Z3805⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1936 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3917⟩⟩,⟨⟨⟨Z262,Z4029,Z262,Z262⟩,(R Z1154 u55 55),(R Z2195 u59 59),Z3341⟩,⟨⟨Z460,Z4161,Z460,Z460⟩,(R u123 Z1371 123),(R u109 Z2356 109),Z3635⟩,⟨(R u109 Z659 109),Z1782,Z2664,Z3833⟩,⟨Z922,Z1988,(R Z3012 u121 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),Z2041,(R Z3123 u128 128)⟩,⟨⟨Z332,Z4093,Z332,Z332⟩,(R u96 Z1216 96),Z2239,Z3462⟩,⟨Z534,(R u96 Z1427 96),Z2436,Z3716⟩,⟨(R Z746 u16 16),(R u98 Z1836 98),Z2755,Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u93 Z1051 93),Z2117,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨Z357,Z4118,Z357,Z357⟩,(R u18 Z1297 18),Z2266,Z3536⟩,⟨Z561,Z1520,(R (R Z2538 u97 97) u121 121),Z3773⟩,⟨(R u96 (R u80 Z819 80) 96),Z1894,Z2870,Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1095 18),Z2166,Z3320⟩,⟨⟨(R u1 Z421 1),(R Z4145 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1344,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3579⟩,⟨Z615,(R u98 Z1740 98),(R (R Z2619 u55 55) u59 59),Z3810⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1943 98),(R u57 Z2966 57),Z3921⟩⟩,⟨⟨⟨Z302,Z4036,Z302,Z302⟩,Z1161,(R u123 Z2204 123),Z3385⟩,⟨(R Z506 u66 66),(R u123 Z1383 123),(R u109 Z2361 109),Z3642⟩,⟨Z671,(R Z1794 u97 97),(R Z2695 u120 120),Z3841⟩,⟨Z935,(R (R Z2008 u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3970,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z998 82),(R Z2060 u120 120),Z3191⟩,⟨⟨Z336,Z4103,Z336,Z336⟩,Z1235,Z2243,Z3467⟩,⟨Z543,(R u96 Z1437 96),(R Z2458 u16 16),Z3724⟩,⟨(R u80 Z751 80),Z1850,Z2762,Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3995,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u93 Z1064 93),(R u34 Z2126 34),(R u63 Z3236 63)⟩,⟨⟨Z369,Z4123,Z369,Z369⟩,(R u18 Z1308 18),Z2271,Z3542⟩,⟨Z565,(R u63 Z1573 63),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1910 34),(R Z2880 u55 55),Z3906⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4017,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2174,Z3325⟩,⟨⟨(R u65 Z440 65),Z4151,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1355,Z2341,Z3601⟩,⟨(R (R Z644 u29 29) u45 45),Z1751,Z2636,Z3823⟩,⟨(R u82 Z906 82),Z1959,(R u57 Z2972 57),Z3928⟩⟩,⟨⟨⟨Z308,Z4042,Z308,Z308⟩,(R (R Z1179 u95 95) u119 119),(R u123 Z2216 123),Z3412⟩,⟨Z512,Z1398,(R u109 Z2365 109),Z3661⟩,⟨Z691,(R u34 Z1800 34),Z2707,Z3849⟩,⟨Z949,Z2013,(R u127 (R u123 Z3062 123) 127),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3955,(R u1 Z9 1),(R u1 Z9 1)⟩,Z966,Z2025,Z3091⟩,⟨⟨Z317,Z4048,Z317,Z317⟩,Z1188,Z2228,Z3445⟩,⟨Z520,Z1414,(R u63 Z2390 63),Z3683⟩,⟨(R u80 Z701 80),(R u34 Z1811 34),Z2733,Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3976,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),(R u57 Z2074 57),Z3197⟩,⟨⟨Z344,Z4109,Z344,Z344⟩,(R u93 Z1262 93),Z2255,Z3495⟩,⟨Z550,(R (R (R u93 Z1494 93) u94 94) u95 95),(R u80 Z2474 80),Z3759⟩,⟨(R u96 (R u80 Z806 80) 96),(R Z1874 u45 45),Z2779,Z3884⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4004,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1077 18),(R u98 Z2148 98),(R u63 Z3267 63)⟩,⟨⟨(R Z378 u16 16),(R Z4137 u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,(R u82 Z1328 82),(R u109 Z2307 109),Z3560⟩,⟨(R Z587 u16 16),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R u57 Z2920 57),Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1146,Z2188,Z3335⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),Z2348,Z3620⟩,⟨(R u93 Z656 93),Z1777,Z2654,Z3830⟩,⟨(R u82 Z914 82),(R Z1983 u55 55),Z3004,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),Z2030,(R Z3096 u59 59)⟩,⟨⟨Z329,Z4085,Z329,Z329⟩,(R Z1203 u32 32),Z2233,Z3456⟩,⟨Z529,Z1423,(R u63 Z2402 63),Z3697⟩,⟨Z735,(R u98 Z1827 98),(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3981,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,(R u109 Z2097 109),(R Z3201 u61 61)⟩,⟨⟨Z349,Z4115,Z349,Z349⟩,Z1288,Z2261,Z3524⟩,⟨Z557,(R (R (R u93 Z1498 93) u94 94) u125 125),Z2488,Z3763⟩,⟨(R u96 (R u80 Z813 80) 96),(R u109 Z1886 109),(R Z2801 u120 120),Z3896⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4008,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1087 18),(R u98 Z2157 98),Z3317⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,Z1341,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3575⟩,⟨(R u80 Z592 80),(R u98 Z1736 98),Z2604,Z3806⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1937 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z4030 u120 120),(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1155 u55 55),(R Z2196 u59 59),Z3342⟩,⟨⟨Z471,(R Z4163 u120 120),Z471,Z471⟩,(R u123 Z1376 123),(R u109 Z2357 109),Z3637⟩,⟨(R u109 (R u93 Z660 93) 109),Z1789,Z2665,Z3835⟩,⟨Z925,Z1997,(R Z3013 u121 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3964,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),Z2042,Z3177⟩,⟨⟨Z333,(R Z4095 u120 120),Z333,Z333⟩,(R u96 Z1222 96),Z2240,Z3463⟩,⟨Z539,Z1428,Z2437,Z3719⟩,⟨(R Z747 u16 16),(R u98 Z1837 98),Z2756,Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u93 Z1057 93),(R u34 Z2119 34),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z359,Z4119,Z359,Z359⟩,(R u18 Z1299 18),Z2267,Z3538⟩,⟨Z562,(R (R Z1521 u29 29) u32 32),(R (R Z2539 u97 97) u121 121),Z3774⟩,⟨(R u96 (R u80 Z820 80) 96),(R u109 Z1898 109),Z2871,Z3900⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1100,Z2170,Z3321⟩,⟨⟨(R u1 Z424 1),(R Z4146 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1346,(R (R u109 Z2327 109) u125 125),Z3581⟩,⟨Z618,(R u98 Z1742 98),(R (R Z2620 u55 55) u59 59),Z3813⟩,⟨(R u82 Z901 82),(R u98 Z1948 98),(R u57 Z2968 57),Z3922⟩⟩,⟨⟨⟨Z304,Z4038,Z304,Z304⟩,Z1167,(R u123 Z2210 123),Z3395⟩,⟨(R Z507 u66 66),(R Z1388 u95 95),(R u109 Z2362 109),Z3644⟩,⟨Z676,(R Z1795 u97 97),(R Z2696 u120 120),Z3842⟩,⟨Z937,(R (R Z2009 u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3972,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R Z2061 u120 120),Z3192⟩,⟨⟨Z340,Z4105,Z340,Z340⟩,(R u57 Z1239 57),Z2250,Z3488⟩,⟨Z544,(R u96 Z1438 96),(R Z2459 u16 16),Z3745⟩,⟨(R u80 Z752 80),Z1852,Z2767,Z3880⟩⟩,⟨⟨⟨Z139,Z3996,Z139,Z139⟩,Z1065,(R u34 Z2128 34),(R u63 Z3246 63)⟩,⟨⟨Z372,Z4133,Z372,Z372⟩,Z1311,Z2272,Z3543⟩,⟨Z569,(R u96 (R u80 Z1649 80) 96),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R u80 Z825 80),(R u34 Z1911 34),(R Z2881 u55 55),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1129,Z2175,Z3327⟩,⟨⟨(R u65 Z443 65),Z4152,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1363 u59 59),Z2342,Z3602⟩,⟨(R u109 Z648 109),Z1763,(R Z2643 u119 119),Z3826⟩,⟨(R u82 Z907 82),Z1962,Z2977,Z3929⟩⟩,⟨⟨⟨Z309,Z4043,Z309,Z309⟩,(R (R Z1180 u95 95) u119 119),(R Z2218 u111 111),Z3427⟩,⟨Z516,Z1402,Z2367,Z3665⟩,⟨(R Z692 u16 16),(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨Z950,Z2016,(R u127 (R u123 Z3063 123) 127),Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3956,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z967,Z2026,(R Z3092 u59 59)⟩,⟨⟨Z318,Z4049,Z318,Z318⟩,Z1192,Z2229,Z3446⟩,⟨Z522,(R Z1415 u32 32),(R u63 Z2392 63),Z3684⟩,⟨(R u80 Z710 80),(R u34 Z1813 34),Z2736,Z3862⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3977 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),(R u57 Z2080 57),(R Z3198 u61 61)⟩,⟨⟨Z345,(R Z4110 u120 120),Z345,Z345⟩,(R u93 Z1267 93),Z2256,Z3496⟩,⟨Z551,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R u80 Z2476 80),Z3760⟩,⟨(R u96 (R u80 Z809 80) 96),(R Z1877 u45 45),Z2787,Z3885⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4005,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1081 18),(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨⟨(R Z379 u16 16),Z4139,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u82 Z1329 82),(R u109 Z2309 109),Z3570⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2587 82) 98),Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),Z1929,(R u57 Z2922 57),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z249,Z4027,Z249,Z249⟩,(R Z1151 u55 55),(R Z2191 u59 59),Z3337⟩,⟨⟨(R u65 Z452 65),(R Z4158 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1369,Z2349,Z3632⟩,⟨(R u109 Z657 109),Z1778,Z2655,Z3831⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1984 u55 55),Z3007,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3961,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z974 18),Z2031,(R u123 Z3101 123)⟩,⟨⟨Z330,Z4088,Z330,Z330⟩,(R u96 Z1210 96),Z2235,Z3458⟩,⟨Z530,(R u96 Z1425 96),(R Z2404 u45 45),Z3703⟩,⟨Z736,(R u98 Z1828 98),(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3982,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1044 u29 29),(R u109 Z2103 109),Z3220⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,(R u18 Z1290 18),Z2262,Z3528⟩,⟨Z559,(R (R (R u93 Z1499 93) u95 95) u125 125),(R u57 Z2499 57),Z3764⟩,⟨(R u96 (R u80 Z815 80) 96),(R u109 Z1892 109),(R Z2802 u120 120),Z3897⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4009 u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1089 18),(R u98 Z2160 98),Z3318⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1342,(R (R u109 Z2324 109) u111 111),Z3577⟩,⟨(R u80 Z596 80),(R u98 Z1737 98),(R (R Z2615 u55 55) u59 59),Z3808⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1938 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z3919⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4032,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2198,Z3351⟩,⟨⟨Z472,(R Z4164 u120 120),Z472,Z472⟩,(R u123 Z1377 123),(R u109 Z2358 109),Z3639⟩,⟨(R u109 (R u93 Z663 93) 109),Z1790,Z2671,Z3837⟩,⟨Z926,(R (R Z2005 u111 111) u119 119),(R Z3015 u121 121),Z3940⟩⟩⟩,⟨⟨⟨⟨Z88,Z3967,Z88,Z88⟩,(R u18 Z986 18),Z2044,Z3189⟩,⟨⟨Z334,Z4099,Z334,Z334⟩,(R u96 Z1225 96),Z2241,Z3464⟩,⟨Z541,(R u96 Z1432 96),Z2446,Z3721⟩,⟨(R Z748 u16 16),(R u98 Z1838 98),Z2757,Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u93 Z1058 93),(R u34 Z2122 34),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z365,(R Z4120 u120 120),Z365,Z365⟩,(R u18 Z1303 18),Z2268,Z3539⟩,⟨Z563,(R u63 Z1571 63),Z2541,Z3784⟩,⟨(R u80 Z821 80),(R Z1901 u97 97),Z2872,Z3901⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4015,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1103 82),Z2171,Z3323⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1347,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3582⟩,⟨Z619,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z2634 123),Z3816⟩,⟨(R u82 Z902 82),Z1955,(R u57 Z2969 57),Z3923⟩⟩,⟨⟨⟨Z305,Z4039,Z305,Z305⟩,(R Z1176 u95 95),Z2211,Z3397⟩,⟨(R Z509 u66 66),Z1394,(R u109 Z2363 109),Z3647⟩,⟨Z681,(R Z1796 u97 97),(R Z2699 u120 120),Z3847⟩,⟨Z940,(R (R Z2010 u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3973,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R Z2063 u120 120),Z3194⟩,⟨⟨Z341,Z4106,Z341,Z341⟩,(R u57 Z1245 57),Z2252,Z3489⟩,⟨Z545,(R u96 Z1439 96),(R Z2460 u16 16),Z3755⟩,⟨(R u80 Z755 80),Z1855,Z2768,Z3881⟩⟩,⟨⟨⟨Z146,Z3999,Z146,Z146⟩,(R u93 Z1069 93),(R u34 Z2134 34),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z374 u16 16),Z4134,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1316 82),Z2273,Z3546⟩,⟨Z573,(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3793⟩,⟨Z830,(R u34 Z1916 34),(R Z2883 u55 55),Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4022,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1130,Z2177,Z3328⟩,⟨⟨(R u65 Z446 65),Z4153,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1364 u59 59),Z2343,Z3603⟩,⟨(R u109 Z651 109),Z1764,Z2647,Z3827⟩,⟨(R u82 Z909 82),Z1971,Z2978,Z3931⟩⟩,⟨⟨⟨Z310,Z4044,Z310,Z310⟩,(R (R Z1181 u95 95) u119 119),Z2223,Z3432⟩,⟨Z517,Z1403,Z2369,Z3670⟩,⟨(R Z694 u16 16),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨Z960,Z2019,(R u123 (R Z3068 u121 121) 123),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3957 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,Z2027,(R Z3093 u59 59)⟩,⟨⟨Z320,Z4079,Z320,Z320⟩,Z1198,Z2230,Z3451⟩,⟨Z524,(R Z1420 u32 32),(R u63 Z2399 63),Z3686⟩,⟨(R Z722 u94 94),(R u34 Z1815 34),(R (R Z2747 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨Z113,Z3979,Z113,Z113⟩,Z1023,(R Z2086 u45 45),(R Z3199 u61 61)⟩,⟨⟨Z346,Z4112,Z346,Z346⟩,(R u93 Z1273 93),Z2257,Z3505⟩,⟨Z555,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R u80 Z2479 80),Z3761⟩,⟨(R u96 (R u80 Z811 80) 96),(R u109 Z1880 109),Z2788,Z3886⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1082 18),(R u98 Z2152 98),(R u63 Z3270 63)⟩,⟨⟨(R u80 Z387 80),Z4140,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1334 82),(R u109 Z2311 109),Z3572⟩,⟨(R Z590 u16 16),(R u34 (R Z1729 u2 2) 34),Z2594,Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1932 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3916⟩⟩,⟨⟨⟨Z261,Z4028,Z261,Z261⟩,(R Z1153 u55 55),(R Z2193 u59 59),Z3339⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,Z1370,(R Z2351 u45 45),Z3633⟩,⟨(R u93 Z658 93),Z1779,Z2656,Z3832⟩,⟨Z917,Z1985,Z3010,(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z981 18),Z2039,(R u123 Z3107 123)⟩,⟨⟨Z331,Z4091,Z331,Z331⟩,(R u96 Z1213 96),Z2236,Z3460⟩,⟨Z531,(R u96 Z1426 96),Z2435,Z3704⟩,⟨(R Z745 u16 16),(R u98 Z1829 98),Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1048 u29 29),(R (R Z2114 u97 97) u121 121),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z356,Z4117,Z356,Z356⟩,(R u18 Z1293 18),Z2265,Z3534⟩,⟨Z560,Z1519,Z2511,Z3765⟩,⟨(R u96 (R u80 Z817 80) 96),(R u109 Z1893 109),(R Z2805 u120 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4010 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1094 18),(R u98 Z2161 98),Z3319⟩,⟨⟨(R u1 Z420 1),Z4144,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1343,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3578⟩,⟨(R u80 Z603 80),(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3809⟩,⟨(R u18 Z890 18),(R u98 Z1942 98),Z2965,Z3920⟩⟩,⟨⟨⟨Z300,Z4033,Z300,Z300⟩,Z1158,(R u123 Z2199 123),Z3359⟩,⟨⟨(R Z483 u2 2),Z4167,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1381,(R u109 Z2359 109),Z3641⟩,⟨(R u109 (R u93 Z664 93) 109),Z1791,Z2673,Z3839⟩,⟨Z934,(R Z2006 u111 111),(R Z3016 u121 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3969,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z997 82),Z2046,Z3190⟩,⟨⟨Z335,Z4101,Z335,Z335⟩,(R Z1231 u120 120),Z2242,Z3465⟩,⟨Z542,(R u96 Z1433 96),Z2456,Z3722⟩,⟨(R Z749 u16 16),(R u98 Z1839 98),Z2761,Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1063 93),(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨Z366,Z4122,Z366,Z366⟩,(R u18 Z1306 18),Z2269,Z3540⟩,⟨Z564,(R u63 Z1572 63),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1906 34),Z2878,Z3904⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4016,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),Z2172,Z3324⟩,⟨⟨(R u65 Z437 65),Z4150,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1352,Z2329,Z3587⟩,⟨Z620,Z1746,(R u123 Z2635 123),Z3817⟩,⟨(R u82 Z903 82),Z1958,(R u57 Z2971 57),Z3926⟩⟩,⟨⟨⟨Z307,Z4041,Z307,Z307⟩,(R (R Z1177 u95 95) u119 119),(R u123 Z2212 123),Z3399⟩,⟨(R Z510 u66 66),Z1397,(R u109 Z2364 109),Z3651⟩,⟨Z690,Z1799,Z2700,Z3848⟩,⟨Z948,Z2011,(R u127 (R u123 Z3061 123) 127),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3974,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),Z2064,Z3195⟩,⟨⟨Z342,Z4107,Z342,Z342⟩,(R u57 Z1251 57),Z2253,Z3491⟩,⟨Z546,Z1444,(R Z2461 u16 16),Z3756⟩,⟨Z761,Z1862,Z2776,Z3882⟩⟩,⟨⟨⟨Z158,Z4000,Z158,Z158⟩,Z1072,(R u34 Z2135 34),(R u63 Z3265 63)⟩,⟨⟨(R Z375 u16 16),Z4135,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u82 Z1322 82),Z2274,Z3553⟩,⟨Z574,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2577 82) 98),Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),(R Z2884 u55 55),Z3911⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4023,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1132,Z2181,Z3331⟩,⟨⟨(R u65 Z447 65),(R Z4154 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1365 u59 59),Z2344,Z3604⟩,⟨(R u109 Z653 109),Z1768,Z2652,Z3828⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),Z2991,Z3932⟩⟩,⟨⟨⟨Z314,Z4045,Z314,Z314⟩,Z1182,Z2224,Z3437⟩,⟨Z518,Z1404,Z2381,Z3672⟩,⟨(R Z695 u16 16),(R u34 Z1803 34),(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨Z962,Z2020,Z3071,Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
