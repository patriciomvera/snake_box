import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2076580 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 12214550582) (lf 286731) (lf 286731)) (lf 129205167055019) (lf 58829979623499) (lf 63779392733266)) (node (node (lf 3154239499) (lf 16643981398) (lf 3154239499) (lf 3154239499)) (lf 132503030849681) (lf 1744981) (lf 139104664395965)) (node (lf 396347555212083208) (lf 100617260679318) (lf 53332555702301) (lf 3342691)) (node (lf 1417385) (lf 106115557073053) (lf 136905372803273) (lf 13087506460))) (node (node (node (lf 2617368583) (lf 12483076154) (lf 2617368583) (lf 2617368583)) (lf 12684992683) (lf 14832738507) (lf 66528306159669)) (node (node (lf 11879456911) (lf 16241279072) (lf 11879456911) (lf 11879456911)) (lf 32439284424723) (lf 16443482325) (lf 3293449)) (node (lf 6107389979) (lf 94300641436780481642561560) (lf 63229100089443) (lf 83572547584016)) (node (lf 88859811120682653817520134) (lf 12953551024) (lf 130307900137643) (lf 12482723875))) (node (node (node (lf 92919001325703) (lf 128655746220096) (lf 92919001325703) (lf 92919001325703)) (lf 26391433527310) (lf 13624729743) (lf 136905641074869)) (node (node (lf 12013723795) (lf 131956831289446) (lf 12013723795) (lf 12013723795)) (lf 8929061901273753084066) (lf 53332287348761) (lf 3326251)) (node (lf 121506572230797) (lf 103366643826842) (lf 1892455) (lf 128652524994576)) (node (lf 1384489) (lf 1876169) (lf 132507057873101) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (lf 35737416622097) (lf 16174948497) (lf 136905574121688)) (node (lf 47830433718279) (lf 16443220149) (lf 50033349713947) (lf 3211591)) (node (lf 12886179992) (lf 68723839311917) (lf 1908841) (lf 10201333784)) (node (lf 1400875) (lf 5973286983) (lf 62129454063665) (lf 11677646894)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 13758980235) (lf 134706483716307)) (node (node (lf 9731956875) (lf 1876058) (lf 9731956875) (lf 9731956875)) (lf 106114751733905) (lf 6241853525) (lf 139104060407996)) (node (lf 972861642219094152) (lf 35737953558569) (lf 139103053717661) (lf 3178861)) (node (lf 1876141) (lf 139100905906333) (lf 8855486620552901755048) (lf 10469810204))) (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 15906513101) (lf 68727597867061)) (node (node (lf 7674638247921714299016) (lf 15436914790) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 3326235)) (node (lf 102814874558611) (lf 33539064422427) (lf 133606435250403) (lf 95667175669776)) (node (lf 100616656707719) (lf 680003) (lf 129758144315562) (lf 1597475))) (node (node (node (lf 900812294115631238) (lf 138551351017536) (lf 900812294115631238) (lf 900812294115631238)) (lf 97318524510351) (lf 1712209) (lf 9298262528114529304756)) (node (node (lf 14161436819) (lf 131957099724906) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 66526963769429) (lf 3178809)) (node (lf 14832607389) (lf 1548349) (lf 57181517660198) (lf 138548129792016)) (node (lf 3825606697) (lf 1026937276964864194) (lf 130307900154029) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 1728595) (lf 136905574121688)) (node (lf 3691175943) (lf 31339772796951) (lf 50033282596890) (lf 3211601)) (node (lf 319523) (lf 95509714830349899516968988) (lf 66527500755017) (lf 128653061865496)) (node (lf 58827831894059) (lf 5436416009) (lf 62129386946608) (lf 15369355310)))) (node (node (node (node (lf 1335435) (lf 136351656640566) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 5436448843) (lf 134156727894226)) (node (node (lf 11745222795) (lf 16241279066) (lf 11745222795) (lf 11745222795)) (lf 7084346957107568115856) (lf 6241820693) (lf 3195139)) (node (lf 3959660571) (lf 66524279136297) (lf 138553297830044) (lf 3285391)) (node (lf 30239724216359) (lf 9298023808193998979228) (lf 59930565173323) (lf 131951865233436))) (node (node (node (lf 10134610055) (lf 12885450816) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 8707854109071898132620) (lf 139104933028083)) (node (node (lf 5570224147) (lf 16108003440) (lf 5570224147) (lf 5570224147)) (lf 133602945179827) (lf 48384350666774) (lf 3260709)) (node (lf 1286173) (lf 32989308600346) (lf 827491) (lf 9664225296)) (node (lf 127005875364007) (lf 1728707) (lf 62129722712109) (lf 1335382))) (node (node (node (lf 1812062219) (lf 1597530) (lf 1812062219) (lf 1812062219)) (lf 96768768688294) (lf 62128917192777) (lf 66528306077753)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 66526963769369) (lf 3326269)) (node (lf 213006) (lf 68723839311931) (lf 128108608643239) (lf 95667712540696)) (node (lf 7046897705) (lf 12027664485213765386246) (lf 139104127393965) (lf 16644333688))) (node (node (node (lf 95118293082253) (lf 737366) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 63228026216531) (lf 68727329235005)) (node (lf 100615582834835) (lf 30790016974870) (lf 68725987057755) (lf 3293523)) (node (lf 1368227) (lf 139101174472891) (lf 66528037642281) (lf 138548666662936)) (node (lf 90068884532266470469812234) (lf 14564270279) (lf 132506789224625) (lf 133052584837166)))) (node (node (node (node (lf 873787397950750854) (lf 13087752250) (lf 873787397950750854) (lf 873787397950750854)) (lf 3288702989) (lf 5436448781) (lf 133605831098546)) (node (node (lf 44533509398543) (lf 1876064) (lf 44533509398543) (lf 44533509398543)) (lf 8855301943827363070096) (lf 14295916693) (lf 3293443)) (node (lf 3959644179) (lf 35737953443865) (lf 6510313560) (lf 3342709)) (node (lf 56628540203047) (lf 4362567736) (lf 59380809154602) (lf 11677319203))) (node (node (node (lf 13356032135) (lf 12885688384) (lf 13356032135) (lf 13356032135)) (lf 26941189316623) (lf 1712327) (lf 139104664576181)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 133603213631667) (lf 66526426882133) (lf 3211559)) (node (lf 10537361557) (lf 103916399583387) (lf 1876195) (lf 9664462864)) (node (lf 8486322024707362447522) (lf 1679555) (lf 110016382146554406048989228) (lf 1335392))) (node (node (node (lf 5033385995) (lf 1876163) (lf 5033385995) (lf 5033385995)) (lf 1450033) (lf 16174948557) (lf 66528238960696)) (node (node (lf 1677910035) (lf 138554706460786) (lf 1677910035) (lf 1677910035)) (lf 7852236853) (lf 119311240331416) (lf 3227973)) (node (lf 12953297049) (lf 68723570860061) (lf 127558852821158) (lf 10201096216)) (node (lf 11879653513) (lf 15503777927) (lf 1974385) (lf 102266258800686))) (node (node (node (lf 1171471) (lf 15435874390) (lf 1171471) (lf 1171471)) (lf 97318524493969) (lf 102157552558725185994768402) (lf 68727262117948)) (node (lf 100065759912070) (lf 100617260679318) (lf 68725718605853) (lf 3318163)) (node (lf 10773348927599370633250) (lf 139100906021037) (lf 132506789404873) (lf 100066027552796)) (node (lf 102815948431499) (lf 15638143177) (lf 132506722107568) (lf 105565330604086))))) (node (node (node (node (node (lf 286739) (lf 12214599734) (lf 286739) (lf 286739)) (lf 129204361715851) (lf 58829979607051) (lf 63779392733234)) (node (node (lf 3154239495) (lf 16912449622) (lf 3154239495) (lf 3154239495)) (lf 106114751766673) (lf 5973385299) (lf 139104597410012)) (node (lf 10268893333) (lf 35737953558581) (lf 68725987057693) (lf 3178857)) (node (lf 1482921) (lf 139101174472877) (lf 136905372803241) (lf 10469687324))) (node (node (node (lf 4764852231) (lf 15369453626) (lf 4764852231) (lf 4764852231)) (lf 11611234445) (lf 15906480331) (lf 68727329415253)) (node (node (lf 14026940559) (lf 16643981408) (lf 14026940559) (lf 14026940559)) (lf 63225878470707) (lf 16443416725) (lf 3244303)) (node (lf 50031738707987) (lf 1531963) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 100617059377319) (lf 1597507) (lf 129207851638955) (lf 12483584058))) (node (node (node (lf 92919001391241) (lf 131954281152576) (lf 92919001391241) (lf 92919001391241)) (lf 26391433494542) (lf 1663119) (lf 139104664330421)) (node (node (lf 14161207443) (lf 133056342933606) (lf 14161207443) (lf 14161207443)) (lf 8929043885775664726162) (lf 66526426882121) (lf 3162419)) (node (lf 14832345237) (lf 103366643761306) (lf 57731273482279) (lf 131951059927056)) (node (lf 3288670247) (lf 1745101) (lf 132507057873069) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 132505178579089) (lf 16712106216)) (node (lf 47832447000599) (lf 1098981675319574676) (lf 50583642456138) (lf 3342663)) (node (lf 12886179984) (lf 68723839311901) (lf 66528037642343) (lf 10201374744)) (node (lf 32438747504683) (lf 7047028807) (lf 62129655578704) (lf 11677679662)))) (node (node (node (node (lf 1335431) (lf 128655075131446) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 15772246155) (lf 134706483716275)) (node (node (lf 96216999387271) (lf 15435874394) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 7852466261) (lf 1139544861982818492)) (node (lf 1269787) (lf 35737953558553) (lf 139103053652125) (lf 3244397)) (node (lf 1876149) (lf 7084401006900703232156) (lf 9150634525732254580904) (lf 15369207836))) (node (node (node (lf 9597689991) (lf 133053390143546) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 14027432077) (lf 112434528969722038816768052)) (node (node (lf 1812111379) (lf 15704342629) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 47834326425623) (lf 3178789)) (node (lf 102814874558603) (lf 32439015923739) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 127005875314855) (lf 811075) (lf 129207784521898) (lf 1335363))) (node (node (node (lf 900812294652502150) (lf 704579) (lf 900812294652502150) (lf 900812294652502150)) (lf 97318524477583) (lf 62128917192781) (lf 9298276040562678857908)) (node (node (lf 86321931657363) (lf 133056611369066) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 53332287332377) (lf 3211577)) (node (lf 8117414155484147122316) (lf 35738222026805) (lf 57181517430822) (lf 85772107743256)) (node (lf 3288670217) (lf 1630279) (lf 139104396091597) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 16644595832) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 50033618231379) (lf 2072701)) (node (lf 5838659591) (lf 31339772698647) (lf 1810525) (lf 3244369)) (node (lf 352291) (lf 106115557187765) (lf 66527500754985) (lf 131951596797976)) (node (lf 58827831861259) (lf 7047159881) (lf 132507057856721) (lf 126455514972206)))) (node (node (node (node (lf 1597579) (lf 138550679928886) (lf 1597579) (lf 1597579)) (lf 4094009387) (lf 7315497035) (lf 134156727894194)) (node (node (lf 11745222791) (lf 16643981402) (lf 11745222791) (lf 11745222791)) (lf 8855234388183685070992) (lf 14564368595) (lf 3227907)) (node (lf 6107144219) (lf 66524279136281) (lf 53332555800657) (lf 3228021)) (node (lf 56628003282983) (lf 1581121) (lf 59930565173291) (lf 133051376877596))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 14027415751) (lf 136905641320661)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 102816485367955) (lf 47834259308566) (lf 3309861)) (node (lf 51131384569883) (lf 32438948806682) (lf 860261) (lf 13087408144)) (node (lf 127005338427527) (lf 1859779) (lf 68726792478797) (lf 737315))) (node (node (node (lf 2885804043) (lf 786499) (lf 2885804043) (lf 2885804043)) (lf 96768768688270) (lf 53331750363153) (lf 66528305946681)) (node (node (lf 954862087250813074) (lf 136355548954736) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639445) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 180238) (lf 68723570860085) (lf 128108608413863) (lf 100065759117336)) (node (lf 11879653543) (lf 12027736542807803314182) (lf 8855504637150434525356) (lf 16912449571))) (node (node (node (lf 918820095555379338) (lf 786518) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524526737) (lf 50033618214931) (lf 68726792364093)) (node (lf 100615582834823) (lf 30790016876566) (lf 53332555816989) (lf 3342675)) (node (lf 1400995) (lf 103916399665309) (lf 108807751456828358694338600) (lf 10469269532)) (node (lf 102816082665643) (lf 15638012103) (lf 132506990739664) (lf 136351119769646)))) (node (node (node (node (lf 1105927) (lf 12482953274) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 7315628109) (lf 2007157)) (node (node (lf 216182128902242312) (lf 15435874400) (lf 216182128902242312) (lf 216182128902242312)) (lf 1466419) (lf 14832836821) (lf 3326211)) (node (lf 6107127827) (lf 66524816023593) (lf 6510313552) (lf 3252619)) (node (lf 56628003266567) (lf 4362567728) (lf 58830449360938) (lf 11678277678))) (node (node (node (lf 7305658333200028598407) (lf 12885729344) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 25841409253391) (lf 14027382927) (lf 134706483601589)) (node (node (lf 10403094675) (lf 16912449637) (lf 10403094675) (lf 10403094675)) (lf 133602945163411) (lf 48934106603545) (lf 3326247)) (node (lf 10537361549) (lf 102816351084699) (lf 1908965) (lf 9664503824)) (node (lf 8486285992611741450374) (lf 1745091) (lf 110016824868412175078228012) (lf 1335397))) (node (node (node (lf 5033517067) (lf 15436636262) (lf 5033517067) (lf 5033517067)) (lf 35737416622125) (lf 14027432081) (lf 66528238829624)) (node (node (lf 30238247673875) (lf 138555109113976) (lf 30238247673875) (lf 30238247673875)) (lf 12685058227) (lf 51133398278219) (lf 3293509)) (node (lf 12953297041) (lf 35738221977629) (lf 1044962122311188646) (lf 13087473688)) (node (lf 15637815465) (lf 1035937878814244998) (lf 62129722695761) (lf 105564793733166))) (node (node (node (lf 1140973579) (lf 15704342614) (lf 1140973579) (lf 1140973579)) (lf 132503030849705) (lf 102158438020455122562727954) (lf 68726725247036)) (node (lf 100065692762246) (lf 12282380454) (lf 68725987057749) (lf 3162467)) (node (lf 1384611) (lf 139100906021021) (lf 132506789404841) (lf 102265050841116)) (node (lf 129205167038635) (lf 14564270217) (lf 1085497268139327664) (lf 12214362166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214640694) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129205167022219) (lf 12175328511995280900106) (lf 63779392602162)) (node (node (lf 9961448974183116652550) (lf 786522) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 132504104607917) (lf 6241820755) (lf 139104597409980)) (node (lf 14563877015) (lf 31339772813337) (lf 68725718556701) (lf 3309929)) (node (lf 1876137) (lf 139101174472861) (lf 132506789159081) (lf 10469720092))) (node (node (node (lf 2617434119) (lf 126456320278586) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 13758980237) (lf 68727329415221)) (node (node (lf 14026940557) (lf 16912449632) (lf 14026940557) (lf 14026940557)) (lf 63225878437907) (lf 48934106587207) (lf 3293463)) (node (lf 50031738707979) (lf 33539064487979) (lf 106994141352965631956762658) (lf 9663963152)) (node (lf 96218610196615) (lf 581699) (lf 129758144512202) (lf 12885426211))) (node (node (node (lf 110512261177481) (lf 133053792796736) (lf 110512261177481) (lf 110512261177481)) (lf 25841342136334) (lf 1630351) (lf 9298276040563618513076)) (node (node (lf 12013756563) (lf 136354877866086) (lf 12013756563) (lf 12013756563)) (lf 8929061900174174208146) (lf 48934106505241) (lf 3277107)) (node (lf 12684861581) (lf 846779546229620890) (lf 56631493189671) (lf 133050571571216)) (node (lf 3825541159) (lf 1876173) (lf 139104127639757) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 16241279043) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 132505178546321) (lf 16712106200)) (node (lf 3691175955) (lf 1499191) (lf 50583642456090) (lf 3162443)) (node (lf 12886147216) (lf 95507501207548606221221916) (lf 62129454243913) (lf 15369175064)) (node (lf 58827831877675) (lf 5973352521) (lf 62129655578672) (lf 11677728814)))) (node (node (node (node (lf 1597575) (lf 131953610063926) (lf 1597575) (lf 1597575)) (lf 8633913991695749628042) (lf 1053954476615417994) (lf 134706483585203)) (node (node (lf 9731956871) (lf 15704342618) (lf 9731956871) (lf 9731956871)) (lf 132503030800529) (lf 5973385237) (lf 3162371)) (node (lf 1946378259) (lf 66524816023607) (lf 121510263619740) (lf 3309933)) (node (lf 1026919682631073954) (lf 9298023808194401697964) (lf 9150666052578913616040) (lf 126454307012636))) (node (node (node (lf 10134560903) (lf 136351925076026) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 15906611405) (lf 112434676543674628493180980)) (node (node (lf 1812127763) (lf 15705350250) (lf 1812127763) (lf 1812127763)) (lf 102816619602099) (lf 48384350765126) (lf 3195173)) (node (lf 85772310036618) (lf 32989308665898) (lf 8929260084949279064226) (lf 102264245534736)) (node (lf 127004935774343) (lf 1630403) (lf 1941613) (lf 1597603))) (node (node (node (lf 1138699) (lf 1597526) (lf 1138699) (lf 1138699)) (lf 96218744414351) (lf 53331750395921) (lf 2039929)) (node (node (lf 99516071190675) (lf 136355146301546) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 66526963769417) (lf 3277113)) (node (lf 1812127759) (lf 35738222026797) (lf 56631426072614) (lf 10200834072)) (node (lf 7046832169) (lf 56630687899719) (lf 139104396091565) (lf 16241680498))) (node (node (node (lf 7453250302387237781643) (lf 16912449603) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 63227757764691) (lf 68727329366109)) (node (lf 5838921751) (lf 30239992635415) (lf 53332555817045) (lf 3162451)) (node (lf 417827) (lf 106115557187757) (lf 57731273269289) (lf 133051108442136)) (node (lf 90067113590792198824411146) (lf 5973286921) (lf 132507057856689) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 105565599039546) (lf 1335443) (lf 1335443)) (lf 7315234859) (lf 6241787981) (lf 134156727763122)) (node (node (lf 783705509597364358) (lf 16912449626) (lf 783705509597364358) (lf 783705509597364358)) (lf 8855301943827497320592) (lf 14832804051) (lf 3260675)) (node (lf 32437539397651) (lf 35737953542169) (lf 53332488683600) (lf 3277173)) (node (lf 56628540153895) (lf 35738222010417) (lf 59380809351242) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 12885606464) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 1712331) (lf 136905641320629)) (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 133603213615283) (lf 1777753) (lf 3326245)) (node (lf 414364153013288980) (lf 103916399648939) (lf 893029) (lf 9664380944)) (node (lf 127005875298439) (lf 11953940565911115726914) (lf 68727060930637) (lf 1335386))) (node (node (node (lf 5033287691) (lf 1597536) (lf 5033287691) (lf 5033287691)) (lf 96768768655502) (lf 62128917192721) (lf 66527500640313)) (node (node (lf 954862087519248530) (lf 138554572243056) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852204085) (lf 136903762026649) (lf 3178821)) (node (lf 1745010702) (lf 33539064438813) (lf 127008828350631) (lf 102264782405656)) (node (lf 11342766217) (lf 15503794375) (lf 9298226494919463764140) (lf 16912769148))) (node (node (node (lf 918828891648401546) (lf 827478) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849709) (lf 63227757748243) (lf 68727262249052)) (node (lf 83573018345606) (lf 30239925518358) (lf 68725718605909) (lf 3211609)) (node (lf 1466531) (lf 139100906021045) (lf 108807751488355205353373736) (lf 10940022812)) (node (lf 96218878664843) (lf 14564335817) (lf 132506990739632) (lf 138550143057966)))) (node (node (node (node (lf 1006706695) (lf 12482986042) (lf 1006706695) (lf 1006706695)) (lf 7315365933) (lf 6241755149) (lf 68727597867123)) (node (node (lf 360314359609671692) (lf 15704342624) (lf 360314359609671692) (lf 360314359609671692)) (lf 32439284441139) (lf 16443449557) (lf 3350935)) (node (lf 3959644171) (lf 66524816023577) (lf 6510280784) (lf 3187075)) (node (lf 56628540137479) (lf 4362534960) (lf 130307900334283) (lf 12214255651))) (node (node (node (lf 9740205152083657170950) (lf 15369502784) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 216198623455920142) (lf 1712271) (lf 139104933028053)) (node (node (lf 12013707411) (lf 16913309820) (lf 12013707411) (lf 12013707411)) (lf 133603213598867) (lf 53332287348809) (lf 3162411)) (node (lf 12684861595) (lf 846779546229620890) (lf 1941733) (lf 15369109520)) (node (lf 8486322021408760414342) (lf 1679561) (lf 110016824881924623227781164) (lf 1876131))) (node (node (node (lf 11476770955) (lf 15704342595) (lf 11476770955) (lf 11476770955)) (lf 26941189365777) (lf 16174948553) (lf 66527433523256)) (node (lf 3691192343) (lf 12148170901) (lf 51133398278171) (lf 3342661)) (node (lf 12953264273) (lf 68723839311925) (lf 127558852591782) (lf 10201251864)) (node (lf 15637749897) (lf 1646665) (lf 62129722695729) (lf 11677491246))) (node (node (node (lf 1140973575) (lf 16107044950) (lf 1140973575) (lf 1140973575)) (lf 106114751783057) (lf 116562394103954) (lf 139104664527069)) (node (lf 1253401) (lf 12282380438) (lf 53332555767837) (lf 3260771)) (node (lf 1417379) (lf 106115557138589) (lf 136904835915977) (lf 105563585773596)) (node (lf 129204227498123) (lf 15638012041) (lf 1990771) (lf 13087719478))))) (node (node (node (node (node (lf 1138823) (lf 15369420854) (lf 1138823) (lf 1138823)) (lf 6862972516324592599178) (lf 15772262603) (lf 63228495937586)) (node (node (lf 96216999387275) (lf 827482) (lf 96216999387275) (lf 96216999387275)) (lf 132503030833297) (lf 7852433491) (lf 139104597278908)) (node (lf 14563877013) (lf 66524279136309) (lf 105181121517887267174711324) (lf 3342697)) (node (lf 1482925) (lf 139100905971869) (lf 136904835670185) (lf 10469769244))) (node (node (node (lf 4764917767) (lf 128655343566906) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14832771277) (lf 68727597867093)) (node (node (lf 14027202705) (lf 15435874405) (lf 14027202705) (lf 14027202705)) (lf 92484965266054652776169490) (lf 48934106587159) (lf 3244315)) (node (lf 85232590957988797898440714) (lf 33539064487963) (lf 106994141370980030466244642) (lf 10939924496)) (node (lf 127005338443943) (lf 614467) (lf 129758144512170) (lf 12886237248))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 97318524510375) (lf 114362766901390) (lf 9150688575524852891828)) (node (node (lf 14161240211) (lf 138553901154406) (lf 14161240211) (lf 14161240211)) (lf 8929061901273685835922) (lf 66526426882073) (lf 3309875)) (node (lf 14832345229) (lf 102816283967642) (lf 57181517660230) (lf 136349106503696)) (node (lf 7046766631) (lf 1876181) (lf 139104127639725) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 16241942642) (lf 11476885643) (lf 11476885643)) (lf 35737416605713) (lf 1080978823225868432) (lf 16712007896)) (node (lf 5838659603) (lf 31339772796967) (lf 50583642390554) (lf 3342667)) (node (lf 1335331) (lf 95509714816837451367415836) (lf 62129454243881) (lf 126454038577176)) (node (lf 32438747488267) (lf 7047094345) (lf 62129655382064) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 1679437) (lf 133605898215603)) (node (node (lf 11745239183) (lf 16107044954) (lf 11745239183) (lf 11745239183)) (lf 132504104607889) (lf 7852499029) (lf 3187075)) (node (lf 1946378251) (lf 31339772715033) (lf 138553297895580) (lf 3342701)) (node (lf 1368103) (lf 9298010295745849426076) (lf 1925227) (lf 128653330300956))) (node (node (node (lf 11208302727) (lf 138550948364346) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 15906480269) (lf 112434676557187076642734132)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 100617462112403) (lf 48384350765078) (lf 3227941)) (node (lf 102264984453258) (lf 32989308665882) (lf 8929278099347788546210) (lf 105562780467216)) (node (lf 100617059360903) (lf 1663171) (lf 68727060930667) (lf 704547))) (node (node (node (lf 1812045835) (lf 737347) (lf 1812045835) (lf 1812045835)) (lf 792729753094504590) (lf 62127843418129) (lf 66528306077785)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 53332287234073) (lf 3277117)) (node (lf 213014) (lf 35738222026781) (lf 128108608643271) (lf 10939990040)) (node (lf 3825541129) (lf 56630687883271) (lf 132507057627309) (lf 16643981347))) (node (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 63228026200147) (lf 68727329366077)) (node (lf 84023517546404981246148614) (lf 30790016974886) (lf 53332555817037) (lf 3277139)) (node (lf 811043) (lf 106115557187741) (lf 66528037642313) (lf 136349643374616)) (node (lf 90068884478223274941366282) (lf 14027399367) (lf 132507057660081) (lf 131953073193006)))) (node (node (node (node (lf 1597587) (lf 12482797626) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 7315529805) (lf 1099011914909499570)) (node (node (lf 1187857) (lf 827488) (lf 1187857) (lf 1187857)) (lf 8855301943827497287824) (lf 16443416787) (lf 3285391)) (node (lf 50031738724379) (lf 66524816023605) (lf 53332488683600) (lf 3309941)) (node (lf 30239724199943) (lf 35738154893360) (lf 59380809351210) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 12885639232) (lf 13355901063) (lf 13355901063)) (lf 26941189349391) (lf 14027415695) (lf 139104664576213)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 102816619585683) (lf 53332287348821) (lf 3162407)) (node (lf 414364153013288972) (lf 103916399648923) (lf 958565) (lf 9664413712)) (node (lf 6715398561535624495238) (lf 1646787) (lf 68727060930605) (lf 786467))) (node (node (node (lf 2885902347) (lf 1597541) (lf 2885902347) (lf 2885902347)) (lf 96218677297294) (lf 12396716465226405969936) (lf 66528238960728)) (node (node (lf 1237015) (lf 136355683172466) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 136903761928345) (lf 3195205)) (node (lf 10537345169) (lf 68723570860077) (lf 127558852821190) (lf 105563317338136)) (node (lf 15637749927) (lf 13490512007) (lf 9298240007367613317292) (lf 100067235512366))) (node (node (node (lf 918828892453707914) (lf 1876054) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783081) (lf 63228026183699) (lf 68727262249020)) (node (lf 100065759912082) (lf 100617327796375) (lf 68725718605901) (lf 3244381)) (node (lf 1859747) (lf 103916399599773) (lf 136905372803303) (lf 95667980976156)) (node (lf 129204361732267) (lf 15638077641) (lf 132506990543024) (lf 102266795671606)))) (node (node (node (node (lf 1543626759) (lf 12483035194) (lf 1543626759) (lf 1543626759)) (lf 11879686315) (lf 14027432139) (lf 66528306159701)) (node (node (lf 360314359609655304) (lf 16107044960) (lf 360314359609655304) (lf 360314359609655304)) (lf 63225878454323) (lf 14564368533) (lf 3178761)) (node (lf 6107127819) (lf 94300641405253634983526424) (lf 1859683) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 12953559217) (lf 130307900334251) (lf 12215148598))) (node (node (node (lf 84122371432583) (lf 126456722931776) (lf 84122371432583) (lf 84122371432583)) (lf 26391433527334) (lf 1663175) (lf 139104933028021)) (node (node (lf 10403111059) (lf 128658296356966) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 66526963769431) (lf 3244331)) (node (lf 14832345243) (lf 103366643826858) (lf 2007269) (lf 126453501706256)) (node (lf 8486322024707295297670) (lf 1745097) (lf 139104396091627) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 15705071722) (lf 13624254603) (lf 13624254603)) (lf 35737416622121) (lf 14027399313) (lf 136905641238745)) (node (lf 5838675991) (lf 16443154611) (lf 51133398212635) (lf 3162439)) (node (lf 10470228112) (lf 35738221912093) (lf 127008761233574) (lf 10201284632)) (node (lf 1044931881915957384) (lf 5436416071) (lf 62129722499121) (lf 13087653934))) (node (node (node (lf 3154255887) (lf 16241279062) (lf 3154255887) (lf 3154255887)) (lf 132504104607919) (lf 133055068520594) (lf 139104664527037)) (node (lf 396347555212083220) (lf 12282282134) (lf 68725987057741) (lf 3309923)) (node (lf 1482915) (lf 139101174472885) (lf 136904835915945) (lf 10469531676)) (node (lf 102816082649227) (lf 1663051) (lf 64329148424243) (lf 12214517814))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237639c82650fc9 0x1f6a46fc5350b75 0x1cba470c26504de 0x2386470872904c6) (w 0x238e0b4816f0a91 0x228a472c3f50791 0x53a473c89b0ac6 0x224c41688e98242)) (q (w 0x23b6031809491d7 0xd02477c0bf0681 0x48440f48f18216 0x23d6294855691e7) (w 0x1cfa47bc5630cad 0x1aca47cc8c108aa 0x23ee0bc86db0df2 0xaec00c48fd876a))) (q (q (w 0xebc1d985a491ff 0x240e0eb858c9203 0x117e22d845f0791 0x1c2a482c12102a1) (w 0x16ec35789078e36 0x241c36c490982f2 0x95a2ddc3b50b76 0x66411f49078402)) (q (w 0x24360d782fe9217 0xae419f490f81e6 0x244e131839c9223 0x245644784f30f21) (w 0xbf248bc0ed11d1 0x115428e491981ae 0x24760f482409237 0x147448fc6550bd1)))) (q (q (q (w 0xaf400c4921873a 0x1c74361492382ea 0xaa60bc82a90d56 0x162a361c30d05dd) (w 0x19da492c3f30aa6 0x16a2493c62906a6 0x23c2494c25300ca 0x3740a948f18692)) (q (w 0x88411286849257 0x24be2df85f2925b 0x1852498c1b10ab1 0x16fc2d249338c62) (w 0x24de1bd8340926b 0x24e642687b10031 0x1ed642887b50031 0x24ee40e81290256))) (q (q (w 0x24f63ea886f0031 0x1e9e41987a70031 0x1ee63dc88550031 0x1e8e40c87a30031) (w 0xf243dec7bd0031 0x250614d832e927f 0x250e29e853f0d05 0x624a2c0bf01f5)) (q (w 0x22023cfc7fd0f3e 0x251e41a87ff061a 0x20424a4c1b10601 0x252e40187ff097e) (w 0x228a4a6c1d70319 0x253e4018839061a 0x5e4365871f0d59 0xdac13b818c8d97))))) (q (q (q (q (w 0x206c43b87b10fc2 0x1a5c3624951844e 0x63234bc6b10556 0xed23d8c8770f62) (w 0x14fc34249538daa 0x1f540c649558a7a 0x1a7435a47d5917a 0xb4c47d469d82f2)) (q (w 0x18412b42d3876a 0x23ee31886648d6b 0xdb41d0821f067d 0x14fc31a894c92af) (w 0x25360b886650cce 0xd044acc067067d 0x1f940ff87b892b7 0x257e100825092bb))) (q (q (w 0xe824b0c2010b51 0x18c4309496384fe 0x259e14d834092cb 0x23524b4c5290b4d) (w 0x19824b5c8c70aee 0x15dc43c496d8c62 0x15ec2ae496f90fa 0xeb41ed4971834e)) (q (w 0x25d60d8855c92e7 0x222a4bbc1b104ad 0x230e461897988e2 0x25ee1a8834f0f2d) (w 0x95a4bec3630735 0xecc2af497f83fe 0x1b2c18f4981875a 0x1ad41a146cb916e)))) (q (q (q (w 0x1f7c00c46b583fe 0x148444e49838f36 0x261e16e80d4930b 0x26263c381131109) (w 0x262e29c853f0c21 0x263604881ff04a5 0x162a0ddc1710375 0x263e2fb85f507ee)) (q (w 0x26460d1827704a9 0x264e1b582ad067d 0x265629d853f0cc5 0x265e07882b705f9) (w 0x26661fa83f90bf1 0x266e3f084bf0fe5 0x1e1c45284f91109 0x88411685a8933b))) (q (q (w 0x14f421485d6933f 0xefc1e184669343 0x2696130839c9347 0x269e40081991115) (w 0x1a322eac53d0ba9 0x1435589a98e3a 0x158432c49ab82f2 0x26be1a48676935b)) (q (w 0x124d8c29b05f1 0x19da346c68f0d1a 0x1874302468f8c36 0x26d610f820a9367) (w 0x26de185830d0edd 0xe820dcc1710371 0xc343ed49b9871e 0x11741e449bb8fae)))))) (q (q (q (q (q (w 0x26fe30e8678937b 0x14b60bb85390a59 0xa6c1518347103d 0x19c03485aa9383) (w 0x18c03285aa9387 0x2716186839c80cb 0x14324e3c5bf0b4d 0x9bc44f49c98942)) (q (w 0x186c1a486869397 0x273e22a85e8939b 0x21aa4e8c5bf0d05 0x181a4e9c833061a) (w 0x23c0af49d58546 0x276616f868693af 0x1a1a4edc07f0e71 0xb8434149dd8c36))) (q (q (w 0x89c12949df8d12 0x74c12949e18442 0x2796151832e93c7 0x1a224f3c5ef0ba5) (w 0x15e42f949e98b5a 0x27b6250868893d7 0x1b92376c71d0dd9 0xdc434346e58e3a)) (q (w 0x27c631e868693df 0x27ce3f782610e85 0x27ca4fac23304c6 0x16bc33d49f391c2) (w 0x27e6189884693ef 0x1df24fdc5af0bcd 0x126c1e449fd86b2 0x28060c3829893ff)))) (q (q (q (w 0x17cc2fb81db0b15 0x2816263865a9407 0xa5614b81810529 0x95a14bc1db0ccd) (w 0x6dc2ac4a078406 0x1d6c3a780189413 0x144d486d48e9f 0xa844d546d5876a)) (q (w 0xb8432549a9853a 0x5ec00c46818d02 0x282e28f861282f7 0xd1a506c2b90601) (w 0xdb41a14a0f8572 0x284e24e86829423 0x1e0a50ac19910f1 0x14aa50bc871022e))) (q (q (w 0x1141e4452b8a72 0xf0c2884045830a 0x1284308450f8a1e 0x286626085188a23) (w 0x286e3eb807f0e55 0x5e250ec6870fe9 0x37c0a746978d2e 0x288615c8618943f)) (q (w 0x196a511c2af05f9 0x13c42714a258c3a 0xfdc1f7855c944f 0x28ae1b183989453) (w 0x28b62cd832b0c0d 0x18442b0861b0cad 0xa2c2fa4a2f8aae 0x28ce2d785949463))))) (q (q (q (q (w 0x139a51ac5770bf1 0x11ac36a4a378242 0x15842fc447388e6 0xc741ce865d04b2) (w 0x17d42e783c89473 0xb8419f4a3b9332 0x4440a74a3d85be 0x290627884e6947f)) (q (w 0x1b9a4f1c9e304ad 0x14202869b0da6 0x290e15c86128dcf 0x29162b284510bc5) (w 0x291e294840b0b55 0x1864102863b057d 0x1e6c2948a470c22 0xd043ec4a49801e))) (q (q (w 0x2936089814e9497 0x1fd2527c3490685 0x1f82528c7ef0b7e 0x112428e4a538962) (w 0x1f94044844714ab 0x246c2788a5094af 0x12d452b87290a32 0x1f943f186330cca)) (q (w 0x113423984ae94a3 0xf3c52b87290a3a 0x1e643ee8a53079a 0x1f8c3f5804d0fce) (w 0x266c3f080ed0fca 0x1f7c1ed87e514a2 0x53a524ca490fae 0x13cc28c4a5181da)))) (q (q (q (w 0x29661028a0e94a7 0x6ac52dc57b0ab1 0x18dc0c685d714bb 0x291c30881fd0c76) (w 0xf0c3f4879b0a52 0x135450f875083fb 0x1472523c6330cca 0x146427783b508a6)) (q (w 0x1434d86d30dba 0x1e643ee80eb01ce 0x295c394814f0fce 0x1f8c09087e5009a) (w 0x1f940908a471336 0x1f643f084810fc6 0x7f43ef83db14b2 0x13ac28c4a579492))) (q (q (w 0x297e0e981ba94b3 0x1f92523c10b148d 0x291c4cd84490a3a 0x1843f084470fca) (w 0x7f43ef83db14ae 0x52c3bb41fd9492 0x19d433b84f90692 0x18dc25184a10fea)) (q (w 0x16743f186110c36 0x16b40fe805f00d2 0x291e03c815283fb 0x167c1a34a49888e) (w 0x1f8a52bc9230c32 0x1f64530c7e1122e 0x19d252bc7df14ae 0x1f8c3f28a6389e2))))))) (q (q (q (q (q (q (w 0x1462533c5ad14cb 0x299c3fa4a698a06 0x31430a861b0c6e 0x1f7c0fe801914ae) (w 0x29943fa4a578f36 0x1854532c61b0c6e 0x16b452b87d70576 0x1e6c3ef81fd0032)) (q (w 0x1674532861083fb 0x299647487d894af 0x1fd4533c37b0eed 0x2874535c4f109e6) (w 0x299428c8a1d89e2 0x1f943a887e301be 0x199425a84d50936 0xbea536c6330fc2))) (q (q (w 0x18ec4cf818d0352 0xae42cf8615067e 0x18ee3f4879b1442 0x186c31b8a630fe9) (w 0x29c60d482fe94df 0x1fd4539c4f10a31 0x29c40c685c714eb 0x1fa43cd8a6501ae)) (q (w 0x18ec53786150562 0x287231dc7e30b5a 0x29bc28c8a1d89d6 0x18ec3eb8a610fb2) (w 0x16b43f187e51336 0x1b7636e83b48c77 0x18ea530c10b029d 0x16b452b81fd14da)))) (q (q (q (w 0x175c0d68a5a83fb 0x17ac33041ad831a 0x295e07681528c77 0x12c252dc4f10a35) (w 0x8144914a6581da 0xafc007820694db 0x26ec0ae872894df 0x29de2f1865d08aa)) (q (w 0x29e6071831305e1 0xe8253dc359065d 0x12d43334a7d8516 0xdc17f4a7f8ac2) (w 0x12d428c4a818072 0x2a1630d86749507 0x1992543c7f50c22 0x29dc3a84a899506))) (q (q (w 0x1fcc4cd856314f2 0x1f5c3f787e11512 0x13c4543860b0fd6 0x111a53bc29b0fea) (w 0x1c03183db87b6 0x3ac4744a79840e 0x139c272805b08e6 0x1f840908a450666)) (q (w 0x13c43f387990fba 0xa6c53b82b90fb2 0x1fac3f7840f0b5a 0xf242e287f50b82) (w 0x29de3f487df03fa 0x13c453b8a850c29 0xf242e287f50b5a 0x29de3f487df03fa))))) (q (q (q (q (w 0x2a1e0318a6d040d 0xbec17e80350375 0x1f8c53b87e49517 0x6ac5368a6e94ef) (w 0x15fc2ab85590072 0x16ac16f818d0c96 0x29dc29486110c32 0xf2421185c50b92)) (q (w 0x1f7c3f4879b03fa 0x29be22a851a83fb 0x266c53bc61b0cc9 0x13c428c8675096a) (w 0x17143fa85ad0fc6 0x1b6c37c8716951b 0x112c16a83b50c5a 0x29142f186570cba))) (q (q (w 0x1fcc4cd8a730ac6 0x124c24b87e30cca 0x1f7454683c90902 0x17f43ef87e90fce) (w 0x1fbc3f581fd0b5a 0x2a3e2b18546951b 0x1992546ca8d0fc9 0xf2424b8a918926)) (q (w 0x1fa43ef8a8d0b82 0x266c28c4a9383fa 0x1f8c2788a93152b 0x1f9454685bf0fea) (w 0x2a4e06182fc951b 0x156254bc57f0ccd 0x184a54cc57f0356 0xf2254dc6350562)))) (q (q (q (w 0x2a462e286311522 0x298a36cc6d90769 0x2a443fa85ad0c36 0x298e3f487df03fa) (w 0x8942d583ff09c5 0x32423e83c30bae 0x14a42348a630c26 0x2a443fa84f1151a)) (q (w 0x298e3f487df03fa 0x1f92548c0ed05e1 0x157a531c7e314c6 0x240c2af4a9d87b2) (w 0x266c25649038aae 0xf2c0fe84690fc2 0x2a342948a631206 0xb841a04a638fd2))) (q (q (w 0x298e53187e4953f 0x2a52550c5770cc1 0x2a843f28aa389e2 0xf2424984970fc6) (w 0x298c2df85c10fea 0x2a340fe87df0fd2 0x298e318868283fb 0x199c546c1d70b11)) (q (w 0x18d41588614954b 0x2a165428664954f 0x29942a384b50bb6 0x2aa41e58a489553) (w 0x1fbc0768a5b0892 0x198a524c4f10fd6 0x176c33a8aa98c36 0x35c0a94aab8ac2)))))) (q (q (q (q (q (w 0x6415d8301155b 0x111c03c808d0112 0x151c2a483cb031e 0x112422a87291556) (w 0x1fac3f7879b14b6 0x1f9452487d709e2 0x169428f87df0fc2 0x1fa43ef83c9080e)) (q (w 0x29e2524c7e303fa 0x109c4cf85a9066a 0x298c34286150842 0x1e6c52487f50c62) (w 0x1fa43ef83c903fa 0x1b6e36d83b49493 0x151c30d851f0c21 0x192a53cc56311ee))) (q (q (w 0x2aae308861905be 0x16ea557c2ff0fad 0x23454345bb8436 0x111c3948615125a) (w 0x23dc22484550c36 0x1e6c53c83cb0a3a 0x1fd420385a90fbe 0x1fbc3f5899b14e6)) (q (w 0xf2452487e50fe6 0x1f8c0fe87e90fbe 0x15340e385749493 0x160c0c641c78a8e) (w 0x109c16d899f0be6 0x298c30a86850842 0x12d43324a798c62 0x2ac631a8a88950f)))) (q (q (q (w 0x17dc2c1821f031a 0x101c22c85a90be6 0x292453c87f509e2 0x1fa40fe87df0792) (w 0x1f6253cc7e50f36 0x299e090811314ce 0x7f453c84591405 0x29243f487df0792)) (q (w 0x18cc5444a498fc6 0x29e63f28a4909e2 0x298c559c49b0cc9 0x18cc0fe8a790fea) (w 0x1fba53cc7e31492 0x1f9255ac7eb11ee 0x1a0c3fa4ab78a32 0x1a0a55cc4eb09e2))) (q (q (w 0x266c53987f514b2 0x7f453c87e30fca 0x2af6142818c9577 0x2ad450184490a29) (w 0x1f944cd87e309e2 0x2aec30d86370fea 0x292453c87f30fd2 0x13ac28d4a4983fa)) (q (w 0x2aee1b7834094f3 0x282255fc5610be9 0x81c15d81810b1a 0x240c1ec89230032) (w 0x2b0620383c89413 0x1f7c3f4879b1411 0x23fc4dd4a0980d6 0x266c517865b07b2))))) (q (q (q (q (w 0x186c30c87df0f36 0x2af247fc7f30c22 0x155c2fb88ff0af6 0x18cc504843f086a) (w 0x25a403587e90f36 0x1694308861905be 0x1f9452481fd0a52 0x16943f487df1582)) (q (w 0x1e6e52481fd0a52 0x1fca47fc5770be5 0xd417d4a09956a 0xecc2964a2f85fa) (w 0x261e05e89868a5b 0xb12295c1770a55 0x5c40db42c582ea 0x6fe0b881be836f))) (q (q (w 0x191a23ec3b108f9 0x14fc32446478a7e 0x14be0bb852e8c93 0x81a161c1750585) (w 0x5cc105420782e6 0x8260b982088417 0x6f223fc3b108fd 0x5d416341bd82e2)) (q (w 0x249629d8924858f 0xb02322c53f0c89 0x5d415f42c182ea 0x192e29f864a857f) (w 0x1032106c1730419 0x14f42e9440d875e 0x162629d85888ba7 0x175a2c6c53b0b19)))) (q (q (q (w 0x14ec2c545d78a7a 0x27ce1c989f28b17 0x1a024dac1731369 0x5ac0f746818942) (w 0x18b629b862c83df 0x7c2202c3a70809 0x14cc2b941f182d6 0x15d629985748ae7)) (q (w 0x18aa317c5370c5d 0x5b4155462b8a6e 0xa9e0b682a68557 0x16f20cfc169033d) (w 0x14d42dc45bd8a6a 0x11ee1d4847a8b73 0x7b223cc3a908f1 0x5a40d041ed82d6))) (q (q (w 0xf4e1d283d28343 0x14921e8c3a507a1 0x5bc291452582de 0x149e0b785268a47) (w 0x29c24f3c53d13cd 0x5b41544a4981e6 0x1b2e3e786ca8553 0x11ca373c3a70dcd)) (q (w 0x2c0d644738752 0x1a6634c8004835b 0x1234dc69b0009 0x1a4c00246918d22) (w 0x1634a80048d27 0x5e234ac6ab02f1 0x1abc0bc46ab8d5a 0x1abe35881788d5b)))))))) (q (q (q (q (q (q (q (w 0xed20bcc6b302f1 0x1c7437d43b58dae 0x1ace38e86de8d63 0x1af235bc71d0d6d) (w 0x1c7c34846bd8e3a 0x1aae38f86aa8d23 0x1c4a1dac71f0769 0x1c6c34946d78e36)) (q (w 0x1ab638d86ac8d27 0x1bf236cc71b0db1 0x1c4400246df8e22 0x1abe38886ae800b) (w 0x1a92350c6f90d41 0x1be437846a58df2 0x1a6637c86988de3 0x1aa236dc6f90db5))) (q (q (w 0x1b4c35d46a98da6 0x1b0636986c08d77 0x1a6a368c6d30da1 0x5c400c469b8da6) (w 0x5fe0bf801882e3 0x620bbc1770031 0x5cc00c416782ce 0x5d60ba801882e7)) (q (w 0x620bec17d0031 0x1eec00c46d38f56 0x1bee3e080188df3 0x6237ec7cd0031) (w 0x1dd400c47118f92 0x1c6e3e880188e27 0x6238ec7c50031 0x2c0c640198e4e)))) (q (q (q (w 0x46008818c8017 0x63200ac0150319 0xeac292418d8f5a 0x148e1d585228a4b) (w 0x1492293c3ab0a4d 0x14c429145258a62 0x149e29885268a47 0x14aa38fc8590f79)) (q (w 0x14e429747278766 0x1dd60eb89248a5f 0x5da340c53f0d01 0x1ea40b341778766) (w 0xe8e1d186d282cf 0x632369c8570df1 0x10a44f3418d90b2 0x1bee42d86fa8df3))) (q (q (w 0x1c4237ec8670df9 0x1e04389471190c6 0x1c6e435871a8e27 0x6238ec85f0e39) (w 0x14f40d640198e66 0x130c25c86da835b 0x1cce08b8a7a8973 0x1ea6008800b02e9)) (q (w 0x184a3d5c121143d 0x23f23d6c47d0192 0x15ac47e47bb87ca 0x19c10445698ad2) (w 0x19e447884e48f7b 0x1b1e34c86c68f83 0x5e23e2c111065d 0x44c52847c98972))))) (q (q (q (q (w 0x144624a85108f9b 0x1f4630984970c31 0x17cc2fc822b0ba9 0x1a1c11685d290af) (w 0x3ac073869a90b3 0xd8434e492582a6 0x29c6061847c93cf 0x29ee292869b0e01)) (q (w 0xe7255ac2590735 0x2b0e2fb8abd84b2 0x4400a800b1305 0x2b1e2348614958b) (w 0x17e2505c29b1415 0x1a22564c577156a 0x164433a4acb86e2 0x1392566c4e30c02))) (q (q (w 0x2b3e33c87330bfe 0x1f063e0829b0c09 0xe6a568c0d7029d 0xdec3434ad38692) (w 0x2b5e07184ae95ab 0x246256cc03302e1 0xd241cc4adb8536 0x2b7e30d860095bb)) (q (w 0x23f2570c11302a1 0x178a571c5b70b6a 0x37c0a94ae58b5e 0x1a6c37183d295cf) (w 0x216642c86828dc7 0x42c5284ae98c7a 0x2bb62e185f495d7 0x2b3a577c3510735)))) (q (q (q (w 0x1392567c4f9022e 0x1a22578c11309f2 0xb843234af385c2 0x259e085896695eb) (w 0x2bd63418af50d11 0x2b1257bcab50be9 0x15ec57b4ac58fd2 0xe141c487db158a)) (q (w 0x2ae434486390692 0x13cc3bb84eb0b96 0x13ac53586889573 0x142428583c894d7) (w 0x1c3a57cc68915ef 0x126c5094afb8d3a 0x28b651684e89427 0x15c42f481c90cb1))) (q (q (w 0x2bfe2d7867495fb 0x19d433c821d0b71 0x2c0616f83408b73 0x2c0e1f983ef0be5) (w 0x2c162fb83f70be9 0x18b2583c5290b49 0x2c2632b865d05aa 0x184a3a8c1570ea1)) (q (w 0x6ac17f4b0b8c72 0x2c3e18d8178961b 0x141a588c3cb0aad 0x11e2283c6d90dee) (w 0x2de3018601016e 0x178c2f4841b0b75 0x16e237bc5630b77 0x175a2dcc6db0e1a)))))) (q (q (q (q (q (w 0x16ac0fe8225077a 0x15620fec529160e 0x822386c55f07e6 0xd0a589c34706f2) (w 0xb6c1614b1586e2 0x24ba58bc3470686 0x184a58cc3f507f2 0xd0a58dc639056a)) (q (w 0xc9c33c4b1d8256 0x196258fc60509ca 0x194c33c4b218bba 0x2c960fd85d69647) (w 0x1f0630e84710f81 0x2c962d58b250b49 0x178a593c1fb0685 0x172c57a4b298b6a))) (q (q (w 0x2cae15c82fa95eb 0x273632d89cd0731 0x15ca596c69d0e31 0x112428d4b2f839a) (w 0x7ba564cac91663 0x19e2599c6ad0d7e 0xe40db4b3594ee 0x169259bc5590aae)) (q (w 0x16041e44b398b82 0x2cf62be85569677 0xf2259fca510fad 0x19225a0c4d709aa) (w 0xb7c3314b4385be 0x126c21388e4968b 0x2d1e2c0866691cb 0x199a5a4c6490cc9)))) (q (q (q (w 0x122425e85bb0ac2 0x1f743f3851b0a3a 0xd441cc45bb8cd6 0x2d362a982fe9697) (w 0x1b725a7c63f0cc5 0xde43444b51890a 0xdd43434b538b8e 0xb0a5abc63f16ab)) (q (w 0x2d6619f8343018a 0x19ea5adc37b02c1 0x1af40f64b5d8bbe 0xadc18041ed8d2a) (w 0xdcc156834096bf 0x171c1c4868896c3 0x2d962c1866696c7 0xa425b3c63f1589))) (q (q (w 0x60c3244b69843e 0xe245624b6b8b12 0x11dc34d4b6d870e 0x1b743ec8a2d03d6) (w 0x1f9c27784ed14d6 0x16b42cd87990fba 0x12d45394a2d8b2a 0x13cc5b1877696df)) (q (w 0x11242fb4b7189d6 0x2dd631a866496e7 0x2dde15c81fb067d 0x13cc3438b6d0eed) (w 0x8b43434b7989d6 0x2df606e814e96f7 0xd025bfc4c10a39 0xad430a4b818572))))) (q (q (q (q (w 0xd741cc4b838c6a 0x2e1e2e68684970b 0x1a623d6c7ad0c21 0xdb41d04b89815a) (w 0x2e3615c8a8a9717 0x2b3a5c7c14d09c9 0x76c2c44acf86b2 0x2e4e2e083c89723)) (q (w 0x19925cac225040d 0x2244c14b978c7a 0x1b942024b99811a 0xf3c2a34b9b92a6) (w 0x2cc330868d0ac2 0x148430086070c36 0x181c167862e973b 0x18f41e44b9f8c02))) (q (q (w 0x2e8e5ce89529743 0x1f743f38a770b71 0x170c14385f68b73 0x2b5e2608ad6974b) (w 0x15dc3f785af1509 0xf22542c7ed0cce 0xb7c54f4ae995d2 0x12b401383d2974f)) (q (w 0x101c59c4ba9895e 0x2eae1df850c9673 0x2eb6134826d0d39 0x6562b581950a91) (w 0xbc25d7c371067d 0xd343ec4bb18bfe 0x2ed616582a89767 0xe842b082590bc9)))) (q (q (q (w 0x18aa5dcc663176f 0x27fa5ddc6db0e2e 0x11a451349ff8842 0x18aa5dec57d0f36) (w 0x122c5dd4b2d965a 0x19d42258bbf85b2 0x2efc33a4bc18cf6 0x11644de4bbf8cf6)) (q (w 0x26f62bb866688b3 0x16fc58c8a130791 0x2f0e16d82be9633 0x2e6a518c57b1461) (w 0x2f162728b9b823e 0x289c25e84b70896 0x1f9c238851914b6 0x1fd43f187e50fba))) (q (q (w 0x163c3f787e10fe2 0x1f0458f87d8978f 0x1f8423887f30c3a 0x254c5ce87ea8f83) (w 0x112c2018a8509ca 0x289c25a84bd096e 0x2f1c3f6851914b6 0x11c43cc87dd0fce)) (q (w 0x1fc43f787c10fc2 0x1f063f287e30fea 0x16e2153c6c5054d 0x12dc52d8a270822) (w 0x163c53984b5097a 0x1fc423887f50fca 0x1f042ec87e10fc6 0x100c5d184e48b73))))))) (q (q (q (q (q (q (w 0x26f43f58a270802 0x29cc25a84bd096e 0x1f743f385b90fda 0x11c43fa87e50f32) (w 0x1f043f087e30fe2 0x1f8c3fa87e51546 0x1f0653a87e28b73 0x7f433383ff1779)) (q (w 0x2f1427141fd8fea 0x1bfc2938547094a 0x112c5df86db0bb6 0x12dc0fe87eb14b6) (w 0x163c3e084b5097a 0x1fd43f087dd0fce 0x19343f785fd0fc6 0x12f45e08a5a83fb))) (q (q (w 0x7f43f685af0a32 0x1f843ee87e70c9a 0x1fbc2fe87e30fea 0x10445cd41fd952a) (w 0xf223e0c4e309ca 0x199431986091672 0x12d433385810f36 0x29d63f487df0a32)) (q (w 0xbd42d9819d08e5 0x186c14d87d70cea 0x1f6430886191442 0x54c0a780510242) (w 0x1e643f38469094e 0x1a6c1e781c6950b 0x1b6c36e85910e0a 0x1004201811b177e)))) (q (q (q (w 0x14ac54284e309ca 0x12f425b89bd0fd6 0x29d43f68ab7096a 0x1f743f387df0c9a) (w 0x1f8c3fa87e10f32 0x16e40fe85d90bfa 0x71e3f28a950fca 0x12f425b87c10a35)) (q (w 0x1f743f3858f0a32 0x8c25941fd88e2 0x1b74492869b029a 0x139422584030236) (w 0x12f425b851b09c6 0x1f743f387ed0a32 0x7f43f784710f32 0x2e8433241fd8fc2))) (q (q (w 0x16042968b390b73 0x146c224892f0aee 0x12d44cd87e90fbe 0xa6c30347c18a32) (w 0x2a1636d871694eb 0x14842718b9f0802 0x12f425b89bd0fd6 0x146425a84bf1336)) (q (w 0x11c40fe87c10fda 0x1f843ee87e70fe2 0x266a0fec66b0fc6 0x14643e0c4b511f6) (w 0x71e3f281c703fa 0x42c53381211495 0x6d41ec855c83fb 0x1fd427887e29497))))) (q (q (q (q (w 0x7f254ac1c70fca 0x24ac3ec87d7056e 0x15720fec151120a 0x7f43a847d783a6) (w 0x102c10341fd80f2 0x29ac3a8c5a50b4e 0x2ea2551c5bf16e2 0x2e6255bc9530d66)) (q (w 0x186c30241fd83fa 0x2e66228851c963f 0x2e6e28e8451156d 0x2e763ee87e70fde) (w 0x1f940e384ed09de 0x1f8c3f887e108e2 0x147c56f4ba18a82 0x13ac5d08aa313a2))) (q (q (w 0x1f8423887e5038e 0x2e8654a87e30fe2 0x13a4056811f0d35 0x1b740fe844707fe) (w 0x114439480270796 0x246c25784ad0892 0x14b455187ef0a3a 0x1e643ee87e71742)) (q (w 0x1ddc27684ef152a 0x11c43f281c709e6 0x2e863f187f10fc2 0x15dc2ab83cb0959) (w 0x2bd61e18af49747 0x1a2432185cd1589 0x15e45b68b790792 0x13ac3f487df0af6)))) (q (q (q (w 0x2b125dec4f30eee 0x8ac1e48b790c86 0x17cc2ac83d503a6 0x2bd45de85570bf2) (w 0x15045ce8ba314aa 0x13bc54a84eb0fd2 0x11c43f281c709da 0x14bc3f187f10fc2)) (q (w 0x1a6a57ac7df1742 0x2bc36e8a2d0806 0x12b43038027079a 0x2bd43f58521095e) (w 0x1f743f38ba10fda 0x13b42778a950f32 0x1f8423887e5038e 0x2de2516c7e30fe2))) (q (q (w 0x1f6257acb7116ce 0x164453584e90242 0x1fbc2f18b9f0b5a 0x1f940e384ed0cd6) (w 0x199c2bb85610fda 0x71c3f88a9715ea 0x16ec3f745918fca 0x1f9454a858f1546)) (q (w 0x14845cf45bb838e 0x1fac29685bb0fda 0x12f436d87170b22 0x12d428984bf1336) (w 0x13b43f08471145a 0x1f743f387e309de 0x2a5433581c70fca 0xf5459e45918fe2)))))) (q (q (q (q (q (w 0x155c0eb8ac48b77 0x18441ea870d05be 0x1c5e294879b0c32 0x1e6c2c2845d125d) (w 0x2744344860916da 0x1ddc2758aa30b7e 0x11a45cd460989e6 0x1f743f385410e2e)) (q (w 0x1fbc5b884ed09de 0x71c54a85910c12 0x159c0cf47178fca 0x12ac07585470a9a) (w 0x28b626e8a51029e 0x1a6c1ff811f09d1 0xf2c1e780e7088e 0x149c51684ad095e))) (q (q (w 0x254c0fe86bb0d62 0x112422887290dba 0x1f743f3851d1236 0x2a542c885fd0f32) (w 0x13cc3bb84ed09de 0x1c5c3f587e5038e 0x18243f7858f0fc2 0x71c54a85910fc6)) (q (w 0x298c50141fd8fca 0x166a304c3c90b96 0x254c02986b10a4a 0x1474075845108e6) (w 0x136c26e814f02a2 0x1f743f387ef173a 0x13bc2c885fd0f32 0x1fb43f281c709da)))) (q (q (q (w 0x35c55744db8fc2 0x299c0e9814f14a2 0x1aee275868716f2 0xf2456283d50fad) (w 0x173435d86370c72 0x1fa43ef85f30bf2 0x6ac59f46bb977a 0x18dc3438b7914ce)) (q (w 0x117421c83c90aba 0x13ac3f487df0d76 0x136c55c8bbd0fc2 0x71c54a85910a82) (w 0x18c450444db8fca 0x25043ec46bb8c36 0x2874309834914ce 0x2eca38bc4eb0d0e))) (q (q (w 0xc5c17d869d0572 0x74c3ed89bb0736 0x173412c8ac50516 0x15ac36e85f30bf2) (w 0x195c32d83dd0ac2 0x18e435d87f30c12 0x1c5c30d86310c6e 0x1fac295851d0892)) (q (w 0x1f9c3f487df09b6 0x2a5427587990fba 0x71c27684ef0b22 0x71e3f181fd0fca) (w 0x71c54a87c10b21 0xf0c2e941c78fca 0x19742f0839c83fb 0x11c425743dd8a3a))))) (q (q (q (q (w 0x14ae23884ac89b7 0x136a2c8c9230681 0x18fc33245e181be 0x1aee31f86868c13) (w 0x1c5e34188e50cc1 0x1a1a394c0dd05e1 0x18e434247778c72 0x17cc32f86828f33)) (q (w 0x8ac342465f8b96 0x1f6612c83a08f83 0x198c3eec49d0c91 0x1f9e17086628fbf) (w 0x165a3f5c5030cf1 0x109403a47ed83c2 0x1fce08b84e48fdf 0x5c24ddc5610bd1))) (q (q (w 0x1de2504c0350186 0x13c4279881306f6 0x28b610185a8943b 0xb4a533c1ff0685) (w 0x72410c8419091a 0xe6a09ac137026a 0x29cc4094137869e 0x204210cc8031296)) (q (w 0xb440bc42d3863a 0xd1a20cc21d0636 0x29a43bc448d8402 0x2a5629485aa94d7) (w 0x2b8a551c1e104a5 0x1462557c56f0ae2 0xc741cc4ab989a2 0x46408e869a95eb)))) (q (q (q (w 0x2cfe18b8b84967b 0xd741cc82d50cf1 0x96c12f869496cf 0x46c08f869896db) (w 0x96c12f817896e3 0xd0c16d834696f3 0x54008879e970b 0xc6c34e4b9b900e)) (q (w 0x2e7e13f8250973b 0x18425cdc00b1735 0x9525d0c49d0926 0x80c0364ba38116) (w 0x2ef610083429767 0x94a5e2c52d0b55 0x2f1e10089610bde 0x94a5e4c5291741))) (q (q (w 0x124c23e4bcb84ea 0x278c0de8256979b 0x1b9e02a86e6979f 0x26d612a89b504ad) (w 0x15625e8c3870d0d 0xad419f4bd3834e 0x2a165428b0897ab 0xd02584c8071735)) (q (w 0x75c0de4b9b857a 0xad431a861297af 0x2f6e0d3825097b3 0x2f761b6836b1611) (w 0x2f7e1a180c5067d 0x90a5f0c2270bed 0xa8c3014be3831e 0x199c5b5866497cb))))))))) (q (q (q (q (q (q (q (q (w 0x60413a898e96d7 0x2fa651988a497cf 0x5d25f5c30b0731 0xb7c15f4bed8182) (w 0x26aa5f7c6190c22 0x6c417f4bf18426 0x5cc0b8825697e7 0x2fde11285f497eb)) (q (w 0x6da5fcc30b0739 0x2fee2ab855f03ae 0x98444784610e6d 0x7a411f4bfd84c6) (w 0x227c230873897ff 0x1692600c26304c2 0x15725cac5ab172a 0x115439a4c0387f2))) (q (q (w 0x66c0c989aa980b 0x301e216850c8337 0x1812604c6870d0a 0x265445c4c0b8546) (w 0x303e15182ee981b 0x26aa608c2df0d09 0x2e2a609c3ab0a62 0x8b42eb4c15850a)) (q (w 0x306622a88d0982f 0xd0260dc6310c21 0x8ac2e94b139626 0x307e3938612983b) (w 0x1562610c1991135 0xd4c1964c238aee 0xf546014c25853a 0x300e2e8868887ab)))) (q (q (q (w 0x7a4613c5210b2d 0x2e4e4cc8b929853 0x180a615c3f312e5 0x16042f94c2d8a42) (w 0x30c631887ac985f 0xde43424c339742 0x30cc3324c358b8e 0x108c2d54c338c62)) (q (w 0x2e843d64c378b4e 0x30ee0cc82429873 0x200a61eca73106d 0x3b42574c219842) (w 0x31061b18786987f 0x53a621c5c30b4d 0x31163b0887301c6 0x1e4261ccc390cc9))) (q (q (w 0x305c1a14c478226 0xcb260bcc370b4e 0x9f44224c4986a2 0x2c37e4c4b8e8a) (w 0x2b2a626c8b50022 0x2a627c5ad09d6 0x1ea2628c27704e2 0x1e8a629c27704e2)) (q (w 0x315641180110016 0x2c0b9817104a1 0x2b6262bc18d0022 0x2b66129825100c2) (w 0x315262cc47109c9 0x6340b94c55802a 0x31765ef8ad898b7 0xd0a62bc01518ad))))) (q (q (q (q (w 0x317e0f98c5d98ba 0x318634284a10c8d 0x543d34c638d12 0x7cc0ff800b18cb) (w 0x446324c67907a 0xc02632c83d0016 0x31ae0d78c6981e6 0x17d42fc84290ba9)) (q (w 0xd1c110834098db 0x31c61ec803a98df 0x157a639c22d067d 0x14a42ac4c758a52) (w 0x31e6063861498ef 0xde42e38c6116a5 0x31ee1e5855e98c3 0x11f263ec37916b1))) (q (q (w 0x27b43234c7f892a 0x2dee5bd868293db 0x320612b81f71369 0x169a641c5cd17cd) (w 0x321e0fb8c858b8e 0x32260f989e10685 0x1e5a322c9ed0c89 0x1dea4f6c4f109e6)) (q (w 0x17d2645c81f09e6 0x13c44094c8d8b7e 0x32460fc8342991f 0x27b43c285031129) (w 0x325631886849927 0x174a64bc5211011 0x1a141008c99885a 0xacc19e4c9b8d0e)))) (q (q (q (w 0x9c413b801506d6 0x8042d54c9d8492 0x2b1e30d8ac6993f 0x2e6a4cecc931339) (w 0x32643434c7998f2 0x6cc12a4c998d0a 0x328e0d28ba29943 0x3296018803504a9)) (q (w 0xbfc17d8ca797da 0x2bdc213850c9953 0x7dc62144278942 0xabc00a852d1957) (w 0xfe45464cad8576 0x2a92657c6630cca 0x32bc324849d077e 0xb4420a87ba954b))) (q (q (w 0x19d42f182170392 0xd023ddc5e50cee 0xb7c1708a3d00ce 0x89411582509963) (w 0x954031820a9967 0x32de2b185e4996b 0x182c2964cb984c6 0x32f61b883a09977)) (q (w 0x274265fc7d10791 0x1a22579c5bf15e6 0x17d2213c685084e 0xdd43424cc18aee) (w 0x16fc3424cc38c7e 0x19c63c812c998b 0xf22663c33f0682 0x7a42cb4cc988ca)))))) (q (q (q (q (q (w 0xfe41f888f49997 0x333e2bf8558999b 0x1a2a668c57d0791 0x1532669caf70712) (w 0x266c3f24cd58a42 0x335e1fb858c9337 0x336644c84bf1819 0x336e25f84c70ec1)) (q (w 0x336c3b784c11145 0x21cc268875c99bb 0x183406482c499bf 0x337c440460d85be) (w 0xb7c17d4cdd99ba 0xff61fe80a899c3 0x338e44e84c10ed1 0x33963b684c11141))) (q (q (w 0x339e13883830741 0xb12674c06304a1 0x33ae17f82fb0182 0x33b6183829d05e1) (w 0x952494c2031251 0x10bc03a4ce999d2 0x198c24e8b9299df 0x9525c9c66718da)) (q (w 0x31b2678c1db03ae 0x9bc2f34cf38b06 0x33de159834099eb 0x33e625a866719b9) (w 0x14e439381a718ad 0x14ec26c866099f7 0x33f61e0853f078e 0xd041a181ff17d9)))) (q (q (q (w 0x34061008a3c99ff 0x27a627589e90bcd 0x340e14582851611 0x341636e80810d35) (w 0x341e1de83c309b1 0x1be2297c3b30a5d 0xec450446f98456 0x1fbe02f87ee9413)) (q (w 0x337a546c53b1519 0xebc4ff4cdb99b6 0x1ea600a87a893ff 0x320a617c45d185d) (w 0x5bc6094c838312 0x31860c38c609827 0x2eea4c5c98b1555 0x26546574aab8a6e))) (q (q (w 0x32be0c48cd29777 0x28ea669c18119e5 0x14d45714a3b8312 0x2abe2998aae95c7) (w 0x15a20cdc1690335 0x2407c45698a66 0x6343d440f781ee 0x1ea615e8c7881f3)) (q (w 0x3da5f3c18917cd 0x1a8c0424c7982ba 0x208c62a40858d26 0x1f4432586128d47) (w 0x31561b186789047 0x152266fc21d11f9 0xa40cf4cf38a42 0x67e1bf83a08053))))) (q (q (q (q (w 0x1ac684c2250415 0x33a46844d0b8b42 0xef42ea4d0984a2 0x1e40c782549a1b) (w 0x344638085269a1f 0x6ea689c4750da9 0x17d268ac2c50012 0x263a68bc53b0a7a)) (q (w 0xbfa68cc1b10346 0x34342c54d1b8062 0x34760d88bba9a1b 0x1c342c64d1f85fe) (w 0x14443d64d218ab2 0x169403582069a47 0x1ac10f82069a4b 0xbea693c969160e))) (q (q (w 0xb7c17e4d29855e 0x347417d4d2b8cc6 0x175a696c2b10c6a 0x2fd2697c5a7186e) (w 0x31440088d31802a 0x31461388277031a 0x2c00880150e35 0x21ca69ac8b91a67)) (q (w 0x34de450888509b6 0x34e643f861d1105 0x57a69dc0bf0259 0x11840af4d3d827e) (w 0x350604780a89a7f 0x350e1b6836b18ad 0x264c6a2c7bd0681 0x2b2a6a3c36b030e)))) (q (q (q (w 0x167c2fa4d498b7e 0x35362e686889a97 0x2e1a6a7c4710c01 0x2caa6a8c5cd0c8a) (w 0x5da6a9cb8d03a6 0x14e40058011002a 0x355e15680f89aab 0x2e2a6acc01502e1)) (q (w 0x18744684d5b84e2 0x91c1d04d5d91aa 0x358610981ec9abf 0x1b3a6b1c16b00b6) (w 0x9dc1d04d658d5e 0xd0c034812c9acf 0x158c32c4d6997be 0x35b61008c5c9ad7))) (q (q (w 0xecc1d783b91649 0x26842aa8446964b 0x35c606386189adf 0x436087810d0d35) (w 0xd0a6b9c1ab0a59 0x35d61a38d5706ee 0x22c12b4d778346 0xa0c1448d568117)) (q (w 0x35ee05f83469af3 0xd417e4d7d85fa 0xbf26bfc2b91656 0xd40d48d819aae) (w 0x36165d686dc9b07 0x326463181fd0c8d 0x191e31e8ab283fb 0x346a559c5ab0ba5))))))) (q (q (q (q (q (q (w 0xfd43334d1b8066 0xf5c2234d8787ee 0xae4156864887af 0x362e0d782569b13) (w 0x35f26c6c22719d1 0xadc19f4d7d856e 0x34bc11585a69b1f 0x364e0ed8d209b23)) (q (w 0x31b26cacaa90c05 0x6c417d4d0d9a1a 0xbfc0d58d569b2f 0xcd41d04d9985fa) (w 0x139456386789b37 0x1f7e3ef8666958f 0x9dc5ed4d9d8b06 0x10de21b85aa9b3f))) (q (q (w 0x1f7a6d0c4bf0a31 0x8046cf4da38afe 0x2abc26186569b3f 0x38c1794da595c6) (w 0xbc26d4c3131b4f 0xdd41a04dab8546 0x4400a874e9b5b 0x36be3b2800b0eca)) (q (w 0x54008800b0e39 0x68c17f48ad915a 0x36ce0f98bde9b63 0x36d600a800b02e5) (w 0x8c40a380a500e5 0x173410685f70d12 0xebc1dc818d172a 0x109c2fb40738026)))) (q (q (q (w 0x1cc1e485cb014b 0x18c431f863d0a5a 0x51e0cc854880e7 0x36de34285ed0cc5) (w 0x24146dcc1110f09 0x36dc1d04dbb82a2 0x340e17d8d029b6f 0x1bea6dec577166d)) (q (w 0xb941518dbd185a 0x6340b88d551a06 0x22b419f87a3050a 0x2c6268173138e) (w 0x3e40c680150022 0x14fc318863f1aaa 0x29f44b18db70c36 0x2aa2681c3a1050a))) (q (q (w 0x7a41964aa98ac2 0x2b126dfc2a31b6f 0x271c4568dbf173e 0x5cc1b886a30692) (w 0x355407c8965189a 0x54008800b02e2 0xe0c0c6864d181a 0x2c225cfcd0306fe)) (q (w 0x2c0b88b9f05f6 0x303400880f9002a 0xdfc1c1818d0c9a 0x18c43314b9f9a06) (w 0x17d433f86629b7f 0x2e7c2c1828b1a06 0x340e0908db8973f 0x1d726dcc3710d09))))) (q (q (q (q (w 0x1db26e0c0ed01ba 0x1ed26e1c8a11572 0x371638987b909e6 0x371e00880150016) (w 0x4400a800b0f71 0x372e089877a9b93 0x37363aa80df1035 0x37043a980df0ffd)) (q (w 0x373e00880189b83 0x1bea6e4c8991b91 0x22a400880150016 0x313600a8c4c9ba3) (w 0x3746e9c07f02a5 0x23126eac7550e5a 0x24726ebc8110332 0x207439b8dd980fe))) (q (q (w 0x1fc4824ddb911a 0x232c6ec87449bbb 0x378623085f89bbf 0x1ce46f1c2610735) (w 0x3b41794de59072 0x8fc0298bf09bcf 0x186c5054de98486 0x282e32c86c30a92)) (q (w 0x32126f5c31d1225 0xf2c01d4c8583f6 0x37be0f0823e9bdb 0xbd26f8c2630735) (w 0x7ba6f9c0ad0542 0x37d6196832f00ae 0x14dc0e282d502f1 0x32c447781709bef)))) (q (q (q (w 0xbec17e803505c2 0x23a44424df985be 0xbf46fec0d71bf7 0x38061518c489bff) (w 0x302a701c0810d31 0x150c6074c0b88e2 0x186c54345438cb2 0x381e33c85191c0b)) (q (w 0x382e4398e098a06 0x383629f853b0cc1 0x23864fa88e11085 0x24744058199117d) (w 0xeec4c549f58486 0x18524c5c3b30762 0x69412a4e0f8572 0x384e27d86da9c23))) (q (q (w 0x337a4f3c35d13cd 0x337e2f485e50896 0x1b7422586f70a35 0x2ca237bc4c9099a) (w 0x56466e4b298896 0x385e1168c5c9c2b 0x18b470ccbad0e31 0x197432c84c905b2)) (q (w 0x13fc2b44e1b8732 0x387e02981f09c3b 0x1ec25aecb5d0a35 0x2aaa710c27304f2) (w 0xe6427f84fb05aa 0x388e2d789f70cee 0x389627f84fb0db9 0x1464225848b1555)))))) (q (q (q (q (q (w 0x2eb4712851b0cea 0x16bc5228e2306ba 0xb5470c862a9c47 0x8fc70f82429c33) (w 0x384e27f8e129c3f 0x6d4713c0f305fd 0x38ae2fe8cea9c53 0xe62716c1b31539)) (q (w 0x55c39a4e2f928e 0x24c40d88d929c63 0x90401081a09b27 0x4a467b41a1847e) (w 0x112c10a88de9c67 0x195a10ac5e90bca 0x38d666f84c90c3e 0x244c1a6834b1739))) (q (q (w 0x34825cec2630736 0x1a7271bc55919e2 0x1ec271cc311060e 0x4a449c4e3b8346) (w 0x179432886769c7b 0x390638683c89c7f 0x390e34a86b70341 0x14640d0848f11ed)) (q (w 0x1b7434a84c90d6e 0xe6c0f48b9d069a 0x686489831b062e 0x2f9643f8d3917c9) (w 0x19ce2f386730a35 0x1522722c12108f1 0xa62b18a8f0052 0x19da547c20304a5)))) (q (q (q (w 0x5643c14e478c52 0x392e04882529c93 0xdbc4fb85030f05 0x24c4da4e4d8692) (w 0xe6459185189c9f 0x394608e868c9647 0x333a729c5770cc5 0x39562948ccf834e)) (q (w 0x395e2788121158d 0x396641a887106a2 0x1ffc72c8e0110fd 0x380643981e1106a) (w 0x206a72cce550f61 0x11642fb4e019c02 0x388c33b887d0b5a 0x212c43c8aef04b2))) (q (q (w 0x21343d7887710ea 0x9d43d84e2386a2 0x4845204e5b84f6 0x24e272ec3ff10e2) (w 0xd447174e5f8126 0x101c2d44e61906a 0x21c2732c5c11cc7 0x12d44398e6794e6)) (q (w 0x16a420f85f69cd3 0x1ec41e485c304ea 0x18d431985830b02 0x21dc73486650cce) (w 0xf842a34e6b909a 0x1c04712851d0a4e 0x19dc33c8bad0bbe 0x21d4425887315de))))) (q (q (q (q (w 0x186c2b083510f5e 0xc0c73486650cce 0x21e4735887d1696 0xf22735c5fd10f6) (w 0x14a461b87d10b76 0x213443b8e611cd6 0x398643d88350ffe 0x39ae4408d390ced)) (q (w 0x37d2736cb4b1069 0x2bbc10886ad0d7e 0xd443d788751892 0x20d473683090606) (w 0x39843ff887f0546 0x388c43946ad8466 0xc3430987d10c36 0x20d43ff87271696))) (q (q (w 0x21c235fc5fd0b1e 0x388e5648df589e2 0x19dc27d87190c55 0x21f42d78b5d175a) (w 0x1ebc43a8aef1c46 0xc3443985fd06a2 0x1afc5a589470606 0x18ae35688350ffe)) (q (w 0x1abc31186ef08f1 0x46409086030c0e 0xd44624832f03ca 0xbd401081528c47) (w 0x79408c8c1301d2 0x3124197862303d6 0xa8c1a887af10ea 0x21fc73683090606)))) (q (q (q (w 0x1ffc70086ad0c56 0x53a311c81b106a 0xcba174c32f05d2 0x1ab6438862b8242) (w 0x1afe30c87d108f9 0x23a4377c1591b81 0x388e1c087b09c03 0x1e0a72bce5710e5)) (q (w 0x21c472b83591c02 0xcc403c8aa29c03 0x1e412a4e5782a2 0x39b60ad87349cc3) (w 0x1cd2737ccb517b5 0x39ce6e08e7182ba 0x38063118e011035 0x16dc36e86c103dd))) (q (q (w 0xcb424484ff07d6 0x146c4fd85e90bce 0xcbc22a811d0a3a 0x1cd443a884b10e6) (w 0x96413f827d10fa 0x21fc3ff82a30466 0x63c12741ef9036 0x370449582f500f2)) (q (w 0xcb40ac81e10eba 0xa8c19781110f06 0x206c0f787ff10fe 0x21cc22a867283df) (w 0x9fc13e887d0e6a 0x7bc1a483a104b2 0xfae1be8e2283df 0x7be3118e0103dd)))))))) (q (q (q (q (q (q (q (w 0x146a311c45514b5 0x21cc22a86738a06 0x380627c88708d83 0x1d72711ccdd0a31) (w 0xcba73ac7ff17d6 0x3a43464e7786a2 0x3a403e81529cf3 0x99c18186950d1a)) (q (w 0xd44577839904d6 0x1cd473b8119023a 0x1ebc43a884b02ae 0x206c0f7829b0ffe) (w 0x39d61a88e749cef 0x39d473b87c50f05 0x20d41a881ef0536 0xd643e24e759036))) (q (q (w 0x7bc14d86ac8f8b 0x4644d54e779036 0x53c187805100fa 0xd5c1a982f102a6) (w 0x1ffc0ad87351cee 0x1e0c0ac8dc10eba 0x206c0f7829b0f8a 0x39d442588750f5e)) (q (w 0x39d616d896283df 0x39de1c383890f61 0x9bc6df858310f9 0x20d41cc839b128e) (w 0x39f62bd8c8c9cf7 0x17343448b0515ed 0x954222855e9cff 0x3a0e4e288809d03)))) (q (q (q (w 0x220c73b81db1b7e 0x10b45a04e8584b2 0x18c43328c950d0e 0x3a14743c39d128e) (w 0x1ffc426887704b2 0x3a1641a81ef1106 0x39da4d6c61b1359 0x7bc44183491cf6)) (q (w 0x161422c85f89cf7 0x172c1e487b11d13 0x1a1c34486370c72 0x7bc441884d10ee) (w 0x185c53881089d17 0xb8c3d88cfb008e 0x2c1433e85bf1a12 0x142457b81431332))) (q (q (w 0x213443b8e7f1d16 0x3a1473d81ef1106 0x3a1a023c1570e6a 0x39ec023887d04de) (w 0x213443b81570e6a 0x11e0f78883106a 0x20d230bc44b1b09 0x206c0238783026e)) (q (w 0x171c3d84d8584b2 0x3a160888e569cf7 0x3a1e41a8783069e 0x3a1a745c03317ad) (w 0x11e6c2881b008e 0x206c6c2c8e910e1 0xc9c1784e879b82 0x11e0238e86864f))))) (q (q (q (q (w 0x3a1e73b87770f61 0x20d2746c4f30fe5 0x3a4612c8e8f8736 0x1a52243c4870c5d) (w 0x12d448d46b78d6e 0x21f43338e938e6a 0x21cc13d81db04f2 0x3a4029868c9d2b)) (q (w 0x23a4482833301ca 0x115467a4e978242 0x3a6e31f87b09d33 0x21fc74ec2a30d59) (w 0x3a865a086669d3f 0x3a962e58ea38b06 0x20d24ecc2db13b1 0x55c6774ea79c5e))) (q (q (w 0x61c16f814b0d16 0xb0400780c5017a 0x8bc67742c1858e 0x31405e814b02ae) (w 0x182c3068bef001e 0x2f616086870d12 0xa6c151804710fd 0x1a52023c7ff1036)) (q (w 0x21d442583091d2e 0x8be41a87ff0f5e 0x3a5c34a826b1c61 0xe743d788751096) (w 0xd2c3c18871045e 0x1ffc356834d069e 0x37046c2422f906a 0x11e40d8047045e)))) (q (q (q (w 0x8be13982791d0d 0xcca160c61b13a1 0x11542f342c7824a 0x1ab631886868c1b) (w 0x21f40ac8cdd1235 0x21cc13e873504fe 0x220c1c283a09b0b 0x206a743c04703de)) (q (w 0xe840234e859d0a 0x29658280a49d2f 0x21c4754c4f30a35 0x11546c28eab8f06) (w 0x21f413e873510e6 0xd247424d8584fe 0x36147438e970f06 0xdfc35d4d85808e))) (q (q (w 0x3a1613b82710f62 0x1e0c08883491cad 0x3a14743c81b070a 0x11c0f788831b0a) (w 0x220c6c28e850742 0x1ec2742c04703de 0x29bc39a4e978706 0x21f4275827d1d5b)) (q (w 0x3a1c757c873173e 0x220c0238d851d0a 0x361475783a103de 0x7bc4418e85008e) (w 0x20c0748152808f 0x2db408c811d0d1a 0x7be1cc839b05d2 0x7be0f783030731)))))) (q (q (q (q (q (w 0x2e4c333849d1475 0x21f44b78cc11ca6 0xba643c884d10ee 0x7ba6c2c26315dd) (w 0x7be3d788751096 0x20d41a887e10ffe 0x16b43474e859106 0x206a347c9691872)) (q (w 0x15d2742c0471d0a 0x15d62a4854d07c6 0x37ce1508df3065d 0x17dc4cc842d0791) (w 0x1a3e294868e9d0f 0x26aa175c2eb02a5 0x3abe07280e90622 0x21c2758c28f1bc1))) (q (q (w 0x3ad61988eb38242 0x249c2a486271c39 0x147c0cc86770cf6 0x16a42d588790b5a) (w 0x3ad40f081e3152a 0x1ffc3d7884b1cba 0x220c43988810fc2 0x387603f8e6c924f)) (q (w 0x21e40cc8e6d848a 0x3ade02387e10ffe 0x11f424c85110295 0x3c033805d17de) (w 0x11c2948a95172a 0xbd475782ee9d73 0x3adc0cc81e7064a 0x212c72e8eb910f2)))) (q (q (q (w 0x1f843ff87af10ea 0xd5c1a48e85008e 0x220c1ac878306a6 0x6441774eaf9036) (w 0x3abc4934eb78622 0x206c4398881008e 0x21ec0f48eb4924f 0x24ac0ac875c9d5f)) (q (w 0xcca75ac3590f06 0x3ad275dc1190542 0x3abc1ac87831c3a 0x11c3f087ff124e) (w 0x249e40d88831d0a 0x3ad6122814d05e9 0x3ad40cb81911825 0xccc196811d06ae))) (q (q (w 0x169a75ecc251d76 0x304a75fc6770b5a 0xbd418880e501d2 0xc4615181990a86) (w 0x38e434e8191181d 0xd4c18885230e02 0x1ebc43a858f1d7e 0x78c0f381e10a3e)) (q (w 0x21ea188c2a31d7a 0xa8c75e831103d2 0x249c43f8d3917ca 0x11c3f087ff1102) (w 0x1522188c8831036 0x1c0434a8527039a 0x204041869b0d1a 0x150e0cc823f048a))))) (q (q (q (q (w 0x249e40d8e5d1d71 0x21e25f2c2ed02a9 0xd5c3c18543124e 0x3acc198834906b2) (w 0x1ebc43a884b0b1e 0x3aec2fe80470fc2 0x206c44187ff184a 0x2045f283328a87)) (q (w 0x64434a868d023a 0xd5c3c18e6d032e 0x30942a18eaf06b2 0x1ebc43a884b1d76) (w 0x206c02387e10ffe 0x39422a1c8831d0a 0x16bc2f24be58232 0x39b619581509ca3))) (q (q (w 0x19dc2a485dd0ae9 0x1a5437f82d50a4e 0x72434686990e06 0x39b417a82ef01d2) (w 0x1ebc43a884b0486 0x78c0f381e90c9a 0xf42074c1991be6 0x149c2a4854d0ada)) (q (w 0xcbc37f86e11352 0x20c75986990d22 0x21e40cc8df301d2 0x1ebc43a884b0d1e) (w 0x79c0f085fd0ffe 0x3a60f4887b03c6 0x37a428f81d10a91 0x397407288790b56)))) (q (q (q (w 0x8ec17a82ef124e 0x1e0c0a882370106 0xd641a98329064a 0x21d442580e90692) (w 0x78444187ff0f5e 0x21cc2a181e910f6 0x3a602387e11036 0x65c0c88be50d29)) (q (w 0xcb46128eb506ae 0x38740a843538666 0x3a741ac83290f06 0x3a443f82a306a6) (w 0x1ebc43a884b0622 0x220c02387e10ffe 0x39e2074ce851036 0x149c2a4431181ca))) (q (q (w 0x65c0c889a886a7 0x19e22a1c1e303ce 0x34440ca456d89e2 0x65615089a90d36) (w 0x7be3ff81ef1069 0x1a3e43d829b1b6d 0x15842a4851f1865 0x664381c6310cc6)) (q (w 0x323443e49278ffe 0x1f840f7881a984b 0x18f422c41ef808e 0x180c24386069a23) (w 0x387638c8523090f 0x397634a869d0d62 0x30ca736c3090606 0x2044d44e798a52))))))) (q (q (q (q (q (q (w 0x91411f801f04be 0x3a1636182f3064a 0x3a1274ec34d0332 0xd343d788751096) (w 0x184c4d685589d0b 0x98c48e49ad8a52 0x165c20980550b7a 0x26a44d6887b0b36)) (q (w 0x1c3c425829b064a 0x1ebc1a688750d3a 0x2f466e4eaf8696 0x1c342b08af70cba) (w 0x21dc29489ad0ab2 0xd3c3c18349109a 0x220441a881b03de 0x2e2205ec0e9128e))) (q (q (w 0x7a42cd833300b2 0x3abc17880bd10f6 0x5e434a86b10a4a 0x3a140c781970322) (w 0x21e41a5834d0bfa 0x7bc44089471d3a 0x1f84074866b106a 0x1ebc40d87ff008e)) (q (w 0xb1a05ec84b10ea 0x2c423c869903ce 0x1bc430186070c3e 0x7a45f28332858f) (w 0x1a5435882c70a46 0x303c75b819702f2 0x2f443f82a305e2 0x1ebc43a884b1d3a)))) (q (q (q (w 0xd3402387e10ffe 0x20d440d81ef0696 0x1d7205ec9471102 0x3a165a08b8997f2) (w 0x158443e866104c6 0x147c39385490b7e 0x1ab4284850b0f5a 0x213443b8631192a)) (q (w 0x139274ec1990a82 0x18143178871091e 0xca400f86990162 0x8fc121871903ce) (w 0xc241ca81790d3a 0x21fc1518c0f05ea 0x21d442581991d3a 0xd341a4866b0f5e))) (q (q (w 0x19341a787830696 0x14a4665887a8c5f 0x16b428487ad0a3e 0x21e43188c950d5a) (w 0xe545ff8e6c9d3b 0x2ffe151834d05de 0x21c2736c12510e1 0xccc73686990246)) (q (w 0x1c64243852303d2 0x5e434a869d0d62 0xa8c5ff81970322 0x212c3178e9d10fe) (w 0xd2433587af10ea 0xd3c3c1834b069a 0x20d40f780bd0c9a 0x11c3f087ff1036))))) (q (q (q (q (w 0xe1450b40bd81d2 0x8fc0f7c2590742 0x2ffe0cc862f8662 0x9642b085631849) (w 0x7c01382430a96 0x90c12c8c8c984b 0x15842b1802310fa 0x1c0429385490a9a)) (q (w 0x65461282f31c72 0x21ec5ff81e703c6 0x6643d788751096 0x15360f4862e832b) (w 0x78c1838c251355 0x3adc17782f503ce 0x1ebc43a884b065a 0xa8c0ca4bff8332))) (q (q (w 0x37cc2a6887b17fe 0xdfc74b41958332 0xffc274887097ff 0x18bc0f0832b152a) (w 0x14a414d861908d2 0x65443c854d10f6 0x5340f782428657 0xcac19781ef85ea)) (q (w 0x2bdc51489ea8657 0x16b42d8868910fa 0x26a437f85251996 0x285c1c28e6d0d32) (w 0x150c4d6833110f6 0x212c14d82a105ce 0x21343d7887710ea 0x65c0c788790bfa)))) (q (q (q (w 0x179443e45438322 0x15644e385ad0ac2 0x8d42a6c52912d2 0x36dc196887b03c2) (w 0x21e4195818f0a86 0xa8c0f7432b832a 0x148c310860283df 0x1a622a1c6ff02f2)) (q (w 0x7bc0cb85430232 0xcb475b81e703c6 0x21fc15189e51b6e 0x21d442581950656) (w 0x1f843ff881b0f5e 0x220405e80e9008e 0x21f41458c8c8233 0x1e620cac5610ac6))) (q (q (w 0x21f45ff87b10b7e 0x32320cac563032a 0x158c0ca887d050a 0x249c74f41958ac2) (w 0x15fc33141ef8ffe 0x16b4665432b97fe 0xcae28f832b192a 0x21ec318887912ca)) (q (w 0xcae318832a8b63 0xefc1e1851115d1 0x39e434745118f5a 0x11c3f0881b01d2) (w 0x7bc43c8e790b62 0x11c3f080e9017a 0x206c74f81191036 0x20c70141198ffe)))))) (q (q (q (q (q (w 0x85c0f1823e83df 0xc943ec823e8b63 0x1a3e0cc862f8692 0x17f42c7819506a5) (w 0xccc0a68244832b 0x65443d81e906a7 0xbbc17a8e390e02 0x21d444085b10d1e)) (q (w 0xafa0cac1990f5e 0x18440c3868f8192 0x6523ccc5d312ca 0x2f4074881b0e06) (w 0x1f843ff81990232 0x79c1884195808e 0x3adc183869506a6 0x16c4607870385ea))) (q (q (w 0x1ebc43a884b1102 0x1acc1e849278546 0x17a410a84510e12 0x36c19043d18a96) (w 0x159c3578de90d9a 0x664121801f07a2 0xd4c0f487d905a2 0x21f42d88c0f05ea)) (q (w 0xa8c493864d173e 0x212c0cc819510fe 0x1ffc40d87af10ea 0x3a433580470fc2) (w 0xd2405e839310e6 0x153c22340db8232 0x4620cac20700c6 0x11c3f080bd0c5e)))) (q (q (q (w 0x1c0c17743d19036 0x21d442585b107a2 0x11c3f087ff0f5e 0xf4640d88810232) (w 0x1664665805514f5 0x153e10b821d123a 0x16f448e861b1641 0x16b420980550d0a)) (q (w 0x1c3c2928ccb0b36 0x26a434a869d0d62 0xb9c4d6887b0a9e 0xa6c14e82a1064a) (w 0x19ac3d788751096 0x65c0c788790692 0x1a1a150c5fd0322 0xd5472445258c6e))) (q (q (w 0x1b3c08a836886ab 0x1a54357868d0a9f 0xc4c183875d06aa 0x18be75983328b33) (w 0x7a411a854d10f5 0x21e4150862f03c2 0x47434c4235831e 0x2b412082170a86)) (q (w 0x1ebc43a884b029a 0x11e208ec2a30666 0x181c08b81150c3e 0x1b3c29183690c06) (w 0x38e435786f10e02 0xc4c3ae83550a86 0x163c08e832719da 0xe4c33587af10ea))))) (q (q (q (q (w 0x391208ac2a30666 0xb6432d86050992 0x1a3410b86f30d2a 0x534056891d0d36) (w 0x1ebc43a884b1b56 0x21ec73685990546 0x21d44258333022a 0xa8c1c9866b0f5e)) (q (w 0x188434e411590fe 0x2c429186050e02 0x1a640aa8543058e 0x78c194823b0a86) (w 0xa8c08a81e903ce 0x65c0c8823510fe 0x21d4425888107a2 0x1f843ff881b0f5e))) (q (q (w 0x2f443980e9008e 0x21ea08ac0db0232 0x21fc73c89650656 0x4763ff829b0546) (w 0x21ec216832b0f31 0x39e43188c950d5a 0xd2402387e11036 0x2f40748b9f0232)) (q (w 0x8d606d8879022a 0x1c2211dc7011c39 0x7240e882150622 0x7a40f3823b0d3a) (w 0xbbc17a82d106a6 0x1ebc43a884b0b62 0x9041328e72842b 0x212c59e423b829a)))) (q (q (q (w 0xf9c2b942a18f5e 0x8742f385e5058f 0x153c609432b842e 0x121c736832b0d5e) (w 0xb4415087070e32 0x21d4199823b064e 0xe4c33587ff0f5e 0x4745cf887d0c9a)) (q (w 0x2c46d5423b90f2 0x148c380869b05a2 0x397416c86030c0a 0x8ec0f481e703c6) (w 0x21fc10a81970322 0x21d4425811d046a 0x19ac3ff881b0f5e 0x36c32688790232))) (q (q (w 0x2e7c43e80470fc2 0x21cc05e80e9022a 0x2f62df85f6808f 0x36e29486371c81) (w 0x2c8a074c49b1d0d 0x220c1a888731bea 0x42208ac8811036 0x160c3d841198056)) (w 0x6460ab875c823b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(20,727945317275275029472891748392),(34,7822338328240803946633),(35,12483739734),(50,129207784038539),(57,2821383229564073083262740765387651077006278824),(66,163421989087055435124835434502),(69,788223404419457159),(82,76473450484243692709707952),(91,102158511920029105136517204),(94,1139543212648169648),(109,5132056293794037005353592938840230),(116,72846193342493847952310448),(123,12215058583),(124,1026919683100868776),(134,15089733908563463725062),(138,1135043458022162497),(140,7969682573058819350663),(142,9187564044322738634838),(154,1115162498626862568999740453831568170053509146),(155,35738087718941),(163,468430992672481327),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(200,86321394270232),(202,4726373434563204072960972771655851),(205,2089335797133173826439968242941962),(207,139101174407344),(208,90553272484463744277002300043414319183963914926153762),(214,623993417178057513059625566343),(219,819750800968704134),(220,1035927981531660455),(221,1035923583082487942),(222,1035927981128999046),(223,1035927981531652230),(227,1425454),(246,2028384577127457100133599765872650),(247,14942159963120948363279),(248,10994736881380184383498),(254,626472622208523650349258932396),(259,837765199746654346),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(268,1135043457753767990),(279,626471110239308633605372256342),(330,1080969475564880016),(331,136903694622889),(339,14757656497436332810258),(340,282280554095039643588122443794),(341,11289920815357093109778),(351,837769598330101906),(352,1139543212648267893),(353,1089971177462849682),(354,1089973376486105234),(355,13282196222757367849000),(361,9150404751430072582169),(372,9298280506221369540694),(373,31339772698638),(392,14351864157160289263626),(403,2250768520160596942870),(465,80273610948675),(474,14499591248083033849922),(489,1468229558448218118),(490,127008157278374),(491,936859786657513607),(493,69520909383212929630978182),(494,4464621025927824416824),(501,869298643206905942),(510,70427603743407104456769676),(514,1486246156249423882),(518,128656552321162),(524,1000292125770471208420668547106),(531,76473265980763713637466300),(539,1058470171273150607),(556,1085492868750647490),(559,1026937277300359313),(569,2028466291749516060052333485178886),(572,12470404365078758055954),(573,12470512453668838203410),(574,14228807826),(575,16242073746),(579,112434676557185976996626482),(582,1058448728716075162),(604,122408203798455938494070850),(621,517963990832963606),(643,2515266406971510306941989988876316),(647,16913244316),(648,5132066197616877931740325570429122),(657,194620672491619),(658,1139544311153205436),(659,194621209395299),(661,517963990832963654),(662,16242229475),(663,16242262243),(673,67128468243458542767206983551720685602),(692,2454431560583041301546289728946210),(694,563013731606028348),(698,108807751488354105707266086),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(712,73449401725068866288173190),(732,76473745596113478644990146),(733,136904701657289),(734,13429788193594314162220),(745,1080994218401956012),(746,1135037413930401964),(747,1135039063399170220),(752,517963990832963609),(772,139104932790453),(774,508966138030718993),(779,153824247165813226898073070772647151149090),(785,563012082338586641),(789,50031806079026),(790,13724936101522781667380),(797,9187577559523492823249),(802,9150688575525389566132),(803,139104932831445),(804,1135041812513849524),(805,1135043461982617780),(815,76473745654662473696542925),(825,68725986951197),(832,136355885326525),(838,14351864145614343323654),(839,950361788171845811),(840,14499438098204019736582),(841,14647012050793696149510),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(848,3318025),(849,837768498281513018),(850,3318039),(852,3350811),(853,14499591230488700059682),(854,1139547611231649980),(855,14794739135668052885538),(856,3187043),(857,3187015),(858,846779546028261515),(859,10884029392041627942946),(861,1139547609687883957),(862,3186987),(863,133605830836370),(864,563012081599881233),(865,544971292731129894),(867,11326598117525976858630),(869,614054529363309102598229131288),(872,3350845),(873,80273610948709),(874,2028448957264014187361744988487686),(875,3252597),(876,14647165200672710262850),(877,14942313105852063088706),(878,15052993570294320398402),(879,3285347),(881,252561531298705554139634548742),(882,3187019),(883,32039338462675541940101126),(886,3187027),(887,106115087179799),(891,67793143103437207897866538703366332482),(892,130307833077937),(893,1035908187906162790),(894,1089951383434608754),(902,127008761258150),(904,1080944184179867760),(905,702641815480746012),(907,626472924513747514806054297794),(909,1116972981198831736),(910,1053922586415644778),(911,125903880405126),(915,15705358563),(916,30790016974873),(921,562999985160208413),(935,684627416971264024),(936,8707921672960638042284),(954,136355079839911),(955,1139544311153000629),(973,8966176081197418266670),(975,819735405792378934),(977,837749804301860922),(979,864771402066083904),(980,1099011912359174291),(981,50033618018329),(982,134156727894228),(984,98967590600790),(986,80273610948698),(988,80273610948704),(989,170160459558587824708729868625326983553058),(990,1053937981860438171),(992,1139544858761240749),(994,68723436568605),(996,20106601897586841678289148997976522786),(998,50033617985565),(1000,133605831123122),(1002,1135006073687965820),(1003,1044962120431968425),(1004,12953550897),(1006,1135041812513890484),(1007,1135044011537268916),(1011,136904768463029),(1013,563013731605774365),(1014,94015492808802),(1015,111611974123661),(1017,414381199000559645),(1041,9298276039463032750258),(1067,9298244509318241714380),(1068,9335151511563212128460),(1110,1053941280395296874),(1121,1089997560506671187),(1134,783705507583754289),(1135,13429788191944845393964),(1136,8855301942176215605295),(1137,6980165667),(1138,1026942225639678146),(1139,1117019159009239136),(1140,6107389974),(1141,136351925075990),(1142,783720353071489158),(1143,846779546229465235),(1144,102816283074587),(1145,102261024579611),(1146,1094503917638443206),(1147,544999334170386520),(1148,8855473062466563088465),(1149,139104933011672),(1150,2028448957264014187371642338213922),(1151,1121528814205984976),(1152,15839617219),(1153,74962256293719262832951494),(1154,6107389966),(1155,1058448728514674830),(1156,2515288693821595256373964144181282),(1157,463901001410535466),(1158,100617059221639),(1159,100617059246215),(1160,1094478076094898346),(1161,62126769504303),(1162,1080949679992873053),(1163,50033618018359),(1164,12282380311),(1165,62128917250065),(1166,481917598943272974),(1167,4464621021529240969264),(1168,4464621025927287545904),(1169,8965991420966902775942),(1170,15089828501748159987722),(1172,1062978716488294539),(1173,3691192334),(1174,139104596893867),(1175,1139543212648366288),(1176,1044962122311065775),(1177,1139547611231568050),(1178,1139543212648317130),(1179,1139513522008596634),(1180,80273610948694),(1181,707150362641645626),(1182,1134987379708313724),(1183,64080595611984007657504902),(1184,98410317701146),(1185,16980418780),(1186,100065961238662),(1187,1116998272918667321),(1188,1040432131183337622),(1189,136351656386614),(1190,1121529912374952103),(1191,1116998272918749241),(1192,7121294490094010843182),(1193,14315123807345938333762),(1194,16980418748),(1195,106115422896301),(1196,846779546229497995),(1197,103366643826827),(1198,6899852479376994861102),(1199,1058448728581857446),(1200,1062978718233223343),(1201,132504104698031),(1202,1139547611231699122),(1203,103366642786331),(1204,1094504467595583658),(1205,9298280537558256320614),(1206,1139547611231748312),(1207,1121524407836917846),(1208,1085494517078286505),(1209,126457260597382),(1210,1044962120432017583),(1211,1040432130981970062),(1212,1035891143059628115),(1213,1134992872366907451),(1214,68723839205405),(1215,842269348726947979),(1216,15503745190),(1217,783706608773414958),(1218,1053905541636317280),(1219,116560246309013),(1220,10469769243),(1221,138555110088899),(1222,102816149790859),(1223,74962293209726508034556072),(1224,869295345141883022),(1225,869297544702107818),(1226,2040037),(1227,102816619372691),(1228,132505715417264),(1229,136351119515694),(1230,16912711773),(1231,129206173802669),(1232,1135039063399211180),(1233,131955691233424),(1234,35737886384145),(1235,1035927975893524519),(1237,2028404384168011861222355525255174),(1239,103912238383212),(1240,100616455241779),(1241,563016481592983602),(1242,8633913992245169733770),(1243,1116976274834137143),(1244,76169447916702588443394204),(1245,128100688592944),(1246,136905372786904),(1247,563016481593065532),(1248,6272586602632224104499),(1249,129207784136843),(1250,66524816007216),(1251,1139543212648317098),(1252,134705007132828),(1253,1080916691489529873),(1254,9335043359741414219832),(1255,508963939007463441),(1256,1139544862318485724),(1257,1116999922856960055),(1258,517967838720778295),(1259,96217737658511),(1260,139102986346675),(1261,79171280035855),(1262,139102986403957),(1263,139104060407989),(1264,103915594293390),(1265,96218677321870),(1266,517946946456313882),(1267,123617277192009961460531234),(1268,9334899240155627520048),(1269,1085497268072218825),(1270,1134992874514653275),(1271,1139544860908855483),(1272,1139547609688088764),(1273,1080959577744744497),(1274,70730646769417284110114830),(1275,563012083009683516),(1276,9150449786876590481433),(1277,563012083009585200),(1278,7084252354570109820987),(1279,1026942225639629000),(1280,8855301946026721869968),(1281,74962293209726508034818248),(1282,544999332425170969),(1283,1058442130840731787),(1284,116009685147786),(1285,601675432936124829964601581606),(1286,1094477526070509718),(1287,1094477526070542490),(1288,869297544030929050),(1289,139104060383445),(1290,1035875196986581031),(1291,85767678812187),(1292,53332488675353),(1293,819750799357165583),(1294,57128644878783260614418486),(1295,5838684185),(1296,1094498968359362743),(1297,100617461874835),(1298,563016481593032760),(1299,563003285842837578),(1301,68723839270941),(1302,1062978718233125003),(1303,12282380423),(1304,1085497268072095913),(1305,563012083009732682),(1306,1121528813870252208),(1307,50583642390587),(1308,8892267458776856535065),(1309,72846340898429289400500397),(1310,134702725243050),(1311,3959660566),(1312,563003285842771994),(1313,1099011914909311159),(1314,508966138433773641),(1315,1171478),(1316,100616656593031),(1317,127558852468871),(1318,6107144214),(1319,102815746965565),(1320,5838921754),(1321,53332421574685),(1322,14026547288),(1323,5838921742),(1324,14831853656),(1325,68725987041360),(1326,1085494518957400233),(1327,1035925232752582790),(1328,1269782),(1329,1139547611231781084),(1330,48384350666807),(1331,846779546028163211),(1332,68725987016733),(1333,6715317473098133602358),(1334,73450914385104509913620614),(1335,62128917282833),(1336,14228807831),(1337,68725987041368),(1338,98414009008210),(1339,16711876725),(1340,14831853648),(1342,132504104698025),(1343,16710967385),(1344,13356163207),(1345,14563418204),(1346,20605488388510002600252167781001789506),(1347,16712106073),(1348,136905573015644),(1349,1035928531555958952),(1350,1080992019110232231),(1351,1058442681200525451),(1352,47832514355250),(1353,116010759110803),(1354,1094503917571096746),(1355,136904701575337),(1356,1121523315976364201),(1357,1121529913046130869),(1358,127008760971399),(1359,1103484725191131290),(1360,1121530463808970968),(1361,96768768458795),(1362,623997044361407791260415459495),(1363,1121529911972389045),(1364,16711065705),(1365,297140974714950986839901093940),(1366,1237006),(1367,2535600816102142132265419658395682),(1368,1121529910025527388),(1369,72544293951494368339001514),(1370,11878801468),(1371,2069053394179905602635720538259522),(1372,66526963793945),(1373,869297544366366874),(1374,11878801464),(1375,132506990280809),(1376,8670996651920387014850),(1377,1085497266527543352),(1378,810743601982406702),(1379,73448811145479500027363354),(1380,75264524642039040540418108),(1381,1139540462862344379),(1382,37783212025555049519997010),(1383,563013181447299101),(1384,1237018),(1385,12684107824),(1386,1139544860908806301),(1387,436896998114123801),(1388,7158129430352400441490),(1389,12281339927),(1390,12684107832),(1391,134697892724818),(1392,6107144206),(1393,2535581007851665260734022372622370),(1394,563012083009781840),(1395,5838675982),(1397,10402586679),(1398,1085496718383251629),(1399,68723839295536),(1400,68725584314397),(1401,1139543212648267957),(1402,66524816048153),(1403,9335079443521531822237),(1404,76473265980758765432438941),(1405,13466573562360965169186),(1406,544999334170198057),(1407,563013732679901276),(1408,1103485275349622938),(1409,132506990485703),(1410,132506990485680),(1411,1094504467595583690),(1412,819754099772031030),(1413,1139544311555596466),(1414,127005875314838),(1415,1000292125438272184708288053282),(1416,127558852821063),(1417,76473192009122789901680778),(1418,1139516821147566234),(1419,8929066404872709161106),(1420,76473450479740094625972418),(1421,1139544311555645621),(1422,846779545692643467),(1423,134697892593714),(1425,4612231007314788229180),(1426,1135039063264878779),(1427,1058449279075852442),(1428,563012082808397901),(1429,133603213631654),(1430,2434178864865468816020628893401122),(1431,13282196222757367775281),(1432,14026547292),(1433,2150183021712667094620374800023562),(1434,1121515062860415036),(1435,8560329705972183711912),(1436,132506923581645),(1437,75264524651118265860980930),(1439,68727597441077),(1440,9187505488733100589209),(1441,1135041812513849523),(1442,136904768397491),(1443,136905372664009),(1444,9298280542512233480372),(1445,68723839295544),(1446,1049465720126496918),(1447,139104932921525),(1448,123314123368387317909225538),(1449,1139539913106481325),(1450,1139544860908806325),(1451,1139547609687875765),(1452,8929070911221921120426),(1453,1139516271526109336),(1454,4612194978517769224241),(1455,842273746773524627),(1456,842273747780214938),(1457,1139539913106366621),(1458,136905372663977),(1459,68725651284021),(1460,7084346957107501006992),(1461,623997044361407791259610415304),(1462,117269494144196338226946082),(1463,119305401016411),(1464,14942272563556993163270),(1465,132506990280785),(1466,136905506881717),(1467,8966176069101918019757),(1468,122105197422654854925770786),(1469,139104597278893),(1470,3691200537),(1471,53332153073689),(1472,1094478076094898330),(1473,1121529911972421813),(1474,102816485294234),(1475,1139544862318100653),(1476,684594426722836528),(1477,106115422879917),(1478,8966153550553756844200),(1479,414381199000264719),(1480,1080992019110232241),(1481,5111783787106310499644424087535788),(1482,8670987639222433071242),(1483,139104932790485),(1484,62128917250121),(1485,1094478076094660755),(1486,1012671526310898963759201902626),(1487,139104932995265),(1488,133605831155925),(1489,792729752825897095),(1490,1085496716772614289),(1491,134702725243034),(1492,12027736551604970209352),(1493,121509726724252),(1494,123616834470152191827386402),(1495,1139516821147631786),(1496,4317056072838673784854),(1497,71031845175179849388621963),(1498,282280554205729115229634494482),(1499,1049444828666798188),(1500,9187577533131924578412),(1501,1121530463741853863),(1502,1058449279075868826),(1503,20771621605574722358532351492748804162),(1504,1393959929388077116453983849704481997908934722),(1505,851282596369686674),(1506,1090000317876617386),(1507,72846451542859436610936974),(1508,1094503917571219669),(1509,1085463729074946190),(1510,14564352146),(1511,8486322025257252274310),(1512,1139544860908757149),(1513,1044962122311000233),(1514,1094478076094881962),(1515,1049465169229701254),(1516,1121529913046163637),(1517,1040428282691272873),(1518,7121294495598012334134),(1519,103366643761299),(1520,1085497266528559277),(1521,91812442529806),(1522,14351864159359312551942),(1523,9150670557827942441133),(1524,9297667978737956421706),(1525,35738154885145),(1526,873796744135131270),(1527,8966135548799832473746),(1528,16616688737389691836617105506075492358),(1529,127005875363990),(1530,7158124910807975280774),(1531,1085495065357689003),(1532,35737819283481),(1533,8523413684433464967302),(1534,941301804506161199),(1536,941305103041044527),(1537,1139531665762648237),(1538,648580475258585169),(1539,130306960687260),(1540,1139544860371943580),(1541,4280162589091381600311),(1542,1876088),(1544,1139540460714762419),(1546,132504104689837),(1547,76171182131347188388020378),(1548,8929305058264664907793),(1549,1139547611231699154),(1550,1080994218401956017),(1551,1099011915446534322),(1552,1035927976296177703),(1553,1121528813870399654),(1555,517973337956999210),(1556,4243237584543737667631),(1557,128108541304966),(1558,522480785875066930),(1559,136905372827849),(1560,1139547611231699156),(1561,139104933011682),(1562,1139544861915439277),(1563,129207784546474),(1564,136905574211810),(1565,463901001410535438),(1566,864759854442152000),(1567,48384350765111),(1568,702630267789516861),(1569,1085496717980573866),(1570,83569326612506),(1571,1080949679992823835),(1572,562985691509047338),(1573,8929021365024385925136),(1574,8929251051358054056050),(1575,1139516821147066461),(1576,8412584591307564245134),(1577,564559297937638673671957897362),(1578,563013731270271005),(1579,8412526042313250930856),(1580,517964540790104090),(1581,54408008332827574003646598),(1582,7158183480145401471146),(1583,7158183480145401471149),(1584,9335169527061300076717),(1585,9335169527061367193780),(1586,864790096045736000),(1587,58035339234529919429312576),(1588,824256599484997767),(1589,824256600088977543),(1590,9298244509318241452204),(1591,102816283992218),(1592,8523143442064859005063),(1593,1067455927970799786),(1594,1094503917571063974),(1595,1094503917638443174),(1596,106115087130769),(1597,127008760971335),(1598,76473487157030168680571050),(1599,14832787602),(1600,6862977020473640075402),(1601,9335169526511208620205),(1602,1139539913509134509),(1603,1139539913509036205),(1604,842269349196808334),(1605,837755298839748666),(1606,1139543212648366256),(1607,9297978721614351261750),(1608,846779545893945483),(1609,138548934877277),(1610,1139547611231781052),(1611,8486321992267675230262),(1612,9335151511563211866284),(1613,626471413208682846405227020459),(1614,564558995484809328130700501135),(1615,1058470170803527855),(1616,1040428282691043463),(1617,792729753027223687),(1618,96768768532615),(1619,7158142941701373878410),(1620,7158160956099883483274),(1621,1085496717980590253),(1622,4888642615820163868296429094371475),(1623,76473561164692741804105885),(1624,134702725243019),(1625,130303873360038),(1626,70729023428980979902275750),(1627,544997684567400496),(1628,4464621031976145002543),(1629,134705611301043),(1630,139101174456496),(1631,73450656274812013314064562),(1632,1121528814205984944),(1633,1139547610761617589),(1634,1139544862318485692),(1635,9003105586046356045980),(1636,72846193301957052991029393),(1637,486447590205251631),(1638,1094503917571219657),(1639,1121523315976298665),(1640,75264229494205887253414082),(1641,9298280541963685331113),(1642,517972787932479526),(1643,1117024664621293736),(1644,15368659031),(1645,10201538649),(1646,16644243545),(1647,1260133677798936866936261169511950583194779682),(1648,134702456807590),(1649,1053925882802675799),(1650,1089954680358510679),(1651,139101174358189),(1652,96768768655499),(1653,1089973376687440038),(1655,1067447679351627914),(1656,128104850071694),(1657,517972787999858726),(1658,508966136890007569),(1659,846779546430816403),(1660,15570501721),(1661,70730536080009972552138919),(1662,16711983256),(1663,58639839069350577686372486),(1664,1103511113872875695),(1665,10469466139),(1666,16617053857906804222925970537476907014),(1667,14564303000),(1668,8744810635517526139046),(1669,130305752514731),(1670,5111781311226231937892171847663784),(1671,96768767614991),(1672,76473745672688417816322242),(1673,156546505898356639173873874174679359504390),(1674,599232499111751435999570624679),(1675,16175112368),(1676,614091105974070521880817033383),(1677,12282093703),(1678,9187577558970112794791),(1679,9187577558970112794774),(1680,9150666051479267508390),(1681,134156727894237),(1682,71335294344893546842390699),(1683,73450951463264431780536494),(1684,100617462005907),(1685,1121523862846480534),(1686,9187573055370485473455),(1687,9298240006267967209642),(1688,4624869764775942602002249773301894),(1689,9150611980242568675448),(1690,1116991675178483832),(1691,133047350132758),(1692,1135040155125456982),(1693,85772310077578),(1694,121506437988496),(1695,132505178177688),(1696,7674638264414590042248),(1697,68915893012529460567990440),(1698,70729097265498520043225259),(1699,70729281732942006387622062),(1700,9335137998014611202235),(1701,8892389116999019921579),(1702,1139543211641372845),(1703,522480785270988887),(1704,76473708765689468830515373),(1705,8966153550553756868782),(1706,124806650757288),(1707,8412557571359201657000),(1708,564559297457987292910505246854),(1709,106115422871725),(1710,9298249016208954138736),(1711,869298093920968871),(1712,2028392006581302911773276692037642),(1713,247610677466957843638193053736),(1714,11695686131284848214050),(1715,106115489980585),(1716,914334090999971996),(1717,544999334170386488),(1718,8670843516337842946223),(1719,5111761502976456159723668949491854),(1720,1094498966211616915),(1721,1089995916675719335),(1722,68915671624569631903293594),(1723,564557181948496943650100715674),(1724,68915893003520062491336849),(1725,842270998262898835),(1726,102816619511955),(1727,133603213631623),(1728,8412557571358731862166),(1729,8412557571358731853959),(1730,563012080190840879),(1731,16711819465),(1732,9298262511619103187123),(1733,824254950485901447),(1734,851276548451647627),(1735,846779546565165203),(1736,9298240006267967250602),(1737,74962256293718160435454127),(1738,1121523858282397746),(1739,127005875388591),(1740,8523422685585472848022),(1741,869297544433631403),(1742,9298280542513910939817),(1743,8671010152272834715817),(1744,66526963794007),(1745,9298280542513239851177),(1746,170161290386944800003175935223805742743586),(1747,391843957598109721),(1748,544983387358937113),(1749,517946396499173398),(1750,1139513522210095258),(1751,810742502202212376),(1752,100617059377302),(1753,846779546028318867),(1754,68915929865476964667949194),(1755,481918149437308975),(1756,1139544861982597307),(1757,10469466126),(1758,75264524642109965081100456),(1759,139104933011688),(1760,12215058455),(1761,1089954680828477532),(1762,702641815480746077),(1763,8412526040113757782109),(1764,98967590600800),(1765,837755298705260571),(1766,102264782405655),(1767,564555065922452710034360025104),(1768,1035926881885814886),(1769,3154296849),(1770,6862873421732043481135),(1771,9150620988537844391975),(1772,481917598943272977),(1773,8633913975197638459439),(1774,50031738871825),(1775,73148645811492583603830831),(1776,132506721845393),(1777,35738154819601),(1778,864770299735277615),(1779,47832514355238),(1780,136123914136696357036982884273683326713862),(1781,544997681681260569),(1782,6124994650490130194503),(1783,94011465785382),(1784,62126769537071),(1786,68725987057750),(1787,14905496164052754554914),(1788,1103488573884522677),(1789,6442934294),(1790,10134224955),(1791,100617260105787),(1792,68725718564893),(1794,16711065689),(1795,1121465033202303036),(1796,1121465033202040861),(1797,1121465032463843357),(1798,16711983320),(1799,1099011913835569335),(1800,792729753027199111),(1801,122408351372412926619615298),(1802,136352395141209),(1803,71636012991137276994363562),(1804,19940793260981850140194676532354359330),(1805,168800160878696225431341495320059815796770),(1807,90068884532268669761585190),(1808,810745251450986582),(1809,136349643186268),(1810,123315045737123898500644930),(1811,100616455266439),(1812,127005875183751),(1813,837770148085809267),(1814,127008761045127),(1815,9150449851749722759228),(1816,86321931141136),(1817,846779546430840979),(1818,11053888578988780670436536738899043865155617488930),(1819,74962256293718159898493070),(1820,123617129618052973334986786),(1821,6752319075129434103894),(1822,6899789433930282745942),(1823,37783396483989134968823856),(1825,16949685320931284596141119062757670946),(1827,563016481123041333),(1829,96768768688267),(1830,477901983808778872989948846166),(1831,8633913992245169700999),(1832,563012083009781808),(1833,136905574195431),(1834,9187573052624927580329),(1835,792729745711652890),(1836,616567590478671110747331067990),(1837,1085466478122491990),(1839,788210208736362582),(1840,96768768655375),(1841,129758144340138),(1842,132506923409578),(1843,68725987016790),(1844,14563647574),(1845,76171477310722034492948540),(1847,579425760714622238660811366566),(1848,106113140441104),(1850,1085473625216540847),(1851,1139514620849135702),(1852,1139547611231772903),(1853,9335119983613417160790),(1854,9335137998015349260457),(1855,626470506071623299811903905949),(1856,1040455770549117094),(1857,1116939990950404144),(1858,5050884557558932928389536868130864),(1860,72846193301952654273282217),(1861,1049465169229701263),(1862,436899197137412125),(1863,105558888120368),(1864,105564995239996),(1865,977360291560693846),(1866,1121493625739747414),(1868,508966138030858257),(1869,9335174032305966874710),(1870,5132066197312616961117213856063535),(1872,9187523509178924023961),(1873,75264524628587072376348825),(1874,626472924403071551762119073945),(1875,1116998272918667324),(1876,53332421509149),(1877,85768417230928),(1878,648580475258634326),(1880,132506721984657),(1881,5771845659),(1882,2029367053930761338907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076580,get4 s2076580 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076580 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a0f1c1f70b51 0x16a20f3c3b50dea 0x2cea10ac21f0456 0x8d62fb85f90b9e) (w 0x8d411dc4631991 0xa3414387b08543 0xcb40598bb48657 0x35c47443538662)) (q (w 0x3acc72b435590e2 0xbec6748ca686d3 0x381a1e8c1b117e6 0x220c1a888731bea) (w 0x45641a81151036 0x134e5dd82df1549 0x153668c89291951 0x9d40fb8d1904a1))) (q (q (w 0x337452a8a388a9f 0x15ce43988810eba 0x185417e849514e1 0xe722ccc2b10c72) (w 0x13241a686db161e 0x14641cd844d08a6 0xb2457984eb0a36 0x9ec14087b10e6a)) (q (w 0x16fc2a6854f04b2 0x1ebc43b88751096 0x11c439881b109a 0x365c393454d9102) (w 0x32a22a7c2b11616 0x173e0d185b199d2 0x396c1e88c830f62 0xbf22a7c84d0a9e)))) (q (q (q (w 0x206c34282df06aa 0x1f4077462f808e 0x181c0a781510162 0x14842cb83250652) (w 0x16b42f6893110f2 0x1cd440d804705ca 0x148430340ef8502 0x1a94077862e8d9f)) (q (w 0xd241a6831b02f2 0x396c1cd839d0592 0x206c3d7887504b2 0x5440138be481df) (w 0x15ac03c869502a6 0x79466a854904a6 0x34242cb818f03c2 0x60c164898f0b5a))) (q (q (w 0x38ec67540278a42 0xf4443c8c83004e 0x14bc2b980fd01de 0x153443d854f10fe) (w 0x1ebc43b88751096 0x2204023881b109a 0x9e08a883510fa 0x3be33284eb1505)) (q (w 0x79672d863f15e6 0xbf22a6c4f310e1 0x15ae088854f95a2 0x39dc49c8783195a) (w 0x160c6548427035e 0x2f46468929160a 0x21dc2df81e507a2 0x796023881b109a))))) (q (q (q (q (w 0xe6c27583490d15 0x17b433284b50a32 0x96472d8b4f0c7e 0x63c684462f90fa) (w 0x146427586830a92 0x199443f84b50a42 0x2d3c31f8a9b0ac2 0x11c1e888790e4e)) (q (w 0x11f2345c87b109a 0x23ec3088ba10576 0x2afa352c6310c26 0x68c3d885490b9a) (w 0x21fc6758521031e 0x21e4393868b0d4a 0x21ec426804707a2 0x9c43e81e50c5e))) (q (q (w 0x9e08a883510e6 0x1bda0f2ce1b0739 0x9b4134834b0d3a 0x24e2317c3990cba) (w 0x1adc014468b81e2 0x148413682690696 0x158c0f2839d0732 0xb943d7887510f2)) (q (w 0x79640d8881008e 0x32dc225831b1211 0x24841a6834b073a 0x1ebc43a86b78736) (w 0x18ba378c58f1036 0xe541b4462f8ac6 0x1ebc43a884b0c5e 0x21e444082590b1e)))) (q (q (q (w 0x1f8440d88790de2 0xd545f943699102 0x1f84439881b06d2 0x8ba1aac66b008e) (w 0x1cd443f84c914b2 0x114422a8e3519be 0x4dc1cd89210f06 0x1ebc43a884b04b2)) (q (w 0x132430d88f6845f 0x11442d68cdf0d0a 0xe6c4908cb70692 0x2a8c1a943698ac6) (w 0x1ae40148521011e 0x9bc1ca86ab0e6a 0xb943d7887504d2 0xc5c18d80470fc2))) (q (q (w 0xc5c11783691036 0x21e40f285630636 0x21cc3d788751096 0x206c44087e10cd6) (w 0x1a142858c1c8053 0xe6c3c183490d0e 0x14bc3058259026e 0x21341e882fb1b26)) (q (w 0x11c0d885d91036 0x20d41aa887b0052 0xa63f08027022a 0x32540f2c44313c1) (w 0x8be2e381f70b52 0x18fc47480d71a3d 0x115443887351c42 0xd562ec80471036)))))) (q (q (q (q (q (w 0xd541b4c9e90a35 0xd5612c839b0692 0x23ec6df83f91721 0x1ab41fc8af68c5f) (w 0x3a6a355c8fb1b7e 0x94c0d18bbb03ee 0x39ec2d346b984aa 0x68c5dd824d0c7e)) (q (w 0x1ae442680651952 0x18c45dd85b080cb 0xd54032852d0d73 0x19602385d9109a) (w 0x8be696822f1cb1 0x17143238af70a19 0xb6c2be86850d0e 0x8bc6758b4f0c7e))) (q (q (w 0x21dc03281b11b2e 0x11c2ec8873109a 0x8be53c868880cb 0x18fc2c483f90cc9) (w 0x29fc2a44355969e 0x33ac39a818f1236 0x148474a83551c42 0x1764439862f10fe)) (q (w 0x2d42378c879008e 0x1a7428e85190896 0x1804333829f096a 0x15942b3820f0c06) (w 0x15243d8861b0ac2 0x33ac0c781a31776 0x17643d788751096 0x206c43c887f008e)))) (q (q (q (w 0x15940c183548acb 0x1bc435c887f0a42 0x21cc023884d10f2 0x388474945658bb2) (w 0x1ae62ec8d2d11f6 0x61c31f82db1931 0xf4417d86b919d6 0x19443d85650362)) (q (w 0x1f8401385d90052 0x20d44398047109a 0x89c6a84027822a 0x1adc43c40298f62) (w 0x1a12032c7af10ea 0x271a2b2c63915a6 0x9642b2852d1a4a 0x21dc0c18187131e))) (q (q (w 0x4542df88350466 0x2b4c41a4565804e 0x24bc224822f0d6f 0x16fc43987b103b6) (w 0x2a2a117c259022a 0x89c4e38b870c16 0x8cc1178181043e 0x8be0238027022a)) (q (w 0x118c39a82610d6d 0x2bdc4e886370792 0x2c140c084270716 0x21dc11780bd131e) (w 0x4542df8835109a 0x3542117c565004e 0x169403582070442 0x1594117852d138e))))) (q (q (q (q (w 0x4542df80270466 0xe2e1588b0a845f 0x4dc3c144638a52 0x1596426887715ee) (w 0xa442b2846513d5 0x11962df883504b2 0x13ac2328b310179 0x206c0c1818715e6)) (q (w 0x454013823310e6 0x1ec4110842688cb 0x25a405e8e7d160a 0x16fc42688771a4e) (w 0x11c0e98cea8d6f 0x1adc01482330d6e 0x154467540298466 0x1ec42138221138e))) (q (q (w 0x2f46468e7d160a 0x8bc23286b70052 0x11c42688770b7e 0xa608a80270466) (w 0x8be1a781570f05 0x206a232c18f0a95 0x2204335887300ca 0x21f413181150b1e)) (q (w 0x19601388350052 0x1a2434385c501b5 0xd241a7878315ee 0x1ec40d5870d0736) (w 0x98c40d884d10ee 0x36e02384630a52 0x34844b4818f1bdd 0x14a406d81810b8e)))) (q (q (q (w 0x146206dc87d04c6 0x187c2648601090a 0x114438086dd0a46 0x21fc4908b9d0896) (w 0x98c032854101b6 0x212c2c7802910fa 0x21cc40d87af10ea 0x22040138115106a)) (q (w 0x1e0c03f8e308053 0x19640d8137123a 0x18b206dc3530731 0xd4e32c865d0916) (w 0x1c641a985611bc1 0x36c1a583950d3a 0x964130825b0e6a 0x21d43d881c100ca))) (q (q (w 0x19ac02382e50f5e 0x1962fe881b03d2 0x247406dc07f0e69 0x17344c78259050e) (w 0xd4e40d88770302 0x196023838b00c9 0xc6c1c5cafb0b79 0xe6c1ce834d0696)) (q (w 0x17dc230873488c7 0x104c231825904c2 0x1484665859b0b5a 0x15cc1a9806510fe) (w 0x19ac3d788750bb2 0x206c43c81e91102 0x112c22881a080cb 0x68643e82631242))))))) (q (q (q (q (q (q (w 0x21d4425872700ca 0x21cc02382e50f5e 0x19643d881b1102 0x332c2cd84130b79) (w 0xe7418d8e4286a7 0x21d41cd834d0696 0x220402382e50f5e 0x118e2a0881b03d2)) (q (w 0x206a30fc57b1bc1 0xcc40ab86b7942e 0x15cc117881b03d2 0x21ec23182610e6a) (w 0x21ec0d080651036 0x21d442588810052 0x11c172881b0f5e 0x9c08a8873106a))) (q (q (w 0x16fc5698c948053 0x1e0c10f8e7e80cb 0x1ac1a4834f040e 0x14b44e385a50736) (w 0x206c426887700ca 0x39dc75540658b7e 0x2c142248583084e 0x19412c80bd191a)) (q (w 0x8cc42688770b7e 0x213443b86aa80cb 0x104c0c9838a8343 0x1484665859b047e) (w 0xd2c3c181a110fe 0xe6c1a4834d069e 0x176433587af10ea 0x11a0c9c81b03d2)))) (q (q (q (w 0x1c3c2de422f8d4a 0x332c2cd869d0826 0x21fc2908db7053e 0x19ac3d78875045e) (w 0x97c40d81e90bb2 0xd4a117c19304b6 0x684387887f0a42 0xd3c1a587830d3a)) (q (w 0x97c12d822f0692 0x21ec39381e90326 0x1ebc43a887900ca 0x1962ec866b1036) (w 0x18f443b884d08b1 0x21dc2df892f0e2e 0x64e0328577109a 0x1cd42e6861f0f61))) (q (q (w 0xe6c12c82611982 0x32ba0d0c577169e 0x173447f8b031a22 0x14bc54c85570f62) (w 0xd241a787831d3a 0x15dc5a781930342 0x213443b80650a82 0x19602388731036)) (q (w 0x2b4a0c9c22112d1 0x19443e81a184c6 0x45401388350052 0x14642768870845f) (w 0x199c34e84b50dba 0x179c2b085670896 0x1d442d685e5148a 0xd2c3c186ab0a5a))))) (q (q (q (q (w 0x212c1cd834d069e 0x21343d7887710ea 0xa7e43c88731036 0x1cd403c83fd0ccd) (w 0x112422a84b50482 0x14640f0821f0446 0x13ac2b285a70a36 0x171c64a86890a5a)) (q (w 0x8cc439881b053e 0xa7e032887d04c6 0x2d040d583d509b1 0x198c33387b10c7a) (w 0xfc42ae4353969e 0x1ec42be81ab152e 0x1a14344863f0aca 0xd4a1c5c81b008e))) (q (q (w 0x27c21a9c84d10ee 0x15f41e483fd95ee 0x1e0c1c585c506a6 0x213443b839b069e) (w 0x199a1a9c0471036 0x15942be838b9506 0xd4c2e3868909d6 0x21cc40d822f053e)) (q (w 0xa4032887d04c6 0x8be0138835022a 0x1a741528719090d 0x8fc0e280550336) (w 0x14841ce859b123a 0x1ebc43a884b10fe 0x18c4288419b83d2 0xe6c1a6834b0336)))) (q (q (q (w 0x213443b88790e4e 0x21f4131864d0cd6 0x18fc64c419b90f6 0x15640c7823e853f) (w 0xa96032887d04c6 0x21dc152857d15f1 0x15842f242a5909a 0x16b411f818f0ab2)) (q (w 0x1e0c74e852f054a 0x66c2a08df1069e 0x8bc43d81e90342 0xa4032887d04c6) (w 0x45441a881b004e 0xa6290859a804f 0x33aa032c2db05f5 0x2e4c2fa41158346))) (q (q (w 0x15dc13f8a8a8337 0xa9661e8848845f 0xaaa1a9ca731001 0xc346f344138d8e) (w 0x144641b880108c7 0x13c442484631025 0x13c444944638a22 0x1464231851191b6)) (q (w 0x422231c255031e 0x29cc4494565805e 0x9bc1cd457391b6 0x34cc6788c6d11a6) (w 0x8040f9834906e6 0xa6c17a45bd84a6 0xd02355c18f0d4b 0x16f435586b994c2)))))) (q (q (q (q (q (w 0x33644a5884701da 0x58c12a8463097e 0x1aae52b88008b7b 0x1b1e03c851909e2) (w 0x1bc61b983771611 0x204a37ac1f318d9 0x1b1e03c86c714ae 0x52a37bca571021)) (q (w 0x99c0bc470199de 0xe641cd83030612 0x1b1c52b894a84cf 0x2712363c5bd00f2) (w 0x1fc52b470384c2 0x204a386c3530e13 0x252a386c70d0e12 0x1c3e0e3870d0e12))) (q (q (w 0x11c430246c78d8e 0xd4c4e28c3c8e2f 0x2714409479984b2 0x1e6612c87991092) (w 0x15ca484cb7102f1 0x46c52845738f32 0x146c22686dd0d36 0x1ec03e889309e2)) (q (w 0x22dc3e788db14ae 0x12f425b894b10d2 0x1b1e3638573097e 0x1c7c6ba81f31aad) (w 0xbf417f8db1035e 0x5440a9810b01ae 0x8f23ccc98d132e 0xd0c17f81e1031e)))) (q (q (q (w 0x54c1a4810b01ae 0x98411ec39b02a2 0x1e663cc81c71243 0x9540d78a730f69) (w 0x1e403f81c7131a 0x1e6661e89970f32 0x249e00681af0b61 0x7fc0958d7719d1)) (q (w 0x24a645e8927127a 0x71c498c07f1241 0x1e6442489291353 0x91c6ba4799932e) (w 0x355c63582fb1276 0x223c444827504f6 0xc8c28c891b09e2 0x26b60ff8b1c9253))) (q (q (w 0x24f442489f195a6 0x9644cb890f1252 0x71c12c823c9253 0x24a450bc1c700fe) (w 0x35d23ccc2a50f32 0x1c6c0d181ff0256 0x26a443589270b62 0x1c6a494c4bf19b2)) (q (w 0x9644cb890f13e2 0x24a64948847142e 0x265c3cc84bf108e 0x379a363c1630d8e) (w 0xd024d4ca571a1e 0xbc4085829b15ba 0xc344f8c0ed14a2 0x1cda50bc72f0e56))))) (q (q (q (q (w 0x1d1c25f8a2994e6 0x1d1a363c6c70e92 0x24c12b4a17942e 0x35d4111814a94e3) (w 0x42c0a84a7986ee 0x29fe25f8a7294f7 0x2a6625f830d14d5 0xbc414d8ad30681)) (q (w 0x29ac4d480ed04b2 0x29a43bc8aeb097e 0xe424d4c4bf1532 0x2a661a083470442) (w 0x2a8e0a781131129 0x2ba6409879701da 0x1f3444949a99352 0x20440ab879515f7))) (q (q (w 0x26a636381571352 0x211c3be84bf14d1 0x12fc5354b039092 0x1a4c353812694d7) (w 0x2040598a730d27 0x53c3bf8773032e 0x29a46f382f102a6 0x12fc535830d01da)) (q (w 0x20420cbc32315d2 0x65c353c79515f6 0x55c58189a9038e 0xcec12941978d8e) (w 0x54406b807905fa 0x14624d4c10b029e 0x2bee25f8a6b933a 0x21c585cab504a5)))) (q (q (q (w 0x1e5438d836303fe 0x265c4878afb11b6 0x63c0f08244963b 0xd0a590c2fb068e) (w 0x1b2a59dc22d044a 0xe6412f825b16ce 0x71c17280fd12fa 0x1e541b18503163a)) (q (w 0x1b2e0ab8afb11b6 0x2c0a578c47115e1 0x55c0cbc1970d96 0xa6c17846c78d8e) (w 0x2bee04982548d97 0x253c4f84b0384b2 0x374a4f8c8391006 0xbf44ae8b1d81ae))) (q (q (w 0xddc6e48a49132e 0x2cf61a3834106e6 0x26c04e83e90079 0x3ac0738699009e) (w 0x13e350815102a6 0x71c04dc90f12b9 0xd0c0bc804f00fe 0x2d461a48361072a)) (q (w 0x1edc44b80fd137e 0xae445082b710a6 0x2e4618d8317167a 0x96444f8d190b61) (w 0xe6c2d685dd038e 0x215444c86771bca 0x225c07e8b511072 0x187415b88530f6e)))))))) (q (q (q (q (q (q (q (w 0x1ce459e82b91142 0x228c41c831b062e 0x228430e865b0cae 0x228c39c8b3d0572) (w 0x106c10d87c88bbb 0x1f2659f86770736 0x107403e803d013d 0x1a8425c804f082a)) (q (w 0x1f241b0839502f2 0x225c07e831b1722 0x2cfc26188530f6e 0x2cf415c88a10c3a) (w 0x71c04d8342809f 0x13c1cc89a50692 0x228c2ee8b3d056e 0x1c5a027c8390e72))) (q (q (w 0x35fc14d88a10c3a 0x1ee444280f305fa 0x27c4027812b0252 0x58c36388a51146) (w 0x1e1c4a78a2a8137 0x53a20ec8a51072 0xbf406b84b99312 0x227c55f86568987)) (q (w 0x14142d68da50f92 0x19e433b831b04b2 0x18745158b3f0736 0x225c26182b91142) (w 0x1e1c1b188530f6e 0x2282261c8a51072 0x42c2a745dd958e 0x55c261841c8d43)))) (q (q (q (w 0x26e36388a30136 0x107658485831019 0x11ec09386a90de5 0x14461f847b816a) (w 0x1b1e4008a5714a2 0x1bce395826f0839 0x1aa4001c003024d 0xe9470986dd02f2)) (q (w 0x2944028847b0966 0x1bcc076830314ae 0x186c33b85350436 0x12d425e86650cce) (w 0x13fc27d84f10d8e 0x49e1cd81c91c0e 0x5e435480010005 0x13ec27f8e130dba))) (q (q (w 0xea4259400189e2 0x26439b4003874a 0xe6c28e880114ae 0xeac1d486008133) (w 0x86c1818a510002 0x19dc0e486f30a6a 0x1994333861b0736 0x13c404c84b5097a)) (q (w 0x61cc81271c0e 0x63c11c8255038d 0x104a04cc25900f2 0x1cda093c16d0166) (w 0xddc000421b80fe 0xc8c1a0834906e6 0x160c2fc42398262 0x71c100888c8827))))) (q (q (q (q (w 0x26475a447b8436 0x1cac076814f02a6 0x7cc0e3839b04c2 0x41bb834303c2) (w 0x8e414d81310646 0x24c650400182ae 0x17dc4f985890a6b 0x10ac0bf839b04b2)) (q (w 0x1d426b83b9085e 0x52c332866300ba 0x33c16f82b30686 0x40c1818706e6) (w 0x604d81570472 0xace22a85af19e9 0x10ac39b85f3111e 0x41c0a58075085e))) (q (q (w 0x71c0ff8cf10cce 0x295c03c821b08f6 0x265407c834302ae 0x23e40cc81c6885f) (w 0x199c54b858319e2 0x29cc52d84b505ea 0x1aa61e5844688f7 0x10bc52b807908f5)) (q (w 0x26c4ca815701f2 0x12c2217c0ed0536 0x295c03c84470796 0x17403a84b50856) (w 0xb7c0a586650fde 0x55c04d842f019e 0x10be07683490686 0xc0b4873b1211)))) (q (q (q (w 0x3ad410d807f0106 0xbc40a781530612 0x3b421781f3038e 0x26c0ab82390536) (w 0xd0c0f0835d06c2 0x334a217c0010692 0x269440681c70402 0xc7c1ce825904de)) (q (w 0x3f40e086af0d9a 0xc7e3ce88050c9a 0x9021a9c4b506a5 0x71c50d86c784c2) (w 0x199416f80f903e6 0x10bc395831f06a6 0xd841ae834303c2 0x55c11c80010692))) (q (q (w 0xe72000c09b132a 0x9ae184823984d6 0x95c217ca1b02a1 0x42c19d802b005e) (w 0xcfc0f9842e8057 0xae0858b090056 0xac31a8c59101d 0x53c06b81090082)) (q (w 0x200427883530cca 0x4e409e8aeb0f3e 0x4085812b0252 0x99a000c09b02ae) (w 0x9ac36e86db13ce 0x146c25e84b7089a 0xd9a015c4f114e6 0x2bac40940419aca)))))) (q (q (q (q (q (w 0x9ec74c88d486cf 0x83c10e825501f2 0x99c34a87f5031e 0x1fc17a868d0d32) (w 0xc24181807900fa 0xbc40a9811f0236 0x22f445d886d029e 0x3b40ab87490fa6)) (q (w 0x12d461f46cd8536 0x236433284710de7 0x1b3636682b505be 0x99e03e8b7104cd) (w 0xd041a48a5714a2 0x22ec43688950d9a 0x204c0ab87490fa6 0x604d800106ce))) (q (q (w 0x68c26982751aad 0x71c17f89a917e6 0x5440a7807f01ae 0x1b3615c810b132a) (w 0x3cc25a856505fd 0x265c36680191452 0x42c09581390a9e 0x2444f1401982ae)) (q (w 0x75c53c8d568acb 0x198c082810705fe 0x2a3e4c9950cca 0x52a3f7ca4914f2) (w 0xe6a3fac34300ba 0x76c2c1825113e6 0xddc19a8d5703ae 0x5d43fac7f50692)))) (q (q (q (w 0xeec06886670fde 0xab43e48d890fba 0x265c4ca81570572 0x75c0088c5a90db) (w 0xddc08280f30cce 0xd0417e82fb06e6 0x265400c886d068e 0x66000809b132e)) (q (w 0xbf2436c1d70ccd 0x4ac49e80f30d9a 0x1fd449e49a9932e 0x1f7406886670fde) (w 0xae415687c91b12 0x1fbe0ab8997132a 0xddc082886d0fa9 0xd0417e82fb06e6))) (q (q (w 0x643a489a90fde 0x604d81570002 0x1de200cc529186d 0x1fbe0a7850301da) (w 0x2de22e4c5c90b51 0xd8c70347f58606 0x26a6528877910db 0x26a255fca510ef1)) (q (w 0x160c0cd47ef8fde 0x1fbe08587ee9353 0x26a5a8c0c71799 0xd9e1b380010fde) (w 0x7bc1cc87f50735 0x295c03c89e1038e 0x1dfc1a183490722 0x1c4a3f7c7730f12))))) (q (q (q (q (w 0x7bc00d81c703fe 0x1dfc34a81790d1a 0xd743fac7730f12 0x381c0e08a5706c2) (w 0x1fd25c8c99501f2 0xbc40a983090606 0xaf43f78b91041e 0x46c076829b056a)) (q (w 0x2ac454c8785023e 0x1fbe528899d10da 0x181414d8a9f1531 0x136c25a86650c36) (w 0x21b43c9878508e2 0x1fbe4ce87ef01da 0x1fba045c2010115 0xd9e04d800106ce))) (q (q (w 0xd9c3bc83631c11 0x1faa1b3c0010136 0x1fae67886630c36 0x1fbe11682271981) (w 0x2ba23fac133029d 0x19921b3c00106ce 0x31643c9486d963e 0xd241b189110f0a)) (q (w 0x267409680671c0e 0x21b254fc9970216 0x11c45398b91896a 0x1e1414d82b90f26) (w 0x2e4e1a483630682 0x2a6417e810516e9 0x2e4c7034b9d8572 0xb8408286649727)))) (q (q (q (w 0x2a6654c834105fa 0x2a7e54f899d1725 0x23640858c591129 0x2a7c350899d0572) (w 0x2ed60898c589727 0x26745ffc797112a 0x2e4c5ce8c0f91b2 0x26c0008367153e)) (q (w 0x319c049847a8003 0x2a7e6e981c686cf 0x1fe4076872f06ce 0x18c23d8c6486cf) (w 0xd0c1b387a703f2 0x3b4558829b14c2 0x1f6a031c2bd0ff2 0x295c03c807f13c6))) (q (q (w 0x18c1bb833518ca 0x18e3fc872f1562 0x30408481dd0091 0xb0c1df80d10012) (w 0x199433382df0c92 0x18c42284db096a 0x1fe40768849106e 0x346278883680c7)) (q (w 0x19e2031c84900c6 0x33c433183678c36 0x295c03c807f0fb6 0xddc63280d10ff2) (w 0x18c1a0834906e6 0x1cbc3fc80ed14c2 0x58c031c1571092 0x1df43e6883681a3))))))) (q (q (q (q (q (q (w 0x1f6e1708a8888f7 0x26c3fc806308f5 0x2c7c3e440638002 0xae442284710d9a) (w 0x29e463246cd8536 0x1e9c0eb812b1962 0x40c07986670cca 0x20f417e82fb020a)) (q (w 0x58c41b86cd132e 0x439780630136 0x21145da88368d9b 0x55c3be85030572) (w 0x35c5304a799092 0x2e4e17e8a991563 0x18c366815714f2 0x1f92000c09b0002))) (q (q (w 0x1b3607680639ba6 0x2441bb89e31b91 0x18e03189ad03fe 0x12d40828ded14c9) (w 0x6940ec8cf10cce 0x24c6448dc91c22 0xaf403187b90d9a 0x12ba031c0ed056a)) (q (w 0x22840ecc4711722 0x18e39c888500c6 0x2bac14d880301da 0x99c0a746cd9006) (w 0x29841a0834902a6 0x214c3db8897110a 0x26c0b180ed0d9a 0x439c88031072)))) (q (q (q (w 0x1b3607684b884cf 0x4401826702ae 0x4ac07987b884cf 0x29e64cb8b3d05fa) (w 0x68c3ee82970b61 0x25740958d750f92 0x24c40e3890f0f72 0x20e453c82b9055a)) (q (w 0x265c00088551132 0x1ce40b182670136 0x2bc445042978002 0x2e4c45288850572) (w 0xa5c3e4c1570f0e 0x6133809b0002 0x28440858a51085d 0xe840ed80f9043e))) (q (q (w 0x186c16f86790692 0x146425a86670cca 0x26e4ce8ae9132a 0x1aaa133c0ed1001) (w 0xd246b342978436 0x186c16f867901f2 0x265428c84b50cca 0x1a3405a84ae885f)) (q (w 0xc8433286c9096a 0x95462882c905be 0x63c0b481c50042 0xbc4001807900a2) (w 0x3b452b8a5105ea 0x2654326829b0726 0x204c281842e8643 0x26c6ad83210ef2))))) (q (q (q (q (w 0x26e0ae815901fa 0xc86729860b0ab1 0x1c8a217c21b14ad 0x1b263e68a5700fe) (w 0x252c28c442f885e 0x26740e3842f14f3 0x2cf66d0889295d3 0x2cf43e68da10f29)) (q (w 0x29e40ac899d167b 0x26e04d8159133a 0x71a5c9c21b02a5 0x2b84400442f885e) (w 0x10be21787791436 0xd241cf87eb1a85 0x294403c810b0682 0x1934606878514ae))) (q (q (w 0x11545ae89fa8fd7 0x350c3c78cd30f22 0xd041008349073e 0x1f340858723068e) (w 0x5740ac87eb14a2 0x1e5a3f5c64d181a 0x56407687eb1546 0x2a8e22a89fa8fd7)) (q (w 0x80412c880d1016 0x2f7419f83a112c6 0x199c570807919e2 0x204c39583531002) (w 0x5740ac87eb0ef2 0x57404d842f133a 0xa2c4d4409b82b2 0x10be59e8a7886a7)))) (q (q (q (w 0x26e0ac809b133a 0x199c60a85831aad 0x115425a888f0fd7 0x265439b851b0a32) (w 0x1e445da88d09353 0x1c8c5da8744967b 0x12d43f58b3c96bb 0xae44ca85190c46)) (q (w 0x2e2c10f8a108fd7 0x26a43f58b5c973b 0x1fae0ae81590572 0x6324d4ccb10021) (w 0x4b40b8834106d6 0x199c33281d71352 0xbec4ab810501e6 0x26544cb815905fa))) (q (q (w 0x1fac5ff88d896bb 0x5644ce8b5d0572 0x224a3f5c0010136 0x12fc3ca88d715e2) (w 0x314462b4af18a32 0x1fc0e38d5b1322 0xae45784b5d80f2 0x2bc615c8c0f133a)) (q (w 0x12fc3ca8a4d1125 0x267417e80d70a32 0x26c0ac87eb15e2 0x12fc469409b8002) (w 0x1fae28d851908aa 0x200a190c5770641 0x56404d8af18d9a 0x2b844424bdd8002)))))) (q (q (q (q (q (w 0x2ffe156889916ba 0x2d741a38b2112b9 0x256c1b588990d42 0x265c17e80f30f72) (w 0x1e1c39c8bdd17fe 0x40ac815d0136 0x26e03f86c68003 0x1a860f081f3038e)) (q (w 0xe2a04dc1e10135 0x1b1e03c838b99e2 0x295c1b0835d063d 0x15fc2ae431f9c0e) (w 0x71c363831e9643 0x265415a80f90136 0x12845a1431f8d42 0xc7c54186a18cca))) (q (q (w 0x20c484431f89d6 0x54c1ae83090436 0x71c703814f05e2 0x1cc414d820f03e6) (w 0x2426395873b0e4a 0x86c5a1c08316e1 0x1e4528838b038e 0x295c1b0835d02f2)) (q (w 0xad407c8e070382 0x1cec3928731132a 0xe2e39580ed1212 0xe2c3a281d90e6d) (w 0x13ac39580ed0536 0x7cc54f431f863e 0x295c36381c68717 0x265415a80f90136)))) (q (q (q (w 0xe2e40980ed0716 0x236426d84b50d41 0x1d2407688950716 0x13ac068831f1026) (w 0x58c0a4813f0686 0x7cc38740d18002 0x34cc13d87ea863f 0xe2e2b984bf19b2)) (q (w 0xe2c2de8ca50231 0x71c54181ff1246 0xd0c18f814309d6 0x58c0008149027e) (w 0x374c15a80d11316 0x26452b411981da 0x118c0498922863f 0x15cc38681c703fe))) (q (q (w 0xd0c4c581191296 0x40b18149027e 0xac449411981a2 0x12fc43488b70f9e) (w 0xae03c85bd0ae6 0xac548830d0ded 0xe2e26d88368057 0x118e4238845097e)) (q (w 0x118c0158709038d 0x13ac08c8a7901da 0xae06880010536 0x466076830d05e1) (w 0x118e424881311b6 0x118a2b9c4bf1125 0x285c14d80d10056 0x55c287402b81a2))))) (q (q (q (q (w 0xd02015c0010056 0x143c068c149027e 0xae000802b08c7 0x3bc2dec4a11b11) (w 0x1e62077c0010056 0x24a43a346a1897e 0x1e6451446c7897e 0x211a37bc1570056)) (q (w 0x55c37b84bf0d8e 0x1a8446d46c78056 0x55c01586c70e92 0xae01582b701de) (w 0x3bc015819702c5 0x143a015c00108c6 0x401580ef82b2 0x55c09f80628057))) (q (q (w 0x401580ed0536 0x18c01586cc80c7 0x71c0d7895c80c7 0x4fc49882ff0686) (w 0x58c39c81050292 0xadc2de87c90cca 0xac41c80631006 0xac4f840638002)) (q (w 0x55c09f804e8293 0x18c45181490986 0x118c000802b114a 0x600080ef0002) (w 0x1362015c4c10ead 0x198c24d804f87f2 0xa342fc40638cca 0x15b2077c4610b06)))) (q (q (q (w 0x9cc12941498c36 0x1d4a231c1f3032f 0x1d5a169c9b705a6 0x1d7a261c9b713f2) (w 0x7ec621450f94e6 0x9e40d182548b7b 0x1b1e6f8888e8d43 0x446da46f7838e)) (q (w 0x1ab4161470d831a 0xdec094813f16ae 0x1e6614b81c68e1f 0x1d123e4c7170e89) (w 0x71c04d88fb03b2 0x23ec16149098536 0x24a60008609018a 0x1caa4aec1e10481))) (q (q (w 0x71c48480ed0136 0x52c2e280748137 0x89400780cb0412 0x32e35686890586) (w 0x55c1a1809b0f31 0x4323ccc4b506f6 0x53c0a986dd0106 0x18f4344850d081e)) (q (w 0x221c0e3892d044a 0x24263c2884f0f66 0xb0c4c380c10211 0x10c33288fb0c7a) (w 0x3b448449b78c12 0x11cc30249099002 0x1e243b9879313e3 0x54c089811f0106))))))))) (q (q (q (q (q (q (q (q (w 0x181440749f9829e 0x24244fc80ed094e 0x103c318861b038e 0x18f411286890a1a) (w 0x25541a180f9125a 0x1c243974a178536 0x1e6453cc7f91453 0x1e660e381570e1e)) (q (w 0x3e41bc8929142d 0x12f43cc8163136e 0x38340008609096e 0x294c3bc4799896a) (w 0x1c3c52888011253 0xd0a50bc0010216 0xb0a04dc37b0136 0x2bdc1d980171862))) (q (q (w 0x16fc2c440cb8196 0xeb40098bfb0412 0x2bdc33183b3001a 0x61c5ab8cc30c7e) (w 0x135c26a80cb0306 0x25541a182970136 0x26e0e3837b02ae 0x894065ca590d11)) (q (w 0x18244db80f89507 0x1ab46038c94936f 0x8242e280ca953f 0x5c0078b410197) (w 0x2d7644482c38586 0x2f765ab8c071985 0x26dc26a8a9f16ba 0x2d7644483431506)))) (q (q (q (w 0x3e45ffc0ef0ded 0x2d741a4837906ea 0x2a0c4db4b5d9112 0x2f741614c0792aa) (w 0x301c26a8a9f1506 0xb0e00089550686 0x398a4dbce0d136d 0xecc3938b410b8a)) (q (w 0x18c46df87ad0afe 0x7625eec99509aa 0x13cc50e879301da 0x265407c8bdd0a32) (w 0xde41ba8335136e 0x26c0b18b5d0586 0x1e6450b829b0002 0x7660ab8a288137))) (q (q (w 0x20dc0ec87cd0ef9 0x71c04d81d98ff2 0xb0e38487388137 0x1e1a384c80302ae) (w 0x200c38487998f9a 0x71c04d88850e13 0x42400689448137 0x199c2c381dd0792)) (q (w 0xeb44768446928b 0x135c5a08467001a 0x16fc2e285a1128a 0x89431e82090e1a) (w 0x2d5c34486870272 0xd0419f895b12aa 0x4e61bd815701a2 0x1392476c0430211))))) (q (q (q (q (w 0x53c2758945894e 0x1c3448482250d12 0x4b405f80bb11da 0xd0419f895b0216) (w 0x12f425a8e0d0c12 0x440964909896e 0x3b440649b7802a 0x3bc1cd814f04c6)) (q (w 0x18240e3810b136e 0x285e1bc83491c1a 0x28a62d283af1581 0x3c07d80d50211) (w 0x161c5148209000e 0x199c31e867f0a5a 0x1c340218665152e 0xde447d8a17068e))) (q (q (w 0x12d470686091212 0x35423d87f881ab 0x294440140d595e2 0x23b43868a8308f7) (w 0x42c4aa833f0c12 0x256c09680bb017e 0x2a0c06549098682 0xcfc4848b4108f6)) (q (w 0x4b400b810b12aa 0x1c32065c34112b6 0x2004575834717fe 0x294450e85189213) (w 0x1e4250bc3470216 0x1c340778a531be2 0xd240e38909142e 0x7644ca837506f2)))) (q (q (q (w 0x1e6440141d9838e 0x32c0ec8af08f33 0x26c09c816301aa 0x86c490409b8002) (w 0x35641b80cb8e6e 0x16b42f241d9838e 0xdec1a1813b0462 0x71439d80408277)) (q (w 0x8fc03f82d102d2 0x7841cd823d1226 0x4c433583230276 0x1c5c468413b841e) (w 0x71c14a88e10276 0x199430d82b90536 0x111a484c6670ac2 0x4c1d780951662))) (q (q (w 0x2bdc275800d075a 0xdec2e68c2f0d12 0x1cbc4e78842812b 0x71c04a88e11212) (w 0x7643338561132a 0x1cec1688cde9213 0x1fc00189130e4a 0x1d0c39781530736)) (q (w 0xbfc06b815300fe 0x7042c181d711c2 0x26540e389091aae 0x285e333856102ae) (w 0x287625a84bd096e 0x20e4560c9310e71 0x40e38a1d16bb 0x285a50ec09b02ae)))))) (q (q (q (q (q (w 0x23e427684b1079a 0xbfc28e851901ae 0x355c54b858303ae 0x265433381d91212) (w 0x11543e441d982ae 0x4ec55487c98a3a 0x8f403f87428277 0x1fc121413b8276)) (q (w 0x238409d872f1213 0x265404a81c7052a 0x1f244848742812b 0x17e209dc1c711c2) (w 0x198c30d813b14aa 0x2546ab81d703a6 0x41417f818f01aa 0x55c4ca81c703b2))) (q (q (w 0x71c5ae82b90536 0x26c0008a1d02ae 0x8940eb818c812b 0x2d5c34481730cce) (w 0x34419f895b020a 0x25417e82fb145e 0x26c4cb800106f6 0x18142258d12812b)) (q (w 0x8f404180810bd2 0x35a42d440d584c6 0x17da09dc1fb0b8e 0x76623082870b9a) (w 0x186c0e380d5111e 0x221c33385610cca 0x223a14ac84f0f66 0xa546ab80ef01aa)))) (q (q (q (w 0x1ecc42788371122 0xa6c4ca81c7110e 0x1584332861b0572 0x129c5c740d58cce) (w 0x17a420b851313f2 0xa6c131823d0bca 0x2ed214ac4bd0572 0x171e3be884509e6)) (q (w 0xa543c884f31679 0x1584332861b038e 0x76415c84b50cce 0x311a0ecc2b90b8e) (w 0xae42e3814f052a 0x199c2b086650c36 0x3bc47680d7096a 0x71c06a81d91aae))) (q (q (w 0x199431e8987132a 0x35625b84bd096a 0x22820ecc6f7106d 0x186c06a88850e2e) (w 0xae414d84b50cca 0x35c5a68c2a81ab 0x53c0038089088e 0x1474085812d0892)) (q (w 0xa5654183431ad2 0x1bdc06b87f50a31 0xa546ab80ef11da 0x199c3c28997132a) (w 0xa56332863d130e 0xde46ab80ef03b1 0x265414a81d98692 0x17441e44295906e))))) (q (q (q (q (w 0x4b427580130d12 0x171e54183430a32 0xd7c1ad84fd11f9 0x147428c84510896) (w 0x704077888f0dee 0x1ecc44385c71aae 0x7644ca8785109e 0x20dc14a84d709aa)) (q (w 0x58c4cb8995110a 0x13cc38b879283b3 0xae414d82958a32 0xa522e3c6650c36) (w 0x174428647c98c36 0xa5430d86850d0e 0x3bc3e48bba852b 0xa6c4ca8d571b32))) (q (q (w 0xa523e4c2ff0572 0x41426a87c906f2 0xae414d80010b8e 0x228414d886c852b) (w 0x2c7c34245c78572 0x10241ed47c98ba2 0x21546cc8d830f72 0xde43e447f585fe)) (q (w 0x135c5a0845b0fea 0x1e40a780d70b8e 0x22844c4847115c2 0x76414a88550f0e) (w 0x265c4ca800101aa 0xae414d809502c6 0xde400840d58136 0x7ec0c641d992b6)))) (q (q (q (w 0x4b40b883471626 0x182433381d703b2 0xbf417d8a2f020a 0x26544cb809501aa) (w 0x1a2204ac0010136 0x26e57b83c90b96 0x182c19081d3166d 0x394c33382df0fba)) (q (w 0x21f443c82e912de 0x9843ff86231876 0x8f444181c700fe 0x3560e3807f04c2) (w 0x984387895d0685 0x35411e837b00fe 0x55c39a826100fe 0xd8c70540d5838e))) (q (q (w 0xc444a942958f06 0x2b8424184110102 0x14641f284e509ce 0x44c279814f0a36) (w 0x1ebc43a884b05d3 0x1e0c43888730643 0x20c682445b8ffe 0x2b8423b84830822)) (q (w 0x14641f284e509ce 0x171e08984f30a36 0x116c15c870f90fe 0x212c0e380d50f06) (w 0x20d443887af10ea 0xd0206ac09510e6 0x21e4564834914f6 0x1fc3118c3b10fa))))))) (q (q (q (q (q (q (w 0x13c40ab873504c2 0x20d4439829510e2 0x53c0858a98852b 0x37e40eb87b106ee) (w 0x24e4332866712b6 0xbec51780d7020a 0xa543ff899705fa 0x25442681c71106)) (q (w 0xc840e3429581aa 0x4e43c188710ffe 0x75c0ec413990e6 0x41449c86090cce) (w 0x265c17e82fb145e 0x21dc06a82950272 0x46441b4095812a 0x1d1a06ac8931002))) (q (q (w 0xbc40a9830d00fe 0x84c0bc413981da 0x90436d831b062e 0x13bc2768453134a) (w 0x98428c851d0736 0x1cac50d894b1022 0x4e4402879d0ff6 0x71c53c829b038e)) (q (w 0x25414d80d502ae 0x44c18687948273 0x766076814f05e2 0xd7c0bc42138536) (w 0x244c1cd831b062e 0xa3407c429584c6 0x252c4944321850e 0x1f343fc42138426)))) (q (q (q (w 0x4e4109845b8efa 0x35614d809501aa 0x2332065c0cb038d 0x1d1a09cc8d30b7e) (w 0x27c43a242139262 0x1fc04180810e4a 0x3ac5b88b788f93 0x8f40a887310e4a)) (q (w 0xf9c3e4892102a6 0x196c32b83170a66 0x13ac27786870c36 0x84c25f85190a3a) (w 0x14ce1bd81c70196 0x146427589dd0c09 0x211c42284bf08e2 0x55c1bd8533106e))) (q (q (w 0xa5437484568a67 0x195c1f386db076a 0x13f428086870c36 0xa5628c851d09d6) (w 0x12fc42787b3110e 0x17c1ed43b59126 0x37840548a5d0b0a 0x11242df828d0a5e)) (q (w 0x224009851d0dee 0x355c0218a490f6a 0xadc1da834906f2 0x224c25f8889012e) (w 0x17da02fc1c70572 0x147437b8449051a 0x1ba620585a8876b 0xd241bc83b51aad))))) (q (q (q (q (w 0x1e1425f805f18c6 0xae415688931112 0x102c524817480bf 0x169c2d483b31aaa) (w 0x1e542e388d6876b 0x1f2643488b70f9e 0x22ac42e87c30b8d 0x14aa3fac8cb0f1e)) (q (w 0x1e4c20584470796 0x13cc6e2844900f2 0x8f628c851d047a 0x8f427982630f21) (w 0x16fc6ab8a490a32 0x1f2425f82b718c2 0x2ada11ec53d0572 0x14ac30383df0a42))) (q (q (w 0x1dfc3c4879308e2 0x147427984ef09da 0xed23fac7f50a32 0x318411e8c63066a) (w 0x17c3e484bf0fea 0xadc14d8001038e 0x211202fc2b9055a 0x20c441b877d0b8e)) (q (w 0x71c02f883b0f4a 0x35415c853302c6 0x17e04a80010536 0x4e206ac4bf1235) (w 0x8f62d687471d32 0xed63a2891b11a1 0x147439584551019 0x8f611e84bf138a)))) (q (q (q (w 0x211c39780d51085 0x16fc470823d0a67 0x256c11282090b1e 0x3441bd8689067e) (w 0xe7211ec1c702ae 0x20dc1868de7063e 0x1e5218fc8931002 0x22dc3e7881105d2)) (q (w 0x1023d2c1c710d2 0x76412f825b059e 0x19ac4e2865b0732 0x1f343b98789061a) (w 0x1e9425f8929097e 0xc7c22d81c70646 0x17c0008095047a 0x32e0ab80ca83b3))) (q (q (w 0x71c14a83490ded 0x8f642787b3110e 0x9646f081d705f5 0xd241ba839b1b8e) (w 0x71c28c8295047a 0x222442787b3110e 0xa541bc80970f0a 0x213c3d98887038e)) (q (w 0x1ba211ec0970f0a 0xde409d425f840a 0x32c11e8162852b 0x2544498837097e) (w 0x32e0ec805f0002 0x12fc1da891909b5 0x167c35f85330426 0x4a411282090b7e)))))) (q (q (q (q (q (w 0xd0419f895b0d12 0x71c0ab80d106f6 0x14644a2814e81a3 0x44c11ec4f30427) (w 0x84a1dac795063f 0x1374257445b8226 0x1ba628c814f0a67 0xed417e80d7097e)) (q (w 0x17c0ec80cb01a2 0x2b0202fc001012a 0x2b4a065c1c702ae 0x186c310868716f2) (w 0x139430281ef09d6 0x11c40a780e715c2 0x71c14d82b91142 0x221442987b7112e))) (q (q (w 0x227a068c9890f0e 0x3442a741d984c6 0x228c38480cb1312 0x402f8839110a) (w 0x1e0a02fc095038e 0x1c0c39a815705d2 0x1ebc43a884b0ffe 0x2c8a065c881106a)) (q (w 0x1c0c39a40d186c6 0x21cc0658870876b 0x2560e3809500be 0x17c41a89310e69) (w 0x2b42065c095038e 0x21c40ab87830226 0x1c2603c82448def 0x21fc15c86f705f9)))) (q (q (q (w 0x32c0ab87830b8e 0x1ebc4398871012a 0x71c02f884b10ea 0x2566a2833e80bf) (w 0x169a065c8b51899 0x2c9a37bcd550e1a 0xde46a647a586f2 0x1d1c186872a8f93)) (q (w 0xe6c1cc82610feb 0x214e0b882fa9063 0x250a42ec00b0022 0xf161e283c70a1a) (w 0x21b61a1820503f9 0x232e46a84f1111d 0x23863a484f10e6d 0x4b2251c4a3130d))) (q (q (w 0x44c44748ed80c2 0xdcc58049098f22 0x3e438683469243 0x24c617582429253) (w 0x141a0f8c05703e1 0x17346e44507910e 0x251642a88991d4a 0x1f1c45785c711a1)) (q (w 0x261e3c88861111e 0x26de38689b7068d 0x13f628084fd0db9 0xbfa280c35b0d39) (w 0x34444a49dd97c6 0xd446f140d18f0a 0x27e6090821293e3 0x1fc07688e90e59))))) (q (q (q (q (w 0x1fda50bc1c71436 0xa5c50b890514ae 0x286e02f8027038e 0x208440e82e90ef5) (w 0x28763fb87a1102e 0x1e1452ec0ed147d 0x13cc55f4a799002 0x287453c89f90242)) (q (w 0x245c40f4a79838e 0x29e453dc803110a 0x17c50d8157004e 0x29e648b88849437) (w 0x277211ec1210479 0x1fc541c15301ae 0x1cb455bc2611533 0x2afe02f81c71436))) (q (q (w 0x322c560c45b0ef5 0x2afc0ab8027103a 0x23844fc4abf80be 0x2c0603f821b1593) (w 0x2a0a564cac90e6d 0x71c5808ac904c2 0x8fc19286049627 0x18fc2388ceb031e)) (q (w 0x1a1c3a283258c36 0x2c8e1cd83490d5a 0x2a2c039838901f1 0x18242c085830aee) (w 0x1ce4ca86670cca 0x41417e829b0665 0x9644f9823700e6 0x4844fc84eb1646)))) (q (q (q (w 0x1ce0e3807f0436 0x2a0c13089050e6d 0x71c0b18b1300e6 0x2afc50d805f004e) (w 0x1f1414d856a80e7 0x27ce3c288950ad7 0x2a2a589c99d13f2 0x223c51a80ef1282)) (q (w 0x71c12c826317fa 0x1e141a78111026e 0x1a1c19287929647 0xc961cd83490d5a) (w 0x1e3c14d81e90665 0x3bc05e8a351516 0x964131879108c2 0x27e427584f3064a))) (q (q (w 0x55c5898b230242 0x17c01381c700e6 0x3532039cabf1436 0x267433d43258712) (w 0x1ce42fb81570b5a 0x30041318261113e 0x22941a8839b04b2 0x2c8e55b87389627)) (q (w 0x25142e58b410c11 0x3004131889f0bee 0x1e1c1a7839b04b2 0x71c5898b2302ae) (w 0x207c42a8a1b132a 0x2252039c05f00e6 0x9841cd8351120a 0x224a4a2cac91602)))))))) (q (q (q (q (q (q (w 0x55c64989f901a2 0x86c54140d1928a 0x2c4e6ee8746928b 0x1cc4392873b11f9) (w 0x196c48d84510636 0x186c58984bf0a3a 0xd241a5834d0d0e 0x27e427684ef09d6)) (q (w 0x1d1c6ec81389627 0x1c9439d8de88273 0xbfc6ee818f0e62 0xc6c06b80eb01ce) (w 0x4e425f865b029e 0x2c4c34386890c36 0x13ac1cd83490696 0x4e64a2812113f2))) (q (q (w 0x7bc198834b16f1 0x53c0738905046e 0x1c9439d87370242 0x4e609c82610e62) (w 0x2c3a4a2c1370f09 0xd34482839d03de 0x53c1cd80e70696 0x1dfc3c487730f2a)) (q (w 0x251409089f909e6 0x22340f48330928b 0xd3c08885f70b7e 0x9643c28bfd111e) (w 0xe541984b0f84c6 0x1e3c2b081e90cba 0x12fc23080bd1bc2 0x27e427987950f22)))) (q (q (q (w 0x9641318b0f0242 0x34409c8157128a 0x17c01381c7157e 0x153a039c0731436) (w 0x4e61a780d19282 0x1ce40ab834f8f0e 0x207c44281211bba 0x286c02f81c700e6)) (q (w 0x25161a6817880e7 0x1cba50dc1d30be9 0x1df255fc8371bba 0x20dc55f8157047a) (w 0x205441c8027038e 0x33aa02fc05f00e6 0x256c0bb40739ae6 0x2afe15c8d7f0d7e))) (q (q (w 0x1b52133c26710e1 0xf9420884b70236 0x296c5398a270426 0x1cc439b874911c2) (w 0x2c7a587c73b0e4a 0x13ac17e86870536 0x11c40a7821301ae 0x136c14d8b909627)) (q (w 0x2c4c085814d0682 0x11c40418081161e 0xeb42ab4b0f8e6e 0x24843324b138766) (w 0x2c8e15a8094963f 0x2a7e47d84d5153d 0x13bc28d841109cd 0x35fc0bb86be964f))))) (q (q (q (q (w 0x116c3c94b3d8572 0x6d4638445b9122 0x2d3601f80f3011a 0x4b25aec12b1c79) (w 0x1e0a5c7c0070012 0x21d43d788710e1e 0x1b4c2e3470f9096 0x1ed437e83a302ce)) (q (w 0x36b21d1cb3d0e26 0x26da59ec0111aae 0xddc64849b781f2 0x2ed64f38e249723) (w 0x2f7600580151b9d 0x24a61ba83791251 0x1fda5f1c2df01f1 0x1841ed4bfd8242))) (q (q (w 0xe242858c0297ff 0x23ec0eb8cea9807 0x3e442e4c078cce 0x214e0ba885290bb) (w 0x115e36c86eb08ad 0x7ba36cc4f113f1 0x98c4e240b38166 0xa36146861e8dd7)) (q (w 0xcfc4ad8a2f02e5 0x4ac09487b88c3f 0x304e16a8676981f 0x307617e80f10d7d) (w 0x5561978adb02a9 0x348a612cd890cc9 0x30ae34286870b3e 0xd02608cc1118c5)))) (q (q (q (w 0x5c37d4c2f856a 0x19043324c3d8026 0x31361b987b0988f 0x4400580150e25) (w 0x2c00a871098b7 0x11c43034c678022 0x213c47e4c718546 0x31b247ec8870f66)) (q (w 0x2232648c5f5045a 0x1d42650c8cf09e2 0x184a653c5a70442 0x2e52347c6110d1e) (w 0x32a61d98013075e 0x169a092c1250d31 0x48c0924699845a 0xf242e28a288247))) (q (q (w 0x28a631a8662824b 0x1b5263dc18f18f5 0x100c2744cad88da 0x87c3864caf823e) (w 0x33260cc8cf29963 0x1e3a665c3831aa1 0x37743a04cdf82b2 0xdfc6aa4ced904e)) (q (w 0x74c2ac4cef8706 0x34d2682c1db19eb 0x3262687c38306fe 0x252688c18706fe) (w 0x344e145828501f2 0x184a68cc0f90d7d 0x20ba692c2db05c2 0x5442e4d27920a)))))) (q (w 0x1664343485d831a 0x61c14945998c72 0x27942ee4d2d8306 0x34ce0ac805e93cb) (w 0xda60a883691211 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,138551015710807),(1,5839020054),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1094503917571121322),(19,12886425686),(20,517972787932512298),(21,7084234324780115484736),(32,2515266397298923014271456770277404),(34,7822338328240803946633),(35,12483739734),(39,128107668996248),(47,12886327449),(49,136905574031512),(50,103916131229862),(57,8929246551057699864745),(66,163421989087055435124835434502),(69,8670811983992216232071),(74,8633923006042299809964),(76,3288653839),(77,626470506071704371203474423965),(82,76473450484243692709707952),(89,122406174435908355400884239),(91,102158511920029105136517204),(94,1139543212648169648),(101,1089970077414260850),(104,100609340956698),(106,544997683829071889),(109,79170608947215),(116,72846193342493847952310448),(119,136905372278929),(123,12215058583),(124,1026919683100868776),(134,15089733908563463725062),(138,8929061901823508865193),(140,544983388030165042),(142,9187564044322738634838),(145,122407096840672632358789126),(146,76473229087284912872554690),(147,282270278373146871828672757766),(154,1115162498626862568999740453831568170053509146),(155,35738087718941),(156,824194469896364058),(157,9335110950576108970140),(163,468430992672481327),(164,1103450634692812860),(170,824191721117270030),(179,80273610948643),(184,873790146729820294),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(200,86321394270232),(201,8966180598543021482157),(202,4726373434563204072960972771655851),(203,788225053955334286),(205,623997044324478273214184030380),(207,139101174407344),(208,103911432658991),(214,623993417178057513059625566343),(219,819750800968704134),(220,1035927981531660455),(221,1035923583082487942),(222,1035927981128999046),(223,1035927981531652230),(227,1425454),(236,1080916691489529903),(241,1062978718233125037),(242,111613115228333),(243,2434136767347830231678982132613144),(246,2028384577127457100133599765872650),(247,14942159963120948363279),(248,10994736881380184383515),(254,626472622208523650349258932396),(259,837765199746654346),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(265,436899747497435162),(266,129206173704365),(268,1135043457753767990),(269,79170877382671),(279,616566985941803192001534238888),(282,616566985757421333402327842989),(284,35737886334993),(285,8892357580805304238225),(286,436899197472956445),(303,129758144192651),(307,12214550551),(309,35737819226129),(326,132506654679185),(330,1139539910891774108),(331,819734303059140655),(335,76473745650166568704188588),(336,616566985757421325704538464401),(338,1135012665723912256),(339,14757656497436332810258),(340,282280554095039643588122443794),(341,11289920815357093109778),(345,4612194984015662948369),(351,837769598330101906),(352,1139543212648267893),(353,648571128738406447),(354,1089973376486105234),(355,13282196222757367849000),(361,1116992773347090489),(372,247617327665806398967580475421),(373,31339772698638),(392,14351864157160289263626),(399,53332421566493),(400,8892357563211104788625),(402,1139543211641249949),(403,2250768520160596942870),(405,1085466478122246230),(423,6752210945300486381594),(425,623997044324460240123909734569),(426,9335174029561080225960),(435,134698563764284),(436,626470202364257683437783482382),(453,7084067686645966045206),(465,463044888805021344515287162927),(474,5313207276066625216559),(482,16980418716),(488,1040438178832842927),(489,1468229558448218118),(490,127008157278374),(491,936859786657513607),(493,69520909383212929630978182),(494,4464621025927824416824),(501,869298643206905942),(510,626472923923348104061451206813),(514,1486246156249423882),(518,128656552321162),(521,1121528812326486185),(524,1000292125770471208420668547106),(526,75264229273503114548084790),(531,76473265980763713637466300),(535,9150404801460536311895),(539,1058470171273150607),(555,277328795044833385046067396624),(556,1085492868750647490),(557,8928926755895965876311),(559,1026937277300359313),(561,842269349196734606),(562,91816201084998),(569,2028466291749516060052333485178886),(572,12470404365078758055954),(573,100062001291290),(574,14228807826),(575,16242073746),(579,112434676557185976996626482),(582,1058448728716075162),(593,134702188167317),(604,10469769238),(609,1116998270905163831),(617,623997044361407791260415451303),(621,517963990832963606),(638,123314123386407213708361757),(640,1012665177679282903948303024157),(643,307037240588872625725987373084),(647,684615869347332120),(648,1135043453593067613),(657,194620672491619),(658,1139544311153205436),(659,194621209395299),(661,517963990832963654),(662,16242229475),(663,16242262243),(665,3431504273660417630230),(666,127005405601927),(673,67128468243458542767206983551720685602),(678,53332555776029),(679,12282380314),(690,96218677321867),(692,2454431560583041301546289728946210),(693,100613703032861),(694,563013731606028348),(697,1116946039942357079),(698,108807751488354105707266086),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(712,73449401725068866288173190),(716,1139544309005476021),(728,873798944836411558),(732,76473745596113478644990146),(733,136904701657289),(734,1085496717980688557),(739,284756435760206043108948066333),(740,1058458625931321514),(743,873798944836411561),(745,1080994218401956012),(746,1135037413930401964),(747,1135039063399170220),(750,440744437123748379979445403674),(752,517963990832963609),(772,139104932790453),(774,508966138030718993),(779,153824247165813226898073070772647151149090),(783,7158183480145871257746),(785,563012082338586641),(789,50031806079026),(790,13724936101522781667380),(791,9335174031211019157681),(797,9187577559523492823249),(802,9150688575525389566132),(803,139104932831445),(804,1135041812513849524),(805,1135043461982617780),(815,76473745654662473696542925),(825,68725986951197),(832,136355885326525),(837,6752197464743073595478),(838,14351864145614343323654),(839,9003105606937009897652),(840,14499438098204019736582),(841,1825580289944514897476308764278790),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(844,1058470169930997930),(845,15089733908562725388294),(846,15089887040847405711394),(848,824254950418817166),(849,837768498281513018),(850,98409981984790),(851,1116992773615976535),(852,114362766442567),(853,100061598638094),(854,1139547611231649980),(855,14794739135668052885538),(856,3187043),(857,3187015),(858,846779546028261515),(859,102265051070491),(860,103366643826710),(861,1139547609687883957),(862,3186987),(863,133605830836370),(864,563012081599881233),(865,544971292731129894),(867,1080913392954736687),(868,5756032719377339441199),(869,98410049232918),(870,85768350130231),(871,517972787932577842),(872,3350845),(873,80273610948709),(874,2028448957264014187361744988487686),(875,3252597),(876,563003285842878523),(877,14942313105852063088706),(878,15052993570294320398402),(879,3285347),(881,252561531298705554139634548742),(882,3187019),(883,32039338462675541940101126),(884,436899197540294678),(885,544997681681326127),(886,3187027),(887,106115087179799),(888,6973711533059362496566),(889,119302850756663),(890,623994626214584604382704558251),(891,8707921674059747000488),(892,130307833077937),(893,1035908187906162790),(894,1089951383434608754),(896,4807475826508591366795195292188810),(897,544971292731105297),(900,78618235846694),(902,1026919682631098536),(903,1089956878240890927),(904,1080944184179867760),(905,702641815480746012),(907,522480784801194034),(909,1116972981198831736),(910,1053922586415644778),(911,125903880405126),(915,15705358563),(916,30790016974873),(921,562999985160208413),(935,684627416971264024),(936,8707921672960638042284),(954,136355079839911),(955,1139544311153000629),(972,819740900531593303),(973,8966176081197418266670),(975,819735405792378934),(977,837749804301860922),(978,1139539910891774106),(979,864771402066083904),(980,1099011912359174291),(981,50033618018329),(982,134156727894228),(984,98967590600790),(986,80273610948698),(988,80273610948704),(989,170160459558587824708729868625326983553058),(990,1053937981860438171),(992,1139544858761240749),(994,68723436568605),(996,1139543211641364653),(998,50033617985565),(1000,133605831123122),(1002,1135006073687965820),(1003,1044962120431968425),(1004,12953550897),(1005,1121500223211577436),(1006,1135041812513890484),(1007,1135044011537268916),(1011,136904768463029),(1013,9150665977802995195921),(1014,94015492808802),(1015,1121528813870096557),(1017,414381199000559645),(1018,9150404794861318774800),(1041,9298276039463032750258),(1048,9150404794861318799407),(1065,873798942822842502),(1067,9298244509318241714380),(1068,9335151511563212128460),(1070,1026921332435419304),(1078,42041866003515191594967011814043500683),(1110,1053941280395296874),(1121,1089997560506671187),(1125,1135039055009685597),(1134,783705507583754289),(1135,13429788191944845393964),(1136,1134986277444886544),(1137,6980165667),(1138,1026942225639678146),(1139,1117019159009239136),(1140,6107389974),(1141,136351925075990),(1142,85772310036623),(1143,846779546229465235),(1144,102816283074587),(1145,102261024579611),(1146,1094503917638443206),(1147,544999334170386520),(1148,8855473062466563088465),(1149,139104933011672),(1150,27203930336646697224339496),(1151,1121528814205984976),(1152,15839617219),(1153,74962256293719262832951494),(1154,6107389966),(1155,1058448728514674830),(1157,463901001410535466),(1158,100617059221639),(1159,100617059246215),(1160,1094478076094898346),(1161,62126769504303),(1162,1080949679992873053),(1163,50033618018359),(1164,12282380311),(1165,62128917250065),(1166,481917598943272974),(1167,4464621021529240969264),(1168,1103484725190959258),(1169,8965991420966902775942),(1170,15089828501748159987722),(1171,100617126535303),(1172,9335079425928473149594),(1173,3691192334),(1174,139104596893867),(1175,1139543212648366288),(1176,256735418551492622),(1177,1139547611231568050),(1178,1139543212648317130),(1179,1139513522008596634),(1180,80273610948694),(1181,707150362641645626),(1182,1134987379708313724),(1183,64080595611984007657504902),(1184,98410317701146),(1185,16980418780),(1186,1000285777286429109446454345762),(1187,1116998272918667321),(1188,1040432131183337622),(1189,136351656386614),(1190,1121529912374952103),(1191,1116998272918749241),(1192,7121294490094010843182),(1193,14315123807345938333762),(1194,16980418748),(1195,106115422896301),(1196,846779546229497995),(1197,103366643826827),(1198,94011465785358),(1199,1058448728581857446),(1200,1062978718233223343),(1201,132504104698031),(1202,1139547611231699122),(1203,103366642786331),(1204,1094504467595583658),(1205,9298280537558256320614),(1206,1139547611231748312),(1207,1121524407836917846),(1208,1085494517078286505),(1209,126457260597382),(1210,1044962120432017583),(1211,1040432130981970062),(1212,1035891143059628115),(1213,1134992872366907451),(1214,68723839205405),(1215,842269348726947979),(1216,15503745190),(1217,783706608773414958),(1218,1053905541636317280),(1219,8929305081355415855151),(1220,10469769243),(1221,138555110088899),(1222,102816149790859),(1223,74962293209726508034556072),(1224,869295345141883022),(1225,869297544702107818),(1226,2040037),(1227,102816619372691),(1228,132505715417264),(1229,136351119515694),(1230,16912711773),(1231,129206173802669),(1232,1135039063399211180),(1233,131955691233424),(1234,35737886384145),(1235,1035927975893524519),(1236,9039931519648602062987),(1237,2028404384168011861222355525255174),(1238,846779546028187787),(1239,103912238383212),(1240,100616455241779),(1241,563016481592983602),(1242,8633913992245169733770),(1243,8412557569709464420508),(1244,76169447916702588443394204),(1245,128100688592944),(1246,136905372786904),(1247,563016481593065532),(1248,6272586602632224104499),(1249,129207784136843),(1250,66524816007216),(1251,1139543212648317098),(1252,134705007132828),(1253,1080916691489529873),(1254,9335043359741414219832),(1255,508963939007463441),(1256,1139544862318485724),(1257,1116999922856960055),(1258,517967838720778295),(1259,96217737658511),(1260,139102986346675),(1261,79171280035855),(1262,824241198402494478),(1263,139104060407989),(1264,103915594293390),(1265,96218677321870),(1266,3610578423477432962052553659834394),(1267,123617277192009961460531234),(1268,9334899240155627520048),(1269,1085497268072218825),(1270,1134992874514653275),(1271,1139544860908855483),(1272,562985691509022737),(1273,1135007721881026619),(1274,70730646769417284110114830),(1275,563012083009683516),(1276,436899747497435195),(1277,563012083009585200),(1278,7084252354570109820987),(1279,1026942225639629000),(1280,8855301946026721869968),(1281,74962293209726508034818248),(1282,544999332425170969),(1283,1058442130840731787),(1284,116009685147786),(1285,601675432936124829964601581606),(1286,1094477526070509718),(1287,1094477526070542490),(1288,869297544030929050),(1289,139104060383445),(1290,1035875196986581031),(1291,56221766010628593007910927),(1292,53332488675353),(1293,1085497268139008167),(1294,6863008536320551632943),(1295,5838684185),(1296,1094498968359362743),(1297,100617461874835),(1298,563016481593032760),(1299,563003285842837578),(1300,136905507012789),(1301,68723839270941),(1302,1062978718233125003),(1303,12282380423),(1304,1085497268072095913),(1305,563012083009732682),(1306,1121528813870252208),(1307,50583642390587),(1308,8892267458776856535065),(1309,72846340898429289400500397),(1310,134702725243050),(1311,3959660566),(1312,563003285842771994),(1313,1099011914909311159),(1314,508966138433773641),(1315,1171478),(1316,100616656593031),(1317,127558852468871),(1318,6107144214),(1319,102815746965565),(1320,5838921754),(1321,53332421574685),(1322,14026547288),(1323,5838921742),(1324,14831853656),(1325,68725987041360),(1326,47832715681821),(1327,1035925232752582790),(1328,1269782),(1329,1139547611231781084),(1330,48384350666807),(1331,846779546028163211),(1332,68725987016733),(1333,138548934877272),(1334,73450914385104509913620614),(1335,62128917282833),(1336,96218677297287),(1337,68725987041368),(1338,98414009008210),(1339,16711876725),(1340,52782397087799),(1341,102266795982935),(1342,132504104698025),(1343,563016480385097815),(1344,13356163207),(1345,100608535552014),(1346,20605488388510002600252167781001789506),(1347,16712106073),(1348,136905573015644),(1349,1035928531555958952),(1350,1080992019110232231),(1351,1058442681200525451),(1352,47832514355250),(1353,116010759110803),(1354,1094503917571096746),(1355,136904701575337),(1356,100608535552017),(1357,1121529913046130869),(1358,127008760971399),(1359,9335174031207528890521),(1360,1121530463808970968),(1361,4612194984015662809105),(1362,623997044361407791260415459495),(1363,1121529911972389045),(1364,16711065705),(1365,297140974714950986839901093940),(1366,1237006),(1367,2535600816102142132265419658395682),(1368,1269911),(1369,72544293951494368339001514),(1370,11878801468),(1371,100609676402705),(1372,66526963793945),(1373,869297544366366874),(1374,11878801464),(1375,1094478076094898322),(1376,56220806433131001501376570),(1377,1085497266527543352),(1378,810743601982406702),(1379,73448811145479500027363354),(1380,9297807584828108267536),(1381,1139540462862344379),(1382,37783212025555049519997010),(1383,563013181447299101),(1384,1237018),(1385,12684107824),(1386,1139544860908806301),(1387,436896998114123801),(1388,7158129430352400441490),(1389,12281339927),(1390,12684107832),(1391,134697892724818),(1392,6107144206),(1393,2535581007851665260734022372622370),(1394,563012083009781840),(1395,5838675982),(1396,623996739916046320495001083991),(1397,10402586679),(1398,1085496718383251629),(1399,68723839295536),(1400,100066027896919),(1401,1139543212648267957),(1402,66524816048153),(1403,9335079443521531822237),(1404,76473265980758765432438941),(1405,96768768655495),(1406,544999334170198057),(1407,563013732679901276),(1408,76167639734911862927908879),(1409,96218408607793),(1410,132506990485680),(1411,1094504467595583690),(1412,819754099772031030),(1413,788223402808188988),(1414,127005875314838),(1415,338952478104419380595347861087306047946767),(1416,127558852821063),(1417,15571148995),(1418,1139516821147566234),(1419,8929066404872709161106),(1420,76473450479740094625972418),(1421,1139544311555645621),(1422,10133823505),(1423,9187451429043353919642),(1424,1121523314097201318),(1425,73450877464594764864536748),(1426,1135039063264878779),(1427,53332421484570),(1428,563012082808397901),(1429,133603213631654),(1430,2434178864865468816020628893401122),(1431,13282196222757367775281),(1432,14026547292),(1433,2150183021712667094620374800023562),(1434,1121515062860415036),(1435,8560329705972183711912),(1436,132506923581645),(1437,130304678666394),(1438,626466575550026989830371754123),(1439,68727597441077),(1440,9187505488733100589209),(1441,122407096840666035289022479),(1442,136904768397491),(1443,136905372664009),(1444,9298280542512233480372),(1445,68723839295544),(1446,1040432129505370247),(1447,139104932921525),(1448,14564352155),(1449,1139539913106481325),(1450,1139544860908806325),(1451,1139547609687875765),(1452,8929070911221921120426),(1453,1139516271526109336),(1454,842259452384034902),(1455,842273746773524627),(1456,842273747780214938),(1457,1139539913106366621),(1458,136905372663977),(1459,68725651284021),(1460,7084346957107501006992),(1461,623997044361407791259610415304),(1462,117269494144196338226946082),(1463,119305401016411),(1464,14942272563556993163270),(1465,132506990280785),(1466,136905506881717),(1467,8966176069101918019757),(1468,122105197422654854925770786),(1469,139104597278893),(1470,3691200537),(1471,53332153073689),(1472,1094478076094898330),(1473,1121529911972421813),(1474,102816485294234),(1475,1139544862318100653),(1476,684594426722836528),(1477,106115422879917),(1478,8966153550553756844200),(1479,10470252679),(1480,842268248611438731),(1481,79170877382678),(1482,8670987639222433071242),(1483,139104932790485),(1484,62128917250121),(1485,1094478076094660755),(1486,106115422855322),(1487,139104932995265),(1488,133605831155925),(1489,792729752825897095),(1490,1085496716772614289),(1491,134702725243034),(1492,12027736551604970209352),(1493,121509726724252),(1494,123616834470152191827386402),(1495,1139516821147631786),(1496,4317056072838673784854),(1497,71031845175179849388621963),(1498,20771215915288153484462613428554760226),(1499,1049444828666798188),(1500,9187577533131924578412),(1501,1121530463741853863),(1502,1058449279075868826),(1503,20771621605574722358532351492748804162),(1504,1393959929388077116453983849704481997908934722),(1505,851282596369686674),(1506,1090000317876617386),(1507,72846451542859436610936974),(1508,1094503917571219669),(1509,1085463729074946190),(1510,14564352146),(1511,8486322025257252274310),(1512,1139544860908757149),(1513,1044962122311000233),(1514,1094478076094881962),(1515,1049465169229701254),(1516,1121529913046163637),(1517,1040428282691272873),(1518,8412526040113757683728),(1519,103366643761299),(1520,1085497266528559277),(1521,1103507265045233832),(1522,14351864159359312551942),(1523,9150670557827942441133),(1524,9297667978737956421706),(1525,35738154885145),(1526,873796744135131270),(1527,8966135548799832473746),(1528,16616688737389691836617105506075492358),(1529,127005875363990),(1530,7158124910807975280774),(1531,1085495065357689003),(1532,35737819283481),(1533,8523413684433464967302),(1534,837769592356388891),(1535,569515289667280319537845723270),(1536,941305103041044527),(1537,139101979648157),(1538,648580475258585169),(1539,76473745542053789032677545),(1540,1139544860371943580),(1541,4280162589091381600311),(1542,1876088),(1543,842259452384034912),(1544,9335169527061367193779),(1545,563009331076210741),(1546,132504104689837),(1547,76171182131347188388020378),(1548,8929305058264664907793),(1549,1139547611231699154),(1550,1094498966547349657),(1551,1099011915446534322),(1552,1035927976296177703),(1553,1121528813870399654),(1554,76171514087164425658622131),(1555,517973337956999210),(1556,4243237584543737667631),(1557,9335151513212546416811),(1558,522480785875066930),(1559,1094478076094881946),(1560,1139547611231699156),(1561,139104933011682),(1562,1139544861915439277),(1563,129207784546474),(1564,136905574211810),(1565,463901001410535438),(1566,126456924520550),(1567,48384350765111),(1568,702630267789516861),(1569,1085496717980573866),(1570,83569326612506),(1571,136903694917813),(1572,562985691509047338),(1573,8929021365024385925136),(1574,6973711527561804357718),(1575,1139516821147066461),(1576,8412584591307564245134),(1577,564559297937638673671957897362),(1578,563013731270271005),(1579,8412526042313250930856),(1580,517964540790104090),(1581,8412526040113757782044),(1582,7158183480145401471146),(1583,7158183480145401471149),(1584,9335169527061300076717),(1585,9335169527061367193780),(1586,864790096045736000),(1587,8855464075063215849584),(1588,824256599484997767),(1589,824256600088977543),(1590,9298244509318241452204),(1591,102816283992218),(1592,4243192539750297198647),(1593,1067455927970799786),(1594,1094503917571063974),(1595,1094503917638443174),(1596,106115087130769),(1597,127008760193063),(1598,76473487157030168680571050),(1599,14832787602),(1600,6862977020473640075402),(1601,9335169526511208620205),(1602,1139539913509134509),(1603,1139539913509036205),(1604,842269349196808334),(1605,837755298839748666),(1606,1139543212648366256),(1607,9297978721614351261750),(1608,9298244509318241558704),(1609,138548934877277),(1610,1139547611231781052),(1611,8486321992267675230262),(1612,9335151511563211866284),(1613,626471413208682846405227020459),(1614,564558995484809328130700501135),(1615,1058470170803527855),(1616,1135035756072149085),(1617,792729753027223687),(1618,96768768532615),(1619,8707921672960839467182),(1620,129205704016046),(1621,1085496717980590253),(1622,156546505898354161178027518096747805097990),(1623,58829979664395),(1624,1026919682966642856),(1625,130303873360038),(1626,70729023428980979902275750),(1627,544997684567400496),(1628,4464621031976145002543),(1629,134705611301043),(1630,139101174456496),(1631,73450656274812013314064562),(1632,1121528814205984944),(1633,1139547610761617589),(1634,1139544862318485692),(1635,9003105586046356045980),(1636,4243233079294842822703),(1637,76473708765689469166059693),(1638,1094503917571219657),(1639,1121523315976298665),(1640,75264229494205887253414082),(1641,9298280541963685331113),(1642,517972787932479526),(1643,1117024664621293736),(1644,15368659031),(1645,10201538649),(1646,16644243545),(1647,1053948425945301020),(1648,134702456807590),(1649,1053925882802675799),(1650,1089954680358510679),(1651,139101174358189),(1652,96768768655499),(1653,1089973376687440038),(1654,8633913975198712553519),(1655,1139535513248047272),(1656,128104850071694),(1657,517972787999858726),(1658,1044962122311016617),(1659,846779546430816403),(1660,15570501721),(1661,70730536080009972552138919),(1662,16711983256),(1663,58639839069350577686372486),(1664,1103511113872875695),(1665,10469466139),(1666,127008761061545),(1667,14564303000),(1668,8744810635517526139046),(1669,130305752514731),(1670,5111781311226231937892171847663784),(1671,9335169500120178032760),(1672,9335151511563211907253),(1673,4888640139334331138165801559138478),(1674,599232499111751435999570624679),(1675,16175112368),(1676,73450656274798817295270034),(1677,12282093703),(1678,9187577558970112794791),(1679,9187577558970112794774),(1680,9150666051479267508390),(1681,134156727894237),(1682,133605830926517),(1683,1135009369000992782),(1684,100617462005907),(1685,1121523862846480534),(1686,1080963428250927248),(1687,9298240006267967209642),(1688,4624869764775942602002249773301894),(1689,11678228633),(1690,1116991675178483832),(1691,133047350132758),(1692,1135040155125456982),(1693,85772310077578),(1694,121506437988496),(1695,132505178177688),(1696,7674638264414590042248),(1697,68915893012529460567990440),(1699,70729281732942006387622062),(1700,9335137998014611202235),(1701,8892389116999019921579),(1703,522480785270988887),(1704,76473708765689468830515373),(1705,8966153550553756868782),(1706,124806650757288),(1707,8412557571359201657000),(1708,564559297457987292910505246854),(1709,106115422871725),(1710,9298249016208954138736),(1711,869298093920968871),(1712,2028392006581302911773276692037642),(1713,247610677466957843638193053736),(1715,106115489980585),(1716,914334090999971996),(1717,544999334170386488),(1718,8670843516337842946223),(1719,5111761502976456159723668949491854),(1720,1094498966211616915),(1722,68915671624569631903293594),(1724,68915893003520062491336849),(1725,842270998262898835),(1726,102816619511955),(1727,133603213631623),(1728,8412557571358731862166),(1729,8412557571358731853959),(1730,563012080190840879),(1731,16711819465),(1732,9298262511619103187123),(1733,824254950485901447),(1734,851276548451647627),(1735,846779546565165203),(1736,9298240006267967250602),(1738,1121523858282397746),(1739,127005875388591),(1740,8523422685585472848022),(1741,869297544433631403),(1742,9298280542513910939817),(1743,8671010152272834715817),(1744,66526963794007),(1745,9298280542513239851177),(1747,391843957598109721),(1748,544983387358937113),(1749,517946396499173398),(1750,1139513522210095258),(1751,810742502202212376),(1752,100617059377302),(1753,846779546028318867),(1755,481918149437308975),(1756,1139544861982597307),(1757,10469466126),(1758,75264524642109965081100456),(1759,139104933011688),(1760,12215058455),(1761,1089954680828477532),(1762,702641815480746077),(1763,8412526040113757782109),(1764,98967590600800),(1765,837755298705260571),(1766,102264782405655),(1768,1035926881885814886),(1769,3154296849),(1770,6862873421732043481135),(1771,9150620988537844391975),(1772,481917598943272977),(1773,8633913975197638459439),(1774,50031738871825),(1775,73148645811492583603830831),(1776,132506721845393),(1779,47832514355238),(1780,136123914136696357036982884273683326713862),(1781,544997681681260569),(1783,94011465785382),(1784,62126769537071),(1786,68725987057750),(1787,14905496164052754554914),(1788,1103488573884522677),(1789,6442934294),(1790,10134224955),(1791,100617260105787),(1792,68725718564893),(1794,16711065689),(1798,16711983320),(1799,1099011913835569335),(1800,792729753027199111),(1801,122408351372412926619615298),(1802,136352395141209),(1803,71636012991137276994363562),(1804,19940793260981850140194676532354359330),(1807,90068884532268669761585190),(1808,810745251450986582),(1809,136349643186268),(1810,123315045737123898500644930),(1811,100616455266439),(1812,127005875183751),(1813,837770148085809267),(1814,127008761045127),(1815,9150449851749722759228),(1817,846779546430840979),(1819,74962256293718159898493070),(1820,123617129618052973334986786),(1823,37783396483989134968823856),(1827,563016481123041333),(1829,96768768688267),(1830,477901983808778872989948846166),(1831,8633913992245169700999),(1832,563012083009781808),(1833,136905574195431),(1834,9187573052624927580329),(1837,1085466478122491990),(1839,788210208736362582),(1840,96768768655375),(1842,132506923409578),(1843,68725987016790),(1844,14563647574),(1845,76171477310722034492948540),(1847,579425760714622238660811366566),(1848,106113140441104),(1850,1085473625216540847),(1852,1139547611231772903),(1854,9335137998015349260457),(1855,626470506071623299811903905949),(1856,1040455770549117094),(1857,1116939990950404144),(1858,5050884557558932928389536868130864),(1860,72846193301952654273282217),(1861,1049465169229701263),(1862,436899197137412125),(1863,105558888120368),(1864,105564995239996),(1872,9187523509178924023961),(1873,75264524628587072376348825),(1875,1116998272918667324),(1876,53332421509149),(1878,648580475258634326),(1880,132506721984657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076580 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec51780f102e1 0x2f8c342490985fa 0xcc25f1c5bf078a 0xf140f48c5b0222) (w 0xdfc1c286a3115a 0xe3a6a2c3490706 0x26740238ae90fb6 0x22323edc05f02b2)) (q (w 0x2cc42fb4ae999da 0x26743ed822d1663 0x35140ae805f02b2 0xcc23edc05f038e) (w 0x22140f48d458242 0x1f6c6a6c89d103e 0x17c1cf81c70692 0xf1452e8c5a8fb7))) (q (q (w 0xdfc1c28b090d46 0xba44474a5d8706 0x1f1c45788610f22 0x2b243964c5b901a) (w 0x316c0ae851b08aa 0x35960ac899d1593 0x1f6c6a6804714ba 0x1f6e02f81c70692)) (q (w 0x377c2798c290f19 0x376c59b8ced1916 0x16b42f686390a5e 0x13ac6e386890d0e) (w 0x71c35384bf0a32 0x5641e28259008e 0x1f6c1d0828f050a 0x11c53d805f173e)))) (q (q (q (w 0x27e413381529853 0xa3c580ca1d1602 0x11c0ac899d0742 0x1e1c1ac833099db) (w 0x22940f4812102b2 0x33b444e881f110a 0x1f6c02f81c71852 0x1c9417487369853)) (q (w 0x1c8c39587310e76 0x1a24275851b08aa 0x316c0ae82930456 0x1cc602f81c70742) (w 0x30a43ed805f02b2 0x11a3edc04714f6 0x30a43ed8a7b1aca 0x1f6e023805f038e))) (q (q (w 0x3992614ccef194d 0x14342968407032a 0x1d4437b81590c72 0x116405e892f050a) (w 0x1a2434284a10a7e 0x65665485bf1852 0x71c0ac899d1601 0x1f6c0ca815d008e)) (q (w 0x564366419580be 0x11c0ca88030d9b 0x25044f2419580be 0xd6440188a5110a) (w 0x207c45289890f0e 0x11c52e805e93cb 0x1a1420389c894bb 0xa4c11582150d12))))) (q (q (q (q (w 0x297469983a102ba 0x101e02f87db032a 0x20743c28267147d 0x267456480468fb7) (w 0x101c699899d13ca 0x65602f81c7032a 0x1a9c34384bf14b1 0xa14689809505be)) (q (w 0x2e7c1b889550742 0x42c109440782b2 0x2f8c2758341052e 0x101c0ae8d490276) (w 0x6540ac8371038e 0xba4438413b80be 0x1ffc3d7884b10ea 0x71c09d82138f06))) (q (q (w 0x21ca09dc05f02b2 0x56409d829795e2 0xdc4398413b80be 0x4ec02f819502b2) (w 0x61c31c8c988277 0x200c366887285d3 0x2b8209dc05f0276 0x1b3639a840780fe)) (q (w 0x4398c78310e2 0x57409d81c71393 0x17c0ac805f032a 0x6560ae89c88277) (w 0x28743ed8a171209 0x17c0ae8159038e 0x1b2439b49c9808e 0x1b2628e84550e56)))) (q (q (q (w 0x1cdc10d845506d1 0x1c3c364898686d3 0x56454f8667096a 0x12fc353498786e2) (w 0x1a9e0e38c5b0d92 0xda61b88369111d 0xda435386cd0f05 0x96414581db130e)) (q (w 0x5640e389c9197a 0xa5c02f813b02ba 0x84a14bc05f02b2 0xe840ac838f0002) (w 0x84e0c081830516 0x5644ce80011601 0x188c39a436982ba 0xda4441887110fa))) (q (q (w 0x4ec0e3821302ba 0x21ca09dc29700be 0x57409d88030586 0x217209dc05f038e) (w 0x1cb2109c38306fe 0x86c03f8723047a 0x5740e382591506 0x5641e282130742)) (q (w 0xe8a11ec05f0276 0x36046ab80f312b6 0xa140e3823d132e 0x5641e282130742) (w 0x71c387805f0276 0xe84142885d0b32 0x17c0ac83c50426 0x27e4396423d8276)))))) (q (q (q (q (q (w 0x2a0c10d807f161e 0x2b0214bca9f08b6 0x86c6dd42c393f2 0x191448882c3103a) (w 0x5741d08259052e 0x84c344868509d6 0x34b40e38159078a 0xe84149822b043e)) (q (w 0xf14109815d047a 0x8f602f813b02b2 0x8f414bc7310fc1 0x8f602f815902ba) (w 0x322c2798ddd0e45 0x4440aa43698586 0xda440e87850436 0xe841a48cbd02b2))) (q (q (w 0x1adc03f81548437 0xd2410d87351036 0xa2c0e38cbd0742 0x8f40ae813b02b2) (w 0x246c39b415580be 0x301c25a8369111e 0x41417f421b8306 0x32f40ed81d30cce)) (q (w 0x86e0ae81590436 0x223c44980d50e6d 0xbfa1b4c36901ab 0x2afc0e9886d1562) (w 0x265c1b88cbd0746 0x6040c1821b06d2 0x8f40ac815d1492 0x71c0aa805f0276)))) (q (q (q (w 0x17c0ac815d052e 0x574203873882ab 0x17c0ac8787110a 0x206a0aac1550fca) (w 0x207210dc7351bba 0x15ac40d423d93e6 0x8f416187831106 0x17c09d8159133a)) (q (w 0x5540ac819502aa 0xa141d0413b80be 0x6000881e832b 0x1ccc567829b0bb9) (w 0x2674439800106b2 0x22940ac87871312 0x5540e3813b110a 0x18c343400180be))) (q (q (w 0x1d5209dc63f00bf 0x1ba20aac75f11d2 0x20d411ec4c101be 0x8cc00088370eae) (w 0xda611e8b92852f 0xda61b48dd30e69 0xda406f8a990e69 0x2a64390436984b2)) (q (w 0xe8412c815b06d2 0xda61c282330002 0xe8e00a8d551a31 0x1ed222dc0df1725) (w 0x15ae00a80110016 0xa24141813b10b9 0x207209dc3a102be 0x55411e8785147e))))) (q (q (q (q (w 0x1d7c27982c282ab 0x5542ccc0df0e96 0x1e0c52988708bbb 0x177666e85dd0c8b) (w 0xd044ad8d3b05f9 0x1a9e1d0815f1af2 0x17761e285dd06e2 0x1664119800102a9)) (q (w 0x12d432282330002 0xdc41bf8213180e 0x41b485dd078a 0x42ee813b0466) (w 0x4ee1b483c50466 0xa5a0aac8b118cd 0x22242b5413b8276 0xa5e09f86888427))) (q (q (w 0x2f721b4c70d175d 0x894583456b8e7a 0x13c44414599952a 0x1fc39645dd8a32) (w 0x466e464582a6 0x287c39046b78466 0x1912364c1211bba 0x1774322c6c91b9a)) (q (w 0x466e82330002 0x191410d45dd8466 0x8bc16f885c8c8b 0x19943338995050a) (w 0xac42948a8a845f 0x236414287d51536 0x37642f088d51942 0x238441787711236)))) (q (q (q (w 0x964119851909e2 0x1dc431187208d93 0x12d4260822f0ed6 0x42ee821b0d92) (w 0x116c438421b8466 0x56c10d845b8ebe 0x86e1d082330002 0x1d7c4ce8a1910e1)) (q (w 0x206a364c2330002 0x111c1ff82c3146e 0xb7c17d8a8b0aa6 0x3834333866510ba) (w 0x8cc28c84b50d6e 0x28405386c913da 0xe8410d815f0506 0x33e210dc2330002))) (q (q (w 0x232a161c2330002 0x154e28c88e11236 0x154a35bc40d07ad 0xa2414581db0586) (w 0x187a10dc21b0742 0xb0e6ab8b610252 0x56c2a982850426 0x1d7c43886a70982)) (q (w 0x1b361d0888910a2 0x22f443782c30fa9 0x12d41178cdc8587 0xa1416184f10a32) (w 0x1304441422f8742 0xffc52082c38ee2 0x5d468d83d9088e 0xefc1dd89a30b12))))))) (q (q (q (q (q (q (w 0x42c09586650c92 0x33e466e82b70572 0x154c4ab8b9d096a 0x57c1178d2d0526) (w 0x410d86cd0742 0x336443b422f8466 0x27b435386e98a32 0x4366822f02b6)) (q (w 0x220a117c21b0466 0x154a353c771047a 0x76c59587df19ba 0xe84144828b03a6) (w 0x8cc000822f0306 0x2674544421b8436 0xdf4170899d1c46 0x8be10d82330002))) (q (q (w 0x1b3625a8b350585 0xd2411980010a32 0x21741c0899d0436 0x1c3e117821b132a) (w 0x1cc6109838114d5 0xfac6d787ab0d45 0x33743988a6b0702 0x8cc000822f0e1e)) (q (w 0x140c55c422f8436 0x1f546d7878b181a 0xdac1b7836d10ba 0x86c1198001045e) (w 0xd4c2608552845f 0x4428875f10e2 0x19140c281810466 0x116a1f5c2330002)))) (q (q (q (w 0xfac2ee82330002 0x8bc10d836f02b6 0xb0c0a48664845f 0x26743648519096a) (w 0x8bc1a482330002 0x267471141498436 0x8cc000822f0292 0x86e26087668293)) (q (w 0x20da117c4c114e5 0x4ec0a48757047a 0x52441a82330002 0x303407c413b8276) (w 0xa240ad89b88293 0x2e842c384d887d7 0x2a1222dcdbf11f6 0x23dc2288415091e))) (q (q (w 0x154e28e85190ac6 0x1d422eec1871995 0x60c03946458b7e 0x1b26693889480e7) (w 0x1c3e41781211129 0x1cb2398c3930275 0x53c03f87370242 0x1f143ca473382a6)) (q (w 0x399a39ec82d11b6 0x7a4467475199ba 0x132c36e47e5905e 0x351a436c44b08a2) (w 0xfe45a448cb855a 0xab43ef8589077e 0x60c6ce49879516 0x6561c181949393))))) (q (q (q (q (w 0x440c6800b1ab1 0x1f063e08c9893cb 0x19724f9c6311775 0x74c1d04a178ac6) (w 0xb1250cc2fb1516 0x322c40e4a1d85be 0xbfc0e98d5694a7 0xdc44aa8cbd05fa)) (q (w 0x29762bd8c6c94b3 0x1d02541c1810516 0x8ac1494a8582ba 0x1dec089881c8527) (w 0x288e0788a229513 0x2a565458d1519d5 0x1d043a185af196d 0x357461647438e92))) (q (q (w 0x1e1254cc8d11192 0x1a4a54fca3f11d2 0x76c2ac469388ea 0x23e647c89fa9563) (w 0x2ae61d7840b10a5 0x2afe3b584c110f9 0x2b0639184550f21 0x206a564cce310f5)) (q (w 0x1e0a567c7550982 0x1d7a578c74b0982 0x5a46fb4b018982 0x2c1e1b98e3282d3) (w 0x26a2587c12b1721 0x2e7c2ee49a98a7e 0x30606088ee8bbb 0x2722477c1831b45)))) (q (q (q (w 0x345c4c749c9973e 0x2d260c38d50931f 0x35820f6c16b03d9 0x213c2834b9182d6) (w 0x8d60c482348a0f 0x2a92150c1890541 0x26542694aa5932a 0x2f760c48e7e89a7)) (q (w 0x66a1a9cb9f06a5 0x60c603419b9a2e 0x3a668b80e897c7 0x2f72150c2870541) (w 0x6141a94bdd8712 0x234c54c88c086a7 0x21f46ae8a049533 0x1c8a502c76b11a6))) (q (q (w 0x1c32391c73709e6 0x3e41b44c07844a 0x30a610f820886d3 0x184262dc5af1139) (w 0x26744df4c678762 0x322e45188a1114a 0x329e1b6836b1a69 0x34ba001c0031095)) (q (w 0xadc0ba4ca9845a 0x33660d88d209997 0x206e40d84bf103d 0x33b61008b2518b9) (w 0xf42002c005054d 0x263a153c1b11302 0x12fc4414cef9a1a 0x18746164d0d914a)))))) (q (q (q (q (q (w 0x7b602d81ec9a27 0x45268ac45511c1 0x9c41d041158306 0x2b8c3dd43818702) (w 0x1dec203872c8f77 0x32d41284407903a 0x34d425f8dc8996b 0x12fc44f4d198f62)) (q (w 0x20b2693c8d310fa 0x13cc4494d339036 0x15a631085689a8f 0x33fa310c18f19e5) (w 0x33fe07a8017017e 0xbec6a4c247067d 0x1d0a6a8cd571a9b 0x22fa3a1c563139e))) (q (q (w 0x1d0e3a188c711f2 0x2a3a47cc1a319d1 0x112435449cf810e 0xd0c1bc8b3c8d53) (w 0x2a3c0fc8b3c951f 0xd0415b817283f3 0xae435f4a8f8686 0x35661bd8a8e967b)) (q (w 0x52a609cc130731 0x5bc3034d5d85ba 0x11c4367416f82da 0x8e618d82388d9f) (w 0x94247cc27b11f1 0x359613d8d618346 0x2a4a533ca67151d 0x276416240c98192)))) (q (q (q (w 0x2a4e0628d70951f 0x26d223ac4751959 0x6d454e4cad8062 0x35c60d78e4e953b) (w 0x35ce29d853d0be5 0xbca6bbc2630bc9 0x8a403b4d939b82 0x220c1b189f69b47)) (q (w 0x36963c1887b10fa 0x2fba6dac1ff179d 0x2fbe1d983b1002e 0x20da261c4c30ff1) (w 0x4842724dc78242 0x45c4a08ac69b9f 0x250631a8aa0822f 0x45a6edc1990489))) (q (q (w 0x316c44f411786b2 0x316e140825486b3 0x2eaa6eec5bf1609 0xb4c1ce4bab877a) (w 0x2df60898b7c9bbf 0x1cfe39f81990e55 0x378e15a81f301f1 0x164252ec18114b9)) (q (w 0x378c1a04591935a 0x16446518de38686 0x2e8e0d98ba29bcb 0x2e04033812902e5) (w 0x4a40bb40679222 0x2c860d38b209703 0x248c0948173067d 0x2e022c8c9ad0b22))))) (q (q (q (q (w 0xd644524b818256 0x37ce58780109bdb 0x31726fbc1ff02e5 0x380e1cc82590692) (w 0x200a505c30d1415 0x37ba703c81314e6 0x380c1ce4def84b2 0xad413b80f89c07)) (q (w 0x25541008baf18ba 0x36c46c04e0986e2 0x5d401882569c17 0x362a70dc2b705ee) (w 0x363435a4d8b8062 0x319e1d98c669b1b 0xb6c0a4836d057d 0x37543fb4e1d8742))) (q (q (w 0x38c601981bc9bab 0x38ce1288e8b04a5 0x372e0a788e91b95 0x3d400a836b0181) (w 0x355c17e82fb1b06 0x38d660a89c9132a 0x16aa71dc5450965 0x39061008e3d9ad2)) (q (w 0x1d12721c1f30461 0x33843324e4582ae 0x2a4038816099c3 0x146c20d85e680e3) (w 0x35d40b0441b8896 0x392608881509aeb 0x111c2af85a30a5d 0x1c00780f49caf)))) (q (q (q (w 0x121405a86d49cb3 0x124405586d49cbb 0x940e28bf08923 0x90c12080ad00ae) (w 0x96168815302a2 0x389434e89e71825 0x9062e68be0815b 0x31525f0c63d1541)) (q (w 0x8ac51a4bf18a06 0x941cd4a3591fe 0x2ac0a74025873a 0x1452055c0d901fe) (w 0x41c06940d9897e 0x1740a5849f05ba 0x4ac00783430682 0x12e1fd804a801f))) (q (q (w 0x95202eca731121 0x8f43b640d3888a 0x41e450800110fe 0xb7612482471cad) (w 0x12fc24fc60911ad 0x1a72609c8a1096a 0x70c4f34c55842e 0x241a0e1c39d0732)) (q (w 0x21c2314e57835e 0x29c40488174810f 0x35ee15b8d7a9cc7 0x5c2732cd8b01e9) (w 0xbfc17e81af056e 0x399e0d8855e82e3 0x12ca736c13b1071 0x136263dc2f518f6)))))))) (q (q (q (q (q (q (q (w 0x9ec00086671b0e 0x592739c5830bea 0x160c3314e778002 0x3be07781649cf7) (w 0x34c273fc47109d1 0x2f2a698c0110016 0x2f2a743cd3103ee 0x22725fbc27517ee)) (q (w 0x223a6ecc7391bb2 0xa8c4144e8b88e2 0x3a562bb8b129d27 0x3a5e3ab80e30ff1) (w 0x217a261c2d30985 0x16ec49f4e999202 0x54008800b0b96 0x116451a88ff1aaa))) (q (q (w 0x2c4c54b853f0c7e 0x16ee5508be10aee 0x16046b985cb0b71 0xb9c1ce45b98cce) (w 0x214c20e85490c06 0x31942b086650c36 0x3e44b280cb0a42 0x35544e3800b0e3a)) (q (w 0x160c00880150e1a 0x160c6e885d91ae6 0x16e42fb82590cce 0x101c48e8ae8927f) (w 0x10240368079068a 0x2bdc5ff8343058a 0x18f41e484090862 0xa1c12c8665192a)))) (q (q (q (w 0x271c13a81c70452 0x17dc10f8c950a5a 0x16e449f824102fa 0x1b66b986670b02) (w 0x297c6c78c9519d5 0x30ec3fb42298bee 0xf6a1a2c9f5104a 0x1a2431e83c90842)) (q (w 0x35cc1a280790d0a 0x8a40e382590b02 0x271c13a866700da 0x87c1208c950a5a) (w 0x31f42dc85f7127e 0x9d410f806d0452 0x24fc1208c950bee 0x3704399406d8b72))) (q (q (w 0xa1c5ac81c70002 0x32542fb821f04ea 0x8a62dc893f0482 0xd0c3448af7171d) (w 0x241148a2f058a 0x90410f8c9500da 0x35cc2dc85f7127e 0x16ec30486670b02)) (q (w 0x8a653b860080db 0x11c442d885f0a42 0xd142df8900868b 0x2134618885110ce) (w 0x16ec03683b30776 0x13ac1928dc480db 0x1824739818d0a36 0x4c1dd800d0892))))) (q (q (q (q (w 0x353a1a2c855002e 0x213442884078c36 0x25b443385210c76 0xd142df85eb10be) (w 0x2e5c22c434590b6 0x146c41c44099c1a 0xff61fe84588843 0x146c25c443188ba)) (q (w 0x2a7c6e5881c8973 0x16ec1a284088b73 0x2404213434580da 0x9d462f44098b7e) (w 0x151e1e685468b77 0x2b1a08bc4f9022d 0x7dc0cb44f989f2 0x18ee6288254832f))) (q (q (w 0x23c61cc88f1143d 0x1a6248ec11b0d19 0x35441d0469983ee 0xdac49fcd5b1ace) (w 0x11842fb49f58316 0x29de06d815094bf 0x2f6c2a88aed0f61 0x2a861008e5b04a2)) (q (w 0x2ba618883090d29 0x17e2576c3771899 0xde464a4be18af6 0x2ffe2d685af1106) (w 0x1ec2626c4b514a9 0x16bc5ff88831986 0x9c462e4bff8b5a 0x18ea628c1f306da)))) (q (q (q (w 0x1ec40d38b21088a 0x319643b884d18a2 0x33ae1b5836d0f61 0xfc46a8c00109b1) (w 0xfc62bf8a970aae 0xcfa6e2c7ef0b75 0x2ffc28f82b50fda 0x60c5ec852910f6)) (q (w 0x1fb41284dcb808e 0x37c41cd81c704b2 0xdac3f388350aa2 0x21ec5ff8dcb0692) (w 0x60c5ec851f0a52 0x141459647ed808e 0x28ac6d286770606 0x1e0c441839b04da))) (q (q (w 0x2bb45ff820f06f2 0x17f43d788750f62 0x21ec1a4864d0bb2 0x165c0f08bda8a0b) (w 0x2cb62d7839b04b2 0x147c5968dbf1105 0x21ec282857f199e 0x372e63288350692)) (q (w 0x39e410086991a5d 0x11c3ff8dcb0a52 0x64a6e5c7ed0bb2 0x18cc1f887b1045a) (w 0x20d20c9c5291872 0x14160c0836d0a0a 0xfc654b8ba107e1 0x19da739cdf11069)))))) (q (q (q (q (q (w 0x220c30d8e9b8b5e 0x39cc1a483710cc6 0x21ec28287b10afe 0xd246e587e10326) (w 0x64e3f680470ffe 0x141644186311931 0x2b21f8c52907e1 0x146422885af06c2)) (q (w 0x21cc44184b50a3a 0x21ec6f88dbf0cce 0x1ebc43a823307e2 0x372e2bf81c11096) (w 0xd8451981ed0b2d 0x7042d78b2d06ba 0x21ec28f8505038e 0x372c0e38e55199e))) (q (q (w 0x6042ec832310ea 0x7b60c98047106a 0x1cd4282c45510e5 0x964144887b13f6) (w 0x36fc1d083f11106 0x11c2bf81ed18ca 0x1d720f6c1930fda 0x1e0c0ae887116fa)) (q (w 0x21cc22a873502b6 0xfc63ff87d913f6 0x220c31887c10741 0x64c2ec887b07e2) (w 0x2f7c6c88e1c87e3 0x14a473c81fb067e 0x19342ec804707e2 0x1fb40f687b10326)))) (q (q (q (w 0x643198cd087e3 0x14a40fd8c39166e 0x179438382c68033 0xe741ae83090d3a) (w 0xb1e13189fb1be2 0x1f6647d8b4100c5 0x10b43188877109a 0xb1c44186ad192a)) (q (w 0x20d400c887b17fe 0x21d402387e107e2 0x21dc3ff884d0f5e 0x83c0c9864d0a82) (w 0x663f681ed0f62 0x21ec441850513f5 0x1cd44b482c7992a 0x2b6412c82730456))) (q (q (w 0x646f18db303e6 0x1fb40c981ed0f62 0x660238877109a 0x13c4539864f15fd) (w 0x21cc2d785e510e2 0x2e8c2c8419390f6 0x28ac0e387350f06 0x20d44a3826304de)) (q (w 0x96400c8047109a 0x246c70a878283db 0x1e0a1f8c8730d82 0x56c66e850594d2) (w 0x7b41f8873502ba 0x3a9a0f6c8730032 0x21cc0f683491c9a 0x6444080470326))))) (q (q (q (q (w 0x54a0c9c88310f6 0x9dc65e41ed9b82 0x213462882e90f62 0x2e2a1f8c04706e2) (w 0xa6c5d78095043e 0x1ffc3ae83130e52 0x402383711102 0x17640c9801907e2)) (q (w 0x26dc0d3825487e3 0xba40f9808f02ae 0x9bc1a48e030e6a 0x44e2839904b2) (w 0x11c43b87ff109a 0x20d42ec81931102 0x64e00c83f1128e 0xf72327c09905e5))) (q (q (w 0x20d4440887319ba 0x64c00c83f1128e 0x1ec46828cbc8327 0xfc62948c851636) (w 0x18643e880c708f9 0x1fb615a8d250682 0x220c43980010ea1 0x1bac41a43f187e2)) (q (w 0x6444087ff07e2 0x663f080470326 0x8b4642822b19d9 0x69c5588bda87e3) (w 0x25a41f887b10dd7 0x14a43f680190402 0x662ec80470326 0x20d40c9c9471c05)))) (q (q (q (w 0x34bc6198e090ea3 0x1764023884d0402 0x20d44a3839c9467 0x12d448d88729563) (w 0x76c39a8ab10cce 0x2cb612c8e2104ee 0x16445bec0931c21 0xe6c1a483630f06)) (q (w 0x2e8e41a8047109a 0x2b428c8bc10a35 0x2e8c1348873148a 0x212c3d788750c9a) (w 0x20d42d781c10bfa 0x1e0c6f28734948b 0x28ac19d826f066a 0x251c41189c51c06))) (q (q (w 0x213441a8a451102 0x220c02388770ffe 0x29166e082f08677 0xe845d1ce4d10e5) (w 0xcec4418b2d008e 0x28cc43d8b2d10f2 0x6402387ed0302 0x2ffe65e80468677)) (q (w 0x326419a89f304a1 0x25960c0863112ca 0x30ce41a826f1561 0x19641a4861b1931) (w 0x22044a385630732 0xcec5ff883512ca 0x17640c08a33165a 0x11c3f6801910f2))))))) (q (q (q (q (q (q (w 0x20d40f981928677 0x1fb419d87b118a2 0x9420c9c047109a 0xb1a4b2c2531c62) (w 0x388411587350b4e 0x64c4b28259044e 0x1fb419d87b103e6 0x21ca0c9c019008e)) (q (w 0x21c461a88830c46 0x9cc19f87351976 0x11c3938201044e 0xd241b58e8e858f) (w 0x11c10082b5067e 0xb1e16387b08677 0x123419f813d0721 0x30cc6df86630c16))) (q (q (w 0xb1c0c0827703b6 0x96419d8e210e6a 0x640c987270402 0x13e443842c7808e) (w 0x31741a4848d0216 0x1e0a519c84d0402 0x182c2468a3316ba 0x15242b188811776)) (q (w 0x63c28f88790bb2 0x28ce393820104a2 0x220c70489f30ea1 0x6942ec884d1466) (w 0xb1c4b2818104a2 0x11c0c987270402 0xcc0df41938032 0x1d461318bf8858f)))) (q (q (q (w 0x5743c18dc11499 0xd6c5744a3382b6 0x37c40a7839d06be 0x55c3c1811304c6) (w 0x28cc41a87510eba 0x1ffc42587af10ea 0xd7e3f0808101b6 0x146a3a8c5fd1789)) (q (w 0xd7c438486d90da 0x20d4131824286bf 0x2ba63f087ff0332 0xd7c574815d03d9) (w 0x1cd4132824283db 0x1f843ff819903da 0x1b043c141ed86be 0x1cd40a98dc102b2))) (q (q (w 0x2d621afc7e101b6 0x32f41b88d2d12ba 0x36c132835f1106 0x643f085d90e6a) (w 0x7b60f68879008e 0x7b4132ca3310e1 0x1e0c185819083db 0x6463ff897d073a)) (q (w 0x98c3ff80011711 0x7b63f081ed106a 0x21fa1afc2011c05 0x28ce0f6895d8326) (w 0x2a5c3328a3d0f61 0x199a574cd2f0a5a 0x2594596c5a70aa2 0x2d64113822d04a2))))) (q (q (q (q (w 0x80457481870302 0x251c02381ed0bb2 0xf9c709887295d3 0xd842f385e502f2) (w 0x186c57f8677072a 0x2ba443d85af0cca 0x251c42587af10ea 0x20d43ff83030612)) (q (w 0x39a451985fd1106 0x15343c14ae99106 0x146448d873502ae 0x13925c4c4b510e6) (w 0x79c24188710226 0x146c28c84510896 0x212c43a88730a9a 0x20d43ff830d0616))) (q (q (w 0x183443941e78f06 0x9bc1cd8041043a 0x79c09881570e6a 0xc0c3ae8ae90cd6) (w 0x1ebc43a830b0612 0x20d402383230ffe 0x10416682ee83cf 0xe641ce821704da)) (q (w 0xc8c3d788750262 0x11bc36d421d8cd6 0x2c9c28d84e508a2 0x42c438887309e6) (w 0x5e4177829b0682 0xd2410b835b04da 0x1ebc43a8399073a 0x79c10e87831096)))) (q (q (q (w 0x11c3ff88351466 0x11be0d98a70843b 0x1cd417981571b81 0xe74515826f0f06) (w 0x20d40f3821d1106 0x1b0473841e78ffe 0x29bc62785e6843b 0x96413e873508aa)) (q (w 0x21cc10e8883197a 0xbcc37787831b82 0x79c0f687ff008e 0x246c48f8880843b) (w 0x1ec439a863f08aa 0x326412c827704fa 0x356c2ec8371197a 0x9f460289fa8c1b))) (q (q (w 0x220c72683a104b2 0x874439887b0c1a 0x8760f3804703da 0x14b20c9c19303d9) (w 0xdc46758d2f1b3e 0x18364268c510402 0x24435a8d6f04bd 0x11bc5ae89391ad2)) (q (w 0x17646978bbd17be 0x14b44268c510402 0x8044268c511a5e 0x7b410e81930c1a) (w 0x1b060f380470bb2 0x3024377c9a3088d 0x317413e89070aaa 0x8045de813f109a)))))) (q (q (q (q (q (w 0x35a42d58db90b3a 0x4fc5ef85d911da 0x38f248fc201177a 0x276409f891f0a5a) (w 0xcfc5ac82df0d82 0x8040c9860d177a 0x7b42ec81e7043a 0x29c449c4193808e)) (q (w 0x25445de8bdf00c2 0xc8c100890704a2 0x63c02381ed0466 0x153453741e78326) (w 0x1e0c439815d0e6a 0x42c0a78dc102b2 0x21dc6b38de2843b 0x153602381ed043a))) (q (q (w 0x326416f8d670e19 0x2edc2ac460d83e6 0x16bc2cb852110f2 0x21fc297860d1106) (w 0xd041a181e10a9a 0x7b42ec8877043a 0x21ec0c9818f008e 0x2e8c441421d83ce)) (q (w 0x8740f3887b06e2 0x140c6d241e7808e 0x121a10ec7831106 0x2a5c43f88790a42) (w 0xdd45c487b111f6 0x21cc10e866b06f2 0x1d7439a871902ae 0xc0c173826f175a)))) (q (q (q (w 0xe6c4a3830b061a 0x21d402383490732 0x64c2ec87ff0f5e 0x15360f3858f106a) (w 0x326443c861b1859 0x18362c78181152e 0x1c5464c820f0d5d 0x19ac30184870c36)) (q (w 0x157c71080d28d5f 0x21fc29088790c12 0x146a360c58f0a5e 0xb9c275839d0bbe) (w 0x1ec42d6860d0d12 0x2d640f081f30b2e 0x64c0f685d90ffe 0x79c5c48047106a))) (q (q (w 0x61c14f460d90fe 0x7b4360860c853f 0xa7c5c48193031e 0x11f2306c5d90b1e) (w 0x1c9c3088b970f52 0x2e2430680190c62 0x146a00cc0470b1e 0x1a7436d84fd0896)) (q (w 0x1324266835b02f2 0xf741cc826d04d2 0x21d44408947138a 0x20d43ff884b0f5e) (w 0x21b428c460d83ce 0x1144267851c8d83 0x1a7436084fd0e2b 0xe64136826906b6))))) (q (q (q (q (w 0x643ae830b17f2 0x212c3d788750c1a 0x15340f388350ffe 0x1041668a448033) (w 0x2fe41cc826d04d2 0x1e0c0ab875d0616 0x1ffc3d788750032 0x79c41a80470646)) (q (w 0x27a453740198cd6 0x1cd41adc26f08aa 0x15340f388350032 0x1b0438a80ac8033) (w 0x2fe40e1826d04d2 0x1cd40ab875d0616 0x220c10e85af0566 0x212c3d788750032))) (q (q (w 0x20d40c985d90ffe 0x66439858f03ce 0x94412c82eb0739 0x63c48380790402) (w 0x79c41a801910f6 0x1ffc02381ed0326 0x2b64e287fe8033 0x9542fc843b0ab5)) (q (w 0x396c2bd81a70327 0x28f434241c38f62 0x8044e341e786ea 0x8761b8896283db) (w 0x6443e80ad106a 0x87443e40ad808e 0x17e210ec0470032 0x24a2134c7750872)))) (q (q (q (w 0x10f421382530672 0x93462e426d8bd6 0x10340e1844706ea 0x9b42fb85cb0b9a) (w 0x69c13485570af2 0x7b443b884d1d02 0x11c00c887d131a 0x70e05682590c9a)) (q (w 0x7842cb85ad0149 0x14841cc8e030692 0x20d44a381c310f2 0x19340568259043a) (w 0x21ec43f8877109a 0x11c00c887d03da 0x330c08e85f4815b 0x7840f985970b5a))) (q (q (w 0x1d745a08668823b 0xc2c2e5867f0387 0x31747198e030bea 0x21dc3ff884d023a) (w 0x21f45cf8835008e 0x17b40e1411d8032 0x18fc661830b0b96 0x47412c8e5b073a)) (q (w 0x213402388790a42 0x20d443d88770ffe 0x47600c887d173e 0x15dc6e28b4f0f61) (w 0x2b4440811d199e 0x11c43f884d03da 0x2202056c01910fa 0x35240cd411d9ca6))))))))) (q (q (q (q (q (q (q (q (w 0x1f740c382e105be 0x2134023811d137a 0x22042bb8559015a 0x196208ec01910fa) (w 0x317467581c3928e 0x213402385610bda 0x7b6326801910fa 0x8042d5843f0aad)) (q (w 0x9fc558421d808e 0x21f4326825904d3 0x7b410e426d8032 0x8042d3826d17b6) (w 0x385c63641ed808e 0x15840e1421d8bea 0x31745ed821d19d6 0x21f4023884d04da))) (q (q (w 0xace0f6864d0032 0x193441a89471455 0x70e32681c28877 0x15840e18ceb12c5) (w 0x7cc1368a5d18da 0x47469c81ed0566 0x2b400c887d008e 0x7b628189be823b)) (q (w 0xd241b7878310e6 0x21f4023827f0742 0x70a159c8830032 0x8040f98c6d0ac2) (w 0x13f600c887d008e 0x38cc0c0835f18d9 0x11c42684fd12ca 0x251c41a801910fa)))) (q (q (q (w 0x9644e2454d8c9a 0x1ffc15988350a9a 0xace08e80ad10fe 0x28f42f68e850cd1) (w 0x21dc4268c370b4e 0x15d22a6ce5b04b2 0x279c301870705ce 0x14841ce839b0612)) (q (w 0x21e43d7887510f6 0xb9c100854c85cf 0x155e440887d04b2 0x94c66984370bf1) (w 0x21f421bc9651c66 0xbb40a945758032 0x15842a486030132 0x21ec63682e70a42))) (q (q (w 0x155c2ba820103e6 0x11c43f87ff106a 0x2b4441801910fa 0xacc440811d10f2) (w 0x155e67583a085cf 0x10dc13f820119a6 0x2204173843784fe 0x6443e80470566)) (q (w 0x11a159c11d015a 0xb9e00c887d086e 0x17dc224851b10e5 0x14842cb85ad0cda) (w 0x15d40f0820110f6 0x21e400c887d008e 0x10de441861d1102 0x14841cd866f0b2d))))) (q (q (q (q (w 0x21e40f0820110f6 0x16546b185968aeb 0xe741cd83090cde 0x15d42a6887b0a42) (w 0xb9c41a843704b2 0xacc30e86251102 0x2b4441811d10f2 0x11c19187ff10ea)) (q (w 0x8cc43f801910fa 0x4761368880815b 0x2bb43c18e010cf1 0x34e408e8c5d0692) (w 0x22040c1884d1106 0x14b45508a3d1ca6 0x14bc100801910fa 0x79a08ec047015a))) (q (q (w 0x2a84100811d0b7e 0x11c056852f0a5a 0x3a42056c01910fa 0x39f4518811d8692) (w 0x79c63e87b116b2 0x14bc2df80470a5a 0x37720f3c01910fa 0x2b0c213823b0522)) (q (w 0x21343d8863f128e 0x1a24250883510ee 0x6443e85bf0d0a 0x318c4728a9684db) (w 0x24bc0c185bf0d12 0x2b4c297852d0af6 0x96441a8877109a 0x1ec41ba826c8567)))) (q (q (q (w 0xacc73e426d808e 0x6443e80ad04da 0x11c0f381fb0a5a 0x40af41e78a5e) (w 0xb7c1478dad027e 0x2b2c6dc8c63197a 0x16fc0f38b9f06e2 0x21f429780ad008e)) (q (w 0xc4c32d41e78032 0xb9e3ae8cdd0567 0x23fc4408d390002 0x6443e80ad0ffe) (w 0x180a21bc1e70a5a 0x394c14d88811a72 0x21f42cf833f147a 0x14b428f887f0032))) (q (q (w 0x153602381e70a5e 0x140c3c1815905cd 0x29da173c64d10e6 0xb9c28d45758216) (w 0x11244418d3910e6 0x26f43208d5085cf 0x22042bb8d870cc6 0x1ffc2a6843705ce)) (q (w 0x14b400c887d015a 0x28c43d842e783ce 0xb9c5ac81fb0b3e 0x14bc296801910fa) (w 0x16b473542e7808e 0xd246758a3111de 0x6443e804705ce 0xb9e0f388830a5a)))))) (q (q (q (q (q (w 0x220472987dd1379 0x15360ab83b4886f 0x2b43f0865b19b6 0xb9c41a87ff061a) (w 0x2fc43c181e71a72 0xb9c41a888310e6 0x10dc2cac1e71a72 0x6443e852d03ce)) (q (w 0x21342bb819a886f 0x79c296801910fa 0x10dc0c381830522 0x2202306c2e7015a) (w 0x1ffc39a860d0e06 0xb9c41a80ad0fc2 0x16562ca88808c1b 0x20d40f381911105))) (q (q (w 0x66a173c60d05ce 0x16542bb82e704b2 0x14b40f38437030e 0x79e00c887d109a) (w 0x1be43818cbd1069 0x10c420484271102 0x13cc441878306f6 0x117443b884d09e2)) (q (w 0x21c443984610e6a 0x1f843ff80470a36 0x21f44398449015a 0x34e44d742e78032) (w 0x155c2c188810742 0x34e40e144319106 0x16b42f684308387 0x60c3248e7a8863)))) (q (q (q (w 0x27140c888810522 0x8ac05687ff106a 0x21f42fc82590be6 0xa4644182e70032) (w 0x36c0a980011b81 0x10de75880ad0fc2 0x21f442b83c30522 0xa462c782e70032)) (q (w 0x165600c843710f9 0xc2c0368b410eb9 0x20d44e2839d1102 0x213414885cb0b2a) (w 0x9642f988770ffe 0xb9c00c887d0bf2 0x387c06d82ea8523 0xd7418486950d7a))) (q (q (w 0xe6c1ce819106c2 0x1ffc3d78875106a 0x17e412c87e10646 0x21f44978883008e) (w 0xb9c148887b0032 0x36c61d4291815a 0xa2c6de887905d7 0x1f843ff82911d62)) (q (w 0x21f42fc825903ce 0xa4605682e70032 0x22044e284371069 0x17e412c87ff0522) (w 0xa46173801910fa 0x2bdc43985c70f05 0xdd432188710d0e 0x1ebc43a85cd0f62))))) (q (q (q (q (w 0x21fc43b884b109a 0x251c56181c30fc2 0xb9c0568047106a 0x22042bc857b0ac2) (w 0x6443e82910aee 0xa442bd855686bb 0x10de023801910fa 0x24c22abc6431b71)) (q (w 0x1656440865901b6 0x34e42bb85610fc2 0x1ec42ab85771102 0x17b4147857b050a) (w 0xa441ae843704b2 0x1ffc00c887d015a 0x36e469c435d808e 0x17b414785950c36))) (q (q (w 0x1ffc023843704b2 0x22042b080ad0fc2 0x6443e82910aee 0x2b0c2e581c2886f) (w 0xf2421b8835128e 0x15e42bb888106ba 0x6443e8877109a 0xd76148856105ce)) (q (w 0x10de43f8cc910f5 0x155e05e8def138d 0x1ffc2cac19105d5 0x7c40a845c78fc2) (w 0x3940a741f19bb6 0x7c404181ef16e2 0xb245bc8b6d0d7a 0x96c2fb85c30f62)))) (q (q (q (w 0x22042c185c704b2 0x1ebc43a88350386 0x163c02383231096 0x10dc2ab888310e2) (w 0x1ffc0cc82910ac2 0x79c173835d10f2 0x6443e80ad0fc2 0x17dc6f785a681cb)) (q (w 0x10dc2ab80e50862 0x15841ae88790332 0x1ffc02382e70522 0x2b43f0801910fa) (w 0x29f43d840ad83ce 0x6443e804706e2 0x640ca887c81cb 0x18543d48c7e8387))) (q (q (w 0xad431c81e793de 0x2b41b881c301ca 0x31fc30a40e5808e 0x24e20e1c7a9056a) (w 0x396c62e81ff16fa 0x1a1c3d481c30f62 0x3a241e441f1909a 0x396c31b88770b96)) (q (w 0x396c052884d0c72 0x21340f886390f62 0x21f402380ad10ee 0x39ec71740a58032) (w 0x20d41a4801910fa 0x18c471741f181ca 0xd241ba87b103e2 0x20d40568047014a))))))) (q (q (q (q (q (q (w 0x8ec1da40a581ca 0x7c643b884d1586 0x1cd412c823b0bf1 0xf242c28703073a) (w 0x251c0f885cb04b7 0x213431886371102 0x6443e88770ffe 0x1f840728835015a)) (q (w 0x213412d4291814a 0x1a14343842d10ee 0x2f8450a425b8fc2 0x2714224825905de) (w 0x21cc30a829b0a36 0x1a1c275825b092a 0x39ec440425b8fc2 0xb9c186825a85cf))) (q (q (w 0x6443e80ad15ba 0x96e07288350ffe 0x96c4a385831b7d 0x6443e87b10522) (w 0x96e05280e5015a 0x9b46d687bd067d 0x96c0c182b506ea 0x2940728047015a)) (q (w 0x22044a381f0814b 0x16ec64a86370fc2 0x2941bc85cd170e 0x6443e87ff109a) (w 0x39441a8047015a 0x21f42c18e2e814b 0x1b12072c8350032 0x2bc15585270dbe)))) (q (q (q (w 0x66417782f30a92 0x96e515888283e3 0x9b65768783106a 0x199425a8a6910e5) (w 0x2bb43c1826d128e 0x11c052888301ca 0x43ae426d8692 0x160c44082330626)) (q (w 0xa463ff801910fa 0x7c632c862903e1 0x5744398cdd14d1 0x1ffc14881f08557) (w 0x220c05685fd0646 0x160c4408561014a 0x21f42bd8879008e 0x391c34a41f18032))) (q (q (w 0x54c188825d0b26 0x36c0878243048a 0xaac2a48a770e6a 0x220443c819903e2) (w 0x7042c1857b0f06 0x21d41368ceb06de 0x220c3ff884b0f5e 0x11c00c887d014a)) (q (w 0x307a087c3490ac2 0x38cc1008245866a 0xc8c4a88ceb0af6 0x71c00c887d015a) (w 0x259212ec047021e 0x251c12c8e53048a 0x163c07283990736 0xd2400c887d015a))))) (q (q (q (q (w 0x20d4023810f038e 0xcec05640e584ba 0x21f44b282591cb6 0x39443d82010032) (w 0x916023810f038e 0x14a434c8d250721 0x2940568aed048a 0x974023810f038e)) (q (w 0x942122c0e510f6 0x804122827b03ae 0x43c0e380e510f6 0x39600c887d008e) (w 0x33ac576843b0f05 0x21e44b7857b1102 0x220c00c887d008e 0x7c42c5410f814a))) (q (q (w 0xb84052864b077e 0x7c6087854101ca 0x89c4cf841f0469 0x160431987b10792) (w 0x213443d81f10b06 0x2b400c887d10ee 0x36a0f8c0e505c2 0x376c11f825914be)) (q (w 0x19dc2a485ad0b26 0x220c3ff819903e2 0x158400c887d014a 0x43c072861b0692) (w 0x1c9c2c1882283e3 0x7cc10083350f62 0x7c40e38e5b1c66 0x6443e80a5015a)))) (q (q (q (w 0x150407282e1008e 0x43e1d080e5821e 0x7c641a80a504b5 0x1ffc0f8854d0f05) (w 0x2cc17841f1906a 0x377c5bc814f02a6 0x1ebc43a8dc1167e 0x29444187ff1096)) (q (w 0x2ce4a388351102 0x1cd40ab8a2b0f05 0x9160528883134a 0x251c44081f10165) (w 0x95403c81508167 0x42c67787ed0aa2 0x31746f182010f62 0x43c05981c70b76))) (q (q (w 0x2940568877109a 0x394023801910fa 0x186c3d48e5e821f 0x258c0ff8cf109fa) (w 0x294056884d18ba 0x21f444080e5008e 0x364a0f8c10f0032 0x1ffc0cc830d048a)) (q (w 0x21e444081f10fc2 0x20d400c887d0af6 0x43e072810f0742 0x170c11a842b0461) (w 0x18cc3d883c903f6 0x7c643b884d0c6a 0x30e4118c51f0a91 0x158402380ad03e2)))))) (q (q (q (q (q (w 0x21f42c0858301ca 0x43c4b787ff0332 0x2f3433241f18032 0x11c3098611057a) (w 0xa8439a4235815a 0x1ffc2ca884d04c2 0x29444185830f62 0x20d400c896f10fa)) (q (w 0x1ec411a8633182a 0x2b40f8872717b2 0x21f42bb8583008e 0x2f620f8c019021e) (w 0x16ec6b687b10e4e 0x160c2bb81f1038e 0x6443e884d021e 0x43e0728047015a))) (q (q (w 0x7c619f82010e4d 0x8d672d82b517b2 0xbaa118c23117b1 0x1f840cc82310656) (w 0x1ffc2bb896f046a 0x3942b08047015a 0x6443e810f04b2 0x21e429487ec8463)) (q (w 0xcfc04a81e11216 0x2cc14287b1056a 0x21f405687ff0466 0x96407280470032) (w 0x2ce118810f03b6 0x8c40598269038d 0x6443e810f04b2 0x2e0c3d48bcc8167)))) (q (q (q (w 0x96455889410c6a 0x6443e8e5b04fe 0x9645698047015a 0x6443e827f106a) (w 0x21f413f811c81cb 0x8d4741410f8032 0x9fc41a80e5021e 0x2b400c887d0ffe)) (q (w 0x384a072c259008e 0x12d428c851d08a6 0xd84333887302f2 0x1cd444083090606) (w 0x6444e2839d0736 0x1ffc42587af10ea 0x29444182590166 0x33ac59187b0821f))) (q (q (w 0x43c41a828b050a 0x11c056801910fa 0x14a459b410f81ca 0x784485811d90f2) (w 0x33ac3d882b5067e 0x2b43ff828b050a 0x2cc023801910fa 0x43c07287e104b2)) (q (w 0x2cc08e80ac8323 0x242a08ec10f01ca 0x8c612c833f03c2 0x21e408e852919e9) (w 0x43e08780b3015a 0x20d412c8ad30461 0x1ffc0878191008e 0xbaa08ec0e50fc2))))) (q (q (q (q (w 0x43c08e82b50642 0x1ffc12c80e50fc2 0x6443e80ad10ee 0x165444140e5808e) (w 0x1412087c7ff014a 0x21cc3ae84b502ae 0xbbc440830b0cce 0x2cc05288830d86)) (q (w 0x98439a87ff0332 0xe82087c29b021e 0x146c281878306de 0x20d443985f90892) (w 0x21f40528883021e 0x39405980470032 0x646f0887c821f 0x90a08ec0e50166))) (q (q (w 0x47439a826101b6 0x36e41a87ff0332 0x140c3c185751575 0x9942fc84490a36) (w 0x21f4052888301b6 0x39405980470032 0x31b206dc10f10e6 0x60c0c38b370a52)) (q (w 0x14a41f78cbe821f 0x894639411d91ea 0x21dc426811d18da 0x4762fc85f50852) (w 0x89411685750685 0x6443e85f5008e 0x64604b80e50166 0x6b42198a6d0b55)))) (q (q (q (w 0x64463688f50a52 0x10a4023884d023a 0x21e408785f90bea 0x2cc072823301b6) (w 0x6443e80ad014a 0x2b46f08734815b 0x394059801910fa 0x36e37a821c815b)) (q (w 0x804129843d0bf1 0x213405280b301b6 0x1f84072801910fa 0x315a00cc047015a) (w 0x1b52023c37706e6 0x28dc058848300aa 0x54400f8b270fe6 0x14641f28111029e))) (q (q (w 0x12f436e40a58a36 0x136c40040ad896e 0x36e0f083308167 0x26aa072c26f15dd) (w 0x72c00e821705ae 0x4041ce80ab01fe 0xd4433d401d82a6 0x43e30e86748157)) (q (w 0x317208ec4730959 0x1484301861b0f82 0x14b403485ab1192 0x2444388829b11a2) (w 0x6c44608bdf067e 0x1a60d7886314ce 0x22c403481f31b01 0xde40aa40698346)))))))) (q (q (q (q (q (q (w 0x1a60d1806906ea 0x6460d188b11b01 0x2a620ccc33705f9 0x169c17e829b09a6) (w 0x8840cc8a0f0a5a 0x1a40d88191045a 0x6bc4318a668323 0x4ac38841998322)) (q (w 0x9644be41ad8252 0x218c49f8c5d1086 0x6b40f987911162 0x23540c881af0332) (w 0x25640b8406980d2 0x22c443180691aae 0x1a60cc81910346 0xbfa0c8cd5f1b1d))) (q (q (w 0x741cc406980d2 0x54c0a78051003b 0x210c45787c710c2 0x35c53083468333) (w 0xe6c42141cb80d2 0xbdc128825918a6 0x218c1a481cb055a 0x72e0348d7b1162)) (q (w 0xbdc12b80611c35 0x876530834280c3 0x72c19f80610685 0x2812030c06910c6) (w 0x1dac0d1831d1252 0x234c458890905f6 0x7fc4218339066a 0x28820e5c86300c2)))) (q (q (q (w 0x2cac0d88a090e4e 0x34c2118c1ff0402 0x218c0e5836b1322 0x1a411881f31162) (w 0x93417d41cb80c2 0x72e03083350396 0xc438880f119fd 0x66211ac06903fe)) (q (w 0x21f42638843063a 0x314c07981998ed6 0xbec15b82ad17da 0x234c06b88b104aa) (w 0x8d4034886303fe 0x66211ac0610396 0x6bc38880f10322 0x234c06b81cb046a))) (q (q (w 0x186030806903fe 0x35fc1188d7b0e21 0x1abc3ef419980d2 0x70467882d10a42) (w 0xa6c15683351182 0x157c6ab839b073a 0xdc0f9825905f6 0x362c65280350062)) (q (w 0x1a445888af0f8e 0x234429780610c9a 0x3a2c30041cb9192 0x3474460861b0a42) (w 0x72c5f682fb0362 0x2344030806910c6 0x66643e88c90332 0x8046bd8d8b0e21))))) (q (q (q (q (w 0x66442141cb80d2 0xb840aa41998396 0xbec0d18d1d0322 0x1a44318bed0e22) (w 0x93a0c8c0611ab6 0x355c6298d67066a 0xd401882fb055a 0x218c6ad81910012)) (q (w 0x6460cc80691162 0x6660c881ff0ac9 0x355c1138a47049d 0x1a406b88b10332) (w 0x66617d819103fe 0x35c0cc81ff0439 0x6420ccc19100d2 0x210c1a48ab5131a))) (q (q (w 0xbdc0c881ff067e 0x552034c19900d2 0x1a46ad8d1d147a 0x6440ff81990346) (w 0x99c258406980c2 0xc3440a41558a56 0x4844144191905a 0x37c40e34199911e)) (q (w 0x8c61ac8cb68397 0xd1211ac263047d 0xfe42c442439632 0x1141fa80a8848b) (w 0x3b443f40458792 0x102c10185aa84b7 0x996088879284bb 0x24ba134c0dd11d1)))) (q (q (q (w 0x241a136c0bd03b6 0x9be100825303a6 0x23b2148c0f30d15 0x239407440c5818a) (w 0xaae03c8aac81d3 0x16241df83f91849 0xb5e15682b90fbe 0x944173c27501f1)) (q (w 0x3d2175c2ad1aca 0xc4615b82ef8002 0x32c429081db1b29 0x327c12b82550e3a) (w 0xa6c4c086fb0622 0x1bf40bb82f7055a 0x5d41d7871f0572 0x592195c2ab056e))) (q (q (w 0x362c65883318d42 0xbdc15689270c76 0x265419580f31a36 0xcee4ed81528673) (w 0x8f439c43598e62 0x168410e435d8e42 0xe6c27583490d12 0x103469b813b0a32)) (q (w 0x77c12c81c707ae 0x12d46c383bd1a36 0x4fc0b0436187f2 0x32c411583430d12) (w 0x32f21dac37900e2 0xed615683b51af2 0x32f4149829702bd 0xfbe1bc8b9f173a)))))) (q (q (q (w 0xed600583b502ca 0xae41fc87df06c2 0xb468d82f701ae 0x3cc6c38339132a) (w 0xed21b0c2ad0656 0x19943338d890b0e 0x26540168d1b06c2 0x3cc1df8d870672)) (q (w 0x1b1a016c2ad0656 0x1b434484dd0692 0x186c6c4814f0c0a 0x108c1e184d90cca) (w 0x13ac2248447081a 0x146428e87310276 0x346c06b829b1a6e 0xcac079802d006e))) (w 0x824527406d8572 0x162455f81811be2 0x4ec0a783450216 0x1b0c4b50e62)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,548886),(2,1338782651207984607975840436797446),(5,1026919682631073927),(7,8117544776917985763467),(8,1026919682631073931),(10,1026919682631073939),(12,1491030),(14,2028458857761755621914343507148810),(18,30225580753343826241011726),(19,12886425686),(20,517972787932512298),(21,7084234324780115484736),(22,75263048704402045011157130),(32,2515266397298923014271456770277404),(34,37887399687702333822171507468845301900),(35,68915745429563624255717533),(37,977373488317800582),(39,128107668996248),(46,1089939836951601240),(47,1139547611298496664),(48,9150666027287126073456),(49,136905574031512),(50,103916131229862),(51,73449401725068868234485894),(52,1080966727188471920),(54,41376967915697650688604288310814900271),(56,515041091276092816812334497928),(57,1089995916877160617),(66,163421989087055435124835434502),(67,842269349196734603),(69,8670811983992216232071),(74,8633923006042299809964),(76,3288653839),(77,626470506071704371203474423965),(82,247617327702812483153803100189),(85,563009333223759931),(86,123314123386405015691821122),(89,6715132805171774930966),(91,102158511920029105136517204),(94,1139543212648169648),(96,103366643605651),(98,98416760938639),(100,14161469587),(101,1089970077414260850),(104,100609340956698),(105,109413219557542),(106,9150666003641854017623),(108,544988887400505424),(109,94012271190042),(114,563012080190840849),(116,8892357585753643434160),(119,1121528811252687000),(123,12215058583),(124,1026919683100868776),(131,133052584837211),(134,15089733908563463725062),(135,563016481593196636),(138,1089973376687399081),(139,1094443435035156509),(140,544983388030165042),(142,16617195864489124568339110882378334214),(145,122407096840672632358789126),(146,76473229087284912872554690),(147,282270278373146871828672757766),(154,1115162498626862568999740453831568170053509146),(155,35738087718941),(156,824194469896364058),(157,100611824025647),(163,468430992672481327),(164,810746350761476216),(170,819718360006320198),(179,80273610948643),(180,1819518574713471015),(183,7718191139),(184,7158178974346683531402),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(191,873797843311214726),(198,107214464712872),(200,9150449853946866901047),(201,72846340961487379557114022),(202,139104395731117),(203,1058442131310518414),(204,131953878499355),(205,76171514199765411928866988),(207,139101174407344),(208,103911432658991),(214,8855279414832968810608),(219,819750800968704134),(220,1035927981531660455),(221,1035923583082487942),(222,1035927981128999046),(223,1035927981531652230),(225,9003105604188365086901),(227,1425454),(229,95665095450684),(236,1080916691489529903),(241,1062978718233125037),(242,111613115228333),(243,76473561196214090502463666),(246,4612231017210728382493),(247,14942159963120948363279),(248,8486524694388450672815),(252,76472970648196653763477643),(254,626472622208523650349258932396),(259,837765199746654346),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(265,98967590600794),(266,129206173704365),(268,1135043457753767990),(269,8486186877131357364311),(270,103366643761174),(276,1121515062189375570),(279,563003285842878489),(280,594281945629661003869919641648),(282,508942495175229478),(284,66524815892497),(285,8892357580805304238225),(286,53332421566489),(288,1139543210836074669),(289,626472924403062544563535626432),(290,1080992019110371496),(301,133048557821975),(302,129207784300683),(303,129758144192651),(306,1089956879381520411),(307,12214550551),(308,50031738937369),(309,35737819226129),(310,1139543212648169641),(311,1058448728514699406),(326,132506654679185),(328,824242854582894678),(329,8855504605810728960144),(330,1139539910891774108),(331,1139540460714565787),(335,9335174029561348718773),(336,9187564032778806075537),(338,1135012665723912256),(339,127005875372207),(340,282280554095039643588122443794),(341,1237135),(345,544999332492271641),(351,837769598330101906),(352,1139543212648267893),(353,1134990677303369817),(354,1089973376486105234),(355,1035927981531652239),(361,1116992773347090489),(363,623997044287575755326783643816),(366,73148535419304704906485931),(371,72846193157825370428661928),(372,9335147007963584495797),(373,596756014607177867081553363110),(375,95667646251142),(392,6899906540717149970566),(399,53332421566493),(400,8892357563211104788625),(402,1139543211641249949),(403,2250768520160596942870),(405,75262532177551381731819654),(408,7084373979254886695054),(412,75262532177551383342538890),(413,79171280035862),(418,1139547611097399488),(423,6752210945300486381594),(425,9187564022883134308521),(426,9335174029561080225960),(428,869295343060508694),(429,9334899240155895832593),(430,684626314305134608),(431,8670843515787280916536),(432,1551071832654079362682979199594689631215814041101805150230),(435,134698563764284),(436,76472970675220451356410024),(448,106114617548957),(453,7084067686645966045206),(465,1094500065857601704),(482,16980418716),(488,1040438178832842927),(489,1468229558448218118),(490,127008157278374),(491,936859786657513607),(493,69520909383212929630978182),(494,4464621025927824416824),(501,76169447916702588174934161),(503,5132066182201007399046433584906384),(504,72544293992038858606633133),(510,5132066196709630025076859974680733),(514,1486246156249423882),(515,1103445137201782871),(516,76473450479740094089068732),(518,128656552321162),(521,1121528812326486185),(524,1000292125770471208420668547106),(525,62128917159984),(526,75264229273503114548084790),(528,105559290937408),(531,76473265980763713637466300),(535,9150404801460536311895),(555,277328795044833385046067396624),(556,1085492868750647490),(557,9335174031210079133848),(559,1026937277300359313),(561,842269349196734606),(562,91816201084998),(567,127005338452103),(570,19109680895795185690677187267669344262),(572,12470404365078758055954),(573,100062001291290),(574,14228807826),(575,16242073746),(579,112434676557185976996626482),(582,1058448728716075162),(584,16617236399593237087901235419493253126),(591,9335142491166260265074),(593,134702188167317),(604,85768081637398),(609,1116998272919207993),(617,76171514204273412018692263),(621,517963990832963606),(636,73448811145478948190920730),(640,1012665177679282903948303024157),(643,37480131907821365445066780),(647,684615869347332120),(648,1135043453593067613),(657,194620672491619),(658,1139544311153205436),(661,517963990832963654),(662,16242229475),(663,16242262243),(665,3431504273660417630230),(666,127005405601927),(673,67128468243458542767206983551720685602),(675,468430992672743497),(679,12282380314),(681,2515318406800869481699318296150082),(690,96218677321867),(692,20106946762928426961919654196513439778),(693,810742502202146832),(694,563013731606028348),(697,1116946039942357079),(708,1080992019110232232),(709,1117020816129196200),(710,1117024664621220008),(712,73449401725068867697614982),(716,1094503917571096749),(728,873798944836411558),(732,12483526678),(733,8892204445222357557421),(734,1085496717980688557),(740,1058458625931321514),(743,873798944836411561),(745,1080994218401956012),(746,1135037413930401964),(747,1135039063399170220),(750,1139543762806513837),(752,517963990832963609),(772,139104932790453),(779,153824247165813226898073070772647151149090),(783,7158183480145871257746),(784,752164366870970471),(785,563012082338586641),(789,50031806079026),(790,13724936101522781667380),(791,9335174031211019157681),(797,8412584591307429953678),(802,76473450479738993033724076),(803,139104932831445),(805,1135043461982617780),(807,252231818991026191),(815,76473745654662473696542925),(825,68725986951197),(832,136355885326525),(838,14351864145614343323654),(839,9003105606937009897652),(840,14499438098204019736582),(841,156544844363359427010355186348799643697158),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(845,15089733908562725388294),(846,15089887040847405711394),(848,824254950418817166),(849,837768498281513018),(850,98409981984790),(851,1134990677303369819),(852,111060204527687),(853,100061598638094),(854,1139547611231649980),(856,3187043),(857,3187015),(858,846779546028261515),(859,70729835211835304326545543),(860,103366643826710),(861,1139547609687883957),(863,133605830836370),(868,138550948364302),(869,98410049232918),(870,76171513798870821212201020),(871,4243233078744281964594),(872,3350845),(873,80273610948709),(875,3252597),(876,563003285842878523),(877,14942313105852063088706),(878,15052993570294320398402),(881,252561531298705554139634548742),(882,3187019),(883,32039338462675541940101126),(884,15368724572),(885,1040455770481967273),(886,3187027),(887,8855396533165177831566),(888,6973711533059362496566),(889,119302850756663),(891,8707921674059747000488),(893,1035908187906162790),(894,1089951383434608754),(896,4807475826508591366795195292188810),(900,78618235846694),(902,1026919682631098536),(903,138550948364315),(905,702641815480746012),(907,522480784801194034),(909,1116972981198831736),(910,1053922586415644778),(913,702640713217318928),(915,15705358563),(916,30790016974873),(920,106115153797167),(921,102264245444630),(926,9298276008122253246514),(927,8486322008206566809616),(929,5111761502069724527681246396686384),(935,684627416971264024),(936,1058472369826644083),(955,1139544311153000629),(972,819740900531593303),(973,8966176081197418266670),(975,819735405792378934),(977,837749804301860922),(978,1139539910891774106),(979,864771402066083904),(981,50033618018329),(982,134156727894228),(984,98967590600790),(986,80273610948698),(988,80273610948704),(989,11419275138694105665279225301307527153371190722594),(992,9335151511563211866289),(994,68723436568605),(996,1139543211641364653),(998,50033617985565),(1000,133605831123122),(1002,1135006073687965820),(1003,1044962120431968425),(1004,626472924513779037803952832706),(1005,102266796474458),(1007,1135044011537268916),(1010,9298212957725321977899),(1011,136904768463029),(1013,9150665977802995195921),(1014,133605830910133),(1015,1121528813870096557),(1018,9150404794861318774800),(1037,102262702284858),(1041,9298276039463032750258),(1048,9150404794861318799407),(1065,873798942822842502),(1068,9335151511563212128460),(1070,1026921332435419304),(1110,1053941280395296874),(1121,1089997560506671187),(1125,8633945524040772264110),(1134,783705507583754289),(1135,13429788191944845393964),(1136,1134986277444886544),(1137,6980165667),(1139,1117019159009239136),(1140,6107389974),(1141,136351925075990),(1144,6899883972134162595865),(1145,102261024579611),(1147,544999334170386520),(1148,1085468127255666827),(1149,139104933011672),(1150,27203930336646697224339496),(1152,15839617219),(1153,74962256293719262832951494),(1154,6107389966),(1155,1058448728514674830),(1156,873798944970449034),(1157,463901001410535466),(1158,100617059221639),(1159,100617059246215),(1160,1094478076094898346),(1161,62126769504303),(1162,1080949679992873053),(1163,50033618018359),(1164,12282380311),(1165,62128917250065),(1166,117571393562200371294715910),(1168,1103484725190959258),(1169,8965991420966902775942),(1170,15089828501748159987722),(1171,100617126535303),(1173,3691192334),(1174,139104596893867),(1177,1139547611231568050),(1178,1139543212648317130),(1179,1139513522008596634),(1180,80273610948694),(1181,707150362641645626),(1182,1134987379708313724),(1183,8412584595706281910447),(1184,9187573055923462799541),(1185,16980418780),(1186,1000285777286429109446454345762),(1188,1040432131183337622),(1189,136351656386614),(1190,1121529912374952103),(1191,1116998272918749241),(1193,14315123807345938333762),(1194,16980418748),(1195,106115422896301),(1197,103366643826827),(1198,819751347100196950),(1199,1058448728581857446),(1200,1062978718233223343),(1201,132504104698031),(1202,8486322025807343861928),(1203,103366642786331),(1204,1094504467595583658),(1205,9298280537558256320614),(1206,1139547611231748312),(1208,1085494517078286505),(1209,126457260597382),(1210,1044962120432017583),(1211,1040432130981970062),(1212,1035891143059628115),(1213,1134992872366907451),(1215,842269348726947979),(1216,15503745190),(1217,783706608773414958),(1218,1053905541636317280),(1219,5111783787408652625982783657197736),(1220,10469769243),(1221,138555110088899),(1222,102816149790859),(1223,9150670557827942449320),(1225,869297544702107818),(1226,2040037),(1227,102816619372691),(1228,132505715417264),(1229,136351119515694),(1230,16912711773),(1231,129206173802669),(1232,1135039063399211180),(1233,131955691233424),(1234,35737886384145),(1235,1035927975893524519),(1236,1103484724587069579),(1238,846779546028187787),(1240,100616455241779),(1241,563016481592983602),(1242,8633913992245169733770),(1243,8412557569709464420508),(1244,76169447916702588443394204),(1245,128100688592944),(1246,136905372786904),(1247,563016481593065532),(1248,6272586602632224104499),(1249,129207784136843),(1250,66524816007216),(1251,1139543212648317098),(1252,1121529364297031849),(1253,1080916691489529873),(1254,9335043359741414219832),(1255,1058442681200550027),(1256,1139544862318485724),(1257,1116999922856960055),(1258,517967838720778295),(1259,96217737658511),(1260,139102986346675),(1262,824241198402494478),(1263,139104060407989),(1264,103915594293390),(1265,96218677321870),(1266,1026919682631073959),(1267,123617277192009961460531234),(1268,9334899240155627520048),(1269,1085497268072218825),(1270,1134992874514653275),(1271,1139544860908855483),(1272,562985691509022737),(1273,9335174031211019157671),(1274,869297544702107823),(1275,563012083009683516),(1276,436899747497435195),(1277,563012083009585200),(1278,7084252354570109820987),(1279,1026942225639629000),(1280,8855301946026721869968),(1281,74962293209726508034818248),(1283,1058442130840731787),(1285,73446708122085550532780070),(1286,1094477526070509718),(1288,869297544030929050),(1289,139104060383445),(1291,544997684231733304),(1292,8486371572000851640494),(1293,1085497268139008167),(1294,1103514962096447634),(1295,5838684185),(1296,1094498968359362743),(1297,100617461899411),(1298,563016481593032760),(1299,563003285842837578),(1300,136905507012789),(1302,1062978718233125003),(1303,12282380423),(1304,1085497268072095913),(1306,1121528813870252205),(1307,50583642390587),(1308,8892267458776856535065),(1309,72846340898429289400500397),(1310,134702725243050),(1311,3959660566),(1312,563003285842771994),(1313,1099011914909311159),(1315,1171478),(1316,100616656593031),(1317,127558852468871),(1318,6107144214),(1320,5838921754),(1321,102265051127866),(1322,14026547288),(1323,5838921742),(1324,9334921798841735151766),(1325,68725987041360),(1327,132506990280849),(1328,1269782),(1329,1139547611231781084),(1330,48384350666807),(1331,58639839069354977142194310),(1332,68725987016733),(1333,138548934877272),(1335,62128917282833),(1336,96218677297287),(1337,68725987041368),(1338,98414009008210),(1340,52782397087799),(1341,102266795982935),(1342,132504104698025),(1343,563016480385097815),(1344,13356163207),(1345,9298244509318174482601),(1346,1053948425945301008),(1347,16712106073),(1348,102265050841115),(1349,1035928531555958952),(1350,1080992019110232231),(1351,9335142493365619548306),(1352,47832514355250),(1353,133605830647955),(1354,73148498426729119549341864),(1355,136904701575337),(1356,623996742129952889802278699058),(1357,1121529913046130869),(1358,127008761110663),(1359,10469466134),(1361,4612194984015662809105),(1362,76171514204273412018700455),(1363,1121529911972389045),(1364,16711065705),(1365,297140974714950986839901093940),(1366,1237006),(1367,2535600816102142132265419658395682),(1369,72544293951494368339001514),(1371,100609676402705),(1372,1058457525144404102),(1373,869297544366366874),(1374,11878801464),(1375,1080947480969617497),(1376,8855139796093801996316),(1377,1085497266527543352),(1378,810743601982406702),(1379,73448811145479500027363354),(1380,128653061865561),(1381,1139540462862344379),(1382,37783212025555049519997010),(1383,837753100084912186),(1384,1237018),(1385,12684107824),(1386,1139544860908806301),(1387,436896998114123801),(1388,7158129430352400441490),(1389,12281339927),(1391,134697892724818),(1392,6107144206),(1393,2535581007851665260734022372622370),(1394,563012083009781840),(1395,5838675982),(1397,10402586679),(1399,68723839295536),(1400,702645111263797276),(1401,1139543212648267957),(1402,66524816048153),(1403,9335079443521531822237),(1404,76473265980758765432438941),(1405,96768768655495),(1406,544999334170198057),(1407,563013732679901276),(1408,684600475714789463),(1409,96218408607793),(1410,132506990485680),(1411,102816485187731),(1412,819754099772031030),(1413,788223402808188988),(1414,127005875314838),(1415,102815948316811),(1416,127558852821063),(1417,15571148995),(1418,1139516821147566234),(1419,8929066404872709161106),(1420,76473450479740094625972418),(1421,1139544311555645621),(1422,10133823505),(1423,9187451429043353919642),(1424,1121523314097250473),(1426,1135039063264878779),(1427,53332421484570),(1428,563012082808397901),(1429,133603213631654),(1430,75264340192686377555804327),(1431,13282196222757367775281),(1432,1085497264380321884),(1433,2150183021712667094620374800023562),(1434,1121515062860415036),(1435,8560329705972183711912),(1436,132506923581645),(1437,130304678666394),(1438,1094498966815826066),(1440,9187505488733100589209),(1441,122407096840666035289022479),(1442,136904768397491),(1443,136905372664009),(1444,9335169527061702738093),(1445,68723839295544),(1446,1040432129505370247),(1448,14564352155),(1449,1139539913106481325),(1450,1139544860908806325),(1451,1139547609687875765),(1452,8929070911221921120426),(1453,1139516271526109336),(1454,842259452384034902),(1455,842273746773524627),(1456,842273747780214938),(1457,1139539913106366621),(1458,136905372663977),(1459,68725651284021),(1460,7084346957107501006992),(1461,623997044361407791259610415304),(1463,119305401016411),(1465,132506990280785),(1466,136905506881717),(1467,8966176069101918019757),(1469,139104597278893),(1470,96768768680071),(1471,53332153073689),(1472,1022419930287661190),(1473,1121529911972421813),(1474,102816485294234),(1477,106115422879917),(1478,8966153550553756844200),(1479,10470252679),(1480,247606446115881703097323814922),(1481,79170877382678),(1482,8670987639222433071242),(1483,139104932790485),(1484,62128917250121),(1485,1094478076094660755),(1487,139104932995265),(1488,133605831155925),(1490,1085496716772614289),(1491,134702725243034),(1492,12027736551604970209352),(1493,14832705692),(1495,1139516821147631786),(1496,4317056072838673784854),(1497,71031845175179849388621963),(1498,20771215915288153484462613428554760226),(1500,9187577533131924578412),(1501,1121530463741853863),(1502,1058449279075868826),(1503,20771621605574722358532351492748804162),(1504,1393959929388077116453983849704481997908934722),(1505,851282596369686674),(1507,72846451542859436610936974),(1508,1094503917571219669),(1509,1085463729074946190),(1510,14564352146),(1511,8486322025257252274310),(1512,1139544860908757149),(1513,1044962122311000233),(1514,1094478076094881962),(1515,1049465169229701254),(1516,1121529913046163637),(1517,1040428282691272873),(1518,9335137975471669878941),(1519,103366643761299),(1521,9335174016363987919017),(1522,14351864159359312551942),(1523,9150670557827942441133),(1524,9297667978737956421706),(1525,35738154885145),(1526,873796744135131270),(1527,133603750527158),(1529,127005875363990),(1530,7158124910807975280774),(1531,1085495065290580110),(1532,35737819283481),(1533,8523413684433464967302),(1534,837769592356388891),(1536,941305103041044527),(1537,139101979648157),(1539,1067478468093370536),(1541,4280162589091381600311),(1542,1876088),(1543,842259452384034912),(1544,9335169527061367193779),(1545,9335142471920310231127),(1546,132504104689837),(1547,76171182131347188388020378),(1548,8929305058264664907793),(1549,1139547611231699154),(1550,1094498966547349657),(1552,1035927976296177703),(1553,1121528813870399654),(1555,517973337956999210),(1556,1053939631262097546),(1557,9335151513212546416811),(1558,522480785875066930),(1559,1094478076094881946),(1560,1139547611231699156),(1564,136905574211810),(1566,126456924520550),(1567,48384350765111),(1568,702630267789516861),(1569,1085496717980573866),(1570,83569326612506),(1571,136903694917813),(1572,562985691509047338),(1573,8929021365024385925136),(1574,14564335713),(1576,873804443132747949),(1577,564559297937638673671957897362),(1578,123616354679158742884614178),(1579,8412526042313250930856),(1580,517964540790104090),(1581,1085463728604979342),(1583,7158183480145401471149),(1584,9335169527061300076717),(1585,9335169527061367193780),(1587,16376553667),(1588,824256599484997767),(1589,824256600088977543),(1590,9298244509318241452204),(1591,102816283992218),(1592,4243192539750297198647),(1594,1094503917571063974),(1595,1094503917638443174),(1596,106115087130769),(1597,69823804402924402805981206),(1598,76473487157030168680571050),(1599,14832787602),(1600,6862977020473640075402),(1601,9335169526511208620205),(1602,1139539913509134509),(1603,1139539913509036205),(1604,842269349196808334),(1605,9298276038908578627644),(1606,1139543212648366256),(1607,9297978721614351261750),(1608,9298244509318241558704),(1609,138548934877277),(1610,1139547611231781052),(1611,8486321992267675230262),(1612,9335151511563211866284),(1613,626471413208682846405227020459),(1614,564558995484809328130700501135),(1615,1058470170803527855),(1616,1135035756072149085),(1617,792729753027223687),(1618,96768768532615),(1619,9150454359204419666040),(1620,76171182140359338062487722),(1621,1085496717980590253),(1622,70729023424472431063023751),(1623,58829979664395),(1624,1026919682966642856),(1625,130303873360038),(1626,8633913992795529773222),(1627,544997684567400496),(1628,4464621031976145002543),(1629,134705611301043),(1630,139101174456496),(1632,1121528814205984944),(1634,1139544862318485692),(1635,9003105586046356045980),(1637,7158178974346951868550),(1638,1094503917571219657),(1639,1121523315976298665),(1641,9298280541963685331113),(1642,517972787932479526),(1643,1117024664621293736),(1644,74962256293718160435437736),(1645,10201538649),(1646,16644243545),(1647,1053948425945301020),(1648,1121515066753458342),(1649,1053925882802675799),(1650,1089954680358510679),(1651,139101174358189),(1652,96768768655499),(1654,76171182131326297667141807),(1655,623996742093032377854448730280),(1656,128104850071694),(1657,517972787999858726),(1659,846779546430816403),(1660,15570501721),(1661,70730536080009972552138919),(1662,16711983256),(1664,1103511113872875695),(1665,10469466139),(1667,14564303000),(1668,8744810635517526139046),(1669,130305752514731),(1670,138546787590233),(1671,9335169500120178032760),(1672,9335151511563211907253),(1673,4612231017211399823410),(1674,9297807593624872656977),(1675,16175112368),(1676,1116991675178483801),(1677,12282093703),(1678,9187577558970112794791),(1679,9187577558970112794774),(1680,9150666051479267508390),(1681,134156727894237),(1683,136355548889177),(1684,100617462005907),(1685,1121523862846480534),(1687,9298240006267967209642),(1688,68915929865478614002499726),(1689,136351924822074),(1690,1116991675178483832),(1691,133047350132758),(1693,85772310077578),(1694,121506437988496),(1695,132505178177688),(1696,7674638264414590042248),(1697,68915893012529460567990440),(1698,50031806079018),(1699,1116958684795871261),(1701,8892389116999019921579),(1702,6936818045462370459823),(1703,522480785270988887),(1704,119311240331438),(1705,8966153550553756868782),(1706,124806650757288),(1707,8412557571359201657000),(1708,626456299680560257235109888134),(1709,106115422871725),(1710,66497856869826268782346380),(1712,824255500577489065),(1714,1085468127255675049),(1715,106115489980585),(1716,914334090999971996),(1717,544999334170386488),(1718,8670843516337842946223),(1720,8633913996643820191879),(1721,16175112400),(1722,564558693253381443323331559576),(1723,508966138500620335),(1724,68915893003520062491336849),(1726,102816619511955),(1727,133603213631623),(1728,8412557571358731862166),(1729,8412557571358731853959),(1730,563012080190840879),(1732,9298262511619103187123),(1734,842269349196906635),(1735,846779546565165203),(1736,9298240006267967250602),(1739,127005875388591),(1740,8523422685585472848022),(1741,869297544433631403),(1742,9298280542513910939817),(1743,8671010152272834715817),(1744,66526963794007),(1745,918831641232777354),(1747,391843957598109721),(1748,544983387358937113),(1749,517946396499173398),(1751,810742502202212376),(1752,100617059377302),(1753,846779546028318867),(1754,69520134529876093897367686),(1755,481918149437308975),(1756,1139544861982597307),(1757,10469466126),(1759,139104933011688),(1760,12215058455),(1761,1089954680828477532),(1763,105557411717147),(1764,98967590600800),(1766,102264782405655),(1767,50583642456123),(1768,1035926881885814886),(1769,3154296849),(1770,6863008534124682493999),(1771,9150620988537844391975),(1772,8633724797622929457199),(1774,1139543212648112304),(1777,73450656103665879947215002),(1779,47832514355238),(1780,136123914136696357036982884273683326713862),(1781,544997681681260569),(1782,1135039063197065312),(1784,62126769537071),(1785,8412557569709195894923),(1786,68725987057750),(1787,7158178969948368552070),(1788,1103488573884522677),(1789,6442934294),(1790,10134224955),(1791,100617260105787),(1794,16711065689),(1795,1135007167763120182),(1797,8412557571358933221526),(1798,16711983320),(1799,1099011913835569335),(1801,122408351372412926619615298),(1804,19940793260981850140194676532354359330),(1809,136349643186268),(1810,123315045737123898500644930),(1811,100616455266439),(1812,127005875183751),(1813,837770148085809267),(1814,127008761045127),(1817,8597218666330316988586),(1818,75264561580615967167668376),(1819,74962256293718159898493070),(1820,123617129618052973334986786),(1821,3800475183381536366614),(1823,37783396483989134968823856),(1824,8670987631525918793884),(1825,71333560175304735186067596),(1826,1089957431755030544),(1828,3959660558),(1829,96768768688267),(1831,8633913992245169700999),(1832,563012083009781808),(1833,136905574195431),(1834,9187573052624927580329),(1835,8670811988390866698375),(1836,10201784459),(1838,16617236416925606785221221818539524102),(1840,96768768655375),(1841,58639506973911307412193423),(1842,6752296554381175873682),(1843,1040455772025577647),(1846,105565397712943),(1847,579425760714622238660811366566),(1850,1085473625216540847),(1851,12886327440),(1852,1139547611231772903),(1853,136905574195369),(1854,9335137998015349260457),(1855,517963990765748250),(1856,1040455770549117094),(1859,596758131740044746872449204366),(1862,436899197137412125),(1865,8855274888140710928435),(1866,136905372786883),(1867,7084369463005371957271),(1868,15839289450),(1869,563013732679901244),(1872,9187523509178924023961),(1873,75264524628587072376348825),(1876,53332421509149),(1878,648580475258634326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076580 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a1dac9851135 0x186c30183b506c2 0x1b425a8cf90cca 0xb419c80d70536) (w 0x22421b0c32b01e6 0xae41b08107820e 0x339402e43618672 0xfd6450805d90fe)) (q (w 0x146c2788b011be9 0xed420684470892 0x186c6c486030786 0xa6c03684b50cca) (w 0xfd433580371a36 0xae419580f306c2 0x20434984ae80db 0xd865348153029e))) (q (q (w 0x1a1c44781a1106d 0x191c31e89d113de 0x6864ca8895024a 0x18f44f78b5b0d0d) (w 0x14b44ca81250c8e 0x107e11e8770824b 0x68409286a71149 0x14b4079802d001a)) (q (w 0x49619582b900da 0x6862c185bd0015 0x21e444d823d0ecd 0x2b8c6bb442b9116) (w 0x146c5b38abf07ca 0x4ee278813b14e6 0x21c444284c106c1 0x12045b543618ebe)))) (q (q (q (w 0x19ac539813b096a 0x8d471d86068277 0x21cc44f883908e2 0x10ac47183610276) (w 0xc0f083350742 0x6040e081db1a5e 0x15841fa81a105ae 0x1b4092866b0fbe)) (q (w 0x35c15683230536 0x3cc4ca802d0036 0x71c15c832b0a5a 0x2bdc096406d8672) (w 0x2252092cb530f4a 0x224442787b306c2 0x53c0858d748277 0x8d615c8d370e62))) (q (q (w 0x42c1a183490ad9 0x111c1ff8a4086c3 0x13c41b0851b0892 0x353c43943618586) (w 0x199430d83611142 0xc8c09d8235096a 0x346c00d80d70572 0x3cc0e38995006e)) (q (w 0x14bc6aa81fb024a 0x157c2ae857f0a3e 0x265419c802d00da 0xbdc15682b70572) (w 0x6e1958037001a 0x93a016c4c10e41 0x3162036cc531b36 0x228443988851312))))) (q (q (q (q (w 0xe841b78731133a 0x822092c2b9197a 0x20d2054c0a90446 0x7fc175413b8716) (w 0xbae5a080f4846b 0x265411a80070621 0x223211ac2f70036 0x2292188c891185a)) (q (w 0x37b46bb432b8586 0x227a19cc839113e 0x11c41884361957e 0x76c16b43118c0a) (w 0x1f7c1558977049e 0x8d417b82ad0572 0x20e211ac01b03fe 0x4ac4ce424f9882))) (q (q (w 0x1b400382ee8257 0x6c00989950556 0x1b615b82ad05ee 0xbdc00386b505dd) (w 0xbba155c2b70036 0xcd419b81f90aca 0x6c4ca80070556 0x8d417742ab856e)) (q (w 0xadc00d80070556 0x5866f981608037 0x394211ac0010afe 0x1da43b882ab84c6) (w 0xaac43d42ef8ed6 0x223a19bc88310fa 0x8f444a888d0556 0xaae19c82ef066e)))) (q (q (q (w 0xaac10289c3182d 0x71c73682350a5a 0x158400082b9055a 0x71c6bc8124846b) (w 0x4960008cfd046a 0xbfc0af81d71be5 0xab4092800119fa 0xab415c87df0036)) (q (w 0x15944bb82d6824b 0x49609281ff0122 0x23e45e589951a61 0x4c15681ff0122) (w 0x41568160846b 0x471a8cfd1b3a 0xab415c8125046a 0xbfc6cc84d2824b))) (q (q (w 0xab415c80f91b3a 0x1cc43dc41618036 0x49417f81c7036a 0xae400d8c15130e) (w 0x8d66ad8181056e 0x1d8443985e11109 0x71c39882ab9142 0xae46ad800119ba)) (q (w 0xfbc6314235846a 0xae45c5822b1af2 0xdb40c48181055a 0x8d611a8d5b0002) (w 0x1f8c3f0899b09b5 0x35c03683590fe2 0x359c1d08a591af2 0xae41b8895501f2)))))) (q (q (q (q (q (w 0xbfa036c235055a 0x35e40e98739163a 0xab439888991b92 0x147216bc3a1046a) (w 0x22642b584551a32 0x24fc13e827700c2 0x8d415682d7038e 0x1cc456240618742)) (q (w 0x18453e827f1b92 0x18611a82ad0742 0xae416bc7311915 0x71c1b7834900da) (w 0x359468b8d4285df 0xbbe19a82ef04fe 0x34bc4548d131159 0x32c6aa814919b2))) (q (q (w 0x52614d80f90faa 0xae40a482771ac1 0xb5c0e34149855a 0xcd41b782ef0292) (w 0x8d415c80610692 0x8042d3406180da 0x193460681608293 0x18611a806d00c2)) (q (w 0x1b64fa81a310b9 0x3040bf8e951649 0x264c1b588cb040a 0x3034036885d0376) (w 0x1c2402241618c9a 0xef46be807703c2 0x3d472c815f076e 0x2864319836f09b2)))) (q (q (q (w 0x74c3ef86670cc6 0x5840c181d70356 0xbf40c78a2f038e 0x30344ab806d0002) (w 0x58603082fb0c9a 0x3043dc87311305 0x5841b880c192b6 0x255c17e8a2f00da)) (q (w 0x18432682fb181a 0x28bc06082fc82c3 0x262456340c180c2 0x2294442899d1916) (w 0xdc41b781c70e62 0x58403680c10692 0x1b603082fb12ae 0xd241b781ed0f15))) (q (q (w 0x62c29c8a430196 0x36e445e818512ae 0x30645c853f0a7a 0x1fa40608d4d0741) (w 0x18403688990e62 0x3ab443e406182c2 0x258c13e8519097e 0x1b634484eb033e)) (q (w 0x359c0368ce710b9 0x9dc2e7406d92aa 0x16c4480820a8183 0x9dc0d18ce904a2) (w 0x5841e2885c82c3 0x1b41c1838506fe 0x319c2d8406d80c2 0x217413b81a3022a))))) (q (q (q (q (w 0x14f41c1867f06fe 0xbfc0798e2283db 0x8d617d89d909d6 0x8d44298091140d) (w 0x258c16f8d111a52 0xbec030806d03da 0x30f465b8862846b 0x16b411a800d1302)) (q (w 0x18403681ed12c6 0x2aca11ac19f04b2 0xb5e1d983af0772 0x2e4171867d0e01) (w 0x288c17e815f017e 0xf6a05cc853055e 0x6bc1de84290846 0x91c16b824b0362))) (q (q (w 0x21744b1819f046a 0x1840f6853d1ace 0x14b412e42af80da 0xcde343863905df) (w 0xb8c0a1810302bd 0x40e17e83370cfa 0x174c08182b105dd 0xb5c05c81b1055e)) (q (w 0x8d40d78963048e 0x359c42e819f04fa 0x1b403081ed0a7a 0x8f4440406d99ce) (w 0x1eac44940b99126 0x234c53787468207 0x34d40cf896304fa 0x50e673806d1ace)))) (q (q (q (w 0x8d668781ed02c1 0x50c27589d90a9d 0x339c11a8d671a6a 0x20b4090806d00c2) (w 0x1b4449806d00c2 0x1dbc081888080db 0x40e030882d02b2 0x1f3c43488b70149)) (q (w 0x224c081879509e2 0x184416806d11b6 0x4544c585b08207 0x1e0a0a1c2770346) (w 0x212c3d78875014a 0xabe16d82fc846b 0xbf211acda10469 0x56411a42d78562))) (q (q (w 0x336c28c42358206 0x8d60e382350206 0x4840a780df1105 0x13c44ce81590ee2) (w 0x8d60e3806d046a 0x8d4177ca73105d 0x34cc03081c700da 0x36ea11ac061046a)) (q (w 0xe041d089e100f2 0xcde0308271103a 0xce64178e490f2d 0x26742fb83671a39) (w 0x94403c8339087a 0xd24110822d13c2 0x1841d08ce70702 0x2b9c3af433984e2))))))) (q (q (q (q (q (q (w 0x8d419b435990e2 0x392219bc2330672 0xe844f0878700f2 0x18440f82710702) (w 0x1a1c4524337866e 0x17dc0828d3e8673 0xd9e5dd866504fe 0x22141b381171915)) (q (w 0x22943c38d9705fa 0xdf416d806505c2 0x372440f834906fe 0x45e19b806102c2) (w 0x37fa1b6c2b11bfd 0x228a1c5c68505be 0x91c2698d2f0462 0x22946fe82ff05fa))) (q (q (w 0x227c44d852d0716 0x2fca118c25906da 0xe84118836d9bfa 0x5846e4811712c6) (w 0x45e030881f066e 0x281c158852f19b1 0x8c60d88d9719c2 0xe2e0308dfd103d)) (q (w 0xe844518259196d 0xb6c44d889f1a3e 0xbf45f98e7505be 0x16b40608dc90716) (w 0x45e19b8855022e 0x91c69787431531 0x1b4081825904fa 0xac468f83a10a5a)))) (q (q (q (w 0xa6c73a82df05b6 0xcdc17f82fd17e6 0x115439b438b822e 0x222c44785630bd2) (w 0x45c1198103046a 0x40e13e827f04b2 0xf161b089bb19f1 0x20bc40e86230e59)) (q (w 0x5641e243ef9052 0xf1628d851d1926 0x345439b89f90e69 0x223a1e2c3c508aa) (w 0x9641f783c511d2 0x9fc06b811700c2 0x17a1e2c38b04fa 0xf14304863f020a))) (q (q (w 0x40e1c5839f0206 0x20bc6998a690ef5 0xdf408b8061153e 0x35c081819f0742) (w 0x17ac6a0419f8716 0xf0c03b8bbb06ce 0x12c26c815f1cb2 0x2eec3328581020a)) (q (w 0x60c19b819f0fce 0x1941be89270716 0x12e08183a105c2 0x4140bf80910461) (w 0x34a41c58183121e 0x6c44c083d104fe 0x335c1eb40658096 0x268c16e41038b1a))))) (q (q (q (q (w 0x40c332857d09b2 0x26d44ba855f0b46 0x39647328d1b006e 0x34a40c1806101ea) (w 0x365c15882df04fe 0xf4413e838b00ca 0x12e02581b11302 0x12c19b899510b9)) (q (w 0x8d40a1821280cb 0xcdc119806100da 0x3d2036c04b022e 0x249c17f801702b2) (w 0x58406081ed071e 0x1946b382770346 0x18419b804b00da 0x1963d588728097))) (q (q (w 0x43b0881f110a 0x2445f6406d8e62 0x40e74a88628183 0x4161ef83e30bc5) (w 0x35a208bcd430741 0x2ebc58a89d9027e 0x252c48d414386e2 0x18ec13e829f0e56)) (q (w 0x586401880704aa 0x5fe62b81a31969 0x71a0cfc3bd0819 0xbfa025c04b00da) (w 0x184025401b8036 0x18615c82fc8097 0x20d442286cf106d 0x31f2036c841107e)))) (q (q (q (w 0x12fc47b41ed830e 0x6e00d82fa8463 0x14f460342358352 0xcde5cf834485bb) (w 0x5221b3c1851d45 0x345c074414987e2 0xe2e6b98a0281d3 0x34c21e2c955084d)) (q (w 0x5ac59943d1831a 0x90e5cf824282d7 0x1121ebc3a91cb9 0xea423a4045830a) (w 0x5860b0880c87c7 0xd4a0a4c5bd0291 0x15fc39343538302 0xfc6211840c87df))) (q (q (w 0x196a0f3c37103cd 0xdd46aa43f5897e 0x10b464a442786f2 0x15f421383c90d0e) (w 0x1a1a215c6310afe 0x964730442d884e 0x10ce1bf87768863 0xda61b8895506d1)) (q (w 0xa6c40c8db710bd 0x39da21bc1c71516 0x310c21b823b0096 0xd240c48cbb0c66) (w 0x8b411385f70442 0x6045458187152a 0x2e846a8423b8fde 0x1c9c21a85a8886f)))))) (q (q (q (q (q (w 0x89c2fb8221086e 0x6040c38a95045a 0x160411d86650fde 0x22841da85488477) (w 0x1b3428a44379136 0x6c0c78437133a 0xddc5c683490002 0x14b40d081810fde)) (q (w 0x8ec00d8b8d0376 0x6240c385f70892 0x1fbc0c0822d044e 0x89c2fa41a18ac2) (w 0x3a20d0c1a1045a 0x18c447d8a6318ce 0x61c0d08379152a 0x8b43f782270302))) (q (q (w 0x6ee21e85f68343 0x8845e5822d044e 0xc4446141a18342 0x13c43af423b8c0a) (w 0x147428d84c10586 0x10ee4ec80f88623 0x1d8445183130e51 0x286c2ac44539006)) (q (w 0xdec2c844738af6 0x1d84134881e88eb 0x2592240c8851006 0x74c17f448383ee) (w 0x26d40fa8256892b 0xbcc1658126895b 0x6443fb44c785ea 0x29627980a48323)))) (q (q (q (w 0x234a032c0650ec1 0x13f64068843138a 0x192a282cba502c9 0x8b45314527893a) (w 0x13444e6453d8d5a 0x153613c8ca289a3 0x17ca2a7c1a31655 0x39ba2abc5f703b6)) (q (w 0x15660c0872719f6 0x15ae15a836b198d 0x25ec3bd8363105d 0x15fe31c8bd08aeb) (w 0x95a173c27b05cd 0x18243b745859cc6 0xb742d545938ee2 0x243c42945958b4a))) (q (q (w 0x3b440445a59446 0x9c02580188b7b 0x104a2e3c0ed004f 0x18d461c441384f6) (w 0x11962b084648b97 0xcb402b821102d5 0xf9409a4057865e 0xdec6bf8066826b)) (q (w 0x202c4e288cc8423 0x35ac423432d9082 0x174e1ce8843107e 0xad41748c2b067d) (w 0x31419f45ed86ea 0x35cc14c40c58686 0x2a22306c1850312 0xc2c41b46259a06))))) (q (q (q (q (w 0x2ff440046298ebe 0x245c78b168c87 0x1e7c14d81188c8f 0x20cc4358a210c32) (w 0xec40098017109a 0x2caa08cc3b3001a 0x295c3bc41ab8356 0x3b4408464995c2)) (q (w 0x232436788c08c97 0x19a643e88d1111e 0x11c462c89670c09 0x1de4025877c8cdf) (w 0xf4233ec313063a 0x1d2a157c9e1055e 0xebc2d5467d8cfa 0xd7c345c2010766))) (q (q (w 0x7440e2854886bf 0x14962848524838b 0x1a4e41385211049 0x147234ccc971015) (w 0x259400046a7897e 0x1ad60f4890a8d5f 0x1d5a1f4c3e90921 0x248c2464491847a)) (q (w 0x1b061b58c2e8d7b 0x32f2361c36b17a9 0x18c43ec46c58c5e 0x2f2466683c88d8f) (w 0x36627880d88d9b 0x1a8465885a50921 0x71c0d78a7104aa 0x20f47368839106e)))) (q (q (q (w 0x1246046804b1066 0x6c17d8063151d 0x1e9c24888348dab 0x48427444918096) (w 0x1bd60258e6c8dbf 0xccc3ab829b18d1 0x20540f0804b143e 0x12c3d381af14e2)) (q (w 0x1be40258dc68df3 0x71a37cc04b102a 0x1be637c86f58dea 0x1e9c37a80931cad) (w 0x1c0602588350df2 0xa6c381cc6b02c9 0xae438147078096 0x2a7403647038096))) (q (q (w 0x12c38387030a5e 0x124437c87010dea 0x1b602588350f4e 0x1246130807f0049) (w 0x1bd644f8d270a39 0x227c44e83b517d1 0x21ec50f87688df3 0x21fc50f876c8e03)) (q (w 0x2a661480a88e07 0x1ada383c9430875 0xef600383bd07ee 0x221c4598d4f10e9) (w 0x34da1fbc5370a62 0xd7439b45318a3a 0x1fc4ee435d8e6a 0x41ae81c704c2)))))))) (q (q (q (q (q (q (q (w 0x2403682ff035e 0xd400d46b7800e 0x35fc29746b78d6e 0x2adc1ae4709953a) (w 0x2403681c70002 0x18341734711800e 0x14c448d844900d2 0x34dc156804b06ba)) (q (w 0x35c66e8d7f145e 0x954006800702e2 0x1c44049890f035e 0x244c44f460d8d6e) (w 0x228c6f587608d6f 0x118466e851d0dea 0x1c004806d0892 0x1ada37ac1c70c1a))) (q (q (w 0x1ade4518761063a 0x1f1c10b848f0ad1 0xe7432d88d110c2 0xc7432e8deb15ea) (w 0x2e428e8519082a 0x2e6003800900da 0xf7422886db0831 0x1dac2768df11972)) (q (w 0x1d7c3b7874d0eb2 0x147428c84150172 0x1c004806d0d6e 0xf7205cccdd07ee) (w 0x230444d8767063a 0x1b466e80b9118a 0x1dba05cc0070012 0x220446b88930bc2)))) (q (q (q (w 0x35fc05c81c68833 0x105427684568173 0x14ac28e8519079a 0x1d643b68cdd0ec2) (w 0x1d7c3ae87630ece 0x115e2ec860d012e 0x1b422b8cdd1471 0x228a2b4c0070012)) (q (w 0x15a44408893047a 0x35fc37a80b908ae 0x6ac29840b98002 0x11242308cd719ba) (w 0xbfc06b8b4d1496 0x6ae30680b9036a 0x234443e84db111d 0x37c41a4821c88af))) (q (q (w 0x2e946ab82fa843b 0x31d410e8457051a 0x111c38485a319ba 0xbfc29d80d70356) (w 0xf645258b4d153a 0x1b40e380b9036a 0x183404680070012 0x6ae1de858c8173)) (q (w 0x1064156831d1b5d 0x1b466e839d05f6 0x96423180070012 0x2e40d786a104aa) (w 0x2459e860d011a 0x316c0d58a4b0e4e 0x1834045808d0d42 0xbe2045c0b9035e))))) (q (q (q (q (w 0x346429541ab9aae 0x62c43b88b51112 0x283401d83cb0356 0x118c04580f3007e) (w 0x23405c81af0d42 0x128c332408b8c1a 0x354205cc10902ae 0xfc05c84d709aa)) (q (w 0x3400381710c1a 0xfe04580f305fa 0x2a42068c031ad1 0x111c2698c8506f2) (w 0x34003845f0542 0x2a6017852d011a 0x2e6269863d1775 0x2e4230832100e1))) (q (q (w 0xab4017808d0152 0x6c5458a811b06 0x8d4306804b1afe 0x227a054c03f0116) (w 0x6d400d40b9847a 0x3832054c08b0152 0x6ae1e383c11aa2 0x32c70684b50bc1)) (q (w 0x21dc44487651486 0x62c29c853f0312 0xfc04582350152 0xfc0d7801a807f) (w 0x2654005403f8116 0x6bc003803f1902 0x24c02583310126 0x22c5a282fa8117)))) (q (q (q (w 0x2a7412240a9835e 0x29c22385a319c2 0x954538804b0532 0x6bc54081830126) (w 0x87462d8164843b 0x6bc4da8c810096 0xfc003808b0126 0x22e0d78e270152)) (q (w 0xcca054cdd9103d 0x1f9444a821d8242 0x1244396423595de 0x8d441088170f42) (w 0xa6c2fb82590642 0x9160458000846b 0x2292146cdcd029d 0xa8640f889f1b0a))) (q (q (w 0xa346e685331039 0xa3640f8acf0a32 0xab601f8245004e 0x361409b88e90a0d) (w 0xbe6257848504c6 0xc860cc8a1f0ed5 0x147428c845105f1 0x2a5217cc2630836)) (q (w 0x13042c98be311f6 0x193401384b50586 0x1c429e8d908663 0xca40058a950e02) (w 0xb7c65d81e103d2 0x6a40178bbb047e 0xd7406b82ff031e 0x246c17c844909d6)))))) (q (q (q (q (q (w 0x28bc198851d0a32 0x36146f882631a36 0x71c013804b0642 0x1c4032888480e3) (w 0x1c004806d0356 0xab4122808b007e 0x1c62bb8a4a80cb 0xf0c2068c4d088d)) (q (w 0x31d42be8e2909b2 0x346c1ec8007036a 0x30042f441ab9496 0x111c22481ab113e) (w 0x13640e383c3081a 0x15f47148e4f1a36 0x1b401f8a4b0ac2 0x31d4003800900e2))) (q (q (w 0x19920d5c3d9036a 0x2a740da82fb0c16 0xc8401341ab8356 0x7a413185e883d3) (w 0x121c06b89b083d3 0x8fe3268703029e 0x8fc6818af90e1d 0x105c46f870b0dae)) (q (w 0x2bbc2f2834d0b5a 0xe741a482d1055a 0x15f400682631be2 0x14bc2c7851f0a76) (w 0x22c0e381e9153a 0x1b40da81ab048a 0x158401f80070012 0x91419080711496)))) (q (q (q (w 0x1c6038803f004e 0x14146b983f10469 0x1c004806d0096 0xfc122808b038e) (w 0x32520d5ca2f0562 0x2c0d081ab0b9a 0x6865178d730562 0x6ae44a87ab0ee1)) (q (w 0x4841ac41b595de 0xd44624832f046e 0x6d614681ab036a 0x2874162806313b2) (w 0x2403681a90342 0x71c01f8027000e 0x28bc14d82450116 0x6a65408d1b088e))) (q (q (w 0x1b450e86d50369 0xfc01380070012 0xa6c122808b038e 0x3bc0d041b5945e) (w 0x346c22381a9036a 0x3be122804b1502 0x130416189f10e41 0x2bba0d0c027159e)) (q (w 0x68440f88a51802 0x118402584b5068a 0xd241fe88a48343 0x4dc1cd8aef0f0e) (w 0x147422e881f1802 0x91467e81c70342 0x112401f806d0116 0x34004800701de))))) (q (q (q (q (w 0x210a032c07100ca 0x1b641c872f1236 0x182038c0071ae1 0xae451086bf0186) (w 0x3be2058a2c8117 0x4de00380911b69 0x66c0038bd719d1 0x334c4b282210416)) (q (w 0x9420d0c96304fe 0x6a60d781f304ea 0x2bbc28d85df0155 0x6d60c18a008157) (w 0x285a0f4c4bf07b9 0x122433a4235897e 0x279c36e86270cb6 0x8de2f2856f072e))) (q (q (w 0xc5c18d86550f75 0x14542ed810e847f 0x279c0ae877c848b 0x1e2456085db0cee) (w 0xa360e885d90ee6 0x19dc2f382d118a9 0x2abc1658542855b 0xa3415685af0b6e)) (q (w 0x7442b78e251c26 0x1dcc3c488f70cae 0x19f427d861d0efe 0x12c71c8778851b) (w 0xab43be85b7058b 0x144c712823f15fa 0x1dcc3c4828d099a 0xa3627d861d0efe)))) (q (q (q (w 0x15d41ab82c50ef9 0x19ac3b987890ef6 0xb165128794855b 0x26cc17880b108f1) (w 0x1a7402582cd0ef2 0x27ec4f382170efa 0x15c405b85231d36 0x1bfc37686591ad6)) (q (w 0x144c7128e1312a6 0xa3416284bf099a 0x1e244f684fb09fe 0x1874335877f0ee6) (w 0x150a058c7870f2a 0x35ac2b88aaf059a 0x2de2db861d0cb2 0xb44156832306c9))) (q (q (w 0x1b6c36880b7047e 0x43c2db85b50dba 0x1dfc3b98789137e 0x1324266861d15fe) (w 0x2de05887870f2a 0x2c405b82450cad 0x2c63ca861d0f0e 0x308a05bcca90b4d)) (q (w 0x3572087c9e51aaa 0x226a11fc2bf1786 0x7fc4bb421b8436 0xa3615886be848b) (w 0x682156c39f1a85 0x356c63641a18aee 0x345c1568962857f 0x1e43248018858b))))))) (q (q (q (q (q (q (w 0x12c0ac82c519e2 0x258a165c66b057e 0xb2e165815f06de 0x28c2fb85ad0cf5) (w 0x258c1a482ad19e2 0xafc165815b133a 0x228a051cd170cd6 0xafe40187611b52)) (q (w 0x54c0a7807d17c9 0xb36048871a8597 0x80405b8d9119d9 0xbe61828178816f) (w 0xe62190cce510fd 0x140c5348673026a 0xcc61ad88a08653 0x80464f814316b1))) (q (q (w 0xe6c42243578096 0x69c13d819286bb 0x9fc05141938af6 0xd401889068147) (w 0xef64c6810686cb 0x41c12c827f06b9 0xf066ee840886bb 0x2c141e2c3c50bed)) (q (w 0x6040eb8cb4878f 0xd6e1ad884487e3 0xbf44078a5110fd 0xccc14d814f01ae) (w 0x1464609887e87fb 0xff441544099142 0x3b4705880e87fb 0x7cc0a780d710fe)))) (q (q (q (w 0x41c45a81e107fa 0xcc40958a6e88af 0x23440d787450dfa 0x21142318c891b66) (w 0x382c1578bcb04ae 0x203c03c804b1b62 0x53c06b80ed02a2 0x115c4508107116a)) (q (w 0x10ec17e445d90fe 0xc94468443b916a 0x12c157835b0876 0x236440789e3010a) (w 0x1e4c275807900a6 0x35c07680e701d6 0x2944fc89050db2 0xff443f8891029e))) (q (q (w 0x1f2c22b845d1056 0x8cc45a88b310ca 0x2242157c8a1020e 0x39141adc7930226) (w 0x63c26343fd855e 0x1e4028807d04aa 0x96c083886502a6 0xef4429425b855e)) (q (w 0x96c4078997124e 0xff408388670646 0x20ac090889084b7 0x96e157825b077b) (w 0x199c46b84bf10fd 0x12d412c85e90ac2 0x22421fec8a10a3a 0x73c01e869f123a))))) (q (q (q (q (w 0x27c028807d07da 0x33c0a5806f013a 0x21140658793073a 0x9ec3a283490266) (w 0x2344140835d04fe 0x147428d84eb07fa 0x42c08388650f96 0x96c12c80fd055e)) (q (w 0x1f434d403d9142 0x46c08f80ad124a 0x1d14226889110fe 0xabc45988650f96) (w 0x2c7c3c9406f9142 0xe6c57783631056 0x21fc25f88d71896 0x9e4065840911b2))) (q (q (w 0x12d4289806f012e 0x964157810b020e 0x1be01e88a104b6 0x2114625827f1831) (w 0x248456a409d820e 0x13c4065882b11b2 0x2344448827b0242 0x1e4c0ab874508aa)) (q (w 0x13ac04e839b0266 0x96401e806f0a32 0xabc085810704b6 0xe4c0b2403d9142) (w 0x274190851c80df 0xf404b806f1142 0x20ac5b0879280df 0x1aea04bcaef06c6)))) (q (q (q (w 0x25c46c840909d6 0xd2418e880f11ae 0xe6c1ce8bf90196 0x1bc3a28c4b04f2) (w 0xabc085810704b2 0xd52037c03d0eda 0xa9c30486bb01d2 0x2fe418e880f11ae)) (q (w 0x60c0838867073a 0x370c25a849e812f 0x235a04ec8a10a32 0x102204fc6bb09a2) (w 0x25c1ca809f09d6 0xd24037803d0eda 0xe8442240979142 0x25e1a4806f012e))) (q (q (w 0x236204fc4f11121 0xf4450809700ba 0x132c20b8aaa80bb 0x370c33c867b07ca) (w 0x1db4432851b0a32 0x25e450809f1142 0x174164803d11b2 0x3a6132882a813f)) (q (w 0x211207ec375070e 0x1aec46b83a115ea 0x4cc275809c8267 0xabc02e809f01fa) (w 0x176037803d0eda 0x193a04ec4eb1399 0x3744958bf90616 0xe8442285cf101e)))))) (q (q (q (q (q (w 0xf43b6810710ce 0x27e02e80cb00de 0x219c2e78beb101d 0x1bc01e876d020e) (w 0x27c1a4805d0196 0xdc41c280e880bb 0xabc04f805d108a 0xa7418282f0813f)) (q (w 0x27c46c882b012e 0xf601e876d01ba 0xd2401e836f06b5 0xe84025880f055e) (w 0x174422403d80de 0x11c415403d807a 0x22d408981210f26 0xabc1138891020e))) (q (q (w 0xef2023c03d0302 0x11c083803d18be 0x236202ec2af10ce 0x1d144158aef0662) (w 0x9cc46888450686 0x96413a8271043e 0x42c01e804700ba 0x16aa01ec107055e)) (q (w 0x2d7a023c2530886 0xf0405e405d8362 0x25e2f789a080df 0xe6204fc1db0fad) (w 0xd5a065c14f064e 0xac417340dd86e2 0x3a6a074cd97054e 0xfc42fc40fd8c3a)))) (q (q (q (w 0x4ce1a88b34820f 0x254a0a5cc750079 0x326a0b2c4ed09de 0x9c41b486c30c72) (w 0xdc465e827f04ee 0x111c5d58466839f 0x8042c2824b0aaa 0x3742ce852d0d16)) (q (w 0x80409f833f17be 0x27bc64c85c5177a 0x9f40e783711b72 0x29440b040dd84fe) (w 0xd0412482470216 0x37416f8d01147a 0xdc413f827706d2 0xdc41d0804b0032))) (q (q (w 0x3740f981ec81bb 0xe8206ec04b039e 0xe820b0c371043e 0x6041b88acb0526) (w 0x7b606e8000839f 0x6541418d3d039d 0x58450880dd197a 0x39e4362416183da)) (q (w 0x5841b886311932 0x146415541cf973e 0x76c2758667096a 0x73c0b08369197a) (w 0x1c820e7c0630c7e 0xcec5c98dd3047a 0x37400c8dc1038e 0x32f414481ed8096))))) (q (q (q (q (w 0x5840e78b5706d2 0x1d1c39f8da8839f 0x12c0a9807f0e42 0x92e28c845280ff) (w 0x1ae414d89d909d6 0x79a12dc04b06e2 0x96a0f3c639056a 0x73c66e804b1b82)) (q (w 0x99661082be84b7 0x1fc141c2890741 0xa4e11e880080ff 0xda41b8807f0ea6) (w 0x3704132816104b6 0x640e780dd038e 0x38c406407f8096 0xb7c64c425b8ed6))) (q (q (w 0xa0a04ac09503fa 0x16840a141fd86e2 0x32f405380a1088e 0xda40f38371012a) (w 0x73c0fe858d07e6 0x2b2a050c0dd02c2 0x56c2c680a11756 0x1ae2050c1cf03fa)) (q (w 0x50e1b8868505be 0x12c58a859f166d 0x2540a18a6101ba 0x5840e7836903ce) (w 0x28403f837101ba 0x1fe0258dc103fa 0xdc403f828f0741 0x1d840718d3680ff)))) (q (q (q (w 0x403f81ec812b 0xdbc0af407f81ba 0x50e30c803c8143 0x216a0b0c5fd18c5) (w 0x11a425741cf9626 0x7b6499803c83cf 0x620fece790c5d 0x1a3c01e426594a2)) (q (w 0xa3e411803c8507 0x204214ec6130079 0x1e544408d7d0f9a 0x2c2a094c8930252) (w 0xd246538847148e 0xabe4e18bbc8557 0x1124533812b0971 0x111c30f8c11135a))) (q (q (w 0x166c2cb83ff0b5a 0x14841e581c51722 0x13415788cd19aa 0xe6c1688d8f0e36) (w 0x6bc462852d073a 0x95c4bb8259031e 0xc8c43588b704a6 0xf402588470466)) (q (w 0xcf20d7c2ab1222 0x24c38d8129056e 0x6be15581af0122 0xcfa0e2c2ab0685) (w 0x6bc40882ab0d4a 0xb3412b41af831e 0x71409481af14e2 0x9645698bde835f))))))))) (q (q (q (q (q (q (q (q (w 0x4a41288c9d108e 0x1594049871b1172 0x3b444041c593c6 0x63c1a3829b05ea) (w 0x278c049871b0252 0x7140d188110aca 0x220407681ae838b 0xd1c15b88110557)) (q (w 0x5f2094c1c50252 0x89c4f08e4b0126 0x21ac5c283431a6a 0x2202157c129038a) (w 0x6bc06b8d810c96 0x2b640e288b9044e 0xaaa15fc86b0252 0x355c40882ab838a))) (q (q (w 0xafc19f81c51172 0x4ac62c42cd855e 0x24440b8803d1822 0x35c40888811126) (w 0xb3411581af0556 0x42c0e282bf067e 0x21ac09482af15b2 0x3b45af88108253)) (q (w 0x9344408a4701ae 0x244049871b0252 0x28d44a0810e8257 0xc6c5718e3e821f) (w 0x20da0b8c397062e 0x20e441a877d063e 0x7166788666835f 0x10b434285d10d8d)))) (q (q (q (w 0x14e41d98d55084e 0xabe04780008557 0xafe13c827307a1 0xb36013808b0031) (w 0xb4627b85b50ce9 0x15a182c3731aa9 0x15e0e482a30606 0x172a0e4c9690079)) (q (w 0xac401e431f8a52 0xad615a803c8563 0xf2190c6350079 0x184401e43278c72) (w 0xcf630a803c8663 0xf21a3c5290079 0x17f429743559246 0xd6e305803c86af))) (q (q (w 0xf21aec60f0079 0x18dc01e43698c62 0xe5e2fe847e86e3 0xf215cc2b90079) (w 0xaf401e43bd8c66 0xaee15d803c857b 0x14b21e0c94d0079 0x2a9c01e43ed8bfa)) (q (w 0xff63cd803c87e7 0xf2204c7d10079 0x2dd401e44178f5a 0x10ee5d0803c884f) (w 0x2a92229cbd90079 0x2e6c01e44578bfa 0x11e62fe8c6088bb 0x2d2223fcd530079))))) (q (q (q (q (w 0x244401e44858bfa 0x1246595803c890f 0xf224fcc950079 0x383c01e44a39316) (w 0x131e6df803c8973 0xf2264cb830079 0x2ddc01e44cd958e 0x134e58d803c89a3)) (q (w 0xf2282ca9b0079 0x23ec01e45078d5a 0x14a635f803c8a2b 0xf2296ce790079) (w 0x307401e452f9caa 0x14e62cc803c8a67 0x1772174c2e90079 0x116c01e453b8bfa))) (q (q (w 0x150e4f9803c88b7 0x452039c5fd00e5 0x2a4c01e41158bfa 0x15be2c8803c8ad3) (w 0xf2033c0670079 0x282c01e45719bc6 0x164e5f7803c8b23 0x27222ccc62f0079)) (q (w 0xe8c01e459d8bfa 0x1686618803c8747 0xf22dacc1b0079 0x25b401e45b798ce) (w 0x172e3f6803c8b8b 0xf22e8cc770079 0x70c01e45db9452 0x1776691803c8387)))) (q (q (q (w 0xf2215c42b0079 0x18401e44f989f2 0x10de2fe843680c3 0xf22efc5fd0cd1) (w 0x17b401e453d8a7a 0x11d623a803c8bc3 0xf22f4c5fd0c8d 0x15fc01e44338866)) (q (w 0x15ae2b5803c8aff 0xf208cc1190079 0x153c01e42118422 0x1496292803c8a9f) (w 0xf22f6c6c70079 0x1b0c01e45ef8d82 0xa36146803c8c17 0x8ea306c6cd0079))) (q (q (w 0x17f41fb423b8bfa 0x10662fe841887ef 0x2872307c6bd0079 0x22c01e46118bfa) (w 0x14c62fe85308117 0x252074c0e90079 0x7f401e40958bfa 0x43e087803c83fb)) (q (w 0xf216bc2d70079 0xb3401e42ab8556 0xf618f803c859b 0x9ba18fc7f50e5d) (w 0xe7441c45fd8256 0x18566a388a28c27 0x4230cc39b00d9 0x2212313c27904e6)))))) (q (q (q (q (q (w 0x252413345738ae6 0x158c679462f81ae 0x185e22886168ac7 0x147428c834b09da) (w 0x1462276c39d0732 0x2c62318c81f14a6 0x15473f46338cbe 0x1a3408f81510c6b)) (q (w 0x147428c83df02ca 0x18de26d80e701d6 0x55231cc07f1025 0x1e7440280190c6e) (w 0x200440184b50ff6 0x191e14d833c8c7b 0x23a2325c3470bb9 0x1bc45de464f9b82))) (q (q (w 0x197e1a380b68cab 0x2efa334c66d0a35 0x19d428c84510ca6 0x7445da46538a36) (w 0x179432985e707ce 0x7461cd839d0836 0x194e40f8a530a35 0x11243298d03065d)) (q (w 0xc943e483490482 0x253c30942418d12 0x1a041e38259050a 0x1402309c85506d2) (w 0x1d1c056839b04d6 0x22dc3e78795108e 0x103c28c84bf10d2 0x15c2207c3c915ee)))) (q (q (q (w 0x14341738e430282 0xeb41dc859317f6 0x103a0a0c0f9001a 0xa1413a8b370af2) (w 0xf1c00c8259050e 0x83c1b886130282 0x3e4120868109d6 0xa6c29f832708e6)) (q (w 0xfd207cc14306d2 0x506416881f0322 0x1212120c51b1145 0xde40b042e78712) (w 0x21541e34161830e 0x146442a43c78b9a 0x6428c8094881f 0xcdc25a840f1682))) (q (q (w 0x127c19284eb0a16 0xe242e6818905ca 0x62173c2e7012b 0x1a2427588391b42) (w 0x103e17283890b9a 0x17ec224851b078d 0xc3432c8abd0ac2 0x186c34484eb081e)) (q (w 0xf1e2e683890d0a 0x102143c28714bd 0x98413583030d6a 0xa1c4188747134a) (w 0x1f3c42388cd118a 0x320c0e383c7116e 0x4c410782e50cd6 0x902020c5cd012a))))) (q (q (q (q (w 0x21ac04d89eb0892 0x1a2427585250312 0x1082098c3890b9a 0x2c142248259138a) (w 0xec407c424193d6 0xb9c34282e50766 0x26a07cc5cd0712 0x10409880f90482)) (q (w 0x13ac29280950312 0x17341c482e70d12 0x27140a3883e8083 0x72422c85f30ac2) (w 0x15842a4409b8a3e 0x23146eb84590be6 0x271c0e4851f0136 0x96413a8cb1038e))) (q (q (w 0x1042c7806f1d32 0x6240c0818705ca 0xe241738525012a 0x1432020c1950b9a) (w 0x2eac1e240958772 0x1a2434284a1012a 0x1041c182850b9a 0x20b440d86308083)) (q (w 0x1a9c30a8794812b 0x7d4725409b8a36 0x6040f9896481f3 0x6562758b308263) (w 0x1aea120c44b0a2d 0x24143d14261870e 0x2002135c0790f6a 0x316a142c7f7120a)))) (q (q (q (w 0x1712143c001055e 0x186c32342e78afa 0x11b424786008707 0xf1e1f38546878b) (w 0xf42207c4711751 0x16340e7442199e2 0xb439c41cf876e 0x1fe45778812805b)) (q (w 0x3a5c489825a88db 0x2b5c41c425b85e2 0x11ce314830b08e2 0xcaa242c5111145) (w 0xcae564836115fe 0x2122250c68b1ad9 0x309a280c57513fa 0xc340f4450b8b5e))) (q (q (w 0x143627589f883d3 0x250c3ea84f11111 0x6240c284eb1132 0x1ba444c41858316) (w 0x5c07a4185830a 0x33742574189801a 0x3d4032803f004e 0x62e061846901ae)) (q (w 0x3cc0bb8bed0a51 0x30c1d883970316 0x51409e8bb28317 0xac414682e30e4e) (w 0x3a42c58bf70022 0x12c4d1816311f2 0x14a209ec185077e 0xa9c0a2c2f70e4e))))))) (q (q (q (q (q (q (w 0x4f40538ce9139e 0x12645e684470cca 0x30c1cb847d092e 0x62c72c80010122) (w 0x25dc0a28256827b 0x24409e840b00d6 0xe5c0c58e590002 0x914000413d8186)) (q (w 0x12ca0c5c027028b 0x2240c584690796 0x22623e83bf12e6 0x6c471b835d1b2d) (w 0x71a0c5c001088a 0x6140c580e90e66 0x51622281448317 0x2240a286650315))) (q (q (w 0xe5c1df849712e6 0x3d406b8bcd08fa 0x22609e80c3006e 0xf2c23484b31271) (w 0x30c09e80370112 0x343446d408981ae 0x14042ba8814827b 0x62e25f84ae828b)) (q (w 0x1d4204823f0b71 0xd9410f85a3025e 0x10340008ca514e2 0x1c07b80d70dde) (w 0x3ec0188037006a 0xf0c1cb8c7f0112 0x280a03ac0c308fa 0xc42238d0b0cca)))) (q (q (q (w 0x61401b80350296 0x52e0c588ea825f 0x20e44528aef103d 0x4bc2f886610296) (w 0x3294538825904fe 0x41b2803501ae 0xefc07b801908d2 0x125c03a89d1179a)) (q (w 0x3ec1cb8c7f08fa 0x172a097c0890186 0x32c42ae814b8e4e 0x29c4727827b0be2) (w 0x10342238001194a 0xc401b8035000e 0x3dc03a812f030a 0xf0c1cb808901f6))) (q (q (w 0xa1a03ac0c308fa 0x52c727412f806a 0x368439e414b800e 0xa6c4ec8157133a) (w 0x111a0c5c4270812 0xafc0c585a3014e 0x207a053c1850002 0xd94053818b9bf6)) (q (w 0x109c2c6855d0296 0x32942a68a71057e 0xefc03a812f0002 0x2f3463f847d072e) (w 0x3dc01a80370062 0x30c06b80fb0032 0x254a018c1850112 0x1ecc443881d0596))))) (q (q (q (q (w 0x1c3c27884ff109e 0x53c28e848911c2 0xc3406540378a36 0x2260ab85b880eb) (w 0xf22053c3c308f9 0x61448140c3830a 0x560c280148197 0x2a008c1850021)) (q (w 0x61458c400b830a 0x3ee0c28b4081ef 0x1162097c18515ed 0x6144ff414b830a) (w 0x9160c28c56847f 0x350a143c1851b05 0x6146cc42cb830a 0xbde0c286f685c7))) (q (q (w 0x26da1aec1851b01 0x6143864397830a 0xf260c2885c8787 0x15c20fcc18503f1) (w 0x6146f94459830a 0x12260c28e8688fb 0xe8a1e8c18507a1 0x61422f43a3830a)) (q (w 0x125e0c2863a88bf 0x45a121c1850485 0x6140bf4117830a 0x12660c289e482ff) (w 0xbaa215c1850855 0x61470542eb830a 0x145e0c285ec8a03 0xab2292c1850c19)))) (q (q (q (w 0x61475042ad830a 0xafe0c282be8a7f 0x3a2037c18500dd 0x61408740e9830a) (w 0x151e0c28626821f 0x10822b8c1850c65 0x147c6904185830a 0x182c0f082470b2e)) (q (w 0x9c465b8dc91136 0x228c44f825904ee 0x324415681a08843 0x21545cf8cd312c6) (w 0x22120d0c27f0096 0x324467783f10146 0x28e0d0827f114a 0x207c3c3811104c9))) (q (q (w 0x12c4018cbd070a 0x28c1108e3284cb 0x12c13f82651922 0xa8c14740a392c6) (w 0x9443e285510536 0x2294648881f0f0e 0x1046ad83810442 0x9fc0258803030e)) (q (w 0x10605189630342 0x15443e282a30539 0x1e1c08880db04a2 0x207c16d837d05c2) (w 0x324454182ad1b92 0x12c13f8803114a 0x10405189630692 0x28c40d38d0881b7)))))) (q (q (q (q (q (w 0x36c1bf8cbd1b92 0x9fc4b180a30082 0x22944ce89f68083 0xe8465e834906de) (w 0x28e44e8041113e 0x2e4474d861b1771 0x114c37c850b00b6 0x32dc2f288a30ace)) (q (w 0xc8c44b88a51bda 0x227c164889b0e4e 0xe7c6e4807f113a 0x356c051825904ee) (w 0x228a02dc0410466 0xd2415680fd199e 0x227c44e83570742 0x28e02088a500b6))) (q (q (w 0x17bc12a81a71b91 0x294452b810b00f2 0x21540518c510032 0x28e025880300b6) (w 0x9dc6e485db0841 0x9642f2856104e2 0x2c4425940db913e 0x295c028807d07c6)) (q (w 0xd5c00c80ed14a2 0x15841f3844f01b6 0x9f42f289fb0e72 0x225c3db80a304b2) (w 0x227444f804b1006 0x1046f688a500b6 0x29e400c404181ba 0x10440f804b1006)))) (q (q (q (w 0xe6c2478e188083 0x16e74d89f70732 0x402051c42b0e4d 0x36e20a80ff07d2) (w 0x3762d5855504ad 0x3f642580ed0965 0x15ec5ed8d4b17a5 0x40616584a081ff)) (q (w 0x6861d483a70dbd 0x3f61d483a501f9 0x321437584991a41 0x197c100852d09a6) (w 0x170c0f14265868e 0x9c613d825483c7 0x205a13ec43b082d 0x2e041c841a18342))) (q (q (w 0x12cc06b8060855b 0x3f43fd83a9074a 0x18642781a11096 0x9741d184411901) (w 0x14bc73385050b2a 0x181a0d0c1b1068e 0x18603083a90756 0xbf2001c0d70005)) (q (w 0x1fec00180610536 0x10c40a9400381fa 0x15a40964061873a 0xb2e1b98cf681fb) (w 0xb6e3028e0509b5 0x1162138c1a704e1 0x1a441442e1860a 0x5841ba82f6860b))))) (q (q (q (q (w 0x16fc73e806f1982 0xdf632080c282c3 0x8140fd828702e5 0x241c13781bc840b) (w 0x32245c283d0850f 0x62a1c0c20104de 0x94c0dc418b8a32 0x1dc6d181810446)) (q (w 0x11c0fb824480ef 0x6e62978347007a 0x72a111c1810905 0xe3426381db0b9e) (w 0x60c1a4804b106e 0xda0e5c8510302 0x11541cfc51d097a 0xe961c2815b0e6e))) (q (q (w 0x71c03c8cf10cc5 0xe346f8815306d2 0x28fc3c283a5106e 0xd2419181cb04ce) (w 0x72e43881810306 0x71c0478cf1098d 0x207403f88371be2 0x1cdc34383490396)) (q (w 0x147428c845509d6 0x145425a888506d2 0x16c403c86aa8397 0x199c1e081db19e2) (w 0xe3643888510302 0xe641cd83030c2d 0x20dc3508bb51002 0x345427d815b011e)))) (q (q (q (w 0x147428c878508a2 0x7041c684b514d2 0x72c44a88870f66 0xf5c257438d8006) (w 0x2040418519074b 0x37c50f84510896 0x1d7c18883590982 0x1ecc1c681c70002)) (q (w 0x22140e58871110e 0x269c3148da68103 0x2072041c75f1002 0x66c12c847f15de) (w 0x60404184c7112a 0xd4c41b858310e2 0x1f8c4288081111e 0xef46a840838002))) (q (q (w 0x2d9473d81d307aa 0x14720e5c5830bf2 0x2214000838d9602 0x21c404181cb0892) (w 0xe32041c081111e 0x1124214888506ce 0x20c13d84130bea 0x2144040888f0b06)) (q (w 0x272c39c408190e2 0x76c05183f08107 0x131c26a85b7082e 0x93a051c51506d2) (w 0xd2442a88a50ade 0x146468a88d48397 0x1b72127c51d14e6 0x2bfc532810509ea)))))))) (q (q (q (q (q (q (w 0x200c6f689e705a2 0x225c452889f113a 0x1864036824f0f6e 0x23a440f41058006) (w 0x125424880d7049e 0x70439382cd020a 0x12d40e982590102 0x76c331861b0cce)) (q (w 0x93c5328802871b 0xf2c6cb8019096a 0xe346678b2106b6 0x9e40ed86670cc6) (w 0xe36040827b04ee 0x34e0d380d31641 0x68c17d82b902fd 0x1ff20bfc1810306))) (q (q (w 0x15b440943a794ae 0x186c1a48a571006 0x5ec14e856908ba 0x4121d3c3a706aa) (w 0x186c127806d0106 0xb343338663096a 0x1e41d3406d8e4e 0x33c41f88ce915f6)) (q (w 0x2040e0806d03ae 0x34c3938cd3059a 0x3502036c38d02fe 0x117c1ed80fb084a) (w 0x20e26b84d5011e 0x20c42a8a7310dd 0x23c6788667096a 0x406980430a9a)))) (q (q (q (w 0x23e03c81c48087 0x5641278649096a 0x5fc021806d0082 0x334c0698727059a) (w 0x404080a3071a 0x60c0ac89b88087 0x39440f406d8302 0x20e439c88a5113e)) (q (w 0x1b4069c24f0147 0x164c25a80830336 0x131c0ea81a3034a 0x33c412a826f0cce) (w 0x10c29780810302 0xab4307406d8002 0x60c3458c9f0942 0x20642e740838302))) (q (q (w 0x9c52b89050fee 0x1922041c0810106 0x20c025801902b2 0x24c03c80430102) (w 0x403684430122 0x4bc6dd86308107 0x257c2d0859f0d06 0x135426b85b704a2)) (q (w 0x14541b48543096a 0x1e421e84130106 0x4021852f00da 0x183c156833e80db) (w 0x2dc049809106b6 0x34c345826f0402 0x16643338663096a 0x9ec13b827903b6))))) (q (q (q (q (w 0x4021852f00da 0x10e04081810306 0x1b606b82ff1b81 0x26641a983bb09b1) (w 0x3752041c28b16ca 0x12c0af836f11d2 0x23421f803a820b 0xcd415e81750b52)) (q (w 0x56c63c838f04be 0xe8402581810306 0x3704082403b9202 0x2eec19e81dd0076) (w 0x204249849d0cc6 0x2404292804b0742 0x20c68381810bae 0x1dc022403b8086))) (q (q (w 0x1c6e0810502b6 0xfec0ef81bf058e 0x149401d84d907f2 0x60468385d71202) (w 0x10c041804b0102 0x1e5a01dc3a10466 0x53c08989890ada 0x204082834902b6)) (q (w 0x199430d8dc10086 0x10c02583a10076 0x3704127833a8077 0x76c144804599f2) (w 0x20c02580810076 0xa6c315403b8086 0x18c426c849303da 0xe1425a85870692)))) (q (q (q (w 0x131c02f81fd197a 0x20401d851506d2 0x94201dc0430106 0x18c0e386830b3e) (w 0x116c296854303fa 0x125a02fc08306d2 0x93c40f4077948e 0x278c22185a8811b)) (q (w 0x175c0468d4503c2 0x75c1e08cf91a0e 0xe3c0ad8dc100ee 0x20c04081810306) (w 0x17c0e38d670692 0x17e025803b0086 0x17c137836f13ad 0x10c01d81c71ace))) (q (q (w 0x262457885188077 0x267402fc14f0226 0x12c040815b1b82 0x10c0af40778086) (w 0x76c022408d80ee 0x71c046836f0742 0x10c041804b0102 0x2846b3404580ee)) (q (w 0x1160218077008a 0x9dc1f88cf9049d 0xb203bc0830082 0x93c188836108aa) (w 0x227c46e80a8805b 0x6403b81c7005a 0x1141f580830096 0x10c04081810306)))))) (q (q (q (q (q (w 0x18c42c402d8076 0xb428a83691a0e 0xb602180830076 0x10c22d83ef098d) (w 0x11621d85a08077 0x1de1cc825b0ff1 0x20e41f81470ff1 0x37c43b5830b0839)) (q (w 0x60c00c80770106 0x1daa03bc5610302 0x39b40138df10172 0x9441fe80770972) (w 0xd2414d84c70a86 0x284c28381ed0b3e 0x2041df849b0926 0x1664022851f005a))) (q (q (w 0x341c01d80f70a4a 0x14541b485b70086 0x13641fc84c68077 0xee02185150076) (w 0x1de3b080e305e1 0x202041c4b51c0d 0xa6c478408d96de 0x38c17884810143)) (q (w 0x23441c87610616 0x10c01d802d0106 0x2292041c0190102 0x20400c8083083e) (w 0x202041c03b0086 0x10c3b888a5047a 0xa82046c03b1106 0x13644cc80a994e6)))) (q (q (q (w 0x198c0e383bd1cda 0x125417f81d70346 0xb415c82bb01ea 0x20404684b50076) (w 0x2e604180650086 0xd242b681d90735 0x186c73680a90682 0x198c0e3819b017e)) (q (w 0x74c0d1818905d6 0x2e417d82fd03ae 0xb4040818100ca 0x20c04684b50076) (w 0x39b2041c0431a0e 0x8bc43740a98152 0x71a05cc75b10aa 0x2bbc56740a98152))) (q (q (w 0x2a41b082630542 0x20ba054c1c71cda 0x2e42e780a90356 0xf040ed8491004e) (w 0x2040c08b650cce 0x20c01d802d0086 0x22ec3e984ec8153 0xb0c18580031092)) (q (w 0x2124409882f11aa 0x2d2a05cc8a50ee2 0x200c41c881f0616 0x2e453980bf8ec2) (w 0x1d5c1a8856c81eb 0x2fc00c8acf0982 0x186c5b280b901ea 0x8bc00c40b98cca))))) (q (q (q (w 0x279c16880ac817f 0x1d5c3b585190ada 0x70405f87630e9a 0x13c400c86650c36) (w 0x20c0548b650006 0x2040468043005a 0xc2c0508076811b 0x2343b088031072)) (q (w 0x20c05480190172 0x204021802d0076 0x4f41ee8848805b 0x12fc152403b914a) (w 0xc341af40439072 0x17f410c80190086 0xc3401d88d48087 0x12fc1528a731c0e))) (q (q (w 0x2c0c0e5403b8032 0x16441cc839d031e 0x253c44f889b11ce 0xb401d88031072) (w 0x16bc1f28bc080ef 0x23344698a5b14e6 0x22dc46d88a3090a 0xc016804300ee)) (q (w 0x95412c81d08087 0x211c09588d30b5e 0x1f3c46d88a3119a 0xea03bc003116e) (w 0x147c740403b805a 0x69c5ed81e10b2e 0x41c89d1bda 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1425561),(1,67),(2,1338782651207984607975840436797446),(5,98967590600839),(7,8117544776917985763467),(8,98967590600843),(10,98967590600851),(12,1491030),(13,136901748514982),(14,2028458857761755621914343507148810),(18,30225580753343826241011726),(19,1523798),(20,517972787932512298),(21,7084234324780115484736),(22,16711491698),(24,1728663),(27,76169189473088735984287766),(29,5111761489374232646886554696687707),(30,1121525515335147634),(31,12550856839),(32,128655813894240),(33,41875550215040179807890133311286034523),(34,1139547610090774642),(35,1058470169058599082),(37,1581239),(39,128107668996248),(43,19109802622433807865576990167013924910),(45,2535598340524442599377112110956578),(46,8523238035801190350995),(47,702645110928269334),(48,788221198617477142),(49,136905574031512),(50,16711606407),(51,58639839069354975934070898),(52,1080966727188471920),(54,11141316631),(55,1139543212648005808),(56,1053944579668435079),(57,1022419382276792435),(58,544971292999606294),(59,41875712499088503712557042728644313202),(63,16980123835),(64,136900539990106),(65,623994323983125191078402400352),(66,163421989087055435124835434502),(67,842269349196734603),(68,102264850227222),(69,124257364795506),(71,1121515066216488975),(74,136351925370938),(75,1135037412252459180),(76,3288653839),(77,1116978476005122128),(78,9334597487985141751864),(79,127006882013353),(81,9298239982625782628448),(82,30226724568579882954801181),(83,14161649810),(84,136901479964786),(85,4612194978517769265211),(86,123314123386405015691821122),(88,9150287690829002579996),(89,6715132805171774930966),(91,9298240006267967332527),(94,1139543212648169648),(96,7158142941150007386246),(97,116561924391106),(98,846779545692635279),(100,14161469587),(101,9150666051479267770566),(104,100609340956698),(105,76171181937670411292205144),(106,9150666003641854017623),(108,4612231007314721300560),(109,1115163859590176738422176077877609126202261510),(110,71032915207958055708082318),(114,563012080190840849),(116,1085494516071653490),(119,129758144094347),(124,96768768712843),(125,1121515617918664857),(126,1017899288095703154),(127,8892389116445841547433),(128,8670839012187721556136),(129,136904701403248),(131,72846414644858892733243561),(134,15089733908563463725062),(135,75264524642104469267742834),(138,837770147750289523),(139,869297544232296616),(140,1116999922858025074),(142,16617195864489124568339110882378334214),(145,122407096840672632358789126),(146,9298280512273448853643),(147,282270278373146871828672757766),(148,1116995523670524024),(149,1116995523670302840),(151,1139532215182966941),(152,8486344547104082747565),(153,9187451394952520015931),(154,136128234695661932878741025752085136908314),(155,1035930730847658123),(156,824194469896364058),(157,864754356279836694),(158,138555109113945),(160,74960485203600907333984314),(161,124258908258418),(162,1135012671697158205),(164,1058470169796796589),(165,132505379938498),(170,819718360006320198),(176,76473450479741741879918707),(178,117269494288334069109948482),(179,80273610948643),(180,1819518574713471015),(181,262473513392659557448776220682),(183,7718191139),(184,20771641885501191343579552201893609506),(185,873792345753075846),(186,873796743799586950),(187,124804368777350),(188,14905419600110310195234),(189,873791246241448070),(190,873793445264703622),(194,1049437680969285774),(197,102260756119574),(198,107214464712872),(200,9150449853955188408377),(201,1085494518957334697),(202,1085497267400867937),(203,1058442131310518414),(204,131953878499355),(207,128656485195914),(208,75264303281159090401042546),(212,8892172917275381571719),(214,8855279414832968810608),(215,12886179904),(218,1080969475833340048),(219,819750800968704134),(220,9187537021625194373234),(221,132506990280847),(222,1035927981128999046),(225,9003006506854553919602),(227,1425454),(228,1062978720179241074),(231,1117024662070820966),(241,1085496716369977517),(242,111613115228333),(243,116004383023126),(244,4464621025927757307959),(247,14942159963120948363279),(248,8486524694388450672815),(252,9334894775043940892811),(258,71031550081333810429223058),(259,837765199746654346),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(264,9334926302441362399346),(265,98967590600794),(266,129206173704365),(269,1035911484024758359),(270,50031738896426),(273,8671005642625155195053),(276,1121515062189375570),(280,4464634545523806445655),(282,4464621029226963460152),(283,1393961290351289868872409633434296028668166178),(284,66524815892497),(285,8634112118189758013490),(286,53332421566489),(287,121510599155912),(288,508960090381549645),(289,9335174030111171772610),(290,810744701695393960),(293,9150404799261177479218),(295,9298239956231530438744),(302,129207784300683),(304,1139547609687826589),(306,8855495628299160641650),(307,12214550551),(308,50031738937369),(309,837749804637438086),(310,1139543212648169641),(311,1058448728514699406),(312,1085494515534733454),(318,134155586969714),(321,9003029023752843591794),(322,102266795638798),(323,71032878246906568029356166),(326,1017914133247574130),(327,9298276030114096889970),(328,824242854582894678),(329,819708464334290969),(330,1139539910891774108),(331,1139540460714565787),(334,134155586650226),(335,9335174029561348718773),(338,1135012665723912256),(339,127005875372207),(340,282280554095039643588122443794),(341,626472924513706957667174776946),(343,10268844175),(344,100617462112370),(345,544999332492271641),(346,102816485367922),(348,102816619585650),(349,100617327632498),(350,102816350888050),(351,810745251450986638),(352,1139543212648267893),(353,1134990677303369817),(354,8892199941072236175528),(357,842272646657949843),(358,15167537238),(361,1116992773347090489),(363,100617461874802),(365,75259875432023019672190998),(366,130304208887976),(368,562081301574764766021884788850),(369,1040434330542112918),(371,9335174024612338540658),(372,9335133493863080435826),(375,9297996736012726501434),(379,1062978716756705448),(380,1000285776991254174422194733081),(386,1080964527627829306),(399,9150449851753615007760),(400,136905640812658),(402,1139543211641249949),(403,139104664068210),(404,20771215915279992976898767254022496282),(405,76171182126802902065053785),(406,9150639008438073245744),(408,134155586912370),(411,139104932995288),(412,1098999267974938720),(414,134154512908402),(418,1139547611097399488),(419,129208120270962),(423,6752210945300486381594),(426,7158178972145177116786),(427,15705333875),(428,10201284622),(429,134705409581170),(430,842273747176325270),(432,131951596798041),(434,1058448728514551943),(435,9187564028380759531673),(436,139104933027954),(438,1040432130981363771),(440,139104664330354),(446,9187582042779671871669),(448,1058448728514576526),(449,115456573587507),(453,9150670557827942711496),(459,842272097908883612),(463,76169189473088736454115350),(465,98967590600818),(466,136128400828893854692802060166774313271302),(474,1053968764360220768),(478,136905641074802),(481,98967590625448),(482,517967839459205205),(483,463924643528056905),(484,100617394946216),(488,810744151738220686),(489,1468229558448218118),(491,2028471242300489109506482273075206),(493,69520909383212929630978182),(494,4464621025927824416824),(497,2332724718724998253256490438705158),(502,15436898419),(505,1121511768218574962),(506,544999333096513592),(507,942181),(514,1486246156249423882),(515,1103445137201782871),(516,124259109585010),(518,128656552321162),(519,98531697509146426612572232),(524,1116976278525599832),(525,62128917159984),(531,136903694655602),(534,9335151504415446753448),(535,9150404801460536311895),(537,1139531664957284466),(539,8634112117639264075814),(555,76171514195260711850270835),(556,6936818041063652671602),(558,846779544618819698),(561,842269349196734606),(562,128104312660038),(566,9298023804337587142704),(567,127005338452103),(569,58034047669662397818658841),(570,76471716269595242729095282),(572,9335169523209788039283),(573,100062001291290),(574,842272097640358027),(576,102266796441696),(578,138555109081181),(579,846779546565165170),(580,72846451475293346767110286),(582,1058448728716075162),(584,102816619479154),(588,98967590600871),(591,1139547610761625714),(593,138555109695602),(598,8633913992245639692430),(604,1098993770350174322),(609,1116998272919207993),(611,139104932921458),(612,1121511768487010418),(614,53801811172330366824841242),(616,8670816494190054449266),(621,517963990832963606),(636,53801811172329814988398618),(638,9150666030035837517872),(640,842273747377684630),(645,4612203994514123972650),(646,995348850070446139),(647,684615869347332120),(648,1135043453593067613),(650,139104932790386),(651,9335174019113975038066),(657,194620672491619),(659,1135043461982658740),(660,124256760512626),(661,517963990832963654),(664,63227824832534),(665,1017914133046304882),(666,127005405601927),(668,1058472919582482546),(669,1139543209829310579),(670,1139547609687761010),(671,1121523864255873177),(675,810745251450986635),(678,96218610016391),(679,842273747377660018),(681,2515318406800869481699318296150082),(683,132506990543017),(684,70730536107033769406750889),(689,4464630041924447559718),(690,96218677321867),(693,9002880405514828873842),(695,58639839069350577887559794),(696,626472924403062540166361645250),(697,136345482371159),(703,1139531664151781490),(706,7158142941151282643090),(708,1080992019110232232),(710,1117024664621220008),(713,107214867447922),(714,1058470170803470504),(718,1121528811319795827),(720,1139547610090733682),(722,7158160958848662446218),(730,1139547610090717298),(731,16376160370),(732,12483526678),(733,8892204445222357557421),(734,1035927976699158551),(739,12482699287),(740,1058458625931321514),(741,124257364779122),(744,1058473471284396146),(745,74962256289195864613126192),(746,1135037413930401964),(750,134155587002482),(751,8855491124144945102898),(752,9335151511560057692274),(756,6899902032168512184435),(772,139104932790453),(775,581890458266250536891381235826),(776,1103484175300837491),(779,18777373921608059924054163248659177506),(783,7158183480145871257746),(784,752164366870970471),(785,563012082338586641),(786,12483526683),(788,864774697379110967),(790,13724936101522781667380),(791,1040429382202245143),(794,4243161012349788348427),(795,2332724721747608004249687077437474),(796,869297544634531894),(798,119309226369078),(801,102266795638811),(802,76473450479738993033724076),(804,819740900196016142),(805,1099007517198622834),(807,100065759420475),(810,581888342461598778251086610486),(820,563014282167197776),(823,56826413126651923451830359),(837,129205704024239),(838,14351864145614343323654),(840,14499438098204019736582),(841,8634112156672665083962),(842,14315123789751604543522),(843,2312442300355490579888528234397714),(844,8634112154473641828406),(845,15089733908562725388294),(846,15089887040847405711394),(849,837768498281513018),(851,66526963753040),(852,111060204527687),(855,8486322025807008301209),(856,3187043),(857,3187015),(868,138550948364302),(869,98410049232918),(871,4243233078744281964594),(873,80273610948709),(876,563003285842878523),(877,14942313105852063088706),(878,15052993570294320398402),(881,252561531298705554139634548742),(882,3187019),(883,32039338462675541940101126),(889,119302850756663),(893,1035908187906162790),(899,1139531664017686696),(903,138550948364315),(905,702641815480746012),(907,522480784801194034),(909,1116972981198831736),(910,1053922586415644778),(913,702640713217318928),(915,15705358563),(935,684627416971264024),(936,1058472369826644083),(972,819740900531593303),(975,819735405792378934),(977,837749804301860922),(978,1139539910891774106),(981,50033618018329),(984,98967590600790),(986,80273610948698),(988,80273610948704),(992,9335151511563211866289),(998,50033617985565),(1002,1135006073687965820),(1005,102266796474458),(1013,9150665977802995195921),(1018,9150404794861318774800),(1065,873798942822842502),(1136,1134986277444886544),(1139,1117019159009239136),(1140,6107389974),(1141,136351925075990),(1144,6899883972134162595865),(1145,102261024579611),(1147,544999334170386520),(1148,1085468127255666827),(1150,27203930336646697224339496),(1152,15839617219),(1154,6107389966),(1155,1058448728514674830),(1156,873798944970449034),(1158,100617059221639),(1159,100617059246215),(1162,1080949679992873053),(1163,50033618018359),(1164,12282380311),(1165,62128917250065),(1170,15089828501748159987722),(1173,3691192334),(1174,139104596893867),(1178,1139543212648317130),(1179,1139513522008596634),(1180,80273610948694),(1181,707150362641645626),(1182,1134987379708313724),(1186,1000285777286429109446454345762),(1188,1040432131183337622),(1189,136351656386614),(1191,1116998272918749241),(1193,14315123807345938333762),(1198,819751347100196950),(1199,1058448728581857446),(1200,1062978718233223343),(1201,132504104698031),(1202,8486322025807343861928),(1205,9298280537558256320614),(1208,1085494517078286505),(1212,1035891143059628115),(1215,842269348726947979),(1216,15503745190),(1220,10469769243),(1222,102816149790859),(1223,9150670557827942449320),(1227,102816619372691),(1230,16912711773),(1231,129206173802669),(1232,1135039063399211180),(1236,1103484724587069579),(1238,846779546028187787),(1242,8633913992245169733770),(1246,136905372786904),(1248,6272586602632224104499),(1251,1139543212648317098),(1257,1116999922856960055),(1258,517967838720778295),(1263,139104060407989),(1264,103915594293390),(1265,96218677321870),(1268,9334899240155627520048),(1276,436899747497435195),(1277,563012083009585200),(1291,544997684231733304),(1295,5838684185),(1297,100617461899411),(1299,563003285842837578),(1306,1121528813870252205),(1307,50583642390587),(1309,72846340898429289400500397),(1310,134702725243050),(1316,100616656593031),(1318,6107144214),(1320,5838921754),(1321,102265051127866),(1322,14026547288),(1323,5838921742),(1325,68725987041360),(1327,132506990280849),(1328,1269782),(1330,48384350666807),(1333,138548934877272),(1335,62128917282833),(1337,68725987041368),(1338,98414009008210),(1341,102266795982935),(1343,563016480385097815),(1346,1053948425945301008),(1347,16712106073),(1350,1080992019110232231),(1352,47832514355250),(1355,136904701575337),(1361,4612194984015662809105),(1364,16711065705),(1366,1237006),(1372,1058457525144404102),(1373,869297544366366874),(1374,11878801464),(1377,1085497266527543352),(1380,128653061865561),(1382,37783212025555049519997010),(1383,837753100084912186),(1384,1237018),(1389,12281339927),(1391,134697892724818),(1392,6107144206),(1394,563012083009781840),(1397,10402586679),(1399,68723839295536),(1400,702645111263797276),(1401,1139543212648267957),(1407,563013732679901276),(1411,102816485187731),(1412,819754099772031030),(1414,127005875314838),(1415,102815948316811),(1417,15571148995),(1423,9187451429043353919642),(1427,53332421484570),(1428,563012082808397901),(1430,75264340192686377555804327),(1431,13282196222757367775281),(1436,132506923581645),(1437,130304678666394),(1441,122407096840666035289022479),(1443,136905372664009),(1445,68723839295544),(1448,14564352155),(1450,1139544860908806325),(1451,1139547609687875765),(1454,842259452384034902),(1455,842273746773524627),(1457,1139539913106366621),(1458,136905372663977),(1460,7084346957107501006992),(1465,132506990280785),(1469,139104597278893),(1470,96768768680071),(1471,53332153073689),(1472,1022419930287661190),(1474,102816485294234),(1482,8670987639222433071242),(1483,139104932790485),(1484,62128917250121),(1491,134702725243034),(1493,14832705692),(1496,4317056072838673784854),(1501,1121530463741853863),(1503,20771621605574722358532351492748804162),(1507,72846451542859436610936974),(1509,1085463729074946190),(1510,14564352146),(1511,8486322025257252274310),(1513,1044962122311000233),(1518,9335137975471669878941),(1521,9335174016363987919017),(1523,9150670557827942441133),(1526,873796744135131270),(1529,127005875363990),(1530,7158124910807975280774),(1531,1085495065290580110),(1533,8523413684433464967302),(1537,139101979648157),(1541,4280162589091381600311),(1543,842259452384034912),(1555,517973337956999210),(1567,48384350765111),(1570,83569326612506),(1571,136903694917813),(1576,873804443132747949),(1580,517964540790104090),(1583,7158183480145401471149),(1590,9298244509318241452204),(1591,102816283992218),(1592,4243192539750297198647),(1597,69823804402924402805981206),(1601,9335169526511208620205),(1603,1139539913509036205),(1604,842269349196808334),(1606,1139543212648366256),(1607,9297978721614351261750),(1609,138548934877277),(1615,1058470170803527855),(1616,1135035756072149085),(1621,1085496717980590253),(1622,70729023424472431063023751),(1623,58829979664395),(1625,130303873360038),(1626,8633913992795529773222),(1634,1139544862318485692),(1637,7158178974346951868550),(1642,517972787932479526),(1643,1117024664621293736),(1645,10201538649),(1646,16644243545),(1647,1053948425945301020),(1648,1121515066753458342),(1649,1053925882802675799),(1655,623996742093032377854448730280),(1656,128104850071694),(1657,517972787999858726),(1664,1103511113872875695),(1674,9297807593624872656977),(1679,9187577558970112794774),(1684,100617462005907),(1685,1121523862846480534),(1689,136351924822074),(1690,1116991675178483832),(1693,85772310077578),(1708,626456299680560257235109888134),(1709,106115422871725),(1714,1085468127255675049),(1716,914334090999971996),(1734,842269349196906635),(1736,9298240006267967250602),(1739,127005875388591),(1743,8671010152272834715817),(1744,66526963794007),(1749,517946396499173398),(1751,810742502202212376),(1752,100617059377302),(1753,846779546028318867),(1760,12215058455),(1764,98967590600800),(1767,50583642456123),(1768,1035926881885814886),(1779,47832514355238),(1780,136123914136696357036982884273683326713862),(1782,1135039063197065312),(1784,62126769537071),(1787,7158178969948368552070),(1788,1103488573884522677),(1795,1135007167763120182),(1810,123315045737123898500644930),(1812,127005875183751),(1813,837770148085809267),(1814,127008761045127),(1824,8670987631525918793884),(1829,96768768688267),(1831,8633913992245169700999),(1833,136905574195431),(1843,1040455772025577647),(1855,517963990765748250),(1856,1040455770549117094),(1862,436899197137412125),(1865,8855274888140710928435),(1866,136905372786883),(1876,53332421509149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076580 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179c11b844f0e71 0x37b4041825904f2 0x229441c894f113e 0xc0e087b7112e) (w 0xcb44fd813c8107 0x902046c4551236 0x1fd42d78237097e 0x1d1c470873b0e4a)) (q (w 0xc04687410e92 0x1cbc22a80d8811b 0x23442388371092 0x110c137408d92ba) (w 0x172c64f81490746 0x54c5a1814e8143 0x8c37140b98006 0x12cc25e80510236))) (q (q (w 0x11c426d8153029e 0x8fc2e440bf8006 0x24b428b872707f2 0x14f42ee84c70a2a) (w 0xd2462f40d986d2 0x2d2c1cc8259103a 0x19d207ac851073a 0x23f430d85b309fe)) (q (w 0x3d418483030cca 0x3d6446820f112a 0x6e40fb822b0391 0x3dc28a80f481ef) (w 0x1c9c5cb85a081ef 0x199207ac83701ea 0x115401b833f06b6 0x1cdc2d3888f093e)))) (q (q (q (w 0x9cc1158275044e 0x3dc07a81f70446 0x20dc04082670426 0x12dc00084271002) (w 0xde25a8019097a 0x19c1b983770745 0x2bfc29b8bbe80cf 0x43c1b085af0896)) (q (w 0x337422483e5005a 0x146c25a8ac919b6 0x20600184f10a32 0x2b3c26081330ead) (w 0x12c393808b059a 0x133207accdd096a 0x134463783490216 0x13c40998acf0572))) (q (q (w 0x12d4213802d0746 0x86c43c40f799ba 0x3dc0158834820b 0xae278804b01ea) (w 0x7dc0f184431795 0x199c0eb801a81eb 0x51e6948e2a821f 0x294403c810b0701)) (q (w 0xbb4259414994ae 0xd44068415b99aa 0x5fe528880c82bf 0x24920c4c0030d35) (w 0xc36d419b8006 0x6ae0018952834b 0x1a320dcc0030db9 0xc34841bf8006))))) (q (q (q (q (w 0x436001810c838b 0x38920e4c0031bd1 0xc0f741cb8006 0x49e001812683a3) (w 0x154a091c0030245 0xc01241d38006 0x76001801c804b 0x292056c0030159)) (q (w 0xc04240a58006 0x7660018616810b 0x1209ac0030269 0xc19440058006) (w 0x596001816483bb 0x18da0b8c00302e1 0xc06d41df8006 0x196c1c182f08007))) (q (q (w 0xe4019844681b7 0xe619180268067 0x15620f1cb5d004d 0xc9c2f041ed8306) (w 0x7f622a872c83df 0x199c0a385610c41 0xfcc0648bcc828f 0x17fc25740c9884e)) (q (w 0xc4c07182b305e2 0xf7c20a83d68433 0x2dfc28c80510046 0x38c257892b14a2) (w 0xc345d8865a8437 0x8de0df8694845f 0x5ca11fc20117f5 0x171c17a42418b26)))) (q (q (q (w 0x157c0c787a30546 0x96e0bb8173075a 0x1ff47338b950419 0xebc1d6817704b6) (w 0x14e4103425b82e6 0x96c1208e67041a 0x5cc1d783ad02ee 0x1d3c11e87b8840f)) (q (w 0x5dc1d68e670002 0x8360b988511272 0xeb474a823f053d 0x16342ad424186ea) (w 0x6de1008935036e 0x111a065c1770195 0x96e1d783ad0bd6 0x1ee412d819513bd))) (q (q (w 0x2c4c2af824d048e 0x9040db82090196 0xeb41d7820d0306 0x61c0bb8173076e) (w 0x75c24c40cb840e 0x2fec589855f03e6 0x5cc0bb8195875a 0x32e0658207041a)) (q (w 0x274c30e83f51271 0x112422341b790d6 0x45c0db810315ca 0xebc1d681770b96) (w 0x91c0c1871d0f72 0x2c4c2af8561049a 0x5dc11f819517f6 0x1e7c1038173075a)))))) (q (q (q (q (q (w 0x32e065893d041a 0x24e43a7823d0f69 0x462081c7b90002 0x63401684a300fe) (w 0x8743d1411783e6 0x1ed414d82df022e 0x5dc0f081430662 0x45e08181730762)) (q (w 0x19a20c6c4f118b1 0x137c56687b916e6 0x142c2cd886309c2 0x17540a88521184e) (w 0x206434581f30e3a 0x78449e87b5120a 0x32c37d81170772 0x65608181730492))) (q (q (w 0x166c1a084e114e9 0x1c4c290810b06f6 0x1a2c570871d02a2 0x7843da89051032) (w 0x40c06586fb022e 0x6220cac19502e6 0x2b407580e7023e 0x14740a9815109de)) (q (w 0x1ed449c81b78a36 0x65422384490f72 0xebc1d686d302ce 0x2a34333416782e6) (w 0xcdc23382bf04aa 0x21bc25a886b0c12 0x24e452d851d0d4e 0x111c22487b90f6a)))) (q (q (q (w 0xeb41db816700f2 0x32c0b983b9075e 0x7741cd40cb8206 0x3a4c406410386c6) (w 0x87c113834282cf 0xe6409a839a82e7 0x62209ac5190a36 0x7c23b81b90806)) (q (w 0x53c2728b2709ce 0x31ba0cac11315c2 0xafc12a41d78216 0x81e0878be283bb) (w 0x82641b81211029 0x2c63cb80b10f21 0x1c2012c2630049 0x294443d420d807e))) (q (q (w 0x337a10ec04b1016 0x446413821d0222 0x2b425883df0a39 0x2a120e5c4ff0396) (w 0x1f4542421f889a 0x5643c7810d14ae 0x21ec025880b0f86 0x8c0c4407d843a)) (q (w 0x2b410f851a821b 0x21ec455807d0a32 0x1f42818cde80fb 0x1f6088807f119e) (w 0x53a088c21b14c9 0x8c66a421b8236 0xa8c17a40218042 0x87e6fc8664843b))))) (q (q (q (q (w 0x8fe00c8027109a 0x3164567829b03ad 0x144c3af89f90e2e 0x1d82120c7610eba) (w 0x90427582478a36 0x92630d8cdd06d2 0x14842f38b2f0bc5 0x338c34485ad0c02)) (q (w 0x6945b183890e0a 0x91c27984ef0e96 0x1d8c66d875f08e2 0x1d743b084bd096e) (w 0x186c66e83690482 0x9063b082c30492 0xd8425a833719b9 0x9063b082c30482))) (q (q (w 0x1c5c33782a30ea9 0x91e3a9875f0eba 0x9263af8c0b0eb9 0xdec0a7811315e1) (w 0x92456782471b82 0x337410387530ec2 0x432089c75f096a 0x86c0a784b300a2)) (q (w 0x144c0568dc1036e 0x1d7c238811309de 0x1d743b0874d0ec6 0x36bc25a8cdd040e) (w 0x186c1b4863f0482 0x2a1c3b082c319ba 0x84202410d99ba 0x66c0c4814d017e)))) (q (q (q (w 0x1d843ae874d0236 0x6ac37280590ebe 0x1d8c52d8411015a 0x11c451384bd096e) (w 0x1d7c3b084f118b2 0x332a02cc75d021a 0x2040154113824a 0xae025875701ee)) (q (w 0x7ec19580b902d1 0x17dc0e38a9105ea 0x2cec644829b0686 0x83c637837702e6) (w 0x1e42248b1f0746 0x17c0a98a5b0216 0xac3a98dc1029e 0x1d3425a86d9159e))) (q (q (w 0x1d7c278866b0eba 0x164016810d0ec2 0x40c578402b99ba 0x1e940f1829480b3) (w 0x11f46ac405f804e 0x2134013801903c6 0x2bc427981948103 0x19402f8ac90102)) (q (w 0x1ebc00c84cb099e 0x8fc3d8887110ea 0x12d466e802b0982 0x78c02c405f8586) (w 0x9c0898c6f0216 0x20d443a87af109a 0x19433580190096 0x8fc00c87b100be))))))) (q (q (q (q (q (q (w 0xac26084b519ba 0x130400c8027021e 0x1660158cdd096a 0x21cc44287ab0055) (w 0x7e46ac405f80b2 0x19450f810b1312 0x21cc42a802b19ba 0x2e602c805f103e)) (q (w 0x3de6e481d7143d 0x2e4032821f0226 0x337425a805f103e 0x16443988550056) (w 0x31bc58f83c28173 0x311408589891382 0x11c416d881f0536 0x337425a888500be))) (q (q (w 0xac05c880301c6 0x262205cc05910e6 0x3114239810b1576 0x414259854505e6) (w 0x43c4018a9701c6 0x1c5c40f86010536 0xac442805f08e2 0x199430d805910e6)) (q (w 0x16625a8cdd0172 0x19c578836309f1 0x12c41a884d00ca 0x109c3d88c6f0216) (w 0x9c00c82b9021e 0x12d466e85150586 0x16401584c110e2 0x16425a851480bf)))) (q (q (q (w 0x13dc0dc40b999ba 0xc6418a81330d3a 0x2e445283510732 0x109c41c8dc9041e) (w 0x225c3db84b50096 0xac43984bb098a 0x337402c802d110a 0x200a05cc05f103e)) (q (w 0xac40f80b904d2 0x3da05cc05f110a 0xac25a84270572 0x164016805f10e6) (w 0x109a07bc0b919ba 0xc3c17c4103896a 0xa6c0e382f103a2 0x42c03c8c6f1912))) (q (q (w 0x1edc6228a570436 0x83c43980e3112e 0x200c0818dc9020b 0x221401680b901ee) (w 0x17c02c802b19ba 0x1665d386648057 0x10646e082190165 0x2ce26d889280bf)) (q (w 0x146418e809d1105 0x21cc438883514e6 0x14400e40b99102 0x224c1ac831d143e) (w 0xac26d813b0f66 0x12c05c83f701be 0x17c00c40f78056 0x146202fc02b01ee))))) (q (q (q (q (w 0x2da42d4409d813a 0x10d4230809f178e 0x16fc5618439087a 0x10d449a40f782c2) (w 0x16fc07b8ac307da 0x1bc1bf8b0881ef 0xac05c406f8a76 0xc7400e40b98096)) (q (w 0x1ecc4438893106e 0x54c0a7823d00a2 0x2e4025802b01be 0xc7415c88f0803b) (w 0x139407081228173 0x18b4235848f095e 0x207a070c2d906a2 0x5e438c80e10172))) (q (q (w 0x73410b82d90d3a 0x197432d839d0732 0x1edc02f802b110a 0x228c18e8873112e) (w 0x76025801d1072 0x32344c7843d19e1 0xe8a05cc5bf017a 0xd1c05040bd8866)) (q (w 0x40e31c87f881c3 0x74086c23d0031 0x221c08888008227 0xac08981118f66) (w 0x36a089c01d0032 0xc4c07180db83ce 0xac08988a31006 0x7600e801900be)))) (q (q (q (w 0xb8402fc37708b1 0xac26d875c81c7 0x1b2c49b4113803a 0x1d4c261814f0216) (w 0x44c47487550422 0x1d7c526874b0eb6 0x29cc3b84113803a 0x1d7c01581130237)) (q (w 0x25146f84113803a 0x71c3b5802503a2 0x1c1c03981150c8a 0x13943a584eb16c6) (w 0x1d8c3aa81211d1a 0x743ae84710e9a 0x2ae41028750804b 0x11e401f82b705c6))) (q (q (w 0xc5c03682fd004a 0x35c3b7875b0636 0x370400e875d01ce 0x196c28482c0804b) (w 0x2b0c746814b0e96 0x1dac07b85bf0eaa 0xac238802507ba 0x1d5c3ae876f0eb6)) (q (w 0x7240b54025803a 0xccc1ca834d00a6 0x1d54090832f120a 0xbf40c7829b0572) (w 0x1d8c18d831700da 0x370406b876f0e9a 0x743ae80eb01ce 0x16fc52a8ac280db)))))) (q (q (q (q (q (w 0x9403683dd0ed6 0x1d5c2c7876f0056 0x1d84089811b003a 0x9600e875f0056) (w 0x1d7a036c22f095d 0x1fc3aa804b0c9e 0x1d8408d801d004a 0x9600e875f0056)) (q (w 0x1d7c039c1df0a55 0x1d343b1802b0ec2 0x6fa07bc01d0eba 0xaa434a833303d6) (w 0x34407380eb069a 0x8443aa812111d2 0xc6c18b84f30e96 0x27428c830d05a6))) (q (q (w 0x1d6c3a687630056 0x3dc3b4875d0ede 0x943af87570ec2 0x2646f34025803a) (w 0x1dc4015850e813b 0x743b0801d004a 0x49c26e824a804b 0x47c0118307187e)) (q (w 0x53c0a98a6501b6 0x1d743b7802b11d2 0x370407b801d0ea6 0x743af80250096) (w 0x2040078206803b 0x1e0c0f18d5906f6 0x19427584f316ae 0x7401588710a32)))) (q (q (q (w 0x21cc42680270032 0xac5398872801f 0x3e00788711106 0x8c02884150749) (w 0x53c0a9851907be 0x221c29888850962 0x37c012c4db0f66 0x1e0a007c02b001e)) (q (w 0x2a4526806500ce 0x9c00c801d10e2 0x9c15c8919109a 0x72033c00f0032) (w 0xef40a540818192 0x12e4275818a81ef 0x72a089c3690a7a 0x1ecc44388850312))) (q (q (w 0x1440c5870f09ba 0x8c0a784af016a 0x31ba05ac1530962 0x11a408980b50572) (w 0xe8c0a7810b095e 0x74054802b0102 0x2a6007806701be 0x2d4275857f0c49)) (q (w 0x198a089c18b029e 0x42c02c8493009e 0xac08984c9143e 0x13e00e832101be) (w 0x14f2091c067001e 0x62c05a812589d6 0x22140828802824f 0x221c3148002820b))))) (q (q (q (q (w 0x146428e82930f66 0x12c40118105047a 0x2a40a7815300a2 0xb409183a3024e) (w 0x74007806701be 0x136c40e40038056 0x1840c782f2801f 0x9d413980d280c3)) (q (w 0x6c0d183c880cf 0x110c13783d08153 0x1acc0b240d3993e 0x147429583df081e) (w 0x12c08640df8a32 0xc02580190222 0xac012410d8056 0x4460258dc10032))) (q (q (w 0x1464275853d0179 0x12c015807f0902 0x2f600e8111005a 0x120402781050745) (w 0x6400e802d021a 0xe00181110096 0x1d8c01580df0ebd 0x1504001875d0ec2)) (q (w 0x41665781be809f 0xf343b4810d82ca 0x11241a2852b0ae2 0x39c075877109d6) (w 0x9453985190a3a 0x1d6c3a68763003a 0x1d743af84710ec2 0xc02787670056)))) (q (q (q (w 0x13a402a8150809f 0x11440b281bf023e 0x146428e80e701d6 0x11c4027876b004a) (w 0x1d343b1802b0ebe 0x13e001875d0ec2 0x13c1b480630a79 0x1d84015811b003a)) (q (w 0x1566d780030ebe 0x132415a8b51126d 0x29cc08987710a2a 0x1d4c3e6874b003a) (w 0x1d7c015804f0102 0x370400187610eba 0xb402a804f0102 0x76001801d009e))) (q (q (w 0xac53980bd0ee1 0xc3af801d0ec2 0x764cb88528007 0xc0a9807912fe) (w 0x1746c681748057 0xac06b85011292 0x9c426803f0362 0x38a400e403f8032)) (q (w 0x23a403c8d3312fe 0x40d8898102a6 0x35c5f9401d8006 0x760018001003a) (w 0xd5c0e2816d18f5 0x8c1e983810dc2 0x1440858d3307c2 0x245c259821b00f2)))))))) (q (q (q (q (q (q (q (w 0x252c0768a5714a2 0x15040018001003a 0x401f857308e2 0x2741ce401d8006) (w 0x200c52b894f1072 0xc5f980008047 0x200406f8022809f 0x35c02783f701da)) (q (w 0xc000803f004a 0xa6200ec01d0a82 0x16140fa8e530112 0x3c45f68611022a) (w 0xa9c4c0801b01ae 0x6c47148bf31b2e 0xfe00e80030002 0x13e02c8c8907a1))) (q (q (w 0x180415184711039 0x6ac35885230c06 0x19942b0861b1652 0xfdc304870f0cce) (w 0x94c1158b2c80ab 0x1541e881f704ae 0xe044de81990c86 0x42c54b85410b1e)) (q (w 0x640a98079029e 0x19d428985e280bb 0x19942d785610c36 0x182402a870f0cce) (w 0x15625e84b7096a 0x5b415180bf1039 0xf44256818f05ea 0x53c321819900aa)))) (q (q (q (w 0x15600c815300f2 0x6425b84bd00b9 0x23cc442405d896a 0x1744de805480c7) (w 0x42c03c804f00c6 0x1504000814f02a6 0x7425a8a97007e 0x1b9c0a8405d8006)) (q (w 0x1922040cb271cfe 0x42c0a686430caa 0x3ac073858f0102 0x138a044c0ed0f3a) (w 0x6fc05681650802 0x2244058caf0312 0x99c3ce8803097a 0x129c07680e701d6))) (q (q (w 0x12d454b83f700ba 0x6400e80030002 0x37c401401d807e 0xfdc01280ed04ce) (w 0x150401f8019003a 0x36ac1ca8056803b 0x9c1488500807f 0x3b400740578006)) (q (w 0x3e00c8d330fee 0x29841658a4d0f29 0x4a40f98df71a6a 0x15cc25f80ed10d6) (w 0x6400180011296 0x4ec03680b280bb 0x3fa01cc03901da 0x7a4447406d84f6))))) (q (q (q (q (w 0x95c22182148113 0x11a04ec1f704a2 0x267a023cc871b22 0x4bc13040b383ca) (w 0xfe01f8aee817b 0x38aa02bc0570031 0x36c207fc6a30346 0x16945fa848901e2)) (q (w 0x32c2d541118006 0x87208dc017075e 0x16041be412381da 0x3ec351853f0cca) (w 0x4ce001881906ce 0xbda006c00d0235 0x44208dc5bf15e6 0x16fc49a89010886))) (q (q (w 0x169407f411184ba 0x1f5207fc0031032 0x454001893d1446 0xf2209dc003121e) (w 0xc42885a5022a 0x5462788dce829b 0x15c0a6847101fe 0x169408a8dc881ff)) (q (w 0x44409d80ff10aa 0xfb4655825d121e 0x3fe0018001003a 0x224c400830d1585) (w 0x186c0a08a37106e 0x13ac5d58387198a 0x9b41c5811b0786 0x24041ff84350486)))) (q (q (q (w 0x2ce42df89c7126a 0xfb412e8cab00ae 0x3fc0018001003a 0x46e48b894a8223) (w 0x48401c8c8f09c9 0x200209dc4710236 0x3c09d85730072 0xfb412e8cab00ae)) (q (w 0x3fc0018001003a 0x3b416d40398222 0x54423888130546 0x32ac02b813b88e2) (w 0x400e83ed04ba 0x169406941418006 0x32ac12e800d01fe 0xc000801d07da))) (q (q (w 0x30c623821281ff 0xd9c07d8b470282 0x3408880390266 0xfb46558b3904ba) (w 0x3fc0018001003a 0x974655805714f6 0xc000801d07da 0x52431e403981fe)) (q (w 0xd9401780cf0212 0x110c14389070bd2 0xe41008c9f01a6 0x974655805701fe) (w 0x741f680030002 0x11e0fb80468073 0x4542ca844307a1 0x3400185a501a6)))))) (q (q (q (q (q (w 0x1e74040400d84ba 0x136c07680e701d6 0xf72040c11b0242 0x224c4478801061a) (w 0x3c04088370ae6 0x3412e80570b1e 0x741f68039008e 0x29ba040c0030002)) (q (w 0x47c0df808502ca 0x86c0a983e1079e 0x3b42598025029e 0x209441087a10fee) (w 0xc00082331052 0x1e40c2408588e2 0x4ec30489050cce 0xe40238057001a))) (q (q (w 0x400e83ed04ba 0x3b426d40c38006 0x21406184b50c7a 0x11c006825d00ae) (w 0x400e83ed0072 0x612061c0810006 0x199c33288950c7e 0x9403c803f096a)) (q (w 0x2074400826702a6 0x2040618837110e 0x97402b858f0466 0xfb401c8047001a) (w 0x29ec0018001003a 0x11c006825d00ae 0x400e83ed0072 0x4fc720400d8006)))) (q (q (q (w 0x2e1451e837516aa 0x3410080d3016e 0xc0008039008e 0x1b3a006c01d07da) (w 0x12fc46682fd0536 0x3ac0df4039804e 0x1194670403f81ce 0x129411440818cce)) (q (w 0x3ac0c440c3896a 0x2fc59380ad01ce 0x1c1c46340ff81be 0x35c27584f105fa) (w 0x44609084db09ca 0x199c304815112d5 0x44425a84bf118a 0x222c4bc88251ba2))) (q (q (w 0x35c4754111804e 0x9c2b984bf0072 0x964328839c8073 0xa94650823b19e6) (w 0xa6c0c78cef090a 0x35c17e82ff0e0e 0x14642758027004a 0x408a81110072)) (q (w 0x3400e85d90006 0xf4400a826a8267 0x5600180010022 0x1a4c4468ca113f1) (w 0x20430480c30a42 0x3282040c027096a 0x63c061c56119e6 0xbf417f8d2b0e0e))))) (q (q (q (q (w 0x9428c80d709d6 0x9c00a81330102 0x408a8111121e 0x7400685d90006) (w 0x48465780fe8223 0x222c4bc88bf104a 0x7445381338f7e 0x233209dc027001a)) (q (w 0x1584679888d14fe 0x1e421e86c90bf2 0x32cc112818f1796 0x9d40138c8317ce) (w 0x3400e80030002 0x1b3c14d8908827f 0x9c00188271032 0x27e45ee8ca08283))) (q (q (w 0x18020a4c85f0f1e 0x5242908cf31552 0x9c23881411d1a 0x5060c38e2b031e) (w 0x51c2b084d51475 0x214444687b519e6 0x4fc715818f0282 0x3e40c3890f001a)) (q (w 0xc000811104ea 0xd4419c41118276 0x34430d84eb0692 0x11c4031860118b2) (w 0x20e440f83b5110a 0x3400e80270222 0x4ee0658a3c8223 0x4406b8a611709)))) (q (q (q (w 0x15c28081ff0aca 0x94c11681ba8023 0x4413a81f30b76 0x7fc0944057909a) (w 0x26a409d413f8e36 0x4fc5b286650152 0x140407884b5097e 0x140406b80250006)) (q (w 0xc0008057041a 0x24f40c688508153 0x173408585bb1b66 0x10f42fb8b3b045a) (w 0x9d40f9898d04a6 0x410680570152 0x3cc01540578006 0x2154001800101ae))) (q (q (w 0x6a46c687b88057 0x4015850116be 0x2bc10d40a98006 0x32bc30082cf000a) (w 0xf3c44284710d9e 0xed4054818f19aa 0x21cc3db889d1136 0xb94088832300ae)) (q (w 0x32b202bc00d003a 0x9ec0834035806a 0x2be076863c8153 0x3c4a589170ae5) (w 0x17c41ed40f38032 0x6f43338b47196a 0x3425a80f316ca 0x2445e7806b0026))))))) (q (q (q (q (q (q (w 0x1c0018001003a 0x1aa40aa401380ae 0x2f3c03580130a3a 0xc00080070122) (w 0x1e00e80570032 0x9ac0668aad0211 0x2f3c00a804900f2 0x82c00e80030002)) (q (w 0x33c0b14013801a 0x2c01a802f0212 0x2d1c14080131c9e 0x12d40798b6512ca) (w 0x7402b80030002 0xbe00680070416 0xcb429089d50509 0x4a007c00d001e))) (q (q (w 0x15c4b28281168e 0x7400180010416 0x1e400780af001a 0x55425585bd179e) (w 0x259412c8019004a 0xbc28e84490152 0x1c105801d00ae 0x3e0018001001a)) (q (w 0x108c4ef80c30be5 0x2c0c78033081a 0x1124054800f1c9e 0x146428e85bd09d6) (w 0x4003802f004a 0x64006801d0006 0x18842de400780ae 0x10f4650839f095a)))) (q (q (q (w 0x146c275868914be 0x17d42fb85610892 0x9d435782250442 0xc00080070302) (w 0x15c00c800d003a 0xed46388884800f 0x1c005c81f1006 0x15c00c800d003a)) (q (w 0x42c03c804e800f 0x4c2007c14f02a6 0x16f405f401384ea 0x6aa017c7bf1116) (w 0x86c0df80290802 0x11c465781e10042 0x23343e780ed14ae 0x644a585730252))) (q (q (w 0xb24002402187ee 0x202c58486cf195e 0x3b407380eb0f3a 0x2d9400784a704ce) (w 0x6400180010042 0x12f4002c4b50646 0xa600c84bf096e 0x39c3ce810d1015)) (q (w 0x12ac00c8c3f04ce 0x14640aa83cd079e 0xbc0148033804a 0x4009801907ee) (w 0x7400380570006 0x122c0024029801a 0x18040ad864d07c2 0x11c43678023187e))))) (q (q (q (q (w 0x226c40183b5110a 0x640068029113a 0x15c00180010026 0xe2002c01d000e) (w 0xfdc01381330102 0x83408a801d002a 0x1e00680030002 0x347c24285631941)) (q (w 0xb7c383818f0bbe 0x13ac17e82ff0536 0x1c012851901ae 0x408a820d002a) (w 0xfdc01381330006 0x1e00e800d000a 0x59407380eb0209 0x23343e7847113f2))) (q (q (w 0x12fc699857311d6 0x23a200ac027097a 0x152c349888d0952 0x15840c7854919e6) (w 0x12d400a86671c56 0x341fb80270266 0x560038187003a 0x2dec238852115bd)) (q (w 0x13ac2888893119a 0x22343e180728053 0x1f1c039888e806b 0x23dc0b485628073) (w 0xf1c0d28039046a 0x105401a8521078a 0xd61fb85190a3a 0xbf430d829b0475)))) (q (q (q (w 0xd401480399a3e 0x54012851901ae 0x9c0998007041e 0x141fb80030002) (w 0x3aa2003c01d001a 0x2c3c39a878308aa 0x444cb8939010e 0x3a008c00310e2)) (q (w 0x12d425f813f021e 0x140406b80f1004a 0x560018001041a 0x8ec1db829b0c3d) (w 0x115c30d858906f2 0x6c3328667132e 0xc25a84bf0252 0x6e0f98181030e))) (q (q (w 0x4a2014c0df1115 0x35c01480350072 0x83c0f9801b004a 0x1c0348011002a) (w 0xc000820d07ee 0x1e006801d000a 0x22144748adb0d9d 0xc02008c873103e)) (q (w 0x2eec47340158056 0x186c00a818f086e 0x11c436786010536 0x227c1da8011110a) (w 0x1c439889d1136 0x1e006801d000a 0x264028841b07c5 0x2944091819d0c0e)))))) (q (q (q (q (q (w 0x177a008c2a314ae 0x245c413401582ce 0xfa00dc88d1016 0x23a40b28caf0f3a) (w 0x11c40428c7113f2 0x64017852107ee 0x207400888008053 0x6c29080290f66)) (q (w 0x5400c802f07ee 0x740068005000e 0x4425e8b988023 0x3400e8005002a) (w 0x7400580070032 0x160038019001a 0x3b452b808f001d 0x2a1c20388008017))) (q (q (w 0x4010800b0d32 0x3e25a80190006 0x1425f84b7097a 0x1c0068019005e) (w 0xfdc0178033003a 0x1c00c800d003a 0x8c379800a801b 0x34401888508e2)) (q (w 0x40038019000a 0x39440e40058006 0x1cb2003c8950e6e 0x324c272400b82ae) (w 0x64238880300de 0x6452880050096 0x3631280050096 0x18940068267029d)))) (q (q (q (w 0x56413f806d0202 0x36002804b0006 0x190c07f86351209 0x11c40b788030fee) (w 0x294405f80628023 0xfdc0b7801101da 0x3a32008c01908e2 0x12c401801908e2)) (q (w 0x5643bc4015800a 0x12c00187f7002a 0x5642dc4015800a 0x64001801501da) (w 0x16a200ac0050096 0x35a406e84471342 0x5641cb836b018a 0x1a2c1008c511b3e))) (q (q (w 0x6e002800300fe 0x564002804b0fb5 0xc00d8015802a 0xa006c00d000a) (w 0x316400c401b82b2 0x745288800803b 0x258c1bf801d933a 0x564312804b0032)) (q (w 0x72010c0050006 0x189401082450a76 0xc0ac804b0032 0xd5c0c9800504fe) (w 0x9fc0c982c5001a 0x760068357000a 0x12d42b98a9700a9 0x640088267004a))))) (q (q (q (q (w 0x3402085410096 0x381a008c01d000a 0x64058805d0f9a 0x86002807f0096) (w 0x40c012caa30e55 0xa60258393101a 0x136c08584b500b1 0x8401480ed029e)) (q (w 0x57403e804b0032 0xc1b583a104b2 0x29bc39b4021800a 0xc0ae8021111e) (w 0x86002807f133a 0xe5a014cd5b0009 0x1400181590042 0x69c13b8e808043))) (q (q (w 0x7400880290042 0x3402083571c5a 0x360018001000a 0x4600180150009) (w 0x31b40c28da10255 0x60c2ce80d30082 0x56413f899d058a 0x1fc1f6804b0032)) (q (w 0xc0008029000a 0xf9425b800e802b 0xbc28d85191b42 0xfb403f80b70082) (w 0x4400a80030002 0x140258019001a 0x340ac899c801b 0xc002801100fe)))) (q (q (q (w 0x6c415882fa800b 0x2943bc400d800a 0x20143ce88030fee 0x9c0a780ed04ce) (w 0xc84729400f8c4a 0x2b445f94011800a 0x5631280030002 0x2fda00ec00501d1)) (q (w 0x8651a8577087a 0xb5a00ac015001d 0xa6312800515a2 0x23e46b280f10195) (w 0xae0018db11492 0x3e414782bb02f9 0x9d439380710946 0xac1d180f51906))) (q (q (w 0x1b640e9402b800a 0x1e243ca802f897e 0x4e43c687850f22 0xd3c3128027000a) (w 0xc00080950056 0x51409a40338c4a 0x1e84529877b01b2 0x1440f88191042)) (q (w 0x3643cb40358c4a 0x143c287810db2 0xe8c01a834f0272 0x140148033005a) (w 0x540078625004e 0x7f43534015835e 0x2fcc1538bed0a8e 0x20b41828e291b2e))))))))) (q (q (q (q (q (q (q (w 0x26040068027103e 0xa600180010362 0x24140a982bb0c5d 0x1c403c809104d6) (w 0x6c4002809d095a 0x352019c0030002 0x35c15388e904f2 0x1401983a3161a)) (q (w 0x3400e8029004e 0xa41b680030002 0x760018001003a 0x2fcc1d180c10959) (w 0x19401681a11b2e 0x6c40068981003a 0x360018001000a 0x207c40e8d3305dd))) (q (q (w 0x23a42b984b0803b 0x25c2234029804e 0xc9c00e80290796 0x102c1018e4b067a) (w 0xc439380ef0122 0xa34487817701ae 0x61c51182d70562 0x760018001000a)) (q (w 0x34cc1828a7303a5 0x20744128821105a 0xc0008005103e 0x1a2409e824e8053) (w 0xc00082730456 0x1c9c344828e8067 0x45c0fb82dd0576 0x13ac01980f904a6)))) (q (q (q (w 0xe8c482807913f2 0x447480d71b62 0x8da01ac0050006 0x55c39c807b0472) (w 0xd43db88971146 0xd441a5834d121a 0x7c06b80e70692 0x48448288e901a2)) (q (w 0x40158029004e 0x7640b8401f8006 0xb54247867108a2 0x1a9c6d081d3142e) (w 0x224c2b9888f0462 0x1ecc44388851116 0x740158027003e 0x40028015001a))) (q (q (w 0xbc421401f8006 0x20e441b883f108e 0xac014801f1076 0x9c0018001003a) (w 0x17da00ec005001a 0x188c005401f84ea 0x19d42d6801f060a 0x112425a86650c36)) (q (w 0x20bc2788a5b14e6 0x207c40e881901b2 0xb41d180030002 0x21ba005c0050192) (w 0x5f436c83b10b6a 0x14cc15d87b50f72 0x3d413a872701f2 0xe8c03280030002))))) (q (q (q (q (w 0xa600280c9005a 0x3e40c480ad00cd 0xaec199817d00a6 0x39c07582fd0536) (w 0x22ec48288e901ae 0x13bc29e886f0fa6 0x436c89f909d6 0xe8c03280270006)) (q (w 0x2c09080c9005a 0x1400a800d003a 0x3640af88a48057 0xe8c090802b10aa) (w 0x7400580c9005a 0xbe0028015001a 0xd44055805b1941 0x1c44a82af032e))) (q (q (w 0x2144442888f01b2 0xa401787b3110e 0xc32680270002 0x2c064802d0746) (w 0x1400a800d003a 0x20e40158836800f 0x3b406d4007800e 0x1fdc41681911a66)) (q (w 0x15fa005c027000a 0x1b644fc881309d6 0x2c474802301da 0x224a006c027000a) (w 0x2004133881d00ea 0x36006801d906e 0xf2c02684510239 0x15742e889b5101a)))) (q (q (q (w 0x2c240c281a704e2 0x1e744028027000a 0xcc16e82528053 0x6044f083250d12) (w 0x204c275851d0052 0x3ac36c89f91296 0x8c593807901da 0x2c090890511d2)) (q (w 0x3401380030002 0x9ec65a400d803a 0x7635181a700da 0xa65398a511025) (w 0xe1c193864b05d1 0x25c2015c0050afe 0xa2017c271088a 0xa609080270236))) (q (q (w 0x69c5e981db1d01 0x141a380470746 0x1c00680148067 0x14286857e801b) (w 0xa0c1b8814a806b 0x9ec05c81ed0152 0x142c98c830746 0x20140e988108073)) (q (w 0x5fc48b803f9012 0x19ac01a80390236 0x5400180010052 0x4840068027000a) (w 0x9c01180070016 0xc34030400b800e 0x20dc40082671126 0x1c00180010016)))))) (q (q (q (q (q (w 0x44010801c8017 0xac25a80b4801b 0x760138005084e 0xc240c7869705e9) (w 0x1e403084ad0606 0xcc107821b02a6 0x4006801d0746 0x2074002802d0006)) (q (w 0x9c07687a11042 0x109c25a8112801b 0x6fa00ec027000a 0x1a5c34a82f5033a) (w 0xc2400e83a3041e 0x53c030811f0606 0x3b400688250436 0x1fdc40a88210f42))) (q (q (w 0x9c0018001103a 0xe8a006c005005a 0x1401680110042 0x32d40ab81b48023) (w 0xf413e86630aa2 0x440c384270642 0x760018001000a 0x1b644fc81251025)) (q (w 0x4bc07d82e68043 0x14001853d1806 0x1448b80208053 0xae1a8805a8043) (w 0x225c44f88a5113a 0x223201ac8390f6e 0x221c44788950056 0xd401088370f66)))) (q (q (q (w 0x741d180330052 0x9c00180010022 0x34016864d0b26 0x1400a80070016) (w 0xa6528846c803b 0xa41048aef0e1d 0x17040a585f704b2 0x198c05e87270b12)) (q (w 0x135c26a80fb04fa 0x9c00184270642 0x34002802d0b26 0x7c07b82828053) (w 0x1abc11182dd0e4e 0x164c001800104ea 0x164c06c401f800a 0x9cc111402b800a))) (q (q (w 0x400280350146 0xdc09340338006 0xac019802104ce 0x7401483a3003e) (w 0x2c326802d001a 0x9c0018015000e 0x5640074007800a 0x1e003804b0006)) (q (w 0x2e00281b10921 0xdd419381c30859 0x94a006c0050b96 0x7cc13a8379018a) (w 0x3e017800d072e 0x267400ac42f0031 0x1c007800b003b 0x72007c0030002))))) (q (q (q (q (w 0x1c0058183001a 0x58a00fc0030002 0x7cc1bc80c508c6 0xc0008007072e) (w 0x415781dc8043 0x246c39140278006 0x26c00a89150a26 0x4003800b0032)) (q (w 0x69c013800f0006 0x3e00f80030002 0x7c00780210039 0xc00080070016) (w 0x642738572801f 0x12fc32b401d8a32 0xcf430d801d090a 0x111c1ff840d014e))) (q (q (w 0x6cc2ae85f10ac2 0x42c1ec80930a6a 0xd1c07189ad0ade 0x2c1c00683730766) (w 0x2c00c85cb056a 0x14017800f000e 0x1e7a006c0030002 0x11bc22c8db315d6)) (q (w 0x11f41d181f306ee 0x2c00c802f001a 0xc0008007000a 0x67c223400d801e) (w 0x6cc2ae8cd70b1a 0x26b42b783d90126 0x15040c18373039e 0x15ba00ec00504ca)))) (q (q (q (w 0xe8c0f9837708de 0x742a08005039e 0xf6404f8b7c803b 0x20dc04488008043) (w 0x8423a80770076 0x99400e81a71302 0x2c00c800f001a 0x1c0018001000a)) (q (w 0x7bc25a8a6a801b 0x140088007084e 0x3e0018001001a 0x14541b482ab0089) (w 0x118a00ec005005a 0x3c1d18163055e 0xb400180070002 0x109a007c005001a))) (q (q (w 0x142648b07179a 0x13c430d8afe804f 0x24ec49e871d0b6e 0x994237856f035a) (w 0x7423e83230022 0xddc6d9845903e6 0x9c1d180030002 0x340168007001e)) (q (w 0xd7409b400d800a 0xcf40638031025a 0xad43938d01091a 0x140c181870b96) (w 0x121c0598726801f 0x460f980050116 0x5cc1138db30259 0x7cc008813712ca))))))) (q (q (q (q (q (w 0xa600780050746 0xcf2015c0050a9d 0x25841c880c70cfe 0x3140bd860f06aa) (w 0x80413780930886 0x3c00283b30e4e 0xa401581370302 0x1408c817a8063)) (q (w 0x155c33f828e8067 0x1174204829d0296 0x2df40198017057a 0x14015813704f6) (w 0x5ec2a68162806b 0xfa01bc0030002 0x24543358469187e 0x5414781430a26))) (q (q (w 0x46401b82bd0136 0x4dc01880fd006a 0x3c014802b0032 0x1c0018001000a) (w 0xa40004031801a 0xb4014c0070006 0xc600680050062 0x172c15a837303e1)) (q (w 0x345427e4035800a 0xa5a01bc51d0a32 0x4a425f803706ee 0xddc009801908b2) (w 0x2594115827304b2 0xd41d181f30022 0x4003800d0062 0x161201bc0050006)))) (q (q (q (w 0x440098db31776 0xddc19f835b0766 0xc401a83a303e6 0x1c0018001001a) (w 0x203201cc037000a 0x29444058813004a 0xdc00e80390142 0x2594085825904e6)) (q (w 0x4422c80190026 0xd41d181f306ee 0x4003800d0062 0x183a009c0050006) (w 0x1c9c13780931702 0x27a43f5401d8766 0x13f42e9831f08aa 0x9643e0861b0032))) (q (q (w 0x10c046888e8033 0x9ec4f183350032 0x2df4049854d04b2 0xb40e085290066) (w 0xac09b801d0142 0x1c00680310026 0x660018001000a 0x5c15e8475051d)) (q (w 0x4dc00e80190012 0x14009802d0056 0x1c0068031006a 0xe8a004c0030002) (w 0x1e62006c00500be 0x444280070016 0x4e00488730006 0x15bc4a78abd0a69))))) (q (q (q (q (w 0x215441c8373004e 0x400380050016 0x5e00980090006 0x372460781f308dd) (w 0xc0008017001a 0x5e0098009000e 0x228c13284750105 0x5c016802f0042)) (q (w 0xc000800b0026 0x140048855000e 0xb401580228017 0xc00080290027) (w 0x21cc0058005000e 0x4423d40178012 0x21cc0068dc90216 0xc0008007006a))) (q (q (w 0x1400580170026 0x21cc00380030002 0xc8400f40098012 0x2400380050ad6) (w 0xe8c01680148017 0x46ad804b0016 0x1fc4ce80050006 0x382005c0070012)) (q (w 0x2c020400d800a 0x1c004801b001a 0x422005c0030002 0x2ec0ea833d0a4e) (w 0x12344af8d3b018e 0x5ec1aa828f0e4e 0xb413b84a316fa 0x2c09b8029001e)))) (w 0x6c03f804b000a 0xc00080070012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h15 h31 h39 h55 h59 h61 h64 h79 h80 h92 h95 h103 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076580 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4040 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1064,Z1860,(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨⟨(R u15 Z314 15),(R Z4122 u107 107),(R u15 Z314 15),(R u15 Z314 15)⟩,Z1218,Z2117,Z3222⟩,⟨(R (R Z590 u16 16) u140 140),(R (R Z1393 u95 95) u123 123),Z2344,Z3774⟩,⟨(R u82 Z906 82),Z1540,Z2690,Z3948⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4057,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1107 82),(R u98 Z1936 98),Z2969⟩,⟨⟨(R u80 Z387 80),(R Z4138 u112 112),(R u80 Z387 80),(R u80 Z387 80)⟩,Z1247,(R u98 Z2160 98),Z3357⟩,⟨(R u15 Z634 15),Z1420,Z2499,Z3895⟩,⟨Z941,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2736,Z3985⟩⟩,⟨⟨⟨Z175,Z4074,Z175,Z175⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u103 Z1997 103),Z3007⟩,⟨⟨(R u65 Z446 65),Z4154,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1283,Z2230,Z3525⟩,⟨Z706,(R (R Z1496 u95 95) u125 125),Z2594,Z3913⟩,⟨Z970,(R u98 Z1737 98),Z2782,Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4095,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1190,(R u103 Z2047 103),(R (R Z3118 u123 123) u128 128)⟩,⟨Z521,(R u82 Z1332 82),Z2294,Z3644⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1515,Z2647,(R Z3931 u112 112)⟩,⟨Z1023,(R u34 Z1801 34),Z2878,(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,(R u103 Z1882 103),Z2946⟩,⟨⟨(R u103 Z330 103),(R Z4126 u109 109),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1225,(R u34 Z2128 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z615 u92 92),Z1399,Z2374,Z3810⟩,⟨(R u82 Z912 82),Z1546,Z2696,Z3953⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4061,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1114 82),(R u98 Z1943 98),Z2978⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,Z1259,Z2179,Z3449⟩,⟨Z650,Z1455,Z2525,Z3900⟩,⟨Z951,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3990⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4078,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1158,Z2011,Z3016⟩,⟨⟨(R u65 Z452 65),Z4158,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,Z2235,Z3581⟩,⟨(R u80 Z713 80),Z1500,(R (R (R Z2616 u55 55) u59 59) u179 179),Z3917⟩,⟨(R u18 Z981 18),(R u98 (R Z1745 u66 66) 98),Z2789,Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,Z2064,(R (R Z3123 u92 92) u128 128)⟩,⟨(R u15 Z529 15),Z1344,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3690⟩,⟨(R u18 (R u1 Z833 1) 18),Z1526,Z2655,Z3935⟩,⟨Z1038,(R u34 Z1812 34),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4048,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),(R u34 Z1906 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u103 Z342 103),(R Z4130 u109 109),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1229,(R u34 Z2135 34),Z3319⟩,⟨(R u15 Z621 15),Z1403,(R (R Z2379 u109 109) u112 112),Z3823⟩,⟨Z922,Z1552,Z2706,Z3957⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4065,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1126,Z1955,Z2992⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1265,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3493⟩,⟨Z671,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z961,(R u98 (R u65 Z1694 65) 98),Z2757,(R Z3996 u107 107)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4084 u109 109),(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1177 u95 95) u119 119),Z2028,Z3086⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,(R u18 Z1299 18),Z2242,Z3604⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1504,Z2624,Z3922⟩,⟨(R u18 Z985 18),(R Z1768 u39 39),Z2799,Z4014⟩⟩,⟨⟨⟨Z287,(R (R Z4114 u107 107) u109 109),Z287,Z287⟩,Z1210,Z2076,Z3196⟩,⟨Z541,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2332,Z3704⟩,⟨(R u82 (R u65 Z859 65) 82),Z1530,Z2665,Z3939⟩,⟨Z1048,(R u98 Z1827 98),Z2904,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4052,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1088 18),(R u34 Z1918 34),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z363,(R Z4134 u112 112),Z363,Z363⟩,Z1234,(R u98 Z2152 98),Z3325⟩,⟨(R u15 Z630 15),Z1411,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3849⟩,⟨Z935,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2724 u55 55) u61 61) u181 181),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1135,(R u111 (R u103 Z1989 103) 111),Z2998⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1274,Z2226,Z3500⟩,⟨(R u80 Z698 80),Z1481,(R u98 (R u82 Z2577 82) 98),(R Z3909 u112 112)⟩,⟨Z965,(R u98 Z1731 98),Z2776,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4090,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1182,(R u103 Z2040 103),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨⟨(R u15 Z513 15),Z4166,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1306 18),(R (R Z2271 u107 107) u112 112),Z3635⟩,⟨(R u80 Z815 80),Z1510,(R (R Z2642 u119 119) u123 123),Z3926⟩,⟨(R u82 Z1008 82),(R u103 Z1791 103),Z2859,Z4018⟩⟩,⟨⟨⟨Z300,(R Z4118 u107 107),Z300,Z300⟩,Z1214,Z2086,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1388 u92 92) u95 95),Z2339,Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),Z1535,Z2679,Z3944⟩,⟨Z1057,(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4041 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1065,Z1872,(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨⟨(R u15 Z317 15),(R Z4123 u107 107),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1222,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u80 Z592 80),Z1395,Z2345,Z3793⟩,⟨(R u82 Z907 82),Z1541,Z2691,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4058,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1108 82),(R u98 Z1937 98),Z2971⟩,⟨⟨(R u80 Z388 80),(R Z4139 u112 112),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1248,(R u98 Z2163 98),Z3385⟩,⟨Z637,Z1447,Z2511,Z3896⟩,⟨Z948,Z1659,Z2745,Z3986⟩⟩,⟨⟨⟨Z184,Z4075,Z184,Z184⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u111 (R u103 Z1999 103) 111),Z3010⟩,⟨⟨(R u65 Z447 65),Z4155,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1285,Z2231,Z3553⟩,⟨(R u80 Z710 80),(R (R Z1497 u95 95) u125 125),Z2598,Z3914⟩,⟨(R u18 Z971 18),(R u98 Z1739 98),Z2783,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4096,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,Z2053,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z522,(R Z1337 u92 92),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3651⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),Z1516,Z2652,Z3932⟩,⟨Z1025,(R u34 Z1802 34),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,(R u103 Z1894 103),Z2947⟩,⟨⟨Z332,(R Z4127 u109 109),Z332,Z332⟩,Z1226,(R u34 Z2131 34),(R Z3229 u128 128)⟩,⟨Z618,Z1400,Z2375,Z3813⟩,⟨(R u82 Z914 82),Z1547,Z2697,Z3954⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1115 82),(R u98 Z1944 98),Z2989⟩,⟨⟨(R u1 Z411 1),Z4143,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,Z2185,Z3488⟩,⟨Z652,Z1464,Z2537,Z3901⟩,⟨Z952,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3991⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4081 u107 107),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1161,Z2025,Z3017⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,(R u18 Z1290 18),Z2236,Z3582⟩,⟨Z722,Z1501,(R (R (R Z2619 u55 55) u59 59) u179 179),Z3918⟩,⟨(R u18 Z982 18),Z1746,Z2793,Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,Z2065,Z3177⟩,⟨(R u15 Z530 15),Z1349,Z2329,Z3691⟩,⟨(R u18 (R u1 Z836 1) 18),Z1527,Z2656,Z3936⟩,⟨Z1043,(R u34 Z1813 34),Z2897,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4049,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1081 18),(R u34 Z1911 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u103 Z345 103),(R Z4131 u109 109),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1231,(R u98 Z2145 98),Z3321⟩,⟨(R u15 Z622 15),Z1404,Z2446,Z3845⟩,⟨Z924,Z1606,Z2707,Z3958⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4066,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u103 Z1985 103),Z2994⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1267,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3495⟩,⟨Z681,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),Z3905⟩,⟨Z962,(R u98 (R u65 Z1695 65) 98),Z2761,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4085 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1179 u95 95) u119 119),Z2029,Z3087⟩,⟨⟨(R Z509 u66 66),Z4163,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1302 18),Z2247,Z3613⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1507,Z2630,Z3923⟩,⟨(R u82 Z997 82),(R Z1769 u39 39),Z2802,Z4015⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4115 u107 107) u112 112),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1211,Z2077,Z3197⟩,⟨Z546,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2333,Z3706⟩,⟨(R u82 (R u65 Z862 65) 82),Z1532,Z2671,Z3941⟩,⟨Z1051,(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4054 u107 107),Z88,Z88⟩,(R u18 Z1089 18),(R u34 Z1922 34),Z2965⟩,⟨⟨(R (R Z374 u16 16) u136 136),(R Z4135 u112 112),(R (R Z374 u16 16) u136 136),(R (R Z374 u16 16) u136 136)⟩,Z1235,(R u98 Z2154 98),Z3327⟩,⟨(R u15 Z631 15),Z1412,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3854⟩,⟨Z936,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R (R (R Z2726 u55 55) u61 61) u181 181),Z3982⟩⟩,⟨⟨⟨Z139,Z4071,Z139,Z139⟩,Z1141,(R u103 Z1991 103),Z3001⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1277,Z2227,Z3506⟩,⟨(R u80 Z699 80),Z1490,(R u98 (R u82 Z2583 82) 98),Z3910⟩,⟨Z966,(R u98 Z1732 98),Z2778,Z4003⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4092,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1184,(R u103 Z2041 103),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨⟨Z515,Z4167,Z515,Z515⟩,(R u82 Z1319 82),Z2281,Z3639⟩,⟨(R u80 Z817 80),Z1512,(R Z2643 u119 119),Z3927⟩,⟨(R u82 Z1009 82),(R Z1796 u107 107),Z2871,Z4019⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4119 u107 107),(R u15 Z302 15),(R u15 Z302 15)⟩,Z1215,Z2089,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R (R Z564 u79 79) u107 107),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2341,Z3765⟩,⟨(R u82 Z901 82),Z1536,Z2680,Z3945⟩,⟨Z1058,(R u98 Z1840 98),(R Z2911 u128 128),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4042,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1069,(R Z1875 u39 39),(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨⟨(R Z323 u39 39),(R (R Z4124 u109 109) u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,Z1223,(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u80 Z598 80),Z1397,Z2348,Z3799⟩,⟨(R u82 Z909 82),Z1542,Z2692,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4059,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),(R u98 Z1938 98),Z2972⟩,⟨⟨(R u80 Z394 80),(R Z4140 u112 112),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1254,Z2172,Z3428⟩,⟨Z638,Z1452,Z2512,Z3898⟩,⟨Z949,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3987⟩⟩,⟨⟨⟨Z186,Z4076,Z186,Z186⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u111 (R u103 Z2002 103) 111),Z3013⟩,⟨⟨(R u65 Z449 65),Z4156,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1286,Z2232,Z3559⟩,⟨(R u80 Z711 80),(R Z1498 u125 125),Z2610,Z3915⟩,⟨(R u18 Z972 18),(R u98 Z1740 98),Z2787,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4097,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2056,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z524 15),Z1341,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3661⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),Z1521,Z2653,Z3933⟩,⟨Z1032,(R u34 Z1810 34),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1075,(R Z1903 u109 109),Z2948⟩,⟨⟨(R u103 Z333 103),(R Z4128 u109 109),(R u103 Z333 103),(R u103 Z333 103)⟩,Z1227,(R u34 Z2132 34),Z3317⟩,⟨(R u15 Z619 15),Z1401,(R (R Z2377 u109 109) u112 112),Z3816⟩,⟨(R u82 (R Z916 u66 66) 82),Z1548,Z2699,Z3955⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4063,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),(R u98 Z1948 98),Z2990⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1262,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3489⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2538,Z3902⟩,⟨Z953,(R u98 (R u65 Z1689 65) 98),Z2753,Z3992⟩⟩,⟨⟨⟨Z194,(R Z4082 u107 107),Z194,Z194⟩,Z1167,Z2026,Z3071⟩,⟨⟨Z488,Z4160,Z488,Z488⟩,(R u18 Z1293 18),Z2240,Z3585⟩,⟨(R u15 Z735 15),Z1502,(R (R (R Z2620 u55 55) u59 59) u179 179),Z3920⟩,⟨(R u18 Z983 18),Z1754,Z2794,Z4012⟩⟩,⟨⟨⟨Z244,Z4101,Z244,Z244⟩,Z1200,Z2067,Z3194⟩,⟨(R u15 Z531 15),Z1355,Z2330,Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),Z1528,Z2657,Z3937⟩,⟨Z1044,(R u34 Z1814 34),Z2898,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4050,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1083 18),(R u34 Z1916 34),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z347 u79 79),(R Z4132 u109 109),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1232,(R u98 Z2148 98),Z3323⟩,⟨Z624,Z1406,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3847⟩,⟨Z926,Z1617,(R (R (R Z2721 u55 55) u61 61) u181 181),Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4068 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,(R u111 (R u103 Z1986 103) 111),Z2995⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1268,Z2223,Z3496⟩,⟨(R (R Z694 u16 16) u142 142),Z1478,(R u34 (R u18 Z2560 18) 34),(R Z3907 u107 107)⟩,⟨Z963,(R u34 (R Z1729 u2 2) 34),Z2767,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4086 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1180 u95 95) u119 119),Z2031,Z3091⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1303 18),Z2265,Z3632⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z1508,Z2636,Z3924⟩,⟨(R u82 Z999 82),(R u103 Z1778 103),Z2804,Z4016⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4116 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1212,Z2080,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2335,Z3726⟩,⟨(R u82 (R u65 Z864 65) 82),Z1533,Z2673,Z3942⟩,⟨Z1052,(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4055 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1094 18),(R u34 Z1923 34),Z2966⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R Z4136 u112 112),(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,Z1236,(R u98 Z2157 98),Z3328⟩,⟨(R u15 Z632 15),Z1413,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3866⟩,⟨Z937,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2732,Z3983⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4072,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1150 u31 31) u151 151),(R u111 (R u103 Z1993 103) 111),Z3003⟩,⟨⟨(R u65 Z440 65),Z4152,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1280,Z2228,Z3517⟩,⟨(R u80 Z700 80),(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨Z967,(R u98 Z1735 98),Z2779,Z4004⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4093,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1185,(R u103 Z2043 103),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u15 Z518 15),(R u82 Z1322 82),Z2283,Z3641⟩,⟨(R u80 Z820 80),Z1513,(R (R Z2645 u119 119) u123 123),(R Z3929 u107 107)⟩,⟨(R u82 Z1012 82),Z1799,Z2872,Z4020⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4120 u107 107),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1216,(R (R Z2112 u107 107) u109 109),Z3220⟩,⟨Z565,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2342,Z3771⟩,⟨(R u82 Z902 82),Z1538,Z2681,Z3946⟩,⟨Z1059,(R u98 Z1841 98),Z2912,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4043,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1070,(R u103 Z1881 103),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨⟨Z329,(R Z4125 u109 109),Z329,Z329⟩,Z1224,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u80 Z604 80),Z1398,Z2354,Z3800⟩,⟨(R u82 Z910 82),Z1545,Z2693,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),(R u98 Z1942 98),Z2977⟩,⟨⟨(R u80 Z399 80),Z4141,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1256,Z2174,Z3445⟩,⟨Z643,Z1453,Z2513,Z3899⟩,⟨Z950,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3988⟩⟩,⟨⟨⟨Z187,Z4077,Z187,Z187⟩,Z1156,(R (R u103 Z2007 103) u119 119),Z3015⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1287,Z2233,Z3560⟩,⟨(R u80 Z712 80),(R (R Z1499 u95 95) u125 125),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3916⟩,⟨(R u18 Z974 18),(R u98 Z1742 98),Z2788,Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4098,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1196,(R Z2063 u112 112),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u15 Z525 15),Z1343,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3670⟩,⟨Z830,Z1525,Z2654,Z3934⟩,⟨Z1037,(R u34 Z1811 34),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z1905,Z2958⟩,⟨⟨(R u103 Z336 103),(R Z4129 u109 109),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1228,(R u34 Z2134 34),Z3318⟩,⟨(R u15 Z620 15),Z1402,(R (R Z2378 u109 109) u112 112),Z3817⟩,⟨Z917,Z1551,Z2700,Z3956⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4064,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),(R u98 Z1950 98),Z2991⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1264,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3491⟩,⟨(R (R Z670 u79 79) u109 109),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2539,Z3903⟩,⟨Z960,(R u98 (R u65 Z1692 65) 98),Z2755,(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4083 u109 109),(R u1 Z199 1),(R u1 Z199 1)⟩,(R Z1176 u95 95),Z2027,Z3085⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u18 Z1297 18),Z2241,Z3602⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),Z1503,Z2623,Z3921⟩,⟨(R u18 Z984 18),Z1766,Z2795,Z4013⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,Z1202,Z2070,Z3195⟩,⟨Z536,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2331,Z3703⟩,⟨(R u18 (R u1 Z840 1) 18),Z1529,Z2664,Z3938⟩,⟨Z1046,(R u98 Z1826 98),Z2901,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4051,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1087 18),(R u34 Z1917 34),(R Z2963 u125 125)⟩,⟨⟨Z353,(R Z4133 u112 112),Z353,Z353⟩,Z1233,(R u98 Z2151 98),Z3324⟩,⟨Z628,Z1407,(R (R (R Z2457 u16 16) u47 47) u176 176),Z3848⟩,⟨Z934,(R (R (R Z1628 u31 31) u64 64) u160 160),(R (R (R Z2722 u55 55) u61 61) u181 181),Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4069 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1132,(R u103 Z1988 103),Z2997⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1273,Z2224,Z3498⟩,⟨(R (R Z695 u16 16) u142 142),Z1479,(R u34 (R u18 Z2561 18) 34),(R Z3908 u109 109)⟩,⟨Z964,(R u98 Z1730 98),Z2768,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4089,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2034 u39 39),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨⟨Z512,Z4165,Z512,Z512⟩,(R u18 Z1305 18),Z2269,Z3633⟩,⟨(R u80 Z814 80),Z1509,(R (R Z2641 u119 119) u123 123),Z3925⟩,⟨(R u82 Z1000 82),(R u103 Z1779 103),Z2805,Z4017⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4117 u107 107),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1213,Z2083,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R (R Z561 u79 79) u107 107),Z1381,Z2337,Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),Z1534,Z2678,Z3943⟩,⟨Z1053,(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4056 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1103 82),(R u98 Z1932 98),Z2968⟩,⟨⟨(R (R Z379 u16 16) u136 136),(R Z4137 u112 112),(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,Z1242,(R u98 Z2158 98),Z3351⟩,⟨(R u15 Z633 15),Z1418,Z2488,Z3868⟩,⟨Z938,(R u80 Z1646 80),Z2733,Z3984⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u111 (R u103 Z1995 103) 111),Z3004⟩,⟨⟨(R u65 Z443 65),Z4153,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,Z2229,Z3521⟩,⟨(R u80 Z701 80),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3912⟩,⟨Z969,(R u98 Z1736 98),Z2781,Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4094,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1187,(R u103 Z2044 103),Z3111⟩,⟨(R u15 Z519 15),(R u82 Z1323 82),Z2285,Z3642⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1514,(R (R Z2646 u119 119) u123 123),(R Z3930 u109 109)⟩,⟨(R Z1021 u92 92),(R u34 Z1800 34),Z2875,Z4021⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4121 u107 107),(R u15 Z308 15),(R u15 Z308 15)⟩,Z1217,(R (R Z2116 u107 107) u109 109),Z3221⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2343,Z3773⟩,⟨(R u82 Z903 82),Z1539,Z2682,Z3947⟩,⟨Z1063,Z1852,Z2922,(R Z4039 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
