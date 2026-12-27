import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s2501412 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 126456051843126) (lf 548875) (lf 548875)) (lf 8560118009301034123400) (lf 12322848423588720623630) (lf 3350935)) (node (lf 43433863536647) (lf 97318457409704) (lf 118761685827734) (lf 3506497)) (node (lf 963853893275631750) (lf 136901614297269) (lf 53332287299617) (lf 3252619)) (node (lf 6509830161) (lf 1745097) (lf 1925351) (lf 123155772080156))) (node (node (node (lf 11208302727) (lf 827459) (lf 11208302727) (lf 11208302727)) (lf 129204227498123) (lf 101553310987325458780586000) (lf 3391773)) (node (lf 7674638247921714299016) (lf 819754100241744018) (lf 136903762043093) (lf 3457359)) (node (lf 17044376608779) (lf 103916399648939) (lf 958565) (lf 3383707)) (node (lf 1859747) (lf 127008023044231) (lf 203417436569650) (lf 827422))) (node (node (node (lf 1812045835) (lf 126458199326806) (lf 1812045835) (lf 1812045835)) (lf 12684992683) (lf 14430134419) (lf 3326245)) (node (lf 14161207443) (lf 12685058197) (lf 8265118743802991411352) (lf 3342691)) (node (lf 10478020867438799962124) (lf 68723570860085) (lf 7047274537) (lf 117657408552976)) (node (lf 30239724199943) (lf 14027399305) (lf 66528306077785) (lf 14362632278))) (node (node (node (lf 86321394720907) (lf 16912449637) (lf 86321394720907) (lf 86321394720907)) (lf 1360112928808026126) (lf 48934106587207) (lf 3408183)) (node (lf 30238650327059) (lf 101167352135830) (lf 16980386005) (lf 3375473)) (node (lf 2214846493) (lf 1135011022027194524) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 3288670247) (lf 5436448843) (lf 68727329366077) (lf 113261375242286)))) (node (node (node (node (lf 1335431) (lf 12482797626) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 14027448519) (lf 3514795)) (node (lf 113809185431691) (lf 3691421747) (lf 66526426882133) (lf 3195205)) (node (lf 48932092846103) (lf 136901614280857) (lf 12986944728738332016672) (lf 3449251)) (node (lf 123705863938193) (lf 125358554317000) (lf 1892527) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 8633859947400709554314) (lf 114912858284177) (lf 3440927)) (node (lf 1812127763) (lf 4094074931) (lf 123709622509721) (lf 3342675)) (node (lf 32437673615371) (lf 846779546229620890) (lf 2007269) (lf 3506559)) (node (lf 1482915) (lf 5436416071) (lf 8389599349) (lf 16643981342))) (node (node (node (lf 5033287691) (lf 15033213024) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 7852433491) (lf 3244331)) (node (lf 7748434236364146507923) (lf 31339772796967) (lf 1663131) (lf 3457383)) (node (lf 18144022454287) (lf 8389107765) (lf 108807751456828358694338600) (lf 128652524994576)) (node (lf 88858040197222780681601030) (lf 8560262142083443769480) (lf 1693419988130267224) (lf 1876131))) (node (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 3288719405) (lf 47834326425623) (lf 3211577)) (node (lf 47830836371463) (lf 1515577) (lf 16980385949) (lf 3482023)) (node (lf 53328528793625) (lf 3825606689) (lf 15772246187) (lf 128653061865496)) (node (lf 3825541129) (lf 14027432139) (lf 208915598770236) (lf 15369355310)))) (node (node (node (node (lf 89070240874630) (lf 12483076154) (lf 89070240874630) (lf 89070240874630)) (lf 58827831861259) (lf 1712209) (lf 3457297)) (node (lf 113811198697611) (lf 3959873587) (lf 66526426882121) (lf 3162439)) (node (lf 101715631349911) (lf 33539064487979) (lf 123709555343520) (lf 3219847)) (node (lf 1335331) (lf 56630687883271) (lf 7315726385) (lf 1335326))) (node (node (node (lf 110510650499207) (lf 15369617486) (lf 110510650499207) (lf 110510650499207)) (lf 4094009387) (lf 941365585509941392) (lf 3178785)) (node (lf 5570256915) (lf 7852236853) (lf 136904298930389) (lf 3375457)) (node (lf 102814874558603) (lf 846779546229620890) (lf 1612345848116297766) (lf 9663922192)) (node (lf 1482925) (lf 7047094345) (lf 8389566517) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 136354475212896) (lf 9597722763) (lf 9597722763)) (lf 1433647) (lf 16443416787) (lf 3440943)) (node (lf 117108257235091) (lf 1396146674501828630) (lf 1843405) (lf 3359083)) (node (lf 10551681742394114621454) (lf 95509714816837451367415836) (lf 1117020816129425576) (lf 10200793112)) (node (lf 96218610196615) (lf 13893214411) (lf 136905641238713) (lf 15704809578))) (node (node (lf 25840603766799) (lf 3288719377) (lf 12617996332616565440534) (lf 3506491)) (node (lf 100615582834835) (lf 8120639543) (lf 6510338135) (lf 3391859)) (node (lf 18143888220177) (lf 175925618933792) (lf 7315742797) (lf 10469269532)) (node (lf 12416524455) (lf 1712333) (lf 3129438) (lf 138550143057966)))) (node (node (node (node (lf 4764852231) (lf 138550948364346) (lf 4764852231) (lf 4764852231)) (lf 102816082665643) (lf 5436465169) (lf 3211543)) (node (lf 82209907429036952849055752) (lf 102816619602099) (lf 66526426865689) (lf 3195211)) (node (lf 7969822190145161576584) (lf 1414163272303001642) (lf 128658163130530) (lf 3441021)) (node (lf 811043) (lf 127008023060679) (lf 202317388120112) (lf 548894))) (node (node (node (lf 110511187435657) (lf 138552290541646) (lf 110511187435657) (lf 110511187435657)) (lf 3288702989) (lf 12470386349580669698066) (lf 3195173)) (node (lf 10403094675) (lf 16443154611) (lf 123709622395033) (lf 3514795)) (node (lf 12550627467) (lf 4094124077) (lf 1044962122311188646) (lf 100065222246416)) (node (lf 1368103) (lf 15638012103) (lf 139104933028021) (lf 548899))) (node (node (node (lf 13624270987) (lf 15704342629) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 1745045) (lf 3162419)) (node (lf 1237015) (lf 101717107957911) (lf 1745053) (lf 3539307)) (node (lf 10551960965571011592206) (lf 139100906021037) (lf 59930565173291) (lf 100065759117336)) (node (lf 127005875364007) (lf 15772278987) (lf 136905573990584) (lf 16912769148))) (node (node (lf 43432789794827) (lf 401449) (lf 118211661586583) (lf 3375425)) (node (lf 118209782161559) (lf 8120639529) (lf 6376054815) (lf 3539315)) (node (lf 6509830173) (lf 811075) (lf 110016824868412175078228012) (lf 102265050841116)) (node (lf 15637815465) (lf 44535523139655) (lf 3227907) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128655075131446) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 12322848423588720590862) (lf 3416479)) (node (lf 43433863667727) (lf 97318457376912) (lf 118211594469526) (lf 3522881)) (node (lf 963870385950048390) (lf 101717107875993) (lf 1585320401457315920) (lf 3375481)) (node (lf 87046200935750735069642768) (lf 1876169) (lf 1925327) (lf 10469810204))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 123709085573325) (lf 3490077)) (node (lf 7674638256168252850312) (lf 837768498751226002) (lf 119311441764505) (lf 3490127)) (node (lf 32437673631771) (lf 103916399648923) (lf 1876195) (lf 3408255)) (node (lf 368681) (lf 1035941177416278150) (lf 203417436438578) (lf 1875998))) (node (node (node (lf 5033271307) (lf 128657222615126) (lf 5033271307) (lf 5033271307)) (lf 11611234445) (lf 117661972979858) (lf 3162407)) (node (lf 12013756563) (lf 16443220149) (lf 9150593986187708924056) (lf 3359079)) (node (lf 12684861589) (lf 68723570860077) (lf 66527500754985) (lf 123154966773776)) (node (lf 56628540203047) (lf 15638143177) (lf 66528306077753) (lf 15033172003))) (node (node (node (lf 95117487743115) (lf 16913309820) (lf 95117487743115) (lf 95117487743115)) (lf 11879702699) (lf 52232775721031) (lf 3424567)) (node (lf 47830836371475) (lf 828762948696850582) (lf 15101239453) (lf 3408241)) (node (lf 53328528793629) (lf 4094107697) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 3825541159) (lf 7315497035) (lf 208915598835820) (lf 117659421818926)))) (node (node (node (node (lf 1204363) (lf 113262180548666) (lf 1204363) (lf 1204363)) (lf 32438747488267) (lf 13893198023) (lf 3547567)) (node (lf 96216999387271) (lf 3959857203) (lf 53332287348809) (lf 3227973)) (node (lf 48932092846089) (lf 136901614182553) (lf 1585320401054597152) (lf 3473785)) (node (lf 123705863905425) (lf 1630279) (lf 1695919) (lf 136349911810076))) (node (node (node (lf 13356032135) (lf 117661569302606) (lf 13356032135) (lf 13356032135)) (lf 8633913990596238000266) (lf 123709085573265) (lf 3473695)) (node (lf 3422740499) (lf 7852171315) (lf 136903762043081) (lf 3424599)) (node (lf 10404224881745549475850) (lf 103366643826858) (lf 1892455) (lf 3539327)) (node (lf 1417385) (lf 5973286983) (lf 8121131093) (lf 16912449566))) (node (node (node (lf 2885902347) (lf 15369764960) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 7852466261) (lf 3309867)) (node (lf 46731190509587) (lf 31339772796951) (lf 14161633435) (lf 3539303)) (node (lf 18144022421519) (lf 4094009373) (lf 136904835915977) (lf 136349106503696)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 1693419988130267192) (lf 15435874339))) (node (node (node (lf 918828892453707914) (lf 136355146301546) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719405) (lf 12617996333166656897094) (lf 3359035)) (node (lf 47832447049751) (lf 3825655861) (lf 16980287645) (lf 3506545)) (node (lf 2214846481) (lf 175925887434800) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 7046897705) (lf 1679563) (lf 16980549869) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 5436465229) (lf 3490065)) (node (lf 783705509597364358) (lf 3691405331) (lf 66526426882073) (lf 3211591)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 7181492323) (lf 3375485)) (node (lf 319523) (lf 98530627489893313900199942) (lf 7315529777) (lf 11677319198))) (node (node (node (lf 92919001325703) (lf 126457662455886) (lf 92919001325703) (lf 92919001325703)) (lf 3020251149) (lf 1728595) (lf 3244321)) (node (lf 5570453523) (lf 12416622771) (lf 123709622493337) (lf 3440993)) (node (lf 10537361547) (lf 102816283967642) (lf 1612345848116068390) (lf 9663963152)) (node (lf 1876141) (lf 7047159881) (lf 68727597867093) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 138553498501216) (lf 11476770955) (lf 11476770955)) (lf 26941189349415) (lf 1777877) (lf 3457327)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 2072801) (lf 3391851)) (node (lf 10551960966121102983190) (lf 103916399665309) (lf 1049465172316979368) (lf 10200834072)) (node (lf 100616656707719) (lf 15772262603) (lf 136904835801273) (lf 16643981347))) (node (node (lf 43432789811215) (lf 401455) (lf 119311441748167) (lf 3522875)) (node (lf 118207768879251) (lf 66524279136281) (lf 6510338127) (lf 3424627)) (node (lf 2214830105) (lf 581699) (lf 7315742765) (lf 10940022812)) (node (lf 11342766217) (lf 1941709) (lf 3162371) (lf 102266795671606)))) (node (node (node (node (lf 2617434119) (lf 13825065027) (lf 2617434119) (lf 2617434119)) (lf 96218878664843) (lf 6510223437) (lf 3244315)) (node (lf 79724190736521) (lf 100617462112403) (lf 66526963769417) (lf 3244363)) (node (lf 7969822190145161560200) (lf 1414163272303001626) (lf 827491) (lf 3473789)) (node (lf 1368227) (lf 118210990497927) (lf 202317387923504) (lf 13825064990))) (node (node (node (lf 900812294652502150) (lf 123159664394326) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315267629) (lf 14430150867) (lf 3227941)) (node (lf 12013707411) (lf 12685090997) (lf 136904298930329) (lf 3539297)) (node (lf 1286173) (lf 4094124061) (lf 1908841) (lf 102264245534736)) (node (lf 30239724216359) (lf 13490512009) (lf 1117027413064843444) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417126) (lf 16443416725) (lf 3277107)) (node (lf 30238650343447) (lf 100617327796375) (lf 2072781) (lf 3244397)) (node (lf 1318945) (lf 139100906021021) (lf 59930564976683) (lf 102264782405656)) (node (lf 127005875298439) (lf 13893197963) (lf 1121530463204868280) (lf 100067235512366))) (node (node (lf 43433863536651) (lf 401425) (lf 118761685926086) (lf 3408193)) (node (lf 118209782145171) (lf 8120639513) (lf 6375989279) (lf 3277173)) (node (lf 2214797329) (lf 696387) (lf 130307900154029) (lf 10469531676)) (node (lf 12416524425) (lf 44535523106831) (lf 3260675) (lf 123157516910646))))) (node (node (node (node (node (lf 1138823) (lf 136351656640566) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 12322848423038629232654) (lf 3449251)) (node (lf 81605370723237347941498886) (lf 1466419) (lf 1777753) (lf 3547567)) (node (lf 1253401) (lf 136901614297257) (lf 1585320401457315872) (lf 3408249)) (node (lf 88521223381137) (lf 1745101) (lf 1925295) (lf 15369207836))) (node (node (node (lf 11208351879) (lf 15704342595) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 114912858316945) (lf 3359007)) (node (lf 7674638256168252833928) (lf 1482805) (lf 123709622509769) (lf 3342673)) (node (lf 32437539397651) (lf 103916399583387) (lf 1908965) (lf 3441023)) (node (lf 10773348927599370633250) (lf 1035945575462789254) (lf 203416228479026) (lf 15435874334))) (node (node (node (lf 1812062219) (lf 136353804124246) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 1744981) (lf 3211559)) (node (lf 14161240211) (lf 16443154581) (lf 1728715) (lf 3408231)) (node (lf 6936696433977169445004) (lf 68723570860061) (lf 8121032777) (lf 9664503824)) (node (lf 56628003266567) (lf 14564270217) (lf 66528305946681) (lf 15033720928))) (node (node (node (lf 112709673787531) (lf 128658296356966) (lf 112709673787531) (lf 112709673787531)) (lf 792729753094504590) (lf 48934106488855) (lf 3473719)) (node (lf 47832446984211) (lf 101167352037526) (lf 16980385997) (lf 3441009)) (node (lf 18144022437905) (lf 4094107681) (lf 1630361895557480490) (lf 15369175064)) (node (lf 3825606697) (lf 5167996941) (lf 1711436585663037500) (lf 123156980039726)))) (node (node (node (node (lf 1335435) (lf 117660227125306) (lf 1335435) (lf 1335435)) (lf 58827831894059) (lf 13893165199) (lf 3383707)) (node (lf 113809185431687) (lf 3557187603) (lf 66526963769431) (lf 3293509)) (node (lf 101715094462613) (lf 833265998702641304) (lf 15101272273) (lf 3539321)) (node (lf 88521156264080) (lf 56630687899719) (lf 128658297176238) (lf 138548935098396))) (node (node (node (lf 7305658333200028598407) (lf 123159127523406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 123709085556881) (lf 3490079)) (node (lf 5570224147) (lf 4094107701) (lf 119311441666201) (lf 3490135)) (node (lf 102814874558611) (lf 103366643826842) (lf 57731273252903) (lf 83572547584016)) (node (lf 1482921) (lf 7047028807) (lf 8121131061) (lf 11677319203))) (node (node (node (lf 5033385995) (lf 126458870415456) (lf 5033385995) (lf 5033385995)) (lf 15906349229) (lf 14564368595) (lf 3359023)) (node (lf 46732801187861) (lf 31339772698647) (lf 14094516378) (lf 3309929)) (node (lf 17044242358287) (lf 8389107757) (lf 136904835915945) (lf 138548129792016)) (node (lf 88859811120682653817520134) (lf 12175202411205714526218) (lf 1693419988130136120) (lf 15436374118))) (node (node (node (lf 1171471) (lf 138554169589866) (lf 1171471) (lf 1171471)) (lf 3288719401) (lf 12617996333166656897046) (lf 3391803)) (node (lf 47832446984199) (lf 3825655849) (lf 16980222109) (lf 3539313)) (node (lf 53328528793617) (lf 175925887434784) (lf 1941613) (lf 138548666662936)) (node (lf 7046766601) (lf 15906480331) (lf 16980549821) (lf 128654538260526)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 90068884478223274941366282) (lf 5436465225) (lf 3522833)) (node (lf 82209907429036952849072140) (lf 3959840787) (lf 66526963769429) (lf 3342663)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 352291) (lf 118211393167559) (lf 7047094321) (lf 12214255646))) (node (node (node (lf 110511187370119) (lf 128656685744206) (lf 110511187370119) (lf 110511187370119)) (lf 7315234859) (lf 5839167571) (lf 3326241)) (node (lf 82814444134824463330082835) (lf 12685058227) (lf 136903762026649) (lf 3473761)) (node (lf 12550643867) (lf 1548349) (lf 1612345298024710182) (lf 10939924496)) (node (lf 1876149) (lf 14027399367) (lf 112434676557187076642734132) (lf 12482723875))) (node (node (node (lf 10403045515) (lf 15435874405) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 16443449557) (lf 3506479)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 1843357) (lf 3441003)) (node (lf 10551960966121102983182) (lf 139100906021045) (lf 1117020815994978472) (lf 10939990040)) (node (lf 127005875314855) (lf 13758980235) (lf 136905574121688) (lf 16644333688))) (node (node (lf 43433863553039) (lf 3288719377) (lf 119311441748119) (lf 3277117)) (node (lf 100615582834823) (lf 8120639541) (lf 6510338079) (lf 3473779)) (node (lf 2214830097) (lf 614467) (lf 8389501005) (lf 95667980976156)) (node (lf 15637749927) (lf 1679501) (lf 3187075) (lf 12214362166)))) (node (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 102815948431499) (lf 6510223433) (lf 3293467)) (node (lf 6493974569610265067656) (lf 102816485367955) (lf 66526963769369) (lf 3342667)) (node (lf 1269787) (lf 1414163272302936090) (lf 860261) (lf 3539325)) (node (lf 1400995) (lf 127008023109831) (lf 202317119488048) (lf 14362001438))) (node (node (node (lf 1138699) (lf 14362124374) (lf 1138699) (lf 1138699)) (lf 7315365933) (lf 118211795902611) (lf 3260709)) (node (lf 10403111059) (lf 12416622741) (lf 136903761928345) (lf 3162467)) (node (lf 33537051025421) (lf 8389107771) (lf 8121032807) (lf 9664225296)) (node (lf 56628003282983) (lf 14564335817) (lf 1135041811574325428) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 16643981413) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 1761367) (lf 3309875)) (node (lf 47830836387863) (lf 828762948696850582) (lf 1679517) (lf 3342701)) (node (lf 18144022470681) (lf 139100905971869) (lf 58830516477995) (lf 10201096216)) (node (lf 8486285992611741450374) (lf 15772246155) (lf 136904768684216) (lf 102266258800686))) (node (node (lf 25840603750407) (lf 97318524526737) (lf 972895731106496662) (lf 3440961)) (node (lf 118209782145159) (lf 94300641405253634983526424) (lf 1843297) (lf 3309941)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 1067481769849749676) (lf 113260167282716)) (node (lf 15637881001) (lf 43435743043599) (lf 3293443) (lf 12214640694))))) (node (node (node (node (node (lf 1204359) (lf 138550679928886) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 14027448523) (lf 3482023)) (node (lf 96216999387275) (lf 32439284441139) (lf 53332287348821) (lf 3178821)) (node (lf 48930482233367) (lf 136901614297241) (lf 1585320401457250336) (lf 3424633)) (node (lf 123705863938201) (lf 1876181) (lf 1892559) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 16643981379) (lf 11208417415) (lf 11208417415)) (lf 129205167022219) (lf 123709085573321) (lf 3408159)) (node (lf 1204243) (lf 3825639475) (lf 136904298930391) (lf 3277139)) (node (lf 32437673615379) (lf 102816351084699) (lf 1941733) (lf 3473791)) (node (lf 1384611) (lf 1646665) (lf 2007157) (lf 15704342558))) (node (node (node (lf 2885804043) (lf 138552827412566) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 5973385299) (lf 3162411)) (node (lf 14161436819) (lf 1499191) (lf 1728667) (lf 3424615)) (node (lf 18144022454295) (lf 4094074909) (lf 8121032745) (lf 126453501706256)) (node (lf 56628540137479) (lf 15638012041) (lf 66527500640313) (lf 1335397))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 52232641470535) (lf 3522871)) (node (lf 30238650327047) (lf 100617260679318) (lf 15101173917) (lf 3457393)) (node (lf 2214846489) (lf 4094042145) (lf 130307900137643) (lf 126454038577176)) (node (lf 7046832169) (lf 7315529805) (lf 208915598835772) (lf 11677769774)))) (node (node (node (node (lf 1335443) (lf 123157785346106) (lf 1335443) (lf 1335443)) (lf 58827026554891) (lf 936862535504150670) (lf 3244303)) (node (lf 113811198713999) (lf 32439284424723) (lf 53332287348761) (lf 3342661)) (node (lf 88520954929289) (lf 1531963) (lf 15101272225) (lf 3187075)) (node (lf 123156108116120) (lf 56630687948871) (lf 7315726417) (lf 286750))) (node (node (node (lf 84122371432583) (lf 13825253454) (lf 84122371432583) (lf 84122371432583)) (lf 3288703019) (lf 123709085524113) (lf 3522847)) (node (lf 3422773267) (lf 7852204085) (lf 136903762043033) (lf 3318163)) (node (lf 10537361555) (lf 103366643761306) (lf 1612345848116297798) (lf 85771570872336)) (node (lf 1876137) (lf 5973352521) (lf 8389566549) (lf 11678277678))) (node (node (node (lf 5033517067) (lf 128657893703776) (lf 5033517067) (lf 5033517067)) (lf 8707709976289488486540) (lf 1745107) (lf 3408175)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 1843413) (lf 3342697)) (node (lf 52228882915351) (lf 8389107741) (lf 136904835670185) (lf 85772107743256)) (node (lf 100617059377319) (lf 12175328511995280900106) (lf 1693419987324829752) (lf 15704342563))) (node (node (node (lf 25839664226311) (lf 138555109113976) (lf 25839664226311) (lf 25839664226311)) (lf 3288719401) (lf 12617996333166656798742) (lf 3473723)) (node (lf 84023517546404981246148614) (lf 3825655833) (lf 1135030265628426396) (lf 3359091)) (node (lf 6509830175) (lf 175925887369248) (lf 8389501035) (lf 10469228572)) (node (lf 11879653543) (lf 13758980237) (lf 139104597409980) (lf 136351119769646)))) (node (node (node (node (lf 2617368583) (lf 136351925076026) (lf 2617368583) (lf 2617368583)) (lf 90068884532266470469812234) (lf 6510223439) (lf 3490067)) (node (lf 82209907429036952849072136) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3162443)) (node (lf 7969822186296669536392) (lf 32439015923739) (lf 126459139874978) (lf 3416479)) (node (lf 417827) (lf 113812943986823) (lf 202317388120144) (lf 12482723870))) (node (node (node (lf 92919001391241) (lf 136353267253326) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 5839151123) (lf 3178789)) (node (lf 10134659219) (lf 12148170901) (lf 136904298930377) (lf 3490145)) (node (lf 12550627475) (lf 4094124085) (lf 15638257831) (lf 95667175669776)) (node (lf 1026919682631073954) (lf 14564270279) (lf 139104933028053) (lf 12483584058))) (node (node (node (lf 11476787339) (lf 15436914790) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 2007253) (lf 3522863)) (node (lf 954862087519248530) (lf 101717107957927) (lf 2072789) (lf 3457387)) (node (lf 10551960966121102950414) (lf 103916399599773) (lf 1925227) (lf 95667712540696)) (node (lf 100617059360903) (lf 129206375243915) (lf 136905574121656) (lf 16912449571))) (node (node (lf 25840603750411) (lf 401453) (lf 119311441649815) (lf 3350935)) (node (lf 118207768879239) (lf 3825541145) (lf 6376054863) (lf 3506547)) (node (lf 53328528777233) (lf 680003) (lf 8389500973) (lf 100066027552796)) (node (lf 12416589993) (lf 1695823) (lf 3195139) (lf 113261912113206)))) (node (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 129205167038635) (lf 6510223377) (lf 3375389)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 123709622509781) (lf 3359055)) (node (lf 17044376608787) (lf 1414162721943142426) (lf 893029) (lf 3359103)) (node (lf 1466531) (lf 118211393151111) (lf 203417436569682) (lf 15033171998))) (node (node (node (lf 1006739467) (lf 15369683030) (lf 1006739467) (lf 1006739467)) (lf 11879686315) (lf 14295916691) (lf 3309861)) (node (lf 12013723795) (lf 16443187381) (lf 9150593986187843240136) (lf 3309923)) (node (lf 10477894764999764770828) (lf 33539064504349) (lf 7047274569) (lf 113259361976336)) (node (lf 56628540153895) (lf 15638077641) (lf 2039929) (lf 14362001443))) (node (node (node (lf 7453250302387237781643) (lf 16644874360) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 52232775721043) (lf 3359031)) (node (lf 47832447000599) (lf 101167352135846) (lf 2072733) (lf 3285391)) (node (lf 18144022470673) (lf 139100905906333) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 1384489) (lf 1053955576194228362) (lf 2072701) (lf 11677491246))) (node (node (lf 43432789794823) (lf 97318524493969) (lf 118761685926038) (lf 3473729)) (node (lf 819738705199775878) (lf 101717107974297) (lf 53332690018385) (lf 3342709)) (node (lf 6509830169) (lf 1679561) (lf 1135037413527748780) (lf 117658213859356)) (node (lf 15637749897) (lf 12322848423588720623686) (lf 3326211) (lf 15369420854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c63a182750fc9 0x1cda439c51f0af1 0xffa43ac27b04e6 0x14ba43bc41709e6) (w 0x14c243cc37306f2 0xe2243dc1930332 0x9ec3a5487d877a 0x2206038825c90ff)) (q (w 0x1892441c7210d85 0x14f442848858e42 0x12743b34887909a 0x19e2445c53d1113) (w 0x15c049488d8e42 0x1a0e3058682911f 0x2224426489186e2 0x1824340488990ce))) (q (q (w 0x1c1a449c62d06e2 0x225e33e88958e12 0x226638387090dc9 0x130a44dc27b06e1) (w 0x12b41c444c3877a 0x1936390864c913b 0x1c1e38387090d65 0x13d4284489f8a12)) (q (w 0x14f42e448a182de 0x229644286b09147 0x1c7c2f848a782ae 0x1c8438148a98c1a) (w 0x22b6390871e9157 0x1424457c5f10d62 0x14bc44187029163 0x19aa459c53d1146)))) (q (q (q (w 0x107c398466b8e42 0x22de30386c8916b 0x22b438148b98a6a 0x197a45dc5f1115b) (w 0xba417048ab9156 0x22fe39086e0917b 0x17c42ce88c18e3e 0x109421483889187)) (q (w 0x231e305862e918b 0x15e431d87010db5 0x184e35c86128af3 0x1b82464c1c304b5) (w 0x9cc1b848cb8c9a 0x1ca639485f0919b 0x233e2f8860b0e55 0x1ba4315462f8c5e))) (q (q (w 0x6e417348d18ca6 0x3dc24048d38a6a 0x144141824e91ab 0x6dc02b80910112) (w 0x83412e4051801a 0xa0e3c98797049f 0x235e0b7816b0e85 0x142446cc5c70b39)) (q (w 0x19e435886e106e2 0x1966387865891b7 0xdaa46ec2f1059d 0x151c2cc48df867a) (w 0x8401d48e184de 0xed41de84808077 0x1b0e45f86c291c7 0x1772472c66b0cf1))))) (q (q (q (q (w 0xd6c19648e7895e 0x23ae3e0801091d3 0x44a476c60d0e25 0x1ae435b48ef8606) (w 0x1a82479c68111e3 0x1ae435146a18dd2 0x23d630286628d47 0x19ea452c8a50a0d)) (q (w 0x19b247bc7150e2e 0x1f64008466d8e2e 0x23ee3e2801091f3 0x1a3a3dbc7b70021) (w 0x23f6320837d0c02 0x138447fc4270711 0x23fa480c51109ca 0x1c942f848ff89a2))) (q (q (w 0x12cc27283888e4b 0x199a481c9010972 0x13841c448cf919e 0x128c44e44e189ca) (w 0x139630386528947 0xb4a44ec67f04be 0x13e4423490585d2 0x13e441549078f56)) (q (w 0x13dc3ce49098f36 0x42484c90909f6 0x1c8432f47c98f92 0x22ae45582d29217) (w 0x2436169890b0cf1 0x243e28d851f0abd 0x1892355c7090d55 0x18a2312c59d117e)))) (q (q (q (w 0x1ecc00848bf91ea 0x194c37487268f67 0x244612f86538be2 0x211232bc60b0cad) (w 0xe22489c7f905e2 0xa4416a491589b6 0x246638b8714922f 0x1762304c6090c59)) (q (w 0xbc4428462d895e 0x1c4431c491b8ff6 0xe22334c1a50cd2 0x1f040db491d899e) (w 0x1a1c1be47c1907e 0x218c3ec81b6923f 0x69430086408fb3 0x180c37885a28c03))) (q (q (w 0x13e4278879e8c07 0x190609c832e89e3 0x23cc1b74921843a 0x2496220847e9247) (w 0x249e0cd819f05cd 0xdba2bcc5790349 0x1c8434f489d913a 0x11640a180d68d3f)) (q (w 0x13e43f141438582 0x13e441f42c18f26 0x13ec3c949298f46 0xcec3c6492b8fc2) (w 0x223438f492d867a 0xd3c38fc5f106de 0x204c19d8786911b 0x1dd41a787f0925f)))))) (q (q (q (q (q (w 0x1e241a7886c9263 0x24d629e85329267 0x24de3d484fb106d 0x24e63d484f91089) (w 0xbf2449c89302ad 0x4217ec85d0cd2 0x249c00846698f5e 0x1ef63de8010924f)) (q (w 0x13c441d84f50f39 0x213427a87a49277 0x24fe28987a6927b 0x13d44a0c513109d) (w 0xadc06b4943927e 0x1e8c27a884a856f 0x1f1427a8790928b 0x97c46881568f8b))) (q (q (w 0x7760cd81dc91a3 0x55a4a3c2b90545 0x14a42eb49498c5e 0xa7c170494b8a4a) (w 0x181c373494d81e2 0x1f8c24687ee929f 0x1b4639086d092a3 0x22642e749538e06)) (q (w 0x83418e49558b2e 0x10cc23e4957868a 0x232c2cc49598716 0x256e38486f29197) (w 0x27223ec48508f9 0x1bba4aec05300ae 0xfac1ef47218e42 0x16a42f3495f899a)))) (q (q (q (w 0x258e30586f892c3 0xdb24b2c39f0059 0x1b8247bc5e711ee 0x1c5c33049678e42) (w 0x23b437746618de2 0x173a4b4c5e711db 0x14f44aa496b8e06 0xaec19649558ade)) (q (w 0x19e41b6496d8566 0x2396472831a92df 0xcb419982410451 0x18dc38785f28483) (w 0x83c4b8c1a50006 0x13d43d34973840e 0x16a43d44975909e 0x25e638b86f092ef))) (q (q (w 0x1b124bdc44112bd 0x21aa378c6f10e2e 0x25dc3d5497d85e2 0x17d42f9800292ef) (w 0x17d648c86e28be7 0xc624bfc5a90b45 0x1c5c32749818522 0x261614882d09307)) (q (w 0x261e17782f10ed5 0x262640b820d0fdd 0x157a4c5c1c305a5 0x70c130498d8ade) (w 0x182e3058672931f 0x14d2339c2f1106d 0x148c28b49918386 0x19ac38945178342))))) (q (q (q (q (w 0x2656199880e9327 0x1e7a4cbc6610b45 0xdc24ccc82d09f6 0x9d42ce499b85e2) (w 0x14f42e7499d883e 0x2686303867e933f 0x266427984f50f35 0x1b9a4d1c3d91333)) (q (w 0x1d8a373c3711342 0x1e524d0c75109ea 0x16924d2c7fb09ea 0x19e41b849a78522) (w 0x26ae26b89149353 0x1f9443888cb04b9 0x4dc22084cc9197 0x1f163e28010935b))) (q (q (w 0x26be3f284f50f25 0x26aa4d8c3db0999 0x1ba436b49b3872a 0x1b4a337c66f0daf) (w 0x19bc2b049b58e2e 0x1144221466f863a 0x26061068980936f 0x159437987090da9)) (q (w 0x182c18c46f38b3e 0x26ee4a7899c9373 0x159412e89830da5 0x181433182ce8da7) (w 0x1a1c38786969307 0x20e2343c37d079a 0x133c47f46978b52 0x13324dfc511137b)))) (q (q (q (w 0x67412043d987b2 0x15bc2f442418666 0x11fc1db83a29383 0xe5424049c38906) (w 0x15bc2cd49c5894a 0x1b1e38486c6938f 0xe22384c4d10711 0xac20749c988a6)) (q (w 0x258c2d249cb804a 0x15642cc49638cce 0xe222acc25b0a62 0x120a24fc49f094a) (w 0x12dc1c449cd873e 0x274614282e6939f 0x144c30686ef0b3d 0x15ac2c085168ddf))) (q (q (w 0x2756268849e93a7 0x17542ee82bf0b79 0x2766267870893af 0x276e2d484930b99) (w 0x168a4eec2850665 0x25a6148834512d2 0x277e29d85a70ba9 0xba44f0c53b0bb9)) (q (w 0x1944364855893c7 0x183430286070dc2 0xb4c32f86630cca 0x15660e182f30a7a) (w 0x17542ec81fd0aa5 0x156613a85588c0b 0x772303c4e504b9 0x197e170860d83e2))))))) (q (q (q (q (q (q (w 0x1d54008466385ce 0xa1c14789708ccb 0x1d56227847e8d93 0x275a0d3c1a70021) (w 0xe224f2c5d50a52 0x83433749e7877e 0x27a61f885108cdf 0x17524f5c8fd0349)) (q (w 0x248c28249ed8a9e 0x27be20f85089247 0x2352375c6b90dd5 0x7f42ec48d58946) (w 0x1c439c49f18baa 0xfd405049f38fb6 0xfac26649f587e2 0x13e406e815293ef))) (q (q (w 0x17c445685cc93f3 0x22bc28248ad8b52 0x27f6253847e93f7 0x22fe16888bf02ad) (w 0x16924ffc34f06d9 0xe2218bc565062e 0x273a259c4b90966 0xb0c19549cf8962)) (q (w 0x48c0a94a018572 0x127444f85ce9407 0x57c3a7489f8a7a 0xa244f54a058e5a) (w 0x1bac35b4a07886a 0x14fc20e85968d6f 0x69422588fc8dd7 0x282619a832e91fb)))) (q (q (q (w 0x17a505c4170b2d 0x7bc0ee4a0d80c2 0x28460b48756941f 0xb92509c7230be1) (w 0x1cda50ac1d30606 0x1c5c3914a178142 0x178c38ac5f10e2a 0x1a3e347837c8e47)) (q (w 0x14ba50cc7130bc9 0x1ab250dc5970d86 0x182c39546ad8d72 0xc7e2f8831f143b) (w 0x199a50fc68313fd 0xb4439586678d0a 0xa423f4a218be2 0x5fc4fd4a2388f6))) (q (q (w 0x289e19587dc944b 0x11ea514c66705a9 0x11ea515ca230746 0x105c2cd4a2d890a) (w 0x28c62538604945f 0x77245dc8bb1145 0x28ce16f82e1004e 0x54a51ac6c70a5d)) (q (w 0x23042f84a3781d6 0x28e629e852e9183 0xdf251dc1f705c9 0x17d42f1468b8d16) (w 0x28465088792947b 0x1ebe3d7801101e6 0x179a0fac1f50aa5 0x7d41724a3f8b4e))))) (q (q (q (q (w 0x1a36346837c9483 0x1e4a521c7070b91 0x3cc3ab4a4582de 0x291e242849d08fe) (w 0x17c2524c1390999 0x3ac1684a1d943a 0x293645d87ea9497 0x21da50eca1d0635)) (q (w 0xe7423d4877871e 0x29460398154949f 0xea529c2ef06e1 0x2ec15b403b83e6) (w 0xa8e0cf82a28177 0x16f215bc5290b75 0x68428c45bb8a52 0xa860cf82a08343))) (q (q (w 0x8a2115c19d0455 0x149c2be4229833a 0x154629285508a33 0x15522a9c5250aa5) (w 0x149c2bf45558a4a 0x15f60cf89468a4f 0xf3a10ac1950429 0xdd41e643cf86ea)) (q (w 0x85e0ca8216879b 0x16d22a4c51d0a91 0x65c14b457f8a42 0x7260c981c8852f) (w 0x84a21cc3770871 0x64c0e64213832a 0x72e0c981ca839b 0x14521c9c3730725)))) (q (q (q (w 0x3d450a45158332 0xbf63e982fc8b6b 0x281a2dec19512e5 0x17f4001494786ee) (w 0x17fe2ff80028bfb 0xa2fbc5f70005 0x17ec00145f98bf2 0x2d630b80b48007)) (q (w 0x6922fdc6370349 0x18ec0d246178c72 0x18e631e81a48c6f 0xdf20d2c63f0349) (w 0x1cac2f8437d8d12 0x17c639385f08c77 0x1842310c7170c41 0x1ae431146118dd2))) (q (q (w 0x2d635c80b48c47 0x1af230ac6850c29 0x1c3c348463d8e1e 0x190e38786428c7f) (w 0x1a62323c70f0c8d 0x1c442fb46858e22 0x185e38886168bef 0x17e21bec71106f9)) (q (w 0x1c0431b45f98e02 0x1a26380868a8c6f 0x18e2001c6df0005 0x1abc30e46398dbe) (w 0x17f635785fc8c3b 0x18d2345c6af0d19 0x19dc2ff46358cee 0x66e0cd80108bff)))))) (q (q (q (q (q (w 0x420d4c1a90021 0x67400841918322 0x67e0cf8010833b 0x4233bc7c70021) (w 0x1f34008468d8f22 0x1a663b980108d23 0x42357c7d50021 0x1cd400846b98fa2)) (q (w 0x2600481b68023 0x6da006c00d036d 0xde428a400f801e 0x148c0d041b78a36) (w 0x145627c8a368343 0x1a2a291c197128d 0x172a35ec4910912 0x1c0c2cc85e506c6))) (q (q (w 0x284c454894f1232 0x840ee46df8be2 0x34004819e8dd3 0x1c3e19d836c8e03) (w 0x198a02dc05b0451 0x902388c0070182 0x19e238bc00b018a 0xe2c20747279152)) (q (w 0x1cd6341836e8e57 0x17c23b9c8c10b35 0x1e463f6898d0dae 0xdc23e3c34d0c01) (w 0x17d42f247cd8e4e 0x1f4633c836e8beb 0x1f561b888970b9d 0x19a2354c5ff0d51)))) (q (q (q (w 0x225e006800f0012 0x1dca45ec2851179 0x15404947738ade 0x1ca43048152928f) (w 0x281e1c583fe92e7 0xdb250ac7150bcd 0x1fa448e47278e4e 0x281e503847a923b)) (q (w 0x167a51bc0d90901 0x254c4c64a558b4e 0x254e2d485131146 0x27aa52bc62f14a1) (w 0x165a52cc5770aea 0x169c2ec4a5b9182 0x1c7a52ec5e705d2 0x31c3884a5f867a))) (q (q (w 0x474142832c8e23 0x225e3f4889694c3 0x13ae27584ed0711 0x105c276ca450a0d) (w 0x299648c85e294c7 0x151c2ce81e50b95 0x29a62b785e294cf 0xf7a535c0f90901)) (q (w 0xb2c14b43df87da 0x167c059843887db 0x1241e74a6d8b42 0x27a1e7c40307fe) (w 0x3dc50843ef87de 0xe2c24047af8f5e 0x29be0bc87749423 0x13ba367c6010d9d))))) (q (q (q (q (w 0xe6423d44ef8266 0x291652289fa94e3 0x168453680b30d51 0xf42e081c70b3e) (w 0x19a43ed852f0a6a 0x11ec51180f90716 0x1eb43ef8a4708fe 0x1d5c24a848d090a)) (q (w 0x23c453140b3893a 0x16a453441c78e52 0x291e05d81168d53 0xa82531c3a10901) (w 0xccc1978a6d856a 0x29d61cd838894e7 0xcba452c8a502a5 0x29e61138a778262))) (q (q (w 0x69238bc0c70e2d 0x15d42cb4a7b84ee 0x24c450a4a7d8826 0x16a40e387e509aa) (w 0x168a498c7ef0fe2 0x134c4984a158866 0x35a0e3c1c70fca 0x2de08c811b016e)) (q (w 0xe22498c6010dfd 0x85253fc4dd09b2 0x141a540c6370c92 0xe6c24048af915e) (w 0x2a1614a85a29507 0xa8a543c8f10a0d 0xace17382e50566 0x27ec17484850bb1)))) (q (q (q (w 0xba41b84a8986da 0x2a3620b85069517 0x11c2547c72911e2 0xe22548c43701c6) (w 0x298a250c4ab0942 0x12d41c44a6381fa 0x5bc28344b5897a 0x2a4e22b89d6897b)) (q (w 0x21f622983f110f9 0x281a54ac54b13ad 0x12f2503c3cb098a 0x1f9420b872911e2) (w 0xcf41b644bd8f26 0x2a6619e836e952f 0x175a171c28505c5 0xa8254dc5b90602))) (q (q (w 0x2a76195832f0186 0x285a54fc53b0b2d 0x89c036807300d6 0x15ac1338157043e) (w 0x12042b6859d01b2 0xee41e383bf153e 0xefc4eb4a178a76 0x164c2f44aa18702)) (q (w 0x22a4389834f111a 0x17fc34e4aa382b6 0x100c1e7807900fe 0x1f721e7c38f1522) (w 0x281c06c8a171406 0x2a8c1e787e30902 0x14ec1dc815b14fa 0x1f7c55089d70a22)))))))) (q (q (q (q (q (q (q (w 0x13543ba87f10f5a 0x182445486e10a2e 0x1fac39486ad0d46 0x133c268891d152a) (w 0x155c3f481c7097a 0x191c10943cf8f26 0x15bc54f47dd8bf6 0x2a844eb85111546)) (q (w 0x13543ba87f10fda 0x134448e88a90dc2 0x1fa40e384bd099e 0x256c2cf43cf879e) (w 0x134c1e74a078e4a 0x13444e743cf897a 0x71c1e787e9142f 0xa7c17341c7897a))) (q (q (w 0x12f616185ba879f 0x247253ec0370231 0x16ea54ac381070a 0x15aa551c553035a) (w 0xd7c44b4aa58796 0x15b42f7435d86ba 0xd761ae8a6e86bf 0x142244bc0db02a5)) (q (w 0xfc41c44a6f82fe 0x1d5c2478a6e954f 0x19c04e4a6f860e 0x165c1ae835e9553) (w 0xd7e35886e10a0e 0x2aae0e385830fc1 0x1a1a556c4851489 0x178c2b085af009e)))) (q (q (q (w 0x2ab655687e48d0f 0x2abe1c085b70c09 0x19a604680890cd1 0x167c2d282ab0afd) (w 0x71c2c387e09563 0xf414985fe9567 0x1ebc34a85a50fb6 0x12041c9843301f2)) (q (w 0xe2c1d5801d08f6 0x1eb43ef852f0a62 0x15bc3434ab58fc6 0x71c3ef87e70f22) (w 0x284c4da88a90e26 0x1ebc4fd46878fda 0xdf4207844b07b6 0x1104349859f0cd2))) (q (q (w 0x11ec24083930866 0x14bc298838b003a 0x71c3f087df0fce 0x1c944ad86c70fc6) (w 0x10cc4d9847a8f5f 0x14ec2ea85a70b3e 0x1cdc34387f10f5e 0x104420d841d083e)) (q (w 0x1c94358895b09da 0x160c3f685131152 0x71c3f087e90fc6 0xcd41ae836e8e6f) (w 0x19e41af85ef0b26 0xf8454f435f8ada 0x169c34385d50f5f 0x1e442b785e30dd6))))) (q (q (q (q (w 0x22a438986e10a26 0x2522375c7ed0fd6 0x1e4c0b189fb08ca 0x103c26f806d0eea) (w 0x11961c581c70fc2 0x148a1afc8a906bd 0xa1416f87db037e 0x169c2e8859f0b42)) (q (w 0x15c42b9854f06be 0xf2c1e8855f0712 0x14c41c681b908ca 0x1f9c3f4853b0a5e) (w 0x1b1c28981c70fc2 0x284c4da872512b6 0xe362ca837086bf 0x22a435886790a0e))) (q (q (w 0x14bc3ba817905d2 0x1c94363846509be 0x8441ae8a2688cb 0xe4423085f313f6) (w 0xd7610187ad0fbe 0x163c2918a6f0fb5 0x247c1ae852f0a82 0x15c42b983a703f6)) (q (w 0x157c2b283890792 0x11941e583d10816 0x168421a8437050a 0x17542ee85a70b3e) (w 0x1bac3f88aaf06be 0x144c3ef87e70fd2 0x256c36388a90d62 0x1fb450989b50e4a)))) (q (q (q (w 0x1f843f587370b06 0x104427641fb838e 0x2acc45486b103f6 0x3220fdcaad0fca) (w 0x1c1c28240c981a2 0x1a4c20d837c81a3 0x2ad400e85070726 0x167c2e0852f0a62)) (q (w 0x127405987570866 0x2914242849b092a 0x144c0e387df0fce 0x256c36388a90d62) (w 0x11743f787eb0e4a 0x166411785608167 0x1a2c0f181a50ae6 0x16ac2d685cf0a62))) (q (q (w 0x293429e841d0836 0x144c3d687df0fce 0x1b1c45487030dc2 0x1fac50989b50e4a) (w 0x1ac405989510a06 0x2acc3f687ef1152 0x2ce0fd87e51556 0x7ee13b82790c01)) (q (w 0x6fe2a181bf0a61 0x17ca1aec0eb02ad 0xa5a1afc5fb015e 0xa142d242978cb6) (w 0x119638185c888c3 0x1772276ca430a11 0x175a291c54d0616 0x27c418284751482)))))) (q (q (q (q (q (w 0x17461c285188a87 0x19e4284838d0b9d 0x1c9445488f1112a 0x1adc2ce438d8e52) (w 0x293232dc41f13de 0x121450b87ef0b52 0x1fc42c380b30fd2 0x1a1a35bc1c70fc2)) (q (w 0x1fbc1d389e50f5e 0x1adc26886a9123a 0x17c43c88919129e 0x2cc54a85131426) (w 0x1fb42b785870fd6 0x1fc40e387e10b06 0xe22059c0b309a6 0x21f42ea41c788ae))) (q (q (w 0x144425b84e08d0f 0x1ade305831c896f 0x16ea211c423139d 0x1c1e2eb86eb88aa) (w 0x120239bc91b0b95 0x191c10b4757873e 0x88c19747918bf6 0x1eb625484808f27)) (q (w 0x17a23d7c2fb1009 0x151c52c47e1868a 0x16a440247e58a8a 0xbd41a4836c8fcf) (w 0xdb415785e68fd3 0x9b42fd47eb8692 0x138c1c447ed84d2 0xad4199491f89ce)))) (q (q (q (w 0xcec3e84951865e 0x343d947d19152 0x167a4d9c7ff001e 0xbe430049ef8b52) (w 0x290609a832e944f 0x1c224d9c0091365 0x1ffc4d94a4388a6 0x291627384b29367)) (q (w 0x1f56139853d0fa9 0xbbc48d84af0ec5 0x29be2c589ae949b 0x266254ac5870f49) (w 0x27444d24a9f8b0e 0x12044a2887c9557 0x2ab64cc893b073e 0x2aaa559c2e71349))) (q (q (w 0x1c8412f85a50386 0x2aae37686e10cae 0x2aac4e389ab0f55 0x234398841f04ea) (w 0x2ab420789cb00da 0xe7c3cf894506fe 0x25d42c589af0866 0x24ec4e685831286)) (q (w 0x2ab64cc8587127a 0x1cc413a8aab1339 0x103c4e5806d011a 0x128c3d484c30a7a) (w 0x26bc4a18aad0942 0x161c2c58583127a 0xe7c240879f128a 0x26644e6843b0866))))) (q (q (q (q (w 0x102423d44c39276 0x26641c4843b08a6 0x109421489451276 0x2f43e244099332) (w 0x22cc27f8a1a955b 0x1ea429e851312ee 0x2ad62c1897489ff 0x103a337c3450cdd)) (q (w 0x2ade1cf89cd0046 0x4dc3cb89430cdd 0x2702337c557023a 0xd161a289571326) (w 0x19bc3e281390f2e 0x19be08e893d0ade 0x29fc3b784cd156a 0x26ac3d5858b135e))) (q (q (w 0x102455b8587128a 0x13324c9c93b1332 0x120c2078089155a 0x24ec55b8993072a) (w 0x28d24c9c4091332 0x15844f286d50a76 0x80c3d5856f09fe 0x194263805f09b6)) (q (w 0x160c1c489751286 0x103c1c5839508e6 0x24f43cf89450112 0x10ec20489990b0e) (w 0x103a032c93b1326 0x264a27fc39f011a 0x1f124c9c93b0882 0x24ec27f899300ca)))) (q (q (q (w 0x97a032c4091332 0x22ac4cf49938372 0x162c49e89af0386 0x22ae17989990b0e) (w 0x1ea424180d9090a 0xf4449d847b0942 0x267e4a2899900ca 0x24ec07d80fd0f89)) (q (w 0x28d44cf89a4946b 0x11ec24184ad1342 0x26641ca806507b6 0x12843d4499f9276) (w 0x2ab629d853d0792 0x26ac03284c5133d 0x102c4cc499f928a 0x254c3d44ab580ca))) (q (q (w 0x110423d84850942 0x1ea424e89529573 0x1b1c2984abb8f56 0x26340e186d5157b) (w 0x250c1c489a5155a 0x120421d8a35003e 0x26bc55d84a108f6 0x1f1446a89a10b16)) (q (w 0x1e7c49d89451572 0xf6c1e883cb0812 0x1944d189751332 0x24f455a899f0f56) (w 0x107c4aa4065953e 0x1e7c51a89a505e6 0x25d43d580650e62 0x12843d48483090a))))))) (q (q (q (q (q (q (w 0x24ec23d84a31342 0x114c2774409928a 0x266420483db099a 0x251a204c93b08f6) (w 0x133443e840f156e 0xf44277c47b0b16 0x266449d89450812 0x2a4c2ea440980ca)) (q (w 0x29fc337876e928f 0x25142c584cd135e 0xe7c4ba87ab0a56 0x24ec4cc8409072a) (w 0x10264cc84090816 0x19be4eb8aa30c09 0x14f42cf89670b2d 0x167a4aac7a912ee))) (q (q (w 0x169c2ed46f18de2 0xe242508aa092cf 0x24ec21d894507e2 0x2aac32b8992933f) (w 0x11d413a89c70dda 0x162c036866f135e 0x25141bf83d1081e 0x10ec219852b1332)) (q (w 0x81c30049939276 0x1a542c589af037a 0x167c00e85b10726 0x1b4439085310ac2) (w 0x286c2cb86e11106 0x1e3c4cc83f709e2 0x194398841f0f42 0x27922d8c56f0f3e)))) (q (q (q (w 0x12841d385b10a76 0x25144cf89930712 0x1cc420f89550876 0x1eac2b7879f00ca) (w 0x10cc49d894312ea 0x11cc33745b18812 0x15bc4aa85b1072a 0x10cc21d8943083e)) (q (w 0x24ec4a289750812 0x194398879f1332 0x2662204c7ab0a56 0x160c20445b18b06) (w 0x7b447e44099332 0x26742b885730556 0x167c2d280970a16 0x184c47886e10ac2))) (q (q (w 0x195432689b512f2 0x1e643c782830c9e 0x83413a841f0f42 0xa5405a41ed8f2e) (w 0x17e434480cb024a 0x1bcc37b83cd0d36 0x1ea434385a70b3e 0x26742cd853d0ae2)) (q (w 0x107c3d087990f1e 0x1a6a05ac20d04ea 0x15cc1e682ab0c6e 0x167c2d281bd0ae2) (w 0x1c8412d85610aca 0x1bb437086570da2 0x2d406c88e28197 0x1bc20780cb077e))))) (q (q (q (q (w 0x1e5c10681ed00da 0x9d43d0878f07ee 0xa82037c177074e 0x17b42dc832d05b2) (w 0x12842ea85dd0902 0x2d629d853d0f52 0x80c092c9dd0b49 0x267437080cb0e42)) (q (w 0x9d43d0878f016a 0x136c26f876f00de 0x10cc1fb84c71356 0xb4a037c03d0882) (w 0x169c174859f0cc2 0x14c205ac5d50bba 0x2d429d899d0d86 0x26940e185590f52))) (q (q (w 0x3f406c84751342 0x1bc3e284c301ee 0x26644a2858b135e 0x25d403287310f3e) (w 0x24ec4a184410866 0x1022037c4090b62 0x266403783951356 0x1be26289451276)) (q (w 0x142c55689bb0d69 0x5dc242887d078a 0x137c1ca876f08f6 0x251420f89ab09b6) (w 0x1cc43cf89991276 0x29bc037840900ca 0x1964cc8a951332 0x203c09c81370f89)))) (q (q (q (w 0x47453f8781068a 0x102c4d584cd10a6 0x251424189cd072a 0x26bc03284f51276) (w 0x26642c189750b16 0x2adc43e8a2280df 0x132405e81390f8a 0x1bc4cc893b128a)) (q (w 0x214445589a08197 0x269424284a10946 0xf6c2058a3508f6 0x24ec4a289f7099a) (w 0x36403284f51332 0x2243e2417780de 0x13bc2078ab703db 0x24ec4a2847710fa))) (q (q (w 0x132403780bd1332 0xd14429406f82ee 0xe5453f89ab0f02 0x32c407806f08f6) (w 0x19427a893b128a 0x160c4ba858b135e 0x1be0bb811d1332 0x166429882530ac1)) (q (w 0x32e4a788b70dae 0x24f40dc81c31565 0x26642c589af0b0e 0xf164c6885282ef) (w 0x26bc1068a73101d 0x19427a89990b16 0x1bc263893b0882 0x12842ea44098406)))))) (q (q (q (q (q (w 0x14c42d3853b110e 0x19444bc86c70b3e 0x103c036898f0c9e 0x251426d89ab072a) (w 0x70c03284f50866 0x161c49e858b135e 0x24ec03784c51332 0x14d4036872a88ef)) (q (w 0x1b5432b86c704c2 0x214c2b785610db2 0x13d4163840908ee 0x162c4d781c300ca) (w 0x13144cc8587127a 0x160c427440980de 0x19427a89990812 0x17ac2f680508813))) (q (q (w 0x12042ea8305146a 0x221c2508a9b0bba 0x26ac1ca84db0a76 0x13d449d8999128a) (w 0xa144ca405180ca 0x11de2d28203041a 0x1b1432b897904c2 0x131c21985310d96)) (q (w 0x13d42d8894312ea 0x130e49e806f00ca 0xccc438824f101d 0x5dc51a80570112) (w 0x195c4bc85a5050a 0x131c21986cb0d8a 0x1bc2d8894312ea 0x19427a806d127a)))) (q (q (q (w 0x5de4cc858b135e 0x169437c81610e69 0x17dc197828d066a 0x83c129880f0c02) (w 0x207c101820d040e 0x131c21987c31092 0x1bc2d8894312ea 0x19427a84df0f02)) (q (w 0xa3649e81c5037a 0x11044cc808d03d9 0x4fa0f6c93b00de 0x18840268043019a) (w 0x193c1e6837d0c02 0x97436983e30ae6 0x1d0c43888cb02be 0x1a54342828d03da))) (q (q (w 0x5dc29783930d26 0x14426181bd038a 0x103c2c5806d135e 0x137c1d383950f02) (w 0xfdc27889451356 0x25d43e18849103e 0x16c44a18409134a 0x161c49e806509ea)) (q (w 0x24ec03784c51332 0x1bd4092880e8087 0x232c0658203041a 0x250c4ba84c70866) (w 0x1bc03284f50b62 0x7b403689af127a 0x169450f86f880a3 0xb9c172828505d2))))) (q (q (q (q (w 0x6b42dd8542819b 0x59406689cb03ba 0x12bc26e89a10f02 0x251c23a84a10956) (w 0x2514028853b110e 0x10244d2843b0866 0x7b43a1893d1286 0x25d402188530ade)) (q (w 0x13144cc85870b62 0x19427a806f1276 0x336065871a80a3 0x2144443856f0d52) (w 0x103c1ca84730cde 0x10ec4a289af00a2 0x24f42d8894312ea 0x1bc26289990b0e))) (q (q (w 0x13d402188531276 0x10e4cc858b00ca 0x57c37c86831135 0xba42d387810b3e) (w 0x214c2ee85d509be 0x10cc2ce89c7110e 0x21c41df887d0822 0x250c4ba84290e86)) (q (w 0xe242c3893d0b06 0x1bc21d804307e2 0x24ec03284f5128a 0x11dc12e40519332) (w 0x1bb437086570e42 0x24f44ba894300a2 0x21c403885870b06 0x1d0c2638433135e)))) (q (q (q (w 0x10ec1f883890852 0x10c4a2893b00de 0x162c03284f51332 0xad41b040439332) (w 0x19616d833280a3 0x2a9a037c90d06e1 0x270a092c4cd089e 0x8c44b8413f8882)) (q (w 0x5de1118a7282bf 0xb3a037c2ef00dd 0x29343fd41ed8522 0x27342268480851b) (w 0xfcc2934361873e 0xcec26f877e86fb 0x7c415182e0874f 0xfc615981dd035a))) (q (q (w 0x7160e281bd12e1 0x1cea204c5130b3d 0x17d42cc447784ea 0x17742ec853b0b4e) (w 0x13be4a5885e8987 0x96a278c6470bf5 0x161c42b450b8cae 0x15661398a528a87)) (q (w 0x16c61bc851b12e1 0x17d61e183b90901 0x188633c890b059d 0x17644f882bb0619) (w 0xc362f684bc8577 0x193e1e983f30ad5 0x2842328c24d0a4d 0x16a42e54655890a))))))))) (q (q (q (q (q (q (q (q (w 0x1a16101805e8cc3 0x2924343c44f0885 0x1b1634384cc8d6b 0x1d82365c1c31099) (w 0x6e412d46d185f6 0x1b5622a85d68da7 0xa1e14383410631 0x12da1a0c8ff0a21)) (q (w 0x6e44e844238846 0x1bce15a82a28db3 0x16821d2c3b70749 0x20c39846f58a26) (w 0x1c439f46f780ea 0x100a37bc6f70f36 0x10642ce46f9871e 0x1cd604189488e37))) (q (q (w 0x11b2365c6cb0ff5 0x48c3be47c581d6 0x1e0244dc80b0f36 0x105c20048ab8246) (w 0x23f613985989197 0x18ea328c651065d 0x24ee19e890d9372 0x84e10985fd0c95)) (q (w 0xca249ec2a10659 0x88c0ce43298542 0x24006868c9287 0x25163d1800f0f46) (w 0x25562f78457056d 0x1332068c0d10b99 0xd6454e4975818e 0x17bc1f98518931f)))) (q (q (q (w 0x14e42c081a087e7 0x1e2c24e874e8a33 0x265606382a29327 0x227e0be841f113d) (w 0x257a4ccc1d70565 0x75c173499f818e 0x268e4b6893c9343 0x20024d2c38f0fed)) (q (w 0xd5419549af8a26 0x26ee060895e9373 0x1a324e8c56f0f4d 0x9924eec08b010e) (w 0x9fc0e88a118116 0x1886310836a9437 0x287e216842f0711 0x175c2ec83c303e9))) (q (q (w 0xe040fa85dc946b 0x115651a85bb08aa 0x2936044808d0d19 0x9cc537c53d0b31) (w 0x2a5601c81149527 0xfb2520c35b1481 0x17ea1f6c2a70156 0xd542f7463f8c7e)) (q (w 0x10c5124a9f8b72 0x24fc3d24a2589fa 0x224613388909547 0x296a378c6f10a5d) (w 0xf0c2aa4a5b8ade 0x15820fec5d303fa 0x17743d44555841a 0x2a9e2c385528ba7))))) (q (q (q (q (w 0x2aae0bf82ef0f99 0x22e628988b90be1 0x2ab624684930ec5 0x2ab43b5848f10a1) (w 0x20ec24e8760955b 0x27a41df81c69567 0xae44ca41c78a22 0xe041c28430932b)) (q (w 0x2ab455988448863 0x11ec1dc8a2a955b 0xb7c05f82a29567 0x3e43ce4ab585ca) (w 0x225e0ae8896956f 0x2ae623d83b90bb9 0x235c39881810f3d 0x2aee24f851091af))) (q (q (w 0x1fda55fc0d30235 0xc2455f4ac18106 0x115c1864ac3896a 0x7d629281f4861b) (w 0x1c02047c08f0cd1 0x13e43e24669801e 0x1f1607e89a08e03 0x2a424d0c4fb14a1)) (q (w 0x13e41ae4a5189f2 0x2a4627a872886bb 0x2ae22d8c1990b61 0xe1c55744ab8956) (w 0x84e0ca8212955f 0x28d20e3c525038d 0x6d45614a359296 0x296628f8a589573)))) (q (q (q (w 0x7123f2c51d0fc9 0x13cc46541c58326 0x2a362798a8c9197 0x2120bbc00b02ed) (w 0x1e32042c5f90c1e 0x23da307c85302c6 0x27aa561c819069e 0x144c2984ac5847a)) (q (w 0x2b2600e81c8958f 0x772565c38f0a65 0x21a20eec2a3000e 0x28d2151c839071e) (w 0x2fc3794acd83b2 0x1332379c2e505be 0x144c4364acf8796 0x21a429e886e95a3))) (q (q (w 0x4fe07d813e95a7 0x72256ac1d51569 0x1b3c2a44ad78c8a 0x1b8c48c86a88d9f) (w 0x106441646e3938e 0x28f42cc4ad98e86 0x219429e886a947b 0x3400786ae95b7)) (q (w 0x211a56ec85f0012 0x73c16e4adf8b52 0x2b8e2d4881895c3 0xb82572c0bd0659) (w 0x2adc3a84ae781f2 0x2ba609c8332956f 0xf7426885270ad5 0x217c2d488628a4f)))))) (q (q (q (q (q (w 0x2bae14c86688ad7 0x1f72576c4510b75 0x18e433a4aef8462 0x2bc62898a388ceb) (w 0x172a579c4570cdd 0x25d41964af58a7a 0x47c2ff4975826e 0xd5c19741218242)) (q (w 0xb8257bc33315d6 0x2be601381d315d6 0x257a57dc1fb0d1d 0xedc4e44afd8866) (w 0xcaa1dbc47f0906 0x174415b4483866a 0xafc15bc3f312aa 0x114c2ec42bf87e6))) (q (q (w 0x2a8c2d045d18b6e 0x9401182e49393 0xefc1de85dc804b 0x2bfe14c85ba9547) (w 0x2552580c0f90ea1 0x1cc2581c2b70496 0x185c56b4b0584ea 0x2c1e07d82e095af)) (q (w 0xb8417281d515d5 0x2c2e14c82b69613 0xb9238ac71512c1 0xe3c3cd4b0d81fa) (w 0x14f406685e4961f 0x288a066c56f0b52 0x1bae37585bb08a2 0x1d42588c3550659)))) (q (q (q (w 0x1d3a589c76109f2 0x134455d4b1589aa 0x2240c64b178086 0x103c01186651633) (w 0x271423d80c1098a 0x2c4c24f8395162e 0x135426784d10712 0x1d944de80430eca)) (q (w 0x13ec3a84b138086 0x2c4e5898b178ebe 0x3c00680090d71 0x240ce4b1b90b6) (w 0x70c3fb4b1d801e 0xa6c16f4b1f9066 0x3ac06d87608537 0x1fcc10688029643))) (q (q (w 0x3c00488fa9647 0x233c0f64b25801a 0x1e5c06e880c919f 0x3743fc4b278eb6) (w 0x1d0a590cb210eb2 0x2c92594c16502d2 0x243484b259096 0x2cae42b800d001e)) (q (w 0x18ea596c1c303d9 0x70c433450b8a16 0x20c4534b2f900a 0x3ac16948a7951a) (w 0x96c023815e9663 0x1b9c5494b3384be 0x9cc1b746e784e6 0xbbc0b3836c966b))))) (q (q (q (q (w 0x2ce614782d4966f 0x3dc0ce4b3b8152 0xc0407f4b3d81e6 0x2cfe00580050612) (w 0x224a5a0c0831059 0x17725a1c27100e2 0x71e25d85d9038e 0x1e7448481231439)) (q (w 0x14a429285d4968b 0x200c0e18864968f 0x21b25a4c25f049e 0x59c3d24b4b91be) (w 0xbc43e64b4d8ece 0x2d3e038879c8f9b 0x228a3e3c3490f8d 0x16a445d4b518b52))) (q (q (w 0x125424d868a96a7 0x253c2cb88b10ae2 0x11c10b4b558be2 0xb925abc25b04be) (w 0x2d6e0ed8b5981ea 0x96c12e80170399 0x2d7614e832c839b 0x289a5afc01b0395)) (q (w 0xdbc4668339066e 0x4b44754a2784e6 0x16642e185e496c3 0x17ec32181cc8b87) (w 0x1a3c24a89fa839b 0xbe452c4a27944e 0x28e4564853096c7 0x190c0e54ac98a7a)))) (q (q (q (w 0xa6c55a41cb8bf6 0x2d9e36b856096cb 0x2da624a849b14b1 0x21125b5c1290be5) (w 0x12ec2ec496192c2 0x2dbe091877e96db 0x17c25b8c5851085 0x18ea5b9c56f16ce)) (q (w 0x5bc39346b78d6e 0x53c18d472789ea 0x10ac288414f930a 0x2dde13d874096eb) (w 0x287a5bcca4516e9 0x12cc2888b7b89c6 0x2dd43a04b7d89ce 0x1d045be877e96ff))) (q (q (w 0x16bc35384389703 0x49c2d085a50c72 0x24ec50e89790412 0x242221cc33d1426) (w 0x51c1b645af8b16 0x22a450e8a210cf2 0x242c335814e8d4f 0x12ec5bf414f8522)) (q (w 0x25843b0815b02d6 0x19e43898b3706da 0x20ec3538909029e 0xa443ce833d0e4e) (w 0x5c4a449618ff2 0x49c2d880e705aa 0x5bc33382110412 0x18ec49d8a1d0872))))))) (q (q (q (q (q (q (w 0x1efc41e80431076 0x2422108c291067a 0x1c4c0c588a916ea 0x130c13d85e50e82) (w 0x12ec2ec85a70ade 0xbac17787610422 0x2584174891305da 0x203419e87f916e2)) (q (w 0x2dec3bf42118f3a 0x58425d85110e82 0xdb43b0815b02d6 0x20ea21cc83f166e) (w 0x5bc0b581611702 0x59c3b0883f02b6 0x258613d871a8987 0x17ca5bfca1f0a21))) (q (q (w 0x2a1c3404b8181ce 0x2bee20d8afa950f 0x17ea224c4490afd 0x1624420457f8c86) (w 0x62c5bb46438a26 0x2d141b780431206 0x19e4336883f1426 0x1e74091831b0cd6)) (q (w 0x1dfc19d87f90522 0x1fe4148880c968b 0x28562d38a1496ef 0x17ca472c12311c9) (w 0x55407080e7007e 0x10a01fc1231406 0xfc2fd4b8389a6 0x188c30481410472)))) (q (q (q (w 0xbb4175831b0ce2 0x20f440e836f06da 0x239409187f90f7e 0x2e0c3ce84df0efe) (w 0x211c4068b77074e 0xfe3ce84c30422 0x2872108c41f0b35 0x9cc52f42398522)) (q (w 0x19c60c585108c47 0x211c3ce84c30c45 0x239601f880d0fc6 0x19ac2c189811085) (w 0x130c19e8a990cf2 0x1e74472890904e6 0xfc3f187f9101a 0x1a0c54448e5908e))) (q (q (w 0x2cec50e49818c76 0xa3e31d8667051e 0x2a26130814d05a9 0x17ec093c12716d5) (w 0xd0c0e081bb1677 0xc7c18c82871512 0x18ec30586670cae 0xd0e0708b80850f)) (q (w 0x1442486c20d1219 0x139c47f8a89939e 0x139c4e74b6b89c6 0x97a5c2c5111703) (w 0x17f400a8b8784e6 0xb541058205034a 0xbb417582910632 0x19b432b8667165a))))) (q (q (q (q (w 0x2074509863b051e 0x70c02187bf107a 0xfc3f1880d0ff2 0x1fe4467880c851f) (w 0x94c1b548cf8086 0x19b43418319165b 0x233c1488a130c76 0xfc3f187f9101a)) (q (w 0x5bc3ce48cf8086 0x233e48988ce9713 0x11262d084490b49 0x180431e86ff036e) (w 0xbb41758b8b8bf6 0x2e3459682ce971b 0x1a0c3338319040a 0x284c31d866d12f2))) (q (q (w 0x1efc41e8291121a 0xfc3f187f9101a 0x16fc02188e50bbe 0x20341d3828f119e) (w 0x16b42d0428f91ca 0xe9e35f81a5036e 0x1afe03e80770bf9 0x1522467c20504b5)) (q (w 0x8f42cd85990762 0x9cc3104549846e 0x2cb60e182910c43 0xcec5c6c4e90efd) (w 0xe9a596cb2d171f 0x2a410582050bfa 0x1c84168831b0632 0xdac33c890b0cd6)))) (q (q (q (w 0x1efc41e881d04e6 0x18840dd81c1165a 0x2cb6139836a8c43 0x83418c866b0cf2) (w 0x21144898b770c42 0xfc3f188e5051e 0x1e72310c80d0ff2 0x2e3c310466b9642)) (q (w 0x188614788e5101a 0x1e74484862f02b1 0x8141a185fa8c5f 0x207418f862f0416) (w 0x20c48487bf107a 0x10e2317c82b0f3a 0xa44353814f0cf2 0x53e3fc879d171e))) (q (q (w 0x2d1221cc1231719 0x18bc48184c3030e 0x10e43fc8291107e 0xbac17787610f3a) (w 0x1fe4406814f05da 0xa3c472803f0fc6 0xcf438a403f8c42 0x211c422880d0086)) (q (w 0xa3e51f8980829f 0xa3a21cc2e90e4d 0x10c19e88a90e26 0x53c423880d1076) (w 0x28d415c8454829f 0x20ec5c4814e851f 0x115607888ea829f 0x9dc19b857f1591)))))) (q (q (q (q (q (w 0xdc41b6851304f2 0x22a439286790d8e 0xb1c3df883d1082 0x18864068845007e) (w 0x16e42a983c30bb1 0x1074513462f9536 0x1c7a353c8db0836 0x19e435348e584e6)) (q (w 0x103a353c2731152 0x1bfc22449818796 0x1240e28601052a 0x1594127825b03c6) (w 0x26d44bc84e506e2 0x22a450985f10cf2 0x1efc41e881d0a26 0x1c7c19c8337041a))) (q (q (w 0x9cc2df85df1082 0x14f44614a279086 0x284c4da85649187 0x2a3c4154a3f8a26) (w 0x29ea564c583151f 0x1c7c17c82f516aa 0x20ac31084170a7a 0x1f8c2c4858b1082)) (q (w 0x21143df883d103a 0x20f440e86a694f7 0x203442286a78f7e 0xd8c46d4a7b94f6) (w 0x20ac31084171152 0x21143f185890b16 0x10c353462194f6 0x188440688451076)))) (q (q (q (w 0x10c41d8ac91086 0x1a9e0e78ab48c43 0x10c41d858b151d 0x289e513880c94f7) (w 0x2a6c32b86d31569 0x13ac546854b0d76 0x233419d82e90efe 0x9cc20b8a8706de)) (q (w 0x83451385871056 0x210c3108a7b0fc6 0xfc406883f1592 0x2e240a7883b0086) (w 0x61c3b0414f9076 0x277c2f2462185f6 0x289e0dc8ab493bf 0x1f8c2c289c11085))) (q (q (w 0xcf445486230e26 0x3641724a7b901a 0x29ee53d8846950f 0x270442185831211) (w 0xcf454c867b1232 0x9cc2d787e2951f 0x20344238a7b151e 0x16bc269814e8b5f)) (q (w 0x16be261879c829f 0x16a43c6414f829e 0x2a3e039835c94f7 0x2bda53bc22314ed) (w 0x29841684a9b826a 0x17e430d812a94c3 0x11c2564c0af0c37 0x178a5a2c37306ee))))) (q (q (q (q (w 0x19d41a84b5587ce 0x19d61a7877c86a3 0x186a5bbc2eb0bf5 0x17725c4c07900fe) (w 0x1cfa5c6c3890a9e 0x2bfa5c7c41f082e 0xf0c2604b9188ae 0x2e4e2ec85d708a6)) (q (w 0x1e525cac0690711 0x1ebc3ac4ac19582 0x37c3a847af930e 0x55a06fc45d1642) (w 0x3458e49878106 0x16e418485d8963b 0x24460e189108613 0x2e5e0e1838f1171))) (q (q (w 0x1ce25ccc4171161 0xf7a5cdc74b05e2 0x28ba1efc05d0ace 0x66c16f456784e6) (w 0x2e422d80d6945f 0x2e760d882a08173 0x233205dc45b0175 0x172222dca8d11e6)) (q (w 0xb92479c5210a3a 0x97c1b881b905d2 0x1094034809e973f 0x8741974425896a) (w 0x2d860988b609743 0x2e8e0068aeb1621 0x176205dc0bb0235 0x34c0894ba58b6e)))) (q (q (q (w 0x28be0cf8a2e974f 0x29f24c4c98910d5 0x18640774a7d8606 0x1866329826081df) (w 0x1762329c2730f99 0x105c3b94aff95fe 0x2eae0bc888c9753 0x2b2a5d6c0f10d19)) (q (w 0xe3c29a4acb8386 0x2ec62b78834975f 0x1fda5d9c3530f81 0xbc456e46738ce6) (w 0x5e43e849b39366 0x7ce0f986e88fa3 0x1ba604e80610d19 0x103a5c6caaf1719))) (q (q (w 0x8fc58e4bb580da 0x2ee60e18ac6976f 0x2eee4328af510d5 0x2ef64098af5102d) (w 0x1e2c3d4812312ad 0x1eaa5dfc81710de 0x291c573460f8c1e 0x20c3cb4a4781f2)) (q (w 0x9d439f4bc19016 0x2f160b18a029787 0x2f1e39d81230e5d 0x1d425b7cb6f1019) (w 0x20da0bfc16f02fe 0x205a5e4c75f093a 0x12744374bcb893a 0x2f2c3ad4bcd8eda)))))))) (q (q (q (q (q (q (q (w 0x1d7c44d89f89797 0x2c26584828e979f 0x141428384171791 0x5b40be875097a3) (w 0x1cc40b4872c82fb 0x2ec441c416982fa 0x211456f85e682fb 0x2f144c94adf908e)) (q (w 0x2efc43549939796 0x2064106886c977f 0x107424b868e978b 0xac1f844978836) (w 0x11fc24087110566 0x2b560d68ad48057 0x25aa1cec39d0901 0x2f2e29e896b9152))) (q (q (w 0x230613a88c10e35 0x2ad24cec53d1339 0x271a0eeca3303ba 0x9d432d4bd3883e) (w 0x2f562b787228cb7 0x28ba108c2110e95 0x123c3a04bd787b6 0xb1405c448f8e5a)) (q (w 0x37e16380de8173 0x2b92162c4f70df1 0xe0c55040bf817e 0x1b3e28e86ce8df3) (w 0x2bba3eec1950fb9 0x6145bc4aa1832a 0x2bbe0c28b7c95cb 0x22925a1c16b1685)))) (q (q (q (w 0x13cc45344f589ea 0x68e0d1854889e7 0x1cd22a4c1970d91 0x13dc5cb46c989f6) (w 0x1cd6264832e89ef 0xa3a066c5130199 0x13ec52b428f9296 0x1be61de86f8914b)) (q (w 0xfca453c68712bd 0x6e416e4a578b4e 0x2df611f822896f3 0x1e925cbc56f109d) (w 0x3745014b0f961e 0x83413a874881bb 0x2f6e272824e97b3 0x2f764b588ad15a5))) (q (q (w 0x1d420b2c1650e5d 0x5740b24a05940a 0x10641624165940a 0x2d165a2881c858b) (w 0x226653788991145 0x203a5efc29f033d 0xa5a5f0c80d091a 0x3743d240038006)) (q (w 0x210440987670f0e 0x214c246884681bb 0x172c08585c8852f 0x1b9430a8895012e) (w 0x14f420c871b0dda 0x42e1c58a36812f 0xf3230ac6950725 0x1cb234ac6370d36))))) (q (q (q (q (w 0x1a9a34dc49d083e 0x29642f146a7835a 0x28de091831a8dcb 0x10b450f849f0ea9) (w 0x1d5632b824e885b 0x1e9a538ca710711 0x25c3cd42838506 0x1ea43d287510e62)) (q (w 0x1cc204bc6f7160a 0x594502876f02e2 0x2b742468b2482cb 0x2f3c3cd41718f82) (w 0xe2c0dc8934940b 0x169436c8534964b 0x11fc24084330716 0x2c1e14f8b068db3))) (q (q (w 0x21bc435856f0421 0x1b6628986d88423 0x2f3e40c8b531025 0x2f34381853d0cc1) (w 0x2f8e5ee88a91112 0x1f525f2c0fb1249 0xcd44724be785f6 0x2fae139825a97d3)) (q (w 0x1d9a5f6c6831199 0xbec381876d16a2 0x16325a8cbe31152 0x1caa5f7c3dd07b6) (w 0x13f45a84bf18822 0x274c327865096a3 0x4e45f782270c9f 0x3ec33146518a2e)))) (q (q (q (w 0xab45b14bef853e 0x16a44728be30dbe 0x2f3444587530eba 0x2d4424e84950936) (w 0x1da23a9c4fd0166 0x171424e8bcd14d2 0x22a45f18b510e26 0x5fc3a9488b89fa)) (q (w 0xf3a3a9c88b0b0a 0x27aa306c94d0c1a 0x3c4306488b9052 0x1e945a987aa8c1b) (w 0x2d4e4fd8b5182de 0x29663e7882514b1 0x29642c18a790ef9 0x222a52ccbab17aa))) (q (q (w 0x147c11e8a590fae 0x171c2e282f90b32 0xcd415684170836 0x9cc47288db119a) (w 0x19e4059849b092a 0x249a2e3c8a90dc2 0x171c475888b81f2 0x1a3a2e3c48d0c1a)) (q (w 0x1c543e588230f8e 0x14f456985470aea 0x9cc2ce859b0a3a 0x126c24a85c70a02) (w 0x1d4c45486e10166 0x15bc36f45c796a6 0x183642088430a7a 0x2b9c17486a91775)))))) (q (q (q (q (q (w 0x11fc21985a3050a 0x12142d4860d01f2 0x22a43898703091a 0x1b62306ca1312f2) (w 0x21a414b886d01f2 0x121427e85850c1a 0x1c943638a1312f2 0x171e3a98b530b8e)) (q (w 0x69445d85ab0d15 0x21a420d841d0672 0x22c447287d71052 0xbe417a8b510c46) (w 0x2cc5e78bdd11e6 0x1b662e388a90e06 0x12340a780f90055 0x171c3a986d9090a))) (q (q (w 0x18362c2860c8db3 0x23ce17380c70565 0x1b1c49a860d10d1 0x6e4240838b0e4a) (w 0x3e4242847f11e6 0x2d4c3a9848d029e 0x1e922e3c6d90b8e 0x197c1e7460d9186)) (q (w 0xd645d143cf853e 0x10a4207465f865e 0xf6c26684791356 0x8745d146d98112) (w 0x87415b465f8cbe 0xa7c14c819f14f2 0x67e1ad832f065a 0x1f5432d82fb0e59)))) (q (q (q (w 0xbec5a1465b8a7a 0x196c3b387470f4a 0x1d4e44281568cb7 0x9cc20b808311b6) (w 0x236c038875294b3 0x1274139869b0e5a 0x2f243b286d88d37 0x1a6e3a8869b14b2)) (q (w 0x36424e84fd155a 0xe5448a47538272 0x100c34f88da922b 0x24545e484170106) (w 0x1d9413987510876 0x12041c5847f093a 0x1d4c24284fd155a 0x12745568bef0cca))) (q (q (w 0x2cc2e384fd13f6 0x874585469f82fe 0x171c197832d044e 0x6723a9c0b317d2) (w 0x2b9e197832d053e 0x1b4a22ac0f908a9 0xc0c33c82dd0c9a 0xd641018b1d06de)) (q (w 0xccc588883f066a 0x249c14f8bef15ce 0x9cc2e3875308aa 0x27ec246869f0166) (w 0x115409b89268da7 0x27ec24686d30272 0x67c3b7469f8d3e 0x1a7c0b781790b8e))))) (q (q (q (q (w 0x1b4e098876e833f 0x1b4c3b7812d0d19 0x1a7c0bc816f033e 0x1a7e49788e4833f) (w 0x1d4436c8a590ebd 0x196c3ea82fb0eca 0x127434d46d381b2 0x2964419469b81b2)) (q (w 0x1b4c42b87a50db2 0x171c080869b0cb6 0x196e06c800b0166 0x3e40a7848d13f5) (w 0x2b1232dc19f0cb6 0x21ec17c82f50a3e 0x2334549841b10f2 0x19e437088db0d8e))) (q (q (w 0x9cc454872511ca 0xe4275469b8a7a 0x53a36cc09f0da7 0x27ec242848d0056) (w 0x137c49789228057 0x196c015475384e6 0x10a4275402b833e 0x13ae03080890db2)) (q (w 0x13ac3cd84170c19 0x5fc46b876f0f46 0x56c139817902de 0x2cc2e384fd0056) (w 0x12542d588ba8057 0x9cc461841d0d36 0x33c0c2811289d7 0x196e27580b28c1b)))) (q (q (q (w 0x22240a780f11249 0x1d4c34dc485091a 0x171c32d869109fa 0x2cc015865b833e) (w 0x3c4369860c8db3 0x5fc46b87a30ede 0x13f44b582e90d1a 0x1e9446185010a7a)) (q (w 0x9cc36c817902de 0xae05985c70056 0xac27581330d3d 0x53a0cfc0b3033e) (w 0x13ae242848d08fe 0x67e0cf865b0165 0x140605e84550cc9 0x5bc0bc81330edd))) (q (q (w 0x1dba32dc02b033e 0x5e432d868d025e 0xae015819f02de 0x1b404389490e61) (w 0x67e06c82db04ca 0x2caa32dca8d1055 0xe2c0dc81cf126a 0x123432d848105ca)) (q (w 0xdb417489fb090a 0x1ac4363858b033e 0x1c94133827b0cf2 0xd64111871f1152) (w 0xcbc199833506aa 0x2c94159419f8446 0x264c3a8465b8902 0xaca34fc0d901f2))))))) (q (q (q (q (q (q (w 0x1a7a369c9350372 0x196c394860909be 0x121439286c70016 0x196e246814f093a) (w 0x245434fca8d1065 0x3e427584810876 0x53c32d88571112 0x1ac44fd8485091a)) (q (w 0x171c0cf84fd1152 0x1b1c369419f8056 0x25cc55b465b8e4a 0x162c41946d381b2) (w 0x196a3a9c4170db3 0x53c36984810716 0x27ec242848d093a 0x196c3a988ae8cb7))) (q (q (w 0x474005802b0272 0xba4570419f833e 0xcd41ac836d001e 0xa7c57384551622) (w 0x11564758761107e 0xdb41748b07145d 0x127422a8ae7066a 0x22a433c89fb091a)) (q (w 0x120459288f288ab 0x199232dc0fb09d6 0x12740a7865b1116 0x1b1c4fd8485091a) (w 0x2e6436c465b8e4a 0x1b660c281448da7 0x196c348869b0da5 0xac2e384fd08aa)))) (q (q (q (w 0xa7c199402b833e 0x14044934455844a 0x12764fd848d093a 0x1406015819f026e) (w 0x31405e84eb13f5 0x14040cf802b093a 0x5e40b7876e8057 0x67e0b7868c818b)) (q (w 0x31224ec16f0f35 0x5bc3d244eb89be 0xac27585c68a03 0x2241e5868489d7) (w 0x144c41b898d0ac2 0x21ac030856f1752 0xcd43c58a790422 0x23945d586e1136a))) (q (q (w 0x219c43788a91426 0x15cc498421184e6 0x21ac28985610892 0xab41428203044e) (w 0xcd4466832d065e 0x239433c89b512f2 0x21743e988a91426 0x8442ef865f03be)) (q (w 0x8463f7886710be 0x844472833515cd 0x188c43742118fde 0x1f4426f878a8b8f) (w 0x171c40b87ef04e6 0x13ac10888170fde 0x171e54688368423 0x13ac45486b10b16))))) (q (q (q (q (w 0x196e09c82118422 0x1c9c50e80d91179 0x1e2c19d87a912e6 0x196c0998685902e) (w 0x196e108811d09d6 0x13ac32d81370d5d 0x4bc342469b8422 0x13ac32d86af0d36)) (q (w 0x1ea2097c211023a 0x13ac097821182de 0x65c0cc85a4825f 0x13ae00586b4832f) (w 0x1e4c573405d80ba 0x2b9c02e832e8cb7 0x1a1644886ba80bb 0x2de234dc16f0f45))) (q (q (w 0x277c06546b585d2 0xdbc33d867f1232 0x19ee139834f0ade 0x1e943b787a7127e) (w 0x1b4e289867a8cff 0x13e4420877f1086 0x26fc021467f8cfe 0x1e9c27c88428e4f)) (q (w 0x20341a2877e8ea7 0x19fa1a2c4f916de 0x241c0ad876589aa 0x13444e78b830e4e) (w 0x241c3b282c08f27 0x24244e7872702b6 0xb023b2c0431252 0x161c2c585830f26)))) (q (q (q (w 0x1e4e02189291212 0x2d1c21d839b0e11 0x3f4253847f0902 0x1bc2384c0430f26) (w 0x226422fc45f08c6 0x2e0c48389770ade 0x1e94139853d127e 0x1d4c384893909f2)) (q (w 0x1b443ea44638582 0x1dfa368c4850966 0x15bc1a786e70c42 0x1c9c5c18907019a) (w 0x21043ce84c30da2 0x24a402184d108c6 0x24243a987091272 0x24242c3858b0582))) (q (q (w 0x118e4bb845e819b 0x33648485830199 0x144c2b780cb0e15 0x218c2b5853d1146) (w 0x247442f885710b6 0x32e2428043093e 0x130e3d184fb1061 0x288c240843b14e9)) (q (w 0x20ca310c043093e 0x1882368c7a509f6 0x1bc6261862189a2 0x2e0c38484d10195) (w 0xe7c2408043138a 0x1c262c580cd01fa 0x1bc2385c6970de9 0x33407e80430e12)))))) (q (q (q (q (q (w 0x14e40fe82e48de3 0x76c53183a10342 0x7f606680fd0de2 0x10c31085830985) (w 0x33606680fd03fa 0x7f610f857b13a5 0xe8647c8a690d71 0x1ef22bdcac30ef1)) (q (w 0x20e2310c68d09f6 0x23da378c7ab09f6 0x1e922bdc57b125a 0x254c420470992a6) (w 0x134c483870909f2 0x2f406084cd0796 0x12cc4e781011272 0x10c2688929090a))) (q (q (w 0x23ac27c868c817b 0x210427c87a48967 0xbec2b786e68f27 0x3c458987931272) (w 0x10c25984d3120e 0x24a4484872702b6 0x19fc0668753017a 0x2424494872702b6)) (q (w 0x241c26a8753017a 0xb0402180cd09a6 0x118a05ec9090b16 0x1e7449f87090a7a) (w 0x241c3b283451272 0x133426984d50796 0x198c38883cf0186 0x10c26880cd0582)))) (q (q (q (w 0x1bba061c7530f26 0x228c459870308ce 0x14f449f897708be 0x30a1a2c93909f2) (w 0x12cc05e89090b16 0x2f64848583019a 0x24241ed84eb029d 0xd143a940bd817a)) (q (w 0xd1626784428187 0x2e0c05e87650185 0x162c3c9804309a2 0x2f648485831212) (w 0x17241c584331459 0x1c8444a8a390812 0x144c38987191106 0x16a41d080c38a7a))) (q (q (w 0xe8606686b911f2 0x634207867b011d 0x1c9c07c84c502b6 0xee44e2842708f6) (w 0x13544a3866f0d32 0xe8435784a7099e 0x1ae431088f90a26 0x33402186910f92)) (q (w 0x32a047cb83017a 0x129c25284d10b16 0x3ec2208be51386 0x2f40668043011e) (w 0x160c310408f9706 0x11042c189c28197 0x2f406680cb01f6 0x2f6c315408f811e))))) (q (q (q (q (w 0x1d34091815104ea 0x20643d5878d0fe2 0xe5458c840e8197 0xe2424f85110743) (w 0x3e4047804311fe 0x30c35443cf817a 0x218c2b5885f0187 0x117e42b885b084f)) (q (w 0x1c9a1e7c0bd079e 0x2d1c47f83890742 0xf6c5c183cf094e 0x135426784d1011e) (w 0xe8605e80f90086 0x216c21384a7168d 0xe844e2838910ae 0x2f402184d1099e))) (q (q (w 0x13ec41a43a19706 0x16a406143cf8f4e 0x178c47684088187 0x18c10d805e8813) (w 0x63459f8087001a 0x163420485a70bb2 0x10cc26384c501f2 0x2acc2fa854f0a22)) (q (w 0x13542b789470df2 0x23c2688389093e 0x24dc2618043099e 0x2e0c37883cf0186) (w 0x18e1d080bd0da2 0x14440ad82fb0af5 0x10c268849f09aa 0xfc407c8b170986)))) (q (q (w 0x3342c2800b0ca2 0x2e0c37889370b52 0x2f404780630b06 0x2f0c31281508437) (w 0x1bdc04b84fb1136 0x86c2088a1f02ca 0x130c49b853d0b52 0x135426786f10da2)) (w 0x3642c1892b0086 0x2c32883f101f2 0x18c5c1808f0b0a 0x4bc0bd019a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(18,101167351849095),(21,614087779472288337382238568480),(29,109962371203209),(31,117660227911766),(33,1835103),(40,1135011021960085660),(45,1053937981860438171),(46,7896053243094253125766),(49,128658296987743),(50,6899906535768877908119),(55,2029358041783033077782),(66,1582191371073917348503010435743750),(71,126456119246943),(75,136354878382175),(89,11677712430),(90,616564265231091863081573466134),(91,534854176828936409132123234440),(92,134700644655253),(93,606655908033303576105819775112),(94,126458199990367),(95,103366643605651),(97,968342647482441831),(98,10469777441),(100,64383048328715367900954771),(101,41874454826261416298666881198443380750),(102,12282028127),(104,36574286124868479958319136),(110,5801338663746843256998559864307744),(111,83568722632727),(119,118477903405421912725274630),(133,118761684787223),(144,123615100178952994481725446),(146,1026935627563204762),(147,117570471193471488694116358),(151,9150620989088540139614),(159,8486470661088258187398),(161,12684796050),(167,14362820694),(175,16616688737389691836617105506075492358),(180,83572548182049),(184,74961665921321318558793817),(187,842273197621723275),(190,1135035762783133774),(191,10201341985),(200,80273610948643),(203,24830951459),(205,91819019944070),(206,94018043199622),(207,657601420891791393),(208,1917155),(209,13578425000093626638381),(210,14905419600110310195234),(211,92918531571846),(212,99515601338502),(219,194620672491619),(223,13208413748962376736809),(226,2089335797133173826439968242941962),(227,1121520014622720153),(228,10846928735012546469894),(229,2069053383298060412922936460328966),(230,411078048925814595148352666896638757109794),(238,69520097645399546329940136),(246,1396148323836420134),(249,126455515504777),(250,128108541313191),(253,1842027226665984034),(254,1058458625931436205),(264,136347495702561),(265,163425616307353245215308726278),(266,10994736874783114616842),(267,10994736881380184383498),(276,1053937981860438154),(277,1053944578930204810),(284,423371354281533466),(288,8633918497494601515146),(295,11142315338119512449038),(321,91282533294896190184472590),(323,170157800717126471842226497721177003540511),(326,8265118744350733107257),(327,9298280535913015959719),(331,9298167937122211668057),(333,828762948898177171),(336,100067639189650),(337,9298194954321929101383),(345,837770147146154130),(347,9335169522660099391660),(349,9187577545776375971992),(351,9335169522660099432620),(352,117659421892654),(354,12322888959833657188366),(369,828762947891413043),(382,614054529363309102598229131288),(388,1139547609419391129),(390,2007229),(395,916185040805901156987932467227),(399,423370803921633306),(404,56826413423925238221193362),(416,8412728726289198473376),(417,117570471175457090184601610),(418,123709421150354),(424,2515266397298923014271456770277404),(430,10551929453568162258958),(431,16616688715106468934918845048620662790),(432,968391031765778567),(446,16913375404),(454,4464548966684518973472),(457,12027664488512367419398),(462,1040450275608486038),(466,1035947225669755014),(467,67133518578305132504567109716080394274),(475,1026938926634991766),(482,109417084843002236905455690),(486,1486230763086635018),(487,128656685744223),(492,129206710821018),(495,130305953980587),(502,1378133375638200343),(503,62871706699349633019265160),(504,69520097640890996886749318),(505,1139544861848338604),(516,4612208495364972273746),(529,76473745596118427319787680),(530,41376846295523683989673003941455052936),(531,9298276031765712560231),(534,8412728725739240865937),(536,117112015798416),(540,101711335620639),(548,112443752373287389384572978),(554,8670811988390866796691),(557,436892598322716704),(559,9298276034515499262167),(560,203421664428114),(562,1855549574715605080),(571,837748699420827695),(574,968389381894357081),(577,102816283967549),(583,7895891089862395895824),(587,123314123386405015289085977),(590,113256207859745),(591,1026944424662982860),(592,1121521666105204940),(593,1026940026482163865),(597,1121514518809747640),(602,1121521666105114777),(603,9335174022963675136160),(606,138554908508349),(609,15369617503),(624,139103523578056),(626,3481903),(629,117661301694603),(630,299616552193190518950048956448),(631,15369437304),(632,11031603344631304355874),(633,3579024160510886273046),(634,3579028655864109285398),(635,3948067150369521066031),(639,7933036814230610911367),(640,126450683093025),(645,423364756406353958),(650,10551929453568162258970),(651,1884387),(652,127558852591782),(657,1121523315305160857),(659,76170997623373503883722891),(673,15369625702),(676,2028404386284037923462673126735878),(680,136355080093864),(681,128108541313192),(682,13355929156955920621615),(684,1441182120482701337),(691,1657384043010449455),(700,2515288693821595256373964144181282),(702,134702658117778),(703,10884029392041627942946),(727,14362001441),(728,29922832695026112912244742),(730,100616656593031),(733,138554908508340),(734,2170465435547780508135207559380998),(737,940945655644524568167362011184),(739,12987624833856863739936),(744,139104932765880),(745,1044953873154768926),(760,3473502),(761,14351864145614343323654),(762,128107534688406),(763,14499438098204019736582),(764,14647012050793696149510),(765,14315123789751604543522),(766,14942159955973048975366),(767,15089733908562725388294),(768,15089887040847405711394),(769,229255959691314),(770,9187577553475574890696),(771,1914056233065988110),(772,3514655),(773,3547451),(774,55616380669045303061651592),(775,1135030261869674529),(776,3481873),(777,3514641),(778,15052930516600733884422),(779,14499591230488700059682),(780,423364206314962958),(781,163425615864559321056148537350),(782,3318043),(785,563001634427625504),(790,1121530462063755417),(791,76473745605103084304244904),(794,3350817),(795,14647165183078376472610),(796,14794739135668052885538),(797,3539038),(798,3187043),(799,12064621012759039246370),(800,103366643761291),(801,963866534706176086),(803,3186987),(806,3383599),(807,76170997623360860506636442),(808,9298217485518434058379),(809,544987235649708064),(810,118207567044679),(811,3547439),(812,3186995),(813,6936818045462168944774),(815,76472970648196653763477643),(816,1693422187489067064),(817,8486326530506415587462),(818,684627416971264024),(819,3547447),(820,1026919683100868776),(821,963870386016665623),(822,3416379),(824,1013428677374058641),(825,1117005969499996217),(826,927827293534535741),(827,80273610948709),(831,41376968022170468996453408652468281376),(833,3547457),(834,194075681030176),(835,14363025554),(836,14647165200672710262850),(837,14942313105852063088706),(838,80273610948638),(839,15052993570294320398402),(840,1035908187906162790),(842,2028434101983653380217992707850250),(843,1135020363916157006),(845,15368724513),(847,12987543769062363111456),(848,3481935),(849,3514703),(851,837770698043023529),(852,208915598876779),(853,3449175),(854,3514711),(855,1116972981198831736),(858,824256598410469415),(859,423371354281426970),(860,1053922586415644778),(862,122408203798455938494070850),(863,122406174417886809864421391),(865,3023207),(866,117661301424274),(867,3449191),(868,355810211233259542),(869,8486511180284925698087),(871,297137347494716228791800496162),(872,126457662455903),(873,616559426170546527090717753373),(874,1121523865128444088),(875,3481963),(876,56825306493165181198278796),(879,4612231017761222754398),(881,563016481056096304),(882,7707625169459404252292770085273634),(884,3570100278510990838546422664577054),(885,1135041810701648007),(888,138552290541663),(889,851282596503937190),(890,1666395640982986802),(891,113259361722383),(892,138555176919241),(896,12617969311018801094687),(899,9298280537014742220980),(901,916151798998420677817390448690),(903,1441184320109936669),(904,1035943925054292115),(906,68727597678652),(907,1053958323832209555),(909,1657381842778980369),(911,51681073430560),(913,68727262249054),(914,3440734),(916,3506270),(917,936862535503691847),(922,111613048217770),(923,931005871208383140415272714336),(937,128657222615135),(938,15975362285431414972430),(939,972895730904776839),(953,563008783602286640),(968,2150183023526277184971203076702218),(969,126458199326815),(982,1013428126947156118),(983,136351656902713),(985,819735405792378934),(987,837749804301860922),(990,927821796849270862),(992,963869287847886934),(994,968374537145409671),(995,15089999657227509891106),(998,544987235649716256),(1000,436900844861259805),(1004,1135006073687965820),(1006,247605539200129040543652315146),(1008,1711436585125765149),(1010,309521583849251543470790049826),(1011,1116992771535577142),(1012,1441220608355901472),(1013,1711543788650274848),(1014,14315123789751940145186),(1080,1008901983707070513),(1081,13429788191944845393964),(1082,11678122033),(1083,12322888965331752706122),(1084,196819561537603),(1085,196819561537571),(1086,15302598865),(1087,136349106503729),(1088,11142049619144025038865),(1089,3383655),(1090,3383583),(1091,1117019166458323040),(1092,9150621011629736509529),(1094,563001633689305117),(1095,783720353071489158),(1097,28411823012470417455759374),(1098,3449209),(1099,86441664338046867269173273),(1101,927843788289327131),(1102,2213825487468333629454),(1103,36573806509522561362239505),(1104,1585320401054597151),(1105,1693419988130259032),(1106,355801964828901393),(1107,8634040110076361064586),(1108,3383390),(1109,8264843959344266731547),(1110,563016480183746616),(1111,53332622835744),(1112,436900846807679008),(1114,79171347423262),(1115,3481959),(1116,481941791286280230),(1117,544999333499224152),(1119,232749654376493142173167042574),(1120,468426043595022353),(1121,544992186069549104),(1122,1026937277300465809),(1123,3547423),(1124,11142297321521979711530),(1125,1504255607157899278),(1126,175925618925600),(1127,11142099159290017587238),(1128,232747236229651964539936358414),(1129,108205613165563492789141574),(1130,8412683683694915035271),(1131,15033565217),(1132,13577348622738778431536),(1133,124523823969273488976773152),(1134,1396182408629731366),(1135,1441220604195176496),(1136,1657391190573965353),(1137,118211527385238),(1138,51681073422368),(1139,1121523864993988761),(1140,1139513522008596634),(1141,963850593868234838),(1143,55314591967526261657600136),(1144,3514721),(1146,3449143),(1148,1134987379708313724),(1149,1008886590141939808),(1150,202317388120111),(1151,1026944424327389391),(1152,9335079445721628926112),(1153,9335079445721024561305),(1154,1396217593001721878),(1155,138552827412575),(1156,14362984543),(1157,3383607),(1158,3948026603128125538351),(1159,199018786103370),(1160,3800452647788931833870),(1161,1117010367546572857),(1162,9335079440223802351815),(1163,1396148323769171990),(1164,3416445),(1165,1117015865104793657),(1167,125359426699421),(1168,103366643785867),(1172,15369683039),(1173,113261375381550),(1174,138548934582331),(1175,1035930179346415677),(1177,1135035759427665981),(1178,1612355193964904486),(1179,136353267253343),(1180,136353804124255),(1181,563001634427650090),(1182,6936818044912748675218),(1183,128649773473822),(1184,1053965465020031072),(1185,842269349062525062),(1186,98967590600734),(1187,1135044010866147544),(1188,423355959239426062),(1189,16711983288),(1190,842274297670213779),(1191,3481969),(1192,102816485294234),(1194,1139547061005811892),(1195,94905289007684416478355482),(1196,972895727079022663),(1197,3449203),(1198,6494024117452704669832),(1199,1053957775351300234),(1200,202317119479825),(1201,170980635459634),(1202,64987400504012844940984455),(1203,1121523865061097589),(1204,4612208481068099493917),(1205,544992735825428536),(1206,102816753819802),(1207,226503422312480),(1208,2028404384168011861222355525255174),(1209,423355959239458838),(1210,111063292403859),(1211,138555109056542),(1212,3416435),(1213,8634044613675988443274),(1214,1117021357562339383),(1215,1666400589724663858),(1216,936862535235256395),(1217,1896046233139953702),(1218,1396148323836420118),(1219,86441664446142054620454934),(1220,9150639005139001606187),(1221,11437445227251558113302),(1222,1630371791766306890),(1223,9334894774494990540970),(1224,13208332681418425950255),(1226,134704335896755),(1227,170981843419186),(1228,6863013050369096958087),(1229,1441218404903419936),(1230,13577348630436500594705),(1231,8634004066435935133834),(1232,10551893412126692425745),(1233,6936818046562150334610),(1234,7600878270131204579382),(1235,1666385743700254775),(1236,226503153811488),(1237,16980410568),(1238,118211057508499),(1239,1035927977034801206),(1240,115462613713035),(1241,9150404814659709632569),(1242,3416427),(1243,134704537428114),(1244,1139513522210095274),(1245,8634004052691838460042),(1246,125359426773199),(1248,208915598762044),(1249,8486470663288824971398),(1250,1013428127551529110),(1251,1657393389530382384),(1252,13651644583309495123998),(1253,936862535503896711),(1254,968389382498336903),(1255,1121521666642092236),(1256,128651249950750),(1257,129758144315562),(1258,125359426838743),(1259,9298280537015480680660),(1260,15302664392),(1261,13872514559909296537625),(1262,788210208870621214),(1264,136903694680169),(1265,136903694032953),(1266,1135044010866049236),(1267,1049464071731683532),(1268,123709555318944),(1269,2028448957264014187371642338213922),(1270,1121530462131003561),(1271,1666400589724794962),(1272,136905573990569),(1273,6715398548333900587023),(1274,923334690366144648),(1275,14094540954),(1276,10551929440923711389721),(1277,53332622901280),(1278,1121520016703504534),(1279,1441220603993653277),(1280,134702725243050),(1281,86441664356061815668711446),(1282,708163969013839111175342243872),(1283,63778251849810),(1284,102815746965565),(1285,1657384043480358991),(1286,61057026490673648194666635),(1287,1035925232752582790),(1288,6494042137350181625991),(1289,3407966),(1290,203426094538802),(1291,136904500322521),(1292,1855551773738893372),(1293,788223404620783751),(1294,423371354281492506),(1295,1026944424327389329),(1296,423369154989801494),(1298,6510280729),(1299,837770698043064359),(1300,1950088878576943126),(1301,8486475169637500305608),(1303,828762946549137542),(1304,75264635318071910108684488),(1305,8486331036855090659496),(1306,1121530463070388391),(1307,11584825526706189361181),(1308,1612355193965133894),(1309,824256049930616982),(1310,563013732344332336),(1311,481941791286313002),(1312,139100771664029),(1313,125359426838728),(1314,1026944424662507673),(1315,534855084556336815274632355976),(1316,115462278439051),(1317,11437373169657520209951),(1318,932325396946477086),(1319,1040450275608510671),(1320,1540278906014392339),(1321,1441182120549810201),(1322,203426093613138),(1323,1139539361203060853),(1325,563008784273490000),(1326,14020647011082119381049),(1327,563001634427633696),(1328,93698687838109396166205462),(1330,229256563949676),(1331,13873608934620693921833),(1333,972895730301067417),(1334,103916064104594),(1335,1657391190574424112),(1336,69823878770938177635631308),(1337,842273197286178962),(1339,846779546028187787),(1341,1134992876125462556),(1342,65288746528717261354746001),(1343,15302459549),(1344,2150183021712667094620374800023562),(1345,972895730502123655),(1346,1666395639304904723),(1347,101167352037399),(1348,9187505493131415617696),(1349,175934275977248),(1350,193520556695584),(1351,86441406191729420733243409),(1352,28723388447),(1353,1657391190574424111),(1354,65289410570967669760229521),(1355,1441220604195176480),(1356,1441220604195110944),(1357,8412557571358597644445),(1358,846779546498138282),(1359,1139547610761617589),(1360,247606446115881703097323814922),(1361,136903225057464),(1362,1062978719843696715),(1363,128106997809320),(1364,53199119357155448965939336),(1365,436900844592824345),(1366,1117015867252736089),(1367,1139547610359202005),(1368,112443752373287389384835154),(1369,8597218685024632193230),(1370,837770698043064486),(1372,75263159357832243644145800),(1373,8412728725739174199456),(1374,1896072624640639014),(1375,65288783476248604570755208),(1376,927841582420713487),(1379,1612347497450889254),(1380,163425616491775641710397308934),(1381,108202698242195238399959087),(1382,9187577528183787217063),(1383,14094123083),(1384,1135035757280157795),(1385,1135043460975263849),(1386,1040433780853498025),(1387,2028374673607142817089751238328326),(1388,1008919575893114961),(1389,1117021365884239977),(1390,1116991675178483832),(1391,14020660539479160438844),(1393,1135009368799879226),(1394,8412728721337704718481),(1396,102816283967627),(1397,8412557571359201657000),(1398,138554908500148),(1399,1026944420635943057),(1400,1612355194233610310),(1401,76171514217778713208750280),(1402,1693419988130259000),(1403,68915671624569631903293594),(1404,68915671629080378624761991),(1405,2028481146123219314910669719347234),(1406,1053955572838252627),(1407,623997043402050974995499638963),(1408,968374535332282392),(1409,9335169522660099391665),(1410,79168125919262),(1412,41875732751773341247831950807077806230),(1414,968375087236694151),(1415,1035941169831927838),(1418,123705258901528),(1419,113259898986520),(1421,1053941280395296874),(1422,1026919682631098536),(1423,8486430115490425069607),(1424,963870386016215063),(1425,8633913996085943459883),(1427,963872585039691799),(1428,1008885483583037465),(1429,1035926881885814886),(1430,175925887434799),(1431,9150620988537844391975),(1432,11437373169657520111647),(1433,3367548648892260790728930442054176270729756678),(1434,175925887361056),(1435,1441184869798633497),(1436,11437247068317056942099),(1437,16616688732437931716369072554770653190),(1438,968367938397724810),(1440,8265069139324829949967),(1442,1540348726613663766),(1443,16711983320),(1444,747786514375139103323181146126),(1445,96723363782084074471358512),(1446,126454038577185),(1447,963817602411536399),(1450,1711436585662816333),(1451,747805852612901954708832616486),(1452,828762947891437703),(1453,1040432681274515591),(1454,846779546430816403),(1455,10847144907794660253719),(1456,7896048723000072126550),(1458,837770698042949779),(1459,1914089222441812010),(1460,2535600814892773518725530872250402),(1461,9187505493131348148381),(1462,1121530462734844057),(1464,117659489091670),(1465,563008783870836778),(1466,1013428677307007121),(1467,117269494108169190139822114),(1469,1026944424125636753),(1470,1053939631262097546),(1471,8412728726289198088337),(1472,1121521666642092189),(1473,2072671),(1474,9187505493131415257245),(1475,166029410222094),(1476,1602473784304346536324238242103311),(1477,503638508511075218679651362702857299361826),(1478,626472923997202643147464048809),(1479,113259362132049),(1480,1135041808822624435),(1481,9187577550176100221080),(1482,8412670170694258139277),(1483,1053965466496508000),(1484,436900846807670816),(1485,1116992772810154000),(1486,100067572031634),(1487,792372905794208177751364730894),(1488,846779545893945483),(1490,1139547609419653304),(1491,55617266144289887205113992),(1494,6752197464743073595422),(1495,13208332681419566997542),(1496,1053955570891857998),(1497,64684505060910222651138134),(1498,936862535504150543),(1499,1026919682966642856),(1500,13208350699117684908079),(1502,113648177664765879021682744),(1503,777502516148493539412450148399),(1504,927843781712404495),(1506,9298212957725321977899),(1507,6862891436128740794384),(1508,9150512885652569923662),(1509,544992186069614648),(1510,9298275989428407902297),(1512,106394622638973019944108064),(1513,13577366647034033340433),(1514,68727262240862),(1515,7637866378407462453382),(1516,8633724777281293246507),(1518,76171477256676639001739320),(1519,842273747645841542),(1520,8265105217604838694970),(1523,4464575984980996653081),(1525,166029410254886),(1526,238048025894944),(1527,69521167570066619963170950),(1528,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501412,get4 s2501412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c11082810141 0xba45f6405380a6 0x16640ee86ed02cb 0x274c293856d0362) (w 0x56c0c6827300a6 0x14ec2a783c70a22 0x3e404b89470df2 0x1614495865107e2)) (q (w 0x133c26a849f0712 0x160c2618b8309a2 0x334021806307ba 0x23c00580bd0a2e) (w 0x2424031c58700a7 0x1a0c17d88cc811f 0x3e458b86a90e3a 0x143c1c483990902))) (q (q (w 0x130c047805302b6 0x1bc426784d1079e 0x25e031804309a6 0x2f640584fb0f2d) (w 0x160428880971255 0x134424f80530b12 0x18c2618043011e 0x251a04bc063126e)) (q (w 0x134426783890a96 0x25c2538b4709a6 0x23e04780530086 0x25e39f84fb0e61) (w 0x9d43718581079d 0x1be42c489371256 0x1bc450f8389012e 0x130c26984d1099e)))) (q (q (q (w 0x23c20880530086 0x13ec3fb405380c6 0x14e2031c0530f2a 0x1562047c53b0372) (w 0xbc403140978cf2 0x1e5427c87f8819b 0x16a4483418d80a6 0x8861ed84ea8437)) (q (w 0x632140c67f0581 0x37c335418d85e2 0x15bc20486d081bf 0x177421985a70a96) (w 0x33449b84ab0bb2 0x172a160c2e90de2 0x199c44a82d3011e 0x1aa406c871d0e32))) (q (q (w 0xf3c03183990902 0x1bc2047c6f10b52 0x1b4402184d30186 0xe24269808f079e) (w 0x1344261849f099e 0x258c4c243a18086 0xaec4d180bd0522 0x10242d385d90222)) (q (w 0x110426380d90a26 0x17d42b786d10866 0x24dc4eb854b1566 0x18c02985110742) (w 0xf3c16081a10de2 0x130c24f84cf0712 0xaee02184d309a2 0x70c148899705a9))))) (q (q (q (q (w 0x1614196892b017a 0x17d415c86d101b2 0x169c25e85bb0a96 0x17642ee8433098e) (w 0x134c06689370956 0x13441c4849f00c6 0xaec2618043099e 0x42c49a40bd85d2)) (q (w 0x161449581c305a6 0x1c3438186671106 0x1604368853d0b96 0x130c268849f00c6) (w 0x1bc42d480bd0576 0x2332066c04309a6 0x70c169890b0cf2 0x1b4406c85851256))) (q (q (w 0x24dc4eb854b0bea 0x18c288815b019a 0x13441c4849f09a6 0xaec2618043099e) (w 0x30c40140bd817a 0x160c17888071002 0x10c26980530b0e 0x217c1c440cd817a)) (q (w 0x1f6a085c4a7094a 0x1ddc40088030da6 0xaee0298807100a 0x1fbc1a78b2f1139) (w 0xb06029886f0f16 0x15bc3c489691029 0x32c43643a1947a 0x169c25e832f0742)))) (q (q (q (w 0x14ec15d82c10bb2 0x43c44783c910ea 0x1b401180ff0316 0x131c2c3858b081e) (w 0x3642198441098a 0xe544e2858308f6 0x134c02984ef0712 0x14440ad80bd09aa)) (q (w 0x10c26884cf0216 0x33617480cd0197 0x1344269845f093d 0x161c2c18043094e) (w 0x2d1c22f410b817a 0x29ec0918ae28577 0xccc14185cb02a2 0xa84442864d112a))) (q (q (w 0xdc40d686790cfa 0x21d42df853b0aa2 0x43c44780cb0792 0x8c07f818b0222) (w 0x131c2c5840f00da 0x11ec06c8441098a 0xaec1c48395138a 0x134c02985870b06)) (q (w 0x33426a84cf09a2 0x2f4085851102b6 0x68404740538086 0x262c495408f8b02) (w 0x172c38685850cce 0x1b44061853d079e 0x24dc2d482f1011e 0x143447186f901b2)))))) (q (q (q (q (q (w 0xe2426986f100c6 0x130c02184cf09a2 0x109c58d406380a6 0x6cc5a385430b06) (w 0x134c4de81b5035e 0x14c03180430a1a 0x2992031c18d00a7 0x172c3a987050ade)) (q (w 0x24243c9853d0b06 0x10c269821b120e 0x2424031858700a6 0x162c140406380a6) (w 0x14440ad854b09aa 0x24244de89d70b06 0xe240318939139e 0x241c26784d11252))) (q (q (w 0x10e02184d300a6 0x103a029c34f1381 0x2bcc3024063898a 0x28c124806a811f) (w 0x132420740bd813e 0x1ddc4ab87f28187 0x14c40c40cb9006 0x210c0298846819b)) (q (w 0x5cc3bc410b8efe 0x10c454410f8eb6 0x5ac0b0872e8223 0x636039874c82a3) (w 0x5a43b18b290f3d 0x86e24e882c82d3 0x1e9c124c16f109d 0xaee0b3874e8503)))) (q (q (q (w 0xb0602181c30c31 0xaea1d0cb470c09 0x14f44b042bb82c2 0xf3e2178670878f) (w 0x1e7a204c39b11a9 0x109e062878102c2 0x110606780f30229 0x2a0a22fc4170f35)) (q (w 0x6e4016446381fa 0x1d440b9876e88cf 0x19d441c42bb8576 0x1d1c0e18738893b) (w 0x12962548510893f 0x20e441a8bb10ac1 0x12ce5cb88528957 0x12f622784531455))) (q (q (w 0x1cc2261c16b1341 0x2142262c76f02ea 0x5bc3ca42118422 0x54426244ef8ff6) (w 0x131634b883682a3 0x672068c04301a1 0x3ee17387c501f6 0x55a0a9c04302a5)) (q (w 0x10c23541578086 0x13e6021850888d7 0x55227dc0430a09 0x10c0ac41558086) (w 0x1416021850682b3 0x11ba281c0430a05 0x10c238446f8086 0x11b6021846c88e3))))) (q (q (q (q (w 0x1002283c04311b5 0x10c20144018086 0xffe02183fe8807 0x2522202c0430809) (w 0x10c46845098086 0x143e02188928a1b 0x22fa293c0431119 0x10c4fd45438086)) (q (w 0x15ae02188ac8aa3 0x28822bdc0431405 0x10c36f46058086 0x1886021863a8c33) (w 0x284a312c0430e49 0x10c394462b8086 0x17c602185f08c77 0x25ca18fc043063d))) (q (q (w 0x10c05946518086 0x19ae0218a5e8167 0x24ea337c0431161 0x10c52d46718086) (w 0x19ee02188b88ceb 0x13b233ec043140d 0x10c44f44ed8086 0x1a660218aaa8cff)) (q (w 0x22ea368c043115d 0x10c44b46d38086 0x1b8e02187228dbf 0x2872373c0430e29) (w 0x10c3e646ed8086 0x1bc60218b728ddf 0x1dca37cc0431219 0x10c31147058086)))) (q (q (q (w 0x1c26021871e8c47 0x28fa143c043050d 0x10c285470d8086 0x1c5602189108a17) (w 0x2f4235bc0430d6d 0x10c3e847198086 0x194e02186528e3b 0x8e238fc04311c9)) (q (w 0x10c5ee42398086 0x1c8e0218bca8e43 0x2302392c04317a9 0x10c06e47278086) (w 0x1ca6021896a81bb 0x4ba3a9c0431689 0x10c015412f8086 0x1d960218b988057))) (q (q (w 0x230a1c6c0430719 0x10c4c347738086 0x11be356846e8087 0x37e59080df0f29) (w 0x1d023c9c38f08e1 0x8643e047c9969e 0x1f4603981568f9b 0x16742cd823d0d9d)) (q (w 0x1f6e03881568fab 0x14123f7c5890165 0x1d5a3f8c41b0d62 0x20c201475781fa) (w 0x4e40328264901b 0x17d42a940658446 0x215e09181548beb 0x218e002800b0201))))))) (q (q (q (q (q (q (w 0x57a441c1e304b5 0x2a4025801b03c6 0x55c0aa825f04ba 0x6e15688c70cae) (w 0x57e1068a9910e5 0x732367c1eb0d9d 0x6c1b7488b9106 0x2e7a00dc68306e2)) (q (w 0xdaa446c6830cae 0x17f40d282eb066e 0x6ec0e082050416 0x1a0c32b825f04ba) (w 0x224643e80a4911f 0x231c3104893822a 0x18aa0acc159112f 0x83418f48999232))) (q (q (w 0x227e1a78b34913b 0x1f1a440c2751101 0x22a61b8836d03c2 0x992456c1371375) (w 0x115445648af959a 0xcd44e04455826e 0x75c14f819a9163 0x2ba20cdc2e505c2)) (q (w 0x144c43548b38446 0x22ee12f80b29173 0xcba45ec06d1301 0xc8c4fb48bf86b2) (w 0x230e08889a89183 0x1fca468c07102a9 0x236e5a488130e2a 0x25ba472c06d0a11)))) (q (q (q (w 0x59c03748ed8222 0xa14525406f81b6 0x23de08886e091e7 0x9ec2cd49078b3a) (w 0x230c4a788d89213 0x59c4fc48d98be2 0x24463568470921b 0x230a48ec1610ef9)) (q (w 0x180c315492384e6 0x6540cc85648c07 0x14661c58518924b 0x249e3ce87c902a9) (w 0x24a64758b6116b9 0xce01980f511dd 0x17ea477c135029d 0x1882495c34305da))) (q (q (w 0xd5c5d949318036 0x24e641f8aee926f 0x1a3a49dc135007d 0x126c24a85a916aa) (w 0xd4430084fb0a0a 0x1ac41b682a9046e 0x189c44289190cf2 0x21140ab85430a1e)) (q (w 0x454174830b01b2 0x20743df883d0236 0x4ec18787f90b5e 0x1b43ce803f03be) (w 0x150e32988448a1f 0x464043830b0fc6 0x1fe42d78103034e 0x20ec01b850f019e))))) (q (q (q (q (w 0x2e52287c1851272 0xc2c2a146278792 0x22c01187e30232 0x6143fc85af0a1e) (w 0x105c27c450f806e 0x244c2d7838c8a87 0x20fc03484b5108a 0x143c24289391076)) (q (w 0xdc0c2883f1122 0x1aec27d48918a1e 0x99c13f87e30036 0x1b428784851122) (w 0x16bc40e87bf107a 0x143e3ce89391076 0x12d442289130719 0x13e4208809f00d2))) (q (q (w 0x20ec0c285af107e 0x224628780371272 0x20c48984251055 0x1aec341801b119a) (w 0x20743df883d1122 0xdc0c285af107e 0x1f8c133850f0f3a 0xcd449e442584fe)) (q (w 0x224601f85af166a 0x13e42088627013d 0xa4448868111e2 0x46406a80cf0206) (w 0x7e43f184250236 0x16bc41f827f03ee 0x6b449c883b030a 0x1096287893b006e)))) (q (q (q (w 0xba408d80cf1121 0x80227cc5af119a 0xed40e8802d021a 0x33c1c481a7077e) (w 0xe3442241d181aa 0x74408d82e90616 0x16bc41f84f90166 0x228435d8683035a)) (q (w 0x184034887d0822 0x20fc21280a3013a 0xdc49c883b030a 0x746287879d1276) (w 0x5c02282a906bd 0x199c0ab82d105a6 0x141427a86bb118e 0xd7e1b8836d046e))) (q (q (w 0xb4c00b80451591 0x242c0ab815305a2 0x10441af8679110a 0xba40fb80d90146) (w 0x1efc41e811b022a 0xc3c3fc85af103a 0x24e441d81850276 0x1e7401f803703be)) (q (w 0xd7e0e884850a1e 0x69c1c483b50059 0x7c404e806100d2 0xdc0c2810d03ee) (w 0x279a086c0cf01aa 0x7c604e820100d2 0x20ac33c88850085 0x9fc3f188c51122)))))) (q (q (q (q (q (w 0x364081802703e2 0x16bc41f810d0232 0x24ec01b81ad030a 0x744242850f0f3a) (w 0x10e1af80cf01aa 0x69c1c480290791 0x7e403080690232 0x10c051809f03ee)) (q (w 0x12141af80d5019e 0x61441f850f03a2 0x12142a84043806e 0x16bc4b68abf021b) (w 0x20ec19682a1007e 0x10c49b81851272 0x23bc0178007007e 0xcbc49487cc834f))) (q (q (w 0x24dc47781a714ee 0x116a0d3c03f0086 0x2e8447541d185d2 0x24dc0338145019e) (w 0x614477803f0086 0x13ec34280a283e3 0x24a2100c48510fa 0x1f04069814500c2)) (q (w 0x10c49b818511de 0x1f020f8c1f1007e 0x23bc0a2806712da 0xfc0218937030a) (w 0x2afc489820086bf 0x19c3e08ab906be 0x16bc41f814507ea 0xfc02189371076)))) (q (q (q (w 0xbc0c2893911de 0x13cc415435f83e2 0x1f04033809f118a 0x3641af80d501a6) (w 0x1e7441d85af107e 0x24e40d387e30086 0xd7e0f8802f030a 0x231408c81d11055)) (q (w 0x1f04033809f10fa 0x16bc41f80d501a6 0xba410041d1830a 0xd7c0e88113022a) (w 0x16bc41f81f1005e 0x69c3f180431076 0x1a2a0d3c1851272 0x8dc0f081a50836))) (q (q (w 0x12541b8836d05a6 0x244c27d85050936 0x1f041528ab9108a 0x5141fa80670136) (w 0x33c47a86790d62 0x2d840818629110a 0x20f406c802302ae 0x1fe42d7881d0f7e)) (q (w 0x1e7449c883b030a 0x1b401f8043126e 0x16a41a84103834e 0xdb42e7823703ce) (w 0x1acc341889506e2 0x211427d80d10d76 0xa9455c848505d2 0x26c3e081150226))))) (q (q (q (q (w 0x20f40a283f500ce 0x4ec18785af0f7e 0x24dc49c883b030a 0x40c0d3803f0086) (w 0x1aec139801a8137 0x1f8c41584170a0a 0x1efc41e808b011a 0x34603685af103a)) (q (w 0x34447580570651 0x24ec04d80cf01a6 0x10c49b879d034e 0x10e01f89391076) (w 0x17c204dc45901ad 0x44450c40d18dae 0x295a081c56f01af 0x9cc0374113866a))) (q (q (w 0x69e08886b080df 0x230c1a583471255 0x746139871f0ca2 0x78613985af1185) (w 0x142c0e8811f0b79 0x1efc41e85831086 0x70c13985af103a 0x1dfc0f082ed05d6)) (q (w 0x70c03787610086 0x1f403b87c90ff2 0x1f8c3ce80831056 0x74624b850480df) (w 0x1f8c3fc82730e29 0x61c5c2406f80de 0x79e19a871e83c3 0x24c20f8c0c70541)))) (q (q (q (w 0x16bc40e87bf107a 0x8063f182730f3a 0x80404185871055 0x1bc420879d0fc6) (w 0x80620f850480df 0x13841afc4b9079d 0x12ec2a1883a876b 0x1ba1dfc5af090a)) (q (w 0x169c39243cf8b0a 0xba41e788430bb2 0x20ea1e7c8471226 0xf3c24284bb09f6) (w 0xbbc3b089130b5e 0xf3e08886b10ff2 0xefc1fac58b1055 0x2a341fa43bf80de))) (q (q (w 0x1ac403785af1076 0x14ec4b044258222 0x11662c585dd1056 0xf3e1e784d30849) (w 0xd4431282a91305 0xdb41b8823704f2 0x20f409d81110cf2 0x177c18785af0f7e)) (q (w 0xd0c03c83f4884b 0x20743df879d02aa 0xa14196811d0b5e 0x23d430482cf05a6) (w 0x9e42fd86250c76 0xdc419a8237068e 0x1efc41e867906da 0xf3c212877f0b5e)))))))) (q (q (q (q (q (q (q (w 0x44401f87f900de 0xb4c02180de87eb 0x9ec333877f0e82 0x19e4461862113fe) (w 0xf3c1fa88470222 0x42a1e7c7f90b5e 0x11221fac83f076a 0x1f0429188410a26)) (q (w 0x177c1ac8355077e 0x1d0437f80430216 0xb2413d81fb0ec2 0x244c17782f105d6) (w 0xfc19a836d06de 0x1fe42d787bf107a 0x1ac433c8557079e 0x1096312895b0e26))) (q (q (w 0xfcc42085a70de9 0x116e2ab81ab0a46 0x1bec1f9822d0c71 0x177c2d084490b4e) (w 0x230c2c98504892f 0x15843e0845b0592 0x16bc54e82030432 0x1b5c1e7806f0ff2)) (q (w 0xfc312895b0be2 0x16e41f9445b877e 0x190c22d44b98362 0x116e2ab84b900de) (w 0x694345841b0da1 0x9dc24a849b068e 0x1bbc1c6836d04f2 0x1efc41e88451226)))) (q (q (q (w 0x13863fc85af103a 0x18040e8c1d11449 0xdb413c8277068e 0x116c3b082ef0d32) (w 0x20743df883d09c2 0x1ac433c87f90b5e 0x37c302445b884a 0x9dc1a8c3510552)) (q (w 0xbbc34c836d04f2 0x116c3bf80430ec2 0x1fe42d787bf107a 0x177c33c803f061e) (w 0x116c100874088b7 0x2f4a22dc6b10b5e 0x22a40e844e184f6 0x1d04021876105de))) (q (q (w 0x116c423810b09c2 0x16bc40e87bf107a 0x19e42ab83cf0ff2 0x74638986e10d62) (w 0x194405780450255 0x1e7406f815705a2 0x27fc1a481a50c3a 0x20f43b082ef06da)) (q (w 0xc3c3fc85af0f7e 0x199c31d8609007e 0x4ae13b82790c42 0x294a085c0430215) (w 0x16bc08587610256 0x1c4c33c85570ff2 0x7843bf410b908e 0xbbc1a784110ec2))))) (q (q (q (q (w 0xdc41b789c71226 0x211c085874104f6 0x19e441f87f90b5e 0x42e0e8883b0dc2) (w 0xbbc3b083bf08b1 0x9ec1b882e91226 0x19e403787f90b5e 0xfd2095c6e10d62)) (q (w 0x1fe417787610086 0x78641f83b48087 0x1e7406f8a610dbd 0x7843b0803f0ff2) (w 0x9e413b81e106a2 0x1d0402188c306da 0x20ec08585df0256 0x1824333842503a2))) (q (q (w 0x1efc41e863b0c42 0xfc18787f90b5e 0x44438986790aae 0x17ba01fc06f16e2) (w 0x186a021c3551402 0x44438140418082 0xcb402d832a80df 0x42e44c85e880b7)) (q (w 0x97c1308bd908ed 0x7461f083cc8257 0x11c00a820912e1 0x18243288155063a) (w 0x786315866d0c76 0x82620a84130d1d 0x1c2218ec89702a9 0xcec384435184f6)))) (q (q (q (w 0x18ea1e7c175077f 0x18ea1fac38f08de 0xcf408544258d5a 0x11662d486e28217) (w 0x1c3a22dc589025d 0x4e432d446f82c2 0x5ac38444e1800a 0x12144f0852e89e7)) (q (w 0x144c31283f50d8e 0x1c1c2ee44f5871e 0x14164bc862a89f3 0x584293450f8b42) (w 0x34606885648a47 0x205a2dcc1610f11 0xd7c521461b85e2 0x28a4310461d96ea))) (q (q (w 0x18a610186708c4f 0x2c12321c291063d 0x195c463825d02ae 0xde42af88248d03) (w 0x2cec0aa468586ea 0x39c17582ed0672 0x14244618709118e 0xcdc2fd46998c42)) (q (w 0x1ace0a683430636 0x1944302812716ed 0x188430585490d66 0xbb403c807f0a93) (w 0xdbc1b886990672 0xfba34cc1110cf2 0x1c5c4af43e987d2 0x45a1f7c00b026e)))))) (q (q (q (q (q (w 0x61454a4035806a 0x1ace0968144822f 0x143235dc0830809 0x2af4312450d80e2) (w 0x1b8e23a808e8dbf 0x1bd62538b6d0201 0x13e4028854f14fd 0x8c16c82990cb6)) (q (w 0x1460d781ab00aa 0x154c1c083c315fd 0xb642a9c29909f2 0x1c12028c0510b12) (w 0x1a043104707882e 0x25e44e446818dee 0x1e9a38bc62b0ca2 0x1d063ce87a509ea))) (q (q (w 0x1e7a38dc71b0e61 0x5fe0bf876302ce 0x2e4a3b0c9411099 0x11342ec47bf9722) (w 0x1efa226caed0886 0xb645ef80f501fa 0x1d063a0879a8f7f 0x123a3e0c11d0ca2)) (q (w 0x101c27d8b7d0146 0x13345c985ed0e6a 0x1424478811d00e2 0x135c221863b0ca2) (w 0x137c0c782510b1a 0xcbc2b484cc8147 0x17445c985ed0886 0x17ac26489d2880f)))) (q (q (q (w 0x101e20383271726 0x68429c854b1355 0x230c17b84968343 0x9cc4ad8335068e) (w 0x1dbc49f86250e3e 0x1e3c3d087510f4a 0x137c20381a10146 0x16fc4a5817f0f7e)) (q (w 0xb6c06c829f050a 0x3f407a82d9004a 0x28e5ef8029003e 0x23320d0c273138d) (w 0x1d84224871f055a 0x4844ad85870dfe 0x19443128679105a 0x1e0420381110d92))) (q (q (w 0x59c3df85df09be 0x36414f82850b7e 0x1f0c40f801305b2 0x28c07a87630f3e) (w 0x229a051cbdf01fa 0x5fc2c585890f82 0x3f407a80d9053e 0x2f7c05180b30b0a)) (q (w 0x27442cc40a385b2 0x1b8432881218f56 0x47448f82bb0222 0x2edc123854b065e) (w 0x99c0fc80090aa6 0x2f7c4a580f501b2 0xb6405184f90a76 0x2c42fe43478532))))) (q (q (q (q (w 0x25e402281a50b46 0x14241a485e105ee 0x1c24461862b0ca2 0x1f3c412876902ce) (w 0x166428f856f0aee 0xbde2c5895e8163 0xbdc203c2730165 0xaea221c651023a)) (q (w 0x1044221815b170a 0x47417b44438b2e 0x1da4139890d0166 0x231c221856f1086) (w 0x23dc4a580b10c42 0x28412182288163 0x1d34208832f0487 0x1c7c038859d066a))) (q (q (w 0x21a217bc0b304e6 0x162c2c4883909ea 0x1944284811d05ee 0x211c3b6886d02ce) (w 0x36414288f70162 0x7c07a80250026 0xa7c5ef80fd089a 0xb6405184f90a76)) (q (w 0x1d02058c3470532 0x9cc059858b0b12 0x17c44e8894f0b32 0x3f406c80b10f56) (w 0xb6427c853b17be 0x108c48040b18532 0x28c26980b085ef 0xd1e26880a28163)))) (q (q (q (w 0x153c1a389cf011d 0x160426984f90aa6 0x28c4a582990162 0x12d408040a385b2) (w 0x15cc3ee40b18942 0x17b423a89ec868f 0x144524865f1356 0x4e4002865b00b2)) (q (w 0xc342eb44238146 0x194123866903f2 0xa6409c865b0846 0xb644a580a3000a) (w 0xa7c05180050202 0x138405140658166 0x7e42a941018166 0x13e4028858904ca))) (q (q (w 0x88c16d82d90532 0x26dc46040518146 0x7e42ee85d70162 0x19407c8005053e) (w 0xb644a583230cbe 0x2cc02881010146 0x108c47282648847 0x109c2c485850e82)) (q (w 0xb6c06c810106b6 0x88c03280f905b2 0xb6e05980510146 0xc8c32f854f1355) (w 0x2cc028894b0146 0x19416d84bb0bba 0x197a028c10105b2 0xb644a580a30272))))))) (q (q (q (q (q (q (w 0x17740ff80b680cb 0xaec5b684bb0b6e 0x19427480b782b6 0x2ea032c2d90532) (w 0x247c15d8b6d0976 0x56c4a5854f03fe 0xaec5c88b6c8177 0x2ec2a9854b123e)) (q (w 0x252c14c806509f2 0x4c402e406585b2 0x1940bf842701f2 0x2c202ec0a3000a) (w 0x2ee002806589b6 0x1a02080c6410145 0x153c0ff838913ea 0x15c193865f03f2))) (q (q (w 0x17742db81010406 0x36414f80bb0bb2 0x14416c894b0146 0x11d452440bb80ba) (w 0x9442a6858c8203 0xa6416c84f900a2 0x248433440518176 0x252c051829900a2)) (q (w 0x89c320405185b2 0x13aa028c0a300a2 0x176405883eb0202 0x2c64a58005061a) (w 0x14205dc3d713a5 0xa7c16c80a30162 0x2c62588ba480a3 0x1e92080c6f50bb1)))) (q (q (q (w 0x1a6c42542db8106 0x7fc0fc809c861b 0x235c0988af700c2 0x7e6292815b084e) (w 0x4020ffcb8f15b1 0x2dc21341019722 0xb6414f8100816f 0x7e2080c0a3000a)) (q (w 0x13e408088d70112 0x14405182d90532 0x197a080c05d0642 0xa64080835b016e) (w 0xc8c16c894b0146 0x30c32f405d80ba 0x252c551854f0772 0x406328879e816f))) (q (q (w 0x17744a580b71355 0x1e9449f850e816f 0x14416c80b683f3 0x252c00280650146) (w 0x19614f82d90146 0x24419781e70165 0x28c032805500ae 0x292202ec05d00a2)) (q (w 0x141108bd70dc6 0xa7c2a9854f1296 0xa6416c84f90146 0x1442c3805d00a2) (w 0xc1458482e480a3 0x17602882990cd2 0x1432032c2d7051d 0x28e3a1887102d2))))) (q (q (q (q (w 0x36417082850dd9 0xb665a38b7e816f 0x1b3a1dcc4190805 0x10ac5c243b18762) (w 0x161c0ee43d78312 0x2de05b865087d7 0x282211c05105c9 0x6c44c740a18062)) (q (w 0x11365ce82288887 0x13ea247c3811355 0x4f40204497891a 0x1f4404a80a901d2) (w 0xb7a020c9a100e6 0xc0c16e40958846 0x118a074c0f503a6 0x25209ec3890942))) (q (q (w 0x109a211c1d3060a 0x3d45d644b189be 0x13860038bee8993 0x123a09fc007027d) (w 0xdfc2044387870e 0x102600588ac86ff 0x12f2247c18b0c39 0x65454044bd8702)) (q (w 0x1156005845489d7 0x23a27ac5af124d 0x8d40af408f968e 0x13e62df812e82bf) (w 0x18ba1bfc38306fd 0x16fc01543838602 0x13ee2df87208057 0x1e4a286c2f10f29)))) (q (q (q (w 0x6343d5450f81d6 0x14e64ca8a34831b 0x152e42687610dbd 0x15363ad82fb102d) (w 0x1cda0f7c1ef1475 0x1ea22a7c851110e 0x186c3f945538a1a 0x1e9457a87a88ad3)) (q (w 0x1cc4179867e8b6f 0x1e943ca87a90ea2 0x69c38c45d18f3e 0x17861788a96834f) (w 0x18322f5c27b0e61 0x128c220461b81e6 0x18765a0879e8883 0x1d7c41b8bc917cd))) (q (q (w 0xd3c40c462f9066 0x1e92320c92d0ef2 0x2694334c80101d6 0x2c3c236846b0e02) (w 0x1b0c51c467f88d6 0x21d4384468194de 0x1fac11d85fa8d37 0xdbc1b681e50bd2)) (q (w 0x12c11784ea8477 0x1ea2361c31b0632 0x251236fc75105f6 0x2762371c27d04fe) (w 0x1c063d186f586be 0x2e12081c5a90205 0x33c359471996f6 0x22c0178aa88d67)))))) (q (q (q (q (q (w 0x139c5bd8aba8e43 0x1cde2f5870889cf 0x54415d84bb16e9 0x1e8c4ec474182b6) (w 0x1efe1838b6c8f27 0x1f06401899b10d5 0x1023e6c38f15e1 0x18ec38486110c12)) (q (w 0xaf408a40418be2 0xcec3be42bd8232 0x1fdc4d087388c23 0x194431d80eb0c12) (w 0x1fae0b587388fc7 0x1fe63c586d30f0d 0x166a41ec4191211 0x124c3a8483f84e6))) (q (q (w 0xc1c5ad44938f52 0x20dc3b288509083 0x211617d874e9087 0xbb43f688cf0bf5) (w 0x39459c47ed85d6 0xf841f3855e908f 0x7ac0f1853087c3 0x19e416488de90e3)) (q (w 0x83408886f90a16 0x144c4094885867a 0x26bc4014891902a 0x228610688c8912f) (w 0x85a202c6a30809 0x1fac3ca48a98c96 0x22b60c58b748fd7 0x1a52460c4d502a1)))) (q (q (q (w 0xf8e28f83e3047a 0x144c445834b0f0d 0x78c1f185610a36 0x97428580490326) (w 0x17c436b86210cae 0xf9404c41e3855a 0x7a40e883cd0e8e 0x17fc2de869d10e2)) (q (w 0x16842d28521086e 0x1574107832b050a 0x22dc0f181950406 0xab431589790be2) (w 0xdd438483351186 0x746038801a8133 0x118204cc1510131 0x80c2de832b086e))) (q (q (w 0x22dc289870d10e2 0x78e31589790be2 0x18840f181d10f49 0x1c2419a88c3055a) (w 0x7a62f886d7124a 0x7a60f488d10f31 0x7a439e81e30e8d 0xcd446182ad09ea)) (q (w 0x54404c890f0e12 0x1b5c08e813509ea 0x78c44540998be2 0x8b43e4851f06f2) (w 0x8a412e856301a2 0xab419a832f0406 0x2cc16388c30e12 0x1b5c49286210cae))))) (q (q (q (q (w 0x230446b41e38be2 0x26436283cb03c6 0x18243098013058e 0x162c05985870c76) (w 0x2662c5887507ee 0x5ac0e8c27103a1 0x21643e787490f4e 0x2cc3108099104a)) (q (w 0x26aa04cc5830b16 0x5bc36841e38852 0x78c0f4c7a31096 0x2ca0f1c42b0822) (w 0x12cc41f82298b16 0x29fc21386d0845b 0x1b840f181e9045a 0x1044214842b0222))) (q (q (w 0x1b5c4c641e38b06 0x1eac36285f10796 0x140409a87a7127e 0xf12062c0c502de) (w 0x17c436b884f0ec2 0x4d436283cb09aa 0x2f20f4c5830b0e 0x109c15d84d1005e)) (q (w 0x2340ad80c503d2 0x2640f185830b0e 0x18840b280b2818b 0x7c2c582e502cb) (w 0xc601780310076 0xb9201dcb7d0485 0xcd439a41e99396 0x233417481e90e3e)))) (q (q (q (w 0x1c5a116c6210d06 0xcbc08e815312ee 0xb7c142871f066a 0x182406c8027012a) (w 0xec11685870c76 0xc405988cd05d2 0x162c3108683011a 0x31404c81e30b06)) (q (w 0xec504871e804f 0xd3c3c340318166 0xa40f440c590d2 0xba420581e9881e) (w 0x1c04c808d03c6 0x134c0c7422d800a 0xb9407a801f017a 0x30c018418f800a))) (q (q (w 0x63c01080bd02b6 0x162c0f483d1000a 0x8b42c184df011a 0x1c04c81e305d2) (w 0x140038027000a 0xc646682288043 0x9a04cc6210d06 0xc2013c007000a)) (q (w 0x18843418021084e 0x9c269802709be 0x9e4bb85b68043 0x1ea2018c8751185) (w 0x221a05ec76b02ce 0x9cc48387730a02 0x744310418f8422 0x7a61838b5883c7))))))))) (q (q (q (q (q (q (q (q (w 0x28d4116c2b907d5 0x7a40ed81d305c2 0x162c01080f5060e 0x8411685d883b7) (w 0x7a62c3858b1466 0x90e407862310a5 0xae62608aa70da9 0xae41e1822d0bad)) (q (w 0x162c0108a3303d2 0x162c0b281db0b0e 0x2ad20b2c1db02fe 0x5940d681d3060a) (w 0x1c4cc41658042 0x8b6253875683d3 0xba415d894b0de9 0x190215cc36b06de))) (q (q (w 0x135415c83c389a6 0x19040a8836e8573 0x1a0c15c84d309aa 0x8b611680210c42) (w 0x8b6116858b080d 0xb8215cc2e91245 0x3f44e682e50a72 0x252a0b2c1650b0e)) (q (w 0x136c25043c58572 0x2545198757051e 0x5942c380210846 0x8b412882b9078a) (w 0x1d5a0b2c58b0166 0x5940bf81db095e 0xfa427f4165845a 0x2341cf88d5118a)))) (q (q (q (w 0xd840ad830d005e 0xbfc5d341db81ea 0x3542298114845b 0xae6033809f118a) (w 0x35417fc397097d 0x74c0198a7d005a 0xc3411682b90012 0x23401781db084e)) (q (w 0x3d40b2815b11ae 0x76e07e89cc8067 0x1e12019c03302fd 0x10b43c982b982c2) (w 0x5440ad835f0a22 0xd7e21382bb0952 0x109a15cc2b90f45 0xae40a882bb091e))) (q (q (w 0x1b442c9810a86c3 0x9ec02043978cd6 0x9cc46c866e8083 0x1a3c2d985e2873f) (w 0x1c4c33c836b0f8e 0x1b842cc85450222 0xbe437243c58222 0x163c22c43e585ea)) (q (w 0xfa608886b10a06 0x151c3f282a9074d 0x15dc2d485cb15ea 0x256c2ba868b07ca) (w 0x189437384590e26 0x1dec3b887830222 0x1c0c1d3c5a90e4a 0x1e2c24a849b0222))))) (q (q (q (q (w 0xfa423243eb8f02 0x16a43c083eb0222 0x128c53843e98f16 0x10cc21a877f09a2) (w 0x111436081b70cfa 0xab42bb87e50c02 0x1e0c3c286e708b2 0x16a4392877b0ee2)) (q (w 0x17342e481eb108a 0x1fe403785a90da6 0x1be3c585a907d2 0xebc2e583630b39) (w 0xf1c0db43eb8a8a 0x299c3be85fb0c7a 0x1bd420888ff0e5e 0x1dc43c187850a22))) (q (q (w 0x7442c28774836f 0x56c0c5876f0e5e 0x180c33e82a9036e 0x111424c84470e9e) (w 0x1c0c2bb83eb074e 0x188437384590dc2 0x1e2403784850222 0x1dec3b887830e4a)) (q (w 0x1be1f4878b0b52 0x23e20c5c6750f55 0x15bc08541b78c46 0xaa640b886b03a3) (w 0x13b21d3c18909cd 0xf1e2c8859316d2 0x15e21f4c38b08cd 0xc4c16843eb87ce)))) (q (q (q (w 0x188433380db0ca2 0x102e20b86d0880f 0x27aa214c20304c9 0x8dc1d784950562) (w 0x22541b687290b96 0x8de08886790c4a 0x7660eb81d909f1 0x194447683130c09)) (q (w 0x80c458832e875f 0x142a215c56f0ac2 0x17c445b8ac70b22 0x10de1a78b14885b) (w 0x111e13d816b0cd5 0x114e19e8a5d152d 0x2cc4e085850ed1 0xaec315871f1232))) (q (q (w 0x1db421b876d09aa 0x94c18c443789a6 0xda422cc29103da 0x834143446186ce) (w 0x19bc3cf42878522 0x119e06d843688cb 0xc6a24cc38b1301 0x2e3219fc33f0516)) (q (w 0xb1225fc94b0942 0x22c43f42c580e6 0x2f2260c26704ca 0x91c56e87090b6a) (w 0x75c260833504ca 0x22c279874a89cf 0x75c26087a909ce 0x1c19a8a6d056a)))))) (q (q (q (q (q (w 0x267c35742b5865e 0x13062c2858b056a 0x116e269845b10a1 0x1c4c22d89c110dd) (w 0xcd42c2886b0222 0xad4260832f02ee 0x17ac46142b58666 0x16741b4872888b7)) (q (w 0x4443708545082a 0xc76041831c882b 0x1e5a260c16b0e8d 0x241a273c7ab11be) (w 0x59c39644ed84e6 0x5ac3a844f38e62 0x204a0bdc4f302f6 0xbac36144f39472))) (q (q (w 0x283227ac1e50522 0x96431344ff810e 0x22ea281c6430522 0x14dc2ee453990ea) (w 0x15165e688528a6f 0x176a2aec2ef11d9 0x9f40064563890a 0xa44302427f84fe)) (q (w 0x17c42898b668af3 0x16de41988350b67 0x173640a867b1025 0x16622ebc53d158d) (w 0xe0a1d8c59b0762 0x2ee43f941ad835a 0x2bea1c1c8151026 0x1bec22445e3883a)))) (q (q (q (w 0x1e240b187a68c27 0x18f6148889c8c4f 0x1fea321c5850165 0x5e42a84675821a) (w 0x1fea34ac777090a 0x285a34ac69509a6 0x58c3ca46af8ffe 0x121435787fb0aa2)) (q (w 0x16442f246af8eee 0x17243ca834f0a46 0x1c4c35788050fce 0x1a5440381110e06) (w 0x2912291c4850eee 0x15ac3d785230ffe 0x20122c8c4850b7e 0x148c3ff85911702))) (q (q (w 0x164427488068b23 0x40c40345238a46 0x5bc29186748b23 0x148e3ca85230ff6) (w 0xdae1b581110cf1 0x1ce40b986f50eb1 0x1ddc0bc87fb02ea 0x2bbc27741758ffe)) (q (w 0x5d63f581750ffe 0x1d620bcc6a10be1 0x5d63ca817502ce 0x1c52277c0750e29) (w 0x7b43cb45c980e2 0xcec11c46759662 0xb445af82ce8473 0x140e28181588d5f))))) (q (q (q (q (w 0x97a360c11d0289 0xd0c2fd81bb04de 0x134c213426f8296 0x1b5626984b08d87) (w 0x2232372c5830fed 0x25456a470d81b2 0xbc41b641d583aa 0x1ca6488863a8e2f)) (q (w 0x2702397c1f112bd 0x15bc2d947359132 0x1d6611a82168e9f 0x149a05bc2e9016d) (w 0x6bc26987d904e6 0x13543c281b50366 0x161439a885a8ed7 0x1e141a7876b0166))) (q (q (w 0x6cc26987d909aa 0x20c239ac1af036a 0x1c7c059476b8b16 0x135415c87348ee3) (w 0xbc4246838c8573 0x1dd615c830c8e6b 0x4bc0f4c0fd03d1 0x178e2f186d08ef7)) (q (w 0x2a444788a8d0ed5 0x6cc0da81af128a 0x1dae3ba82b91096 0x217c4d987570055) (w 0x121441885db0b0e 0x14942948551151a 0x248c17482b91096 0x1dd40d981b5035e)))) (q (q (q (w 0x1dac05981110d62 0x12145a381708057 0xae40d981af036a 0xae442585510056) (w 0x1722015c2b9061a 0xac1da417184ea 0x29341b08156835f 0x6ce060806d01b2)) (q (w 0x6d63b7889f0f55 0x13540d9815102ae 0x2cc03680d909a6 0x9d60cf88fa8367) (w 0x1b4215cc8d70112 0x1cc40c0830d916a 0x13240b284928303 0x14b409043b58d1a))) (q (q (w 0x61c106890117d6 0xed42c188630f4e 0x13943b7846d08e2 0x17c41e786e10d56) (w 0x2cc13881110c4a 0x1e94060843301b2 0xac39887970f3a 0x1aac23684850b16)) (q (w 0x364219879d0c4a 0x11b424288ad0442 0x1e7426486250d56 0x103a1e7c0d90866) (w 0x62a292c08907b6 0x114455785db0a76 0xe2c2928411118a 0x1aac2368471090a))))))) (q (q (q (q (q (q (w 0x10cc2c187a70c4a 0xc1c0c0802b0f3a 0x3643cf84f90f52 0x6061e784c901ea) (w 0x218c1da842508d9 0x30421980d90302 0x103a0c0c5870f3a 0x19e4304858b0366)) (q (w 0x23fc088863b07b6 0x11d43ab868d08f2 0x113c01580c10302 0x6ce21d81808317) (w 0x11d43ab83db0d19 0x1e7a1dac1810182 0x3e40c5817f061a 0x2314207418b8302))) (q (q (w 0xed40c5830d8112 0x1d5c23c868d0366 0xac060818108ea 0x103c22788c48303) (w 0x59c284418b8056 0x62c03680890cca 0x11d43ab80c101b2 0xd0446b418b81f2)) (q (w 0x364284802b02b6 0x1b40c0818b08ea 0x1c428441b3889e 0x26521dac17b0683) (w 0x17740fa82df012a 0xbec3a585d91546 0x161c17483b50e5a 0x60406c817b1186)))) (q (q (q (w 0x2cc13980f908ea 0x62c0d9840f0b16 0x59c04c418b8302 0x1d5c0c080c10cca) (w 0xf6c17480f908ea 0xf6c0c540998316 0x11d43ab8099145e 0xac18640998182)) (q (w 0x62e06086868303 0x1ca40a740998132 0xe2c21980d90442 0x23aa0d9c09908f2) (w 0x6cc1c584330e52 0x30404c84790052 0x2ee43a4402981b2 0x90204cc7390e8e))) (q (q (w 0x1d220d9ca73089a 0x21ba0fac7a70fb6 0x1b2c0514297852e 0x23ec0cf81568147) (w 0x36403680230d1a 0x5c4008419f8182 0x4634687b30d22 0x28e05986d10145)) (q (w 0x70c05ac53b0169 0x2c143d289070a26 0x7d405187950ba2 0x2cc00880f702d2) (w 0x103c2c58411118a 0x161c31d8609033e 0xa4060843301b2 0x11e421d858308ea))))) (q (q (q (q (w 0x1ea2051c02b0316 0x241c28981c3016a 0x22d458287a5133a 0x1e543d387310f3e) (w 0x19f44b3874a816b 0x26428985d70a76 0x189436381710e92 0x70c48280998386)) (q (w 0xd020cfc6210cce 0x5b63a3884d02da 0x5d40fac9f30a11 0x1b8405a816d033e) (w 0x162c05985870222 0x10cc06c80a30302 0x10ec23c84750052 0x7d2051c5830316))) (q (q (w 0x5b407b819f02d2 0x10cc06c80b30022 0xa008c4750182 0xc5c02282ab015e) (w 0x1424328867d0b4a 0x5d440188970026 0x256c3d887f50f66 0x2d631589b50c4a)) (q (w 0xf6c2c3858b0021 0x62c01485830146 0x144c18b863c8023 0x5a635c86910f6e) (w 0x1d9c2ec82f3165d 0x168c17481c30b4e 0xe0c148898505aa 0x7c07b83c90a76)))) (q (q (q (w 0x162c0d980b302d2 0x199c363895b136a 0x1884312862b016a 0x10cc06c8011118a) (w 0xf2c23c84750182 0x10ec1e883890996 0x160c05183db0b0e 0x46015818b0052)) (q (w 0xa441018a730f2d 0x256c4da85a50aca 0x1e94312862b127e 0x161c00887950f4e) (w 0x10cc05183cb0996 0x462c180290182 0x1d3200fcbc51101 0x1d143998749050e))) (q (q (w 0x18a051c73b0e7a 0x18e015843b11fe 0x8c07f88ad0125 0xa4060858b00c6) (w 0x440c5847908ea 0x24e2a989228047 0x2d6015844f11fd 0x15c38f8a730c81)) (q (w 0x61c03184c709a6 0x11e405a851102b6 0x8c00280ff0166 0x11d400880c10052) (w 0x24403140298316 0x11e400880230052 0x4cc26640118316 0xa601583a68047)))))) (q (q (q (q (q (w 0x172c2e785a9052d 0x246015838880c7 0x128a05ac02b1205 0xac4d540c18056) (w 0x5a601588fe81ff 0x3a0b6c02b1461 0xac006400f8056 0x260158008801b)) (q (w 0x21f20c3c02b0941 0xac53f418b8056 0x6ce01584b6833f 0x4920fac02b0969) (w 0xac50f41258056 0xbce0158aea850f 0xeda186c02b15f1 0xac57243178056))) (q (q (w 0xe260158b6a8683 0x2bba1d3c02b1709 0xac58e43b58056 0xf26015865e876f) (w 0x27621e7c02b1229 0xac48f43d18056 0x11360158892884b 0x123a228c02b1535)) (q (w 0xac46244758056 0x176015805c88f3 0xbda1ebc02b07ad 0xac09e42f78056) (w 0x123e0158718827b 0x2a22250c02b0de9 0xac13f44a38056 0x1106015844084ff)))) (q (q (q (w 0xcb2015c02b13a9 0x12d619a836511e6 0x25225bc5eb06dd 0x13260d88301061a) (w 0x230a1d2c4730749 0xde44f74473859a 0x132e312895b06ee 0xe7652780110739)) (q (w 0x18ec35186bb0f31 0x2a62292c37506e6 0x13d619e8a9709ea 0x14a61bb8379134d) (w 0xdd41b981790d75 0x1414294452d9036 0x168e0b588c28a53 0x2642294c5291011))) (q (q (w 0x1d722e4c37906e6 0x59c39e881f035e 0xdaa2e8c16b02de 0x1bec19a863905da) (w 0x20842df8ab10bde 0x169c139837b0f72 0x256c2d282890cfa 0x20a41bb83790c4a)) (q (w 0xbc4241836a86f7 0xa142b6837b104e 0x81c2d2855f131a 0x3444ad86d70406) (w 0xde41ba86250be2 0x208a1bdc27306ee 0x189436385c90b02 0xdee3ef837b104a))))) (q (q (q (q (w 0x1d72241c2310f21 0xdec2944107820e 0x1a141a380d086f7 0x15041448583104a) (w 0x256c36b852f0b4a 0xc3c31285f10d8e 0x20841bc837506e6 0xdec12883770002)) (q (w 0x1a12000c8230a52 0x14bc1ff858f0b0a 0x17c436386a10dae 0xde41ba83730c4a) (w 0x440d882306f6 0xd1e28285a48003 0x61bd85890001 0xd1e1bb8379068d))) (q (q (w 0x20221bdc33b146d 0x230c18982e9012a 0x207c3cc816f0e12 0x1b1c29a81b9068e) (w 0xde400087f50c4a 0x20921ffc82306e6 0x9942c2820301a2 0xffc13382570fbe)) (q (w 0x3f40dc84f9104e 0x1b1c036881d0a6a 0x189428486510e52 0xddc1bc837506e6) (w 0x43fa879902de 0x95e06c8823103e 0x189414286c711a5 0xdcc4118257068e)))) (q (q (q (w 0x95e00087f506f2 0xdd61bb83730e51 0x1e64296858704ad 0xffc2c487de87ff) (w 0x1efc3ae425784ae 0x248c2e28109104e 0x19f435685a708d6 0xde41b983750c76)) (q (w 0x43fa825706ee 0x1d7417d89228213 0xe7425384a9104e 0x149440d8109103a) (w 0x17443cc410984ae 0x14ec20884ec87ff 0x209c25385d50a22 0x169c1ff88290996))) (q (q (w 0x56c1bb83790cfa 0x20a21ffc2570212 0x132e12b84cb09a6 0x169c23587bf020d) (w 0x18ec33e83750d5a 0xde41b984cb104e 0x43fa825706ee 0x1f7c1ff881d0212)) (q (w 0x209c25385d4820f 0x1b1c43c853b1472 0xdcc33e86250b4e 0x208c12b837706f2) (w 0x17544134109820e 0x21e424285c10a76 0x1ab42d386c708d6 0xdcc31d867d0c4a)))))))) (q (q (q (q (q (q (q (w 0x41c411837706f2 0x28e2083c109103a 0xde41b986250d8e 0x41a084c8271046) (w 0x42608481078b12 0x175406c84a70ea5 0x21e40dc853b05ce 0xa142d386c70a6a)) (q (w 0xd1c33e86250d5a 0xdcc08388230c76 0x42412b837706f2 0xeda000c0010fea) (w 0x1942083c4c90846 0x4263b1879f01b6 0x284212bc4230011 0x130c3a3427d84fa))) (q (q (w 0x9ec2d143479066 0x14bc4ac85a486e7 0x89c1ee864e86eb 0x87c186819c86ef) (w 0xb6c58f421f844e 0xaec014817a85b7 0x32621e80c8861b 0x178a1bcc5eb0e35)) (q (w 0x1c3a1b3c00106ce 0x19cc491417382e6 0x11cc3fe801a87ff 0x1b24041825f0326) (w 0x42f884e50c42 0x248c1398553087b 0x1ec2f943ff87fe 0x1a9a03dc0010102)))) (q (q (q (w 0x132412b4081860a 0x6645d787ca84af 0xbcc4dc446b8326 0x5e440640098012) (w 0x40f180b282f3 0x130e00085bc88e7 0x17e2265c0010d79 0x42fe44ed8002)) (q (w 0x149600085fe8a0b 0x1a2a294c0010d11 0x4347452d8002 0x163e00085f28abf) (w 0x84a2d1c0010bed 0x40e242138002 0x16f60008b32838b 0xd0a2e0c0010d7d))) (q (q (w 0x409343438002 0x17160008b88824f 0x223a00dc0010035 0x40f045c98002) (w 0x1526000854883c3 0x8222e8c0010d31 0x404242098002 0x78e00081e2810b)) (q (w 0xf121f2c00107c9 0x41e343c58002 0xe0008002878f 0x10211bc001046d) (w 0x413740418002 0x9be18a825c8003 0x195c0aa831586de 0x18ec31086090d06))))) (q (q (q (q (w 0x404455880e8bb7 0x162c3b841018f3e 0x1ada2f1c3610c82 0x2c36245eb8246) (w 0x441f845ef87b6 0xf6c0058005099a 0x17ca2fbc5870be7 0x22409545f38266)) (q (w 0x161c2f9412b80da 0x1a6a2f1c5e30b16 0x212423945f391ae 0x4bc3a1879f0f86) (w 0xcbc10e805d08e7 0x1446b85f3066a 0x2134139868080bb 0x4bc25988510ec2))) (q (q (w 0xe2c1ca83a5011e 0x198c059805d0302 0x1762c38011000a 0x1722f9c9c507a1) (w 0x161c28b83770876 0xf6c52480110be6 0x162c2f182210272 0x12040c3847280bb)) (q (w 0x161c269858b0302 0xe1c00886c3079e 0x88452484df09b6 0xdde02e83db000a) (w 0xef423d43878bee 0x131c07f83950186 0x1dbc139871c8187 0x36408081530f2e)))) (q (q (q (w 0x161c31d83f10c12 0x47409984d30d86 0x2c00280b3070e 0x1762c5837700ba) (w 0x1c241b6827b1735 0x1ddc02988068203 0x1c4c0da80eb1006 0x188408887290d06)) (q (w 0x13542f98151007e 0x1334219801109a6 0x133c0b4840f0716 0x162c059805d07b6) (w 0x11742f741538b06 0x1fec100873882d3 0xba41468098836b 0x804018879f109a))) (q (q (w 0x18ec47881b50166 0x28c289842a8063 0x1d3439887490e8e 0x133421981b50062) (w 0x1c4c31d88f10166 0x161c31589b50222 0x1741ed8169007e 0x162c2c1815311ae)) (q (w 0xf3c471840e8063 0x1b14266844f0022 0xf6c005803101fe 0x20542f0886a8063) (w 0x203a04cc86d1006 0x12cc42987810fc2 0x23c3548bbe8147 0x6043078627074a)))))) (q (q (q (q (q (w 0x67c07f80a30b0e 0x2cc1ed8005089e 0x1c4c310860b1362 0x160c2c580310222) (w 0x3fc320871e8147 0x162c05980a3033e 0x3145788b2e8147 0x54e38f893317d6)) (q (w 0x54a0b4c6e710d5 0x195c0058a730406 0xd7c31286c70c42 0x103c1d2808f0716) (w 0x67c092858701fe 0x441e880a30442 0x1741ed80051362 0x23e2c585830166))) (q (q (w 0xe040c083950d89 0xc41ed800b011e 0x2c00282b88063 0xc404488c10062) (w 0x133400583448113 0x442f9408f87b6 0x23e1ed808f099a 0x121409585510d95)) (q (w 0x2c206848114e6 0x160c310865700ae 0x162c059805d0b0e 0x4404780890062) (w 0x2c36283db099a 0x15c41e6401187b6 0x14942aa80d10d3a 0x225c4018b230fe6)))) (q (q (q (w 0x26d407580e30f62 0x30c40340318c56 0x154099811d0196 0x4409c86210c16) (w 0x162c059858300ba 0x14fc30a867a80ab 0x1ed41c181c30a4a 0x1e22044c63d1026)) (q (w 0x38404488150472 0x54018803f00aa 0x194430486c702aa 0xf41fb863b0c4a) (w 0x162c0598133023a 0x17400881390b06 0x1e9c31e87968063 0x128440740558f2a))) (q (q (w 0x5740b1873b0eb6 0x140c0ac877900e2 0xc40ba803f01d6 0x162c059811d00aa) (w 0x4e42c1813300ba 0xa4c16a40718022 0x1f40e18089011f 0x140c0ac8813102a)) (q (w 0x189436386210cce 0x9ac19f80008147 0x1f3c42c88150f12 0x39c0a5808911b6) (w 0x1c422e80a301c2 0x189432b860b0d8e 0x15401881750c42 0x17401e83f70b06))))) (q (q (q (q (w 0x4cc08e858b0166 0x62c380110272 0x463d5816f10a5 0xc6138807504b9) (w 0xf656388b70be1 0x1b840f583370fa9 0x44448388c30e12 0x17654b874c80ab)) (q (w 0x1c61c78a510b89 0x22618c804b0635 0x28e37682cb0ca1 0x30e13f80d30db1) (w 0x17ea065c04709d5 0x5bc3cb41258b1e 0xc2c0fa811a8257 0x26141b283188237))) (q (q (w 0x189431088f50c16 0x10b42d9414b8522 0xe3c202863a82a7 0x58e333862082bb) (w 0xba4242853b0ba5 0x230c3b289070a0e 0xecc36741818222 0xdbc1b88543055a)) (q (w 0x6020dac6790d62 0x8f40da418188be 0x3ba0fac59d0b36 0x6c31040ef8b46) (w 0x88637382108403 0x1d8a0b1c16303d9 0x169c2f24239886e 0x9c62d1869284d7)))) (q (q (q (w 0x56213fc06f0f19 0x70c0b142cb8686 0xc26257830882c7 0x7042fd81270595) (w 0x97c10582050376 0x82e310865704ba 0x213c40787550c41 0x109c1bf819e8597)) (q (w 0xac288430b82fe 0x2132015c15b0616 0x4ac407430b8a02 0x235c21281508257) (w 0xaea18dc02b0782 0xc6c017817f0052 0x45426a809a8637 0xc3407b84a9057a))) (q (q (w 0x26e18d800702b6 0x3541bf84dd0121 0xc6c0ad80f7022a 0x26e04d842702fe) (w 0x26a06ac5810501 0x2ca015c02b0316 0x13fc15783690416 0x51c10185e70af2)) (q (w 0x1bb433887130292 0x1e7c19e82910222 0x4ac21387c31092 0x354185409b91ae) (w 0x17a06ac7150e0e 0x9cc06a806d0c52 0x86c46b842700c2 0xc6419a80c280bf))))))) (q (q (w 0x2cc27f820312ba 0x26c310860b00be 0x184095815b0522 0xe4213802b04ea) (w 0x2ca02fc8d702fe 0x99c4e9812f0596 0x8fc125806d010e 0xe64183809f014a)) (q (w 0x120408c88e3001a 0x5d407c822d14fa 0x1374060815b00be 0x5fc0cf803900c2) (w 0x9d4099800111ae 0x2fc4270056 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1695883),(1,143617366974359995321851920390),(4,76471457997162163891142791),(6,98967590600843),(7,98967590600851),(8,138553498501153),(13,1072086298937728802744458010638),(15,747791954688919371876713881617),(16,963884132261617799),(17,115462278193291),(18,101167351849095),(19,13873086586890557521950),(20,123709487816849),(21,14429511713),(24,1360130521329647633),(25,1008920128266493985),(26,65289410679054060817121415),(29,579418808948415062281202778248),(30,58830852251686),(31,14362787926),(32,215425748266895251534283792401),(33,1139540460647653546),(40,1121499123834839191),(41,208915598762013),(42,297136439988694782425258278944),(45,8633923006042299809964),(46,96723363376734269283237904),(47,67707778908200317999882273),(49,931007081019835672894481694776),(50,9298280535912948850855),(55,136349911851036),(56,56826586123419774949260427134463336463),(61,14351922699557398528015),(64,1121498574078992553),(66,193132550029904561722414415878),(68,1414163272303001611),(71,1396146123604934675),(72,14228750536),(73,1116992766300389406),(74,1121499123901980838),(75,1855513286200786969),(76,792357796619918102712984354848),(80,62871559003791606865297543),(81,18136064266755552825303066),(88,1139547610023633080),(89,1425454),(90,1139534414675706009),(91,55310570122401846132989978),(92,134700644655253),(93,1062978718434410635),(94,136349643374625),(95,103366643605651),(96,119311441690777),(98,1135033560404377661),(100,64987621918987124745617555),(101,262473513392659557448776220687),(102,14020660505387119099933),(104,58830449360938),(107,68727262249020),(110,708171223601909577270332014624),(111,117659959230487),(116,824256599686324359),(119,212942008510136900825406062598),(125,64986515114354248252702858),(127,2072776),(128,11807033199946923212832),(129,68727597785148),(131,9187320822454533054599),(132,8264825944945488822298),(133,8389492795),(134,14563418144),(135,837755302798901281),(136,413),(137,1139539360128868413),(139,65289410557456870878118033),(141,75263159303789047847223432),(144,13577938674006167519262),(146,247603725516224686323537100806),(147,14351832620417824284678),(149,123157785034785),(151,1117019163707097185),(158,9187446939189165613191),(159,1035946125621125267),(161,12684796050),(165,265742617403465750),(167,14362820694),(168,10470162465),(169,481941788131934246),(170,1288047087694594062),(171,1288047087694561294),(172,17044175241230),(174,463918595677175822),(175,7383589410300383433029353218596896),(177,463903200970727471),(178,136903090692231),(180,1117021358837809212),(182,9187577553475373555912),(184,463901001343295505),(185,1441184320109912089),(186,12214255649),(187,842273197621723275),(188,360331405596942367),(189,10201727009),(190,1135035762783133774),(191,15033630753),(192,7600495450966120988702),(195,136903762043084),(197,1777873),(198,1134986279256711183),(199,9150621011624904220705),(200,80273610948643),(203,24830951459),(205,6899911046515867697290),(206,94018043199622),(207,1638557),(208,1657393389530382383),(209,13578425000093626638381),(210,14905419600110310195234),(211,1117005967486885920),(212,99515601338502),(214,1139547610358931637),(215,139103321661585),(217,1139547610023592096),(218,68457675932073845092351129108810580000),(219,76167713706561581011558432),(223,13208413748962376736809),(226,255045873156951779398740230154),(227,1121520014622720153),(228,10846928735012546469894),(229,2069053383298060412922936460328966),(230,411078048925814595148352666896638757109794),(232,8389484603),(234,1121523313157791913),(236,824254950284402785),(237,968389382498607239),(238,69520097645399546329940136),(240,145657469609199642671983077534381105168402),(241,3689560502618242146321),(243,12683960352),(244,968376186748395655),(246,1396148323836420134),(247,100617193595030),(248,116010692018355),(249,126455515504777),(250,560846487607654415443412557146536387297312),(252,1053968764426928158),(253,1842027226665984034),(254,1058458625931436205),(255,123159127916625),(256,30224916589484681816432654),(260,1837523629186359375),(264,136354475212833),(265,17531121683048928624328710),(266,10994736874783114616842),(267,10994736881380184383498),(269,123159127375905),(271,71031291813405979613388946),(272,1117015861279293473),(276,1695790),(277,1053944578930204810),(278,55315034689386229911437448),(283,164713947582160565438961470180779509432352),(284,10201333784),(285,960756330244797695200460029984),(288,8633918497494601515146),(289,9298167921727169224736),(292,1053965465220816927),(295,11142315338119512449038),(299,1121499123834781831),(309,1711502556964683836),(311,91276150149420264703877134),(312,1472695771055865862),(314,1008886590141939745),(318,6457139642003507781767),(319,138555109376028),(320,128657893703713),(321,91282533294896190184472590),(323,123709286916241),(326,8265118744350733107257),(327,9298280535913015959719),(331,9298276029016866521177),(333,828762948898177171),(336,100067639189650),(337,9298194954321929101383),(340,1117021362931605624),(345,837770147146154130),(346,9150427329908933083256),(347,9335169522660099391660),(348,8265073670418691309601),(349,10470228001),(351,9335169522660099432620),(352,463901001343385614),(354,12322888959833657303057),(357,70730425426523139070091278),(364,9187491977384999256209),(365,69520835506110756309753871),(369,828762947891413043),(377,842273747646120104),(379,1139547610023583904),(382,614054529363309102598229131288),(383,614085967338297850456077557895),(388,1139547609352282265),(389,126458870415393),(390,123709487775777),(394,792372901218956279758641651726),(395,118211594518678),(398,355810211233259546),(399,32438948806682),(404,56826413423925238221193362),(416,1013423726149181585),(419,86446682532540587306115098),(424,4026794001),(430,10551929453568162258958),(432,13892812833),(435,30226724537051936314499106),(437,4026990640),(441,3758350353),(442,7505377983709173423876106913333298),(444,1657403834689511454),(445,1414162721943052317),(446,16913375404),(447,118210990121095),(449,886435798775119776134115835951),(452,1121520016166224029),(454,544988887131815968),(457,12027664488512367419398),(459,68725986779168),(462,127008090284239),(463,544988886594871328),(464,1121530463070650568),(467,1121520016233332893),(471,2176968032515577339926),(472,7464223872398003729398358012690466),(474,123705595469969),(475,98967590625448),(476,1504245710948802574),(479,32438814507037),(481,123707541651517),(482,2535600814590652685734022853492770),(483,20771641892936388287938569776889348128),(484,9334894775043940892811),(488,1843400),(491,1121520016166199441),(492,129206710821018),(495,130305953980587),(496,1630361895557537869),(497,269894505384981744420605149194),(498,940872213253386495663851118626),(500,5534662808035803062311),(501,2515288693821595278891962281033762),(502,1378133375638200343),(503,1053955575053140115),(504,69520097640890996886749318),(505,1139544861848338604),(506,463919145969901590),(511,1117005969499742240),(512,1504246261309063182),(513,1504246261309030414),(515,18438295717155610491609113),(516,1053955575052951699),(517,6510207008),(522,544983938725650465),(529,1121499123834757255),(531,15033663521),(532,792729752825872427),(533,114861309148356938415562850),(536,117112015798416),(539,15100739608),(540,101711335620639),(542,6714970653592272502815),(544,64987289796530653948436616),(545,1139513522277163178),(547,68723436412945),(548,112443752373287389384572978),(550,435803256506617749804300730504),(552,842273747042107549),(553,114859759901112008570265632),(554,7600900832115712778387),(556,777520038636113978410867761199),(557,79168595558430),(559,113256207884318),(560,94912114086816708009779233),(561,972895730502393991),(562,1008854700411584542),(563,1013393482733314071),(565,1612415116274950179),(566,1540279456911474710),(567,1441184320109928477),(568,1540278906820018198),(570,123708950913169),(571,837748699420827695),(572,116562259992721),(574,968389381894357081),(577,2150183024433192946639856491315210),(583,1121520013012082833),(585,1116976276444995614),(587,1585333595798167584),(588,936862531476611143),(590,1135020366264647741),(591,8486322008206566809616),(592,15100747921),(593,1121520016233693344),(594,1013428127618302105),(597,109417084888092659004588074),(600,16980377633),(601,1135035763991093344),(602,767579347320991775760293568543),(603,1441231049622552606),(604,1139547610627408053),(606,126458267345102),(607,76473745605120128143786153),(608,1035907085977788447),(609,264949393471234821048244518918),(610,1135043459364593742),(612,1121499123834855559),(613,14942407690241203429452),(624,8486470650642897944723),(626,3481903),(627,11807051216538550272030),(630,1787947744971800582),(631,3800385093794521276433),(632,11031603344631304355874),(633,108207347195519275251580986),(634,6491148537296048777568947217481760),(635,3948067150369521066031),(636,1035928528602734689),(637,1135033558055452728),(642,1823976541990764550),(643,15200662105623265411104),(644,17594266599438),(645,26391433527334),(646,100063678767134),(647,103366957998188231465033759),(650,10551929453568162258970),(651,1884387),(652,127558852329543),(657,14564114486),(659,68722698223645),(660,1787984033285242952),(662,1824012830304206920),(667,1121523315305283751),(668,1360182754641494030),(674,9298276029012705771609),(676,136122750940485778154724214206602305159174),(677,8634112177562647789606),(678,1116994972370288697),(679,113648177664786774172270688),(680,6510280736),(681,136351656124446),(684,1441182120482701337),(686,32989040082969),(687,1837523629186318408),(689,1121530463204606041),(691,1657384043010449455),(692,1116994974383554617),(693,68727597629496),(701,10551803340134145040406),(702,134702658117778),(703,10884029392041627942946),(711,1751918947952836614),(712,9297978734809430065206),(727,14362001441),(728,29922832695026112912244742),(729,59380809392170),(730,100616656593031),(731,8634112167667311427626),(732,1053928081825472543),(733,138554908508340),(734,411077715827796721407849408258558233034758),(736,14942074387581001416719),(737,940945655644524568167362011184),(738,195612056885992719552767737871),(739,12987624833856863739936),(740,8782530964222715566986650928168974),(742,8634112156669644849190),(744,247611886318976968973818789919),(747,1612355194233610278),(749,2176931999320511864846),(757,270248416054075421),(760,424),(762,1049465171444301974),(765,14315123789751604543522),(768,15089887040847405711394),(769,7785300018),(770,30790016974870),(771,1914056233065988110),(772,3514655),(773,3547451),(774,55616380669045303061651592),(776,927827290380279867),(777,120906233110589793607516210),(779,14499591230488700059682),(780,563016481660305512),(781,64986551913254707258335368),(782,1008919572671488015),(784,432),(785,68723436544032),(786,420),(789,416),(790,1121530462063755417),(791,614087780320919616370755624992),(794,3350817),(795,14647165183078376472610),(796,14794739135668052885538),(797,428),(798,481917599413035034),(799,12064621012759039246370),(800,138550948626493),(801,1925166),(803,3186987),(806,3383599),(808,17594266632214),(809,66524144853024),(810,118207567044679),(811,3547439),(812,3186995),(813,6936818045462168944774),(816,1693422187489067064),(819,3547447),(820,1035927976699158551),(821,68723436552224),(822,3416379),(823,53332220182560),(824,68723436568618),(825,1117005969499996217),(826,11437819043063127269414),(827,80273610948709),(829,58830784872486),(830,7785431122),(831,103371644007166285533864018),(833,3547457),(838,80273610948638),(840,1035908187906162790),(842,1139530014951440438),(843,1135020363916157006),(847,12987543769062363111456),(848,3481935),(849,3514703),(852,208915598876779),(854,3514711),(855,767611684168065468537604784168),(857,56826413324833400894414988),(858,824256598410469415),(864,6936696433976766726171),(865,16979820577),(866,117661301424274),(867,3449191),(868,355810211233259542),(869,8486511180284925698087),(872,6510215200),(873,66528238952536),(874,2072609),(875,3481963),(879,136349642858526),(881,810745251450986526),(882,129204830715958),(883,8389599292),(884,3570100278510990838546422664577054),(885,1135041810701648007),(886,32989308665882),(887,66524144861216),(888,68726658187306),(889,851282596503937190),(891,113259361722383),(892,481918149437308975),(896,123705326968862),(898,68726658039856),(899,563008783803605040),(900,4026925088),(901,916151798998420677817390448690),(902,130872971697813208642543630),(903,1441184320109936669),(904,1035943925054292115),(906,463901001410535438),(907,1441218405239021600),(909,13577452213776477978654),(911,4026916896),(912,435807790716356108556700885127),(913,66527366414392),(914,8389558379),(915,57179906629649),(916,47834259308566),(917,936862535503691847),(919,70729761325768275297255562),(922,544988887064698912),(923,79168863993886),(928,1121520016166191137),(935,68726658228266),(940,10994750418568285085706),(944,1053968771675086944),(946,53332220174368),(953,66527366348848),(957,74961887286757101973921889),(982,1013428126947156118),(983,136351656902713),(985,819735405792378934),(987,837749804301860922),(990,927821796849270862),(991,1121530462734835865),(992,96723216208173269390852128),(994,968374537145409671),(998,13208413751161735798863),(1000,10551893412126692392977),(1006,247605539200129040543652315146),(1009,62266394973562410019053594),(1011,1116992771535577142),(1012,1441220608355901472),(1014,7870322672225898957079418149060642),(1015,1892398),(1016,226505905512480),(1054,202317387915281),(1056,1121523313090437255),(1057,9150593980134220038176),(1059,11437373171306787553299),(1067,10551803340134145040398),(1080,1612345298024603689),(1081,13429788191944845393964),(1083,12322888965331752706122),(1085,196819561537571),(1089,11142090152090762821673),(1090,4612167936026800947247),(1091,1117019166458323040),(1092,9150621011629736509529),(1093,411078048925822023393198867443441444667426),(1096,1053968769124950074),(1099,1053968768856514614),(1101,927843788289327131),(1102,481917599077490714),(1103,1441220603389673501),(1104,91277847448039477437923375),(1105,1693419988130259032),(1106,355801964828901393),(1107,8634040110076361064586),(1108,14905446625006609326090),(1111,616567890828341943905113424014),(1113,102816284008587),(1114,79171347423262),(1115,3481959),(1116,1117021358502240355),(1118,936862535234707471),(1119,1139513521673158810),(1120,15100674081),(1121,3758489632),(1123,3547423),(1124,11142297321521979711530),(1125,1504255607157899278),(1126,175925618925600),(1131,15033565217),(1134,1396182408629731366),(1135,1441220604195176496),(1136,1657391190573965353),(1139,1121523864993988761),(1140,1139513522008596634),(1142,4026990624),(1144,3514721),(1146,3449143),(1149,1008886590141939808),(1150,202317388120111),(1155,6979977264),(1163,1396148323769171990),(1164,3416445),(1165,1117015865104793657),(1166,927827290380050463),(1169,3758481440),(1175,1035930179346415677),(1178,1612355193964904486),(1183,128649773473822),(1185,842269349062525062),(1190,842274297670213779),(1191,3481969),(1192,102816485294234),(1194,1139547061005811892),(1197,3449203),(1198,6494024117452704669832),(1199,1053957775351300234),(1200,202317119479825),(1202,64987400504012844940984455),(1203,1121523865061097589),(1210,111063292403859),(1211,138555109056542),(1212,3416435),(1213,8634044613675988443274),(1214,1117021357562339383),(1215,1666400589724663858),(1216,936862535235256395),(1220,9150639005139001606187),(1222,1630371791766306890),(1224,13208332681418425950255),(1232,10551893412126692425745),(1238,118211057508499),(1242,3416427),(1248,208915598762044),(1249,8486470663288824971398),(1256,128651249950750),(1257,129758144315562),(1261,13872514559909296537625),(1262,788210208870621214),(1265,136903694032953),(1266,1135044010866049236),(1268,123709555318944),(1270,1121530462131003561),(1272,136905573990569),(1278,1121520016703504534),(1279,1441220603993653277),(1282,708163969013839111175342243872),(1285,1657384043480358991),(1287,1035925232752582790),(1290,203426094538802),(1293,788223404620783751),(1299,837770698043064359),(1301,8486475169637500305608),(1303,828762946549137542),(1306,1121530463070388391),(1308,1612355193965133894),(1312,139100771664029),(1315,534855084556336815274632355976),(1320,1540278906014392339),(1322,203426093613138),(1333,972895730301067417),(1335,1657391190574424112),(1337,842273197286178962),(1342,65288746528717261354746001),(1346,1666395639304904723),(1347,101167352037399),(1349,175934275977248),(1350,193520556695584),(1351,86441406191729420733243409),(1353,1657391190574424111),(1355,1441220604195176480),(1358,846779546498138282),(1359,1139547610761617589),(1360,247606446115881703097323814922),(1361,136903225057464),(1362,1062978719843696715),(1366,1117015867252736089),(1367,1139547610359202005),(1369,8597218685024632193230),(1370,837770698043064486),(1376,927841582420713487),(1381,108202698242195238399959087),(1383,14094123083),(1384,1135035757280157795),(1385,1135043460975263849),(1387,2028374673607142817089751238328326),(1389,1117021365884239977),(1391,14020660539479160438844),(1402,1693419988130259000),(1406,1053955572838252627),(1408,968374535332282392),(1409,9335169522660099391665),(1410,79168125919262),(1414,968375087236694151),(1415,1035941169831927838),(1423,8486430115490425069607),(1425,8633913996085943459883),(1427,963872585039691799),(1429,1035926881885814886),(1430,175925887434799),(1432,11437373169657520111647),(1434,175925887361056),(1435,1441184869798633497),(1438,968367938397724810),(1445,96723363782084074471358512),(1446,126454038577185),(1451,747805852612901954708832616486),(1453,1040432681274515591),(1458,837770698042949779),(1462,1121530462734844057),(1475,166029410222094),(1477,503638508511075218679651362702857299361826),(1485,1116992772810154000),(1496,1053955570891857998),(1498,936862535504150543),(1500,13208350699117684908079),(1502,113648177664765879021682744),(1504,927843781712404495),(1506,9298212957725321977899),(1507,6862891436128740794384),(1519,842273747645841542),(1520,8265105217604838694970),(1525,166029410254886),(1528,932356183070220359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c0cf80c1022d 0x5fc26e805f01e6 0x4202fc8d7084e 0x109c02f808789be) (w 0x26e043842680bf 0x27420882670e09 0xa040488039013e 0xf7402c83d509b2)) (q (w 0x109c0bf815b00c2 0xe4220409d91ae 0x27413a84dd033e 0x109c0bf802b02b6) (w 0x17e02f809b11ae 0x12840a8409d89aa 0x17c04e80c38576 0x276154886e80bf))) (q (q (w 0x129206ac2650165 0xd4c0a240f782b6 0x1144194411581a6 0x1acc13a8131043a) (w 0x6c40d5806706ae 0x5fc02f802b02b6 0x292033c8d7084e 0x3e453e81ef0316)) (q (w 0x56c02f81150652 0x12b40cf40a5806e 0x35a099c42702fe 0x40c14080bb0ada) (w 0x27c410840bb8b52 0x16ec033800d0176 0x88205dc011070a 0x5fc01b815b0236)))) (q (q (q (w 0x4cc05d814311ae 0x29419a835b0022 0x454006800b11ae 0x17c0bf84270262) (w 0x21a005c06702b6 0x99c20884270e0a 0x15c4ae8281013e 0x3401b800b044e)) (q (w 0x17c0ad8131022a 0x19c46b842702fe 0x186c0fb844c8017 0x33c08a800f006e) (w 0x2c13a812d01e6 0x5fc02f802b02b6 0x2e03388d7084e 0x244007829d0191))) (q (q (w 0x3cc0678117006e 0x9d40608441025a 0x19c005806100d2 0x56c0bf842711ae) (w 0xc32005c05f0056 0x10da006c00b020a 0x36005800d01ee 0x2c006842f07a1)) (q (w 0x154a005c00b1182 0x1d7a006cb9b02d6 0x239c242828d0eca 0x3e174800b0bba) (w 0x802015c111012d 0xb2418c403784e6 0x1ec2fd87ed040a 0xbb417583650b92))))) (q (q (q (q (w 0xa0202bc65706d2 0x16542e5405f89fa 0x19c2d6836680cf 0x12543e088ed0da2) (w 0x19e416388590f9e 0x19e2df81110e06 0x6600b80190cf5 0x1a6025804d01a1)) (q (w 0x2ca03dc1e51105 0x4e41e440978432 0x29617488ec813f 0x222a05dc33d0ab9) (w 0xce41b740c98672 0x35e26f8780819f 0x1542079c5511059 0x245a07bc81717c2))) (q (q (w 0x2a3c3a3411581d6 0x1ac42e341179002 0x4b6246811b8222 0x19ba098c7651065) (w 0x10640204133883a 0x44433c84f48083 0x9820a1c62b0cda 0x20da0a2c1950326)) (q (w 0x1aba0a3ca8d092e 0xbec0b9418b8afe 0x9ec20f850682e7 0x15a41c6880e833f) (w 0x6d42ce41b1902e 0x147c2cc41b5882e 0x83444541ef8a3a 0x82e282864a83ef)))) (q (q (q (w 0x1b840da4215842a 0x2b42d58a84836b 0x49c2c7855f0ca2 0xce44bc85fb0c02) (w 0x106c20e807d00ee 0x1c7c31582f505f2 0x866491839f006e 0x62a10ec417073d)) (q (w 0x62e19c833704f2 0x9e403c807f0a91 0x8862e8850904ee 0x33e33c80cf0369) (w 0x203a11fc64111d9 0xdea125c80b0816 0x205c402878b0522 0x33c326825c84c3))) (q (q (w 0x21444c4808304e6 0x2cc3e98837102e 0x202c10e880e84cb 0x20c13985da843b) (w 0x20bc3dd8218851b 0x187401b4219851a 0x864146c7c31092 0x16240598265043a)) (q (w 0x282a132c5810a56 0x1c5a14ec51d0a3e 0x9cc165418b8316 0x5bc2c480b30106) (w 0x161c2c082650436 0xcec051846e84cb 0x28e08886790246 0xda154c19317d5)))))) (q (q (q (q (q (w 0x1f4c41b82af8106 0x2f0401b42bd90ba 0x1bda164c8110f6a 0x134c132430d8052) (w 0x20c31188388637 0x5541398314867f 0x2cc164831b067e 0x19e430486570b12)) (q (w 0xc56088863b0c42 0xc6e20988e10789 0x134c0b084d504fd 0x9962c3831504ca) (w 0x27218ac7170b21 0xcec2f5409d85e2 0xd0e09180d6867f 0x46a1a2c1e909f1))) (q (q (w 0x92a1afc8510b06 0x51c0a743698b06 0xcdc0e54147868a 0x237413b827901ce) (w 0xa4437782210e2e 0x20cc42a87cb1002 0x189447a81110cf2 0xcdc24a83668397)) (q (w 0x19cc3778717071a 0x21ec546882f0fee 0x2cc0a381cb0a7a 0x1ac433c835f0432) (w 0xda431286c70222 0x190a110c58304ca 0x8862c18221051a 0x87407b83450165)))) (q (q (q (w 0x4b40a740f7902e 0x210c15e80b30ef6 0x8640a380b2843b 0x44435880f7043a) (w 0x2a343fb40f784ca 0x86608886b1028f 0x1214033851306e9 0x19e1c6814f01b2)) (q (w 0xa44178873505a2 0x46c0e5853d0432 0x23d407b83ff0496 0x884312895b0d8e) (w 0xf8c06840f784ca 0xbd417c807704b2 0xdc54985d70e3e 0x205440988911246))) (q (q (w 0x1b8440887b5102e 0x99431286c70222 0xcdc43883e28237 0x248c068856100ee) (w 0x262401b85130e3e 0x21743e9886710d6 0x72e05986250d8e 0x219442a87cb03ed)) (q (w 0x57c14a831e83ef 0x17ec36e81270b1e 0x2a4c43d851f0c02 0xbe403b81f70a7a) (w 0xcdc19c85db0fe2 0x72c38f82731246 0x4c2c580b30236 0x1b8433c82c7025e))))) (q (q (q (q (w 0x195c31286c70222 0x99431589b50c42 0x18fc1c9401387ee 0x126c00e82770562) (w 0x1bbc38b8735177a 0x6c427985d7037e 0x204c44887f30ad2 0x20443da8817102a)) (q (w 0x1b1c08887030cf2 0x137c130411b8c4a 0x62a0afc6210c16 0xa4437782f10ca6) (w 0x19e442a87cb1002 0x62e31288f50222 0x34419b807707c5 0xdc54981b1837a))) (q (q (w 0x162c0598b230e3e 0x200c3fe88970bae 0x21ec08883f70dc2 0x1894363818b0a7a) (w 0x19c1d741bd84ca 0x6f414882f10e6a 0x46c0af818b0a7a 0x1b1c07b83f70026)) (q (w 0x994110862512b6 0x159413384288027 0xfec1fe80b30b3a 0x444370882d051a) (w 0x6c438f406780da 0x4443708a93041a 0x6e403383f70452 0x28e42eb888702aa)))) (q (q (q (w 0x1f0c428884d0686 0x4c3b0884f101e 0x18ac30486c7136a 0x994110863b0c4a) (w 0x3de09385fa8027 0x125424d83e50b95 0x44436987030e26 0x2064409853d0b52)) (q (w 0x1b9a08dc7b5102e 0x2144429815f867a 0x29ac2a2418b901e 0xb20d8c485052e) (w 0x1db4046802f01ea 0x173c3b282fb1072 0x2b4c43784f90362 0x364219847c811b))) (q (q (w 0x18142d2838d00c6 0x234403829105e2 0x28e43a681b90716 0x144c569819f0bae) (w 0x1c0c434886f10da 0x18944ad86c70222 0x1c4c4e0886a80c7 0x1f3c1e3408d8222)) (q (w 0x16a43f485e50206 0x19ac54b81e5011a 0x19e43898063067a 0x4c132811b0222) (w 0x4e009818b0442 0x34400a80490a09 0xc4c188865102aa 0x69437f8449052a))))))) (q (q (q (q (q (q (w 0x182419b83390c02 0x18e312895b0c76 0x46e00984d310dd 0x29bc2ce823d07d5) (w 0x14f417a82f906c6 0x67e26980128317 0x182419f80cb10ad 0xa5410a40cb8c76)) (q (w 0x9541178047002a 0x15ec42b837b032a 0x182c31d8609067e 0x135432041b18c42) (w 0x1d341da827e837b 0xbec13d81b10eda 0x155c0de88ed0e12 0x67c40c811b0026))) (q (q (w 0xc7400f84208363 0x49c2b883a90392 0x29bc2ce86a50c8a 0xd8c30086170bf6) (w 0x44437082f105f2 0x1f5c43086210cae 0xce419b801d10da 0x15c42cb401f9032)) (q (w 0xeac2af412787c2 0x13ec57a81fb0896 0x1c0c19b801f1186 0x1f5c43088190222) (w 0x21b42898a390bae 0x7e31286c710d2 0xbd417c827715ad 0x23b438487170e3e)))) (q (q (q (w 0x28e400e8127003e 0x6c443685130bae 0x21a443087d715a6 0x1b8436389b5033e) (w 0x444312862b0cf2 0x46c00984fd04ca 0x205c31186428027 0x7e40b833d011a)) (q (w 0x24d44bf81b905c5 0x29ac23f838b0866 0x694265814f01f2 0x153417c85750aee) (w 0x18643f482e90ad2 0x1c0c363895b0b96 0x189429e84850cf2 0x1ed440986d30222))) (q (q (w 0x7c0af85a91022 0x782009c01304ca 0x194437680ab0516 0x23626980d6803f) (w 0x1d1a06bc0fd09f1 0x46e4268767035e 0x2ca0cfc4850e45 0x2dc476408b8116)) (q (w 0x124424483e4816f 0x16bc24884148363 0x6bc40c41bd8016 0x420dfc73b0eb6) (w 0x4c0b78161011a 0x5bc407821102be 0xd045a6415f8026 0x30a0e4c0c30982))))) (q (q (q (q (w 0x4c0af81cb89aa 0x195c0a2801a8027 0x57e13c8370828b 0x57a0f0c4171015) (w 0x784368415f85da 0xc4c05282e083c3 0x270c21985a5050a 0x1824284815501b2)) (q (w 0x796312895b0c76 0x18420fdc4df1135 0x202c0fd80b709be 0x8561cb883883f7) (w 0x202c10a840b03f5 0xabc3f741fb8816 0x7ec41688490f86 0x2dc19d808c843b))) (q (q (w 0x8860fd880f0686 0xba410185a7115d 0x2a5c3a785e504ce 0x214c259833d0cd6) (w 0x1d840f2806d0442 0x2cc0f48585109e 0x20b442487c3055e 0x203c08887130cf2)) (q (w 0x4c0fd821d109a 0x14bc2a0806283cb 0xd0c4278761016e 0x1b1c2df85df0b0a) (w 0xabc059838f0c4a 0x2de3e1884d1092 0xcf42c289c1109d 0xabc05980b710a6)))) (q (q (q (w 0x44438981e5029e 0x1f0c4078013043a 0x2de0fd882d1092 0x79642c814310d9) (w 0x1c220f4c67110d1 0x7d608886e103ea 0x4a403e83390a91 0x57c31e80370e3e)) (q (w 0x2952094c1110cf2 0x7ee51583a10866 0x14c4177853b001d 0x64c0cc87cb03da) (w 0x87631286c711ea 0x102c110c4df0ef9 0x2dc10c81e10146 0x1f3c37887d683c3))) (q (q (w 0x202a0ccc1950332 0x78410ac40b042a 0x2161a880848433 0x17e127805f0595) (w 0x9860dc853b0a31 0x4ca0a4c14904dd 0xc7437241338936 0x384138839284df)) (q (w 0x130a138c0eb01ce 0xb5403e82930512 0xa2e31288f50a12 0xa240a983910985) (w 0xb542e685410526 0x204c40881c30706 0x1b1c47a88150fe6 0x141445442958c4a)))))) (q (q (q (q (q (w 0xb0438a804b045e 0x12e07080e7029a 0x1e40aa804d1195 0x226c3e88bc6809b) (w 0x1e631d86090ca2 0x536419870b106d 0x23c4158ca8d0f35 0x117c23242bd8c76)) (q (w 0x10cc56780d08583 0xb2e312895b0b4a 0xb4658286f70e29 0x202c39d847709dd) (w 0xc4e2b68aa485c7 0x2cc58286f70505 0x73e0e780b28507 0x2ca112c2250165))) (q (q (w 0x88c05941d783ae 0xc7e128858c8447 0x1c42131c2630165 0x9441f8434184a2) (w 0x5de0bb80b28687 0x2ca1a2ca1b0165 0x9440ee43518f8a 0xd7e12884e083bb)) (q (w 0x283a1b3c65b0165 0x9440f9436f84a2 0x906128824083e7 0x2ca07dc0fb0165) (w 0x1154059419b8336 0x16e128805a86eb 0x2ca1bbc25107dd 0x2774059437b9166)))) (q (q (q (w 0xe1639080b28703 0xea1c3c6e30165 0xad4059403b84a2 0xe361288538856b) (w 0x2ca0ecc1d90165 0x9f405943939286 0x20604080b284fb 0x16ba059c2510505)) (q (w 0x58c32142518016 0xb1c3cb87a50aa6 0x285455941638026 0x16f2141c5dd0bb2) (w 0xb54423819501da 0x120a1cac1c31192 0x204c38a88c9008e 0x1f2c5c543978f6a))) (q (q (w 0xe5c1488339072a 0x1c7c0af8923055a 0x195c088867904e6 0x18944ad86210cce) (w 0x148428d85a0872b 0x1b6c10e86368733 0x8f41f38873072e 0x14ec48385990a3e)) (q (w 0x1b842ef82c7001e 0x9cc31086570222 0x2b2c417400f855a 0xfc1ca851d10aa) (w 0x1c7c0af8923001e 0x177c2df82c70ab2 0x189436381110cf2 0x876076858e801f))))) (q (q (q (q (w 0x190c2ab8583001d 0x70c33a400f82c6 0x82a11ec2510616 0x65411882170156) (w 0xb3c1698047002a 0x70c38a88c903da 0xcdc0dd8b8a8417 0x1f2c148833903da)) (q (w 0x9cc596820b1026 0xc641028b8a85a7 0x9cc1058b2c8743 0x159c18988768417) (w 0x17ea189c80f1016 0x8141cc82d5043a 0xbac1898291108e 0x654101820b05da))) (q (q (w 0x70c38a88c9008e 0x87613985170aae 0xd9417682eb0741 0x1f2c42a829105a6) (w 0x16fc2ab821d1026 0x19e412885df02c6 0x199c32b81110dc2 0x18ec35186210c16)) (q (w 0x3c321862512b6 0x64c07b400f8b06 0xd7408a8515002e 0x3de274876e802f) (w 0x1e5c01581e3037d 0xa0a015c7b51022 0xba401f84a70b06 0x155c1638923072a)))) (q (q (q (w 0x256c1cc85df0b7e 0xac14881630c4a 0x64e321800f0bbe 0x1c7c0af82eb072d) (w 0x19e4408892304e6 0x6fe31086570222 0xb8c14382e90161 0x204c17b81b30416)) (q (w 0x44433c800f0aae 0x190c31086670cae 0x3e0c9815b02c6 0x211c16a80150b1d) (w 0x2e2c2fd81c30e2a 0x22418c8195040a 0xb4c1b282ed05d6 0xa441cc825104e6))) (q (q (w 0x155c0c9800f0163 0x44433c85df0b7e 0x188430586670cae 0x58c321862512b6) (w 0x180c29d8966801f 0x11fc1c584330a66 0x199c16a80d90902 0x64e31286c70c42)) (q (w 0x1eac42985830431 0x18944ad83990286 0xda4148800f0aae 0x6ce31187aa8287) (w 0x3c12185830432 0x50e2ab8143037e 0x64e01f84af0325 0x21a41ca876d0386)))))))) (q (q (q (q (q (q (q (w 0x248c311855905d2 0x44433c85bf058e 0xa44312895b0732 0x86c3c78056840b) (w 0x160c08a88470732 0x4ac11e81c30522 0x199c0a182510616 0x18944ad86210c16)) (q (w 0x62424740578c86 0x50e0ad8388822b 0x133c0c4c28702a1 0x56c26884a309aa) (w 0x15e0b18057043b 0x190c0df800f0409 0x163a007c55702c6 0xb5442380ed0112))) (q (q (w 0x15c00740898fda 0xbbc2038b36801f 0x44433c87ab0eda 0x3e2c0800e80af) (w 0x199c305845911bd 0xb520b1c33d0d06 0x92a0dfc0ed0382 0x98420141c18256)) (q (w 0xaf43cf423d84be 0x864051808c8487 0x214a130c1c10486 0x3c10a84b30216) (w 0x42e11481c104c2 0xa0409581d10135 0x20d204dc00f0216 0x1ac4427810b951a)))) (q (q (q (w 0x134c04d41c18222 0x8561a48aa083a3 0x1c2417582770fb9 0x2634027821511da) (w 0x57c0e888190e9e 0x20444098891102a 0x18ac4da81110cf2 0x13543c34215801e)) (q (w 0xfa051c7a50146 0x2ec21b4017802e 0x9dc00b405780ae 0x1cdc17482eb0c5a) (w 0x190447681010e12 0x231c16384d50942 0xa441cc86210cce 0x19e40af862512b6))) (q (q (w 0x16842d380570222 0xa44312895b0a26 0x7440f2809b0146 0x12da00bc215001e) (w 0x1d2202bc7ab067a 0x1e9c2dc816b091e 0x72c04d40a382b6 0xa4c3094017802e)) (q (w 0x6404dc4c30c72 0xbac5c38beb0462 0x70c29e8541166a 0x22441c188151246) (w 0xb1c3da88111026 0x188432b81110cf2 0x3c312895b0d8e 0xba40c940bb802e))))) (q (q (q (q (w 0xb4c3b483950386 0x44433c82c710ca 0x256c14883990cce 0x195c31280170176) (w 0x21ac2df800f0c42 0x44433c86530ab2 0x7b2080c00f002e 0x1be40e188a106c6)) (q (w 0x137c49741938522 0xa4408086f90326 0x188433386570176 0x19f205dc5df002e) (w 0x11a426185a50556 0x150407680e517d6 0x205414a81c31322 0x204440988910706))) (q (q (w 0x1b1c3108657058e 0x5c007862512b6 0x2c4178820a81db 0x195c088867910ca) (w 0x256c310860b0cce 0x177c00b800f0c4a 0x2c605d825101da 0x8340c986690295)) (q (w 0x2ec12880ed0162 0x18843338657058e 0x103c40540b1802e 0xf2c1fe841100da) (w 0x26340d08b870716 0x205440c81c31322 0x44437088131122 0x189436386210cae)))) (q (q (q (w 0x5c007862b136a 0x81404c40bb8162 0x3c0888679058e 0x26605d80b1002e) (w 0xa44106819303d1 0x70c044825081db 0x219404c8163067a 0xe6407687cf10da)) (q (w 0x5c05880bb0522 0x195c333860b12b6 0x5e00786210c4a 0x22600b85870495) (w 0x4aa04cc7ef002d 0x190413540b189a6 0xbbc3ad84d516da 0x1cea05dc81905d2))) (q (q (w 0x2ec1b9823f07ae 0x20642b781110e26 0x2ee0078013102a 0x5a049c2650125) (w 0x78414640ed8b0e 0x1e7c067879a8203 0x9cc07681010f1e 0x24c2df81110a56)) (q (w 0x22416380170132 0x188c094886c819f 0x256c14883990332 0x224076c1b30c4a) (w 0x2260078099019e 0xae044802b0131 0x3da067c1950551 0xcec19c8b8b0252)))))) (q (q (q (q (q (w 0x57c466871f05d6 0x177c2df81110cf2 0x18944ad82910732 0x24c29585df0056) (w 0x33c04482c7002e 0x5e04c86210cae 0x2643cb80bb0591 0x5c07680170112)) (q (w 0xec200bc00f0132 0x5a015c56f069a 0x6ec09240898162 0x2fac19b833901ca) (w 0x18f437c80450296 0x195c140805f041a 0x6fc312895b0732 0x3c31086670522))) (q (q (w 0x134c02fc27304a2 0x188432b80cf0112 0x5a044c0170132 0x12ec28840938256) (w 0x2c60ad83a7021e 0x24c05886a9102d 0x205440c81a10822 0x5c08887130dc2)) (q (w 0x24e04c800f0112 0x195c067805f002d 0x17e04980990c42 0x27417781c70ed1) (w 0x44433c8b4b05d2 0x22400b815b001e 0x1eaa007c05f0126 0x18f437c88850292)))) (q (q (q (w 0x195c0448017001e 0x26404982910c42 0x182c00b809308c2 0x3e04c86210cce) (w 0xbac1a686e10761 0x9cc491871f0222 0x156c20040178ca6 0xc441e80750832)) (q (w 0x81c13488c88063 0x7e438801e80bf 0x32a044c87100c5 0x23b41178279054e) (w 0xcec19f87090dda 0x13e43cf40938246 0x3c3ca40998066 0x111417f409d8026))) (q (q (w 0x6142af802d0232 0x4cc01780f512ca 0x1b43cf812f116a 0x6e4127857109d2) (w 0x195c47e876f0c02 0x1b7c17c850b0dc2 0xefc19b833905d2 0x444310853d0ee6)) (q (w 0x1c7c49181b3041a 0x1e843d387a504e6 0x4c3d487970f1e 0xb604e85830452) (w 0x2faa058c4110931 0xaea05dc9230d6a 0x48405ac4e9016a 0x1e9413980990a7a))))) (q (q (q (q (w 0x444370815b0f52 0x8a42c1809d005a 0x322016c5870026 0x1c7c4918657066e) (w 0x2d204cc2730c42 0x195c03d40b582b6 0x188438f892300c6 0x5d43fe87b1112e)) (q (w 0x1fcc01685bf1006 0x1ee00782291646 0x188c03d852b0131 0x1ec43f985831646) (w 0x3c3ca81750ffa 0x50c3a0407b8452 0xc37e84488133 0xe03e80770b82))) (q (q (w 0x1c7c01b8979055a 0x248c3db80a70c56 0x3c3da88111122 0x59411485830b7e) (w 0x326000807b005a 0x169c2d883110b41 0x6e451a81df0a16 0x28bc55a81dd014e)) (q (w 0xce4174807d00ee 0x248c2ed8979066e 0x594139862b0e3e 0x1ec0d682290002) (w 0x3262ef80c9005a 0x1e5c19d84df0edd 0x326114871f0192 0x1d3c053807d0985)))) (q (q (q (w 0x20643db803710e2 0x204440a88131122 0x1c7c15686250d8e 0x142a065c2291246) (w 0x1dc4308bc5038a 0xce431181f7014e 0x33c06581b70bb6 0x1c7c4918657055a)) (q (w 0x8a4139800f0c42 0x32c0d987968197 0x5942c182290192 0x326000807b005a) (w 0x322015c2ad0055 0x289c5f540c98b0e 0x1ec0bf8307035a 0x195c0958281041a))) (q (q (w 0xb411485830c42 0x1d3a03dc5870192 0x160c0958281041a 0x32e06480110452) (w 0x1ec06585870615 0xb41b081430192 0x8643fd402d8192 0x1ee016800f0f2a)) (q (w 0x2dc3cf802d0579 0x241a03dc07b005a 0x2de139892313c6 0x53c0dc813f0565) (w 0x190c3d387cd007a 0x1e943d4853d0f36 0x2742f888b70026 0x23401340c9805a))))))) (q (q (q (q (q (q (w 0x53c58082fb02e6 0x13f432187a70f9a 0x19e43cd87a900f6 0x1e5c3d281110e06) (w 0x2742f888b70026 0x1862046c0c9005a 0x1f3426288391762 0x2762f888b70a7a)) (q (w 0xcec45b8513003d 0x19e4049812308de 0x200408887770be2 0x1ec43fe879509aa) (w 0x279200fc00f0fe6 0x17d421d80c989a6 0x332065c4a713fa 0x2054014877909a6))) (q (q (w 0x202c3e886430e76 0x1c4c31088c70f2e 0x20406580d90222 0x1ec016808d003e) (w 0x1e9c0498788819b 0x15ec3c6409390b2 0xa426984530f56 0x18844638683094e)) (q (w 0x15a014c1110e26 0xa426a84d300f2 0x3643108683019a 0xb400f80810196) (w 0x2062014c08d00f6 0x163c26986410476 0x1c4022807f0276 0x128459386510a12)))) (q (q (q (w 0x1041c7873b14a2 0x1ed440887971016 0x1884341814f005a 0x18ec35681110e26) (w 0xb42508a048083 0xba41e188ec808b 0x18c3b7407185ca 0xba44768a970e1e)) (q (w 0x3641fa84850bba 0x147429d854100e2 0xe3c33d852f0372 0x24c289804508d6) (w 0x17c445b85bf022a 0x190c31088c70d06 0x2243844045803e 0x111c13d83730a26))) (q (q (w 0x1eec417873f106a 0x172031c5f1116e 0x6e417282e909be 0xe3c16287490cf6) (w 0x17c4350802d00c6 0x289a02ec6210d06 0x2c3c33d81ad05d2 0x1a0c3d3805708b6)) (q (w 0x32202bc02d0c42 0x3641fa848509c6 0x14bc29d807b00ba 0x1a8416287490a26) (w 0x18c1c785f1116e 0x1e202ec02d0b7e 0x6e402e807101b2 0xe3c16287490cf6))))) (q (q (q (q (w 0x104022805700c6 0x17c4350814f0b7e 0xb400f86430052 0x37200fc07b011a) (w 0x152020c1150942 0x10644b083b9075a 0x1043a3827b00e6 0x1e9440987cb1066)) (q (w 0x253c2df807b003e 0x188446385f10d42 0x7e016808d0052 0x1c8a014c1d705bd) (w 0x1063d486df0926 0x1e5a022c4d500f5 0x1dba02ac02d0592 0x7bc308833b055e))) (q (q (w 0x33c02a82730e3e 0x17c44a784e5008a 0x7e00f8045805a 0x7a02ac7010e61) (w 0x35200fc0450fde 0x7641c286430456 0x1c0028381070e 0x5d407a802f045a)) (q (w 0x4bc0c7815b001e 0x5fc21388d708be 0x7c00781750f3e 0x11600987a9005a) (w 0x1e9412887010081 0x116022801f0026 0x44402286e106f1 0x1e9429e802d0f36)))) (q (q (q (w 0xdaa022c0130f52 0x151c0e682f5066e 0x159c10689070ae6 0x253c27287ef04e6) (w 0x117c2c082810be2 0x7c3d4800f0f3e 0x1e6c3d0878f0f2e 0x114295802d0026)) (q (w 0x1762c0804480af 0xaec36f84e909cd 0x4c00f81110cf2 0x274419e85c280c7) (w 0x18c0d787ab09ce 0x246433c87ef04e6 0x17c43158111129e 0x1e5c3d4805700ba))) (q (q (w 0x1fba02bc0450026 0x1742f884e50166 0x4c016804500ae 0x15f42b183f48027) (w 0xb7c5b2853b01b2 0x144c0dc852f05ca 0xc1c32182810cf6 0x22dc10d838f02fe)) (q (w 0xb4128830b0be2 0x3c00f81750026 0x3d40eb82e4808b 0x10cc1ee802280af) (w 0xd0c13a80d90e52 0xe3c213800f02ea 0x944185802d0436 0x16d411681dc8047)))))) (q (q (q (q (q (w 0x5d40ad80f5005e 0x1d3c043405d801e 0x8c140820d00c7 0x8e185812b084e) (w 0x2d9407881f30c19 0xc1c213805d0046 0x7c007817502fe 0xb62011c0450026)) (q (w 0xaec25d87bf08ae 0x56c0118045891e 0x3c00f81750026 0x2a8c4f480908047) (w 0xe9c25d83070862 0xb446b815102f6 0x7c0ba801302b6 0x1fbc011402d801e))) (q (q (w 0x1604011405d805a 0x1b0444e4071805a 0x34c0d4828500c2 0x1bcc55a82df16ca) (w 0xa041068beb0372 0x8c0ad884100e2 0xc1c0958427005a 0x174007817502fe)) (q (w 0x4c00f85f109ca 0x4c0ad802d008a 0x3e007801f02ea 0x4e26683410d89) (w 0x21a443682a30cf5 0x8e187800e803f 0xcd4546867311d9 0x144c1658285065a)))) (q (q (q (w 0x1a7c00781110d62 0xd2016c1110d62 0x136c0d38b3d0182 0xfcc0ce80b901fe) (w 0xb41928137057e 0xb6007820309be 0x21442a781130e2d 0xd638186790ff6)) (q (w 0xb401f812d0aa1 0x8a40e08111006a 0x3c11180970c86 0xbd456b402d8962) (w 0x1c24476871704f2 0x15cc0218a9d066a 0x44433c856d0a3e 0x19cc11b4043801e))) (q (q (w 0x29bc5058279105e 0x49c00e80430b2e 0x14f42eb8a3910f6 0x1b5c45b81110dc2) (w 0x171c34f85130be2 0x44401a81110d62 0x290421381c10886 0x190c0168229001e)) (q (w 0x219c3a7886e805b 0x2b6c4be8660806b 0x1c0c401886b10da 0x2a3425540438222) (w 0x1b5c08886b10a26 0x102c41940458be2 0x186021804500bb 0x1c642684b30b65))))) (q (q (q (q (w 0x94410d87cd0615 0xd4038806100e7 0x22dc10182290086 0x1343ee40618be2) (w 0x1eac429804502be 0xd2c1a780c5100e 0xa9413f8399029a 0xcac54e8135050a)) (q (w 0x19e418a8335065e 0x1a8431088c70222 0x184312895b0be2 0x1cc00780230086) (w 0x11602185f1116e 0x84441b840b10a1 0x190c0168229008a 0x1163a7805c805b))) (q (q (w 0x4443588a8d1071 0x5dc3974045808a 0x13600789510666 0x21a202ec74f0f55) (w 0x1c442740618a26 0x1ce14c800e80e3 0x3a03cc355001d 0x89c007407b86a6)) (q (w 0x206112800e80ff 0x3a043c139001d 0x4d40074089826e 0x246193800e811b) (w 0x3a049c323001d 0xcbc00740b38656 0x306198800e8173 0x3a062c32d001d)))) (q (q (q (w 0xccc00740c986b6 0x33601182168197 0x3a04bc097001d 0xa7c00740d38446) (w 0x396190800e81bb 0x3a076c359001d 0xc9400740f186ae 0x4064a6800e81ef)) (q (w 0x84a087c177001d 0xca400741138046 0x48601183ec8233 0x3a091ca9f001d) (w 0xbcc00741259482 0x4a601187dc824f 0x2d5a095c975001d 0x8c2e2412d8046))) (q (q (w 0x4d61af800e8267 0x3a09bc367001d 0x904007413983fa 0x50e0cd800e827f) (w 0x3a0a4ca9d001d 0x1144007414b8812 0x53e1ba800e829b 0x3a02dc05b001d)) (q (w 0x2fc007416386ee 0x5961bd800e817f 0x3a0b9c423001d 0x1440074095812a) (w 0x5de539800e80a3 0x3a0c2c443001d 0x10ac00740218042 0x66615a800e8327))))))))) (q (q (q (q (q (q (q (q (w 0x3a0cdc951001d 0x8c3ac41a78726 0x6b625a800e8353 0x3a0d9c4c9001d) (w 0x41c00741b797be 0x6ee12b800e820f 0x3a0dfc21f001d 0x22fc00741c5935a)) (q (w 0x26004800e838f 0x3a0e6c8e9001d 0x8c025400f813e 0xe01180028097) (w 0x8e11486430381 0x3fc2f6818713d9 0xc5a04fc0c509b6 0x194406c84db098e))) (q (q (w 0x714150809f023a 0xbac461409f8246 0x1fdc3dd8593034a 0x121c54686d10a5a) (w 0x27c01f85510916 0xf2c09183b703be 0x15b428f85710ae6 0x1ac428985b301a2)) (q (w 0x1ac434f82030222 0xb401180970222 0x44435882b10452 0x2bf423841c58452) (w 0x1454075838f023a 0x48c1db809f007e 0x16cc068856d0796 0x1e7c426882d0ec2)))) (q (q (q (w 0x188446381c50ff6 0xb4321863b0d5a 0x8a406980970406 0x114038409f8046) (w 0x80c3218023013e 0x18c18540238452 0x80c0118281084e 0x8a408540238c86)) (q (w 0x18e08886b1109e 0xcd454687bb0109 0x15b402481230292 0x1ac428985b301a2) (w 0x231c0aa80150222 0x47432880e10c42 0xc245954049809a 0x1a441a38767068a))) (q (q (w 0x188446380db0092 0x19440448087030a 0x7ea024c04d023a 0x225c3d984810736) (w 0x18944ad80490d2a 0x3640448087024a 0x126026811d0ca2 0x4443588515028d)) (q (w 0x1c22038c621118e 0x1692042c22f0462 0x38405580ad112e 0x11c0428112813f) (w 0x1c401f8049010b 0x231c0aa801500c6 0x474328809f0c42 0x4942138229009a))))) (q (q (q (q (w 0x7ea024c62512b6 0x145401f84af06fe 0x1fec3b088fb0212 0x18944ad8621118e) (w 0x21c08e804900c7 0x109c114804d0112 0x2a343cf4049824a 0x109c11480490f36)) (q (w 0x12608886b1024a 0x112038c40b1069 0x1240318071010a 0x55400a8089010e) (w 0x194404f8621118e 0x18944ad804d023a 0xb401182290486 0x144c0c940458c86))) (q (q (w 0x109c1858011011a 0x8c02480450502 0x17c438986d7005a 0x3ca011c6430222) (w 0x2224098402d8eca 0x49c2d283030a26 0x3f421982e5050a 0x25c453895f06a2)) (q (w 0x4bc0eb800701a6 0xb72022c62512b6 0x2ab41604049857e 0x12406c80f50ca2) (w 0x47404880f706a2 0x75c04b81c1008a 0x1140e04049825e 0xa5c3548034808b)))) (q (q (q (w 0x2441a8802d00e2 0x4443898049008a 0xb2a022c12f0406 0x20ec07d82850122) (w 0x1d842a587cd0372 0x213c42680d30406 0x20b444385f1116e 0x190c114804510a2)) (q (w 0x7fc33740458046 0xd440748345155a 0x3b40044049825e 0x1c402982968013) (w 0x124004827f005a 0x2cc0658351011a 0x2609781110e26 0xcd406b80a505c9))) (q (q (w 0x1260cc80b9114e 0x116a031cb0301a9 0x231c036808b02aa 0x99c1b840718c42) (w 0x19e4038c07101aa 0x149c14b40858222 0x99c13f802d01fa 0x9406a806305ca)) (q (w 0x234049808505d2 0x240398049023a 0x4bc002800703ae 0x120417d819e800b) (w 0x2a403480d901de 0xe2c03381550a12 0x28e40dc801d1076 0x221c3b085d70f9a)))))) (q (q (q (q (q (w 0x21343e1882d109e 0x1b5c002879f10a2 0x18842f888c7116e 0x8c0228229058e) (w 0x73c04a40058c86 0xb0c51a4009860a 0x4dc1db83010536 0x25c08381a70112)) (q (w 0x7601180050012 0x963468439145d 0x75c13e81ff0da1 0x22419a80250376) (w 0x8a405980cb02ca 0x960118005003a 0xba4016c28f0129 0x2e40e3833511da))) (q (q (w 0x1c2022c009024e 0x6dc0a181d705d2 0x19e4022811d010e 0x94028801d0222) (w 0x9f2012c023000a 0x1d0c0dd804583ae 0x47404488a511f6 0x214a024c0cb02ca)) (q (w 0x1d0a031c1c70326 0x21c45281b7008a 0x1240938063023a 0x4442f887130dae) (w 0x1e7c416884f0ec2 0x8a40048643004a 0x160118005003a 0x8443e682290435)))) (q (q (q (w 0x9442f888b70502 0x7632180050616 0x5340808057034d 0x109c00e8009060e) (w 0x16011800502fe 0x225c40387e70b3d 0x8e45c8866803b 0x8c2d48ad110d1)) (q (w 0x20043a788068047 0x11614e882e804b 0x69a024c17d0b6d 0x229a031c097020e) (w 0x3c41db4067800e 0x9a034c14d00f6 0x25ec0d340718a1a 0x190c026407b8102))) (q (q (w 0x10c38b80348117 0x31419a84d3003a 0x10cc063867912b6 0x69c4af81110c4a) (w 0x8a408782030102 0x76114808b000a 0xa14165897f00c1 0xd418a8335018a)) (q (w 0x256c08886790086 0x257c21984d30c4a 0x1c0bb82030102 0x140878229003a) (w 0x1e9402e87a6800f 0x960128802803b 0x6343a4874f0e8d 0x268423384a100bb))))) (q (q (q (q (w 0x18ec30481550ca2 0x134c0128049003a 0x206269800480c3 0x44c11882330281) (w 0x27c00a8061008e 0x47400281550ca2 0x18ec30481110c3e 0x190c114862512b6)) (q (w 0x1c046808104fe 0x18603887a8800f 0x4443818081000e 0x194425080de800f) (w 0x40a038c03f0fc6 0x94400e8035035a 0x13540c485108117 0x10fc33f848502b6))) (q (q (w 0x43c453895f0866 0x1c128800b000a 0x190c114863b0d5a 0x29604680c28127) (w 0x1e00380050126 0x45a049c37f00f5 0x124049803f0a1e 0x128426983d1004a)) (q (w 0x10cc31d86ad0c12 0x134101810f12be 0x282049c0050c86 0x2192050c07b04c6) (w 0xa8c1c7813300a6 0xfc4538471014e 0x1b402e82870142 0x119c32881570fa2)))) (q (q (q (w 0x65c30489190126 0x133c1e8862b12f2 0x80c2698049004a 0x13404b84d500d6) (w 0x1ab44af843309a2 0x8a4321810f0c76 0x80c269801d000a 0x143218229009a)) (q (w 0x364263847e8093 0x4740388651094e 0x9dc0278128809b 0x27fc293898d05d6) (w 0x1eac3b7893f02be 0x1e943ca87a7003a 0x1a0c040804d0f42 0x190c3158621136a))) (q (q (w 0x23400380050452 0x14003821d0092 0x16940118602800f 0x257c1a88433050a) (w 0x14069807b09a6 0x8e003862512b6 0x73c1dd8069148d 0x12a43d682e50746)) (q (w 0xbec11c805701f2 0x2e419a88ed05d2 0x2c25e80230332 0x8e003800509fa) (w 0xbf43a681030e91 0x5a2024c1050942 0x9fc56f801f00a6 0xb740dc81cf00d2))))))) (q (q (q (q (q (q (w 0x44438988ed05d2 0x69c0a581b70046 0x1c09b833501a6 0x8a400281cb0102) (w 0x8c06980670c86 0x1da200fc6430452 0x9ec024876d0206 0xbe417d82f504ee)) (q (w 0x134c0e588ed0e12 0x7c0cc80b9066a 0x1c32182c7000a 0xc040a782e0803f) (w 0x25c03183b7024e 0x2792011c0070012 0x12625384bd0bea 0x229c02c806501a9))) (q (q (w 0x134c12380490d8a 0x32c06e8051024e 0x7c01180090172 0x190c1148007000a) (w 0x55400a8650803f 0xb9a00ac63b0c12 0x75c052865101b2 0x4740028089034e)) (q (w 0x20400e801f0122 0x7632180070406 0x28ba011c2671515 0xcd41b682e90052) (w 0x1884341801d0166 0x7c0438089000e 0xa600f8005014a 0x7e2024ca870ca1)))) (q (q (q (w 0xba4024404d92ee 0x352027c1d7010a 0x188434180490046 0x18ec304815500da) (w 0x13c04381b68047 0x13400f801d023a 0x190c0408029050a 0x7c00280a5000e)) (q (w 0x9f4011845a8093 0x474043821d036e 0xb5c174801f003a 0x2409384d3005a) (w 0xa400380050092 0x1e19a80b8800b 0x1b0a002c7ef0009 0x30c2134009839a))) (q (q (w 0x5c43a5401d811a 0x2ee200fc7a910ce 0x201c434886d15a6 0xa60b181768047) (w 0x394004871f0009 0xffc0024009866a 0xf641ef89548093 0x31415081f10256)) (q (w 0x91415b40098012 0x2436a81e712aa 0x232416d4009800a 0x1361398beb04ba) (w 0x17c402484e502ea 0x80c024c0050b06 0xd43298024809f 0x22c01140358086))))) (q (q (q (q (w 0x17c445b8043004a 0x1401a862511ea 0x260048203009e 0xd6284804b02a9) (w 0x2400280070e3d 0x340d7891a800f 0x59c08d820b0f5e 0x5d4002816b02de)) (q (w 0x1ea4286820a801b 0x139447a800d0f4a 0x4442f886250cf2 0x1a006c175000a) (w 0x20c339404b8daa 0x13e13987150416 0x181419a82850181 0x13c43382f106d6))) (q (q (w 0x44433c80eb0b06 0x189447a85f109ca 0x155c139817504a2 0x2f423a801e809f) (w 0x9cc0e4800514de 0x142b788fd110e 0x7e0b781110dc2 0x14627b809d106d)) (q (w 0x219c41982f10635 0x15bc0d0801f00a2 0x18402780430046 0x5d413980cf03de) (w 0x139445b800704a2 0x4442f886e10e06 0x1e00280090096 0x14004c5830099)))) (q (q (q (w 0x46405385bc803f 0x7c10182590047 0xab419a867902be 0x6c03e871f1246) (w 0x17c427280cf0c42 0x444370827303de 0x9cc21e86e5000a 0x4b2021c005003f)) (q (w 0x57c025c23109e2 0x1e943ca81c31192 0x33c33c85570086 0x248c15685f109ca) (w 0x1b8413981ef0e3e 0xea021c0050222 0x407f84790072 0x1343b3874709ae))) (q (q (w 0x1b40f182031192 0x139406786210036 0x1b8413981ef0be2 0x1408886790ab2) (w 0x6940e181a28073 0x29c28285bd0d9a 0x16fc0af80390232 0xab419a8679000e)) (q (w 0x1f4021871f1246 0x33c310801b00ee 0x9cc0f785f109ca 0xe600281110dc2) (w 0x194410180af0595 0xc053809f0232 0x6c01c88971006 0x18842ef80070b7e)))))) (q (q (q (q (q (w 0x1394067862b12f2 0x248c15683350be2 0x1b8413981ef0e3e 0xe02180050222) (w 0x57c10180190045 0x1e9c0e188c90e2a 0x10c00187a50f2a 0x33c19a82ad03de)) (q (w 0x139438f892304e6 0x4442f886790dc2 0x13c40d44003800a 0x13940044023846a) (w 0x160c56040098be2 0x191c0664039806e 0xd242fd80470077 0x57c5f5825f069a))) (q (q (w 0x1eac0e182730e3e 0x1e3c3d087a50f2a 0x17c433c84e5003e 0x21a200fc5570222) (w 0x462021c8650056 0x23242de8203014e 0xbac03e80430386 0x57c0f7801b066a)) (q (w 0x9cc38f8923019e 0x44437086790c42 0x2b0200dc5f109ca 0x96433d806d0162) (w 0x200c01b81a1131a 0x20044038897004a 0x26d400d87b10ffa 0x6e08886e10c56)))) (q (q (q (w 0xf2c026cbb50f35 0xe2c20883f904be 0x19ec0d08273131a 0x1e9c3d581c3127e) (w 0x139400d87a50f2a 0x4442f889b50dc2 0x6e2df801f0c56 0x7e14482eb059d)) (q (w 0x1c00280030035 0x6e10180ca8007 0x127c36581150f0d 0x6a027c0050386) (w 0x13c16a8beb050a 0x3ac0b7816102d6 0x17c4272817504a2 0x6e002862511ea))) (q (q (w 0xbb402380230bd1 0x7c5f5825f06ca 0x1eac0e1820b04e6 0x6c3c787a10f4a) (w 0x18ac48c81750aae 0x17c427281110cf2 0x6e002862511ea 0x1f426180a30501)) (q (w 0xb5412f82ed0526 0x13c598801f17d6 0x5bc0b0816b03de 0x94400280eb04e6) (w 0x139408886e102ea 0x8e31288f50be2 0xe2c58784111179 0x684139898d04be))))) (q (q (q (q (w 0x1eac49f81c30cf6 0x6c01187a50f4e 0x26d437084e50daa 0x1431581110be2) (w 0x1c001817504a2 0xf428e84c28007 0xd404f80e704da 0x18ec30485090e2a)) (q (w 0x189447a801f12b6 0x94c0a24007832a 0x80c0cd403584b2 0x66c1018008807b) (w 0x17ea004c0050006 0x12c5f5403b8076 0x9cc38f88cd05da 0x1ff401c8794808f))) (q (q (w 0x2600280090f62 0x150415782710515 0xeb428e820f032a 0x19ec2f888b71772) (w 0x1dc01d40398386 0x1c0f782310072 0x233406782ed17d6 0x1b8433c82730e3e)) (q (w 0x70c2f884e50222 0x219a01cc2a5000f 0xbc419a80430972 0x1f2c139871f119a) (w 0x44437086790072 0xb5405685a48073 0x1c5400c84c30526 0x2ee42a0827317d6)))) (q (q (q (w 0x1e943d3893f0386 0x139415280390f42 0x256c47a85f1116e 0x260406840398c4a) (w 0x1dcc12c838b0822 0x17c445b85d71472 0x1cac33d403b80da 0x263401a84110796)) (q (w 0x12e440380250342 0x1b4560803b100a 0x1c7c01b8273066a 0x20043ca88971006) (w 0x2401c87b10ffa 0x17c431086e10dae 0x2600180050222 0x17c201ac1c30a15))) (q (q (w 0x38404740398c0e 0xd601e80348087 0x66c101801b0091 0x2d3200dc0090006) (w 0x1e9418584c1035e 0x2436a801a807b 0x8c1da806e8037 0x21a42608161169a)) (q (w 0x2400d87a50616 0x2401a81748047 0x9cc01180050006 0x10c2824023800a) (w 0x15040d283910f52 0x83c2eb80cf0a3a 0x2fac5dc805f0cf6 0xf425c81c3001a)))))))) (q (q (q (q (q (w 0x22dc47a802300f2 0x6c2f8862509ca 0xa94004825102ea 0x16f2001c0050006) (w 0x9cc0af82eb059a 0x2154004c8cd166a 0x8c4066400d8f96 0x17043258beb166a)) (q (w 0x1dc2c18b1f0f76 0x19e427280e102aa 0x4442f886510c12 0x474002831d0c76) (w 0x11a00dc5570006 0x139447a8023803e 0x4442f886250cf2 0x70c3d0878f0aae))) (q (q (w 0x6e002801b0f4a 0x143ca811d04dd 0x9c200dc01b0006 0xd65dc867b0a7e) (w 0x139408886790019 0x194400280150be2 0x7c003403d823a 0x194404f803d0386)) (q (w 0x256c47a8003023a 0x1e002801b0c4a 0xf2c1fe84110099 0x9cc4c681a10e2a) (w 0x1eac0e1867b0716 0x1c3d287a7127e 0x17c436b81110dc2 0x12003c0050036)))) (q (q (q (w 0x70c01a400d801a 0xd442c8022806b 0x1dc00681c3019e 0xc7400a8155013e) (w 0x44433c811d0ca2 0x188433388c70cae 0x14312895b0d8e 0x230c0f5809a801b)) (q (w 0x256c00c82550dde 0x81c31286c71772 0x199c0e1801f02a6 0x188432b8b870c42) (w 0x1e843d3893f0386 0x177c00687a50f1e 0x6c0028003000e 0xab401d8448800f))) (q (q (w 0x233438f82730242 0x18944ad81110cf2 0x1fdc4018801112e 0x170437e865d063a) (w 0x18944ad8651013e 0x231c001811d02aa 0x1ec400d80050c42 0x362ef80070f2a)) (q (w 0x166c1e58bf10a69 0x15bc4c6825904aa 0x1b1c08886e1004a 0x225c31589b50c4a) (w 0x201c03688031002 0xc740aa87f7001a 0x188446380070f2a 0x14001801b023a))))) (q (q (q (w 0x161c4178008800f 0x20c03e865101c2 0x195c06781110cf2 0x68c0d240098c42) (w 0x47c110400d8d9a 0x57c175800d0b82 0x20bc46686530e3e 0x44437086790106)) (q (w 0x161c3108657019e 0x14003852b0012 0x188432b8b868013 0xb34466400d800a) (w 0x14240888679001a 0x26004800d800a 0x81c0d781b50f3d 0xc43a8825d0e62))) (q (q (w 0x1e3c2ac82730ca6 0x14ac3708679000a 0x188432b8111000e 0x243d3863b0d46) (w 0x542c3879a802b 0x187200ac009000e 0x9cc3a881af0302 0x1bdc08886790ab2)) (w 0x2400a879b000a 0xda004c0070b0e 0x5600287fd0f62 0xcc0090f2a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(1,15436529818),(2,46),(3,15436529696),(4,1139539360799449120),(5,1761313),(6,30238717501454),(7,139100503212171),(8,138553498501153),(9,8486466155289607618607),(10,819684821143117838),(11,37782916819074484688666656),(12,1139539360799260686),(14,1269793),(16,117661637206151),(19,13873086586890557521950),(20,8634004068086276374575),(21,7464236255425358712152663261577250),(22,9298280535913015992499),(24,111233499189733038693408785),(25,1008920128266493985),(27,3689560502618242146318),(28,26391433527310),(31,14362787926),(32,1116976277384519710),(34,202323964764257),(42,123705326026768),(45,1053945678844493871),(57,12282405043),(63,15771984011),(67,1269899),(70,1286299),(74,136901547188390),(76,136904298848289),(89,12617924778),(90,139103322103841),(91,1121515059840147488),(92,12617859226),(93,91280651690958680584699936),(95,12617703571),(97,15100772385),(100,16980091037),(101,11946770586),(102,1342130966025822218),(103,20267261987),(128,101167351931027),(129,68727597785148),(134,14563418144),(136,413),(138,136904298438801),(144,168229104672791),(151,1117019163707097185),(154,1035946124077326383),(156,129206375235757),(158,9187446939189165613191),(159,1053940179675463727),(166,100616723824797),(168,10470162465),(172,17044175241230),(174,463918595677175822),(182,9187577553475373555912),(185,136901479964807),(186,12214255649),(188,360331405596942367),(189,10201727009),(190,1135035762783133774),(191,15033630753),(195,136903762043084),(197,7464233779847474707332663710523426),(199,9150621011624904220705),(200,80273610948643),(206,94018043199622),(210,14905419600110310195234),(215,139103321661585),(216,940872213253386498413636821026),(217,136901480063111),(219,100617327558790),(221,136901479989383),(222,66525755678753),(223,8670798477591716356242),(224,1053965471932301344),(229,1843233),(234,1121523313157791913),(237,968389382498607239),(241,3689560502618242146321),(247,24696889392),(249,126455045496879),(250,297136440615920120723518275616),(256,30224916589484681816432654),(260,1837523629186359375),(264,136354475212833),(269,123159127375905),(286,6775072593222726550616138966229006),(292,1053965465220816927),(296,704545),(326,8265069139324829958175),(343,3689704624953277808671),(347,9335169522660099391660),(348,8265073670418691309601),(349,10470228001),(360,7600707133343216820254),(389,126458870415393),(390,8302003220349417021455),(399,128658297176111),(439,1035925232282550319),(446,16913375404),(454,1360166255457517582),(462,127008090284239),(463,544988886594871328),(467,1121520016233332893),(500,5534662808035803062311),(531,15033663521),(559,113256207884318),(561,972895730502393991),(566,1540279456911474710),(587,1585333595798167584),(590,1135020366264647741),(607,76473745605120128143786153),(610,1135043459364593742),(613,14942407690241203429452),(630,1787947744971800582),(645,26391433527334),(657,14564114486),(659,68722698223645),(660,1787984033285242952),(667,1121523315305283751),(693,68727597629496),(747,1612355194233610278),(762,1049465171444301974),(769,7785300018),(782,1008919572671488015),(784,432),(786,420),(791,614087780320919616370755624992),(794,3350817),(797,428),(808,17594266632214),(810,118207567044679),(811,3547439),(812,3186995),(819,3547447),(825,1117005969499996217),(827,80273610948709),(829,58830784872486),(833,3547457),(843,1135020363916157006),(849,3514703),(854,3514711),(867,3449191),(868,355810211233259542),(873,66528238952536),(874,2072609),(879,136349642858526),(884,3570100278510990838546422664577054),(885,1135041810701648007),(891,113259361722383),(896,123705326968862),(899,563008783803605040),(902,130872971697813208642543630),(909,13577452213776477978654),(911,4026916896),(914,8389558379),(915,57179906629649),(946,53332220174368),(953,66527366348848),(990,927821796849270862),(1012,1441220608355901472),(1103,1441220603389673501),(1105,1693419988130259032),(1121,3758489632),(1126,175925618925600),(1131,15033565217),(1144,3514721),(1149,1008886590141939808),(1166,927827290380050463),(1169,3758481440),(1200,202317119479825),(1211,138555109056542),(1256,128651249950750),(1257,129758144315562),(1261,13872514559909296537625),(1353,1657391190574424111),(1367,1139547610359202005),(1376,927841582420713487),(1414,968375087236694151),(1415,1035941169831927838),(1423,8486430115490425069607),(1432,11437373169657520111647),(1434,175925887361056),(1453,1040432681274515591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501412 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x2400c85871581 0x274a004c007000a 0x2200cc3dd00fe 0x1a004c0070b02) (w 0x5f400b401b8b02 0x3404187bb1072 0x1400480070a56 0x274400b400d8036)) (q (w 0x1e3c00280070a56 0x3400487ab0036 0x52006c0070b0e 0x343ca80051582) (w 0x135444f8776802b 0x1c7c24b802a802f 0x18ec4788273119a 0x44437086210d06))) (q (q (w 0xfc3d8852b0ff6 0x200c4038523073a 0x1884341801b002e 0x540048807000a) (w 0x1952003c00d000e 0x1b243b2817901b2 0x9341be4009882e 0x21c03f80190172)) (q (w 0x5618281d4801b 0x20c310870d0d91 0x1ef200cc273002f 0x12fa004c8fb0012) (w 0x4f4004800f060a 0x4d426d8187155e 0x6e0038581000a 0x17540c383d30271)))) (q (q (q (w 0x6ec07e86eb0bea 0x3400481730366 0x160400d8005026a 0x62c41b4009800e) (w 0x7e0f7801b9066 0x195c3708017019e 0x444491871f04e6 0x1c2ab80050c42)) (q (w 0x8e2ef85810012 0x12740df81d30299 0xba400b812f161a 0x248c38f8273051a) (w 0x240118005026a 0x5b2004c0070b02 0x129c0d984630dd6 0x19dc0c882ae8047))) (q (q (w 0x134c00680230f7a 0x7a006c005026a 0x2cd44668273002e 0x44437086210d06) (w 0x804186877c803f 0x7c1a7801703de 0x1a0c0028b3504e6 0x155c08886e10c42)) (q (w 0x343108657019e 0x1400385810012 0x13b407186508013 0x33405c8649023a) (w 0x1f428582030462 0x20ac01b81b900ee 0xcd400b81ef012a 0x248c38f827305d2))))) (q (q (q (q (w 0x3608886e10aae 0x9cc0f782af0035 0x44437089230e3e 0x195c067800c802f) (w 0x2400280070c42 0x195c0678016801b 0x155c00285df0c42 0xaba00bc00d0b02)) (q (w 0x444370827303de 0xbe426581a48037 0x230c45185750aee 0x20ac2628a930fd2) (w 0x20bc41c8273106e 0x1c0c067801b1066 0x44434186570dc2 0x2400680170c42))) (q (q (w 0x1ea2004c581000a 0x1d943b98485016e 0x9cc2c087a50f36 0x36004845f000a) (w 0x2400684d30f3d 0x6e437b838c802f 0x6e0028095022a 0x1eac29384d50edd)) (q (w 0x9cc006879f002e 0x14da004c0050012 0x248c1748095021a 0x2418f8019105a) (w 0x3a006c005000e 0x1cc15b400f8356 0x4043de800f00b6 0xba419a875f16b6)))) (q (q (q (w 0x20dc491871f05f6 0xfa4297400f8032 0x175c29e80f5005e 0x18bc03686f70a26) (w 0xabc01b8833106e 0x1b1c022812f019e 0x189414686570dc2 0x3c0e086210222)) (q (w 0x240028007001a 0x1c7c370802a801f 0x20d400bc1111246 0x7e3dd883904e6) (w 0x20e426287251069 0x14003800d0032 0x1a006c00f0012 0x134c00f80050032))) (q (q (w 0x3400480050a56 0x24002831f0b7e 0x1a5c3928838801f 0x1cfc17d875f035e) (w 0x20dc41a81e31246 0x1c00c882f0f76 0x3c0068009000a 0x117c1cf81f4801b)) (q (w 0x9cc3cd878f0f3e 0x3e2958005001a 0x16fc26980170f55 0x9cc00487a70f1e) (w 0x3c2958005001a 0x1b7c0188054802f 0x248c32b86a30dc2 0x5c310863b0222)))))) (q (q (q (q (q (w 0x243d3879b001e 0x2418f8005001a 0x6dc09f4009800a 0x2ea006c0050002) (w 0x2cc101819d017e 0x6dc002871f066a 0x2431086570002 0x131c05c4001800e)) (q (w 0x2c340dc825b0406 0x1c7c13982e9066a 0x76c31086571246 0x2400280010042) (w 0x1e36a8001800e 0x23401c82030051 0x9cc0e584270c3a 0x14000858102de))) (q (q (w 0x2cc408a86728013 0x20c30e8b1f123a 0x18840ac86670dee 0x9440ba80eb02de) (w 0xc08e80050002 0x160412440098012 0x5419a82110206 0xe4101814d0172)) (q (w 0x109c008861d04e6 0x1c00e81cb02de 0x3e00280090002 0x4a008c3070129) (w 0x234041815d0796 0x2c18584270436 0x24061800b84a2 0x1354002800f0002)))) (q (q (q (w 0x3c00480010016 0xc1c0bd4009800a 0x22005c1150036 0xcc006400f8b0e) (w 0x23400780030b06 0x260048001084e 0x2426a80010186 0x1c1c2c087a68013)) (q (w 0x9cc3cf80070f56 0x243cd80050012 0x32c064802c800f 0x19ec3d381bf0172) (w 0xc1c00881010372 0x3600180090f4a 0x63a003c587000d 0x117c587808d001a))) (q (q (w 0x5fc213879f04a2 0x1c00280090002 0x109c0468002801b 0x1ba2001c0070002) (w 0x4040f9836f0572 0x235c0ad83070022 0x4bc019817f084e 0x1c00680030066)) (q (w 0x243cf8001000a 0xaec38081508007 0x1c6c208823c800f 0x1c08a83a70dee) (w 0x1a8c139800302b6 0x1b8431086570c76 0x1e6c00080050222 0xd3c2f3400d8012))))) (q (q (q (q (w 0x1dbc0d787ab12ee 0x1c4c00182bb02a2 0x3e00480010222 0x1ea43a886df13b5) (w 0x8242ba859a8023 0x4e31a86330a52 0x15ac301812108d9 0x19640098489086a)) (q (w 0x1b8431d86ad0c62 0x8f44b040138222 0x4c0c180750832 0x1eac4bb8011020a) (w 0x6f4007813b09d2 0x1e843cd800d0f52 0x1a8c139800309fa 0x1b8431086570c76))) (q (q (w 0x1400481110e06 0x362c3800104a2 0x45400582d102e9 0x60a003c005000e) (w 0x4ec3d589770026 0x1c6c393800f035e 0x10429e81bd020a 0x1e843cd80070f52)) (q (w 0x195c139800309fa 0x1408886e10c42 0x343d2800104a2 0x6c436940058012) (w 0x1eac4bb80270f52 0x1e9400280b50132 0x4443818713001a 0x243c7800104a2)))) (w 0x6 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h56 h57 h59 h61 h79 h95 h96 h97 h109 h110 h111 h119 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501412 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z4044,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1021,(R Z1982 u55 55),Z3328⟩,⟨Z319,(R (R Z1230 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3618⟩,⟨(R Z560 u79 79),Z1424,Z2453,Z3854⟩,⟨(R u32 Z797 32),(R u98 Z1736 98),(R u127 (R u119 Z2843 119) 127),Z3952⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1059,Z2033,Z3452⟩,⟨Z402,(R Z1285 u121 121),Z2252,Z3684⟩,⟨Z620,Z1478,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4118,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1107 82),(R u109 Z2103 109),Z3496⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),Z2271,Z3774⟩,⟨(R Z695 u46 46),Z1507,(R u56 Z2654 56),Z3907⟩,⟨Z934,(R u98 Z1838 98),Z3085,Z3996⟩⟩,⟨⟨⟨Z275,Z4151,Z275,Z275⟩,(R (R Z1155 u31 31) u55 55),Z2172,Z3574⟩,⟨Z524,(R (R Z1390 u95 95) u123 123),(R u110 Z2367 110),Z3826⟩,⟨(R u32 Z780 32),(R Z1552 u96 96),(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),Z3195,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,(R u119 Z1990 119),Z3337⟩,⟨Z330,(R u57 Z1239 57),Z2226,Z3633⟩,⟨Z575,Z1436,(R Z2460 u64 64),Z3861⟩,⟨Z818,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 (R u119 Z2850 119) 127),Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4101,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1072,Z2044,Z3463⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2256,Z3706⟩,⟨Z632,(R Z1494 u95 95),(R u98 (R u82 Z2587 82) 98),Z3885⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R u57 Z2966 57),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4133,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),(R u34 Z2125 34),Z3521⟩,⟨Z455,Z1343,(R u110 (R u109 Z2311 109) 110),Z3789⟩,⟨Z726,(R u32 Z1513 32),Z2671,Z3913⟩,⟨Z938,Z1850,(R (R Z3092 u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z288,Z4157,Z288,Z288⟩,(R u32 Z1184 32),Z2185,Z3582⟩,⟨Z530,Z1394,(R u110 Z2371 110),Z3830⟩,⟨Z784,(R u32 Z1623 32),(R u119 Z2742 119),Z3935⟩,⟨(R u18 Z984 18),(R u98 Z1932 98),(R (R (R Z3201 u46 46) u61 61) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4057,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1043,Z2011,Z3395⟩,⟨Z342,(R u57 Z1248 57),Z2231,Z3642⟩,⟨Z597,Z1452,(R (R Z2486 u111 111) u128 128),Z3868⟩,⟨Z830,Z1766,(R u56 Z2872 56),(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z174,Z4107,Z174,Z174⟩,(R u18 Z1081 18),(R Z2060 u120 120),Z3469⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),Z2261,Z3758⟩,⟨Z652,(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),(R Z3897 u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R u57 Z2972 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4139,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1129,(R u98 Z2151 98),Z3539⟩,⟨Z489,(R (R Z1364 u31 31) u59 59),(R u110 (R u109 Z2357 109) 110),Z3801⟩,⟨(R Z745 u31 31),Z1525,(R Z2695 u120 120),(R Z3919 u79 79)⟩,⟨Z949,(R u109 Z1880 109),Z3112,Z4008⟩⟩,⟨⟨Z308,(R u32 Z1190 32),(R Z2196 u59 59),Z3595⟩,⟨Z541,(R u32 Z1401 32),(R u63 Z2388 63),Z3835⟩,⟨Z788,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u56 Z2756 56),Z3941⟩,⟨(R u82 Z998 82),(R u110 (R u98 Z1942 98) 110),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4064,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1051,(R u56 Z2021 56),Z3424⟩,⟨Z379,Z1262,Z2239,Z3663⟩,⟨Z616,(R (R Z1469 u31 31) u61 61),(R (R Z2539 u97 97) u121 121),Z3876⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z185,Z4113,Z185,Z185⟩,(R u18 Z1088 18),(R Z2086 u45 45),Z3489⟩,⟨(R u65 Z437 65),(R u82 Z1323 82),Z2267,Z3763⟩,⟨(R u109 Z664 109),(R u32 Z1502 32),(R Z2644 u123 123),Z3901⟩,⟨Z917,(R u98 Z1828 98),Z3004,Z3989⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4143,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,(R u110 (R u98 Z2161 98) 110),Z3553⟩,⟨Z512,Z1370,(R u110 (R u109 Z2362 109) 110),Z3809⟩,⟨(R Z750 u31 31),Z1535,Z2707,Z3923⟩,⟨Z961,(R u109 Z1892 109),(R (R Z3120 u123 123) u128 128),Z4016⟩⟩,⟨⟨Z315,(R u56 (R u32 Z1200 32) 56),Z2211,Z3614⟩,⟨Z548,(R u32 Z1412 32),(R u63 Z2401 63),Z3841⟩,⟨(R u32 Z793 32),(R u34 (R u1 Z1669 1) 34),Z2778,Z3945⟩,⟨(R u82 Z1009 82),Z1959,Z3321,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4045,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,(R Z1983 u55 55),Z3331⟩,⟨Z320,(R (R Z1233 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3619⟩,⟨(R Z564 u79 79),Z1428,(R (R Z2456 u46 46) u64 64),Z3858⟩,⟨Z799,(R u98 Z1737 98),(R u127 (R u119 Z2846 119) 127),Z3953⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4091,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z2039,Z3456⟩,⟨Z404,(R Z1286 u121 121),Z2253,Z3686⟩,⟨Z621,Z1479,(R u98 (R u82 Z2577 82) 98),Z3882⟩,⟨(R u18 Z890 18),(R Z1795 u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4119,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1108 82),(R (R Z2114 u97 97) u121 121),Z3498⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2275,Z3784⟩,⟨(R u110 Z716 110),Z1509,Z2656,Z3909⟩,⟨Z935,(R u98 Z1839 98),Z3086,Z3999⟩⟩,⟨⟨⟨Z276,Z4152,Z276,Z276⟩,(R u119 Z1159 119),Z2175,Z3575⟩,⟨Z525,(R Z1391 u123 123),(R u110 Z2368 110),Z3827⟩,⟨Z781,(R u32 Z1617 32),(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),(R (R (R Z3198 u46 46) u61 61) u64 64),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4053,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1037,(R u119 Z1996 119),Z3339⟩,⟨Z332,(R u57 Z1242 57),Z2228,Z3635⟩,⟨Z585,Z1440,(R (R Z2461 u46 46) u64 64),Z3862⟩,⟨Z821,Z1746,(R u127 (R u119 Z2852 119) 127),Z3959⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4103,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1074,Z2046,Z3464⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2257,Z3719⟩,⟨(R Z643 u45 45),(R (R Z1495 u95 95) u125 125),Z2594,Z3886⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u57 Z2968 57),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4134,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3524⟩,⟨Z466,Z1344,(R u109 Z2320 109),Z3792⟩,⟨Z729,(R u32 Z1514 32),Z2681,Z3916⟩,⟨Z940,Z1852,(R (R Z3093 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4160,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u56 Z1186 56),(R Z2191 u59 59),Z3589⟩,⟨Z531,(R u32 Z1395 32),(R u110 Z2374 110),Z3831⟩,⟨(R u32 Z785 32),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2751 u125 125),Z3938⟩,⟨(R u18 Z985 18),(R u110 (R u98 Z1936 98) 110),(R u110 Z3220 110),Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1044,(R u56 Z2014 56),Z3397⟩,⟨(R Z347 u79 79),(R u57 Z1251 57),Z2233,Z3644⟩,⟨Z612,Z1453,(R u57 Z2499 57),Z3873⟩,⟨(R u18 (R u1 Z833 1) 18),Z1768,(R u56 Z2875 56),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z175,Z4108,Z175,Z175⟩,(R u18 Z1082 18),Z2064,Z3471⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2262,Z3760⟩,⟨(R u109 Z653 109),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3898⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2977,Z3984⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4140,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1130,(R u110 (R u98 Z2154 98) 110),Z3540⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),(R u110 (R u109 Z2358 109) 110),Z3803⟩,⟨(R Z747 u31 31),Z1532,(R Z2696 u120 120),Z3920⟩,⟨Z951,(R u109 Z1886 109),Z3117,Z4013⟩⟩,⟨⟨Z309,(R u56 (R u32 Z1191 32) 56),Z2198,Z3596⟩,⟨Z542,Z1404,(R u63 Z2390 63),Z3837⟩,⟨(R u32 Z789 32),(R u34 (R u1 Z1663 1) 34),(R u56 Z2757 56),Z3942⟩,⟨(R u82 Z999 82),(R u110 (R u98 Z1948 98) 110),Z3317,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4079,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1052,(R u56 Z2025 56),Z3445⟩,⟨Z380,Z1264,Z2240,Z3665⟩,⟨Z617,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4115,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1089 18),(R u109 Z2091 109),Z3491⟩,⟨(R u65 Z440 65),(R u82 Z1325 82),Z2268,Z3764⟩,⟨Z671,(R u32 Z1503 32),Z2647,Z3902⟩,⟨Z922,(R u98 Z1829 98),(R Z3015 u121 121),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3559⟩,⟨Z518,Z1381,(R u110 (R u109 Z2363 109) 110),Z3813⟩,⟨Z777,Z1536,Z2710,Z3924⟩,⟨Z963,(R u109 Z1893 109),(R Z3121 u123 123),Z4017⟩⟩,⟨⟨Z316,(R u56 (R u32 Z1202 32) 56),(R (R Z2217 u111 111) u123 123),Z3615⟩,⟨Z554,(R u32 Z1413 32),(R u63 Z2402 63),Z3847⟩,⟨(R u32 Z794 32),(R u34 Z1716 34),Z2789,Z3947⟩,⟨(R u82 Z1010 82),Z1965,Z3323,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,(R Z1984 u55 55),Z3333⟩,⟨Z323,Z1235,Z2223,Z3620⟩,⟨Z565,Z1429,(R (R Z2458 u46 46) u64 64),Z3859⟩,⟨Z814,(R u98 Z1739 98),(R u127 (R u119 Z2847 119) 127),Z3954⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,Z2041,Z3460⟩,⟨Z405,Z1288,Z2254,Z3696⟩,⟨Z624,Z1481,(R u98 (R u82 Z2583 82) 98),Z3883⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1796 u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4122,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),Z2117,Z3500⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),(R u110 (R u109 Z2307 109) 110),Z3786⟩,⟨Z718,Z1510,(R u56 Z2664 56),Z3910⟩,⟨Z936,(R u98 Z1840 98),Z3087,Z4000⟩⟩,⟨⟨⟨Z277,Z4153,Z277,Z277⟩,(R Z1176 u95 95),Z2179,Z3577⟩,⟨Z528,(R (R Z1392 u95 95) u123 123),(R u110 Z2369 110),Z3828⟩,⟨Z782,(R u32 Z1618 32),(R (R Z2726 u55 55) u61 61),Z3933⟩,⟨(R u18 Z981 18),(R u34 Z1912 34),(R (R Z3199 u61 61) u64 64),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4054,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1038,(R u119 Z2003 119),Z3341⟩,⟨Z333,(R u57 Z1245 57),Z2229,Z3639⟩,⟨Z594,(R Z1441 u96 96),(R u110 Z2472 110),Z3864⟩,⟨(R (R Z824 u79 79) u96 96),Z1754,(R (R u119 Z2855 119) u120 120),Z3960⟩⟩,⟨⟨⟨Z139,Z4105,Z139,Z139⟩,Z1076,Z2052,Z3465⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2258,Z3722⟩,⟨Z650,(R (R Z1496 u95 95) u125 125),Z2604,Z3895⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u57 Z2969 57),Z3981⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4135,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1120 82),(R u98 Z2145 98),Z3536⟩,⟨Z478,Z1349,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3799⟩,⟨Z735,(R u32 Z1515 32),Z2682,Z3917⟩,⟨Z941,(R Z1874 u45 45),(R (R Z3094 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨Z300,Z4161,Z300,Z300⟩,(R u32 Z1187 32),(R Z2193 u59 59),Z3591⟩,⟨Z532,(R u32 Z1399 32),(R u110 Z2375 110),Z3832⟩,⟨Z786,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2753,Z3939⟩,⟨(R u18 Z986 18),(R u98 Z1937 98),(R u110 Z3222 110),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1046,(R u56 Z2017 56),Z3399⟩,⟨Z377,(R u57 Z1254 57),Z2235,Z3651⟩,⟨Z613,Z1455,Z2511,Z3874⟩,⟨(R u18 (R u1 Z836 1) 18),Z1777,(R u56 Z2878 56),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z176,Z4109,Z176,Z176⟩,(R u18 Z1083 18),(R u57 Z2067 57),Z3475⟩,⟨Z429,(R u82 Z1319 82),Z2265,Z3761⟩,⟨(R u109 Z654 109),Z1500,(R (R Z2620 u55 55) u59 59),Z3899⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),Z2991,Z3985⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4141,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,(R u98 Z2157 98),Z3542⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),(R u110 (R u109 Z2359 109) 110),Z3805⟩,⟨(R Z748 u31 31),Z1533,(R Z2699 u120 120),Z3921⟩,⟨Z952,(R u109 Z1887 109),(R (R Z3118 u123 123) u128 128),Z4014⟩⟩,⟨⟨Z310,(R u56 Z1192 56),Z2200,Z3602⟩,⟨Z546,(R u32 Z1407 32),(R u63 Z2392 63),Z3839⟩,⟨(R u32 Z791 32),(R u34 (R u1 Z1666 1) 34),(R u56 Z2767 56),Z3943⟩,⟨(R u82 Z1000 82),(R u110 (R u98 Z1949 98) 110),Z3318,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1057,(R u56 Z2028 56),Z3447⟩,⟨Z400,Z1267,Z2242,Z3670⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3879⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z194,Z4116,Z194,Z194⟩,(R u18 Z1094 18),Z2094,Z3493⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),Z2269,Z3765⟩,⟨Z679,(R u32 Z1504 32),(R u56 Z2652 56),Z3904⟩,⟨Z924,(R u98 Z1836 98),(R Z3016 u121 121),Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4149,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2170,Z3560⟩,⟨Z519,(R Z1388 u95 95),(R u110 (R u109 Z2364 109) 110),Z3817⟩,⟨Z778,Z1545,Z2719,Z3926⟩,⟨Z966,(R u109 Z1898 109),(R (R Z3122 u123 123) u128 128),Z4018⟩⟩,⟨⟨Z317,Z1211,(R Z2218 u111 111),Z3616⟩,⟨Z558,Z1418,Z2435,Z3848⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R Z2802 u120 120),Z3949⟩,⟨(R u82 Z1011 82),Z1971,Z3325,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4049,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,(R u119 Z1987 119),Z3335⟩,⟨Z329,Z1236,Z2224,Z3632⟩,⟨Z572,Z1430,(R (R Z2459 u46 46) u64 64),Z3860⟩,⟨Z816,(R u98 Z1742 98),(R u127 (R u119 Z2849 119) 127),Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1069,Z2042,Z3462⟩,⟨Z406,(R u18 Z1290 18),Z2255,Z3703⟩,⟨Z630,Z1490,(R u98 (R u82 Z2586 82) 98),Z3884⟩,⟨(R u82 Z901 82),Z1799,Z2965,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4123,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R u34 Z2119 34),Z3517⟩,⟨(R u65 Z452 65),Z1341,(R u110 (R u109 Z2309 109) 110),Z3787⟩,⟨Z725,(R u32 Z1512 32),(R u56 Z2665 56),Z3912⟩,⟨Z937,(R u98 Z1841 98),Z3091,Z4003⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,Z1182,Z2181,Z3579⟩,⟨Z529,(R (R Z1393 u95 95) u123 123),(R u110 Z2370 110),Z3829⟩,⟨(R u32 Z783 32),(R u32 Z1620 32),Z2736,Z3934⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R (R (R Z3200 u46 46) u61 61) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R Z2006 u111 111),Z3385⟩,⟨Z336,Z1247,Z2230,Z3641⟩,⟨Z596,Z1447,(R u110 Z2474 110),Z3866⟩,⟨(R (R Z826 u79 79) u96 96),Z1763,(R u56 Z2871 56),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z172,Z4106,Z172,Z172⟩,(R u18 Z1077 18),Z2055,Z3467⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2259,Z3756⟩,⟨(R u109 Z651 109),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3896⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R u57 Z2971 57),Z3982⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4136,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1126,(R u110 (R u98 Z2148 98) 110),Z3538⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),(R u110 (R u109 Z2356 109) 110),Z3800⟩,⟨Z737,(R u32 Z1516 32),Z2693,Z3918⟩,⟨Z948,(R Z1877 u45 45),(R (R Z3096 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z306,Z4167,Z306,Z306⟩,(R u56 Z1189 56),(R Z2195 u59 59),Z3594⟩,⟨Z536,(R u32 Z1400 32),(R u110 Z2381 110),Z3833⟩,⟨(R u32 Z787 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u56 Z2755 56),(R Z3940 u79 79)⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),(R (R Z3225 u125 125) u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4063,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1048,(R u56 Z2019 56),Z3408⟩,⟨Z378,Z1256,Z2236,Z3661⟩,⟨Z615,Z1464,(R (R Z2538 u97 97) u121 121),Z3875⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,(R u18 Z1087 18),(R u57 Z2080 57),Z3488⟩,⟨(R u65 Z434 65),(R u82 Z1322 82),Z2266,Z3762⟩,⟨(R u109 Z663 109),(R u32 Z1501 32),(R u119 Z2627 119),Z3900⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z3003,Z3986⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,(R u110 (R u98 Z2160 98) 110),Z3543⟩,⟨(R Z510 u66 66),Z1369,(R u110 (R u109 Z2361 109) 110),Z3806⟩,⟨(R Z749 u31 31),Z1534,Z2700,Z3922⟩,⟨Z960,Z1888,(R (R Z3119 u123 123) u128 128),Z4015⟩⟩,⟨⟨Z314,(R u56 (R u32 Z1197 32) 56),Z2205,Z3613⟩,⟨Z547,(R u32 Z1411 32),(R u63 Z2399 63),Z3840⟩,⟨Z792,(R u34 (R u1 Z1668 1) 34),(R u56 Z2768 56),Z3944⟩,⟨(R u82 Z1007 82),Z1958,Z3319,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1058,(R u56 Z2031 56),Z3451⟩,⟨Z401,Z1273,Z2250,Z3680⟩,⟨Z619,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4117,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1103 82),(R u109 Z2097 109),Z3495⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),Z2270,Z3773⟩,⟨(R Z693 u46 46),Z1506,(R u56 Z2653 56),Z3906⟩,⟨Z926,(R u98 Z1837 98),Z3071,Z3995⟩⟩,⟨⟨⟨Z244,Z4150,Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),Z2171,Z3572⟩,⟨Z522,(R (R Z1389 u95 95) u123 123),(R u110 (R u109 Z2365 109) 110),Z3823⟩,⟨Z779,Z1546,(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨Z970,(R Z1901 u97 97),Z3177,Z4020⟩⟩,⟨⟨Z318,Z1214,(R (R Z2219 u111 111) u123 123),Z3617⟩,⟨(R Z559 u79 79),Z1423,Z2440,Z3849⟩,⟨(R u32 Z796 32),(R u98 Z1735 98),(R Z2805 u120 120),Z3950⟩,⟨(R u82 Z1012 82),(R Z1979 u55 55),Z3327,Z4043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
