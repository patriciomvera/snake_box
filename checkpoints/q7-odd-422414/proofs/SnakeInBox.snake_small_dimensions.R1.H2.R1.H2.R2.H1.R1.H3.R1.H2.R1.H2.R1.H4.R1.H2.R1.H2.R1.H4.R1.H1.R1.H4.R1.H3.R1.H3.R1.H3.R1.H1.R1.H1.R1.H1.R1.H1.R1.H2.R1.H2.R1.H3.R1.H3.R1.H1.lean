import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 12483035194) (lf 548875) (lf 548875)) (lf 7315234859) (lf 1080978823225868432) (lf 2048222)) (node (lf 3154239495) (lf 16443220149) (lf 136903762043081) (lf 3309885)) (node (lf 963870386017198226) (lf 1548465) (lf 1612345298024710182) (lf 3539315)) (node (lf 352291) (lf 129206509478091) (lf 62129722695761) (lf 102265050841116))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 792729753094504590) (lf 5704933397) (lf 3449251)) (node (lf 114910844690577) (lf 12282306713) (lf 190221686226970) (lf 3490127)) (node (lf 221203) (lf 1745101) (lf 108807456308923179341512744) (lf 3441021)) (node (lf 1876149) (lf 15906513101) (lf 7852417075) (lf 12482723875))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 11879653521) (lf 48934106587207) (lf 3408159)) (node (lf 10403111059) (lf 1414163272302936090) (lf 139103053652125) (lf 3375457)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 1630361895557480490) (lf 9664225296)) (node (lf 8486285992611741450374) (lf 122609573945547) (lf 1135043461982748852) (lf 16643981347))) (node (node (node (lf 13624500363) (lf 16643981413) (lf 13624500363) (lf 13624500363)) (lf 102816485367955) (lf 999917328870719638) (lf 3457327)) (node (lf 1677910035) (lf 68723570860085) (lf 128658163130530) (lf 3441003)) (node (lf 2214830097) (lf 7047159881) (lf 68726792478797) (lf 102264782405656)) (node (lf 32438747488267) (lf 62128917192783) (lf 2072701) (lf 138550143057966)))) (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 5704933395) (lf 8658034801)) (node (lf 96216999387275) (lf 170427993702438) (lf 136903761928345) (lf 3195205)) (node (lf 10330573015638421454856) (lf 12617908384) (lf 1044962122311188646) (lf 3342709)) (node (lf 1400995) (lf 1679437) (lf 13577380161132188991536) (lf 10469769244))) (node (node (node (lf 10134610055) (lf 13825253454) (lf 10134610055) (lf 10134610055)) (lf 96218677297294) (lf 7852433429) (lf 3383707)) (node (lf 1204243) (lf 2039989) (lf 6510321741) (lf 3408215)) (node (lf 3959644179) (lf 1630279) (lf 132506789404841) (lf 3408255)) (node (lf 56628540153895) (lf 15906480269) (lf 203417436438578) (lf 13825761358))) (node (node (node (lf 5033385995) (lf 1876064) (lf 5033385995) (lf 5033385995)) (lf 1080961229026295952) (lf 1540279456911474710) (lf 3522847)) (node (lf 14161240211) (lf 103916399583387) (lf 53332555800657) (lf 3539297)) (node (lf 8117414155484147122316) (lf 127008023044231) (lf 138004481728715) (lf 9664503824)) (node (lf 7046766631) (lf 122609439695047) (lf 66528306077785) (lf 100067235512366))) (node (node (node (lf 112710479126669) (lf 128658296356966) (lf 112710479126669) (lf 112710479126669)) (lf 1482805) (lf 53332287348809) (lf 3359031)) (node (lf 47832447000599) (lf 68723570745373) (lf 893029) (lf 3178861)) (node (lf 6509830161) (lf 15638012103) (lf 110016382146554406048989228) (lf 10201333784)) (node (lf 90067113590792198824411146) (lf 53331750395921) (lf 14020102025498824769596) (lf 117659958689846)))) (node (node (node (node (lf 89070240874630) (lf 13825065027) (lf 89070240874630) (lf 89070240874630)) (lf 1360113478899417126) (lf 118211795902611) (lf 3187075)) (node (lf 113811198713999) (lf 12282290327) (lf 1117012018962432152) (lf 3342661)) (node (lf 14563942553) (lf 811075) (lf 66528037642343) (lf 3424633)) (node (lf 827433) (lf 6241787981) (lf 132507057856689) (lf 128653330300956))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 62125695688745) (lf 14295916693) (lf 3178773)) (node (lf 1812127763) (lf 2039961) (lf 8389369933) (lf 3211609)) (node (lf 102265051635858) (lf 56630687948871) (lf 8855486620552901755048) (lf 3539327)) (node (lf 56628540137479) (lf 44535523139599) (lf 8121131093) (lf 1876003))) (node (node (node (lf 10403029131) (lf 16643981408) (lf 10403029131) (lf 10403029131)) (lf 3959857203) (lf 119311441748167) (lf 3211559)) (node (lf 10182981059645553156114) (lf 846779546229620890) (lf 12987084341976316444752) (lf 3424615)) (node (lf 2214780943) (lf 1646665) (lf 1126029664987136170) (lf 131951059927056)) (node (lf 1384615) (lf 999913480378728590) (lf 1693423836756508760) (lf 117659421818926))) (node (node (node (lf 1140973579) (lf 131957099724906) (lf 1140973579) (lf 1140973579)) (lf 7852236853) (lf 66526963769429) (lf 3506487)) (node (lf 5838659591) (lf 16980091067) (lf 1941733) (lf 3285391)) (node (lf 53328528744465) (lf 15638143177) (lf 132507057873101) (lf 128653061865496)) (node (lf 129205167055019) (lf 62128917192721) (lf 139105067180221) (lf 126456051843126)))) (node (node (node (node (lf 1543626759) (lf 1876035) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 1744981) (lf 3293443)) (node (lf 927820697673220230) (lf 16711606453) (lf 6241738779) (lf 3162443)) (node (lf 3959660571) (lf 11953940565911115726914) (lf 66527500754985) (lf 3219847)) (node (lf 1384611) (lf 14832738507) (lf 132506990739632) (lf 11677319203))) (node (node (node (lf 92918464454791) (lf 14362124374) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 16443482325) (lf 3424537)) (node (lf 5570453523) (lf 33539064487963) (lf 68725987057741) (lf 3473755)) (node (lf 51131384569883) (lf 98531217785703672605851654) (lf 59930565173323) (lf 10939924496)) (node (lf 127005875314855) (lf 1504246261309063182) (lf 112434676557187076642734132) (lf 15704342563))) (node (node (node (lf 11476787339) (lf 15704342629) (lf 11476787339) (lf 11476787339)) (lf 3691405331) (lf 999917878962176198) (lf 3309867)) (node (lf 117108525703317) (lf 9224218816401005428890) (lf 1859683) (lf 3211625)) (node (lf 157232310435854) (lf 4899528713) (lf 1941613) (lf 10200834072)) (node (lf 1908905) (lf 53331750412365) (lf 16980599019) (lf 126455514972206))) (node (node (node (lf 5301739535) (lf 138554572243056) (lf 5301739535) (lf 5301739535)) (lf 16443154611) (lf 66526963769369) (lf 3473723)) (node (lf 118207768879239) (lf 12685058205) (lf 56631493189671) (lf 3506545)) (node (lf 10805780625) (lf 7181295691) (lf 1080994218402152652) (lf 10469269532)) (node (lf 1053937981793255562) (lf 132505178595529) (lf 1139548160517701820) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12483076154) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 1728595) (lf 8658067577)) (node (lf 5301723143) (lf 16443154581) (lf 119311441666201) (lf 3350935)) (node (lf 963870386017198214) (lf 1548449) (lf 128108608413863) (lf 3178869)) (node (lf 417827) (lf 129206509461643) (lf 62129722695729) (lf 10469531676))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 96768768688294) (lf 6241853525) (lf 3482023)) (node (lf 7674566190327676371080) (lf 16711606441) (lf 190221015138330) (lf 3539279)) (node (lf 3959644171) (lf 1876173) (lf 108807751488355205353373736) (lf 3539325)) (node (lf 125356406538402) (lf 14027432077) (lf 6644457523) (lf 12483584058))) (node (node (node (lf 2885804043) (lf 136353804124246) (lf 2885804043) (lf 2885804043)) (lf 16174686377) (lf 48934106587159) (lf 3440927)) (node (lf 12013723795) (lf 1414162721943142426) (lf 121510263619740) (lf 3440993)) (node (lf 8117288054694580748428) (lf 127008023109831) (lf 130307900334283) (lf 113259361976336)) (node (lf 8486322021408760414342) (lf 114912858300559) (lf 1117027413064843444) (lf 16644333688))) (node (node (node (lf 15944059559947) (lf 16644874360) (lf 15944059559947) (lf 15944059559947)) (lf 102816619585683) (lf 1777753) (lf 3522863)) (node (lf 1677910023) (lf 33539064438813) (lf 1876069) (lf 3457387)) (node (lf 6509830173) (lf 7047028745) (lf 68726792478765) (lf 10201096216)) (node (lf 58827831894059) (lf 53331750412305) (lf 68727329366109) (lf 102266795671606)))) (node (node (node (node (lf 1204363) (lf 131953878499386) (lf 1204363) (lf 1204363)) (lf 26941189349391) (lf 712787) (lf 8658034785)) (node (lf 113809185431691) (lf 170427993702422) (lf 1117012018962530504) (lf 3227973)) (node (lf 10805780631) (lf 581699) (lf 127558852591782) (lf 3252619)) (node (lf 1466531) (lf 5436448843) (lf 13577380161132188794928) (lf 10469810204))) (node (node (node (lf 11208351879) (lf 15369617486) (lf 11208351879) (lf 11208351879)) (lf 1450033) (lf 14564368595) (lf 3211529)) (node (lf 1812111379) (lf 16711590041) (lf 8389402717) (lf 3424599)) (node (lf 102814874558611) (lf 47834058006599) (lf 136904835915945) (lf 3441023)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 203416228479026) (lf 14362632278))) (node (node (node (lf 5033517067) (lf 15435874400) (lf 5033517067) (lf 5033517067)) (lf 1466419) (lf 1540279456911376406) (lf 3178789)) (node (lf 14161436819) (lf 138001394393259) (lf 53332555800609) (lf 3309923)) (node (lf 8117414157133615890572) (lf 963883583378350214) (lf 138004481728683) (lf 15369109520)) (node (lf 3288670217) (lf 122609439662223) (lf 13872528070710125199448) (lf 102266258800686))) (node (node (node (lf 112159850864778) (lf 131956831289446) (lf 112159850864778) (lf 112159850864778)) (lf 4094074931) (lf 66526963769431) (lf 3408183)) (node (lf 3691175955) (lf 11658900734476825231388) (lf 958565) (lf 3244397)) (node (lf 18143888220177) (lf 13490512009) (lf 110016824868412175078228012) (lf 10201374744)) (node (lf 90068884478223274941366282) (lf 62127843418129) (lf 14020102025498287898684) (lf 12214599734)))) (node (node (node (node (lf 1006706695) (lf 14362001475) (lf 1006706695) (lf 1006706695)) (lf 1360113478899417102) (lf 14363033811) (lf 3195139)) (node (lf 113811198697611) (lf 100617260679318) (lf 1117012018828214424) (lf 3162439)) (node (lf 1269787) (lf 630857) (lf 62129454243913) (lf 3449251)) (node (lf 827437) (lf 7315529805) (lf 132507057660081) (lf 131951865233436))) (node (node (node (lf 13356032135) (lf 136353267253326) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 14832836821) (lf 3277077)) (node (lf 3422740499) (lf 16711491737) (lf 8389369885) (lf 3359067)) (node (lf 102265051635850) (lf 47834057990151) (lf 9150634525732254580904) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 43435743043599) (lf 8121131061) (lf 1335397))) (node (node (node (lf 11476770955) (lf 16912449632) (lf 11476770955) (lf 11476770955)) (lf 3557187603) (lf 119311441748119) (lf 3309863)) (node (lf 86321931657363) (lf 1126003273486450858) (lf 12987084341976316444704) (lf 3457383)) (node (lf 1812127759) (lf 5436416071) (lf 1062978719843958954) (lf 136349106503696)) (node (lf 15637749927) (lf 999913480378695822) (lf 136905641238745) (lf 11677728814))) (node (node (node (lf 1140973575) (lf 136355146301546) (lf 1140973575) (lf 1140973575)) (lf 1482931) (lf 53332287332377) (lf 3522871)) (node (lf 5838921751) (lf 103916399665309) (lf 2007269) (lf 3375473)) (node (lf 88521223381137) (lf 1663051) (lf 139104127639757) (lf 131951596797976)) (node (lf 129205167022219) (lf 101553901283135817486237712) (lf 1139548161054703836) (lf 128655075131446)))) (node (node (node (node (lf 2617368583) (lf 15435874371) (lf 2617368583) (lf 2617368583)) (lf 97318524510351) (lf 5973385299) (lf 3326211)) (node (lf 1187857) (lf 1499305) (lf 5570650139) (lf 3342667)) (node (lf 237595) (lf 1679561) (lf 57731273269289) (lf 3375485)) (node (lf 1482915) (lf 15906480331) (lf 132506990543024) (lf 11678277678))) (node (node (node (lf 110510650499207) (lf 15369683030) (lf 110510650499207) (lf 110510650499207)) (lf 11879702673) (lf 16443416725) (lf 3490073)) (node (lf 10403094675) (lf 32439015923739) (lf 53332555702301) (lf 3490139)) (node (lf 121506840682651) (lf 98531217821732469624815622) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 139104933028053) (lf 15704809578))) (node (node (node (lf 13624270987) (lf 15705350250) (lf 13624270987) (lf 13624270987)) (lf 3959840787) (lf 999917878962176150) (lf 3326251)) (node (lf 117110136348821) (lf 1126002723126591642) (lf 7181492323) (lf 3309929)) (node (lf 157231907782670) (lf 5973352521) (lf 68727060930667) (lf 10939990040)) (node (lf 1400875) (lf 62127843434573) (lf 16980598971) (lf 128654538260526))) (node (node (node (lf 43433863553039) (lf 138555109113976) (lf 43433863553039) (lf 43433863553039)) (lf 1548469) (lf 103972048106303450790821912) (lf 3506491)) (node (lf 118209782161559) (lf 16980091061) (lf 1612345848116297798) (lf 3391859)) (node (lf 88521156264080) (lf 5302214667) (lf 1135037413930598604) (lf 10940022812)) (node (lf 1053944578863022218) (lf 114912858284177) (lf 1139544861982818492) (lf 12482797626))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 7315267629) (lf 5839167571) (lf 8658067569)) (node (lf 5301985295) (lf 1499191) (lf 136903762043033) (lf 3547567)) (node (lf 1253401) (lf 12685025441) (lf 127558852821190) (lf 3277173)) (node (lf 811043) (lf 113263389532298) (lf 62129454063665) (lf 113260167282716))) (node (node (node (lf 11208302727) (lf 117661569302606) (lf 11208302727) (lf 11208302727)) (lf 96768768688270) (lf 7852466261) (lf 3514795)) (node (lf 7674638247921714299016) (lf 16711606425) (lf 1810525) (lf 3244369)) (node (lf 221195) (lf 1876181) (lf 136905372803303) (lf 3359103)) (node (lf 1368103) (lf 15906611405) (lf 203417436569682) (lf 1335363))) (node (node (node (lf 5033287691) (lf 138552827412566) (lf 5033287691) (lf 5033287691)) (lf 132503030800529) (lf 48934106488855) (lf 3473695)) (node (lf 14161207443) (lf 103916399648923) (lf 14967038159) (lf 3490145)) (node (lf 8117414157133615939732) (lf 118211393151111) (lf 130307900334251) (lf 117657408552976)) (node (lf 8486322024707295297670) (lf 114912858267791) (lf 1135041811574325428) (lf 16912449571))) (node (node (node (lf 24740957921293) (lf 16912449637) (lf 24740957921293) (lf 24740957921293)) (lf 837769598330101922) (lf 53332287348821) (lf 3162419)) (node (lf 3691192343) (lf 68723570860077) (lf 827491) (lf 3506539)) (node (lf 2214797329) (lf 14027399367) (lf 68727060930637) (lf 113259898847256)) (node (lf 58827026554891) (lf 62127843434513) (lf 14020102025498824900700) (lf 12214362166)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 26941189316623) (lf 5839151123) (lf 8657969249)) (node (lf 96216999387271) (lf 170427993604118) (lf 977398781112287384) (lf 3260741)) (node (lf 119307280490633) (lf 614467) (lf 127008761233574) (lf 3375481)) (node (lf 1859747) (lf 6241755211) (lf 13577380161131920359472) (lf 15369207836))) (node (node (node (lf 13355835527) (lf 126457662455886) (lf 13355835527) (lf 13355835527)) (lf 26941189365777) (lf 14832804051) (lf 3457291)) (node (lf 3422724115) (lf 1384601) (lf 6510321693) (lf 3490135)) (node (lf 102814874558603) (lf 56630151028807) (lf 136905372803273) (lf 3473791)) (node (lf 56628540203047) (lf 1695823) (lf 2007157) (lf 786467))) (node (node (node (lf 80396297311661228071944203) (lf 15704342624) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 32439284441139) (lf 1540278906820018198) (lf 3309861)) (node (lf 7748434236364146507923) (lf 138001260109995) (lf 53332555735073) (lf 3342691)) (node (lf 2214813719) (lf 1035941177416278150) (lf 138004481532075) (lf 126453501706256)) (node (lf 7046832169) (lf 999913480378728646) (lf 1693423836756607080) (lf 11677491246))) (node (node (node (lf 112160656171146) (lf 136354877866086) (lf 112160656171146) (lf 112160656171146)) (lf 3557187605) (lf 53332287348761) (lf 3424567)) (node (lf 5838659603) (lf 12685107381) (lf 1876195) (lf 3309933)) (node (lf 53328528777241) (lf 14564335817) (lf 110016824881924623227781164) (lf 15369175064)) (node (lf 90068884532266470469812234) (lf 62128917192777) (lf 139105067245805) (lf 12214640694)))) (node (node (node (node (lf 2617319431) (lf 786499) (lf 2617319431) (lf 2617319431)) (lf 1360113478899384334) (lf 14228807826) (lf 3227907)) (node (lf 113811198697607) (lf 1499317) (lf 6241804363) (lf 3211591)) (node (lf 1946378259) (lf 827465) (lf 62129454243881) (lf 3506553)) (node (lf 827445) (lf 7315628109) (lf 132506789224625) (lf 136349911810076))) (node (node (node (lf 40133852274697) (lf 138552290541646) (lf 40133852274697) (lf 40133852274697)) (lf 11879702697) (lf 16443449557) (lf 3211543)) (node (lf 5570224147) (lf 1116992775226982552) (lf 68725987057749) (lf 3391835)) (node (lf 102264984453258) (lf 56630151012359) (lf 9150666052578913616040) (lf 85771570872336)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 8389566549) (lf 15435874339))) (node (node (node (lf 13624254603) (lf 15435874405) (lf 13624254603) (lf 13624254603)) (lf 32439284424723) (lf 119311441649815) (lf 3162411)) (node (lf 99516071190675) (lf 1126003273486450842) (lf 12987084341976316379168) (lf 3539303)) (node (lf 157232310468630) (lf 5973286983) (lf 1126029664986939562) (lf 138548129792016)) (node (lf 1450153) (lf 999912930287337614) (lf 16712114393) (lf 11677769774))) (node (node (node (lf 43431850270727) (lf 138554169589866) (lf 43431850270727) (lf 43431850270727)) (lf 12685058227) (lf 66526963769417) (lf 3359035)) (node (lf 84023517546404981246148614) (lf 139100906021045) (lf 1892455) (lf 3457393)) (node (lf 10805813401) (lf 5302231115) (lf 139104396091597) (lf 136349643374616)) (node (lf 837765199679471754) (lf 132505178595533) (lf 1139548161054703804) (lf 131953610063926)))) (node (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 97318524477583) (lf 6241820755) (lf 3350935)) (node (lf 114909770817679) (lf 1499289) (lf 190221686292554) (lf 3359055)) (node (lf 3959660571) (lf 1745097) (lf 66528037642313) (lf 3391869)) (node (lf 1482921) (lf 13758980237) (lf 132506722107568) (lf 12214255651))) (node (node (node (lf 900812294652502150) (lf 126458199326806) (lf 900812294652502150) (lf 900812294652502150)) (lf 16174686383) (lf 9003002018649834406036) (lf 3522841)) (node (lf 12013707411) (lf 1414163272303001642) (lf 68725987057693) (lf 3539291)) (node (lf 86322065875085) (lf 118211393167559) (lf 1630362445917470762) (lf 100065222246416)) (node (lf 127005338427527) (lf 1504245711217672206) (lf 139104933028021) (lf 16107044899))) (node (node (node (lf 11476885643) (lf 16107044965) (lf 11476885643) (lf 11476885643)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3408175)) (node (lf 954862087250813074) (lf 1548349) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 1318945) (lf 7047094345) (lf 62129722712141) (lf 95667712540696)) (node (lf 32438747504683) (lf 53331750412361) (lf 16846250171) (lf 131953073193006))) (node (node (lf 3154239499) (lf 1482901) (lf 136903762043093) (lf 3522875)) (node (lf 118209782145171) (lf 16980091037) (lf 1612345848116297766) (lf 3424627)) (node (lf 1335331) (lf 7181262859) (lf 1135039063399366860) (lf 95667980976156)) (node (lf 3288703019) (lf 132505178595473) (lf 3129472) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 696403) (lf 8658067553)) (node (lf 81605370723237347941498886) (lf 30239992635415) (lf 136903762026649) (lf 3178821)) (node (lf 10330573015638421454868) (lf 1450145) (lf 127558852821158) (lf 3309941)) (node (lf 1368227) (lf 128656552321162) (lf 13577380161132188991568) (lf 117658213859356))) (node (node (node (lf 13355786375) (lf 13825212494) (lf 13355786375) (lf 13355786375)) (lf 96768768655502) (lf 6241820693) (lf 3547567)) (node (lf 7674638256168252850312) (lf 1482905) (lf 6510321749) (lf 3359063)) (node (lf 483355) (lf 125358554317000) (lf 132506789404873) (lf 3383707)) (node (lf 30239724216359) (lf 14832738445) (lf 203417436569650) (lf 13825064995))) (node (node (node (lf 2885902347) (lf 827488) (lf 2885902347) (lf 2885902347)) (lf 16174686353) (lf 1540279456911474758) (lf 3490079)) (node (lf 12013756563) (lf 138001394393267) (lf 14967029966) (lf 3514795)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 138004616011947) (lf 9664462864)) (node (lf 3288670247) (lf 122609573945487) (lf 2039929) (lf 16912769148))) (node (node (node (lf 86321394720907) (lf 16913309820) (lf 86321394720907) (lf 86321394720907)) (lf 819754100241744018) (lf 66526426882133) (lf 3277107)) (node (lf 5838675991) (lf 68723570860061) (lf 860261) (lf 3539307)) (node (lf 6509830169) (lf 14564270279) (lf 68727060930605) (lf 117657945423896)) (node (lf 58827831861259) (lf 62128917192781) (lf 14020102025498824900668) (lf 113261912113206)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 25841409253391) (lf 679955) (lf 3162371)) (node (lf 113809185431687) (lf 1396146124410372118) (lf 1117012018962530456) (lf 3293509)) (node (lf 14563877013) (lf 680003) (lf 1908841) (lf 3408249)) (node (lf 434217) (lf 7315497035) (lf 132507057856721) (lf 126454307012636))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 26941189333009) (lf 16443416787) (lf 3244303)) (node (lf 5570207763) (lf 2039977) (lf 8389369941) (lf 3539287)) (node (lf 85772310036618) (lf 56630687899719) (lf 136905372803241) (lf 3506559)) (node (lf 56628003266567) (lf 44535523139655) (lf 8389599349) (lf 1335392))) (node (node (node (lf 9597722763) (lf 16107044960) (lf 9597722763) (lf 9597722763)) (lf 3691421747) (lf 122610110882003) (lf 3326245)) (node (lf 1220629) (lf 138001260044443) (lf 53332287299617) (lf 3408231)) (node (lf 2214813711) (lf 1035945575462789254) (lf 1126029664987136202) (lf 128652524994576)) (node (lf 11879653543) (lf 936862535504150670) (lf 1693423836756607064) (lf 113261375242286))) (node (node (node (lf 1171471) (lf 138553901154406) (lf 1171471) (lf 1171471)) (lf 7852171315) (lf 66526426882073) (lf 3473719)) (node (lf 3691175943) (lf 12685107357) (lf 1908965) (lf 3342701)) (node (lf 53328528777233) (lf 15638077641) (lf 139104396091627) (lf 126454038577176)) (node (lf 102816082649227) (lf 53331750363153) (lf 139105067180253) (lf 15369420854)))) (node (node (node (node (lf 4764803079) (lf 827459) (lf 4764803079) (lf 4764803079)) (lf 1360112928808026126) (lf 14363025554) (lf 3260675)) (node (lf 783705509597364358) (lf 12282405017) (lf 6241804315) (lf 3342663)) (node (lf 1946378251) (lf 827469) (lf 66527500755017) (lf 3187075)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 132506990739664) (lf 138548935098396))) (node (node (node (lf 9740205152083120300038) (lf 14362083414) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 97318524493969) (lf 14564368533) (lf 3375385)) (node (lf 5570256915) (lf 1531963) (lf 53332555767837) (lf 3440987)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 1925227) (lf 9663963152)) (node (lf 127005338443943) (lf 12322785372643846045710) (lf 8389566517) (lf 15436374118))) (node (node (node (lf 10403045515) (lf 15436914790) (lf 10403045515) (lf 10403045515)) (lf 3959873587) (lf 118211661586583) (lf 3244331)) (node (lf 99516339626131) (lf 1126003273486385306) (lf 12987084341976047943712) (lf 3178857)) (node (lf 157232310468622) (lf 7047028807) (lf 1126029114627145898) (lf 85772107743256)) (node (lf 15637815465) (lf 1712209) (lf 136905574121688) (lf 15369355310))) (node (node (node (lf 3154255887) (lf 136355548954736) (lf 3154255887) (lf 3154255887)) (lf 12148170901) (lf 53332287234073) (lf 3391803)) (node (lf 118207768879251) (lf 139100906021021) (lf 57731273482311) (lf 3482023)) (node (lf 10805813393) (lf 7181279307) (lf 1135039063399416036) (lf 138548666662936)) (node (lf 1053944579064422562) (lf 114912858316945) (lf 1139548161054572732) (lf 136351656640566)))) (node (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 96218744414351) (lf 7852433491) (lf 3416479)) (node (lf 114910844559501) (lf 2039991) (lf 190221686292506) (lf 3457359)) (node (lf 3959644179) (lf 1876169) (lf 66528037642281) (lf 3416479)) (node (lf 1876137) (lf 14832771277) (lf 7852548179) (lf 12215148598))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 1761367) (lf 3359007)) (node (lf 14161191059) (lf 1414163272303001626) (lf 139103053717661) (lf 3318163)) (node (lf 121506572230797) (lf 127007486189767) (lf 1630362445917274154) (lf 102264245534736)) (node (lf 6715398561535624495238) (lf 114912858300615) (lf 139104664330421) (lf 16107462768))) (node (node (node (lf 13624369291) (lf 16108003440) (lf 13624369291) (lf 13624369291)) (lf 102816619602099) (lf 999917878962077846) (lf 3440943)) (node (lf 1237015) (lf 33539064504349) (lf 126459139874978) (lf 3391851)) (node (lf 2214830105) (lf 5436416009) (lf 62129722712109) (lf 100065759117336)) (node (lf 58827026571307) (lf 62127843434569) (lf 138555311341754) (lf 136351119769646))) (node (node (lf 5301723147) (lf 2007221) (lf 119311441764505) (lf 3178813)) (node (lf 819738705199775878) (lf 139100905971869) (lf 1612345848116068390) (lf 3506547)) (node (lf 319523) (lf 99740291179273090748661770) (lf 1974385) (lf 100066027552796)) (node (lf 4094009387) (lf 941365585509941392) (lf 2056415) (lf 117660227125306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9a43ec3e10769 0xd941e8487f86da 0x1c9c31f488187aa 0x220e389865e8c7f) (w 0x2216425851110a1 0x1dca443c4790edd 0x222643b884f08f2 0xf42445c12702a9)) (q (w 0x221c425488d87ee 0x44c16a488790da 0x22463898710911f 0xc9a449c1271001) (w 0x1c4c36148958906 0x135c44cc711112f 0x14442e5489b8b9e 0x227e31f86c0913b))) (q (q (w 0x1c942fe48a182b2 0x1c9c38648a38c52 0x229e39386c0914b 0x1b04454c7270e49) (w 0x135c456c5fd1157 0x19d63938674915f 0x22c643583f10e99 0x1404459c6230da5)) (q (w 0x22a6454870c916b 0x229433448b78bfa 0x22960e985348cd3 0x21fa45cc02907a5) (w 0x22f61e988bb872e 0x22fe39287270de5 0xc9a460c5fd0b1a 0x19221fdc3f707f6)))) (q (q (q (w 0x1c2c37548c38c4e 0x15ae18c856b0d16 0x842462c1f10451 0x12b43c948c7835a) (w 0x232e39785fc9193 0x23362fe86270e61 0x1bdc32246498c92 0x3cc44548cf8cc2)) (q (w 0x234e093815691a3 0x84a45ec8bd07a9 0x1c5c33248d583c6 0x8c428f85888ccb) (w 0xd341fa832691af 0xb7444748d986ca 0x59c0728158911f 0x22ee21588ba91b7))) (q (q (w 0x153a46ec1bb0a0d 0xbbc40748df8ade 0x238e15381a291c3 0x1132470c2fd11c1) (w 0x1eac00848e58816 0x23a636386c491cf 0x1cb434fc6f70d3d 0x1a8636386a091d7)) (q (w 0x1352476c6210cd9 0x1c9c35948ef913e 0x19ea479c6c111e3 0x1c7c33b48f58c4a) (w 0x1aea47cc64111ef 0x1f1c00848f591ea 0x23f63d7801091f7 0x1a423d1c7a30021))))) (q (q (q (q (w 0x23fe32783190c3a 0x17f2480c3430799 0x2334339472b8e56 0x238e15688e2919b) (w 0x198244ac47f1129 0x2c09849038c46 0x19a414641318266 0x241631286708267)) (q (w 0x17ca483c647051a 0x1aaa484c4f109e6 0x2436321890b8e26 0x1c9c353490f8896) (w 0x190a488c70d0d4f 0x1e7c008491391da 0x245637b872c8f3f 0x85448bc5fd0cc2))) (q (q (w 0x198e31386629233 0x1fda48dc1bb0525 0x24763f587e908d6 0x1c7248fc6a70d81) (w 0x189432349218e3e 0xbb411a81a28c4b 0x1ffc41d87ab0fa2 0x219c3e388e29247)) (q (w 0x68a493c2f1124b 0x68a3e3c8670f8e 0xc623d5c83b0f56 0x62c16949298d0e) (w 0x13cc2fa492b8312 0x24ac471892d89e2 0xab43e3892b8bb6 0x1874327492f854e)))) (q (q (q (w 0x1bec2d4461d832e 0x176c300461f8c3e 0x24c617882d48c9f 0x24ce16a805d05a5) (w 0x24d617885db05ad 0x19aa49bc1f10445 0x95c15f493991ee 0x1b04393869c9277)) (q (w 0x24f638f86b48d3b 0x140249fc33d07a5 0x102c24f49418b46 0x251634f86449287) (w 0x251e42085251079 0x2526303860310a1 0x252e304860d10a1 0x25363f5860b0fed))) (q (q (w 0x1ebe3d788490345 0x562336c8830cd9 0x198633086230c8a 0xf4c1e6805b012d) (w 0x243e48781589107 0x424a7c1bb0451 0x1ea400849518f36 0x254e26d884c8f53)) (q (w 0x21b24aac11b0f11 0x8524abc84b0c16 0x23642ce49598cc2 0x11fc208845a91b3) (w 0x7060c381c092b7 0x166c2cc836f0a65 0x6d411a822692bb 0x1cbe363872e836b)))))) (q (q (q (q (q (w 0x19240ac46478c8e 0x213c305887692bf 0xdc42ce49619296 0x188c37a436d86da) (w 0x1f4423587de8deb 0x1e24259885292c7 0xc74190840092cb 0x259e1a383d28803)) (q (w 0x25a617381e30581 0xe1a37ec7130df9 0x15642cc496b872e 0x16641d0857a92db) (w 0x25be0cf81d90b3a 0x17a24b8c34507a5 0x1c342e849738b5e 0x17a4310872092eb))) (q (q (w 0xf5c1e946218e22 0x1c86278857a8e23 0x25de139827b05a9 0xa22387c9210e1d) (w 0x19b410b49798cda 0x25f638b860e92f7 0x25fe0cb80030c96 0x173a4c0c1df03ca)) (q (w 0x11e42e749838b62 0x1bee38f86fa930b 0x183e308860f0005 0xf4a308c365069d) (w 0x16bc2d449878062 0xa3433485d09313 0xf5430883d08cd3 0x262e38f865c8c23)))) (q (q (q (w 0x95c14546778cee 0x20340f187de931b 0x26461fc8326931f 0x1402313c6270cf9) (w 0x13b426f467d835a 0x12f42f244df831a 0x188e311866e9327 0x92c12b82db1001)) (q (w 0x17402f8556932b 0x16402d8556932f 0x266e44c85d09333 0x8a24cec56f0aa1) (w 0x95c400499f83b6 0x16b416e85f69343 0x26961f8858c9347 0x16aa4d3c56f0be5))) (q (q (w 0x10d42e149a984ae 0x12942d685f69357 0x1b8e37b86e2935b 0x26be2fc82810be5) (w 0x1b4a4d8c1cf0449 0x1c7c36f46238c46 0xaf24dac66b1367 0x69428449b78c4e)) (q (w 0x1b7e4c586de9373 0x17e24c5c5590b2d 0x6b44bc49bb8872 0x1a6638b869892f3) (w 0x17da4dec5af1069 0x156c2f549bf85e2 0x116c1b3834c9383 0x156c2c549c388c2))))) (q (q (q (q (w 0x1b4638986d0938b 0x17324e3c34307a9 0xcc23041338266 0x22ec22f49c9805e) (w 0x166c0eb85329177 0xd1423049cb8b2e 0x175c13f85c4939b 0x274623785ce939f)) (q (w 0x188c14649d38b5e 0x10b420a462389fe 0x175c0ec853093ab 0xa4c0e881c093af) (w 0x1d6e3ad80108383 0x17aa4ecc27b0611 0x1a1a314c6290e36 0x1a1e18c800312fa))) (q (q (w 0xad20ccc1990021 0x10524bec30903aa 0x118422f89db8856 0x23fc0cb49dd805a) (w 0x277e1f884d691ff 0x175a4f0c6c70df1 0x1dc39e49e383b2 0x1f824f3c7c913cb)) (q (w 0x227c26949e98bee 0x5524f6c15513d7 0x1c7c32049ef81ce 0x17f445485ce93e3) (w 0x134a4f9c5af1153 0x24f439449f5915a 0x27e62fe849d13ef 0x1a1a4fdc6070956)))) (q (q (q (w 0xb024fec37506f6 0x244c0ac49ff91f2 0xe942bd4a018516 0x150415d85aa8af7) (w 0x127431486b28577 0x1ace12185988c53 0xf2501c55b0a75 0x1672013c02706d6)) (q (w 0x247c26b436b8a4a 0x27c435a491f8896 0x49c250888b0d6b 0x1034202868693e3) (w 0x2816287859c880b 0x281e1bc811b0941 0x282613c828105a5 0x227e0ab889f09ad))) (q (q (w 0x1d5a505c11902a9 0x1182506c73302c2 0x1282507c4c50686 0x26c41144a118956) (w 0xf4c01588829363 0x17c02b83d09427 0x127c47984d2942b 0x17f43238156942f)) (q (w 0x1bfa50cc0850c8f 0x286e35d85a50d8e 0xdfc30d86830d35 0x15cc2a74a1d8006) (w 0x1b164f086c4943f 0xa2c482c9050d59 0x288616a87ca93c3 0x554511c9130515))))))) (q (q (q (q (q (q (w 0x1aac44b84d2944b 0x225e48681588d57 0xf842c34a278892 0x28ae25689f49453) (w 0x1d72516c3dd09ad 0x1cbc3564a2f82ce 0x28c6225872f8bfa 0x1df2519c7290bf9)) (q (w 0x12b43f08a3585ee 0x12ac4f48a378956 0x28e625589f493d3 0x1ca24f4c4a513d1) (w 0x17f438ec71d0e3e 0xc62394c5e50e3f 0x245436946918d22 0x144427d86d38bfa))) (q (q (w 0x163c2eb49158fba 0x1c9445384d09477 0x1ab636386ac914f 0x1cc251ec0f31461) (w 0x17f41618a3f8c4e 0x19ce34286729483 0x290e2fe828b0e62 0x291622c803108b5)) (q (w 0xf32523c3d70799 0xf52524c3d1005a 0x1c742f34a4b8052 0x19cc147471d8bfa) (w 0x29141a68458949b 0xf34524834e948b 0x22de45b889c949f 0x1cea528c1450ef9)))) (q (q (q (w 0x3cc0aa4a5382d2 0x22fe45f85fc94ab 0x13ea52bc15d0611 0x238c3ae4a598a22) (w 0x238e3eb879b02ce 0x14ac52dc1d10a0d 0x6e60dc850694bb 0xd2a345c68b0631)) (q (w 0xd2e28285070066 0x229628288a50a19 0x28ba52fc5250bad 0x1e6e3cd801101ee) (w 0x1172530c1270585 0xac43ae4a638652 0x1354533c16714cb 0x17f439287270d82))) (q (q (w 0x1282393c4ab0e4b 0x3ec2494a69824e 0xc62535c45908c2 0x8142b5468f8d1e) (w 0x14040e485228ad7 0x229c2fe41c989f6 0xee434e84d4914f 0x28d43e54a6d80f2)) (q (w 0x1cea51ac1270236 0x29c60b48a6f848e 0x17f235dc6c70d75 0x22dc3ee4a3f947e) (w 0x245648a87d8916f 0xe1245bc8b70fb1 0x29ce2a8854f00c2 0x1f8251fca3f057d))))) (q (q (q (q (w 0x22ac26a4a758be6 0x29de25588ab8bfa 0x27de2fe89f7093d 0x172a53cc2ef05a9) (w 0xd0c22c4a7b8a1e 0x29fe292859694fb 0x55a475c8eb0bf9 0x61c0df4a8180f2)) (q (w 0x7160c381c4837f 0x17122e1c4f30b85 0x63427045c589e6 0x99e0c5826689c3) (w 0x7da0fac18903e9 0x6240fd41f78312 0x7e60c481f883f7 0x17020e1c1870385))) (q (q (w 0x62c13245c189e6 0x15e6278857884cb 0x14d2298c4ef0a61 0x13c42be453589de) (w 0x15de27885768afb 0x2402299c4ef0a65 0x13cc4d54901898a 0x7ae0c081ea9357)) (q (w 0x148244ec6091139 0xc2c19d452189ce 0xdfe186837e8677 0x148a0f6c18103d9) (w 0x13ac2dc452389ce 0x9760c1825c8b73 0x15a22b6c4e90ad9 0x6040f4456989d2)))) (q (q (q (w 0x6ce0bf81b283d3 0xcda19cc30b0671 0x61426e43378616 0x256e07b895a89bb) (w 0x26124e6c4c51399 0x182446b49858c16 0x249e493892e91af 0x2872497c60d13bd)) (q (w 0x6044c049df861a 0x27f618689fc9303 0xa202c30f0809 0x186c00146198c32) (w 0x184e30980028c37 0xa30ac6150005 0x18b402640038c2e 0x185e3258196809b))) (q (q (w 0xc620cbc64d032d 0x1a3418c462d8d12 0x192e39885fc8633 0x18e22fec72d0bf9) (w 0x1bdc02646398e26 0x18ee363863a809b 0x1a4a31ec6850c79 0x1c5c32a464d8e2e)) (q (w 0x184e38c86128cab 0x1852316c7190c59 0x1c2c34546158e16 0xe37880028d0b) (w 0x186218cc6f10631 0x1afc34746198d7e 0x196e341865a8d13 0x4230dc6830c35)))))) (q (q (q (q (q (w 0x66c0084187830e 0x6360c680108337 0x420bec17d0021 0x62c00841898312) (w 0x1a0e3d280108317 0x42345c7b30021 0x1efc008468d8f6e 0x1a4e3bd80108d1f)) (q (w 0x4235fc7c30021 0x1ce400846c78f76 0x2600481a28023 0x68a006c00d0345) (w 0xc4426e400f801e 0x13b427041a389ca 0x1386178892a89bb 0x29da378c6071471))) (q (q (w 0xca41e646f78c0e 0x11340a983bc8e17 0x24f4485869f0946 0x1c4e519872b0bfa) (w 0x173238bc7211395 0x62a38cc8a30e1a 0x27ba396c00d0012 0xe942cd4731824e)) (q (w 0x1dee02e81f88e73 0x127a3d2c1f905b5 0x1c6c49e85e9111e 0x162a3d9c8a31466) (w 0x46c52a47b7917e 0x1efe4a281568f77 0x16c1c347c3877a 0x24ae1e983cd111f)))) (q (q (q (w 0x17f250ec7210b2d 0x3b430d4a398dc6 0x1a1a53bc15901e2 0x28ca541c3330656) (w 0x12cc5034a85927a 0x2a2602c81f8950f 0xdcc1bc89010f9d 0x3c00489509517)) (q (w 0xab41538a8d801a 0x1efc1dc4a8f8fae 0x1bc0ab47bf80f2 0x2a4e08984a29523) (w 0x1eda54ac2f10bf1 0x18940aa47b78ab6 0x1c7c2f44a979196 0x2a6e20789fc9533))) (q (q (w 0x2a5a54ec3290769 0xabc5464a9f81ca 0x127a550c7d70552 0x156c3944aa38d6a) (w 0x2a9e34f83bc954b 0x1ecc37d824b0b51 0x102c4fb47b39466 0x1df421d81449553)) (q (w 0x44c51a811b0bee 0x2ab612b8a249557 0x17da557c0df152d 0x2a7422c4ab185ee) (w 0x61a54ec403092a 0x1042514ab38056 0x18842e74ab58772 0xccc19589fc8c43))))) (q (q (q (q (w 0x2ae634486da956f 0x11bc0738165144d 0x2af6547875c9577 0x191a55fc56f14e5) (w 0x1a2437646478236 0x2b0e1038ac18ad2 0x2a02562c05b12a1 0x4645404ac78c92)) (q (w 0x159c2b288fe9593 0x2b3608981449597 0x161a45fc8bf0b0d 0x9ec5464acf8ab6) (w 0x1f5c2dd89e30bee 0x186c34b833895a3 0x2b56292834a95a7 0x2a7a56bc40308b5))) (q (q (w 0x95c5214ad98236 0x46c259849e95b7 0x16b42d78a7495bb 0x2b7e14085f894eb) (w 0x1ada140c2810b85 0x286c24e4ae18dfa 0x51c05d80dc9437 0xde44fc4ae38296)) (q (w 0x17cc14085f893f3 0xe661cc854e8503 0x150429d82010ad9 0x2a363eb8a8c95cb) (w 0x28de2528a370bf1 0x186a573ca751151 0x128c0238ae98162 0x186a575c3790a7e)))) (q (q (q (w 0x16ac05989fd156a 0x2b9c2ac8aeb0346 0x129c34486910d96 0xcac19984a50952) (w 0x111c22484d10662 0x24f44d986a111d2 0x28cc465890b0dfa 0x1f543ee83e10e56)) (q (w 0x102c3e787990f9a 0x2bac3484ab58fa2 0x127419583330952 0x24f44d984470892) (w 0xde43958a331216 0x15bc19387db0832 0x1f543eb85590aea 0x2b9a576c7990f9a))) (q (q (w 0x1f7c2058aed094a 0x1342577c7d30f9e 0x23a4223849d075e 0x28cc465890b127a) (w 0x102c55a8aef0e56 0x1f7c3e787d30fa2 0x2ad600e833a875f 0x2bbe1f083b910fa)) (q (w 0x1f2c16e81fd0581 0x16cc4f485f7032e 0x12943cc87d50b5a 0x27a424a85a493d3) (w 0x2bbc1bc84990346 0x18b434486950d96 0x162c288851f0a3a 0x12a43e687d50b0e)))))))) (q (q (q (q (q (q (q (w 0x192c31383e1094e 0x232c350872b0dfa 0x2b9a4f4c8a30de6 0x10fc3ef89e90ab2) (w 0x20c3434af1894a 0xed41de83dd0086 0x172c28785050652 0x2aac251840f0b3e)) (q (w 0x14fc19384db0fb2 0x1f5c2ac85750a76 0xde43cc87cd0faa 0x1f7a579c53709ba) (w 0x1f6a573c4a515ce 0x1a84573856f15e6 0x232c448893d1366 0x12943ef872b1466))) (q (q (w 0x2bc43ee84a70952 0xebe1d787cf0fa6 0x22a2573c3e1114d 0x1bac572859f8b3e) (w 0xde44fc84070d0a 0x166a578ca331366 0x2bc43ed856f14e2 0x13441eb83dd07b2)) (q (w 0x1f5446589f511d2 0x2b9c3ee87e10f9a 0x1f3c3e983af0fbe 0x136c29d43af8fc2) (w 0x15642b787db06f2 0x2bd617e85f895e7 0x2bde256877d094a 0xee41da84db1569)))) (q (q (q (w 0x15bc3ed83790a76 0x2bdc2ac89e90fba 0x28cc46589b30d42 0x132431686950fbe) (w 0x11d43e687d50952 0x27a63ef847108d6 0x2be600e861b0d2d 0xee4577840f008e)) (q (w 0x27e429f84a110fa 0x28cc4d9893d06f2 0x2bee1f088cb0d42 0x2bbc207804115f1) (w 0x1274250887d0772 0x840ad4af987c2 0x126c4fe80830776 0x1b2c0d185a5081e))) (q (q (w 0x2bec57c83750d12 0x1f542c385c90a22 0x11ac23a87990f9a 0x1bf432588c308e2) (w 0x1a84519893d0e56 0xf8445186f31196 0x12fc260832695f3 0x1df417e85f915f7)) (q (w 0x156457ec7d702c6 0x23a41f084d515f2 0x12fc3be4aff9196 0xde42508a071556) (w 0x15d42b783270fb6 0x29bc2cd4aab8fae 0x1354537c3d707c6 0x2bfc3ee8aab15fa))))) (q (q (q (q (w 0x23a4519893d0f9e 0x1f7c3e789e91196 0xee40a784d49557 0x24f435088e90942) (w 0x2bf61bc8a331196 0x2bbc43e84f70b0d 0x26cc35086f30a76 0x13de51988cb1146)) (q (w 0x1f843e98aab075d 0x187630e86ee875f 0x166a453c463114d 0x29bc2684aab848e) (w 0x2bb257fc8cb11d2 0xaec2514aed8816 0x101c20786868577 0x15042ae81e70576))) (q (q (w 0x144426d832d0b0e 0xca400e88a50fb2 0x1f741f0887d0772 0x1e643e687d50fae) (w 0x29a2196c3790fbe 0x1576519893d06f2 0xee41da86951569 0x2ad623a84c90c5a)) (q (w 0xf5c28381cf0b39 0xca454683b50a52 0x10f621e845901b6 0x100c2188acd0945) (w 0x1f444b18aec959b 0x12b43be8acd087a 0x2bcc19387d90aba 0x17b42f885ef0aea)))) (q (q (q (w 0xcb41bc85ff0fae 0x232c35085fd0dea 0x1bf4519893d1366 0x13742ed87cb0e56) (w 0xaea21ec5d90fb6 0x132455a8a9d09b6 0x10fc25384a906f2 0x165c28785d08bdb)) (q (w 0x116419483b507ae 0x2b3609384a2953b 0x1f542f68a9d0806 0x224437e83790f9a) (w 0x28cc4d9893d0e56 0x15762ae88cb0d42 0x1f4454ec40b1599 0xcb421e855c959b))) (q (q (w 0x232c35085fd0dea 0x2b3426e86fd1366 0x1f7c3958a33127a 0x1f2c2ec87db06f2) (w 0x294221ec5ff0bb6 0x128a2aec113023a 0xc9c21b855d0b3e 0x17c42f785750a76)) (q (w 0x17643ed87d70ab2 0x26cc49e85db0f96 0x2bc22aec4631466 0x167e26883dd07b2) (w 0x294621a82fd0bf5 0x52c28783a30b2d 0x16b44d582830b96 0xc9c17e84630bf6)))))) (q (q (q (q (q (w 0x1294256877d14a2 0x10f4231855d0b3e 0x23a437a832d0afe 0x224449e89b30d42) (w 0x28cc46585fd0dfa 0x13743e583790e56 0xebc2ec85db0fb6 0x1f343ea87d70fc2)) (q (w 0xcb63e787df0fa6 0x17321d7c5af0e51 0x14440d1443d8a3e 0x65c13585a70b9a) (w 0x159434486cb087a 0x11c42f285e90ace 0x1bf4448892108ea 0x16bc3958a3315ce))) (q (q (w 0x15762ad85e4887b 0x248425585af087a 0xeb4196443d9466 0x1f343cc87df087a) (w 0x5d43ae4a518faa 0x135c25684790efa 0x1162566c15d09aa 0x2bc61948aed8806)) (q (w 0xbf42fa82a70b85 0x1f6c2ec82810986 0x1d7418e831b0fc2 0x2bf42ac87df08f2) (w 0x1f543e68799087a 0x232c4748acd14a2 0x1f7c5738af907c2 0x1f6c2ec89e895f3)))) (q (q (q (w 0x1f343cc843d0fc2 0x27a657c87df0faa 0x7a430d840f0575 0xcd426d85410086) (w 0x21f41dc8ab50abe 0x11ac4f4837909ee 0x1bf435d86a10f32 0x1a4451989b30e56)) (q (w 0x1a1432b862d0d2a 0xd443e687d50952 0x232c4748acd14a2 0x2be425387df07c2) (w 0x8ac17e830893d3 0x1bd414085590b16 0x2b34528831d0bfa 0x12941f088cb11d2))) (q (q (w 0x176457c84ad0efa 0x1f7c21e87e10fb6 0x10f63ea87cd0f32 0x16342d981c7032d) (w 0x144426d889d09fa 0xf8427b8aef0abe 0x1bd439588910da2 0x10457441c78bfa)) (q (w 0x71c20584490946 0xde443e83b9003a 0x1a4434a89e9087a 0x12a4253862d0d12) (w 0x2b34528835115f2 0x1a8435686bb11d2 0x1f343ea83e11196 0x10520e3c7df0f32))))) (q (q (q (q (w 0xd4622f8459018a 0x17942f482070ad1 0xd042938504887b 0x1f7c23c8abc89ef) (w 0x1f842b78afe8ad3 0x1794287898a93d3 0x22444f485af0b96 0xf5c51989210e56)) (q (w 0x27a646588e909a2 0x27a43ed89f30b3d 0x1f5446588e90ad2 0x71c3ee87df0f9a) (w 0x167e2ee86008ad3 0xc224f4c0fb037d 0x1df417e8a51848e 0x5740b8816d0e76))) (q (q (w 0x1f6c1bc8ab4957b 0x1f343ea856f15e6 0x12ac3f084a70952 0x2bdc3f04ab588d6) (w 0x17b43e54acd8956 0x17fc2ec85db0fb6 0x1bf44d98ab5159a 0x1cac51986a10d76)) (q (w 0x1f7c3e687d51196 0x1f742b484ab0fc2 0x17b64b18463038e 0x135c1f181770e75) (w 0x1f6427b832d02ba 0xeb42b78af309ba 0x2ad646588e90fc2 0x2af4537ca6f09ad)))) (q (q (q (w 0x1f8455a8a8f0eba 0x1f6a547c8cb11d2 0x1f342ac856f15d6 0x13742824ab58f32) (w 0xc7429382810bb2 0xcb40ae8a6e957b 0x1f643488ab5157a 0xcc419983290656)) (q (w 0x1f442058449088e 0x1aec47489b3151e 0x1f544658a330d5a 0x12a425283ad0f9a) (w 0x1f84256877d094e 0x71c3ee85690956 0xa9c54641c78bda 0x166c1b78598865b))) (q (q (w 0x17b6123859c8ad3 0x28ba537c2ff1519 0x5523cdc79b01f2 0xe542b54a2f81be) (w 0x14442b5c5870b1a 0xe541c6853a951f 0x1a24376843c956b 0x15762d7855c887b)) (q (w 0x2af628683690a0d 0xb5c566c27504cd 0x23bc0aa4ae985b6 0x2bbe09682d695d7) (w 0x3dc4a84af383e6 0xae42f44af781f2 0x24f449085a9093e 0xae63958a330dfa))))))) (q (q (q (q (q (q (w 0x111a57cc3290a09 0x102c3d94afd8662 0xd941a847b38b5e 0xd041a84aff863a) (w 0x37c56b4341863a 0x2c0e2d688a89603 0xee20e3c1c70fa5 0xe942be4b05928a)) (q (w 0xcc0df4b078a9e 0xc9a584c5070a0a 0xd2a585c48108fa 0xc9a586c50506ce) (w 0x21fa243c489090e 0x273a244c433073e 0x2a32296c31d0a5a 0x143c2eb85bd0566))) (q (q (w 0x11b4234875d0ad6 0x1f5426a84d70846 0x6fa2b5c5e10f9a 0xbd42fb487f8522) (w 0x31c1334b0f8b7a 0x7a2588c2d305ae 0x169232ac6170caa 0xa4a589c72b0dfa)) (q (w 0x13fa07ec0fd04c6 0x2c5e2eb8b158a1e 0x180258cc113152d 0x2a840e34b1b8bb2) (w 0x2c762de8a8c838f 0x171258fc1270f95 0x1f22298c531033a 0xa64590c75d01d2)))) (q (q (q (w 0xacc5904b238556 0x2c865918a8d0546 0x186a51bc5db146d 0x1f2c15d81e7081e) (w 0x12a42538a370d22 0x15043cc87cd0faa 0x2a6a591c53b0ab2 0x29bc2fd4a9b880e)) (q (w 0x1cbc2058afc964b 0x2c9e37e872a95fb 0x1df2594ca5d1611 0x129425685f714de) (w 0x2cb607281549657 0x262a567c3e1159d 0x1c6c26885e507ae 0x1c2a597c4ab0d82))) (q (q (w 0x53424f470b86e6 0x1ab435d8b318892 0x2cd61a185049667 0x12143ae816713e9) (w 0x27d259bc4630fa6 0x2cce20588cb1666 0x1f4c59b8b398fa2 0xc4c19c4b3788c6)) (q (w 0x2c430d89df0d2e 0x127424f80210092 0x23c4189c449088e 0x2cee26886c10d4e) (w 0x13ea59eca670de1 0x2cfe19487d909b6 0x11625a0c3cd1202 0x2cfe2018a7d167e))))) (q (q (q (q (w 0x2d0e5a0837313f6 0xf445a2c06f11a5 0x2d260e387cf168f 0x2d2e1b981271421) (w 0x2d2c5a484cf0e4d 0x1aec31285dd0f96 0x1f6c30087279196 0x143c0e387cf1686)) (q (w 0x2d0e39586d1167a 0x117a5a4c127093d 0x1f8245cc3451172 0x1c9c59e4b439686) (w 0x1f74300855b0fb6 0x1c6c2f285590b2e 0x2d0c2eb85ad1146 0x16ec4eb47278fc2))) (q (q (w 0x15cc2b78327167b 0x240419e84df0a9e 0x2b425a1c5d9079a 0x2cfc24e44bf897e) (w 0x2a32568cb4106e6 0x1f2c12b87c90546 0x169c30085bd0bb6 0x2cd42d687d909b6)) (q (w 0x1374568850f0bae 0x71c3e78b1b0fb6 0x1b4446586bb0e4e 0x2cf2393c72b0dfa) (w 0x22c1ea4b3d863a 0xc9c1df8a1e967f 0xefe2ec8aff06a2 0x2cdc39383d70e49)))) (q (q (q (w 0x22c4a847258fa6 0x1a641bf4727811e 0x137c2a746999252 0x16ac13785b8943f) (w 0x11b45324aff8b4a 0x2bfa59bcb3314cb 0x1a2438286cb0346 0x176425f4b418632)) (q (w 0x1c9459b87d0897f 0xa9459447258fa6 0xfc12c861a854b 0x1e6c34b85ab0f92) (w 0x117c19b840301f6 0xca41aa802308b2 0x1e643e684fb09fa 0x2b141e940fb8fa2))) (q (q (w 0x2b161a189011172 0x162a594c0c305a9 0x93c2d346c58d8a 0x37c0ac45b78b6e) (w 0x23c424e840308c2 0x134c36486c11186 0x1bc44a875d02ce 0x24041e983730702)) (q (w 0x71c3e787d70686 0x8419c4b3788c6 0x2ce25a5c449088e 0x2cde3e98463166e) (w 0xd0c56280c508bd 0x258c5994ac594fa 0x2cdc5628b338fa2 0x71c3e787250fa6)))))) (q (q (q (q (q (w 0xc4e2058312966f 0x286a453c3d7114d 0xdcc2a4854314ea 0x104426c872707aa) (w 0xd444528401085a 0x29f41a183410806 0x2cea2a4c7df0fae 0x15243e889630816)) (q (w 0x13d459b83d7114e 0x71c3e787990f9a 0x152629b87250fa6 0x17643f085af0b99) (w 0x1444300872b1122 0x1f7c3ee85490fb2 0x17644d345498e4a 0x224453d8b2e914f))) (q (q (w 0x135250dc72b1146 0x179421e839311c6 0x23a4490847508e2 0x1f544658a331436) (w 0x16bc2bf85370f9a 0xd4221ec5d90fc2 0x1f7a471c31d067a 0x1641e8443d887a)) (q (w 0x10f621e86009437 0x287e1b984f5143d 0x1c943e9843d0a91 0x10443938400887b) (w 0x15261a18a7d06a2 0x11e422f8af70eb9 0x22442e84a7588c6 0x29ac201849d0d6e)))) (q (q (q (w 0xac1c381bf0642 0x2a2c231837100b6 0x1f7c562890107a6 0x74c28787db0e4a) (w 0x137459a83430a1a 0x1ade0e387cf087a 0x1f7c3e9899b09a1 0x1adc39283d70a1e)) (q (w 0x1f3c21e84dd166a 0x144f446b7838e 0x11e453a845f0eba 0x14340e986b708c6) (w 0x1f7c3e98343166a 0x1f3c21e84dd0e4a 0x1c943e98b33038e 0x226644c84d28d6f))) (q (q (w 0x18b40118695066d 0xfb41f385b109fa 0x1f7448a88b70a22 0x1f640e387cd0faa) (w 0x11822d8c72b0da2 0x16c24e879b0806 0x16e1e683d306e6 0x13ec2878a710b39)) (q (w 0x16e3ec805b0652 0x1f3c4fa84d10b62 0x228c36084db038e 0x1cac36888cb0d76) (w 0x1e6e21f87df0fb2 0x1f3c3ee851115a1 0x1b4446586bb038e 0x22de23187d90e56))))) (q (q (q (q (w 0x126c4f4ca2f08b5 0x15642d2853b0806 0x16c56889cb0b92 0x1e6c23188e3116e) (w 0x136c0e387cf0fae 0x1b4446586bb0c4a 0x28cc4d9872b0dfa 0x294a02dc7df0fb2)) (q (w 0x3ec28887dd07fa 0x135423184790eba 0x10fc02d83d709a2 0x1b0426d81c70f9e) (w 0x1cac37e86d11146 0x174202dc7df0fb2 0x1c343ee80fb8a22 0x2cca3cdc7d91146))) (q (q (w 0x1a5202dc7db00b6 0x1adc02d48b78c5a 0x16e39287d3087a 0x13f221ec31d0985) (w 0x55a35bc5190352 0x3cc0ac47258226 0xc4c50f849c94a7 0x23c435385370816)) (q (w 0x23c617e877c8627 0x13ea50fc37307a1 0xac0df4a6b8652 0x232c35d84a094e3) (w 0x25441c183d094f7 0xe0444649518e4e 0x2a2e1cd8596911b 0x16724c8c3f51321)))) (q (q (q (w 0x223c1e94ad183aa 0x122a447c3431202 0x1c82245c31b0642 0x2a2c50e4af78736) (w 0x2bde57b89ca9517 0x56a597c5290d65 0x2cce09384a10d6a 0x1f2a59bc1250d31)) (q (w 0x1f7c2d787b30572 0x27d215cc7d10816 0x1f8415c87d114ca 0x17fc0e387cf098a) (w 0xae453387d300b6 0x16c26285ff0fa6 0xae63f081c70f9e 0xa92333c66704b9))) (q (q (w 0xe2c59b47b38a4a 0xcb2532c49d093e 0x59c3ae8a570482 0x2992196c1690e76) (w 0x228c36084d5150a 0x14dc4fa846908ca 0x102c0e387cd0faa 0x54c00e844c94cb)) (q (w 0x4843488a770c36 0x127424f83e706fa 0x189435686bb09aa 0x232c23484650d82) (w 0x1f543ed89f51146 0x1f7420587990f9a 0x1b02532c7d114ca 0x258a189c4d30626))))))))) (q (q (q (q (q (q (q (q (w 0xc4c236875d0562 0x71c3cc87cd0ade 0x1a2438343138fa2 0x127457f837714cf) (w 0x232c51986bb0df6 0x1d743d987d909b6 0x258c234846508da 0x1f6c26e89f508d6)) (q (w 0x1f542058a650626 0x13143e885ff0f9a 0xc4e2f081c70f9e 0x44c51a81271441) (w 0x16c18987d29443 0x23c4196405b8572 0xae402d81630627 0xd7427d405b8fa6))) (q (q (w 0x16c25587e08573 0x2d141e9432d8fa6 0x1b0431284d707ae 0x176c3e588a31196) (w 0x283a3f0c1c70f9e 0x131430048f193b6 0x1f4c26283430fc2 0x1f860e387cf065a)) (q (w 0x1f2c3e482631441 0x28860ab88d311b6 0x131422f80c514f9 0x1f843e84a658686) (w 0x16640e7850a8fc3 0x17642fc8a6f0a52 0x3045074b378ade 0x1c9c4b84b398192)))) (q (q (q (w 0x5124a8c4c512a2 0x1d7451a80d302e6 0x25c60378a2102ae 0x1f7a25fc47d097d) (w 0xcf419384bf01f6 0x25c41e883d30702 0x12943eb85d912a2 0x16c256877d065a)) (q (w 0x1f640e387cf098a 0xf5c46586250e1a 0x1b04497873b09ae 0x3ee3e987dd1146) (w 0x160427e802309f5 0x2bfc24a853b1646 0x1f642f084db0f36 0x1bec4d988cb0d76))) (q (q (w 0x1c1c39586d11466 0x1f543ee83ed0d12 0x1f4c25484a70f9a 0x16c43ef479b80b6) (w 0xc9c16184bf0b46 0xe0419e80430946 0xf441e9861b06e6 0x55c445806f0032)) (q (w 0x2a409581130f96 0x1e6c3ed895101f6 0xf5c1f6873b0d22 0x1aec47b84d7125e) (w 0x232c51986c10c4a 0x1f543eb87dd1146 0x12a419687990f9a 0x16c256877d094e))))) (q (q (q (q (w 0x1f3c3e884c50fa6 0xe0c0fa40fb838e 0x15bc51b854f0aa2 0x8c30d433d8bb2) (w 0x13f427d86ef081e 0x143c2b682bb03ce 0x28dc2cb82010f96 0xdcc2ba853b0a82)) (q (w 0x1e643e683cd1256 0x136c2bf84a90bc2 0x2a441e842bb8fb6 0x156429d83730932) (w 0xca427d850f0b2e 0x1b4426b83d70576 0x189435d89b30df6 0x232c519872b0d82))) (q (q (w 0xcf43ed84db1146 0x1f843ec84df01f6 0xcb43e987d1098a 0x3ee0e387cf00b6) (w 0xf543ef838314e9 0xd4459b8549097e 0x13143e98343158a 0x11d4547454988c6)) (q (w 0xe045a145b18992 0x12fc4718327077e 0x228c37985b10fbe 0x1f6426f833d0fba) (w 0x1f543eb85370a92 0x131425385e10f9a 0x12943e984ad0efa 0x118c0e387cf00b6)))) (q (q (q (w 0x74c017887e877f 0xd0c286850508be 0x27a225fc463098a 0x16b42d28403092e) (w 0x13ec3ef850f0bae 0x1f3c262805b122a 0x189426d8463038e 0x1b4451986fb1196)) (q (w 0x2bfa2a4c7d90e56 0x8c27e851115da 0x1a243268707066e 0x152419483551252) (w 0x17843e687d50fba 0x16c25384a9065a 0x1f3c3e884c50fa6 0x1bec26d8463038e))) (q (q (w 0x1f6439586d11466 0x278c51d8b248a93 0x1cc59145b18b76 0x37c517849902b2) (w 0x16c43ef847508be 0xfd41fc873b064e 0x12943eb82bb07fa 0x118c26284ad0efa)) (q (w 0x2b9215dc7db09b6 0x7242e485a5092a 0xd8434486db0dda 0x15fc15d832909f6) (w 0x26cc37d86d10a92 0x28cc39586250d76 0x12fc3ec84db1196 0x3ec1df87db09ba)))))) (q (q (q (q (q (w 0x1f3c3e687d50fa2 0x12a419685e1038e 0x3ee3e9805b094e 0xaee28283711149) (w 0x24a4326872f1695 0x1c9c3928970877f 0x19345a544bf80de 0x1ab437f45499252)) (q (w 0x11222d8cb410a92 0x135c36086a71642 0x1f542e385b107da 0x129c25485e10f9a) (w 0x16c627a85370816 0x111c2a483570ba1 0x1b0436186a71122 0x12a43e687d50b77))) (q (q (w 0xefa353c4f5094e 0x1f7c35384d707da 0x1f343ea87dd0b62 0x16c25384a9038e) (w 0xcb407d840b0fa6 0x15bc57a43bf89ea 0x12b43be84a5077e 0xcb42ec87d300b6)) (q (w 0x2c4092861a877f 0x12fc1e783730946 0x1cec01083290d22 0x112422383d707da) (w 0x1ab435d84d7125e 0x228c46586c10c4a 0xefc26f833d0fba 0x1e643e687d50bb2)))) (q (q (q (w 0xcb425281c70f9e 0x12b43be84a70952 0x3ec20587d300b6 0x135c1f68548877f) (w 0x228c46586c10d5a 0x71c3e687d50fba 0x2a3414c81be897f 0x135c1eb859d039e)) (q (w 0xd1c223890b0d86 0x149428285070652 0x29bc58185fa8a93 0x141449585290aea) (w 0x2d1a2d8c7df09ba 0x24f409384a306e6 0x111c35786a91186 0x176c3e585b10652))) (q (q (w 0x1524256877d094a 0x12a425384f5097e 0x102c1df84dd00b6 0x1f3c3e9832d01f6) (w 0x15d414045b1838e 0xbf42fb42818642 0x12942d888a90b5a 0x15243ef84ad0efa)) (q (w 0x12a425384f5097e 0x102c1df84dd00b6 0x1f3c3e9832d01f6 0x16ec26b45b1838e) (w 0x13d43e687d507ae 0x16ee3e785490fbe 0x2cac19385bf1519 0x1f5c29485270d4f))))) (q (q (q (q (w 0xcfc0e786a68d53 0x1aa4282859d0a0e 0x16ec2d885ff0502 0x1f5c27a84bf0a92) (w 0xcb425281c70f9e 0x1f4c02d84a70952 0xefc26e80fb0816 0x2c8c1be861a897f)) (q (w 0x8419780b30d22 0x1bec22484470b56 0x28cc35686bb1366 0x12fc3ec84db1196) (w 0x1f343ea83bf0fb6 0x129c254832d0f32 0x3ec20587d300b6 0x176458e8b2a865f))) (q (q (w 0x28dc58f84a2877f 0x161c57f85590a72 0x28cc37986bb0df6 0x17843ee88a31196) (w 0x1f6c3e9805b094e 0x137415285250a1e 0x1f4c02d82b3077e 0x1b04379856a854b)) (q (w 0x14dc19e87dd1146 0x1f4c19681c70f9e 0x1bec57f41c780b6 0x71c3ed84db1466) (w 0x1c1c15287d909be 0x11a423686890eba 0x118c264846b12c6 0x3ec21f840b065e)))) (q (q (q (w 0x1f343ea84a9094e 0xcb42f0805b0fa6 0x71e1eb88ae81f7 0x2bfa152c1cf037d) (w 0xc842bc432f94ce 0xefe2058448867b 0xcb402d84ad0625 0x111a02dc7d301f6)) (q (w 0x102c51340fb8816 0x2a843ef431381ce 0x394500432d8c16 0x14e635086e4897f) (w 0x16a2a4c6270581 0x165a02dc7d3065a 0x9fc2fb432d8ba6 0x16c613f85f48ad7))) (q (q (w 0x16ee1f886c5125d 0x1aa087c10f0295 0x47424f45d3873a 0xbc06281868d4f) (w 0x1fe417b877e8d53 0x285a361c4ab095a 0x7c416d46c58816 0xf541fb83868ddb)) (q (w 0x117c21588bc87ef 0x2b2a377c9cd068a 0x27d228ec51d0a3e 0x16bc3fb472588f2) (w 0x47c091861a8e4f 0x48409286188e5f 0xb5c13a82da8e77 0x3c006879e8efb))))))) (q (q (q (q (q (q (w 0x16bc2d247998fde 0xac10e82a48f37 0x1e660048798854b 0x8923e5c08d044d) (w 0x7c416b47cf847e 0xf523ebc5dd0fab 0x70c11447d98126 0x9d42fb47db9362)) (q (w 0x1f7e02289de8fbb 0x8a23f0c0330451 0x176c2fc487f83f6 0x243e073890e922b) (w 0x141a4a8c23f044d 0x23cc24e4963836e 0x15441cd838491e7 0x1a741dc43858aae))) (q (q (w 0x123c18e849092e3 0x12463f78798891f 0x5123ccc6ad077d 0xbe424849e98256) (w 0x27a606b89e89443 0x2ee0a380bb0295 0x1e7a0a3c1d30385 0x1792513c08f0116)) (q (w 0x6dc11145c98b92 0xb5c06382d2945f 0x25a608e8968946b 0x28de15382ad0921) (w 0xf4a51dc11b02ad 0x275a533c345011e 0x14f2298c9cf0a62 0x9e413349cf8ab2)))) (q (q (q (w 0x1164354845e94df 0x29d6061818a88b3 0xf4a4b5c96b07a5 0x7bc57448bb9176) (w 0x6240c38228951f 0x14340e981be958b 0x95c1444acb8a0a 0x2bb60f1884c95cb)) (q (w 0xd144e6842b08bd 0x2bb65768800963b 0x143233bc6770579 0xd0c5654b1f8686) (w 0x15562ac85549643 0xcda2a9c4df0aa5 0x84245bc30b116e 0x2cd442b4b238cc6))) (q (q (w 0x283a592c4ed09de 0x22ee1a189c71176 0x114621584511179 0x271e18884e512fd) (w 0x1b3a595c1ad0345 0x19dc10b46cf9366 0xac016850c8cef 0x2cde0ec859c805b)) (q (w 0x212a387c70f0bcd 0xda41e94b3b835a 0x141a5a0c3f9143a 0x11e43104b438a4a) (w 0xf5c50246218b5e 0x93417082bc940b 0x18c032897e849b 0x19626d85a680c7))))) (q (q (q (q (w 0xb862a8839b0aad 0x25fe04280770e85 0x1faa5a2c08512bd 0x25c426b4b3b9676) (w 0x11224b8c60d07c2 0x12f42694b4781e6 0x2d3e08d8792969b 0xee25a8c0f31401)) (q (w 0x18345144b5387c2 0xb842be85509453 0x26de4db864a96ab 0x2d5e0f486190cb1) (w 0x2254ac5db1529 0x243d14b59846a 0x88a5adc805001a 0x340048189030e))) (q (q (w 0x88c02b8ab296bb 0x3c5ad4ab3844a 0x2d7e13382d496b7 0x6225b0c26705a1) (w 0x28d45594b6383de 0x2d760078b5c96cb 0x170a5b2cb6505ad 0x2d9e2fc85f50872)) (q (w 0x1c82387c70f0b99 0x2da62cc859d0742 0xb4a2e7c8990b9d 0x744111489984f6) (w 0xca42864b6b83aa 0x26ee4dd85c296db 0x170244cc2731131 0xfc441845c19376)))) (q (q (q (w 0x12b43cb49bb87c6 0x11e43ab4b6f8956 0x13742834b718f2a 0x2004256878096e7) (w 0x2dde2b7859896eb 0xee25bcc3790769 0xca41de4b7b86f2 0xca455386b896fb)) (q (w 0xabc00446b9893a 0x17741c24aa78552 0x2d7e4bb8b5e96ff 0x2d825c0c3310fcd) (w 0xefa5c1c2d10186 0x136c3f846ab8d56 0xdec1ba8404970b 0x2e1e1d2857886eb))) (q (q (w 0x22642fb85f503e2 0xbd41694b8984fe 0x2e360e882269717 0x2dfa1d3c3a700d5) (w 0x7c42ab4b7f83e2 0x2e4626e8508971f 0x2e4e1768b6b16b9 0x17da4b2cb6f12c9)) (q (w 0x2e562fa8b87970e 0x2e2617685db1711 0x16ee23c81710b75 0xb45cbc1bd044d) (w 0x2dce2ee8b729733 0x2e6e014802f044d 0x10e457d839f0985 0x2e7619083fe8873)))))) (q (q (q (q (q (w 0x7ea5cfc3e109a9 0x2dac5d0c22700b2 0x16225d1c1d503a2 0x2b7c4d34ba58a22) (w 0x10e42fc49a78ade 0x1a841dc44398bea 0x89256fc3791196 0x1bf42d54ba780de)) (q (w 0x2eae3bd89769753 0x12825d6c56f0be9 0x1c1a64baf86f2 0x22fa1a6c41506a2) (w 0x14d245fc6050ab6 0x78c29e437186e2 0x14ae29585069763 0x2524429860b10f5))) (q (q (w 0x136c45a85fc9293 0x47608e8a7a916b 0x29ee3fb846f0ebd 0x2ece002803308b1) (w 0x1da21b7c36f0a69 0x21425dac46b08de 0x2ede5da877508da 0x2ee641b84790ecd)) (q (w 0x210a5ddc40b0945 0x21d25dbcbb71772 0x11b43b84bbd86f2 0x10bc20a4bbf909a) (w 0x1441d4806a9783 0x2f0e0a2814b0bf2 0x2f160eb81d3044d 0x22025a0c31b1681)))) (q (q (q (w 0x2da2440c31b070e 0x57c5964bc78a5e 0x3400786c69793 0xabc154885b154e) (w 0x13bc24685d6954f 0x2f2e18f84f3064a 0x124232dc65b0d35 0xf843f3469b8486)) (q (w 0x1540364bcd8fea 0x2f4604287e6979f 0x2f4e348807d0c35 0x27525eac5bf064d) (w 0x1542e949d58192 0x15ee278857a8ba7 0x28da587c5db161d 0x2ed45dc4bd7853a))) (q (q (w 0x29f62628a7c976b 0x2712579c5dd15e5 0xbcc4f449c58c0a 0x299e2628a6693d3) (w 0x2c72396c00f0e59 0x180c4b94b1d898a 0x270630289c092e7 0x22e24d3c5d9134d)) (q (w 0xc7c29648b9898a 0x238e26288e28a5b 0x2e7a4e3c185138d 0xc9459e4b9f8c1a) (w 0x223e262888e967b 0x1a62567c60d159d 0x131445d4699861a 0x2d5e0c08b569177))))) (q (q (q (q (w 0x2b9a4f9c60313e5 0x139c28e4ae78c1a 0x16ee30585ba8a3b 0x40608080070205) (w 0x1572081c48111c5 0x2c54744818c12 0x113e22784508abb 0x1bba228c23d1541)) (q (w 0x180c31046ef898a 0x185431780868c43 0x214c0b1879691c7 0x2d6e4028b5a951f) (w 0x13f25dcc4b312e5 0x140c0a34bd989b6 0x2d7454645038066 0x1d525edc59d09de))) (q (q (w 0x1e125eec83507c6 0x88a5efc73507c6 0xa545ae4ba19742 0x1c825f1c29b17c3) (w 0x6941134be58636 0x15362a6822497cf 0x2fa619184f114e5 0xa545464beb89da)) (q (w 0x13c42cc4bed8536 0x2f942994bef89de 0x2fc6030861097cb 0x2af62838abd0a69) (w 0x2fce437851110f5 0x7d25fac4b31381 0x2fde2a8854f00c2 0x209a5fcc3010be9)))) (q (q (q (w 0x2b121f2c74707ca 0x2d640068bfb801e 0x3c35f4bfd846a 0x218c5ffc009001a) (w 0x300e1bc84a29803 0x1502602c5af1089 0x10bc22d4c0786f2 0x302e003812e9813)) (q (w 0x5ea582c3791609 0x176c2fb4c0d8276 0x30461fe817a981f 0x292609c3a900d9) (w 0xbb45ae4c158122 0x166c1e1854e982f 0x2a562b78a948787 0x16925b3c5db16cd))) (q (q (w 0x16bc4334c198816 0x16bc47d486790c6 0x24006800f0d7e 0x3c0c64c1b90ce) (w 0x30762768009001a 0x61a12fc25f0e59 0x10bc2e24c1f801e 0x17162d78878885f)) (q (w 0x2d92610c5110b99 0x16aa611c5dd03e2 0x45430d4c258936 0x38c30d4115822e) (w 0x309e1f884d4822f 0x1542614c5db0be9 0x17046144c2b8bba 0x30be23783be985b)))))))) (q (q (q (q (q (q (q (w 0x2c425c3cb871851 0x176c5c34c319132 0x30b419e85c2970f 0x9fc19ecb870bb6) (w 0x2f945b44c2d970e 0x180c38f897297cb 0x30ce11a8a2e8e3f 0x19a623780e90cd1)) (q (w 0x30d644c8b6b1839 0x30de2ed82f505a9 0x1db4006800f0eb5 0x1b1a61cc76d0012) (w 0x216c007800d0012 0x30f632488d29877 0x30fe00780090311 0x3c00680090f51))) (q (q (w 0x6b43f34c419056 0x107c45b4c43905a 0x13f43678bb0988b 0x17644ce46cf835a) (w 0x311e2ed82d2933b 0x209a624c5251611 0x1b3c5ad4c4b86f2 0xc0c5ae8c471542)) (q (w 0xa7c24881890ab2 0x1a3426d85910a1e 0x3400780090a4a 0x15bc61d84f10e5a) (w 0xa22367c2af0552 0x26d60d68bb1136a 0xbc45ad8bdb04ae 0x164414f84910ab2)))) (q (q (q (w 0x149434684db0b1e 0x13c4006800f0012 0xabc154856f1876 0x164436783089543) (w 0x114411146cf9542 0x240c48187151a 0xaa4278800f001a 0x136c4da4451855e)) (q (w 0xbc462349b584ae 0x1a344da8b5b1543 0x1b3c22882091612 0x3c0048c3b0312) (w 0x124460e800d0e5a 0xaa427885590ade 0x2ae2228c2af053e 0x734291838f083e))) (q (q (w 0x15042d585a706ae 0x26d410884fd0a02 0x22cc48184db03c6 0x19ac37d866f0dc6) (w 0x1b3e0d682570512 0x2ae6367899d154d 0x1a0c3468aa116b6 0x15fc0c581890d16)) (q (w 0x307414f84910b8e 0x2ae25edc2a9055e 0x171c2bf82b703ea 0xabc60e829f0922) (w 0x30a20fac2090552 0x7d44028ab985e2 0x13cc271881910ae 0xabc1548bdb0012))))) (q (q (q (q (w 0x2fe45bb41f588a2 0x2d6c3678aa70bb2 0x13bc40c88571572 0x34271c4f309c6) (w 0x11442e3857f03ea 0xaa4157829f0922 0x7d4271800e83eb 0x124422885c70afe)) (q (w 0x312414f82af0552 0xabc60e829f0412 0x2fbc5ae41f58552 0xaa40fa8a8d047a) (w 0x76c11141f5855e 0x3943b34451834a 0x6b431144e381e6 0x1f8c0f187f28c47))) (q (q (w 0x5bc25684d4954f 0x182c465869311d2 0x1ac00886bf0296 0x24190843b11fa) (w 0x9fc2e1800d001e 0xc1c12383d709e6 0x1acc2cc85970bf6 0x1b3c436443b83ea)) (q (w 0xa545848bdb8fee 0x2084439886117fe 0x2fe626e857f101a 0x26d45d8894d1471) (w 0x182c3924c4d89b6 0x31464008761189f 0x212c443895713e9 0x2134627877098a7)))) (q (q (q (w 0x31466288c53189a 0x30ec5ad8c4d0d19 0xa9c006800f0012 0x2fe426e8b0918a2) (w 0x313c47e4c5180b6 0x30e4006800f0012 0x2fe4628829d052a 0x12b447e4c5180b6)) (q (w 0x3400780090d26 0x1e44626878e98a7 0x212a62acb75095a 0x315442687eb136a) (w 0x314c14a8b0916ea 0x23f262ac05b09ba 0xa9c006800f0012 0x1d1c3c4816b0ed2))) (q (q (w 0x1a4c0b7801082d7 0x315e006800f0012 0x5b60b7816d0e65 0x1e443c78c4d0f01) (w 0xa9c14a8b0902da 0x3154628816b18ae 0x1aa0b5c05b09ba 0x5b60a5814500a2)) (q (w 0x23f45d8860b1471 0x61c283868d09b6 0x3c0048c3b16b6 0x5ac0b6827d001a) (w 0x91c11e805b17f2 0x13c426e81d5060e 0x182c457416b8ab2 0x30e447e847902df)))))) (q (q (q (q (q (w 0x28e6006800f0012 0x20044268c4d1095 0x1d844da875e989b 0x221c23c89b58ee2) (w 0xa545848c4d02de 0x2fe462a81751472 0x16c0ae84dd18a2 0x218436787f698a3)) (q (w 0x11e4406882110e6 0x2f6a4dac887136a 0x2034410887310c2 0x141c62689b502de) (w 0x3144156829b03a2 0x57426e857f00b6 0x2cb60938b2c936b 0x95c14486710c4a))) (q (q (w 0x57440687750fee 0x182c0ae88ae97b7 0x23345724bdb97b6 0x11e43b0875f189b) (w 0x2de44194c518c16 0x31562828b350652 0x1a7c62a8bb30385 0x21cc3fb8ae50cde)) (q (w 0x118c5db8c51101a 0x2f6e0d284dd17b6 0xed25d9c5ff1765 0x2cd419488271896) (w 0x2ecc0e18c518a0a 0x89262ac463176e 0x315e002802b03f6 0x314419480fb106d)))) (q (q (q (w 0x315462b81c30a0a 0x19bc338869f0d5a 0x200442687eb15ca 0x2d740d282a717b6) (w 0x26d45f18ba31742 0x156427884dd0bfe 0x2f6e08d8780936b 0x315c0e14c51824e)) (q (w 0x1d7c07387e898ab 0x2dec3f344e389c6 0xf5c4da4c578fe6 0x15d40b5859d0612) (w 0x176c2ec81f50876 0xc042f8859882d7 0x5940b387468877 0x84c46788d28be3))) (q (q (w 0x1d2c51c8752936b 0x7d42f889b500ee 0x30e41eb82470456 0x2d6c2ec8c3b03c6) (w 0x340084a398bb6 0x11e430584d098b3 0xa5451c8bec98b7 0x166411e86b3053a)) (q (w 0x10ec0b585ef0b2e 0x3c004868c9473 0x6b462ec857001a 0x182c2fe89030422) (w 0x2a3460081e30f5e 0x17642488c3b16b6 0x6b45724a8d8bb6 0x1d843af876f18bf))))) (q (q (q (q (w 0x232c33988e918b6 0x16c5fc860b0c96 0x8443368ae497f3 0x213442581e3035a) (w 0x2fe43e987eb1002 0x2c2454681a1054e 0x8ac11e83d71472 0x17bc35985990b2e)) (q (w 0x7d421d816b094a 0x5ae2ec84dd0bb6 0x26d221dc1ad12b1 0x2c8c325466d80ee) (w 0x26d61fe859c8fa7 0xef251cc6050bf9 0x3cc1464a8d810a 0x2fe608c8bc89647))) (q (q (w 0x15f2108c1db0421 0x3e40c4457d8752 0x2144134c5b81ee 0x318e339898c98c3) (w 0x175a632c07d0c31 0xc222ebc4f309de 0x15bc5554c678476 0x1fa42718aac9557)) (q (w 0x31ae03b815698d3 0x1732336c1e30cd9 0x12d43484c6d980a 0x11d451644b58972) (w 0x31be60285e6945b 0x6ca638c26105a9 0x2f1455e401f803e 0x172426841b38a0e)))) (q (q (q (w 0x259e04789668b93 0x14f250fc06f143d 0x12ac26a4c738dc6 0x31de049822498eb) (w 0x183a50aca1511cd 0x6dc29541238246 0x156c6398a388a57 0x15262a4864a9473)) (q (w 0x25b263cc2390f55 0xf8c455496d8a1e 0x31f611e830898f7 0x89a63fc2ad0f55) (w 0xa9c63f4c8180de 0x1ffc0938c6918ff 0x320e17c87aa98d3 0x32160b38c7f0ecd))) (q (q (w 0x23e616088f902b5 0x31d630283f118e9 0x183a25ec4bd1155 0x12ac5754c8781de) (w 0x2dda644c607024e 0xf2c2864c8b8a52 0xac0a343cb844e 0x323625686a6828f)) (q (w 0x222a647c41f0b71 0x32464c686710c4a 0x28fa649cbb71151 0x2ddc5d14c9584ae) (w 0x32146344c9783b2 0x18246104c69906e 0x3266461888a990b 0x1eaa2b5c2fb0ad5))))))) (q (q (q (q (q (q (w 0x3bc0ac4c9b8552 0x14041ab8522993b 0x143c4da452389fa 0xdb41d28326993f) (w 0x91c64f436d8b36 0x327e1238744874b 0xa3a650c2471369 0x48a651c21702a6)) (q (w 0x156c2c4411f823e 0x69c08f86168247 0x93465182e50356 0x19cc3318a41057a) (w 0x2b9208fc64b0c4e 0x3ac643424d841e 0xb9625585e8857b 0x192a4dbc1e3136d))) (q (q (w 0x37c1464a4d949a 0x169c64785aa990f 0x68c2d985a6991f 0x8522d9c6cb032e) (w 0x2046324ca58456 0x329e2b7859a98cb 0x56a1b6c43306d9 0x1ac423d44338c92)) (q (w 0x136c51c447b8c5a 0x32a603b87448d63 0x17d2655c3c7044d 0x8e464b4cad84f6) (w 0x32b613f8cac992f 0x27d2657c4db0b55 0x32643254cb1894a 0x6e60ec81b89933)))) (q (q (q (w 0xf3a30ec61d0ad9 0x14444604cb386e6 0x28cc4d98540996b 0x235265cc4db196f) (w 0x1b7429148d5810a 0x32ee04288d28dbb 0x1eaa50fca1f0a7d 0x32f663482950536)) (q (w 0x21ea65fc4ab10f5 0x2c6416a4cc18de2 0x331617984909987 0x16a2663c4ab09a5) (w 0x228426b4cc98816 0x2bbe0f78aee9143 0x2c8a665c0490d31 0x61c14949139226))) (q (q (w 0x97c0078009001a 0x333629489b48527 0x131a667c06f12bd 0x233c10b4cd18122) (w 0x259426948cf82b2 0x2541134cd3915a 0xc2c187844c99ab 0x834113805a99af)) (q (w 0x3366115806f034a 0xf3a5cbc095172d 0x288c52a4cdb8652 0x192452a4a2381e6) (w 0x26c604989b099bb 0x8a266fc07912bd 0xf843a84ce1812a 0x27b2671c9bb0e86))))) (q (q (q (q (w 0x17fc49949ed8236 0x3396040873a9267 0x2a62673c605109d 0x9142ce4a998956) (w 0x562674c3fd0a5e 0x3461f4ceb810a 0x28cc37d8cc8987f 0x13cc2788c289993)) (q (w 0x15cc1c0855299db 0x1aec221849e8aa7 0x3c006812e8887 0x33be03b8750825f) (w 0x24a248cc1ad1231 0x106c1c5807d057a 0x230c24f84a11476 0x192c4fa893d06b6))) (q (q (w 0x12b454b8a331156 0x2045e94cf18236 0x28ec207841b0716 0xd6c461849f0942) (w 0x22ac32589f5127a 0x2f4e08d84ad1466 0x33ce3a8856f0e9d 0x1294581cb030bed)) (q (w 0x2f4a67ac5ff13ea 0x1e4442c881d0f72 0x1cf41f887f499ef 0x33ee23588a899f3) (w 0x27d44658443152d 0x27b625689ec8887 0x2a5c35684970891 0x28d267ec8cb13ea)))) (q (q (q (w 0x7e267fc00b03f2 0x34062ff82d31266 0x17fc60e8c3f0aa1 0x34161f088ae9a07) (w 0x17fc676872d05a9 0xc9426189089a0f 0x2c42684c5ff0646 0xde43e14d0b8bfe)) (q (w 0x33c43c24d0d810a 0x1f9c40887a71052 0x344625587549a1f 0xb6a689c39f07fd) (w 0xb6a68ac72d187e 0x345e2ff8c3f025e 0x12de25d84b70d21 0x12ee18789f91039))) (q (q (w 0x1e9c4148bd30f09 0x49c2214d199022 0x1e0408d84429a37 0x34760f18a408887) (w 0x172a68fc1e30a91 0x1a1a690c4eb09ce 0xe4c5614d238242 0xb4a561c5e50bd2)) (q (w 0x33b439685ff187e 0x186c07684489a4b 0x172c1ae8691080a 0x12a425385f70b5a) (w 0x22bc448890b094a 0x349e2ff872b13ea 0x230c0788157024a 0x1282694c64b12be)))))) (q (q (q (q (q (w 0x28cc455893d0716 0xf5c0514d2b8952 0x306c67d8c009a5b 0x302e0028c0a9a5f) (w 0x27ca68bc72d1a2d 0x3162698cc0108d6 0x345262cc009001e 0x1cb268ac5ff05ea)) (q (w 0x1c09a4d3384f2 0x1bc43fc4d35800a 0x34e609387e29a6f 0x349e040807d1a4d) (w 0x332a69dc98f10e5 0x14a42ce4d3d8716 0x3d631a80f49a7f 0x85a31ac917042d))) (q (q (w 0x333248bc18102fe 0x4ac47e4ccd848a 0x25ec1474d41825a 0xef426c8b6c92f7) (w 0x350e4138c4b0a82 0x127a6a2c1d914b5 0xe1254dc4a11536 0x132c58143858bfe)) (q (w 0x1342581c5ff094a 0x1c3458185d1140a 0x232c4518cf511d2 0x156c4184b0388d6) (w 0x3c3494d47905e 0x301a6a4c00d0012 0x3c3474d4b83c6 0x23fa6a6c00d0012)))) (q (q (q (w 0x23fe3de885d103e 0x19d633a871b12e5 0x26da6a7c4ab10e9 0x17fc5fb49b784ae) (w 0x354e0d68b229aa3 0x940d28ca5014d 0x96565850d005a 0x29e169824b051d)) (q (w 0x2982652c1a516d9 0x58c5e94a6183c6 0x355e2568a069aab 0x128a598c40b1661) (w 0x29826acc12506fa 0x2d6c61d8d5b84ae 0x75c61f4d5d8922 0x35860d68bd89abf))) (q (q (w 0x21a2503c4a5140d 0x317e40487f318be 0x14641bc89810a81 0x1ff4401880d0042) (w 0x13f41858259049e 0x22d41448ae5051a 0x1cac36888ed035a 0x146626d8a331366)) (q (w 0x14643f18d4b0fcd 0x146651989b309b6 0x14644038d5b0fe1 0x23dc39588ed18be) (w 0xbc469245199466 0x21cc367880c98bf 0x1eba692c82110c2 0x252c4ab8d250c16))))) (q (q (q (q (w 0xa9c62f8519129a 0x252e02d82b1055a 0x1502692c4db180d 0x78c12b8a41184a) (w 0x28cc4d9872b0dfa 0x15846ab8796984b 0x6040f2861b0d22 0x150429d80b7080e)) (q (w 0xcd41bc89f90942 0x136c51989b3127a 0x1e126a5cb6f0616 0x352c687cd0f02c6) (w 0x34061778d009a97 0x139c45a83571a95 0x1cac36881ad09fa 0xa241258d0109b6))) (q (q (w 0x30ec39588ed035a 0xac415682a70a32 0x14665eb805b1296 0x1ca41eb898b10d5) (w 0xde42558adf16a6 0x16bc2e6850f010a 0x1464436882d10de 0x17f4386869f1876)) (q (w 0xa9c156894b1146 0x342a28cc05b0562 0x1e240ed82ef054e 0x309454385411002) (w 0x28cc49e89b31896 0x1fac425885309b6 0x16c28c8827109a 0xac44a445199296)))) (q (q (q (w 0x14664a585191317 0x252e15382ad1ab9 0x309651988f700b6 0x47a680c11902ad) (w 0x355c5ef4d4b84ae 0x1a7c67b83790772 0x25fc51985fd127a 0x358e2708c249abb)) (q (w 0x1c7c61d82af10e5 0x359643a82dd05da 0xa9c10981db1a15 0x33da6b3c3090456) (w 0x2146b3815d02ea 0x192c33184ab1aca 0x30fa67bc82f10ea 0xa9c5848d0b09de))) (q (q (w 0xca40124d65855a 0xee41de83d717be 0x359417780851aae 0x3572012c37900b6) (w 0x940ae817502f2 0x192c3318a33127a 0x358c67b85fd0d3e 0x16c26e8519184a)) (q (w 0x2f7e1778d64804b 0x2f7c02d80251a1d 0x9626e8519184a 0x28cc47b8d5b1001) (w 0x943f5805b109a 0x2a1c2708852984b 0x30945ef8789109a 0x944138a33127a)))))))))) (q (q (w 0x21ca012c51909ba 0x2a1e43a887103ea 0x2f7e41881f51065 0xac411588d51019) (w 0xbf433c83091206 0x181c54381751296 0xb0a46ac60d0c16 0x355c12b86bd0c4e)) (q (w 0x20343ca898f024e 0x16c46a82b10fee 0x18343058607150e 0x94306860b17be) (w 0x46ac0251316 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406538375),(6,125356406538379),(7,125356406538387),(8,657604719695413264),(15,10847144907794660253719),(18,70730388623154271654977664),(19,109412682498185),(22,127008760782983),(38,128451098641342737766514699),(45,1425454),(49,16616688715103144019930474951534026758),(50,1666395640982986802),(83,767598389157479723068165505046),(93,8117414157133615882380),(122,118477903405421912725274630),(125,188022394642502),(126,968376736504135827),(128,117659959230615),(129,136903627759817),(135,66498926812497295967461516),(138,15089733908563463725062),(139,123615100178949695544115210),(142,576511334804840477),(143,21270183481367067735327128900281384994),(145,111225898334040836727963696),(151,1026919682362540187),(152,12483526811),(153,38690090862208706373009430),(163,1049465169229701263),(181,139105067213032),(182,66498447197151379519078544),(183,544988887132012576),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,98416089710726),(198,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,99515601338502),(209,194620672491619),(217,74962256293718159898493070),(218,100617059377294),(220,127008761110697),(223,819750800968704134),(224,8486326530506415587462),(225,1035927981128999046),(226,1035927981531652230),(227,941322697374892064),(228,7302553858654636807934968194465862),(244,10994520702001000833034),(245,10994736874783114616842),(246,10994736881380184383498),(250,16980582641),(251,128655344124075),(252,128654538793098),(253,128655344099466),(264,1360181098931675174),(294,11437247068317661093903),(302,11289668611578937106450),(303,1026923531660058792),(306,102266796671155),(307,100067639189650),(320,9335178537559492624589),(329,8412557571359268733078),(338,100067437764751),(348,13208332681419164295238),(349,74962256293719262833090758),(350,14351864157160289263626),(368,1126029114627170474),(370,14020102025498824810556),(393,396364598112100366),(396,14794739153262386675778),(406,9187582063123053093072),(407,61479310120979048118855463603131711554),(411,12027664488512367419398),(412,12027736546106405347334),(413,12027736550504451858438),(414,76473708756678421285134516),(416,1040453574210543817),(421,8560329705974331457736),(422,569519521424225368697598492872),(424,999917878962192582),(437,1121528813870252208),(438,8892357585753643548848),(439,1117024664621293736),(440,1117024664621359272),(442,247614305056168015007240699910),(447,12175328513094859710474),(450,8670987650768647307402),(460,9224435015574619922637),(466,132505043869801),(467,121505699700874),(471,576529479901216860),(479,188022394642454),(481,619042866131243591819385503887),(485,69823805015482679726301350),(498,927820695659610193),(507,579423041480217957366827696266),(509,1026937277300465809),(512,131955691233424),(514,247614305056154502556540813318),(535,138554908500148),(537,70370489188366),(540,76473782525637020488368316),(541,31131869213123432084062222),(542,121509726724252),(545,460560847443929815417161728032),(551,8412692696942356586638),(552,96768767647783),(556,8191327264457341853834),(573,2434136767347830231678982132613144),(576,14020088512500718198876),(579,1121521666105114777),(580,125359158403281),(581,136354006221005),(583,136354006220952),(584,100067639099446),(602,123315045737123898500644930),(603,123314123386407213708361757),(605,1053912687723536451),(606,4722929486154749444125),(607,247725469443760142),(622,1917155),(623,1884387),(624,16980074649),(625,117659959230487),(635,1085494518957662409),(641,128106460790951),(652,70730646954145691930575001),(654,2535600816102142132265419658395682),(656,13282160193960348811304),(657,891425031574052344718489354278),(661,1121523315976298665),(662,1135044011470029001),(664,623997044287575777868986876104),(665,1117020816129196200),(666,1117024664621220008),(668,2974031),(676,576493741612023834),(678,9261323982526869790862),(681,9335110973667195592874),(682,1126029113016270957),(686,9224214310052397531275),(692,132506990485680),(693,139104999932085),(694,13429788193594314162220),(699,138554573168874),(700,131957302051020),(701,138554371817693),(702,138554573168781),(719,15772401851),(728,1139548160517439669),(729,67133518578305132504567109716080394274),(731,1666400588180938805),(732,13724936103172250435636),(733,36574175493945280184918033),(736,9224489064268377325748),(737,136355885252788),(738,1135039055613829232),(740,63145469524914422804438884659992690768),(743,38690090862204860565749792),(745,13624279181),(747,16711983320),(758,132506722107537),(760,9663946777),(766,3473536),(775,14351864145614343323654),(776,69521425946094037854437510),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(782,2515296122368525333366585419956258),(783,229255959691314),(784,4612231007314788188185),(785,3837386676579804241942),(786,3514655),(787,3547451),(788,38690238400125903772926012),(790,14499591248083033849922),(794,576486593645559822),(796,3449113),(797,3514649),(798,3547417),(799,3383583),(803,70370891898894),(804,2351232),(805,3539072),(806,3187015),(807,16980361403),(810,2028384577127457100133599765872650),(813,2711851),(816,166578159271950),(817,3547439),(818,3186995),(819,14757656497436332810258),(820,38690090808156164995727385),(822,3947868970543292350481),(825,3547447),(826,1418702610219368508),(827,18136064235225958058344462),(830,13208332681418425950255),(833,80273610948675),(834,14647165200672710262850),(835,2028448957264014187361744988487686),(836,14942313105852063088706),(837,80273610948709),(838,1035908187906162790),(839,1080944184179867760),(840,15052993570294320398402),(841,702641815480746012),(844,262473514573395310948597170186),(845,1085467577835462710),(846,2892111),(847,3481935),(848,3514703),(851,1558296054108479517),(852,116009685147786),(853,38689205310397983312052246),(854,3514711),(856,563012083009773610),(857,132506990739625),(858,2842911),(859,13208413748962376736809),(860,7342218517587398574094),(861,3514715),(863,1116972981198831736),(865,6973711533054597242934),(866,38689205310397983312052250),(867,1053922586415644778),(871,2434166483349566530422012729810991),(872,3449191),(873,2941056),(878,1010267275345448851108805279782),(879,2973999),(881,3481963),(886,9224430485583491883162),(887,8412683685340961161351),(888,68725987016736),(890,3481969),(891,68725986951200),(893,3416435),(894,3449203),(901,999913480377688135),(903,38690238458685894813351996),(904,999912930018443345),(905,4722758341122505392198),(907,5111781311226121239412233716990152),(908,70376865300584),(910,576529479565672508),(911,68727597662268),(912,138554371817676),(914,4722911471757045268505),(915,1116992771535577142),(916,576529479565672540),(917,3440768),(918,125356406628520),(919,15089733922307694616582),(920,1288077326143455257),(924,1085489020191482032),(925,1823994135250690054),(941,684627416971264024),(957,128654538793115),(958,1126002723327918234),(972,235851150450710),(973,1666400589724794962),(975,819735405792378934),(977,837749804301860922),(978,75566497644411818020651146),(980,927821796849270862),(981,117659825143894),(983,12080971872),(985,9187564043226314031257),(987,4722929494952654798896),(989,1288077325875019805),(991,2951834876848168452113),(993,2914918868503589240846),(995,138550546071676),(997,792729752825897095),(999,1085463728873414798),(1001,576487143736950822),(1002,9224430486133851676826),(1003,1058449279075868826),(1004,8191286724913870004363),(1005,8486322025257252274310),(1006,9335178535359059763379),(1007,262466865186225991416331493382),(1008,896312544523829383),(1075,138555109974133),(1086,12322934001327489499206),(1087,8633913992245169733770),(1088,8634076139426289926282),(1089,67103057766500568564629638),(1090,1117019159009239136),(1091,1117019161626460249),(1092,1117024659184681049),(1093,157234122457110),(1094,8670969627573977489550),(1095,8634116676221453066444),(1096,3449209),(1097,12483035163),(1098,1026940026482163865),(1099,188568391827470),(1100,137451504312490),(1101,38690090862204860297248800),(1102,13872496542763753201752),(1103,38689205292379183065022478),(1104,38689205292379183064989710),(1105,3383424),(1106,74962256293719262832951494),(1107,1139544862318485724),(1108,70376865300568),(1109,576514084792041504),(1110,2891904),(1111,576514084523606048),(1112,8855473062466563088465),(1113,3481959),(1114,576519583088295974),(1115,247614002861602096447494873094),(1116,972895730972352647),(1117,8523422700980246069390),(1118,68916963049800271264268430),(1119,563012083009781840),(1120,576522881690370096),(1121,3547423),(1122,1058448728514674830),(1123,11142297321521979711530),(1124,1080949679992873053),(1125,3506304),(1126,2547840),(1127,1734183115005916004366),(1128,1288077326143643680),(1129,157234122457102),(1130,579423343600897812195542507617),(1131,13577348635934796931113),(1132,596757225119620152176533700742),(1133,1288082823433101326),(1134,1044962122311065775),(1135,9335178533710799323338),(1136,103914385932346),(1137,1582191371073917348503010435743750),(1138,188022327394326),(1139,963850593868234838),(1140,3514721),(1141,2744448),(1142,3449143),(1143,10589007612394074669088),(1144,8523373161384344993938),(1145,194069976989770),(1146,2842939),(1147,3416379),(1148,2213875024314650247182),(1149,1134987379708313724),(1150,80273610948704),(1151,594245071879327059109264850984),(1152,1040449725382910154),(1153,3481903),(1154,2810167),(1155,157783609884694),(1156,139105000005852),(1157,3449175),(1158,2810143),(1159,3247018808625516978190),(1160,3088727),(1161,157785757507622),(1162,1139540462862303419),(1163,166029410197518),(1164,4722830383871055749134),(1165,1040432131183337622),(1166,1117010367546597430),(1167,316941969755201819257287737366),(1168,3416445),(1169,7896057741189812011054),(1170,16912687228),(1171,12550611068),(1172,14315123807345938333762),(1173,8634076139976448901318),(1174,139105000005820),(1175,12987016787981636993041),(1176,1139548157229023386),(1177,1004406083547447435),(1178,139100771664026),(1179,1058448728581857446),(1180,2580791),(1181,1414163272303042586),(1182,3416411),(1183,8191322757010028044430),(1184,13208332673172088709158),(1185,190221686333466),(1186,2744607),(1187,9187528005075795230806),(1188,16913465473),(1190,136351656714294),(1191,1040432130981970062),(1192,1085463728604979342),(1193,128649773473888),(1194,10469769243),(1195,136354877939814),(1196,1771099121151471960078),(1197,999917329071677587),(1198,74962293209726508034556072),(1199,70370891841550),(1200,16644964481),(1201,1044962122311000233),(1202,16912711773),(1203,8523395675534191108231),(1204,11585118287070851620893),(1205,70730351734181270345859210),(1206,132502963200105),(1207,1135039612953428137),(1208,34155733468823776722681870),(1209,1711436585998450748),(1210,1855553423341846616),(1211,137451504312474),(1212,1364647315633487919),(1213,16624574905800796888285198),(1214,9150431837357522288792),(1215,113259361722383),(1216,2170465435547780508135207559380998),(1217,1693423836756377685),(1218,1693419988130209817),(1219,8191291231259122057351),(1220,1666400589724663858),(1222,170428262178838),(1224,1085492868750647503),(1225,114852675792886373586575389),(1226,9224137733460267032627),(1227,1126029114626760843),(1228,1126029114626662539),(1229,1589841045326987352),(1230,1139543212648317098),(1231,96218408665131),(1232,102261024284723),(1233,1139548159443116093),(1234,111225898279992692725645329),(1235,1139543212648267957),(1236,1666385743700254775),(1237,136355885293748),(1238,1139548157295632477),(1239,1139548160517701813),(1240,932341341543014539),(1241,3416427),(1242,1085495067438088337),(1243,4722848401019082563631),(1244,1044962122311188519),(1245,1080977166776803345),(1246,1135020363916157006),(1247,1139548161054572731),(1248,14020088508102268911676),(1249,69521425950599287017750662),(1250,13577366650333239574576),(1251,29922832695026112912244742),(1252,999917328870465671),(1253,74962293209726508034818248),(1254,968389382498336903),(1255,1630433364417462314),(1256,13872528070710125060121),(1257,13872528072909483859993),(1258,14832787611),(1259,75264635363109006095352008),(1260,12148146336),(1261,14564352146),(1262,8191322725120096723079),(1263,262466865186225991416331452422),(1264,188569935560726),(1265,136905573990569),(1266,819734300642893839),(1267,819750799357165583),(1268,8117409665079062012051),(1269,10589007612394074734624),(1270,4722803380414159495190),(1271,1288077324331466777),(1272,414371851607998486),(1273,8389599320),(1274,576514084792107040),(1275,70374918864922),(1276,576519582350196815),(1277,68725986967626),(1278,247613398214211335395356065798),(1279,1292566082363932698),(1280,247725469443735566),(1281,13356005721448725102666),(1282,132502963167313),(1283,1558366974286356509),(1284,1126034609567867050),(1285,1288061931168702486),(1286,702645114417455128),(1287,1040449725517127830),(1288,1558314197057093658),(1289,67103057766500568564818064),(1290,549710062648836089724047245398),(1291,38689205310397982976507930),(1292,576504186167099418),(1293,8191291231262544846987),(1294,9298244509318241714380),(1295,896335691500381770113010188303),(1296,851280396406726710),(1297,391843407506702362),(1298,247725469443768342),(1299,7637771781922016583734),(1300,13577312604388730871887),(1301,576514084523212829),(1302,106390195037559123547332640),(1303,1040428282691272873),(1304,576509136654090262),(1305,3408000),(1306,1126003273486385299),(1307,12215066678),(1308,563012083009732650),(1309,157232310493198),(1310,576509136654090295),(1311,576493741612089370),(1312,576493191252230170),(1313,70372435574806),(1314,69521425955105635693084872),(1315,999912930287337553),(1316,999913480378728583),(1317,8191286724913869807751),(1318,576490992228941846),(1319,69521425946094587946287304),(1320,132503768924305),(1321,1288077325875019790),(1322,1288077325875019802),(1323,12617908257),(1324,13208413754460270772294),(1325,127558852821161),(1326,136904701657257),(1327,1121530463808970968),(1328,1414189110826254383),(1329,972895731106103367),(1330,1040450275608486035),(1331,968388282986668167),(1332,190221686227003),(1333,1612398074985767010),(1334,316941969902744246100085178385),(1335,134702389682322),(1336,819750800968704143),(1337,9224435015574619799756),(1338,98416425255046),(1339,1012721393541574235948188811274),(1340,1126002723126485146),(1341,9150404799260976144438),(1342,1040450275608510671),(1343,1121528814205984976),(1344,1288072926284955665),(1345,16617114724944771795730637837180223498),(1346,2842752),(1347,1053910490579599466),(1348,128654538793103),(1349,9298244509318241714379),(1350,1504245711217672239),(1351,138548935098401),(1352,157239759601690),(1353,190225914150986),(1354,1139543212648267963),(1355,70370891874326),(1356,576529479565582396),(1357,856684733725530249477381898246),(1358,190221350682683),(1359,576490991020883993),(1360,139100771729578),(1361,157786093273114),(1362,4722929496602325114972),(1363,8633913996085943459883),(1364,70374918905882),(1365,1139543212648169617),(1366,265742616732319766),(1367,83021718093850),(1368,9335178535359059812509),(1369,792729753094414482),(1370,1630361895557636173),(1371,247614305093061503154592694290),(1372,139104597409979),(1373,4464503924086947323918),(1374,9150666051479267508390),(1375,76473782548158868056817868),(1376,2271899778577775247328590166507564),(1377,4237315833064222388369022851401518292576829506),(1378,788210208669253766),(1379,576504185160417297),(1380,10551893426970166534161),(1381,8523413684433464967302),(1382,103916064104594),(1383,111225787599529900205940815),(1384,132506722107561),(1385,2068998919981883390543564107759622),(1386,75264524642109967228846280),(1387,999917878961684563),(1388,576490991020908569),(1389,70372704051222),(1390,190223900885021),(1391,576519581544865806),(1392,3039579),(1393,544757697290793403921059741836),(1394,170428262178854),(1395,508960090381549647),(1396,9224214310052061986962),(1397,38689205310393581574504470),(1398,1053944573828915243),(1399,9224218816400803995787),(1400,999917878961135687),(1401,1058449279075721355),(1402,1139548160517701789),(1403,5111781311226121239412233716981960),(1404,127558852821063),(1405,1139536064882999453),(1406,576517383058546767),(1407,112443752373287389384835154),(1408,999917878961135639),(1409,5132046384227359382542358516867159),(1410,1292591922296774670),(1411,76171551088751611135893706),(1412,8560329705972183711912),(1413,1121521666105204940),(1414,8560329705974532849870),(1415,1139547609687875765),(1416,9224218816401273946282),(1417,70376529608786),(1418,1612416766616059942),(1419,108208048433055081739894822),(1420,85220741349398),(1421,16980467934),(1422,968391031765778567),(1423,1040455773166624934),(1424,69823804979453883109982342),(1425,170430141227046),(1426,125908511481958),(1427,3039360),(1428,9224218816399394660499),(1429,13060772240176380764199),(1430,1288061932712230937),(1431,132506990731433),(1432,12766687180663011598369),(1433,414371851607916558),(1434,1044962122311327951),(1435,132505111232681),(1436,1040449725315375251),(1437,1035927976296177703),(1438,9335174029561080512725),(1439,8191286724913869758603),(1440,76171219020329538498928782),(1441,1121528813870399654),(1442,576504186167099414),(1443,1540279456911474743),(1444,190221686292539),(1445,846849518089030855946956030024),(1446,106390195055573522660458525),(1447,131951865233435),(1448,391843407506702350),(1449,12322934001327489499150),(1450,9298285045013624406186),(1451,163425616307353245215308726278),(1452,1026919682966675591),(1453,102266662355002),(1454,1026919682899566760),(1455,9224218816401273733266),(1456,56826413423925238221193362),(1457,842269349062525062),(1458,9224218816400871252138),(1459,9335169523759611076788),(1460,1135039612953886896),(1461,11745444009),(1462,127008760971335),(1463,138548934877277),(1464,9150287705671201398812),(1465,1130531065322496166),(1466,102265051127866),(1467,1139543212648366256),(1468,1504261104783188038),(1469,1504261104783187982),(1470,1504311682250915854),(1471,8670987641421523443850),(1472,7600878270131204579382),(1473,56826413423925238221193367),(1474,1035927977034801206),(1475,9335151511563211866299),(1476,1139542659670909103),(1477,9335178504020361101482),(1478,96768768680078),(1479,9224430507025579335855),(1480,1053969871657287846),(1481,8412566580757278351530),(1482,9335178535360402374844),(1483,1040445325188653191),(1484,1040455770549117063),(1485,96768768532615),(1486,959381633421082768),(1487,12987016787981905813536),(1488,1053944579198673062),(1489,128655344132265),(1490,111225898316026438285582384),(1491,96768768688143),(1492,231453774987314),(1493,9224425981984065831083),(1494,9335178535360469491900),(1495,1558304301116940314),(1496,13355929156955920621615),(1497,1130522268155568263),(1498,117657945710681),(1499,136353804386393),(1500,1711436585998188573),(1501,190221350682650),(1502,1135035757279961163),(1503,1053925882802675799),(1504,16443400338),(1505,626473225859542490555991883920),(1506,128104850071694),(1507,9298280541963685331113),(1508,1288059731944095769),(1509,136904567341208),(1510,8855364996965891448886),(1511,112163810410637),(1512,927841582420713487),(1513,316942876781513329819408138269),(1514,9335156008563756302517),(1515,1253430),(1516,1612347497450889254),(1517,102265050841115),(1518,9298086833846011830353),(1520,1026921332167008424),(1521,125356607930543),(1522,623996742093045890855978008744),(1523,96768768458791),(1524,1126029114828669134),(1525,137454725931214),(1526,12282347566),(1527,16175112368),(1528,569519521350402341061121892486),(1529,9298276032309361516649),(1530,14020088508102268649501),(1531,9224435015574619635886),(1532,1288061932712206361),(1533,68915413334122701693993094),(1534,1026919682966675598),(1535,1117018063994421368),(1536,136351522816120),(1537,1558304300445851674),(1538,1135024761962668118),(1539,1630361895557521450),(1540,9039904513996642492566),(1541,10470252679),(1542,995384038738034832),(1543,1139544860908814523),(1544,8892272009660383592600),(1545,130302598029450),(1546,62871780364736984255660168),(1547,8412566580757278351528),(1548,203417436569687),(1549,1135043457620181109),(1550,15235186856),(1551,8412526037914667270278),(1552,13872528070710125273191),(1553,1058449279075877039),(1555,106390195001530327400448017),(1556,1139544861982556347),(1557,1062978719843836074),(1558,9335169525961721348283),(1559,1540297598852866070),(1560,1126003273486483626),(1561,127005338452137),(1562,1126024713963167914),(1563,1139513522210095258),(1564,98967322034200),(1565,128654941421674),(1566,70372703862798),(1567,125356406562984),(1568,113261778632782),(1569,8486430115490425069607),(1570,2373289537630070148210128476233734),(1571,1139514072368562346),(1572,75264524642109965081100456),(1573,113256879095883),(1574,70372704051238),(1575,544988887400054809),(1576,12483526683),(1577,1026919682362540125),(1578,579425458483194357151239045287),(1579,100953939941889616323723278),(1580,1026919682362441744),(1581,968367938397724810),(1582,126455918166118),(1583,1139533313822064808),(1584,113256140496911),(1585,238048227287062),(1586,14942159963120948363279),(1587,103365838373009),(1588,117660227911766),(1589,1288055334098911249),(1590,113648325166628989158883414),(1591,7707939635849688871640516262543420),(1592,9224218816401206624403),(1593,1914089222441812010),(1594,12987070839973862440977),(1595,932341891634380939),(1596,8892294512816187367510),(1597,4722803382616336891921),(1598,132503769047200),(1599,14362550358),(1600,96768768655375),(1601,963874235381686358),(1602,1693419988130340967),(1603,170434436194342),(1604,4612122911575667638294),(1605,9335137998015349260457),(1606,1558298802887548957),(1607,112443752373287389384572978),(1608,32439284269078),(1609,9150548914451669524596),(1610,576493741612130330),(1611,1139543209359564969),(1612,70372703862806),(1613,136903560331350),(1614,1288059732145324039),(1615,1085485169819435024),(1616,132506722099345),(1617,767614100285683728870908674075),(1618,127008760193063),(1619,1139543212648169648),(1620,963849490866233359),(1621,8228189223007846523046),(1622,139105000063157),(1623,1666390692912054322),(1624,995365892903338016),(1625,936862535235256395),(1626,4722911480553876881456),(1627,576519582752784426),(1628,576519583088328746),(1629,1288072928097067040),(1630,14362820694),(1631,1135043453593067613),(1632,9298275971834409844768),(1633,75564800543957033653895190),(1634,6973711533059362496566),(1635,12987084357369814777888),(1636,70376529518642),(1637,262473514573395310948597170203),(1638,1085494517682217105),(1639,78623671582742),(1640,1004420376393031823),(1641,9297861645066738270240),(1642,932341891634348167),(1643,188022327369750),(1644,3288653839),(1645,936862535503691847),(1646,576508584750481434),(1647,576504185160384529),(1648,932341341542989959),(1649,1080977169931051089),(1650,14942159963120948437007),(1651,131950053400672),(1652,1121528812259319953),(1653,1288072927291637782),(1654,139103590383803),(1655,1080943082922696719),(1656,2596396046594157233916535447486493),(1657,9335119933581074186256),(1658,626465064429398233669505318944),(1660,8855256889684113629238),(1661,576527280542326871),(1662,4722803380417850507286),(1663,9224425982534224298131),(1664,1288061931168702478),(1665,8707921674062632747176),(1666,4722875442959758254112),(1667,76472786185261716124008602),(1668,139103590670492),(1669,8228094636420958159018),(1670,3947959054630467665946),(1672,1134986277444886544),(1673,995410430440046736),(1674,76472970810329540158881946),(1675,8412719703144877326492),(1676,62265435670818483729719328),(1677,4722803382616873984032),(1678,4722848400468722704410),(1679,4722848401019082498074),(1680,1693423836756484184),(1681,2028448957264014187361745592467462),(1682,1630361895893065770),(1683,189337447868810433212198995539928129995192305149280271),(1684,23112481429298148585473510197745133056052875755534),(1685,576514083785015322),(1686,5903611203607747166289),(1687,76171477031522498438242391),(1688,9150395800860230426711),(1689,134705476690088),(1690,12483518599),(1691,9297978721614015414304),(1692,102266795638811),(1693,9150639005139001606187),(1694,262473514573408822846990909467),(1695,1085494517749383337),(1696,842259452384034912),(1697,7343059290291214216452109213450254),(1698,15503999145),(1699,8855491110951476633678),(1700,1026919682362540060),(1701,2596457944502815885660049713217570),(1702,1080989266975457392),(1703,1135035756072149085),(1704,8707921672963121168558),(1705,1396172515172605999),(1706,38689316013368326393970717),(1707,1558304301452484637),(1708,190222692925451),(1709,1414189110826295343),(1711,1049464069583937707),(1712,13208350699117684908079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18344a487b310f1 0xab43d7494b8c0e 0x85c0d28d429317 0x19e4481869f0dc6) (w 0x78c413808514c2 0x1ecc427467984ae 0x1ece42989490c0a 0x21343f586791001)) (q (w 0x19e628c805b11aa 0x19e401284e11295 0x1eca46ac4dd0a32 0x9433c88d509c2) (w 0x33c2012c4dd0a32 0xab4600451982c6 0xbec60e4679854e 0x23562d68cfa8f67))) (q (q (w 0x252e15682a71839 0x23be25688ef1475 0x263e0b181690e69 0x2e525efc2fb1801) (w 0x5e41844c2585f6 0x21ec4b4879499e3 0x21e24b4c80d10e6 0x21c267bc60d0c0e)) (q (w 0x203a67dc80b03c6 0x27644c54d0f91a6 0x350e15387ae9317 0x1e326aec98b0486) (w 0x6741244d638232 0x359604287fc8493 0x1e2233bc1e30ced 0x2b260ae81751592)))) (q (q (q (w 0x30fa012c29d0049 0x58c5054d6789e2 0x234c51d87809417 0x30fc00683848f03) (w 0x17fc60e8bf709e2 0x35a601282ad054e 0x30742ff8be91a2d 0xe145f48c3e9ad7)) (q (w 0x35aa1c2cc1d0bfe 0xe125f4c2ef05da 0x35a45f48af3054e 0xa9c6b54be9804a) (w 0x966b4802517d2 0x925f4c07b0e89 0x5843c44025855a 0x182c08c85489ad3))) (q (q (w 0x34245ef81e31a92 0x7d43d78b5b1876 0x35ae16e82fb05fa 0x1f1c6008c1b0e1d) (w 0x143c2cd89490ab2 0x26d41fe82b113b2 0x1f1a4dac2dd02f2 0x31a415882a71a62)) (q (w 0x131402d8d6b1a63 0x49c47c4d6d804a 0x1d1c07981e300ee 0x35b442687eb1002) (w 0x35ac16e8c69136a 0xc0401284c500b6 0x1a3c3068a96936b 0x2400781630232))))) (q (q (q (q (w 0x34246a480f3001a 0xbf43d7849116b6 0x26dc61d4d6b85f6 0xb741538a2116b6) (w 0x207c28c8792936f 0x14663fa87bd10ba 0x174454785810bd5 0x25a423589f509a2)) (q (w 0x23a4313870d0e36 0xac4465864b1146 0xb744db89650a32 0x13146348d6b19ee) (w 0x49c30285488a33 0x2004427885303c6 0x26d46b58519109a 0x1314634805b05ba))) (q (q (w 0x2fbc5ff4519804a 0x25a43058b0292d3 0x2b6a4b4c1f5054e 0x1a6c5ad860b01e6) (w 0x25a40fa82a70cf2 0x94262851918d2 0x18c1be804c8cf3 0x65c12a81ab0c32)) (q (w 0x8bc530821705be 0x23dc48188f9045a 0x190432280770cda 0x5e444587890e8e) (w 0x3cc093815d02ea 0x1fac4008d5d03c6 0x211c3d68815109a 0x1314634805b0cf2)))) (q (q (q (w 0x1314698404d804a 0x9402680639a86 0x2e5446a8c00809b 0xa9c15889610bfe) (w 0x146401284c518d2 0x34ba116cd43009a 0x31a467b82a70562 0x18146a5422f898a)) (q (w 0x2004427885303c6 0x1eb440a884d0fd6 0x134116822f108e 0x3542026c02500b6) (w 0xa9c681422d8f66 0x15bc11685f509e6 0x9402680630bfe 0x2d6c079898c809b))) (q (q (w 0x31a432586730922 0xa9c1588961098a 0x317a026c04d004a 0x1eaa026c04d054e) (w 0xa9c15889491a5e 0x350c01284c5009a 0x346c2214025855a 0x9614e8024809b)) (q (w 0x1d82031cc990ec1 0x33f2116c7651976 0x3002117c46d01ce 0xc241208255852a) (w 0x33d4421444382ee 0x2edc17e822f0a33 0x34a2336c209004a 0x1d9c3b187751a4e)))))) (q (q (q (q (q (w 0x2edc336876b0eb2 0x13141048025053e 0x59c61c466d85fa 0xc240ea82950cf3) (w 0xbf433687b382ba 0x1e52336c209004a 0x8bc03148d593da 0x1d5c256804c80c7)) (q (w 0x1e1a026c06301ce 0x1365db804d1456 0x1dd2031cb191a0d 0x39c28c48f999ea) (w 0xa5414d806311f2 0xa7c5db804d05e2 0x19b42628209004a 0x59c0b18756809b))) (q (q (w 0x94336804d00c7 0x15bc597404d8412 0xc4e03b83128a33 0x20ca336c85f1a99) (w 0x345a47cc76508f2 0x25a614d82951a12 0x18fc3608c5309a5 0x342468c80850f02)) (q (w 0x1dc45558732936b 0xf8c4448c0108f2 0x355c4778b9f07ae 0x18fc49e86c1095a) (w 0x23e404287810c82 0x944b489b516e2 0xa7c14d82950412 0x23be104802500c6)))) (q (q (q (w 0x32ea4b4c1271019 0x33d460049b59186 0x11e440649b785fa 0x23e41168cbb1457) (w 0x30e423c8c00845b 0xa5414f829b136e 0x26de4778209004a 0xf8c3a984790e65)) (q (w 0x2a3e26984d511f2 0x82401287b3136d 0x13602688ef05fa 0x3162477cc3f1541) (w 0x12ac3e349b78e96 0x13143d54aab89a6 0x22b45554adb9882 0x49c4f78c389607))) (q (q (w 0x21ea4f7c64916b6 0x30e258cc77708f2 0xa7c14a844308f2 0x110c4568a8e8887) (w 0x2edc2628b190956 0xa5410480251606 0x28ac3b04b03853e 0x77456085ea9457)) (q (w 0xc341bc84eb084a 0x152438d835b07c2 0x22ac08e8d2b1532 0x28ac09382e71146) (w 0x2dc458c84c511f2 0x25941048025176e 0x19e414f8b0319a6 0x4761048025052a))))) (q (q (q (q (w 0x2a3a212c07702b1 0x2f722a4c8ad0956 0x2b0626b84d30956 0x2c6208ec29b0239) (w 0x2112547ca8f0956 0x19b2581c77708da 0x2a3c5604b71848e 0x2dc45f78d16951f)) (q (w 0x23e45b78b9f1112 0x945478aab0886 0xa7c14a811d0412 0x1ddc1178844823b) (w 0x13145db84d30956 0x824012829f023a 0x943d9829b115a 0x30442cd411d8412))) (q (q (w 0x334c4f78c828887 0x27ac65d47b3976e 0x300462084790956 0x943e38c3916b6) (w 0x13143d948ad8412 0x1ece1048025115a 0x30e460089650c41 0xa7c3d982ef0f8e)) (q (w 0xb741048025052a 0xbe433c4621823a 0x824012862100c6 0xf84444411d823a) (w 0x188626984d511f2 0x1ece0b481670e65 0x1dba08ec29b0239 0x351c41a48ad88da)))) (q (q (q (w 0x27be4f98c0093d7 0x351c2f54aab8f8e 0x13408e4ac1906a 0x55c35a8bae809b) (w 0x1ca42c085ca823b 0x29425eec72b1122 0x59c1174bff82ee 0x317e2b78bf698a7)) (q (w 0x97c6238295187d 0x203a12fc2f119da 0xe6c2cd4c47824e 0xff4123888f1202) (w 0x334e15d845e9907 0x55403b81270e7d 0xc842494cf582b2 0x340e3248cf499fb))) (q (q (w 0x1ffc41f81e30fa5 0x117c21589909a0f 0x283c1a18b251426 0x11e45554a1389ea) (w 0x2aae14f82951802 0x25c268cc9f310f1 0x2c946694971810a 0x78c43a4cd38686)) (q (w 0xe0c59f4d1b901e 0xaec1a088a4967f 0x349e27a8343164a 0x2aaa669c4f519a5) (w 0xf844504aab8536 0x13bc28248a1810a 0x34be1a1845e9a53 0x70639680090381))))))) (q (q (q (q (q (q (w 0x307e0068009183d 0x30024bac8a312e9 0x320c5094d3183ea 0x25d46984a13963e) (w 0xa6c0b5850f052a 0x320e555804d0c02 0x2aba12fc29b04bd 0xca46864aaf824e)) (q (w 0x2abc509845f11f2 0x2edc2318209024e 0x2c6c26e81f510e6 0x2bc457f4a13809a) (w 0xc6436c87050392 0x150429e838f0c5a 0x1cac4d986fb0da2 0x284c44384db1466))) (q (q (w 0x17841048a2b1a76 0x20845db84630afe 0x13458d887310c2 0x11dc23c825f03ea) (w 0x59c0828c8308e6 0xde44b8425f9556 0x1b664f6878e8c5b 0x116c23083670925)) (q (w 0x124e288897486cf 0x2af2382c3431179 0x137414f829b0522 0x2aac02686010bb2) (w 0x18b461d429184be 0x13458d8c410cda 0x97c0b3829b052a 0x16144ba462d9556)))) (q (q (q (w 0x21044218d07115e 0xa6c55e8cd3034a 0x59c148862d053e 0x2aac58d84dd18a6) (w 0x8b2148c25f009a 0xf8447c8085160a 0xa7c44488f910e6 0x11e458d8167020a)) (q (w 0xa7c6938bb6845b 0x2c6c26e8291045a 0x97c5558105009a 0x257c040872e845b) (w 0x100c22d80df152e 0x1a24348870715fe 0x1bec5d88541071e 0x21cc51984db1366))) (q (q (w 0x20843e088611a76 0x2c6c5db8a2b110e 0x26ac60485c28523 0x18b60bb81448b0b) (w 0x235446484930db1 0xbf431646d993ea 0x340c08980cf0db2 0x232c31d8a97020e)) (q (w 0x33e0b389f5094a 0x12942fd84f10381 0x20645e9878c8db3 0x2f7c0e08d210f62) (w 0x37c2c286d905fa 0x228c4fa870d019e 0x8240b3804d197a 0x33e14f829b052a))))) (q (q (q (q (w 0x11cc23b84790521 0x8b414f80cf08c6 0x59c082804d0412 0x97c55585e118a6) (w 0x33c026864e819f 0x14a45b440cf9556 0x1342116c2430383 0x97e46588e917ba)) (q (w 0x5a43a582a718b1 0x1d442ad8ba48523 0x19236cc7550e9e 0x1c62397c8710b8a) (w 0x1e346a447b18b5e 0x22c645889c49033 0xa5414e829b1871 0x2efc41f40cf819e))) (q (q (w 0x1d8423687fe9193 0x25c61208b7091ab 0x2e924c9c6071325 0x176462f49ed8c12) (w 0x1c1626287049427 0x19524aecbef12b9 0x13a430e46558302 0x23665f788d88c3b)) (q (w 0x226a555c5dd16a9 0x180c387489b8c16 0x2a663038a988e1f 0x349a2e4c60b0b91) (w 0x182c5164aaf898a 0xb9630382e4945b 0xdb23dbc6050f6d 0xf8c1dc436d97de)))) (q (q (q (w 0x2c1618e8b9c95e3 0x1cbe43b872f10d5 0xafa477c72d11dd 0x213235ec6bd0c4e) (w 0x157c0cb4b718ab6 0x48e2878122973b 0x2e9614d82950f5d 0x2fca5d8c4b30e3d)) (q (w 0x1cd25dfc97513e6 0x259438f473582ca 0x28ea5e9c85110a6 0x1e5c03b8bdd82c2) (w 0xbb46004bdf8eaa 0x28340af87349813 0xa6c06787ae8e6b 0x335c4094a0d852a))) (q (q (w 0x2efe5df8d1898b3 0x200262fc1bb1579 0x199a3ffc7ff08d6 0x7c45aa40038006) (w 0x2f944ae46678bba 0x8f45f78be292bb 0x2f960ec8abc97c7 0x8d462f82951839)) (q (w 0x263c6b487469907 0x214c2358844931f 0x13f401188b699a7 0x341e0af87889a07) (w 0x306c2e6851118b9 0xa54451870d0cda 0xa5414d8c010536 0xa5414d8c009a1b)))))) (q (q (q (q (q (w 0x349e0d28abc9a33 0x317a506ca0d00b5 0x34c626e8a0d0536 0x13742a58c830445) (w 0x6ec14d8c5f0c02 0x2b5a2a5ca0d1a1a 0x2f8c5064ad788c6 0x1eba2a5c54b17c7)) (q (w 0x320e3d58c0108d6 0x21dc420846b109d 0x1ffe3ff880c9a1b 0x19b462e84931801) (w 0xa7461c4d438536 0x350e14a8d429a93 0x1ebc60084791a91 0x2f8c6a182950536))) (q (q (w 0x2f8c58d8d3097c7 0x8f45f04be38a96 0x5ac14d84ef141a 0x152e2a58be30c02) (w 0x1b62506c169125d 0x21a236cc511134a 0x22c636c886f1162 0x336a4d2c18916a9)) (q (w 0xf845bc4b5587ae 0x2f8e0228bba97c3 0x2eea66dc0b50945 0x2f8c30d4d3186e6) (w 0x6142d54d438d22 0x18450d4d4b8306 0x353604487ce9437 0x272a657c40b195d)))) (q (q (q (w 0xf3418d83230736 0xdcc52349cb9256 0x35461a984fe948f 0xf323eec2790fb9) (w 0x15c30843cd9322 0xca445a461180be 0x1964de80649aaf 0x8a46aec1d5187d)) (q (w 0x10544e64d69844e 0x277220acb1d000e 0x13bc54549cd800e 0x13bc38b49dd95ee) (w 0x34a415d4717943a 0x11640c68b1e8577 0xa2257bc34314ca 0x66455e4b1d849e))) (q (q (w 0x1adc0cb4d29830e 0x26960c689a49ad7 0x149428381cf178d 0x7bc3ed4bc79892) (w 0x263449c893a9adb 0x182430188789273 0x21d45d788349adf 0x1fbc072876c9ae3)) (q (w 0x222c35a8b489ae7 0x1ecc2f887689aeb 0x35de14887ae8f67 0x90c6bcc7b3054e) (w 0x35f603c88da9af7 0x1ce231ac1ad0c69 0x2ffc39e439f873e 0x27643d747399442))))) (q (q (q (q (w 0xabc15487ae9aff 0x275e2eb89d69b03 0x280a5b8cb71109d 0x13bc5844d8386f2) (w 0x5526c2c4ed033e 0x15bc2b44d87920e 0x10f618d843c9b13 0x362e413860b1065)) (q (w 0x36363d7860b1801 0x78c69d860b1099 0x1eca6c7c2b700b6 0x319a6c8c15d18ce) (w 0x46c5e44d9382ee 0x1dd43ca87f71b2b 0x2b7656e87849b2f 0x18d26ccca3b0f09))) (q (q (w 0x6b439e4d9b810a 0xf8c5364d9d8e9a 0x1f2e0de87ca94db 0x4b409581891565) (w 0x298e2018a629b3f 0x116c22f84030d71 0x209c30388348d73 0x368e4a288da9b43)) (q (w 0x20d44178d470a79 0x2dc65b888529a8f 0x3696096812b0f51 0x29b26d3c0e519d5) (w 0x8ac1084a6d82d2 0x21ac0d687f48423 0x21ac6cd87f49b53 0x33dc67388529b37)))) (q (q (q (w 0x3944838cea99cf 0x33de1218c3e920f 0xafa6d5c9bd1065 0x226414946758cea) (w 0x89402d42938bfe 0x27864f084489b5b 0x11324bdc1ad12f5 0xcc4226490d921a)) (q (w 0xae01581c29b5f 0x36c615782a916b9 0x51c1124db397de 0x102c56e41478446) (w 0x2f6a56ec825106a 0x36ca5edc1551116 0x36d602d8db3847a 0x10ee3f4843b1079))) (q (q (w 0x2c42330c6610425 0x36de2ed82f10552 0x239264dc2af1935 0x24b461f4db98662) (w 0xbc41578db70552 0x36ee03c81589b6f 0x50a4e6c0291399 0x11dc3484dbd80ce)) (q (w 0xe542c54dbf88e6 0xf9c36086f309aa 0xf6425484d49b83 0x3716070861a9b87) (w 0x2de20e80b70d0d 0x2ae21380ab0d0d 0x52a20ec4c51a5d 0x1834117409f813e)))))))) (q (q (q (q (q (q (q (w 0x3384049818a845f 0x109e4b583d48317 0x30bc2d7891113a1 0x1bb62ee86ec9223) (w 0x11324b5c033084d 0x23b4485828f194a 0x273e26d89ce93a3 0x17da568c52f15a1)) (q (w 0x30be2ff85bd04f6 0x128a652c4db10e5 0x245fd46b58d6a 0x3946484bfb801a) (w 0x9ec4f18c3e9923 0x2a240028bf09a5f 0xaac61f4bf183f2 0x88c02d42ab8566))) (q (q (w 0x371e114805a8567 0x2eba6e4c3130ed1 0x8041604dcb8d76 0x95c4f04207840e) (w 0x2786462805a8583 0x104a6e6c4a5175d 0x21402d434d869a 0x49c35a88d29b9f)) (q (w 0x374e48588e49ba3 0x29ca6eac56f0871 0x1412539c54f072e 0x2c8a1a5c34b06ca) (w 0x102c5a543659886 0xdfc32d81ea9647 0x128c0ff804b071a 0x1aec16182bf1692)))) (q (q (q (w 0x16ac38086ff0c4e 0x181441a437f824e 0xabc1548c408cb7 0x2d2e15887648dff) (w 0x28ca6ebc6ad0899 0x3564691461f8c3e 0x24f425884af0946 0x28cc4fc83330656)) (q (w 0x2c4a691c3790e26 0x15026ecc4eb09ca 0x348a6edc181030a 0x102c3898dd90616) (w 0xde451989b31bb6 0x56c1d9844c9a47 0x5943b34dd98946 0x37761778d929bb7))) (q (q (w 0x166a6efc4df16fd 0x2e4c5b24de187fa 0x1eaa5c9c1f1047a 0x378e0f88c79145e) (w 0x1d9a6f2c2ad182d 0x57e3c382ad02be 0xa9c3b38167106d 0xc24177815e9bcf)) (q (w 0x32f46f387ab0482 0x30fc618415f82ba 0x1d1463f8dda997b 0x176c65e415f82be) (w 0x181442188450552 0x754634883b0c12 0x376e2558844997b 0x34b26f3c2a716c1))))) (q (q (q (q (w 0xde45364d2d80de 0x37a64bb87aa94db 0x1eaa6f5c2ef05ad 0x181438e4ded85da) (w 0xac1114def8ab6 0x46c54b402b844a 0x37ce271895e9be3 0x25da6fac0cb04cd)) (q (w 0x32f43d58a970226 0x176c0af83090482 0x178449384e305e2 0x18346f84cbd98d2) (w 0x32f40bb88370f0e 0x57c634892709c6 0x76c6184cbd8bc2 0xbc42ed815f0cc2))) (q (q (w 0x1d141198ca918d2 0x249c27146618fa2 0x31a42f08cbd0cc2 0x13740e88b088cc3) (w 0x27ca65ec5dd16e6 0x19844228c7f176a 0x57c1068df29be3 0x1f4463f88450c0a)) (q (w 0x48c41f420d8cc2 0x1bd463485dd197a 0x198442286050bfa 0xabc1548c3e8247) (w 0x48c6188df11086 0x1fa40d6883d041a 0x48e63487d11076 0x48c27188cd0519)))) (q (q (q (w 0x211430287e918fe 0x2ec442141238cc2 0xbbc6f682af0f0e 0x2114634812305ba) (w 0xf8426b41238cc2 0x301c2d184a2841b 0x6f4670466186f2 0x31fe63f84e2919b)) (q (w 0x1cac47687e9051a 0x37c664d8842997b 0x32f665e8df38c12 0x37cc6708ac71049) (w 0x1d14089805711ce 0x248c11d87d5146a 0x17740f888c50446 0x48c10482b702be))) (q (q (w 0x48e65e81a518d2 0x57c6f98c7f152d 0xabc61f47d58226 0xcf65ca8279067a) (w 0x2622473c2af1bd1 0x239c4218481092a 0xcf4422855b0a7e 0x1cac38d86e30dfa)) (q (w 0x76c6f988a30bfa 0x1f5416a82d70496 0x20fc634857f1076 0x12ac41b47d58246) (w 0x211441f88430902 0x48c451871b0bb6 0x326c63487d51be6 0x1f541578dec8fab)))))) (q (q (q (q (q (w 0x1c6c63748e798d2 0x156c47388431146 0xb7417888450c0a 0x31a4091883f0faa) (w 0x1f562de8b948247 0x89c2ce83c50a11 0x1eac63c8529036e 0xbd45048c2891cf)) (q (w 0x32b45b349238bb6 0x28144ba4ac78bb6 0x57c41b8bb5115e 0x1b8c1bc853e976b) (w 0x13845da4c298bfa 0x31a40918841047a 0x2ed43058836976b 0x2ed40fa8842976b))) (q (q (w 0x239a5dac1231082 0x149452f8b0d0552 0x239c56a4a5f9086 0x210c2ea827f0a5a) (w 0x48c4208bb514be 0x239e11e859c8a5b 0x1c3a52fc1231082 0x143c2c88b6505ba)) (q (w 0x1564091884118d2 0x297c1e4834a8e1f 0x17742ab86010a0a 0x15443878c6903e2) (w 0xd2e63485dd03e2 0xf26091823d1081 0x1c3e5b4850f0e31 0x180c602834b0792)))) (q (q (q (w 0x211409188410a5a 0x7c4387434b976a 0xf2611e88450c06 0xf2411e8b6b0055) (w 0x2ed4091884118d2 0x177444c434b8696 0x8f441d8db08793 0x21041a588430a5b)) (q (w 0x14b4420434b8246 0xd2c2d788430246 0x378a1a5cbb5108a 0x48c42084df0792) (w 0x31a41a584dd03e2 0x7d41788ac68697 0x210426e8c690ade 0x9464943c98246))) (q (q (w 0x210c60286030c02 0x48c420834b14fe 0x211426e85dd09be 0x30c2296cc690792) (w 0x31a426e85dd0a8a 0xa9c5db889a8e1f 0x30142e3815f106e 0xaa4421483b87ae)) (q (w 0xf24387852d1076 0x151459787aa8a5b 0x48c420852d1622 0x31a426e85dd09be) (w 0x3014301871c8a5b 0x2cbc15785591086 0x31a429682dd1bda 0x211426f81231082))))) (q (q (q (q (w 0x13845db43c98792 0x22ac4578ddb03ea 0x21040af8c69106e 0x20f2296c3d70246) (w 0x1ec64f470f9372 0x76c38ec22b0426 0x48c420899d194e 0x20ee1a587d10792)) (q (w 0xaa444dcc6d1085 0x26e628781d90f56 0x228c386871d0b3a 0x1c6252fc64b0cc6) (w 0x76c52f4ad5980a 0x198c41d81231082 0x20941a587d10c96 0x24643874a5f8a5a))) (q (q (w 0x1c3e1de8329042a 0x8ac38785ed17d1 0x155c1b989b90b3a 0x198c350883b14be) (w 0x228c32588cb0e1a 0x21043f48c690bba 0x209429683c90246 0x2622387c34b0fa2)) (q (w 0x312412c8843081e 0x69c0d5883d1302 0x1ec13482151232 0x90c38e87450f56) (w 0x204c41c822b048e 0xf2409188410fd2 0x1cac37e864b0cc6 0x226a41dc34b0fa2)))) (q (q (q (w 0xde429d84db128e 0x16742cd850f0ab2 0x48c42088451076 0x228c386883f0a5a) (w 0x209438785fd0dc6 0x7645d582b49077 0x7d42ce84e11862 0x373244dc2f10bb6)) (q (w 0x282449a89bf0226 0x90c38e87ab03b6 0x31a441d85db1136 0x20fc29681231082) (w 0x232c35d864b0cc6 0xd2c3e888250e1e 0x10ec01284e28e1f 0x1f440af8b091952))) (q (q (w 0x285221dc3c90696 0xa945b982d7146a 0xf445248a4f1512 0x32841218ded0876) (w 0x31a450e8a8b0636 0x1674115870f0696 0x14dc29681231082 0xa9615283d28e3b)) (q (w 0x10ec32748258a12 0x16741158ca10486 0x1c74091884118d2 0x180238ec52d0e1e) (w 0x177465082430876 0x1c3c634871d107e 0x48c420859d0456 0x143c56a443b8a5a))))))) (q (q (q (q (q (q (w 0x210421d85251086 0x15bc44d470f8246 0x2104634859b0e1e 0x1c3e296834b0246) (w 0x301238cc7191085 0x164438c85ad1572 0x210c2878c690e1e 0x48c420843b0a4a)) (q (w 0x20fc3698d608e1f 0x329c108899c8da7 0x192c38686631372 0x20f40d686d31146) (w 0x14b421d850f0e1e 0x1f4409188410fd2 0x37c2108c3c90696 0x15bc3bd43c98c06))) (q (q (w 0x176c656889912ee 0xf24422834b0877 0x844091884118d2 0x2c02e8b5e8a5b) (w 0x2d9c588856f03f2 0x176c0fa82f10a5a 0xd2c10883c9108a 0x48e091884118d2)) (q (w 0x55c0ac80ef0229 0xb543bd82d28423 0xf261798b5c8697 0x1f9c3f9840b1805) (w 0x106c02286868a5b 0x34ac3538a69016a 0x18940ab80190d76 0xd6c08c8a971196)))) (q (q (q (w 0x1a42353c8ab13ea 0x1a42369c46508d2 0x29d21efc3df07b6 0x1c3e46286ed005e) (w 0x1fe238ccd5d0611 0x181c25e471d83ea 0xfa41f78928897b 0x1f46156866c8ef7)) (q (w 0x1efa3f4c2b10ee5 0x21c44188ce306f2 0xa5c61f47bf8ea2 0x20ee14f854a852f) (w 0x1e42420c6bb1775 0x290244dc8750966 0x8e4517494784ae 0xde0e580369373))) (q (q (w 0x72e4ec8b890491 0xc34188853b1039 0x27c45238aea8493 0x3045944a15824e) (w 0x8940e788c4943b 0x28246854a3583e2 0x248c5b34a098bee 0x2245178dde948f)) (q (w 0x28d40f882370122 0x297e1398718949f 0x294a04fc0a1013d 0x20d2050c0f3121a) (w 0xdb2486c85316a6 0x254c425436d8912 0xe761ce8bce92a7 0x213a2afc55f0ca9))))) (q (q (q (q (w 0x31d2544cce307ca 0x30aa37cc6f911d2 0x182c0674ad583e2 0x2bae11e8bee819f) (w 0x1ebc60080cf17d9 0x1702067c29b052a 0x17062ff85f5052a 0xa6c684830116b9)) (q (w 0xc062e082fd05f6 0x19b44db85bb1871 0x8ac11e823b053a 0x1564278829516ba) (w 0xc0668c83010536 0xa6c14a81671a91 0xa743928c388b77 0xa5414d87c70956))) (q (q (w 0xc044a48d190b76 0xa76104829f00b6 0x1bd437e88b10e5d 0x2e92180c5fd0e56) (w 0xe7c1ff429d853a 0xa7414f80ce873f 0x363c3058800819f 0x7d46d0429d9a76)) (q (w 0x176c6db45bb9b16 0x1bd62ed89bc8b83 0x184602e894f0c21 0xe5e1ea839707a5) (w 0xa5433686091801 0x1c9641d829f0536 0x95232dc65b1061 0xa543e342558c06)))) (q (q (q (w 0x180c3e3425584aa 0xa7c12a48b19802 0x1d4a12ac29b1076 0x363214fc7470c16) (w 0x152c0fa829b052a 0x33c392825503ea 0x9563ee8266819f 0x26fa14ac52f0b39)) (q (w 0x17645d6429b8bb6 0x1c962ee8b8e8a5f 0x309a41dc6071699 0x181c663494f8c1a) (w 0x836306820c937b 0x37024dfc60313a5 0x2fbc1b649d38c1a 0x10e6496843886db))) (q (q (w 0x173a57bc4c515ed 0x176455f45cf8c16 0x24463018910957f 0x2b02308c0570c21) (w 0x1814552465b8cb6 0x2b063048cb4954b 0x2282586c2471af5 0xc3c05b48a18c1a)) (q (w 0x2ca62ee8b92816f 0x1b62298c5d70a61 0x35bc5df46d98c16 0xcf60f8833c969b) (w 0x892180c60b0601 0x18242494b6783e2 0x2dce2eb8d2e8927 0x18421d7c603075d)))))) (q (q (q (q (q (w 0x18346824611800a 0x2e4e2ec8dd4971f 0x2822117c167045d 0x182c6aa4a098bb6) (w 0x2d362e38b4c974b 0xc0219ec5db0679 0xa9c00443018b8e 0xca42264bab855a)) (q (w 0x2ed623585ce975b 0x1c625dfc0f31b5d 0x11625e7c2a702ea 0xb41a180050e0a) (w 0x85a382cb21163e 0x1a8a5f4c53f0dbe 0x33b447746a3936a 0x2fac00648ef85e2))) (q (q (w 0x1da21c2c5ff070a 0x28d24dac0631a0e 0x1f7439649999332 0x26664cc8b7e8fbb) (w 0x26f25f5c52912c5 0x357c2cb499b9336 0xb842b88a730b36 0x1da40728a4285c3)) (q (w 0x4c4028814a8ae3 0x73c0e04051826a 0x75c5174131837e 0x49c3fe413592c6) (w 0x73e2b887ea837f 0x75e003800b0131 0x15c63f58a9f0ed1 0x209c4268b711851)))) (q (q (q (w 0x2ef4486496399ce 0x1bda486c83510f2 0x31ea539c74302d2 0x12ac5524a9f82d2) (w 0x214444285cc97db 0x1a9a601c961109e 0xb8455f46a7895a 0xee45a983e485c3)) (q (w 0x14e629c83b887cb 0x236a613c4ab1069 0x36ec3a34c2b80de 0x230c6be45f18be2) (w 0x20cc54787530d92 0x332634c77502ce 0x1440a240f781ee 0x31b611c872c80a3))) (q (q (w 0x27aa0c5c18b0451 0x16362c6858907c2 0x13fa637c2a70f65 0x24142264c798652) (w 0x3cc3f84905851e 0x31fe067812298f7 0xa52649c3e11015 0x2e0463d42958472)) (q (w 0x111e2248447168e 0x134c26b83dd0969 0x326e15687b29703 0x17ea64fc5af1bdd) (w 0x2a145d7432d865a 0x32a62528aa8950b 0x36b2551caa302a9 0x34fa65ac06f010a))))) (q (q (q (q (w 0xbf44be4cbd8486 0x31420b4cc7819e 0x28ec529877e882f 0x341e07987f69a0b) (w 0x34419c864d0c61 0x424210826d006a 0x190c05c8639020e 0xd623781591576)) (q (w 0x190c00b86390211 0x39425f8159006a 0x340c27d403588de 0x10862ff856a84db) (w 0x14ea066c1010199 0x201a080c38b0726 0x1fca237c80909b6 0xd7c0554639970a))) (q (q (w 0x7b632c81ec970b 0x17642b78399157d 0x11c19a86868733 0xd4c2078407180e) (w 0x136c5d783bd0202 0x1a7c1bc8b7b13f2 0x232c35d85fd0dc6 0x1a1e1c187d88203)) (q (w 0x21ba535c50f14d5 0x2afe29f8cb90ab6 0x13ac2728c191071 0x1d34657874e9073) (w 0x1ccc6298746975f 0x189421247458e8a 0x20da212c8cb0e8a 0xeba60cc7471b92)))) (q (q (q (w 0x15f42a74d038956 0xa44c3454f8ba6 0x174e4c889ca8afb 0x261e3058607150d) (w 0x272e00280931ad9 0x342601681bd0365 0xeba5f2cbe50a0d 0x228c36084d10b02)) (q (w 0x1e242f08b6e89a3 0x147413585b29a33 0x18242e68c210a3e 0x159434485670b5e) (w 0x1cac38f83af0dfa 0x18243c187790f16 0x228c38685af154a 0x1e54304847108ea))) (q (q (w 0x346412f8d190f12 0x1e542d786090f12 0x159623189f284bf 0xb022b3c3430a15) (w 0x165415242c18816 0xa961a18b35163e 0x29c43bcc02f0ddd 0xc9a3c5cb1f1642)) (q (w 0x2c943824a71872e 0xd0c5928a709843 0x22b6456884a94e3 0x1ee2182c305182d) (w 0x305e0c08185180e 0x34665f782a716b9 0x3462697cde50611 0x34662f08b6903b2))))))))) (q (q (q (q (q (q (q (q (w 0x35043638a6d0021 0x89c45d81bd1b4a 0x55403780df09c6 0x1924095811302ae) (w 0x7644ae8bef1292 0x34ec25585709a77 0x252453c8aef0226 0x33c68c82b504e6)) (q (w 0x17845b482ef03b2 0x4ac1678ab28ae3 0x266e23c899a95df 0x1afc5cb8c690fed) (w 0x29b45cb876498d3 0x266c3b887330eb6 0x266e2f084ab18d2 0x4cc41381a5163d))) (q (q (w 0x24442d78cdf0246 0x1fac3b4885101ca 0x13742f089490e8e 0x48c2318a648267) (w 0x12ac2d78bb50b9e 0xd0c10f84268b9f 0x2edc3554911963e 0x1fdc07289110246)) (q (w 0x266c2a485cf0eea 0x17844a481330956 0x2bbc16881ef09ba 0x257413985710bfe) (w 0x5ec17781d9056a 0x34645b4850f019e 0x2fbc6d885e102ba 0x27640ec8b5c8267)))) (q (q (q (w 0x2b643ca454997de 0x25243d887750fee 0x143c5f780cf1b62 0x4cc0bc8ddd02ba) (w 0x4ce2f08b690a92 0x1fac3b4866910a1 0x213454288268ae3 0x1aae04986be8b9f)) (q (w 0xb423d8c5db1261 0x1c62498c2ef179e 0xbbc5ff499b8552 0x257c3718a1e94cb) (w 0xf743484a1f8bfa 0x36fc4fa88af094e 0x29b646588e91b86 0x1aec0908cdb152d))) (q (q (w 0xdcc5084a859196 0x2bbe11e822695b3 0x2da2099c23d0265 0xf8425e4b978432) (w 0x2e4e6c48b92976b 0x103620680ed1bb1 0x109a634c2731235 0x36fa66dc3d500c2)) (q (w 0x14945b44cdf9b8a 0x89c28183d28a4b 0x2e4e5c98ca68a07 0x51a281c5030b39) (w 0x10242d541478b22 0x1bac307868504a6 0x160c2b6861d0dd2 0x11400e8205039a))))) (q (q (q (q (w 0x2f6410b87d306ae 0x17f4459864b0cc6 0x32dc1c78a330df6 0x12cc1d7425389b6) (w 0x15b61548c388813 0x360a2c1c8eb16f1 0x156c204461d89b6 0x15b6157856c8813)) (q (w 0xb9e30282e7147d 0x187a302c0cf09c5 0x95c38f8c95092e 0x12a449446e98b5e) (w 0x78c08f46eb894e 0x1dd40fa8772823f 0x19e2475c60b0c1a 0x574184827f0482))) (q (q (w 0x11c428e85c896f3 0x27cc2e684cf0996 0x1c6c38686c10b5e 0x1dda28ec6071146) (w 0x34b22e4c60711d6 0x84c3ad858b0076 0x4ac2ac8afb027e 0x32b414d8af303b6)) (q (w 0x1dcc44c822b12ee 0x331c5bc875d170e 0x364452883090ada 0x1db40ae80630f66) (w 0xee2ed87690b92 0x8f411a8b8911dd 0x13746a282b4827f 0x1d7601e8c148eb7)))) (q (q (q (w 0x2bce39e80790fcd 0x7640e88cab0b39 0x302c608875c96f3 0x4ec21e8c1302f6) (w 0x2de447789770842 0xbc449383090bb6 0x7bc56386010bc2 0x176c61881f1185a)) (q (w 0xbc409f80cf0b82 0x4fc2638600827f 0x17243b4413f8bb6 0xaa415788ee8843) (w 0x76c47680a68b83 0x6b40ac88cf0c86 0xa6c0898ca8814f 0x10ec13f897712c2))) (q (q (w 0x176c067812312fa 0x17262e0813f05e2 0x212c42785110ae1 0x15c64b088511676) (w 0x290c3fa822f0ebd 0x138c2b889610496 0x48c2e0813f00b6 0x176c2718cc3019e)) (q (w 0x25842e4815d05e2 0x231a2b8c0cf0b82 0x184c0ed862b006e 0x44c0208077126a) (w 0xd6400b8d87014e 0x4242258449015e 0x240c31d86ad020e 0x1da4146866f0ce2)))))) (q (q (q (q (q (w 0x212c3d688150fd6 0x57417885db1676 0x17045db85c900b6 0x181409f80cf0246) (w 0x143c6508744802f 0x6b400b860b0cd2 0x33c091857100b6 0x10ec4774037827e)) (q (w 0x1d32057cca103b2 0x4fc0578753006e 0x134a01bc5710b82 0x19c408a88e9096e) (w 0x1e1428b828d1b0e 0x29c0bb86690102 0x20cc40887a71052 0x310c3a18d8b105a))) (q (q (w 0x57417885db006e 0x17045db85c900b6 0x181409f80cf0246 0x176c0534037802e) (w 0xd4487411580ee 0x4dc08a886d00ee 0xbc401b809b02f6 0x2edc2e4805b02ba)) (q (w 0x4fc06781230b82 0x255c5a240358c0a 0x230c6d3403780b6 0xdc198844b0d5e) (w 0x172402d815d006a 0x33c09185c1176e 0x1cca01ac605027e 0x21403b8765015e)))) (q (q (q (w 0x176c01a876f014e 0x15c402d815d05e2 0xd6302813f0b92 0x48c4a68c530ebd) (w 0xd406785c1002e 0x32f43ee834a802f 0x1fd425283d7152a 0x1b0449784d309ae)) (q (w 0x5c44f381590c7e 0xbc467685db0e7a 0x48c53d8017027e 0x33c3fb860b0ebe) (w 0x8bc09140358b82 0xd405787f50ebe 0x1fac067813f0fce 0x10ec0e54035819e))) (q (q (w 0x138c01a403792fa 0x1e741ba4035819e 0x26e199832b0fda 0x1a7c04d8af10fd5) (w 0x36ec4878abb0c8a 0x48c53d815d09c6 0x1ec3af85c10fee 0xd409f80cf0f92)) (q (w 0xbc4067873d006e 0x32a201bc5c1027e 0x1fd4089829b0c12 0x25f4528897704fe) (w 0x1fdc09182f10bb6 0xde01b80cf0b82 0xf5c21d8cbd11dd 0x18fc3fa86c109ae))))) (q (q (q (q (w 0x25342718ceb1142 0xd401b815d0fd6 0x33c0918a7b0f92 0xd600b85c1027e) (w 0x1ab422583291721 0xd2c125828b0ce2 0x28c201bc5db1916 0x2b1c2a285090652)) (q (w 0xdc4b08c2d1862 0x176c12081d103b2 0x1f7201bc0cf05e2 0x25543d8809b9962) (w 0x33b42ed8a970226 0x17044b08bb705e2 0x5745db84e3006e 0x4fc2e08017006a))) (q (q (w 0x10ec0bb80cf0246 0x2edc271803711de 0x33c2e0813f0246 0x1d4a01bc035002e) (w 0x1dc44b40a78626 0x29a08ac733077e 0x306408a8c530c16 0x33c09f812300b6)) (q (w 0x17045db803702ba 0x23ac0e38cbc814f 0x176c04d834a822b 0x44c362409b99da) (w 0x14bc252827905aa 0x454477809b152a 0x29c074876911d6 0xbc42ed8123176e)))) (q (q (q (w 0x5c06785c1027e 0x109201ac15d006a 0x57402d84e312c2 0x4fc06785c1006a) (w 0x1f4c02d4035806e 0x258469383090456 0x10ec0ed81d5002e 0xc2409f81f90a8a)) (q (w 0x32b444c897700ba 0x1704067897d0bb6 0x5e27082f1006a 0x7d467d860d15d9) (w 0x261a01ac05b053a 0x2c4201bc84d0c1a 0x1762ed82f10faa 0xd440086071a35))) (q (q (w 0xd601b81e30412 0x26e2ed82f11861 0x6ac12c824f1301 0x29e146828b034e) (w 0x1f1a08ac2b10ec1 0xaa40b8c7af0c0e 0x23ba0d5c1f5055e 0xbc4184889903aa)) (q (w 0x71e0d589490bb6 0x176673805d12c1 0x76c0678035038e 0x76c067805c838f) (w 0x29c01b405d806a 0x181c43740a791da 0x181c40a41cb9096 0x291a117c1f51046))))))) (q (q (q (q (q (q (w 0x2084301882305e2 0x76c1248559045e 0xa7632089b300ba 0xc4e4328607108d) (w 0x1740fa80a7814e 0x2a841258a008657 0x190c14e832b1292 0x5740ed807702b2)) (q (w 0x289214ec035038e 0x2a8449a824b0226 0x13745e3432b82ba 0x181c3a34333819e) (w 0x252411780a686b3 0x1740ed80350656 0x2ebc19b40a7838e 0x148c2808ca10a36))) (q (q (w 0x72c6b084db0a1e 0x137436b8697178e 0x22cc37d860f0c36 0x19bc33580a90496) (w 0xaa41468b6105a2 0x60410480cf0606 0x15fc01b81e503b6 0x1744a4822f0b8e)) (q (w 0x1d521bacda1038e 0xbb40b8435986b2 0x83c0898374884b 0x33ac0ac81550102) (w 0xcac0ae80a70c86 0x76c0e38035053a 0x2534303871c814f 0x1dda0e3c0cf0fd6)))) (q (q (q (w 0x1da214ec9490562 0x252414e86070562 0x29c072809b053b 0x33c0ed805d038e) (w 0x181c3fc4035806a 0x34ca02ec0cf0fd6 0x23bc132409b89e6 0x29e12180cf04e6)) (q (w 0x2f1c62e8979118d 0x9cc34d8c1d1162 0x92c01a8209019e 0x29e05382430456) (w 0xaa413241c799ce 0x29bc00581f88657 0x176c5ca87d51622 0x33c4b0832b019e))) (q (q (w 0x29e0e380a70412 0x99413385db19fd 0x71e1048273019e 0x188c29f83291965) (w 0xdac28785590396 0xff46508de10dc6 0xa2c6d083590cde 0x394037808500ee)) (q (w 0x1744a48ce7097e 0xdc4a482b10842 0x92c053830902ba 0x992053c1c7006a) (w 0x9d406781c785e2 0x33a40b84265814e 0x21403b8da106b2 0x9d4132832b9292))))) (q (q (q (q (w 0x182c406436b814e 0x181c40743759002 0x39414e443b9002 0x8b40e5897b053b) (w 0x29c1258035084a 0x8b40b8442580ba 0x10ec33b81ad0396 0xdac132805d084a)) (q (w 0x29c13a82dd0496 0x71c6734265806e 0x29c1328275019e 0xb446b38de0814f) (w 0x368403b811306b2 0x39448388cf1b0e 0xac436784210876 0xc240ae822f0552))) (q (q (w 0xdc2bf80a7006a 0x1740d685c70626 0xb0a0e3c949055e 0x198c33986271946) (w 0x31bc14e8958845f 0x9961ac807700ba 0x9d63cb86070f11 0x90c123826502e1)) (q (w 0x1740d681c70456 0x233c0b38d8082e3 0xccc0e581ad0656 0x39410480351292) (w 0x2fe20e3c05d0842 0x10ec13a811913fe 0xb7402e82ed05f2 0x72c0b88421038e)))) (q (q (q (w 0x82401a89490666 0x1d8202ec9490562 0x5ac484417181ca 0x16fc2fb41c789de) (w 0x15d46c6832705f6 0x36320e5c1c703ea 0x9d60fa8265935e 0xcfc2ce84dd1049)) (q (w 0x32f413a81cb0a4e 0x273c13a429d819e 0x1c2c5f442758486 0x166c287855909fe) (w 0x26cc36882750b3a 0x6b410b865d0cbe 0xdc01a829d12ae 0x33c02e81f5129a))) (q (q (w 0x1acc13242758b76 0x358429e850f0ab2 0x197c4d986d109b6 0x255c0d682170cba) (w 0x33c4a68037006a 0x1740fa829f00ee 0x7d45978264853b 0xbf406c8bc284cb)) (q (w 0x2d440ae898f0f66 0x48c00b837504ae 0x1374132858f166a 0x264414e80cf129a) (w 0x7d414f807704ea 0x3662dd805d038e 0x31bc15384bf0841 0x9d60ec8d8c838f)))))) (q (q (q (q (q (w 0x5ac1ba8257038e 0x7d4067894d0bb6 0x149c0e58264838f 0xca44ab850b0a52) (w 0x233c48781a5035a 0x1ecc09184e3176e 0x36401284c50842 0x82414f8077038e)) (q (w 0x16ec067894d006a 0x2ab206cc05d03ea 0x5dc2108c5101ca 0xbec528815d02f2) (w 0x2bc1ba80cf129a 0x7d42dd80d90412 0x364650827500ba 0x2be2dd805d03ea))) (q (q (w 0x3662ed82f10695 0x14cc18e83690ba5 0x99617d8d8c8397 0x358213ac5db0695) (w 0x1dc36a829f074a 0x95c0d6897b045e 0x2d2214ec0cf129a 0x48c33d840b0d76)) (q (w 0x8246c2878b14c2 0x1294067894d04ae 0xe3c622431383ea 0x169c2d584e706ae) (w 0x3584280853d0a82 0x3bc36a86e70e02 0x136c14e822f01e6 0x95c1898957035a)))) (q (q (q (w 0x16ec06781f5129a 0x8bc13a8374845f 0x29c01a820909ba 0x7d413280af006e) (w 0x76435940a780ba 0x8be2948a5a815f 0x143c6508077053d 0x198c36882171ac2)) (q (w 0x136c29e86e70dc2 0x15641178957035a 0x33c0fa894d006e 0x1742dd80a709ba) (w 0x29e05380af006a 0x8be2cd85690871 0x14f213ac5390a7d 0x6b426d82170dbe))) (q (q (w 0xf5c1bc8274853b 0x21414e89571a7e 0xd412180af0ab2 0x7d44a68037014e) (w 0x255a057c0cf00ba 0x253401b8035053a 0x9d602e81f5019e 0x6943508b6d0779)) (q (w 0xde429f8be90dca 0xdc053803509ba 0x71c2d8403584ea 0x7d41328d8d048e) (w 0x29c04280350ab2 0x36320e3c05d015e 0x7d413285f504fe 0x5743518b7a84eb))))) (q (q (q (q (w 0x166c184837507ae 0x99404282750bb6 0xd42ac81c703ea 0x17401b80af010a) (w 0x7640b54035814e 0x29e158817080bb 0xaa4336860d0f5d 0x258401a80af855e)) (q (w 0x102c4824035806a 0x71e420867082e3 0x9d616f8251057d 0x2ba14ec2471bc1) (w 0x9fc297429f8356 0x252428c82651b1a 0x99614f8961006a 0x1ec449e81130941))) (q (q (w 0x231c04d8bf70cba 0x14bc252822b0486 0x82449685f91726 0x255c2b780cf129a) (w 0xdcc4ce81db04ca 0x25242ec896111be 0x284a04dc035053e 0xd4104809b05e2)) (q (w 0x137c14f894912c2 0x3244210403584ca 0x574067894d054e 0x8bc2ed83750612) (w 0xd402d8961047a 0x10741cf85fa8137 0x49c51181230b0a 0xad408581790222)))) (q (q (q (w 0x14cc1ba82570136 0x15a42ff805d0bb6 0x253411785990b36 0x8f4184815d019e) (w 0x26e01a805b12c2 0x2edc07482c106e9 0x33c4a68123002e 0x4742dd41118842)) (q (w 0x8f4052806f111e 0x47601b803500b6 0x361c08e809d17cd 0x1ec4499811300da) (w 0x3943e58375007a 0x444300817b1922 0x2e4c067894d15f6 0x8f4184815d17de))) (q (q (w 0xa9c21082730aea 0x258401a805b1b1a 0xf604d85ef094a 0x30dc07289f106e9) (w 0x253421e83790276 0xdc184815d019e 0x9cc11e8bef1726 0xd402d82a70842)) (q (w 0xfe42dd84a512c2 0x8f401e85270b3a 0x258401a805b1b1a 0xa6c6488374807b) (w 0x574067894d007a 0x108413f823d0612 0xd402d8d8d054e 0x31545d0403d92c2)))))))) (q (q (q (q (q (q (q (w 0x1b601a805b019e 0x70c5cd803308b9 0xd402d823d019e 0x4445488aee8223) (w 0x136c29e86e71186 0xa6c08989d506da 0x76c036813f0f62 0x9fc01e89570056)) (q (w 0x5740678d8d04e6 0x2fbc5c980370612 0x156401a805b047a 0x2c1201ec9610136) (w 0x37d422e88d9078a 0x2d7c3d88007143a 0x4fc067836d181a 0x8f4184859d013a))) (q (q (w 0x5ea036c03500b6 0x92c66a87b11b3e 0x16b42e185a7160a 0x1b8437e806d0bee) (w 0x2744ab84db0a7a 0x16740ed8d690eb6 0x76402e8b6b03a2 0xf40ce8c97124e)) (q (w 0x2e4c01b809b0ab2 0x258411e8bef0612 0x178401a805b019e 0xf60fa80ae806f) (w 0x325c4b04037806e 0xd402d803d1b1a 0xd601b82f105f6 0x252201bc54916d1)))) (q (q (q (w 0x694146403d806a 0x339c0d5803c80bb 0xf63248035806a 0xd0c35f805f0fb1) (w 0x21ca036cb39098a 0x21b40ed81f11972 0xd1404a83d506e6 0x338204dc035098a)) (q (w 0x254431809b0ef2 0x144c43b409b9a6a 0xca4494823d09f6 0x16ac2138227083e) (w 0x191c143806f0b4e 0x136c4308821152e 0x21cc39586fd0da2 0x319c3a9409d806a))) (q (q (w 0x2be3ca815d02c2 0xca445a81a50139 0x191c15e806f084e 0xddc1be80af152e) (w 0xb2443984db196e 0x1f0441081db03e2 0x1fdc43684c50226 0x272c35f812b0f2a)) (q (w 0x1f6a04ec03500da 0x18940ab80cf00de 0xd427a80071196 0x58c42840af8226) (w 0x4ac05781118f2a 0xf601e8a54815f 0x210c08eccdd0fed 0x2bc4368b391236))))) (q (q (q (q (w 0x304063812b0222 0x190a057c0350226 0xca40798a551ba6 0x210c08883d50fee) (w 0x4b4049805f0c22 0x44c46686bf00da 0x44c067811c80db 0x1c94439411d806a)) (q (w 0x69419484df116a 0x24c02f82290fb2 0x210a09dc03510da 0x4ec35f809b023a) (w 0x3024169411d80da 0x190c476828f0496 0x58601a8cce8277 0x283c19481711085))) (q (q (w 0x8a43ed8427034a 0x2c06580c302c2 0x1f5c2ff80cf0fee 0x302416b82d10496) (w 0x62c0d28a4c8187 0x92c06787f70186 0x30e01a8c0905a2 0x5c604a896b19c1)) (q (w 0x1f5c2ff80c3000a 0xa3a061cc0905ae 0xdcc169824b038e 0x302421383d50bba) (w 0x69408980cf0fee 0x140578ab3043a 0x30c04d88430066 0x4ec0aa409b919a)))) (q (q (q (w 0x26c3ed413b8bfe 0x69410e813b00da 0x2acc08980cf0fee 0x8a2036c0c3015e) (w 0x2bc0368ce10d56 0x984600406d8186 0x26c60482d08137 0x300204dc0af16d6)) (q (w 0x30e5b580af8efa 0x13141498d071085 0x444036811d01be 0x2dac4318c0105e6) (w 0x9cc600406d8136 0x30c03682d316d6 0x30e0b886be80db 0x47601a854b1395))) (q (q (w 0x14141e9859506dd 0x1edc11e88768277 0x30c63b822b07ae 0x21ec2ee88730136) (w 0x5c603685ff0bb6 0xf441b989fb10a1 0xd0c421840b02e2 0x24c63b811d0276)) (q (w 0x177443d84dd0186 0x26c03685ff0bb6 0x2b7c439406d96d6 0x33c566409b806a) (w 0x272411440c3800e 0x16ac4218403139a 0x136c39586fd195e 0xb5c3eb85ff10e6)))))) (q (q (q (q (q (w 0xd4125886d0186 0x210c5938cae8187 0x1f5c68588731386 0x29d4125806d10da) (w 0x1afc13080cb04c6 0x2e9a065c0350186 0x178c43b810118da 0x1f0443088210c3a)) (q (w 0x1cac37e85a710c6 0x136c1bc853b0496 0x47601a85fd0dc6 0xbdc2f98a070f29) (w 0x14ec2ac811d10f6 0x1afc130883306f2 0x1aec06582c70186 0x16b42fe86e31196))) (q (q (w 0x1bf443684db0b4e 0xd4125806d0e56 0x137c0368b7f10e6 0x40403a87528187) (w 0x8042f18d4d16ae 0x301c29d840f10ee 0x136c2d585a70c3a 0x21cc37e86e306f2)) (q (w 0x177439585fd10f6 0x1f0443088210bb6 0x1b44198209056e 0x157203ac035007e) (w 0x21b41258075019e 0x178c58940758186 0x17f4371853b13f2 0x160a061c03506f2)))) (q (q (q (w 0x195c19a86850572 0xde465b81e916ae 0x32e01a872b0da2 0x32c0238a1110a1) (w 0x158c061840f080e 0x1aec371853b0ac2 0xde446585fd196e 0x21cc2ed84db10f6)) (q (w 0x21b403a86ed05b6 0x82415b88611042 0x1d601a806d1066 0x8ec6118a4f1811) (w 0x17740f880ae8187 0x30c2057c1f116d6 0xb1406781f10bba 0xbb45ac40cb815e))) (q (q (w 0x218c04c81d71566 0xb4c057805700da 0x30c2ee81f10196 0x2be15687748133) (w 0x22604680890d7d 0x1bc04d83e310a1 0x365a046c0991066 0x218c0678d2f1bba)) (q (w 0x8ec465862502ba 0x30e01a808d0ea6 0x24a44fc841b13e9 0x84092860f0dd6) (w 0x1a7c31283bd02ae 0x232c4af83dd07b2 0x2084037809b0bfa 0x21cc1bc87c110c2))))) (q (q (q (q (w 0x22405488330132 0xd4061808d0ea6 0xa8414b408990a2 0x3cc07387f70eea) (w 0x355c1e6408d90c6 0x156c2d58877050e 0x3dc43d84030822 0x218c13080d5186e)) (q (w 0x1cac37e84db098a 0xab461f409b806a 0x1b8c1b9853d0136 0x136c3ba85fd196e) (w 0x2c7c3fb886d01ca 0x23442180fd013a 0x87c0ed887310c6 0x24c04a86bf00da))) (q (q (w 0xd404c84dd0112 0x1d4c0b280ae811b 0xc2204cc03512be 0x257c0ae811105e6) (w 0x86c0468099187e 0x218c044806d0122 0x27a2044c03500de 0xbcc06b8141074e)) (q (w 0x34bc39a408d8256 0x2660d0815d011a 0x15b204dc0351431 0x3344012409d82ce) (w 0x2be11b8bfa8153 0x232a061c0351689 0xd446040cb806a 0x39e01a895e81ab)))) (q (q (q (w 0xda07bca550a59 0x354c02d4037847a 0x44612f879281fb 0x47601a8379157d) (w 0x4ee092837b0945 0xee20b2c1210819 0x13745f24171956e 0x83c526418b8552)) (q (w 0x67601a894704ae 0x134a0d5c03509ad 0xd42e841c7806a 0x7a601a85ca83af) (w 0x162a121c0350b99 0xd42c34263806a 0x9fe01a85e484cb 0x1622149c0350bd5))) (q (q (w 0xd42f34297806a 0xa8601a84d4853f 0x260a15ac0350bd1 0xd448f42b9806a) (w 0xb1601a86288583 0x290a163c03513e9 0xd450b42c9806a 0xc4e01a8a3c85bf)) (q (w 0x228a195c0350e25 0xd44544333806a 0xd2e01a864a867f 0x28ca1acc0350e55) (w 0xd42fe4369806a 0xdb601a8a4086d7 0x2bf21b7c035152d 0xd44574375806a))))))) (q (q (q (q (q (w 0xe7e01a88b486f7 0x22aa1d2c0351625 0xd439443a7806a 0xfe601a8a3e878b) (w 0x12ea206c0350fa5 0xd46904411806a 0x109601a89188843 0x34aa21cc0351585)) (q (w 0xd4310443b806a 0x112e01a8c52887b 0x3252026c0350099 0xd461e44bb806a) (w 0x135601a8a8e89a7 0x326226bc03512e9 0xd431a44e1806a 0x146601a89f68a13))) (q (q (w 0x370a28dc0351b35 0xd45544523806a 0x14be01a89468a5b 0x348a299c0351429) (w 0xd43234539806a 0x150601a8cb68a7b 0x1a9a2a4c0351851 0xd4219454b806a)) (q (w 0x158601a861e8867 0x34722b4c035113d 0xd40e74571806a 0x161601a8b80839f) (w 0x347a2c3c0350b19 0xd42e74589806a 0x134601a84d08b17 0x2a7a080c0350201)))) (q (q (q (w 0xd4664458d806a 0x167601a8c4c8b2b 0x287a2d8c03514d9 0xd454245bb806a) (w 0x94e01a82528b7f 0x1ba22c1c0350b05 0xd408f45c1806a 0x1c5858af6806b)) (q (w 0x76c297411f8016 0x172658c88528b87 0x172e2598dcb0195 0x17361788c7d1711) (w 0xad22e7c5af0485 0x95c16442b58b5a 0x17dc2ba8bd48ba3 0x1f9a2e9c1a10bf2))) (q (q (w 0x136c63945e38a92 0x20b441785e586d6 0x76c2ac85488bcf 0x15640ed85470bce) (w 0xd361a68a448bd3 0x21322f5c463067d 0x176c43a83af0956 0xd362ff834c8bdf)) (q (w 0x118c378815d1335 0x17bc439884d069a 0x21d4165855909e2 0x1c84190831b0bd2) (w 0x21ca1a6c5470bb6 0x2324426846b0556 0x13c41a6883f06ea 0x21a42ac81db0bce))))) (w 0x155c5470bd2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(4,125356406538375),(6,125356406538379),(7,125356406538387),(8,657604719695413264),(11,16980295867),(15,10847144907794660253719),(18,14966702233),(19,109412682498185),(21,8486322025807343861928),(22,127008760782983),(26,2535566149850446600698311792255010),(27,1135039612953419936),(29,911215152148320067669962530840),(30,47832447057946),(38,122607828213807),(40,66497856892333821558685842),(45,1425454),(46,170435509936150),(49,85772108308513),(50,916151798998420677817390448690),(54,9150517408498885935224),(58,74961887160650264221007992),(68,1116995523670302840),(70,56523960509000858683441290),(76,463044285080111909486749368353),(77,43433863675930),(78,136899399000097),(79,66498631664601462463430801),(80,3210102802481504583694),(83,1121498565689401367),(84,1004420374916636815),(85,16617236399593237087901235419493253126),(87,8412526042863006523534),(91,2028471242300489109506482273075206),(93,8117414157133615882380),(97,43433863675926),(101,428),(102,529901812135089093925043077267),(103,183),(106,62129386946608),(108,1139539361136001198),(115,2147663886),(122,118477903405421912725274630),(123,856740954015589664296890794010),(125,188022394642502),(126,1396211548909396023),(128,264950301936689644872428437518),(129,136903627759817),(135,66498926812497295967461516),(136,1117024659453222940),(138,136901680381976),(139,123615100178949695544115210),(142,109417084870027133808402474),(143,75264155693711646371971219),(145,14362787926),(151,1026919682362540187),(152,623994626214580098034163835014),(153,1085496165607530621),(154,1040455770481967273),(157,190221015179275),(159,139102583742639),(163,72846525437937515333279914),(175,14362001441),(176,9596829718),(178,12766687287315572318227),(181,139105067213032),(182,66498447197151379519078544),(183,544988887132012576),(184,55497297280407560090479289735984594958),(190,80273610948643),(195,91819019944070),(196,94018043199622),(197,1080992568932999334),(198,124804368777350),(203,14905419600110310195234),(204,92918531571846),(205,99515601338502),(206,2176963524517500731407),(209,194620672491619),(213,1585320401054597152),(217,74962256293718159898493070),(218,100617059377294),(220,127008761110697),(223,113262180548635),(224,9298244509318174343337),(225,1035927981128999046),(226,1035927981531652230),(227,1585320401323098144),(228,7302553858654636807934968194465862),(229,5030634339535307484578848588816552),(231,100065759461426),(235,206716307046488),(244,1693419988130267224),(245,10994736874783114616842),(246,14905446625006609326090),(250,16980582641),(251,128655344124075),(252,128654538793098),(253,128655344099466),(259,1414190210337841178),(262,12987016787981637378080),(264,1012721392766761445256486690830),(278,1135039612953878697),(279,9335178533710866120880),(289,206716307144808),(292,199027308986435),(294,11437247068317661093903),(297,168798166894700920821188868643951332343842),(298,9335178522162370076818),(302,11289668611578937106450),(303,1116978477884383260),(305,1657386792527724592),(306,1657386792527921232),(307,100067639189650),(310,59485062437019639940397353020015870024),(314,1414162722144362522),(319,1711436585663037532),(320,9335178537559492624589),(328,756688859702239265),(329,1711436585126035516),(330,1121528812326477993),(331,1657386792527921200),(333,139104597278907),(334,132506990534801),(335,1711436585663037500),(336,1585320401323032608),(338,596756922740564275981603750065),(341,9261333004571544871083),(345,96768433111086),(346,1711502556964552764),(348,206716306915413),(349,9150666051479267909830),(350,14351864157160289263626),(352,29319698144468883111936022),(354,4612172457770182328380),(355,53332488683552),(356,3691397142),(367,3579082729849385910298),(368,626473226634517448222305796276),(370,1711436585662947388),(371,4612194957624229470234),(384,5111761502069724527681245322559536),(386,8412566580757211185313),(393,48384350666807),(396,14794739153262386675778),(405,391858252860178502),(406,626472924403067043765989015740),(407,61479310120979048118855463603131711554),(409,413),(411,12027664488512367419398),(412,12027736546106405347334),(413,12027736550504451858438),(414,626470203840141374007291535531),(415,8121122904),(416,1040453574210543817),(421,432),(424,999917878962192582),(428,420),(434,767592345192441872949510070319),(435,74961592138866218084008086),(436,416),(437,424),(438,32438948806682),(439,2147696662),(440,1117024664621359272),(442,56630755123279),(445,53332220182560),(447,32040150150964174559526958),(450,1058468521804464296),(459,999912930488664206),(460,9335137998015014084814),(462,13624377485),(463,58830784872486),(466,7785431122),(467,53332488618016),(471,68727597793372),(479,188022394642454),(481,619042866131243591819385503887),(482,68727262249052),(484,68915745429563624255717533),(485,69823805015482679726301350),(486,72846193346994698733568198),(495,123314603015258981840576578),(498,100952906644960378473758734),(507,579423041480217957366827696266),(508,32989308665882),(509,1026937277300465809),(512,131955691233424),(514,247614305056154502556540813318),(516,563016481458970653),(518,26391433527334),(520,128649035112515),(522,118211392749703),(523,14363025559),(526,1040450275608486038),(528,206716307021912),(530,463901001410535438),(531,8634076139426088599690),(535,138554908500148),(537,1745010702),(540,517249969260297448407461202620828797698114),(541,53331481591834),(542,871584749913088801011032358944),(545,72846488427326089379152024),(547,103371644007166285533864018),(549,6510272537),(551,8412692696942356586638),(552,96768767647783),(556,8191327264457341853834),(567,1053968769124950074),(573,2434136767347830231678982132613144),(576,14020088512500718198876),(579,1121521666105114777),(580,125359158403281),(581,136354006221005),(583,136354006220952),(584,100067639099446),(585,66528037625944),(602,123315045737123898500644930),(603,123314123386407213708361757),(605,32989308706842),(606,563003285104230429),(607,247725469443760142),(616,37783396483987488184696920),(617,3959685134),(618,871585959134056320822714048544),(619,8121024600),(622,1917155),(623,1884387),(624,3959685142),(625,117659959230487),(635,1085494518957662409),(641,596754201993319784273983955086),(644,463901001343385614),(652,6174687258),(653,72544035498868367010684970),(654,309521583996789457366903177249),(656,13282160193960348811304),(657,1585320400450592800),(658,9298280541963685781680),(661,1121523315976298665),(662,6174728218),(663,32439284351002),(664,76171514195260714266558664),(665,549707946659221452049334140950),(666,1117024664621220008),(668,68726658097231),(670,2147721230),(672,58830449360938),(676,59380809195562),(677,30226724455986042302103581),(678,9261323982526869790862),(679,76171551088751611135262861),(681,9335110973667195592874),(682,1126029113016270957),(686,9224214310052397531275),(687,18777556488058128429460754557214982154),(688,7785300018),(690,14563647609),(691,1044962121573064870),(692,3579064711049474424846),(693,139104999932085),(694,16711352344),(696,481917599077490714),(699,138554573168874),(700,131957302051020),(701,138554371817693),(702,999913480378310791),(705,58829241442374),(706,8276094665860160089353458796740640),(707,7464550728467797728579036809797680),(708,481918149437284378),(709,1053955568945561626),(710,53332488609809),(714,7785340978),(718,3959873574),(719,15772401851),(728,123314123386399516724035609),(729,67133518578305132504567109716080394274),(731,1666400588180938805),(732,13724936103172250435636),(733,549708249222767296874497179670),(735,4966318099),(736,563016477901807671),(737,94012204048410),(738,1135039055613829232),(740,1135043455740772441),(741,563008782595235866),(742,1139513522210070688),(743,206716575621224),(744,3959873558),(745,76473782548150619974631605),(747,16711983320),(753,7600878272881325686826),(754,59380809392170),(755,8634112167667311427626),(756,9261333004571544739947),(757,14563614836),(758,132506722107537),(759,9261319470127457861738),(760,10552186181290064814102),(775,14351864145614343323654),(777,14499438098204019736582),(778,14647012050793696149510),(779,14315123789751604543522),(780,14942159955973048975366),(781,15089733908562725388294),(786,3514655),(787,3547451),(790,8117414155484147122321),(796,1053968768856514614),(797,3514649),(798,3547417),(799,3383583),(806,3187015),(807,16980361403),(810,247605539200129040543652315146),(813,940910601039015841510602686524),(816,109420552303951541581463578),(817,3547439),(818,3186995),(819,9298240006267967332527),(822,131953476305008),(825,3547447),(826,37783396389387154447810586),(828,810740302104764449),(830,13208332681418425950255),(833,80273610948675),(834,14647165200672710262850),(835,8670969627573507973259),(836,14942313105852063088706),(837,80273610948709),(838,1035908187906162790),(839,1080944184179867760),(840,15052993570294320398402),(841,702641815480746012),(844,262473514573395310948597170186),(846,2892111),(847,3481935),(848,3514703),(852,116009685147786),(854,3514711),(856,563012083009773610),(857,132506990739625),(858,157785422118938),(859,13208413748962376736809),(860,549710667369743574252695142414),(861,3514715),(862,1562782060006227994),(863,1116972981198831736),(865,6973711533054597242934),(867,1053922586415644778),(872,3449191),(873,123314123386405015691821122),(876,61149599567608196705159238151102537776),(878,1010267275345448851108805279782),(881,3481963),(885,14315123814493904764994),(886,1058448728716075162),(887,8412683685340961161351),(888,68725987016736),(890,9261193369337891561550),(891,68725986951200),(892,13614260138479987195921),(893,3416435),(894,3449203),(895,16711794766),(898,4685801187413950132322926469759150),(903,71031291772857638706069642),(904,999912930018443345),(907,623996742093032377856596476104),(908,1026924081214480544),(911,68727597662268),(912,138554371817676),(914,1058470170803527855),(915,1116992771535577142),(918,125356406628520),(919,916151800548483178192161341490),(920,1288077326143455257),(924,8892150391029698576400),(925,1823994135250690054),(957,117269494288329120636485649),(958,1126002723327918234),(960,1288131758478589966),(965,571997215260460429914624344232),(972,235851150450710),(973,1666400589724794962),(975,819735405792378934),(977,837749804301860922),(978,75566497644411818020651146),(980,927821796849270862),(981,117659825143894),(983,12080971872),(984,139100771729562),(985,10201727009),(987,563012083009585200),(989,1288077325875019805),(991,594281948618137126052137533466),(993,2914918868503589240846),(995,138550546071676),(997,1040428282691068039),(999,1085463728873414798),(1000,131953476182128),(1003,1058449279075868826),(1005,8486322025257252274310),(1007,262466865186225991416331493382),(1008,896312544523829383),(1012,136905304703000),(1023,1117010367815032890),(1036,98967322066972),(1052,24832032869),(1053,12987070831177165439005),(1056,235851083235354),(1075,138555109974133),(1086,12322934001327489499206),(1087,8633913992245169733770),(1088,8634076139426289926282),(1089,67103057766500568564629638),(1090,1117019159009239136),(1091,1117019161626460249),(1092,1117024659184681049),(1093,157234122457110),(1094,8670969627573977489550),(1096,3449209),(1097,12483035163),(1098,1026940026482163865),(1100,137451504312490),(1101,1135035759427666013),(1102,13872496542763753201752),(1106,74962256293719262832951494),(1107,1139544862318485724),(1110,1035911484024758359),(1113,3481959),(1115,247614002861602096447494873094),(1116,972895730972352647),(1117,8523422700980246069390),(1118,68916963049800271264268430),(1119,563012083009781840),(1121,3547423),(1122,1058448728514674830),(1124,1053959970750283865),(1126,1040445325121503367),(1128,1288077326143643680),(1129,157234122457102),(1130,7896044216647773003834),(1131,13577348635934796931113),(1133,1288082823433101326),(1134,1044962122311065775),(1136,103914385932346),(1137,1582191371073917348503010435743750),(1138,188022327394326),(1139,132506722107567),(1140,3514721),(1142,3449143),(1143,139100771745960),(1144,8523373161384344993938),(1145,194069976989770),(1146,2842939),(1147,3416379),(1148,9150512885652569923662),(1149,1134987379708313724),(1150,80273610948704),(1151,594245071879327059109264850984),(1152,1040449725382910154),(1153,3481903),(1156,139105000005852),(1157,3449175),(1158,100954604177827252956790798),(1160,4746655843865140855873666691719306),(1161,157785757507622),(1162,1139540462862303419),(1163,166029410197518),(1165,1040432131183337622),(1166,1117010367546597430),(1168,3416445),(1169,1139540460647653546),(1170,16912687228),(1171,12550611068),(1172,14315123807345938333762),(1173,8634076139976448901318),(1174,139105000005820),(1176,8412557568608946045081),(1178,139100771664026),(1179,1058448728581857446),(1180,270248416926449686),(1181,1414163272303042586),(1182,3416411),(1183,8191322757010028044430),(1184,13208332673172088709158),(1185,190221686333466),(1186,2744607),(1189,1859737),(1191,12987016787981905428497),(1192,1085463728604979342),(1193,128658296299616),(1194,10469769243),(1197,999917329071677587),(1198,76171477306278366437310632),(1201,9298240005716868595754),(1202,16912711773),(1203,8523395675534191108231),(1204,136351925075995),(1206,132502963200105),(1207,1135039612953428137),(1208,98967925956720),(1209,1711436585998450748),(1211,137451504312474),(1214,9150431837357522288792),(1215,113259361722383),(1216,2170465435547780508135207559380998),(1218,1693419988130209817),(1220,1666400589724663858),(1221,96767761916000),(1222,170428262178838),(1223,10470162465),(1224,1085492868750647503),(1225,14020088509751603503133),(1226,9224137733460267032627),(1227,1126029114626760843),(1228,75566534713555744942579881),(1230,1139543212648317098),(1231,96218408665131),(1232,102261024284723),(1233,1139548159443116093),(1234,76171551088751605766504582),(1235,1139543212648267957),(1236,1666385743700254775),(1237,136355885293748),(1238,1139548157295632477),(1240,932341341543014539),(1241,3416427),(1242,10470228001),(1243,98967321968656),(1244,1085494515534741673),(1245,1080977166776803345),(1246,1585335794821431328),(1247,1693422187488927769),(1248,14020088508102268911676),(1250,13577366650333239574576),(1251,29922832695026112912244742),(1253,8486434621845811880075),(1256,1042415336882693115867868577814),(1257,15200626076826045120544),(1258,14832787611),(1259,9187577558973267247304),(1260,12148146336),(1261,14564352146),(1262,623996742093032377856596467912),(1263,262466865186225991416331452422),(1264,1058448727910498350),(1265,136905573990569),(1266,819734300642893839),(1267,819750799357165583),(1268,8117409665079062012051),(1269,9298240005716868702286),(1270,13577348635934797389872),(1271,1116991674909696088),(1272,414371851607998486),(1273,8389599320),(1277,68725986967626),(1278,247613398214211335395356065798),(1281,13356005721448725102666),(1282,132502963167313),(1284,76472786329377454425555114),(1285,1288082823701569558),(1286,1585329197751664657),(1287,1040449725517127830),(1288,1558314197057093658),(1289,9335137998015013798062),(1293,999913480378474635),(1296,851280396406726710),(1298,247725469443768342),(1299,7637771781922016583734),(1300,13577312604388730871887),(1301,9150422813660022513722),(1302,12987052816778052313120),(1303,1040428282691272873),(1306,1058448728514699406),(1307,12215066678),(1308,563012083009732650),(1309,157232310493198),(1316,999913480378728583),(1317,8191286724913869807751),(1320,132503768924305),(1321,1288077325875019790),(1322,1288077325875019802),(1323,12617908257),(1324,13208413754460270772294),(1326,136904701657257),(1327,1026924081147371680),(1328,1414189110826254383),(1329,972895727079022663),(1330,132503701790865),(1331,968388282986668167),(1332,190221686227003),(1333,1612416773058781282),(1336,571995401465889127551577735270),(1337,7600707145440663568462),(1338,98416425255046),(1339,1012721393541574235948188811274),(1340,1126002723126485146),(1342,1040450275608510671),(1343,1121528814205984976),(1344,1288072926284955665),(1345,16617114724944771795730637837180223498),(1347,1053910490579599466),(1348,131955220938833),(1349,9298244509318241714379),(1350,1504245711217672239),(1353,190225914150986),(1356,68727262158908),(1357,856684733725530249477381898246),(1358,190221350682683),(1361,414376247842521110),(1362,563013732679901276),(1363,8633913996085943459883),(1365,9298240006267967332522),(1366,265742616732319766),(1367,9150666051479267893455),(1368,9335178535359059812509),(1369,792729753094414482),(1370,1630361895557636173),(1372,139104597409979),(1374,9150666051479267508390),(1376,544997684231667760),(1378,788210208669253766),(1380,86444136643141245315014673),(1381,8523413684433464967302),(1383,111225787599529900205940815),(1384,136905372598441),(1385,2068998919981883390543564107759622),(1386,1062978719843836079),(1387,999917324843294803),(1388,1558357079889813530),(1389,1004401684225114190),(1390,12766281923774676959310),(1392,3039579),(1393,544757697290793403921059741836),(1394,170428262178854),(1395,508960090381549647),(1396,9224214310052061986962),(1397,16175112367),(1400,12322861933837510909966),(1401,927841588460568591),(1402,1139548160517701789),(1403,8523368657784717525126),(1404,127558852821063),(1405,1139536064882999453),(1407,112443752373287389384835154),(1408,999917878961135639),(1409,9298122867041077305433),(1411,76171551088751611135893706),(1412,8560329705972183711912),(1413,1121521666105204940),(1414,16174686241),(1415,1139547609687875765),(1416,9224218816401273946282),(1418,1612416766616059942),(1419,108208048433055081739894822),(1421,16980467934),(1422,170427993727014),(1423,1040455773166624934),(1424,69823804979453883109982342),(1425,103375185313602399407554632),(1426,125908511481958),(1428,1085496718114906287),(1429,13060772240176380764199),(1430,1288061932712230937),(1432,12766687180663011598369),(1433,414371851607916558),(1434,1044962122311327951),(1435,132505111232681),(1436,1040449725315375251),(1437,1035927976296177703),(1438,9335174029561080512725),(1439,8670969627573507727499),(1440,76171219020329538498928782),(1441,1121528813870399654),(1443,1540279456911474743),(1444,190221686292539),(1445,136903022723096),(1446,1135039062928728152),(1447,131951865233435),(1449,12322934001327489499150),(1450,932356183070220359),(1451,163425616307353245215308726278),(1453,102266662355002),(1454,1026919682899566760),(1456,56826413423925238221193362),(1457,842269349062525062),(1458,9224218816400871252138),(1459,1058448728581857422),(1460,1135039612953886896),(1462,127008760971335),(1463,138548934877277),(1464,1135039063197065312),(1465,1121530462130905259),(1466,102265051127866),(1467,1139543212648366256),(1469,1504261104783187982),(1470,1504311682250915854),(1471,8670987641421523443850),(1473,56826413423925238221193367),(1474,136128400686889749762659555718424179056646),(1476,1139542659670909103),(1477,9335178504020361101482),(1478,96768768680078),(1479,508960090113040416),(1481,9335137998015148032176),(1483,76171219020335033909338279),(1484,1040455770549117063),(1486,1000289707918863523600560095266),(1487,12987016787981905813536),(1488,1053944579198673062),(1489,128655344132265),(1490,36573695829042725338234909),(1491,96768768688143),(1492,231453774987314),(1493,15302074503),(1494,1540340479806816278),(1496,68727597400093),(1497,1130522268155568263),(1498,4612194978516896579613),(1499,136353804386393),(1500,1711436585998188573),(1501,190221350682650),(1502,1135035757279961163),(1503,12618036865013211848759),(1504,16443400338),(1506,128104850071694),(1507,623997044324487282064853745838),(1508,1288059731944095769),(1509,136904567341208),(1510,8855364996965891448886),(1511,1026924080610386073),(1512,927841582420713487),(1513,1135043456008978492),(1515,1253430),(1516,1612347497450889254),(1517,1288131758478589974),(1518,157232109068302),(1519,10552672603039532548143),(1520,12322934006826255638598),(1521,1558293301570953227),(1522,1117024664487215270),(1525,1085494518957334697),(1526,563013732679901281),(1527,16175112368),(1528,70730646949646492027437227),(1529,9298276032309361516649),(1530,14020088508102268649501),(1533,1026919682832400526),(1534,1026919682966675598),(1535,132503768899729),(1536,136351522816120),(1537,13873068568094002020448),(1538,1135024761962668118),(1539,1630361895557521450),(1540,1116996623987441784),(1543,1139544860908814523),(1547,199027308748835),(1549,1135043457620181109),(1550,15235186856),(1551,125356406538407),(1552,4685796234444608903256616425865318),(1553,1058449279075877039),(1554,9335178535360402374837),(1555,1135020362305347662),(1557,1288108115019358233),(1558,9335169525961721348283),(1559,1139547609889472693),(1560,1126003273486483626),(1561,127005338452137),(1562,1126024713963167914),(1564,98967322034200),(1565,128654941421674),(1567,125356406562984),(1568,113261778632782),(1571,138550948364315),(1572,75264524642109965081100456),(1573,113256879095883),(1575,544988887400054809),(1576,12483526683),(1579,100953939941889616323723278),(1580,188030850195478),(1581,968367938397724810),(1582,126455918166118),(1583,74962256293718160435437736),(1584,113256140496911),(1585,238048227287062),(1586,14942159963120948363279),(1587,103365838373009),(1588,1040432131384664214),(1589,1288055334098911249),(1591,12147884065),(1592,9224218816401206624403),(1594,12987070839973862440977),(1595,932341891634380939),(1596,1612398074985766950),(1597,1035927976699158551),(1599,1753174),(1600,96768768655375),(1601,1117010367413026905),(1602,1693419988130340967),(1603,170434436194342),(1604,4612122911575667638294),(1606,1558298802887548957),(1607,112443752373287389384572978),(1608,32439284269081),(1609,8855274878243026100282),(1613,11342577697),(1614,1288059732145324039),(1615,563016481458970684),(1616,132506722099345),(1617,767614100285683728870908674075),(1618,1117021358502240355),(1623,1666390692912095282),(1626,96768432398351),(1629,1288072928097067040),(1631,1135043453593067613),(1632,9298275971834409844768),(1634,6973711533059362496566),(1637,262473514573395310948597170203),(1638,1085494517682217105),(1641,1135024762164027481),(1642,932341891634348167),(1643,188022327369750),(1644,3288653839),(1645,8634076139426088837262),(1647,16617317561419301641822431885672923142),(1649,1080977169931051089),(1650,14942159963120948437007),(1652,1121528812259319953),(1655,1080943082922696719),(1656,103365905424529),(1657,9335119933581074186256),(1658,10552375358860546015254),(1659,1085492866602901675),(1660,8855256889684113629238),(1662,1117012018358452376),(1664,1288061931168702478),(1665,68727597793377),(1666,10552357351061790654478),(1668,9150666051479267565703),(1670,1117024663345430617),(1671,10552672619530864033806),(1672,1134986277444886544),(1673,995410430440046736),(1674,76472970810329540158881946),(1675,8412719703144877326492),(1682,1630361895893065770),(1684,74962256293718157952106630),(1688,190229135417370),(1691,9297978721614015414304),(1692,102266795638811),(1694,262473514573408822846990909467),(1696,842259452384034912),(1697,3858165046749624543627380540409872119138213894),(1698,15503999145),(1699,896344759624742151614636867626),(1701,24830951459),(1703,1135035756072149085),(1704,13208337187767570735142),(1705,1396172515172605999),(1708,190222692925451),(1709,1414189110826295343),(1712,13208350699117684908079),(1713,125904550846491),(1714,927843781712404495),(1715,130304208887976),(1717,67133275189388981916361330632406958114),(1720,104581381609634144050708506),(1721,125906296438807),(1722,414376249654509590),(1723,810740302172258337),(1724,11275468833),(1725,132503030595617),(1726,10551974502760118951953),(1727,96768298844256),(1728,2039904),(1731,247718872374001686),(1736,103365838307361),(1737,103365838348433),(1738,157233853997081),(1739,10552654602935479763064),(1740,10552465437452243566606),(1742,8486322008206566809616),(1743,6899875013319594303622),(1745,1508759205174255630),(1746,7600900817820719300686),(1747,10551893424772149936153),(1748,8855473083357954695207),(1749,1135043459364593742),(1750,96768432914478),(1752,136904499921071),(1753,16712081583),(1754,16712081454),(1756,1540287703248658454),(1758,66496823744058005491163275),(1759,123314123386405014953541657),(1763,93469629595694),(1767,11677589519),(1768,369335855334293518),(1771,1932092074401251350),(1774,102816082534545),(1779,56826413423919739589304466),(1781,1126002722589614234),(1786,116010692018355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49c29780cf0fe5 0x76c2f482ab1012 0x170c40442ab8a8e 0x317a1a6c5470bb6) (w 0x89c6b385910532 0x13740dd88dd0372 0x6e62a381f700b2 0x49c0dc834d0fe5)) (q (w 0x151c2ed88090556 0x2f1c2f788728373 0x15dc0f780cf09ba 0xaac2ac81b90bbe) (w 0x35c0a441b98a8e 0x21d4099857681af 0x6e40fc81fb0bb6 0x86429241b98a8e))) (q (q (w 0x2e5c28342199686 0xd362a487fc8533 0x14965d085910a0d 0x1f9a06dc0db0291) (w 0xd361a685490b3a 0x6940dc81db0ab2 0x7dc26e85250376 0x359a292c2ab0a8e)) (q (w 0xaac26e852b0552 0xd322f4c54703ee 0x17a40d981a50376 0x13740ed85590a4a) (w 0x7dc02c81b90556 0x135462541bb8a8e 0xa9c0ae8027014a 0x23a4371853f0612)))) (q (q (q (w 0x16446b380cb06d6 0x4c456585070a52 0x13740ed8559178e 0x14c00281b90556) (w 0xe840f782cb00b2 0x6ec2ed85770e42 0x2ef2013c0cf0a8e 0x176c12186f50b5e)) (q (w 0x14c2a4883280a7 0xdac44886e30a7e 0x6e40ed855906b2 0x7e414c850f0432) (w 0x176c2bb82ab09ba 0x9e2a3802703f6 0x1e3a029c5e30fe5 0x14f43c840599476))) (q (q (w 0x22cc02c84fb09b6 0x2641a5836b1186 0x15ec14a8d6701ae 0x24403783290752) (w 0x292416582cf0312 0xf4410d8b690a1e 0xfd450d81fb03f2 0x17fc190839b079a)) (q (w 0x151c013872109e2 0x1640ec81ca80b3 0xf4410d8b6909e2 0xfd450d81f90736) (w 0x151c01385ff0e42 0x37c48d8d0480b3 0x4c651d81590f0e 0x37c235891b0fd5))))) (q (q (q (q (w 0x102c22680fb0142 0x3014259827e8373 0x242c0dc8787108a 0x4c432086431242) (w 0x2246b380d70132 0x16448882190382 0xb3c16582cd09ba 0x1bc048821b0312)) (q (w 0x29240fd81f90652 0xea450d83cd07a2 0x1c8419083f50736 0x156427885ff0af6) (w 0x201a02cc0270a8e 0x5aa04cc809073e 0x176c0fd8a1b0b1e 0x9c2a385ff00b2))) (q (q (w 0x176c50d81fa80b3 0x1642bc85770742 0x9e2ff8547004e 0x1f8a02cc51117b1) (w 0x35e40488071ac2 0x102c06586ad168d 0x62625282c68263 0x202c4008b8f0ff9)) (q (w 0x6ee12b85708373 0x6220e0c9d508b9 0x1fe20c4c7eb08c6 0x15943fb41cb93e6) (w 0x7ee25682c683ef 0x1fd210cc31b19f9 0x58c0e3421b971e 0x1fac19986c1095a)))) (q (q (q (w 0x1fda13fc77f08c6 0x1e64065429593e6 0x9de13b82d48533 0x183c0928be302ad) (w 0x5bc16383530dd6 0x189414c80ed01e2 0x1fe2155c0cb0d76 0xaac59884ab002e)) (q (w 0x1aec07d82b10fee 0x1fb409180cb0d5a 0x1fac23187e50f3a 0x9fc252810e8557) (w 0x1c9c26881e8821f 0x29443fa810f124e 0x5a439e82ef00d2 0x1fdc3f5827f08c6))) (q (q (w 0x289c08680a2821f 0x1cf403480bb0296 0x1fd41068a0d0fce 0x129436185db0502) (w 0x5bc16387f907ae 0x23a4386810f0de2 0x12143fb80cb0666 0x118c3f782ab112a)) (q (w 0x2b8a051c7eb04fe 0xc8410c8069161e 0xa0c2fb410d85ee 0x2ec0a5843701ba) (w 0x2ee13f82f70bb6 0xbdc2ed813d04ed 0xdbc06f836681bb 0x276c06e81450226)))))) (q (q (q (q (q (w 0x123c05d82f713d2 0x9fc3f5875f02ce 0xbdc60784351356 0x2c2a05dc4a504fe) (w 0x1fbc25280bb021a 0x1d7c225812304fe 0x59c23182c70fd6 0x2b8a05dc7eb0ebe)) (q (w 0x130448a8b0f0752 0x37617b8b0b08fa 0x303c4d5828302d9 0x2ec06e82190312) (w 0x59c13f87ef05ee 0x1fac3af844b0246 0x28c3af81671a6e 0x1d7a051c7eb08c6))) (q (q (w 0x6240b380bb8562 0x2cc409140dd8fd6 0x7dc3fc8afb0906 0x1ab435d81670ebe) (w 0x129406e80cb058e 0x1fac13f84630fde 0x2f5c10c857881bb 0x17ec2fb85d902d6)) (q (w 0xcfc26b85ad0a1e 0x72c086c46305fa 0x3743fb827f08c6 0x2e3c2cd87f481bb) (w 0x118c3f5837b07ae 0x1d7c0b387ea821f 0x1a7c1b5413d97ae 0x5b60ae89d88297)))) (q (q (q (w 0x1f5a0b7c2af0921 0x10742714189998a 0x11ac14c41cb81be 0x83603b842483ef) (w 0x86602d81270375 0x7e145801f0511 0x1e3213bc4d30fc5 0x32140c84902c6)) (q (w 0x1a4a141c2a7055a 0x4219fc8fd02c6 0x216a008c8fd02d2 0x49c2ec805b0376) (w 0xbf43a5892d18ce 0xa044778b5b02d2 0x5740d0819f1092 0x124a1a6c0cf027a))) (q (q (w 0x9f4006436788d6 0x1ffa1d0c30903aa 0xbec3d743a98562 0x69c1188214879b) (w 0x8c60a882bd0c2e 0x9c45728b2b0b4d 0x78430c82310d96 0x15c425d852f03ba)) (q (w 0x174407780eb029a 0xd6433186730dfa 0xdea0eec2570696 0x4f437841e187ae) (w 0x10d63f584630463 0x1d7c585844b0245 0x10de3f587ef090e 0xf8c3fa85ed0e79))))) (q (q (q (q (w 0x117628783d707c2 0x874048859b19f1 0x2c7c538839b0e0a 0x2c8c09184c51202) (w 0xf5c27a87ef0fce 0x1fda10ec3210636 0x1fd42ba8a7f09ae 0x193410e83e108ba)) (q (w 0x1fb425586eb0ff2 0xd6448584dd0fca 0x1fac163837b07ae 0x9fa10ec13d08c6) (w 0x1fdc16384a5021a 0x1fac37887f9086e 0x1232086c13d08c6 0x434190831b0556))) (q (q (w 0xfe413885b88737 0x4a612d81290b52 0x4a4307807d11a5 0xd4c34489290e0e) (w 0x102c07d84a70042 0x242c1bd82c70532 0x32c31283590dfa 0x122c2e3839b0fc6)) (q (w 0x1e743f684630246 0xe243f5813d0fca 0xcba094c10d0f92 0xfbc25386fd092a) (w 0xdec16383590a82 0x4f43f287ed0c72 0x1a7462b425b8fe6 0x1f9c1f1807b0356)))) (q (q (q (w 0x2a9c12d84f51842 0x1ee3e4813d09ba 0x13042ec857315e9 0xf8c093856884b7) (w 0x1ec26287e717a2 0xe24190813d04b6 0x171c3f187f90f92 0x1244122810e80f7)) (q (w 0x1fd42ba832d05fe 0x13043f5813d07c2 0x43e1eb810d04fe 0xcb467482ff0921) (w 0x1502122c4c10aea 0x1fcc553821d0c72 0x1f2408683730702 0x1fcc55385e4843b))) (q (q (w 0xeac3f885590ae6 0x1fd41f6821d1202 0xf5c08787e7048a 0x118c03d873d00d2) (w 0x9fc260812901ba 0x1fac08687c90ff2 0x1fac09e846306f6 0x176c2ea8ab080d3)) (q (w 0x1fe413f84c100d2 0x1a621a80dd021a 0x15642b981db00a5 0x130417b89151412) (w 0x118c26282310ff2 0x1ee08687eb04fe 0x1ec32782310ff1 0xc6c3f58463091a))))))) (q (q (q (q (q (q (w 0x1fe2087c10d0642 0x1f9c14a84c50c9e 0x118c245837b07c6 0x4a608687eb027a) (w 0x1cf409484850555 0x43e13f810f02e6 0x43c051807b0735 0x840768d4280f7)) (q (w 0x134c253812706a6 0x242c49e80fb0532 0xb1c1ac836906f6 0x1e743f684630246) (w 0xe243f5813d0fca 0x28e03d87e3021a 0x22342d185410fe5 0x1f9c16184a3098a))) (q (q (w 0x1fc02180450e7a 0x24f447b812700e2 0x4f4269806f06d2 0x16c43bd88e2821f) (w 0x384087861b0c1e 0x134c27084a701c6 0x1e743f682c706f6 0x1fac231813d0fca)) (q (w 0x1f8c0348209021a 0x28c242875f00f6 0x86c3f5406981ba 0xa6203dc13d0fce) (w 0x34dc3f540a381d2 0x43637e835881bb 0x2142087c42d0825 0x375c0654129997e)))) (q (q (q (w 0x87625989428437 0x8c64e0892106d1 0x130a122c11b0a59 0x219c642425b85fa) (w 0xaae09384ba84ff 0x96e496825b1211 0x2b9217fc3250646 0xc6e42b8507034a)) (q (w 0x95c33986fd195e 0x17641a5835910b6 0x13bc27687ab05fe 0x33c47788050fde) (w 0x2f8217fc19f0342 0x2c94282882b0652 0xcb627784ed10ae 0x175c1948a5910c5))) (q (q (w 0xb1a197c32506a2 0x13cc2fd84a5069a 0x136c197846309e2 0x216c1b5869f065a) (w 0x217c1ac86d10bb2 0xbfc2ff84ef02d6 0xbf46b184ba82d7 0x33c3f7816b05ba)) (q (w 0x67c0d088ef100a 0x5ae191832504b6 0x1fbc4c682b11ae5 0x2014067834b0ce6) (w 0x96c13f886284b7 0x2b940d2850718ba 0x5ac3f784ef09da 0x19cc40283330e1a))))) (q (q (q (q (w 0x67c0d080cf0696 0x9fe1068c5c84b7 0x91c02d8b090e96 0x217c5f78aeb0456) (w 0x1fbc27784ed04b6 0x96e0d0819f019e 0x2fbc1eb8b0d0ded 0x1f1c27884ef0b2e)) (q (w 0xbfe0d0819f02d6 0x118c3b681670de1 0x2a9460d85d70562 0x216c25582ff10be) (w 0x5ac3e3825b0bba 0x216a12dc1a1033e 0x320c262859f0902 0x118c41585d710c6))) (q (q (w 0x5ac3e382c7173e 0x1c6c36081a1033e 0x96c30042ff8666 0x59c6ee876d004a) (w 0x1f1c25582ff0502 0xa060d0819f02d6 0xbfc14081690e95 0x67c0b587c70956)) (q (w 0x2f2a140c85f0342 0x12ac57342ff8562 0x5ac0d0885f0f8e 0xc962eb8463033e) (w 0x10fc1928adb0c01 0x96c0cf81a105fe 0x19cc642831a84b7 0x219c199834b0e1a)))) (q (q (q (w 0xa04402825b10c6 0x1fbc27784ed10be 0xffa0b5c16b019e 0xc7c2cb8bef048e) (w 0x5ac27884ef0646 0x2c2413f425b875a 0x1d2c115823d00b6 0x96c4158ca117de)) (q (w 0x67c27681a102d6 0x5ae06787ef09de 0xc220cfc2330419 0x5ac42441a185de) (w 0x83647982a082d7 0x33d4119c1270d69 0x8cc445425b8e7e 0x15402f81428467))) (q (q (w 0x9fe119880080ab 0x21ea0b9c1731b79 0x3444150428199a6 0xdcc10642ff8e8e) (w 0xc42be83d507ae 0x1532018c4ab0052 0x3fc0148601047a 0xc4407420d818a)) (q (w 0x9fc12d80771ba2 0xa41ea837301be 0x33c07f87b308ae 0x100c20b84c5018a) (w 0x229c106805b0b3e 0xa445c83d50802 0x3145e080cf01fe 0x114c22b8351085a)))))) (q (q (q (q (q (w 0x167a106c417098a 0x5d40a1425b898a 0x2594628849e8637 0xa846ba8800863f) (w 0x200424c893a8647 0x203a192c7eb04fe 0x12ac3fc8c471276 0x14416e8323064a)) (q (w 0x24f4360831f02ea 0x190431f83d711ee 0x100c1048cf51106 0x1e8c2558532863f) (w 0x16c34388fd11f6 0x10b4218825b063e 0xf4a12dc4c506a2 0xc6a18fc40102c2))) (q (q (w 0xe0c1ea8057009e 0xc7a008c98f0022 0x3e4008825b114e 0x2f0406780df041a) (w 0xd442168431018a 0x105c262845308ae 0x1bc38882648023 0x39c2ac85110de6)) (q (w 0x1a3c2a886bf0666 0x63445385d9167a 0xdcc16e82c4841b 0x15442ab82d90ab2) (w 0x35d408987a30bba 0x83447d84ab1546 0x66c57b88fd18ba 0x316c0cc818d14ea)))) (q (q (q (w 0x2f0420180df01f2 0x115c1a8842d018a 0x83620b84c508a6 0x37c1b78031188d) (w 0xdcc2cf80df04fe 0x3fc22b802907aa 0x131406280cf041a 0x17ca018c403082e)) (q (w 0x176459e8b1f0a86 0x8cc3278a2a84b7 0xf541b980df06f6 0x9fa132c029098a) (w 0xc412d82650c9e 0xf5c1fe83d506e6 0x83407f8a670052 0x2f04067840301be))) (q (q (w 0x115c1a8842d018a 0x4420b84c508a6 0x131458d40318d52 0x1e8c0378b32841b) (w 0xff42cf837307a6 0x96e0c689a50aae 0x95c5a482dd0d79 0x17743d18051024e)) (q (w 0xcfc47d84ab04b6 0x37c07c8c5b11fa 0x4f40ae84310806 0x10b40088031041a) (w 0x1314229845706a2 0x83606280cf082e 0x14212dc1670ec1 0x57415b82ab05ba))))) (q (q (q (q (w 0x27c184426580c6 0x99412d809f85de 0x299c0ae843100c6 0x10b4008820d01fe) (w 0xc4067813d018a 0x1314229845706a2 0x1aec2514265882e 0xbbc0a281130196)) (q (w 0x24ec47a84a284ff 0x14440082dd024e 0xdcc13289b504fe 0x83407f802907aa) (w 0x100c018815d027a 0x10b421880cf018a 0x1314229845706a2 0x13140088b3f082e))) (q (q (w 0xa32008c41708ae 0xd2c3398031835a 0x24c66d8c7680a3 0x13742628b21054a) (w 0x24c66d87da841b 0x131422c820d038a 0x71659081c4841b 0x1840e2823b18ed)) (q (w 0x834200808b07aa 0x33c22c802f1256 0xd44190801109ba 0x105c262845308ae) (w 0x24c66d8228805f 0x33d40b98bda8127 0x15402783d482e7 0x6745ba404f8286)))) (q (q (q (w 0x13c628815b093e 0x1560b9815d027a 0x15402b805f07a9 0x16c06586250d76) (w 0x37c00280ff0126 0x10b421880c50806 0x1314229845706a2 0x33c0088417005e)) (q (w 0xd6412b8ba880ab 0x1b1c34687a309b6 0x146028805a80af 0x1e7a02fc4c51495) (w 0x1541c3805f00ae 0xd4419080c50806 0x2c7c262845308ae 0x4426e8417005e))) (q (q (w 0x1bc1ea4055819e 0xc841c380df01ce 0x1314229845706a2 0x26d202fc011082e) (w 0x3e41e787b3013e 0x306a014c15d0052 0x136c1d2829b0562 0x1b1c0cc819b0d1a)) (q (w 0xe1c02f802901fe 0xc840628bc10806 0x115c1a8842d0862 0xbc58f84c508a6) (w 0x33c00884dd082e 0x4b4027401180aa 0x12741b983d48053 0xa44c789650116)))))))) (q (q (q (q (q (q (q (w 0x32c35d815d0536 0x1aec4b2849c8053 0x176c574402f8196 0x44c1b98061005e) (w 0x39c03783d506de 0xbc085804e805f 0x3fc014836f0226 0x10b402a8011000a)) (q (w 0x37c1a88bc10862 0x131406780c50806 0x4620b845708a6 0xa61f886f91389) (w 0x379a017c1ad073d 0x13e0b582ef179e 0x22f202ac16b0505 0x5ac262845508fe))) (q (q (w 0x1860b58b5c80bf 0x2252045c16b064d 0x5ac452409382d6 0x3e0b5800e813f) (w 0x22006c16b0019 0x5ac585400982d6 0x3e60b58488818b 0x22ea085c16b0ddd)) (q (w 0x5ac396414382d6 0x5ce0b5844e82b7 0x2ff20ccc16b1321 0x5ac68a419d82d6) (w 0x8360b58d16838b 0x30fa097c16b025d 0x5ac67b426582d6 0xa0e0b58bfa84ff)))) (q (q (q (w 0xf2214dc16b1b61 0x5ac59442a582d6 0xb660b58718858b 0xcf218dc16b07f5) (w 0x5ac60f431f82d6 0xc960b587048647 0x2eaa193c16b179d 0x5ac170432d82d6)) (q (w 0xcbe0b5878a85c3 0xc1219ec16b1261 0x5ac52f430582d6 0x2be0b580ae869b) (w 0x47a1a8c16b1725 0x5ac1d0411f82d6 0x27645d1806082d7 0x1fac2e689a08703))) (q (q (w 0x2af44434383819e 0x13742d789f3190a 0xa340d2838310a6 0xd640e7889111da) (w 0x1fac153876901ca 0x360442880cf109e 0x6844da43838f5e 0x2004640838981ce)) (q (w 0x7440ea81cf04ae 0xe0c156876901ca 0x27b20eac0cf0fd6 0xbc401b43838456) (w 0x1eba01bc23d0612 0x8f44ec80371746 0x49c6c341d583aa 0x1da40728ba1034a))))) (q (q (q (q (w 0x20045d187af054e 0x1fac0ea823d02ba 0x1524413439b819e 0x30c4262855903b6) (w 0x4fc2ed864f045e 0x33c11e884d0736 0x214a117c1d50606 0x8be1cd822f0266)) (q (w 0x30b21cdc96f12b9 0x16bc64243a18536 0xe8442983591122 0x8bc427829b10a2) (w 0x75418183071096 0x2a240e5836e8607 0x1edc6ee81750932 0x65c17482030f12))) (q (q (w 0x1a24329801f049e 0x211c40a87ad071a 0x23b427a815d0412 0x213c06787eb06b2) (w 0x93c09289c68397 0xa240ab80ef01d6 0x8940d2806f051a 0x14fc0ed81ff0446)) (q (w 0x108c28f81cb1406 0x27cc121846306c2 0x5742d783af193e 0x23b444880cb0c4a) (w 0x1fac1b489b306b2 0x21420e5c84f019e 0x75442681cb0536 0x8bc5b888530606)))) (q (q (q (w 0x101457c821a8397 0x2954529804100e6 0x137459a812301e6 0x2a24287835d07d6) (w 0x8ec14b87b70e8e 0x189437981cb0456 0x211c3d680cb0666 0x7540ae80cf0fd6)) (q (w 0x214c181884d109e 0xf92039c22f16e2 0x72e413874700f2 0x1a840e5823b0741) (w 0x193c26280cb1896 0x213c03982f1027e 0x1742039c84d045e 0x1fac091813f81e6))) (q (q (w 0x72e0398801019e 0x2004067898d0fd5 0x323a101c35911da 0x254c17382e31ad6) (w 0x1eb412b82750976 0x1c0c4258801108e 0x1c40a182bd0c32 0x1d1c08c8d0100de)) (q (w 0x1da40ba81790f12 0x37c07780eb01ca 0x1b4437e86270406 0x32c1ac834b0c4a) (w 0x33c3f588150f5a 0x1cc400884f02ba 0x4660e581d5045e 0x1da40bc8ac90e8d)))))) (q (q (q (q (q (w 0x32c101862501ca 0x209c40080cf0fd6 0x1ce0ea80730232 0xe440838b850211) (w 0x5c60b883ba8233 0x72e40980f318b1 0x1bf418783110f35 0x26b41d241d586b2)) (q (w 0xbc426288110822 0x17fc0ea8823002e 0x80e29b830f0622 0x80c32781d51045) (w 0x13740998c4883ab 0x208c29b822d050a 0x7560ea882103ea 0xc3402d81e30a81))) (q (q (w 0x2042101c7fb0622 0x1bc2cd83bd078e 0x76c12482250ab2 0xda42a086a11366) (w 0xc44186830b0196 0x754101823d0a6e 0x1bc1eb85028447 0x3cc1428a530582)) (q (w 0x8bc2368762845f 0x1e0c1c0815d02ea 0x230c11e830b1416 0x1fec0798cd70d5e) (w 0x4420e422f80e6 0x37c119401194fa 0x3742119c30f061a 0xc34119814300de)))) (q (q (q (w 0x1fec1178813061e 0x8bc0ae8380845f 0x2e9c1de422f847a 0x32c2a086a103b6) (w 0x8f4111822f1022 0xc3418581d50406 0xc8a0eac5370622 0x1f5c4628a3505e6)) (q (w 0x88e22587628407 0x1e0c0898203004a 0x1eec52a806f0ff6 0xc3c18580a111a2) (w 0x1abc46181d5103a 0x131440980f319ae 0x333403080248143 0x1d043b182a7048e))) (q (q (w 0x286050816902ce 0xa9c11e82ad00c1 0x35f44a283b682d3 0xc34185807907c6) (w 0x28bc2a28d448407 0xbe403085290d66 0x1d8c101874117fe 0x75440e823d02d2)) (q (w 0xe12101c0a11022 0x80c40a422f9372 0x12b408d85188407 0x205418782030f06) (w 0x2a346d187628407 0x80c3e68025010a 0xc2c40a80a11022 0xc444d440a1861a))))) (q (q (q (q (w 0x52c5464203861e 0x80e08682028467 0x8ce186830b0465 0x207213ac0f30435) (w 0x2840ea829b8b3e 0x2042050c2030ff6 0x51c47341d58466 0x80c3fd81f115aa)) (q (w 0x51e05084df050a 0xaa119c2030ff5 0x2b541e085931332 0x80c3fd81f10e4a) (w 0x28426f82850bfe 0x167c119402b828e 0x22cc1b5402b8056 0x1f340d68501028f))) (q (q (w 0x206c188830b0056 0x8f42cc402b8142 0x13ec29d850f0ab2 0xd641b586d10dc6) (w 0x2074188830d0616 0x80e050881b0056 0x2074101802f0f99 0xc2c050881b0056)) (q (w 0x5c262864e8057 0x1b8c501829a805f 0x207c188830d06d6 0xbe01788230056) (w 0x9440982231029 0x1f340ea802f098a 0x157c2a0402f8466 0x13142cf881d0492)))) (q (q (q (w 0x1454127828718b2 0x1b8c27d85010b56 0xdac48586d10dfa 0xc3418582b706b2) (w 0xc3c00088170622 0xac40f802f0412 0x922000c81b0466 0x6940378581118a)) (q (w 0x13ec28083bd076a 0xdac368869f0dc6 0xc44186830b06b2 0xac40f881b005e) (w 0x611980011022 0xc3c1868a930dd9 0x176c5c5800c8143 0x280c34188231362))) (q (q (w 0xdac0ed86e3119a 0xc34050881d0a82 0x4015881f0622 0x28601780cb0d76) (w 0x284125810d0b55 0x286119830f0622 0x43606586ad0395 0x20543fd81671659)) (q (w 0x50c02f870f0ec6 0x2c0658625005e 0x40868b390022 0x1d04506881480bf) (w 0xac40f805f0122 0x118c06588e9005e 0xbe000810d0022 0xe5c40a8c2b0ec5))))))) (q (q (q (q (q (q (w 0x137415d811f090a 0x13140088343005e 0x401580a1021a 0x2052000c0cb0c4a) (w 0xc2c000881110fa 0x1a84015881f061a 0x8e411340018196 0x406787e48057)) (q (w 0x4407c89008003 0x1fc0928156805f 0x4070811680bf 0x3e61798c708143) (w 0xaa086c5dd09b9 0x3941b7402b836e 0x210406541178ed2 0x13ec53185aa823f))) (q (q (w 0x1ea45628dce8397 0x28d40e141d580de 0x16bc5f64203918a 0x8ce06f81428447) (w 0x33940aa42498246 0x2b4a0acc00102b2 0x11a40208121003a 0xa64073836f0436)) (q (w 0x56a142c0010816 0xb5416b8b6301f2 0x2d5c077828a8537 0x126c2a0853b0402) (w 0xda44d984db0b42 0x484092835911da 0xd540f442bb8002 0x269a160c51709f6)))) (q (q (q (w 0x22b441e42e38732 0xba623681aa85cf 0xf7402f82bd0dd5 0x32c1bd82c70c4a) (w 0x265c2ae42f38002 0x160a181c5ff16fe 0x426486eb06aa 0xc2e29c886e860f)) (q (w 0x1a842c6849915e1 0xb8c170430d8196 0xb8e0ed836c85c3 0x30c2187c0011505) (w 0xbbc06785ff064e 0x442428aae8623 0xe5e26d887086db 0x5c606586a102e1))) (q (q (w 0x1a9402f807107e5 0x129c3758685057a 0x44c043998002 0xeae00086148743) (w 0x186a1dbc0010c31 0x453b43bb8002 0xc660008318877b 0x1a421e0c0011251)) (q (w 0x430743c78002 0xf3e00086128793 0x2d5a1f2c0010e75 0x425a43eb8002) (w 0xfee0008c6487e7 0x12da15ec0010579 0x421c44018002 0x10460008ba4880b))))) (q (q (q (q (w 0x2aa209c0011b7d 0x410840ab8002 0x105e000847a8423 0xf7a20ec0010da5) (w 0x42a543df8002 0x10c600088e2885b 0x40221ac0010b09 0x42d841018002)) (q (w 0xe0008002886f 0x1baa129c00104a5 0x466f44398002 0x113e000851c8897) (w 0x77201ac0010069 0x408c41dd8002 0x4660678a208003 0x232229c10d1869))) (q (q (w 0x33c39c408d8016 0x115e067897c88ab 0x10b2170c5d905c1 0xbc418f442d82c6) (w 0xc962628324863f 0x4222cc57f0db1 0x253c39e445d91e2 0x39a23dc7f50fd6)) (q (w 0x6ec39f447f81e6 0x55c63589e70e9e 0x120e02d80cb0c4a 0x214c0b389250eed) (w 0x12261e483c0890f 0xae614582b904b2 0x2432245c5171aa1 0x254085414b8296)))) (q (q (q (w 0x14ec10083ea8217 0x2f62100c379180e 0xe4405b4147828e 0xb1c020801d06a6) (w 0x59c46d8a5505d2 0x112431283330d82 0xba606586ad01d2 0x2aa224c40b0435)) (q (w 0x6ac1af80130952 0x23a40848107038e 0x289402086710c76 0x3940b384bf0516) (w 0x4c09280008157 0x55446d81c70356 0x18ec31288e90212 0xb7a000c0e502ce))) (q (q (w 0xc6409284a90b42 0x34431886330792 0xd8c00a80ad0852 0x9bc0b38109020e) (w 0x12a41ae82b88027 0x71c0d581250036 0x18fc364815511b6 0xa3400986370c7a)) (q (w 0x1c54338898503ae 0x59c07280ab0002 0x2764030400188f2 0x561e486168027) (w 0x2ae3d982ad0521 0x1792056c4510511 0x132c29640d184a6 0x41e0a8814f077e)))))) (q (q (q (q (q (w 0xcac234846513f9 0xcc41ba840b02ca 0x32c35d86ad0c4a 0x28b415e84388213) (w 0x219431288e900be 0x12220a8c4ab0f8a 0xe2c022840708ea 0x29a464681c70542)) (q (w 0x189435d88e902ae 0x2b416141ab895a 0x2b612b86710cf6 0x8e40ebc56b1881) (w 0x209c2ff8c27094a 0x2fac0304253898a 0x76c2f384f70ba6 0x24542ac825316ca))) (q (q (w 0x309c256878505ee 0x137441385ff094a 0xdf41dd4253898a 0x128400c840f078e) (w 0x14f41b785190876 0xa2e06586bb0236 0x209c163816911f1 0x94c15cc1f5098a)) (q (w 0x94c099883484a7 0x44c28c4253898a 0x101416e84070fae 0xccc38d85371532) (w 0x2b4444c838485ef 0xf5c1ad82f71b56 0x20d461386f70de2 0x17fc0f8857f1052)))) (q (q (q (w 0x137c491822e85ef 0x8be0f8899d0ade 0x1314413825305ee 0x32440b4876484a7) (w 0x138406f8c690fce 0xbde26282530ffa 0x1464022840f13bd 0x1e9c41a8c271422)) (q (w 0xe1218cc0cb0d76 0xb8426f802b05ee 0x10ec03780190632 0x209c29b84d309c2) (w 0x131412981bf0ffa 0x75c25282b88057 0x1f9a0ebc4c50bfe 0x8e40da82250b86))) (q (q (w 0x101c2078488836b 0x284428c835b06fa 0x20d461386f70de2 0x1aec21d87a71052) (w 0x640da81d70196 0x209c26984e100de 0x20bc12981bf0ffa 0xc8a015c4c50056)) (q (w 0x3943b281d1054e 0x6d60d287e7051a 0x253c25080450861 0x1e146cc84ad0236) (w 0x19cc0da41d78f4e 0x6d626280cf0696 0x3bc075831103ad 0x1b044188209104e))))) (q (q (q (q (w 0x32c35d86250666 0x131406787e70056 0x46c188878483af 0x75e26281d706de) (w 0xc7c6718a731069 0x44c1148ddd14f2 0x36541b7806f0f0a 0x75c3b280e511b6)) (q (w 0x32c31288270bfe 0x131406787e70056 0x1bc4cf402b836a 0x1ff40df88d30a5e) (w 0x33c3f381b50056 0xae26280cb0c4a 0x1ff4648804d0fcd 0x943b2805b104e))) (q (q (w 0x112a0dac4c50056 0x1f4163836f0876 0x3664256811b0102 0x18943d388290f0a) (w 0x13441341bf8196 0x136262802b00b6 0x44c164824b14f1 0x1f9c07281bf06de)) (q (w 0x943b281b5009a 0x17fc413802b00b6 0xeec21b402b898a 0x3843ce87ed009b) (w 0x17c0618da701c6 0xeea070c0cb0c4a 0x39c1b780830242 0x1e743f684370142)))) (q (q (q (w 0x38e065862500be 0x8ec3a487370099 0x20c0d28259044e 0x236c14682c900de) (w 0x38c02d80e51afa 0x32c312805f01c2 0xf22026c34b0ce6 0x39c1b780830242)) (q (w 0x32c312805f0142 0xac067804c8143 0x55c0418a9a809b 0x1d845328756836b) (w 0xf843b981270236 0x6d20dfc3e30e66 0x6fc1b781570732 0x1d643b583e107ba))) (q (q (w 0x148c06586bb0c4a 0x6d63af83330d82 0x30bc61c80af1719 0x1ccc1e08a2d0eea) (w 0x2a0415e805b00de 0x1dac1b7809b02ae 0xccc36085230eb2 0x1294065862500be)) (q (w 0xf2421c40af8846 0xed41dc801d06aa 0x2bc0dfc1210932 0x1bdc1d3837b0eee) (w 0x1894350805f036a 0x1d7c3b587590196 0x6d602f81be815f 0x18941bd83a70056))))))))) (q (q (q (q (q (q (q (q (w 0x1cfa0dfc0cb0d42 0x14bc6888cf31572 0x15840ed823b0b5a 0xa1c113822901aa) (w 0x68c27f81a519b2 0xd841da849515fe 0x10e41838a2d06aa 0xf2436687090dee)) (q (w 0x3ac037807f0776 0xdbc0ab8a8101de 0x33c0578025037e 0xccc360802b009a) (w 0x1b4406586a10c4a 0xe9c21183590dfa 0x156402940d586f6 0x28242fc81db03e2))) (q (q (w 0x14e25285ff0d86 0x158207ac3cf01e9 0x2cc20783f91346 0x20c02987e301ea) (w 0x6d43fc836f02ae 0x17fc06a86f700be 0x13406780af004a 0xdec21f84c50056)) (q (w 0x129406586a10c4a 0xa243ce4053874e 0x216206ac18302fe 0x219429d8803045e) (w 0x1bdc24a825711fe 0x1fb42d285a71452 0x64c0c88195062a 0x139c27284e9062e)))) (q (q (q (w 0x108c06a805309d6 0x1bcc33986fd0dc6 0xd641b583a706f6 0x2bc01283330696) (w 0x1314015804d019e 0xf5c11c8b3680a7 0x18411f89b681ab 0xf8c01287d101aa)) (q (w 0x11c416340d587c2 0x11c41e041838782 0x3520c8c2bd05e6 0x13406780af054e) (w 0x642026c02b00a6 0x14e065862500be 0x55c29781db1969 0x1d1a057c0cb0c4a))) (q (q (w 0x9403c80d58476 0x49c057811709a6 0x64606787ea815f 0x2004026802b015e) (w 0x198414440af809a 0x64e3f581db109a 0x64c08980f912a9 0x1f2c0db88fd0f5e)) (q (w 0x21341bc854112a6 0x1d1c0ed81ef034a 0x1e465a822716ce 0x32c35d85ff00de) (w 0xdac371834b0ce6 0x6f4152829a80f3 0x2df20c9c5ff036e 0x1374426850d06f2))))) (q (q (q (q (w 0x8020c9c193126e 0x137c181884d12a6 0x3ac3c481130326 0x39c29e815701de) (w 0x1a8415b805b00f2 0x189402f836b0dc6 0x1da203cc7eb0196 0x1e41048da7004a)) (q (w 0x33c3f580cb0c4a 0x2bc026802b098a 0x64407280c280f3 0xac02d80250ed2) (w 0x2a0406a40c3809a 0x189406180790056 0x255206ac04d0196 0x13405780d50622))) (q (q (w 0x39411d85f0815f 0x32c31280af0ed2 0x1e406180cf0fd6 0x2002015c02b009a) (w 0x10cc089812712ee 0x90402d87af18c2 0x49c49c404d8476 0xc240d082dd1002)) (q (w 0x33c09e80e5009a 0x17fc4da87690f66 0x5744c5404d82ba 0x1e6262802b009a) (w 0x31ba057c2371935 0x1e405787af0476 0xac262804d004a 0x1e611d8290809b)))) (q (q (q (w 0x1e40ae82ad0025 0xac03cc025055a 0x59c3ba40af809a 0x1d842e084868187) (w 0x36446ee82dd05fa 0x33c09e87b3136a 0x134057809d0186 0xaac3b040c38056)) (q (w 0x62a06ac2dd05de 0x69413183730aaa 0xf845a9876f03b6 0x1dcc2128213042a) (w 0xc245ff84570456 0x30c02d808501aa 0xccc33186a10de6 0x5742ff834b0196))) (q (q (w 0x33c09e87b3136a 0x59c2628765013a 0xae057804d0056 0x13606781dd0279) (w 0x53c44e841f0a31 0xf841f3801d116e 0x109424584cf099a 0x6b42888ac109fe)) (q (w 0xd6436883330e1a 0x95c2558674815f 0xbf43b08777024e 0x295c061c2dd05de) (w 0x904067813d0eea 0x59c031809d1872 0x8ec0b640d58f66 0x1d643b5804d00b6)))))) (q (q (q (q (q (w 0x53e0b380d50f66 0x1ecc0a78bff0ee5 0x33c09e80630186 0x53e0b3809d0eea) (w 0x1bcc331803b0eed 0x1dcc199834b089e 0x9a40a7825b14ca 0x2743ba80c301aa)) (q (w 0x33c09e87b300c6 0x56a01dc1670eb2 0x12cc12f406384e6 0x308a04ec5c70e3e) (w 0x174440040c385de 0x8ec07280c301ab 0x4f43d989b500e6 0x30e01d8769019e))) (q (q (w 0x53e01d815d1afd 0x31820b6c3fb032d 0xa341c48b3b0ace 0x1744400834b0ce6) (w 0x3940a781d903a2 0x1da4067813d02ba 0x53e061805b0076 0xbe4033816b0281)) (q (w 0x17740fc82d080cf 0x19c47e80f904c2 0x9043d782f91a82 0xdc41a0853480cf) (w 0x69459d83490a16 0xac1a58673051a 0x19c3b480e5019e 0x16c12387af0552)))) (q (q (q (w 0x53c07280d50482 0x1da4067813d02ba 0xee4da80c30076 0x1eca033c3cf0d29) (w 0x4443cb403b8076 0x356156803a8187 0xea07cc2f90f8d 0xac44f7411199e2)) (q (w 0xbe407c87af0996 0x35401d811105fa 0x1c8c0a68c628223 0xac460089730cea) (w 0xbe407c8b5b04ae 0x4f401d82dd05fa 0x33c408880d5019e 0x3e60ae81a10076))) (q (q (w 0x1a2c0578be518b9 0x2419187af1802 0x4f44b88c1d001a 0x16c123822b019e) (w 0x35421f82a70476 0x2be01d82b101f2 0x4ac00782610679 0x2be06a803b015e)) (q (w 0x3c345817d0099 0x2d6c4b8800d0012 0x35401d80af054e 0x13607c823b00b6) (w 0x154196800f067d 0x58c3d74055855a 0x13402a40af9032 0x13601d82a70076))))) (q (q (q (q (w 0x35da02ac2a70075 0xec0268055055a 0x13605587ae8077 0x262202acb1b00e5) (w 0x16a055c49f15c2 0x16b44eb40d58442 0x446048805a81f3 0x11820a6c23f00b5)) (q (w 0x53e015845f02e6 0x144b3834707ed 0xab41538c3a82d7 0x33c05187f282e7) (w 0x1dc401d88c902be 0x2c0428c40a382e6 0x21d20bec02b06de 0x135a099c64f0266))) (q (q (w 0xc4a0c5c37b140a 0x62c543419185d2 0x8f443880a30de2 0x364c3a783f110e2) (w 0x21d4256879105fa 0x28c37882c706f6 0x33c61587f28327 0x177a0cac1730ee2)) (q (w 0xac0fa86010266 0x28421c413390e6 0x20bc1f08437074e 0x11dc05188590f72) (w 0x1dc423c813310e2 0x2860c981731192 0x33c5d982af0385 0x89c154819c8267)))) (q (q (q (w 0x32c31281950266 0x21cc05080110c02 0x118c46484790056 0x2860b987710326) (w 0x4423e84dd0649 0x2022099c0a1019e 0x1dc4051864f1922 0x33c3f9802b02e6)) (q (w 0x146469e89fa8327 0x11dc643845b0806 0x1bc437b846308e6 0x19cc0c988751a9e) (w 0x1dc405188590696 0x6b401583ad02e6 0x28402d813310d2 0x642099c0cf0fe6))) (q (q (w 0x1dc43f988590f72 0x4cc46480cf107e 0x384417413382e6 0x1dc406780a30266) (w 0x286050805b02e6 0x1fcc42c87b90001 0x1dc40508873019e 0x28c0fd400182e6)) (q (w 0x4050887308f2 0xdba000c1730ee2 0x741cf40a18242 0x1242a0401b8036) (w 0x95c2ca40a3808e 0x2352070c02b0ece 0x1d7c3b480e1002e 0x30e40158bb70546))))))) (q (q (q (q (q (q (w 0x2c0c5db85ad0b7a 0x2d22070c7690056 0x4ce01587670816 0x25dc2fa8d6705ad) (w 0x1aec09988d5038a 0x17fc29680cb0226 0x3844f187691606 0xac3b38463176e)) (q (w 0x278c6178c388267 0x5cc252813282e7 0x2edc3b48b0301c2 0x2dca070c4630056) (w 0xb5416d82dd056a 0x49c16488d50496 0x1c6c067875f09c6 0x17fc29683330226))) (q (q (w 0x1da42558bb708c6 0x386015876701c2 0x31fa099c5ff12ed 0x5ce070846d0056) (w 0x32c312873101c1 0x6460158173106e 0x44c4ca813304c9 0x6441648801022e)) (q (w 0x33c3f580e90bfe 0xac0b9883701c2 0x86c27c828c8267 0x1fac52e80e905ce) (w 0xe9433982a309b2 0x20dc070840b0696 0x4cc4f185ad02e6 0x3a6231802b176e)))) (q (q (q (w 0x3842368d81176d 0x38601580e902be 0xefa074ca3500b5 0x38606586ad01c2) (w 0x4ce1a882fb0921 0x20ca0b9cd0900b5 0x646439887b0a72 0x10c20c9c6f10eed)) (q (w 0x193421c401d803a 0x1ab407d83531646 0x65606582c706f6 0x33c27180e10245) (w 0x1f7c0ab40e18056 0x1aec312843b1776 0x62468241a38196 0x68c08981531a72))) (q (q (w 0x3b406586250a6e 0x626079879d01e2 0xdfc32184d913a1 0x95c079840b11a2) (w 0x70e07982c8837f 0x107407680f10775 0x6560ca82850876 0x7163da8c7b0509)) (q (w 0x51a0e8c3ed06f5 0x76c0d285e512da 0x76629c87f283af 0x134a0eec16901c1) (w 0x1f8c69c819517c6 0x352c06586bb0fd6 0x65620583690df6 0x3cc52a82851125))))) (q (q (q (q (w 0x1bec41c8d4b032a 0x102c06583690c4a 0x28dc07041958246 0xab45ad41fb819e) (w 0x7ec0df8213854e 0x131c1d6820901c2 0x6fe01580cf0246 0xac00b894b0ccd)) (q (w 0x77429b81bf01c2 0x2a44ec8282837f 0x384156802b0476 0x3841568d788153) (w 0x6fc0ae80a903bb 0x6fe15380e08153 0xeb427a80cf0329 0x88601584c703f7))) (q (q (w 0x30c20dfc1bf0419 0x6fc15382ef04ca 0x6fe06780e10bfe 0x6fc0db82350795) (w 0x137401584c70442 0x38403980790152 0x1e607080250152 0x102c270818900ad)) (q (w 0x2d6c00780090922 0xa9c15687af001a 0x33c09184c7075a 0x38401280790056) (w 0xab411d80128013 0x384012815d03ba 0x2415681be801b 0xe9a004c0e1001a)))) (q (q (q (w 0x244c529400d92ca 0x961dd83de8027 0x1dfa015c42110c1 0x1fb43ce87e3085a) (w 0xe9c1d884a080af 0x15e02b87ea80f3 0x20343f18a2d00a5 0x32c47485231006)) (q (w 0x12ac0a887f880a7 0x55c1b780790252 0x2002054c0cb0c4a 0x2458d405380a6) (w 0x134c037823281c3 0x62609f813c82a3 0x6fe1ec84b90541 0x7760f583b70cb1))) (q (q (w 0x28a2106c0090c01 0x10d2110c4e709d2 0x6fc51683c708e2 0x8ce2a485e6845f) (w 0x2a74076838d0fbd 0x2a211ac0190a5a 0x2a606586bb024e 0x8de1f081b5173d)) (q (w 0x8e6004819907a5 0x32c35d84ad00f1 0xc6c49f808a80f3 0x42c02d408b8012) (w 0x1bc4231817c8217 0x13a414f423f8956 0x2b5c4de425389d6 0x18fc49e86c1093e)))))) (q (q (q (q (q (w 0x97e00484ab0c82 0x3272141cc930ff9 0x17c1e440838106 0x189418383350b7e) (w 0xdec2c183a706f2 0x1ff414188090196 0xa0e40187a1100e 0x6143dc8a390f89)) (q (w 0x64c3b441858302 0x16a0c9c463090a 0x49c11f429180e6 0xa6e15887690eee) (w 0x19fc0ce826905d5 0x15415e822500f2 0x16c0c081db03fe 0x32ec29784bb00de))) (q (q (w 0x189409384d300be 0x15600485e10196 0x31fc5a580e50536 0x1e627080f301ca) (w 0x2841dd84370229 0x189402f87a11006 0x1ff404180a70196 0x32c31280791002)) (q (w 0x2a429b807280f3 0x32ec02a805b03d6 0x7fc0658625019e 0x10c1d586570976) (w 0x60407580ef09a6 0x7a02ac1270a5e 0xbac0c785b30376 0x20a4413842d047e)))) (q (q (q (w 0x19fc32880551066 0x10c15e83cf076e 0x14bc25d818103fe 0x23b427a812709a6) (w 0x3ac12b83590dfa 0x13840798c7f01de 0x10e40c1401f80f2 0x17c02980a10792)) (q (w 0x1ff451685230106 0x200c3d0880d1002 0x1b043128079003e 0x7e06783330196) (w 0x14e5798d9300b5 0x2a4269809b05fa 0x34e43f387eb00ae 0x14a02ac0cf0fc6))) (q (q (w 0x15c269809b0232 0x33c3f18d390fce 0x7e00f8055055e 0x1222029c1191b25) (w 0x1cfc09284a707de 0x3bc075809102a2 0x100c1ac86fd1a96 0xdec1638391141e)) (q (w 0x32c31281571126 0x118c06f814300de 0x7c0798c7f0022 0xbf42d78d0e80f3) (w 0x25c26c862d0b4a 0xb1c2528079064a 0x55c3c089691126 0x1c3431286fd0056))))) (q (q (q (q (w 0xd640058b39017e 0x117420a83330196 0x10ac2018463019e 0x50c0378011141e) (w 0x7c06f80f318fe 0xf4c0f088928057 0x24008834308c6 0xdbc0fb889280f3)) (q (w 0x1bc4b4807918fe 0xac00f80e706de 0x1bc46987608057 0x31fc0088143090a) (w 0x25e06f80f301ca 0xdbc03780790329 0x13d4067809701ce 0x32c312801f075a))) (q (q (w 0x11f4538402b8056 0x1e600484f50022 0x7c034801103f5 0x112200fc02b019e) (w 0x4fc0af402b8652 0x7c04bc13d0076 0x33c0c440a9819e 0x18205fc03b02be)) (q (w 0xa9c156804d0476 0x4561098760809b 0x46601d81c302bd 0x57c06781310279) (w 0x2a4400825b0752 0x1fe200fc01f0076 0x1fcc3fa8aa71472 0x442640a98c72)))) (q (q (q (w 0x215401a886e8003 0x6ec651817f035a 0x23b40f180a904ae 0xd61a5866306b2) (w 0x94417583b70d01 0x81c040807d0166 0x4dc2708a610b12 0x15c69c82770bca)) (q (w 0x189c0f187f10f3a 0x7c06780bf0696 0x189c01a85e11ab6 0x400f80cf0696) (w 0x1f843ed403580b6 0x1fda054c00907aa 0x112c288875f0562 0x1f9c03d8acf037e))) (q (q (w 0x76c0f383730152 0x431c86b11406 0x1fb43f8803500e6 0x1b0406787f50f3a) (w 0xda44d983330de6 0x1ee00c806f003e 0x2d413885150029 0xafc2d585a70396)) (q (w 0x189c1ac86fd0da2 0x1fe2054c0df0696 0x33c270827700f6 0xa9c0ce830880f7) (w 0x1c4225875f02ea 0xbf46c9873d141a 0x1b04037801900f6 0x15c13b84e10876)))))))) (q (q (q (q (q (w 0x1fb401a80730666 0x33c69c87f50f3a 0x1ee11f886e80af 0x118c0c986b71981) (w 0x13ac13880a90c2e 0x7fc0f385a7057a 0x12ec12b852f09b6 0x3bc1ac86fd0da2)) (q (w 0x21a054c36f01ca 0x18bc1f98b9f129e 0x2a2043c3ab0776 0x2a60398001030a) (w 0x1ec054823f10f1 0x1cc0938a5518fe 0x15c0658625006a 0xab462e40a9803e))) (q (q (w 0xbaa09bc76f054e 0x19fc3818c8f0356 0x169c15e84eb04e2 0x136c0ff818103ce) (w 0x1bf425d82570a5e 0x3bc07580cb06b2 0xdbc072813706de 0x15c05485e1024e)) (q (w 0xd40398001003e 0xac42b64035817e 0x10c0ff81dc80af 0x12ec29780eb0302) (w 0x18940ab80438032 0x176411f87f88153 0x10c3f58c7f0c02 0xdbc065862502ae)))) (q (q (q (w 0x2406785370412 0x3b408481a2817f 0x1fb43ce87eb017e 0x55c00c80430fe2) (w 0x33c065836f0c4a 0x82401a8537003e 0x9342974043824e 0x189402d812702ae)) (q (w 0x2fe1ac88ed0196 0x2cec2ce41098086 0x2cf421789d6826f 0x2418e82a908b6) (w 0x50e23a81d0827f 0xf1c34c85bf0775 0x106409f87f70286 0x10ec11a8c7f0116))) (q (q (w 0x1bc040807d111a 0x55c3f3873d01be 0x34e404d8c6b06de 0x1a406586250d76) (w 0x1fb400f805b0a6e 0x2406787f50f3a 0xd406781090fd6 0xd606780970086)) (q (w 0x892021c05d044d 0x18940ab806f05c6 0x8f412b8127015a 0x33c69c408b806a) (w 0xd5c22288b6812f 0x2f641bd8419071e 0x6642f28541073e 0x140c0ed81a507ae))))) (q (q (q (q (w 0x645798225044e 0xdbc0ab8a8100de 0xd6431286d1012e 0x1fb431c873d0196) (w 0x7c067808b0fe2 0x2401a823d0002 0x1bc17187ce8117 0x49c056862502ae)) (q (w 0x14a084c23d04ae 0x25b42f240539746 0x25440eb87ce827f 0x14c3bf8d0100de) (w 0x4243f880cb0c4a 0x14e11e801f019e 0x241fe80910a05 0xd4029808a8123))) (q (q (w 0xa743f340538002 0x156404b809b0906 0x1fc402d81e30bca 0x14c067801f0432) (w 0x2b2029c0350002 0x14dc045caad0152 0xd411e820900a6 0x25e04b80a9824e)) (q (w 0x1f9c07180bb00a9 0x11e407a4055819e 0xb7c00c80710166 0x97c20181570156) (w 0x12ac06f843f08b6 0x1a43ce87f90012 0x1c60678db30fee 0x4cc5bb83c31789)))) (q (q (w 0x8f4067856f0bb2 0x10142d082c28157 0x1a6447b89210096 0xfbc1f48641080e) (w 0x32240aa8d7513e2 0x2ac3fc80710956 0x1541d680910e7a 0xd411e85370afe)) (q (w 0x25c05487ed00a6 0x12e00f80cf09be 0xdbc0678bd709c5 0x12e04b80a90096) (w 0x55817e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917034),(1,143617366974359995321851920390),(4,223),(6,1134992874514546720),(7,12080971923),(8,127008090284239),(9,391843406701395982),(10,247603725516224686323537100806),(11,16980295867),(13,58830784421895),(14,193140106259071069617402273802),(15,1892538),(18,2292159898610926774211236304338950),(19,16846266539),(20,37783101309056309732311057),(21,13355376662),(22,127008760782983),(23,1040453024387555530),(24,1396172513025056790),(26,16107651131),(27,1085496165607530656),(29,1761313),(30,47832447057946),(33,11437774055451136548886),(37,837765744468385824),(38,11745304609),(39,6899902025021552533650),(40,95664424280086),(41,1053944573896122400),(42,837722860964732960),(43,2039832),(44,13208413754460539248678),(45,1425454),(46,170435509936150),(47,157235464634379),(48,98967859093672),(49,1466536),(50,916151798998420677817390448690),(51,1472695771055865862),(52,14564114486),(54,9150517408498885935224),(57,15704907872),(58,74961887160650264221007992),(60,9187518998432672448654),(61,76170813106325545887727642),(65,1288072927828508679),(67,32154429971679019530210918059777461275238670090246),(68,1116995523670302840),(69,435807788244037483034981957658),(70,6899897523071393882256),(72,8892262988718240293009),(73,119311441690777),(76,8634112156669644849190),(77,43433863675930),(78,702630269467631676),(79,9150666051479267770566),(80,2147663891),(81,58830448975883),(83,1121498565689401367),(87,98967322066977),(91,2028471242300489109506482273075206),(97,1135043461646614556),(98,136903762043084),(101,428),(102,529901812135089093925043077267),(103,183),(104,2515283741154743727621145616498722),(106,792727004046802990),(107,886435798775119776134115835951),(108,1139539361136001198),(109,66498779238556251163148428),(110,1135007167561515040),(112,2072811),(115,2147663886),(116,1058448728111824942),(123,856740954015589664296890794010),(124,9187559539076259971189),(125,188022394642502),(126,1396211548909396023),(128,32342566154381060164829198),(129,136903627759817),(131,1540284404713398287),(133,968387729405567022),(134,16846184635),(135,14832812243),(136,113809185431598),(138,12482723864),(139,684599923609698330),(140,3691397153),(142,109417084870027133808402474),(143,5839077402),(145,14362787926),(148,138555109081181),(151,98967322067099),(152,5906292791),(154,1040455770481967273),(155,8486321981819093180463),(157,190221015179275),(158,12214255649),(159,8892123335893340446762),(161,544997683828957216),(163,58830852251686),(165,9298240005716868825102),(166,132503030603822),(167,968387732626915470),(172,14943150755038969987094),(173,12081062056),(175,14362001441),(176,9596829718),(178,12766687287315572318227),(180,16174669977),(181,70730683843130786994831495),(182,247603725626923168463912583183),(183,136901412945974),(184,247614305093066008950760161294),(185,9150666051479267237934),(190,972895723186290714),(195,91819019944070),(197,8892123343589384847392),(198,124804368777350),(200,9298276034513887756375),(203,14905419600110310195234),(204,132505379938511),(205,99515601338502),(206,98967926202510),(207,508963386433069073),(208,102816149667997),(217,74962256293718159898493070),(218,454664764135704246773122379615954704531483),(220,8855364999164310536224),(223,12987070831176561827872),(224,8154433776309922652310),(226,69519949702104501967241248),(227,1585320401323098144),(228,7302553858654636807934968194465862),(231,100065759461426),(234,927821796849270799),(236,8633895950353567440950),(244,1693419988130267224),(246,14905446625006609326090),(250,16980582641),(252,128654538793098),(256,7342497225311909192203862630547462),(257,71032878246906568029356166),(262,250),(264,123623216840922668328001550),(265,12483502138),(268,95664692748343),(269,47834259308566),(270,1558314196385636378),(272,1657386792058101839),(273,563016481458970721),(278,1135039612953878697),(279,1010265462141227400649450840096),(280,563012083009683516),(281,8634112167667311665194),(283,479173073694554328114105977979566263894043),(284,1085484072321990798),(287,968342645871214618),(289,206716307144808),(290,6174728221),(292,8523328107241766830103),(297,208915598712892),(298,9335178522162370076818),(301,837753100084658209),(302,11289668611578937106450),(305,1657386792527724592),(306,12080996520),(307,100067639189650),(310,59485062437019639940397353020015870024),(314,47834259308599),(319,132503232192683),(320,1135043459901522009),(321,594281949503860105449023422496),(322,30831187460379394424700950),(325,2170465444918431516323609156255773),(328,15704260654),(329,1711436585126035516),(330,1116992771535339574),(331,1657386792527921200),(332,5906292758),(335,1711436585663037500),(345,96768433111086),(349,289710311758856785499586412571),(350,1751930493898776586),(352,113652235457531251960594505),(354,132506923262127),(355,53332488683552),(364,103366174007456),(370,1711436585662947388),(377,247617327555184481319606550551),(383,12987642814167827873808),(384,5111761502069724527681245322559536),(386,851283145655648417),(389,9298194899894627131471),(390,436892596376313870),(391,2028456387322359838346022978994186),(401,12080971943),(403,103365569912985),(407,69823804979453883109982376),(409,413),(411,12027664488512367419398),(412,12027736546106405347334),(413,12027736550504451858438),(414,842270997390508185),(421,432),(422,103366106898592),(424,1139543212648005808),(428,420),(434,767592345192441872949510070319),(435,544997684231807063),(436,416),(437,424),(438,8855477611153751400601),(439,2147696662),(448,1053944579198673056),(449,13577600841912312234087),(459,1080992560946405475),(461,9298276038364058402992),(462,13624377485),(463,58830784872486),(464,264949393471234821048244518918),(467,53332488618016),(471,68727597793372),(475,1823976541990764550),(477,1841990940500246534),(478,123623216985037856403734538),(479,188022394642454),(480,1747451636638908488),(482,68727262249052),(484,1751918947952836614),(486,139100905865312),(487,1769933346462318598),(498,222653386547206),(501,17531121683048928624328710),(505,15053106169082507141192),(512,15052993577442286829597),(516,563016481458970653),(518,26391433527334),(520,4464562479129916882973),(521,15052993577442018426905),(523,297135835857889432578000748568),(526,15052993577442018517068),(530,463901001410535438),(531,8634076139426088599690),(535,138554908500148),(536,193132550029904561722414415878),(537,1745010702),(540,1747451637511462984),(541,53331481591834),(542,871584749913088801011032358944),(545,72846488427326089379152024),(547,103371644007166285533864018),(553,124807120543914),(554,1085459879709556752),(555,1116996073761800344),(556,7464550726651088202417856934846512),(558,1040449725315334290),(567,1053968769124950074),(573,106394327382977051152007200),(575,47832447057934),(576,14020088512500718198876),(577,70729023456002026030497818),(606,563003285104230429),(618,871585959134056320822714048544),(622,1917155),(623,1884387),(625,117659959230487),(644,463901001343385614),(653,72544035498868367010684970),(656,13282160193960348811304),(661,1121523315976298665),(662,6174728218),(664,76171514195260714266558664),(672,58830449360938),(679,76171551088751611135262861),(681,9335110973667195592874),(707,7464550728467797728579036809797680),(709,1053955568945561626),(714,7785340978),(719,15772401851),(731,1666400588180938805),(733,549708249222767296874497179670),(735,4966318099),(738,1135039055613829232),(740,1135043455740772441),(741,563008782595235866),(743,206716575621224),(754,59380809392170),(755,8634112167667311427626),(757,14563614836),(779,14315123789751604543522),(786,3514655),(796,1053968768856514614),(807,16980361403),(810,247605539200129040543652315146),(813,940910601039015841510602686524),(816,109420552303951541581463578),(817,3547439),(818,3186995),(819,9298240006267967332527),(822,131953476305008),(825,3547447),(828,810740302104764449),(830,13208332681418425950255),(844,262473514573395310948597170186),(848,3514703),(854,3514711),(856,563012083009773610),(859,13208413748962376736809),(860,549710667369743574252695142414),(861,3514715),(867,1053922586415644778),(872,3449191),(878,1010267275345448851108805279782),(881,3481963),(886,1058448728716075162),(888,68725987016736),(891,68725986951200),(894,3449203),(895,16711794766),(907,623996742093032377856596476104),(911,68727597662268),(915,1116992771535577142),(919,916151800548483178192161341490),(958,1126002723327918234),(975,819735405792378934),(978,75566497644411818020651146),(983,12080971872),(984,139100771729562),(989,1288077325875019805),(991,594281948618137126052137533466),(993,2914918868503589240846),(995,138550546071676),(1005,8486322025257252274310),(1012,136905304703000),(1036,98967322066972),(1052,24832032869),(1053,12987070831177165439005),(1087,8633913992245169733770),(1088,8634076139426289926282),(1090,1117019159009239136),(1091,1117019161626460249),(1092,1117024659184681049),(1097,12483035163),(1101,1135035759427666013),(1113,3481959),(1115,247614002861602096447494873094),(1119,563012083009781840),(1121,3547423),(1126,1040445325121503367),(1131,13577348635934796931113),(1133,1288082823433101326),(1136,103914385932346),(1138,188022327394326),(1140,3514721),(1142,3449143),(1149,1134987379708313724),(1151,594245071879327059109264850984),(1153,3481903),(1163,166029410197518),(1166,1117010367546597430),(1178,139100771664026),(1182,3416411),(1184,13208332673172088709158),(1185,190221686333466),(1191,12987016787981905428497),(1197,999917329071677587),(1201,9298240005716868595754),(1202,16912711773),(1209,1711436585998450748),(1211,137451504312474),(1215,113259361722383),(1223,10470162465),(1225,14020088509751603503133),(1227,1126029114626760843),(1234,76171551088751605766504582),(1241,3416427),(1242,10470228001),(1244,1085494515534741673),(1245,1080977166776803345),(1246,1585335794821431328),(1247,1693422187488927769),(1253,8486434621845811880075),(1257,15200626076826045120544),(1260,12148146336),(1262,623996742093032377856596467912),(1263,262466865186225991416331452422),(1264,1058448727910498350),(1266,819734300642893839),(1269,9298240005716868702286),(1273,8389599320),(1277,68725986967626),(1281,13356005721448725102666),(1286,1585329197751664657),(1287,1040449725517127830),(1288,1558314197057093658),(1289,9335137998015013798062),(1293,999913480378474635),(1302,12987052816778052313120),(1316,999913480378728583),(1321,1288077325875019790),(1322,1288077325875019802),(1324,13208413754460270772294),(1330,132503701790865),(1333,1612416773058781282),(1340,1126002723126485146),(1349,9298244509318241714379),(1350,1504245711217672239),(1365,9298240006267967332522),(1367,9150666051479267893455),(1369,792729753094414482),(1370,1630361895557636173),(1374,9150666051479267508390),(1378,788210208669253766),(1381,8523413684433464967302),(1388,1558357079889813530),(1390,12766281923774676959310),(1396,9224214310052061986962),(1407,112443752373287389384835154),(1411,76171551088751611135893706),(1412,8560329705972183711912),(1416,9224218816401273946282),(1418,1612416766616059942),(1419,108208048433055081739894822),(1422,170427993727014),(1423,1040455773166624934),(1424,69823804979453883109982342),(1434,1044962122311327951),(1436,1040449725315375251),(1437,1035927976296177703),(1440,76171219020329538498928782),(1445,136903022723096),(1446,1135039062928728152),(1447,131951865233435),(1449,12322934001327489499150),(1450,932356183070220359),(1456,56826413423925238221193362),(1457,842269349062525062),(1458,9224218816400871252138),(1460,1135039612953886896),(1462,127008760971335),(1463,138548934877277),(1464,1135039063197065312),(1469,1504261104783187982),(1471,8670987641421523443850),(1473,56826413423925238221193367),(1476,1139542659670909103),(1479,508960090113040416),(1484,1040455770549117063),(1486,1000289707918863523600560095266),(1487,12987016787981905813536),(1494,1540340479806816278),(1496,68727597400093),(1498,4612194978516896579613),(1499,136353804386393),(1500,1711436585998188573),(1501,190221350682650),(1502,1135035757279961163),(1503,12618036865013211848759),(1507,623997044324487282064853745838),(1508,1288059731944095769),(1510,8855364996965891448886),(1512,927841582420713487),(1513,1135043456008978492),(1516,1612347497450889254),(1517,1288131758478589974),(1518,157232109068302),(1519,10552672603039532548143),(1522,1117024664487215270),(1528,70730646949646492027437227),(1529,9298276032309361516649),(1530,14020088508102268649501),(1537,13873068568094002020448),(1540,1116996623987441784),(1547,199027308748835),(1554,9335178535360402374837),(1555,1135020362305347662),(1558,9335169525961721348283),(1561,127005338452137),(1565,128654941421674),(1573,113256879095883),(1575,544988887400054809),(1582,126455918166118),(1584,113256140496911),(1587,103365838373009),(1589,1288055334098911249),(1591,12147884065),(1594,12987070839973862440977),(1596,1612398074985766950),(1599,1753174),(1615,563016481458970684),(1616,132506722099345),(1617,767614100285683728870908674075),(1618,1117021358502240355),(1623,1666390692912095282),(1631,1135043453593067613),(1637,262473514573395310948597170203),(1642,932341891634348167),(1644,3288653839),(1645,8634076139426088837262),(1652,1121528812259319953),(1655,1080943082922696719),(1665,68727597793377),(1670,1117024663345430617),(1672,1134986277444886544),(1673,995410430440046736),(1682,1630361895893065770),(1684,74962256293718157952106630),(1688,190229135417370),(1692,102266795638811),(1699,896344759624742151614636867626),(1701,24830951459),(1705,1396172515172605999),(1708,190222692925451),(1712,13208350699117684908079),(1714,927843781712404495),(1720,104581381609634144050708506),(1725,132503030595617),(1736,103365838307361),(1739,10552654602935479763064),(1742,8486322008206566809616),(1743,6899875013319594303622),(1746,7600900817820719300686),(1748,8855473083357954695207),(1749,1135043459364593742),(1750,96768432914478),(1754,16712081454),(1756,1540287703248658454),(1763,93469629595694),(1774,102816082534545),(1781,1126002722589614234),(1786,116010692018355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc1fe8ad907a1 0x31ac0ab87e70e7a 0x189435d8d390136 0x137c50980cb0ff2) (w 0x12c02a800900b6 0xd400f80cf00a6 0x403982188097 0x224a029c0cf0fd6)) (q (w 0x8f404540558096 0x14dc06787eb0412 0x15401a804b00a6 0xd409b805a806b) (w 0x7c02580cf0fd6 0xd408c813c806b 0xd409e8257019e 0x8f41c04035819e))) (q (q (w 0xa0c400404b82ba 0x2f641ab833680a7 0x15640488070132 0xa1c2d382bb0b55) (w 0x1a5402983ad00aa 0x3cc07780eb079e 0x1b443f188070f42 0x11bc05183590dfa)) (q (w 0xd402940559012 0x11d457f4053803e 0x31d424b84a70872 0x10c41e48a0d129e) (w 0xeb41f280a10e0e 0x154073801b00a6 0x1e84401846f0146 0x1b044048801100e)))) (q (q (q (w 0x33c1ac86fd0666 0x82401a880b003e 0xf04516880c80a7 0x108c55a82bd0562) (w 0x1ff40dc8b9f00fe 0x202440087a11006 0xda44d983330d82 0x32c31281571016)) (q (w 0x14c1b780e50ec2 0x7c23780cf0fc6 0xca40a74055806a 0xedc5ce40718132) (w 0x76c01f82690bca 0x89c114887f033a 0x15403881a50352 0x202440387a11006))) (q (q (w 0x3ac07780df1016 0x1f8c52a8c7f06de 0x1894029815700de 0x7c06780350196) (w 0x3ac0338336807f 0x342029c0f301de 0x93c1d040558d62 0x39c147808104b2)) (q (w 0x154053835911da 0x26402c8515101a 0x20243d0880301ae 0x1f8c0d683590da2) (w 0x16c00f8807019e 0xfe01a880b007e 0x96c15883671019 0x202c01f803b02be))))) (q (q (q (q (w 0x7c01a8801100e 0x14c0928482807f 0x1f8c3d083ad1942 0x13245bd4055819e) (w 0x1ff46b282f30202 0x20043d0880300aa 0xfc06586a11012 0x2641ab850f0412)) (q (w 0x35c40387e3035a 0x7c06783590da2 0x5a402d4055806a 0x1f8c072876100aa) (w 0x15601a803f019e 0x1dc2878ca10e7d 0x7c06780d71aca 0x76c09f8bd880e3))) (q (q (w 0x8f41138225034a 0x39c037807100b6 0x1b44404880700aa 0xfc00f803506b2) (w 0xc6018805a80ab 0xec0af804b01f9 0xd64476803f00aa 0x33c3f1801f100e)) (q (w 0xedc0f6403f806a 0x1424212804703fa 0x11e07580ef02a6 0x12e3fe82370371) (w 0xd43f180e50229 0x1245a94055819e 0x1d82024c07f02ae 0x283420982f9064e)))) (q (q (q (w 0x10c41dd89d3033a 0x6c466c82270452 0x201c3d08803034a 0x200406787e3003e) (w 0x82403786c1006a 0xccc40587e3051a 0xeb4020835911da 0x284065862517b6)) (q (w 0x33c01a80e706de 0x1f8c403803100aa 0xd402a835911da 0xdbc025801f019e) (w 0x20043d0880300aa 0x189419986c11016 0xc601a80cb0d42 0x2004018821304b5))) (q (q (w 0x1d840b48031806a 0xd406787e301ca 0x284403e89de8083 0x11c40781570876) (w 0xeb4020805b1426 0x14dc40088070f42 0x189401884df007e 0x3bc00f80cb0d76)) (q (w 0x33c01a87e301d6 0x16c023809a8097 0x1e8402587fd0082 0xd43f1801f100e) (w 0xfe01f8537019e 0xc43f1823d0085 0x39c037835911da 0x1060678035007e)))))) (q (q (q (q (q (w 0xff42878c7907a5 0x359403b873f1942 0x1bc020805b035a 0xd64368803f01ce) (w 0xd43f1801f100e 0xc60048031019e 0x96c02680f300a1 0x201c018803b02be)) (q (w 0x200406787e3003e 0x31d4437401f806a 0xc60d68d9d1b52 0xd641680651065) (w 0x221a01fc6f70ff1 0x1e2020c4630022 0x25940e340438206 0x117a025c0cb11d2))) (q (q (w 0x241e9404d8012 0x15600483d480a3 0x116a032c00907a1 0x244ad40718012) (w 0x1e60048a4880e7 0x167a03fc0090c9d 0x245a0408b8012 0x2660048880812f)) (q (w 0x1ae2053c0091435 0x245f840a98012 0x2b600484268157 0x336a05dc0090b75) (w 0x240b540bf8012 0x1060208bb68013 0x34a2068c23b00b5 0x7c402d40d7831a)))) (q (q (q (w 0x25604a805a81c7 0x16a07ac1bd00b5 0x8240fc40fd847a 0x4260f7805a8203) (w 0x16a08ac21f00b5 0x8245844119836e 0x4ce3ed805a824f 0x2b2a09bcac500b5)) (q (w 0x824590413f8412 0x5465c4805a829f 0x16a0b4cb6500b5 0x2dfc02d416b9566) (w 0x186030805a82ff 0x16a0c1c19d00b5 0x8245e3418588a6 0x6366c8805a8313))) (q (q (w 0x16a0c7cd9f00b5 0x14ac02d419398ce 0x67610487a4832b 0x16a055c2090155) (w 0x377402d41a38dda 0x6ae162805a8353 0x16a0dbc9b900b5 0x4d402d41b9919a)) (q (w 0x6ee104832e826b 0x16a0dec30500b5 0x272c02d41c39732 0x72e333805a838f) (w 0x3620e8ccd500b5 0x1d402d40d98412 0x226044805a80eb 0x16a036c06d00b5))))) (q (q (q (q (w 0x6cc02d41d796c6 0xde01b805a8367 0x16a0eec20300b5 0x24402d41e19866) (w 0x24601d815e80b7 0x169a0afc4b30461 0x16a0f1c4eb09ca 0xe5c435405b829a)) (q (w 0xca458a8a8a829b 0x79e0cc823900ca 0x7ae0568099069d 0x7b64b283a717a5) (w 0x7be26e81f50311 0x23fa0f8ca8b00c9 0xadc00f41f58ac6 0x7c1788c2c83ef))) (q (q (w 0xecc108840083f3 0x1ac443d41fb973e 0x1f140fd420390da 0x150452c84e90ff2) (w 0x136c2f286b11a8e 0xd2c46183330d82 0x50c1b586e31166 0x21bc5da882c8287)) (q (w 0x8420a1c14303f7 0x8bc25e85410762 0x21744188879029a 0x1b040a187f50f7a) (w 0x50e1a588c30666 0x1792101c20310ed 0x1162103c84b16e2 0x371c15981110456)))) (q (q (q (w 0xfaa104c059034a 0x55c07380b10146 0x8ac0fe80d500de 0x29642c381a50046) (w 0x1bcc26d851100b2 0x22cc1a588c30666 0x50c0fd81f706d6 0x264c23881f48047)) (q (w 0x28b441d86b7049e 0x53439785c5037e 0x1fd4418886b10f2 0xccc38d86c10046) (w 0xd6437e836b1166 0x15e0b380568047 0x7a058c2071099 0xbb400f40d584c2))) (q (q (w 0x6fe17a801e82cf 0x7a0fac5dd003d 0x38c00f41f383e6 0x4b6096801e81c7) (w 0x7a0fdc2cf003d 0x4ac00f41fd85de 0x81e169801e8257 0x7a108c2d5003d)) (q (w 0xb6c00f42138bb6 0x87e168801e8433 0x7a112c1f704b9 0x42400f42278596) (w 0x8a6178801e8213 0x2382117c2cd003d 0x1fc00f423583ee 0x22e045801e80ff))))))) (q (q (q (q (q (q (w 0x7a11bcaab003d 0x7dc1f54239926a 0x5460a8801e8477 0x7a0b4c169003d) (w 0x2d8400f423d9706 0x5fe0bf801e849b 0x7a127c9e1003d 0x7dc32a425192ee)) (q (w 0x6160c2801e84af 0x7a12dcc09003d 0x63c00f425d9b4a 0x6760ce801e831f) (w 0x7a12fcb11003d 0x6a400f41a38346 0x9866f5801e8353 0x7a13bca79003d))) (q (q (w 0x3a400f41ab8356 0xa0e574801e81d3 0x7a14dca65003d 0x1ec400f429d867a) (w 0x6f60de801e8543 0xa0e3c1c7003d 0x72c00f400383ee 0x5e00b801e8397)) (q (w 0x7a06cc0d9003d 0x1d400f408d811a 0xa8e3be801e80eb 0x7a044c089003d) (w 0x75c00f406d80da 0x13e027801e83af 0x7a0d0c1a1003d 0x43400f4037806e)))) (q (q (q (w 0x7e0ee801e821b 0x11a0eec1f70401 0x18e42d5404783ee 0x2ce07580b3016a) (w 0x20ca05ac0570521 0x2474235886d177e 0x16920fbc123088e 0x80631c87f90e4e)) (q (w 0x2b2152cca510d9 0xce04a81d10066 0x219423a84710515 0x30c4b982c70f8a) (w 0x1c6c16e81fd16de 0x1ac42e440958666 0x12043aa40418082 0xab413241d19a22))) (q (q (w 0x104444428b854e 0x80c5a6828b0083 0xa443742ab83b6 0x2014c45903a2) (w 0xaae26f81cb0556 0x1fe2111c22310dd 0xaaa15ac7f10d62 0x47401a42ab80fe)) (q (w 0x1bf41b586e30e5e 0x5dc26a411d86b2 0x6a426a42b782ea 0x30c08e824b053a) (w 0x72c19986c10286 0x7da0a1c20309be 0xec04881f78816 0x1ab40008143053b))))) (q (q (q (q (w 0x137c0e580b10196 0x50e03f81db0556 0x87a104c2090445 0x21e4172824b05ba) (w 0xa4410485c50e5e 0x1d426f81cb0002 0xdac45983590dfa 0x88e19986f30e36)) (q (w 0x64c125822b0601 0x7f415b821f0612 0xccc36080230186 0xa7403a84df0396) (w 0x32c35680010522 0x50c11184df0396 0x444032407580fe 0x50e11088288223))) (q (q (w 0x83201fcbcd007d 0x7ee03a819383f6 0x72c114815104bd 0x22da0a8c1f509be) (w 0x140437880ef0836 0x295416085a5050e 0x53443c836f0876 0x21ac3fa85c50e5e)) (q (w 0x40fc820910ba 0xd2c46183ad0226 0xccc38686f300da 0xd6437e836b1166) (w 0x54603a81fb02a2 0x11ac09e81310121 0x7ec0a8806d0122 0x27ac330811c8263)))) (q (q (q (w 0x44c0fc80010466 0x1b8c06586bb00ea 0x38c0ed813106d6 0x21ac6928830823b) (w 0x7d44cb817e82a3 0x34401487be82ff 0x7f415b83090456 0x1bcc36080230186)) (q (w 0x2e7a011c3330e36 0x8c43b8833197e 0x1b04089800103f2 0x137c0bf811d0666) (w 0x7da011c0750262 0xec04880cb0d5a 0x81a011c1310046 0xd141e681c104aa))) (q (q (w 0x7c0748093000e 0xa4410980e30aa6 0x3cc0ab812300de 0x45c1b788c301be) (w 0x1e3f581130696 0xccc38685af1805 0x214403a800710a6 0xec00b40078046)) (q (w 0x1fac02e824e803f 0x7ac1c180328053 0x1bcc037802916e2 0xd2c19984330ce6) (w 0xec04880f3003e 0x1d408981c7000e 0x212c428884f0fd6 0x137c0bf40078046)))))) (q (q (q (q (q (w 0x1d401180070522 0x7e08f8122800f 0x294c037802b0159 0x8e1a588c301e6) (w 0xeec21d841d1419 0x3c43ce87f50862 0x29540ab804501da 0x230c091801f02aa)) (q (w 0x20e419986c10696 0x6d200fc3590dfa 0xf845c78b9f182e 0xccc360834b1186) (w 0xdac37180cb0d42 0xa619986f30286 0x23ec24280730a61 0x7fc11d402b8eee))) (q (q (w 0x352c4ef86b10462 0x118c038840313f6 0x1bdc37884ab07ce 0x37c077810b0056) (w 0x230c1d680e711b6 0x4841ac86fd0696 0x12644a74033824a 0x136c00d85410862)) (q (w 0xccc36087c510ea 0x27ec4a0828e80bb 0x19404383730362 0xf5c1f687b910b2) (w 0x76c02e86f70d62 0x2b419483450266 0xeb4019806f02a6 0x1b041a58673038e)))) (q (q (q (w 0x72c1b588b30666 0x494090810309be 0xf1423180f88067 0x21bc2ad86f10956) (w 0x44439e405d90d2 0x1bdc63a837307ae 0x1fcc31c87f91406 0xccc360805d0066)) (q (w 0x137c0e5836b0dc6 0x1b5c0e440338206 0x1ce15e805300bb 0x2b41e4832900b9) (w 0x1cc073806f0036 0x21c437b86f106b6 0x21ac3fa814d10f2 0x49401987bd10ba))) (q (q (w 0x71c1d685c70242 0x137c0e5836b1166 0x42c072802a8067 0x55411f80df0ff2) (w 0x230c0e381030066 0x19941e0402b8696 0x1194137822506ee 0x32bc50185a508d2)) (q (w 0x1fcc31c87f901ba 0x102c01181210fea 0x48c41c801f038a 0x1b8c0e383ad0056) (w 0x72c1ac86fd06d6 0x7e03f800709be 0x12404185bf03b9 0x21d441a8bbd09b6))))) (q (q (q (q (w 0x137c0e5887910de 0x32c350834b1186 0x179a011c36b0dc6 0x544438402b93d6) (w 0x9b2019c02b07c2 0x9c42da82570a2a 0x196c1e284db03fe 0xf9c41689eb105e)) (q (w 0x137c0e581430052 0x22cc199871b0de6 0x49425586f706d6 0x21c404181dc8093) (w 0x494024814d1062 0x72c21f823f0242 0x1b8c1a588c309be 0xec400e404986d6))) (q (q (w 0x484092849d089a 0x3dc20580f314a6 0xcc0c080490246 0x1bdc25589bb06b6) (w 0x1aec3718023137a 0xfc46186c10d5a 0xd2c19980cb06d6 0x1fc00f84df0396)) (q (w 0x72a003c00700ae 0x1c14880e109be 0x1c07e839a800f 0x1c6da808b00fe) (w 0x760ae8036800f 0x7e096812b0335 0x142011c27b043d 0x136c019c1f114d6)))) (q (q (q (w 0x35640a983bc8093 0x1a02bc52d083a 0x12b42964007819e 0x48c27188e480bb) (w 0x20e139826680eb 0x21e3f982b50fe9 0x1fcc3fc8c9f0fe9 0xabc13240938fee)) (q (w 0x36e41858868815b 0xde444d40e18056 0xdba074c52d1776 0x32c31281570032) (w 0xc8c15380748033 0x2fc0d983290232 0x2f9203ac4dd155e 0x9d203ac075022a))) (q (q (w 0x48c07d891d0816 0x63205fc0cb0d5a 0x58c06181fd064e 0x3b60d1807f0522) (w 0x137406586ad00e9 0x75a03ac0070346 0x68c26e800702e6 0x6cc04a808881e3)) (q (w 0x13740b382650232 0x4148800700fe 0x6a404682d8812b 0xa2c21e408d856e) (w 0xa4404a808d16de 0x68c03a80cb11d2 0x1d6076807f01e2 0x4d455e81670645)))))))) (q (q (q (q (q (q (q (w 0x1d410c821f021a 0x8bc1064075800e 0x3c141408d80ea 0x25600381e10546) (w 0x3a076c08300e9 0x1c0f080ed01aa 0x33203ac075011a 0x1ac06d802f021e)) (q (w 0x110c1fa8199070e 0x424071800700b6 0xa42017c211004e 0x361eb829b001a) (w 0xffc68983a30291 0x75c017800d02f6 0x9f4013859b0386 0xa9c13982110a4e))) (q (q (w 0x3f413281bd16d2 0x1c03f822d006e 0x3607184dd00ea 0x9e3fc81d90fcd) (w 0x1f9c3bf811b0b95 0x32017c7f30ff2 0x3603a80e3003a 0x7600681f50129)) (q (w 0x6dc10f81bd006d 0x74006800700ea 0x1d40db8062803b 0x3600e800d000e) (w 0x3200ec93d0439 0x1743f5405b8326 0x48c1b780f30efe 0x48c01e802680bb)))) (q (q (q (w 0x1e7c01e8122804f 0x4b426e81b9155e 0x1fe2031c1130256 0xf43fa87f30812) (w 0x48c031807f0186 0x44c003806d155e 0x22c26e805b001a 0xa4415384d4807b)) (q (w 0x32c47480d10306 0x4b406b406380de 0x36b2035c0070256 0x44c0ab806f00c6) (w 0x32c312805b001a 0xf603f808b007a 0x84c0b481bf00c1 0x18600381b701fa))) (q (q (w 0x19043fc801d0efd 0x2ce409181570026 0x5ac0c781a500de 0x6e408982b31b5a) (w 0x16c01e8061000e 0x4e01e80fd001a 0x118c4f9818b10a5 0x5ac06480c100e2)) (q (w 0x44c6d68089004e 0x22c01e805b001a 0xf407e807f0026 0x30c0b182908027) (w 0x6e403f808b00d6 0x34009805b000e 0x1fc0c281ca803b 0x5cc035402780b6))))) (q (q (q (q (w 0x3a456e403d800e 0x1aec048803b0226 0x1fc26e803d0196 0x340138013003a) (w 0x340d58036801b 0x832006c01302ba 0x33c0064013821a 0x6541548264801b)) (q (w 0x38c26e8007001a 0x11741b680fe803b 0x1f1c0af8818804f 0xb740fe866d1876) (w 0x4d40fa807f049a 0x1c00e8283021a 0xf6139821e806f 0xde00682a9006d))) (q (q (w 0x22c26e8135001d 0x16e01b801d000e 0xdc02d80d50045 0x9ec01e4023803a) (w 0x48c0798160806f 0x4b4013879f026e 0x22c26e80070256 0x2ce4013405b8046)) (q (w 0x22c26e805b00ba 0x9e0118113000e 0x7541bc8b6d0f85 0x4b412e81870d8e) (w 0x4bc08980070256 0x1c04584dd026a 0x16e00e8023004e 0x25946b8823f0b15)))) (q (q (q (w 0x48c08980cb0d76 0xbc065862514aa 0x16c00f808b0226 0x7e03f8023004e) (w 0x3d46e380130059 0x22c05a800c8027 0x1c00e8013003e 0x1e067800d1b6a)) (q (w 0xe404782410149 0x2f7c08d8a10801b 0x1e41b9839d001a 0x25940b183a707ae) (w 0x189416e80c317a6 0x365a006c0cb0d76 0x7615680139772 0x2694108800d04c9))) (q (q (w 0x1c0fa81f304ee 0x7b2006c26700fe 0x2ac053803b07ae 0xb7411381fd033a) (w 0x402082c6803f 0x5e40bb80b112ca 0x76c00f82d902ba 0x99400e8bde803f)) (q (w 0x189416e81fd0186 0x7c199871b0196 0x1dc0e88cee803b 0x40188203042e) (w 0x32c47480870162 0xdac48183330e36 0x7c00e82d902ba 0x76c0038267001a)))))) (q (q (q (q (q (w 0x25cc2e4400d80fe 0x12c14589651b2e 0x32c3128bd302c6 0x7f416e83330e36) (w 0xb6200ec1fd0186 0x1d64208401f82ee 0x365c4b289b5189e 0x18940e7801f0186)) (q (w 0x78c00782ad0196 0x1bf40fa82110496 0x105a007c01d06b2 0x4143dd85b50726) (w 0x11ec149897306b6 0x7b4025801305ca 0x23a44c78bd312ca 0x7f45ef82530186))) (q (q (w 0xccc38d80cb0c4a 0x328c250401385ba 0x73c23d83730062 0x5740ba84a5160e) (w 0x23a435d81410292 0x23b41b589030196 0x7d4108824b06b2 0xa240188b3a803b)) (q (w 0x744c7896508f6 0x23b406588e909be 0x7d4108824b06b2 0x153c0098211017a) (w 0x76c26f81f5001e 0x1c006800b0202 0x156c119400d80fe 0x214284886910de)))) (q (q (q (w 0x22c043802b0a36 0x3403f81db000e 0x137c11b400d815a 0x4e006800f8472) (w 0x76436819f0ea5 0x21bc43a8bf31ac1 0x74011c09d003f 0x365c156825a804f)) (q (w 0x2ec443c402b83fa 0x24c061802b0046 0x32c31282dd03fa 0x115a011c36b1166) (w 0xae0bb815b055a 0x56a00fc01f0ff1 0x25942404031855a 0x7c0188d970002))) (q (q (w 0x87c125872f0056 0x32c31282390046 0xdac45983330e36 0x1d42011c3590dfa) (w 0x30c0138cef17ba 0x189416e81fd0126 0x9e1b588b30196 0x762d7801d0e4d)) (q (w 0xa9409185eb00e1 0x7c00e85a70b2a 0x8f41258df50e5e 0x8e40118027043e) (w 0x1bf41b588b3001a 0x4e003801306b2 0x30ec3e38bf51031 0x760fe82dd055e))))) (q (q (q (q (w 0x2d3c3c98bc90fd1 0x760fe801d0fea 0x7410f82af02b5 0x1c6c06586250472) (w 0x34009800f0666 0x39c0238156801b 0xd440058100801f 0xa84114827f04ce)) (q (w 0x2e00680070472 0x32c3128917001d 0x65a007c36b1206 0x35841db86b709ce) (w 0x3bc0f281df09b6 0x245c284800f0166 0xdac459890301ce 0x23b40d68b1d0dfa))) (q (q (w 0xff417f401386b2 0xc8438b801d87ae 0x32c47481e7012e 0x5b2011c36b1166) (w 0x179420682050f4e 0x136c12c86b70742 0x8c41780351052 0x1bc040808500ee)) (q (w 0xdac4598b1d0026 0x6b41ac86fd11da 0xeec36e4023800e 0x2cc07781cd03ca) (w 0x1bf407384250a12 0x22cc0d684fd06b2 0x32843a9402786d6 0x9c04280771066)))) (q (q (q (w 0xa9443984fd0a1e 0x15fc0d680230f82 0x8e003836b1166 0xd8429083e50db5) (w 0x1c340d389f30486 0xae07785af0666 0x85c1d081cd0485 0xae0158b1d042a)) (q (w 0x39c0ab80b301de 0xccc38680cb0c4a 0x1bf4476836b1206 0x21a442a87b506b2) (w 0x277403240318b5e 0x20b43a6809707fa 0xc4037808500ee 0x1c011886d10de))) (q (q (w 0x11400a40238afe 0x17942a0801b0ac6 0xe5405b40158a12 0xc135871f053e) (w 0x841cf401b8172 0x55c051801b035e 0x1c6c065862501ce 0xb041ac86fd0b4e)) (q (w 0xccc386836b1166 0x9ac1f9871e8037 0x1f400183bb0fd6 0xb0405c801b0102) (w 0x1fdc39387f30b4e 0x1fc410087f90c72 0x1bf4011879d0fda 0xdac1ac870d1166))))))) (q (q (q (q (q (q (w 0x34003808b0666 0xca458b40038016 0x314038804d085e 0x6b406f80f30246) (w 0x740284021800e 0x20b4674874c803b 0x9a018c08500ee 0x240c48b800f09b6)) (q (w 0x84146400f86d6 0xdac45981e70642 0x1bc0d6835911da 0xe8400a4021800e) (w 0xd5c039828c802b 0x1e9c26d8d61073e 0x1f4010882f1052 0x15fc0d6800f010a))) (q (q (w 0x23b41b588b30b8e 0x1dba007c00706b2 0x3c07380e50562 0x840188c5c8043) (w 0x2c0458007001e 0x122005c00d0006 0x1bc5e889e507fa 0xc005816e801b)) (q (w 0x2446a9813c8007 0x2e003835911da 0xabc3b789bf10d9 0x5c4378c5d055a) (w 0xec199870d0016 0x944001c0030122 0x9e4612400b83ea 0x2010c21301b2)))) (q (q (q (w 0x76c01e40278d62 0x22cc00f80270063 0x9e010816706d6 0x1adc12c80810029) (w 0x534438872f0026 0x1ef442e887710f2 0xdac4598269004e 0x4e01083590dfa)) (q (w 0x21a42ad8d030161 0x56200ac86b10de 0x7940cb8617057a 0x156c46b801503be) (w 0x21ac434886f10da 0x9a400987b510aa 0xccc37980cb0c4a 0x14a009c2a90042))) (q (q (w 0xc4043401586ae 0x2c00981670042 0x8a009c003000e 0x22c00980030552) (w 0x8e10982508043 0x32010c0030042 0x363f9836b1166 0x1fdc10087270035)) (q (w 0x1bf43fc800d0552 0x1fc43f6879d06b2 0x8401187f30c72 0xc00380130116) (w 0x27641238c6e801b 0x4e006800302ba 0x76c07980ab01c1 0x2c06586ad006e))))) (q (q (q (q (w 0xec048813d0026 0x5c0038003001a 0x212a001c00d0076 0x189452a812300f6) (w 0x14a005c1130196 0xe7c39b87530a2e 0x1c5c00083fd1ac2 0x3a006c097035a)) (q (w 0x79c190800d0552 0x1c0d6836b1166 0x19f400a84fc801b 0xdac45987bd029a) (w 0x12143ac400f835a 0x144c1948053009a 0x37c0008d61073e 0xe82009c1ad01ca))) (q (q (w 0x80c2db84e70a2a 0x426d8d6100b2 0x340078013003e 0x6404d836b1166) (w 0xd6437e80b318d6 0x55c03e806f06de 0x32c3128a550246 0x22c00581ad0226)) (q (w 0xe7a006c0070006 0x20bc3d38d61002a 0x22cc00581ad001a 0x1f41b7809b06d6) (w 0x22c065862502ae 0x2e00380030226 0x1c06c80c70105 0x22c001800b001b)))) (q (q (q (w 0x22c00680028017 0xdcc5aa8500801b 0x280c107820b04c6 0x1bcc3fa80870ab6) (w 0x26cc1ac86d10666 0x1fcc3f8863906d2 0xca007c7f900de 0x1bc006800f07fa)) (q (w 0x26c0ab873d0fce 0x2c31c87f118d6 0xd2c1ac88c30da2 0x1c001808b0226) (w 0x360218aae8017 0x230c1b78a550491 0xb40a7400f8696 0x48a006c007001a))) (q (q (w 0x92c13b401388fe 0xac40148768802b 0x32c31281570fd2 0x2d2c04580e701ca) (w 0x1bfa00cc0e701ca 0x660038019010a 0x7941dc84af0049 0x258c62588470902)) (q (w 0x1a84014800110a2 0x198c48b83330e36 0x39c07780eb0696 0x1c065862502ae) (w 0x21dc2e2802a8037 0x52c00d885d10e2 0x13d4199870d0ce6 0x3ac1a58663122e)))))) (q (q (q (q (q (w 0x18940ab80e701de 0x13a00dc0070196 0x1e140ba814501a6 0xa7c252813905ba) (w 0x36ac4198765075e 0x44c00d883513d6 0x1894073815701ca 0x6e199871b0196)) (q (w 0xebc0038c2718c1 0x21441a883313d6 0x1fc00580190036 0xcea00cc0070116) (w 0xee402f835300ce 0x1a8427a8bbd151a 0x198c003891714a6 0x39c07780eb0696))) (q (q (w 0x2a200dc0cb0c4a 0x21441bc82c708c6 0x143c00085cf0252 0x1c3400d822d024e) (w 0x37c00381890666 0x1894529812301ce 0x20ca00dc4dd0196 0x20bc41a8dab0056)) (q (w 0x3ac077801b1052 0x13d40738157122e 0x19cc33180cb0c4a 0x15fc199870d0696) (w 0x6e00384dd0312 0x118c08d84b302f9 0x1c34093850f03d2 0x8b43c28add0666)))) (q (q (q (w 0xa6c41a8dab1066 0x62400d897f010a 0x137403f800b0032 0x22c00380cb0d76) (w 0x16ac00a804a8033 0x100c42984d908c6 0x44c507800d0022 0x294c0ab80df0246)) (q (w 0x1bf4065862501ce 0x9da00ac1f506b2 0x5dc00dc261069a 0x44c08d8797046a) (w 0x1bc03b800f0eaa 0x5600381f5002a 0x242058bad027d 0x1bc03b875509ba))) (q (q (w 0x3409180f314a6 0x1894356801509ba 0x4a004c0070196 0x4e04584dd001a) (w 0x28419c8d4b00cd 0xa6405f83550882 0x5609183590dfa 0xa5c1eb820b0175)) (q (w 0xccc379855b117e 0x1ef4142884e803f 0xabc093850f003e 0x5200fc3ad09ea) (w 0x20403e83ad09ea 0x3c0a98001003e 0x1374006812300de 0x6400480130116))))) (q (q (q (q (w 0x6003800b00fe 0x6ea004c281077d 0x3658f8b3503a6 0x1bc03b83290039) (w 0xccc07380bf0d82 0x3409180f30312 0x1c000808b09ba 0x6005801900fe)) (q (w 0x1152006c03f0fd5 0x2f44116802f061a 0x343f587e70136 0x400580070116) (w 0x332c24e400d80fe 0xd6c1f3852d08ca 0x1bdc25586f10816 0x32c35d83ad0fda))) (q (q (w 0x2c00680110246 0x1fc00087f900d2 0x3e00087eb0a6e 0x102c14283e700ad) (w 0x1fac37b80dd0956 0xeb43f6879d09ea 0x1fd406586bb0c4a 0x1fe403480110246)) (q (w 0x1fc3fa800f0fe6 0x3e000800b001a 0x22c0f7891d0529 0x1fe40068011001e) (w 0x2c03f800100d2 0x5c2000c0cf000e 0x4ec233830f07b6 0xa640b280850436)))) (q (q (q (w 0x21ec41a87c50816 0x1aec356862510f2 0x19e43d7400b8196 0x3615782a90562) (w 0x143c121400f8002 0x1c3405f83290a0a 0x5c00585af0666 0xec1ac86fd1072)) (q (w 0x644048813d01e6 0x24401d800f002e 0x22c26e80070002 0xab44ec80ae8017) (w 0x5744c789b5048e 0xa6c6bd81a0801f 0x4007c15d001e 0x2141b2400b8016))) (q (q (w 0x3cc1a584330ce6 0x1c0008091027a 0x33c00580030226 0x259412280c28017) (w 0x57400d40118122 0x152009c1f503fa 0x44c219806f1a62 0x3cc06586bb0026)) (q (w 0x4e04880cf027a 0x27c002802d0131 0xca400984dd027e 0x44067800b017e) (w 0x401d8017001a 0x2cec0a34005800e 0x12c434c884b110a 0x41c68683550846))))))))) (q (q (w 0x2414c89431776 0x1aec356800d017e 0xd6437e88390196 0x10cc03e803b002e) (w 0x244067813d01e6 0x1406780030226 0x2c1d68001000e 0x1001e)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h86 h92 h95 h96 h97 h109 h112 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4056 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1083 18),(R Z2063 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u15 Z317 15),(R u82 Z1332 82),Z2257,Z3603⟩,⟨(R Z561 u79 79),(R u96 (R u92 Z1643 92) 96),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,Z2871,Z3945⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4099,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1176 u95 95),(R u34 Z2126 34),Z3333⟩,⟨Z399,(R u92 Z1428 92),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3686⟩,⟨(R u45 (R u15 Z631 15) 45),(R u98 Z1739 98),Z2670,Z3876⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R u57 Z2922 57),Z3985⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1225 96),Z2172,Z3462⟩,⟨(R u65 Z443 65),(R (R Z1471 u31 31) u61 61),Z2375,Z3758⟩,⟨Z718,Z1780,(R (R Z2726 u55 55) u61 61),Z3904⟩,⟨Z966,Z1986,(R Z3013 u121 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4149,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1267,(R Z2222 u123 123),Z3540⟩,⟨(R u15 Z513 15),Z1507,(R (R Z2539 u97 97) u121 121),Z3805⟩,⟨(R u15 Z779 15),(R u34 Z1813 34),Z2761,Z3924⟩,⟨Z1037,Z2019,Z3177,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u57 Z2074 57),(R u63 Z3269 63)⟩,⟨Z329,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2269,Z3633⟩,⟨(R Z590 u28 28),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2643 u119 119),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R Z2881 u55 55),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4106,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2137 34),Z3341⟩,⟨Z406,(R u96 (R u92 Z1433 92) 96),(R u45 Z2331 45),Z3718⟩,⟨(R u45 Z637 45),Z1746,Z2680,Z3882⟩,⟨Z926,(R u98 Z1950 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4134 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1231 u86 86),(R (R Z2193 u47 47) u59 59),Z3467⟩,⟨(R u65 Z450 65),Z1481,Z2446,Z3764⟩,⟨Z722,Z1792,Z2743,Z3910⟩,⟨(R u18 Z974 18),Z1995,Z3085,Z4017⟩⟩,⟨⟨⟨Z288,Z4153,Z288,Z288⟩,Z1288,Z2228,Z3572⟩,⟨Z522,Z1520,(R u34 (R u18 Z2560 18) 34),Z3810⟩,⟨(R u15 Z786 15),(R u98 Z1828 98),Z2776,(R Z3931 u112 112)⟩,⟨Z1044,Z2026,(R Z3200 u61 61),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4079,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1151 u31 31) u55 55),Z2094,Z3318⟩,⟨Z336,(R u92 Z1375 92),(R Z2274 u112 112),Z3641⟩,⟨(R u92 Z610 92),(R u34 (R u1 Z1669 1) 34),Z2652,Z3860⟩,⟨(R u18 Z893 18),(R u34 Z1916 34),Z2898,Z3956⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1189,(R u98 Z2152 98),Z3412⟩,⟨(R u1 Z417 1),(R u96 (R u92 Z1439 92) 96),(R u45 Z2337 45),Z3726⟩,⟨(R (R Z667 u79 79) u109 109),Z1763,Z2696,Z3886⟩,⟨Z937,Z1962,(R u57 Z2968 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4139 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u57 Z1242 57),Z2198,Z3500⟩,⟨(R Z484 u2 2),(R Z1494 u95 95),(R Z2456 u47 47),Z3787⟩,⟨(R u15 Z729 15),Z1799,(R Z2748 u119 119),Z3914⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2008 u119 119),(R (R Z3096 u28 28) u59 59),Z4023⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4158,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u18 Z1306 18),Z2235,Z3578⟩,⟨(R u15 Z530 15),(R u96 Z1530 96),(R u98 (R u82 Z2586 82) 98),Z3823⟩,⟨Z795,(R u98 Z1839 98),Z2782,Z3935⟩,⟨Z1064,Z2031,Z3212,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4088,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,Z2117,Z3325⟩,⟨(R Z348 u79 79),(R u92 Z1424 92),(R u45 Z2285 45),Z3661⟩,⟨(R u15 Z621 15),(R u34 (R Z1729 u2 2) 34),Z2656,Z3868⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3981⟩⟩,⟨⟨⟨Z173,Z4116,Z173,Z173⟩,Z1215,(R u98 Z2160 98),Z3434⟩,⟨(R u1 Z426 1),Z1453,Z2343,Z3738⟩,⟨Z681,Z1769,Z2706,Z3899⟩,⟨Z952,(R (R Z1982 u47 47) u55 55),Z2991,Z4007⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4143,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u57 Z1251 57),(R Z2217 u123 123),Z3524⟩,⟨Z498,Z1498,Z2488,Z3794⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1803 34),Z2753,Z3920⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2013,(R u127 Z3152 127),Z4028⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4164,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1323 82),Z2242,Z3594⟩,⟨Z547,(R u96 Z1538 96),Z2610,Z3831⟩,⟨(R u96 Z820 96),(R u45 Z1866 45),(R Z2802 u86 86),Z3941⟩,⟨(R Z1072 u86 86),Z2043,(R Z3227 u128 128),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4057,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2064,(R u63 Z3265 63)⟩,⟨(R u15 Z318 15),(R u82 Z1334 82),Z2258,Z3613⟩,⟨(R Z563 u79 79),(R u96 (R u92 Z1644 92) 96),Z2630,Z3842⟩,⟨(R u18 (R u1 Z838 1) 18),Z1894,Z2872,Z3947⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4101,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2128 34),Z3335⟩,⟨Z401,(R u92 Z1429 92),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3688⟩,⟨(R u15 Z632 15),(R u98 Z1740 98),Z2673,Z3879⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u98 Z1944 98),(R u57 Z2932 57),Z3986⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4122,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u96 Z1226 96),Z2174,Z3463⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),(R (R Z2377 u109 109) u112 112),Z3760⟩,⟨Z719,Z1789,Z2732,Z3906⟩,⟨Z967,Z1988,(R Z3015 u121 121),Z4014⟩⟩,⟨⟨⟨Z249,Z4150,Z249,Z249⟩,Z1273,Z2223,Z3543⟩,⟨(R u15 Z517 15),Z1508,Z2541,Z3806⟩,⟨(R u15 Z781 15),(R u34 Z1815 34),Z2762,Z3926⟩,⟨Z1038,Z2020,Z3194,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4061,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1132,(R u57 (R u45 Z2076 45) 57),(R u63 Z3270 63)⟩,⟨Z330,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2270 u112 112),Z3635⟩,⟨(R u92 Z597 92),(R u34 (R u1 Z1663 1) 34),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1906 34),(R Z2883 u55 55),Z3953⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4107,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1182,(R u98 Z2145 98),Z3352⟩,⟨(R u1 Z411 1),(R u92 Z1436 92),(R u45 Z2332 45),Z3719⟩,⟨Z650,Z1751,Z2682,Z3883⟩,⟨Z934,Z1955,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4135 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3488⟩,⟨(R u65 Z452 65),Z1482,Z2448,Z3773⟩,⟨Z723,(R Z1794 u97 97),Z2744,Z3911⟩,⟨(R u18 Z982 18),Z2002,(R Z3092 u59 59),Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z4154,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u18 Z1293 18),Z2229,Z3574⟩,⟨(R u15 Z524 15),(R Z1526 u32 32),(R u34 (R u18 Z2561 18) 34),Z3813⟩,⟨Z788,(R u98 Z1829 98),Z2778,Z3932⟩,⟨Z1046,Z2027,(R Z3201 u61 61),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4081,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1153 u31 31) u55 55),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3319⟩,⟨Z342,(R (R Z1393 u95 95) u123 123),(R Z2275 u112 112),Z3642⟩,⟨Z618,(R u34 Z1719 34),Z2653,Z3861⟩,⟨(R u18 Z896 18),(R u34 Z1917 34),Z2901,Z3957⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4112,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u98 Z2154 98),Z3417⟩,⟨(R u1 Z420 1),(R u92 Z1440 92),(R u45 Z2339 45),Z3733⟩,⟨(R (R Z668 u79 79) u109 109),Z1764,Z2697,Z3895⟩,⟨Z940,Z1971,(R u57 Z2969 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4140 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u57 Z1245 57),Z2200,Z3505⟩,⟨Z486,(R Z1495 u95 95),(R Z2458 u47 47),Z3789⟩,⟨(R u15 Z735 15),(R u34 Z1800 34),(R Z2749 u119 119),Z3916⟩,⟨(R u82 Z1000 82),(R Z2009 u119 119),Z3111,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4160,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u92 (R u82 Z1316 82) 92),Z2236,Z3579⟩,⟨(R u15 Z531 15),Z1532,(R u98 (R u82 Z2587 82) 98),Z3826⟩,⟨Z814,Z1852,Z2787,Z3936⟩,⟨Z1069,Z2034,(R Z3224 u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4091,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1158,(R u34 Z2119 34),Z3327⟩,⟨Z353,(R u96 (R u92 Z1425 92) 96),(R u45 Z2294 45),Z3670⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1735 98),Z2657,Z3873⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R (R Z2909 u119 119) u128 128),Z3982⟩⟩,⟨⟨⟨Z174,Z4117,Z174,Z174⟩,(R u96 Z1216 96),(R u98 Z2163 98),Z3437⟩,⟨(R u65 Z437 65),Z1464,Z2344,Z3739⟩,⟨Z701,Z1770,(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),Z3003,Z4008⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u57 Z1254 57),(R Z2219 u123 123),Z3525⟩,⟨Z504,(R Z1499 u95 95),(R u57 Z2499 57),Z3799⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1810 34),Z2755,Z3921⟩,⟨Z1023,Z2014,(R u127 Z3154 127),Z4029⟩⟩,⟨⟨⟨Z310,Z4167,Z310,Z310⟩,(R u92 (R u82 Z1325 82) 92),Z2247,Z3595⟩,⟨Z548,(R u96 Z1539 96),(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨(R (R Z825 u79 79) u112 112),(R u45 Z1867 45),(R Z2804 u86 86),Z3942⟩,⟨(R Z1074 u86 86),Z2044,(R Z3229 u128 128),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1089 18),(R u45 Z2065 45),(R u63 Z3266 63)⟩,⟨(R u15 Z320 15),Z1341,Z2259,Z3620⟩,⟨Z565,(R u96 Z1646 96),(R (R Z2641 u119 119) u123 123),Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1900 u97 97) u109 109),Z2878,Z3949⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2131 34),Z3337⟩,⟨Z402,(R u92 Z1430 92),Z2329,Z3691⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1742 98),Z2678,Z3880⟩,⟨Z917,(R u98 Z1948 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4123,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1227,Z2179,Z3464⟩,⟨(R u65 Z447 65),Z1479,(R u127 Z2425 127),Z3762⟩,⟨Z720,Z1790,Z2733,Z3907⟩,⟨Z969,Z1991,(R Z3016 u121 121),Z4015⟩⟩,⟨⟨⟨Z261,Z4151,Z261,Z261⟩,(R Z1283 u121 121),Z2224,Z3553⟩,⟨(R u15 Z518 15),Z1509,(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),Z2767,Z3928⟩,⟨Z1039,Z2021,(R Z3198 u61 61),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1135,(R u45 Z2077 45),(R u63 Z3272 63)⟩,⟨Z332,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2271 u112 112),Z3637⟩,⟨Z606,(R u34 (R u1 Z1666 1) 34),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1910 34),(R Z2884 u55 55),Z3954⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1185,(R u98 Z2148 98),Z3366⟩,⟨(R u1 Z414 1),(R u96 (R u92 Z1437 92) 96),(R u45 Z2333 45),Z3722⟩,⟨Z652,Z1752,Z2690,Z3884⟩,⟨Z935,Z1958,Z2965,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z218,(R Z4136 u112 112),Z218,Z218⟩,Z1236,(R (R Z2196 u47 47) u59 59),Z3495⟩,⟨Z455,Z1491,Z2450,Z3774⟩,⟨(R u15 Z725 15),(R Z1795 u97 97),Z2746,Z3912⟩,⟨(R u18 Z983 18),(R Z2005 u119 119),(R (R Z3093 u28 28) u59 59),Z4020⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z4156,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u18 Z1296 18),Z2230,Z3575⟩,⟨(R u15 Z525 15),(R u96 Z1527 96),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨Z790,(R u98 Z1836 98),Z2779,Z3933⟩,⟨Z1048,Z2028,Z3208,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4085 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3321⟩,⟨Z345,(R u96 (R u92 Z1421 92) 96),(R u45 Z2281 45),Z3644⟩,⟨(R u15 Z619 15),(R u34 Z1721 34),Z2654,Z3863⟩,⟨(R u18 Z898 18),(R u34 Z1922 34),Z2904,Z3959⟩⟩,⟨⟨⟨Z159,Z4113,Z159,Z159⟩,(R u96 Z1213 96),(R u98 Z2157 98),Z3424⟩,⟨(R u1 Z421 1),(R u92 Z1444 92),Z2341,Z3735⟩,⟨(R (R Z670 u79 79) u109 109),Z1765,Z2699,Z3896⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),(R u57 Z2971 57),Z4005⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4141,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1247,Z2205,Z3517⟩,⟨Z488,(R Z1496 u95 95),(R Z2459 u47 47),Z3792⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1801 34),(R Z2750 u119 119),Z3917⟩,⟨(R u92 (R u82 Z1007 82) 92),(R Z2010 u119 119),(R u92 Z3113 92),Z4026⟩⟩,⟨⟨⟨Z307,Z4161,Z307,Z307⟩,(R u82 Z1319 82),Z2240,Z3589⟩,⟨Z536,Z1533,Z2594,Z3829⟩,⟨(R u96 Z815 96),(R u45 Z1854 45),Z2793,Z3938⟩,⟨(R Z1070 u86 86),Z2040,(R Z3225 u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1161,(R u34 Z2122 34),Z3328⟩,⟨Z388,(R u96 (R u92 Z1426 92) 96),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3680⟩,⟨(R u45 Z628 45),(R u98 Z1736 98),Z2664,Z3874⟩,⟨(R u82 Z907 82),(R u98 Z1938 98),(R (R Z2910 u119 119) u128 128),Z3983⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4118,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u96 Z1217 96),Z2166,Z3439⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),Z2345,Z3741⟩,⟨Z702,Z1777,(R (R Z2722 u55 55) u61 61),Z3901⟩,⟨Z962,(R (R Z1984 u47 47) u55 55),Z3004,Z4009⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4145,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1256,(R Z2220 u123 123),Z3538⟩,⟨(R Z509 u66 66),Z1500,Z2511,Z3800⟩,⟨Z777,(R u34 Z1811 34),Z2756,Z3922⟩,⟨Z1025,Z2016,(R u127 Z3165 127),Z4030⟩⟩,⟨⟨(R u15 Z314 15),(R u92 (R u82 Z1328 82) 92),Z2252,Z3596⟩,⟨Z554,(R u96 Z1542 96),(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨Z830,(R u45 Z1872 45),(R Z2805 u86 86),Z3943⟩,⟨(R u18 Z1077 18),Z2047,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R u57 (R u45 Z2070 45) 57),(R u63 Z3267 63)⟩,⟨Z323,Z1355,Z2265,Z3632⟩,⟨(R Z588 u28 28),(R u96 (R u92 Z1649 92) 96),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1903 u97 97) u109 109),(R Z2880 u55 55),Z3950⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4105 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2135 34),Z3339⟩,⟨Z404,(R u96 (R u92 Z1432 92) 96),(R u45 Z2330 45),Z3716⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z3881⟩,⟨Z922,(R u98 Z1949 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4133 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u96 Z1228 96),(R (R Z2191 u47 47) u59 59),Z3465⟩,⟨(R u65 Z449 65),Z1480,(R (R (R Z2430 u79 79) u109 109) u112 112),Z3763⟩,⟨Z721,Z1791,Z2735,(R Z3909 u112 112)⟩,⟨(R u18 Z971 18),Z1993,Z3071,Z4016⟩⟩,⟨⟨⟨Z275,Z4152,Z275,Z275⟩,(R Z1285 u121 121),Z2226,Z3559⟩,⟨(R u15 Z519 15),Z1510,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R u15 Z784 15),(R u98 Z1827 98),Z2768,Z3929⟩,⟨Z1043,Z2025,(R Z3199 u61 61),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1141,(R u57 (R u45 Z2083 45) 57),Z3317⟩,⟨Z333,(R (R Z1367 u31 31) u59 59),(R Z2272 u112 112),Z3639⟩,⟨(R u92 Z607 92),(R u34 (R u1 Z1668 1) 34),Z2647,Z3859⟩,⟨(R u18 Z891 18),(R u34 Z1911 34),Z2897,Z3955⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1188,(R u98 Z2151 98),Z3385⟩,⟨(R u1 Z415 1),(R u96 (R u92 Z1438 92) 96),(R u45 Z2335 45),Z3724⟩,⟨(R (R Z666 u79 79) u109 109),Z1754,Z2691,Z3885⟩,⟨Z936,Z1959,(R u57 Z2966 57),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4137 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u57 Z1239 57),Z2197,Z3496⟩,⟨Z459,Z1493,Z2453,Z3786⟩,⟨(R u15 Z726 15),(R Z1796 u97 97),(R Z2747 u119 119),Z3913⟩,⟨(R u82 Z997 82),(R Z2007 u119 119),(R (R Z3094 u28 28) u59 59),Z4022⟩⟩,⟨⟨⟨Z300,Z4157,Z300,Z300⟩,(R u18 Z1297 18),Z2233,Z3577⟩,⟨(R u15 Z529 15),(R u96 Z1529 96),(R u98 (R u82 Z2583 82) 98),Z3817⟩,⟨Z792,(R u98 Z1837 98),Z2781,Z3934⟩,⟨Z1063,Z2029,Z3211,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1155 u31 31) u55 55),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3323⟩,⟨(R Z347 u79 79),(R u92 Z1423 92),(R u45 Z2283 45),Z3651⟩,⟨(R u15 Z620 15),(R u34 Z1724 34),Z2655,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128),Z3960⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4115 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1214,(R u98 Z2158 98),Z3432⟩,⟨(R u1 Z424 1),Z1447,Z2342,Z3737⟩,⟨Z671,Z1768,Z2700,Z3898⟩,⟨Z950,(R Z1980 u47 47),(R u57 Z2972 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4142,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u57 Z1248 57),Z2211,Z3521⟩,⟨Z491,(R Z1497 u95 95),(R Z2460 u47 47),Z3793⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1802 34),(R Z2752 u119 119),Z3918⟩,⟨(R u82 Z1009 82),Z2011,(R (R Z3118 u123 123) u128 128),Z4027⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4163,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1322 82),Z2241,Z3591⟩,⟨Z542,Z1536,Z2597,Z3830⟩,⟨(R u96 Z817 96),(R u45 Z1860 45),(R Z2801 u86 86),Z3939⟩,⟨(R Z1071 u86 86),Z2041,(R Z3226 u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1167,(R u34 Z2125 34),Z3331⟩,⟨Z395,(R u96 (R u92 Z1427 92) 96),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3684⟩,⟨(R u15 Z630 15),(R u98 Z1737 98),Z2665,Z3875⟩,⟨(R u82 Z909 82),(R u98 Z1942 98),(R u57 Z2920 57),Z3984⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,Z1218,Z2170,Z3460⟩,⟨(R u65 Z441 65),(R (R Z1470 u31 31) u61 61),Z2374,Z3756⟩,⟨Z706,Z1778,(R (R Z2724 u55 55) u61 61),Z3902⟩,⟨Z964,Z1985,Z3010,Z4010⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1262,(R Z2221 u123 123),Z3539⟩,⟨Z512,Z1506,(R (R Z2538 u97 97) u121 121),Z3803⟩,⟨(R u15 Z778 15),(R u34 Z1812 34),Z2757,Z3923⟩,⟨Z1027,Z2017,(R (R Z3175 u109 109) u121 121),Z4032⟩⟩,⟨⟨(R u15 Z315 15),(R u92 (R u82 Z1329 82) 92),Z2253,Z3598⟩,⟨(R Z559 u79 79),Z1545,(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),Z1875,Z2859,Z3944⟩,⟨(R u18 Z1081 18),(R Z2059 u112 112),(R u127 Z3255 127),Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
