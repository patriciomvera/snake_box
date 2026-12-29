import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2560127 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128657491050586) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 58829979607051) (lf 62129655578704)) (node (lf 25840603750407) (lf 792729753094504590) (lf 1089990970819895442) (lf 2105567)) (node (lf 1253401) (lf 252231819058266134) (lf 51133398278219) (lf 3309941)) (node (lf 17044242358287) (lf 499757) (lf 2007269) (lf 827427))) (node (node (node (lf 10134560903) (lf 133056342933606) (lf 10134560903) (lf 10134560903)) (lf 58827831861259) (lf 7315628109) (lf 134156727894194)) (node (lf 1204243) (lf 32439284441139) (lf 14832803989) (lf 3227941)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 999920078253867162) (lf 15369175064)) (node (lf 335907) (lf 811075) (lf 127008761233574) (lf 117659421818926))) (node (node (lf 1138699) (lf 8633913990596238000266) (lf 5369315398) (lf 1103514964915290292)) (node (lf 14161240211) (lf 102816619585683) (lf 119311441649815) (lf 3211577)) (node (lf 102814874558611) (lf 136901614297241) (lf 761885) (lf 15369207836)) (node (lf 1876149) (lf 6912794631) (lf 1117020815994978472) (lf 128655075131446))) (node (node (lf 13624500363) (lf 12684992653) (lf 50033618214931) (lf 141303956185305)) (node (lf 47830836371475) (lf 7852236853) (lf 8120901717) (lf 3162451)) (node (lf 121506840682651) (lf 103916399583387) (lf 63229100089443) (lf 15435874334)) (node (lf 100617059360903) (lf 14564270279) (lf 129207784521898) (lf 1876035)))) (node (node (node (node (lf 1204363) (lf 15435874405) (lf 1204363) (lf 1204363)) (lf 12416589993) (lf 129206375243915) (lf 1990771)) (node (lf 11745222795) (lf 96218677297294) (lf 6241853525) (lf 3187075)) (node (lf 396347555212083208) (lf 30239925518358) (lf 50583642456090) (lf 3219847)) (node (lf 17044175241230) (lf 103916332548268) (lf 57181517660230) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 13758980237) (lf 8121131123)) (node (lf 5570224147) (lf 63225878470707) (lf 48934106587159) (lf 3309863)) (node (lf 17044376608787) (lf 66524279136297) (lf 1810525) (lf 133051108442136)) (node (lf 434221) (lf 1745097) (lf 62129454243881) (lf 126455514972206))) (node (node (lf 2885902347) (lf 7315234859) (lf 1712209) (lf 66528305946681)) (node (lf 86321931657363) (lf 6863008549520194945170) (lf 122609976533143) (lf 3195205)) (node (lf 120409073885339) (lf 1116994424628740264) (lf 121510666338508) (lf 133051376877596)) (node (lf 30239724199943) (lf 127007083520135) (lf 59380809351242) (lf 12482797626))) (node (node (lf 13758472331) (lf 1433647) (lf 102158438002440724053245970) (lf 1153058410180968632)) (node (lf 47832447049751) (lf 16443154611) (lf 8120901657) (lf 3318163)) (node (lf 103914386186381) (lf 103366643761306) (lf 133606435250403) (lf 16643981342)) (node (lf 6715398561535624495238) (lf 15638077641) (lf 7315742797) (lf 16643981379)))) (node (node (node (node (lf 1105927) (lf 917605) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 128657491845258) (lf 63779392733234)) (node (lf 14027071631) (lf 7583703087) (lf 14564368595) (lf 3293443)) (node (lf 119307817394327) (lf 100617327796375) (lf 122610379350219) (lf 10939990040)) (node (lf 319523) (lf 4094107697) (lf 128108608643271) (lf 1335408))) (node (node (lf 13356032135) (lf 129205167038635) (lf 15906611405) (lf 7852679221)) (node (lf 10134659219) (lf 92487031301390908245950482) (lf 48384350765078) (lf 3309867)) (node (lf 50031738724379) (lf 3825541145) (lf 6241869853) (lf 10940022812)) (node (lf 1384611) (lf 1876181) (lf 66528037642281) (lf 136351119769646))) (node (node (lf 10403029131) (lf 7315365933) (lf 7583965261) (lf 66528238829624)) (node (lf 954862087519248530) (lf 1482805) (lf 999917878962077846) (lf 3342661)) (node (lf 981870491076804746) (lf 33539064422427) (lf 14967070935) (lf 11677319198)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 130307900334283) (lf 15369453626))) (node (node (lf 13758603405) (lf 216198623455920142) (lf 133605361361107) (lf 7852630109)) (node (lf 100615582834823) (lf 16443220149) (lf 136903762043081) (lf 3178857)) (node (lf 121508719730837) (lf 4094124085) (lf 1876069) (lf 12215148598)) (node (lf 1384489) (lf 15638012041) (lf 110016382146554406048989228) (lf 126458199326806)))) (node (node (node (node (lf 4764852231) (lf 16643981413) (lf 4764852231) (lf 4764852231)) (lf 58827026571307) (lf 7315497035) (lf 134706483716275)) (node (lf 936845489046913160) (lf 11879702701) (lf 14832836821) (lf 3277079)) (node (lf 119309428007049) (lf 101167352037526) (lf 122610245001371) (lf 10201096216)) (node (lf 1368227) (lf 458800) (lf 127558852821190) (lf 16644333688))) (node (node (lf 92919001325703) (lf 129204361715851) (lf 5436432455) (lf 136905641320661)) (node (lf 10403111059) (lf 133602945179827) (lf 119311441748167) (lf 3162419)) (node (lf 50029859659787) (lf 101717107974297) (lf 761941) (lf 10469531676)) (node (lf 1482921) (lf 6912811079) (lf 136904835915977) (lf 119858981978166))) (node (node (lf 11476787339) (lf 15906218155) (lf 50033618231379) (lf 141303956283577)) (node (lf 30238650343447) (lf 4094107701) (lf 5973401673) (lf 3162443)) (node (lf 1286173) (lf 32989308600346) (lf 753752) (lf 14362001438)) (node (lf 127005338443943) (lf 5973352521) (lf 129758144512202) (lf 133053390143546))) (node (node (lf 1171471) (lf 25841342136334) (lf 133605092909203) (lf 7785513052)) (node (lf 118209782145159) (lf 31339772796967) (lf 136903761928345) (lf 3178861)) (node (lf 8117414157133615939732) (lf 4094124085) (lf 958565) (lf 14362001443)) (node (lf 3825606697) (lf 7181279307) (lf 62129722695761) (lf 136353804124246))))) (node (node (node (node (node (lf 1138823) (lf 14630649946) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 99740291233316286277107722) (lf 62129655578672)) (node (lf 2080497671) (lf 96768768688294) (lf 1744981) (lf 2097374)) (node (lf 48932092846103) (lf 30790016974886) (lf 51133398278171) (lf 3342709)) (node (lf 2080587798) (lf 499741) (lf 1892455) (lf 1876003))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 90067113590792198824411146) (lf 14027432139) (lf 134156727763122)) (node (lf 1812111379) (lf 63225610018867) (lf 16443416725) (lf 3260709)) (node (lf 7969822190145161576584) (lf 3825655849) (lf 999920078253801626) (lf 126454038577176)) (node (lf 368675) (lf 630857) (lf 1908841) (lf 119858445107246))) (node (node (lf 1812062219) (lf 1417261) (lf 5369315342) (lf 1117027413064843444)) (node (lf 14161436819) (lf 133603213631667) (lf 122609976631495) (lf 3326265)) (node (lf 120407060603027) (lf 136901614280857) (lf 6241820701) (lf 126454307012636)) (node (lf 1026919682631073954) (lf 98531217821732469624815622) (lf 1925227) (lf 12214730806))) (node (node (lf 7453250302387237781643) (lf 15906349229) (lf 63227757748243) (lf 141303956185273)) (node (lf 47832446984211) (lf 12416622771) (lf 5973385241) (lf 3277139)) (node (lf 86322065875085) (lf 102816351084699) (lf 106993846205060452603936802) (lf 15704342558)) (node (lf 127005875364007) (lf 15638012103) (lf 1941613) (lf 15704342595)))) (node (node (node (node (lf 1335435) (lf 15436914790) (lf 1335435) (lf 1335435)) (lf 11879653513) (lf 129207314768011) (lf 64329148555315)) (node (lf 11745222791) (lf 1450033) (lf 7852466261) (lf 3227907)) (node (lf 101715094462613) (lf 101717107957927) (lf 50583642390554) (lf 85772107743256)) (node (lf 10805813401) (lf 103916332548252) (lf 57181517660198) (lf 15704342563))) (node (node (node (lf 13355835527) (lf 16241279088) (lf 13355835527) (lf 13355835527)) (lf 96218878664843) (lf 14832771277) (lf 66528306159701)) (node (lf 3422773267) (lf 63225610002451) (lf 48934106488855) (lf 3326247)) (node (lf 17044376608779) (lf 66524279136281) (lf 6241869909) (lf 136349643374616)) (node (lf 827437) (lf 1876169) (lf 66527500755017) (lf 128654538260526))) (node (node (lf 5033385995) (lf 4094042157) (lf 663629) (lf 66527500640313)) (node (lf 99516339658901) (lf 8929061901273753084066) (lf 999917878962176198) (lf 3227973)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 121510666338460) (lf 136349911810076)) (node (lf 56628540203047) (lf 127008023044231) (lf 59380809351210) (lf 117660227125306))) (node (node (lf 95118293049483) (lf 26941189349415) (lf 102158438020455122562727954) (lf 1153058410180837560)) (node (lf 84023517546404981246148614) (lf 12685090997) (lf 103972048106303450790821912) (lf 3162467)) (node (lf 121508719730843) (lf 846779546229620890) (lf 1053968771944571042) (lf 11677319203)) (node (lf 8486322024707362447522) (lf 14027399305) (lf 7315742765) (lf 119861129461846)))) (node (node (node (node (lf 1006706695) (lf 1876080) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 1679437) (lf 63779392602162)) (node (lf 11879587977) (lf 7583703085) (lf 14832804051) (lf 3326211)) (node (lf 119307817394325) (lf 828762948696850582) (lf 122610379350171) (lf 95667712540696)) (node (lf 352291) (lf 4026990640) (lf 128108608643239) (lf 16241279011))) (node (node (lf 7305658333200028598407) (lf 129204227498123) (lf 14832738445) (lf 8121131093)) (node (lf 10403094675) (lf 92487031319405306755432466) (lf 48384350666774) (lf 3326251)) (node (lf 32437673615379) (lf 8120639529) (lf 6241869909) (lf 95667980976156)) (node (lf 1417379) (lf 125358554317000) (lf 108807456308923179341512744) (lf 102266795671606))) (node (node (lf 11476770955) (lf 11879686315) (lf 7583965257) (lf 66527433523256)) (node (lf 1237015) (lf 3825639475) (lf 999917328870719638) (lf 3162439)) (node (lf 981886983818403986) (lf 32439015923739) (lf 14967062742) (lf 12214255646)) (node (lf 88859811120682653817520134) (lf 5436416071) (lf 130307900334251) (lf 126456320278586))) (node (node (lf 13758734477) (lf 26391433527334) (lf 120410819158163) (lf 7852630077)) (node (lf 118207768879239) (lf 16443154581) (lf 119311441666201) (lf 3211625)) (node (lf 121508719730829) (lf 4094124077) (lf 827491) (lf 12482723875)) (node (lf 3288670247) (lf 8560262142083443769480) (lf 130307900154029) (lf 128657222615126)))) (node (node (node (node (lf 2617434119) (lf 16644874360) (lf 2617434119) (lf 2617434119)) (lf 58827831877675) (lf 6241787981) (lf 134706483585203)) (node (lf 936845490254889100) (lf 11879702697) (lf 16443449557) (lf 3244315)) (node (lf 6789122479188201341064) (lf 100617260679318) (lf 120410684874907) (lf 117657945423896)) (node (lf 1400995) (lf 581699) (lf 127558852821158) (lf 100067235512366))) (node (node (lf 11342651529) (lf 129205167022219) (lf 5436432399) (lf 136905641320629)) (node (lf 12013723795) (lf 102816485367955) (lf 119311441748119) (lf 3277107)) (node (lf 50031738740763) (lf 136901614297269) (lf 6241820701) (lf 117658213859356)) (node (lf 1876137) (lf 56629748359175) (lf 136904835915945) (lf 12214640694))) (node (node (lf 13624270987) (lf 12685025453) (lf 63227757764691) (lf 136905641238745)) (node (lf 47830836387863) (lf 3825639445) (lf 8120901719) (lf 3195211)) (node (lf 414364153013288980) (lf 32438948806682) (lf 753744) (lf 14630469662)) (node (lf 100616656707719) (lf 7047094345) (lf 129758144512170) (lf 136351925076026))) (node (node (lf 25840603750411) (lf 97318524510375) (lf 133605361344659) (lf 7785513020)) (node (lf 819738705199775878) (lf 31339772796951) (lf 977398781112287384) (lf 3195245)) (node (lf 8117414157133615939724) (lf 4094124077) (lf 1876195) (lf 14362632278)) (node (lf 3288670217) (lf 7181393995) (lf 62129722695729) (lf 14630559834))))) (node (node (node (node (node (lf 1204359) (lf 133055537627226) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 129207314784459) (lf 62129655382064)) (node (lf 3154239495) (lf 96768768688270) (lf 5973385299) (lf 2105592)) (node (lf 252215324504653832) (lf 30790016974870) (lf 51133398212635) (lf 3252619)) (node (lf 2080587790) (lf 103916399665309) (lf 57731273482311) (lf 1335397))) (node (node (node (lf 13355786375) (lf 15704391786) (lf 13355786375) (lf 13355786375)) (lf 90068884478223274941366282) (lf 14832738507) (lf 133605831098546)) (node (lf 1812127763) (lf 63225878454323) (lf 1761367) (lf 3309861)) (node (lf 7969822190145161560200) (lf 3825655833) (lf 990912328639266970) (lf 128653061865496)) (node (lf 434211) (lf 11953940565911115726914) (lf 66528037642343) (lf 11677769774))) (node (node (lf 2885804043) (lf 3288703019) (lf 5369282574) (lf 2039929)) (node (lf 7748434236364146507923) (lf 133602945163411) (lf 122609976631447) (lf 3350935)) (node (lf 102814874558603) (lf 136901614182553) (lf 121510733455517) (lf 128653330300956)) (node (lf 1368103) (lf 127008023060679) (lf 59930565173323) (lf 133053121708086))) (node (node (lf 10537246859) (lf 15906218125) (lf 63228026183699) (lf 141303956054201)) (node (lf 30238650327047) (lf 12685058227) (lf 8120901705) (lf 3342675)) (node (lf 103914386186389) (lf 103366643826858) (lf 106994141352965631956762658) (lf 917534)) (node (lf 127005338427527) (lf 13490512009) (lf 7584194667) (lf 917571)))) (node (node (node (node (lf 1335443) (lf 15704342629) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 119860459298954) (lf 63228563054643)) (node (lf 95667109314694) (lf 3288719405) (lf 5973385237) (lf 3260675)) (node (lf 88520954929289) (lf 101717107957911) (lf 50033282596890) (lf 10200793112)) (node (lf 10805805208) (lf 103916332482716) (lf 57181517430822) (lf 15704809578))) (node (node (node (lf 11208417415) (lf 16643981424) (lf 11208417415) (lf 11208417415)) (lf 129204361732267) (lf 15906513101) (lf 66528306159669)) (node (lf 5570256915) (lf 63225878437907) (lf 47834326425623) (lf 3162411)) (node (lf 32437673631771) (lf 3825639449) (lf 6241869901) (lf 10469228572)) (node (lf 827445) (lf 1745101) (lf 66527500754985) (lf 11677859886))) (node (node (lf 5033517067) (lf 3288702989) (lf 663625) (lf 66528238960728)) (node (lf 117108525703317) (lf 8929043885775664726162) (lf 999917878962176150) (lf 3260741)) (node (lf 120409073868939) (lf 1531963) (lf 121510666272924) (lf 286750)) (node (lf 56628540137479) (lf 117661167575174) (lf 59380809154602) (lf 119859250413626))) (node (node (lf 112711552835723) (lf 26941189349391) (lf 120410953392339) (lf 1121530463204868280)) (node (lf 100615582834835) (lf 16443187381) (lf 136903762043093) (lf 3309923)) (node (lf 103914654638221) (lf 102816283967642) (lf 1089997568963535010) (lf 11678277678)) (node (lf 8486285992611741450374) (lf 15638143177) (lf 7584194637) (lf 14362124374)))) (node (node (node (node (lf 1543626759) (lf 16241279077) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 5436448843) (lf 63228495937586)) (node (lf 792721504878035080) (lf 7583703081) (lf 16443416787) (lf 3350935)) (node (lf 101715094446217) (lf 101167352135846) (lf 122610245066955) (lf 100065759117336)) (node (lf 417827) (lf 491576) (lf 128108608413863) (lf 16241680498))) (node (node (lf 1122313) (lf 102816082649227) (lf 15906480269) (lf 8121131061)) (node (lf 12013707411) (lf 102816619602099) (lf 47834259308566) (lf 3178801)) (node (lf 50029859659795) (lf 8120639513) (lf 6241869901) (lf 100066027552796)) (node (lf 1482915) (lf 1630279) (lf 108807751456828358694338600) (lf 12214362166))) (node (node (lf 13624254603) (lf 12684992683) (lf 14027423944) (lf 141303956283625)) (node (lf 17044108140563) (lf 4094074931) (lf 1777753) (lf 3211591)) (node (lf 981886983818403978) (lf 32989308665898) (lf 6241853521) (lf 12482723870)) (node (lf 100617059377319) (lf 5973286983) (lf 130307900137643) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 26391433527310) (lf 133605361377491) (lf 7852499005)) (node (lf 118209782161559) (lf 9002857885867424759956) (lf 136903762043033) (lf 3309929)) (node (lf 6936696433977169445004) (lf 4094124061) (lf 860261) (lf 12483584058)) (node (lf 3825541159) (lf 1663051) (lf 130307833233580) (lf 14362214486)))) (node (node (node (node (lf 4764917767) (lf 128658296356966) (lf 4764917767) (lf 4764917767)) (lf 58827831894059) (lf 7315529805) (lf 133605898215603)) (node (lf 936845490254889096) (lf 97318457409704) (lf 14564368533) (lf 3178789)) (node (lf 7969714099905612644488) (lf 1515577) (lf 999920078253867210) (lf 119856968712216)) (node (lf 1466531) (lf 614467) (lf 1044962122311188646) (lf 102266258800686))) (node (node (lf 13490135177) (lf 6862972516324592599178) (lf 5436399631) (lf 134706483601589)) (node (lf 14161207443) (lf 133603213615283) (lf 122610110881991) (lf 3309875)) (node (lf 85231410240267290920763402) (lf 101717107875993) (lf 761933) (lf 119857237147676)) (node (lf 1482925) (lf 6912925767) (lf 136904835670185) (lf 15369420854))) (node (node (lf 11476885643) (lf 11879686285) (lf 63228026200147) (lf 136905641238713)) (node (lf 47832447000599) (lf 7852204085) (lf 5973401625) (lf 3244363)) (node (lf 414364153013288972) (lf 103916399648939) (lf 720976) (lf 827422)) (node (lf 127005875314855) (lf 7047159881) (lf 129758144315562) (lf 14362001475))) (node (node (lf 2080497675) (lf 97318524477583) (lf 981902380739747986) (lf 7785381948)) (node (lf 963853893275631750) (lf 31339772698647) (lf 1117012018828214424) (lf 3309933)) (node (lf 8117414155484147122316) (lf 4094124061) (lf 1908965) (lf 14630469667)) (node (lf 7046832169) (lf 6107521035) (lf 62129722499121) (lf 15369715802))))) (node (node (node (node (node (lf 1335431) (lf 136354072559706) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 120410282221707) (lf 62129386946608)) (node (lf 3154370575) (lf 96768768655502) (lf 6241820755) (lf 3162371)) (node (lf 396347555212083220) (lf 30790016876566) (lf 50583642456138) (lf 3187075)) (node (lf 2080555022) (lf 103916399599773) (lf 57731273482279) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 90068884532266470469812234) (lf 15906480331) (lf 2007157)) (node (lf 3422740499) (lf 32439284424723) (lf 48934106587207) (lf 3326245)) (node (lf 1269787) (lf 8120639543) (lf 999919527894007962) (lf 10201464856)) (node (lf 827433) (lf 1679561) (lf 62129454243913) (lf 15369355310))) (node (node (lf 5033287691) (lf 4094009387) (lf 4966629390) (lf 66528306077785)) (node (lf 10182981059645553156114) (lf 133603213598867) (lf 118211661586583) (lf 3178821)) (node (lf 120407060603019) (lf 833265998702641304) (lf 121510733389981) (lf 10469900316)) (node (lf 30239724216359) (lf 118210990497927) (lf 58830516477995) (lf 136351656640566))) (node (node (lf 11610988683) (lf 8707709976289488486540) (lf 102157552558725185994768402) (lf 1153058410180968664)) (node (lf 47830836371463) (lf 12148170901) (lf 5973286937) (lf 3211609)) (node (lf 121506572230805) (lf 103366643826842) (lf 106994141370980030466244642) (lf 16241279006)) (node (lf 127005875298439) (lf 14564335817) (lf 62129722712141) (lf 16241279043)))) (node (node (node (node (lf 89070240874630) (lf 15705350250) (lf 89070240874630) (lf 89070240874630)) (lf 12416524425) (lf 128656552321162) (lf 63779392733266)) (node (lf 10805698697) (lf 3288719401) (lf 7852499029) (lf 3285391)) (node (lf 101715631349911) (lf 101717107859607) (lf 122610379350227) (lf 10200834072)) (node (lf 1335331) (lf 103915929829532) (lf 56631426072614) (lf 917539))) (node (node (lf 13355901063) (lf 102815948431499) (lf 14027432077) (lf 7852679253)) (node (lf 5570453523) (lf 92484965266054652776169490) (lf 48384350765126) (lf 3244331)) (node (lf 50029859676187) (lf 8120639541) (lf 761947) (lf 10469269532)) (node (lf 10773348927599370633250) (lf 1876173) (lf 66528037642313) (lf 133052584837166))) (node (node (lf 9597722763) (lf 7315267629) (lf 925777) (lf 66528238960696)) (node (lf 954862087250813074) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3293509)) (node (lf 837755303000948874) (lf 33539064487963) (lf 121510263619740) (lf 1335326)) (node (lf 88858040197222780681601030) (lf 126457260597382) (lf 58830449360938) (lf 12483076154))) (node (node (lf 11611119757) (lf 26941189316623) (lf 133605092925651) (lf 1153058409375531192)) (node (lf 118207768879251) (lf 12685058197) (lf 119311441764505) (lf 3342691)) (node (lf 121508719763613) (lf 1548349) (lf 1089999767986790562) (lf 12214255651)) (node (lf 8486322021408760414342) (lf 14564270217) (lf 7584194605) (lf 15369683030)))) (node (node (node (node (lf 2617368583) (lf 16242221170) (lf 2617368583) (lf 2617368583)) (lf 1400875) (lf 6241755211) (lf 134706483716307)) (node (lf 936836692953890952) (lf 11216124826914795126824) (lf 14295916693) (lf 3178773)) (node (lf 119307280490633) (lf 101167352135830) (lf 122610245066907) (lf 102264782405656)) (node (lf 811043) (lf 491568) (lf 127008828350631) (lf 16643981347))) (node (node (lf 10268778631) (lf 129205167055019) (lf 8707854109071898132620) (lf 112434528969722038816768052)) (node (lf 14161191059) (lf 100617462112403) (lf 122610110882003) (lf 3211569)) (node (lf 32437673615371) (lf 94300641405253634983526424) (lf 6241869853) (lf 102265050841116)) (node (lf 1417385) (lf 5839069255) (lf 108807751488355205353373736) (lf 117659958689846))) (node (node (lf 10403045515) (lf 11611234445) (lf 1728595) (lf 141303956283609)) (node (lf 17044108140551) (lf 7852171315) (lf 5973401685) (lf 3342663)) (node (lf 981886983751221386) (lf 32989308665882) (lf 6174736464) (lf 548894)) (node (lf 96218610196615) (lf 7047028807) (lf 129207851638955) (lf 12483166266))) (node (node (lf 918828892453707914) (lf 26391433494542) (lf 120410953375891) (lf 7315628093)) (node (lf 118209782145171) (lf 1499191) (lf 136903762026649) (lf 3342697)) (node (lf 8117288054694580748428) (lf 499771) (lf 893029) (lf 1335363)) (node (lf 7046766631) (lf 6107537483) (lf 130307430383788) (lf 133055269191766)))) (node (node (node (node (lf 9597689991) (lf 15435956326) (lf 9597689991) (lf 9597689991)) (lf 58827026554891) (lf 5436448781) (lf 134156727894226)) (node (lf 936845490254872712) (lf 1466419) (lf 16443482325) (lf 3195173)) (node (lf 7969822190145161576596) (lf 3825655861) (lf 8191345281055680184474) (lf 10201374744)) (node (lf 1859747) (lf 680003) (lf 127558852591782) (lf 11677491246))) (node (node (lf 900812294652502150) (lf 8633859947400709554314) (lf 5033746447) (lf 136905641074869)) (node (lf 12013756563) (lf 133602810945683) (lf 122610110881943) (lf 3326259)) (node (lf 85232590957988797898440714) (lf 136901614297257) (lf 6241755165) (lf 10469810204)) (node (lf 1876141) (lf 5839052807) (lf 1049465172316979368) (lf 126456051843126))) (node (node (lf 13624369291) (lf 15906250925) (lf 63228026216531) (lf 136905641107641)) (node (lf 30238650327059) (lf 4094074901) (lf 66526426882073) (lf 3342667)) (node (lf 103914654638235) (lf 103916399648923) (lf 1859683) (lf 1875998)) (node (lf 127004935774343) (lf 14027399367) (lf 1062978719843958954) (lf 14630469699))) (node (node (lf 3154239499) (lf 96218744414351) (lf 1089988771796639890) (lf 7248511036)) (node (lf 963870385950048390) (lf 30239992635415) (lf 1794139) (lf 3285391)) (node (lf 8117414157133615890572) (lf 499765) (lf 1941733) (lf 14631067738)) (node (lf 7046897705) (lf 7181262859) (lf 62129454063665) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9a417c44f0881 0x60a418c82d09d2 0x49c1b348338276 0x20de2b48598906b) (w 0x1932279c4f30765 0x80c18b48398b4a 0xc7418b483b8636 0x20fe10385c0907b)) (q (w 0xa22420c4370765 0x72c1394843846e 0x211e10b8368908b 0x212607881e10631) (w 0x1d1a425c2910731 0x1d1a426c8030a62 0x3b418b484f86ea 0x214e07984d090a3))) (q (q (w 0x157242ac13b0309 0x192c303485789b6 0x216e1cc855d10b3 0x3a42ec1e50b3d) (w 0x1ae242fc19d058e 0x6bc158869d0e0e 0x218619383028d73 0x190a1c9c3770725)) (q (w 0x1794401486385da 0xa1402d85dc90cb 0x20d61b7883490cf 0xb22434c0d9030d) (w 0xddc1ca486b85c6 0x21be0f1859a90db 0x3a438c4f50cdd 0x51c00748738ef6)))) (q (q (q (w 0x1dd43e688758286 0x1dfe3bf800e90ef 0x21dc0a48141028a 0x1dd63ba800e90ef) (w 0x1a9c1d286950da1 0x13ce27784f290f3 0x132a43dc1e30505 0x240a9487d88ea)) (q (w 0xa7c1ab415382aa 0x1dc63b8800e82ab 0x1fe243fc22b0509 0xc6a440c7b7064e) (w 0x136c3b4488383c6 0x1edc26d87c6910b 0x222627a866a910f 0x1a7a445c2070385))) (q (q (w 0x22360d786c10e12 0x1a8c159868f0d75 0x1fbc3bd81c28d1f 0x223e36383a48ef7) (w 0x1a560d786950d4d 0xb6e1d282db0da2 0x222a353c0570511 0x19ac33785810c76)) (q (w 0x1604310488b8332 0xd92449c57b1123 0x225e1b3889580ba 0xc6a44cc4770999) (w 0x177244dc199033a 0x2fc007489d846e 0x22862b485da913f 0x342451c1e3050d))))) (q (q (q (q (w 0x128617784a102e2 0xa22452c1e30b3d 0x117c3ff48a783c6 0xe0c1cb48219042) (w 0x22ae11a82889153 0x223640c888d066d 0x1a9e11a86a706d1 0x3a456c76d001d)) (q (w 0x15843b1489b9136 0x342458c767115f 0x151c0bb48b385ce 0x15ec2c0861e916b) (w 0x7b60cc81ec916f 0x1f4c3b0812d0e85 0x15f42c086689173 0x3b416083169177))) (q (q (w 0x1e8426d87b0917b 0x95413185dc917f 0x15fc21685f69183 0xdf410e83589187) (w 0x14c02c8094918b 0x6dc0de8348918f 0xb8c17583669193 0x233638386869197)) (q (w 0x233e0d780010d3a 0x1942468c219043e 0x18a43b448d389d2 0x235e0e2858e91ab) (w 0x20a246cc36f0cf5 0x1a1c00048db864e 0x189c33d46878d12 0x237612982408d13)))) (q (q (q (w 0x1caa46fc4930a9d 0x7aa470c325064e 0xc9c3cd41eb8332 0x211e1b7884691c7) (w 0x9e2472c32b0e19 0xcac46948e78396 0x23a60e5858e91a7 0x15b60cf857b0ad9)) (q (w 0x23ae02e805f0bc1 0x23b602c805b0bc1 0xa12477c14b0a41 0xd5a478c25504b6) (w 0xa6c14348f38552 0x1b8638386e091eb 0x1c1c36c48f78d8e 0xf941f1821491f3))) (q (q (w 0x23f62f2867e91f7 0x181247fc4750a4d 0xc426949018bca 0x12641d94903805a) (w 0x241e0db834a920b 0x199c33782ed0c81 0x242e17183469213 0x199c33582110b7d)) (q (w 0xc5c10181ec921b 0x3a488c31b121f 0x233436347118e22 0x233a466c3a50002) (w 0x190a489c2a1054e 0x6c4007491585e2 0x199c2c089088363 0x24661f483b2922f)))))) (q (q (q (q (q (w 0xdb248dc2c30635 0x21e40d7491d8586 0x15ae2bd856a90f3 0x153248fc3e10799) (w 0x70a2a5c54b075a 0xc6c17582310406 0xb0c1b3836d062e 0x248623a84cc8a9b)) (q (w 0x187a491c4f310a5 0x11c42908925893e 0x199c108866a924f 0x1a3e34781ae9253) (w 0x24ae21584330131 0x24b607b80f9001d 0x1482497c1270305 0x60a498c527084a))) (q (q (w 0xb0c312493381b6 0x24de2cb856c926b 0x194249cc2b7062d 0x14bc283493b8c52) (w 0x24fe22f8508927b 0x25061fb83fd1199 0x103a4a1c5690c3d 0x2516290851d00be)) (q (w 0x110a4a3c3830729 0x17942e44949889e 0x941f2803e9297 0x253e09d850a929b) (w 0x116623084591199 0x163c2c485a9039d 0xfec097850a92a3 0x25561fd85ce92a7)))) (q (q (q (w 0x764007822b0385 0xbc41b2495783ca 0x4b40c1495985d2 0xecc236840c92b7) (w 0x26c00f803e92bb 0x14bc285401f813e 0x2586043818492bf 0x6bc2d482950c05)) (q (w 0xe9436786e90d4a 0x19fc24582e10702 0xb0c31049638cf2 0x259e16e839492cb) (w 0xdfc4b4c67b06fe 0x169c229860092d7 0x25be227855a92db 0x25c60f481b70bed))) (q (q (w 0x25c4185866f0c85 0x166c30f862505d2 0x247c1d483e308fa 0x15a42ed8681079a) (w 0x25ce31c85c092e3 0x190a4bac44f0c01 0x25de30f862505d2 0x16642d189750f59)) (q (w 0x19e24bcc5e30ad2 0x25f6313897b8a5e 0x25e44b884c30c3e 0x102c20485e30f46) (w 0x1e9c3b685e10bb6 0xb224b8c0090ad2 0x187c312823b0c7a 0x243b6856912e2))))) (q (q (q (q (w 0x133c277871292f3 0x4224bfc0d301b2 0x25fc38984e90656 0x70a4c0c79b0ea2) (w 0x174c31e806300ce 0xc12033c6250c46 0x238c0338983853e 0x1e9c3b680790076)) (q (w 0xd44c081870f36 0x25e41e7875112fe 0x188a01ac5530f36 0x133c24d80679306) (w 0x137c25948e381b2 0x36447187a1077a 0x1ea4004875101f6 0x1e6c389832b12f2))) (q (q (w 0x1ccc097818291c7 0x26024c1c0cd1303 0x260e4c181250316 0x1940bb849f00cd) (w 0xc74085810f1302 0x13bc267879b1306 0x1d442a9879b12fe 0xf3c3d188e3006a)) (q (w 0xdbc1b4403592f2 0x238e340890c80cf 0x12cc27b80dd0e25 0x13b43d08981877a) (w 0x1e9c31c88e309aa 0x12ca4c1c7a90f36 0xef445f898581d2 0x15443d08751130f)))) (q (q (q (w 0x1ea44c187b1006a 0x238a01ac79b12f2 0x60a4c1c63909da 0x12ca4c4c75112fe) (w 0x3a40c1498b81ba 0x49c4c7c751131b 0x49c3cd89890f42 0xd64bc83cf006a)) (q (w 0x25e631c89431305 0x1e4399806500c5 0x174c2ac81850a62 0x126c3ce861f0276) (w 0x1e9c3b684cf0a9a 0x15362a887a30ea2 0x15324c1c23b1239 0x60c06984cf09aa))) (q (q (w 0x260c3a8879d0276 0xd41e785510f46 0x25c411985f6806b 0x15722a6c3ad0f4e) (w 0x1b441d28989889a 0x1a4c2ac86c50a5a 0x1c4c06b80d50002 0x34c26784d509de)) (q (w 0x120c3d2876b0f3e 0x26462a887a30ea2 0x60a4c9c4e90ab1 0xd409387511322) (w 0xd62a68041079e 0x154a4c8c52f0ab1 0x18e447184990a4a 0x26562a680350f4e))))))) (q (q (q (q (q (q (w 0x15624cbc4ff0aa5 0x266e29289998a52 0x22fc4cb899d8f46 0x265601a8995133f) (w 0x13dc38989330ea1 0x49c3d3863911c6 0x11ac25749a18a9a 0x434986c50dca)) (q (w 0x1dac3cf80e701c2 0x1d442a984ff0306 0x1e841de81270082 0x1ea42418609117e) (w 0x1e844ca89a10a9a 0x23641b44035806a 0x20ca2a6c76d0592 0x1e74267875101a6))) (q (q (w 0x126c2a68983132e 0x18941e786270c7a 0x17443d189710c3e 0xd4205806100be) (w 0x12ca01ac5e30012 0x13544c0454d877a 0x1e842b488e30f52 0x1e9c31c89790c3e)) (q (w 0x18942e9836c91b3 0x60c3ce812710be 0xf3c3d1897f1066 0x25c601a85510ea2) (w 0x15624bfc9911339 0x265639989818a82 0x22fc4cb87a310ea 0x23644b8899f0eda)))) (q (q (q (w 0x217c12c823c91b3 0x133a4cec6250bc2 0x24b6496899f879e 0x1e8c29281431329) (w 0x127c49688bf12f6 0x188c313849b0c72 0x15a446c879b058a 0xd400785e3133a)) (q (w 0x261c3d048d98eda 0xb143cd87a912e2 0x18e43a8876d001e 0x23642e8861f0c4a) (w 0x81c4b9492d806a 0x15441e685990b42 0x174430f840d125a 0xeb43d3803511b2))) (q (q (w 0x1d440938932806b 0x1e844cb87a30a4a 0x238c27b84990e26 0x23663d3863912f2) (w 0x238e0ed833d0631 0x1eb2496c4550131 0x14bc4b8c55b089e 0x15444c3c7a312f3)) (q (w 0x1b4636883a4932b 0x1104362899d8896 0x16ac0e789410d56 0x16242c784610b5a) (w 0x25f430f855f095e 0x120c3d2876b0f3e 0x5241c741cf877a 0xd941b6863d1182))))) (q (q (q (q (w 0x24d416185d30c46 0x189c41c87ac8ba7 0x2304132817e9343 0x238c066818b0386) (w 0x144c499871301e2 0x1db44bf8127029e 0x1d4400280030f4e 0x174c4d086230572)) (q (w 0x144e3d0879b0aa6 0x144c2e9c9850ea1 0x1e841de87b1117e 0x1ea401a88d9132a) (w 0x23661d6840c8a27 0x187c31c89a10f61 0x18e446c8551117e 0x1ea428985d10c3e))) (q (q (w 0x166a289c0350006 0x6dc4b985990062 0xeb42b4861f0bee 0x1e9c01a85131267) (w 0x144e06c8304806b 0x1e724b9c079030d 0x14bc4b7497f86ee 0x26962d289749347)) (q (w 0x174e1de85d30f35 0x73c07380830311 0x1e742f187510276 0x188c2e982f70586) (w 0x217a0e7c5e312fa 0x2411e45d38476 0xf3c265497d8592 0x1e741be8356934f)))) (q (q (q (w 0xa7c05f800f029a 0x1db443a8733024e 0x149c28e849f0c46 0x1ec243ac035130e) (w 0x174430f8639039e 0x18e445f87a30f52 0x73e3d085d10c3e 0x73c205889f0a41)) (q (w 0x189424d849f134e 0x174401a876d0c3e 0xbc26641cf90ea 0x13544c848758996) (w 0x26ae1a0866c9353 0x14744d6c52912e1 0x26824c3c987006a 0x1ea431c87b1117e))) (q (q (w 0x174430f849b10ea 0x73e0e78035130e 0x1e722e8c3630479 0x178c4bd498786ca) (w 0x15a430f89a18c4e 0x227a4d7c7a3039e 0x26bc493851d00be 0x24cc30f8625093e)) (q (w 0x1e9c3b681cf0ad2 0x21d44d34035806a 0x155c4b68962839f 0x1eb43d2876b0f3e) (w 0x26943d8489f8f52 0x227e227889e9267 0x104c2f1852f0f5a 0x1e9c01a83b3134f)))))) (q (q (q (q (q (w 0x26c62278604935f 0x18024d9c4d50aad 0x7b24dac7b10b4a 0xc5418b89b7805a) (w 0xcfc46b83149373 0x26da46bc63b0386 0x26de18a83170372 0x17842e8c05d0ba1)) (q (w 0x168c2c449bb8c4a 0x1e6c1a08669137b 0x243426a84fb130a 0x1e843a887a70c32) (w 0x18024dfc55f0f52 0xd1433789c18b46 0x135426e87131387 0x235c0e1879b130a))) (q (q (w 0x1ec44df86230c76 0x113c4dd855f134a 0x15443d08751077a 0x1e8c28e85250d02) (w 0x109c2f1876d135e 0x1ea43d685f30862 0x26be3d380350766 0xc40ee85d312f9)) (q (w 0x190c2dd85990b36 0x18942f082e90386 0x17cc4d785690c3e 0x1db401a83b3084e) (w 0x178c44f40358f4e 0xddc1aa489f8f5a 0xdbc1bb898692fb 0x9642f0861d0cfe)))) (q (q (q (w 0x1e9c4d385f70a5e 0x12ba4c3c0350bc6 0x115c49e49a7877a 0x261c1fa8035135f) (w 0x18ec4e181c2930f 0x26ee26e890d0e26 0x5243998541113d 0x185c2f0805d047a)) (q (w 0x17cc21885230eda 0x11c41d984270826 0xd44c387a30f4e 0x49c4c7879a913f) (w 0x1e8421384310a46 0x1e8c23883b308ea 0x26ac3d38035130e 0x137438984d5113e))) (q (q (w 0x115c25786010b46 0x1e843d6844f077a 0xd44c387a308ea 0x1eb449985e30f52) (w 0x26d244fc7a90bc6 0x14bc33c8627121a 0x154425b87a3089e 0x1ea401a85e30f4e)) (q (w 0x261e3d6889f0d02 0x12bc26a89bb117d 0x1db42f9844f077a 0xd422b85e30f4e) (w 0x1eb444f86810f52 0x24ca4c3c9870f42 0xecc2488495121a 0xd42f187a7130e))))) (q (q (q (q (w 0x1eb444f86810f52 0x24ce1048318913f 0xc5a4c3c8bf0ab1 0x80c337498f817a) (w 0x70a4d5c5bb0b36 0x125431d83b30be6 0x15a44d5866b136b 0x26fe2d189749377)) (q (w 0x166a4e1c4c30b32 0x18824e2c5bb03ba 0x148a4e3c63b0572 0x10c42f985e10ba2) (w 0x15a423883b3084e 0x1b2e36583a48ba3 0x1742cd81df001d 0x26d42f085230b76))) (q (q (w 0xecc31084270862 0x1e8c238847b0ba2 0xd43d3876d12f2 0x141a2e8c89f0ad2) (w 0x17dc12c85e107ea 0x30c4e1847d075a 0x115c2f189a10c42 0x17443d6889f0ad2)) (q (w 0x1e9c01a852f09fe 0xed44e085989343 0x15a422b85e3095e 0x26d62278035113e) (w 0x26ec38983430385 0x26d426a84dd1356 0x11c43d083b30be6 0x1a044d087a308ea)))) (q (q (q (w 0xd43d3876d0ba2 0x17463d6889f0ad2 0x1a0a4d0c44f0aad 0x26ee2e889b58d0a) (w 0x16642cd80310799 0x166441f85a09383 0x1e8445f84ae907f 0xd422b89bb0986)) (q (w 0x15a42e8883f076a 0x73a01ac7a7113e 0x1eb42e8c44f1366 0x14a42e8489f8a5e) (w 0x227c3d184050a3a 0x17463d687a70766 0x133a44fc65f062d 0x14bc2ad49b3876a))) (q (q (w 0x270e25f888a9377 0x17442a889a30f45 0x38c25a45d18f5a 0x163c0e684591282) (w 0x1b3c37486ed0ace 0x136426b83fd074a 0x113c1de8557105e 0x1e943b5879f1393)) (q (w 0x1e9c1d984130b86 0x1e843cd87a90f5a 0xdc04b49cb8a5e 0x273e294896e939b) (w 0x272c3d184050a3a 0x18243d687a70766 0x5c2c749cb8ba2 0x1bb4354856712a2)))))))) (q (q (q (q (q (q (q (w 0x135c1d286cf0dd2 0x1e7c2ab844509b2 0x113c1de87a50ed6 0x254610385be802f) (w 0x104c2e18609002d 0x1e8417b87a90f5a 0x14a400b49d18a5e 0x27443d184050a3a)) (q (w 0xecc20985c30c12 0x1eb42e887a10f4e 0x272e4e582f70f52 0x188a4e8c6270cf9) (w 0x1e6a4e9c63b0572 0x1e943b5879f1392 0x272c2e889969393 0x1b640238402932f))) (q (q (w 0x1b1c383882f088a 0x261426c84d7074a 0x170c3d2879f089e 0x1b1e3d483bd0f5a) (w 0xb0c11888d70c45 0x49c1bb83588db3 0x1e7400b85290a4a 0xef4363879b0db2)) (q (w 0x17743a8855f042e 0x265c3d184050bb2 0x104c2e186090eda 0x17443d087a70766) (w 0x5e3d480350f5a 0x187a2e8c6cf0749 0xef42c446c78abe 0x1e8c20285d90abe)))) (q (q (q (w 0x272c4ca87a1132e 0x1eb400b87b10b4a 0x1e9c1d987a9006a 0x163c0fb85b6802f) (w 0x13542ac41f78b12 0xe9246bc1cf0db3 0x265e23588f791ee 0x27224e5c4ed039d)) (q (w 0xb0c1de882f07ee 0x177410b897d0f3a 0xa7c01a85c30c12 0x1ea43d0852f0f5a) (w 0x16242fc89629393 0x156c26c84a708a2 0x27241fa85070ab2 0x1dac3cf87ad0a5e))) (q (q (w 0x272c3d487a10f4a 0x18e4311861f0abe 0x5342934963802e 0x275606d87509393) (w 0x275e1b1835b0f39 0x17742938217024e 0xef441749d9853e 0x27644eec3f513b7)) (q (w 0x272c3d086390c46 0xd44b187a30f5a 0x24324b1c0170f52 0x18e434084ed0f4e) (w 0x258a4e5c963002e 0x272e4e584ff0aa6 0x13dc38980db0965 0x3a418249df89aa))))) (q (q (q (q (w 0x277c4de866693c3 0x15443d08751077a 0x258c34089cb0f46 0x1ea431c861f0abe) (w 0x17b43004963802e 0x258c2978986937b 0x1764030840c930f 0x94433e49cb8bb6)) (q (w 0x1b3c37486fd0be2 0x26f2367c44b074a 0x26a40e746fd889e 0x19c441c4987930e) (w 0x265a4d2c9a1134a 0x110405485ab0896 0xef425984af0b12 0x1e7c4ec83f5132f))) (q (q (w 0x1e8c24186090f4a 0x187c311855f117e 0x258c3d88017006a 0x26f63d089870f52) (w 0x18243d2879f132d 0x258c3d880170906 0x120e4c387a907ea 0x176c14f821713ad)) (q (w 0x22fc241855f0c4a 0x127c28e8521024e 0x258c00b8035137a 0x120e3d089870f46) (w 0x1ccc0a4897f0729 0x1c4c19a85590a82 0x135424c84f30a42 0x1ec41d687a7039e)))) (q (q (q (w 0x261c3d1848312c6 0x11242ae4017802e 0x1ea44d287ac8907 0x26544b187b1117e) (w 0x95411e4017802e 0x168c326496386ba 0x25fe3d889c1117e 0x20ba4c3c0bb001d)) (q (w 0x21d44bf499587ea 0x1db449380bf001e 0x18e424d86250c4e 0x15444bf49978c3e) (w 0x18e4030840d132e 0x228430f8627075a 0x5c01a85690bb2 0x265e1da882e92ff))) (q (q (w 0x26f63d687a7107e 0x270448189870999 0x1a0c32b86550b36 0x1db4312861f137a) (w 0x8c44be879c8cab 0x1e9c3b685bb0386 0x261e174829f042e 0x3c4d582c503d1)) (q (w 0x166c4e08031097a 0x1a044bb89870b32 0x228431280610c3e 0x17643d3897f0eda) (w 0x195400b80350ad2 0x15a42ec806107ea 0x5e01a80171142 0x195626883b50889)))))) (q (q (q (q (q (w 0xe623b6c18701a6 0xb418a497f864a 0x17c2064987862e 0x22ce05a88b2937b) (w 0xb3a2b5c19f0ad5 0x6640f442cf833a 0x19062c0864083d3 0xb322b7c19f0add)) (q (w 0x66c11e42cd833a 0x9060cd8240847b 0x7ba11fc19b047d 0x67416541ef8332) (w 0xb260ce82c88597 0x190a431c58110c5 0x15f42df46438b02 0x17062be85c08b7f))) (q (q (w 0x17d22fbc57f0bed 0x67443545f58afe 0x23fe2a888fe90d7 0x245246ec19b11b9) (w 0x6744b14915893e 0x8960c9822492c7 0xf0a2d9c5750b65 0xe7420143c38736)) (q (w 0x89e0c982268807 0x16da2dac5750b69 0x15e431b45b78aea 0xace0ca82b28c6f) (w 0xaba158c1950561 0x15dc2f842af832a 0x11ae1cf846a8be3 0x11a2233c39f08cd)))) (q (q (q (w 0x64c1114469873e 0x74e0c881d28447 0x15920e8c19103a1 0x65c2b14565832e) (w 0x159e0cb85668ac7 0x1ae2471c0f111c5 0x1e5c44646b9832a 0x255e0cd8956911b)) (q (w 0x2502468c19311a1 0xe7c22c4941873a 0x262e26e898a88b3 0x2348c6910001) (w 0x1a2c00046938d26 0x634680008d17 0x6ba346c69d035d 0x1a840d7469d8d3e))) (q (q (w 0x1a8635181ae8d3f 0xe920d7c6a5035d 0x1b341d246a38d92 0x1a9638386ea874b) (w 0x1ab2364c7070da5 0x1c2437d46ad8e0e 0x1b4e38486da8d9b 0x1a8a34ec7090d39)) (q (w 0x1c1434546a38e12 0x1a7e382869e8d17 0x2365c7050d95 0x1bfc35040018dfe) (w 0xe9637f83a48d43 0x1742348c6e90d21 0x1b1435545d18dd2 0x1ace36286b28d57))))) (q (q (q (q (w 0x1b0a35fc6c50d7d 0x1b1434946c38d8a 0x6660cc800e8d27 0x3a0dac1b5001d) (w 0x63c007419f833e 0x66e0cd800e831f 0x3a0cec19d001d 0x1ddc00741b38366)) (q (w 0x1b6e3c2800e8d8b 0x3a374c74f001d 0x1e5400746eb8f12 0x1bfe3c8800e8df7) (w 0x3a382c731001d 0x1e3400747078f32 0x1e00381c2801f 0x70a005c00b0385))) (q (q (w 0xe842b2400d801a 0x158e1d085628387 0x70a2b2c3a10acd 0x15cc2b141c38ae6) (w 0x15962b985648ac7 0x24522b3c57b0add 0x604223456f8b02 0xb22384c50d096a)) (q (w 0xf2c23e473183ce 0x21aa3a7c0c3033a 0x1c0ce4777861a 0xdd41ca47858016) (w 0x1e361ec88788f13 0x1e462d585ad10f1 0x24423cac05d047d 0x8fa3ccc005017a)))) (q (q (q (w 0x24561b6836704aa 0x1af24ebc0090182 0x124c49249d98d22 0x188424a8624924b) (w 0x1eac4a587ac93bf 0x39c070869293c7 0xe0434a49e5830e 0xefc1db88cc93cf)) (q (w 0x27ae29b895293d3 0x11f2363c4570d8d 0x30c23e49ed817a 0x27c6321862293df) (w 0x1b924f9c28b0731 0x1c45649f58d26 0x188a4fbc00b001a 0x86c43c49f988ae))) (q (q (w 0x20f614f883c93f7 0x1e724fec28b072d 0xf2c269479d8292 0x2806232894093ff) (w 0x19f2501c3fb0a0d 0x9642fb4a058706 0x12c2504c5e1140f 0xa40cc4a0b81ba)) (q (w 0x283e1958650941b 0x16ca508c5d10de9 0x22b2509c69d0de6 0x285626688750172) (w 0x148405c805f1159 0x285e26688750a3a 0x179433d4a1988da 0x17bc2f688789437))))))) (q (q (q (q (q (q (w 0x287e2f28600943b 0x1332510c1271319 0x189c3354a2388ae 0x1e660618798944b) (w 0x27da513c02b09a5 0x23dc23449f78f4e 0x23de00c83c288d3 0x16ca514c0831199)) (q (w 0x28ae328864d03fe 0x110c22086d511ed 0x1b5627285550d46 0x20fa516c6290cf1) (w 0x179433c4a2f8986 0x19f412885f09463 0xba41b34a338cf2 0x28de1e28598946b))) (q (q (w 0x23de22188f70881 0x25a429c3cb10a5 0x25da51cc0290046 0x542234a3b8ad2) (w 0x176251ec3bf0966 0x3d42684a3f8ad2 0x290e0ee83189483 0x11024eac9d50e25)) (q (w 0x1a4a522c41b082e 0x11142208047002a 0x12cc054846a948f 0x291c3724a49895e) (w 0x12bc25980a908d6 0x293622683b71497 0x28ae35186f31455 0x1b8c00b83d10749)))) (q (q (q (w 0x1e942578a4908ae 0x5a1d2c7af0f3e 0x293e3d383b308e2 0x1eb4528c44f0ab9) (w 0x2bc23348bf917e 0x2852529c6110c1e 0x1484205840509e6 0x29562a887a70a3a)) (q (w 0x148c23b81471159 0xe5a52bc5510a3a 0x6bc1c0867b049e 0x29663b587a5065e) (w 0x111422080470805 0x16ac2e88a5894b7 0x24ec314864d0b5a 0x14e429e879f0f4a))) (q (q (w 0x13cc21480968b57 0x35401287130316 0x1f4069869309a6 0x1b440c2818300f2) (w 0x1e943d38449089a 0x14e429e876b0f3e 0x157400885410e66 0x50c3a888ad142a)) (q (w 0x1474290812700be 0x1ccc2a8852908ea 0x16ac51545ad8a82 0x1e7c3d2844d089e) (w 0x157431485390a7a 0x1e8c3d885ad0f5e 0x27fa2d5c8bf12f2 0x214c52b49ff81f2))))) (q (q (q (q (w 0x1e943d486d507ea 0x13842a884a50f3e 0x14a426a84e90e26 0x248c23b88ac8dab) (w 0x10142a887a714aa 0x3cc52b49238816 0x296c1da84d11246 0x154436a85610f56)) (q (w 0x1e9436586dd0aaa 0x1c4c27284e10f3e 0x1e8c29484d509d2 0x294c2a087330a7a) (w 0x14f4314888f0dc2 0x1394252879f0f4a 0xed426846d589c2 0x108420b85c8942b))) (q (q (w 0x25e436a88be9457 0x285a36ac7b10b56 0x1eba3d8c55108ea 0x16ac26a87b10daa) (w 0x25e43d18529117e 0x1b5634a86f68b57 0x1a0a45fc405149d 0x2bc4fa4a178aa2)) (q (w 0x2956307861114a6 0x23fa52bc6291461 0x16ac4b84a59828e 0x53420585228b57) (w 0x297e459812094bb 0xd412c83a70bed 0x29862b48a3f0bc2 0x298e2d083e30b35)))) (q (q (q (w 0x26de3218863136d 0x272a532c07d1199 0x299e2b48a3f084a 0xb32534c3cb09a1) (w 0xdb41b48a6b85ca 0x29be0a2836894db 0x3240624a718476 0x2e405f831694e7)) (q (w 0xa54199839294eb 0x29e61bb839694ef 0x29ee206800908f9 0x275a53ec6490cf9) (w 0x20dc3d449d78186 0x176411885f694ff 0x34c5114a818bc2 0x2a0e20785229447))) (q (q (w 0x1c0a542c2c30629 0x15141d94a878d2a 0x10c45034a898a8e 0x892503c5d90bc2) (w 0x223a545c69f0d5e 0x105c546ca5b11f2 0x113c4ed84d9077a 0x28442da4a8f8912)) (q (w 0xf7429c853d1423 0x18142ad855d03fa 0x15042ad4a918c02 0x166401881e89527) (w 0xb8c1674a958b36 0x134254bc31b0632 0x19aa54cc3c509e2 0x156418e8a9b89aa)))))) (q (q (q (q (q (w 0xc741cc4a9d872a 0x118c07084b4953f 0x11342258a649543 0x12bc220844708b6) (w 0x29961de8a3d1542 0x2a8e27884ed0765 0x170c2ae8a8f0ab5 0xaac3434aa5889e)) (q (w 0x19c43cd888f0c26 0x15742ad80f909c6 0x1c4c22b8477115a 0x1f449184cb09a2) (w 0x1c4e1da83c10772 0x183a456c4d50ab9 0x23e42b18a5b094e 0x1364338888f0d4a))) (q (q (w 0x17b42ae855b09ae 0x1662253c44f1522 0x20bc1d983b50b72 0x248e2ec83f5080a) (w 0x19c4491855f14a9 0x1f4041855b0a72 0x1914548876d0bc6 0x28da338c44f0b06)) (q (w 0x2864338476d8b72 0x1dac3cf87a50f4e 0x16ac3d187510f5e 0x113c25388ad0f42) (w 0x19143cf87a50f5a 0x16ac2c185c30f5e 0x14e426b85568ce3 0x1e9425387ac8f4f)))) (q (q (q (w 0x160c2e186450f3e 0x19c42a887a10b56 0x2702253c7af0f46 0xeca338c59907c2) (w 0x1eb2491c4f909ee 0x28663cf87a5154a 0x102c22187130881 0x1dac3cf87a507ea)) (q (w 0x1ccc1ac879c8e27 0x156c09385410cee 0x1c4c29185df042e 0xa4c34a47138bc6) (w 0x180430286d10b52 0x1e7c3d2896d12d6 0x14f4389879d8ed6 0x113c3d7855b0a72))) (q (q (w 0x1eb422788ad0f5a 0x1e8c3a88a190f42 0x1c4e25387a90ada 0x111c26b807d1451) (w 0x11341de8aa114ca 0x1b7c201496b8896 0x10ec0c2804b13ca 0x1e7c3d2844b12d6)) (q (w 0x15443d085c30ed6 0x14f42ad496b8f46 0x1a2c36e8a5b1433 0x25ac222807d0106) (w 0x2a842e1876b0f3e 0x1e8c2a887a1077a 0x1ebc25387a90e26 0x2842253c9ad0ea2))))) (q (q (q (q (w 0x18141ee871383fa 0x1794548496b8c02 0x1e942c187ad089e 0x1eac2d586450f3e) (w 0x18c41528610935b 0x1e9435986950446 0x18bc33c4a118ed6 0x16a450886d10a72)) (q (w 0x172c3008605048a 0x17941ff83f912da 0x1e943d689e3089e 0x1ea43d585610f3e) (w 0xfe625387af135a 0xd941b480bf0599 0x26b62fe867e894f 0x1f404186930dbd))) (q (q (w 0xef4550844514b6 0x1a34356822293c7 0xfe64bc83f89423 0x133a514c2c10635) (w 0x19ac18c84950b2a 0x28de1a080f50cde 0xd9a52ac33b0cd5 0x1902532c385056a)) (q (w 0x3644974a9185e2 0x2a9e19f866e954b 0x2aa62df81b90c81 0x287a555c55f0bb5) (w 0x1eac3d68aad889e 0x117622e8a00955f 0x1662500c02f123d 0x12e400b4ab1897a)))) (q (q (q (w 0x20dc2b483e10ce2 0x227e44f86208973 0xd9252ac63b14a9 0x2982559c2c30462) (w 0x189245fc5b9117e 0x3640c14a6188f6 0x2ade1a0866a956b 0x157255cc5290cfd)) (q (w 0xb0c1b34abb89ba 0x13542d68558957b 0x16b61fc89a90f46 0x101451f89a70f51) (w 0x5c01a8a4f08ae 0x168c1f68aaf0f46 0x1e841fc89a909aa 0x14e45254a4f8b5a))) (q (q (w 0x2abe22783bd1342 0x115c00b84f913a9 0x5e26a84af0966 0x275631d82bd0c45) (w 0x12e43d483bd002d 0x16b43d083f90b56 0x29343894017949e 0x26843d386050a7a)) (q (w 0x113c2f28aad155e 0x5c3d587ad0973 0x1e944d485ad0f42 0x1824322876b0f3e) (w 0x5e26a85ab07f2 0x29fa2d6c37f0729 0x2aba389c3b5077a 0x1eac45f87a9151e))))))))) (q (q (q (q (q (q (q (q (w 0x1dac3cf87a5155a 0x14a43d887a10c12 0x25e43d185ab12e2 0x1eb42d1801707f2) (w 0x1b7426c86ca8f53 0x170c3898a5b074a 0xe96304879f0f4a 0x179425c879d12d5)) (q (w 0x1e9422783a50f56 0x1824322876b0f3e 0x1ec43d0853d0a72 0x1e8c2d589710a52) (w 0x1ea400b83f912f2 0x1bc04a40178f5a 0x187c4f78620874b 0x12e616189b887f3))) (q (q (w 0x1ada2d5c2590479 0x282a34ec2970d3a 0xc7433646b789ba 0x27923b5c6270e27) (w 0xd9a3cec1850256 0x1e96174879f85e2 0x18423d4ca890a45 0x19f23d5c6310546)) (q (w 0xa5434a47ad8c52 0x3a40c347b18526 0x1ae616986b8917f 0x1c062e887010c6d) (w 0x18da4b5c4251209 0x122c3804971950e 0x19e422882e185c2 0x5344c149798cfe)))) (q (q (q (w 0x27be31c861e9307 0xb8433c4a0b88de 0x52c29342e18cfe 0xb941644a4d88f6) (w 0x29fe163836c949f 0xaba543c2bf0c45 0xf6c2c442af8d76 0x2a3e24884808d77)) (q (w 0x2abe2cc83ed107d 0x16ec55fc3450cdd 0x2b0e10081e89583 0x157432985ff0731) (w 0x2b1e22f84b0958b 0xd9a564c45f095d 0x127c5484acb90be 0x2b3624d86409523))) (q (q (w 0xbc43344acf8cd2 0x2b4e10b85ca95a3 0x18ce31a86331439 0x20fa512ca250cf9) (w 0x6f42fb483f8ad2 0x2f40cc4ad58c86 0x1ab41134ad7805a 0x8d41b44ad98d1a)) (q (w 0x107c24682da95b7 0x5740ad81f9049a 0x57610b827482b7 0x1332126c3350f8d) (w 0xdb216dc681115a 0x13a44c8441f846e 0x2b762b485e0891b 0x1f1a56fc2170509))))) (q (q (q (q (w 0x16c450e4ae189d2 0xcd41ca4ae38b5e 0x4cc09b869295cb 0x16b619785ac95cf) (w 0xdfc1ca82dd0cf9 0xa34147868c95d3 0x4d409c869095d7 0x2bbe196839495db)) (q (w 0xa3c0d74af186e2 0xb941b64af3851a 0x2c3b84af586d2 0x2b0a57bc7bd001a) (w 0x2bda13ec02904fa 0x124430f4ac3800e 0x22c1434af78936 0x2bee11c806295f3))) (q (q (w 0x2bda57ec23706d1 0x182449b4aff8ad2 0xa1c46e8288926f 0x148c060851c91bb) (w 0x2c0e0ec859a9603 0x10324f6c49113d9 0x1784582c5db084e 0x2b0e3de8ac2960f)) (q (w 0x5fa584c2c706cd 0x7a059c17b0166 0x2c2e04f821307e2 0x282651f85691411) (w 0x2bfc33883ed0765 0x217c5304b0d8ad2 0x18ec3104b0f8ee2 0x1b1c4a54b11857a)))) (q (q (q (w 0x2c4e0ec82828d8f 0x2c561b480bf06c9 0x612462c1311189 0x19942684b17825e) (w 0x1cb258cc6810632 0x71413b4b1b86fa 0x2424554890c963b 0x132c56b84d09213)) (q (w 0xecc24c85209553 0x2c86172838e963f 0x2ec0ce4b2384b6 0x187c17482c8964b) (w 0x17ac33d4b278c4a 0x13341f083ce9653 0x2cb623b8b2b89a6 0x1892597c4750c49))) (q (q (w 0x2cc623a861f05d2 0x1892599c247119d 0x2cd623a8b310592 0x2c7a59bc23514d9) (w 0x78c18c4b1f9262 0x66c0cc82889673 0x168410381e89677 0x10c42fb4b3d8b32)) (q (w 0x17842d585d8967f 0x2d061e283b28b57 0x1a325a1c8bb1035 0x13543334b458d5a) (w 0x16fc3364b478c4e 0x2d2e13185f69693 0x2d36014802b0b41 0x2c7a5a7c6290c9d)))))) (q (q (q (q (q (w 0x2c7e26984cd078a 0x148a5a8c3c509a1 0x2d4e4e4847f0926 0xa86150837906a9) (w 0x18425aac59503d9 0x14543414b578ac2 0x176c21385e096b3 0x1a0c25b83f896b7)) (q (w 0x2bdc30f840516bb 0x1f0c473881e96bf 0xd404c807912ea 0x168c2ec85e3086a) (w 0x84c2be8af70766 0xd61f685bf041a 0x11125b0c44f0c0d 0x2d7c01a4b63877a))) (q (q (w 0x2bdc1d98217046e 0x16fc0dc82c90afa 0x188430f80c307da 0x2d7e4c88802806b) (w 0xe3a5b2c087030d 0x29445af4b6782ee 0xfb45ad83b296bf 0x1d1a5b4c57d15ee)) (q (w 0x3a42584b6b9302 0xd601a8b6896db 0x1e142f982310bbd 0xebc20284fb068a) (w 0x11122efc2e3074e 0x2d645404b69810e 0x21ac57b84750bbe 0x187c06180350cd2)))) (q (q (q (w 0x2bdc30f8b5d0c42 0x1d940968746806b 0x2a064ba85df8fae 0x25d43fa8b6d0ec9) (w 0x25d43e14b5d8b46 0x178c2d18b5d16db 0xfe428a8a3f0ce2 0x187c22b8683096e)) (q (w 0x11525aecaf709aa 0xfe428a85d9085a 0xf9c57b861f096e 0xd65ae80350d06) (w 0x17845aec9bd06d1 0xecc23885db04c6 0xb8c3c2823116b6 0x30c335886b1252))) (q (q (w 0xd4333857d0c42 0x2d641fc4b6f8c3e 0x11d45ae4b598c3e 0x98c5b783a916b2) (w 0x8c45ad85e10bb6 0x19ac171878510d6 0xd4333857d1252 0xd6310861f0186)) (q (w 0x111a435c0570131 0x2d7640f8b59877a 0x2625b7c9e10ec9 0x146c4de4b7180f2) (w 0x26f61b18b5b0bc2 0x2d6c2ed8b4b06d1 0x188430f89bd1697 0x26564ca85e0937b))))) (q (q (q (q (w 0x2dce11186910d61 0x205c00580070df5 0x2c00387748df7 0x6641414b758fa2) (w 0x2dde00580070336 0x1a5bcc75f0015 0x2de43744b7b8ebe 0xfec4a44b7996f6)) (q (w 0xa0c02b8a0c96f7 0x345ba4a0d850a 0x2df658a8a0c96eb 0xda25bbc00d16ed) (w 0x2dfe1148b7d96fa 0x2de25c0c75f16ee 0x28325bcc75f001a 0x3c418d4b838532))) (q (q (w 0x277c4314b8583c2 0x9541b34b878c42 0xc2c1a44b8986da 0xf325c5c20305c6) (w 0x15a42d04b8d94c6 0x2e462b4859a971f 0xa0a5c9c2eb06c9 0x16825cac2090406)) (q (w 0x8b446e4b97876a 0x23c41b44b998512 0xb8c5c94b9b8452 0x1d2c274870a9727) (w 0x201c274871c973b 0x2e86171831a973f 0x2e8e34a86ef0385 0x110a5d2c3fb0881)))) (q (q (q (w 0x11e45954ba787f6 0x149c498840e9753 0x2eb60f0831a9757 0x2ebe29785410e79) (w 0x1da5d8c5610f7d 0x10be04a809d085e 0x46a5d9c05b11fd 0x2241424bb58076)) (q (w 0xa1a5dcc235176f 0x8dc5834bbb8406 0x2efe11b85e0977b 0x27024fcc62713f1) (w 0x2e521d5c3ab0afa 0x3043114bc1846e 0x17943b14bc39612 0x133443a80fa978b))) (q (q (w 0x2d340f28286978f 0x2f2e0eb8af89793 0x8a411a819b16f2 0x22c0448198979b) (w 0x2f365e682850506 0x2f3e04580890dd1 0x11525e8c08b0501 0xa1a5e9c42d07d2)) (q (w 0x2de25eac027005a 0x2f545924bd784b2 0x2e025ecc319062a 0x98c12f81b7037a) (w 0x19ac1f689509703 0x25443374bdb8cd2 0x2f6c320849b0752 0xb6420d878c97bb))))))) (q (q (q (q (q (q (w 0x19e4300824b03f2 0x148a5efc6030cf6 0x17625f0c40b028e 0xd9a5f1c5db00c2) (w 0xba4178895900ba 0x96412f828297cb 0xa1c02c824097cf 0x80c0db8b9517d3)) (q (w 0x262c3864beb8412 0x2fb625f83189317 0x14825f7c3fb0a15 0x14bc3ad4bf18292) (w 0xfb41f0883697e7 0x2bfc3af897697eb 0x242d54bf78ad2 0x2de40ee81d90592))) (q (q (w 0x187c312863b0ba6 0x16ec2cd4bf98ad2 0x1cb41b7817c97f7 0x484472864e97fb) (w 0x15a430f862717ee 0x154458f48e58ed2 0x84410988e4963f 0x8f40ec859b0b46)) (q (w 0x2396030856916f2 0x2c7c20683ad12ed 0x8b454a83e3079a 0x2ec3a988e5036e) (w 0xafc16280bf016a 0x15a43af80050186 0x84418c48e580c2 0xeb43a7897697ef)))) (q (q (q (w 0x1843af874f881a 0x5f458d4bff8ad2 0xd6c09383551637 0x2fdc5bc825704aa) (w 0x187c31e84a30592 0x10141d9892508e2 0xc401789c117fe 0x239437483cb0792)) (q (w 0x85c2b4875f0eaa 0x262a472c29f00c2 0x11c430f84a30242 0x1d7c20283b3161a) (w 0x1d3c3ac83b50ad2 0xbc5bc89c10422 0x1d4c1e583c9004a 0xaf4161885f0462))) (q (q (w 0x1842b4875f11ca 0xf34002847c8e9f 0xf2c23c86e891cb 0xecc20288e49317) (w 0x272c23d86e8961b 0x262c58683a70792 0x1843a7862513be 0x1d3e2b4875f0baa)) (q (w 0x2fde23d840b0dd1 0xf244bb8a7b94f6 0x2d6c3af83a9078a 0xf325ffc5690e9e) (w 0x1405f80bb163e 0x27040db85c09803 0x300437483cb0bee 0x277c2ed840b08e2))))) (q (q (q (q (w 0x1d3c5ad8bff0766 0x2ff2600c5690ebe 0x128c33c867b0a6e 0xf34237861f0c4e) (w 0x1034001805500be 0xecc4928c010eb6 0x176c5ad85e317fe 0x1d3e2b4875f0e9e)) (q (w 0xc5a5fec3ad1411 0x170454a82b9170e 0x84c04c4bff8372 0x7742cd820d1803) (w 0x190c5bc86210592 0x10b44bb84c717fe 0x14c1e68bfd0766 0x2447682390476))) (q (q (w 0x28fc12c875f0006 0x2ffe2b4874f0bc2 0x1d7c4c58bfd12ed 0x25da601c74f0ad2) (w 0x300c5fe856911ca 0x23963a7875f17fe 0x2625fec3ad0bed 0x10d421685c1041a)) (q (w 0x2d340128bfd0766 0x9643af89c1079a 0x15a43a785e1147e 0x23fc02e8c0297fb) (w 0x1d3c2f088e517fa 0xa2c04c48e58ad2 0x8e4029875104e6 0x1d3c2f0821711da)))) (q (q (q (w 0x298c0e283e507be 0x25da3a7c56911ca 0xc5c3a94bfd88f6 0x48438684df141e) (w 0x218c0618ad7016e 0x2ff41fc862712ee 0x298c3ac874f0dd2 0xf841e283c907ca)) (q (w 0x1d7c3b488e50752 0x29ec504474f8ad2 0x1d3c31c83a70792 0x28fc2dd8bd691cb) (w 0xecc58689c116b6 0x15a43af898b11ca 0x23963a7863b0c72 0x16ec2cd803117f1))) (q (q (w 0x15a451f825916f2 0x174c11e4a0f8e9e 0x16ec2cd803103b2 0x2f5e3a7856916f2) (w 0x2a5401882c50dd1 0x265c3b24bf98b36 0xecc5ad8a0f07ea 0x1d3c31d86390ebe)) (q (w 0x14a458d49978ad2 0x99413186790cf6 0x2fe411685db0bc6 0x176a507c569036e) (w 0x1d545078bd70bee 0x1ba442f80bf016a 0x265c1d385b90792 0x189c31d88e50c4a)))))) (q (q (q (q (q (w 0x1c32472c74f0ad2 0xd433081210d6e 0xae417182e70ea6 0x15a430f84570c42) (w 0x265e33183188d6f 0x16ac586851511b1 0xb244cb8b990d06 0x270430f86210186)) (q (w 0x8c44de48d98ad2 0x16ec35b8b7911b2 0xc4012802f1382 0x1d6437483c9169a) (w 0x187c310898b0186 0x1d3c2b4875f11ca 0x1d941da89948d6f 0x23662b486b70466))) (q (q (w 0x1784472c05f1695 0x174c4be87549317 0x2f8c2fb8b5b042e 0xc2b4829f11b2) (w 0x81404c48d98d6e 0x2de446189bd8402 0x29ea507c25900a6 0x17845ad83b3078a)) (q (w 0x189435b80030ebe 0x29ee2b488d913be 0x18451f88ed141d 0x8cc5bc85bb0b36) (w 0x188431d86b714f6 0x1ade2b4874f11b2 0x1d3e2e083a71411 0x2de415c86210c76)))) (q (q (q (w 0x18411c8233167a 0x15a42d082070006 0x1ba246cc6b7106e 0x188411e80c303ca) (w 0x282631d8b110c3e 0xaf437481e50479 0x283e30f86210186 0x17545bc8a090e9d)) (q (w 0x15a42d0820704b2 0x175646c86b7106e 0x79c3a9832b0c9d 0x484386474f8ed2) (w 0x2cf40118aaf0e9e 0xbcc31388370b46 0x18f44bb8ad7062e 0x283c17482ed0ebe))) (q (q (w 0x168446c81bd1412 0x1d6a3a7c5690d6e 0x7945fb8a7b927a 0x18f44bb84570e9e) (w 0x1d7c0de8a09141e 0x236435b85690b42 0x1d3e2ea8a3f07ea 0x30c398c7310dd1)) (q (w 0xecc2028a7a9413 0x18844ef86430b72 0x23643af84571412 0x8c42ea8a3f07ea) (w 0x1684103874f16f2 0x175635b88370ad2 0x1cc400282c51679 0x175431247318b42))))) (q (q (q (q (w 0x2de411682310e62 0x168410388d90e9e 0x175635b88370ad2 0x6f40f18b810591) (w 0x1cc447680988e9f 0x262398c5690d6e 0x1cc41618b3d169a 0xfc432186210e9e)) (q (w 0x81c2e083a907d2 0x6f435b88370b42 0x2d6c2fb826504be 0x1cc62b485d50bb6) (w 0x115c2f083f51279 0x18e430f84710eb6 0x1adc41b85b90766 0x1d7c2b485d516b6))) (q (q (w 0x18e441f47318e62 0x16e41d9474f8752 0x187c3a78977107f 0x1adc41b875f0186) (w 0x1cc42b485d516b6 0xecc2dc8ad48e63 0x2d6c398862113be 0x1adc41b85d50bb6)) (q (w 0x1da22eac75f0ad2 0x135426d86b78cde 0xe2c0de838c8e63 0xe362b0858e8717) (w 0x1d3e26d84dd0e55 0x1c3246cc4e90e35 0x30c1674a0989d2 0x1fe2507c2e90c36)))) (q (q (q (w 0xc523a7c74f11b2 0xfc404c48d985d2 0x132c1f181ce94f7 0x2b5602c8282955f) (w 0xc6418a80bb059d 0x219e11c8866961b 0x1d9a56acad5050d 0x81c1434b1b8baa)) (q (w 0x19bc3a74b81841a 0x8d45924bd789aa 0x2eba5f1c36706d2 0x1f0a5fbc5290a42) (w 0x15403b4bf9889e 0x2ffe31f83b297fb 0xd0c601c0cb0249 0x12ec4f64c059246))) (q (q (w 0x25462be895093db 0x1e1243ec55110f9 0x3e45d64785801a 0x25de45b8976975b) (w 0x1c02234c39f08d1 0x64c5b947018af2 0x2f6e45d8bda96e7 0x28da602c1c11809)) (q (w 0x15dc50e4a3789da 0x2b8e2ba8ae2943b 0x1e42319c5770c65 0xb1c5e147918aea) (w 0x2cde0048b369787 0x18825bac7d116e9 0x289a603c9df0c86 0x78454b4a27804e)))))))) (q (q (q (q (q (q (q (w 0xc002814e9813 0x302e2948520829f 0x1632606c5610b15 0x7141434c0f877a) (w 0x108c2064c1180f2 0x305617283169827 0x305e1d7857f1395 0x9c18c4c198af6)) (q (w 0x30760f18bda9837 0xc6260fc5e50b95 0x1745064c1d983a 0x166c53185c09843) (w 0xb14045819a9847 0x309e30e856c984b 0x66236ac6d50b69 0xba418b4c2983c2))) (q (q (w 0x2d6c2fb4c2b8cd2 0x16944144c2d8bb6 0x3459d4c2f903a 0x2c00687069863) (w 0x1682619c81b000e 0x18742934b8d971a 0xfec2864c358ace 0x30e631487f6986f)) (q (w 0x54261dc23716f9 0xfc401f4c3d8172 0x310622b80c4987f 0xd9a621c0b906cd) (w 0x3d418b47958f2a 0x2e1e1618b86988b 0x2a12623c45f0c1d 0x67a25cc4b90402)))) (q (q (q (w 0x15ec003800b001a 0x312e15a87849893 0x1902626c00d0331 0x18a44154c4f892a) (w 0x1d2c29b880698a3 0x1341238a1098a7 0x125c24a82f498ab 0x31662d2864e98af)) (q (w 0x21d262dc4750c3d 0x4a43494c5d88ea 0x35c3494c5f8256 0x318e0a4852298c3) (w 0x312a632c40b1391 0x319e1b68369070e 0xd92634c08b0511 0xb418b4c6b8586))) (q (q (w 0xc5a636c2c3150a 0x31be01681db1896 0x1ba2638c7b10da1 0x31ce01380b900ae) (w 0x133426983e11209 0x31de14c828498eb 0x15ac63cc3cb0b3d 0x31f6078812098f7)) (q (w 0x19ba60dc0291835 0xa221f3c3e907ce 0xad43204c7f8112 0x15c4784c818586) (w 0x7841444c8386da 0x320e6418364990b 0x1c32643c25b15a9 0x97c2ed4c8981ea))))) (q (q (q (q (w 0xfd42934c8b985a 0x323e07b8316991b 0x302a648c1e30629 0x7746254c0b88ae) (w 0x19f2649c3170632 0x28324fcc50913f2 0xef45254c958296 0x325e2ea87629497)) (q (w 0x2b343374c998ece 0xaa41824acd8cd2 0x2e4c5ca8c489937 0xcec19f8c48993b) (w 0x17403088fe993f 0x2c00687109943 0x328e39080070e42 0x340058007001d))) (q (q (w 0x75418c4ca5901e 0x8a458a4ca7867a 0x34003819a9953 0x32b66248c069957) (w 0x1cf2657c2b70629 0x61442a8cb1825a 0x32c609d8cb09967 0x2b5265ac3fb129d)) (q (w 0x1c6a65bc1b303de 0x1c5a65cc0e901b2 0x9041424cbb9326 0x1cb265ec0030052) (w 0x1cda65fc1310276 0x36c3db4cc1825e 0x1c8a65cccb90e2a 0x1f02661c1cb01b2)))) (q (q (q (w 0x1c3754cc5974e 0x202e405800b001a 0x11d44988c750a41 0xfb443e4cc78aa2) (w 0x16445574cc987c6 0xecc4b5892510fa 0x148449888ff1992 0x111a4b5c4750aa2)) (q (w 0x33261de8aaf810e 0x1332665c0e9060d 0x309c1b64ccd964a 0x27240a6823b0bc2) (w 0x175c49a4c278d02 0x52c526847b06da 0x19644b24a4d8d02 0xa441cb4ccf970e))) (q (q (w 0x334e192839499a3 0xd541ab80490449 0x335e21a85f699ab 0x336607780f30335) (w 0xbc45f28c430331 0xbb418a8317005a 0xaa44be4be585d2 0x15643138a9a99b7)) (q (w 0x199a54dc5410cfa 0xa7266ec5810afa 0x241644cdf8412 0x25c105829c99c3) (w 0xc9c1cc420b8136 0x338e1618622853b 0x2482672c0bb0999 0x6f44834ce78d02)))))) (q (q (q (q (q (w 0x33a60eb8286920f 0x178c2e285d90fe5 0x1fd22e2c3f50abe 0x14e42e84ceb889e) (w 0x279e1bf89e699db 0x1f2c11b8c8b16f9 0x181a677c36f06ee 0x98c5be4cf199d6)) (q (w 0x8dc2ed8c2d1916 0xa1c045885e99e7 0x1ec43814cf595aa 0x33e61638a6099ef) (w 0x1fd267dc045044d 0x85c4ca4cf199e2 0x1fd42c2858704e6 0x33c42af8cf30f42))) (q (q (w 0x161e3f98a790f96 0x28724cac9ad0ab5 0x85c1ea897d054a 0x178c2e285db105e) (w 0x1fd42af87790fba 0x25b42c28a8c8b8b 0x1f743fb85c50c02 0x1fcc67587f50fda)) (q (w 0x17161698cd48b0b 0x159437786b30f62 0x33ac2ae85850c12 0x2654297853d0a72) (w 0xa5414987790fda 0x33bc1ca8cf30f96 0x1fd42c382910f42 0x1dea2c2c55f0fe6)))) (q (q (q (w 0x24022c3c2990536 0x16143fa89ad889e 0x14e416e870099d7 0x23f433d83950a7a) (w 0x14e43684cef8bca 0x122c3804cf18a7a 0x156c33c855908a2 0x33bc1bf87b119e2)) (q (w 0x18da677c5e512da 0x33de29c82dd19ee 0x16142b08cef19d5 0x19143bc87ed0fba) (w 0x30b22c2c6850fea 0x102c2f04ceb842e 0x9cc67d827699df 0x2626272898899f7))) (q (q (w 0x1f2a676c53d19d9 0x3c418c4cfd94f2 0x22f44398cff83ce 0xc8c19887b70e36) (w 0xe0439d869514e2 0xe5c1b7837f0706 0x1de43f68399063a 0x1bbc3f987f119fa)) (q (w 0x1e82680c5850ac6 0x1fd46798d038522 0x1ec42e283949a0b 0x1fb43fa82910526) (w 0x17161bb86b30ef2 0x16142b186ef1a02 0x341c68287ca9a0f 0x340668087f30abe))))) (q (q (q (q (w 0x2e8a682c6091619 0x157231ac6290c6a 0x2e8e2298a1f07ba 0xe5416e87b119e2) (w 0x1fb43ee88fd0cf6 0x29e4683c5e50ef2 0x1f2c1bb8d010fea 0x342e44083949a13)) (q (w 0x13942ae83db0c99 0x1fd468383969a1b 0x7fc36a4d0f9a02 0xe64480860308a6) (w 0x34462f287790fda 0x14a42978c630fd5 0x85c2e683f512de 0xa2c14887a116fa))) (q (q (w 0x19143fa85e51a22 0xe0c39d86850d02 0x343c1b7837f0702 0x161668085851a12) (w 0xd9a680c0cd08fd 0x343e0a08d098576 0x34462cd8b811845 0x344e03c83f51291)) (q (w 0x21ca641c2351905 0x2b42344d158282 0x34660a083669a2f 0x23ba68dc3d514b5) (w 0x19dc2ad4d1d88f6 0x347e1cb844f0c0a 0x1b7c2278d1b0ab9 0x14f429c85c50da2)))) (q (q (q (w 0x1f741bb89950a5e 0x26522e2cd1f0fda 0xdb406188ef0a52 0x113c4dd87eb192a) (w 0xdbc014808910e6 0x8dc5be8283050a 0xa2c34085c50f96 0x1fcc68f82910f42)) (q (w 0x348611c82848b8b 0x2d341e64d2391da 0x2bea692ca630b42 0x2bee205808900ca) (w 0x172c1bf837718a9 0x1fb42f28d071296 0xa5414885850ef2 0x2f622c2c5c51a3e))) (q (q (w 0x22443f45c595aa 0x341e0f185c498ab 0x33c268fc9ad0fe5 0x150439d4d278d26) (w 0x309e2058c269a53 0x34ae60d81e1050d 0x33c453eca7d0ab1 0x16b41ca89890d2a)) (q (w 0x29f653e83949a5b 0x1fd2697c4e10ab1 0x4dc34345858b0a 0x336e66d87f69a63) (w 0x1354699ca510fe9 0x21b418e88810cd6 0xddc6854d358b0a 0x2fee0ec8bfa9a6f))))))) (q (q (q (q (q (q (w 0x20c4674d398ad2 0xd640c3824f026e 0x29e415382fb0cf6 0x1de43f687dd12fa) (w 0x21b469dc31f06ee 0x18ec3bd81f1042e 0x1edc69a86271a6e 0x1edc66d87f3045a)) (q (w 0x1fd266dc759042e 0x18842af8217183e 0x34ea66dc7cb19b6 0x1edc1bb83950646) (w 0x1f2c3ac8627042e 0x85c4be4cdb99b6 0x1edc66d87f70552 0x13545284cdb8f96))) (q (q (w 0x15941ea85889a6b 0x17f43778cf10aba 0x29e433d867d0f62 0xddc3bc87ed0fba) (w 0x19ac33786270b46 0x21b418e831f1a6a 0x18242c287f10fea 0x178c34480349a77)) (q (w 0x34dc69d88a10ad2 0x1fcc1bb87b70b0a 0x1a7c3578cd48d13 0x1fb44be8a79048a) (w 0xc7c34fc3770ef2 0x1fdc154886d0646 0x1a2613486890f6e 0x19ec2d18b470ab9)))) (q (q (q (w 0x1fd42f28aad089e 0x22045a3c3770b0a 0x119a344c68910da 0x1854350862f0dc6) (w 0x86c099813b0c22 0x1b8e1bb897d06ae 0x1a263e58cdb0d11 0x336e1ab82fb0305)) (q (w 0x34de31289df08f9 0x2b7a69dc20103dd 0x2b7e0c2835900f2 0xa0269ec079050d) (w 0xc2403c8d3f838a 0x350e57386d09a83 0x1a1a6a2c0e50d0d 0x351e09981370106))) (q (q (w 0xc8c18f8b470d3d 0x9a43db83951102 0x1f2c344829f06ee 0xdf409683568d13) (w 0x2d1e2288c708d3f 0x61a638c3450ef5 0x1a1c0408d4981ca 0x336c5758133026e)) (q (w 0x29e26a5c395072e 0xc7c1ca4d4d8516 0xa4453c4d4b9a96 0x1fb43ee8d4a9a9f) (w 0xddc3d087b70ef2 0x1a2634487cb0eb2 0x162c2c783d70b6d 0x9e40c083088b6f))))) (q (q (q (q (w 0x34c60998d309aa3 0x1a326a9c5e50c05 0x37c6a24d559a62 0x355e2b2858a9a8b) (w 0x19f26acc4e50aad 0x8741aa4d5b8a5e 0x158c31686109abb 0x1a426afc6ed035e)) (q (w 0xb22040c08100f6 0xf6c2da4d618186 0x359665c87589ac7 0x359e297813b13f1) (w 0x2e326b4c86d0f95 0x1afc1584d6b8ad2 0x2b7c4be8cf10266 0x34b414582451312))) (q (q (w 0x1f741bb8a7d14f2 0x1f2c17b87790fda 0x18243fc832f0666 0x34b235fc7590d12) (w 0x35b61bb8a79051a 0xccc3bc87ed0fba 0x1f2c3fc86bf0f42 0x343467846bf9ad2)) (q (w 0x29e433d824f0d2a 0x1fb43ee83770f5a 0x1fdc3fc87cb0ef2 0xccc19786bf1872) (w 0x359a35fc7f91ad2 0x1dea61cc13b02aa 0x1772686c33b067e 0x2f62689c2851a26)))) (q (q (q (w 0x344c1168d0d1116 0x13aa5ecc58510ce 0x2f62686c6a30dce 0x19bc2d186010bc6) (w 0x1a242c2855d09aa 0x29e41458d69063a 0x1fd422787cb0d7e 0x168c456866e97b3)) (q (w 0x2f643f985e50c02 0x35a418e87f5089e 0xe5235fc6bf0b0a 0x33443fa4bd9863a) (w 0x359e1bb8bd89a27 0x344c3d04d698f96 0x1afe3e583770d7e 0xd641aa80ab0d71))) (q (q (w 0x27464e88a9c8d73 0x100c1dc844d0881 0x3352689c6df0da2 0x1acc3d88d6f854a) (w 0x4ec29e85391a26 0x1f7456f8995026e 0x1fdc1bb87790fda 0xa4c14585c30f42)) (q (w 0x32bc5ea8872932b 0x78c59c8b0d15aa 0x33f414589950fe2 0x1e8435f87cb1ad2) (w 0x26563ac87f50d12 0xd4c33d86310dc5 0x1fc42b08c1f15be 0x1de43f68d691a0e)))))) (q (q (q (q (q (w 0x1e843fb87cb06ee 0x1fcc2f286bf0d12 0x33f414a828b132a 0x158460f43538fea) (w 0xd4e1a987588d7f 0xd4c3fa8d4f0f95 0x2f6c1748bdc86a7 0x26562b086148dc7)) (q (w 0x163256fc0ed10e5 0x13e43374cfd838a 0x173a6b4c3410b72 0x6c6984d718ac2) (w 0x21c13c8185030e 0x16de37b85b69ae7 0xee42c44d758d2a 0x35e604388549aef))) (q (q (w 0xc626bdc1d51619 0xe226bec1c501a6 0xc9c39a4d7f8196 0xace4ec82b29b03) (w 0x4824ecc52f100d 0x211c13a4d838046 0x7141384d85872e 0x34c1b48319042e)) (q (w 0x6140c3836f024e 0x8d45374271872e 0x22fc6088cca94df 0x361e18e89f29823) (w 0x1c00581990635 0x1cd26c4cc4b001a 0x136c1938d8b9302 0x363e1b783969b1b)))) (q (q (q (w 0xa2c182829f06ce 0x136c6c58c1101d2 0x260439687351442 0xe3a510c4db1b1a) (w 0x36361b3836d04aa 0x156a4b9c973050d 0x26340418c5f133a 0x1e5c40c87e9117e)) (q (w 0x135c26c87c70a82 0x28843a587691302 0x136c4c0499d8316 0x362e26d8d8a9443) (w 0x4fe345869b027d 0x72403d80ab1322 0x61c0c187390e5e 0x3a44c08ccb060a))) (q (q (w 0x362e26d8d8b064e 0x136c6c589810e59 0x22fa6c8c34d1b17 0x1f1c3b48d93810e) (w 0x62c4ce80171b22 0x26440a6873c933b 0x75414c8c4b06da 0x8d40448289050a)) (q (w 0x22f44c087410e0a 0xa126cac4db1092 0xe0c11a808913fa 0x21246ca874b0e0e) (w 0x120c04c4d95917a 0x1c141b4805300b2 0x6dc01d88e3071e 0x34c0c34d978372))))) (q (q (q (w 0x34b26cdc3171b33 0x9c26cec3950666 0x90c6ce893b0722 0x366c1618c4b0e92) (w 0x5c45e8d97010e 0x1d04397873f0e72 0x367e09389609b2f 0xa2c138c08704e1)) (q (w 0x5c3968d9f1b2e 0x2bca6cbc4db1b2a 0x26046cb4da18d22 0x26043a54d9789b6) (w 0xa34574888c9b47 0x4044548395051e 0x15046ca801705ee 0x62c6cb874b0706))) (w 0x99d933a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(11,1425454),(15,62871522110316105037971596),(26,77380440032896890051510454),(51,102815746965565),(64,122406174417886809864421391),(89,8117414157133615882380),(159,1825580289944514897476308764278790),(167,102265051635847),(169,119859250954395),(170,98410317701146),(173,1115162498626862568999740453831568170053509146),(174,94011465785358),(199,80273610948643),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(231,8486502191785355919560),(232,10847144907794660253702),(233,10847144912192706764806),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981128999046),(251,891353100192596835057327996998),(261,7674629255567074508940),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(294,1116992766971658265),(312,6899911046507344027679),(318,100067437764751),(334,8120623152),(336,32439284441130),(343,14757656497436332810258),(344,11289920813158069854226),(345,2312358120432819174024336059219974),(356,837769598330101906),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(365,1157543315828293712),(368,2434171435411844410366175868420162),(425,14362820694),(453,12685099164),(454,517972787932479526),(457,3959881776),(466,6494033124652764741768),(469,127008962789590),(481,12027736550504451858438),(499,1153058407831904440),(508,9003105606939157643476),(513,12175328519691929477130),(527,1058448728716075162),(535,53199082463666751589662856),(556,2028466291749516060052333485178886),(558,284756435538809090376894529542),(563,12470404365078758055954),(564,282280555275775397087943393298),(565,12470512453668838203410),(577,1712216),(582,8120918041),(592,121508719665298),(595,8929070911221921120426),(604,73450729886136926427553966),(633,1026940026482163865),(649,252231819058208793),(677,14832844956),(678,56630755123222),(689,194620672491619),(690,194621209395299),(691,16242262243),(693,15705358563),(694,16242229475),(695,136355885326525),(706,17248731222),(707,963869288183488598),(725,8670987639222433071242),(726,991285),(729,13282160193960348811304),(730,13282196222757367775272),(731,123314861323729655803740198),(735,128108541313192),(736,136355079848104),(738,828762948562706598),(744,14942313105852063088706),(745,8966176068551625236614),(746,133606435250206),(751,102265051283483),(760,13429734148749316948012),(762,15906717868),(763,15906472108),(793,299616854756740847033538379810),(794,299616854350871959857212489762),(795,13724918087124272185396),(800,134706416484532),(801,136355885252788),(810,8191327264454119915534),(824,1044962122311344342),(835,14351864145614343323654),(836,117660227911766),(837,14647012050793696149510),(838,14315123789751604543522),(839,2312442300355490579888528234397714),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(846,277328793864097632646026559522),(847,32438948716573),(848,14794739135668052885538),(849,14499591248083033849922),(850,3187043),(851,846779546028261515),(853,3350823),(854,3186987),(857,3350827),(859,9445777919612445196318),(860,2312442300960211771139970346336296),(861,463924643125338182),(863,517976086736068650),(865,3350841),(866,80273610948675),(867,9003105544809300516938),(868,3187015),(869,14647165200672710262850),(870,3219821),(871,19276077838659857932388564159901007938),(872,15052993570294320398402),(873,3219787),(874,2434149150677748454006948261855266),(876,1777756),(877,80273610948709),(880,3187027),(881,633900564675645796360870322343),(884,80273610948638),(885,1035908187906162790),(893,8929034874177625145458),(894,7584153677),(895,80273610948720),(896,297140974714950986839901093940),(898,702641815480746012),(899,1116972981198831736),(900,3357699279667662995487),(904,684627416971264024),(905,1121530463204868153),(920,9445777902013883539486),(935,136353804386393),(949,1121523865060548665),(950,1121523315976626377),(952,819735405792378934),(954,837749804301860922),(955,837771247530205330),(957,963869287847886934),(959,981864992377716826),(962,1026919683100868776),(964,3959881757),(966,16617155289764583561958767352223170594),(968,2454431560583041301546289728946210),(970,70729097265498520043225259),(972,1035943925054292115),(974,123615875086320927760424974),(975,1103484725191131290),(978,134702725243034),(979,5839167568),(980,68916963058801972490772634),(981,63228495716405),(982,66528171753532),(984,15089945614031377539106),(1029,1035926881885814886),(1040,8929260079443331440723),(1047,7583907910),(1048,136349643309145),(1049,50031738740758),(1050,102816283074587),(1051,1094503917638443206),(1052,544999334170386520),(1053,100617260703894),(1054,100615380738099),(1055,9187528014429429596364),(1056,584376615431939793531317059724),(1057,1058448728514674830),(1058,463901001410535466),(1059,102814672461867),(1060,828762948495417479),(1061,7583760431),(1062,119857237327965),(1063,85769423659067),(1064,828762948696744083),(1065,8523395679932774555783),(1066,50031738740750),(1067,8120885328),(1068,4464621021529240969264),(1069,66528037437488),(1070,1044962120431952007),(1071,1094477525801844870),(1072,66524144877606),(1073,136355885252793),(1074,119854083170394),(1075,1062978716488294539),(1076,30238650343438),(1077,7674638253419138211976),(1078,483384),(1079,1044962122311065775),(1080,9445854489604284416153),(1081,963850593868234838),(1082,999917878962176135),(1083,707150362641645626),(1084,2028448957264014187371642338213922),(1085,1040432131049119914),(1086,1094495120471548102),(1087,792729753295634571),(1088,1117010367546572857),(1089,1040432131183337622),(1090,136345415245854),(1091,1117010367546597430),(1092,9445854496201354182809),(1093,77380440028378443594170535),(1094,614054529363309102598229131288),(1095,14315123807345938333762),(1096,133606032556210),(1097,16309330098),(1098,846779546229497995),(1099,103366643826827),(1100,8191340775807120490643),(1101,824241204979908742),(1102,1062978718233223343),(1103,75264598406563314047271062),(1104,1094504467595583658),(1105,1040432131049119886),(1106,1044962120432017583),(1107,1040432130981970062),(1108,393245),(1109,842269348726947979),(1110,1777744),(1111,1053905541636317214),(1112,1089999759597133854),(1113,116560246309013),(1114,66196252509633430609363084),(1115,16309330130),(1116,1035930179346415643),(1117,140754200338616),(1118,842274297670213779),(1119,47832447049742),(1120,129206173802669),(1121,15906513068),(1122,481935191867514909),(1123,792727553399939208),(1124,136351858475181),(1125,102816753819802),(1126,2028448957264014187361744988487686),(1127,2028404384168011861222355525255174),(1128,2170465435547780508135207559380998),(1129,66528238559257),(1130,136347294523422),(1131,8486502191235264479324),(1132,1103483076057931942),(1133,1117021357562339383),(1134,8633913992245169733770),(1135,121510196510876),(1136,136349642858551),(1137,100616656593031),(1138,8670987639772255961227),(1139,463901001343385614),(1140,463924642386993199),(1141,129207784136843),(1142,129207784038539),(1143,8191345281055680061587),(1144,103915594293390),(1145,517946946456313882),(1146,96218610188430),(1147,12027736550504988753992),(1148,3187019),(1149,7416487435123968778406),(1150,62129588371516),(1151,1094495120404332698),(1152,62129588273200),(1153,999917328870465671),(1154,1026942225639637192),(1155,136351858401432),(1156,633900564675645796363018076360),(1157,833265998635532440),(1158,77380440032889742756085960),(1159,69519986937908557633470598),(1160,8486326530506415587462),(1161,16616688732438838669006218255830958086),(1162,8633918497494601515146),(1163,9445854495102983667924),(1164,1049464071731683532),(1165,1094477526070509718),(1166,1094477526070542490),(1167,119311374540934),(1168,8966117539351138853014),(1169,1121521666105114777),(1170,133605831188693),(1171,8966135555399117086874),(1172,1153058410180837545),(1173,995408229403050120),(1174,7527172398765525008520),(1175,10402127894),(1176,999919527894032538),(1177,824256049930616982),(1178,1094498968359362743),(1179,124807925784691),(1180,828762948898046099),(1181,66528171720760),(1182,6107578442),(1183,517964540790104090),(1184,247615514018863101733507317766),(1185,1099011915513651410),(1186,8634076146574324023500),(1187,458781),(1188,7583907854),(1189,62129588420682),(1190,109412682498185),(1191,414381198463688735),(1192,128108541313191),(1193,481935743770681373),(1194,58830449500202),(1195,69823878608786598065922194),(1196,134702725243050),(1197,32437673631766),(1198,68916704768357243251392650),(1199,6107512858),(1200,3154370586),(1201,851278747542053002),(1202,1099011914909311159),(1203,7852228661),(1204,7248248885),(1205,8966167083895043580058),(1206,62129655570505),(1207,925788),(1208,2434178864865468816020628893401122),(1209,792729752824963094),(1210,7584186472),(1211,1117026313418997970),(1212,19940732411275647949374167847103168578),(1213,7785513051),(1214,3959832618),(1215,3691380761),(1216,720925),(1217,8966176086144348250251),(1218,396364600662482975),(1219,101167352135815),(1220,991305),(1221,1058470169796755595),(1222,47832447049754),(1223,950360688727310483),(1224,745560),(1225,8120926233),(1226,517972787932577842),(1227,9482747978299311702166),(1228,1810520),(1229,986403780672307288),(1230,9150427334856131420247),(1231,69521204589670402100478086),(1232,7584055384),(1233,925787),(1234,66528037625944),(1235,56630755123282),(1236,1777755),(1237,9445854489055267061929),(1238,7584178224),(1239,14160715850),(1240,7584186416),(1241,972895731106103367),(1242,2031838),(1243,74962440756647601322213550),(1244,8486331036855090659496),(1245,745552),(1246,936841642433953932),(1247,15637291116),(1248,1044962122311319752),(1249,5192913426124863505728079415009431),(1250,1121523315976364201),(1251,1121529913046130869),(1252,8191340772507713495179),(1253,1062978719844090060),(1254,7674566194725722882183),(1255,1810545),(1256,140754199216188),(1257,1121529911972389045),(1258,1121529911972421813),(1259,1053958323832209555),(1260,136354072559709),(1261,62129319895114),(1262,111608014364759),(1263,133605831123122),(1264,391843957598208031),(1265,19109802629869004883880629267339690015),(1266,123615875086320927760302090),(1267,1842027227269890082),(1268,2028456387322249135360833805762570),(1269,58829979246621),(1270,119861331779735),(1271,1121529913046376658),(1272,9150679551831715512498),(1273,1450040),(1274,12507189738243388162054),(1275,810743601982406702),(1276,8965919311140156309530),(1277,145657470096019569166547312004427082432546),(1278,1450044),(1279,8523395679382683443335),(1280,119311374540951),(1281,58830046847058),(1282,7785381917),(1283,129207784677578),(1284,83571004612638),(1285,1121529913046393045),(1286,792729753094414482),(1287,134704335896755),(1288,2028384577127457100133599765872650),(1289,2271889873848535090615370251567138),(1290,999917878961684551),(1291,17181663447),(1292,655437),(1293,63779258589244),(1294,279807395206457740615961870370),(1295,62129588469840),(1296,8120885277),(1297,999917878961135639),(1298,9445854480806110265404),(1299,999917328870269063),(1300,842273746773524627),(1301,58830449516621),(1302,66528171884636),(1303,614088083364364594922122797256),(1304,63779258589276),(1305,13429752164797094002764),(1306,1103485275349622938),(1307,77380439974334700256157849),(1308,936840542452547719),(1309,74962366992199753001500882),(1310,48384350699527),(1311,1094504467595583690),(1312,8191327264457341984921),(1313,1040432681274646678),(1314,6241755206),(1315,123615616849935886723506194),(1316,102158438020457321854566470),(1317,2312449737668461176812097617018914),(1318,636374631107183155799016226963),(1319,851282596369686674),(1320,925784),(1321,102158511920029105136517204),(1322,9445854495651665469621),(1323,544998784414605404),(1324,8966104026352293486731),(1325,12175328519692197920838),(1326,8670969634721742938251),(1327,534854176828931903333271257224),(1328,1094498968963268755),(1329,127008761258150),(1330,842273747780214938),(1331,8966180598543021744346),(1332,8523395679932774531207),(1333,1089975025887764626),(1334,8929066404872709161106),(1335,846779546028187787),(1336,1058449279075721355),(1337,63475173277808086433841299),(1338,101167351947411),(1339,66528037265449),(1340,483376),(1341,8597119597583875031180),(1342,8120926268),(1343,1094477525197996179),(1344,837755299846488091),(1345,70730351792736861997449354),(1346,1094477526137757862),(1347,1099011913835520147),(1348,1026942225773822109),(1349,2150183021712667094620374800023562),(1350,2150183033198864495656684560629826),(1351,1089990971155439762),(1352,134706416558269),(1353,655389),(1354,8560329705972183711912),(1355,8929061901822569136274),(1356,9187519002281500024982),(1357,1153058406153027613),(1358,1153058410179821628),(1359,1515568),(1360,517961790601289747),(1361,1121521666105204940),(1362,85215842394137),(1363,9445854489604351516841),(1364,8191327264457341853834),(1365,129758144053347),(1366,7584178280),(1367,40686628233247),(1368,8560329705974935527639),(1369,8966176069101918019757),(1370,30238650351641),(1371,9445854496201421283481),(1372,14831943740),(1373,5839126553),(1374,1094478076094898330),(1375,9445854489604351402137),(1376,9445854489054595588249),(1377,819754099772031030),(1378,66528037503032),(1379,517963990832963606),(1380,517963990832963654),(1381,8965964399367460831366),(1382,9445854495102983405748),(1383,77380440023883642274513076),(1384,9445854489602539585717),(1385,94015492808802),(1386,96768768655499),(1387,116009685147786),(1388,2150183023526277184971203076702218),(1389,846779546028163211),(1390,1094503917571096746),(1391,64684283546847403920375894),(1392,1116992769119141913),(1393,299615645683329272013247643682),(1394,8120664089),(1395,123615100291544634567647238),(1396,753717),(1397,14315123789751940145186),(1398,122407096840658888262115334),(1399,4026966041),(1400,3959857177),(1401,14905419600110645796898),(1402,102816485294234),(1403,133605831155925),(1404,96768768655495),(1405,8670956099179688181899),(1406,1058449279075868826),(1407,1094503917571219669),(1408,999920078253801619),(1409,1044962122311000233),(1410,8670987648019666911370),(1411,1058470171877130378),(1412,1094478076094660755),(1413,8597119583838906024076),(1414,8929061902373466046630),(1415,601707171482019217629267410998),(1416,1121529913046163637),(1417,1040428282691272873),(1418,103366643761299),(1419,50029859676174),(1420,77682671357171415649665174),(1421,129208119345182),(1422,91812442529806),(1423,69823878784448976383066262),(1424,103915862720668),(1425,103915862761628),(1426,98416425255046),(1427,8966135548799832473746),(1428,63778855551021),(1429,8486502191235264069766),(1430,69521425968616430548181126),(1431,1094498968963571890),(1432,1094498968963571893),(1433,16616688737389691836617105506075492358),(1434,73450582456316567458594962),(1435,8929066404873044705419),(1436,1040432681274695830),(1437,788210208669253766),(1438,8523413684433464967302),(1439,15906611372),(1440,8523422700980582056135),(1441,140752857792632),(1442,11031603344631304355874),(1443,2292159898610926742703633380810786),(1444,75264635318065311360942248),(1445,1058470169796755610),(1446,127008760782983),(1447,66528171851832),(1448,8523395679932774949014),(1449,4908892835657731691631724427624587),(1450,8597079050343285055622),(1451,522480785875066930),(1452,56630687907854),(1453,129207784546474),(1454,1035889492785446926),(1455,1785944),(1456,7584153648),(1457,56630687957006),(1458,3154370582),(1459,544750745672146685826732032140),(1460,43985163116575),(1461,10469900376),(1462,100062806736950),(1463,504450990779850802),(1464,936845488912662543),(1465,163425616307353245215308726278),(1466,837768498281513018),(1467,8412526042313250930856),(1468,98967590600734),(1469,62129588363278),(1470,846779546095444138),(1471,846779546095444141),(1472,128104850071694),(1473,788225053955416210),(1474,824256600088977543),(1475,9150679559526753444023),(1476,102816283992218),(1477,136351858450599),(1478,1040455773099180166),(1479,1094503917571063974),(1480,1094503917638443174),(1481,102816753819818),(1482,101716571013289),(1483,127008760971335),(1484,6862977020473640075402),(1485,842269349196808334),(1486,1116978479696125980),(1487,1117012564556595289),(1488,833266548525547670),(1489,7584178249),(1490,58829979648070),(1491,58829979648014),(1492,73450730043779953600913542),(1493,8634076146023963771018),(1494,968374537145409671),(1495,14631010397),(1496,8486321992267675230262),(1497,8966104026349072146571),(1498,6789163015433339715732),(1499,96768768688267),(1500,102816149790859),(1501,833262699832221838),(1502,8670987648018593210506),(1503,1058470170803527855),(1504,1058448729185837225),(1505,1099011912359174291),(1506,128650444644382),(1507,67103352950441142543122578),(1508,1040455770549117063),(1509,96768768680071),(1510,6899893028269067485214),(1511,96217066496030),(1512,792729753094504583),(1513,15906709713),(1514,96768768532615),(1515,9445777918512933830745),(1516,1515580),(1517,9445854496202360815783),(1518,633900564675645796360870330535),(1519,19276098118592977042564909442877825058),(1520,8670969634721742692491),(1521,6936818041062713122950),(1522,134702725259445),(1523,130303873360038),(1524,70729023428980979902275750),(1525,1053944579802652841),(1526,8228225256203448934566),(1527,58830046847002),(1528,8191345281055680061597),(1529,14630494238),(1530,1094503917571219657),(1531,999914576467411037),(1532,12214476854),(1533,1121523315976298665),(1534,918845935957803149),(1535,9187582055974079889589),(1536,8597119583839509921932),(1537,65288783476248604570755208),(1538,75263159357832243644145800),(1539,1117026313418735794),(1540,73146875099735434166681735),(1541,999919524135018579),(1542,517972787999858726),(1543,57181517570086),(1544,6494042091713066360863),(1545,119860794843274),(1546,851281496925184150),(1547,129207986045146),(1548,15772459226),(1549,101167351849095),(1550,77380440032864450968412310),(1551,62129588420650),(1552,792729752087707787),(1553,1117019716348870822),(1554,73448995856160252102828170),(1555,9482684926257677164683),(1556,824254950284607626),(1557,77380439978821255440015510),(1558,129207784276138),(1559,9150639029324163661929),(1560,564555066033151200969620537478),(1561,1116991675178483832),(1562,70730536269184798213693594),(1563,58829979664410),(1564,1094424741257109535),(1565,1058449279075877039),(1566,981870491076845706),(1567,1049431082355728518),(1568,6567734527056520831059),(1569,846779546229465235),(1570,968375087236792473),(1571,522480785270988887),(1572,124806650757288),(1573,8412557571359201657000),(1574,68915413320611904489603206),(1575,134706416476340),(1576,133049028092016),(1577,1117012564825276509),(1578,96768768712843),(1579,7859263338288086687922),(1580,544999334170386488),(1581,1099011914909573335),(1582,8966117539351138852999),(1583,123615100178952994481725446),(1584,1012654900665982928595003260938),(1585,8191345281055143190685),(1586,8670969634171383144587),(1587,68915671624569631903293594),(1588,96218677297287),(1589,1094478076094898346),(1590,1094477526137757831),(1591,68915671629080378624761991),(1592,75263528310739112467570774),(1593,85222285762590),(1594,68916963067816319242567830),(1595,96218878656654),(1596,1044962121572728967),(1597,8634121186418619629703),(1598,65288783485251954930679943),(1599,96218677297291),(1600,1103498469489172659),(1601,842270998598623371),(1602,824254950485901447),(1603,851276548451647627),(1604,968374535332282392),(1605,129207784317098),(1606,999919527893614667),(1607,968375087236792467),(1608,1040432681274720431),(1609,69823878640316744065187990),(1610,8080516174183870578843),(1611,133606165790750),(1612,127001244287006),(1613,517946396499173398),(1614,8375664084311025746090),(1615,1121521114201645228),(1616,1094495120404078731),(1617,810742502202212376),(1618,1053941280395296874),(1619,824254950418882710),(1620,846779546028318867),(1621,8412526040113959207050),(1622,9150679534237381918888),(1623,828762948898177171),(1624,981870484633411611),(1625,981870484633411598),(1626,481935743770910751),(1627,569507430690109531080629567622),(1628,963870386016215063),(1629,837753101695549498),(1630,70729023428980979902242951),(1631,85768014356507),(1632,6862891406993494630427),(1633,69518842685763405895426071),(1634,8633895931661399801870),(1635,8966144560948835467414),(1636,463918595341410335),(1637,391843957598109727),(1638,67103352950441142341681286),(1639,9482720952853525373111),(1640,7583793199),(1641,4026982425),(1642,90068884541281916531621932),(1643,15906209933),(1644,968367938397724810),(1645,2213875032562933686298),(1646,140754200338648),(1647,101716705263788),(1648,837769598330101899),(1649,1099011913835569335),(1650,8191327264458147258515),(1651,9482720949007181078678),(1652,792729753027199111),(1653,129207784276011),(1654,1824012830908153922),(1655,1058470171944239243),(1656,1837523629790265410),(1657,129207784399023),(1658,8965959891371263647910),(1659,2434178864865948503446680240529442),(1660,1094498968963342483),(1661,90068884532268669761585190),(1662,91816201084998),(1663,1040432681274515591),(1664,73147908243494456064647314),(1665,963865985352908849),(1666,6863017558368784269427),(1667,1040432681274704047),(1668,846779546430816403),(1669,1117010367546572860),(1670,2434136767347830231678982132613144),(1671,846779546430840979),(1672,9150625516330419536014),(1673,8275485592711739642850351350562826),(1674,64684431138816591129526358),(1675,282280555275775397087943393307),(1676,846779546229514387),(1677,99740291233323433438314569),(1678,8966117539901095764115),(1679,1053959968132874288),(1680,1058442681200525451),(1681,1058470169058599051),(1682,1040455773099180175),(1683,247616118039010497990624362502),(1684,117658213916758),(1685,828762948562706567),(1686,36573695689427838153588770),(1687,8120926293),(1688,117570471193471488694116358),(1689,14362017878),(1690,1777777),(1691,8966135553199758000274),(1692,9187573052624927580329),(1693,1035927981732978822),(1694,96768768655375),(1695,792729753094307879),(1696,53199193189111658608508943),(1697,16617053857906804222980013733877866502),(1698,117570471175457090184601610),(1699,117570471193471488694116367),(1700,30238650253319),(1701,247607957346974727824092708895),(1702,1450043),(1703,7583785007),(1704,16624574905800796888358939),(1705,62129588469808),(1706,16616688732437931716369072554770653190),(1707,13060808272824979218470),(1708,66526628151369),(1709,7785373756),(1710,481918149437308975),(1711,67128468243458542767206983551720685602),(1712,950361788171845811),(1713,13282196222757367849000),(1714,963870386016665623),(1715,1515579),(1716,9445854489053589069977),(1717,8966176092743229816966),(1718,36573695689427288599101474),(1719,737847023942380556471868178476),(1720,517972787932512298),(1721,117570471193478636257951775),(1722,19940691821695221934719340174572306466),(1723,57181517660233),(1724,50031738871839),(1725,73146875104243433854066857),(1726,101167350997015),(1727,6973707023961438757013),(1728,819740902209036316),(1729,65288783413194361027068039),(1730,842257795935232014),(1731,1515697),(1732,68915671624575129729958038),(1733,6715317470898439012399),(1734,842272098311438490),(1735,1548336),(1736,6899902024469581586479),(1737,47832447180831),(1739,614074783556841663892982538327),(1740,10133692430),(1741,828762948695744526),(1742,4464562462088359149602),(1743,10402258975),(1744,2028404384168196360188290012364806),(1745,136349911810136)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2560127,get4 s2560127 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2560127 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd43998d871821 0x2604396834d1b16 0x1d22399c31d09b6 0x26046c682c31276) (w 0x1f42268d269823 0x39c07085590aba 0x30440938183030a 0x1cbc39687330672)) (q (w 0xc744c087390e7e 0x251c3a5473389b6 0x2674399c31d0e66 0x1a044e8499d8316) (w 0xe6c1cf84b493a3 0x349e14380169823 0xa2c03c81c504de 0x65405582b284df))) (q (q (w 0x14bc49f87669b17 0x524374875b18da 0x365645e8127028a 0x1cd26d2c56916b5) (w 0x369e0c1854101d2 0x60a2f9c5f30bb9 0xc7c5794da981a6 0x36b61c189d09b57)) (q (w 0x369e6d3898d0e6a 0x23a26d7c2910f85 0x49c6d348e9877a 0x27426d3c18b133a) (w 0x36ce1c18db18a82 0x26746d38db58e5a 0x36ac1cb4da78316 0x23c400b8081072a)))) (q (q (q (w 0xdbc1c788bf00f2 0x1cbc39f873906d2 0x36de11a87049b57 0x1a1c0408011002e) (w 0x1cfc39c868d035e 0xe041bf8db98e5e 0x1e144e881f1117e 0x36e26ddc6811176)) (q (w 0xc140c38323063e 0xb1c6d58dbb0486 0x36ae074829f057a 0x18ec6dcc6d90cd5) (w 0x4d46d54dbb8d02 0x36ec6c6873d0272 0x36f618f868c9b57 0x26345d78dad1b55))) (q (q (w 0xa7c3cf8d8c9b57 0x135433586270c26 0x1d2439e845f158e 0x36ac0748dad0d02) (w 0xa6c6744ac7975e 0x2e6c11a87850e0a 0x22fc03c8087002e 0x1a0445d836f06d2)) (q (w 0x36fe5cd80169b57 0xb1c6d68dab13a1 0x4fa6d5cdbb1b1a 0x61c6ddc07d0106) (w 0xd346c682cd0142 0x3706397873901d2 0x370e34082e91b71 0xd9c1b782f11539))))) (q (q (q (q (w 0x26343408dc11b86 0x2a7627f8dab1b5a 0xa6c11a8ce90e09 0x2e6c1c7878506d2) (w 0x22fc03c8087002e 0x12c2674cd8d058e 0x2754335845709aa 0x1a0445d8ce90c76)) (q (w 0x16843a14ce981d2 0xed41de855f038a 0xaac55086150612 0x60c0c38dbb015a) (w 0x3a41a68ce90e92 0x33a6397873909fe 0x33a2634c23718d1 0x369c5638a9d0a82))) (q (q (w 0x2bca54ec99d0316 0x1cd2563c39715d2 0x267454e8ce99b66 0xa7c4f04a9d8316) (w 0x36ac4a387349b57 0x2a7418e83431b1a 0x2a766d3818b133a 0x26746d3cdad0e59)) (q (w 0x1cb26d5ca9d0316 0x2a746d58dad8a82 0x13642594a9d8316 0x78c3714dab876e) (w 0x5a6e0c6811176 0x22f4382884912c2 0x12942a9814d1b66 0x36d66da81270682)))) (q (q (q (w 0x36de45e88491b6d 0x363418b811114a9 0x370e1a086810586 0x128c0ce803718f9) (w 0x22f4340866b1902 0x4443354c7d8682 0x36341b3831705e2 0x9e2088c3410d02)) (q (w 0x1cb404381871afa 0xda410b8db7002e 0xa226bec36f0706 0x1c1404482351b82) (w 0x36de1a088bd1092 0x4fc0e2804904f1 0x34c07380e10632 0x5c0438187030a))) (q (q (w 0x36b439c872f1b6e 0x154c27f89d10a82 0xd041a684a51afa 0x2a746da81111b86) (w 0x17ca088c99d0316 0x12ac22245f38462 0x167a4cec55d030e 0x2d9400b4a9d8b76)) (q (w 0x5bc0b083669afb 0x36de24f8c809b6b 0x19a424c83ed09f5 0x16f41d94dc18cd6) (w 0x37161148c769b87 0x29ee34083e714f5 0x1d4a6e3ca510f85 0x22c0ce4dc9810e)))))) (q (q (q (q (q (w 0x238412687149b97 0x23863be813e849b 0x129465c80dd0e19 0x9e414781d29b9b) (w 0x12c0248cc904ea 0x614368813f0d56 0x157429c853d089a 0x21c07380e10ab2)) (q (w 0x36c5b241d396ca 0xa6c0ea82868d57 0x75449982869993 0x32ae0058caa9b9f) (w 0x4826e8c68119b9 0x14226e9c03b068a 0x2c0a84dd58952 0x72c13b4dd7801a))) (q (q (w 0x376e0ef8a629bb3 0x377619e83391b11 0x37562ac8dd50305 0x12c26eecddd062d) (w 0x140e2ac81830a06 0xd9240bc8b7102d 0x168c39847958f2a 0x26c614889b08e63)) (q (w 0xc526efc40b0bb9 0x1c0058de18332 0x366e0438d9a9bc7 0x25bc6f2c8a90e8d) (w 0x37a61fd895e9bcf 0x1d1c6f5c087162d 0x37b64b788030eca 0x5a6f7c4a31165)))) (q (q (q (w 0x62c5d7818b1bda 0x37ce4b787f49be3 0x37ca6fac2910fe9 0x37c42a8873b0a82) (w 0x1cea088c1110316 0xe0c3a34df1928e 0x37e61ca884b1bef 0x37ee3a3812f1005)) (q (w 0xdb251ac3851469 0x37b26fec7851956 0x1a0454d4ded975e 0xd0c6384a9b8706) (w 0x37b42a8873b1536 0x31c64408df09537 0x14ee29f853b0da1 0xe7c3ef8a030fc5))) (q (q (w 0x64c0c882788a7f 0x37fe19383949bdb 0x28dc0668d8303d9 0x3d418c820709ea) (w 0x28de1a0868110e2 0x133a6c1cdb30e75 0xc62700c5950902 0x150453e4b1d963a)) (q (w 0x1742701c7f90706 0xe0c3d64e058896 0x38266258ddc9c0f 0x1cda6eac13b1ba9) (w 0x36b44e84db39b66 0x383609681849c17 0x2c760c380d31639 0x15742ac844d0a75))))) (q (q (q (q (w 0x62c6d94e0f8f3a 0x350c0c24db38222 0x14e429e80e7089a 0xddc4e88187133a) (w 0x1ce439f872f1a87 0x38460438185025a 0x4441a980170316 0xddc7054e139b66)) (q (w 0x36ce6d98e130316 0x21c0c58e0f0e6d 0x1dcc3e487cf09b6 0x2baa705c3530fb6) (w 0xcbc707c1851a62 0x384e5b2839501ce 0x61470ac35104e9 0x38661cb80871c2f))) (q (q (w 0x384a70dce0d0e95 0x4b439c873f0e5e 0x15d43264e1d830a 0x387470d4e1f8af2) (w 0x62c70c8377010e 0x4441a980171c16 0x29e43aa4e0b9b66 0x35b270cc1111c16)) (q (w 0x1da43a687570eba 0x5c3aa8e19051e 0x36ce7058db30222 0x37ae3e68deb0e6d) (w 0x37ac2a880871965 0x36cc2a88111002e 0x14c46d34deb8316 0x369e2a8875b0e5a)))) (q (q (q (w 0x382e3b48dff0ea5 0xe5418e81551889 0x32fc1ba8da71c16 0x1d543ad818b0e5a) (w 0x36cc2a881111bd6 0x1fac07487b88223 0x36ce09a88cc9b4f 0x19e26f5c21704f1)) (q (w 0x28d433546cf8d9e 0x19ac21989229c33 0x1a0451a817902ea 0x28d60658343070a) (w 0x14b42ad84150a15 0x2bcc57681849c37 0x14bc53e829d06fe 0x388611783689c3b))) (q (q (w 0x54268ac1451a29 0x176a711c003000a 0x12744594e258462 0x3c44c381230236) (w 0x94c04a4e27806e 0x27a714cc6700de 0x38a40034e2b8892 0x299401b88e31836)) (q (w 0xda412b81749c53 0xe1c7104e2d870e 0x36bc0ae83689c5f 0xdbc6d7839682bb) (w 0x52404388bf02ba 0x5746fa8d8482bb 0x5760a48017010e 0xe62718cd931585))))))) (q (q (q (q (q (q (w 0x5742a94df59bea 0x38ce1b7839482bb 0x31f404681170129 0x1bc7168e2f04a6) (w 0x2d0c7148c671896 0x31f634083410c8a 0xa2c14888c70dfd 0xd0445e836904e2)) (q (w 0x340429242718076 0x16c1f38a8916ce 0x6c40328095013e 0x29941b783970516) (w 0x38a46cd82c3117a 0xd043228b430292 0x9c401d81b70d02 0x2d0c6cd8e2918fa))) (q (q (w 0x5c34086450682 0x136c49d42718292 0x31f64f38cf096cf 0x6ca680c0871639) (w 0x206c6198e291c5e 0x74a71ac8bd14ca 0x38a4362818f0db6 0x5641a681bf1c5e)) (q (w 0x312a71bc8bd05ee 0x34041488e371026 0x38d671a84db1b36 0x38de04f84491339) (w 0x21c0378e2d022a 0x2d9c37d4115802e 0xa2c18e81151866 0xd9c1cc82c30582)))) (q (q (q (w 0x52471a831d14ca 0xc74719801709fe 0x52427f80171c6a 0x1b6c26d81d2822b) (w 0x231c38386c5031e 0xbdc1a68d010516 0x38da37dc15906d2 0x34063838b6780ca)) (q (w 0x1b140c786db1b39 0xa2c0438d0116ce 0x1bec1b78397051a 0xec19e88e3117a) (w 0x52427f8017022a 0x231c0338d2c822b 0xec58e828b051a 0x21cc717800b03e2))) (q (q (w 0x299404388bd1c52 0x1de43f787ed0fba 0x19c18e8df480cf 0x57413881150ff2) (w 0x154c00b81110292 0x5c6c98ce880cf 0x35140c3411580ce 0xc7c34689610256)) (q (w 0x2a6c1218df10646 0x1fb43bc87b70e76 0x5c04381150fba 0xba43c2411580ce) (w 0x5766c980168257 0x5c0ae8d910f8d 0x454638811500ce 0x49c0c2411580ce))))) (q (q (q (q (w 0x8345678aa682bb 0x8bc005803b118e 0x63e34083411176 0xdbc6688db10e8d) (w 0x22f40ce818f06d2 0x5746cd82b50586 0x4441a080871c4e 0x9c608a8067002e)) (q (w 0x2b1a362cd9f002d 0x136426b899d1c0a 0x1d2c6d185410706 0x365c3f488190f2e) (w 0x4541388017010e 0x19c138873300ce 0x1cec6c18e02822b 0x55a033c067022a))) (q (q (w 0x19aa08ac003000a 0x3014491803d17fe 0x9c07f42718d02 0x1ef236dc123012e) (w 0x22fc6d746fb9b26 0x1bc0bd836f072e 0xf41f386da8e67 0x1a042a38a891246)) (q (w 0x1b6e03785530e66 0x96c5448a7b0cdd 0x22d40ba81771246 0x1400480c9011a) (w 0x1bc2a986810db6 0x1bc719817a8db7 0x1f946a14733863a 0x29ee3eb88110f1e)))) (q (q (q (w 0x1ccc54dc52912de 0x5c37d80870db6 0x5ec6bf81768db7 0x2b1e14886068e67) (w 0x168c53d8acf889e 0x1ccc03889230cde 0x21c54d80870d02 0xd0c1a28e309537)) (q (w 0x1bec36286db1536 0x19c1a980170222 0x1b6e05f88508d8b 0x35a42de87851371) (w 0x1bee34083411176 0xecc066849f02f1 0xe24337866b0df6 0xd0445d82711246))) (q (q (w 0x3340bb42718d02 0x32c08d46fb8a8a 0x3c44718037000e 0x2a6e3c28de290a3) (w 0xecc01e8d990245 0x1a041a088bb1246 0x29ea5b3c017010e 0x151c0bd836f19a2)) (q (w 0x21c0ae86fb16ce 0x378237dc06f002e 0x51c0a18a7b833a 0x1c42a3873296cf) (w 0x1bec4288b6704e2 0x154c34083411176 0x19c1a981110d8a 0xe0c66887d684e3)))))) (q (q (q (q (q (w 0x5c70880170e6e 0x9c6033835304e2 0x1f1a362cd930f65 0x1eec3b787b51ada) (w 0x1b1453c828f1b26 0x33c2362c353002e 0x26040e946fb95ce 0x1f243e784db05ee)) (q (w 0x74e27f87db0ee6 0x22340c286fb15d1 0x26741ca80e7089a 0x1e5c40c87e916ca) (w 0xbdc0808377010e 0x29e400b828f051a 0x111a37dc01703a6 0x64c709839b073a))) (q (q (w 0xc5c70f829f06aa 0x2d941ca80d3063a 0x29e41bb808709b6 0x1b142a981d30df6) (w 0x5c033835304e2 0x6140938d8480cf 0x5c138c08703a7 0x72c1e983c28d8b)) (q (w 0x12c13c84470886 0xda447086d7042e 0x12941b7838313ce 0x1f7c3be87fb069a) (w 0x238237dc1270aa2 0xbf42a08d510092 0x1bec1ca89d105f6 0x61c06f80e5030a)))) (q (q (q (w 0x15443ef8087069a 0x5c03385510f72 0x20443f28da08e67 0x64400d88518522) (w 0x4d41b4821704f2 0xdfc0c281270272 0x14bc0c389d106de 0x1414221488d810e)) (q (w 0x223439948e18ab6 0x1cce00b86c5051e 0xb0c2518e0103d9 0x48c08f82070046) (w 0xc5c45e88710cd6 0x1ccc07a83410632 0x1544088868109ea 0xa44416473380ce))) (q (q (w 0x9c6399801704e2 0x37c07286fb0309 0x5c043839516ca 0xa7414785510f72) (w 0x5c2a887b9064e 0x214237dc06704e2 0xe7c70e47338b5a 0x13842bc8941127a)) (q (w 0x214604386530c9e 0x16cc37887e51a89 0x9e46f681cb10a2 0x49c09c8369042e) (w 0x37c07281851312 0xe441b7808716ca 0x1bec3628291051e 0xda2428c271002e))))) (q (q (q (q (w 0x49c576801b1bd6 0xdfc5798185030e 0x1dbc3dd836f010e 0x1bec36288510f6a) (w 0x14bc53e46c5802e 0x9c437d86c510a3 0x1a641bf86a08d8b 0x85c13c801b01d6)) (q (w 0x61409380a506d2 0x74c5b2828d051e 0xdbc17b80870202 0x1cca075c77d0ff6) (w 0xda410b82790036 0x6140938139026a 0x3ac0e9808716ca 0x21c1b784a50aa2))) (q (q (w 0x74c148878f002e 0x34b2075c017010e 0x1fec0e9828d051e 0x3ac2a887df0efa) (w 0x9c43628017010e 0x3ac42841d380ce 0x74c03382710d8a 0x385c0728e0e81d7)) (q (w 0x74e1b8808716ca 0x1df43fd87cd002e 0x5c6a585510fbe 0x1f7c3be87fb0f9a) (w 0x9c62a887b90aa2 0x81c0118b55099d 0x19ac18c8123141e 0x1a661a08871188a)))) (q (q (q (w 0x201c27a827101ea 0x19e2138c5510d02 0x121450183810be2 0x1be429585590916) (w 0x112c2268d45111e 0x1f3c3d98139089e 0x61447087730f92 0x9c40438b651af2)) (q (w 0x5c088806701d6 0xc7c6a28aea8be3 0x1f243e787b30272 0xe546bc81850ee6) (w 0x17c40438b65072e 0x44403380eb04e2 0x13d434c45f1802e 0x311234cc0f50d02))) (q (q (w 0x1f6a350c3390572 0x9c42f886991af2 0x3ac03380170222 0xc9c0e9839484e3) (w 0x1fec3be87df0f72 0x1f5a0e9c5510f9a 0x1ecc14e85f18522 0x74e00b81d31af2)) (q (w 0x111c22284150805 0x34c409b821d003a 0x2bac0c288f91ae6 0xe545b28397065e) (w 0x1df43ef8377010e 0x1a662a887cd0ff6 0x1b160438a9f1639 0x74c36285f1002d)))))))) (q (q (q (q (q (q (q (w 0x3ac1388377002e 0x214434c41d380ce 0x3ac13881d3002e 0xf6c380406780ce) (w 0x74e148829c81d7 0x66a138c33d1485 0x17c61b28897130e 0x311234ccc810cd5)) (q (w 0xd0451b866b1902 0x166a37cc68109ea 0x26b43b246fb8406 0x14642f047338ec6) (w 0x163c10b855f06d2 0x1d840e583bd04e6 0x2ed2428c7330baa 0x32405d800d068a))) (q (q (w 0xd9c1b482cd0462 0x1cb2446c149146a 0x2144399888d1152 0x1d543ac87530ebe) (w 0x44403387510aa6 0x214614e87688e67 0x1cce03387330ea6 0x4f6345869b0279)) (q (w 0x280c4af869b815a 0x22361fd852f1152 0x10cc04b48e1843e 0x3c40c786e891f3) (w 0x85c13981c50632 0x22a43968d9506d2 0x1d642f882c3056a 0x1d820c7c341117a)))) (q (q (q (w 0xc7471488b1171a 0x18a449d81c50c22 0x85c3b3856704e6 0xd9c1b4829f0586) (w 0x1cb43af85530292 0x63c3b484db1302 0x238c62548b18eb2 0xda416082310336)) (q (w 0x29c42a9814906ce 0x136c4c0872d1162 0x63c3ac875f0ed2 0x3c407686e8831f) (w 0x2acc161823b1bba 0x63c3a848b198d6 0x9da0c7c11100ce 0x250613988e1010a))) (q (q (w 0x1d524e8c04304e9 0x63e0338733031e 0x238444689d112bd 0x1d341fd89410392) (w 0x1d4c2a8875b0eae 0x2d843b241c98ec6 0x1cce34088710b46 0x175418181cb0ec1)) (q (w 0x8c41b284a7053e 0xc741a1834516f2 0x1d4c42887530e66 0x1cce2268d588bab) (w 0x1176285845d0a11 0x7263aa85d50391 0x25040e28a9f0631 0x1d6c07a87570e9a))))) (q (q (q (q (w 0x37bc62245d58aa2 0xd0437c866b023e 0x1be607a868109ea 0x38922eac5d50ec5) (w 0xcf43088b790abe 0xc6c18c829f056a 0xda4093845c90a3 0x9cc13b8217010a)) (q (w 0x13942f18851038a 0x23543b489910cf2 0x1d743a68bf30df2 0x1d7c458876701ea) (w 0x7242ea85510eb6 0x19c3a8818f0eaa 0xa443b241118222 0xd0c31d866a831f))) (q (q (w 0x19c0c787508393 0x72c60741118222 0x1be61de858e8bab 0x296a3afc36f19a1) (w 0x1d7c3b248518dbe 0x1a423afc0670ea2 0x1d7c088488d808a 0x1d7e1c2877a8223)) (q (w 0x1c12458cd810e95 0x23560058007001a 0x2552470ccd10ec9 0x3437f4941843a) (w 0x21e24e8c00b000e 0x28d63fd877d0fbe 0x1e3c40887e510f1 0x63e0c78a78946f)))) (q (q (q (w 0x19e08880670ea2 0x5da088c52f1001 0x18823a8c38904c2 0x2222521c61f1ac2) (w 0x97c04a4a718d02 0x2c7613185da9567 0x2d561fa85290a49 0x23322e9c5d316b5)) (q (w 0x113c4ce445b88b6 0x4e4200850c933b 0x2ed610b835a8803 0x8345ffc2531955) (w 0x33a6043827898e3 0x1882680c1e91845 0x2092696c2e505e2 0x32b210ec7d7043a))) (q (q (w 0x3454d4cad8f0a 0x3d452f8c449537 0x350e043875494bf 0x32aa6a5c54112dd) (w 0x305e6248b07182e 0xc544c380ed0331 0x225c0a84987862e 0x2ac44d54d5186ce)) (q (w 0x36c2814ab18d02 0x1c3bf450389ba 0x27426acc00d0016 0xef440f49d19026) (w 0x35663fe8d589adb 0x28fa6b9c4e90fb5 0x15626bfcadd04b2 0x35cc38b4d81975e)))))) (q (q (q (q (q (w 0x1d3c2a88b9e9ae7 0x2ebc2a88d28973f 0x360e2a087469a53 0x36163b28dad12dd) (w 0x2d92246c48d0ed1 0x113c4184d9181a6 0x246a418c5590ab6 0x2e42934d95804e)) (q (w 0x366e57b89769b2f 0x280a6cecbaf1061 0x35646528da18a5e 0x36b609d85089b47) (w 0x67a6d7c59709a5 0x24c26d8c0f701f2 0x1a7c3a54ddd925e 0x24ec4154de18fb6))) (q (q (w 0x114c27186d09bc7 0x113c2224deb88a2 0x37d6528882c9be3 0x17826f1cde31059) (w 0x1c6264e018476 0x25bc3b24c4d8016 0xbc260891e9c07 0x247e34f87468983)) (q (w 0x1cdc702c12f0f99 0x24e607689389c1f 0x2c32708c5e30bb9 0x287a586c8bb17ba) (w 0x31445ab4e138b4a 0x286a70bc82b104a 0x20cc39e4e1d8c52 0x118c09f4e2592b6)))) (q (q (q (w 0x38a6106859a9c4f 0x1d0446a4e3183ba 0x38d611d8a7a91ab 0x38de39384dd0fe9) (w 0x1f2a71cc8fd1005 0x1cea71dc71709ba 0x1f6a71ec70b09ba 0xfac01f4cbb9976)) (q (w 0x30fa1f5c0950136 0x99466b4c3f8426 0x31762a88c5c99af 0x343a4b5c57d12d5) (w 0xa6462a4d0f870a 0x373617b8dcc98ab 0x2ac2717c1451c5d 0xcec6154ab18b76))) (q (q (w 0x310e05d8c429857 0x3052526c2c71499 0x15d436a4c1585d6 0x28460c98a108dab) (w 0x244a31ac1970c69 0x22ec5ee4913832a 0x32de0db8cb697bb 0x18d2371c8bb0dc5)) (q (w 0x385c40f46358af2 0xeb45414e17905a 0x2a0e5d5847f0926 0x1d8271fc2591955) (w 0x30443ee4e41877a 0x390e160819c9823 0x308a722c08b0365 0x136c3e54e4783c6))))) (q (q (q (q (w 0x600082ae8f97 0x2842157c2371859 0x2ebc47e404d809a 0x392611682849423) (w 0x2f7a6bdc1b91af5 0x11d428e4bdf943a 0x1cb4462875a9c97 0x25da462c7550ec6)) (q (w 0x2fa41414e4d924a 0x1dec26d8c3297d3 0x20b426d87f49c9f 0x394e3e587da9ca3) (w 0x323a72ac53112dd 0x8a46554e578582 0x396e1628c8e9cb3 0x32841428a0d1765))) (q (q (w 0x34860448d209767 0xfaa72ec19b1859 0x63272fc28504ae 0x398604e809900ca) (w 0x262731c20503d9 0x1c720b6c09d02da 0x243c48d4e659322 0xddc572490f8586)) (q (w 0xb0407b89109ccf 0x39a657983969223 0x39ae3c587e31439 0xe5a736c0f51135) (w 0x30c54b4e6f86e6 0x14bc47e4e718636 0xd9c160819a9ce7 0x3d456f4e7586d2)))) (q (q (q (w 0x39de0a2872c95bf 0x39e6064818b0235 0x1c42677c23919dd 0x62c0ba4e6d9cda) (w 0x8dc160836c9cf7 0x6d4080834a9cfb 0x39b67368a7b0362 0x22360d780151119)) (q (w 0x298273fc2e702f9 0x25bc4164a61858a 0xd5c069883c9d03 0x5f241ec183072a) (w 0x2b943864e838946 0x6540cb861495cb 0x3a1e4c0873c9d0b 0xdb2488c9111cd9))) (q (q (w 0x39b673e8237033a 0xe6273eca030ec5 0x1b3c2e8864915e6 0x16b449e855b082a) (w 0x3a2627284e10a5e 0x8e4745cc8b1a45 0x2b6e56d8e749d1b 0x263a747c6750ca1)) (q (w 0xf94090498f8186 0x136c2ac4e9187c2 0x3a56294851c9d27 0x3a5e05f80c10c49) (w 0x73a74cc3771079 0x2fbc3b14e9b8932 0x3a7e3ad8bf31d3b 0x116a750c9250a91))))))) (q (q (q (q (q (q (w 0xddc61c445b88c6 0xa241048e5888c7 0xc42684e59850e 0xddc1c187369d47) (w 0x3a9e11a836c9d4b 0xb14754c4790c49 0x240a68b529d57 0x1476203851c96a7)) (q (w 0x2cb252fc34114bd 0x5342914b2d81ee 0xf8c1e74ead880e 0x3ac623b88ee9d5f) (w 0x147a28ec51d1289 0x359228fc8dd00ba 0x17947354d659b9a 0x67c0d98e5c9b9b))) (q (q (w 0x27412e80769cbb 0xe0c47e4e6b812e 0x2d065a0887c9d67 0x19ac494890b0c41) (w 0x3ad62f285cc9217 0x1cec3f98eb30fe9 0x4c60988bee9d67 0x142471cce391001)) (q (w 0xac01384d09d6f 0x39f673e875a9d73 0x1f0440e80871bb1 0xddc7054ebb8ec6) (w 0x3afe193886c9d7b 0x32fe1fd8cbf0a15 0x17345f7835111f9 0x13544cc43518bca)))) (q (q (q (w 0x200c65a876497df 0x5560aa89f8996b 0x3b061d383a90a91 0x299c2b484311d41) (w 0x1134574870094cf 0x26442ad848b0896 0x10ec4a74ea19ab6 0xc745124ec390aa)) (q (w 0x5a762c395144b 0x157c7264ec7810e 0x1405d899e9c9b 0x3b2e1bb81549d93) (w 0x190a1a8c3fb06a1 0xd4465a4ecd85a2 0x624043822486a3 0x2bc05486b306b6))) (q (q (w 0xfdc1bd84690da2 0x36b461c84e107fa 0x2684399813b129e 0x203441288290ec6) (w 0x1824252853f06a2 0x191c50f42258a52 0x200422789a11462 0x8941adc803100e)) (q (w 0x1ccc31942258a52 0x29dc09d87570e9a 0x19fc33e813b0eca 0x1da20aac37702aa) (w 0x556294815508c6 0x287433e82d90c9d 0x15942c581f30c66 0x181c270888f0d4a))))) (q (q (q (q (w 0x113c4d289750e66 0x170c30485290dfa 0x16943be87fb0fbe 0x200c1128a670ffe) (w 0x1d8a0aac155100e 0x14a4765813b06a2 0x35da1a8ca67044b 0xb5c380863387ba)) (q (w 0x17742af821706aa 0x26846ad848b0bb2 0xfd41fb843106ee 0x15243b087650eae) (w 0x115c2498dad0a0e 0x19f216bc6450a52 0x1cce31386a586ee 0x22dc0e78681121a))) (q (q (w 0xd441128ec105ae 0x5560aa86090a52 0x3112112c0bb0eed 0x337448642d78682) (w 0x199c2c8861e86a3 0x243606c88328eef 0x156a4a7cbc50ec9 0x273c40149a58a52)) (q (w 0x5565f7815514ef 0x252a5e2c44f1005 0x264c3924cb587f6 0x16624c9ca031052) (w 0x15ec2be88b70986 0x324077811c9aef 0x3b2e22787649b5b 0xe62767c777099d)))) (q (q (q (w 0xb0c4db4ed1849a 0x189c3634ed392ca 0x1b1e1fd8a311406 0x3a8e48d8ea3121d) (w 0x3b563b186c70ec9 0x1d9255ac12f1569 0x239a76bc82513d6 0x21a43e14ed9810e)) (q (w 0x3b7639387651db7 0x3b7e15e82290f09 0x2b2a672cce5178d 0x3645b24acb94de) (w 0xda476f83669dc3 0x3b8e5658bcb1dbf 0x39f474f84e11a2d 0x3a8268bc7690eba))) (q (q (w 0x79457c4ea194fa 0x5040cd8a0c95f3 0x11e43114ee5828a 0x2c4c56a835d0336) (w 0x217c48a4ee783b2 0x113468b85589dd3 0x26ca68bc55b0896 0xfec501844708ae)) (q (w 0x3a2427084689367 0x26cc3c5880d1052 0x112c0698185026a 0x2d9429f84d507b2) (w 0x182425285590ab6 0x3e448d49b3810e 0x5040cd4e8983ce 0x3bae6358abd00ba)))))) (q (q (q (q (q (w 0x1f52776c20f0129 0x3bc62948eef9406 0x32d244fc9ed113d 0x1f5c50184571c9a) (w 0x67a4f6c5290faa 0x29bc5658e4d8282 0x17040458b809de7 0x3bd677981e518f6)) (q (w 0x32b414d8af91dcd 0x3bd41c283870ade 0x27b434286831aee 0x249451789768adf) (w 0x1a143418d770ade 0x345c4b789b28adf 0x26ce25280170c12 0x26ca4f6c4c51235))) (q (q (w 0x152c760856f0a52 0x113c412456f82aa 0x1bbc3d88900945f 0x113c1bf894b0386) (w 0x1f3c3eb83fb11fa 0x345e2c187730faa 0x25bc3b2829b12e5 0xd1401d812492e7)) (q (w 0xe1c4b98c489dcf 0x132c0698ef30b2e 0x14a44ea84cd10ea 0x16ec17a8c4892e7) (w 0x21740b382290cc6 0x3bcc1b383650796 0x67a0b3c6170c3a 0x8d44ab85bb18f6)))) (q (q (q (w 0xe141c3836d1956 0x11e430e816702d6 0x1a0c4b981678af6 0x25ce29486091a2e) (w 0x2c4a42ec3cb10b9 0xd740058ef58536 0x2174779819f070e 0x195c3308623058e)) (q (w 0x59c4ea857b12e6 0x14a43048d170d06 0xa241148c4882cf 0x133c2cf80270b76) (w 0x67a4b9c3cb03ca 0x2e542648235018a 0x24a4337859f0c32 0xe1c62481d90b76))) (q (q (w 0x25cc779816b02e2 0x14224b9c68113aa 0x3be61b38ef7824e 0x3be41c283871891) (w 0x115c30e86171252 0x25ce340852912e6 0x3124114829904cd 0x3bcc0f28c7b0b76)) (q (w 0x2a760ec8a9c9de7 0x2a7462483871de5 0x12f4218843313aa 0x59c4b98aa3096e) (w 0x14a43048d170af6 0xf2c0f285a082cf 0x5040cd836492e7 0x29bc5658ef390be))))) (q (q (q (q (w 0xe1c5fd8dfc9597 0xebc4b98acb02d6 0x59c4928b110a92 0x55430485291a2e) (w 0x1f5a0b3c54b0ade 0x217a68bc7d5196a 0x37f61b28369028a 0x18643368345178d)) (q (w 0x3124621823f112e 0x66a11fc4cd13aa 0x8fc117885f1a32 0x164443a8eeb1bfa) (w 0x59c2af8d170996 0x8fe2b781550a96 0x28ba68cc1451c99 0x28be223844507f6))) (q (q (w 0x25a6fec94f1361 0x2fbc11f416182c2 0x25544b78824847f 0x19ac0de83469c9b) (w 0x85c7264ef99252 0x115c30e8ef706d6 0x5542af8d17047e 0x1b64767423f8a52)) (q (w 0xd9c07d861d0c32 0x39367758d191612 0x15246da842b11f1 0xd1c335849f0c32) (w 0x9c016859f0b76 0xf2c4ea84cf0042 0x5542af8d171d12 0x1e52010c68100ce)))) (q (q (q (w 0x8430e86171df2 0x345c74480670d02 0x393436c81550abe 0x345c11f868100ce) (w 0x152c2b781670abe 0x2452010c52902aa 0x8fe5e38ce50012 0x10ac3cac0590415)) (q (w 0x18740cf854906da 0x345c11f84790926 0x8fe773855f02aa 0xb0c64f81dd0629) (w 0x2454463836c91f3 0x19bc30c8cdf041e 0x16ec11f86811252 0x5542af8d1711f2))) (q (q (w 0x5c40b9816b0db2 0xe1c1c28c4902de 0x152c2af8d170042 0x59c2b7852902aa) (w 0xf2c0ef859e82e7 0xe1c62485bb02e6 0x157c68b8021070a 0x862a5856f02aa)) (q (w 0x5c0b9c2911359 0x3bca107c7d50fae 0x1bec336423f828a 0x1bee2dd8bc70c36) (w 0x166c10082051255 0x1641178cab0b76 0x8fc1b3836910be 0x1661078b11075e))))))))) (q (q (q (q (q (q (q (q (w 0xc1e58aa90b41 0x3b9c37d405980b2 0x2c3ca800906da 0x1bee1c38b111dd2) (w 0x1bec77489c50015 0x167237dc3871622 0xf2c0038aa90b76 0xe1c0b786fb0006)) (q (w 0xebc02c816b02e2 0x83c58884330856 0x5c6717800a80b3 0x24522cec23f1dd1) (w 0x8c267861b02c2 0x2d342d0890b005a 0x58610783cb1d12 0x584774816b0b39))) (q (q (w 0x1a040338ab102e2 0x10cc21583af00b2 0x1c9a02cc20f1622 0x1f0c3b281619dc2) (w 0xb0c44f8934841f 0x15245f780588b3b 0x15bc0b38021124a 0x167a010c54b02aa)) (q (w 0x2b2c1e581e5137e 0x1641b78e3880b3 0x16640188010bca 0x179402c89b10f45) (w 0x843e688011006 0x862a581550a52 0x16675d82911049 0x264c0c5808b1399)))) (q (q (q (w 0xdbc29f8ea082cf 0x182429481671596 0x152c4bb84571de2 0x1524219842b02aa) (w 0x26cc010856b124a 0x59e294835b0a52 0x1f5c3ea85290d8d 0x14fe11a819a86b7)) (q (w 0x280c2b7c9a31049 0x3b0436c81cf08ae 0x3b8a37dc5290042 0xdbc0938edf0536) (w 0x1e561fd8ec512be 0x15ba3d1c20d0505 0x1bec34086d90f2a 0x15ac4928549075e))) (q (q (w 0x840b3815506b6 0x235a2b7c5290a96 0x5c02c8a0308ae 0x3b540b087c28df7) (w 0x1bec03380590d8e 0x3b04294856f002e 0x14fc1b640598042 0xb0c5d68eeb02d6)) (q (w 0x398c0b7809e82c3 0x3e454284b91dd6 0x5843418ea3199e 0x246a0b5c56b1d56) (w 0x36d4262890f1472 0x24d42ce816102d6 0xd6c02c82c31d56 0x10ac0aa854b02ce))))) (q (q (q (q (w 0x15ac49285490866 0x169c17040598042 0x1fec3ef89a1143e 0x1524209844f0bca) (w 0x191449286090a52 0x1643ff88031002 0x86010856b02ce 0x1660aa89cf0fad)) (q (w 0x2df20b0c8690e2d 0x59e1ca828b06de 0x22720b5c327053a 0x1f0a1adc431084a) (w 0x338c4b7882d02d6 0xd6c2a48493093e 0x1640108529046e 0x12e62498e9a82d7))) (q (q (w 0xc0c0e58cc30ec1 0x2b842ac456f860a 0x15be126856f0e2a 0xe7c05783fd0565) (w 0x8fc284850b0022 0xdbc1bf8367024e 0xe5414f81950c12 0x26d4033856f049a)) (q (w 0x152c0aa8529002e 0x84533816b00b2 0xebc1d88548815f 0x76c3508c48847f) (w 0x36c4751891b09fa 0x17cc2ee823b1222 0x15247698431084a 0x845338ec10972)))) (q (q (q (w 0x124c24f8ce28567 0x246c014820a875f 0x36d42f984c5121e 0x10cc215854b0566) (w 0x26dc6718549084a 0xb0c0108a67075e 0x2be02c816b015e 0x1f0a0b5c96f0fad)) (q (w 0x1d92159c81f0396 0x10ce40f87c31db2 0x124e10b801712de 0x1641ad85dd0a52) (w 0x12e42a484250862 0x12e6760802114ce 0x1524551849f06a1 0x177211fc23f1d82))) (q (q (w 0x10c4212835b0926 0x554294816b047e 0x1a040108a67015e 0x395c71a41558972) (w 0x17742f98c9f18da 0x152421884250bb2 0x840578059075e 0x8e46d8402182aa)) (q (w 0x860108a7680b3 0xe62057cad510bd 0x174635415582ce 0x3dc0cd4167957a) (w 0x1da211fc31b175a 0x2f6459c43519bc2 0x312c5c9831686b7 0x2e5418c43af9b12)))))) (q (q (q (q (q (w 0xa22212c3af03aa 0xb04188819d004e 0x124e0138c848863 0x5a25ccc870d4d) (w 0x35943a944fd850a 0x32fc3aa45499972 0x1cda2b7c75b0ec6 0x7ba2cec7cd162e)) (q (w 0x20cc66046c78052 0x8a43bd46fb8306 0x181412886d48f2b 0x8a4133489d8c0e) (w 0x227e032817684cf 0x235e27184e70da1 0x5a47cc2ed068d 0xe5418e828b1a0e))) (q (q (w 0x19aa485c39719a2 0x159a46cc33b11b2 0x2be41418b8d045a 0xadc64749118532) (w 0x264e12b80989257 0x268604c806f0319 0x11442ad84210c09 0x112c296855a9367)) (q (w 0x13341748c4e937f 0x108c22a49cd862e 0x299e132817c9473 0x1a4a53bc0d50d25) (w 0x156c2218cf10096 0x2b862a88b2c9553 0x3f2596c14918cd 0x23325e3c0030012)))) (q (q (q (w 0x2cca243c487015a 0x294024801b03ea 0x61c0c2827704ea 0x279c4b4401b85b2) (w 0x272466ccf10d2a 0x1e6459549699342 0x7fc36a4799800a 0xe6400d83969343)) (q (w 0x41c05181828037 0x273433640a381aa 0xf8c4a88318939b 0x13d41a084d1139a) (w 0x246104b3380ce 0x5dc08b809e9843 0x17060dc85c0822f 0x279a642c24b0d29))) (q (q (w 0x7ce1cc839503e6 0x3712643c08b1cb1 0x2e41b64cb98112 0xc2c6414cbf8582) (w 0xd8c5414cc18972 0x2f45d54cc38582 0xb040cc4ccf8296 0x337e18c831703c2)) (q (w 0x196631186590d05 0x1682671c33f062d 0xce418b4ce583c6 0x35960a585529a2f) (w 0x30c600580071861 0xbac49482551955 0xd0c6554d898cd6 0xaa43eb4db5868a))))) (q (q (q (q (w 0x38d622f84b49bc3 0x1bee71286fb0f99 0x38962ec84231395 0x393619f81d50b89) (w 0x166a42cc8590731 0x398e6118d251702 0x19ba74dc22d18ed 0x1a042dc8a630616)) (q (w 0x14342008db29d43 0xefc1db85350a66 0xede1fd87091406 0x100617882e50c45) (w 0x183a299c22d1639 0x173a29ac5790ae6 0xeda58ec193032e 0x117c38485350736))) (q (q (w 0x12d21dbc3fb163a 0x6262868189087e 0x14d618c8a010cdd 0x1c2604580370139) (w 0x28064398d151a11 0xe46d48bd90235 0xe1c1c281650ef6 0x3454093875906de)) (q (w 0x49c6d4875882cb 0x1a3403e8d44963b 0x1fb41ca85ad0702 0xd143fc87dd0ef2) (w 0x60c0f887b7063a 0x36ce0938759030a 0xe46d989a90245 0x5243f58b1d1a2a)))) (q (q (q (w 0x2acc3bd403986a6 0x1faa559c0cb02c6 0x2c761a981491352 0x1e40698ab30239) (w 0x2ace09381850306 0x2740b180270239 0x1fd26d9c037013e 0x2c745594d039a06)) (q (w 0x345401b80390eb2 0x2a7c0914ab386a6 0x345401b81271b52 0x5243f587591352) (w 0x99c6814a9f86a6 0xa2c06581630ef6 0x2c746d4811c84cf 0x1d645598a9f04ce))) (q (q (w 0xdc01c8165024e 0x1d7a01cc3531a2a 0x62c01c4165870e 0x1d646cc811c84cf) (w 0x74c3fa475f80f2 0xd143d08a9f8ff2 0x3fc0d881230112 0xec3af80c90f6e)) (q (w 0xd1454f475f8316 0x22c01387a10246 0xec0c587b70ebe 0x1de43f6801a8ebf) (w 0x22045624a9f8fba 0x1fbc03889230ff2 0x2ace3fa875f09aa 0x62c5598483013d))))))) (q (q (q (q (q (q (w 0x1d7e3af84d50076 0xa2c14d8a9f0f41 0x1d7e3ac80790ebe 0x1614425866f1101) (w 0xdbc4d28178953f 0x82404e8449072a 0xec0c58125063a 0x34cc26a875f04ce)) (q (w 0xecc1ef803284cf 0x25403280710362 0x62c08582090406 0xce06480cd0076) (w 0x25410a80711231 0x83454f87a09233 0x3fc01689190536 0x1fbc3fa80330246))) (q (q (w 0x13543af803b0316 0x99c06480cd1a66 0xecc01783f28067 0x19403881230362) (w 0x27404b8209041a 0x99c06680c90066 0x1fbc3af8d3309aa 0x300a019c03b0316)) (q (w 0x594465817917de 0x3b7c16680cb0d12 0x5940c587ef06ce 0xdc00286890066) (w 0x1e52066c18b0072 0x33453783691402 0xcc0b2818b0072 0x388443940cd8d12)))) (q (q (q (w 0x59403781750192 0x62c01c86890066 0x5d40328a0081ff 0x62c01c877b0196) (w 0x3fc344803302ca 0x5d65b2875881ff 0x33606680d30f42 0x1bc0bd85291be5)) (q (w 0x99e0c580cb0ef6 0x99c0bc8bef0239 0x59407f8037019a 0x62c01c86890066) (w 0x1d9472a875a8067 0xbac56840398e5a 0x275406081b4819b 0x99e019871a81ff))) (q (q (w 0x26aa27dc06709f5 0x16ec2c2875f8ce2 0x199c47c866e8f2b 0xaf4569836490e7) (w 0x15a43f985e50abe 0xa0a47cc6891622 0xe5c00b828b15a6 0xdbc066859319a2)) (q (w 0x15a43f985e511f2 0x16143448b110abe 0xc7c2a18970819b 0xa544a38eb30cf6) (w 0x1794121873b072e 0x1de43f6877b02ca 0x1fcc1b786450c12 0x172c10b8b1282cb))))) (q (q (q (q (w 0x150e2f283970516 0x1fcc0b28bfb0abe 0x14cc616416586de 0x1edc0b28569046e) (w 0x1e820b2c0cd0d12 0x5961b7816519a2 0x23323cac5690f29 0x156422985e50702)) (q (w 0xc7433784d50aba 0x1e543f98cd10732 0x1f743bc87ed0522 0x1e562dd81f10b0a) (w 0xe044a5804d0b95 0x7c42f2854306fe 0x2fec3f9855f002e 0x1fb43ca80171a72))) (q (q (w 0x20fa026c689069a 0xd454a8da50c72 0x358a2a1c5690462 0xc8c34a86030dee) (w 0x2404668839906fe 0x150c3f985e50522 0x1de43f686890f42 0x160c3f785850f6e)) (q (w 0x1343bd82430c8a 0x8a45c14543819a 0x1dec2a18edf1952 0x1fbc0668165009a) (w 0x2be4565404d8d12 0xa444a380170e76 0xa2c02686891102 0x3341b78d0a819b)))) (q (q (q (w 0x1c6a066c04d1a3e 0xa7c289816580ce 0x11f2289c569180e 0x18944ef80c10a2e) (w 0x150e15e8d2d06ce 0x15a42c286830a26 0x33402687b70eb2 0xcac0b245138d12)) (q (w 0x1343fc87b70a26 0x30ea026c5850d06 0x2c4a0b2c26304be 0x1dec195c1d91c52) (w 0x13411b88a102ca 0x3342b486830a86 0x1a22026c5850d12 0x99c39d40cd855e))) (q (q (w 0xe5c1cc8383064a 0x25e42ad42678f6e 0xa4c4b688cd0ab2 0x1de43f6864504ce) (w 0x17940f886090fba 0xd74771873a855f 0x301c0aa894706c6 0x1a243f782af1102)) (q (w 0x3343f985870fe2 0x1343448543036e 0xa143638282819b 0x1dec1148587055f) (w 0x1343448543019a 0xaf46c78364819b 0xa2c2c38689046e 0x144e02680cd0ad6)))))) (q (q (q (q (q (w 0x32543f5853713f1 0x2df41b7841f024e 0x345439d4543846e 0x2f6c30c841f0a86) (w 0x16142c585a50ff2 0xa0c0e2855f0fe2 0x75c101856b046e 0x8dc28982af0506)) (q (w 0x13434480cd0ad6 0x3366f5855a809b 0x75e3d0829104cd 0x61a133c0c30599) (w 0x29c34742cd8a92 0xc0c183837f0a27 0xe6414a8293072a 0x161e11b81548a87))) (q (q (w 0x16143fb804d0d05 0x25643bd404d83ae 0x30b42b68ac10cd6 0x164c33745a58b0a) (w 0x98c14182af0bb6 0x6f40db84a704b6 0x75c2c282370b4a 0x1c6c440831d0d12)) (q (w 0x33b22d2c7b7064a 0x181430181af07b6 0x28c433d83910702 0x1fcc2f2866b0c4e) (w 0x1f743bc87ed0b4a 0xc8c440831d0b0a 0x13430487b7063e 0xcc2a4404d9a6a)))) (q (q (q (w 0x1344a3873b060e 0x1504759404d8f6e 0x3342ac45a58e76 0x114c273855c819b) (w 0xa5414980cd119a 0x1c6c192897f03e6 0x1fb42d285e50066 0x1343db87dd0ef2)) (q (w 0xbf40c340338b86 0xa0c14587590732 0x7144218079046e 0x75c02680330fe6) (w 0x284a019c7b70d12 0xfd4221404d83fa 0xce01987f4819b 0x317a0ebc3fb0b99))) (q (q (w 0x7ce0c2818701ca 0x2dda2d2c1870eb5 0x1e32344c387070a 0x156431785eb0bd2) (w 0x17a633e867f0ab6 0x11400a821b119d 0x1a3e0c1818506b2 0x1b1e26b84d90da1)) (q (w 0x233a3c6c20917fd 0x7ec009824b05be 0x4241cc80a3020e 0xddc33f4013830e) (w 0x41e2b48b068147 0x312c4e882eb062d 0x251a084c1d51026 0x1d1c1af8317063a))))) (q (q (q (q (w 0x17a216fc109070e 0x115c318868117ee 0x385c30a86110dc6 0x7f418e8317053e) (w 0x1584454858b072a 0x20443c787e5104a 0x1d1c1b7881f038a 0x24742b685db1056)) (q (w 0x98c12a838705be 0x2b6a084c1e30212 0x1bfa16fc10903c2 0x32a22c5c141028a) (w 0x15c6e245e98212 0x78416f85e90dfe 0x20b46288a048bd3 0x1d1c176833b1786))) (q (q (w 0x52c401853719be 0x312c4e888950dfe 0x4240ea88130bd2 0x78416f858b0e8e) (w 0x274216fc3190213 0xbac1418b9504b6 0x17a611a8c7e8b17 0x42464347958212)) (q (w 0x1bfc40982df056a 0x2f4216fc7950582 0xcf44e847958516 0xb7c18d47a18672) (w 0x4c1ca41098212 0x61c0c180430027 0x20443c787e50eca 0xa0411a823e85bf)))) (q (q (q (w 0x61c26f80790fea 0xc74069876505be 0x824084830d061e 0x1e844e88727105a) (w 0x1f7611a8b928f6f 0x8fc3fa84df05bd 0x20b43db87dd1726 0xc34187831d01a6)) (q (w 0xb7e3d087270212 0xb7c19d833f13a1 0x8a42c5836485bf 0x424187830d05be) (w 0xa2402b843085bf 0x15ac49a430f8622 0x8dc54281e315ae 0xedc4014431846a))) (q (q (w 0x10c465f86fe89bf 0x10c616f810918da 0x9ec71b868916d5 0xc541b680ed03aa) (w 0x204c59286ff17c6 0x389a2c5c2df0212 0x38dc28184b11302 0x162c00880f10e4e)) (q (w 0x60c0c381270086 0xd343c787e5094a 0x10c4415810901a6 0x3dc07c86fe8863) (w 0x162c21887f48b17 0x2b6a218c7650212 0xa0c187828b1b1e 0xc16f8109062a)))))))) (q (q (q (q (q (q (q (w 0xdb216fc431046a 0x10c411a80d3125e 0xb7c08483110eca 0xb7e19387da8213) (w 0xc3e401813b0fad 0x1f8a218c29104e5 0xe861ce83a10b92 0x12cc25a848508d5)) (q (w 0x19ec24786368f43 0x6ba3dbc3770146 0x244c348835706e2 0x61406f80e500fa) (w 0x35540c247dd8306 0x39418f832306e6 0x1f8e0c38399072e 0x35141ab83710d19))) (q (q (w 0x34c46de47ef8302 0x244c3f78183060a 0xc8c03e80830fdf 0xe5c1cc87e306e6) (w 0x6a4125868e8fc7 0x60c06f87e30fba 0x52c4eb8baa8353 0x21c4a447dd8012)) (q (w 0xa1410088428fe3 0x3c456f483f846e 0x2c4c2b68bbc9103 0x20fc11b829b0112) (w 0x47c1f78904912b 0x23c08f43ef8236 0xa4469348cd8242 0x237c29348cf8516)))) (q (q (q (w 0xfb434c48df8a46 0xb0c56685bf0752 0x12fc27d4699856a 0x124c6648bfe89f7) (w 0x390c60d82b51a56 0x23e618686811176 0x200a461c8c31c49 0x13742a649059dae)) (q (w 0x3c40698b650e1a 0x25c65b287609233 0x34c4b8891902e9 0x390c47c801701f2) (w 0x1ec71384b082eb 0x13744c081870306 0x1fae38e875b0fd6 0x1fda48ccdb71b81))) (q (q (w 0x1ca63b387290d56 0x13542ae8b651d95 0x1ca430886270cd6 0x5d42d0855f002e) (w 0xb0c14f868111f2 0x3c4188830d01a6 0x5d6721802f01f2 0x1d8c394caad0ec9)) (q (w 0x11fc248866a8ecf 0x13744c04491989e 0x60c38687590e5a 0x14840938bf101a6) (w 0xb0c16082b50922 0x390c07880f91232 0x2942248c175061a 0x1fde386876509ba))))) (q (q (q (q (w 0x23e62ac8c0b0961 0x1fda48cc2911201 0x34c248858516ca 0x124672180f901e2) (w 0x5c4218cc30925 0x306c18882c30922 0x5d472180f9061a 0x18142f281108923)) (q (w 0x424145844f12de 0x1b1a249c8431a56 0x264438f870f0d26 0x1faa281c503026a) (w 0x140a3f5c8050efa 0x26ec4c88e3708a2 0x61c03d81830fd6 0x124c00b87f71822))) (q (q (w 0xc44069834d0b0a 0x3c41868c1b0022 0x390c161849101f2 0x124650f811080f7) (w 0x1ee0ba807b0d05 0x5d63b2894f0c05 0x2ff2249c3bd1c69 0x248c07e45038852)) (q (w 0x51463347eb9546 0x36dc7418c808fef 0x153441084b092e3 0xa6c34c48219a66) (w 0xc3418888a70502 0x1ec044807b046a 0x125624a84808503 0x1d92140c281002d)))) (q (q (q (w 0x25e64b78699830a 0x25e64bc80871c05 0xc342948db71b71 0x44c24e80ce934b) (w 0x25c40be817b0cd6 0x194089c2b50582 0xc3403d89a5028a 0xda402b809c893b)) (q (w 0x24241d68455118e 0x19c07e818d097e 0x16f4109849d0d06 0xc16085bb041a) (w 0xa0413488bb00f6 0xb0c15a830d159a 0x2e3426485a0893b 0x5345d789789213))) (q (q (w 0x8be1178369024e 0x8bc0a2806b0225 0xad44d2849d0f0a 0xa0418688bb00f6) (w 0x8be4ba87648227 0x12641f684fb0d05 0x1276548866b0cd2 0x13ee033855101f9)) (q (w 0x14843f58c4f0cd5 0x22ec00184fb1d5a 0x2a3c24a866a89f7 0x1fae20485dc892b) (w 0x380a4bcc18d003d 0x275e5b289a597e6 0x127406982b509f6 0xa04134811306be)))))) (q (q (q (q (q (w 0xb0c160830d00f6 0xdbc5b288e08227 0xe0c470428181a6 0x5146d4849d8e5a) (w 0xa041b444fb824e 0x1272140c07b09f6 0xd74029897116ca 0x1ec06984fb0502)) (q (w 0x1ec18885e88503 0x13ee06989d6893b 0x34c4b8c52313ad 0x370c63349f9802e) (w 0x151425d866d0afa 0x13ec2a389c916a6 0x15c02d801713f2 0x10ac07a897889f7))) (q (q (w 0x152c46f8b53074e 0x2c8c59081b712e2 0x34c161828109f6 0x16c00b8681061a) (w 0x15c1b4849d009e 0x2fca027c11300f6 0x1564294852116ca 0x21c3b0442b89aa)) (q (w 0x5340a28d8089f7 0x1a0406984bb0856 0x534410442b89aa 0x25c64cc85208a97) (w 0x13dc23f854b1042 0x13042cf842b01fa 0x1a0400180d309aa 0xa0400b442b802e)))) (q (q (q (w 0x101c4964281893a 0x84c10687a900aa 0x1a0463389d70b7a 0x28e223fc57d002e) (w 0x4340c644c187d2 0x18c260809b0132 0x11fc5918b2104c2 0x13c24e80d306d2)) (q (w 0x2692027c07b0226 0x13c093814d0306 0x19b2027c07b01a6 0xb04161804f0856) (w 0x127403d8311061a 0x1d92027c2810226 0x44e5b2810d9bfa 0x156a130c01701a6))) (q (q (w 0x8ec1304281975e 0x13e03d849d009e 0x1ee0a68145175d 0x1c94215c2911aa5) (w 0x10ac3f9447f8e4e 0x8ec4c5442b8fea 0x33040f18bdc893b 0xc2c2f444b98972)) (q (w 0x8d425c84251176 0x109602782b50586 0xcfc4e8884b13ed 0x13c15a8319063a) (w 0x22ec64986e28973 0x13c16184b90616 0x13de14882768973 0x21c34c454b810e))))) (q (q (q (q (w 0x15442a585bd9bf6 0x5d22a5c551134a 0x11fa0bac7650522 0x10ac0ba86ab00ce) (w 0x2b342d180170a96 0x164c24e82b50586 0x71418581ed159a 0x6dc00182b50586)) (q (w 0x5d621284b91c5e 0x5c717831d1bf1 0x109425c81750632 0x8dc2ed4175809e) (w 0x1a0450b8020884b 0x187c28783f88857 0xb9468b43f9924a 0x12e62278e3688ff))) (q (q (w 0x1d1a287c4db0a99 0x320c61e454b920a 0xa6400b45e99106 0x20866e280168dc7) (w 0x268245dc079010e 0xe143a3490587b6 0x7741cb8cab0522 0x232c655492d86de)) (q (w 0x2d345cc498b8406 0x26660f18b8d0006 0x275e0c38d470305 0x2fa24fbc0bf0335) (w 0x25ea4fccb7703aa 0x16544a8497b8bca 0x281602783189403 0x284e018802f1235)))) (q (q (q (w 0x224250bc0291b29 0x247412a898b1892 0x224617582030586 0x262e6358c430335) (w 0xc5c18d88911579 0x79453148918586 0x29be14d8bfe9473 0xcfc502ca050629)) (q (w 0x11d407e4a9f83b6 0x2ace2bf8e3e81fb 0x15aa07ec47b01f9 0x2af659784751b5e) (w 0x392a566cc9100cd 0x15447584ad18aa2 0xfe621583f895a7 0x2b8249cc3391271))) (q (q (w 0x59c4c54adf800a 0x4c629b81309317 0x1092570c009199d 0x13d452f416582ca) (w 0x2a2e0c98a8a94bf 0x13258ec0c31d91 0x62c6d9404d8aea 0x121e1cf84869643)) (q (w 0x397a1cfc39f08b5 0x8dc142445b836e 0x2e6666e8d8896a7 0x1e625d9c0091765) (w 0xa6422d479981ee 0x2cce07a8b3288b7 0x22fa5f1c4f518b9 0x23d25f8c13f0086))))))) (q (q (q (q (q (w 0x53475348f580f2 0x300e193875297fb 0x34f2605c26f1995 0x32c5ff4c118516) (w 0x62c04a817f0536 0x1c4279811c812b 0xd9c04a8163023b 0x5c0c5803706ca)) (q (w 0x3cc0c28079010e 0x2ca61bd8b2882c7 0x1e40438e49002d 0x305c60c800a9837) (w 0x310e6588e04982f 0x38f2500c3e31401 0x188a627c55d1526 0x18e43bb4225844a))) (q (q (w 0x319e659859c8eef 0x16743aa4c818072 0x1674659856e8b3b 0x1d6a2b7c551175e) (w 0x154401c4c879322 0x32fe64582849927 0x18844b98e8d0339 0x33064a1856908f2)) (q (w 0x11e40da82391859 0x30640de863d1476 0x330e2b489730aa2 0x272a667c49d1779) (w 0xfc4b44d038bee 0x23b414280671a17 0x97c12c8b070006 0x272c2fb8455036e)))) (q (q (q (w 0x34561d483ad0aa2 0x1236386848d0eb5 0x347e38e80d90f71 0x1c7440388d30f71) (w 0x396409048d38a5e 0x133c012802b0062 0x34ec5be4d2d81e6 0xa72699c2350d4e)) (q (w 0x1ee42d2830904de 0x34c1b78d5b100e 0xf3c0ce84cf1a66 0x2c7414f80671a5a) (w 0x234c41845a58aa2 0xec459385a511a7 0x187c25186271416 0x277c58e855108de))) (q (q (w 0x19422d2caf70752 0x14bc38e8b9f066a 0x2372696c83113b2 0xf3c01580310006) (w 0x34b403380f5099e 0x2bdc1d485a50586 0x187c31389df1416 0x16962a88d1508de)) (q (w 0x3d40f182711845 0x34b62d280671416 0x237446682110691 0x3a9453e43498b36) (w 0x2ebc1a8c35114fb 0xd245c5811f0316 0x34b459380090176 0x277c14f8af700ce))))) (w 0x11bc30f84a31416 0xd262d285511a2a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(9,2028458857761423481440175665627146),(11,1425454),(13,30225580676782081947459598),(15,62871522110316105037971596),(16,133605495619799),(25,14362787926),(26,77380440032896890051510454),(28,14631010334),(38,277330306866150144393750085666),(39,1121499123834839191),(44,71032767692543465094471831),(51,14966702233),(61,102814740209757),(64,122406174417886809864421391),(74,37887460475501257330656515474070798472),(81,7248511035),(87,73449143430113391803678854),(89,8117414157133615882380),(102,13623754766),(117,2434178864865653283477311055216692),(126,8966104024149914738822),(127,75264598230903135491145862),(131,8966176092743498285194),(132,102816619552880),(134,15703859230),(136,128657491050589),(137,15703859222),(138,119859250946183),(139,4462667441651053942844626727805068),(142,4624921752212299321535707997118600),(149,1103507265045233832),(152,58829979475997),(158,1338782645162543749576811622776838),(159,1825580289944514897476308764278790),(167,102265051635847),(169,119859250954395),(170,102816082640952),(173,1115162498626862568999740453831568170053509146),(174,10402127886),(176,6862873374452841963534),(177,310374076762963550628832755827369130057754),(178,1058470169796796589),(179,1094478076094898315),(181,12483002426),(182,7674696811760306995336),(184,8412557569709195894923),(185,7584178223),(186,77380439938290508061106315),(196,3357699279664776953878),(199,3959808030),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(212,2170465435548038798579386842079258),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(228,9445854495651665453209),(231,8486502191785355919560),(232,10847144907794660253702),(233,66528037232687),(235,59380809293866),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981128999046),(249,123615100273530236058181646),(251,891353100192596835057327996998),(261,7674629255567074508940),(263,100065759592495),(270,1053944574902657067),(273,10994520702001000833034),(274,9003105598140916899991),(275,10994736881380184383498),(279,7248609310),(286,837765199746654346),(287,64986515114354248252702858),(288,1053944578930204810),(294,136351656902713),(304,15704899735),(307,1089987120515678387),(311,3288653839),(312,1040432130579177622),(318,100067437764751),(320,14631010384),(334,8120623152),(336,32439284441130),(343,8486322025807343861928),(344,11289920813158069854226),(345,1035927977369919527),(356,837769598330101906),(357,1089973376620331187),(358,963870386016215054),(359,1089973376486105234),(363,1121514516997619865),(365,1157543315828293712),(367,1116994966062047287),(368,2434171435411844410366175868420162),(391,981886980864598043),(405,1040455770481967273),(420,601707171629719288054162030745),(424,1116994972639002674),(425,14362820694),(429,1040432130981806140),(453,12685099164),(454,517972787932479526),(457,3959881776),(463,2332724718724998253256490438705158),(464,15704358979),(466,6494033124652764741768),(469,127008962789590),(471,68915671624570731549229206),(475,517972787127312415),(481,12027736550504451858438),(499,1153058407831904440),(501,53198934889711962890010758),(503,564567458592767445992035500180),(508,1099011914909606109),(512,133604757184693),(513,12175328519691929477130),(527,1058448728716075162),(530,1062978719843836079),(533,133605629862103),(535,53199082463666751589662856),(536,62125561430054),(537,1035927977369919530),(556,2028466291749516060052333485178886),(557,6457139636505010094214),(558,284756435575738605669514952710),(561,133596770164767),(563,12470404365078758055954),(564,282280555275775397087943393298),(565,12470512453668838203410),(575,851280947034923158),(577,1712216),(579,2028471242300489109506482273075206),(582,136354072821790),(584,8634058073344223977552),(585,517970588104056854),(586,77380440023875945290465426),(590,129207784398987),(592,121508719665298),(595,8929070911221921120426),(604,117657945448529),(608,15638077643),(623,8043298391674344628255),(633,1026940026482163865),(635,62125561397262),(637,126450682683407),(638,96768432914478),(641,111611974221965),(647,66527366406166),(649,2312442300355490579888528234397719),(654,8634076146574324023435),(655,318541185977553827233825055170418691063950),(665,1058470169931014317),(666,633900564306638841349722792102),(669,15052993575241854238749),(671,842269349062525062),(673,282284484801080870261500461090),(676,117659959230487),(677,128657491460208),(678,56630755123222),(689,194620672491619),(690,194621209395299),(691,16242262243),(693,15705358563),(694,16242229475),(695,8634080647422957289486),(706,17248731222),(707,129205167054904),(709,968374535333167216),(718,981886983817609230),(722,73450730061798754519523508),(725,8670987639222433071242),(726,991285),(729,13282160193960348811304),(730,13282196222757367775272),(731,123314861323729655803740198),(734,981870488190312479),(735,128108541313192),(736,136355079848117),(738,828762948562706598),(744,14942313105852063088706),(745,73450914529229594131062918),(746,468430991934283823),(751,102265051283483),(756,4685776416824698670783515229126811),(760,6936818046012461826194),(761,1058458625931436205),(762,15906717868),(763,15906472108),(793,56631426228297),(794,4464639043075850993704),(795,13724918087124272185396),(800,134706416484532),(801,136355885252788),(810,8191327264454119915534),(812,9187573045476692795570),(824,1044962122311344342),(835,14351864145614343323654),(836,68915745429563624255717533),(837,14647012050793696149510),(838,14315123789751604543522),(839,145657469730896578290034604044681771958290),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(844,7516405774),(845,1683603422718953213516427619811334),(846,277328793864097632646026559522),(847,32438948716573),(848,1094492919233421465),(849,14499591248083033849922),(850,7785381947),(851,846779546028261515),(853,47831910178841),(854,3186987),(857,3350827),(859,9445777919612445196318),(860,2312442300960211771139970346336296),(861,463924643125338182),(863,517976086736068650),(865,3350841),(866,100608535552031),(867,15052993573043837698114),(868,3187015),(869,14647165200672710262850),(870,3219821),(871,2353036844632617677339224235900994),(872,15052993570294320398402),(873,3219787),(874,297137347494716228791800496162),(876,1777756),(877,828762947153240211),(880,3187027),(881,11879686190),(884,80273610948638),(885,1035908187906162790),(892,56631426211878),(893,981886983817388054),(894,7584153677),(895,80273610948720),(896,297140974714950986839901093940),(898,702641815480746012),(899,1116972981198831736),(900,7674638264415596781703),(904,684627416971264024),(905,1121530463204868153),(916,7181500446),(920,9445561685801060458526),(921,16442425403),(935,136353804386393),(936,544750745893543643508466991252),(943,77380439978847096849219753),(947,15704326174),(949,1121523865060548665),(950,1121523315976626377),(952,819735405792378934),(954,837749804301860922),(955,633900564712543781512793440455),(957,963869287847886934),(959,981864992377716826),(962,1026919683100868776),(964,3959881757),(966,1026922431947088043),(968,2454431560583041301546289728946210),(970,788223404419375153),(972,8486502191233452327059),(974,123615875086320927760424974),(975,1103484725191131290),(976,102158438020456770957393938),(977,1049434931854647462),(978,134702725243034),(979,5839167568),(980,68916963058801972490772634),(981,63228495716405),(982,66528171753532),(984,15089945614031377539106),(987,13724918085474601885748),(997,963872582959571002),(1006,8634076146022420430995),(1009,30225580726326076834594847),(1013,1062978718434410635),(1015,136123914096138964260731154650329780404230),(1016,62127373410335),(1019,68915671624569631903293579),(1029,1035926881885814886),(1035,15369650290),(1040,102815948193838),(1047,7583907910),(1048,16644243548),(1049,50031738740758),(1050,102816283074587),(1051,1094503917638443206),(1052,544999334170386520),(1053,100617260703894),(1054,824191721117311002),(1055,1058448728514699406),(1056,584376615431939793531317059724),(1057,1058448728514674830),(1058,463901001410535466),(1059,102814672461867),(1060,828762948495417479),(1061,7583760431),(1062,119857237327965),(1063,85769423659067),(1064,15053020595190887972934),(1065,8523395679932774555783),(1066,50031738740750),(1067,8120885328),(1068,544997683292143664),(1069,66528037437488),(1070,1044962121572802695),(1071,1094477525801844870),(1072,66524144877606),(1073,136355885252793),(1074,119854083170394),(1075,1062978716488294539),(1076,30238650343438),(1077,7674638253419138211976),(1078,483384),(1079,1044962122311065775),(1080,9445854489604284416153),(1081,77380439978838847558844568),(1082,999917878962176135),(1083,707150362641645626),(1084,2028448957264014187371642338213922),(1085,1040432131049119914),(1086,1094495120471548102),(1087,792729753295634571),(1088,824242854582894678),(1089,1040432131183337622),(1090,136345415245854),(1091,1117010367546597430),(1092,9445854496201354182809),(1093,77380440028378443594170535),(1094,16616688715104353277841031299877453839),(1095,14315123807345938333762),(1096,1094477526070411414),(1097,16309330098),(1098,8929282597447173267625),(1099,103366643826827),(1100,8191340775807120490643),(1101,824241204979908742),(1102,19940712101622899919530775388484861986),(1103,8117288054694580748427),(1104,1094504467595583658),(1105,1040432131049119886),(1106,1044962120432017583),(1107,1040432130981970062),(1108,393245),(1109,842269348726947979),(1110,1777744),(1111,1053905541636317214),(1112,1116992773615460380),(1113,116560246309013),(1114,66196252509633430609363084),(1115,16309330130),(1116,1035930179346415643),(1117,102815947284495),(1118,842274297670213779),(1119,47832447049742),(1120,129206173802669),(1121,1058470171877449900),(1122,8634058113479887675422),(1123,792727553399939208),(1124,136351858475181),(1125,102816753819802),(1126,7969822186296669536399),(1127,91268995489841),(1128,2170465435547780508135207559380998),(1129,1117012566570369140),(1130,810742502202245148),(1131,15052993573043099418649),(1132,9445854480806043885734),(1133,1117021357562339383),(1134,8633913992245169733770),(1135,8191340769209178357914),(1136,4026916894),(1137,100616656593031),(1138,8670987639772255961227),(1139,463901001343385614),(1140,463924643527843887),(1141,129207784136843),(1142,129207784038539),(1143,8191345281055680061587),(1144,103915594293390),(1145,517946946456313882),(1146,96218610188303),(1147,12027736550504988753992),(1148,8191340741713736687638),(1149,7416487435123968778406),(1150,62129588371516),(1151,1094495120404332698),(1152,62129588273200),(1153,999917328870465671),(1154,297137347494756763937762803746),(1155,136351858401432),(1156,8523413698176286384262),(1157,127005874855996),(1158,409860005374976025),(1159,73450729886136376067539078),(1160,8929264580848835207334),(1161,2028404386284037923462673126735878),(1162,8633918497494601515146),(1163,9445854495102983667924),(1164,62129588273199),(1165,1094477526070509718),(1166,1094477526070542490),(1167,702623118480785439),(1168,8966117539351138853014),(1169,1121521666105114777),(1170,133605831188693),(1171,8966135555399117086874),(1172,1153058410180837545),(1173,968375087236817043),(1174,38386083235676937295177860797729988636),(1175,10402127894),(1176,999919527894032538),(1177,824256049930616982),(1178,1094498968359362743),(1179,124807925784691),(1180,100617461899411),(1181,66528171720760),(1182,6107578442),(1183,517964540790104090),(1184,481939042305794095),(1185,1099011915513651410),(1186,8634076146574324023500),(1187,458781),(1188,7583907854),(1189,62129588420682),(1190,109412682498185),(1191,15704367134),(1192,128108541313191),(1193,481935743770681373),(1194,58830449500202),(1195,69823878608786598065922194),(1196,134702725243050),(1197,32437673631766),(1198,68916704768357243251392650),(1199,6107512858),(1200,3154370586),(1201,851278747542053002),(1202,1099011914909311159),(1203,7852228661),(1204,7674638263315548192904),(1205,1094502817254269082),(1206,62129655570505),(1207,925788),(1208,999919527893614680),(1209,1040455773166362759),(1210,7584186472),(1211,1117026313418997970),(1212,62871522110316104769536140),(1213,63779258589275),(1214,3959832618),(1215,3691380761),(1216,720925),(1217,8966176086144348250251),(1218,396364600662482975),(1219,828762948696744074),(1220,991305),(1221,8965964399369407094918),(1222,47832447049754),(1223,116010826260627),(1224,745560),(1225,7674638263316823261320),(1226,517972787932577842),(1227,9482747978299311702166),(1228,69823804974938738677637293),(1229,986403780672307288),(1230,62128245694478),(1231,69521204589670402100478086),(1232,297137347494716231541116469282),(1233,925787),(1234,1785886),(1235,56630755123282),(1236,1777755),(1237,9445854489055267061929),(1238,7584178224),(1239,14160715850),(1240,7584186415),(1241,7583932464),(1242,2031838),(1243,74962440756647601322213550),(1244,8486331036855090659496),(1245,745552),(1246,936841642433953932),(1247,745549),(1248,1044962122311319752),(1249,5192913426124863505728079415009431),(1250,1121523315976364201),(1251,1121529913046130869),(1252,8191340772507713495179),(1253,1062978719844090060),(1254,5050919224414168924528865281761430),(1255,1810545),(1256,98967590600816),(1257,1121529911972389045),(1258,1121529911972421813),(1259,14351864159359312584726),(1260,136354072559709),(1261,62129319895114),(1262,111608014364759),(1263,133605831123122),(1264,391843957598208031),(1265,19109802629869004883880629267339690015),(1266,123615875086320927760302090),(1267,1842027227269890082),(1268,2028456387322249135360833805762570),(1269,58829979246621),(1270,73450471757835527735664806),(1271,1121529913046376658),(1272,9150679551831715512498),(1273,1450040),(1274,12507189738243388162054),(1275,806238351946498182),(1276,579424854020289055635369484460),(1277,145657470096019569166547312004427082432546),(1278,1450044),(1279,8523395679382683443335),(1280,15637995687),(1281,58830046847058),(1282,1121499123901980838),(1283,129207784677578),(1284,83571004612638),(1285,1121529913046393045),(1286,792729753094414482),(1287,134704335896755),(1288,981870488257912892),(1289,1094484123408851079),(1290,999917878961684551),(1291,1094477526070321287),(1292,655437),(1293,63779258589244),(1294,279807395206457740615961870370),(1295,62129588469840),(1296,8120885277),(1297,999917878961135639),(1298,9445854480799935987769),(1299,999917328870269063),(1300,842273746773524627),(1301,58830449516621),(1302,66528171884636),(1303,128648967929870),(1304,63779258589276),(1305,13429752164797094002764),(1306,539769061058762446553242501160),(1307,33853022344527157685223464),(1308,1040455772226838663),(1309,74962366992199753001500882),(1310,48384350699527),(1311,1094504467595583690),(1312,8191327264457341984921),(1313,9003105606937009897652),(1314,6241755206),(1315,123615616849935886723506194),(1316,102158438020457321854566470),(1317,2312449737668461176812097617018914),(1318,77682450086326068823122067),(1319,851282596369686674),(1320,925784),(1321,102158511920029105136517204),(1322,9445854495651665469621),(1323,544998784414605404),(1324,8966104026352293486731),(1325,12175328519692197920838),(1326,8670969634721742938251),(1327,75263565325826098019377288),(1328,1094498968963309715),(1329,127008761258150),(1330,842273747780214938),(1331,71636972226331059042861204),(1332,8523395679932774531207),(1333,1089975025887764626),(1334,8929066404872709161106),(1335,1026919682966675627),(1336,9187577549626411516057),(1337,63475173277808086433841299),(1338,101167351947411),(1339,1012654900665982928595003195398),(1340,483376),(1341,828762946549137542),(1342,102265051357276),(1343,1094477525197996179),(1344,837755299846488091),(1345,599233709365912283561411625098),(1346,1094477526137757862),(1347,1099011913835520147),(1348,1026942225773822109),(1349,262473513392659557448776220682),(1350,2150183033198864495656684560629826),(1351,1089990971155439762),(1352,134706416558269),(1353,655389),(1354,8560329705972183711912),(1355,8929061901822569136274),(1356,9187519002281500024982),(1357,8412544060560386654376),(1358,1121523314097250473),(1359,1121499123834757255),(1360,517961790601289747),(1361,1121521666105204940),(1362,85215842394137),(1363,9445854489604351516841),(1364,2028439052534552579656995739648006),(1365,129758144053347),(1366,7584178280),(1367,40686628233247),(1368,9187519004481060266153),(1369,130304208887976),(1370,409857804741091353),(1371,9445854496201421283481),(1372,14831943740),(1373,5839126553),(1374,601709589444483044662576472214),(1375,9445854489604351402137),(1376,9445854489054595588249),(1377,819754099772031030),(1378,66528037503032),(1379,62129386946607),(1380,517963990832963654),(1381,8965964399368870273158),(1382,8523400165938068603033),(1383,7584153647),(1384,1094495670428688586),(1385,990912328974688403),(1386,96768768655499),(1387,116009685147786),(1388,2150183023526277184971203076702218),(1389,6936818045462168944774),(1390,1094503917571096746),(1391,1035948325248360595),(1392,8634076146022420242579),(1393,299615645683329272013247643682),(1394,83571004375070),(1395,123615100291544634567647238),(1396,753717),(1397,14315123789751940145186),(1398,122407096840658888262115334),(1399,4026966041),(1400,3959857177),(1401,14905419600110645796898),(1402,102816485294234),(1403,133605831155925),(1404,127005405601927),(1405,8670956099179688181899),(1406,1058449279075868826),(1407,1094503917571219669),(1408,999920078253801619),(1409,1044962122311000233),(1410,8670987648019666911370),(1411,1058470171877130378),(1412,1094478076094660755),(1413,8597119583838906024076),(1414,633900564675645773271126171828),(1415,601707171482019217629267410998),(1416,1121529913046163637),(1417,1040428282691272873),(1418,103366643761299),(1419,50029859676174),(1420,77682671357171415649665174),(1421,129208119345182),(1422,8486475169636828995731),(1423,69823878784448976383066262),(1424,65289668897444495090720903),(1425,103915862761628),(1426,98416425255046),(1427,8966135548799832473746),(1428,63778855542829),(1429,8486502191235264069766),(1430,68916852234211894783967389),(1431,1094498968963571890),(1432,1094498968963571893),(1433,75264561531088465625989273),(1434,73450582456316567458594962),(1435,8929066404873044705419),(1436,1040432681274695830),(1437,788210208669253766),(1438,8523413684433464967302),(1439,15906611372),(1440,601708682971479263127449272524),(1441,140752857792632),(1442,11031603344631304355874),(1443,2292159898610926742703633380810786),(1444,75264635318065311360942248),(1445,1058470169796755610),(1446,127008760782983),(1447,66528171851832),(1448,8523395679932774949014),(1449,1058448728581857422),(1450,986403777450582091),(1451,522480785875066930),(1452,56630687907854),(1453,129207784546474),(1454,1035889492785446926),(1455,1785944),(1456,7584153648),(1457,56630687957006),(1458,3154370582),(1459,8080502667232071082118),(1460,43985163116575),(1461,10469900376),(1462,100062806736950),(1463,504450990779850802),(1464,936845488912662543),(1465,163425616307353245215308726278),(1466,837768498281513018),(1467,8412526042313250930856),(1468,98967590600734),(1469,62129588363278),(1470,846779546095444138),(1471,846779546095444141),(1472,128104850071694),(1473,788225053955416210),(1474,824256600088977543),(1475,9150679559526753444023),(1476,102816283992218),(1478,1040455773099180166),(1479,1094503917571063974),(1480,1094503917638443174),(1481,102816753819818),(1482,101716571013289),(1483,127008760971335),(1484,9445854496201421332651),(1485,842269349196808334),(1486,1116978479696125980),(1487,1117015313335664729),(1488,833266548525547670),(1489,7584178249),(1490,58829979648070),(1491,58829979648014),(1492,73450730043779953600913542),(1493,8634076146023963771018),(1494,968374537145409671),(1495,14631010397),(1496,8486321992267675230262),(1497,8966104026350548803723),(1498,94012204007450),(1499,96768768688267),(1500,102816149790859),(1501,833262699832221838),(1502,8670987648018593210506),(1503,1058470170803527855),(1504,1058448729185837225),(1505,1099011912359174291),(1506,14630469713),(1507,117657945956491),(1508,1040455770549117063),(1509,96768768680071),(1510,6899893028269067485214),(1511,96217066496030),(1512,792729753094504583),(1513,15906709713),(1514,96768768532615),(1515,9445777918512933830745),(1516,1515580),(1517,9445854496202360815783),(1518,77380440023882540548260007),(1519,1293597046426616812937545711566062309217730594),(1520,8670969634721742692491),(1521,9187573043827760636039),(1522,134702725259445),(1523,130303873360038),(1524,8633913992795529773222),(1525,1053944579802652841),(1526,8228225256203448934566),(1527,1810649),(1528,122516108784774659316484577594770813239302),(1529,14630494238),(1530,1094503917571219657),(1531,999914576467411037),(1532,12214476854),(1533,1121523315976298665),(1534,986391134678147211),(1535,1026919682966642856),(1536,8597119583839509921932),(1537,100063678767134),(1538,75263159357832243644145800),(1539,1117026313418735794),(1540,73146875099735434166681735),(1541,3209985700644453081103),(1542,517972787999858726),(1543,57181517570086),(1544,96218407903247),(1545,119860794843274),(1546,103916131229846),(1547,1058465771280498856),(1548,15772459226),(1549,1058442681065398287),(1550,77380440032864450968412310),(1551,62129588420650),(1552,96768768565387),(1553,1117019716348870822),(1554,73448995856160252102828170),(1555,9482684926257677164683),(1556,824254950284607626),(1557,9445854489602136907926),(1558,129207784276138),(1559,9150639029324163661929),(1560,8412526041763293757582),(1561,1116991675178483832),(1562,70730536269184798213693594),(1563,58829979664410),(1564,1094424741257109535),(1565,1058449279075877039),(1566,981870491076845706),(1567,128103306305670),(1568,6567734527056520831059),(1569,8043618171432042995739),(1570,968375087236792473),(1571,522480785270988887),(1572,124806650757288),(1573,8412557571359201657000),(1574,1026919682631073959),(1575,117658214400080),(1576,133049028092016),(1577,1117012564825276509),(1578,11745468555),(1579,7859263338288086687922),(1580,544999334170386488),(1581,1099011914909573335),(1582,1094495120471548039),(1583,123615100178952994481725446),(1584,1012654900665982928595003260938),(1585,8191345281055143190685),(1586,8670969634171383144587),(1587,981886983817388046),(1588,1058448728514674823),(1589,1094478076094898346),(1590,1094477526137757831),(1591,68915671629080378624761991),(1592,1049464069583937707),(1593,85222285762590),(1594,68916963067816319242567830),(1595,96218878656654),(1596,1044962121572728967),(1597,8634121186418619629703),(1598,30226576909058900492615714),(1599,96218677297291),(1600,119859250954254),(1601,842270998598623371),(1602,123616354679158742884614178),(1603,14630453278),(1604,968374535332282392),(1605,129207784317098),(1606,999919527893614667),(1607,968375087236792467),(1608,1040432681274720431),(1609,122609976180766),(1610,8080516174183870578843),(1611,133606165790750),(1612,127001244287006),(1613,517946396499173398),(1614,8375664084311025746090),(1615,1121521114201645228),(1616,1094495120404078731),(1617,810742502202212376),(1618,1053941280395296874),(1619,824254950418882710),(1620,846779546028318867),(1621,1026919682631098536),(1622,9150679560625795203240),(1623,828762948898177171),(1624,981870484633411611),(1625,981870484633411598),(1626,62129588420699),(1627,69519950035413761118060678),(1628,102816082665611),(1629,1116994972370567226),(1630,70729023428980979902242951),(1631,1058470168991449230),(1632,9003105611887832391855),(1633,5030644245775778653231108641431727),(1634,8633895931661399801870),(1635,8966144560948835467414),(1636,100617059377294),(1637,391843957598109727),(1638,67103352950441142341681286),(1639,1058470171877269679),(1640,7583793199),(1641,4026982425),(1642,90068884541281916531621932),(1643,1941645),(1644,968367938397724810),(1645,2213875032562933686298),(1646,140754200338648),(1647,6899911046515867697290),(1648,837769598330101899),(1649,1121496924475957398),(1650,1040455772025577647),(1651,9482720949007181078678),(1652,25841342136351),(1653,129207784276011),(1654,1824012830908153922),(1655,1058470171944280203),(1656,1837523629790265410),(1657,129207784399023),(1658,8965959891371263647910),(1659,2434178864865948503446680240529442),(1660,1094498968963342483),(1661,90068884532268669761585190),(1662,91816201084998),(1663,1040432681274515591),(1664,74961924229782645666807942),(1665,1058470171877408940),(1666,6863017558368784269427),(1667,1040432681274704047),(1668,846779546430816403),(1669,515043509127732054867246694534),(1670,2434136767347830231678982132613144),(1671,102816485187731),(1672,9150625516330419536014),(1673,8275485592711739642850351350562826),(1674,1058470172213043413),(1675,824258249557745814),(1676,1022419930287661190),(1677,99740291233323433438314569),(1678,8966117539901095764115),(1679,8043600154838469697559),(1680,129204428857483),(1681,1058470169058599051),(1682,1040455773099180175),(1683,96768164479022),(1684,122606016241750),(1685,828762948562706567),(1687,8120926293),(1688,117570471193471488694116358),(1690,1777777),(1691,8966135553199758000274),(1695,792729753094307879),(1696,53199193189111658608508943),(1697,102258474082319),(1698,117570471175457090184601610),(1700,30238650253319),(1701,925725),(1702,1450043),(1703,7583785007),(1704,8043627195683594010770),(1705,62129588469808),(1706,16616688732437931716369072554770653190),(1707,13060808272824979218470),(1708,981883686357368922),(1709,7785373756),(1710,481918149437308975),(1711,67128468243458542767206983551720685602),(1712,950361788171845811),(1714,1004420377198420115),(1715,1515579),(1716,9445854489053589069977),(1717,8966176092743229816966),(1718,126451354099783),(1719,737847023942380556471868178476),(1720,517972787932512298),(1721,1116994972370542650),(1722,19940691821695221934719340174572306466),(1723,1094501718413795543),(1724,50031738871839),(1725,8929061902373466005673),(1726,11677196310),(1727,1094503917571096749),(1728,14631010392),(1729,10469900381),(1730,1277982),(1731,1515697),(1733,282270278373146871828672757766),(1734,842272098311438490),(1735,1548336),(1736,10133823519),(1737,47832447180831),(1739,8191340772507713200275),(1741,1117026313419038930),(1742,136354072854680),(1743,10402258975),(1744,7181394002),(1745,8634058110182427525202),(1746,1094503917571121322),(1747,8043744286519219970071),(1748,10133692442),(1749,5839069206),(1750,65289927079803932852248712),(1752,1022435325195247754),(1754,9187505471138766872729),(1756,1153058410180575324),(1757,1825580289944514910987658006249487),(1759,842268248410013742),(1762,102816082665614),(1763,12214534198),(1764,100059182391311),(1765,806240550365814922),(1766,70726329902555008782991400),(1767,824254950418858126),(1768,136904567415000),(1769,9187451419145870164116),(1770,414381199336103967),(1771,68916815309192502525001883),(1772,463901001410535438),(1773,1040455772226789511),(1774,8191340772507913543702),(1775,1062978719373934731),(1776,837732760126152755),(1777,1117025756011757624),(1778,10469900336),(1779,10469736496),(1780,7181393946),(1782,3154403342),(1783,134702188167317),(1784,7583875086),(1786,16643981400),(1787,10469900349),(1788,10469441583),(1789,981870488190181403),(1791,8120664119),(1792,1058470170803527819),(1793,753694),(1795,66528171753501),(1796,68915671624570731414888598),(1797,136351656149022),(1798,32437673631758),(1799,8043618171433854951451),(1800,129206173646957),(1801,544997684500291664),(1802,2250768515762013560846),(1804,633900563716221425554539389082),(1805,6107537434),(1806,544998784414605372),(1807,8121000024),(1809,119857237680263),(1810,1062978719844090065),(1813,792721504743784529),(1814,6899861494274374975636),(1815,102815948316811),(1816,1040455771018895529),(1817,1548344),(1819,117657945636953),(1820,1053962165746876476),(1821,963872585039945786),(1822,963856092365529116),(1824,126449676247070),(1825,842273747645841542),(1826,788225052344705162),(1827,9150625516330956480680),(1830,1121496924341788841),(1831,9150548929847785488473),(1832,136353804058713),(1833,1117010367815032890),(1835,968376736571383955),(1836,68915671633582329186009230),(1837,1094492919300546707),(1838,129202415288454),(1840,7674638251770004988040),(1841,9150625516333036855462),(1842,119856968695832),(1843,8120655897),(1844,14905419604508893634594),(1845,62871669612204502398615688),(1846,71031291808897980798419078),(1847,3959816237),(1848,8929174493463661822102),(1849,62129588363324),(1850,6936818045460759527558),(1851,842258351797813276),(1852,6789108968389319221384),(1853,6936682921528952782988),(1854,1053962165746810910),(1855,66497856869826268782346380),(1856,16643981404),(1858,7718191139),(1859,119857237147736),(1860,8966158069546815512711),(1861,1058470168991449227),(1862,129207784300683),(1863,544986688108601400),(1864,7416487435122425118868),(1865,8120926295),(1866,999919527894007901),(1867,133605830647955),(1868,100609273618458),(1869,129204361732238),(1870,1053892896446726170),(1871,128657490427930),(1872,616563963369134864528970277043),(1874,12483526717),(1876,1094498968694833299),(1877,1094498968694874259),(1879,128108541304966),(1882,62129588224042),(1883,8634058061797875220506),(1884,999917878961627271),(1886,136351656140830),(1887,8120655927),(1889,414381198933450783),(1891,11677196303),(1893,663582),(1894,136355885252661),(1896,136351656902704),(1901,819716706913165326),(1902,100065759592462),(1903,73450656103665879947215002),(1904,30239724134425),(1906,6899875013319594303622),(1909,8965964399369407144070),(1910,6826088033726422433932),(1911,8633913946610403524666),(1914,127005338452137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2560127 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x187c3138a0b11a5 0x2e2e1a4855108de 0x55c0a9805102fd 0x5c043856e82a7) (w 0x2e041a54d2d9926 0x24244378b390112 0x24264b981e3033a 0x2e7a3a8c75102f1)) (q (w 0x12342ac8d731af2 0x282c4ef8909002e 0x3aac1a485a50aa2 0x399c3e649099716) (w 0x24244ec852f0e3a 0xd2650585510692 0x76413e8dc51959 0xdbc13ec6a716fa))) (q (q (w 0x217c11a82c31ab6 0x8d4161827c9213 0xdbc50d880284fb 0x217c484880104fa) (w 0x189c50583b112e6 0x154468a846f0c3e 0x9f64ef83490b4a 0xb0c13e806711a5)) (q (w 0x282c30f86270692 0x9f62a8846f13be 0x2cf40ec81711b39 0x25dc42f84c30b42) (w 0xb0c6bb827d0aa2 0x2c0c10680ae8693 0x196c26740af83b2 0x2ebc4b743b18c3e)))) (q (q (q (w 0x174c2a5c54b0b4b 0x1db442f83b302e2 0x9f42a883491562 0x32e442f43499aee) (w 0xd246bb878500ce 0x2be1a48067015e 0xd26037838702f9 0x2c5c0c28735024e)) (q (w 0x154477087b91176 0x5f22e9c2c30856 0x234e1c3806f02ba 0x21c4698b170e15) (w 0x33c21585d30e3a 0x77c3c282c704fa 0x5c1e585a11aee 0x1544057897300ce))) (q (q (w 0xc240818c8683bf 0x77c38687530606 0xf2c03385a1038a 0xa7c16180af12e6) (w 0x30dc64b40af8aa2 0x49c61b41df8eb6 0x2ab440145d39712 0x14222e9c5a30ba6)) (q (w 0x49c2e988010222 0x16642a884571712 0x41a2e9c6250986 0x2e242e988eb0462) (w 0x16642d08207189a 0x154405786250986 0x8ac5c140af9aee 0x174e08a8157167a))))) (q (q (q (q (w 0x18a469c05b18ed 0x1b459e88d30112 0x16641038c4d0006 0x25840ef406d8b42) (w 0x234e68f818683bf 0x234c09d852f1ddd 0x1ca464b4909810e 0x1ca448481de8e53)) (q (w 0x1b40d941df8b46 0xc5c2e9897312ae 0xecc26286210cba 0x81c626827d0eda) (w 0x130c2d08d770b32 0x1544057862508f2 0x19c0ef801680db 0x197418b845700da))) (q (q (w 0x130c2cc84c50c42 0x1b62a880af0c4a 0x19c5a6802312d1 0x102411682530336) (w 0x1b46bf8da50846 0x313413e876d0766 0x16846bb8599040e 0x301c31284790986)) (q (w 0x97c5e9809880db 0x23b411980551142 0x21ac0be41df9afe 0x49c4b089a48847) (w 0x5c215855102fa 0x1f5a2e9cd2d00d6 0xa44394c8031af2 0x2b943b4486b872e)))) (q (q (q (w 0x19ac2e9836f10d6 0x30fc0ef8681096e 0xc2c53d827d019e 0x35dc0ee878503ce) (w 0x78c0338a0f002e 0x166423c82c90b42 0x1544057806d0986 0x1974264831883bf)) (q (w 0x19ba261c59b0b42 0x174e34084bd0b2a 0x174c2ccc3b10b31 0x187c26183110616) (w 0x187c036827d0c86 0x39cc3eb44c383be 0x21ae1aa87cd0faa 0x1f343ea89530e6d))) (q (q (w 0x2ebc01c886d1213 0x254c0c5875092a7 0xc742158551068e 0x25a6116810692af) (w 0x15440f485d312ae 0x21ac1bb859c83d3 0xa0c048821702ee 0x1e40398299086e)) (q (w 0x10442158be711ba 0x21c64040738aa2 0x432048c551118a 0x96c0b6844916d2) (w 0xfc048807502fa 0x1cc0338017011a 0x23468540738856 0x25a4260825300ce)))))) (q (q (q (q (q (w 0x166c0398d7f020e 0xecc2cc83b503d2 0x25dc558876d0f0a 0x2474b80b50176) (w 0x77c2618b27000a 0x35dc057806d053e 0x3982036c27d0aa2 0x97c5598b0711da)) (q (w 0xe9c1f383f11396 0x19c34081b70b7e 0x1dc21a85d880e7 0x63458588c70a06) (w 0x230c033820d0426 0x19740398c17185a 0x15440368681006a 0x2be4b78edc8123))) (q (q (w 0x41e0388cd71395 0x347a0b6c0790132 0x2fcc0c381df8a5e 0x2440b680af03d3) (w 0x230c60b8213041a 0x1b42a8806700e6 0x1ce34080350cba 0x200c3eb890d0e4d)) (q (w 0x2be3b280918f86 0x5b62a881e912de 0x305c0f4c22d055d 0xf9e5378c8a84bf) (w 0x5b62a88ccf02d9 0x342260cc711915 0x1f5a261cdef1d52 0x130a2ccc80310aa)))) (q (q (q (w 0x336409081230316 0x1a0401a827d02da 0x2e046168ad500f2 0x97c0db82070426) (w 0x196c32e80730982 0xd42a88c1900da 0x10a42ec40738d02 0x1e34645416d886a)) (q (w 0x84c5dd825e8427 0x30641f342139832 0x113c04843e78aa2 0x21c426a855d1d96) (w 0x154466786810cde 0x11e458e8624886b 0x13040458e5c8983 0x197c1098d03074e))) (q (q (w 0x6dc6168239086a 0x1b42a883e704be 0x10ca109c681006a 0x30b410b831d1096) (w 0x338411e43e7836e 0x33c0be8d80886b 0x10d4163835d06c6 0x19bc26a84b70c4a)) (q (w 0x30b4681816d07ce 0x10ac2a88681036e 0x5c033806d04fa 0x1fc464943e78426) (w 0x454067817d015e 0x9f42158551000a 0x26221ac01700ce 0xe9c21a808d007e))))) (q (q (q (q (w 0x16ac71289cb07ea 0x954119825704b2 0x305c033823104a6 0x2a8c439408d8aa2) (w 0x19c1f3808d16b6 0x306434080730426 0x5f46ce40738aa2 0xd8c0678d0302da)) (q (w 0x2c1c4b180670462 0x290c23c849d199e 0x1cc603864312ee 0x1ce13e842b0aa2) (w 0x26dc1188a9f1955 0xb0c4b28b070336 0x82a046cc19093a 0x23ac476817d031a))) (q (q (w 0x340c11e838902da 0x19c067842b1186 0x1b40398eab011a 0x7a0b6c55104fa) (w 0x38944e5818d074e 0x95c12c815702fa 0x6dc12982550466 0x19c067842b02da)) (q (w 0x1b40398eab011a 0xfaa00fc55104fa 0x154131817d031a 0x6dc00188eb11da) (w 0x2c1c2f085db1916 0x19c067801f185a 0x3aac13e842b0aa2 0x8b465f401f80e6)))) (q (q (q (w 0x34c03c8dcf182e 0x1cc64986fb18ce 0x1562a8801f199e 0xe22046c8eb02ad) (w 0x41c0be416d8a66 0x9f421580cf00aa 0x333c0b68eab011a 0x156039801f0aa2)) (q (w 0x305c1168e8b160d 0x7c02a80f5194e 0x189200fc55100e6 0x24ca02ac479058e) (w 0x44c00b40738402 0xc644fc8260811b 0x7c0dd81b7150a 0x21c4258598820f))) (q (q (w 0x27e4089c017021a 0x6dc18e833f170e 0x13dc2cc416d8376 0x5c2a8810d010e) (w 0x24d4262890e8417 0x7140ed81d50416 0x24d20edc01f00da 0x834083420b93da)) (q (w 0x18944bb830d0cde 0x9f434084bf098a 0x5b418c410783b6 0x15440ed810700e6) (w 0x33442cc4107803e 0x76e043836f02db 0x1ac1ef810d0846 0x5f2035c1b3079e))))))) (q (q (q (q (q (q (w 0x1d40edc10d03b6 0x1ac08a83c70766 0x154400f806d0856 0x2534755827d019e) (w 0xac0d9406b820e 0x1ac00b8ad5050e 0x197c1a08953099e 0x22dc30f89770f0a)) (q (w 0x3aac00f827d0aa2 0xc7418d820b020e 0x3914143406b8632 0x33743c2811315aa) (w 0x3aac00f85510d02 0x12dc18c831d020e 0x1ae18d820b00d6 0xa1a03ac3f31081))) (q (q (w 0xd2c0338ad51b96 0xc6c0838eab00d6 0x29e45ba406b8632 0x84e02b81568227) (w 0xc6418e89f300d5 0x84c144808c80d7 0x2360be815700ba 0x3984470807902d9)) (q (w 0xa0c1f48017164a 0xdbc12d82550b7e 0x1b4215806f011a 0x34c1058551003e) (w 0x22dc3c28eab019e 0xc343378c3f020e 0x13144bb84bf0c4a 0x3e407a868104fa)))) (q (q (q (w 0x8ac144408d80d6 0x1bec649416d91ba 0x82c03580d3011a 0x1314312406b8aa2) (w 0x27cc142408d8622 0x34b40f081990456 0x224c18b8c4d063a 0x1ac04681071d56)) (q (w 0x82e00f856f00f2 0x34b40f0845b1b45 0x1e40c6855108ae 0x3534484423d8ade) (w 0x4c43ba4261850a 0x8ac382877f001e 0x1e1476381e104c2 0x1e4105823d116e))) (q (q (w 0x3aac00f8c930ade 0x15445d7806b020e 0xfc430d899e8263 0x297c16b84f510e2) (w 0x9f434086430682 0x19c0f0808d00da 0x280c6ac420b80d6 0x24c5db822b194a)) (q (w 0x115c25b811f0242 0x188430f81990616 0x4c403381e10416 0x9f42a88baf01a2) (w 0x2340838eab003e 0x25f45ba413180d6 0x82e14f82170456 0x14bc3ff8e131005))))) (q (q (q (q (w 0xa2c14c8112847b 0x21543ea4113850a 0x44a130c7631002 0x18840cc820b0112) (w 0x19c0f081071d56 0x3abc267411380d6 0xb5c27a88710c36 0x78408986430682)) (q (w 0x1b413e868100ce 0x55a089c06b011a 0x23c4142817d0456 0x1ba442a877482af) (w 0x82e03c80890efe 0x55e037829902ad 0xc2e6e884b7116d 0x55e0f0820b02ad))) (q (q (w 0x5c0f6811503b5 0x313408ac06f02ae 0x1b421585510616 0x4c40358107003e) (w 0x3aac13e8113019e 0x2dd47338c3282af 0x33c0ab81151946 0x9f421581310226)) (q (w 0x3aac2a8801f00da 0x432089c06b020e 0x78410b801719d2 0x5c41c3819918d6) (w 0x7b208acc4d038a 0x4540a88e231906 0xb0c4488581189a 0x1ac046811312ca)))) (q (q (q (w 0x1b42a88eab020e 0x254140406b803e 0x96412b80750892 0x6fc0db8299055e) (w 0x1a040db887311e2 0xaba03ac5510856 0x1d44a883e91326 0x190c0028b27096e)) (q (w 0xc2088dc51486 0x8c01480310aa2 0x1ac0db81eb03de 0xa6413e806d003e) (w 0x6dc036806b03d6 0x2bc50f872480eb 0x336423c83b0811b 0x22404582af196e))) (q (q (w 0x234033816d0532 0x1b42a885bf07c6 0x190c03a81b7003e 0x168c13e806b1486) (w 0x2560b68016811b 0x40405784910ab5 0x1ac00f8551011a 0x3a5c109408d8b46)) (q (w 0x1e40438094820f 0x7c2a8803918ce 0x2d4312403980ea 0x82c12a847902fa) (w 0xa64037808b0506 0x5b42a881070856 0xe601c8075003e 0x1d606780b51d51)))))) (q (q (q (q (q (w 0x113c04688ad10e5 0x190c01c8067015e 0x9f42a886811486 0x63201cc1b700d6) (w 0x1d401c842b0692 0x38b42a5408d84fa 0xe42a8801f011a 0x156a03ac27d00ea)) (q (w 0x22ec0c2408d97e6 0x7c03a81271d3e 0xaba03ac0390aa2 0x1d403382290532) (w 0x1ac03681b70072 0x2b5404581b08073 0x1d6033829b050e 0x115c45b87850c49))) (q (q (w 0x32946ac83fb127a 0xe42a8801f00ea 0x22dc618407580aa 0x61c00b845700f2) (w 0x3641fd8b65127a 0x32946ac8b791946 0x21a43b840959586 0x2f3403c808b0e22)) (q (w 0x2be14d828715aa 0x1c941fd89490e4d 0xf0409e40cf8e3a 0x39f40ac80ad088e) (w 0x324c74f83fb043e 0x1d5c3ad876317e6 0x239c0c980cf10d2 0x56434d40cf8aa2)))) (q (q (q (w 0x3a7c042807f1cfa 0x1d5c3a68bf31926 0xb4c6c541078aa2 0x33c04381068227) (w 0x1d847708722819f 0x25243e140cf819e 0x1ee43e0808707f6 0x5c2a880cf0ea6)) (q (w 0x25402a834d015e 0x7c035803900ea 0x343203ac55100da 0x169c2a1823d064a) (w 0x1ee4528844f155a 0xe843be87fb0ffe 0x179429785390a7a 0x11a204ac96f0222))) (q (q (w 0x142c1ec80ad090a 0x14bc4c889bb127a 0x204440183fb137e 0xd343048095104a) (w 0x15442528075038a 0x1d6035801f00da 0x32946ac897b13a1 0x28d44b687fe812b)) (q (w 0x286c3e6837b06f2 0x14bc29c853d0bca 0x2be0f8896f0222 0x2094401813b1bd1) (w 0x2bc3eb8765019f 0x290c3138551012a 0x7c035803900ea 0x3d4653401f80da))))) (q (q (q (q (w 0x300c3b4403980ce 0x1b616f87b280d7 0x1f0c03ac3271059 0x2be14c8b7e812b) (w 0x1232083c01f1892 0x456033801712c2 0x15440578369024e 0x16fa057c01f1892)) (q (w 0xd1c335866909e2 0x10a420641318d02 0x14613280510bba 0x2bc16185690261) (w 0x7c30c810700ce 0x2bc4b0810c815f 0xda40938107002e 0x15744dd8b9e815f))) (q (q (w 0x83c4d18d1e820f 0x325a098c55116ca 0x4c409ec75b12aa 0x15ac03380170aa2) (w 0x2bc10b82310452 0x7c1618c490abe 0x20c43408db8815f 0x4c62a88baf068e)) (q (w 0xa0c0148cb9033d 0xb1c098806711e2 0x1864591835d0586 0x7c62480af070e) (w 0x133c27a8978815f 0xeb431183cf0c86 0x103461e8479074e 0x388c02f819f1826)))) (q (q (q (w 0x1441c3825b1182 0x1544118856906ca 0x7c62480af1712 0x5c4b08c9280a3) (w 0x2bc5c481270263 0x324a0abc01f1892 0xd944788079030a 0x2e2409381570452)) (q (w 0x55e00f8c49015e 0x19ac30b8da9099d 0x10da0edc10d0d02 0x135455181eb8906) (w 0x19c00b834703b6 0xf2c114825904ae 0xe1c68c841106ca 0x49c2bd81571c5e))) (q (q (w 0x312405785511712 0x7c028856b0856 0x76e24d864282af 0x11e42cb8623099e) (w 0x96c0a88c3d0506 0x8a46418365070e 0x4545c4801f0aa2 0x15445c4812702ae)) (q (w 0x1442b58c49015e 0x17a40984115803e 0x49c08a8e891a32 0x312405785511712) (w 0x14600f80510ad6 0x2be25b84ef13e1 0x2d9208ac56904bd 0x5843d941319a3e)))))))) (q (q (q (q (q (q (q (w 0x37fc403415790aa 0x7b618f87b082c3 0x2cc0bd8c21033d 0x1d1a105c18b00de) (w 0x2f14227882513d6 0x82c2a542138ab6 0x10ac14c856b15f2 0x87e75f88068417)) (q (w 0x7c624820b00cd 0x87c3e6420b8aa2 0x8f633f852f0f72 0x43c0858a0d0ea1) (w 0x199c30b84cf01de 0x10ac34084f510e2 0x42e0338051003e 0x9842cc8cb510c9))) (q (q (w 0x165c085823d129e 0xe2c14180790b26 0x82c1b7825511e2 0x157c2a8856b0532) (w 0x19c028801f1892 0x43e2cc87648217 0x19c08582990229 0x42e00f8c490aa2)) (q (w 0x1c34105c32510d9 0x1c7211ec7530eaa 0x1f0212ac7251ce6 0x95410587b91ce6) (w 0x268c3e6425586ee 0x1f5a12ac25504b3 0x42c11e8255019e 0x312414c811500a2)))) (q (q (q (w 0x4c2067c01f0aa2 0x8f408ac08702ae 0x1442a880cf002e 0x250464b40cf8216) (w 0x306a085c75b0eaa 0x4c642a8a790516 0x306a12ac71d0e2e 0x97e0c280870dc6)) (q (w 0x1ac435e82b119a9 0x35c343869115d6 0x90c1458c1b030e 0x2bc409981370b86) (w 0x1f3412f8a7906ee 0x97e3be87df0ff6 0x4c40b5c52f02d5 0xbdc304825504be))) (q (q (w 0x15444d2856b0aa2 0xddc73987648263 0x9563ad8755192e 0x1e404388a3002d) (w 0x97e53c88550516 0x78c14c8d670b89 0x5c6a7872884cb 0x1f5a132c55104ca)) (q (w 0x1544132825984b2 0x9840b9859884cb 0x99412a4261810e 0x372a098c1310aa2) (w 0x5b4162829915aa 0x19c2b481e31106 0xea44cf425581ea 0x188c16b8643015e))))) (q (q (q (q (w 0x95407a8479058a 0x312402880cf0262 0xa646904265803e 0x9f4614828284fb) (w 0x15ac11682c50532 0x3124098806704aa 0xa06028801f019e 0x2eb4132827d033d)) (q (w 0x9542b580670502 0x312402880cf0262 0x30941414051803e 0x7546648db10636) (w 0x33e028829b003e 0x39e2098c29b1795 0x30ec633425581de 0x346453f4265871e))) (q (q (w 0x21544694281846e 0xac40ab87cc8563 0x1c427942b18aa2 0xec0c580b31b5a) (w 0x99414083890562 0x6dc2bd842b0aa2 0x7c09881b1019e 0x2ce028829b1a42)) (q (w 0x29445cf84631ae5 0x1a0412a8d351116 0x1441028203036e 0xf3c36c84ce84ab) (w 0x9962a88baf074e 0x26426783df08a9 0x3bc132807709e6 0x81412a842f031a)))) (q (q (q (w 0x2cc03c8b53050e 0x11e42b481b70af6 0x348400f81310362 0x1f5a03bc0510536) (w 0xe3c6fb8c3b1872 0xec0c58dac8133 0x135404c82810122 0x1dc401852f0ab2)) (q (w 0x6c406781b70aa2 0xa6c690801f0262 0x1de2a889a500a2 0x200a048c855173d) (w 0x2ce14880999376 0x1c7204cc9b10131 0x6a067c8691376 0x15dc06787b50ede))) (q (q (w 0x23604680b30132 0x3b2c2278edb0e4d 0x2692046c551011a 0x5c2a8808d010e) (w 0x2692046c07700ce 0x2f6c5f640998aa2 0xc52059c6811252 0x2cc30c8ce31386)) (q (w 0x6dc00f8681193e 0x364404c40b380a2 0x14441d8077002e 0x113c08340cf811a) (w 0x33c1618087021e 0x5c04680990166 0x15442b4807700ce 0x9840864077803e)))))) (q (q (q (q (q (w 0x246c4fc808d802e 0x6dc2bd855100e6 0x7c03b856b03ba 0x2a14046407380a2) (w 0x167c106821115aa 0x77403984c91b62 0x1dc2b580510aa2 0x1dc1304073803e)) (q (w 0x15ac2af810b0aa2 0x2ce2a88077003e 0x16ec54e84bd0cdd 0xd3c6b940cf8d02) (w 0x15741ca8183060a 0x6a2085c32501b2 0x1c3c38c87250276 0x43e38b871f0e3a))) (q (q (w 0x42e087844f0215 0x42c401890d0fad 0x13a4528410b821e 0x42c3e387150f86) (w 0x2fac067823d03e2 0x1442a880b3002e 0x1cc00f80770ad6 0x215410f87b88167)) (q (w 0x1f545bd87d68217 0x42e47a810b0f9a 0x14b429584e510f1 0x156c528837306e2) (w 0x1d943aa87691c16 0x1d343ae875b1d96 0x33c0f8810b0eae 0x2cc0338beb03b2)))) (q (q (q (w 0x1dc2b580510aa2 0x133a059c073003e 0x85423c8591015e 0x2be401d8cf50336) (w 0x2b545898cd90166 0x1dc2b5805103b2 0x2be028829b003e 0x934085ce331595)) (q (w 0xdbc0ae8366821f 0x43c64981a9872a 0x2be467a828700f2 0x15ac0ec80b30536) (w 0x93400f805100ee 0x4f2057c073015e 0x85c03c885f0352 0x2e5472c8ad518f6))) (q (q (w 0x2bc18e82090422 0x2cc2bd855f0aa2 0x1dc2b5805103b2 0x5746c640af803e) (w 0x33c72c80791926 0x1864059857b03b2 0x15ac54e84bd1252 0x2bc340805100ee)) (q (w 0x33c18e810b003e 0x2bc2dd8c7b0166 0x1dc2b5805103b2 0x37c4107401f803e) (w 0x1c7c387801a80a3 0x1ee2057c29110d2 0x113c08680af198a 0x1441cd820f0aa2))))) (q (q (q (q (w 0x7c033801700ee 0x21c086405180e6 0x2be043876480e7 0x7c00b807300a1) (w 0xdc08e401f80ee 0x10ac1c28acb02fe 0x7c06580670382 0x131431140518316)) (q (w 0xae4648888305da 0x10ec4af4073803e 0x156c37d8c670302 0x15445d78de680ef) (w 0x3bc06240b38516 0x85c109813c819f 0x2be40da8089050a 0x2f12085cbaf0ad6))) (q (q (w 0x8dc2ad89a500ee 0x7c0dc8cc1055e 0x15445d780b300ce 0x7c23c8a86821b) (w 0x1544086810a821f 0x43c0598067003e 0xa7c15e83508217 0x7c085810d8c42)) (q (w 0x432085c551175e 0x2ebc00f810b0abe 0xd0c538410b8aa2 0x201a085c01f0216) (w 0x1de7018a7d00ee 0x133c4668597050d 0x11e402a80ef0ad6 0xba405980771aa2)))) (q (q (q (w 0x135417882f305da 0x19c31d8baf0ab2 0x1de00f810b0aa2 0x233401b81ef050d) (w 0x34841578cd90242 0x156426a80771986 0x18ec17682f3175e 0x154403380b30216)) (q (w 0x2e7203bc01f0372 0x1dc1268559128e 0x19aa03bc551175e 0x1a0431184b717b2) (w 0x2ce03b801f0c76 0x1a0405982e31b71 0x1dc5d7801f0c76 0xaf46a840b38aa2))) (q (q (w 0x1544059836f1d4a 0x7c03b863b021e 0x9a4033811480ef 0x2ce2a8801f057a) (w 0x1c7468f83250601 0x62c0bc410b8f72 0x4340c58152821b 0xddc5388160821b)) (q (w 0x15443dc87cd0216 0x43e23187b28217 0x118c3ed411590c2 0x26a43354115822a) (w 0xa7c340810b022a 0x7c17182bd05d2 0x55c1378ed08217 0xa7453c87da822b))))))) (q (q (q (q (q (q (w 0xa1c66c88cc823b 0x474145828315aa 0x264426a866b022a 0x5c17482e305ce) (w 0xaf408581c50166 0xaf40878681003e 0x5843dc40b3803e 0x29c4669871c8217)) (q (w 0x1ee43e683770216 0xaf417485510166 0x15444d2801f05c6 0x257c0b18d1e8167) (w 0x60c2ad81850876 0x34c02881de821f 0x225c0da810f0306 0xe141b381270282))) (q (q (w 0x1dc0e080b3134a 0x1462a8842b003e 0x1c7203bc43b0309 0x334c18e863b14e2) (w 0x1f341bb886d0216 0x1442a8801f0f72 0x14244b7830e8217 0x132087c62308ae)) (q (w 0x1384327824f0f22 0x26fc4b78679023a 0x1ecc3e4806d0fb6 0x189c31d8ec30ee6) (w 0x15642ad83d905a2 0x2694085852f021e 0x1442a8801f0166 0x5c674848c809b)))) (q (q (q (w 0xebc775821703c2 0x7040de81b90aa2 0x71425b8a550d42 0x131418b82eb0636) (w 0x1a0400f804d0572 0x246048855880a3 0x2eb40da89f31a41 0x32ec0488087002e)) (q (w 0x15ac18e84790d42 0x131418b82ed0c42 0x1a0425b8a550572 0x3a3a048c04d003e) (w 0x27641ca81070aaa 0xc5c18e86a10122 0x12dc52a82b9098a 0x1544026801f0d02))) (q (q (w 0x1cc2b4808c8123 0xbb431085510122 0x13415c84c5062e 0x12340288073803e) (w 0x12dc52a86a10aa2 0x146340801f009a 0x1446498d5100e5 0x131423c831705d6)) (q (w 0x13400f82b90aa2 0x194497817c80a3 0x34c6d8848d0df6 0xbcc72d83170be2) (w 0x188c4e9862505da 0xae435080510802 0x1544215801f009a 0x1361988398803f))))) (q (q (q (q (w 0x1462ec8ab30bc1 0x15b430a829f1105 0x29ea039c6090abe 0x23619c89391092) (w 0x2463df80e90ec1 0x1f5a059c40b14b1 0x26ac0284107889e 0x271c01a410b8ad2)) (q (w 0x67c312410f8c76 0x13342908b250172 0x2b4423a88750816 0x168c67e4115803e) (w 0x105c1ce8a8c823b 0x2420a9c441027b 0x55e25884af077a 0x33c20b0c23918fd))) (q (q (w 0x58e2ac855d089a 0x19fc574824f0d19 0x5f61cb839503f2 0xd5402482451515) (w 0xf640ad41a986ae 0x6c631a85ca82b7 0x77e04580370749 0x13f2102ccb11c1d)) (q (w 0x1c72106c079010e 0x2d40bb4213864a 0x5a10fc2cf017e 0x61c5b280791702) (w 0x9561488604847b 0x30c2130c34119fd 0x20f2132c8f108fe 0x14ea140c12d06ea)))) (q (q (q (w 0xabe2ad855d09b2 0x2ea2158c8ff0041 0x3822163c005003e 0x13bc26642df994e) (w 0x3332175c01f08de 0x11bc00f89df15ee 0x1f542b087d285db 0xc2e5d887c08603)) (q (w 0x289a186c6b1044d 0x107a1a3c55108ea 0x2fd41d9434990be 0x135432a434b95fe) (w 0x117c09d850c86a3 0xe2e3318a0486f7 0x1fec40a8c470fd9 0x30221d0c5790ae6))) (q (q (w 0x2f444843af800a 0xb0c49a8d370182 0x5c1458b7e8763 0x37e41cc836f1d4a) (w 0xa4400d43d9872a 0x1cfc0f08017010e 0x25ba1f1c7390e5e 0x1d1c1f1870500f6)) (q (w 0x9ca1f1c72d140a 0x9ce1488cd1108e 0x75466f8c551895 0xb041f18273002e) (w 0x28140e28741009e 0x24b44dc42738e8e 0x6e40de8235002e 0x28143a08d8d06da)))))) (q (q (q (q (q (w 0x39da1f1c273112e 0x34c1f181270306 0x15621f1c273062e 0x395c05c8bf71c7a) (w 0xf8c3828ad7117a 0x28141398317005a 0x17f405142738d02 0x1d1c1f1ca790ab6)) (q (w 0x1a045fb82730e6e 0x5a1f3ca75131e 0xe5c668828b1842 0x3a943a3870507d3) (w 0x9cc0a783e704e6 0xfc66a78016829f 0x1d121f9c7470112 0x1a42ee88df1422))) (q (q (w 0x3a943a3806319ae 0x1cdc0a7868107e6 0x1afc3a4406384e6 0x1d143a1856b138e) (w 0x315411c800b1216 0x3a943a387411992 0x85c139873707e6 0x1cdc3a3806307e2)) (q (w 0x353c3a3406384e6 0xa120a7c2730e6e 0x1840a780171a9a 0x9cc39b83f300c6) (w 0x5c6a68d2a80c7 0xf9c03187051a9e 0x18e3a382730e6e 0x8144798c390e91)))) (q (q (q (w 0xd3403187350e7a 0x13d4673414f86ee 0x263439d427381de 0x1cd4669870b04e6) (w 0x9ce0a7837700c6 0x9cc0938bf707c5 0x53c3a3868108f6 0xc7c4eb868c84e7)) (q (w 0x1ce4397873f1936 0xf9e03187350e92 0x1c2c01984f51131 0xf9c06980d901d2) (w 0x18c39a868104e6 0x53c3a38293052a 0x25f409b8912829f 0x22c142821706b2))) (q (q (w 0x5c0a787050022 0xa2c14882950526 0x1d1c39c873f14f2 0x1cb41bb80630e6a) (w 0xa5414986d4829f 0x24046b888f907ba 0x5c20f8745143e 0xdbc168821719a2)) (q (w 0xd9c6c6836d01d2 0x30c1fa87490e76 0x2fdc5808d1d15a6 0x1a043978529175e) (w 0x18c39a87470c8a 0x53c39b855b0e5a 0xf9e227874684e7 0x268c3a3427384e6))))) (q (q (q (q (w 0x1cdc139814b0e7a 0xdfc5a34273829e 0x25fc1ca853908a6 0x1c2c19285590aba) (w 0x1cbc39f84d509ea 0x18c39a87470e72 0xa445ea801687e7 0x1c2c19283990516)) (q (w 0x1d1c34084d101e6 0x9cc38280630e6a 0x6e41798b488847 0x1c2a214c49701a2) (w 0x233c214812112fe 0xc401783c7004a 0x18c39a87470846 0x1c1434083f31d72))) (q (q (w 0xf2c211402584e6 0x9cc38283f3004a 0x7946348736804b 0x1cd46c9872c878f) (w 0x24043a243f380c6 0x7941e3808b119e 0x1d1c1f383f3002e 0x1cec0a782730e0a)) (q (w 0x3a425a414f804a 0x1cd41de84570e5a 0x1d0c012873b00c6 0x34d43a34025829e) (w 0x49c4c6872c829f 0x1cd4340855b17ee 0x21d439d802500c6 0x941398705029e)))) (q (q (q (w 0x963a3844f0d02 0x13f2031c96f0e8d 0x24040a7c28b0522 0x18c5d7840b0e8a) (w 0x113c012806100b6 0x3a941f442738e8e 0x14a45d78523029a 0x1d1c01282730d02)) (q (w 0x963a3844f0ab6 0xa2c00b8bb90e6d 0xc741cc8df910da 0xf640034273804a) (w 0xc743a0833b067e 0x2ebc5808705004a 0xf1e03185290d02 0xf641a1834511a9))) (q (q (w 0xc740c180d90e16 0x2ebc2918127004a 0x1cd403185290d02 0x18e139872d078e) (w 0x2df43a282171d69 0xa2c00b836f1876 0x1d1c1cc8df9072a 0x18c1fa8025063a)) (q (w 0x3a945ec802480c7 0x216a012c68500c6 0x59c75240638522 0x19d42ac416786de) (w 0xf1e6cd887484e7 0xf665a681e51a21 0x8462cd82111845 0x22fa1f3cea50729))))))))) (q (q (q (q (q (q (q (q (w 0x2a321f4c3991816 0x2f7a1f9c55b0a7a 0xcce19783330c96 0x28b2211c0f1075d) (w 0x19ea214c5570bf2 0x1cbc39f85f913ce 0xb64642442b83fe 0x357a217c67b0c0a)) (q (w 0x17942f78ae305a6 0x33c4676842b085e 0x20e432681ff0b5e 0x18a439c872f0e7e) (w 0x1394199442b8a72 0x1ce4397873f0856 0x1d2a215c5390c52 0x279c50d442f9276))) (q (q (w 0x31642d88a530ac6 0x223c37686e10c9e 0x136c2728cf119da 0x14e429e842b085e) (w 0x1ce4397873f0a5e 0x357a215c74b0c52 0x31642d88ae305aa 0xccc2f786290c9e)) (q (w 0x1eb451685ed0ba2 0x28c439c872f0e7e 0x1d2c27084e50c52 0x10a432643338856) (w 0x1d2c314842b0666 0x10a650f87648667 0x10ae34186571285 0xea4276846f039d)))) (q (q (q (w 0x293c73f442f803e 0x89433644358592 0x65c4aa878a844b 0x1c0c3db445b8326) (w 0x25f43d8860b08c7 0x286c2f282a10b96 0x1ec4231446986ee 0x11fe18f886c88c7)) (q (w 0x106c3d884530da1 0x180a241c47f0146 0x25f4234860b01d6 0x286c24782a10b96) (w 0x1794051841b06ee 0x3ac1ed89fa81d7 0x240430183230836 0xddc50d848f0726))) (q (q (w 0x1102075c5e50146 0x5425943938b8e 0x2b42338691088a 0xe4c30a894b0a02) (w 0x1e5c36883d707ba 0x286c24788190fd2 0x8842f280a306ee 0x1b521c9c6e50fb6)) (q (w 0xe4c1d18a2b0ac2 0x118c3d880a30bfe 0xa4c0d787db0bca 0xe4e40c82950f2e) (w 0x23cc1c98483143d 0x3ac23484630552 0x123c40c87e90f2e 0x179405183771436))))) (q (q (q (q (w 0x1f6c23f87db1052 0x1a544f38aee8727 0xf5e5788d548747 0x26c21edc96f1055) (w 0x20ac66887af0cee 0x1b421edc3db0f5e 0x15642ae852b089a 0x132234c9bf11ae)) (q (w 0x2a4286404d851e 0x45a23fc1350306 0x33429341178316 0x56c1ca40cd82ba) (w 0x56e2a089811526 0xe5a241cb25083d 0x9c421448d8cee 0xd0418b448f805a))) (q (q (w 0x118407081888923 0x1186227882a8313 0x15740c3843d0965 0x70e0e185ce893b) (w 0x235a257c2e31105 0x259c50d44b794ee 0x33c425ec7b113ce 0x156c2ae84c187ba)) (q (w 0x240450f81fd0fce 0x130e3c98815104e 0x30ec0d783790fb1 0x17ec33d836f0496) (w 0xf6c40a879303fa 0x1236246860486f3 0x191c33a89670e01 0x1574244848d06f2)))) (q (q (q (w 0x1f9c676853d0986 0x2d2a1bcc8150ab6 0x1f642b68237192a 0xb4c3e28cd51a0e) (w 0x9a41ca831d063e 0xb4e3d883db0b86 0x18043038677049e 0x33b467886b106f2)) (q (w 0x156c40a87e70f26 0xde626189bb100a 0x93c42886b305a5 0xf7430086070cee) (w 0x1e4c29e837907aa 0x170c2ad855d102a 0x93e4dd88050986 0x20aa169c4a314cd))) (q (q (w 0x1814415424f849e 0x93c14583970cee 0x78c514424f8ab6 0x93e230824e86f3) (w 0x60c1ca834f0609 0x6cc076890687b7 0x2fc40c142418482 0xddc512886c88c3)) (q (w 0x130e2b08cb4891b 0x1852262cb8f049d 0x14b444744c98156 0x2a8c5a044ed8a56) (w 0x93a277c5470a8a 0x30e412744f7965e 0x1c9c06e87c28a1b 0x4ae2c0812a81bb)))))) (q (q (q (q (q (w 0xd52296c625049d 0x8045dc45439226 0xc48e8c7f03de 0x20a45d388068a8b) (w 0x155e6a081868a97 0xc426884d51be9 0x3a43fc801f0f2a 0xe5c145855701a6)) (q (w 0xa7c3e3876906de 0x217c48e836906da 0x363a2a2c36d0a8a 0x151453581e10f2a) (w 0x1c1a2abc369000a 0x1a722b7c557162a 0xe5c261863103e2 0x27ac3a583871866))) (q (q (w 0x9a43cb88190ed2 0xfec2e4824906de 0x1514127856112aa 0x130c41645999046) (w 0x1c1c15d85988b3b 0x1584308856f0aae 0xa7c2a2824f1046 0x2e7c46682888b33)) (q (w 0x12cc18e81c509aa 0xef44f080e9071a 0x2eac2a887f90ed2 0x208c4148599100e) (w 0x2c9414f8545049e 0xb043e380b50186 0x2b4a2ccc5570e0e 0x111c1de87f91572)))) (q (q (q (w 0x98c619883f00f2 0x2ef421283f50bc6 0x15b44118599177e 0x155c38382bb0a8a) (w 0x20a22abc56f06de 0x15b4403859d19e6 0x15be2a28823049e 0x20b447e8b551295)) (q (w 0x20a42b0861508ae 0xda41b7856f19de 0x93c411829f0aae 0x2e922a2c5450ada) (w 0x1abc1e086cb0d76 0xfec2e7822316e6 0x15162a2836c8783 0xdbc1c38c530cf9))) (q (q (w 0x155e57a83691866 0x110c20983d30ba1 0xfd4206862f088e 0x22844608867049e) (w 0xf0a2b7c26304b6 0x111c25683d3003a 0x20a42a583fb1406 0x1a340d786c90ade)) (q (w 0xc0c2ab82dd0646 0x1e5c40c87e90612 0xa7c40382430b06 0x314c5cd807906da) (w 0x78c3e381c5070e 0x761b4825b0506 0x2bd441f8b9b1865 0x22fc3fc43c3846e))))) (q (q (q (q (w 0x1f1c1338769163e 0x228401481e3164a 0x98c00e805b0506 0x206c61988c104b6) (w 0xdb457a83690a8a 0x761e18079046e 0x8dc00e8ef50a89 0xa653f824e803b)) (q (w 0xe5a163c2c7049d 0x14ea1e1c7d7109e 0x20c0c08c5f1b56 0x152e6e28e088a77) (w 0x155e1a28b810cdd 0x30c22b7c079117d 0x20922ccc29b0532 0x209226fc76509be))) (q (q (w 0x106433c459d985e 0x1a4c36f8a5b148a 0x110422280470106 0x62609a81888833) (w 0x250a2d5c3851891 0x6a22d7ca3b0c7a 0x16c60fc82a9063e 0x1da2087c569021d)) (q (w 0x11d412745c79412 0xb3e30482ce88eb 0x93a15cc2b9049d 0xafc12742bd857a) (w 0x174631d824e857f 0x93a2e9c621049d 0x188c12745e18c3e 0x15a62b4824e8bd3)))) (q (q (q (w 0x93a2f6c6090c81 0x18242b345ef90be 0x17c630c824e8acf 0x12022fcc61d049d) (w 0x11bc12744818c12 0x11c6238824e88df 0x93a23dc47b049d 0xb0c127447988f2)) (q (w 0xb2e30482ca8587 0x93a2ffc639049d 0x222c12742c5858a 0x185e47f824e8c17) (w 0x245a2b6c6090ad9 0x24d412746198c12 0x1876493824e8c37 0x93a30fc91b049d))) (q (q (w 0x28ec127462193a6 0x189641b824e8c47 0x93a317c925049d 0x21f41274635947e) (w 0x18ee52a824e8c73 0x93a31ecb35049d 0x182454b46419662 0xd601a824e8c8f)) (q (w 0x2cda325cb11049d 0x2c3c127465d8c12 0x19e63048a908cbf 0x93a33fc60917b9) (w 0x2f0c127469b9612 0x1ac6603824e8d5f 0x93a35dcc5d049d 0x182462846bd98b6))))))) (q (q (q (q (q (q (w 0x1bee636824e8d97 0x93a382cc6b049d 0x2c9c127471193aa 0x1ca6650824e8e33) (w 0x93a397c96b049d 0x29341274739998e 0x1d0667c824e8e77 0x93a3a4c9c7049d)) (q (w 0x3474127474b95ba 0x1a86350824e8eaf 0x378a3c6ca43049d 0x182458647918c12) (w 0x1e563048d7a8f27 0x39c23d7ca61049d 0x2ecc12747b78c12 0x1f2674b824e8f8b))) (q (q (w 0x93a010c021049d 0x2b4412747d99d12 0x1f9e76f824e8fbf 0x93a3f4cb41049d) (w 0x182454147f1923a 0x201630489cc8ff3 0x129a40ac6091665 0x196412744a78c12)) (q (w 0x209e30489108cb3 0x225207fc0ff049d 0x2e44127482b8c12 0x1006200824e9063) (w 0x12521fcc3f9049d 0x224412744958c12 0x20e64c5824e906f 0x2a3a41dc60914d9)))) (q (q (q (w 0x2af412748418c12 0x21465f1824e908f 0x93a07ec0fd049d 0x224c127485f942e) (w 0x2196509824e90c3 0x93a3bbc777049d 0x454127486793de 0xac6158824e822b)) (q (w 0x93a085c10b049d 0x2cc127401f803e 0x87e304821e8167 0x93a02ac055049d) (w 0xd2c127416782ce 0xe8630483a08697 0x93a1d7c609075d 0x18242114225844a))) (q (q (w 0xd261a4824e8847 0x93a176c2ed049d 0x248412748699306 0xbae175824e90d7) (w 0x93a133c60904cd 0x10bc12743c7878e 0xec61d8824e885f 0x93a215c42b049d)) (q (w 0x35ac1274347868e 0x13be277824e8c13 0x93a0e4c1c9049d 0x43c12745af8b5e) (w 0x31242be859a821f 0x213c3eb424f8f0a 0x21ce0c588b4909f 0x21e634d853f06d1))))) (q (q (q (q (w 0x19b243ec4751755 0xa64005488b89aa 0x15842e548918536 0x34c4418da69127) (w 0x18144828602912b 0x22662298b46912f 0x326a450ca510fad 0x228e39387c3064a)) (q (w 0xe22456c0bf0bd1 0x21b43d9438984b6 0xd6410b814e916b 0x33ca45bc37714f2) (w 0x7fc63e48bb8ad2 0x230e09388f29183 0x14b2462c28f1ae9 0xbcc6f780d1016e))) (q (q (w 0x2ec39c40d18946 0x128e31e84f70f92 0x14842948bf90ab5 0x1aea31ec475003e) (w 0x18f40a6865f0db2 0x18f629487bd0946 0x1aec36cc4d51b8d 0x18f4290814d0cbe)) (q (w 0x11d400f87bd0946 0x34c0c187528c7b 0x15ac1e584d30cbf 0x49c3ef863d080a) (w 0x1f2623a801f0a42 0x1e6a463c5691289 0x231c2b5848f16ca 0x1d4c00f863d01a6)))) (q (q (q (w 0x111a247c7c908ea 0x2514421879b1b92 0x1f2424784d3076a 0x240c1a387df07ea) (w 0x21b21a3c01f08ea 0x101455184f3049a 0x1ef426983cb0ad6 0x1f7c31e8475003e)) (q (w 0x197c1a387b30d76 0x7c23a8521024e 0x372446e879a849b 0x1014423844700f2) (w 0xed41f0849b0766 0x2fc269886b0bd2 0x9343b887570172 0x1f7c29083f500be))) (q (q (w 0x17e23a801f0f7a 0x256c39a424d97de 0x319405987b30ea6 0x34c35d80b90ee2) (w 0x11d400f824d10d6 0x25bc27186ce868f 0x1eec1f0c55b0ab2 0x170c02f85290f6a)) (q (w 0x18e42b483cf07a2 0x18f40cf80ef0e2a 0x102c59285e90c4e 0x7c43583470c2e) (w 0xd1e23a824d0d76 0x1cd41be85290cf9 0x18f42b583c51512 0x17c3de824d0c72)))))) (q (q (q (q (q (w 0xa7c34f875286fb 0x1ecc1be86270bd2 0xf14544873508ea 0x93431c863d0ad6) (w 0x17e1a3805f0f7a 0x16c5b282890f35 0x1d4c3b889c90e52 0x15ac2cb805f15c2)) (q (w 0x1aec31e8475068e 0x93443580d30c72 0x13641f9405f803e 0x1ed43dd855d09ae) (w 0x113c02f803309fe 0x371a126c7c30b86 0x93402f80330956 0x50c0a38770849b))) (q (q (w 0xdf65c08c30868f 0x159a1f9c2e50595 0xa1c1418d25045a 0x159a247c1e316ee) (w 0x126e59d8b8d0472 0x48a1d5c57b0755 0xeac2474617806e 0x8dc2b38d248757)) (q (w 0x1862247c283050e 0x184a31ec3a90b72 0xfd4220465f8cea 0x1b3e4ee80508ceb) (w 0x205a3cdc31d1685 0x1ed60e088611ac2 0x1f2619384db1589 0xf8a40bc0f9075d)))) (q (q (q (w 0x231e40987d10a5e 0xc5c39083250f79 0x11dc25d84f5059e 0x14a418e85210cda) (w 0x15f42c083e310da 0x154440987d10382 0x31cc18b44bb8d0a 0xcc445b831d0d1e)) (q (w 0x30b4390880f072a 0xa94156821705ae 0xd5c1ac87bd053e 0x1a1425d812711e6) (w 0x1f843c185710af6 0x204c3e881bf06ee 0xc743c989b4855b 0xab42a887d110da))) (q (q (w 0xb5e0e088c70ffa 0x1ef44368dff0f35 0x231c3fe82ad05ae 0x33c2156c7d106ee) (w 0x15c42f284bd12da 0x204c14a87e10f06 0xb5c367880e85af 0x1f442bd83e314f2)) (q (w 0xb5e0e081bb1026 0x6ec40582ad0ef6 0x5a156c1c1037e 0xfc440944bb99a2) (w 0x33ac4be43f18fa2 0x15ec0df87d10d1f 0xfc443787bd0552 0xab43e8857d0af6))))) (q (q (q (q (w 0xc74445855c87e3 0xaa407583031132 0x21bc2cd87bd038a 0x15f42b885810af6) (w 0x206c15687e10f06 0x286c31885391c3a 0xddc1f8880f11fa 0x204c25d88130fa2)) (q (w 0x202a075c7d106ee 0x357400b886f05ae 0x1ed4430877b053e 0x23f429787fd0d7a) (w 0x204c2be85810af6 0x6fc0e081bb06ee 0x1a3a0ddc0eb0fa2 0x6ec4078861053e))) (q (q (w 0x1f440df857b01d6 0xd0427a880481d7 0x13020ddc06701ea 0x29444b78aad052a) (w 0x1f843c18571135a 0x15ec212880f1026 0x204a075c0eb0afe 0x114c46041bf92de)) (q (w 0x15c433b82550c06 0x334414887e10f06 0x204c07580171096 0x212c3eb40eb837e) (w 0x7060c5889e837f 0x9565d782050a11 0xab63b2806b1095 0xeca16bc31d0629)))) (q (q (q (w 0x3ac27943b381d6 0x1096075895c87e3 0x3225dc0eb0c45 0x3ac005400d81d6) (w 0x1e07580068017 0x2a22260c0eb1545 0x3ac49144f381d6 0x15ee07587848ae3)) (q (w 0x312a2bec0eb163d 0x3ac637457f81d6 0x188e0758c748b03 0x3822318c0eb0e71) (w 0x3ac6eb467781d6 0x1b3e0758caa8d1f 0x1ea2390c0eb1535 0x3ac72c473981d6))) (q (q (w 0x1e1607587e68f07 0x1fa20b8c0eb02e1 0x3ac6da479b81d6 0x1ed60758c308f53) (w 0x1a223dec0eb1659 0x3ac5ff468981d6 0xfbe07583ee8fa3 0x27e23f0c0eb0fed)) (q (w 0x3ac62647e781d6 0xb7e07582de8fd3 0xd2a132c0eb04c9 0x3ac277434b81d6) (w 0x1666075859889df 0x16ba2a5c0eb0a95 0x3ac44845af81d6 0x128e07584a28fef)))))))) (q (q (q (q (q (q (w 0x11aa075c0eb06f9 0x12d424280ad13ea 0x10c04183bd0a9a 0xe5a056c1870306) (w 0x286c47e839519ee 0x1d9c3988a5086fb 0x1604502446b8eca 0xe622c0c1bd0676)) (q (w 0x1a2461d473185fa 0x13cc0a181788ffb 0x204e0978508901f 0xddc43685b114f1) (w 0x21861238ad89037 0x1f941ce839b105d 0xe7609584908737 0x109620284250a41))) (q (q (w 0x1f961cc8c11030d 0x33bc736814b0331 0x2a7c367482f83c2 0xae454a488b8b02) (w 0xb22448c5690372 0x20c4448805103ba 0x153c4a248918ad2 0x1f409c81849133)) (q (w 0xe6c06a8c60913f 0x83457a8598916f 0xe1468448c180f2 0x3ac1c28784918f) (w 0x16ac3c248d39702 0x235654f80068b57 0x3bb246fc01f0aa5 0x1c42f86fb0412)))) (q (q (q (w 0x66416b839490bf 0x217c16181450282 0x57c0b48385070e 0x2f420afc70506de) (w 0xa3c34a41698532 0x3dc2be42d7851a 0xeca3ccc79908ee 0x2cec763485f88da)) (q (w 0x39aa47ac0790dd2 0x2bd43da48fd831a 0x20fe11b883f1736 0x7a247fc4790335) (w 0x10c08941e9836e 0x263445f83091996 0x16ec41841138736 0x1a042b4875e9207))) (q (q (w 0x77429a859e8ebf 0x14d62dd8681067e 0x8dc30587a30cdd 0x182e0db86811782) (w 0x7c1d9834b16a1 0x133453488fe8f47 0xc9c32948ff803e 0x168c4c888070f72)) (q (w 0x198401a46538c4a 0x79c23a86530cb6 0x135431284c509a6 0x15a400f8a690796) (w 0x15742988bc48c4b 0xbb425d46538ab2 0xbb62b4800908f2 0x12ee4168ebf0fad))))) (q (q (q (q (w 0x1704448465b8f86 0x6e468042c98592 0x109c11c82c90d62 0x11bc3d183a716b6) (w 0xbb472e85690e32 0x11bc26642c98c4a 0x170600f834b0f46 0x39742138e010591)) (q (w 0x189417685c10ad2 0x22447188c008593 0x15a447686b10016 0x308c0e28ce8884f) (w 0xb2458d84270372 0x18d42168053002e 0x18411c82330476 0x85c31282ed0336))) (q (q (w 0xb262b485c116b6 0x15a44e287490015 0x2c4de890285db 0x1f32005c56911da) (w 0x2ba213ccb30a12 0x3a94102842719a2 0x174c21a8b1b175e 0x1c6422b800b0ba2)) (q (w 0x176400b842d05da 0x8e4119823b0562 0x2447580530812 0xb242b485c116b6) (w 0x23fc23c842a8017 0x7c164800b0336 0x15a42e08b5b0c4a 0x18c44fb84f68017)))) (q (q (q (w 0x17045ad800b0e52 0xe52005c5690c4a 0x6a029ccd1012a 0x9dc0c887310f76) (w 0x8ce1cd8b65010e 0xb26425829100d6 0xe6c042807f0d0d 0x25840248d4480ff)) (q (w 0x1fc13c87650736 0xa7405382d515d6 0x20b404a83070606 0x20443c787c30566) (w 0x2352029c0530592 0x1554220407f8b02 0xdbc5bf40858a0e 0x21b41ca828b0f9a))) (q (q (w 0xa640f442d58732 0x25bc5238cf083d3 0xe6c3ae87651d96 0x136407484ab01c6) (w 0x102618e846a85db 0x115c296829f060a 0x15ac3408e41096a 0x62c01183a4884f)) (q (w 0x16640b688b903de 0x2b403c81271736 0xbb421381870306 0x13540e480670066) (w 0xe6c00f81b70d02 0x65c37c87868047 0x8a40aa41ef8322 0x1f0a1d2c8b505db)))))) (q (q (q (q (q (w 0x109e33785a3155a 0x8c3e083a5063a 0xcc34084d503de 0x19c0f4801f00ce) (w 0x202c0758abe8047 0x3a445f80ad00f2 0xe6c0f786810392 0x2de41a2846a83d3)) (q (w 0xd1421343a58d02 0xe940f487c11586 0x72400f80670066 0x93405643a58d02) (w 0xcc3b787530f7e 0x30b2213c39b003e 0x10ae30582371892 0x1d9433d831f1439))) (q (q (w 0x24a41bb886d0c4e 0x2de43a6875503e2 0x1a040e4803303d2 0x10ac213839b003e) (w 0x135c46f8023074a 0x1a040e4803309b2 0x8e00f84d500ce 0x2d42ed8a6707cd)) (q (w 0x6cc1168533063a 0x28e4095866f0bde 0x17fc1d9852d0b72 0x101428885150a32) (w 0x15a4085803519de 0x215c3b440358d02 0x85c1068e0c8217 0x4b41cb83590516)))) (q (q (q (w 0x351427641e986ea 0x156422683a5913e 0x1972213c39b0aba 0x2e92215cbbd11d6) (w 0xe6c2aa84ed07aa 0x1134242888e885b 0x3514216855b1406 0x207421389bf113e)) (q (w 0x19c3ff856d0856 0x2440198551003e 0x20243c387bf0ec2 0x81c502442b8736) (w 0x27a2103c33f154e 0x32bc68244358736 0x1e4093883e88d7 0x13122c0c8bf131a))) (q (q (w 0x1666312802d0796 0x5c6e2892f11a5 0x2ad43a3859f041e 0x1c9c3ec87c30796) (w 0x9c079802d0eca 0x134a013c80301a6 0xf2c00f8027135e 0x1664412880307f6)) (q (w 0xe1c11884a6804f 0x1d2c2b488e4805b 0x53437f420f8476 0x213c1ca459f8296) (w 0x1d1c34f87648b83 0x52c0a187d70552 0x9b4706460b8f86 0x1f5c3b283c306b2))))) (q (q (w 0x52c093884f0e8e 0x1e22136c0170286 0x2fc05c8317063a 0x50c3a3814b0fae) (w 0x7e44468e0c8c4b 0x17041e182a5048a 0x1e3c0c1835706b2 0x1d1c3eb87651022)) (w 0x1acc39b109e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600839),(5,1058472920454709362),(6,98967590600851),(7,1053922586415644778),(9,2028458857761423481440175665627146),(11,1425454),(13,30225580676782081947459598),(14,9150643509288452178040),(15,14967038066),(16,121510666362994),(17,616563661026814814204241592409),(18,17248256028),(19,69823509831537705486270576),(20,842266599142613106),(22,71031291804397131225342067),(25,14362787926),(26,338960288211419697411003242963746745024626),(28,1004420926685913241),(38,3154452505),(39,1121499123834839191),(40,1058470170803470504),(41,136354878373935),(42,1017931725836279922),(44,71032767692543465094471831),(47,986406528108871734),(49,66528037437487),(51,14966702233),(53,136351656124446),(54,1116994974383554617),(57,8375646064413279936594),(58,136346958503991),(59,44535254343706),(61,102814740209757),(63,1121499123834781831),(64,122406174417886809864421391),(66,409876499861684294),(70,824258249356419210),(72,1035927976699158551),(74,136351656575033),(76,14967037982),(81,7248511035),(86,282281462117727562099715203094),(87,7516577807),(89,8670956121169920614514),(102,8191340772499524935694),(103,64987511238522682488291475),(104,1103506163989913714),(110,819738702582046743),(117,1049437680969285774),(126,8080624247379177029746),(127,75262532168530987465097330),(131,12482912314),(132,102816619552880),(133,136345280970782),(134,544759510679549845813050114194),(135,9445854491254625575026),(136,128657491050589),(137,282276625233713352284165029894),(138,8670960626972531286130),(139,544759209185919669107931947148),(142,128104312660038),(149,134702188298408),(152,11745435783),(158,2150183034105780239313138690359366),(159,1825580289944514897476308764278790),(167,93468018745393),(169,262473514905490751869279600710),(170,102816082640952),(171,1035927975759634514),(173,30225580730826376987516954),(174,10402127886),(175,6899906535768206827634),(176,129204361674891),(177,224307083673666),(178,1058470169796796589),(179,824244503044833341),(180,788225053955506311),(181,12482994234),(182,8633913992245639692430),(184,842272097640358027),(185,7584178223),(186,77380439938290508061106315),(190,1747451637175648290),(196,50033617788947),(199,3959808030),(204,91819019944070),(205,94018043199622),(206,98416089710726),(207,124804368777350),(212,2150183024130998385228195511517224),(215,14905419600110310195234),(216,299616854572264415588386160680),(217,95117554827398),(218,99515601338502),(221,75264192528635404234203251),(223,102258474156079),(224,8117274542246364086411),(225,13060808273374600577066),(228,9445854480805909438578),(231,8486502191785355919560),(232,10847144907794660253702),(233,66528037232687),(235,59380809293866),(237,136355885293748),(239,53199193202680189032800391),(244,3959676957),(245,8707854107422428856408),(246,123616834470147793982201890),(247,15435751459),(249,123615100273530236058181646),(251,891353100192596835057327996998),(258,981886983817388059),(259,9445854480806312337577),(261,3959873561),(262,96768432005135),(263,1058472918575571058),(264,1117019716349010086),(265,981868287690743863),(270,1053944574902657067),(271,544749838977813500052443857011),(273,10994520702001000833034),(274,616567892599378012461369319538),(275,10994736881380184383498),(279,7248609310),(281,100058779738143),(286,128104446287894),(287,64986515114354248252702858),(288,5030616993865876554747850454548614),(294,8670956103025092378647),(295,8523206508404574322854),(298,8043618171436069961759),(300,14631256122),(303,1040432125343916063),(304,1121523313090437255),(306,57128497273344510236213390),(307,950359589014364275),(310,986383986308833392),(311,3288653839),(312,1040432130579177622),(313,7852458045),(318,129204361732235),(320,100609273618461),(334,8120623152),(336,32439284441130),(342,136351656042526),(343,15052993571943856226333),(344,995413728706117746),(345,1035927977369919527),(348,100617462112370),(350,102816485367922),(351,99517816004722),(353,102816619585650),(354,100617327632498),(355,1035946121862733938),(356,136351656583215),(357,837769598330101875),(358,963870386016215054),(359,837768498751094899),(361,606662256222175263997708968090),(362,981880937644769336),(363,15089887040847741313058),(365,1157543315828293712),(367,6899906538517992513686),(368,2434171435411844410366175868420162),(373,968391028141899890),(374,102816082665528),(384,8634112156672665083962),(389,8634112154473641828406),(390,14905446625006609326090),(391,981886980864598043),(405,1040455770481967273),(409,1116978477213294620),(419,8080493645739030790198),(420,71031291772857637833588850),(421,1058472920589369458),(424,8191322725116271001614),(425,14362820694),(428,6862891420191258001426),(429,1040432130981806140),(444,8523238035801190350995),(445,4243161012353009934367),(446,36271980955053269495283746),(452,103916332548273),(453,9482747978299580276902),(454,517972787932479526),(457,9150639005135377670199),(461,67),(462,75264671999860084890083478),(463,2332724718724998253256490438705158),(464,119861129666661),(465,15089887036449090715673),(466,2028471244718193147773098523877399),(469,571992982433514145343633424499),(471,6863013050369096867955),(472,8338910223695779127410),(473,14228750536),(475,517972787127312415),(480,9774940824157369249809952844001855288899333668874),(483,74961739744345654419316850),(491,16616688732435513717128867459444711430),(492,1117019716348928135),(493,265743168031678486),(496,35062759928978417595727897),(497,7584055355),(499,12483526712),(500,47832514355231),(501,53198934889711962890010758),(503,66800678634040638034854036),(504,119311441690777),(505,851282596369686643),(508,1099002568859426930),(512,115461405974642),(513,12175328519691929477130),(516,1153050153306234910),(524,2353021984515705005465369804267538),(527,1058448728716075162),(529,6863013050369298194547),(530,4766915968734585979564082393727114),(531,30226503194134150566371351),(532,58830852063262),(533,69521462717971248150528023),(534,14315155341340563955801),(535,1121522765482598514),(536,62125561430054),(537,1035927977369919530),(538,247614305093047990154204168202),(556,2028466291749516060052333485178886),(557,15704219683),(558,284756435575738605669514952710),(560,122516108784774659316484577594770477694982),(561,2434171436923296868801944423374882),(563,12470404365078758055954),(564,1837523629655998489),(565,6863017558367844589683),(567,118211795902578),(568,120410819158130),(570,120410953375858),(572,118211661160562),(573,120410684416114),(575,50032745373715),(576,981901281160478835),(577,71031291772857638706036870),(579,2028471242300489109506482273075206),(582,1153058408300773435),(583,69823362131478281614311539),(584,1121496924475826326),(585,517970588104056854),(586,77380439915785704130625651),(589,4685766509677164152980518955171955),(590,48384350347286),(592,121508719665298),(593,8338914727845095194738),(595,6936818044912748806259),(599,8523229028602338467990),(603,16617155269953007911884985071055224838),(604,117657945448529),(605,136351925010487),(606,123616834501696630471065634),(608,136903762043084),(609,517976086736068699),(610,1058472919313989746),(612,517967838720516115),(623,1053962167290560599),(630,14315123812294747291714),(631,75264155662188648540119154),(633,121510733349021),(635,1017933926738837618),(637,126450682683407),(638,96768432914478),(641,111611974221965),(646,513460389326315551),(647,66527366406166),(649,2312442300355490579888528234397719),(654,8634076146574324023435),(655,318541185977553827233825055170418691063950),(662,124258908258418),(665,1058470169931014317),(666,9187519002831188582569),(669,2028471243509045823101202283585551),(671,842269349062525062),(673,16616688734915927820970547124394606598),(674,74961887160650264221007992),(676,117659959230487),(677,56524034363537195648860302),(678,56630755123222),(683,77380439906758712660009102),(689,194620672491619),(690,194621209395299),(691,15705333875),(692,129208120270962),(693,15705358563),(694,15436898419),(695,78620920307743),(696,136903761952921),(701,98968060395688),(702,8523382168583801094294),(703,842273747646120104),(704,8670811983986913894431),(706,17248731222),(707,129205167054904),(709,968374535333167216),(716,1058472920454586482),(718,1117021365884239977),(719,986391133134307440),(722,14631010417),(725,562081301574764766021884788850),(726,991285),(727,9150643533480057020530),(728,2332739577933629964770504813715502),(729,13282160193960348811304),(730,13282196222757367775272),(731,123314861323729655803740198),(734,981870488190312479),(735,128108541313192),(736,102265051283512),(738,828762948562706598),(739,136349643120670),(744,136905640812658),(745,134155586650226),(746,468430991934283823),(751,102265051283483),(752,134155586912370),(756,134154512908402),(758,134704402956403),(759,842271545871089778),(760,134705409581170),(761,1058458625931436205),(762,15906717868),(763,15906472108),(764,124808731189362),(767,136905641074802),(772,8671010163816297185394),(773,8080493644638982135920),(779,7969822190145161576583),(780,9445854489604351754355),(781,1017928977057505394),(782,8338928240844812271730),(783,842273746773524594),(784,1121511768218574962),(785,8191349782456284315798),(786,986388934111158384),(791,124259646742642),(792,986406526230118514),(793,56631426228297),(795,13724918087124272185396),(796,986407080079966322),(797,9445854480806043885682),(798,9445854489054595850355),(800,1017933926738862194),(801,136355885252788),(803,6863013045421294633075),(805,1121520564580032626),(809,14630453277),(810,8191327264454119915534),(812,9187478463285770469490),(813,136351925583984),(814,6899902034917157068915),(815,517965089941725234),(824,1044962122311344342),(826,13623754822),(827,6899906536868456636566),(828,134705007009907),(831,77380439969814055983833203),(835,14351864145614343323654),(836,6973711529761297465501),(837,14647012050793696149510),(838,14315123789751604543522),(839,8043591158639566749851),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(844,7516405774),(845,846779544618819698),(846,277328793864097632646026559522),(847,32438948716573),(848,968374537346556018),(849,14499591248083033849922),(850,7785381947),(851,846779546028261515),(853,47831910178841),(854,3186987),(855,1098981675721973874),(856,1117016964482875506),(857,3350827),(859,9445777919612445196318),(860,2312442300960211771139970346336296),(861,986407080079450226),(862,1099002568590942322),(863,517976086736068650),(865,3350841),(866,100608535552031),(867,15052993573043837698114),(868,3187015),(869,66528306159728),(870,3219821),(871,98967590625448),(872,15052993570294320398402),(873,3219787),(874,297137347494716228791800496162),(876,14564114486),(877,828762947153240211),(880,3187027),(881,11879686190),(884,80273610948638),(885,1035908187906162790),(893,842274297670066290),(894,7584153677),(895,80273610948720),(896,297140974714950986839901093940),(898,846779546565165170),(899,1116972981198831736),(900,7674638264415596781703),(904,1121511768487010418),(905,1121530463204868153),(912,828762948831117480),(916,986406527370879090),(919,1049459124130234482),(920,30239791308823),(921,16442425403),(924,8191340768109532520602),(925,77682154866345702977593458),(928,1017933924859535474),(932,1121520564311597170),(933,1058472919582457970),(935,136353804386393),(936,66497783078335928956305556),(939,8191345281054136230002),(943,616565172516351440688841564274),(947,15704326174),(949,1121523865060548665),(950,1121523315976626377),(952,819735405792378934),(954,837749804301860922),(955,633900564269754368099884785778),(957,963869287847886934),(959,981864992377716826),(961,6899915548466227757198),(962,6936818041063652671602),(964,3959881757),(966,9003029023752843591794),(968,1116955937023393848),(969,633900564232725756018913869939),(970,6863017558368448749683),(972,67103463630890740856602771),(973,69823546729544850863652978),(974,123615875086320927760424974),(975,1103484725191131290),(976,102158438020456770957393938),(978,134702725243034),(979,5839167568),(980,1121498023584948377),(981,63228495716405),(982,66528171753532),(983,1017933924591100018),(984,15089945614031377539106),(986,810744151738220686),(987,7785363769252576936051),(990,8080516178031825715357),(994,8080642274973436698738),(996,66528037494839),(997,963872582959571002),(1000,98967926169768),(1006,8634076146022420430995),(1007,990912328974811250),(1008,6899906535768945041547),(1009,30225580726326076834594847),(1010,788221198013292566),(1011,70729023460508926341406892),(1012,98967590600871),(1013,1062978718434410635),(1015,136123914096138964260731154650329780404230),(1016,842273747041992818),(1019,98967926202507),(1020,579423041849184339849221587059),(1022,8670811984542576214173),(1026,5050894462590847302437267722911859),(1029,1035926881885814886),(1031,66196068168295132548989075),(1033,414381199000330269),(1034,75264118741659109395996787),(1035,7932937721842857205875),(1037,4243228573493239406638),(1040,102815948193838),(1043,8523359628592948756595),(1045,8670951602178338660467),(1047,71032730817071915745009831),(1048,1058473471284396146),(1049,50031738740758),(1050,102816283074587),(1051,842273745968218226),(1052,6936818045460558168178),(1053,6899902032168378056819),(1054,824191721117311002),(1055,1058448728514576526),(1056,981904029939548275),(1057,1058448728514674830),(1058,463901001410535466),(1059,579423041849188856644397875314),(1060,828762948495417479),(1061,7583760431),(1062,119857237327965),(1063,102265051283517),(1064,9187464955233519591538),(1065,8523395679932774555783),(1066,50031738740750),(1067,8120885328),(1068,544997683292143664),(1069,66528037437488),(1070,1044962121572802695),(1071,986406530055766216),(1072,2150183024433192946639856491315210),(1073,136355885252793),(1074,896319142465953906),(1075,1121520566325100658),(1076,8670956105778502656114),(1077,8191340775807120490610),(1078,483384),(1079,1044962122311065775),(1080,9445854489604284416153),(1081,66196252496120982392701068),(1082,999917878962176135),(1083,707150362641645626),(1084,6936818041062712983666),(1085,1040432131049119914),(1086,70730351788231059991249010),(1087,792729753295634571),(1088,824242854582894678),(1089,1040432131183337622),(1090,136345415245854),(1091,1117010367546597430),(1092,9445854496201354182809),(1093,9187320822454533054599),(1095,14315123807345938333762),(1097,517973337956999210),(1098,571994192503022884788084400151),(1099,2434168959531839468935591106019362),(1100,70730351788229414482444444),(1101,824241204979908742),(1102,19940712101622899919530775388484861986),(1103,6107160587),(1104,12482969658),(1105,6715299453203072376854),(1106,1044962120432017583),(1107,1040432130981970062),(1108,393245),(1109,842269348726947979),(1110,1098993768202395762),(1111,1053905541636317214),(1112,1116992773615460380),(1113,116560246309013),(1114,102266795655222),(1115,15089589791725851959306),(1117,1058472918575865970),(1118,842274297670213779),(1119,47832447049742),(1120,6899870506970985521167),(1121,698121168188039223),(1122,163354147403327258089220857231943164805154),(1123,842272646657949843),(1124,136351858475181),(1125,102816753819802),(1126,7969822186296669536399),(1127,91268995489841),(1128,2170465435547780508135207559380998),(1131,15052993573043099418649),(1132,9445854480806043885734),(1133,1117021357562339383),(1134,8633913992245169733770),(1135,14967062642),(1136,4026916894),(1137,100616656593031),(1139,463901001343385614),(1140,463924643527843887),(1141,129207784136843),(1143,8191345281055680061587),(1144,103915594293390),(1145,517946946456313882),(1146,80273610948623),(1147,12027736550504988753992),(1148,8191340741713736687638),(1149,7416487435123968778406),(1150,62871669594187904865878152),(1152,62129588273200),(1157,127005874855996),(1162,8633918497494601515146),(1164,62129588273199),(1167,702623118480785439),(1173,968375087236817043),(1176,999919527894032538),(1179,124807925784691),(1180,100617461899411),(1181,66528171720760),(1182,6107578442),(1183,517964540790104090),(1186,8634076146574324023500),(1187,458781),(1188,7583907854),(1189,62129588420682),(1191,15704367134),(1194,58830449500202),(1196,134702725243050),(1197,32437673631766),(1200,3154370586),(1206,62129655570505),(1207,925788),(1208,999919527893614680),(1209,1040455773166362759),(1210,7584186472),(1214,3959832618),(1215,3691380761),(1218,396364600662482975),(1219,828762948696744074),(1220,991305),(1222,47832447049754),(1223,116010826260627),(1224,745560),(1226,517972787932577842),(1227,9482747978299311702166),(1228,69823804974938738677637293),(1229,986403780672307288),(1230,62128245694478),(1232,297137347494716231541116469282),(1233,925787),(1234,1785886),(1235,56630755123282),(1236,1777755),(1238,7584178224),(1241,7583932464),(1242,2031838),(1245,745552),(1247,745549),(1248,1044962122311319752),(1250,1121523315976364201),(1255,1810545),(1256,98967590600816),(1261,62129319895114),(1264,391843957598208031),(1265,19109802629869004883880629267339690015),(1266,123615875086320927760302090),(1267,1842027227269890082),(1269,58829979246621),(1278,1450044),(1279,8523395679382683443335),(1280,15637995687),(1281,58830046847058),(1282,1121499123901980838),(1283,129207784677578),(1286,792729753094414482),(1290,999917878961684551),(1292,655437),(1293,63779258589244),(1295,62129588469840),(1296,8120885277),(1297,999917878961135639),(1300,842273746773524627),(1301,58830449516621),(1303,128648967929870),(1304,63779258589276),(1305,13429752164797094002764),(1307,33853022344527157685223464),(1310,48384350699527),(1312,8191327264457341984921),(1314,6241755206),(1315,123615616849935886723506194),(1316,102158438020457321854566470),(1317,2312449737668461176812097617018914),(1320,925784),(1323,544998784414605404),(1325,12175328519692197920838),(1326,8670969634721742938251),(1329,127008761258150),(1330,842273747780214938),(1332,8523395679932774531207),(1337,63475173277808086433841299),(1340,483376),(1341,828762946549137542),(1344,837755299846488091),(1349,262473513392659557448776220682),(1350,2150183033198864495656684560629826),(1353,655389),(1356,9187519002281500024982),(1358,1121523314097250473),(1360,517961790601289747),(1362,85215842394137),(1364,2028439052534552579656995739648006),(1365,129758144053347),(1366,7584178280),(1367,40686628233247),(1371,9445854496201421283481),(1373,5839126553),(1375,9445854489604351402137),(1376,9445854489054595588249),(1377,819754099772031030),(1379,62129386946607),(1380,517963990832963654),(1382,8523400165938068603033),(1383,7584153647),(1386,96768768655499),(1389,6936818045462168944774),(1391,1035948325248360595),(1395,123615100291544634567647238),(1396,753717),(1397,14315123789751940145186),(1398,122407096840658888262115334),(1400,3959857177),(1401,14905419600110645796898),(1402,102816485294234),(1404,127005405601927),(1405,8670956099179688181899),(1406,1058449279075868826),(1410,8670987648019666911370),(1417,1040428282691272873),(1419,50029859676174),(1420,77682671357171415649665174),(1421,129208119345182),(1424,65289668897444495090720903),(1425,103915862761628),(1426,98416425255046),(1428,63778855542829),(1429,8486502191235264069766),(1436,1040432681274695830),(1439,15906611372),(1442,11031603344631304355874),(1445,1058470169796755610),(1446,127008760782983),(1447,66528171851832),(1451,522480785875066930),(1452,56630687907854),(1454,1035889492785446926),(1455,1785944),(1456,7584153648),(1457,56630687957006),(1458,3154370582),(1459,8080502667232071082118),(1460,43985163116575),(1461,10469900376),(1462,100062806736950),(1463,504450990779850802),(1464,936845488912662543),(1465,163425616307353245215308726278),(1466,837768498281513018),(1468,98967590600734),(1470,846779546095444138),(1472,128104850071694),(1474,824256600088977543),(1476,102816283992218),(1478,1040455773099180166),(1481,102816753819818),(1483,127008760971335),(1484,9445854496201421332651),(1485,842269349196808334),(1488,833266548525547670),(1489,7584178249),(1490,58829979648070),(1491,58829979648014),(1493,8634076146023963771018),(1494,968374537145409671),(1495,14631010397),(1498,94012204007450),(1500,102816149790859),(1503,1058470170803527855),(1506,14630469713),(1507,117657945956491),(1508,1040455770549117063),(1509,96768768680071),(1511,96217066496030),(1515,9445777918512933830745),(1516,1515580),(1520,8670969634721742692491),(1522,134702725259445),(1524,8633913992795529773222),(1532,12214476854),(1533,1121523315976298665),(1534,986391134678147211),(1538,75263159357832243644145800),(1542,517972787999858726),(1543,57181517570086),(1546,103916131229846),(1550,77380440032864450968412310),(1551,62129588420650),(1555,9482684926257677164683),(1557,9445854489602136907926),(1562,70730536269184798213693594),(1568,6567734527056520831059),(1569,8043618171432042995739),(1570,968375087236792473),(1572,124806650757288),(1575,117658214400080),(1578,11745468555),(1579,7859263338288086687922),(1580,544999334170386488),(1583,123615100178952994481725446),(1585,8191345281055143190685),(1586,8670969634171383144587),(1588,1058448728514674823),(1593,85222285762590),(1596,1044962121572728967),(1598,30226576909058900492615714),(1604,968374535332282392),(1606,999919527893614667),(1607,968375087236792467),(1608,1040432681274720431),(1610,8080516174183870578843),(1612,127001244287006),(1613,517946396499173398),(1614,8375664084311025746090),(1617,810742502202212376),(1619,824254950418882710),(1620,846779546028318867),(1623,828762948898177171),(1628,102816082665611),(1630,70729023428980979902242951),(1636,100617059377294),(1637,391843957598109727),(1640,7583793199),(1641,4026982425),(1644,968367938397724810),(1645,2213875032562933686298),(1647,6899911046515867697290),(1649,1121496924475957398),(1650,1040455772025577647),(1654,1824012830908153922),(1655,1058470171944280203),(1656,1837523629790265410),(1657,129207784399023),(1661,90068884532268669761585190),(1663,1040432681274515591),(1666,6863017558368784269427),(1667,1040432681274704047),(1670,2434136767347830231678982132613144),(1671,102816485187731),(1672,9150625516330419536014),(1673,8275485592711739642850351350562826),(1675,824258249557745814),(1676,1022419930287661190),(1677,99740291233323433438314569),(1679,8043600154838469697559),(1680,129204428857483),(1681,1058470169058599051),(1683,96768164479022),(1684,122606016241750),(1687,8120926293),(1688,117570471193471488694116358),(1690,1777777),(1695,792729753094307879),(1697,102258474082319),(1698,117570471175457090184601610),(1700,30238650253319),(1701,925725),(1703,7583785007),(1705,62129588469808),(1707,13060808272824979218470),(1714,1004420377198420115),(1715,1515579),(1716,9445854489053589069977),(1718,126451354099783),(1719,737847023942380556471868178476),(1722,19940691821695221934719340174572306466),(1724,50031738871839),(1726,11677196310),(1729,10469900381),(1730,1277982),(1731,1515697),(1733,282270278373146871828672757766),(1734,842272098311438490),(1735,1548336),(1736,10133823519),(1737,47832447180831),(1739,8191340772507713200275),(1743,10402258975),(1744,7181394002),(1747,8043744286519219970071),(1748,10133692442),(1749,5839069206),(1752,1022435325195247754),(1757,1825580289944514910987658006249487),(1759,842268248410013742),(1762,102816082665614),(1763,12214534198),(1764,100059182391311),(1766,70726329902555008782991400),(1769,9187451419145870164116),(1770,414381199336103967),(1772,463901001410535438),(1773,1040455772226789511),(1774,8191340772507913543702),(1775,1062978719373934731),(1776,837732760126152755),(1778,10469900336),(1782,3154403342),(1784,7583875086),(1786,16643981400),(1787,10469900349),(1789,981870488190181403),(1791,8120664119),(1795,66528171753501),(1797,136351656149022),(1798,32437673631758),(1800,129206173646957),(1802,2250768515762013560846),(1804,633900563716221425554539389082),(1805,6107537434),(1806,544998784414605372),(1807,8121000024),(1813,792721504743784529),(1814,6899861494274374975636),(1819,117657945636953),(1820,1053962165746876476),(1821,963872585039945786),(1822,963856092365529116),(1824,126449676247070),(1825,842273747645841542),(1827,9150625516330956480680),(1830,1121496924341788841),(1831,9150548929847785488473),(1832,136353804058713),(1833,1117010367815032890),(1835,968376736571383955),(1838,129202415288454),(1841,9150625516333036855462),(1842,119856968695832),(1844,14905419604508893634594),(1847,3959816237),(1850,6936818045460759527558),(1852,6789108968389319221384),(1853,6936682921528952782988),(1856,16643981404),(1858,7718191139),(1859,119857237147736),(1862,129207784300683),(1864,7416487435122425118868),(1865,8120926295),(1866,999919527894007901),(1868,100609273618458),(1869,129204361732238),(1870,1053892896446726170),(1872,616563963369134864528970277043),(1874,12483526717),(1879,128108541304966),(1883,8634058061797875220506),(1884,999917878961627271),(1886,136351656140830),(1887,8120655927),(1893,663582),(1894,136355885252661),(1904,30239724134425),(1906,6899875013319594303622)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2560127 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb1a1e1c6250c15 0x26343fa460b8172 0x1f0c3b281270c16 0xd5a1e1c3c30c4a) (w 0x1f5c0c185c105f6 0x9b444187c3109e 0x52c05f80b9024e 0x9b60a183c30eca)) (q (w 0xe5c1ca81f90d71 0x170608489148787 0xf82305c55110f9 0xecc1e88bab0b86) (w 0x1c9c2f48627093e 0x2431880ef0176 0x148429489311022 0xf861cd847b04da))) (q (q (w 0x9b406e8e3711f1 0x274206ec3e10fea 0x3014092820904ba 0x62c01e809d012e) (w 0x1e42ef84f30192 0x156c0c381830892 0x3a43b285710a52 0x14841f087f50eca)) (q (w 0x37423d826d1262 0x256c3a340978f86 0xb1439985e8813b 0x25c25d40dd88f6) (w 0x3743eb40978f86 0x9b4290852901bb 0xdb204bc47b012e 0x142f7852d0bae)))) (q (q (q (w 0x9b423d8527012e 0x9b40048bab0012 0x173c412409788f6 0x14a429283f50bae) (w 0xa410b855f0cfa 0x9b434d836f0a5a 0x242f785e90c4e 0x22fa014c47b000a)) (q (w 0x3742ad87c30876 0x173c1fa85250a52 0x15443fa826d042e 0x14b42af80290eca) (w 0x376412809708f6 0x111c4e882990419 0xf3400b8435153a 0x173c1d3821d0442))) (q (q (w 0x14e429283f5081e 0x174435285290a7a 0x1e3c0508009000a 0x15443fa826d1022) (w 0x157c01487d70eca 0x15ac41285e90c4e 0x37423d80970a5a 0x1a1c766868c81bb)) (q (w 0x28f41d682210436 0x241fa840f0b9e 0x7fc4cd839b0142 0x20b4728864d0ca2) (w 0x20443c7882501ba 0x1f5c2a887f504da 0x17a4313855f0052 0x37604b847b0a5a))))) (q (q (q (q (w 0x34c18e83130f85 0x39442878651130a 0x28ca12ec7f5105a 0x1bcc37a86cd19da) (w 0x1064225844d03ee 0x163c0e2825d0c8a 0x170c2b4881f1ada 0x17a42af862701ba)) (q (w 0x20443c780a10a5a 0x15443fa847b09fe 0x3761cd80970eca 0x7145c680ad103d) (w 0x1fd4074878f0612 0x154427f85f10736 0x1414f80970eca 0x97606e82c50f86))) (q (q (w 0x173c11087ef030d 0x93c1fa88250486 0xefc29285690b76 0x15344c284f3103e) (w 0x7140fa84d507da 0xc2433586690e8e 0x157c182831d12b6 0x20443c7825d0bc2)) (q (w 0x1f5c340847b04da 0x3a415f829f0052 0x1d9406e82c50f86 0xe6c04b85510fea) (w 0x3a404a83048053 0x15443fa87650f86 0x93e37b85b28443 0xa7c16280290441)))) (q (q (q (w 0x1942014c09701ba 0x1d44f040978d96 0x15443fa8765053e 0x15445b787f480eb) (w 0x27442b78dc481bb 0xaec2a6881f0b76 0x1c9c03387f501d2 0x3742a88765064a)) (q (w 0x39ea110c29f00ea 0xfcc34f874700e2 0x1c9c2b882210fae 0x19ac33484d5064a) (w 0xbdc03a80dd063a 0x2d414f802904da 0x307206ec7650d02 0x88634080670682))) (q (q (w 0x976259843d0ab9 0x1c9c06d81871c6e 0x62c10f40db8fea 0x15643a3852900de) (w 0x8844e88e510502 0x1f5c06d8067194e 0x3743e18e43056e 0x2c9401485510eca)) (q (w 0x20b206ec0050012 0x151c1f787ad0682 0x62c3a883770a52 0x9b43b2869f0e8e) (w 0x2459280b5053e 0xadc01487d7000a 0xa060c5809c843f 0x46c01e880f0139)))))) (q (q (q (q (q (w 0x2459280b50502 0x1d940748765000a 0x1f0c1f982cb05c6 0x1fd401487d7043e) (w 0x14a471b8558813b 0x274061826d0a42 0x15f456f411b81ba 0x30c0028009164a)) (q (w 0x2543c8421f84da 0xade2be8b2a8503 0x24592826d0236 0x46e06e80c3000a) (w 0x23bc0028b250c45 0x9b406180091262 0x19b2171c11b01ba 0x164c2a7849917b2))) (q (q (w 0x381c141882d0627 0xdbc29487471646 0x36c3b243ad8ada 0x5bc64e83ef077f) (w 0x2bf467983ad005a 0x2bc45f43ad9262 0xfb600b83e18eca 0x23bc05a8029075a)) (q (w 0x2eac16087c30576 0x37408d82e30fea 0x140048b250186 0x8dc1f643ad84da) (w 0x2eac16087c3075a 0x37413680c30012 0x37617187f50236 0xb8e26a8b991ca1)))) (q (q (q (w 0x49414080710ae1 0x62c18e810902ee 0xe5401d80670192 0x360c46389d101b6) (w 0x154401485590a52 0xd9c1b787651712 0xdb41b382e304da 0x37413686810aa2)) (q (w 0x2416085c08503 0xb8e2ef83588583 0xb2a1acc5df0d31 0x46e014811b05d2) (w 0x25e4168e51012d 0xa4477849f0bd9 0xb2e15d80dd0186 0x19c3b280af0599))) (q (q (w 0x5c00280091cea 0xada165c2cb04da 0x140048b250aa2 0x2d5c40f42b78186) (w 0x2eac095807517f6 0x2bf465488250ace 0x37431382b70596 0x1f0c014829f0186)) (q (w 0x1413680091cea 0x10ca03ac26d06ce 0x15f43cc836d042e 0x30e134826d0aa2) (w 0x1aac39380c91b19 0x31417780c30fea 0x1d43b28b6501a6 0x104c36840c384da))))) (q (q (q (q (w 0x36ec2078c5f09ae 0x36ac292808304ba 0x19e445f80e9131a 0x1d942a882810fea) (w 0x42420f87c31756 0x28400480c3002e 0xa427f88110f1e 0xe6c1368075069a)) (q (w 0x31645f87c28187 0x39e418e8345012d 0x6dc0dc8029071e 0x1c9c05e803b8076) (w 0x5c3b280750d56 0x30c23b87f5083e 0x305406240dd84da 0x11dc3fa80bd00ea))) (q (q (w 0x5c05787650186 0x2744118836c818b 0x9b420f80dd018a 0x6f41c38d8c81bb) (w 0x17ac12285cc8503 0x61c0fc869d087e 0x1d1c6f28269128e 0x27441688385018a)) (q (w 0x1d4408878f0502 0x1f0c07484b5104a 0x115c3b280dd0582 0x9b406184770fea) (w 0xec6698726818b 0x37416087c3018a 0x11dc05e807506de 0x61a01dc26d0186)))) (q (q (q (w 0x3a41f080171182 0xadc3e187f50eca 0x1d401d8e4306ba 0xee1368009000a) (w 0x46c10f809d01b5 0x209203ac7650076 0x324620409d8ac2 0x9b405082e30c26)) (q (w 0x2f603a80290076 0x112c1de8a450ab5 0x1a4c35486c703a2 0x4dc041825d0d22) (w 0xe6c5b28183030e 0x31618480c383ea 0x20443c780a1060a 0xa401d87d70552))) (q (q (w 0x36e3b287f501d2 0x3b406ec4911369 0x1d41df80db0f86 0x1d46b38c8e81b7) (w 0x46e01d87d701b6 0x1d9439380d91145 0x32448f41d18f86 0x1f0c15481d1019e)) (q (w 0xec3eb826d0236 0x11dc03a87650052 0x1a0431e40cf81b6 0xc741a0809681b7) (w 0xefc03a8009130e 0x1d601480cf0aa2 0xaa407480c51935 0x15443fa80750f86))))))) (q (q (q (q (q (q (w 0x1e3c0508765019e 0xa401d87d71022 0x25e1cd83a480eb 0x2342062c0ef0999) (w 0xe6c34540cf8736 0x7461cd86908237 0x27920fac39b0d25 0xe6c447421f8736)) (q (w 0x9b61cd86d084bb 0x1a1a140c39b0d45 0xe6c52342b78736 0xb2e1cd82e08583) (w 0x278a166c39b0e01 0xe6c54642e18736 0xba61cd8aec85c7 0x2dca177c39b15cd))) (q (q (w 0xe6c62f435d8736 0xeb61cd8cec874b 0x33c21f0c39b1495 0xe6c68943ed8736) (w 0x2061cd808087df 0x34c21f9c39b1a89 0xe6c09f440f8736 0x10661cd8d8a827f)) (q (w 0x36ea219c39b0f39 0xe6c00d44998736 0x127e1cd88d68037 0x1fba25dc39b1551) (w 0xe6c0f9450f8736 0x4e1cd801283e7 0x34322a3c39b0fc5 0xe6c363456f8736)))) (q (q (q (w 0x58e1cd81628b83 0x11a2157c39b055d 0xe6c1eb44698736 0x61cd800087af) (w 0x11820adc39b02b5 0xe6c1e044618736 0x17b61cd8c7c8783 0x13b22a1c39b0a85)) (q (w 0xe6c25b44ed8736 0x14ee1cd853a896f 0x1fc2056c39b0159 0x167c318415f82be) (w 0x11d400f89708737 0x2daa2f8c6bb09aa 0x1aec26a85f10292 0x2bd43fb87c48be3))) (q (q (w 0x1ca43b28b65002e 0x167c1cd86ff01a6 0x20921cdc0750be2 0x115c1e7800b1b42) (w 0x200c00f84d1099a 0x8ec708459f8736 0xfd41fb88250596 0x115c408893d1406)) (q (w 0x26d44c8852f0c8a 0x200c37f859f07a2 0xe6c00f84cd08f2 0x2bac1f98b6487ef) (w 0x210c00b87651bb2 0x26ec4128ae90876 0x2141fe83fb0a5e 0x200c3c788111322))))) (q (q (q (q (w 0xc43e1839b103e 0xfdc0138eb910ca 0x134426683b508ae 0x200c4d4839b003e) (w 0x20d41ca401f8736 0x34c182829f0306 0x5f2013c765003e 0x21e415b852f06de)) (q (w 0x61c09381350106 0x200c3c788110306 0x1041cd876501a6 0x7c07780f30dfe) (w 0xc419287268063 0x1d92013c7c3004e 0x7c069803196ca 0x5a013c027002e))) (q (q (w 0x34c01381090062 0xd341a9401f803e 0xc60ac8c42804f 0x5d2042c55110d5) (w 0x6f401640f38d02 0x5d665e8be8805b 0x1e621cdc551108d 0x38541cb43f78aa2)) (q (w 0x2a4c39a43fd830a 0x1f5475f88288b3f 0x2a4c39645f18f82 0x1f4424d82b88c47) (w 0x2ce46838acd01da 0x229c0f1853504c2 0x189603385510682 0x1482095c12b0f3d)))) (q (q (q (w 0x154251463588ea 0x1724124835c80ab 0xc5a124c3fb12aa 0x172616186fb1072) (w 0xb0431eca450b81 0x38e07184ab0c9b 0xe5c0ff83711139 0x12620ffc6070732)) (q (w 0xdc624983bd1542 0xd561aa804906ad 0x48c06480370dfd 0x2f8201bc18b023e) (w 0x1f415b41238aa2 0xadc346466189da 0xd142b881248d0f 0xd166248050824b))) (q (q (w 0xbd6065833905e9 0xe5a345c44f0199 0x156a0adc38302b6 0x7141c646918896) (w 0x1a6611c8dde8d27 0x1ada34dcde10f85 0x216c18e84d50b46 0x1a7e1cc8a510c0e)) (q (w 0x294416c83dd1341 0x2ce2351c3970732 0x15fc11f44af895e 0x21ec0f18229046a) (w 0x1a965328170847f 0x1dbc3dd81f508d1 0x2d9477080d701aa 0x4d40fa46a9913e)))))) (q (q (q (q (q (w 0x22dc0c381830106 0x227c3b787bb08d2 0x1ee2192c3250d57 0x84e08083250426) (w 0xc1c192c1c50fc9 0x1aac00b80d90d6f 0xc9400b46a98d52 0x347c3dc8b65060e)) (q (w 0x40608082130d52 0x1a5c0fd80c70209 0x2bc4099840f07ae 0x78456d87cd0062) (w 0x1f94271836f0496 0x1fec0098399072a 0xfb2009c1270efa 0xdcc0be816309ce))) (q (q (w 0x7d415b87fb0932 0x20c2a8877d00fa 0x8d446040c78132 0x24ac0cc80c70062) (w 0x7440d782430e42 0x3324093877d0ff6 0xcc4196831d00f2 0x61c03e80830026)) (q (w 0x2d9400b81e10306 0xc62a880990202 0x66439e86a50f99 0xc405081290266) (w 0x33240c1812703c2 0x2d9400b818700f2 0xc62a880990202 0x31e68284bf11b1)))) (q (q (q (w 0x201c0188a050632 0x20c009831d066a 0x61c0c1801700fa 0x264080868116ca) (w 0xc62009c55111be 0xddc3e640319742 0x110c20b855a820b 0x2f1422141fb8896)) (q (w 0x1df43fd84b70096 0x200a109c18101ae 0x6040fd821314a2 0x84e04c80130aa2) (w 0x2862125c7fb02c5 0x92c25b83258896 0x84c0c2807d116e 0x1fec3be801301ae))) (q (q (w 0xada009c5510132 0x61c0c18083026a 0x28da109c89f116e 0x6840d2852f12de) (w 0x11a412e82130346 0x68627384e3137e 0x61c41980830001 0x35e414b41a3913e)) (q (w 0xadc00083990d6a 0x11940d180d70206 0x1e044ba86110c1e 0x15dc0d581a7035a) (w 0x6842bc85750ae6 0x4c4c8889f05ee 0x2642a888df0202 0x4e041845c8003))))) (q (q (q (q (w 0x612080c12f162e 0x94435140138026 0x12da081c6070c0a 0x281406341a181ae) (w 0x237c34081e31672 0x31e03383410aa2 0x1c9a0d1c8a5002d 0x31c0d2c71d1346)) (q (w 0x1252063c0010aa2 0x13d475784cf131e 0x3d41a0884910e2 0x1a0406381a500ce) (w 0x31e000855111be 0x34841028bb50601 0x24c0c5854b050a 0x125c08f8121011e))) (q (q (w 0x263c30a848114f6 0xb3a049c84908ae 0x22cc1738a7b02e2 0xf3c1d48e91016a) (w 0x212414f8093099e 0x19c2a888df188a 0x1112049c03901ea 0x348c05aca2f178a)) (q (w 0x6641158299041a 0x4861da86470fd2 0x4840b8c2ed0ced 0x2d2090c339063a) (w 0x69e1da8299041a 0x94c12b8b710169 0x342068051034e 0xf7c1f281210012)))) (q (q (q (w 0x15b403383cf074e 0x1e0a004c3b50672 0x241d781e10056 0x1a004c33900ce) (w 0x3d403383af05da 0x4862a888df0072 0xf020b8c31d02e1 0x1f543ed860f0c56)) (q (w 0x4ec3e787d30602 0xd3c4ca41a7913e 0x69c3ff87cd1002 0x7ec0c280a5072a) (w 0x39ec12a41a7830e 0x23d406080b705aa 0x83413282570456 0x115c13481a700f2))) (q (q (w 0x1edc3f482990486 0x2c1205bc06711be 0x2dc028822d1a46 0x5c43db87e90532) (w 0xce400484cf0242 0x237c2b68093063a 0x19c06380990aa2 0x39ea004c03901ea)) (q (w 0x191c75280c9017e 0xdbc43d823f04ae 0x237c1cc83950516 0x2ce418e81e30aa2) (w 0x12bc01c88830af6 0x26004806701ea 0x22408c86db0dfd 0x26c04f81170e12)))))))) (q (q (q (q (q (q (q (w 0x2ebc0c5806f0532 0x191a049c52900ce 0x24c16f800d0fd2 0x4345d7409380ce) (w 0x345c15a82e505ce 0x112429480931272 0x13542ae8a510ab2 0x237c07a80390012)) (q (w 0xcbc62c40098aa2 0x113c42c87b10c5a 0x3994270826d0e4e 0x26fc387871f0e46) (w 0xe6395871d1312 0x34c108850100e5 0x1b243f28d0711ee 0x216427683910516))) (q (q (w 0x113c4b78a511216 0x1c9c0f185831312 0x26446f84a50072 0x1cac38f85510e3a) (w 0xe600080c70012 0x21c00d82910e4d 0x1c7c3878039002e 0x2600080990012)) (q (w 0x4e0c180970025 0x641ea82b709d9 0x4d428284410886 0x14f412e4039913e) (w 0x336430b40938912 0x197429f831d0316 0x1f3441d83050e7a 0x103c05082ab0252)))) (q (q (q (w 0x20c0c08093056e 0x240d2806700fa 0x135446f80990002 0x7d2049c551024e) (w 0x39406f826d0096 0x24c0c381fb0886 0x156c2ae80390912 0x9bc18440938132)) (q (w 0x3aa04bc2a90a8e 0x21c44448b810256 0x2e6c04dc8c10f52 0x1e40c080970f9a) (w 0x26241ea8807088a 0x1a0409380390126 0x26400081a500ce 0x15742ad855111be))) (q (q (w 0x264340809a8127 0x26e03380791b8a 0xbcc08f818b175d 0x1a04438888901d6) (w 0x55204fc0670aa2 0x371404f831d0f52 0x224c47b409f80ce 0x105c21082171002)) (q (w 0xc9c13681550b0e 0x19c04f88071312 0x129446f8001034a 0x157426a855b0912) (w 0x23ca04fc5510dae 0x27c3e682a90cbe 0x154446f84a508ce 0x34c2ae855b0912))))) (q (q (q (q (w 0x61403c818301be 0x7d44dd86e50132 0x61407280df00fa 0x24e04c80930306) (w 0x24c04fc9bb0f71 0x1e5a049c5510012 0xc7432486271112 0x65c3b783030c22)) (q (w 0x237c34081950322 0x26ec3fd40b78aa2 0x6942ae80b70126 0x24e2a880010012) (w 0x24c22780090f85 0x1d1c4268100816f 0x97205fc78f1022 0x227c1f9842709c2))) (q (q (w 0x1984697826c818f 0x60c041813503ea 0x20443c780c7030e 0x112c226844f105a) (w 0x2dc0498099113e 0x3ae5908ee4818f 0x231c6e98e2d13a1 0x3ac37f80ef0192)) (q (w 0x62c38484f51772 0x113400940c980ce 0xe6418e80368027 0x3240c3828b01a6) (w 0x49c187865d0136 0x20443c780bf0026 0x69403380c709ea 0x112404c80010012)))) (q (q (q (w 0x2dc049844d089e 0x24c5e2855111be 0xf2c2d040018aa2 0xddc479400983ce) (w 0xafc2e885e8806f 0x26619987468127 0x1ce204dc3c50765 0x11e445640b7880e)) (q (w 0x67c0ce86b0817f 0xa2410487d0818f 0x32c1c440c9850e 0x19603281c102f6) (w 0x2902075c00109a5 0x280432341018002 0x3d40808341100a 0xa4400d410d8002))) (q (q (w 0x60c5118508822f 0x1b7420141198002 0x352c3a2411b8236 0x12cc1e9855c823f) (w 0x48629e83ed0b82 0xbba094c1f50b81 0x12c2e7412b8106 0x18fc30c41558092)) (q (w 0xc220b8c6810cce 0x12ac16041a58552 0x80c06441a781c2 0x8f400b807917ae) (w 0x43408b65030e 0x6b600085528357 0x3862079c0f31c85 0x87a0e0c6811196)))))) (q (q (q (q (q (w 0x20f41f681370256 0x1c7c3408377091a 0x80e000871b0e1e 0x326c18481330185) (w 0x1524061c2a9131a 0x1c3c38f82030e2a 0x80e000871b0e1a 0x1a0419d8be50cd5)) (q (w 0xcfc33f8a04840b 0x82600086810a6a 0x4108c4b90ab5 0x8fe11480168427) (w 0x1c2c0d387bd16ca 0x84c2a083ed0aaa 0x1c7c10282091946 0x80c71d870d0e1e))) (q (q (w 0x1d3c38d84d9035a 0x9b2104c00109aa 0x38f462783a50896 0x7040d58ca28497) (w 0x20c00b8b9b0496 0x22fc5b2812700f2 0x82438a8549131a 0x1d3c26a82031c76)) (q (w 0x136426b870f0e3e 0x706000871b0e1a 0x10d40d386e10f41 0x14f41f6855504ba) (w 0x20f409b8133091a 0x1c7c26a868106ee 0x1c6c26c84d70e1e 0x7040d6870d09fe)))) (q (q (q (w 0x80e38b80010e9e 0xbbc1f6869104d9 0x15240c181870106 0x1c3c38f87170406) (w 0x1c3438d84d909ae 0x56c71e42038002 0x45c481270292 0x81c65142098586)) (q (w 0x1354340863b0412 0x1d3c0d6870f0e3e 0x82610181c10002 0x174428b88cb0cd5) (w 0x35f2125c6810e22 0x9460a483870f0a 0x94471e85410425 0x152426a824b1946))) (q (q (w 0x1c340e082030412 0x6ac000874f035a 0x80c10485490496 0x1d3c0d6870d09aa) (w 0xca0d5c1c10002 0x7060008353040a 0x2e240a5814d0365 0x35425d40f381e6)) (q (w 0x5c5b2808712c2 0x34a42aa87bd0452 0x1d6407980110422 0x704103877b035a) (w 0xcc1a987790fda 0x135434084dd09ce 0x3ce0d580010e9e 0x2d9409380791b7d))))) (q (q (q (q (w 0x19aa0d5c183030e 0x70634088cb0f4a 0x1ffa101ca9d002d 0x1572102c77d015a) (w 0x160400b42079d96 0x84672084b28413 0x1e12109c83f002d 0x5a125c5ab070e)) (q (w 0x29441df42519176 0x3932079c0f30002 0x3a841d942538536 0x95e238886684ab) (w 0x99600085bb0ebd 0xa1650281d50e41 0x219c29682550069 0x14420285150696))) (q (q (w 0x334a01ac2650ad2 0x47461542558bda 0x2924370825c84cb 0x15745228539089a) (w 0x127410842b58ab2 0x1d7472082b48423 0x12c5ac42bf893a 0x269c1cf807d030a)) (q (w 0x15740738a45089a 0xb561de854d0ab2 0xc7445588bd14f5 0x3cc0c387e500f2) (w 0xc543538e4285cb 0xe5c18e836f19fe 0x78c247828b0732 0x3cc000803306a6)))) (q (q (q (w 0x2ce4076849a85cf 0x1e418e88a719fe 0x3cc00081870fca 0x1cc72342ed83c6) (w 0xbb406984a904e2 0x22c2039c0f300ce 0x66429d8ccb118e 0x25bc0e281d90fd2)) (q (w 0x159c7288d1107b2 0x394c2c08b9b0cba 0x136c40c8797012e 0x49c45f807901d2) (w 0xb9c0398887131a 0x221407980670002 0x1ce079806705ce 0x2ce42578d870755))) (q (q (w 0x417680d304e2 0x371a138c0f300ce 0x9c424e82ed81d2 0x3cc03382e700e6) (w 0x972039c073040e 0x1ecc3e1840f0dfa 0x5e2103c7bb0ede 0xe5c752818b09e6)) (q (w 0x352c23041798516 0x65415482ab0d36 0x5e414381c50612 0x19ac17882f3040e) (w 0x1ed40b883430b46 0x49c27f80f30d02 0x61c04180790306 0x3a6c0b8c0010066))))))) (q (q (q (q (q (q (w 0x2b040c3807901b6 0x1f520bcc0f30d02 0xc24154869b155a 0x5b42d181c5040e) (w 0x2b0406d81711382 0x1e40c180f30d02 0x61c04181790ace 0x2e6c3da40db8002)) (q (w 0x1e406d816d8382 0x2b040c18187024e 0x25ba06dc0f30d02 0x1dbc3e1844f0c9a) (w 0x12ac07480e10f76 0xcc26b84d901b6 0x19c2a984d50002 0x3cc039800104e2))) (q (q (w 0x9c424e803281b7 0xcc17680db0002 0x36e06d800104e2 0x189459c80ed179d) (w 0x16c20b8c0f30682 0x70664d81798722 0x7043aa87fd0c45 0x1d94765869f0516)) (q (w 0x1d7403382690b86 0x70607986811582 0x2e340e28409060d 0x3b2c34f828b15f2) (w 0x1a040e085670eca 0x154c0b887530eb2 0x3cc03380730002 0x156c26a80e301b6)))) (q (q (q (w 0x5c43a98ecb0aba 0x1cc07980670aa6 0x36c3ac874d0eba 0x220416f40738002) (w 0xcc079800106a6 0x1dcc16a40db8002 0x1f4c3ed87cb0f9e 0x5c607481a481c7)) (q (w 0x120a0d2c0e306a5 0x20bc16f851918d2 0x33bc0798165177e 0x15b40798067034a) (w 0xea0b2c0010aa6 0x7441d84db14a2 0x38c11b8bbf0a32 0x154c2b680f300ce))) (q (q (w 0x403981650066 0xef452282e0803b 0x208c071c96f089e 0x1bfa0b2c4db1ca2) (w 0x59452841a580ea 0x204416a41c183de 0x7bc0e08165103e 0x170c039801d004e)) (q (w 0x76000855309fe 0x20243df80910185 0x2343c9402783de 0x24607986810682) (w 0x113c26b84d90279 0x22844ed83bd12de 0x30e3eb87d30f9e 0x1f0c4f081790a8d))))) (q (q (q (q (w 0x7bc07188110d36 0x3cc0338269004e 0x30c000807306a6 0x2441a984ff0b86) (w 0x42a98cef003a 0x3cc03380730ada 0x15b4079806719e6 0x13640a9401d80e6)) (q (w 0x3b2c528855b09ae 0x13fc3ae87651c82 0x170c0008353035a 0x19c6798073003a) (w 0x76039856d01e6 0x246079833d0f29 0x2362061c6930061 0xd04340866f023a))) (q (q (w 0x994018413d81e6 0x4f426a821101a6 0x4f61de80318d02 0x1c1c11a814d0a89) (w 0x2ff40cd895882cb 0xd040278ab7050a 0x154c26a84db02ca 0x34c07680f10422)) (q (w 0x3cc033868105be 0x9c3e941658002 0x9e00080330ec2 0x5b204bc097030d) (w 0x60c0c3812700f2 0x3a43b782d482db 0xb920bcc0e90f76 0xc5fe80d30622)))) (q (q (q (w 0xd4c07980db05be 0x1ef469440db8002 0x25bc06d81b70452 0x41a987f50eb2) (w 0x7063d883ec81b7 0x25bc22781ff05a2 0x1e1c40f87d31016 0x29141cf41ff9012)) (q (w 0x25bc1de8083096a 0x136c72887971032 0x61c0c1804309b2 0x1e43da813d040f) (w 0x40798067030e 0x20a40618e4e827b 0xc439040c38002 0x34c25580c30682))) (q (q (w 0x136c26c81ff027a 0x1cc00e855301b6 0x3cc03380910002 0x4f6528881e8187) (w 0x4f470f81ef05a9 0x37d41ce822083ff 0x30c10880d303fe 0x4039855301b6)) (q (w 0x30e07980670122 0x39045bc80310215 0x36c06187611d96 0x24400080730aa6) (w 0x1e4a018c0f300ce 0x3cc34088230682 0x18f44b74091837a 0x113c25580c3834e)))))) (q (q (q (q (q (w 0x394410387971032 0x714607410b89b6 0xd043378d050b46 0x135426d80910216) (w 0x403980f30d02 0x294405e4091837a 0x1244313829f059e 0x7fc6fa8341183a)) (q (w 0x1a04048821101a6 0x4039855301b6 0xc40de80f300ce 0x1a7c137838c8063) (w 0x1d943b18e4116c6 0x24634087611d96 0x113c0d581a7055d 0x20243c3813d0e86))) (q (q (w 0x19bc255811c817b 0x42c1a0816d140a 0x19c000868109aa 0xd0466f410b81e6) (w 0x7fc0698df51972 0x1ef405e810b0422 0x4240b281b70452 0x154c06d80910062)) (q (w 0x7400080f300ce 0x5e4108403180e6 0x1f0c0748096817b 0xcc3c788110fae) (w 0x15d412e40978002 0x15840418589056e 0x291455083ff16c6 0xef44ed844f01c6)))) (q (q (q (w 0x25c06dc1ef12de 0x24405e84d709b2 0x1cc01381ad09fe 0x40188033003a) (w 0x25e229855c804f 0x208c0b6823d157d 0x42e07986810856 0x73403e82b70de1)) (q (w 0x15841c688bf03ee 0x2a8441288110f86 0x136408583bd01b6 0x19c26a84db09ae) (w 0x24427f802701e6 0xcc00e81ef035a 0x9e03980010062 0x9c10881790279))) (q (q (w 0xcc00e80730122 0x155a00ec0010062 0x3a445f816d00f2 0x1ee2013c0f30d02) (w 0x206a018c7c1076e 0x221c6e340739a9e 0x1c3f48b8c8123 0xae418a40078002)) (q (w 0x7407981e30672 0x4760648b388217 0x66a0b2c37706f9 0x145423d874b07b2) (w 0x742b485af19de 0x5b60d680f300ce 0xe5403681e91161 0x42c0bccea51c16))))) (q (q (q (q (w 0x26320d5c0f300ce 0x168c1178b6d1502 0x67403481ea83d3 0x174c1fc851508f6) (w 0x2fa40ba85930bc2 0x178c75283970516 0x13542b8866903d2 0x43c0e485d10686)) (q (w 0x1a040de810b0356 0x3cc000835300ce 0x2332034c1ad003a 0x76c0cc852d0176) (w 0x145474d88c901a2 0x1e346778e6307b2 0x15a402880071332 0x3cc033801d0002))) (q (q (w 0xb1444140d1835a 0x21ec57c81b30482 0x312414c8ad50b8a 0x43e00e81e31c8e) (w 0x5e2003cc49000d 0x3cc03380d1021e 0xd0468340d180d2 0x1cd46a587c282eb)) (q (w 0x106439f850e82f3 0xc246a58083032a 0x2634021826f0bbe 0xd4c00e80e9117e) (w 0xc8c1cb8d850002 0x3a941f38179063e 0x90c14c80d102ea 0x3cc0338069000e)))) (q (q (q (w 0x4c43048be880d3 0x40db81d90536 0x3460798067003a 0x14f4166406980d2) (w 0x36ac50d84db09ae 0x1b41a78a5112de 0x3a44c68ccb0612 0x1b475e875480db)) (q (w 0x26b41458be9038a 0x19c00e865b0be2 0x41a9809101e6 0x42c16881bd02da) (w 0x1002036c0f300ce 0x1c4439817f0a2e 0x13e42b884f30316 0x6b4340806d0392))) (q (q (w 0x7407980690196 0x1444169864280db 0x1e3429985db0a32 0x15a4028822d1332) (w 0x3cc033801d0002 0x19a065c1ad000e 0x1b406580f3021e 0x1f241c9410b80d2)) (q (w 0xd4c08580910cb6 0x1a403680cb0002 0x2d9c02d85248197 0x13cc162819d0bf2) (w 0x35a44cc8625159a 0x4340834104c2 0x6b40798067003a 0x1f040b287c280b7))))))))) (q (q (q (q (q (q (q (q (w 0x42e3dd876f0f66 0x13cc2ad803d1c55 0x83201ec18b0a52 0x1d9437f88bf0456) (w 0x3cc033801d0052 0x23c40bd4029835a 0x263445f812700f2 0x1d540b28c98821f)) (q (w 0xa4087875d0e9a 0xa6457c810b007a 0x41a9818b00de 0x3cc03380350c8a) (w 0x1c034801d00b6 0x3440d680cb00da 0xd1428a852c8053 0xd600e8c490af6))) (q (q (w 0xa6c690819b0505 0x348201ec0f300ce 0x3cc033808d13fa 0xb145ec898680b7) (w 0x3a6c13e808b018e 0x19c752805b006a 0x16e00e81ad01e6 0x2344248b6715f5)) (q (w 0x6b407980670672 0x3b40a18a7280d3 0x77c063847b058a 0x1a401a829904fa) (w 0x3cc033805b0316 0xf202dc01d035a 0x329c47181d501da 0xf6079806700b6)))) (q (q (q (w 0x208a02dc0e90499 0x1b63cb8069815a 0x7403684db0939 0x41a9806d89fe) (w 0xd4c00e805b035a 0x6b401e80290002 0x390426d82b4807b 0x7401e875d0ed2)) (q (w 0xa4000835309fe 0x16fc334403d835a 0x6e431d85d109f2 0x3cc1a0801d0d02) (w 0x6cc162898680df 0x3cc424801d04fa 0x2341298034811b 0xd040d6806700de))) (q (q (w 0xd601e802901e6 0x13fc0798023057d 0xd402d8029007a 0x740d6800106a6) (w 0x3b2c3d383e080b7 0x16c3a687610046 0xd4c27f801d01e6 0xa401e80350002)) (q (w 0x136c09e4035835a 0xa400083531046 0x20640b28828807b 0x7bc72984db1ca2) (w 0xd400e800106a6 0x387c15a405b8052 0x13fc1de805b1bea 0xf400081ad06a6))))) (q (q (q (q (w 0x21fc3da403d803a 0x16e04487f71992 0x1f4c40e8165103d 0xa401a86451012) (w 0xad2037c03d003a 0x15cc2d1866f09aa 0xc640e2858f0b1a 0x1bc1de80ad01a6)) (q (w 0xd4c27f868103de 0x7407983410002 0x1be01e8029035a 0x1d24037805b0dd1) (w 0xa401a856b0f5e 0xd0442481ad003a 0xd60798067007a 0xad202dc7bb0569))) (q (q (w 0x12b402d89850eba 0x3cc0118157057e 0xd4c011c4ff003a 0xa40d68001006a) (w 0x145c3f84029807a 0x740cf819b0c36 0x3b46b28836806b 0xb0c5fe8b85006a)) (q (w 0x3cc033801d0002 0x113c44e4035835a 0xe5c191831f105a 0x44c3cb826f0d6e) (w 0x36ac041888709b6 0x19c00e8187093a 0x4019834d01e6 0x24201ec029006a)))) (q (q (q (w 0xcc2c1803d01d2 0xf601480350002 0x136c70582730ca1 0x1ac00080330ed2) (w 0xa401a803d00b7 0x3cc0138066807b 0x9e00080350066 0x9e01384d50939)) (q (w 0x22c64a85ef1711 0x8a465c8dc50532 0x6b40798067003a 0x7245608ac280cf) (w 0x1be00e80f30d02 0xcc033849d09aa 0xcc0138001006a 0xf40148001006a))) (q (q (w 0x2360d385c0804f 0x3a403386d900dd 0x401a8033004e 0x1a013c03d0052) (w 0x13540e48ac100ce 0x1a040138ecb0aba 0xa401e801d01e6 0x13fc00e82b4800f)) (q (w 0x221c3dd8033035a 0xcc3df83bd0002 0x1c01480350002 0x1c03681ac803b) (w 0xd4019801d01d2 0xd402d80010052 0x8c0d6401d8052 0xd400080070066)))))) (q (q (q (q (q (w 0xf0a000c01d0052 0x7d43774007851a 0x12bc08e401d8aca 0x10ec285402383c6) (w 0x1e401140278ab6 0xa60c1818501a6 0x9e0c2852f004d 0x34c074800b06a5)) (q (w 0x8c02c88a6806b 0x25840148016807b 0x9e09d80268053 0x16622786a30c0d) (w 0x180a02dc3771215 0x58a033c5750aee 0xcb434a806d893e 0xcb4734406f864a))) (q (q (w 0xddc06b81d110da 0x13cc5f087708197 0x29a426683c508ee 0x1ce2068c00109a2) (w 0x3b60008be1084a 0x45a079c0011369 0x1dcc3e7810b9a86 0xbbc19285c0821f)) (q (w 0x61c24e81830106 0x1f4041850e823b 0x151c0c38293052a 0x50e73780588263) (w 0x1cba0abc087022d 0xc44592883111d6 0x15a4005859909ee 0x5b67498e808017)))) (q (q (q (w 0x51c29080b710bd 0x131c3db40b78002 0x229c03088dc828f 0x87c2e0816280c3) (w 0xc9409b818102f3 0x15dc4ba417b823a 0x34c4ad417f8aea 0x58a0d3c37706b6)) (q (w 0xc944c4826d09c2 0x6b60ca897c8357 0x7260f1846b14f5 0x1e220edc00704e9) (w 0x4b6096837519b6 0x28c33e841d0599 0x1a52051c3770ab6 0x14f409082cd1652))) (q (q (w 0x23e426c84d70146 0xf6c0938323063e 0x28e00080e90306 0x78c453872911b9) (w 0x33403c8d43002e 0x1d1a0efc00108ea 0x21c066844f1c1a 0x67c27b41e98002)) (q (w 0x434141eb833a 0x7fe318835283ef 0x40c1812711f1 0x644218878e840f) (w 0x61c0958182841b 0x1dcc08587d68257 0xddc003410b8f9e 0x1f5c408821d14f2))))) (q (q (q (q (w 0x84631a8352800f 0x25604a83270725 0x1a32110cd3f002d 0x8a609d840f0ff6) (w 0x172a115c07d0309 0x25ba10dc21b0bd6 0x2b2117c44f0072 0x7fa11ecb590302)) (q (w 0x3220ffc0d301d2 0x7845d683190572 0xa4c287424181f2 0x90e2a3807d052a) (w 0x4296851d0339 0x936000868a833b 0x452129ccef0335 0x29444b784d50a52))) (q (q (w 0x22e0458016822b 0x462132c381072d 0x9be297899109aa 0x4fc294838302f9) (w 0x2940738523056e 0x8f405683f50096 0x296000812709fe 0x111c20a804b0235)) (q (w 0x46e0c080e716c6 0x8f62bc85770cf5 0xc140c380ab0931 0xae40ea857a8157) (w 0x1802138c3170632 0x9ce13685e70836 0x4a142cded0035 0x2f14187878f1022)))) (q (q (q (w 0x8b611686ce850f 0x2f14227825f0fad 0xafe14a839884bf 0x341c141833b0459) (w 0x181c50f828b0faa 0x8b60f185a30b76 0xc3c48589bb0209 0xa1a082c25f0052)) (q (w 0x1f0a12fcbf9089e 0xde18787d7006e 0x8a2143c9bb0f99 0xa5414980e5063e) (w 0x23cc2a38131072a 0xddc4dd877d0f72 0x97c01b828702fe 0x287c52d4037820a))) (q (q (w 0x1b4c14083d507ba 0x2f1401381068453 0x97e19182be804f 0x26ea140c0831a91) (w 0x1df40984027804e 0xa1e3e688030ff6 0xa1c01a81651001 0x1fec3be80f30c8a)) (q (w 0x9c3e688030f72 0x24aa01ac105006e 0xddc28640378676 0xa1e07b82c6820b) (w 0x9ba15fc3d1079d 0x2b22162c16b0276 0x38421a81f50b82 0x386c2958047002a))))))) (q (q (q (q (q (q (w 0x37541bd883310aa 0x117c742816b0276 0x11e16283530742 0xfbc1ea82c10255) (w 0x4dc099806f09d6 0x20f414a82930dce 0x29e443683250452 0x1fec3be864506ee)) (q (w 0x170c2ae855b0912 0x4ee3be85c301c6 0x286c43685a30ed5 0x36a162c377143e) (w 0x200206dc35309b2 0x157426a813b058a 0x1f343ff8bc51006 0x11e0798035008e))) (q (q (w 0x416023810502d5 0x4ee3fb8c550fcd 0x8e4044814f0c0d 0x9c43368db10b46) (w 0x53e0de85d10676 0x1e474d8cc90f69 0x1c720a7c14f030e 0x17e452880dd0342)) (q (w 0x1df40a780d305b6 0x4dc34188030ff6 0x3764018d350002 0x17e41718bad057d) (w 0x34c26884cd076a 0x14f42e187fb0306 0x34d4000896f0a72 0x25bc29e8bc501ba)))) (q (q (q (w 0xac58c40dd9006 0x1dfc07c81e10482 0xa1c34180dd1d1a 0x38408d40dd8002) (w 0x8141bb883d077a 0x1f342e180dd06a6 0x1fec4018157002e 0x59206ec7ff0efa)) (q (w 0x1fec40187cd0c8a 0x3cc06e88010efa 0xd601a8047020a 0x34c6d382430ca9) (w 0x157409880e509aa 0x1fec5e287b91006 0xd412c80270efa 0x79c63c40278002))) (q (q (w 0x205c0b08774806b 0x5a023c47703c6 0x1f3c1268047022e 0x94a023c7d70ee6) (w 0x8c01e88a701ee 0x1e46a18017102e 0x21ba023c027008e 0x246400b40dd845a)) (q (w 0x1f542b380dd020b 0x41c3eb80f3008e 0x7240c58064808f 0xd0421181751d4a) (w 0x14a471d80171216 0x156c2ae810b024e 0x1f5c07980470052 0x2c0ef4047820e))))) (q (q (q (q (w 0x5c4cc8b7480cb 0x15a44e2810f0e92 0x3f401788a4821f 0x324444186630682) (w 0x7dc06e824d0bf2 0x30d42e882f481bb 0x4ec1b78ea5171a 0xe5c0018bc700ba)) (q (w 0x229c03088cf11ba 0x78c06e80790046 0x3cc0838065021e 0x1f5408280010fae) (w 0x41c0238065021e 0x8e01380f30fae 0xd62023c5df0309 0x574076405d89e6))) (q (q (w 0x1762dc805d06b2 0x1e4043803d002d 0x281c291405d80ba 0x397420588eb00cb) (w 0x403a805d0012 0x198c0b081c88013 0x78c00088170d06 0x242278ac7002e)) (q (w 0xf2004c0f30b46 0x205c43786ff0112 0x13cc6c88a9880bb 0x21c1ac81230002) (w 0x1d437f805d002e 0x37601a844f00bb 0x176079803500b9 0xf40a380790199)))) (q (q (q (w 0x40f1886f114a 0x2b1c2ba8284807b 0x5c04380cd8522 0x2406e805d007a) (w 0x2b52004c02701e6 0x1d437f837713fa 0x147a02ec1e3007b 0x37c403c88a700c2)) (q (w 0xed40a3805d139e 0x159c0f1881719ca 0x13cc023405d8002 0x162c0f3864681bb) (w 0x32a07ec075034a 0x2dc07e40cb81aa 0x3cc2dc80dd008e 0x2402e8017010e))) (q (q (w 0x5c56780270046 0x8c01385a300ba 0x32c5b2405d8012 0x204407e87270082) (w 0x113c06640cb8f1e 0x6ec04380cb019b 0x1742b3886f002e 0x8c01380f30012)) (q (w 0x1e3c408817a8013 0xd4c014805b00bb 0x5a004c0230012 0x273c3a381e9034e) (w 0xa6079847509de 0xe9c1d484f10f35 0x5c0f1806080b7 0x6941268079010e)))))) (q (q (q (q (q (w 0x27fc01487df0a3a 0x2e000800b08ea 0xecc4cb84710eed 0x20c42628a63005e) (w 0x102c1a58e5d03ce 0x1ebc3a48051080a 0x15ea014c569138a 0x341c64882b90532)) (q (w 0xbe0fb85bb0cc6 0xf34001802b11b9 0xa40f1802f114a 0x3340038016805f) (w 0xbdc0178017010e 0x2400580f30052 0xf2003c0270046 0xbe0f1852912de))) (q (q (w 0x32444418341178d 0x251423d85f9033e 0x21bc45283c9005e 0xbe00085b9074e) (w 0x204410e837703b5 0x5c04380cd010e 0x3cc0148007005e 0x8c004800b05ee)) (q (w 0x60441e4007804e 0x7bc4048377023a 0x2e2e082d48013 0x20c24384c903e9) (w 0x127c45b81870306 0x139c3ea83011456 0x1dd438b804119de 0x15b456f8817021a)))) (q (q (q (w 0x13542ad87730f9e 0x122406d81070aba 0x42c2ad855d002e 0x3cc3e987d7020e) (w 0x1b54139402389fe 0x2bc4273881d0f62 0x434375872319de 0xa541498017102e)) (q (w 0x55c4b784d50912 0x1e1c40f813d0286 0x2b7c2b686451012 0x135450a838c8053) (w 0x44b78559104a 0x7f416e8a36805f 0x14e410d860f0772 0xe346068a7910da))) (q (q (w 0x294201ec8250ac2 0xbc01e844f06a2 0x191c6778457038a 0x61c069889b1656) (w 0x205c56f856d03f6 0x103c41e402f8002 0x1e3c408837702fa 0x103c35a403d92de)) (q (w 0x86c41e81f9052e 0x15841bb8a7910da 0x29e2028c78f104a 0x1c9457884e70382) (w 0x135408682c50f16 0x1442278a5102fe 0x33bc72e403d807a 0x205c0178083007a))))) (q (q (q (q (w 0xa456f856d04d2 0x3cc01380070046 0x1c9c06b83d68053 0xa44147828d1022) (w 0x25845b28ded07fa 0xa400b8815010e 0x9c003802301e6 0x207c004899c8053)) (q (w 0xbbc408800a805f 0x61c0c2899d01ce 0x8f4005403d83f6 0x1f40fa8377064a) (w 0xef4550803d0106 0xa41a981ef005e 0x8e00380270046 0x4ea014c6bb0339))) (q (q (w 0x1884318858b0166 0x934023815d08ea 0x3cc011802708ea 0xf605988f4805f) (w 0x13dc39483110511 0x3e401e856b0c16 0x148431889310a9e 0x1e423a842f050e)) (q (w 0x15ac014403d8002 0x25bc08a84d50a52 0x20f2014c47514a2 0xbc1bb803d024e) (w 0x1c14380290fae 0xa607980270046 0x291407082c10b81 0x2b40618a50805f)))) (q (q (q (w 0x1f4c3eb8107077a 0x61201ec1ef0f9e 0x3a62023c99d00ba 0x7bc40f80ad0302) (w 0xef401780ac80a3 0x29444b7817f0012 0xf40238051089e 0x13fc014835303de)) (q (w 0x260138023000e 0xa623a824d0fad 0xa41a980a512c1 0x21c3e787730fa6) (w 0x5746c886308053 0x11c1a9402f810e 0x5c0438029005e 0x9c01180070012))) (q (q (w 0x260558182800f 0x7d41cf844b055d 0x2a8425a807d06e2 0x22fc4c6828109b2) (w 0x1ecc05e83bd01d2 0x8e3e787730fa6 0x472014c80d1035 0xbe0748377047a)) (q (w 0x39c177822b03e9 0xc9408e85c11542 0x1efc3dd80bd077a 0xd4c01181ef005e) (w 0x11e08183968047 0x1462a381431021 0x8e42eb8d970335 0x132c03c89370512)))))))) (q (q (q (q (q (w 0x159c12684cd10ea 0x9f42fb40618002 0x16e442e819f0d32 0x36a406840ab8766) (w 0x273c291859f024e 0x11dc23680ab080a 0x1b643e18bf900c2 0x23f2055c0010ace)) (q (w 0x24c401f84f308aa 0x1e405c80ef0a42 0x397423b824d099a 0x1dc201fc00119de) (w 0xd1c05b852108ee 0x1db44b9859f09e6 0x2fe46a780170156 0x1c01387b30f86))) (q (q (w 0x67a055c00101e6 0x2f840308af908ee 0x5c39b85290516 0x352c26a896f008e) (w 0x22843eb81070216 0x159c2c186450ee6 0x1c4c1ed40618002 0x133426580d30b22)) (q (w 0x101474a40ad8002 0x2b426a84c10ab2 0x184430a862708ae 0x42b3855f0552) (w 0xf742da406180c2 0x1bcc01f87d5143e 0x2fec4b982290eda 0x97c4b780170a72)))) (q (q (q (w 0x41c085832509aa 0x19143e788a10fae 0x9c030858309fe 0x230a01fc0ab01e6) (w 0x1d1c27980ed06ee 0x2b40bf8072815b 0x2b609685c30eda 0xc7c12281330d0d)) (q (w 0x25f447983550646 0x144059c37710da 0xaa4140878f1022 0x55c162802880a3) (w 0x1e2a014c17f089e 0x2f60c98197183e 0x294405e84d50051 0x191401f80ad00a2))) (q (q (w 0x9c05580610b06 0xc94046402981e6 0x1dbc6e38bf9023a 0x170201fc7bb0f66) (w 0xc94023800903da 0x1dcc3eb81071a96 0xba004c0e90f9e 0x127400481710322)) (q (w 0xa41a9803f01d2 0x13fc07986450b06 0x3b2014c007004e 0xa941e88357024e) (w 0x1bc3e0833709d6 0x14a414986c10dce 0x8a40fc82c50e6a 0xf8c53c83250a72))))) (q (q (q (w 0x1f0c5fc83771a96 0x1dbc36c8dc7116a 0x13fc32287bb0f66 0x25b42b7402f894a) (w 0x17640c185e301b2 0x73c076851b024e 0x14600084d5094a 0x18624482550add)) (q (w 0x169c50f80510fa9 0x14a4244806107a2 0xc9412f896f0e6e 0x22843eb81071a96) (w 0x19143e787730fa6 0x1462b6802f094a 0x1e3c40880b30a8d 0x1ca046c2a90502))) (q (q (w 0x1ce52884d5058a 0x144046844f02fe 0x3cc0148023005e 0x1e6a011c007004e) (w 0x164411285ff1bba 0x11d4042863901a6 0x24c2014c0010946 0x13d42608717154a)) (q (w 0x402f84750052 0x1c9c428819e8053 0x1d1c10584ef016e 0x90a017c05b00ea) (w 0xbc12680bd02fe 0x15a423a812d0502 0x9c02f84a30052 0xa60798023000e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(3,12483747871),(4,3772825322719568405094675687858207),(5,1010193832474663911887219212319),(6,98967590600851),(7,1053922586415644778),(9,284756435538800072179973349402),(11,1425454),(13,3689565013364829315086),(14,34458297014635613919461382),(15,118210050277488),(16,121510666362994),(17,12483190815),(18,17248256028),(19,14631256095),(20,127008022937631),(22,8670811987840976789619),(24,70730204047590304023756831),(25,14362787926),(26,1044962121572868231),(27,1121514516997644435),(28,247616118740090380872858198043),(29,120409073803376),(30,69520097330096438881239071),(31,837769592087953439),(35,4427727540528647372834),(38,3154452505),(39,1121499123834839191),(41,136354878373935),(42,8338914727844826472562),(44,4427727540526499856418),(46,504450990980980763),(47,986406528108871734),(48,19940448408017852340348951095541039138),(49,66528037437487),(50,8670987650219764170906),(51,7584129072),(52,5030607070395666391524850436136982),(53,136351656124446),(54,224307083575321),(55,3689605544112610885657),(57,75259875531109358165778487),(58,14698045552),(59,44535254343706),(61,102814740209757),(63,1121499123834781831),(64,14942074387581001416719),(66,986407080079573106),(69,9597673518),(72,136353804632118),(73,1121511768084078706),(74,9150639005139537961015),(75,7584022601),(76,136349911769116),(77,1040449725651321031),(78,1053905542240329827),(79,119858981896246),(81,36390050556047181633674646301528309791),(82,4442129984662202485283623891361819),(87,7516577807),(90,128657490755598),(94,15704399907),(95,1098996516981465202),(98,8191327264458147045523),(99,9150395788766475239538),(100,833264898855452814),(103,264949393471234821048244518918),(113,284760365101215240372890124319),(117,118211594469526),(121,248),(127,75262532168530987465097330),(128,972895730301067417),(132,102816619552880),(136,128657491050589),(137,282276625233713352284165029894),(138,1058466323384647793),(139,4169414546461900922894),(140,7969961764346052993050),(143,128653330358378),(144,1837523629790388246),(146,75263159303789047847223432),(148,247614909666638241569009909766),(149,1842004685469507606),(152,34155844018670632962351126),(159,222846737750257574251306500102),(169,262473514905490751869279600710),(170,58830448975883),(173,54977863327770),(175,842273747042017394),(177,27381235800),(178,36271980955053269495275554),(179,824244503044833341),(180,788225053955506311),(182,16643752023),(185,7584178223),(188,30226355566126820287954954),(191,925797),(196,50033617788947),(199,3959808030),(204,91819019944070),(205,94018043199622),(207,124804368777350),(209,1044962120432017454),(210,120405785362544),(212,2150183024130998385228195511517224),(213,27381407844),(214,3959767075),(215,14905419600110310195234),(216,299616854572264415588386160680),(217,95117554827398),(218,99515601338502),(221,75264192528635404234203251),(223,102258474156079),(225,13060808273374600577066),(232,1823976541990764550),(233,66528037232687),(235,59380809293866),(245,8080642258478279213170),(249,15089684368967696883726),(250,1841990940500246534),(251,256),(253,630798),(255,66195551506313385737445399),(257,1121523314097201198),(258,69521277921717156292321302),(259,986336702744485910),(260,8670811935606254714911),(262,3154460707),(263,1058472918575571058),(264,67103500542394934710124630),(265,1058448727105191982),(270,1053944574902657067),(271,15089828484155772616714),(272,792727002435403815),(273,10994520702001000833034),(275,10994736881380184383498),(279,34155844162804512735879195),(281,100058779738143),(286,827452),(287,102815948431406),(289,279804674200949825227580366854),(292,264948790447220592726694248454),(293,68613440133636077340803186),(294,986403774698610702),(295,15053047625036465766440),(296,1058472918575366190),(299,1121520566727778418),(300,14631256122),(302,1747451636638908488),(303,7583752233),(304,1121523313090437255),(306,393261),(307,950359589014364275),(310,1837523629186318408),(311,118203607146522),(320,3691241479),(322,450386354170486798),(323,1035946124077326450),(334,8120623152),(336,32439284441130),(342,136351656042526),(344,995413728706117746),(345,1035927977369919527),(346,4206308058252444360774),(347,1751918947952836614),(350,102816485367922),(352,15089796978749791723538),(353,102816619585650),(356,136351656583215),(357,297140067799297413374777327688),(363,15089887040847741313058),(372,14942272545964605792262),(373,968391028141899890),(389,8634112154473641828406),(390,14905446625006609326090),(391,981886980864598043),(393,5050924175872279101098994361925692),(402,77),(405,1040455770481967273),(420,71031291772857637833588850),(425,14362820694),(426,32989308665867),(430,17531121683048928624328710),(444,8523238035801190350995),(446,36271980955053269495283746),(453,9482747978299580276902),(454,517972787932479526),(461,70730241089731879131857010),(464,119861129666661),(465,15089887036449090715673),(470,222657816272968),(472,8338910223695779127410),(473,14228750536),(479,14362542192),(483,74961739744345654419316850),(497,7584055355),(500,47832514355231),(501,53198934889711962890010758),(502,224307083714632),(504,119311441690777),(505,14351814606019314769930),(507,8080642278821660410003),(527,1058448728716075162),(532,58830852063262),(534,14315155341340563955801),(536,62125561430054),(537,15089828484155772739598),(556,2028466291749516060052333485178886),(557,15704219683),(561,2434171436923296868801944423374882),(563,12470404365078758055954),(567,118211795902578),(570,120410953375858),(572,118211661160562),(573,120410684416114),(575,50032745373715),(584,1121496924475826326),(585,517970588104056854),(590,48384350347286),(591,1837523629521862681),(592,121508719665298),(593,8338914727845095194738),(595,6936818044912748806259),(606,123616834501696630471065634),(608,136903762043084),(609,517976086736068699),(623,1053962167290560599),(635,1017933926738837618),(637,126450682683407),(638,96768432914478),(641,111611974221965),(649,2312442300355490579888528234397719),(654,8634076146574324023435),(671,842269349062525062),(673,2028389531003566467373077434023942),(674,74961887160650264221007992),(676,117659959230487),(689,194620672491619),(690,194621209395299),(691,15705333875),(692,129208120270962),(693,15705358563),(694,15436898419),(701,98968060395688),(702,8523382168583801094294),(703,842273747646120104),(706,17248731222),(718,1117021365884239977),(722,14631010417),(726,991285),(729,13282160193960348811304),(731,123314861323729655803740198),(734,981870488190312479),(736,1837523629521952844),(739,136349643120670),(740,846779546632380530),(744,136905640812658),(746,468430991934283823),(756,134154512908402),(758,3689767689093768347682),(759,842271545871089778),(761,1058458625931436205),(762,15906717868),(767,136905641074802),(773,8634062633022300176498),(781,1017928977057505394),(782,8338928240844812271730),(783,842273746773524594),(791,124259646742642),(792,986406526230118514),(793,56631426228297),(794,8191345281056015335538),(795,13724918087124272185396),(796,986407080079966322),(800,1017933926738862194),(801,136355885252788),(805,1121520564580032626),(809,14630453277),(812,9187478463285770469490),(814,6899902034917157068915),(824,1044962122311344342),(826,13623754822),(828,134705007009907),(836,6973711529761297465501),(838,14315123789751604543522),(839,8043591158639566749851),(842,15089887040847405711394),(846,277328793864097632646026559522),(848,968374537346556018),(854,3186987),(855,1098981675721973874),(856,1117016964482875506),(857,3350827),(861,986407080079450226),(862,1099002568590942322),(863,517976086736068650),(865,3350841),(866,100608535552031),(869,66528306159728),(871,98967590625448),(880,3187027),(881,11879686190),(884,80273610948638),(895,80273610948720),(898,846779546565165170),(904,1121511768487010418),(920,30239791308823),(925,77682154866345702977593458),(928,1017933924859535474),(939,8191345281054136230002),(947,15704326174),(962,6936818041063652671602),(980,1121498023584948377),(981,63228495716405),(984,15089945614031377539106),(986,810744151738220686),(1006,8634076146022420430995),(1008,6899906535768945041547),(1013,1062978718434410635),(1016,842273747041992818),(1020,579423041849184339849221587059),(1033,414381199000330269),(1034,75264118741659109395996787),(1037,4243228573493239406638),(1040,102815948193838),(1043,8523359628592948756595),(1045,8670951602178338660467),(1051,842273745968218226),(1053,6899902032168378056819),(1056,981904029939548275),(1057,1058448728514674830),(1058,463901001410535466),(1061,7583760431),(1064,9187464955233519591538),(1065,8523395679932774555783),(1067,8120885328),(1070,1044962121572802695),(1072,2150183024433192946639856491315210),(1073,136355885252793),(1076,8670956105778502656114),(1078,483384),(1083,707150362641645626),(1084,6936818041062712983666),(1093,9187320822454533054599),(1097,517973337956999210),(1098,571994192503022884788084400151),(1099,2434168959531839468935591106019362),(1100,70730351788229414482444444),(1101,824241204979908742),(1103,6107160587),(1108,393245),(1111,1053905541636317214),(1115,15089589791725851959306),(1119,47832447049742),(1122,163354147403327258089220857231943164805154),(1125,102816753819802),(1133,1117021357562339383),(1136,4026916894),(1139,463901001343385614),(1140,463924643527843887),(1144,103915594293390),(1146,80273610948623),(1149,7416487435123968778406),(1152,62129588273200),(1164,62129588273199),(1176,999919527894032538),(1179,124807925784691),(1180,100617461899411),(1181,66528171720760),(1183,517964540790104090),(1187,458781),(1188,7583907854),(1189,62129588420682),(1191,15704367134),(1200,3154370586),(1206,62129655570505),(1207,925788),(1209,1040455773166362759),(1214,3959832618),(1215,3691380761),(1220,991305),(1222,47832447049754),(1223,116010826260627),(1224,745560),(1230,62128245694478),(1233,925787),(1234,1785886),(1238,7584178224),(1241,7583932464),(1245,745552),(1247,745549),(1267,1842027227269890082),(1269,58829979246621),(1278,1450044),(1281,58830046847058),(1282,1121499123901980838),(1286,792729753094414482),(1296,8120885277),(1300,842273746773524627),(1303,128648967929870),(1304,63779258589276),(1320,925784),(1323,544998784414605404),(1326,8670969634721742938251),(1340,483376),(1341,828762946549137542),(1349,262473513392659557448776220682),(1353,655389),(1365,129758144053347),(1366,7584178280),(1367,40686628233247),(1373,5839126553),(1396,753717),(1397,14315123789751940145186),(1401,14905419600110645796898),(1402,102816485294234),(1404,127005405601927),(1406,1058449279075868826),(1417,1040428282691272873),(1421,129208119345182),(1425,103915862761628),(1426,98416425255046),(1439,15906611372),(1442,11031603344631304355874),(1445,1058470169796755610),(1446,127008760782983),(1447,66528171851832),(1454,1035889492785446926),(1455,1785944),(1456,7584153648),(1458,3154370582),(1460,43985163116575),(1470,846779546095444138),(1481,102816753819818),(1483,127008760971335),(1489,7584178249),(1490,58829979648070),(1491,58829979648014),(1493,8634076146023963771018),(1495,14631010397),(1500,102816149790859),(1506,14630469713),(1508,1040455770549117063),(1509,96768768680071),(1516,1515580),(1532,12214476854),(1533,1121523315976298665),(1534,986391134678147211),(1555,9482684926257677164683),(1570,968375087236792473),(1572,124806650757288),(1579,7859263338288086687922),(1585,8191345281055143190685),(1586,8670969634171383144587),(1593,85222285762590),(1604,968374535332282392),(1606,999919527893614667),(1610,8080516174183870578843),(1612,127001244287006),(1623,828762948898177171),(1640,7583793199),(1645,2213875032562933686298),(1647,6899911046515867697290),(1649,1121496924475957398),(1657,129207784399023),(1661,90068884532268669761585190),(1671,102816485187731),(1676,1022419930287661190),(1677,99740291233323433438314569),(1679,8043600154838469697559),(1683,96768164479022),(1690,1777777),(1701,925725),(1703,7583785007),(1705,62129588469808),(1707,13060808272824979218470),(1718,126451354099783),(1719,737847023942380556471868178476),(1722,19940691821695221934719340174572306466),(1729,10469900381),(1730,1277982),(1735,1548336),(1737,47832447180831),(1743,10402258975),(1747,8043744286519219970071),(1759,842268248410013742),(1763,12214534198),(1764,100059182391311),(1766,70726329902555008782991400),(1772,463901001410535438),(1773,1040455772226789511),(1778,10469900336),(1782,3154403342),(1787,10469900349),(1789,981870488190181403),(1791,8120664119),(1797,136351656149022),(1806,544998784414605372),(1820,1053962165746876476),(1825,842273747645841542),(1835,968376736571383955),(1838,129202415288454),(1858,7718191139),(1859,119857237147736),(1865,8120926295),(1870,1053892896446726170),(1883,8634058061797875220506),(1893,663582)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2560127 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x6b2017c03f06a5 0x1740bf82430326 0x60c0c380830012 0xbc074820701d2) (w 0x19142c1802906a6 0x3cc003802709fe 0xa602f802e8013 0x1334268846d0135)) (q (w 0x136c103402f8002 0xbe1f8802e807f 0x1ffa028c00100c9 0x7fc5b2405b84de) (w 0x7202ec961024e 0x139404b401d832e 0x20e10f800a80cb 0x14a43e6803d0421))) (q (q (w 0x1f3c528896f045e 0x409387d70ee6 0x9140e8830c807b 0x6044738dd90092) (w 0x2522024c0df01ca 0x1f603e81850096 0x25bc1de817f02a5 0x23626c84d7089e)) (q (w 0x25e00084770189 0xd4a04dc00110a5 0x26944dd8115011a 0x1d843b28ecb14a2) (w 0x70a055c5c31932 0xeb421c83bd0dda 0x215c26d8e93056a 0x128c1a940ad9312)))) (q (q (q (w 0x115c64685ce8167 0x134205bc0010c2a 0x429340c38002 0x32e00084cc818b) (w 0x24c2066c0010a41 0x430e40d18002 0x35e0008a5c81ab 0x319206dc0011755)) (q (w 0x43ab40dd8002 0x3b6000851c81c3 0x1fe2077c00118c5 0x432c40f98002) (w 0x40e00087dc81fb 0x2262082c001078d 0x431a41078002 0x42e0ea80168003))) (q (q (w 0x5a086c237002d 0x79400b410f83c2 0x47614180168237 0x5a091c289002d) (w 0x78c00b412d846a 0x4ee13f80168267 0x5a044c089002d 0xa6c00b413d83b2)) (q (w 0x51e13d80168287 0x5a0a7c8f1002d 0x2c4c00b41538cba 0x5765be801682af) (w 0x5a0b0ca0d002d 0x325400b416b9086 0x5d65dc801682e3 0x5a0bdc785002d))))) (q (q (q (q (w 0x25cc00b417d97f6 0x65e57c80168317 0x20520cec85d002d 0x337c00b41a184d2) (w 0x6b63da8016834f 0x5a0e0cafd002d 0x209c00b41c3883e 0x7263448016838b)) (q (w 0x40a084c109002d 0x2ff400b410384d2 0x7465e58016839f 0x5a0eac32b002d) (w 0xd2400b41d99792 0x77e679801683b7 0x5a0f0c379002d 0x14fc00b41e38a8a))) (q (q (w 0x6ee13481ba83cb 0x5a0f4c895002d 0x92c00b41ed90f2 0x5a60b4801683df) (w 0x5a0ffc26907ed 0x32400b42079056 0x32649f8032802f 0x3764422804510c1)) (q (w 0x1842105c7730fa6 0x82a108c5790ae6 0xa44668825f063e 0x6fe3e787d7037e) (w 0x206a105c0230ea9 0x86e15485c30422 0x8c0c7421f8416 0x170c10f81bf044b)))) (q (q (q (w 0x263408a8032837f 0x1f5c3aa803d04b2 0x4c201ec1bf05ee 0x16da098c377047a) (w 0x207c140812b003a 0x65466d81370262 0x6a415382fb05f2 0x21b453c81f9063e)) (q (w 0xca00ec377047a 0x1ec41f181150242 0x65417d801d0eca 0x8f40fc831f0352) (w 0xbdc1bb8a7910da 0x9c4d2401d8b86 0x6fc0798645003a 0x174013401d807a))) (q (q (w 0x6fc00e803d031e 0xf6004818e803b 0x17636f8d1b04d9 0x74105803d0435) (w 0x170c0048c98807b 0x25a00ec01d007a 0x3b2c039403d89ea 0xaa410880230eca)) (q (w 0x207a039c0f30416 0xed40614097813a 0xf741f6409d89aa 0x4860c9820c822b) (w 0x1794095c381112d 0x156424586368263 0x2e8c2f641939462 0xdfc4f387030326)))))) (q (q (q (q (q (w 0x1dcc079864506fa 0x1f5c039825f0f9e 0x4aa0c9c01d0faa 0xa444258cd1063e) (w 0xb2c2ac412b83a6 0x114419185ed032b 0x24044258cd108a6 0x6a62f281d30522)) (q (w 0x64c17b809510d9 0xeec2c64095803a 0x37342fd881d039a 0x59429c8a8b0a86) (w 0x2f41f1829308c6 0xc7c1bb823d14f2 0x2ca0dfc86d0646 0x1e3c412830f0146))) (q (q (w 0x8f466d8137037e 0x1cc17b837710da 0x15ac04a86450326 0xbe46ab40a3803a) (w 0xd542fd86ef103a 0x6fc23187b102ca 0xddc11e8a79017a 0x28c3b2886d063e)) (q (w 0x191400e819300e6 0x1742ae40a3812a 0x14e4297853d0bfa 0xf8c23187b102ca) (w 0x8f453c8645017a 0x243b240b386ee 0xe5418f80b30013 0x28c04a801d00e6)))) (q (q (q (w 0x1d92039c19306ee 0x25f457982a70102 0x87453c82a111ce 0x4846a78811103e) (w 0x7600e80730326 0x240398d4f0325 0x1d740b24009803a 0x763b287630e9a)) (q (w 0x1ce10c828d1089 0xe541cc837f1189 0x2561918d748103 0xc1c1bf828f0a25) (w 0x28e1ca83990606 0x652059c9e7049d 0xb6409840bd9366 0x24e23c80928263))) (q (q (w 0x8e00480230ea5 0x17434a86b31add 0x122429e82950526 0x15742ad8a791376) (w 0x1d743b28377089e 0x170c10580070e9a 0xa4013405d8046 0x2aa004c0090ea6)) (q (w 0x9e02e8009000e 0xa601382250415 0x24003818f0ea9 0x452013c0270052) (w 0x1d345288429097a 0x1d9414a844f0eba 0x82c1bb896f072e 0x9c00387650ec6))))) (q (q (q (q (w 0x1c00440238046 0x2e943ad40078046 0x32240808085076a 0x294426a84e90b8e) (w 0x215c1a98769089e 0x1d8c01180090ed2 0x1c3b2844f004e 0x24322801c8013)) (q (w 0x8c01380070eaa 0x16a43618336800f 0x181c55d80470b82 0xb644d9844f14a2) (w 0xa44033884b19a2 0x76192806c8013 0x77a011c34d000d 0x76a013c0070ada))) (q (q (w 0x1c014c2130116 0x1c613802880bb 0xa2c45480248053 0x43401481710292) (w 0x9e003802703ee 0x2d3a014c6bf1045 0x1f04414859d11b6 0x173c21d81f280cf)) (q (w 0x1d9404b81ab1526 0x352c3e1878f1022 0xa6014882c810b 0x1efc404825f0bd9) (w 0x19435f8a571c3a 0x25c365860e80cb 0x36c22b8e8500ca 0xa404280990292)))) (q (q (q (w 0x85c096800700ce 0xe0c04c4029800e 0x38741b783690292 0x19600380670052) (w 0x78c0a48d4b0131 0x196003802900ca 0x37fc41d81491bed 0x1943e1803b105a)) (q (w 0xa600380270052 0xee35f8d4b0e85 0xdb40a9826701b5 0x1d82032c00715ea) (w 0x1a033c7650d7e 0xaf400340858576 0x2ae1c280068133 0x1a080c231000d))) (q (q (w 0x43400341158476 0x4de2f78006821b 0x1a0a6c14d000d 0x524003414b8296) (w 0x5961b180068293 0x1a0c7c35f000d 0x5040034145828a 0x64e1b280068283)) (q (w 0x1a0cac369000d 0xd9c00341bf86d6 0x74e1b68006839b 0x88a0edc023044d) (w 0xb0c00341f38046 0x82e11f800683f3 0x1a096c12d000d 0xd84003420d870e))))))) (q (q (q (q (q (q (w 0x86601188768423 0x1a10dc61b000d 0x35c003421d8c3e 0x87e5a5800681af) (w 0x1a111c64b000d 0x8c1ae415382a6 0x5760ae8006844b 0x1a113c6af000d)) (q (w 0x36fc003416b82d6 0x8ae51480068453 0x1a116c8cb000d 0x15fc003422f9726) (w 0x37606e80068463 0x33ea11ac705000d 0x1c4400342378046 0x8ee68780068473))) (q (q (w 0x1a11fc73b000d 0x5c400342418e82 0x386070800682e3 0x1a0bac175000d) (w 0x8c09f42438be6 0x92e4108006827f 0x1a127ce57000d 0x5ec00342539a32)) (q (w 0x3be077800682f7 0x1a12ac7f1000d 0x129c00341a7834e 0x7060e0800684b3) (w 0x1a0e1c1c3000d 0x72400340ff81fe 0x42608480068393 0x1a081c103000d)))) (q (q (q (w 0x73c00342698fc2 0x9b65028006839f 0x1a027c04f000d 0x20ec0034271906e) (w 0x1ee03d800684e7 0x1a13dc869000d 0xe2c00341df83be 0x9fe1d8800684fb)) (q (w 0x1a0f0c1e1000d 0x2bd400341e383c6 0x7960f280068507 0x1a0f6c1ed000d) (w 0x390c003425184a2 0xa4e44580068513 0x1a0f7c1ef000d 0x57c003407f80fe))) (q (q (w 0x84e109800682bf 0x1a089c0230225 0xb400342098412 0x81e1038006805b) (w 0x1a107c20f000d 0x8c124401f803e 0x1e2e480068493 0x122052c0230149)) (q (w 0x8c05140498046 0x3bc1dc86748047 0x2a4c192874500c2 0x29444b7844f0a52) (w 0x2074406825f01c6 0x1f04412878b0ec6 0xa4322802709fe 0xfd429480ee8053))))) (q (q (q (q (w 0xec2f285cd12de 0x156c09f80768077 0x3bc05b85290556 0xa0427f81590292) (w 0x1de2e783ff07ea 0x251c57483230d39 0x1dc3a38d831bca 0x207c04b88930bd6)) (q (w 0xec3e1878f1022 0x85c013802900ce 0x91412383968053 0x2a4185861480cf) (w 0x89203bc0df014e 0x47c01d804500ce 0x1dc0c280150292 0x5603281270306))) (q (q (w 0x1e3c408815b0e8d 0xec00a8d848077 0xa403281270292 0x5943054015804e) (w 0x50c0e8402989ee 0xfc0c880688077 0xfe27f80e90226 0x1d743b480ad0ec5)) (q (w 0x3840cd8011007e 0x85c27f816d0a52 0x4b401480330122 0x4601380150ad6) (w 0x173201fc08d1039 0x35b401f85e5087e 0x49c06d8457096a 0x3a44c688bf093a)))) (q (q (q (w 0x13642f6403f89fe 0x1f046e3837d12de 0x1963b787bb0f86 0xdf44b785a70bd9) (w 0x1d743b087630ece 0x19401f87650e9a 0x4b40148033042e 0x88c36781f10c8a)) (q (w 0x9c008856b0416 0x4140634011802a 0xa623a80550c82 0x3b201fc0790441) (w 0x11d401486430c5e 0x492014c6410d7a 0x5bc31c857b07ca 0x41c26083b3041a))) (q (q (w 0x34400180fb0942 0x65430586310002 0x34d435d400188ea 0x95c000814d026e) (w 0x15427b86410052 0x54013856b003e 0xdbc6ff40018022 0x3612014c1e3032a)) (q (w 0x49c0a48055931a 0xa601980910052 0x3a445f803f0611 0x1961b789fc807f) (w 0x1d343ae837d0ec5 0xdf43e040678eca 0xfc3b787bb0f86 0xdbc14f806500ce)))))) (q (q (q (q (q (w 0xfe322819503a6 0x1dbc3dd815b0e69 0x52402ac05500cb 0xa4019803f024e) (w 0x5401380110002 0xcfc085826c8003 0x31428183ea8023 0x263c0c681470276)) (q (w 0xcec11d8939195e 0xa4c0f2814b0d9e 0x407980110416 0x9e5ec8a7a802b) (w 0x1fc014c10f02d1 0x73c0a5836f004e 0x3cc00a819303a6 0x5d40d340278002))) (q (q (w 0xdbc12d8395063a 0x44118804f032a 0x5340148288807f 0x9c1188015007e) (w 0x600080f30022 0x1d4a00acbf9013d 0x116c01c4027853a 0xa62278a5112de)) (q (w 0x1ab40f9403982fe 0x14e44b6824504ba 0x1f435f85e5135a 0x1ffc400832512de) (w 0xe201fc7fb1006 0x922034c56d03be 0x1a404b88250502 0x77c13781350272)))) (q (q (q (w 0x10ec28340698ada 0x1a4019845f117e 0x5401f89bb0a5e 0x1a62b689a503be) (w 0xc944b7863300c1 0x5fc12f877d0ffe 0x84c044805c80ef 0x2d7c03b826f024e)) (q (w 0x7c25281df0abe 0x403480150c8a 0x824019405d81e6 0x176000801500ba) (w 0x2ab44b685a900c1 0x29444b783250bca 0x19143be87ff1002 0x7c4d1817f094a))) (q (q (w 0x14bc22c8a0280c3 0x20444128281137e 0x136410280390f1e 0x3a445f849d0086) (w 0x540308033131a 0x403489a500ba 0x2104075405d81e6 0x4444b740618186)) (q (w 0x5140a081b480d3 0x1b3c19d826c80ef 0x46008820b0276 0x1fe105829303c9) (w 0x124c00581890581 0x1fcc22789bf077a 0x5fc3c5881d1002 0x1a4261803e8017))))) (q (q (q (q (w 0x1a401c805a80d3 0xada02dc9a5007e 0x10b423f845b0032 0x2e9444f896f174e) (w 0x5fc2278a5107f6 0x269402d800b007e 0x15b40ef80010212 0x57c2d2400b80ba)) (q (w 0x3ada01fc109021a 0x57c093836f175e 0x115c03f8255046a 0x15ac13f821b050e) (w 0x3cc0058001007e 0x14c449f400180ba 0x79423b80da8017 0x8040d6403f821a))) (q (q (w 0xa0c11484fd0246 0x1d6c4a781d680b7 0x1b8c118405d8ec6 0x43c14440698286) (w 0x1a60348175023a 0x36a03fc28b032d 0x50c0ab408d88f6 0x7940c580f88123)) (q (w 0x4342b3812d0002 0x1ee44f58734813f 0x722051c7530f82 0x1d6a053c36f13fa) (w 0x2c39a40a98016 0xcc0c180e903d2 0x5040a28e5c8017 0x2e406080ea816f)))) (q (q (q (w 0x46c0458122818b 0x61c5178d1e8117 0x31e086821700ba 0x22fc3dd85c11b8d) (w 0x3a403240e18866 0x15dc2e040658302 0x38c21e860081c7 0x60c00c804303ea)) (q (w 0x38403284b50962 0x16e41d984130ece 0x6607980010b46 0x3a1400c86710cd9) (w 0xfc22b84730066 0x28409680db00ea 0xbc411d8025045a 0x79404281f7039a))) (q (q (w 0x3cc2b3817d0d9e 0x66086820b0002 0x2f1426a812f0231 0x85c02e855b0ca6) (w 0x4bc5e2403f821a 0xfc00580438ab6 0x9400c8baf00ba 0x21410b81f70476)) (q (w 0x159c0be86cf03ca 0x82c00080f3021a 0x60419183048033 0xba4501860d035e) (w 0xa0405a80130a5e 0x173c0eb8ba50bd6 0x2044412880307f6 0x17400a8b610f1e)))))))) (q (q (q (q (q (q (q (w 0x4e086828b042e 0x117c4008d531005 0x17401880e9096a 0xcc14585a3076a) (w 0x7642cd85a1013e 0x4002811b0316 0x640868567042e 0x6602a8032800b)) (q (w 0x5240a581e50316 0x14093810d0ace 0xed400940318002 0x7642cd85a10b46) (w 0x5f436782d10236 0x4e105810d0ace 0xfc019800b0151 0x4c03b8025175e))) (q (q (w 0x159c0be86cf0062 0x594093820b021a 0x3cc000800503ee 0x29c18981c4800b) (w 0x36c0ef80910af6 0x334068857d0cf2 0x65405d826706de 0xa0c13981d302a6)) (q (w 0x4e002800101e6 0x8243dc845f1025 0xb4103857a8063 0x29c0ca402d8386) (w 0x4016856703aa 0x2692016c013000a 0x24dc07580330062 0x945918baf023a)))) (q (q (q (w 0x7040a98267164a 0x140ef81c303ee 0x53a018c02d0026 0xfe1c781b30112) (w 0x38e411e80291bf5 0x340a78079030a 0x26945d7836f007e 0x75401681950053)) (q (w 0xc400280010ace 0x1e412540138026 0x141418012805b 0x9640d9838e8027) (w 0xc60a4814b029a 0xfe0a5814d0369 0x2c4d240318062 0x4740b08937018a))) (q (q (w 0x244624818f04b6 0x40ef80b704b2 0x140098031024e 0xfec5cb84468017) (w 0x8640cc800f11ea 0x3e0008141028a 0x3a72016c02d0309 0x1963ad872d0a6e)) (q (w 0x754007868f005a 0x49c000800b0ace 0x2e00280130062 0x5ac49b80c500c1) (w 0x60c069818500f2 0x3246d3402d824e 0x49c4d28183005a 0x2f12016cbaf03be))))) (q (q (q (q (w 0x49c5d7855b04de 0x28c032898d0066 0x2c03b802d024e 0x22c00280130062) (w 0x5da002c001000a 0x1c410a8d27011e 0x32c1d980b10286 0x17a407e86570bfe)) (q (w 0x7dc1588479078a 0x3cc2dd813d0406 0x1e4063400b8002 0x82c10a8d270f52) (w 0xf9410586cf0286 0x234208800b079a 0x7940f68137071e 0x4f4096800504a2))) (q (q (w 0x1b3c10183b50b76 0xec00080f30416 0x4da005c20b0d9e 0x2c02d81d30112) (w 0x96c6244013800a 0xac5a6811d0406 0x65402d80130236 0x2e00080f30016)) (q (w 0x32c1e6814311f5 0x30411380fd0cae 0x8440fb81e50172 0x4f4079820302ca) (w 0x1b3c01d80050002 0x3a009c00b0416 0x4f4091400f84a6 0x64c09b857b00ae)))) (q (q (q (w 0x572016c001071e 0x6dc37181710052 0x4128800f005a 0x22c00280130016) (w 0x152005c0010026 0xcc5d780670086 0x19140cf809308f6 0xa0c096823904a2)) (q (w 0x7bc012817b06de 0x3cc00582230372 0x3e000800503ee 0x3c03f8d8f02f5) (w 0x1400580010372 0x13542848e86801f 0x8bc09185930cda 0x79401f805700f6))) (q (q (w 0x88c00080ff04a6 0x30409384570ba2 0x112430340138472 0x16e41d98071086e) (w 0x67423780210b46 0xc20880f3003e 0x8600081970516 0x17400a831d07d1)) (q (w 0x84019847d18ae 0x2ac0a48193042e 0x3040de85f50132 0x8e4128800f0026) (w 0x1400080f30016 0x54423a80188043 0x30400980030042 0x2c11c800f024e)))))) (q (q (q (q (q (w 0xc6a001c00501e6 0xcec00b801100d2 0x4079813304da 0x363c0df40058006) (w 0x4741458005009e 0x9b419d80170022 0xc00080f30266 0xac13e81a2800b)) (q (w 0x31cc0f086e903ee 0x140938057030a 0x9b419d801700f2 0x4001813301e6) (w 0x9d442284fa8003 0x1240c240038522 0x14c0004005830e 0x3e10b81948017))) (q (q (w 0x461238b45046d 0x33441b7800f0005 0x4e6e481168007 0xc00bc76f0f76) (w 0x11435681da8007 0x9dc1c0837f0d1a 0xa44668825f0862 0x1d743b087530396)) (q (w 0xe2e180030e9a 0x211200cc1311039 0x4841b78019001e 0x5c1488cd11096) (w 0x246421c894a801f 0x1d8c0e588af071a 0xc00787610ea6 0xc7c18140038c8a)))) (q (q (q (w 0x2bc002400f8546 0x163b2878f0b86 0x209403980950101 0xacc0078005012e) (w 0x1e3c40887c3103e 0x2c32280010006 0x19441ee80b28007 0x161938dff0c9e)) (q (w 0x2e15183210605 0x1bd437082e908cd 0x12141ee85b30de2 0xbfc49d864f0c26) (w 0x39431481c705fa 0xca40fe864e802f 0x2c13b8279019e 0x44218400b802e))) (q (q (w 0xa44668884b0646 0x1d4c00987c28023 0x1d4a009c76f0f76 0x367c001401792c2) (w 0x18a400240198002 0x72c00780108043 0x1d343ae87610eca 0x4c00085c30032)) (q (w 0x10fc6ec400f8002 0xe343b282911296 0x1d843b188af0396 0x5c000800f0032) (w 0xe0008003024e 0x1772007c73104ed 0x1faa008c40b022a 0x90c06b8b3f022a))))) (q (q (q (q (w 0x26c01786ff080a 0xa4403a872709ea 0x61c06980d9001e 0x158c3d540138002) (w 0x200c17486ed15e6 0x3c0c282911022 0x4c0c380e50242 0x170c2c188bf0066)) (q (w 0x8441640138002 0xa4414781211022 0x160c00080130466 0x2aac30840138006) (w 0x9d413b82f9042e 0x212c66885e30ce6 0x1d343b2812b0522 0xc2c180010026))) (q (q (w 0x5e00080870027 0x3344148838100b1 0x43a685830c8a 0xc00080af055a) (w 0x251a009c013002e 0xfcc09f8aeb063e 0xed455783ff07f6 0x209439384f50186)) (q (w 0x37b400782911022 0x39406c80df01a6 0x61c45f8033030a 0x404380010026) (w 0xe403e813e801f 0x39406f8ded1a96 0x5e0008185030e 0x209441686cb0015)))) (q (q (q (w 0x37b42c180171022 0x22fc0c380e501be 0x3c0438001030a 0x2e00080130006) (w 0x160c3b2894f0255 0x2c3a680130006 0xa4414240038002 0x372400087c30f76)) (q (w 0xc3a980010017 0x2da4069809c8007 0x3e2278b6514a2 0x440ca8263167d) (w 0x4606b814d022a 0x7dc0f3827d0069 0x39740a581fe8027 0x267200bc0010026))) (q (q (w 0xefa00cc001010e 0x161400c81a504c2 0x7dc3428011002e 0x3c00040118006) (w 0x165c060821e801f 0x3406180cb0202 0x93c01b8ce30cca 0x397414480f70456)) (q (w 0x9b2006c01303ee 0x16f2009c33f03ba 0x3408a8269001e 0x1a1400980110002) (w 0x4a2006c00303ee 0x6245af889f01ce 0x2bc401818703f6 0x161409083a10012))))))) (q (q (q (q (q (q (w 0x1a143228011001a 0xc0fb800105ee 0x160c32280468013 0x7dc76586850e9a) (w 0x400487650522 0xe544f3806c8013 0x134146800d80de 0x2bc39381fb0d8a)) (q (w 0x68400788110f1e 0x4600180010012 0x4009c2910d89 0x16b416b81aa802f) (w 0x2bc00cc82d0036 0x4409080171022 0x20a008c0030002 0x2d740fd81850096))) (q (q (w 0x204405787f5103e 0xc00081210026 0x17b2008c0110012 0x181c2ad85a907ba) (w 0x1d347658cd114a2 0xa4400487610eba 0x2600080110eca 0x46425813119a1)) (q (w 0x4e00080130005 0xd040dd859504d9 0x127c26a87270186 0x1c9a00bc81102c6) (w 0x58c24f801701ea 0xe544f383251022 0x4147878f1022 0x3d42ca80c2802f)))) (q (q (q (w 0x1c9a00dc4f50376 0xc74136801b00de 0x4146828f002e 0x4142878f1022) (w 0x1040bc40179022 0x2584081812701f2 0x20443fa84df03f6 0x1b200dc0af0f1e)) (q (w 0x25843938155116e 0x25c0d081fb030e 0x1e3c4088001002e 0x2bc00d8019104a) (w 0xc00988110f1e 0x2001c0090002 0xc3b2876302e6 0xc9400640038012))) (q (q (w 0xa3414783a28013 0x49c138400d803a 0x45b2818501a6 0x4e00080870006) (w 0x8ca00bcb650001 0x4001801f0522 0x6e14680228033 0x5a00ec21702bd)) (q (w 0x25fa00cc0190a92 0x43ae874d001a 0x6600c870d0ea6 0x13400682650011) (w 0x4c3a6875d0e1a 0x1b3a004c0190002 0x4040cd83b31bb6 0x88c12080d5080a))))) (q (q (q (q (w 0x15a41078051043e 0x6c013400d8006 0xc000875d0e9a 0x21c12640198ea6) (w 0xf406e81ea8037 0xc004885108ea 0xcc07480168043 0x49c4c6800a802f)) (q (w 0x40018b1b001a 0x2a006c0210066 0x2e0108001002e 0x16a437789e7072d) (w 0x23a414885d50aca 0x1d743a987610eca 0xcc006800b0e9a 0x42e180030042))) (q (q (w 0x3972005c1f70d0a 0x7e4004849101e2 0x8fc13d86850006 0x2e00181f70016) (w 0x36001800f003d 0x5c00a400f934a 0x3e00589a5001e 0x7a00acd930065)) (q (w 0x8600180010592 0x2c00780131349 0x7c00d80008017 0x400a800308ea) (w 0x1f0c1488010801f 0x43e0876f0c8a 0x2944b040118b06 0x17c01980110f7e)))) (q (q (q (w 0x4007876f0f76 0x52007c00b0006 0x42006c001001a 0x169c05e40118016) (w 0xa4429785e50c06 0x1eec32280030f86 0x1f043df80010f72 0x2c007800d0022)) (q (w 0x1d340d48764801b 0x1d4c00180010eba 0x36005800d0ec6 0x18a007c021002d) (w 0x3c3e387c317f2 0x6c2007c00d0002 0x9ac14680050ce6 0x382c42581c70396))) (q (q (w 0x1d743a68019004e 0x1da403587530002 0x34007800b0ec6 0x3d41cd821c800b) (w 0x3600181f90012 0x2fc1ca81671135 0x218c2b581e704a6 0x87413882eb063a)) (q (w 0x1a8407a8c450d62 0x3e00181f90012 0x2008c0130009 0xd04003836f11c2) (w 0x1cb2000c0030012 0x1d6451080ad003a 0x1d7400184ff001a 0x1d62001c7690ec6)))))) (q (w 0x1da44c884db001e 0x4400080030eb6 0xb000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h16 h31 h32 h39 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h119 h120 h123 h125 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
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
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2560127 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4128,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z1872,(R (R (R Z2880 u55 55) u64 64) u184 184)⟩,⟨Z317,(R Z1176 u95 95),(R Z2115 u97 97),(R u127 Z3251 127)⟩,⟨Z565,(R (R Z1362 u31 31) u155 155),Z2281,Z3848⟩,⟨Z735,(R u62 (R u32 Z1515 32) 62),(R u98 (R u82 Z2587 82) 98),Z4001⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1043,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨Z406,Z1236,(R u98 Z2161 98),Z3491⟩,⟨Z615,Z1398,(R Z2325 u125 125),Z3933⟩,⟨(R u18 Z885 18),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z4023⟩⟩,⟨⟨Z194,Z1074,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R Z3016 u126 126)⟩,⟨(R u65 Z450 65),Z1273,Z2205,Z3582⟩,⟨Z650,Z1430,(R u62 (R u48 Z2345 48) 62),Z3954⟩,⟨(R u82 Z914 82),(R u39 Z1765 39),(R Z2699 u120 120),Z4045⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1119 82),Z2077,Z3114⟩,⟨Z525,(R u18 Z1306 18),(R u48 Z2235 48),Z3697⟩,⟨Z701,Z1481,Z2499,(R Z3975 u79 79)⟩,⟨Z960,(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4141,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1007 82),Z1888,Z2912⟩,⟨(R u72 Z329 72),(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3318⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3868⟩,⟨(R (R (R Z750 u31 31) u47 47) u143 143),(R (R Z1548 u96 96) u126 126),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,(R u98 Z1938 98),(R u62 Z2966 62)⟩,⟨(R u1 Z421 1),Z1248,Z2174,Z3505⟩,⟨Z619,Z1403,Z2329,Z3937⟩,⟨(R u18 Z894 18),(R u98 Z1736 98),Z2654,Z4028⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1083 18),Z2011,Z3087⟩,⟨Z486,Z1282,Z2214,Z3633⟩,⟨Z654,(R Z1442 u96 96),(R (R Z2376 u112 112) u126 126),Z3958⟩,⟨Z934,Z1782,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4051⟩⟩,⟨⟨(R u72 Z277 72),Z1129,Z2088,(R Z3119 u123 123)⟩,⟨Z531,(R u82 Z1323 82),(R u48 Z2242 48),Z3756⟩,⟨Z705,(R (R Z1497 u95 95) u125 125),Z2525,(R Z3979 u79 79)⟩,⟨Z964,(R u98 Z1837 98),(R u62 Z2761 62),Z4099⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4145 u120 120),Z88,Z88⟩,(R u82 Z1011 82),(R (R Z1904 u97 97) u103 103),(R (R (R Z2934 u59 59) u61 61) u185 185)⟩,⟨(R u72 Z388 72),(R u32 Z1191 32),(R u98 Z2145 98),Z3325⟩,⟨Z598,Z1381,Z2304,Z3921⟩,⟨(R u18 (R u1 Z833 1) 18),(R u32 Z1617 32),Z2623,(R Z4010 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),Z1058,(R u98 Z1948 98),(R u62 Z2972 62)⟩,⟨(R u65 Z434 65),Z1259,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3524⟩,⟨Z628,(R u32 Z1411 32),(R u48 Z2333 48),Z3942⟩,⟨(R u82 Z901 82),(R u98 Z1742 98),Z2665,Z4032⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1094 18),(R u48 Z2025 48),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R Z510 u66 66),Z1288,(R Z2221 u123 123),Z3641⟩,⟨(R Z666 u79 79),Z1455,(R u127 Z2420 127),(R Z3963 u79 79)⟩,⟨Z940,Z1799,Z2732,Z4058⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z1150 u31 31) u151 151),Z2096,(R u62 Z3194 62)⟩,⟨Z546,(R u82 Z1332 82),Z2257,Z3793⟩,⟨Z716,(R u32 Z1501 32),Z2541,Z3984⟩,⟨Z970,(R u98 Z1841 98),Z2776,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4149,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1027,(R u34 Z1911 34),Z2947⟩,⟨(R u72 Z402 72),(R u72 Z1211 72),(R u98 Z2154 98),Z3427⟩,⟨Z611,(R (R Z1392 u95 95) u123 123),Z2317,Z3926⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2641 u119 119) u123 123),Z4014⟩⟩,⟨⟨Z175,Z1065,(R u39 Z1959 39),Z2994⟩,⟨(R u65 Z443 65),Z1265,Z2198,Z3553⟩,⟨Z633,Z1423,(R u62 (R u48 Z2341 48) 62),Z3947⟩,⟨(R u82 Z907 82),(R u39 Z1752 39),Z2681,Z4040⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1109 82),Z2065,Z3110⟩,⟨Z518,(R u18 Z1299 18),(R u48 Z2228 48),Z3661⟩,⟨Z671,(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64) u176 176),(R Z3970 u79 79)⟩,⟨Z950,(R u34 Z1810 34),(R (R Z2747 u119 119) u125 125),Z4062⟩⟩,⟨⟨Z300,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2106,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190)⟩,⟨Z558,Z1343,Z2269,Z3810⟩,⟨Z720,(R u62 Z1507 62),(R u34 (R u18 Z2561 18) 34),Z3995⟩,⟨(R u18 Z981 18),(R u39 Z1855 39),Z2871,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4129 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z1877,(R (R (R Z2881 u55 55) u64 64) u184 184)⟩,⟨(R u39 Z318 39),(R (R Z1177 u95 95) u119 119),Z2117,(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨Z575,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2283,Z3849⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u62 (R u32 Z1516 32) 62),Z2594,Z4002⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4156,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1044,(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z411 1),Z1239,(R u98 Z2163 98),Z3493⟩,⟨Z616,(R u32 Z1399 32),(R Z2326 u125 125),Z3934⟩,⟨(R u18 Z886 18),(R u34 Z1719 34),Z2647,Z4024⟩⟩,⟨⟨(R u1 Z205 1),Z1076,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R Z3017 u126 126)⟩,⟨(R u65 Z452 65),Z1274,Z2207,Z3587⟩,⟨Z651,Z1436,(R u62 Z2348 62),Z3955⟩,⟨(R u82 (R Z916 u66 66) 82),Z1770,Z2700,(R Z4046 u120 120)⟩⟩,⟨⟨Z244,(R u82 Z1120 82),Z2080,Z3115⟩,⟨Z528,(R u82 Z1316 82),(R u48 Z2236 48),Z3703⟩,⟨Z702,Z1490,Z2511,(R Z3976 u79 79)⟩,⟨Z961,(R u98 Z1828 98),Z2753,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4142,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1008 82),Z1898,Z2921⟩,⟨(R u72 Z332 72),Z1182,(R u34 Z2131 34),Z3321⟩,⟨Z594,Z1369,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3918⟩,⟨(R u72 Z814 72),(R (R Z1549 u96 96) u126 126),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4162 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1052,(R u98 Z1942 98),Z2968⟩,⟨(R u1 Z423 1),Z1251,Z2179,Z3506⟩,⟨Z620,Z1404,(R u48 Z2330 48),Z3938⟩,⟨(R u18 Z896 18),(R u98 Z1737 98),Z2655,Z4029⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1087 18),(R u48 (R u39 Z2013 39) 48),Z3091⟩,⟨Z497,Z1283,(R Z2217 u123 123),Z3635⟩,⟨Z663,(R Z1446 u96 96),(R (R Z2378 u112 112) u126 126),Z3959⟩,⟨Z935,Z1792,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4054⟩⟩,⟨⟨Z281,Z1130,Z2089,(R Z3120 u123 123)⟩,⟨Z536,(R u82 Z1325 82),Z2247,Z3765⟩,⟨Z707,(R Z1498 u125 125),(R Z2537 u97 97),Z3981⟩,⟨Z965,(R u98 Z1838 98),(R u62 Z2762 62),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4146 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),Z1905,(R (R (R Z2935 u59 59) u61 61) u185 185)⟩,⟨(R u72 Z396 72),(R u32 Z1197 32),(R u98 Z2148 98),Z3327⟩,⟨Z604,(R Z1388 u95 95),Z2306,Z3922⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2624,Z4011⟩⟩,⟨⟨Z139,Z1059,(R u98 Z1949 98),(R u62 Z2977 62)⟩,⟨(R u65 Z437 65),Z1260,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3525⟩,⟨Z630,(R u32 Z1412 32),(R u62 Z2335 62),Z3943⟩,⟨(R u82 Z902 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2670,Z4034⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1103 82),(R u48 Z2028 48),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z512,(R u18 Z1290 18),(R Z2222 u123 123),Z3642⟩,⟨(R Z667 u79 79),Z1464,(R (R (R Z2430 u79 79) u103 103) u112 112),(R Z3964 u79 79)⟩,⟨Z941,(R u34 Z1800 34),Z2733,Z4059⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2097,(R u62 Z3195 62)⟩,⟨Z547,(R u82 Z1334 82),Z2258,Z3794⟩,⟨Z717,(R u32 Z1502 32),(R u34 (R u18 Z2551 18) 34),Z3985⟩,⟨(R u18 Z971 18),Z1850,Z2789,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4150,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1032,(R u34 Z1916 34),Z2948⟩,⟨(R u72 Z403 72),(R u72 Z1214 72),(R u98 Z2157 98),Z3445⟩,⟨Z612,(R (R Z1393 u95 95) u123 123),Z2320,Z3929⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1663 1) 34),(R (R Z2642 u119 119) u123 123),Z4017⟩⟩,⟨⟨(R u72 Z184 72),Z1069,(R u39 Z1962 39),Z2995⟩,⟨(R u65 Z446 65),Z1267,Z2200,Z3559⟩,⟨Z634,Z1424,(R u48 Z2342 48),Z3950⟩,⟨(R u82 Z909 82),Z1756,Z2682,Z4042⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1113 82),Z2067,Z3111⟩,⟨Z519,(R u18 Z1302 18),(R u48 Z2229 48),Z3663⟩,⟨(R (R Z694 u16 16) u142 142),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64) u176 176),(R Z3971 u79 79)⟩,⟨Z951,(R u34 Z1811 34),(R (R Z2748 u119 119) u125 125),Z4063⟩⟩,⟨⟨Z314,Z1156,Z2109,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190)⟩,⟨(R Z559 u79 79),Z1344,(R Z2271 u112 112),Z3811⟩,⟨Z721,(R u62 Z1509 62),(R u98 (R u82 Z2577 82) 98),Z3996⟩,⟨(R u18 Z982 18),(R u39 Z1866 39),Z2872,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),Z1886,(R (R (R Z2883 u55 55) u64 64) u184 184)⟩,⟨(R u39 Z319 39),(R (R Z1179 u95 95) u119 119),(R u34 Z2119 34),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩,⟨(R (R Z586 u16 16) u140 140),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2285,Z3854⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),Z1532,Z2597,Z4003⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4158 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1046,(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1242,Z2170,Z3495⟩,⟨Z617,(R u32 Z1400 32),(R Z2327 u125 125),Z3935⟩,⟨(R u18 Z887 18),(R u34 (R Z1729 u2 2) 34),Z2652,Z4026⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1077 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3071⟩,⟨Z455,Z1277,Z2209,Z3613⟩,⟨Z652,Z1440,Z2362,Z3956⟩,⟨Z917,Z1780,Z2706,Z4047⟩⟩,⟨⟨(R u72 Z275 72),(R u82 Z1121 82),Z2083,Z3116⟩,⟨Z529,(R u82 Z1319 82),(R u48 Z2240 48),Z3706⟩,⟨Z703,(R (R Z1495 u95 95) u125 125),Z2512,(R (R Z3977 u79 79) u120 120)⟩,⟨Z962,(R u98 Z1829 98),(R u62 Z2755 62),(R Z4095 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R (R Z1900 u97 97) u103 103),Z2932⟩,⟨(R (R Z352 u79 79) u103 103),(R u32 Z1184 32),(R u34 Z2132 34),Z3323⟩,⟨Z596,Z1370,(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z3919 u79 79)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R Z1550 u96 96) u126 126),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4163 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1053,(R u98 Z1943 98),Z2969⟩,⟨(R u1 Z424 1),Z1254,Z2185,Z3517⟩,⟨Z621,(R u32 Z1406 32),(R u48 Z2331 48),(R Z3940 u79 79)⟩,⟨(R u18 Z898 18),(R u98 Z1739 98),Z2656,(R Z4030 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1088 18),(R u48 (R u39 Z2016 39) 48),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z498,Z1285,(R Z2219 u123 123),Z3637⟩,⟨Z664,Z1447,(R (R Z2379 u112 112) u126 126),(R Z3961 u79 79)⟩,⟨Z937,(R (R Z1794 u97 97) u103 103),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4055⟩⟩,⟨⟨Z283,Z1132,Z2091,(R Z3121 u123 123)⟩,⟨Z541,(R u82 Z1329 82),Z2252,Z3773⟩,⟨Z711,(R (R Z1499 u95 95) u125 125),(R Z2538 u97 97),Z3982⟩,⟨Z966,(R u98 Z1839 98),(R u62 Z2767 62),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4147,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u34 Z1906 34),(R (R (R Z2938 u59 59) u61 61) u185 185)⟩,⟨(R u72 Z400 72),(R u32 Z1200 32),(R u98 Z2151 98),Z3328⟩,⟨Z605,(R (R Z1389 u95 95) u123 123),Z2313,Z3923⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2630,Z4012⟩⟩,⟨⟨Z141,Z1063,(R u98 Z1950 98),(R u62 Z2978 62)⟩,⟨(R u65 Z440 65),Z1262,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3545⟩,⟨Z631,(R u32 Z1413 32),(R u62 Z2337 62),Z3944⟩,⟨(R u82 Z903 82),Z1746,Z2671,Z4036⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1107 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3108⟩,⟨Z513,(R u18 Z1293 18),Z2223,Z3644⟩,⟨(R Z668 u79 79),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u48 Z2446 48),(R Z3965 u79 79)⟩,⟨Z948,(R u34 Z1801 34),Z2736,Z4060⟩⟩,⟨⟨Z293,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2102,(R u62 Z3196 62)⟩,⟨Z548,Z1337,Z2259,Z3799⟩,⟨Z718,(R u32 Z1503 32),(R u34 (R u18 Z2557 18) 34),Z3986⟩,⟨(R u18 Z972 18),Z1852,(R (R Z2801 u120 120) u126 126),(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4153,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R u34 Z1917 34),Z2958⟩,⟨(R u72 Z404 72),(R (R Z1230 u96 96) u120 120),(R u98 Z2158 98),Z3488⟩,⟨Z613,Z1394,(R Z2323 u125 125),Z3930⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z4018⟩⟩,⟨⟨(R u72 Z185 72),Z1070,(R u39 Z1965 39),Z3001⟩,⟨(R u65 Z447 65),Z1268,Z2201,Z3560⟩,⟨Z639,Z1428,(R u62 (R u48 Z2343 48) 62),Z3951⟩,⟨(R u82 Z910 82),(R u39 Z1763 39),Z2693,Z4043⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1114 82),Z2070,Z3112⟩,⟨Z522,(R u18 Z1303 18),(R u48 Z2230 48),Z3665⟩,⟨(R (R Z695 u16 16) u142 142),Z1478,(R (R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64) u176 176),(R Z3973 u79 79)⟩,⟨Z952,(R u34 Z1813 34),(R (R Z2750 u119 119) u125 125),Z4081⟩⟩,⟨⟨(R u39 Z315 39),Z1161,(R Z2112 u97 97),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190)⟩,⟨(R Z560 u79 79),Z1349,(R Z2275 u112 112),Z3816⟩,⟨Z722,(R u62 Z1510 62),(R u98 (R u82 Z2583 82) 98),Z3997⟩,⟨(R u18 Z983 18),(R u39 Z1867 39),Z2875,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z1887,(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R u39 Z320 39),(R (R Z1180 u95 95) u119 119),(R u34 Z2122 34),Z3317⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3866⟩,⟨(R (R (R (R Z749 u16 16) u31 31) u47 47) u143 143),Z1534,Z2598,Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1048,(R u98 Z1937 98),Z2965⟩,⟨(R u1 Z420 1),Z1247,Z2172,Z3496⟩,⟨Z618,(R u32 Z1401 32),(R Z2328 u125 125),(R Z3936 u120 120)⟩,⟨(R u18 Z893 18),(R u98 Z1735 98),Z2653,Z4027⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1081 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3085⟩,⟨(R Z484 u2 2),Z1280,Z2211,Z3632⟩,⟨Z653,(R Z1441 u96 96),Z2364,(R Z3957 u120 120)⟩,⟨Z922,Z1781,Z2719,Z4048⟩⟩,⟨⟨(R u72 Z276 72),Z1126,Z2086,(R Z3118 u123 123)⟩,⟨Z530,(R u82 Z1322 82),(R u48 Z2241 48),Z3726⟩,⟨Z704,(R (R Z1496 u95 95) u125 125),Z2513,(R Z3978 u79 79)⟩,⟨Z963,(R u98 Z1836 98),Z2756,Z4097⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4144,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1010 82),(R (R Z1901 u97 97) u103 103),(R (R (R Z2933 u59 59) u61 61) u185 185)⟩,⟨(R u72 Z384 72),(R u32 Z1187 32),(R u34 Z2134 34),Z3324⟩,⟨Z597,Z1375,Z2303,Z3920⟩,⟨Z830,(R (R Z1552 u96 96) u126 126),(R (R (R Z2620 u55 55) u59 59) u179 179),(R Z4009 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),Z1057,(R u98 Z1944 98),(R u62 Z2971 62)⟩,⟨(R u1 Z426 1),Z1256,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3521⟩,⟨Z622,(R u32 Z1407 32),(R u62 (R u48 Z2332 48) 62),Z3941⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1740 98),Z2664,Z4031⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1089 18),(R u48 (R u39 Z2019 39) 48),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R Z509 u66 66),Z1286,(R Z2220 u123 123),Z3639⟩,⟨(R Z665 u79 79),Z1453,(R (R Z2381 u112 112) u126 126),(R Z3962 u79 79)⟩,⟨Z938,(R (R Z1795 u97 97) u103 103),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4057⟩⟩,⟨⟨(R u72 Z287 72),Z1135,Z2093,(R Z3122 u123 123)⟩,⟨Z542,(R u82 Z1331 82),Z2253,Z3774⟩,⟨Z713,Z1500,(R Z2539 u97 97),Z3983⟩,⟨Z967,(R u98 Z1840 98),(R u62 Z2768 62),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4148,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1023,(R u34 Z1910 34),Z2946⟩,⟨(R u72 Z401 72),(R Z1205 u8 8),(R u98 Z2152 98),Z3412⟩,⟨Z606,(R (R Z1390 u95 95) u123 123),Z2315,Z3924⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2636,Z4013⟩⟩,⟨⟨(R u72 Z172 72),Z1064,Z1955,Z2989⟩,⟨(R u65 Z441 65),Z1264,Z2197,Z3546⟩,⟨Z632,Z1418,(R u62 Z2339 62),Z3945⟩,⟨(R u82 Z906 82),(R u39 Z1751 39),Z2673,Z4039⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1108 82),Z2064,Z3109⟩,⟨Z517,(R u18 Z1297 18),(R u48 Z2224 48),Z3651⟩,⟨(R Z670 u79 79),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R Z3967 u79 79)⟩,⟨Z949,(R u34 Z1802 34),Z2745,(R Z4061 u120 120)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2103,(R u62 Z3197 62)⟩,⟨Z554,Z1341,Z2265,Z3800⟩,⟨Z719,(R u62 (R u32 Z1504 32) 62),(R u34 (R u18 Z2560 18) 34),Z3991⟩,⟨(R u18 Z974 18),(R u39 Z1854 39),(R (R Z2805 u120 120) u126 126),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4154 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1039,(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u72 Z405 72),Z1235,(R u98 Z2160 98),Z3489⟩,⟨Z614,(R u32 Z1395 32),Z2324,Z3932⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z4020⟩⟩,⟨⟨(R Z191 u66 66),Z1072,(R u39 Z1971 39),Z3007⟩,⟨(R u65 Z449 65),Z1271,Z2203,Z3561⟩,⟨Z643,Z1429,(R u48 Z2344 48),Z3953⟩,⟨(R u82 Z912 82),(R u39 Z1764 39),(R Z2696 u120 120),Z4044⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1115 82),Z2076,Z3113⟩,⟨Z524,(R u18 Z1305 18),Z2233,Z3670⟩,⟨Z700,Z1479,Z2488,(R Z3974 u79 79)⟩,⟨Z953,(R u98 Z1826 98),(R Z2751 u125 125),Z4083⟩⟩,⟨⟨(R u39 Z316 39),Z1167,(R Z2114 u97 97),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190)⟩,⟨(R Z564 u79 79),Z1355,Z2276,Z3823⟩,⟨Z723,(R u62 (R u32 Z1513 32) 62),(R u98 (R u82 Z2586 82) 98),Z3998⟩,⟨(R u18 Z985 18),(R u39 Z1868 39),Z2878,Z4127⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
