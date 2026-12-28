import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360112928808026126) (lf 122610110882003) (lf 3506479)) (node (lf 3154255887) (lf 101717107957911) (lf 57731273252903) (lf 3457383)) (node (lf 118207768879239) (lf 139101174472861) (lf 1657386792527921200) (lf 138548666662936)) (node (lf 106113677893785) (lf 7315628109) (lf 8389369917) (lf 131954281152576))) (node (node (lf 4765048839) (lf 62125695688745) (lf 1117012018962530504) (lf 3350935)) (node (lf 79724190736521) (lf 66524816023593) (lf 62129454243913) (lf 3277173)) (node (lf 119307817394313) (lf 614467) (lf 7718330419) (lf 12214255651)) (node (lf 56628003266567) (lf 1504246260973486094) (lf 3227907) (lf 136353804124246))) (node (node (lf 110511187435657) (lf 32439284424723) (lf 120960373571738) (lf 3293515)) (node (lf 5570224147) (lf 4094124075) (lf 16040960171) (lf 3416479)) (node (lf 102814874558603) (lf 118210990497927) (lf 139104933028083) (lf 11677769774)) (node (lf 3288670217) (lf 114912656949392) (lf 3424537) (lf 138553901154406))) (node (node (lf 11476787339) (lf 1466517) (lf 1135028616360984732) (lf 3244381)) (node (lf 954848893111279762) (lf 35738222026797) (lf 62129722466349) (lf 136349106503696)) (node (lf 86322065875085) (lf 15638077641) (lf 136905641238745) (lf 138550679928886)) (node (lf 3288703019) (lf 7852433491) (lf 3195173) (lf 3288703019)))) (node (node (node (lf 1204359) (lf 131403519221927) (lf 122609976533143) (lf 3309875)) (node (lf 3154239495) (lf 101167352135846) (lf 1612345298024710182) (lf 3309929)) (node (lf 819738705199775878) (lf 1441187618913452080) (lf 132507192074417) (lf 102265050841116)) (node (lf 105563922071704) (lf 15906480331) (lf 139104664527037) (lf 14362001475))) (node (node (lf 10134610055) (lf 62126769446957) (lf 14967087307) (lf 3473729)) (node (lf 97317584773257) (lf 12953526455) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 134706483716307) (lf 786467)) (node (lf 88859811120682653817520134) (lf 1712209) (lf 3326211) (lf 16107044960))) (node (node (lf 1812045835) (lf 12550856883) (lf 53332555767837) (lf 3440975)) (node (lf 10134659219) (lf 3959775259) (lf 16040878283) (lf 9663963152)) (node (lf 12550627467) (lf 117661167575174) (lf 16980549875) (lf 136351119769646)) (node (lf 7046766601) (lf 63227757748243) (lf 3244315) (lf 136355683172466))) (node (node (lf 13624500363) (lf 2007225) (lf 193520556802128) (lf 3408225)) (node (lf 1677910023) (lf 35738221912093) (lf 16980484301) (lf 95667712540696)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 136904768684216) (lf 12483035194)) (node (lf 4094042157) (lf 14564368595) (lf 3326245) (lf 4094042157)))) (node (node (node (lf 1006706695) (lf 1071953480082866318) (lf 999917328870719638) (lf 3473719)) (node (lf 96216999387275) (lf 1515577) (lf 127008828350631) (lf 3285391)) (node (lf 963870385950048390) (lf 106115557171377) (lf 1085498367919390896) (lf 10469769244)) (node (lf 417827) (lf 15906611405) (lf 139104597409980) (lf 16241279043))) (node (node (lf 13355901063) (lf 132504104607919) (lf 14832722075) (lf 3178821)) (node (lf 7674638256168252850316) (lf 136902151184567) (lf 136904835915977) (lf 3506553)) (node (lf 1946378259) (lf 14228750536) (lf 134156727894194) (lf 16643981347)) (node (lf 127005875298439) (lf 6510223377) (lf 3514795) (lf 15435874405))) (node (node (lf 5033287691) (lf 16308986035) (lf 12839492372788570325020) (lf 3162451)) (node (lf 14161207443) (lf 102816351084699) (lf 130857723248842) (lf 105562780467216)) (node (lf 33537051025421) (lf 7047028807) (lf 16712114389) (lf 12214362166)) (node (lf 32438747488267) (lf 16309199059) (lf 3522845) (lf 32438747488267))) (node (node (lf 86321394720907) (lf 1098981675520901268) (lf 13060808269526108487714) (lf 3514795)) (node (lf 3691175955) (lf 12953559227) (lf 16175194343) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 13758980235) (lf 942139) (lf 133053390143546)) (node (lf 7315365933) (lf 16443449557) (lf 3162411) (lf 7315365933)))) (node (node (node (lf 1543626759) (lf 35737416622125) (lf 119311441666201) (lf 3359035)) (node (lf 1187857) (lf 31339772715033) (lf 1071984270166769830) (lf 3482023)) (node (lf 88520954929301) (lf 106115490054304) (lf 7852679251) (lf 133051376877596)) (node (lf 30239724216359) (lf 5436432455) (lf 1958111) (lf 14362124374))) (node (node (lf 9740205152083657170950) (lf 131954281685166) (lf 14161633435) (lf 3293509)) (node (lf 1812111379) (lf 16711622809) (lf 136355080093896) (lf 3244411)) (node (lf 3959644171) (lf 6912925767) (lf 68727597867123) (lf 105564793733166)) (node (lf 126456052375686) (lf 62128917192721) (lf 3326217) (lf 16912449637))) (node (node (lf 10403029131) (lf 133602945163411) (lf 14832738461) (lf 3424599)) (node (lf 1243039678253408274) (lf 103366643761306) (lf 130857051963562) (lf 9664503824)) (node (lf 51131384569869) (lf 14564270279) (lf 206716307144808) (lf 126456051843126)) (node (lf 12550791339) (lf 16309182611) (lf 3473695) (lf 12550791339))) (node (node (lf 112160656171146) (lf 1396146674501828646) (lf 860261) (lf 3309923)) (node (lf 5838921751) (lf 16980091067) (lf 16040911023) (lf 126454038577176)) (node (lf 19193348110) (lf 6241755211) (lf 8389566557) (lf 117660629778496)) (node (lf 11142049619144025096206) (lf 188022327492678) (lf 3359023) (lf 11142049619144025096206))))) (node (node (node (node (lf 155659) (lf 97318524510375) (lf 119311441748167) (lf 3522863)) (node (lf 3154239499) (lf 101717107859607) (lf 1612345848116297798) (lf 3506535)) (node (lf 118209782161559) (lf 16980091037) (lf 13577312604388730732592) (lf 10469269532)) (node (lf 106113677893777) (lf 100344827939109294114947084) (lf 68727329366109) (lf 133053792796736))) (node (node (lf 10134560903) (lf 35737416622097) (lf 977398781112287384) (lf 3375425)) (node (lf 88520417992845) (lf 66524816023577) (lf 66527500754985) (lf 3309941)) (node (lf 6789122479188201341064) (lf 680003) (lf 7718199347) (lf 12482723875)) (node (lf 56628540137479) (lf 183623811153934) (lf 3260675) (lf 138552827412566))) (node (node (lf 109960827576454) (lf 63225878470707) (lf 122059885199514) (lf 3342667)) (node (lf 3422773267) (lf 4094124059) (lf 15906660555) (lf 3383707)) (node (lf 10537361547) (lf 127007083520135) (lf 136905641320661) (lf 126455514972206)) (node (lf 7046832169) (lf 1728595) (lf 3490073) (lf 133057014022256))) (node (node (lf 13624270987) (lf 2007219) (lf 1827031) (lf 3293533)) (node (lf 1237015) (lf 35738222026781) (lf 13429788191944442740780) (lf 138548129792016)) (node (lf 121506840682645) (lf 14027399305) (lf 136905574121688) (lf 105565599039546)) (node (lf 4094009387) (lf 7852499029) (lf 3227941) (lf 4094009387)))) (node (node (node (lf 1204363) (lf 96218744414351) (lf 999917878962176198) (lf 3326259)) (node (lf 122887) (lf 101167352135830) (lf 128108608643271) (lf 3342697)) (node (lf 963853893275631750) (lf 175926223011896) (lf 132507057856689) (lf 105563585773596)) (node (lf 105563922071696) (lf 13758980237) (lf 139104664395965) (lf 786499))) (node (node (lf 11208351879) (lf 62126769446953) (lf 14967087259) (lf 3506497)) (node (lf 6493974569610265067656) (lf 12416639129) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 7969822190145161576584) (lf 1679561) (lf 134706483716275) (lf 15435874339)) (node (lf 100617059360903) (lf 6510223437) (lf 3350935) (lf 16241279072))) (node (node (lf 2885787659) (lf 12282388627) (lf 68725987057741) (lf 3457359)) (node (lf 10403094675) (lf 11584825526706189451290) (lf 16040878251) (lf 95667175669776)) (node (lf 837755303000948874) (lf 126457260597382) (lf 16443662549) (lf 138550143057966)) (node (lf 1400875) (lf 12470512450370236071954) (lf 3277083) (lf 138554706460786))) (node (node (lf 7453250302387237781643) (lf 1548437) (lf 23623114832) (lf 3440993)) (node (lf 3691192343) (lf 68723839311917) (lf 139104396091597) (lf 100065759117336)) (node (lf 8117414157133615939732) (lf 1663051) (lf 1121530463204868280) (lf 12483076154)) (node (lf 3288702989) (lf 14832804051) (lf 3162407) (lf 3288702989)))) (node (node (node (lf 1543577607) (lf 1071953480082833550) (lf 136903762043093) (lf 3506487)) (node (lf 96216999387271) (lf 35737953558569) (lf 1071984270166999238) (lf 3375473)) (node (lf 1253401) (lf 106115557105825) (lf 1085498367650955440) (lf 10469810204)) (node (lf 811043) (lf 14832738445) (lf 139104597278908) (lf 16643981379))) (node (node (lf 13356032135) (lf 132503030849681) (lf 14967005387) (lf 3195205)) (node (lf 7674638256168252850312) (lf 136901614297241) (lf 136905372803273) (lf 3539321)) (node (lf 1946378251) (lf 1630279) (lf 134156727763122) (lf 16912449571)) (node (lf 100067236438150) (lf 7583965201) (lf 3547567) (lf 16107044965))) (node (node (lf 2885902347) (lf 16308920467) (lf 16980353237) (lf 3277139)) (node (lf 12013756563) (lf 846779546229620890) (lf 130857723248810) (lf 9664225296)) (node (lf 51129237069837) (lf 5436416009) (lf 16980549845) (lf 117659958689846)) (node (lf 10994466657705893576714) (lf 16309215443) (lf 3359007) (lf 10994466657705893576714))) (node (node (lf 112710479093899) (lf 1499191) (lf 16309346531) (lf 3539297)) (node (lf 5838659603) (lf 106115557187741) (lf 16175194287) (lf 117657945423896)) (node (lf 1812127759) (lf 1663115) (lf 207816020082746) (lf 136351925076026)) (node (lf 90673421238059478307651596) (lf 16443482325) (lf 3244331) (lf 90673421238059478307651596)))) (node (node (node (lf 2617368583) (lf 26941189365777) (lf 136903762043033) (lf 3391803)) (node (lf 44531361898509) (lf 66524279136297) (lf 1071983720075411622) (lf 3506545)) (node (lf 119307280507029) (lf 106115489988768) (lf 7852679219) (lf 136349911810076)) (node (lf 56628540153895) (lf 5436399631) (lf 1949918) (lf 126458199326806))) (node (node (lf 84122371432583) (lf 131953275027600) (lf 122060556353738) (lf 3342661)) (node (lf 3422724115) (lf 136902151184537) (lf 136355549880520) (lf 3277179)) (node (lf 10404224881745549475850) (lf 5839052807) (lf 66528306159701) (lf 11677491246)) (node (lf 3825541159) (lf 132505178579089) (lf 3457297) (lf 131956831289446))) (node (node (lf 11476770955) (lf 133603213598867) (lf 16980353181) (lf 3473751)) (node (lf 86321931657363) (lf 846779546229620890) (lf 1941613) (lf 126453501706256)) (node (lf 10478020865789331144716) (lf 15638012103) (lf 1693419988130267192) (lf 131953610063926)) (node (lf 11745452171) (lf 1089988771796639890) (lf 3490079) (lf 11745452171))) (node (node (lf 1171471) (lf 1396146674501828630) (lf 893029) (lf 3342691)) (node (lf 100615582834835) (lf 139100906021021) (lf 1974385) (lf 131951596797976)) (node (lf 19193315342) (lf 7315497035) (lf 8389566525) (lf 12885688384)) (node (lf 1360113478899417126) (lf 188022327492630) (lf 3408175) (lf 1360113478899417126))))) (node (node (node (node (lf 9518817198302440800262) (lf 97318524510351) (lf 119311441748119) (lf 3162419)) (node (lf 122891) (lf 100617327796375) (lf 1612345848116297766) (lf 3539303)) (node (lf 118209782145171) (lf 1581121) (lf 1657386792527724592) (lf 95667980976156)) (node (lf 106113677861009) (lf 14027432139) (lf 68727329235005) (lf 136352327729216))) (node (node (lf 11208302727) (lf 62126769446959) (lf 1117012018828214424) (lf 3408193)) (node (lf 97317584773263) (lf 11511056563710617518104) (lf 66528037642313) (lf 3342709)) (node (lf 7969714099905612644488) (lf 811075) (lf 63228563054643) (lf 12885426211)) (node (lf 88858040197222780681601030) (lf 183623811121166) (lf 3285391) (lf 827488))) (node (node (lf 1138699) (lf 11289920813158002606098) (lf 1810525) (lf 3391821)) (node (lf 5570256915) (lf 3959840811) (lf 15906660523) (lf 83572547584016)) (node (lf 12550643867) (lf 127008023044231) (lf 16712114419) (lf 131953073193006)) (node (lf 3825541129) (lf 63227757764691) (lf 3522841) (lf 136355548954736))) (node (node (lf 11476885643) (lf 1548473) (lf 193520556802128) (lf 3318163)) (node (lf 1677910035) (lf 68723839311931) (lf 16980517101) (lf 85772107743256)) (node (lf 121508719763613) (lf 15638143177) (lf 136905574121656) (lf 12482797626)) (node (lf 3020251149) (lf 6241820693) (lf 3260709) (lf 3020251149)))) (node (node (node (lf 9799024774) (lf 1071953480082866342) (lf 999917878962176150) (lf 3359031)) (node (lf 3154239495) (lf 101167352037526) (lf 128108608643239) (lf 3244397)) (node (lf 963870386017198226) (lf 175926223011888) (lf 1085498367919587536) (lf 10469531676)) (node (lf 319523) (lf 14832771277) (lf 139104127525053) (lf 15435874371))) (node (node (lf 13355835527) (lf 62126769446929) (lf 14832787659) (lf 3522881)) (node (lf 7674566190327676371080) (lf 16711622839) (lf 136905372803303) (lf 3449251)) (node (lf 7969822190145161560200) (lf 1745097) (lf 133605898215603) (lf 16107044899)) (node (lf 127005875364007) (lf 6510223433) (lf 3449251) (lf 16643981408))) (node (node (lf 1812062219) (lf 16308953267) (lf 53332555702301) (lf 3490127)) (node (lf 10403111059) (lf 103916399648939) (lf 16040681643) (lf 100065222246416)) (node (lf 1286173) (lf 1646665) (lf 139104933028053) (lf 102266795671606)) (node (lf 32438747504683) (lf 14430150867) (lf 3326235) (lf 138555109113976))) (node (node (lf 1155085) (lf 2007229) (lf 193520556802128) (lf 3473761)) (node (lf 5838675991) (lf 68723839311901) (lf 138554573168844) (lf 102264782405656)) (node (lf 8117414157133615939724) (lf 1486229663507824650) (lf 1024115) (lf 126456320278586)) (node (lf 7315267629) (lf 16443416787) (lf 3211559) (lf 7315267629)))) (node (node (node (lf 2617319431) (lf 1071952929991475342) (lf 119311441764505) (lf 3522871)) (node (lf 79174434898054) (lf 35737953558553) (lf 1071984270166999206) (lf 3441009)) (node (lf 1261038683667218452) (lf 106115288670369) (lf 1990771) (lf 126454307012636)) (node (lf 1315106069726691362) (lf 15906480269) (lf 139104060407996) (lf 16912449603))) (node (node (lf 7305658333200028598407) (lf 132504104607889) (lf 14967005339) (lf 3227973)) (node (lf 7674638256168252833928) (lf 12953526425) (lf 136355549880550) (lf 3187075)) (node (lf 3959660571) (lf 5839069255) (lf 133605831098546) (lf 100067235512366)) (node (lf 126456052433063) (lf 62128917192781) (lf 3383707) (lf 16241279077))) (node (node (lf 5033385995) (lf 102816619585683) (lf 14832803997) (lf 3342675)) (node (lf 14161240211) (lf 103366643826858) (lf 130857723052202) (lf 117657408552976)) (node (lf 51131384569883) (lf 7047028745) (lf 2039929) (lf 12214599734)) (node (lf 10994520700901422022666) (lf 14430134419) (lf 3408159) (lf 10994520700901422022666))) (node (node (lf 112710479126669) (lf 31339772796951) (lf 16242229475) (lf 3162467)) (node (lf 3691175943) (lf 139101174472891) (lf 1958119) (lf 10201333784)) (node (lf 157231907782670) (lf 1679437) (lf 2072701) (lf 138550948364346)) (node (lf 1433647) (lf 14832803989) (lf 3309867) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 62125695688749) (lf 136903762026649) (lf 3522875)) (node (lf 10035389090457605750796) (lf 66524279136281) (lf 1908841) (lf 3539313)) (node (lf 119307817394327) (lf 106115221553312) (lf 64329148424243) (lf 138548935098396)) (node (lf 30239724199943) (lf 5033746447) (lf 3162371) (lf 131955757547606))) (node (node (lf 110510650499207) (lf 131954281685136) (lf 122060556353690) (lf 3162443)) (node (lf 1812127763) (lf 1531963) (lf 16040960227) (lf 3309947)) (node (lf 102814874558611) (lf 6912794631) (lf 68727597867093) (lf 117659421818926)) (node (lf 7046766631) (lf 132505178546321) (lf 3490065) (lf 133056342933606))) (node (node (lf 13624254603) (lf 1515699) (lf 139103053717661) (lf 3490135)) (node (lf 10537345173) (lf 102816283967642) (lf 68727060930637) (lf 131951059927056)) (node (lf 10478164998020038606860) (lf 13490512009) (lf 206716307144760) (lf 133053121708086)) (node (lf 12550758539) (lf 1744981) (lf 3522847) (lf 12550758539))) (node (node (lf 3154255887) (lf 1396146674501730326) (lf 958565) (lf 3359079)) (node (lf 118207768879251) (lf 12953559197) (lf 62129454063665) (lf 133051108442136)) (node (lf 157231907782670) (lf 6241787981) (lf 8389501021) (lf 12885729344)) (node (lf 1360113478899417102) (lf 188022327394326) (lf 3440943) (lf 1360113478899417102))))) (node (node (node (node (lf 1138823) (lf 131403519221931) (lf 122610110881943) (lf 3277107)) (node (lf 3154239499) (lf 828762948696850582) (lf 1612345848116068390) (lf 3211625)) (node (lf 118209782145159) (lf 35738222010417) (lf 1657386792259289136) (lf 100066027552796)) (node (lf 88521156264080) (lf 14832738507) (lf 139104664527069) (lf 138551351017536))) (node (node (lf 13355786375) (lf 62125695688721) (lf 14967087315) (lf 3440961)) (node (lf 114909770817679) (lf 11511308765289750265880) (lf 66528037642281) (lf 3252619)) (node (lf 7969822190145161576596) (lf 696397) (lf 13651113095330339110962) (lf 14362001443)) (node (lf 88859811084653856798556166) (lf 183623408467982) (lf 3293443) (lf 15435874400))) (node (node (lf 1006739467) (lf 11289920815357025861650) (lf 68725987057749) (lf 3359055)) (node (lf 5570453523) (lf 3959840795) (lf 15906463915) (lf 85771570872336)) (node (lf 12550627475) (lf 126458200129735) (lf 139104664576213) (lf 133052584837166)) (node (lf 7046897705) (lf 47834460741651) (lf 3162395) (lf 138554572243056))) (node (node (lf 13624369291) (lf 1515669) (lf 23623114844) (lf 3375457)) (node (lf 47830433718291) (lf 33539064438813) (lf 16175177933) (lf 10200834072)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 136905573990584) (lf 117660227125306)) (node (lf 7315234859) (lf 7852433429) (lf 3309861) (lf 7315234859)))) (node (node (node (lf 1105927) (lf 8781442908838841073806) (lf 999917878962077846) (lf 3424567)) (node (lf 385039) (lf 100617260679318) (lf 131407143526567) (lf 3342701)) (node (lf 963870386017198214) (lf 175926222979120) (lf 1085498367919587504) (lf 117658213859356)) (node (lf 352291) (lf 14027432077) (lf 139104597410012) (lf 16107044931))) (node (node (lf 11208417415) (lf 106114751783057) (lf 14832787611) (lf 3547567)) (node (lf 7674638247921714299016) (lf 106115288719513) (lf 132506789404873) (lf 3473785)) (node (lf 1269787) (lf 1745101) (lf 134156727894226) (lf 16241279011)) (node (lf 127005338427527) (lf 7584096337) (lf 3482023) (lf 16912449632))) (node (node (lf 2885804043) (lf 12550824083) (lf 68725987057693) (lf 3539279)) (node (lf 12013723795) (lf 103916399583387) (lf 15235375275) (lf 102264245534736)) (node (lf 33537051025429) (lf 5436416071) (lf 16980582645) (lf 105565330604086)) (node (lf 25841543503883) (lf 133605092925651) (lf 3391773) (lf 25841543503883))) (node (node (lf 42334217805837) (lf 2007189) (lf 1859683) (lf 3490145)) (node (lf 47832447000599) (lf 11658900734477227884572) (lf 1974511) (lf 105563317338136)) (node (lf 8117414155484147122316) (lf 1679563) (lf 1024059) (lf 131953878499386)) (node (lf 4094009357) (lf 14832836821) (lf 3309863) (lf 4094009357)))) (node (node (node (lf 4764803079) (lf 1450033) (lf 136903762043081) (lf 3211577)) (node (lf 95667109314694) (lf 66524816023607) (lf 8781695141208057757862) (lf 3457393)) (node (lf 1261038683667218440) (lf 106115490054320) (lf 7852679267) (lf 131951865233436)) (node (lf 1368103) (lf 8707854109071898132620) (lf 1139544861982818492) (lf 14362083414))) (node (node (lf 9740205152083120300038) (lf 105564995960976) (lf 14966939803) (lf 3260741)) (node (lf 1204243) (lf 16711688377) (lf 131957033582792) (lf 3219847)) (node (lf 3959644179) (lf 6912811079) (lf 2007157) (lf 102266258800686)) (node (lf 126455515504774) (lf 62128917192777) (lf 3178761) (lf 16643981413))) (node (node (lf 5033517067) (lf 133603213631667) (lf 16980353229) (lf 3359063)) (node (lf 14161436819) (lf 103366643826842) (lf 129757540335786) (lf 9664462864)) (node (lf 51131384569877) (lf 14027399367) (lf 66528306077753) (lf 12214640694)) (node (lf 102816082649227) (lf 133605092909203) (lf 3440927) (lf 102816082649227))) (node (node (lf 112159850864778) (lf 31339772698647) (lf 827491) (lf 3260771)) (node (lf 5838659591) (lf 12685107357) (lf 1958063) (lf 10201374744)) (node (lf 19193348118) (lf 5436448843) (lf 8389566573) (lf 12885450816)) (node (lf 26941189316623) (lf 1761367) (lf 3375405) (lf 26941189316623)))) (node (node (node (lf 4764917767) (lf 35737416622121) (lf 136903761928345) (lf 3277117)) (node (lf 10035389090457605750792) (lf 35737953443865) (lf 66528037642343) (lf 3359091)) (node (lf 101715094462601) (lf 581699) (lf 7718330451) (lf 11677319203)) (node (lf 56628540203047) (lf 183623811153990) (lf 3187075) (lf 133055269191766))) (node (node (lf 110511187370119) (lf 1466419) (lf 122060556288154) (lf 3244363)) (node (lf 3422740499) (lf 4094124083) (lf 16040960203) (lf 3342715)) (node (lf 10537361555) (lf 127008023060679) (lf 13724936101522781798484) (lf 11677728814)) (node (lf 3825606697) (lf 131955422757064) (lf 3178773) (lf 136354877866086))) (node (node (lf 10403045515) (lf 1548467) (lf 139103053652125) (lf 3539287)) (node (lf 117108525703317) (lf 1548349) (lf 68727060930605) (lf 133050571571216)) (node (lf 121506840682651) (lf 14564335817) (lf 206716307046456) (lf 136351656640566)) (node (lf 102266259726474) (lf 6241820755) (lf 3178789) (lf 102266259726474))) (node (node (lf 139279) (lf 1396146124410372118) (lf 1892455) (lf 3424615)) (node (lf 100615582834823) (lf 16980123837) (lf 1657386792527921232) (lf 136349643374616)) (node (lf 88521223381137) (lf 7315529805) (lf 8389500989) (lf 126456722931776)) (node (lf 1360113478899384334) (lf 1540278906820018198) (lf 3457327) (lf 1360113478899384334))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfa3e7c3d30815 0x138a3e8c6d7044e 0x8b439c47d388f6 0x89436847d5844e) (w 0xe7a3eac7d50d96 0xd7c19847d7875e 0x1f6e03e81fc8fb3 0x188c3eec6c30cf9)) (q (w 0x174a3f0c4890fbf 0x1f9631187e38d86 0x1ab42fe47e782ee 0x1eb23f5c67f0fd3) (w 0x188a3f6c7a7093e 0x16cc31647ef8d86 0x175a3f8c30f0c5b 0x18aa3f9c67f0d5a))) (q (q (w 0x1fd62ed830f0b62 0x1aaa3fbc12f05ad 0x1fee31387f98d5a 0x1ffe18787fd8ab6) (w 0x1a5635586ad0d29 0x1aca400c35f0849 0x200e2ee855d0b66 0xcc2402c4730925)) (q (w 0x1b0c2fc48078832 0x202e356866a9013 0x203623586ab8d56 0x127c2ac480f8aba) (w 0x204e3f186669023 0x1b0c354481582f6 0x20663618666902f 0x204424187dd0d51)))) (q (q (q (w 0x1b0c30c481b893e 0x20762d786808c33 0x18323f7c7ef0bf1 0xa44145481f902e) (w 0x208e1c287d89043 0x1572412c6c30d25 0x16cc2ee48278d56 0x1a32414c1790bbb)) (q (w 0x138c2f1868d8d4e 0x138c34686349057 0x19c42de44e38652 0x1a360ec82148b7b) (w 0x4bc416c1cb05b1 0x174c2fc817903fa 0x6ac146482f8b6a 0x14a4268483181fe))) (q (q (w 0x20d612b82d49067 0x176241bc225061d 0x1c5a41cc5ff0d32 0x404207483b85c6) (w 0x20fe333846a907b 0x1812420c25b0019 0x9142ef86058d6a 0xa5c13c4245832a)) (q (w 0x2116412867c9087 0x804423c83902f1 0x212e16082c31093 0x5e43fbc2df0fed) (w 0x16bc31185d90616 0x16d62fc85ff0b6a 0x1dea2fcc0eb02f5 0x1394286484d8302))))) (q (q (q (q (w 0x21462a08532909f 0x5ea429c4e509a1 0x158a42ac30d0fca 0x19c433748578966) (w 0x11a442dc62b10b3 0x217e34c864a90bb 0x1804326c6710c99 0x16b62d6860e90c3)) (q (w 0x32431c81308d1 0x186a432c13f0286 0x2174186461b8d82 0x105620a880690bb) (w 0xc32403c1ad0419 0x16bc2ff486790b6 0x21a631481ff0bff 0x1572435c6c30c19))) (q (q (w 0x21ac311486d8ff6 0x21c62d8861290df 0x1962439c5db04fa 0x21de2eb88758d5a) (w 0x1b0c32b487987fa 0x174a43ec6a910f7 0x16b42eb45d3904a 0x141c2d9869c90ff)) (q (w 0x176c438827e9103 0x221606681109107 0x1922443c5b30c05 0xe941fe888990ea) (w 0x1d4c14b87a09117 0x6b4147488d8ef2 0x224622b8330911f 0x176a449c87b0ccd)))) (q (q (q (w 0x106c2b345b18b62 0x1dec14b87ac8bb7 0x1adc2f048958eaa 0x1d9a44bc1950c2e) (w 0x21e40ba489985e2 0x91c2d2860682eb 0x18c419445a58bca 0x6542d585e89137)) (q (w 0x17a602f82148b57 0xb6244ec5410acd 0x15142b3489f8292 0x228e17a82d69143) (w 0x229616b806505a9 0x32453c8090ccd 0x22ae39f88a983ae 0xc5a456c1d909a9))) (q (q (w 0x20ac0ca48af8462 0x22c62a085309057 0xc32459c47309a5 0x1b0c32348b590d2) (w 0xe9445cc667116f 0x1f0425687c69177 0x22fe2a08562917b 0x1e6a460c85f0bb1)) (q (w 0x1442461c79d095a 0x207432d48c589d6 0x183e3f4860e918f 0x5ea3f4c25f0511) (w 0x1ab432448c990f2 0x1fa60d687e89197 0x23360d684f90931 0x1c72467c1ad0429)))))) (q (q (q (q (q (w 0x1c52468c2e505c6 0x1dc2469c76d05c6 0x121a46ac71905c6 0x1fd40bd48d7893e) (w 0xa9e44b82a691b3 0x17a416c48978f6e 0x1de22f4c59903ae 0x11640b4488b9116)) (q (w 0x23760eb821091b7 0x237e0ff883902f5 0x144428783610971 0x1db409a871491c3) (w 0xbc412482d491c7 0x3ec12a828a91cb 0xd7c1b2851291cf 0x23ae2d7869691d3))) (q (q (w 0x2aa476c223061d 0x1a7a055c05b00c2 0x8fc16a469f8d86 0x11b6355846c91df) (w 0x23c612e826505ad 0x1672479c60f0401 0x142ef88f58d6a 0x12742ad48f7832a)) (q (w 0x14ee29d855c91f3 0xc3247dc6230619 0x1247ec1fd0fde 0x157a2cec59f0b3a) (w 0x207e13e859f903e 0x23fe14a82970dfd 0x1cd4480c2970e71 0x20b616f882c9207)))) (q (q (q (w 0x15722d9c5b30c39 0x11b6236861d853a 0x1842482c19f0911 0x18c26c49078b5e) (w 0xa5c187490980c2 0x243624f855e9217 0x191a487c4e509a5 0x16bc3144825904a)) (q (w 0x244629b858e8b5f 0x164a2d7c5af0d2d 0x163a34bc53705be 0x114c448491389ca) (w 0x9ea48ac43b1123 0x245e185886f90de 0x164a48cc2630b25 0x2476222891b8a6e))) (q (q (w 0x163a48fc1470879 0x1a02490c59504da 0xfb41ed4907920e 0xb7c26d85949247) (w 0x249e257850c924b 0x120a328c6b50ca1 0x1ad431e4929893a 0x24ae17a85928c7b)) (q (w 0x24b63a282230db9 0x24b2497c1f5044a 0xa743c2492d8faa 0x24ce1e984429263) (w 0x104249ac6ad0cfd 0xcc249bc02f0066 0x205c323493987de 0x12e625c850c8c8f))))) (q (q (q (q (w 0xa4414e828d0e9d 0x183e30781fa902f 0x24ee2b182690ad1 0x9f249ec86b0d25) (w 0x158a483c487120e 0xdcc221493f896e 0x250e2ff81fc9283 0xa3a301c8810c05)) (q (w 0x16b413d4881836e 0xc74132831a928b 0x1447a8630928f 0x97c18c46318652) (w 0x252612088f691eb 0x15924a5c257051d 0x95c16e494d893a 0x254616f8594929f))) (q (q (w 0xd224a9c3f10b1d 0x219c233495586b2 0x255e1dc846a90cf 0x10324acc6710d35) (w 0xdbc21f495b87a6 0x105441e495d88ae 0x257e1f9852e907b 0x258620883590819)) (q (w 0x146c2d2c5a50329 0x15c41e987c292c7 0xe341c980ae92cb 0x22ce27a88b292cf) (w 0x25a60bb887707f5 0x5dc4b5c81308cd 0x25b621d812f088a 0x25be1e984631266)))) (q (q (q (w 0x25c622183870879 0x14d24b9c0ed02ed 0x92c145497584ae 0xd841ab849892ef) (w 0x25ee239852e92f3 0x25f613d887f02f5 0xc2a4bfc2650acd 0x21b4185498185da)) (q (w 0x260e256851290db 0x224c23549858b32 0xc624c4c3fd130f 0x1274289498b8302) (w 0xc3c2af8217131b 0x9b416a498f8546 0x204c235499184c6 0xec44cac1791327))) (q (q (w 0x4d40bb499780fe 0x127c406855e9333 0x25cc0768878901b 0x267627484d09337) (w 0x14c24acc9590cdd 0xedc27f499f84ae 0xdcc26c49a18942 0x26962a5852e9347)) (q (w 0x22e41cf49a788e6 0x21c432e49a988d6 0xb7c16c487184f6 0x21fe43f827a9357) (w 0x119a4d6c25d0acd 0xff4405c6591016 0x21dc0bd49af81f2 0x264c0bb49b187f6))))))) (q (q (q (q (q (q (w 0x26d64d685329367 0x5da4dbc3af09fd 0x26ee07c89b990f2 0x253a4dec07100d5) (w 0xeb423549bf83ba 0x270e2b7874a9383 0x1cda4e2c16f0e09 0xbcc4c549c78ade)) (q (w 0x272e05786ca9393 0x273612b854b0a65 0x270a31dc63b0651 0x93429949c38a8e) (w 0x273439b89c3139f 0x4bc0bb49c38e6a 0x27462228466939b 0x175c4e889cd0881))) (q (q (w 0x196436186ad0cce 0x270c07c83fd0cae 0x118c39f873d0672 0x130c4d246578e86) (w 0x136232bc9a70cae 0x2064306465988de 0x13fc42284828c1b 0x197240cc49f075e)) (q (w 0xad418e48458ce2 0x269e1a5840a934b 0x270e339862d1301 0x18524e9c1850639) (w 0xc420646158c5e 0x12f42cd49d58816 0x195c21d83f30a5e 0x275c25f859a93af)))) (q (q (q (w 0x1a6432d46578cae 0x256423249d787fa 0xb440ef49d989fe 0x277630a827e93b7) (w 0x14124d3c9d5134d 0xbc0db49df875e 0x1a024f0c2890516 0x1944ed49d793ae)) (q (w 0x278e29a84d913b7 0x26ca4f2c1450e09 0x271a4f3c12f01f2 0x1cfc4f3873504ae) (w 0x151429949e78e7a 0x20643a489e713d3 0xce41d789e308de 0x1664231873d0e7e))) (q (q (w 0xe2426d843b0882 0x13a43a587450722 0x195c19884e70e86 0x278e13185348caf) (w 0x27ae23989e78a5e 0x261c1fc46578cae 0x27be19c89ed875e 0x1d143a186570786)) (q (w 0x1cf41e8833109ce 0x27c639f865707a6 0xcc24f9c0f902ed 0x127c24149f587a2) (w 0x19ac43a83fa93ef 0x27ee27389f493f3 0x27f624d8031051d 0x27fe2a2824d0a61))))) (q (q (q (q (w 0xfac4bfc97f0b25 0x13a42a0833107d2 0x13644ed843e9403 0xf4419883890722) (w 0xca24edc4f508e6 0x151429846358c6a 0x11cc32b89db1407 0x97c4e249db93e2)) (q (w 0x1514227853104c2 0xccc249849d13b2 0x11cc1e184db13da 0x28043a589f109ea) (w 0x1cfc1ca83af0cae 0xf44213873d0662 0x195c4ed843507a6 0xcc1a449c58e8a))) (q (q (w 0x280624989db892a 0x1cf2502c4bb0925 0x195c1e183d313da 0x271450283330e8a) (w 0x1cfc4f8847309ea 0x27b62568562938b 0x195e32b89fb1389 0x25ba4e2c5410b1d)) (q (w 0x27c61a5841101c6 0x38c075894b0e69 0x15bc49b873712de 0x269c20d86e913e2) (w 0xdbc21d88910e96 0x25be231873f0662 0x1d2c4f8c8911389 0x273e2a289ce93f7)))) (q (q (q (w 0x281e1fe889308c9 0x111422789e50881 0x3e42b78737140e 0x1d0c19c8745075e) (w 0x271c12b89e893cb 0xdbc39f89e50e6a 0x27ec4b7873d0662 0x18e4194496f8cae)) (q (w 0x120c33283370c73 0x14bc0ca846f0bce 0x141c29b853d037e 0x1a0c34d88110abe) (w 0x137c33786710d62 0xebc24f89d908ca 0x137e1b7843a866f 0x1cec39f8337088a))) (q (q (w 0xdd43a187410e3e 0x25bc3a487450662 0x204422289108a7b 0x19be33386a908ca) (w 0x1d2c488c36f1229 0x1d2a29ec3310a7a 0x1aac2ac466f8cde 0x111429b846513cb)) (q (w 0x11924f4c5950b22 0x1b0c333866f0b06 0x120c40c881b0cfa 0x13442378339075e) (w 0x118c39e836f0e7e 0x1d2424f853d0b32 0x1d0c32b874512de 0xeec288453d8662)))))) (q (q (q (q (q (w 0x12240de84aa8cdf 0x97c2c841bd8906 0x25be2a085330957 0x27ee1d188b908d1) (w 0x9444e34a0980fe 0x5e24e3c5450a66 0x192e32586990bb2 0x1d2a505c07f074a)) (q (w 0x166a4b7c96f138e 0x283629e89c789de 0x1fc507c8bb08d5 0xea41dd83390d96) (w 0x118c25c873d0e7e 0x14f4277896f141a 0x14f63a186570662 0x24fc4b7c3ef0875))) (q (q (w 0x110a506c4ef0992 0x114c4e24a118292 0x14bc506859a9427 0x2622506c53d0a86) (w 0x285e3748a1581da 0x1d1449f83af083a 0x24a250cc7430672 0xea4338850d0d06)) (q (w 0x3b41fe89890cba 0x9ea32ec41d0dd2 0x95c39a8a1b81f2 0x184411f856f0e6e) (w 0xa4424186810d32 0x19742b18567093a 0x1cf439f83391432 0x166450984630e96)))) (q (q (q (w 0x14bc299846f141a 0x14f43a186570a86 0x1a0627784b88cbb 0x191e3eb86471021) (w 0x12e4506c3a91351 0xce4323874509de 0x10ec1b589a70e7a 0x1d0c32e87490cae)) (q (w 0x14f41f983f10a6e 0x13744ec46478e7e 0x2866264843a9427 0x14f41f7852f0b36) (w 0xebc2324a1d8c8e 0x10ec222873f143f 0x120c33e86c30cce 0x1d1439e849f0672))) (q (q (w 0x1d0c27784c9134e 0x14bc237865d0e92 0x163a323ca1d0c8e 0x1b0e3a5867d88a6) (w 0x119a323c6470b35 0x27dc3a249c39386 0xebc5094a1d8e86 0x206a19bc49f066e)) (q (w 0xce419b88190b06 0x19fe465867e866f 0x20663a28a1d0fae 0x1cec3a283370d85) (w 0x14bc23787410e3e 0x3e439a43378e86 0x12e41d48989049a 0x1d0c19c873f066e))))) (q (q (q (q (w 0x14cc39e85990e92 0x195c29e865d0c8e 0x13441b589a8866f 0x14f42a583368973) (w 0xb5a19bc64708c6 0x1274287453d85e6 0xe3421d4647842e 0x1b0e19c87d68cbb)) (q (w 0xcda40dc0cf0019 0xdbc198433793d6 0x284e43e83f89197 0x21b2510c12f05b9) (w 0x1fc0bc4a238546 0x289e14a830e944b 0x28a6145802f0511 0x24b2499c4631265))) (q (q (w 0x63c0e9492d860a 0x12a623c84a883a7 0xdb229fc47d0a7d 0x63c0ea436d8642) (w 0x91e0c8824683ab 0xf2a0d2c18d0349 0x6340d443cb8646 0x69e0c681a68353)) (q (w 0x912238c19308e1 0xc443f442458322 0x225e39888968fd3 0x258a40bc2a3102d) (w 0x169c002496388fa 0x16a62d480048b4f 0x122d0c5a10009 0x177c0ca40058b46)))) (q (q (q (w 0x177e2f081948b47 0x6522f0c5e30329 0x179c0ca45e38bca 0x7ce2fb81f2832b) (w 0xca22f2c6330651 0x19141c143298c6e 0x179e35c85728707 0x15ca2fbc6bb0ae5)) (q (w 0x1afc2b946338d7a 0x173e36085ce8ae7 0x17021c1c6c10705 0x1a642dd45c18d5a) (w 0x170e33885c28b77 0x17422e2c62f0b89 0x1ad433a45d18c5e 0x171e35a85c68c5f))) (q (q (w 0x17c22f5c6b50bd5 0x1adc2ef45f18d6a 0x179635b85e48bbf 0x17822d0c6a70b41) (w 0x1a9c31a45e18d4e 0x18de34886768c6b 0x178a002c6910009 0x1a4419445e38d22)) (q (w 0x190633286408653 0x169a322c6650cc5 0x199431c45a78cca 0x16e631085b88c73) (w 0x182a2e6c6210b99 0x18842d4460b8c42 0x11dc19284708b53 0x11de0c8896288e3)))))))) (q (q (q (q (q (q (q (w 0x2042310c8c70905 0xb8c18546639426 0x19c61c885108ccb 0x19d600480d11101) (w 0xfea33bc5a70c11 0x157a348c55d10fa 0x1a9e2eb86998ff2 0x14d2356c3eb12bd)) (q (w 0xe9a35ac53107da 0x13c42cd46b78c96 0x3dc07985a88d73 0xbac2d546bb82f6) (w 0x1af62a189ec85d7 0x19ea35fc8eb0a09 0x1fec2af46c18b52 0x127443ec30f0ff7))) (q (q (w 0x231e288850d042e 0x12624afc5dd02f5 0x192c1d14963832e 0x27b603f83b30c97) (w 0x1652509c1b10019 0xf0c1fd4a2b85ea 0x28be1a28410945b 0xc2a518c333073d)) (q (w 0x3bc3484a338c5a 0x28d626d84d08d23 0x102a51bc3ed0b25 0x38c2074a319462) (w 0x28ee015800c9473 0x1572348c29d0d21 0x1aa434bc30b0d2e 0x28f632f887b0c5a)))) (q (q (q (w 0x28fe2ef86870951 0x5d619c807f02e9 0x10f406680670019 0x290620689d50876) (w 0x1f8c3fc8623131d 0x4040064a438bae 0x291e11d831c948b 0x10f2524c2650b25)) (q (w 0x4bc21f4a4b825e 0x293e2a6858e949b 0x29461e1836b0875 0x19d2529c12f13e5) (w 0x8fc16b467581ae 0x295e016841094ab 0x12a252cc49d0a19 0x117c1984a5b838e))) (q (q (w 0xfbc4a94a5d88ba 0x141c0df855a92a7 0x12bc24944a7894e 0x298613182d694bf) (w 0x1432531c2350635 0x143a532c35b06ae 0x2012533c51106c2 0x8d4289480589ea)) (q (w 0x29ae23984d094d3 0xf3c2974a6d89ea 0x14fc2ac4a6f8a8e 0x29ce2a4853094e3) (w 0xe7a53ac0ed0dd1 0x122253bc37d06f2 0x642d44a79834a 0x29ee1d2839f00a2))))) (q (q (q (q (w 0xfe41fe80c10795 0xf2c53d865494fb 0x3061fc83fd0182 0x29fe32b84af1009) (w 0xca2540c4e51241 0xf0c3298337069a 0x1cec3a083f914fa 0xf4419b46538e8e)) (q (w 0xd0c0064a838662 0x1114540874a950b 0x156452d855c950f 0x2a2642c846a94b7) (w 0x160e27f85830ab1 0x1142545c2ff0631 0x134231ac6350cc2 0xc72330c4e706de))) (q (q (w 0x1441b64a8d846a 0x2b2547c3a5073e 0x13bc4274a918716 0x28be0838a2e909f) (w 0x290623183d31481 0xb7c43382ff0e71 0xdbc5414a93842e 0x29fc2578a6b152b)) (q (w 0x202c1fc4a97900a 0x1182405c3330786 0x119a54cc9330286 0x2a761858a9b90b6) (w 0xcfc40283650815 0x118c2cd4a9f866e 0xcac1968a989543 0x2a661e9833706e6)))) (q (q (q (w 0x16a2551c1431265 0x177431d8179010a 0x26a433980f3066a 0x1134007846b1366) (w 0x51c382800d0892 0xdac1b9812f028a 0x1d04222843b087a 0x284a552c71f0e76)) (q (w 0x5244a04a1391ce 0x127450984989283 0x2a9e2ae85590522 0x210a554c4f50b35) (w 0x157c28d849d12c6 0x258e39a89030aba 0x2aae0a48373087d 0x258e39c84f512c5))) (q (q (w 0x1fe41fc85191021 0x2ab6333866b10f6 0x196c28b881d1439 0x2a941e183f90cc6) (w 0x1d141d78aad08ca 0x2aa43a18339138e 0x15c439b873d0e92 0x15b454346638e8e)) (q (w 0x29842c84a878e8e 0x10ac5338a93154b 0x139454389211122 0x15c439b856d0e96) (w 0x2a1e33185990e8e 0x14dc549c2f90b25 0x15c439b856d0e96 0x5241b98440955f)))))) (q (q (q (q (q (w 0x1cdc5578aa69563 0x131c16c4ab38ae2 0xbd44e685950882 0x2acc39a896301f2) (w 0x1cdc558856d0e96 0x29ec3214ab38ae2 0xf2455bca8f156b 0xccc1fc83fd14ee)) (q (w 0x22dc43d87f91566 0x199c33585dd0c2a 0x1cec222846b0ce6 0xa3255cc3af0e3e) (w 0x1cd42ae82911426 0xfe407180f90a32 0x2ac45598333140e 0x18542ee85710e6e))) (q (q (w 0x1fe4333887b0ce6 0x124a509c4650cd6 0x13fc16c849d098a 0x1642559c4db0b1a) (w 0x2a9c29b8abb85f2 0x1cdc0ee856d0e96 0xbd45524abd8ae2 0x2acc26a8abd12c6)) (q (w 0x1cdc2b6874b0e92 0x4a24b1c7470ae2 0x1574148828b04c2 0x38c07c85190e6a) (w 0xd641ae8a0707f2 0x10a421589630666 0x23ac3fc8a131122 0x19b4335861510f6)))) (q (q (q (w 0x2ae423286730cce 0x15b43a5873d0e92 0xebc33185990e8e 0xe0a1aeca870e8a) (w 0x168c226806f09c2 0x129c44d85cb0276 0xf241e2859d000a 0xfec1ce804d0a32)) (q (w 0x21ec47587f902f6 0x19b4334866b0bba 0xcd419d86730cce 0x3b44c489b308d6) (w 0x149a037c3af0ae2 0x136416e846f047e 0x1cd45578aa703ba 0xfec1fc80f90666))) (q (q (w 0x19ac43d869f0ff2 0x10cc21a846b0cce 0x1ba41ae83c3084e 0x2a1c3a283af00de) (w 0x1d2438f873b0e82 0x1d1c2b887370e7a 0x2482037c6630b32 0x1d1427284d10852)) (q (w 0xd7623a8599075e 0x11aa1c1c4e50971 0xd741c18745155a 0x1bc3a184750672) (w 0x1cf43a486630b32 0x1be3a3856d0e96 0xfea1aec5ef034d 0x77454243838a32))))) (q (q (q (q (w 0x11cc53584d90cae 0x2a14541439d89ea 0x1cdc1ce836f06e6 0x1d2c4f5856f07b2) (w 0xe7627a8a971502 0x29ac32b832b09d9 0x127440244a789ea 0x23ac1fc84ff0666)) (q (w 0x11ac333866d10f6 0xf0c2198a6b09b6 0xebc27a8aa913d6 0x1bc39e839d0e8a) (w 0x29ac53f84a6873b 0x1cf44f5842d1016 0x125225cc44509ea 0x166a270c49b06b6))) (q (q (w 0x14bc2c38a6b0852 0x2762293c47309ea 0x12743a285cb875e 0x29ac4028a9709b6) (w 0x12e4293842d1016 0x1cf427a839d088a 0xbd416c439d80de 0x198e17c82d68973)) (q (w 0xebc148882708c9 0x123c3a285370512 0x95c4ba86b90a66 0x162c16b46698b36) (w 0x27e4233458b8a66 0x1d142a489128d3f 0xc9c1b6480b875e 0x5e40608643010a)))) (q (q (q (w 0x22dc43d8a7b025e 0x199c07984410bba 0x11ac4c4836b0ce6 0x15bc3a5880b1352) (w 0x145438f873b0e6e 0x2642413c7430672 0x95c4ba8533099e 0x258c4dd873492c7)) (q (w 0xce421e843b025e 0x1bc1ce88270e86 0x9a44f049638e7a 0x209c12b853313f3) (w 0x209e39e806f073a 0x11bc2618a590905 0x13942ca4a1393ce 0x284a53fc2f514b3))) (q (q (w 0x1b0c1cf87450752 0x20744e6844106d6 0x197c32d85dd10be 0x209c39a80f907fa) (w 0xce403789630b32 0x209e39e839d0e86 0x3041fc83e11021 0x19ac45b887b0ff2)) (q (w 0xce41d784650cce 0x27360a282d692c7 0xcb4299846104da 0x1cdc19b82570656) (w 0x1d12509c74b0ade 0x1d0c2228963138e 0x1d2439e8515073a 0x209c037873b0e3e))))))) (q (q (q (q (q (q (w 0x2a1e1718866950b 0x152454bc2ff0b21 0x299c10b8a870e72 0x213a552c4ef09ca) (w 0x26bc39a49299252 0x26be222873d1426 0x21ec39a80f907f9 0x119c2c5866704ae)) (q (w 0x116c3828aa50e6e 0x2a1421589af1122 0x209c22289630e8a 0x14543a4871f0e76) (w 0xe743a1833900de 0x9b4298458b8e7a 0xb5c16e84cf104f 0x119a4d7c257087e))) (q (q (w 0x5143828a85889e 0x15742bd830a954f 0x197c31687391206 0x1e2556c87b0d52) (w 0x8d405980af0306 0xec4365803d155a 0x2a0c3a2807b0752 0xdbc36183a7073e)) (q (w 0x3421f89af06d6 0x1bc1ec87491556 0x1cdc553865b10be 0x21d4335874b0ade) (w 0xce42c583c307f2 0x26be39e839d0e86 0x127423583a90a19 0x11bc2628a1d0906)))) (q (q (q (w 0x95c4fc82dd0a62 0x27e62cc87430e92 0x240c556c49d14d1 0xec42ae85590d96) (w 0x119c23585790752 0x21ec35488750cd6 0x258a481c5990e92 0x1d141d7849f0b06)) (q (w 0x2a9c4d789f91206 0x1cec3a5856f0e6e 0x1bc28a87490e3e 0x19ac32d88eb103a) (w 0xfe443d86a910ea 0x1d0c19c858b0786 0xe7a2c1c73d073a 0xce421f836b1016))) (q (q (w 0x139441989129017 0x1904547483389de 0x258c2388a770cf2 0x20cc3a28a1d075e) (w 0x1c7c39d880b0872 0x196c40e885f0a2a 0x1d0c19c83c307f2 0x11bc51a84fe9017)) (q (w 0x1d1450e83af093e 0x166421987431066 0x1bc3a485831016 0xfe432d88eb103a) (w 0x1d0c19c858b0786 0x19ac4e8873d073a 0x162c1e183f910ea 0x1cf41ce87430672))))) (q (q (q (q (w 0xe76071841080df 0xdac4d489b30666 0x118c21e843b025e 0x162e544869a8b07) (w 0x248426d880b89fe 0x1d143a1849f075e 0x118c5408aa90e92 0x1bc3a3856d0e96)) (q (w 0x240e12f82d89067 0xd04207496385ba 0x27e61d789b2935f 0x104442780e30e8a) (w 0xcdc1ac835f06ca 0x28d6097856f0e96 0x1d2c3f18667154d 0x1d14071884f02ee))) (q (q (w 0xd7c1b283af0822 0x290419b858306b2 0x118c1e9843d025e 0x290421e8a350e6e) (w 0x1bc231883307a6 0x20ce532840a8b07 0x1d1c2b78aa50e95 0xc9c5384a358ae2)) (q (w 0x16ac34786a50fa6 0x141c2af81ed037e 0x19b433588eb0ff2 0x1a3e24f846513b2) (w 0x1a3a3e9c86302ed 0x1c1451a8745075e 0x149c448845b0e86 0x15bc3a3874b07a6)))) (q (q (q (w 0x111438f87410ae2 0xd7c1b2884e8a4f 0x2a9623189c6946b 0x24040d24aa780de) (w 0x168c4f485eb05ea 0x7b426d81bf067a 0x13fc2af8a1d090a 0x204424f85170a0e)) (q (w 0x1c7c3a08aa90e86 0x1d141d7856d0e96 0x19ac3ee88eb0ff2 0xebc23286670cda) (w 0x1d1c55384630e8a 0x160c2938737088a 0xb720f6c74900de 0x143228bc3411082))) (q (q (w 0x145c205835f06ca 0x51449984cf0986 0xcac19689e708c2 0x118c19b84ef1532) (w 0x28d4419451787a6 0x9ea419c4ef09ca 0x8fc12b8735053a 0x145c41988909203)) (q (w 0x203228bc3d308c6 0x102c20c86e9053a 0x24cc1b588190666 0x279c230846f028a) (w 0x2a7c195832d0e86 0x1d245098735066e 0x1d141d783d308c6 0x1d0c33487349033)))))) (q (q (q (q (q (w 0x14cc29b881108da 0x19ac30a87f91202 0x38c23286e90ce6 0x111420584110832) (w 0x1d04347446d875e 0x1d143a183af0e3e 0x1a3e1b989328cd3 0x2244236833f0cd1)) (q (w 0x145c3a288190aea 0x1cdc0f6851507a6 0x118c2c184450a4e 0xb62037c06f0e92) (w 0xf6a0f6c1dd0282 0x1342236c43f01aa 0xdac21f451789da 0x160e12b82888a4f))) (q (q (w 0x1cfa334c4af109d 0x113c234406f80de 0x116422a83309033 0x27a631e889a9203) (w 0xebc3a284b3109d 0xac418b4a138752 0x124c01981b2943b 0x9741464a99892a)) (q (w 0x163416c4a9f851e 0xc3c1488564954f 0xf2407983fe955f 0x105c20983309567) (w 0x2ae603281de8827 0x280255ec44708c9 0xcc255fc49306b2 0x27ca560c41f083a)))) (q (q (q (w 0xc72525c3c31496 0x190c1b64ac38576 0xfbc1c687d8958b 0xdac2168a308fb3) (w 0x11b6236843a9463 0xcc2563c4631551 0xc2a564c59509d2 0xc042ca4acb85ca)) (q (w 0x153c1568564959b 0x26761b7899c959f 0x24ea568c54f1525 0x1bc56888910962) (w 0x165416784d69277 0x2b4e1b7895d09d2 0x1cdc56acad100dd 0x1d1c2b6874b0ae2))) (q (q (w 0x12cc27f874495af 0x153c2b14ad9893a 0x2a3c1bd8ad915b7 0x21404585a90c86) (w 0xce41cf83a51566 0x24ec3a1871f0e76 0x23ac333887b116e 0x224450984690cda)) (q (w 0x272a559c44500de 0x77403d807f00f2 0x38c26b821702f6 0x1d1420784db0a0e) (w 0xd6c1b3836115b2 0x2b6c037849d0966 0x2acc39e84631462 0x19b42ee88b711d6))))) (q (q (q (q (w 0x284c23486730cce 0x1114448845708b6 0x1cfc49d847515ae 0x15b43a585710e6e) (w 0x2b4a49dc06f0e8e 0x11d24e5c99d0b32 0x2ace2cd8a3189ea 0x2b3c39a4ad39396)) (q (w 0x13d424c819704fe 0xfec19c85230e86 0x3b450a861510f6 0x1ba439e86730cce) (w 0x107c1b2841708ca 0x11144488a1306b2 0x1d2c39b893b15aa 0x1bc39f856d0ae2))) (q (q (w 0x16a432147378e8e 0x2b5612a828e9277 0x159a56bc3a91309 0x92416b4ad9855a) (w 0x213a56ec2f715b7 0x100c19b4adf893a 0x11cc27a8359157e 0xd6c2054403900a)) (q (w 0x151456c4ae1866e 0xf4c2318ae095b3 0x12c454a84a695c3 0x2a561ec8534894f) (w 0x1642571c65713e1 0x3ac0bb4ae589b6 0xe441c4843a95cf 0x2bae22b89c495d3)))) (q (q (q (w 0x2bb607f81b10519 0xf4c2318ae90825 0x2bbe12b82d695d3 0x1bc1e98417066d) (w 0xebc5474af18e6e 0x19e427786410e8a 0x120c237847109a2 0xfe432d885f103a)) (q (w 0xdbc53687430672 0x195c54183c306ea 0xd941bac515066e 0x1cf439b873f093a) (w 0x107c50b464195e2 0x26844f44657866e 0x2af41bc857d151e 0x23ac33586c308ca))) (q (q (w 0xfe432d887510be 0x1d041d786570786 0x1d0c19c873f0e76 0x1cdc03786410806) (w 0x29d232bcaf10e7a 0xff41e18337083e 0x944299433787f2 0x151455747418a8a)) (q (w 0x1b2c10b8a690e72 0x11ac1d483b10a26 0x197c43a862d0cd6 0x195c3a284ef066e) (w 0x1bc20187430672 0x2bc439e87370e7e 0x2af406043378c82 0xcde19b874a8c83))))))))) (q (q (q (q (q (q (q (q (w 0x3043218327151d 0x39c45b887b14f6 0x39e2328a070cce 0x39c32bc4451491) (w 0x159420187430672 0x107c1b28a130dd2 0x1cec578873d15c6 0x150439f85150e3e)) (q (w 0x39e39b833700de 0xcde2098ae915d5 0x2a3c1fc83c71569 0x137445b887b0ca6) (w 0x119450389d90cce 0x100e1d7871f0e76 0x100a26ec85908d1 0x13ec25387430672))) (q (q (w 0x1cf424e874b0a2a 0xae42b3440395c2 0x127425983748ca7 0x19021bacae10e7a) (w 0x1a6c45b887b10b2 0x15f419c84ff0d26 0x129c1d784030e86 0x2b8439e83750e8a)) (q (w 0x145438f873b093a 0x24ec1b643758e96 0x14400c8327078e 0x1f5c1d280c107f2) (w 0x281c33388b710f6 0x158a201c3af08ca 0x1cfc1ba84a78a8a 0xdd6037873701ce)))) (q (q (q (w 0x2762320c2650b21 0xebc132859109b6 0x158c24e85670e7e 0xdd439b80e70a82) (w 0x139432046cb80de 0xcc427589c48dd3 0x1d1238fc3d11122 0x15042b386cb0dd2)) (q (w 0x1bc39b80e706ea 0xdd42a085670cae 0x1be037873701ce 0x168a073c25713c1) (w 0x195e23883758c5e 0x24fa365c4e70661 0xcc2374c32d0a9a 0xb5a39bc891149e))) (q (q (w 0x4cc35d4743819e 0x256428246bb82f2 0x1d2e480843e8e8b 0x139451a89530841) (w 0x24fe071817a9277 0x23da4d0c2630b2d 0x119a0f5c1eb008e 0x8ac2d546ab8d56)) (q (w 0x147413d49e98452 0x281e07c817a8a3b 0x24e2509c1830631 0x127424c4a17870e) (w 0x29d615a8318949f 0x1032541c149137d 0x110a547c3d7020a 0x14ba557c3d9028e))))) (q (q (q (q (w 0x30c2ce4ab587a2 0x254c1984abd8b46 0xb724a9c4e5146a 0x18e43514ae184b6) (w 0x27964f2846a95c7 0x141a574c4eb1241 0xee44ab8aeb92b2 0x2bce29c886c95e3)) (q (w 0x25f257ac54f0acd 0x15242c94af781d6 0x2bee2a4859095f3 0x143257ec0d707b5) (w 0x2bfe275858f0ac2 0x255a580c217062d 0x11aa581c3b90e8a 0x11cc2984b0595d6))) (q (q (w 0x2c262378484960f 0x28121c5c38b00ed 0x3440064a0588e6 0x76c26a4b0b805e) (w 0x2c3e0eb82d8961b 0x270a588c1cb03f9 0x113c43349c3889e 0xa8c3af4b1385da)) (q (w 0x2c5e3398468962b 0x136258cc1d905b9 0x15bc3a64b1b88e6 0x2a761518a9c963b) (w 0x16a258fc7ef03f9 0x168a590c1370272 0x852591c219043e 0xeec4624b25899e)))) (q (q (q (w 0x86410f8194918b 0x2ca612f82dc964f 0x14ba595c14505b1 0x84a596c3f107d2) (w 0x76416c4b2f8126 0x2cce2398b2c9663 0x10ea59ac25f0b25 0x232259bc43f01aa)) (q (w 0x94416a48c981da 0x2cee45c83a29673 0x29d2538cae314e1 0x96c16b4ae385fa) (w 0x2cfe17e8318967b 0x21f6112849f10f9 0x19ac2bb87f91021 0x119624f846513b2))) (q (q (w 0xcc22bbc4ed14d5 0x2ccc55f89d986ca 0x2a52535c47309ea 0x280a5a0c00d1082) (w 0x34c16a4a0384a2 0x199c2334b4385b2 0x91c2b7853e968b 0x1eaa304c6090d46)) (q (w 0x15bc2b6876904ae 0x225420d86f48d47 0x224421e4b47852a 0x2d2e0cb81fe9693) (w 0x136c2824b4d910e 0x12740cb881e969f 0x7fa5a8c4930936 0xe141e046038c06)))))) (q (q (q (q (q (w 0xcc41f7843c96a7 0x10341ac834a96ab 0xf4c29a434b8822 0x2d661e989e696af) (w 0x2d525adc1e311ed 0x6b41464b5592e2 0xb9416b876696bb 0x6cc24d4b5f85be)) (q (w 0x2d8e171830c96c3 0x13625a3cb470ea9 0x116c3874b6583be 0xcc25b4c2e316cf) (w 0x89c3674b6b867e 0x289e1128a2696db 0x103a3f7c7ef03f5 0x9e25b7c36506b6))) (q (q (w 0x25ba5b8c62310d6 0xe4426b496f8992 0x126a5b9c36f087e 0x2d525bac02b005a) (w 0x2d56208840d067e 0x10fa19fc33f081d 0x2dde50883db07d6 0x2de60e681d111ed)) (q (w 0x1e9a5bdc3eb07b5 0xf445a44b7d833e 0x28dc5a44b7f8662 0x125251bc32d08a6) (w 0xea44c64b81895a 0x1b2e47486ca931b 0x276612e89d90ac9 0x1592255c4e90955)))) (q (q (q (w 0x12ac4ec4b8384ba 0x26b459685410a62 0x1362255c5410a62 0xe925c2c4d30712) (w 0xecc2834b878672 0x2e2e1b284b69713 0x1d52405c3af1015 0x2cec2354b7d96fa)) (q (w 0x89446c4b3b875e 0x2e3e07c8968971b 0x2e0a5c8c0f907f5 0x1c5a5c1c5311716) (w 0x1c425c9c76f026a 0x2e4c4058769026a 0x2e5e2b787ae972b 0x2e3c4614b998ed2))) (q (q (w 0x12745ca8b991016 0x1d6c4058754971f 0x944130816f171e 0x136c1ca849d04be) (w 0x109c5368577157e 0x13d42008433086a 0xf0c255847f1552 0x10065c185310a5e)) (q (w 0x1004277866113b1 0x25f2200c531165a 0x10044d6457781f2 0xf4c29744018a62) (w 0x27661d783a2935b 0x2afe3dd8339074d 0x2e0e5c284ed09a5 0x1f741fc851f0905))))) (q (q (q (q (w 0x85228fc33910f6 0x17d25c7c4f703b6 0x8bc3c14b958b4e 0x17c51d4b9b8dbe) (w 0x2d0c51dc211041a 0x51c51d4b9d85b2 0x2e861348530973f 0x8325d1c4f7173d)) (q (w 0x1aac2ae4ba589e6 0x2e9e27083488d57 0x1de25d4c4730935 0x12525d5c77f0672) (w 0x99416a4bad88e6 0x2ec6199849a975f 0x2eba5d9c8b908d5 0x22dc1d14baf84ba))) (q (q (w 0x2ede272850e976b 0x11aa5dcc3d70695 0x13d424c4bbb8762 0x2efe2a08590977b) (w 0xc625e0c3390eb1 0x13dc3464bc385e2 0xbc45d783188d1b 0x2f1e0ec84d8978b)) (q (w 0x4225e4c3d90a65 0x84a5e5c40d13aa 0xc225e6cb75035e 0xbc109430996e2) (w 0x206c2cc8b718052 0x16525e7c28d0512 0x2e2c2b34bd19122 0x10fa5eac56517a7)))) (q (q (q (w 0xb5a5ebc3730286 0x98c136899100ca 0x2f6e24f850097b3 0x22241cf4bdd844a) (w 0xbec5954bdf87f2 0x2f8e17a831697c3 0x23ac18689250a09 0x11ac339866d0c5a)) (q (w 0x249e2788926924b 0x2f9625684f10a1d 0x52a5f3c45b030d 0x153c55d4be980ce) (w 0x2fae44885929577 0x166a5f6c4e50b21 0xef41984bef8856 0x1fc610b87f097e3))) (q (q (w 0x164a5f9c1450879 0xd644024bf58606 0x118c5aa4bf786ca 0x218643081fe96ab) (w 0x2fe6298824d0801 0x16525fdc4730955 0xd8425d4bfd888a 0x2ffe131828886c3)) (q (w 0x3006205835b134d 0x166a601c0610419 0x118c2074c0589ee 0x300e6018212980f) (w 0x164604c39500ed 0x1660b581710b2a 0x15a42b283f10d95 0xb640eb881a82e3))))))) (q (q (q (q (q (q (w 0x13e42cd46cb85ae 0x3036222843c9817 0x303e15d82f30631 0x1352608c1d91321) (w 0x1d6a609c4e706de 0x15441984c15875e 0x305e06e812c8aa3 0x217260cc3af08d5)) (q (w 0xae460b485d85c6 0xcbc2114c1b9582 0x1741c54c1d8656 0xe2e23187ce80bb) (w 0x22b2330c4ef0cc1 0x60457147cf89ee 0x2b8e0c08c0e915b 0x182233ec5470cf9))) (q (q (w 0x13bc5db46098a36 0x2d1e1828b46976f 0x4360868009021d 0x2812087c4571395) (w 0x115c56949cb89ea 0xec404083a4940b 0xa452b4ad38672 0x1c004814a94af)) (q (w 0x233e27c88ce981f 0x276e402847313b5 0xc5a010c0210349 0xec43714c1f85fe) (w 0x308e1d886c69843 0x84a612c2a9062d 0x1e8a613c07b032e 0xce43e04c298ade)))) (q (q (q (w 0x13cc0d688e09857 0x125427084ba985b 0x30c619988cc985f 0x30ce3e0849f0f99) (w 0x134461ac06903bd 0x29b261cc4d3186f 0x14c261ac8b3186a 0x9b42b24c3b891e)) (q (w 0x30fe1d986d6987b 0x31063de849f0f91 0x2e725d3cba70935 0x116c2c94c4383b2) (w 0x311e0668108988b 0x2e82624c0cd05ad 0x72c16a4c4b84ae 0x313e1d986de989b))) (q (q (w 0x2caa30fc5e30c3d 0x13dc5ce4b2b83b2 0xf4c4ea4c5183b2 0x4cc09885a898a7) (w 0x3a607485a898ab 0xffa62bc145087d 0x52416e4c59908a 0x3176418800c98b7)) (q (w 0x317e27982330421 0x852630c24905b9 0x28c426b4c638126 0x33416e4a3189aa) (w 0x160c017828a98cb 0x9241454c6784ae 0x1042635c02f18d3 0xd6449c4c6d88c6))))) (q (q (q (q (w 0x109249cc40d0822 0xee44074c6f86b2 0x15341f7856698e3 0x31ce0d582148a9b) (w 0x136263ac24918b5 0x4141454c7789ee 0x31ee0d6828898f3 0xe92606c3c31819)) (q (w 0xce40604c7d8752 0xa74077881e8183 0x31fe121827a903f 0x24ca1a4c4630691) (w 0x2f32034c06500d2 0x9941454bcd8b32 0x144c27583c09903 0x1fac0ff4c838a1e))) (q (q (w 0x321612582888fd7 0x15ac5608be70b25 0xc642c884eb0a16 0xbfc2a78317046a) (w 0x321e2a0856489d7 0x2a62644c3bb0661 0xbd416a4a9989e2 0x3236277890e9917)) (q (w 0x13aa647c2f50b21 0x3ac37944eb856e 0x67c4834c9181f2 0x1bb40768766920f) (w 0x1bac07687529927 0x3ac37c4c919922 0x229c0fe4c95833e 0x325e0cf88de914f)))) (q (q (q (w 0x32663af819f0f7d 0xf4c4b889390879 0xd941c54c9b88c6 0xd7c1c5435b86b6) (w 0x122c600435f86ae 0xcc450b86ad0716 0x10f44b8893306b6 0x2052245c3d308c6)) (q (w 0xc32356ca1f011e 0x32763bd86d70446 0xce464fc08f074d 0x328e07c827c9943) (w 0x7fc0fd804f16b5 0x329e09a8ae6994b 0x27ca654c25114e5 0x1c444c08cab8fca))) (q (q (w 0xc32656c12f028a 0xa541854caf844a 0x2f4120827e9963 0x32d61ca84ec9967) (w 0x291265bc2b10511 0x15243d54a4581fa 0x32e62b785710f5e 0x31240064cbb8ed2)) (q (w 0xa2c017826d17b2 0x32f613182690512 0x23c46f4cbf9976 0x330e2b687aa9983) (w 0x153c2a28cc58f5e 0x72c16a8cba998f 0x5ec2ec85ff03fa 0x118c3cb80f9011e)))))) (q (q (q (q (q (w 0x32fc3aa873f04c6 0x9b41348317042e 0x332623187969977 0x1ebc2318cad0f2d) (w 0xb5c3bd87550a92 0x32e43b4826304da 0x32b665f8cbb112a 0x2a040478b8d0f51)) (q (w 0x1cfc2b687af0856 0x9b416b8cbb0ef6 0x225465687ab04c6 0x32e43b48cbb197e) (w 0x1f446c4b8d998e 0x3e43cb4cad8446 0x1d545c68cb988c6 0x182c3524b8d997e))) (q (q (w 0x1e8c622870e8c17 0x24bc3ea87808d4b 0x8e611c80b08fab 0x2ae218dc22f0635) (w 0x134426b810f09ee 0x24be12b853289af 0x13bc27282350a21 0x32fe22386389573)) (q (w 0x2f82663c2a30615 0xb8432b4ccb83b2 0x52400646578ae2 0x112c223863a999b) (w 0x32fe2258cbe999f 0xb5a668c1ad185d 0xa6c2d54cd3849e 0x335e04781fe99ab)))) (q (q (q (w 0x11a209ec13d0019 0x18a447585050afa 0x335a66cc62b10b2 0x77444f4cdb833e) (w 0x6a400081d4913f 0x337607f81268003 0x127c4fb80210909 0x138e1c084e28043)) (q (w 0x1a0a66fc1db0421 0x168c2f580211512 0x338611582250452 0x7f246ec09111b9) (w 0x113c3874ce3811e 0x339e047817899cb 0x1592674c1390b39 0x15bc3b34ceb895a))) (q (q (w 0x33be09a870e99db 0x9fa5c4c22d1711 0x1ec1094cf1832e 0x33d6279859a99e7) (w 0x324414a886f1961 0x1672437c7530de6 0x1af41984cf781ea 0x26141dd83bd1582)) (q (w 0x26162a48c448d7b 0x2ff267cc3030f45 0x2164282846909b6 0x2ff6314862b11d6) (w 0x2efc2c983911581 0x261267dc5410ace 0x33f667687a319f2 0x1e5a47cc53711f1))))) (q (q (q (q (w 0xc0c4c24cff8772 0x2c1e583879a930b 0x23ac1d784ff093e 0x1e84446830b0c52) (w 0x216460c44ff8ef2 0x1e5c681c62b1a03 0x26c42e4d05861a 0xc3431285cf02ba)) (q (w 0x1114540409b85c6 0x1f8c0bc809b1a0f 0xb8c3cb830d0c46 0x1b5410b8767026a) (w 0xb8c682409b8466 0x1c3c10b809b0f3a 0x33b43d1877919fa 0x15245f6409b8ece))) (q (q (w 0x342653388909a0b 0x159c1b28473096d 0x13fc45882b9190e 0x33b43d1858f09b6) (w 0x1de43b3870f05c6 0x15243d144ff8f3a 0xebc42e48b199da 0x5e4023815c9a17)) (q (w 0x3d42ee85d10b3a 0x11a43e9867301e2 0x8ac11485a3075e 0x1c9c3cc87891a16) (w 0x11e3a9813505c6 0x2a02685c4270a65 0x1e8c27984e51a12 0x11140234d0999da)))) (q (q (q (w 0x34243ce88b109fe 0x1d9c38787790f2e 0x13fe3f18178808f 0x11e04d8cfd008d) (w 0x26e3f182c702ed 0x5dc2eb82bf1289 0x32c24a2c2c31163 0x342657387e30c46)) (q (w 0x33f438782e3026a 0x1d4c3b380470de6 0xc0c57c40478ef2 0x343604d862299fb) (w 0x32444a2886f1962 0x21be3a986f3052a 0x2f92687c5710f3d 0x343c3b34d1189ca))) (q (q (w 0x2be268ac0471a27 0x343c57cc7a319f2 0x56c1f280d899f3 0x17d40e981e502ba) (w 0x13c2ce85a70b7e 0x26640bc80f101ea 0x33e438781350596 0x18943f186190b9e)) (q (w 0x1c9c3c4830d0c46 0x44c3bc81f50ea6 0x2be2027c23f042e 0x83a06ccd1319da) (w 0x1ec0cb81cb09ee 0x18640bc88430596 0xc2c31187e310d6 0x1de43a987a1111a)))))))) (q (q (q (q (q (q (q (w 0x150459a415b826a 0x3643878d0f02b6 0x3454027823f0f46 0x2462027c76719da) (w 0x1e8c68a804f05be 0x11c3cf404f99da 0x1d4c3b3823f0486 0x13c4378778808f)) (q (w 0x3d45ca404f8ece 0x12c4cc81d301e2 0x173c165815d03ca 0x188c31287e30c32) (w 0x115c560404b826a 0x343c2a0856701b3 0x1de41858291111a 0x1e2422d870f0096))) (q (q (w 0x11140fa87530e4e 0x245a025c77916d2 0xa5422d870f05c6 0x13c02586f31922) (w 0x1e8c3a98767008e 0x244a023c77919da 0x15042c9404b8a6e 0x56e09a8a24809f)) (q (w 0x2d9a0e9c3af1019 0x119c33985dd194e 0x1e5c22287530de6 0x164c2a48d0e83cb) (w 0x33b43d1804705fe 0x17740ad420f8ece 0x11a445686730e1e 0x1e5c1dc844503ca)))) (q (q (q (w 0x8bc36a82310f3a 0x173e15a83168b7f 0x83c2df81e505fe 0x1d9c67687a3008e) (w 0x321c1b28890808f 0x13c40b841e5913a 0x1e6c3ce88c317ca 0x16fe6148766841f)) (q (w 0x144447483910661 0x30d42858a988beb 0x9dc0bd461988e6 0xa6c0cc82788c4b) (w 0x11c40e1848490df 0x16a42ce867b0b46 0x7ec10080830112 0x4dc67448e9833e))) (q (q (w 0x2d9e0788cf695f3 0xc625b4c4710909 0x11c42444c29856e 0x23a410c81fa994f) (w 0x1f744218241058a 0x15c4311880910d6 0x1e84446819f0616 0x1de439387990f12)) (q (w 0x23c42448e98ea6 0xb1c16280470e7a 0x1cf43a9819f1093 0x27c2674c767008e) (w 0x1e742728bb70966 0x27c2676c217044a 0x33de20f8ac109d2 0xa4414a889d0de6))))) (q (q (q (q (w 0x1e7c6748ced0612 0x1d9c0cf88e90ae2 0x16fc023873d0ea6 0x21243b343098ef2) (w 0x188c43587531086 0x1de444687a10616 0xcc42a38ab49093 0x2124474c19709c2)) (q (w 0x1e7c27a8473133a 0x1e6c2df87670ae2 0x2fec3cf48498612 0xc243cd88490ae2) (w 0x14fa184c5bf0ece 0x24f4421484987c6 0x210a49ec19f17ba 0x11cc27081970c1e))) (q (q (w 0x89449e879b09ea 0x1394274879d0662 0x164c2ca854709b6 0xafc160879f08b6) (w 0x1cf43a987a10ae2 0x1c3c16f85bf008e 0x1de43b3830905c6 0x1a942a0879e8c1f)) (q (w 0xb7c171860f0ae2 0x15d43b387790612 0x25e449343098b7e 0x14043ce460f89e2) (w 0x299c33e8c888d4b 0x139427788438a22 0x87410d879d0daa 0x13bc470493d842e)))) (q (q (q (w 0x2524110879d09ca 0x6410b893d010e 0x1e643c4820103f6 0x2ad60cf847f0e4e) (w 0x121c238801f0d81 0xbfc682401f890a 0x9f2360c49f0f3a 0x17f42cf819f156a)) (q (w 0x1a663cf87a10d32 0x21c49e80891291 0x1e643c4820103f6 0x25263d0829b0e4e) (w 0xcf42d3808702f9 0x121424384710cf2 0x17f430089350b62 0x67c39387891292))) (q (q (w 0x1a6413a82c70482 0x15c43cf86c1058a 0x11c39e85bf0612 0xcf63a987a10ece) (w 0x67c2cfc59f04f1 0x1b04023873d0ea6 0x1e843b385710f3e 0x19e619e85bf0612)) (q (w 0x16cc13f81730595 0x11c424286850c2a 0x7ec49e8cd50cf6 0x1e7c39387990402) (w 0x4e400f4699833e 0x24d4165827f1966 0x17ec2fe861b0b5a 0x67c39387890d32)))))) (q (q (q (q (q (w 0x1a6610b81fe803f 0x1a1430a8b6704fd 0x168c33d8471090a 0x7c0e881cd19aa) (w 0x1b0419e86790536 0x1c9c3cc8789033e 0x16fc023873d0ea6 0x15c43cf87a10612)) (q (w 0x8fc539401f8ece 0x1e7c2df879b08e6 0x1cf219ec7670ae2 0x2d9c2d14679811e) (w 0x276432785dd02fa 0x243c1b5879d0442 0x72c0e882c91636 0x1e240ff8201127a))) (q (q (w 0x13d43cb87270f32 0x7462b8879f08e6 0x5b426d806d03e5 0x116c0c0893d0b2a) (w 0x2be438785a30602 0x1e24165812f026a 0x3c45bc87270f32 0x21bc13f80f51922)) (q (w 0x17f4404861b0b5a 0x1e2419e81d10bf6 0x1cf43a987270f32 0xc2433c87a10b7e) (w 0x15c43cf801f0f36 0x267447480470ece 0x7c3cd84f508e6 0x16fc3b385710f3e)))) (q (q (q (w 0x1b62588bea803f 0x20c2d3416d85fe 0x1a4c4db41d18112 0x12144f887dd09b6) (w 0x2274643849d06ca 0x11bc3cd819f056e 0x15c43cf84ab17f6 0x1d9c00f84eb0f3a)) (q (w 0x16fc023873d0ea6 0x7ea00fc3090f2e 0x2da20e6c1e9039a 0x164a0f9c5150d82) (w 0xcf644883310a8e 0x116c3498a590d49 0xb9c0e6870f1012 0x73616f81e903e2))) (q (q (w 0x21c07880190b4d 0x221c30a820104fe 0x65433d81f30d0a 0x7342cf829b19aa) (w 0x1e643c4819f0d82 0x663cf87530e4e 0x212c0cb84e10679 0x13d4239899d0cf2)) (q (w 0x11c39e80190f36 0xafc16f83090b7e 0x15c43cf801f0582 0x79402740198ece) (w 0x1e7c00c87a1056e 0xc2400f82df0ae2 0x144200cc5bf0ece 0x11e272801f89de))))) (q (q (q (q (w 0x7f20e6c3ef0be9 0xeec5f841e59072 0x20245a5828c83e7 0xc3442a862301c6) (w 0xc2612689e085cf 0xa246018b711035 0x342a19ec1ad16ba 0x19022cfc24d0a92)) (q (w 0x17ee27285f584d2 0x271c540859f1a1d 0x2f3a320c0190ece 0x116c2ca46a59806) (w 0x1906320879c8d83 0x16fa425ca6717a1 0xab400c46418c82 0x23a62398d0e90df))) (q (q (w 0x8249ec0fb0019 0xb842ef86570bda 0x18b4187830d0542 0x20fc28387dd0d3a) (w 0x1d9c3938799075e 0x8624f801904e6 0x338423889e90cf5 0x1e6c0108571075e)) (q (w 0x9cc3b387270f32 0x3342010c7a10032 0x1e5c3b3802111d2 0x1de427d80190e7a) (w 0xd9452e40218c82 0x17b644e8c87009e 0x21bc27d854f17a9 0x153c12f806c8caf)))) (q (q (q (w 0x21bc32b8c7b159e 0xd942b3406d8032 0x2b3c2a78bd28caf 0x1904036802090df) (w 0x164a010c5bf0e7a 0x2164134826513a2 0x17ec3ce88370c56 0x4a2036c7970522)) (q (w 0x266444880e30082 0x1c3c37986230fc6 0xc0c1358a9d061a 0x1d9c2a4859105be) (w 0x30dc4874129888a 0x8dc10b812908ea 0x7d43cb8a8111c2 0x13943bc806d0f42))) (q (q (w 0x1b601085bf1276 0x11cc094c24d14e5 0x23a61de89268c83 0x343c4a4c4e51869) (w 0x840fa876700da 0x11142c9406d8b7e 0x2164186846905be 0x141c34e869b0c5a)) (q (w 0x1a6e1128549075e 0x1e7a243c197090d 0x127c3b385710d36 0x1de43cb85bf0042) (w 0x1b43ce87a10f36 0x343c320801880db 0x1b62df876700da 0x144a34dc07d0da9))))))) (q (q (q (q (q (q (w 0xcc21dec4af077a 0x11144334a5d8cfa 0x13945df89c505be 0x1cda55ac7671a1e) (w 0x11c53386d50776 0x139455a82170446 0x136c4e247378f2e 0x12744338501088a)) (q (w 0x1e7c1568ab5990e 0x23ac3ce80190ae2 0x1d9c16f830d0c52 0x1cdc3ce82250f2e) (w 0x1b43bc85bf0042 0x23ac55a879e9697 0x2ad618686290ae2 0x1c3c5b4c5ed1a1d))) (q (q (w 0x1d9c1568ab505c6 0x1e7411280190f2e 0x16fc0368b4b0e6e 0x15a2010c0210ef2) (w 0x1b615984b1083e 0x18b418682c119c5 0x20fc28388090d3a 0x13d43cd87a1093e)) (q (w 0xebc27b873d044a 0x2ad239bc4ef0f3a 0x2ad600c8767055a 0x1c3c187829116d1) (w 0x2ad416f82e317fa 0x1e7411283af0e6e 0x1d9c27b84ef0e7a 0x842df87790f2e)))) (q (q (q (w 0x97c13282888043 0x2a5612c8a948e6f 0x2ad60cb80e30519 0x5c42874b4b82f6) (w 0x1e1c11187da82e3 0x2da614b830a8a1f 0x219a5b8c7870ec2 0xa5c3834b798446)) (q (w 0x19de33b8246979f 0x21b25e9c07f140d 0x7641084bdd8af2 0x76417b82d897d7) (w 0x30d624e86a697e3 0x281c3f186671775 0x32ce0a28bf0986f 0x62a604cc0902dd))) (q (q (w 0x88c4854cd19966 0xc3441681fc9217 0x19cc3168887105b 0x88c03e83b108d6) (w 0x23c61b4cd58e9e 0x33840a28cd499c3 0x62c668806f19ab 0x205640a846a99a3)) (q (w 0x5ec674c0e318d1 0x72c0cb81f899db 0x4bc07182d9051a 0xc340bc817b05be) (w 0x33e631688870bba 0x11ac33985dd19d9 0x1a92676c3b100fe 0x30842354d058356))))) (q (q (q (q (w 0x343e03d88549a17 0x334268ac56d0f05 0x16142334ced99da 0x199c2c2c55d0616) (w 0x175c3f187f90c46 0x188c35485849a2f 0x1616309886b10b2 0x309e5038c271945)) (q (w 0xb7c3038af3048d 0x8fc06182d7000a 0x9ec097804d0036 0x3e450389f31946) (w 0x1b3414b8d170b0a 0x1b8c36486d3057a 0xbdc16b4d198da2 0x34760a28adc9a37))) (q (q (w 0x33b43708d190316 0x32ce659806e99db 0x188c47887e314a5 0x347e1488217061e) (w 0x33466688d190dc1 0x3342630c14518c1 0xc2a668cced0556 0x188c4f9846702aa)) (q (w 0x184c43585b110b2 0x34662b6875c99db 0x7aa690c2511631 0x5dc0ae80f701e6) (w 0x1d74690812f02f2 0x19cc2ee85d10ada 0x113c1768b1308ce 0x1d5c39087510e0e)))) (q (q (q (w 0x1d720aec2970542 0x1c1c1768d2115e6 0x17460cb868c83d7 0x7ac5038ca300f6) (w 0x1c1c52985851a2e 0x5760ae8d171386 0x13f410b85130f8d 0x188c2af830f093a)) (q (w 0x175c3f183a90ff2 0x11aa0f5c1771366 0x216450383fd0736 0x188c31587e310f6) (w 0x4bc16b82df16e2 0x33b413d823f03d6 0x1d8438e829701f2 0x1ec5f5415d82ba))) (q (q (w 0x85c33985dd140e 0x113c3af8b1308ce 0x5fc0ae871b0f9a 0x27ac3c14a5399a2) (w 0xff41e18bab0ada 0x119c333887b1722 0x1c2c3a7844f01f2 0x169a579c3f70f0e)) (q (w 0x5e407b80f30266 0x17740478beb82f6 0x87c10c8673032a 0x1c1c2278b1308ce) (w 0x34863ab87210ea2 0x17262d085c90275 0x1c0c0ce80830186 0x9ec0bd81770e1a)))))) (q (q (q (q (q (w 0x345c2c289c31946 0x3486690829701f2 0x2c9c691c08f11b1 0x4cc098819d0b4e) (w 0x3e467681eb1946 0x1d84399871d052e 0xaf469087950f72 0x27cc09881d0833b)) (q (w 0x19cc59385dd140e 0x33b62278b1308ce 0x1d7a692c08f140d 0x1cc43e6871b19da) (w 0x1bc0ce87930f6e 0x33440bf8af314a6 0x340eb8c7494a7 0x22a645482dc98eb))) (q (q (w 0x31d641888e718e9 0x5ec693c8390401 0x65c07181cb1a53 0x34ae144828b05ba) (w 0xb7407f81dd0019 0x34b647382490516 0x34be0a48c670019 0xcd44e083ad1175)) (q (w 0x23c1248d2a9177 0x11d426c4d3180de 0xa2c14682d10362 0x10dc0068c6701fe) (w 0x34b64738d2d0292 0x1f22695c08f1a55 0x34b45294d338ada 0x1c1468f8c2694a7)))) (q (q (q (w 0x161415e8d210e0e 0xaac14889c31a2e 0x16141558af28b0b 0x7ac09788f08b0b) (w 0x7ae3c3829101f2 0x16140f582ab0ec1 0x1f344e1871a83d7 0x294c14881eb0f0a)) (q (w 0x15da0f5ccd102fe 0x1f8c5e9458580fe 0xb5c16f830b0c46 0x22540a28585047e) (w 0x346a2c2c77b0eaa 0x1ebc2c281450d46 0x16160c581eb0dae 0x14303856d048d))) (q (q (w 0x9ec026801b0262 0x21ac50389f31946 0x3e44c086230fc6 0x1ca415e8755112a) (w 0x1ebc3bd87110f16 0x3fc69588aa800b 0x1a8c47382dd0516 0x3332382c2ab0f5e)) (q (w 0x1a8c473828b01fe 0x1c1638282ab0f5e 0x7ac2c2817f000a 0x4ec2e6865483d7) (w 0x1b32062c0c50796 0xc8c1ff45858762 0x84c03745cd863e 0x85c03d819703ee))))) (q (q (q (q (w 0x644061867683ef 0x22ae1ed84408cef 0x5bc2b3805d083a 0x3741288263049e) (w 0x764037405d85ee 0xfdc02e4a53811e 0x5140f5817f1a36 0x3e443f89f280bb)) (q (w 0x7ac15c805c984f 0xbbe30f82ee80bb 0x1f0a30fc07d10a9 0x28c426d84e71016) (w 0x159424e8ac10ada 0xce44824cd18ace 0x33464c88cd09a37 0x1ed40ec8ced00dd))) (q (q (w 0x1c643ae87910e5e 0x10d43a08cd10ada 0x334602e81eb086e 0xff41d783391179) (w 0xebc45e4ced9366 0x318c03789b3033e 0x9fc13181970aca 0x1d84097823f05a2)) (q (w 0x33b667685649a3f 0x85c3e388bd02e1 0x8040fe8225033e 0x72c0ec806f011e) (w 0x21d42ff8ced1322 0x3e44f985d70bb2 0x4bc0f58cd10ec2 0x1a7a668c1eb0572)))) (q (q (w 0x277269ac7410786 0x119c433867303ee 0xc1c4a141f7847e 0x5ec4be89438bb2) (w 0x72c0ec806f011e 0x27ca4eec2df05b2 0x7644b14d3792d6 0x23c69dc06f1a73)) (w 0x69ec96b140e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,623996740285039763058804392023),(12,117660227911766),(15,132506990543024),(16,117660630597718),(35,139104395854000),(37,139104395952245),(39,1139547611231649980),(44,76472675504782428916056208),(46,41875509632898274619781215010264653911),(52,133605092581515),(54,1121523314298642585),(55,1425454),(77,227053110976534),(85,6494024117452704669832),(96,6937411062853300199169060640407586),(98,34457485285851971472023562),(108,1139547609755230361),(115,8966153550553824026798),(116,123615100178949695544115210),(134,117659959230615),(135,139103389196475),(148,139104530219191),(158,842259452384067718),(173,157234122432529),(174,343044174283866260906695801691444842520641),(182,9335174031760305217729),(184,9187564047075007463600),(186,463918592119980049),(202,1819509227992186914),(206,41875509543755105667484650168803401775),(210,10846928735012546469894),(211,10847144907794660253702),(212,10847144912192706764806),(222,7302553858654636807934968194465862),(230,8892402621749917253808),(232,14942159963120948363279),(233,544997684231807032),(234,1342104577746755594),(242,1292559484488859662),(245,5111781310319020875172311242842199),(246,103366643654795),(249,132505379938449),(251,4827656697523007346369144555749391),(263,75263528306233309789995094),(284,594274090083935931278956806284),(290,34458075451054093767082002),(291,1378164162030886930),(339,297135834677153674679864803352),(371,55617339503370884081901582),(373,123617277192009961460531234),(375,307039355139028683867243692060),(388,1094501165637755054),(397,869298093920878737),(404,14794739153262386675778),(411,1139547611231625431),(414,8781690611767021273263),(415,8523395679932774949014),(420,122608969900166),(421,8486502191235264069766),(429,133606300901577),(430,14905428604010761609222),(431,133605092892873),(432,136355549880529),(438,181424519471114),(442,1598832846251032610),(449,1540295401709166614),(453,133605160050886),(462,999917328870719511),(478,8892402627246401388689),(485,1522279351851835410),(512,1121530463943147702),(513,282284484690553545250010841122),(521,136903762043084),(522,119311441690777),(562,37783396483986388673069136),(566,8929224051753341321418),(568,23757471843),(571,4316799350066922192914),(579,1612380482799722566),(581,133606300901530),(595,136905507012824),(596,13282160193960348811304),(597,139104933011682),(604,1139516821147566234),(619,9335115475067665465499),(622,235851754471504),(623,122060556353741),(624,1071983720075436198),(625,307042076661126502511570075692),(629,139104932995265),(639,27716173838),(647,91283197404676953634848785),(651,9298240007917234913482),(654,93696068076206599713513494),(655,1860049875002777687),(659,122060555894859),(669,1693419988063002680),(670,869297544366366874),(671,1675407238955417684),(678,1139547609755197624),(680,136905641001160),(697,224308694499386),(699,391843957598208014),(705,1094477526137757862),(706,819734303528853558),(709,24763965520),(718,14351864145614343323654),(719,1139544311354597559),(720,14647012050793696149510),(721,1747451633954258978),(722,282280554242609088729612304402),(723,14942159955973048975366),(724,15089733908562725388294),(725,1842027226129039394),(726,3449143),(727,3023169),(728,3514655),(729,3547451),(730,11179569179659203969038),(732,3350793),(733,3481873),(734,3514641),(735,138552827920470),(736,3449113),(737,3514649),(738,3547417),(739,3186971),(740,163425615864559321056148537350),(741,508966138500882524),(742,188022327369750),(743,106115489988761),(744,102816082411559),(745,3023135),(749,1121530462063755417),(750,3547423),(751,1769969632091111458),(752,1787984030600593442),(753,1805998429110075426),(754,14499591248083033849922),(755,217711624732730),(756,8228094636420488282251),(757,3186983),(758,9335174031207529119901),(760,3186987),(762,16980476089),(763,219910647988282),(764,157233853964302),(765,16980517049),(767,3481903),(769,34155991687194967395319822),(770,3186995),(772,1819518576525467666),(773,3055923),(774,2892087),(775,1085497268072161446),(778,3547447),(780,73451135912666031086510254),(781,3416379),(782,1693419988129865753),(783,2398346971951317303313),(784,1544791853705740358),(786,1288060833200660494),(790,3547457),(791,3187043),(792,2028448957264014187361744988487686),(793,222109671243834),(794,307039356319737415769300418588),(795,3285347),(796,14942313105852063088706),(797,15052993570294320398402),(798,3187019),(800,139104530260151),(802,3318109),(803,1085498367918546993),(805,43985431379982),(806,3514703),(808,3187027),(809,136905573990553),(811,1121530463271854264),(812,130855441088611),(814,999914580024598730),(816,16175087821),(817,139100771729562),(818,1441187618846343197),(820,1139543212379734217),(823,8892402629995448893585),(824,8892402621749313249456),(826,1035943925054292115),(827,34456821090471478885957638),(828,117659421818895),(830,139104530301141),(831,2941263),(832,9150670557827942711496),(838,102816082608270),(839,133605092442251),(840,4464634531228745654297),(842,3088753),(843,113650834099513976659910712),(844,1360184397399375886),(845,963849490866233359),(847,436899747228958742),(849,100617327452256),(850,71939314343690258917744806),(851,157788039610424),(853,544999333096554552),(854,508960090381213718),(858,133605831123122),(859,40686628061198),(860,16175128798),(861,123623216985055448724119566),(862,616567590700032063271412637841),(863,1914091971287842864),(864,139104060145821),(865,12322934004627232448586),(869,6936818041062713122950),(884,9335174029561080512725),(898,1135009922716737632),(911,9335174031211086110920),(923,12685074598),(928,136905506832571),(929,846779544618852499),(930,1589832798117167152),(933,999910181373714586),(999,129755929600175),(1000,783705507583754289),(1001,436899746758737942),(1002,8855301942176215605295),(1003,1504264404458881094),(1004,14832836817),(1005,1360113478899417105),(1006,3383655),(1007,2941249),(1008,1445712111812001830),(1009,3383583),(1010,2629919),(1011,21542158358),(1012,8523265060698026549423),(1013,1616818657659502606),(1014,1117019159009239136),(1015,1445681871819456550),(1016,238056146214968),(1017,2941215),(1018,157784281120816),(1019,102816283074587),(1020,3449209),(1021,176479737282616),(1022,1445722008624889912),(1023,4464634540573453647920),(1024,1117012018828288152),(1025,157788039708728),(1026,133606233923782),(1027,8781690611216795689130),(1028,3383599),(1029,62129655578721),(1030,4464621029226963402808),(1031,544999333096456248),(1032,1693419988130340967),(1033,2892063),(1034,53331682836494),(1035,7084297404314104045593),(1036,1585335794821365789),(1037,98416425255046),(1038,3481959),(1039,4464580488031405129753),(1040,100617260548153),(1041,119311240405195),(1042,3023183),(1043,133605830926514),(1044,29058351118),(1045,37480722248663320230166562),(1046,792372905941800154085466693646),(1047,15237857384421594095630),(1048,828762948495417479),(1049,9335137990867450216649),(1050,1094478076094898346),(1051,1441214007528063023),(1052,2482463),(1053,8855139778499468304443),(1054,8191322754810400415879),(1055,27649646672),(1056,1094477525801844870),(1057,76473524293743486061379729),(1058,3514711),(1059,20334198798),(1060,1675407238955417693),(1061,9335137999664952344752),(1062,725165861937872960),(1063,139104396050640),(1064,1139547611231568050),(1065,1139543212849643722),(1066,292766964349321230),(1067,1121530463808848073),(1068,3514721),(1069,2892097),(1070,29319845686888028321480733),(1071,3481935),(1072,1508732266602610702),(1073,157786428899408),(1074,10537361542),(1075,436899745752383536),(1076,1445681871819423758),(1077,3383607),(1078,544999330948808760),(1079,9335174029561080250551),(1080,1544765462205054998),(1081,1292563883072208918),(1082,3449175),(1083,2810143),(1084,157785757630486),(1085,3383639),(1086,4464621029224815722543),(1087,1292563883072307222),(1088,8486326530506415587462),(1089,1292563332980850710),(1090,963870386218524806),(1091,3547439),(1092,2810191),(1093,64684615259433422706360334),(1094,9150548936445525671993),(1095,1040432131183337622),(1096,16980353224),(1097,2892119),(1098,1116998272918749241),(1099,74957828291419567651356696),(1100,963876435813646394),(1101,14315123807345938333762),(1102,1139547611231617208),(1103,12617998475),(1104,136905506881720),(1105,1139516821147631770),(1106,103366643826827),(1107,1589797059895312398),(1108,6899884020518647644294),(1109,73148129617964379319517330),(1110,12953297049),(1111,1085473625686343855),(1112,2250768520160596934678),(1113,133606502359210),(1114,2398346971951317434382),(1115,3383631),(1116,2892111),(1117,53332153016334),(1118,9298280537558256320614),(1119,1139547611231748312),(1120,2744607),(1121,9187528005075795230806),(1122,9335137999662871871633),(1123,72846562344924362912047160),(1124,47833453633550),(1125,14228742344),(1126,1044962120432017583),(1127,1040432130981970062),(1128,1134992872366907451),(1129,8486340029205837258813),(1130,8929061886975671803965),(1131,13208413754460270542886),(1132,292764765326065678),(1133,7563885732483294199948),(1134,8781492448984833335435),(1135,216198623187353614),(1136,9150670558927857172656),(1137,1035930179346415643),(1138,106115422937258),(1139,842274297670213779),(1140,1085497268072161425),(1141,3481969),(1142,1441187618644942865),(1143,103366643761203),(1144,12550873242),(1145,1400645325454360590),(1146,106115221577888),(1147,247607956756593337525648572422),(1148,1693488165703065656),(1149,226503757889584),(1150,2398346971951317467150),(1151,1116976274834137143),(1152,14832697501),(1153,102816351076506),(1154,13208332681418425950255),(1155,31435871654542306642878486),(1156,130857051480203),(1157,11806461178466844139537),(1158,1693419987928932408),(1159,1139543212849643690),(1160,1139532765609959624),(1161,139104597450972),(1162,1139532765609935048),(1163,2398346976349900914710),(1164,139102986404019),(1165,139102986403957),(1166,139100838338653),(1167,999920077649698963),(1168,16980476124),(1169,1103514963975757970),(1170,76472675166977817078931504),(1171,1085497268072218825),(1172,108208195993492474487914566),(1173,1139544860908855483),(1174,1080959577744744497),(1175,1099011913835569335),(1176,9150449786876590481433),(1177,133605092835482),(1178,3449191),(1179,999917328870465671),(1180,8191349782456284315798),(1181,1139547061341593814),(1182,824242854582894726),(1183,19194372110),(1184,122059885076619),(1185,86742825908830142032330766),(1186,274752016621166614),(1187,12953452704),(1188,9335147008513138966702),(1189,1094477526070509718),(1190,136905573728361),(1191,1094477526070542490),(1192,139104060407869),(1193,139104395927756),(1194,119311374540934),(1195,193521630584849),(1196,3023201),(1197,1094496769738989718),(1198,139103120760986),(1199,29058318350),(1200,999917328870744214),(1201,12550750362),(1202,1080982122229792827),(1203,8154384215269987958920),(1204,47834258948118),(1205,19261038684),(1206,8191300235709865795606),(1207,8818566106408933826770),(1208,122059885224090),(1209,157236001456153),(1210,1094498968359362743),(1211,101167351906451),(1212,1071983718934585510),(1213,134156727935186),(1214,252231819058135054),(1215,1139547611298758872),(1216,1441220604597829661),(1217,9187564047074940551344),(1218,16980533405),(1219,23019135056),(1220,436896997980028950),(1221,869298094524833945),(1222,1085498363892015185),(1223,931027632500577751654765961241),(1224,16443203754),(1225,19261038672),(1226,53331682869262),(1227,6509772817),(1228,157234122432534),(1229,47833453641753),(1230,139104194674893),(1231,1099011914909311159),(1232,1139540462862303411),(1233,130857051701387),(1234,106114684551321),(1235,8486502191785355919560),(1236,53331683262534),(1237,102815746965565),(1238,134156727894231),(1239,8191327264457543041159),(1240,47834258915342),(1241,53331682869270),(1242,1121530463943065810),(1243,1657386792527921249),(1244,47833453641750),(1245,47833453879322),(1246,61057026490673648194666635),(1247,1094477526070411403),(1248,23623114825),(1249,563003284097794077),(1250,1139547611231781084),(1251,1974494),(1252,869297544769020057),(1253,9150679567226287751366),(1254,103366643826845),(1255,136905506832567),(1256,23624130657),(1257,869295894964674705),(1258,999917878962176135),(1259,197368176230422),(1260,1504264404458881038),(1261,8966189604093008986312),(1262,56522963956926131034538006),(1263,1657386792527863856),(1264,1035929081647349934),(1265,134706483708114),(1266,544999333566357584),(1267,16309305554),(1268,15089945614032249954338),(1269,16309346514),(1270,62127373238289),(1271,508963389251969106),(1272,1139547611231781064),(1273,157236001693722),(1274,133604824416456),(1275,13208413754460270772294),(1276,62128916742166),(1277,436899746759131150),(1278,71939609680746622754275463),(1279,136905506963639),(1280,8781695141208057888968),(1281,136905506963643),(1282,1139543761531543739),(1283,157236001693710),(1284,436899746759131153),(1285,43985162944529),(1286,114905475268678),(1287,53331683229710),(1288,999914579554689163),(1289,869298094524833937),(1290,436896997980028953),(1291,121510599155912),(1292,1076485120411271378),(1293,1396163716999209010),(1294,1121502422705299632),(1295,193521630584924),(1296,102816283967515),(1297,544999330948808729),(1298,19193348113),(1299,11806425149669825175577),(1300,101167352135815),(1301,1139540462862344379),(1302,188030649032726),(1303,8523395679382683443335),(1304,133056746307754),(1305,238048629981240),(1306,139104395927753),(1307,1139532765811146906),(1308,999917878962077719),(1309,8781442908838840983698),(1310,12655605966224876904504),(1311,277330306866276256178097160226),(1312,133605428494551),(1313,86749319959964239933218841),(1314,118207768879242),(1315,8855306451275415290000),(1316,139104597278905),(1317,10552537530231257980983),(1318,122060556288027),(1319,1071983718196101225),(1320,122060555313227),(1321,12550758415),(1322,103366643630131),(1323,999917328870269063),(1324,139104395952316),(1325,113652309244507547402813512),(1326,1139544312226873544),(1327,8892402627248079315142),(1328,134702792401050),(1329,1085473625686147217),(1330,1085498367919333575),(1331,1085498367919333552),(1332,8892402627796627103889),(1333,1094501717608415436),(1334,133606502359242),(1335,1139544311555875029),(1336,62476231120297846563905718228315865154),(1337,139104530219186),(1338,106115489857689),(1339,183624683593798),(1340,7261830577983853547571568783458310),(1341,1012735900393173226457181380626),(1342,12619095225769386475590),(1343,1139543211641413819),(1344,16980517084),(1345,133603213631627),(1346,193522435891229),(1347,3579082717203458818077),(1348,28790497360),(1349,139101174431904),(1350,1085473625417711761),(1351,8966117537701804040339),(1352,62871706699349633019265160),(1353,139104597278907),(1354,133605830877331),(1355,139104597409985),(1356,8892375605650314936494),(1357,21542740060),(1358,4464548965583463874585),(1359,12282282134),(1360,1949911),(1361,1094492920508293259),(1362,1974487),(1363,9335119975917305544858),(1364,1892574),(1365,122060556165259),(1366,8892402614601480544361),(1367,1094496768799236243),(1368,120960373448843),(1369,16242204894),(1370,101167350997015),(1371,826968127563246703680042491922),(1372,1139543210836107409),(1373,139104932954299),(1374,2028404383865780406318698835558406),(1375,100954161410866409458188302),(1376,136903761952921),(1377,1121502421899804825),(1378,224305472954378),(1379,1892567),(1380,1139531666232508604),(1381,1441220604597854264),(1382,1139540462862344349),(1383,139104932921527),(1384,139104932823227),(1385,12322888965331752443921),(1386,842273746773524627),(1387,9187564043226112720977),(1388,136905506881719),(1389,103366643867802),(1390,102816619405466),(1391,139104395853929),(1392,1094477525197996179),(1393,1121502422637977753),(1394,139104597016685),(1395,157233853972505),(1396,139104395952333),(1397,1589832797848731696),(1398,1040432681274515591),(1399,1094478076094898330),(1400,508963939007463441),(1401,76169411005186843072979008),(1402,139104932790456),(1403,252231819058159630),(1404,14351864159359312551942),(1405,139104530301116),(1406,1089988771796639923),(1407,626472924403076050965243756749),(1408,106115490054193),(1409,508966138030718993),(1410,508963939007725616),(1411,9003105600339402604630),(1412,1612413468148555814),(1413,116009685147786),(1414,1071986467243679883),(1415,846779546028163211),(1416,1360181098931675150),(1417,563003284097728541),(1418,9150404751430072582169),(1419,237501021913168),(1420,102816284008602),(1421,1094505566838538410),(1422,102266796220470),(1423,1445681871819456526),(1424,15089733922307694616582),(1425,14315123796898765725730),(1426,8781672607813335302286),(1427,14905419607257471377442),(1428,103916399575194),(1429,103366643802269),(1430,133605831155925),(1431,8781442908838572466311),(1432,103366643802266),(1433,133606166700245),(1434,139104597278899),(1435,122060556288147),(1436,133603280773290),(1437,62128917135374),(1438,1094478076094660755),(1439,106115221422237),(1440,1094498966815457414),(1441,103366643761299),(1442,27649646684),(1443,8006855301971831169081),(1444,1139532765609918618),(1445,1288130660778958862),(1446,1950150451093954574),(1447,1657454962584191024),(1448,589329282504743856253971128342),(1449,114912589840528),(1450,1040449725516693654),(1451,133605831139506),(1452,16309305559),(1453,2028404386888058061867123749240838),(1454,1040432681274695830),(1455,64684099083895969310842941),(1456,71939609680754869359984774),(1457,1441187618846277661),(1458,8781668103664690380938),(1459,14351864157160289263626),(1460,1441218405574606903),(1461,1040449725651321031),(1462,6862837375892594237487),(1463,1049460773398061206),(1464,96723363592974675926261820),(1465,1017935575335125146),(1466,1071983720074961031),(1467,599230082293228958457462407307),(1468,3579082717203525918737),(1469,1089992620221554834),(1470,1035927976296177703),(1471,9335146998065966678170),(1472,9187564047074940698790),(1473,1135039063466459306),(1474,130857051988138),(1475,1504258906229702670),(1476,1657386792259166225),(1477,131957033582809),(1478,134705141104736),(1479,96218408665227),(1480,188022327492663),(1481,1080966175620202523),(1482,11031450212346624032774),(1483,16912220219),(1484,16912957536),(1485,8929021365024385925136),(1486,8781496958631842013354),(1487,8781492448984833540251),(1488,133605830893746),(1489,842269899086971035),(1490,1085464278964977830),(1491,8781690634858845749382),(1492,1094505566838505638),(1493,1035945574924869696),(1494,1094505566905884838),(1495,12550873258),(1496,1071983720075149383),(1497,22482264144),(1498,227054520451086),(1499,139104396050608),(1500,73450730043779953600913542),(1501,23623114769),(1502,127558852591782),(1503,1139547611231781052),(1504,1035927975692394550),(1505,106115422945440),(1506,106115422830752),(1507,1071980969685639343),(1508,134156727500947),(1509,67103352950441142543122578),(1510,8523413698176957669511),(1511,6715317470896962609180),(1512,139104060244156),(1513,157236001693713),(1514,1121530463741853880),(1515,122060555919499),(1516,16443203723),(1517,13577348635934797389872),(1518,4612231005113952993336),(1519,391858252927287366),(1520,139100771664029),(1521,1139516821147680944),(1522,1121528814205984944),(1523,1139532212565377168),(1524,914332989407846546),(1525,122414291165440819549413390),(1526,139104597450940),(1527,15973720219),(1528,102816082534554),(1529,999920077649698973),(1530,139104597278877),(1531,133606166700233),(1532,136905574211810),(1533,139104933011687),(1534,97025631923314147166126128),(1535,134702523932838),(1536,8597218688323234226386),(1537,1071953480082833547),(1538,1818799),(1539,118761685827734),(1540,586850076478031976435410927754),(1541,15503966383),(1542,122056126210131),(1543,102265051635847),(1544,16443203759),(1545,132507124736170),(1546,1080963972637270070),(1547,7969822190145430036616),(1548,23623245921),(1549,9187397371002807853192),(1550,119311374590104),(1551,139101174431920),(1552,1134986279256858705),(1553,702640713217220636),(1554,106115490046128),(1555,391843957598208026),(1556,136902151209120),(1557,1135033558256771143),(1558,74962293209700666021634215),(1559,9150666055327894225062),(1560,1044962119425318983),(1561,9298276032309361516649),(1562,157795555942456),(1563,436896996301873166),(1564,1071986468854382766),(1565,9003105614086855344295),(1566,136904768463032),(1567,79172421288017),(1568,9150675058121249792105),(1569,1071960077957988527),(1570,139104597016733),(1571,819740354534367366),(1572,846779546229465235),(1573,1094498966815842487),(1574,103366643826731),(1575,1089950282312196177),(1576,103366643810479),(1577,1094496769738989703),(1578,15089733908563463725062),(1579,999920077112828061),(1580,1932092074401251350),(1581,102816283967627),(1582,6789226074074460078218),(1583,1085463728873414798),(1584,102816619511965),(1585,8781438402490166026375),(1586,842270998262898835),(1587,1094477526137757831),(1588,102816686727318),(1589,842274297670328455),(1590,118211594469526),(1591,1117012018828206232),(1592,4464634545523403456529),(1593,8781474434036232470663),(1594,842274297670394009),(1595,124258371362986),(1596,968375087236792467),(1597,1040432681274720431),(1598,183632468164622),(1599,11437499272096421175318),(1600,103916131205270),(1601,76473450493253091390259344),(1602,101167352037523),(1603,1139547611231748280),(1604,1085484072456224913),(1605,1139516821147631786),(1606,139104396001450),(1607,1139544861982597307),(1608,117659959230487),(1609,963872585039691799),(1610,8486186851289478258711),(1611,3800277003555106373646),(1612,9150620988537844391975),(1613,133605092442262),(1614,11806780977473848311855),(1615,183623408468015),(1616,1504258906229653551),(1617,1396163716999208998),(1618,411077715929231052346814897223242673700870),(1619,13209463093723203682342),(1620,139104530219195),(1621,176477455179802),(1622,292764765258956817),(1623,1441214007528095791),(1624,1441187618913443865),(1625,12550643758),(1626,138554573168781),(1627,1121502422369714342),(1628,122601989398551),(1629,1103504517205704800),(1630,16443203767),(1631,122408351372412926619615298),(1632,26391433494550),(1633,16241369184),(1634,16913416288),(1635,1441218405574606873),(1636,14966063190),(1637,139100771704989),(1638,102814740267142),(1639,123315045737123898500644930),(1640,23021304880208775063908761949469703058002939666497),(1641,103366643630227),(1642,475425499082974970779107975185),(1643,166029477404710),(1644,11843372707403870634032),(1645,1360143716006101039),(1646,65288783485255803557019783),(1647,1071953480082636939),(1648,436896996302118929),(1649,166029477404714),(1650,7895909093815544946774),(1651,19193520154),(1652,102816686727191),(1653,1121530463808970936),(1654,56829608603593164615660774624791314454),(1655,963856087936098331),(1656,1396207697397170198),(1657,1071953480082833423),(1658,16175055023),(1659,1139547611231625369),(1660,1072112598092432315570832400398),(1661,9335174031207529119897),(1662,139104530170013),(1663,963832448436281361),(1664,28790628449),(1665,21542871137),(1666,71939314343690258917744775),(1667,16980516957),(1668,292766964819116057),(1669,1585405616964206689),(1670,176475576098838),(1671,644050484868808726),(1672,1139547611097522352),(1673,133055269781590),(1674,133053792886848),(1675,10588994114789667512376),(1676,133053121798198),(1677,13208332681419566800943),(1678,12550856861),(1679,231992561304715630003058694727017665842775313416462358),(1680,3691784822940257467724164655169583),(1681,292764765326270486),(1682,157236001693743),(1683,1292558934397468686),(1684,211692274780913678),(1685,6899911046516069056559),(1686,8781654584619336917145),(1687,8965959894120512315538),(1688,842274297670385818),(1689,136355683213432),(1690,75264598230856951774502934),(1691,436899747228737562),(1692,12550791322),(1693,12550619182),(1694,6899775891242476036151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a631c1d918c5 0x341dd80350146 0x2b040da8347096e 0x474051c41f0242) (w 0x11cc0ec84c503ba 0x2f242b385650866 0x15143a08a0305ba 0x113c2b6871904a2)) (q (w 0x62c66883f71a7a 0x5ea1a3c1eb00ba 0x774051439792d6 0x11cc07181d9098a) (w 0x2f242b385650866 0x1d045018d3505ba 0x15b43ae82510a8a 0xfdc1a38707089e))) (q (q (w 0x1740c58cd103d6 0x159a051c1eb0572 0x250c50343479582 0x250e07c808f12fa) (w 0x277616f8a5513b9 0x7dc52ac96b140d 0x23c52a41f781f2 0x7dc16e81d900de)) (q (w 0x262252ac0f913ba 0x215269ec335075a 0x1bc0478d3f964e 0x8fc1498c269a83) (w 0xba40aa82d7032a 0xdbc5604d4385be 0x159c20e83db0882 0x10761288263049e)))) (q (q (q (w 0x107416e81d91a81 0x113469e86391a86 0x1e541fb8a550892 0x3e438e87330f72) (w 0x28c3b082b9083b 0x1760f5805d19a2 0x95c145811d15b1 0x4742b340a38566)) (q (w 0xacc16b828b04da 0x65c029820099a3 0xa2c07f800c9a83 0x350e47381490492) (w 0x9246684d458566 0x7ac02e8cd19a8a 0x35164098a0680bb 0x351e1d8807f08d2))) (q (q (w 0x2e1c3bf84731405 0x1fc50385d910be 0x1b442b687830762 0x35263a7878702fe) (w 0x1e0a6a5c4350e81 0x113c07c856d1a6a 0x7ac3a78d490e16 0x3202ec05d0f0e)) (q (w 0x33440f54bd997b2 0x33c202ec05d19a3 0x88c30f4d358b5a 0x83411f8cf08c3f) (w 0x1bc2d681d905ba 0x215430f85d7042e 0x51403f89dd140e 0x1dec36b8cb90316))))) (q (q (q (q (w 0x329a4eec05d0eaa 0x2c8c0cf83390c5e 0x24d43d486bd0f4e 0x21542eb8217044a) (w 0x1ca43d2808f140e 0x329e3d580f905da 0x1ebc2b682510f55 0x32e46a582dc9973)) (q (w 0x1eac653806f03b2 0x27740bf87110ada 0x1ebc3bd81eb0eaa 0x175a02eccd100ba) (w 0xc4c10841eb9a6a 0x1ec50349dd85b2 0x34d6611846a99a3 0x119c69a844f1a15))) (q (q (w 0xec41d786dc9a93 0x35362398bb09a97 0xb5a6a7c2510eb9 0x354e0978d5185e2) (w 0x288651281d91441 0x294c09789dd00dd 0x281c4f9807b011e 0x294e2b68d4f13bb)) (q (w 0x2f4e3b08bd30dc5 0x27743668d53132d 0x19cc2ee8bd314a6 0x27760c281811a92) (w 0x22a40374a538492 0x5ec0bb808f025e 0x38c6a486730bba 0x92414580ff0516)))) (q (q (q (w 0xabc47381850302 0x2e92454c05d13ba 0xb3611888af059a 0xccc1ff83c313d5) (w 0x1ea24eec4730936 0x2e1c0378c3f059a 0x330a166c197033e 0x65c16687a713ba)) (q (w 0x16b443a885f04fe 0x1fc50385d70bb2 0x1d5407c86d70f5e 0x1962166c2b5047e) (w 0x804244836b0396 0x19660cf83391942 0x7641188b9f0881 0x1bc3d4836b0786))) (q (q (w 0x196461f83a707fe 0x1fc07c8b870672 0x10d46a849dd8dae 0x27743d384730a6a) (w 0x21d449a85ff10be 0x1fc50385d70bb2 0x1d543d78cc30dae 0x1740c288a9059a)) (q (w 0x277635187ae859b 0x3fc00682f11149 0x277415788e70516 0x17602e88a9059a) (w 0x240a166c60d04f5 0x23c1cb460d83b2 0x10ac222860d00de 0x1742b68d4f01f2)))))) (q (q (q (q (q (w 0x1e1c52a87608c1b 0x10ac222860d114b 0x574037460d80ba 0x22a657982bd1a42) (w 0x5960b2815f05ad 0x259c10b88671a29 0x19cc2ee8a0700f6 0x229468c844508ce)) (q (w 0x159c1f7812108c2 0x109c0c584450e82 0x10ac16b826d05be 0x48602e860d02ca) (w 0x1ba452c8a91a65 0x22943e6815d033a 0x9b4299812115e6 0x594213842b05ae))) (q (q (w 0x23c2090c05d0c1a 0x174090815d8856 0x59669987cc8243 0x48402e815d1a59) (w 0x10ac6a88a530243 0x32e4090c05d0242 0x9b42998cc282bb 0x574213842b05ae)) (q (w 0x17602e81210f5e 0x48614a80ef122d 0xfbc0aec3650845 0x15da306c5670aca) (w 0x2c5437548a5811e 0x24c437748a991fe 0x15b437e493191fe 0x294e14f819492cf)))) (q (q (q (w 0x3b458ac08f02f5 0x2f4e4b38700974b 0x7f2329c54f0ca5 0x24742334cb983c6) (w 0x18ac3fc88590aba 0xba40ca491d8c4e 0x89441b830d0542 0x33e414888ec9987)) (q (w 0x1f1268ac2230c5a 0x32f42c84d2189ca 0xaac1454d2d85f2 0x14dc22286aa9a67) (w 0x35462c885951a9f 0xb526a9c2250f51 0x2b043294b119622 0x166402e84e91aab))) (q (q (w 0x355e2cc805d1576 0x26dc24e82b90ac9 0x894186862911d6 0x165421582d6936f) (w 0x8941d789249ab3 0x229e45384689ab7 0x3576111808111f9 0x194a6afc3a9008d)) (q (w 0x2de206ccad101b2 0x29842c94b7985be 0x358622d82fb028a 0x17626b1cd250ebd) (w 0x8941d786bf8d7e 0x200a6b2c7c51ac6 0x356c3ad89f3052e 0xa5c655830a9acf))))) (q (q (q (q (w 0x35a66ad875a9957 0x14dc2c982df1956 0x32ae097842b1ace 0x8941d78bfd106d) (w 0x229614b88a49acf 0xebc41f880903f9 0x22943ad808f044a 0xb6416b81cb047e)) (q (w 0x188c3f18d24907f 0x35a4452c2970616 0x32ac41f82df0b1a 0x164a692c4db1aca) (w 0x13946924d659322 0x25426b4c06f1a4b 0x8943568855088a 0x1d7c3e2808f01f2))) (q (q (w 0x219c222892492a3 0x22943ad8225075e 0x2544655883f05be 0x9fc4748c98907f) (w 0x35642ca823f1122 0x175c2d682f90ebe 0x22963af8d6301f2 0x249614b82f91aa1)) (q (w 0x1fe40fe86470ab1 0x19cc33581cb110e 0x10ac29b846705b2 0x16642ca8591088a) (w 0x2294047864785f2 0x25460378d69107e 0x1a1c52d85190a7d 0xeac19485e50d42)))) (q (q (q (w 0x119c1ef8339075e 0x199c5c883fd08d6 0x175c3f187f910ea 0x1d3c07c8a071176) (w 0x1df43bb808f0f0a 0xca6037857512a2 0xb7c2f2c4e51ab1 0x1f8c3d486230616)) (q (w 0x2364503823f044a 0x225404780f912fa 0x62c194877b0eaa 0x166402e8d571ac2) (w 0x8944ef432980de 0xc34544862a92a3 0x355e1128d51875e 0x2b6a6b1c1dd05b1))) (q (q (w 0x166402e82f91a86 0xca619482ab0652 0x25664a88959143d 0x2b6e1d78aeb143d) (w 0x1f544534aeb844a 0x1f1a453c06f1a96 0x20da6a1c71705da 0x298242dca1f10b6)) (q (w 0x18940ff4a6185ee 0x18b444385dd11da 0x19cc23546258446 0x1d4c36a83b10c4a) (w 0xca423187791ad7 0xca4664806f011e 0x35be2b6879e9adb 0x8040bc805303a9))))))) (q (q (q (q (q (q (w 0x17c444385dd033e 0x8645918673041e 0x2c4c2338217044a 0x1e8c22787270f32) (w 0x1d4c38782b9011e 0x83e15e84630ef2 0xca46b6817f1992 0x18e45934d7180de)) (q (w 0x357402b85a89ae7 0x27042348581199e 0x19cc07880f50746 0x18941d88cad0c9e) (w 0x1e8c36a888d011e 0x1c9c3cb87790ea6 0x35d623187890f32 0x1e8c44689c30e1d))) (q (q (w 0x1c0c6b94d778ef2 0x118c6bb4d798e26 0x35c46ba817f1992 0x2c5a664c06f0652) (w 0xbba312c3b10c4a 0xc340fe82a103c6 0x2c5e316888711da 0x1de26b8cd610315)) (q (w 0x20bc3114d7588c6 0x9dc4438ca4905f 0x1ab433980f101ea 0x1afa078c3af08d2) (w 0x5542ca817909b6 0xa4c18680f1088a 0xebc0478d6717fa 0x20bc18740f1844a)))) (q (q (q (w 0x13942cc884a84ef 0x1e7413b86bf842e 0x1c9c3cc878901e2 0x20be037808f0ea6) (w 0x276450f838106d9 0x112431d438192a2 0x3296233884b889a 0x5e44e080f518aa)) (q (w 0x18ac3f1885902f6 0x20bc16f830b0c46 0x1d4c446870f011e 0x1e6439387970ef2) (w 0x118c417c06f0f12 0x33246b6817f01b2 0x11142344cc98652 0x1e8c0518d6e9acf))) (q (q (w 0x118c664832901b2 0x72c1758d5c8147 0x20413b82d90542 0x11a466782f70446) (w 0x51468a86731382 0xec439387990f12 0x1de40c580810f2e 0x2d3414642eb8daa)) (q (w 0x35c43d14b4d8ce6 0x28c3d08cc905d6 0x34aa175c32900de 0x260414888e71a5e) (w 0x15b43cf82571536 0x345603787a3089e 0xa4467c867308cd 0x219c04782df04ee))))) (q (q (q (q (w 0x89435f879c99f3 0x1bc67c82f900de 0x199c4e0884a8d7f 0x5e415087e30b56) (w 0xb7c174815504ee 0x16a44254cf9811e 0x270405e8133003a 0x202442c817903fe)) (q (w 0x2154311862b0fc6 0x33e60478cf9061a 0x18e43f186671381 0x23c0aa8b2702f2) (w 0x2962695c449089a 0x33e4112879d05f2 0x1c3c68a86bf088a 0x1de43d082eb02fe))) (q (q (w 0x1e243cc87270f2e 0x28c194806f1992 0xbae1118b168147 0x28a194c2491a65) (w 0x3e430f40a388c6 0x1b5c3b482e50d7f 0x1b3a52cc7af0eaa 0x30de3a68b17986e)) (q (w 0x1b8c28782c10c3d 0x281c2ec856f0bfe 0x1d82287c08f01f2 0x30dc2878cc98ade) (w 0x143e0108a59011e 0x23c3a68b170ed1 0x2c5e16081fc94b3 0x1b6a61bc2230c3e)))) (q (q (q (w 0x30dc36f865917f6 0x15c449a85ff10be 0x3e450385d70bb2 0x1d6a68ac08f0b32) (w 0x244c16f84db136e 0x1d742a0804f138a 0x26de22d8d150ae2 0x29644db8d150ea9)) (q (w 0x143c010818b136f 0x2e1a697c0a300de 0xe5a430c19f10c2 0x1c2407c808f089e) (w 0x276a6b6c74d0eea 0x196445e87c1077a 0x24d42ff885f0f8e 0x176410b82250f96))) (q (q (w 0x21542b785710bae 0x166407c808f140e 0x35b466488d11ae3 0x32962d58ca49adb) (w 0x1d9439188df0332 0x2b5c3b64d7b8ed6 0x328c425819f08d2 0x85c10f83070b56)) (q (w 0xba4078876f1af6 0x1dac3b2872305be 0x175c2d680f91a7a 0x23c50387e30cce) (w 0x86410f8ca481e3 0x199c078885515af 0x3e45038d3d0fc6 0x1d943b58709011e)))))) (q (q (q (q (q (w 0x250a078c74d0e46 0x19626bdc2c1057e 0x17fc2eb89350b32 0x23c50385d910be) (w 0x22741dd8ac09afb 0x1eec3de8d7f808e 0x2fec68887c29b03 0xa446be8d819b02)) (q (w 0x21541858217044a 0x15c43f186231af6 0x35f607c808f140e 0x360402383a9170d) (w 0x894148875b0ae2 0xc346c0c30b042e 0x17643f1885f0c46 0x23c171813502f2))) (q (q (w 0x35b40788d7d0e0e 0x35c26c1c17f00de 0x1da43888d7d05c6 0x5fc0378d830eaa) (w 0x34be05180211a5e 0x30dc3708d7b16d1 0x17643f185ff0c46 0x30de04780f9140e)) (q (w 0x265c16482c31ab9 0x296461b87550d9a 0x28c037802114b3 0x31c23b4d5d9a5e) (w 0x1fe443a855d1722 0x15dc2eb8219043e 0x23c14b8a0711b2 0x2dc223bc0f90ee6)))) (q (q (q (w 0x15bc3f187cd0c46 0x11dc468808f140e 0x348442187c89ae3 0xc2c14b8d838f8a) (w 0x21543118217044a 0x281c2b88d7b0fc6 0x166423b8d71011e 0x16ac4254d7181f2)) (q (w 0xc3423382a10432 0x1f8c31186670616 0xb8c09a88bb02f2 0x1d343af8707011e) (w 0x1d5c39087510eaa 0x5fc6b8c0211ae2 0x28c0378d2f1aba 0x2fec32c877e9a5f))) (q (q (w 0x1d3c670806e9abb 0x34bc3bd80210da2 0x35743c14ce18146 0x23c2b785710f0e) (w 0x17fc2eb89350b32 0x4d44f985d910be 0x12c3c04d5d8e9e 0x1a2419c83af14b6)) (q (w 0xd3c22284490c72 0x26ec4d9846706fa 0x1df46ae878515e6 0x175c3fc80f90eee) (w 0x4d44f987e30cce 0x33840bf874f0e16 0x1bc697877b0ec6 0x2baa1a7c0a30042))))) (q (q (q (q (w 0xcc2579cd570b02 0x12cc4f0852b0cc2 0x150c579876f095a 0x1bc2b48567093a) (w 0x11aa295c56d0ee2 0x1dd2579c11d169a 0xacc579852b0ca6 0xd3c04083b10446)) (q (w 0x2bce051806f0d9e 0x5e40298b9503a9 0x65c44385dd0402 0x3dc07982190ce6) (w 0xe5c5898467051a 0xacc227852b023a 0x1bc04787650e46 0x119c1d6884a8a57))) (q (q (w 0x16c442c86bb08d6 0xba40dd82a6969b 0x18ac186830f03fe 0x2c243b64b958c02) (w 0x1c7c675849d0a5e 0x11d238fc541190e 0x1c7c5db890f095a 0xa340cb82010396)) (q (w 0x1dbc329811d083e 0x1a0c5ca8217044a 0x14ac3ba8b4d0c02 0x155413981130b32) (w 0x1dac3b287230566 0x1bc047817f0e12 0xd3c051802115e6 0x1c7e16189968a57)))) (q (q (q (w 0xacc17382e50dc6 0x15bc3714af3811e 0x2bce57982231613 0x2344670c08f05cd) (w 0x357623f83089a5f 0x1f0445e806d13b5 0x15bc2b887cb1aba 0x2bcc0bf8d2f044a)) (q (w 0x276e03782b30b32 0xb7c027871f0dbd 0x1c7e04782e70ae2 0x107c641856117e9) (w 0x1c7c10b892d0ca6 0xacc2cc818b08b6 0xd3c29589db00de 0xb7c67d88d48ac3))) (q (q (w 0xacc04782e70ae2 0x139420f89f08e3f 0x9341454af3913a 0xacc3e1889d023a) (w 0x111457f834697eb 0x150423584670752 0xd1e1598599113a 0x2f941d48b870f79)) (q (w 0x199c1a384e5008e 0xd1e2ec87e310be 0x5e409a8af30e31 0x23c2b88bf5068e) (w 0x5fc38f8217044a 0x8403789db0ac2 0x14ac1a782b30146 0xb7c2f687aa868f)))))))) (q (q (q (q (q (q (q (w 0x62c11182e70ae2 0x35fc3d5452b8dae 0x85c11287a90ae2 0x5fc38882e305ce) (w 0x23c2b787af0a56 0x1da41a782b300de 0x13fa1a3c0a3068e 0xc3447e86230592)) (q (w 0x5ec1488ab489ff 0x221c2ee88ed03fe 0xec423586730c5a 0x2c4c384817f0d9e) (w 0x17745f5452b811e 0x119c3398b270ac3 0x5fc38485ed889e 0x1c8c29582230d9e))) (q (q (w 0x14ae047876b0eca 0x53423582eb0ce5 0x1c8c367818b0762 0xe5a175c08f0ed6) (w 0xa3442589db81c6 0xa4415081970b56 0xc3418781ff05d2 0xce445b8c7c956b)) (q (w 0x127425486670a26 0x177c2af84670d0e 0x22ec2cc83071a56 0x85c0478b4d0d62) (w 0x12a610f8219044a 0x212c23385610ce5 0x86410f8b270b56 0x2d343158601156a)))) (q (q (q (w 0x14ac175817f0e12 0x1d943b5808f1176 0xbae01087730e46 0x14ae2ec85ff162d) (w 0x14ac2b0c2c302f1 0x23c27f808f0a57 0x12741d489e495e7 0x244c5db80470a6e)) (q (w 0x1b842b786e308b6 0x2bcc10b8223125a 0xd3c1a382eb0316 0x2eda0c5c0a300de) (w 0x23c1618179186a 0xb8c183871b0e2e 0x2c5e112821711a2 0xc2a421c4e51085))) (q (q (w 0x5e43f18623112e 0x329244bc71b026a 0x4d40bc87e30cce 0x1ee4399871d1176) (w 0x11c38b4beb8f2a 0x18e418f8a7c97eb 0x30d65918b270ca2 0x31f623e84790ab1)) (q (w 0x63c0c881350595 0x2fd42248c7d186a 0x11ac1d4837d1176 0x1fe443a866708ce) (w 0x17542eb87e30c36 0x2c8a5fac225042e 0x1c34389870315f2 0x5ec0bc80f7026a))))) (q (q (q (q (w 0x15bc2b88beb17ea 0x87c58b808f112e 0x62c0bf8af30432 0x84037811305d6) (w 0xd1c1a782730146 0x7f441c8a248317 0x5fc36b82c10586 0x13fc04782e30e22)) (q (w 0x210c3d542eb811e 0x1b5c2b785710f5e 0x85c11282230f52 0x16640c5876905d6) (w 0x22720c5c0a300de 0x1e1c3c182eb99ee 0xd3c159856f0ae2 0xd1e051818b0ec6))) (q (q (w 0xe940cb8d4d0efd 0x221c45b820115a6 0x15c433986670f06 0xec44cb846b0592) (w 0x2b7c3c0434f8b32 0xea41d78a7109ff 0x119c235844d0892 0x1f8c3c387f90cce)) (q (w 0x5e42b785710bae 0x1b440bf870b026a 0x1e1404788bb069e 0x1df4010806f068e) (w 0x62c3b1877b0eee 0xa4414640a38146 0x7fc187818b832e 0x1f8c2ff8623068f)))) (q (q (q (w 0x118c051434f8bb2 0xa9e3ab82a68147 0xb9e03e822305cd 0x7162ce81c50b45) (w 0x2b0241cccb905dd 0x5ac0b385670726 0x37415c82f714c2 0x298603a80ac912f)) (q (w 0x225a569c58117b9 0x9244f04897828a 0x4f60a0813c95bf 0x50618588371a85) (w 0x198a130c2610245 0x51c0064af98492 0x225a5fac14917d7 0x1afc3704c838146))) (q (q (w 0xa5c2bb46bf8ebe 0x281c14b8d16994b 0x32e666a86cd0dc6 0x1f3435f85810c49) (w 0x23c65c875f0dc2 0x88c17b82769973 0x320c65c86d5111a 0x320e6b0806f011e)) (q (w 0x1f8c0bc80530b91 0xc3407b80f30c46 0x48a65cc8fd10aa 0x49a4edc0dd13b6) (w 0x10401d84210222 0x93c222845513b6 0xbdc06e82d702d6 0x1546504421828a)))))) (q (q (q (q (q (w 0x5ec0d480bd0b92 0x177445b820102f2 0x119c3398667110e 0x2c9c5918cbf0bd6) (w 0x32fc4b541a9811e 0x1edc39887cd164e 0x188c2e6830b052e 0x21542eb87e310ea)) (q (w 0x23c07c8a071a7a 0x19cc029882893b7 0x32fc2f8846703aa 0x23c5938b230352) (w 0x7b442041a98432 0x3dc1cb41ed85ae 0x23c59381a9197e 0x1bc04784208353))) (q (q (w 0x23c40518c83112e 0x15b43e14421828a 0x51456e8420912f 0xa9c31286c68843) (w 0x78c17685810376 0x7f418681ff031e 0x25aa13bc08f04ee 0x189636382a7889e)) (q (w 0x88c18682df04ed 0x17642ff85550c4a 0x264a13bc7e30c46 0x9dc56886259842) (w 0x23c097842b02f2 0x11a442c8b9495bb 0x1b342c2844f0446 0x281c3ab87210e0e)))) (q (q (q (w 0x9de2aa808f04ee 0x161404e815908d1 0x16f442c87070d9a 0x7f447e86011286) (w 0x11140fb4159811e 0x1b8c4a1858595a2 0x72c0ac82230d9a 0x166416b82d9047e)) (q (w 0x72c5944c8380de 0x1b8a594c2df11fa 0x320c594822305f2 0x1bc13b808f15ba) (w 0x8fc0e5815884ef 0x9da0acc2d705b2 0x1bc0478d6b0226 0x113c69b42778842))) (q (q (w 0x1d042b687190eba 0x35cc0fe4add825e 0x119c0e5844d0892 0x3e468f8d3d05aa) (w 0x1e5439987b9001a 0x166456887610e3a 0x16b40a381490856 0x199c2ec85ff0bae)) (q (w 0x23c09781790fc6 0x3e44c88cec9653 0xbe4167812f0ec2 0x5e42eb88751652) (w 0x2b74037808f025e 0xb3e13b8421086a 0x15b456ec44f0e31 0x8fc2cc894303ee))))) (q (q (q (q (w 0x72c16b82511a32 0x111c6bc41f785b2 0x25ac2e6844f0896 0x34f442a85d710ea) (w 0x112e04780f9140e 0x48c0ee803b0019 0x9b413582dd1792 0x1d741cb80e304be)) (q (w 0x112c383856d089e 0x7de04781f705be 0x9ae20e844514a9 0x8fc2cc89430b0a) (w 0xe5e16c81cb05ae 0xe5e1cb80d90ec1 0xbe42cc826b0ec1 0x28c16781f7072e))) (q (q (w 0xae413b842100de 0x7dc06c820e83ef 0x16520fbc42100de 0x1afa107c06f1a4a) (w 0xb7c107426b96d2 0x3524311842b04d6 0x4bc0bc87e30cce 0x1b32107c06f011e)) (q (w 0x83e097820f132e 0x276c38d82ed0f99 0x229213bc599033a 0x9dc6b4883f124a) (w 0x85c288427780de 0x32ac67c83a91ad2 0x1d7c233846b033a 0x1d5c39087510e0e)))) (q (q (q (w 0x1f8c333820f04ee 0x23c2cc812f02f2 0x83e0fb842100de 0x1b2436c84a90dc1) (w 0x9ac69a8223125a 0x188c33385cd105a 0x17643f188750bfe 0x23c07c8a070bae)) (q (w 0x33e45bc426b80de 0x1b343af822302b2 0x1d5c39087510e0e 0x20fa0acc06f04d6) (w 0x1d7c0ce8d690c8e 0x1664107815904ee 0x7dc210806f011e 0x5644178d7682b3))) (q (q (w 0x9820acc42103ee 0x3fc514828d004a 0x7de17682e6833b 0xaac0ce88e71999) (w 0xaac0ac8d310146 0x2d34315415982b2 0x9866b787a2841f 0x1f1c135c56f0edd)) (q (w 0xec5308c1a84ef 0x15442b342cf801a 0xe5e60d8ac10082 0xc0c1cb845f0b25) (w 0x1dd220ec2b90a9e 0xc3423382c10b02 0xec05a821703fa 0x1bc0478239012e))))))) (q (q (q (q (q (q (w 0x4b40118884816b 0x1d40b08ac1024e 0x2d41d4846a8047 0x17642ff850f0146) (w 0x5e43f186670c46 0x564037808f025e 0x12cc2b440b58286 0x48a093cac10662)) (q (w 0xb3c006803b0052 0xeec1cb416181ba 0x4fc01180b502c2 0x1bc0ac850f0286) (w 0x5a2011c2b90146 0x1d41cb40b581ba 0x12745754161816a 0x2b04093856904ee))) (q (q (w 0x584222845908aa 0x28c28780230572 0x26da011c15900de 0x1bc0518023083a) (w 0x4b2011c1590042 0x49c19680df0086 0x37c66e40439582 0xacc56081270086)) (q (w 0x166411b85108087 0x5861598396824f 0x37e22a80df02d1 0x1620b4c0dd0245) (w 0x1dba11cc0dd0606 0x1bc4538aeb0582 0xe5e2b786ce859f 0x5a21ddcb090d9d)))) (q (q (q (w 0x108607f828d004a 0x16043ba86250ac1 0x1f5424e8ce1059e 0x23c56080430ad2) (w 0x32021c2b300de 0x3740b542cf827e 0x49c3ea8ce105be 0x116405a8395071e)) (q (w 0x1084432806f0086 0x116405a40438566 0x2194021816100ea 0x8e2021c2b30842) (w 0x8c021845b083a 0x143a011c1590146 0x10e010806f1ada 0x1c1c3668135132d))) (q (q (w 0x36045ca40759a2a 0x1f8c2d8885f0c46 0xb8c09a81790bb2 0x35f43ab87210e0e) (w 0x10c04780f100ea 0x564010806f0226 0x1c22021c0230aaa 0x1d63ba86cf03ee)) (q (w 0x1d446882e71611 0x15b43b8407580de 0x12b44f0824d016b 0x33843b7821702e2) (w 0x1dd438482ed1aae 0x3c6159806f0b32 0x1f1c3e586bd0611 0x355c10b85710ade))))) (q (q (q (q (w 0x1d407888d11a5e 0x2ba203ac2b300de 0x49e6aa80f188ae 0x2d345ca82250ede) (w 0x1d943b58709011e 0x9cc2aa81130e46 0x112461a416180de 0x11ac23383ab075a)) (q (w 0x175c3f188750cce 0x1c5c3d9872d02f2 0x15c409382251726 0x1d40b0871f011e) (w 0x8403780230086 0x11dc3a6402382b2 0x1f346bd8b708087 0x281c3f1856f0c46))) (q (q (w 0x1bc0218cc9011e 0x343448b40758042 0x23c6bd8854824f 0x16646c1416181f2) (w 0x2514093830a83ef 0x8942b881f7052e 0x30dc07c8161042e 0x356c540875a824f)) (q (w 0x1bc021845b024e 0x2962021c0750042 0x8403780431ae2 0x1d648e830e8087) (w 0x221c2ee893f068d 0x160423386730c5a 0x49e0478b131972 0x87c04785ed0351)))) (q (q (q (w 0x23c45d8273024e 0x221c55a8838824f 0x13943b741618c5a 0x11ac22283af0b2a) (w 0xa840b0867308ce 0x1d9439182df00ea 0x1d63ba808f0ed6 0x1d465c820f0619)) (q (w 0x1dac093808f1176 0xbba03ac7230eca 0x1dac3b287230952 0x8943b7821f0432) (w 0xa346a085a682c3 0x5ec07180f701e6 0x6a644385dd02f2 0x18e424e83e30ab1))) (q (q (w 0x11ac1d483ab0a26 0x6a433986b308ce 0x22ec2cc8291164e 0x11aa107c217011e) (w 0x1fe442c855f131a 0x83c18586270c56 0x8943b78161041f 0x1dcc0938075042e)) (q (w 0x166439187650ed6 0x14ac1558ce080eb 0x7da093c06f011e 0x85c2b787cd0ae2) (w 0x1bc11186e1044a 0x49e0378075024e 0x18d20b0caf300dd 0x119a0fbc3ab07c6)))))) (q (q (q (q (q (w 0x1fe4333855d1092 0xb0c0bc85d70fc6 0x1ee42f186a10ae2 0x200c0bc42398e66) (w 0x116c2c982c30a6e 0x2c5c17283070472 0x23c10f821905be 0x1e5410787c68473)) (q (w 0x85c2cc87330f72 0xce452d420f844a 0x11441ef83e307f2 0x11ac23383ab1096) (w 0x1a1c32f86730d66 0x177c2d586450352 0x8641128291164e 0x6a604788bb043e))) (q (q (w 0x7de23581f708cd 0x21b43158859169a 0x23c45d81a90616 0x1cb4421872e8353) (w 0x26a2173c5990d92 0xc7c190878f1abe 0x1ecc6af89e4871f 0xe3c0d4847d08f2)) (q (w 0x15c42b7820f05ce 0x85c11282230472 0x10c03a812702c2 0x1bc0ac80210046) (w 0x10e2cc88c48047 0xd3c47e82c902f1 0x8e231802280eb 0x49e12482ab13c1)))) (q (q (q (w 0x12b424a84c517c9 0x1ea40cb819f0f4e 0x16b410b822504fe 0x250c2eb87ad10aa) (w 0x166407c8a07194a 0x5660e5823f011e 0x1d543518d610f5d 0x1bc16b82d902b2)) (q (w 0x22520acc1450f2e 0x196418587a70d7a 0x17fc42f86230f52 0x1b5c10b8225126a) (w 0x21542eb85d90fc6 0x1d5407c8a070c3e 0x5620b0c08f0b32 0x1ea20acc02305ee))) (q (q (w 0x329441b823f0bca 0x1bc06c87ad112a 0x1d5450387e30c46 0x329c64e41a98046) (w 0x143d7856d05da 0x281c3f186230352 0x1c44037808f0eaa 0x227c00640058046)) (q (w 0x1415588e7033a 0x15b465340058146 0x67417c87ae833b 0x1b5c311830b112a) (w 0x3e4503861f0fc6 0x67616f808f0eaa 0x140ce82f90e09 0x1e5c03781590e22))))) (q (q (q (q (w 0x23cc13f40058046 0x1eac6bd816082b3 0x29720b0c7550ae2 0x10e02184e514ce) (w 0x16540fe84e51aa5 0x1c442ec845b0bfe 0xb0c16082e302f2 0x23c2b787af05be)) (q (w 0x1d40718854833b 0x1ea402186d680eb 0x166410b82250446 0x23c0ce80748087) (w 0x1eac2b787af0086 0x143b481610ae2 0x118c011806f0f2e 0x8e50f875a800b))) (q (q (w 0x24f2021c3930159 0xae4450407581fe 0x1664273866e82c3 0x22dc43d80c0833b) (w 0x6a614b855e8183 0x2c8a107c25105ad 0x139469642398c5e 0xd3e5e7871a85cf)) (q (w 0xfe21c7c4e50d81 0x1a4c43d80c107be 0xebc24f84030a0e 0x166461c43958672) (w 0x107612e85308807 0x1962210cc590c25 0x1e02225c599011e 0x1364487836b13b2)))) (q (q (q (w 0x207422544518b32 0x197c32d888710be 0x3e45d583fc8897 0x1ce423187790896) (w 0x112e002874f0efe 0x940cb86990165 0x16645b0849b16ea 0xccc1d483b10da2)) (q (w 0x115639c83a70746 0x159222fc23f04fd 0x117c16a44778a8a 0x1d8c06c878688bf) (w 0x100206cc5710ada 0x1406c87830a8a 0x11cc06c878288fb 0x366002844b08fa))) (q (q (w 0xea41d784ff0ab1 0x199c1fd846b0a32 0x175c3f187f910ea 0x118c3bc80f9140e) (w 0x65c617447d8f0a 0x5f416482c702b2 0x3e439c808f0b32 0xebc4c984630ef2)) (q (w 0x11cc15e89490f02 0x1ce4047847d0f06 0x11aa24ac77b0e9e 0x199c1fe84550732) (w 0x1f8c43a85ff10be 0x1c2c35d85d70bb2 0x12543b185731ac2 0x11cc231877901f2))))))))) (q (q (q (q (q (q (q (q (w 0x1c942ba847d0f06 0x23c3a7877b0eee 0x12bc54c44558e72 0xcc412886b488fb) (w 0x11cc330847308fa 0x145c19589ca88fb 0x27641d2836b0666 0x2ec224ac3af08e6)) (q (w 0x21d410083fd032e 0x12543278649110e 0x11f43c08b830396 0x11cc231877901f2) (w 0x15b42b787830ec6 0x23c06c84550f0e 0x1ce43bd80a30b32 0x36622580050e9e))) (q (q (w 0x1d8a225c3c50c61 0x3643c18571024e 0x2a0c0064127800a 0x1d8c63388e708ab) (w 0xbac23ec7870ade 0xbae06c80050566 0xebc1b988530f01 0x3fc07d888b001a)) (q (w 0x114224ac59901c6 0x17fc42f82010396 0x213c1b1812a88a3 0xcc43c0849d146a) (w 0x14dc2a388110ab2 0x196c1fc83c30a5e 0xa340cb84510d5e 0xfdc2cc899d092a)))) (q (q (q (w 0x1e021b1c77f0672 0xea41d7881d1252 0xfdc1fe888b0cb6 0x1e02228c77f0672) (w 0x85c1d483af008e 0x221c32681ff170e 0x65c24486850d06 0x11bc22880e3051a)) (q (w 0x11f43bf833906c6 0x1e143bd80a30556 0x36409382eb011e 0x146ba80050e72) (w 0x49e10b8cc08147 0x28b2175c56f0ec5 0x16342eb8ab110ea 0x7740718a3102f6))) (q (q (w 0x346348373113e 0x15b43b1878711ce 0x28c06c8aed0ae2 0x1ce404787790f06) (w 0x15c43b14363800a 0x364155836288a3 0x2f644cf436388c6 0x1e1c2b7876311ce)) (q (w 0x3640028aed0c82 0x11f6051836308e6 0x19043c38c4b05d5 0x11cc00280d908fa) (w 0x16fa002c0a306c6 0x118c3cf40a388c6 0xd8e09a817881b3 0x2f8a23ec2b51515))))) (q (q (q (q (w 0x20a433944958476 0x13fe12f88268953 0x164a287c2f114e9 0x2a3228bc5490b3e) (w 0x2db43b7452b830a 0x156617883168aa3 0x143a2b0c1850475 0x113c356450f830a)) (q (w 0x6040ad87108b0b 0x218430c87c082b7 0x15bc2b887610f96 0x85c0378b090762) (w 0x1dd42278d468b3f 0x178e3a686cf0e12 0x28c18e859f8b3e 0x1bc295808f115a))) (q (q (w 0x11f45cc800508fa 0x2a2c00240a3800a 0x13fc23987c08bcb 0x23c3b087cb10c2) (w 0x1f1a2f6c56f0ae2 0x17b62f683af0ade 0x1dd43b780f90b09 0x22b42f6874d0e12)) (q (w 0xc7410b83190032 0x1794051800500de 0x15bc3b440a388c6 0x17940518b988b0b) (w 0x224457483c08147 0x13942cc804714ce 0x1c0d989788bcb 0x135423a81df124e)))) (q (q (q (w 0x164421488910a92 0x16642f283130b2a 0x30aa0d9c4e50806 0x4d427f8a0b08e6) (w 0x1b8c610871d0f96 0x642f1856f0ae2 0x17960c2818108c6 0x1bc047859f0031)) (q (w 0x118c0028181030a 0x6140d985e5062e 0x122cfc0050146 0x158400245e5983e) (w 0x1796051859f0bca 0x1c7407c81351365 0x178c6a5856f0ec2 0x167c2f284630032))) (q (q (w 0x1405181850302 0x1da40d98b968b3f 0x2ef424e85028367 0xccc26a87a709b6) (w 0xdac0e58197033e 0x27b40fe81ff1416 0x6cc3d487d1187e 0x4d42ec88eb0bfe)) (q (w 0x1da438886d702b6 0x614047859f0eaa 0x1bc2cc80a30302 0x15bc3e540a3800a) (w 0x2d43ba415b8ae2 0x174c28340b582b6 0x1415a80a28367 0x140e15a85588147)))))) (q (q (q (q (q (w 0x13942c882631ab1 0x167e00280a305ea 0x2c422e9c8131a91 0x1e7c3398251110e) (w 0x113c1d8856d08d2 0x1e8c38786d50f2e 0xc6402e808f08c6 0x16644e4859f05e2)) (q (w 0x28c2878503042e 0x1415a800500de 0xc642b0831680bb 0x174051800505e2) (w 0x5ea02ec005056a 0x140e04780a38ba6 0x1ba2b0c56f0e11 0xa2c07182171982))) (q (q (w 0xabc39b825f032e 0x28a2cfc00500ba 0xabc12f828b01c6 0x1bc0c2808f0302) (w 0x1b3c09a86c68ba7 0xc722f1cb93044e 0xabc17f859f0ba6 0xbfc5cc800500ba)) (q (w 0x1374300459f800a 0x249c0cb81f90752 0x135423a82890396 0x224465d854904c6) (w 0x16542c884450852 0x1bc2cc84e50806 0x237a0fcc317042e 0x6142814403832e)))) (q (q (q (w 0xabc14680e31732 0x140e677876689bb 0x7fa2e9c8591a91 0x2e6404785d30c02) (w 0x262c0fc84dd032e 0x6140478317042e 0x174157859f0632 0x61411d806f000a)) (q (w 0xabc2cf8319062e 0xb5a0fcc00500ba 0x13761248a2917ea 0xabc0fc859f85e2) (w 0x164a002c00500ba 0x8d40c3405d8c1a 0x27420fcc319062e 0xebc4c945d38cce))) (q (q (w 0x26522f6cba50bcb 0x1bb404783af026a 0x339a30cc6e50df6 0x15c43e145038a06) (w 0x17b4312c76f0c3f 0x1374689862f8c32 0x1417f81f90a2e 0xce43dd464583ea)) (q (w 0x17b432cc8c90c8f 0xaa4322466f811e 0x2d2c0ff464588c6 0x119a343c8870bba) (w 0x7d411d86999a0e 0xc5c18c81830ce6 0x85c04786870602 0xc0415486a1862e))))) (q (q (q (q (w 0xaa418c46458c8a 0x1af624f8af08d5f 0x1e0235fcba51ae9 0x119c1d784451502) (w 0x1f8c33386c188d6 0x7d400286ef0d7e 0xab457a46458c8a 0x1c1624f877e8d7f)) (q (w 0x140a38fcba50e01 0x33943d1450388c6 0x1774281476788c6 0x140e3b384670ce6) (w 0x1c7c2b78ba50dd9 0x140c38fc6730bba 0x1c6a3e8c1f5000a 0x23c3434803889e))) (q (q (w 0xe5a343c2170ce6 0x308418c81830762 0x1a1c18c818308d6 0x1c5a409c2a9062e) (w 0x18642f687c7089e 0x15c437e482788ce 0x14413482d8dda 0x287c13b482783ea)) (q (w 0x7e434388270ece 0x1415483171026 0x1f3226ec4dd03ea 0xaa426e46879006) (w 0x1dd4227870889bb 0x42c068853302b6 0x14281846707ee 0xa2c51487d103ea)))) (q (q (q (w 0x137417e825f04da 0x56e15484dd05e2 0x1e1a26ec56f0ee5 0x19140ad850385d6) (w 0x113c68e870a8ecf 0x1de44b58ba48fa3 0x7d400286ef08c6 0x19140ad87870fa2)) (q (w 0x2a34135415b8ece 0xebc1cb85610306 0xaa4235844f0762 0xe5e089871e84d7) (w 0xaa459f426b84d6 0x9ac1cb84668ac3 0x1f1c35c8c2a84d7 0xe5e04785ed1192))) (q (q (w 0x60c531426b84d6 0x23c6a588148c8b 0x1f461808a128ecf 0x25d22f6c5ed0f85) (w 0x33457088038996 0x9aa409c10b0cea 0x2aa2135c30502b6 0x2322413c30502b6)) (q (w 0x209c184482f8672 0x20fe154883983ea 0x210e27784e51871 0x1f42424c6b908ea) (w 0x21243b3862f0552 0x44c182815b03ea 0x9ae135883f01da 0x18be55482a901cd))))))) (q (q (q (q (q (q (w 0x9ac0fa830502b6 0x17b62b685ec907f 0x1ef4424c08f105d 0xe5c2f686b90ada) (w 0xe5e41f830502b6 0xb5c0a282a903f1 0x19ba0fcc2f50492 0x7e4182815b1552)) (q (w 0x7e6089826b072e 0x2fcc16b8a3715f9 0x110a135c14508b6 0x9a4299439792da) (w 0x240450c8b2c8bdb 0xd2c6078341084a 0xa0464d8411081a 0xf4c2cd8aa90bda))) (q (q (w 0x56c41c85bf0562 0x44e0fc8113060a 0x7e608281070019 0x56c0fa862f0225) (w 0xec436f4113860a 0xc140ad89c6884b 0x17b644b87c68b7f 0x2d2337c08f1675)) (q (w 0xebc40a41138226 0x7d456f4839811e 0x209c08982a9107f 0x22161d785ec8227) (w 0x222e33383b11769 0x1dba44bc2ff1231 0x31bc208489f92ca 0x225c4f048a1881a)))) (q (q (q (w 0x1f8c3338467088a 0x22960fa80e3162a 0x119c339888719ad 0xbfc6128445042e) (w 0xa2c1468197112e 0x44c1548897914a 0x132c0944113904e 0x1c02094c2f5106a)) (q (w 0x44c265c6ed0ade 0x229e07d8976914b 0x5e40cb85e319ad 0x38c44385dd051a) (w 0x178e23587670ce6 0x1d9e2df81f5148d 0x1f1c3e683950f81 0xe562b787330f2a))) (q (q (w 0x1d9e45281810ecd 0x16fc0478d4b0bc5 0x23d44f045e38ece 0x209c0fa88a5030a) (w 0x15bc3e045e38bc6 0xabc26547678eda 0x8ea2f1c1130bc6 0xc0435048a583ea)) (q (w 0x1862350c2a90bc6 0x16fe2df86a10226 0x225a30cc3af170d 0x178c41385bf055e) (w 0x7d431789668b7f 0x1c042df830502b6 0x2dec4a041138226 0x209c41f45e39556))))) (q (q (q (q (w 0x44e2df8113055e 0x7f2317cb7309d9 0x15b43d146a1908e 0x4bc04786a0904f) (w 0x322c16b883f8396 0xbd45f182170492 0x44e15481130b7e 0x2f8c11d86b915bd)) (q (w 0x30842278c228b7f 0x22844b78b2c908f 0x314a44bc3d318a6 0x7d43ea48bb88c6) (w 0x231627a8b1a8fab 0x34121dec4f10779 0x33c62448d18b32 0xcf627c833c91e7))) (q (q (w 0x178a352c5990d49 0x11ec27145e38016 0x9ae17d826a88f7 0x29c2271c43105b1) (w 0x13dc63148f598fa 0x178e2f180b4921f 0xe8a26bc4e909ad 0xaa454549198762)) (q (w 0xf4c44b834a923b 0x141c4128b86912f 0x24960898cc4904b 0x2782493c1450a79) (w 0x1ebc3518aa90552 0x1db2494c11303ea 0x9ac0c3492d8672 0x9ac15785be84d7)))) (q (q (q (w 0x2322135c92903ea 0x212437a45bf811e 0x2aa43d3826b030a 0x1da2135c1130f2e) (w 0x1eac135893d8ae2 0x15c4367426b8226 0x1bb24a1c6df127f 0x2aa43d349458ae2)) (q (w 0x1e5c46486f49293 0x1c4409a8a0a92cb 0x61442686d7187e 0x23c19c876912ca) (w 0x271c4a487a90252 0x166c08983050f2e 0x2662094c92904d6 0x217c5c3426b81da))) (q (q (w 0x24a61548bc2909b 0x24924a4c93d0f55 0x2e1a4b2c129123a 0x4a435749678766) (w 0x2e6455480e68d5f 0x259435781f50622 0x17343c443118226 0x259608987688d5f)) (q (w 0x4a418882a90639 0x2042094c129123a 0x32188cbdb0d2a 0x3014037469584aa) (w 0x1ba094c12912db 0x8c44a3496f99ea 0x8242cd497580de 0x25de4af86b28413)))))) (q (q (q (q (q (w 0x1f324bcc56d0f8d 0x2494037498b8ada 0x1eec11386da924b 0x319c63c8454931b) (w 0x4a449282570552 0x25940374129980a 0x4a60948c050ade 0x301403781130f5d)) (q (w 0xf4c21d41298252 0x2596157831c924b 0xbd4612831515bd 0x2392494c9290252) (w 0xbd42cd8c25040e 0x2522094c1291252 0xc24094806f0226 0xbfc61241298552))) (q (q (w 0xc262b8876c840f 0x15c43b748e58f7a 0x26762b887729253 0x3014094499f8f92) (w 0x33436541299552 0xdcc1cb49b78216 0x24466f49cb87a6 0x14cc1f888a093b7)) (q (w 0xf5c5478259020a 0x2786151887c87af 0x1ab22f1c5e30019 0x38c068891f088a) (w 0x23c100491f8bda 0x284e68086009417 0x247c14381971416 0x17b40a382dd0396)))) (q (q (q (w 0xa1e2f1806f04aa 0x1fe441b87050abd 0x11ac339866b0c5a 0x1bc2f688850e0b) (w 0x4a405a82870522 0x9540a38b18850f 0x2d414385e30bdb 0x178e0db894a850f)) (q (w 0xa1c2cd84f71026 0x9dc38f8c18850f 0xa1c094802100de 0x18bc5184287980a) (w 0x11d40a4837303ba 0x95408288808c5f 0x18be317800c8e3f 0x204e60282870e3e))) (q (q (w 0xa1c40983d708a9 0xdcc07183969027 0xf4c1eb800d112e 0x204c14380b51542) (w 0x3ec0db8ad4850f 0x3014143862f072f 0x15ec2bc886687af 0x13dc1cb84548c5f)) (q (w 0xe5e14383d70b36 0xf4c1a543d7816a 0x15fc2be886688ab 0x15bc317876d0622) (w 0xe561ca80208c5f 0x204e3ba81290206 0x115428a81290729 0x145431787751026))))) (q (q (q (q (w 0x4a40378503044a 0x30141cb828707ae 0x316a143c39704ee 0x52457c439583ae) (w 0xf5e16f88fa872f 0xb5c0e582df11f9 0x6dc146445585ba 0x18be57c82868a07)) (q (w 0x18ba34ac69505ad 0xf8c31c48138292 0x199c4088cc308ce 0xed41db87f90c46) (w 0x5dc4d985d70fc6 0x18bc4098bea876b 0xf8e3f7830c876f 0x10fc1e184450d3d))) (q (q (w 0x4d4254462f8886 0x116c04784670e16 0x12a61b9843f088a 0x1d8a34fc5710f05) (w 0xebc58244a98952 0x2b6a3f7c49f044a 0x127c1b9843f088a 0x219a409c06f044a)) (q (w 0x2216222845b11a6 0x10fc44bc36b0cdd 0x12a44098225110a 0xedc03782870252) (w 0x110c1ec87828953 0x23c59d836b0ae2 0x4a4006876300de 0x48a409c4a9076e)))) (q (q (q (w 0x1fbc03748fb82fe 0xf64442843c923f 0x1db400685710f7a 0x12a41db8287123e) (w 0x12a60378813044a 0x74430b80e50549 0x17740ca85df02f2 0x26cc3398221043a)) (q (w 0xebc2358705160a 0x127c392877d0eee 0x4bc03782730efe 0x1bc41da86e4854b) (w 0x21f415186f70dce 0x1f8c2e9843a876b 0x844b481770786 0x4a407183b50206))) (q (q (w 0x4bc43e82910a06 0xedc152814300ce 0xed6254812900de 0xc3431187e319cd) (w 0x4bc1da88d30a07 0xedc1528143044a 0xed6254812900de 0x344428897166d)) (q (w 0xed403782250fde 0xa1c1db84a9054a 0xce41fc42a58252 0x119c333887b076b) (w 0x10fc01083c3088a 0x1f0c1b989330886 0xedc3b781290ae2 0x140a254c2a50f76)))))))) (q (q (q (q (q (q (w 0x1ecc3c7872d15ae 0x5e43f1866705c6 0x1f8c33389c1011e 0x50c38b808f02f2) (w 0x1e0403784a9025e 0xedc152876f0252 0xce464d80208953 0x23c37d86b701f6)) (q (w 0x1c5c1718b93153a 0x10f41b5844508b6 0x15c43e183d90886 0x343b781290f02) (w 0xb8c410886c8a07 0x4fc29987170a6e 0x33406a85710f86 0x12a4006850301a6))) (q (q (w 0x4a43c0806f050e 0xa943dd83b70ede 0xa960cb8a9e850f 0x13dc1dbc1db1345) (w 0xa1e60282868953 0x2b52281c3cf0a65 0x95416e45d3820a 0x116c21e45df83b2)) (q (w 0x1bde19c87e08c2f 0x2dda382c1051935 0x1f8600589bf06e6 0x1d24409c4f713b5) (w 0x85c11682250dc2 0x116c38d83af10ba 0xdcc3e6843f088a 0x1e143f087730ade)))) (q (q (q (w 0x16a453b8ac48fc3 0x21c19c8a1f0d86 0x188c31588b710b2 0x11541f1830d0342) (w 0x1e4c3988749044a 0x3405b87a10f7e 0xb7c2ef82dd0396 0x1f84006869504aa)) (q (w 0xa1c3e281290f0a 0x287c45c86c28343 0x10f4221844506d6 0x340d0899f07b2) (w 0x1efc3e287a10fc2 0x1d220d0c129050e 0x18b41868225180a 0x2aac2228a1f0ce6))) (q (q (w 0x267a3f0cd6305be 0x1c7a347c7e10d1e 0x326c4cf45df8bbe 0x1a3c00681050bbe) (w 0xa1c3c287c50342 0x177e5fa81a18252 0x23c5c3864d1729 0x1f7c186468f844a)) (q (w 0x11bc0cb82170912 0x13dc63b82150422 0xce450a868f0e92 0x1cc413987a1075e) (w 0x272a347c7bf0f6e 0x10ec195893901c6 0xb8c34783d3122a 0x17c03281430e36))))) (q (q (q (q (w 0x4a43c287c500ce 0x65c37b830a8d1f 0x1e84145828f0522 0xd2c3df81290f0a) (w 0x14d438d846f05c6 0x34c06680d5027e 0x15bc3e6868f001a 0x6842ef8773133e)) (q (w 0x68609482870f0a 0x1b7a143c09118bd 0x2c3c34a42e398be 0x1a3e1318b348bbf) (w 0x1a56615856f1259 0x1bde3c3844f0e15 0x19ca38fc4f31101 0x10c454047498fe2))) (q (q (w 0x134627784e509a2 0x1f7e06980d50a69 0x6823f0c3ef134d 0x1a7c3b147f1938e) (w 0x2c40208c888d3f 0x1c404880ab01be 0x112a055c233050e 0xdac35b40b18792)) (q (w 0xa1e2a3850281bf 0xf2641b822510d1 0x165429b82df10d9 0x2b603c80ac8897) (w 0x102a281cb6b0715 0x32d426a482186ae 0x494133812a90db 0x99e498874e8257)))) (q (q (q (w 0x23c3bf8c970e9d 0xb4014840e90fb 0x225e03f86e2910b 0x2d4245cc07f0bf1) (w 0x222c23448d3853a 0xec44318a249117 0x19c61c68670923f 0x20f2496c0eb0d59)) (q (w 0x8cc10949a38682 0x286643981769397 0x299a1dec2330779 0x26ba514c4e509de) (w 0x65c01a49af820e 0xc6e0c1831a945b 0xc3a41dc83b0f01 0xec45044a379152))) (q (q (w 0x291e0d78b2e9413 0x126a52ac8c10bf1 0x296627c8345035e 0x2e7252ec0eb1629) (w 0x2986185821705be 0x299e1c883870f9d 0x1d6a1f5c3eb0fc1 0x338a3f0c7bb033e)) (q (w 0x21cc58a4a71844a 0xc3a546c0eb10e7 0x67c5464a6194c2 0x2b162728bd0956b) (w 0x20d21dfc3bf015d 0x32ba41acaef00ca 0x2ebc1454ad58fca 0xa410a4ad78492)))))) (q (q (q (q (q (w 0x2b7e12a8285001a 0x1ba570c02918e5 0x18841fc4aeb8422 0x2bc60cf81588c43) (w 0x1d6257cc87707fd 0x5ea57ec79b0aee 0xac0dc4b099182 0x1d4c64b879a8373)) (q (w 0x1fc5848b86961f 0x1e7c3e187bd189e 0x1fc0bd4b098dbe 0x2c4e1d787aa9623) (w 0xa4410b833d00dd 0x2c5e1868caf0616 0x2c6e1568bff0acd 0x4d45b187e502f1))) (q (q (w 0x2cb604783a49653 0x2762597c3b9013d 0x10942354b359182 0x2d365b784b69697) (w 0x5ea5b1cbfd061d 0x2c08541e583ca 0x2e43184b6d800e 0x4c0e243e587ca)) (q (w 0x5e405e804903de 0x1f40bd809d013e 0x740dd8b5a8027 0x7fc0fe80bd00a6) (w 0x1774443817b02f2 0x27e27889828093 0x2f400e80530b51 0x2c540bc81ff03fa)))) (q (q (q (w 0x7604787e31012 0x71600486750695 0x18b418780490619 0x45405c81768093) (w 0x62c0ff40b981ca 0x18b444383468317 0x4b615a812c83df 0x1d721a3cbf30169)) (q (w 0x10443cf4631852e 0x1ef233ac0e312e6 0x1e7c01a86c3035e 0x19d437e84150076) (w 0x38c19985dd116e 0x26cc4d486730cce 0xebc03d806f08d6 0x1b7c3d58b3b0cde))) (q (q (w 0x3448987c313da 0x185c09f836b025e 0xfc4197832d122a 0x202a33ac3e9068e) (w 0x340c66349839882 0x104c37e87ab0f92 0x292c5c849ed882a 0x21ec3de88cd0eba)) (q (w 0x19cc33383390bba 0xebc037846b1352 0xd641b287c30cde 0xdac1b7833112a6) (w 0x292e3d5879f0cea 0x14343a3866f0f85 0xdac16e81d9099a 0x133426382dc899b))))) (q (q (w 0xdbc06b833106ca 0xd1c05a83db0872 0x19d441187ab1496 0x1fe4311869681af) (w 0xa8c1a3c5d70fc6 0x1f0c52c8982899b 0x254c261806f001a 0x4bc58a843d07aa)) (w 0xe2426d87ab02ee 0xd2f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,14966702233),(9,389328223537849340062758766730645495627793),(12,117660227911766),(14,15238852613418789494818),(15,132506990543024),(16,117660630597718),(17,12987588791864161697846),(33,66800826302568819349110920),(35,139104395854000),(36,1072086299601892661888882589710),(37,139104395952245),(39,1139547611231649980),(44,76472675504782428916056208),(46,76473745668169972097417368),(52,133605092581515),(54,1121523314298642585),(55,1425454),(58,100615582834826),(77,227053110976534),(79,1121528813870252208),(81,9297861653862830751758),(85,596739995343826685928989139083),(86,515044717463179285298995609736),(88,19109680895795185690677187267669344262),(90,16913416378),(92,1288183428814151699),(96,1022572930636004262534762217506),(98,34457485285851971472023562),(107,4908892835960073881051815801340018),(108,133055873171542),(111,111605128052750),(115,8966153550553824026798),(116,123615100178949695544115210),(120,16980517069),(134,117659959230615),(135,139103389196475),(137,106115153797167),(144,3210026235790281293849),(147,97309933486102),(148,14899749047),(149,972865490711134344),(150,7969862722541807894664),(158,102814874558598),(160,96723363809133160428929071),(172,16624574905800796888285198),(173,1004403328727646255),(174,1049458024551973016),(176,136905506881689),(178,138555110080632),(180,6789122481387425939592),(182,9335174031760305217729),(184,9187564047075007463600),(186,463918592119980049),(197,91280651564806763794784270),(202,1819509227992186914),(206,1085490119501545617),(208,74962256289212361784475745),(210,10846928735012546469894),(211,10847144907794660253702),(212,1693419987324641335),(217,1292595222442278960),(220,126456052375695),(222,7302553858654636807934968194465862),(226,69521425950584441463292051),(230,8892402621749917253808),(232,14942159963120948363279),(233,544997684231807032),(234,1342104577746755594),(242,216198623455789070),(245,1292624905967648790),(246,8965964399367662289030),(247,130872972157190267312922638),(249,132505379938449),(251,871547268674304293575317798940),(252,118209782145162),(259,139101174423728),(260,122057670385831),(263,133603280773274),(284,13097638688033935319074),(290,34458075451054093767082002),(291,1378164162030886930),(304,138554707198038),(307,9150449851754151936057),(309,1288077326143430681),(315,138554572750960),(323,1139544310817661106),(338,12282150951),(339,157788307988509),(358,1589801458478759958),(359,86322065784966),(369,73148904205551995882192912),(371,139104395681975),(373,105565599539264),(375,307039355139028683867243692060),(388,126456320385126),(392,4464634545524142039088),(397,869298093920854161),(404,102816619372694),(411,1139547611231625431),(414,1040432681274704047),(415,8523395679932774949014),(419,10589570629969407123512),(420,122608969900166),(421,8486502191235264069766),(423,9150404801458388541468),(429,133606300901577),(430,14905428604010761609222),(431,133605092892873),(432,136355549880529),(433,157234122432526),(438,181424519471114),(442,1598832846251032610),(448,61151628041330302333717630304372506634),(449,1540295401709166614),(453,133605160050886),(455,139104395690141),(458,102816284008587),(459,139100771770507),(462,999917328870719511),(474,188023401275474),(475,130857051742347),(477,138550948528144),(478,1085494517279613073),(479,594272881453273220781851115656),(484,4169256925423617753102),(485,1522279351851835410),(491,226512079429680),(497,2398346971951317467174),(498,16617236399593237087901235419493253126),(501,8486502194534135013576),(512,1121530463943147702),(513,752127529204236302),(521,136903762043084),(522,119311441690777),(526,134156727894201),(528,1400667318371532822),(530,1089950282312065105),(549,76473598058191879439654968),(552,105565599457344),(554,56523849801464234482458638),(559,93698687838172068329078806),(562,37783396483986388673069136),(566,8929224051753341321418),(568,23757471843),(571,136905507012792),(573,37480722217142522764345388),(574,139101174235289),(579,1612380482799722566),(581,133606300901530),(586,76473413397078220654100624),(595,136905507012824),(596,15168037003),(597,139104933011682),(604,1139516821147566234),(613,138550948593688),(614,10589570629969407123481),(616,139104396001435),(619,1139534964297646235),(622,136351925117048),(623,122060556353741),(624,1071983720075436198),(625,995407130697097386),(629,139104932995265),(639,16309305533),(641,8966158070098450612428),(647,106115422691473),(651,1139544311354327223),(654,93696068076206599713513494),(655,1860049875002777687),(659,122060555894859),(661,1085473625417654417),(669,1693419988063002680),(670,869297544366366874),(671,1675407238955417684),(678,1139547609755197624),(680,8855274904080005603375),(684,106115422945456),(688,106115154313373),(697,224308694499386),(699,391843957598208014),(705,1094477526137757862),(706,12483272800),(709,24763965520),(718,14351864145614343323654),(719,106115422945463),(720,14647012050793696149510),(721,1747451633954258978),(722,282280554242609088729612304402),(723,14942159955973048975366),(724,15089733908562725388294),(725,1842027226129039394),(726,3449143),(727,3023169),(728,3514655),(729,3547451),(730,11179569179659203969038),(732,3350793),(733,3481873),(734,3514641),(735,47833453813785),(736,3449113),(737,3514649),(738,3547417),(739,3186971),(740,163425615864559321056148537350),(741,508966138500882524),(742,188022327369750),(743,106115489988761),(744,102816082411559),(745,968376736504135827),(749,1121530462063755417),(750,3547423),(751,6936818045462168944774),(752,1787984030600593442),(753,73450729886136376067539078),(754,19261169761),(755,217711624732730),(756,8228094636420488282251),(757,3186983),(758,102816619552915),(760,3186987),(762,16980476089),(763,219910647988282),(764,157233853964302),(765,16980517049),(767,3481903),(769,34155991687194967395319822),(770,3186995),(772,1819518576525467666),(773,3055923),(774,9187577548526832779416),(775,1085497268072161446),(778,3547447),(779,1139532765609566362),(780,12322934004627232448526),(781,3416379),(782,1693419988129865753),(783,133057014005819),(784,3837386691975114801222),(786,133057014612080),(790,3547457),(791,8191264180520675368982),(792,8929043853335708835897),(793,222109671243834),(794,307039356319737415769300418588),(795,3285347),(796,14942313105852063088706),(797,15052993570294320398402),(798,3187019),(800,139104530260151),(802,1085473625686122641),(803,1080990361923018823),(805,43985431379982),(806,3514703),(808,3187027),(809,139104932790425),(811,1121530463271854264),(812,8855473044873369821198),(814,999914580024598730),(816,16175087821),(817,139100771729562),(818,1441187618846343197),(820,1139543212379734217),(823,62128917135407),(824,1085498366912733360),(826,599230082514657455630240006258),(827,34456821090471478885957638),(828,117659421818895),(830,139104530301141),(831,2941263),(832,9150670557827942711496),(835,9298275991627162722397),(838,102816082608270),(839,16980345011),(840,4464634531228745654297),(842,1135033562417520711),(843,26127163149157825726642508055803533165645743931414),(844,193531027005537),(845,963849490866233359),(847,133053793386560),(848,216198623455821838),(849,100617327452256),(850,8228076619823022727334),(851,157788039610424),(853,544999333096554552),(854,508960090381213718),(855,188030850195478),(858,133605831123122),(859,40686628061198),(860,16175128798),(861,123623216985055448724119566),(862,4464621029226963140625),(863,139104932790455),(864,1585406169941024832),(865,12322934004627232448586),(869,6936818041062713122950),(884,9335174029561080512725),(891,9298023790046486437952),(898,1094492919233200275),(911,72846599211377172497481862),(923,12685074598),(928,136905506832571),(929,846779544618852499),(930,1589832798117167152),(932,194075681103928),(933,999910181373714586),(947,138553901662310),(999,129755929600175),(1000,1139516820946133137),(1001,436899746758737942),(1002,1080969473349263407),(1003,1504264404458881094),(1004,14832836817),(1005,1360113478899417105),(1006,3383655),(1007,133605830647955),(1008,8855473083357954695207),(1009,3383583),(1010,2629919),(1011,21542158358),(1012,8523265060698026549423),(1013,1616818657659502606),(1014,1117019159009239136),(1015,4464621029226963279919),(1016,9150621010532305518689),(1017,2941215),(1018,157784281120816),(1019,102816283074587),(1020,3449209),(1021,176479737282616),(1022,1445722008624889912),(1023,4464634540573453647920),(1024,1117012018828288152),(1025,8966194095595055407275),(1026,133606233923782),(1027,8781690611216795689130),(1028,3383599),(1029,62129655578721),(1030,4464621029226963402808),(1031,544999333096456248),(1032,1693419988130340967),(1033,96768768483467),(1034,53331682836494),(1035,7084297404314104045593),(1036,1585335794821365789),(1037,98416425255046),(1038,3481959),(1039,4464580488031405129753),(1040,8191327264458147504329),(1042,34155991790799201516257294),(1043,138552827338838),(1044,29058351118),(1045,37480722248663320230166562),(1046,133053390454808),(1047,56630687506446),(1048,828762948495417479),(1049,9335137990867450216649),(1050,1094478076094898315),(1051,1441214007528063023),(1052,62128916914198),(1053,8855301932278463569979),(1054,8191322754810400415879),(1055,94018646442031),(1056,1094477525801844870),(1057,1139543212044009646),(1058,3514711),(1059,9297861653862831333457),(1060,56630687686681),(1061,123314123386407213708361757),(1062,1914086472320417806),(1063,139104396050640),(1064,1139547611231568050),(1065,1139543212849643722),(1066,292766964349321230),(1067,1121530463808848073),(1068,3514721),(1069,4169401060404111015983),(1070,29319845686888028321480733),(1071,3481935),(1072,31133049948863736691679246),(1073,157786428899408),(1074,10537361542),(1075,436899745752383536),(1076,1445681871819423758),(1077,3383607),(1078,9298240007915624022157),(1079,9335174029561080250551),(1080,1544765462205054998),(1081,252231818856939542),(1082,3449175),(1083,2810143),(1084,157785757630486),(1085,3383639),(1086,69520318997255801788555286),(1087,1292563883072307222),(1088,8486326530506415587462),(1089,1292563332980850710),(1090,999917878961627271),(1091,3547439),(1092,2810191),(1093,3579082725450802405390),(1094,9150548936445525671993),(1095,1040432131183337622),(1096,16980353224),(1097,2892119),(1098,1116998272918749241),(1099,138548129792015),(1100,963876435813646394),(1101,14315123807345938333762),(1102,1139547611231617208),(1103,1080982122230399088),(1104,74961592138866218084008086),(1105,1139516821147631770),(1106,131953274781743),(1107,101167351931027),(1108,1116992773347090489),(1109,73148129617964379319517330),(1110,12953297049),(1111,1085473625686343855),(1112,2250768520160596934678),(1113,133606502359210),(1114,2398346971951317434382),(1115,3383631),(1116,157233853964305),(1117,133605160050823),(1118,9298280537558256320614),(1119,1139547611231748312),(1120,2744607),(1121,9187528005075795230806),(1122,133606166577322),(1123,72846562344924362912047160),(1124,47833453633550),(1125,14228742344),(1126,1044962120432017583),(1127,1040432130981970062),(1128,8228076619823022727303),(1129,589329282504743856253903773718),(1130,8929061886975671803965),(1131,13208413754460270542886),(1132,292764765326065678),(1133,7563885732483294199948),(1134,8781492448984833335435),(1135,216198623187353614),(1136,9150670558927857172656),(1137,1035930179346415643),(1138,133056343523430),(1139,842274297670213779),(1140,1085497268072161425),(1141,3481969),(1142,1441187618644942865),(1143,103366643761203),(1144,12550873242),(1145,103366643605651),(1146,7626493056676983223124225614741570),(1147,247607956756593337525648572422),(1148,1693488165703065656),(1149,55616380669045303128760456),(1150,2398346971951317467150),(1151,1116976274834137143),(1152,14832697501),(1153,102816351076506),(1154,13208332681418425950255),(1155,31435871654542306642878486),(1156,130857051480203),(1157,11806461178466844139537),(1158,1693419987928932408),(1159,842269348726972551),(1160,1139532765609959624),(1161,139104597450972),(1162,1139532765609935048),(1163,2398346976349900914710),(1164,1504255606821888014),(1165,139102986403957),(1166,139101174423712),(1167,53332488175633),(1168,16980476124),(1169,1103514963975757970),(1170,1094496770007425226),(1171,106115422896285),(1172,131953878524016),(1173,1139544860908855483),(1174,4169401060403439853593),(1175,1099011913835569335),(1176,1116998270905163831),(1177,133605092835482),(1178,3449191),(1179,999917328870465671),(1180,8191349782456284315798),(1181,1139547061341593814),(1182,12483190880),(1183,102264246001680),(1184,122059885076619),(1185,133053390389264),(1186,102264782872600),(1187,12953452704),(1188,16241868896),(1189,1094477526070509718),(1190,136905573728361),(1191,1094477526070542490),(1192,13577312604388260847663),(1193,139104395927756),(1194,119311374540934),(1195,193521630584849),(1196,4169450602750603173935),(1197,1094496769738989718),(1198,139103120760986),(1199,29058318350),(1200,999917328870744214),(1201,12550750362),(1202,869295345208918169),(1203,12322934004626560786446),(1204,47834258948118),(1205,19261038684),(1206,1818670),(1207,16175054894),(1208,122059885224090),(1209,157236001456153),(1210,132504104468526),(1211,25300221966),(1212,138554572169328),(1213,134156727935186),(1214,252231819058135054),(1215,1139547611298758872),(1216,1441220604597829661),(1218,16980533405),(1219,23019135056),(1220,436896997980028950),(1221,138555109081203),(1222,8855473062466562695215),(1223,931027632500577751654765961241),(1224,16443203754),(1225,19261038672),(1226,53331682869262),(1227,6509772817),(1228,157234122432534),(1229,47833453641753),(1230,136351925076083),(1231,136355683713144),(1232,1139540462862303411),(1233,8191322754810601742471),(1234,106114684551321),(1235,8486502191785355919560),(1236,53331683262534),(1237,102815746965565),(1238,134156727894231),(1239,8191327264457543311495),(1240,47834258915342),(1241,53331682869270),(1242,1121530463943065810),(1243,64684468167423723425685638),(1244,47833453641750),(1245,47833453879322),(1246,61057026490673648194666635),(1247,1094477526070411403),(1248,23623114825),(1249,563003284097794077),(1250,1139547611231781084),(1251,1974494),(1252,869297544769020057),(1253,8892402596457726746766),(1254,103366643826845),(1255,136905506832567),(1256,23624130657),(1257,869295894964674705),(1258,999917878962176135),(1259,197368176230422),(1260,1504264404458881038),(1261,1071953480082661515),(1262,138550747488352),(1263,1657386792527863856),(1264,4464621029224815648793),(1265,134706483708114),(1266,544999333566357584),(1267,16309305554),(1268,15089945614032249954338),(1269,16309346514),(1270,599228571172856895382741327932),(1271,508963389251969106),(1272,1139547611231781064),(1273,157236001693722),(1274,133604824416456),(1275,13208413754460270772294),(1276,62128916742166),(1277,436899746759131150),(1278,71939609680746622754275463),(1279,136905506963639),(1280,8781695141208057888968),(1281,136905506963643),(1282,1139543761531543739),(1283,157236001693710),(1284,53332488568849),(1285,166029410254886),(1286,114905475268678),(1287,53331683229710),(1288,999914579554689163),(1289,20334911585),(1290,436896997980028953),(1291,121510599155912),(1292,252231818252861462),(1293,1396163716999209010),(1294,1121502422705299632),(1295,193521630584924),(1296,1288132309711970321),(1297,544999330948808729),(1298,19193348113),(1299,11806425149669825175577),(1300,139104395796656),(1301,1139540462862344379),(1302,7305586271207541497895),(1303,8523395679382683443335),(1304,133056746307754),(1305,238048629981240),(1306,139104395927753),(1307,11807033199947460124720),(1308,999917878962077719),(1309,8781442908838840983698),(1310,12655605966224876904504),(1311,277330306866276256178097160226),(1312,133605428494551),(1313,86749319959964239933218841),(1314,118207768879242),(1315,8781690607368437637255),(1316,139104597278905),(1318,122060556288027),(1319,1071983718196101225),(1320,122060555313227),(1321,122105197422657603369189401),(1322,184171888844814),(1323,999917328870269063),(1325,113652309244507547402813512),(1326,157233854144537),(1327,8892402627248079315142),(1328,96722847061618768717815864),(1329,1085473625686147217),(1330,1085498367919333575),(1331,121509793718447),(1332,8892402627796627103889),(1333,1094501717608415436),(1334,133606502359242),(1335,1139544311555875029),(1336,1360149214235320362),(1337,139104530219186),(1338,106115489857689),(1339,183624683593798),(1340,7261830577983853547571568783458310),(1341,1012735900393173226457181380626),(1342,12619095225769386475590),(1343,1139543211641413819),(1344,16980517084),(1345,133603213631627),(1346,193522435891229),(1347,3579082717203458818077),(1348,28790497360),(1349,139101174431904),(1350,252231818856939545),(1351,8966117537701804040339),(1352,62871706699349633019265160),(1353,139104597278907),(1354,133605830877331),(1355,139104597409985),(1356,8892375605650314936494),(1357,21542740060),(1358,4464548965583463874585),(1359,12282282134),(1360,1949911),(1361,1094492920508293259),(1362,1974487),(1363,9335119975917305544858),(1364,1892574),(1365,122060556165259),(1366,8892402614601480544361),(1367,1094496768799236243),(1368,120960373448843),(1369,16242204894),(1370,463901551636111385),(1371,826968127563246703680042491922),(1372,1139543210836107409),(1373,139104932954299),(1374,2028404383865780406318698835558406),(1375,100954161410866409458188302),(1376,136903761952921),(1377,1121502421899804825),(1378,139104395788476),(1379,1892567),(1380,1139531666232508604),(1381,1441220604597854264),(1382,1139540462862344349),(1383,139104932921527),(1384,139104932823227),(1385,563016480116449336),(1386,1292595219824869423),(1387,102816619511958),(1388,136905506881719),(1389,508963939007823920),(1390,8928926761944420720733),(1391,589315982734222566295573029002),(1392,8781474434036232544391),(1393,1121502422637977753),(1394,139104597016685),(1395,157233853972505),(1396,139104395952333),(1397,1071953479747092526),(1398,1040432681274515591),(1399,1094478076094898330),(1400,31131869222130632009891854),(1401,35738087718959),(1402,139104932790456),(1403,252231819058159630),(1404,1292580927314640918),(1405,139104530301116),(1406,69521130654015936266649614),(1407,626472924403076050965243756749),(1408,106115490054193),(1409,508966138030718993),(1410,508963939007725616),(1411,9003105600339402604630),(1412,73148867559786017358495766),(1413,116009685147786),(1414,1071986467243679883),(1415,569517102317626487904107937806),(1416,19193315345),(1417,133048558297169),(1418,19193520150),(1419,11806956639300933394492),(1420,102816284008602),(1421,136903694672038),(1422,102266796220470),(1423,1445681871819456526),(1424,15089733922307694616582),(1425,14315123796898765725730),(1426,8781672607813335302286),(1427,14905419607257471377442),(1428,292766414593564686),(1429,103366643802269),(1430,183623811121199),(1431,82211125134830995513655304),(1432,103366643802266),(1433,133606166700245),(1434,1292595221972467726),(1435,122060556288147),(1436,133603280773290),(1437,62128917135374),(1438,1094478076094660755),(1439,106115221422237),(1440,1094498966815457414),(1441,103366643761299),(1442,27649646684),(1443,8006855301971831169081),(1444,1139532765609918618),(1445,1585400119405985889),(1446,8855486620552499224726),(1447,1657454962584191024),(1448,589329282504743856253971128342),(1449,114912589840528),(1450,1040449725516693654),(1451,133605831139506),(1452,16309305559),(1454,1040432681274695830),(1455,64684099083895969310842941),(1456,71939609680754869359984774),(1457,626454483561325360477209296944),(1458,8781668103664690380938),(1459,14351864157160289263626),(1460,1441218405574606903),(1461,1040449725651321031),(1462,117657945956491),(1470,1035927976296177703),(1471,9335146998065966678170),(1472,9187564047074940698790),(1473,1135039063466459306),(1474,130857051988138),(1475,1504258906229702670),(1476,1657386792259166225),(1477,131957033582809),(1478,134705141104736),(1479,96218408665227),(1480,188022327492663),(1481,1080966175620202523),(1483,16912220219),(1484,16912957536),(1485,8929021365024385925136),(1486,8781496958631842013354),(1487,8781492448984833540251),(1488,133605830893746),(1489,842269899086971035),(1490,157236001628185),(1491,8781690634858845749382),(1492,1094505566838505638),(1493,1035945574924869696),(1494,1094505566905884838),(1495,12550873258),(1497,22482264144),(1499,139104396050608),(1500,73450730043779953600913542),(1501,23623114769),(1502,127558852591782),(1503,1139547611231781052),(1504,1035927975692394550),(1505,106115422945440),(1506,106115422830752),(1507,1071980969685639343),(1508,134156727500947),(1509,67103352950441142543122578),(1510,8523413698176957669511),(1512,139104060244156),(1513,138554706690072),(1514,1121530463741853880),(1515,122060555919499),(1518,4612231005113952993336),(1519,391858252927287366),(1520,139100771664029),(1521,1139516821147680944),(1522,1121528814205984944),(1523,1139532212565377168),(1524,914332989407846546),(1526,139104597450940),(1527,15973720219),(1528,102816082534554),(1529,999920077649698973),(1530,12550627462),(1531,133606166700233),(1532,136905574211810),(1533,139104933011687),(1536,8597218688323234226386),(1537,1071953480082833547),(1538,1818799),(1539,118761685827734),(1540,586850076478031976435410927754),(1541,15503966383),(1542,122056126210131),(1543,102265051635847),(1544,16443203759),(1545,132507124736170),(1546,1080963972637270070),(1547,7969822190145430036616),(1548,23623245921),(1549,9187397371002807853192),(1550,119311374590104),(1551,139101174431920),(1552,1134986279256858705),(1553,702640713217220636),(1555,391843957598208026),(1556,136902151209120),(1557,1135033558256771143),(1558,74962293209700666021634215),(1559,9150666055327894225062),(1560,1044962119425318983),(1561,9298276032309361516649),(1564,1071986468854382766),(1565,9003105614086855344295),(1566,136904768463032),(1567,79172421288017),(1568,9150675058121249792105),(1569,1071960077957988527),(1570,139104597016733),(1571,819740354534367366),(1574,103366643826731),(1575,1089950282312196177),(1576,103366643810479),(1578,15089733908563463725062),(1579,999920077112828061),(1582,6789226074074460078218),(1583,1085463728873414798),(1584,102816619511965),(1586,842270998262898835),(1587,1094477526137757831),(1588,102816686727318),(1589,842274297670328455),(1590,118211594469526),(1592,4464634545523403456529),(1594,842274297670394009),(1595,124258371362986),(1597,1040432681274720431),(1598,25233924197),(1599,11437499272096421175318),(1600,103916131205270),(1602,101167352037523),(1603,1139547611231748280),(1605,1139516821147631786),(1606,139104396001450),(1607,1139544861982597307),(1608,117659959230487),(1609,963872585039691799),(1610,8486186851289478258711),(1612,9150620988537844391975),(1613,133605092442262),(1615,183623408468015),(1616,1504258906229653551),(1617,1396163716999208998),(1620,139104530219195),(1622,292764765258956817),(1623,1441214007528095791),(1624,1441187618913443865),(1625,12550643758),(1627,1121502422369714342),(1630,16443203767),(1631,122408351372412926619615298),(1632,26391433494550),(1637,139100771704989),(1638,102814740267142),(1639,123315045737123898500644930),(1640,157239760052279),(1641,103366643630227),(1644,11843372707403870634032),(1645,1360143716006101039),(1651,19193520154),(1652,102816686727191),(1653,1121530463808970936),(1656,1396207697397170198),(1657,1071953480082833423),(1658,16175055023),(1662,139104530170013),(1663,963832448436281361),(1665,21542871137),(1667,16980516957),(1668,292766964819116057),(1669,1585405616964206689),(1671,644050484868808726),(1672,1139547611097522352),(1673,133055269781590),(1677,13208332681419566800943),(1678,12550856861),(1680,1139547061072363632),(1681,292764765326270486),(1683,1292558934397468686),(1684,211692274780913678),(1689,100617260572822),(1692,12550791322),(1693,12550619182),(1694,53332153016342),(1695,1000285777286424599248549101582),(1697,9298239962829606625341),(1698,194069641224206),(1700,1585405617769676897),(1701,131951059804241),(1703,1103503412861607992),(1704,508960088569380912),(1712,16980074653),(1714,1139531664621789354),(1715,193528878342224),(1719,133055269281878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x98c411c2690515 0x260e18582df0b26 0x1fe442c81f70ab9 0x1d744c186270c56) (w 0xd1c34b80e301d6 0x5343c887b50546 0xd343e487ab0aea 0x105437e86750662)) (q (w 0x7de06b89210712 0x45c008804d07c9 0x17142fc8177022a 0x1aac359837d0bba) (w 0xa74075855d101e 0x4a42c9875d0a6e 0x1bf40fb87830602 0xe241988415069a))) (q (q (w 0x1e443da87c91242 0x35c3d586750e5e 0xd361b7841283ef 0x1f0a0fbc0d703ee) (w 0x2cc43a3866f138e 0x2a721c4c7ab06d6 0x1e0c337c2a317ba 0x1f241c482df05e6)) (q (w 0x105420986fd0f56 0x1f2c05a814506de 0x2d206bc0d703ee 0x340c41b41f798ae) (w 0x1a5e07588388713 0x1bf43d581290eba 0x13a427284150f86 0xc0460285950e8e)))) (q (q (q (w 0x19d406b846d03ee 0xb7c48d880e9307 0x1f2415189ed075e 0x104c3e186fd0f56) (w 0x165248dc953082a 0x1e0c48d830309d2 0x35c0fb846d1306 0xcc206bcbd70cea)) (q (w 0x10ec21f83cd09ae 0x163a0fbc89108c6 0x741eb44d78aa6 0x136c1bd863b0b2e) (w 0xe8c283850506a2 0xf741f68b13165a 0x23c024869d0c9e 0x1ed43c8872f044a))) (q (q (w 0x72c52686a086a3 0xf5e26d836b1462 0x7f40bc82c90ae5 0x1a4c44385dd003a) (w 0x1e441eb85050d3a 0x283a1ebc3a30e5e 0x182c1234675875e 0x16b4651453f8a7e)) (q (w 0x89c3ed460b8bae 0xce446787bc8d27 0x21ec0bd83fd00f6 0x1f6e33986670bba) (w 0x246e5428c610e31 0x1eac37e80ed0fb6 0x76448d498383b2 0x159a48dc575016a))))) (q (q (q (q (w 0x11d41db49ed9322 0x239c5ae800d141f 0x1e0a525c5991062 0x292c14882af1302) (w 0x18b40718c610e32 0x260c48d86730fb6 0x2d423181d90f3e 0x7645d742af8aea)) (q (w 0x1e0c10b8d0e9237 0x12e419e88cf05be 0xedc0a4847505b2 0x239c525800d01c6) (w 0x7642cc891b1062 0x11342248638876f 0x3b43ed8d3d08ce 0x1e7c38c83b70dfa))) (q (q (w 0x1ed42318be10c66 0xaf415787cb0f22 0x3102157c7ab03b2 0x9a42a7880b067a) (w 0x16542c987c309b6 0x116c3d583031502 0x2a721dbc2af016a 0x1bf43e48593088a)) (q (w 0xaac156826904ca 0xce44cd86fc8c67 0xcf400687bd114e 0x1b7c4ed863311a2) (w 0x81c3c188d5132e 0x1eac231879f0b32 0xedc38c8135016a 0x2e6a1dbc2af0ee2)))) (q (q (q (w 0x1c6409a8a87132e 0x18ce10b844508b6 0x136c1d7858b0a09 0x18cc54089210f86) (w 0x2d43d583b7042e 0xfea157c2af0ee2 0x95463243b790f6 0x162e44483a684ab)) (q (w 0x222a319cae10215 0x56c3bd47db8762 0x7b609e81ec82b7 0x6c62cc81b113f9) (w 0x309a445caf902f9 0x153c4bf48d1826a 0x25fe1b2856491cf 0x158a133c8a904cd))) (q (q (w 0x4bc32549839802 0x27f621d8b4906d6 0x217c1ff8a51074d 0x3e42eb85d910ea) (w 0x4bc35b4a4b940e 0x293621d8b4906d6 0x1c42528c07d02f1 0x29663bd87690cca)) (q (w 0x2b862a78baf0acd 0xd5e50083570925 0x30ba249c0ed07f5 0x1fdc4b94a018b32) (w 0x1fde31685dd0616 0x2d6e136825f0a65 0x2dbe37280ed1621 0x334a5b8c69b02f1)))))) (q (q (q (q (q (w 0x825b9c00d027a 0x625bac145115a 0x13f42354b77828a 0x188c333855f061e) (w 0x13f62eb87e30ff2 0x9f400d804d1579 0x177430a817b04f6 0x111423487d30ce6)) (q (w 0xc2c16f81e902d6 0x2fc400c4abd861e 0x1d240594b7996ea 0x1d2622287d908ce) (w 0x3740b3807116e5 0x6417b817f16ea 0xc3c10f8abc80e3 0x2af623486730c5a))) (q (q (w 0xea405982171a45 0xa4415a8779157a 0x1d4c3c487270f32 0xec22280e30e7a) (w 0x2de45ba816b00e2 0x1e5c00c82f702fe 0x1de444687488167 0x306c0598c171392)) (q (w 0x1e5c0b581670726 0x5fc5ba801905ee 0x2ce06e80710076 0xa4415a87490ef1) (w 0x3740b58123024a 0x1e5c038803b0166 0x5fc5ba801905ee 0x4f43a1811080e3)))) (q (q (q (w 0x1c400c82f70052 0x70c2bd82ee8167 0xc3c185855f03d2 0x19cc335862d0ff2) (w 0x1e843bc84670d56 0x48c60d82b50522 0x59c22283930142 0xaf4393879902d6)) (q (w 0xbdc3cb817f029a 0x37405980710032 0x99461e407196ee 0x2ce03886f28143) (w 0x108a091c2b708ed 0x23c58f4125800a 0x14d209ec225106e 0x94427f82d7086a))) (q (q (w 0x642398aa902cf 0x8440dc820c8727 0x2c6421a85328373 0x640ec82511322) (w 0x5e40998b6688ef 0x1d4c3c48727161e 0x1c3c17485a30e87 0x180437985b100e2)) (q (w 0x7fc45a82950526 0x1e643bc82250792 0x1d4c0cf847f0e4e 0x113c49642938e7a) (w 0x2c3c10b8be30f46 0x61438786f31922 0xa4c5e187970306 0x1cf43a9847f0032))))) (q (q (q (q (w 0xd5401c42938cf2 0xee459786030392 0x89c0ff86010b7a 0x16c43a185b70f2e) (w 0x3d40cf81ff0c02 0x89c33c8b0f01d6 0x11fc39e82930daa 0x33fc00940398ea6)) (q (w 0x27243bc83c9116a 0x2c3c64880390e1e 0x1e2439387990032 0x18042d885bd08fe) (w 0xa4c36a822703fe 0x19e439e8753033e 0x1e6c1c98d6e8027 0x12543d140398026))) (q (q (w 0xe600c84fb0072 0x7260e5808f03c9 0x61464888390f2d 0x1cf400c80391786) (w 0x1c3c14a80b28073 0x324414a8d228167 0x1e6a149c7530de6 0xa4a009c0131552)) (q (w 0x894009873d000a 0x4e39e80390ef2 0x1e5c01cc3b908d1 0x21644ab87968527) (w 0x4c14888370c56 0xe021aac6d50e7a 0x3d40298c550c86 0x1c9c46c817903fa)))) (q (q (q (w 0x20243f182250f12 0x18a44758623116e 0x23c41b862b10b2 0xa443a9870f0f2e) (w 0xd54038873d0026 0x3d46488b1481eb 0x1cf441b86230fc6 0x21ca07ac0130522)) (q (w 0x67c15a83559922 0x1cf43a983930f36 0x3d43bc80130522 0x175c3fc861c8703) (w 0x19e457b817b0a36 0x1e7c14887530f42 0x324437980130702 0x3d43bc8013056e))) (q (q (w 0x3d43bc8013056a 0x3d61aa87528027 0xd5630a8c9104f9 0x1e7c1c0c4771809) (w 0x13dc53043938026 0x16de311849583b2 0x18a6274836f0f9d 0x7643148ac115c1)) (q (w 0x1bcc44680130cf3 0x643bc8753052a 0x1d0e1c9851504c2 0x23ba3a4c49d1711) (w 0x23be435827903b2 0x4c3bc87430b6d 0xbe447745b78032 0x6400987530b6e))))))) (q (q (q (q (q (q (w 0xe4c28a82610e86 0x16de1c080128727 0x6bc666474384c2 0x7645988b430d1a) (w 0x1f8c333829291df 0x1114097807b02f2 0x2e7411786d511de 0xa4e0ec8b3109ee)) (q (w 0xa4c23a843109b1 0x2cc416a87430d1e 0x76427b85b705e2 0xa4e00c80130726) (w 0x141413084db191d 0x5e42ec88eb0766 0x1b544c8812f04a2 0x22641178b3105aa))) (q (q (w 0x1a34106807b042e 0x4c15e81d909ee 0xe4e14981970032 0x25522dbcad10031) (w 0x12c45de85690686 0x11d45d7854d0662 0x299c149819703b2 0x6400987430b6e)) (q (w 0xd0c21484d88687 0x4c00c84f703b2 0x301423b87430b6e 0x4bc0bc43438026) (w 0x34487823c8853 0x13ec5988b4300be 0x764106868d0726 0x13dc14981970032)))) (q (q (q (w 0x97c58c44778026 0x1a3403d84770852 0x188c3f18293032e 0x1de41a1888d092a) (w 0x4e00c80130726 0xa4e17c89910b21 0x28fa1a1c1d91919 0x2b042b541c38386)) (q (w 0x22343fe89808727 0xa4a214c5550ef2 0x640ec826109ca 0x28a223bc0130f3a) (w 0x13665e881f3046e 0x143410b849d0ffd 0x1e8444684d90a22 0xfcc29b87790a9e))) (q (q (w 0x1e7427285910b2a 0x11dc00c82f90026 0xfce009879d09de 0x4bc222891f0f2d) (w 0x98c11a86630daa 0x28ac64785f517c6 0x1e7400c84e507e6 0x4bc5b843f38026)) (q (w 0xc3c17680b288ef 0x982059c753061a 0x10bc299426187e6 0x1524331892b07e7) (w 0xfcc10744d984a2 0x9842a4859304a2 0xfce00c82f90032 0x91c23886370c0d))))) (q (q (q (q (w 0x9e413e8485017e 0x1454583850d833e 0x27d22a6c7dd10d6 0x12bc239897b0cc2) (w 0x15ac286879a8ad7 0x1f74435849d0a2a 0x1e8c15e89810c46 0x15ae17b870f0ef2)) (q (w 0x1bcc2dbc0050b35 0x1d4c3bc856b052a 0x4c3ce83f304c2 0x6417881f50032) (w 0x1e8c54287968ad7 0xe04130460787e6 0x1e74277856b00de 0x5da1c0c26d0026))) (q (q (w 0x3244478812f0d4e 0x6418b8291056a 0x15ae3d08381093a 0x26042a6c54d0c45) (w 0x1e8c13082bd0ea6 0x1de424e801907e6 0x1b542a6890a8d4f 0x1d4c353870f00e2)) (q (w 0x127400c8261057a 0x242c36a454d8ef2 0x1acc387862d00e2 0x1e8c3a9855b0852) (w 0x10a63bc849d07e6 0x9ec02680c30275 0x177430a817702f6 0x171c2bd855b0d66)))) (q (q (q (w 0xc2c51b89811646 0x4ee00d86768187 0x5ec13d827d009a 0x188c3f1886b02ee) (w 0x1c9c3cc8c910186 0x145415e87530f12 0x641f987a304c2 0x22343bc87a1093a)) (q (w 0x14dc128854c8187 0x6413080c30852 0x310a061c88d0f42 0x30c214c06f09e6) (w 0x64009879d0ad6 0x2c8c187454d8702 0x91c34286050c5a 0x9f413c80bf0a1a))) (q (q (w 0x8e423840bf833e 0x188c242830f0473 0x2fc308886b103a 0x67c15e87270f32) (w 0x14361b78c56817f 0x2b04002870f0ce2 0x13bc00c85670c0e 0x1a0c42c80130f3a)) (q (w 0x7d4200846f090a 0xa4414a86f3033e 0x12742a688c3017e 0x1d4c00982610a2a) (w 0xaec1aa40bf8032 0x121418b86850522 0x100405f846f0ef2 0xe0424e82610a8a)))))) (q (q (q (q (q (w 0x15344618753033e 0x4c3ce84290026 0xb5205fc3810032 0x10a6128835583b2) (w 0x72c26a843905b5 0x1214342888703f6 0x944501874108de 0x230c214873d033e)) (q (w 0x127400c82610ea6 0x142428582170702 0x1426009879d017e 0x7ec30085b108ed) (w 0x11cc0b3454d833e 0x72c2a6879b0d72 0x8d412882d505ae 0x1e7413087530186))) (q (q (w 0x85c1c080190026 0x1ba05fc509017e 0x9841c080bf0852 0x1f8c51040bf8032) (w 0x85c16f830d0c46 0x1b54130801904a2 0x1e7411887790466 0x98412883550026)) (q (w 0x11cc54c40c38032 0x72c2a683558f36 0xbc412882d505ae 0x1e741308753046a) (w 0x85c05f80190026 0x1e721c0c0c30e7a 0x2fc130801306aa 0x188c4048cdb0186)))) (q (q (q (w 0x1e8c3a982370166 0x30c39e821707e6 0x22d2059c3810ef2 0x14ac64840c38d36) (w 0x9e413f8291046f 0x9e6009879d0ea6 0x67c04c82230185 0x1bcc14a80f48187)) (q (w 0x30c36a807180e2 0x1c3c0a2853d0ef2 0xea42348581089e 0x1e8c33984ef0a26) (w 0x64009879d07e6 0x1d4c0cf80b3017e 0x1c603887528187 0x1b54111869b03fd))) (q (q (w 0x221c3a9819f00e2 0x7cc277851280e3 0x88c2b286d50a86 0x26041868291111a) (w 0x1de4038870f05da 0x1e741f987a304c2 0x18b405980bf0026 0x9d458a40718186)) (q (w 0x4c11b879c85db 0x8dc15a80f4846f 0x67c13c82ed04fa 0x1f410040f58ea6) (w 0x1b5423b82dd0396 0x177430a807101ea 0x67c00c80c3110e 0x98412887970ea6))))) (q (q (q (q (w 0x11cc1ab40718032 0x1e6c27885130187 0x98405f80b300e2 0x6e2038c0130f3a) (w 0x4c3ce81d909e6 0x64038873d0166 0x1cf427985130186 0x98405f80b300e2)) (q (w 0x1d62009c0130f3a 0x263a00cc75f121a 0x29f2038c6230d52 0x19541fc83e10a32) (w 0xc9c1e38ab68167 0x22dc43d80c107f2 0x2fe19c846b0cce 0x70400881e911ed))) (q (q (w 0x5ec08b830f0172 0x11ac2dd866c8187 0x2fa421e40f5813a 0x8ec18b41c18876) (w 0x8de1248c8083d3 0x2fd411b81ab0bbd 0x92414742378356 0x30c1854237846e)) (q (w 0xa42e989b68187 0x17c1694261846e 0xa4130800d03ae 0x99411b82810506) (w 0xaac11b82830d1a 0x9863f3830a83af 0x33320ebc1d70511 0x95416e81d70356)))) (q (q (q (w 0x2b7a0ebc249046e 0x856142821500be 0x1d8a0ebc1d903ad 0x7ea13cc773052e) (w 0x16bc4a841fb844a 0xa0e09a87188503 0xa1635082c311f9 0xb4e31e804506d9)) (q (w 0x2a42176c22515e5 0x9a418c4355870a 0xd0451c89f886af 0x1f0c27483cd0662) (w 0x35c3d5812f09ca 0xe160ec8c5e8703 0x32ba1e3c98707f5 0x116c62b42818502))) (q (q (w 0x2c4c4d987aa87e7 0xcc41a0840f01c6 0x2cdc06b83ed1246 0x116c21f812f0876) (w 0x28c427287c309d2 0x31dc1a8874681af 0x2acc51884e50f86 0xc043c1838107b6)) (q (w 0x10fc51880d70b26 0x116c21d8b37001a 0x35c60281de81af 0x1654180878281af) (w 0x166c3a384bf05da 0x1f0c3b8845b180a 0x203a06bc0d7138e 0x25b21a8c82d0546)))))))) (q (q (q (q (q (q (q (w 0x116c5644381811e 0xf6c2a9859287b7 0xd421edc30308b6 0x5ac03b817f075e) (w 0x267a1f6c99f02de 0xc0c2ca435186a2 0x38c47d442988b6 0xfc4cb89b31286)) (q (w 0xfb40978865075e 0x22b43b1403f8656 0x1dbc22d8949007e 0x14dc06b857109ca) (w 0x9bc13484290b12 0x1a5c037403f87b6 0xc6e094831b0e9a 0x1d8c1a8c3af06a1))) (q (q (w 0x20b422d80590636 0x250c14e8c7080b3 0x1d8c09481830e9a 0x13943b7805906a2) (w 0x267c29b80d70ae2 0x20b4214858904de 0x31142a78949007e 0x16619589a2807f)) (q (w 0x323a01fc303007d 0x12433940d784c6 0x9be0478225143e 0xc6e14a80eb11b1) (w 0x23c024864f07ad 0xd463da87910e5e 0x35e06b84e50475 0x1a821ebc25d0631)))) (q (q (q (w 0xb5409783db8396 0x2b540bc43ed88aa 0x11541f6812f05be 0x1d1423443ed844a) (w 0x29fc6a78bec8853 0x146c291869088ab 0x153c274839288ef 0x346a1c9c2b91576)) (q (w 0x12fe0cf808f0fd6 0x88c03e886911d9 0x3e457c8a068a13 0x7363ec81cc8a7b) (w 0x1536037811313b9 0x1bd22a9c4f7178d 0x156e3d38797105e 0x1e8c3808c2b0b7d))) (q (q (w 0x16262788b808ad7 0x16563c08d430619 0x16be3e382250f0d 0x16ee58a88c1193d) (w 0x16fe6a58c3f0f51 0x61a2e3c12f1355 0x23cc00645d39ac2 0x167e154859e8bbf)) (q (w 0x31ec101847509a5 0x17d410382630512 0x80e2c885990a92 0x80a269c4270a5d) (w 0x3fc5f3420385fe 0x10a66a584288c0f 0x1ec6a5886302f5 0x181c0064611971e))))) (q (q (q (q (w 0x3214103822f0c22 0x22bc48e828d01c6 0xa24347844505fe 0x161c60446078552) (w 0x61c06680c904e2 0x3412588a70516 0x164c2a48a0e8193 0x4640c3424b8b32)) (q (w 0x92c2c3827102c6 0x111421441198516 0x6b410b81190d1e 0x181c0d588af0192) (w 0x24741548207045e 0x58e10182ff09b6 0x1dbc08c824d0c3d 0x6ac0d680c902c6))) (q (q (w 0x81c457822f0c0e 0x80c17f891d0552 0xa9c13540c98b3e 0x46623187a10dfe) (w 0x8bc08c818512c9 0x113c09a891f0dc2 0x1fc07688148233 0x60437086ff0762)) (q (w 0x46438d85610306 0x1dcc3e684630f42 0x34ca08cc0c90b3e 0xce433a4163849a) (w 0x1dd41b1871c8407 0x1ebc28b89488497 0xbfc2cf87690ade 0x167c3b4856f0f5e)))) (q (q (q (w 0x10cc5868b0a854f 0x2e3a214c59916b6 0x32405a4517835a 0xa9c2cf828b049a) (w 0x1af437145878552 0x1af436746078f8e 0x1d9c303856f0ede 0xa9c2cf80c90232)) (q (w 0x4661178231042e 0x118c1e8811d02b9 0x2d44e78ad90246 0x47402e415d8b3e) (w 0x57435f854f080e 0x161c15483130232 0x276c03d80a280bb 0x10a42628b0b0422))) (q (q (w 0x166405a84ff16b6 0xbf439b82a70b3e 0x38c02e8207062e 0x22aa02ec2a90b0e) (w 0x1354276832f0722 0x17c064820500c6 0x20c4081800d0a2e 0x8c46428587054e)) (q (w 0x9340d68599067a 0x28e154805d18f6 0x126c26285910169 0x167c08586330062) (w 0x9341318c850fd2 0xcf42c380a318f6 0xaa402e81ad0b32 0x2f5408c405d88c6)))))) (q (q (q (q (q (w 0xc7418c826d0fd2 0x7d4154805d12ea 0x65c0718cc080bb 0x85c13182890516) (w 0x1bc17f820717da 0x1da45cb805d0552 0x1742cf806f0226 0x3261d983a48147)) (q (w 0x3208cc0ef07f9 0x138c347411d81a6 0x7a20aec2f51916 0xaa417e85610306) (w 0xcc018894a83d3 0x9540688802840b 0xa2c1328aee854f 0x123c2f1433d84ae))) (q (q (w 0xa3c19e87df09ee 0xa9e12b8009054e 0xfb2203c42508d1 0x8cc2894429811e) (w 0x126e0478048891f 0xe0a271c2490511 0xf345a4451790f6 0x148c5c84561865a)) (q (w 0xce452545879436 0xcc420989ae8c0f 0x187e1e9810a8c23 0x187a2efc8350bbd) (w 0x1d942e4461f87b2 0x134008814f0e46 0x2e408b81150586 0x17742e2830b02f6)))) (q (q (q (w 0x25a41fd865f0c5a 0x28c094414f81da 0x18ce63d80048147 0x249231ec2fb1399) (w 0x13d45d6467188c6 0x59669081648d23 0x1c7a34bc2ab114d 0x13e4523469b89e2)) (q (w 0x1af62778c128d4f 0x70a196c32d07d5 0xb4410a41c388f2 0x2c619180b0842b) (w 0x27f2055c17f0155 0x13dc10843eb9122 0x15543f8447983b2 0x158623185608d7f))) (q (q (w 0x71236ac2ad10dd 0x50c05541c5820a 0x1c7e20d88ba8157 0x134651813b1435) (w 0x17240268a068277 0x5c625681708e6f 0x1cf619c807f0a79 0x9ec1f380bb0a7d)) (q (w 0x3bc14e861d022a 0x1aa432f86150b8a 0xedc31140bb90f6 0xf9e59a817a876f) (w 0x100e04782170805 0x27ca0e1c2190385 0x177430a8a070276 0x14fe10b8cf28277))))) (q (q (q (q (w 0x42a3a1c29d0d55 0x321414680310812 0x12743f681970932 0x23ac2ff850103fe) (w 0x136c04783630bb2 0xbfc1038591042e 0x1c4400282a90b32 0x1da45c687a903d2)) (q (w 0x167c02e806f0226 0x44c3b48b970252 0x4a42cf805d00de 0xbc450e41298146) (w 0x1b5409441e98252 0x153c0b68ace840f 0x32da0b6c2070252 0x44c3d781290d46))) (q (q (w 0x1532103c16d00de 0x7a42c242a982da 0xa2c0718cc1042e 0x1ebc10381970552) (w 0x4a4158806f0226 0x2e2c2b2411382da 0x302c15882631636 0x4a465b811300ba)) (q (w 0x9b4104831682db 0x44c02e8c0b17aa 0x28c09482b102da 0x28e278817080bb) (w 0x44e3ee86950905 0x4a637682a30ee5 0x1f120b6c2790e99 0x5c63ad8781052e)))) (q (q (q (w 0x1e020f4c2a31019 0x1dec3bf878503a6 0xe8c4ec8c3e840f 0x9e614e81d28413) (w 0x2f22154cb110dad 0xa5c48b42b184b6 0xe9433f88d68a9b 0x1086210827e8b0b)) (q (w 0x167e155869718b9 0x1d7233fc0f90eb1 0x2852351c74d0ae2 0x25244168745875e) (w 0x115c49047539582 0x2d43a9879989d2 0x1f9e3cc80b48ea7 0x9fc2d3829906b9))) (q (q (w 0x4dc09c86151436 0x26cc41c8673058e 0x1f9c560882d1832 0xcec4a480f9075e) (w 0x1cbc3c887530672 0xdbc0fb435d8ee2 0x2aa4209841708ea 0x3c44a941f788c6)) (q (w 0x1ba3f4c0b50ea7 0x1dc415787eb85da 0x26223fec05d0f06 0x2aa44728339017e) (w 0x1d744a483af0ffa 0x1fa468987c306ba 0x2d43c8872f03ee 0xdec25080b083ef))))))) (q (q (q (q (q (q (w 0x147c4a8808d010e 0x1bc5c386c3076a 0x1c8c5548c0511ca 0xebc0fb85710ed6) (w 0x23ac333887b116e 0x15c402e87630cda 0x104c6898c1903ee 0x25244a9876f0fce)) (q (w 0x7dc2b880b50fce 0x185443d8586810f 0x306414a86730cce 0x344c4a4876f105a) (w 0x1f9c20989531582 0x7dc2b880b50ec6 0x1dba046c0870d46 0x2c605a84eb1072))) (q (q (w 0x2d422d8bd7007d 0x28c42748412807f 0x10fc1f4806508da 0x28c21aec3730876) (w 0x77e1b784e903be 0x344c41680ef0161 0x21c35184131582 0x15c40468c0500de)) (q (w 0xd740ef408783ee 0x21c4a4408d88ae 0x21e05a8c05011a 0x23611782b7183d) (w 0x18343a6868f18f5 0x1d8c0618291052a 0x214367854f011a 0x17742e2817b1622)))) (q (q (q (w 0x1db4339806f0c5a 0x285419c8c191072 0x1dbc4168c93075e 0x1c8c05a89531582) (w 0x7dc2b8876b0eca 0x21c4a484631a26 0x77a043c0b50f32 0x28c44ae8065180a)) (q (w 0x2361b780b509d2 0x9fc2f781bb034d 0xcec30a85a71436 0x4e416381370672) (w 0x11ac4d989890ce6 0x15c4397879101f2 0x11142e586248163 0x164c5f684db1292))) (q (q (w 0x158c13285f5093a 0x2d42a7808715ea 0x69e29183fa810f 0x1e1a0ddcb1d0ec1) (w 0x1a5431041df8ade 0x17400941f78ece 0x2fec25b40218042 0x974428433b8142)) (q (w 0x211464883fe86bb 0xdee19c84830d06 0xdec3dd85cb0f4d 0xab415c84ab08de) (w 0x12c41ae80210786 0x22fc44e849d06b6 0x119c52c435b810e 0x197c43d862d0cce))))) (q (q (q (q (w 0x1d6407786f886f7 0xf0c1bd83b507f6 0x21c0918acf06ba 0x843068291088a) (w 0x2fdc20f841706ca 0x15044e3844506b6 0x2efc26d8891010e 0x17d2091c45b010e)) (q (w 0x2272091c1230b1a 0x22440918c8706ca 0x3b41fe4123810e 0x1daa1adc66710f6) (w 0x195a1bdc7b90ade 0x1d9a250c0870a8a 0x13ae23784730906 0xe2a28fc3af0f01))) (q (q (w 0x201434a8021082e 0x2a8a2c3c0870666 0xebc13b462186e6 0x132c1ad80208c4b) (w 0x15a420f841708ce 0x12842c384451732 0x1774125435b8246 0x1bc0478a1f0ce6)) (q (w 0x166c2b7827709ee 0x271c1ad84451202 0x82125c1231732 0x281c071812f1936) (w 0x6ec04786ad02f2 0x21c02e8c0500de 0x2e6450f86730bba 0x1d8c137896c8943)))) (q (q (q (w 0x1d94391837b0942 0x92c13b84a19732 0x92e09189c7088a 0x18b433282b70f0d) (w 0xa442b78a1f0ce6 0x240438e8b990496 0x15bc4e38277088a 0xacc265424b8246)) (q (w 0x2d9c2d381bb01ca 0x5e43e980850116 0xb8411581950b46 0xdec185830f0586) (w 0xa442b787330f2a 0x19cc2ee862d075e 0x24b42654195943e 0x301415d81bb00de))) (q (q (w 0x9dc0ca878700ba 0x271c2228b990ade 0x656091824b06b6 0x1282125c23f11a1) (w 0x6544e38277088a 0x12cc25341238246 0xebc3b74195810e 0x12861ae889c86b7)) (q (w 0x1284560835d0c19 0x109c22b854108c6 0x18321aec0870246 0x109c29984a184ba) (w 0x195e091808708c6 0x159424e81131689 0x8422286570572 0x134c2378b9908c6)))))) (q (q (q (q (q (w 0x109c043897b0ece 0x21c2a2835d0246 0x48e4a681f68227 0x11cc34a89d709d5) (w 0x21c0dd840101f2 0x11bc23981f686bb 0xd744e789ff0786 0x21c2a28565093a)) (q (w 0x12dc275866086bb 0xae41ae4401893a 0x2fe21aec41b0042 0xfdc60e441b8a8a) (w 0x16e434544b786ba 0x34f41d88037037a 0xa4460c846b022e 0x12740cd81a30aca))) (q (q (w 0x207433384eb0912 0x197c32d887b0b8a 0xdec2aa80ef0232 0x1a543b385450996) (w 0x2e641ae83f714d6 0x21c20d846f096e 0xab41e18122806f 0x11bc01b81bb139e)) (q (w 0x12dc53585450836 0x19c201bc3f7010e 0x21c01b8021069a 0x13242cd40378226) (w 0x2e640ca86248247 0x6561b58037073e 0x8434a84b10b0d 0x21c08980371482)))) (q (q (q (w 0x21c09189e68337 0x21d407683fe8247 0x290401081950c92 0x66c1e18113006e) (w 0x21c09183d10662 0x121a0d1c4cb06de 0xa343b381bd893a 0xdc159806d0ad2)) (q (w 0x1b407c81ba80db 0x21d449a83ff01c6 0x66c0d181950c92 0x48c1e183d10662) (w 0x44c01b8a410042 0x21a036c36f010e 0x106a091c037094e 0x1f5c324893509d6))) (q (q (w 0x48c24e84b304ee 0x2e641b580870336 0xcc42a189b4832b 0xdbc0368433032a) (w 0xcc2036c087006e 0x207425683d10802 0x4bc32d82770882 0x28544cd83fd075e)) (q (w 0x2904010806d01da 0x2e640438113006e 0x1d1413b406d8996 0x845cc806d0966) (w 0x21c08980371482 0x15bc38e406d8996 0x1b409141958e12 0x48e239841a80db))))) (q (q (q (q (w 0x2904010806d0d2a 0x5840438113006e 0xcea01bc087006e 0x239c050836509ca) (w 0x21c01b804f138a 0xce433f40378226 0x333a027c3fb07f2 0x1b6233846b075a)) (q (w 0x2092043cc670bc5 0x3e448340a1893e 0x89c43041138672 0x23c575419b8102) (w 0x26ea0d1c59900f6 0x9a4524433b8c8e 0xd7666c830e869b 0xd9600484631771))) (q (q (w 0x21ec435851d07f5 0x32fc2c08d3e8803 0x1dec59487688837 0x54c04e44338e22) (w 0xee42de88590072 0x54e23987de813b 0xec403f884d0bb1 0x17443b143b99622)) (q (w 0x1342e4444180f6 0x2e413e8c7f0036 0x171430a85f902ee 0x2a142ae86b30bba) (w 0xea442787870a72 0x3ac392877708d6 0x9f463f8440890f 0x3ac2ee86150bf2)))) (q (q (q (w 0x1274243851e8883 0x19cc359846b0abe 0x99c3a787850882 0x213c28f44418dde) (w 0x14e424e8787090f 0xea4359861d0abe 0xd4e1a983e4894f 0x45413e801b0106)) (q (w 0x18542fc8177022e 0xdf425385dd0b8a 0x1ddc3be846b08ce 0x182200dc0eb0e4a) (w 0x9ec30e853b03a2 0x18543fc85f90172 0x19cc33585dd0b8a 0x3ac220806f0036))) (q (q (w 0x1e1437787250eee 0x23a200dc2670e9e 0xe9c3c08bab09ca 0x22dc5a241d193b2) (w 0x1f6c36881d107cb 0x13d45d441d187ee 0x118c1e98a568883 0x12c64e8843a894f)) (q (w 0x12c625883c30769 0x266c1b586ef000a 0x1b44049806f1942 0x217c33389950762) (w 0x175c2ec87e310ea 0x1dfc3bc807b02f2 0xb422084a71756 0x162c1da44b38056))))))))) (q (q (q (q (q (q (q (q (w 0xed225bc64306da 0xeac5c3864910ea 0x1d8c5908139096e 0x1ddc29e874f1296) (w 0xf941d344b78e4a 0x110c21e836b088a 0x2ecc5c343e58786 0x1404986d10762)) (q (w 0x12dc1f288c90dde 0x3c03d84b3025e 0x2eac3bf87790052 0xac0168441094e) (w 0x17c167402d8ef6 0xf964208b18859f 0x12ce016809705d6 0x110c03186170f0e))) (q (q (w 0x14f225bc02d059e 0x26fc01b44c980f6 0x2eac264874f0fe2 0x1dec23f83f7005a) (w 0x12dc1e183d9001a 0x2e1a167c02d059e 0x17641b6885f06ee 0x190c09a83630d6e)) (q (w 0x222c07980f70b52 0x1c2c3928777026a 0x132629e874e896f 0x2eac25b8763129e) (w 0x18403184430786 0x11fc1fb807b008a 0x7444484061859e 0xdac25987870ef6)))) (q (q (q (w 0xf6421e8443088a 0xb403d8061001a 0x1114233877a80c3 0x1f8c1b58667166e) (w 0x2eac3b183630d6e 0x1c2c23f83f700f6 0x17c0068147001a 0xb41678061025e)) (q (w 0x1d8c02381de80c3 0xea428f81470466 0x26540068097012a 0x1dec03d812f00be) (w 0x11c3c34095805a 0x14368856f0466 0x1bbc1d483b10a3e 0x1dec09a899b132a))) (q (q (w 0x7461fb847f1756 0x2e1c24e83a9090d 0x11c449a885f0906 0x1aec31b85d70bb2) (w 0x1ddc3c385730bee 0xfdc23f8bab0e4a 0xb3e4b5877a83bf 0x5ec3a780e30679)) (q (w 0x113c16743f7940e 0x7443b183f703be 0x145403d870b012a 0x7b2030c0610ef6) (w 0x746016876305ee 0x7442b789850f0d 0x278c4bd406180c2 0x11cc484800d07b2))))) (q (q (q (q (w 0xb4030877f09ea 0x99c355877a80c3 0x14cc01b85370f0a 0x291440d83e50e0a) (w 0x18c2228097001a 0x25464d8933087a 0x1843bc846307a6 0x147c3bd402d805a)) (q (w 0x2561788b3880c3 0x25e5998bf70661 0xf4c1e08b530cb9 0x1f402441d186be) (w 0x11ac3d341df8446 0x5a6155816883db 0xfe2167c2251609 0xccc08c435f90f6))) (q (q (w 0xfde0d78c2e8783 0x269a1b3c3670975 0x25423a44879042 0x13dc23c82311706) (w 0x207c3d644b383b2 0x2e0a25bc7550dea 0x1e7a25dc1d909ee 0x258a275c0f9154a)) (q (w 0xc5c10b85398392 0x97c3ae874701d6 0x180229dc05d04ba 0x89c34986a1013a) (w 0x3e429c409d80fa 0x2a9418b879f042e 0x258c0e5809d0f86 0x6140c086df0e32)))) (q (q (q (w 0x1eac18c805d0eba 0x97c3a3853b0dfa 0xccc516453984ba 0x266c66080a50152) (w 0x4340c382170dfa 0xc5c002879f1922 0x97c3a38bc508c6 0xb44097805d04ba)) (q (w 0x2a629c8bf5028a 0x67c086caa90f79 0x2b9c2eb85ad04fe 0x61e02e875d01d6) (w 0x1f8c2278667080d 0x1b7c06b8a510f96 0x61c37e81850f56 0x97c11f87470632))) (q (q (w 0x51438c812f04ba 0x21fa054c0a90a72 0x35e0758ae7053a 0x97c12e80a9062d) (w 0x89c0cf86028153 0x1f0c62787bd1882 0x1743ae84ef1552 0x1b7c03e859b0dbe)) (q (w 0x61e3a3850f000a 0x237a168c0f90f3d 0x1743ae819f09d6 0xc5c10b807d021a) (w 0x143c36f800505e2 0x1f60c382bb0e8e 0x1f43e18c4d0139 0x1c6436f87ab05e2)))))) (q (q (q (q (q (w 0x1d1c0c38ae30a1e 0x20e43d5407d8152 0x1bf402e875d01d6 0x2763a387c300fa) (w 0x1e7c086c5dd1749 0x61e2338aa50ce6 0x11142278a7f0f95 0x27437e87ab030e)) (q (w 0x249c38c874700fa 0xd5c2c9407d8152 0xea455c8424813b 0x199c41c846b0f86) (w 0x3ac2fc87e3016a 0x2a6047805d0eba 0x61e15a852b1695 0x61c15dcc190f85))) (q (q (w 0x1c641b187e30cce 0x140c3c771007e 0x1f404780a90dfa 0x73203ec7ab0e8e) (w 0x60c04e40a9842e 0x1d1a04ec45b0602 0x1f43c182a30712 0x13942258912839b)) (q (w 0xc062228ad30f96 0xb7c2bd8bed0f95 0xc043558a9d0a6e 0x1bf415181cd0f86) (w 0x1e7a0e6c07d0f06 0x1d1c2778aa1174a 0xd5e2d585728603 0xa7c4ac857f03e2)))) (q (q (q (w 0xc043e18837195e 0x119c339862d0bba 0x1e0c3a387b50e5e 0x1bf401b82bd00fa) (w 0xd42180c1cd0f92 0x1e0c11284450b02 0xd5a203c74700fa 0xf8c140857d03ce)) (q (w 0xa7c2718197080e 0xaf43da872f0522 0x1f43c18225006e 0x1f2a0f3c3af0e8e) (w 0x1e0c112835d15a2 0xa061d7874700fa 0x65c3cf80ed1981 0xa440f384e308c6))) (q (q (w 0x1e0c3a382250502 0x79e01b844500fa 0xea40cb8127013d 0xccc256846b177a) (w 0x1f8c46487bd0cce 0x3b45d2808f1092 0x1f0c2778aa10f3e 0x1ef2093c74703ce)) (q (w 0x67c3e582171a22 0x21cc69e841b0636 0x118c3cf8c91011e 0x1d1c3da87910e5e) (w 0x1bf4093875d052a 0x2b720f3c07d0f06 0x2edc26187cb18ae 0x1ef4256858917ca))))) (q (q (q (q (w 0xa062228197033e 0xc3c31187e314b9 0x1d1c5468281042e 0x1f2403e8783052a) (w 0x49c3ae803703ce 0x1bf40e687c90602 0x1f0c6818a2683cf 0xc04093875d03ce)) (q (w 0x1bf43a381cd0f92 0x49e3d5807d0f06 0x9bc222844f06a1 0x1ed43c8872f075e) (w 0x89409380050f56 0x7363a3807d0f06 0x193c222852713b1 0x514047849b04de))) (q (q (w 0x1cbc0e68719007e 0x143d587b50f22 0x1f43c18225024e 0x72c0f2407d8e8e) (w 0x7360238c8d042e 0x27ea0f3c33907f9 0x110c21e836b088a 0x199c6b3843a8503)) (q (w 0x5e432587e306d6 0x271a14fc281025e 0x1f43e18127000a 0x49e598877080fb) (w 0x154a180cc0500f9 0x157a0aec1d902ba 0xdfc4154307860e 0xc3c28085070542)))) (q (q (q (w 0x1ed439782e1060e 0xd4640d8b18860f 0x1e0a1abc4f31395 0xa4346435d861a) (w 0xa7413e4029805e 0x2ebc4c8856486ff 0x8c41ae43e383b2 0x2dc006435d842e)) (q (w 0xa5c3ae82450356 0x18b42d9830b0596 0x19ec23884850d0a 0x1cbc4f482290456) (w 0x101e0cb807d0f6a 0x2b121aec35d00f9 0x2244540441b9452 0x2172275ca290897))) (q (q (w 0x116c3d58719084a 0x8cc3c18a81088a 0x1f427582170462 0x2d8a287c56f0f96) (w 0xc0c01f82af0c62 0x149e01b87c900fa 0x1f0c29388d51aa1 0x15bc3e587830a1e)) (q (w 0x1f0c58987ab057a 0xc02293c2170a1e 0x2c0a180c75d055e 0x2e6c28787c3042e) (w 0x149c49084db060a 0x14e62b787cb00fa 0xe433985dd1449 0x1f0c3d58539088a))))))) (q (q (q (q (q (q (w 0x149c1828b9b0a1e 0xaf401b403980fa 0x1f2413c87aa860b 0x143c3e187bd060a) (w 0x27cc550879e8a4f 0x1e0a29cc07d09ee 0xb2c18382df0b9e 0x186c3fc88eb0c46)) (q (w 0x17542eb85d90fc6 0xe429386fd0a72 0x1f0c18287c91882 0x1f4180856f0a1e) (w 0x84c049800c8597 0x91420386df016e 0xc340df822d0452 0x1ef401c87b50cca))) (q (q (w 0x1f0c18287c91882 0x13dc16582bf0a1e 0x1743c184750952 0x1d74157803f0e32) (w 0x1eaa049c2bd00fa 0x18ac05bc8591832 0x24e28787c30126 0x310414b87fb0615)) (q (w 0x2dc35842458f92 0xc143e48c410abe 0x61a05bc50f0f86 0x2c243d5846300fe) (w 0xc7437e81850dbe 0x2dc148829d04ea 0x1f0c15e82450f06 0xc143e480390a1e)))) (q (q (q (w 0x24e04982cb057e 0xabc23182d10eb9 0x6b404940b780fa 0x27cc03d875d0426) (w 0xe601c807d02f2 0xe2049c6671831 0x1f0c3d585990bca 0xe606c87710a1e)) (q (w 0x36603e81cb03b2 0xd740c3cb9f1a71 0x3522122c2df00fa 0x8cc0a2842b0d1e) (w 0x91462882d905aa 0x166403e8c190f86 0x5dc3f186230cce 0x91606c87ab016e))) (q (q (w 0x5e4512807b05c5 0xd74275427580fa 0x1f8c31180b50582 0x5da13ac77104ea) (w 0xafe33985dd016e 0xe415f82750575 0xe63d580d9048a 0x8fc1638b190ee1)) (q (w 0x175c3ae85ad04fe 0x65c05b817b055e 0x1f4108820d00f6 0x36601c812f0b32) (w 0xdc1618b690f91 0x1d740ec86230ee2 0x82c0bd86a50fc6 0x82e01c807d00f6))))) (q (q (q (q (w 0xb0c163854d0f91 0x11e43ae8771006e 0x364105807d055e 0xe40bf89a50f06) (w 0x116c05a40d9816e 0x99406e88f102d6 0xe40bf80d9025e 0x7ac0bd40d98dbe)) (q (w 0x2c6403d820d047e 0x1d7407c847903b2 0x118c46e879f0b3e 0x36438c81350ee2) (w 0x4bc2cc807d0dbe 0x264c58840d98072 0x26405b842503d7 0x7aa06cc7ab01b2))) (q (q (w 0x34e43b841eb8762 0x8cc3e183af0162 0x1d743cf81eb0dbe 0x7d41578463016e) (w 0x1eac01c812f00fa 0x49a06cc0d9016f 0xb7c097807d0586 0x31602680c4824f)) (q (w 0x3142093c1270071 0x1f405a8b1904be 0x2de05b8039025e 0xbe418182830ee1) (w 0x109404e87828417 0xb1c05887190242 0x1e7c5988771026a 0x7d415784630eba)))) (q (q (q (w 0x1eac01c812f00fa 0x49c05b820b0dfa 0x1f460280d90072 0x1f60d7890e8073) (w 0x7641248baf18f5 0x33d42048b6c813b 0x8f428582ab119a 0x834447805d09aa)) (q (w 0x24427c8c7b035a 0x2c600688cf00c6 0x34413485330d3d 0x31ec02e809d0162) (w 0x25ec34f40b1911e 0x76c00680d104d2 0x223c02e809d0162 0x110434f40b198f6))) (q (q (w 0x17444780b10062 0x1a7a018c09d035a 0x27602e8739013a 0x1ce404e824d0061) (w 0x93463d403180ba 0x2c639b8176813b 0xe205bc4410071 0x2d5c01c40d18956)) (q (w 0x48603f86cc81b3 0x252093c07f0dc1 0x10ac554409583b2 0x24ac598815d08ea) (w 0x256608809505ea 0x576478842b0699 0x382105c54f0941 0x9c2065c3f50196)))))) (q (q (q (q (q (w 0x30a40af80cb056e 0xbd42a7820b05ae 0x1b5c0cd87a88197 0x16fc39f87a70eaa) (w 0x32e0658ad081c3 0x175c0e585ad08bd 0x57e0cf817b1a52 0x23c449584c117dd)) (q (w 0x66e13485f5175e 0x1bc16b883f05a9 0x156c35687e08417 0x1a3c222808f1982) (w 0x85c648806f0416 0x17417a819b17c6 0x127c25b419b812a 0x1eb45be87a70f52))) (q (q (w 0x91641c86468417 0x79a138c05d1921 0xa7413e8613108a 0x2df43d387550dea) (w 0x4c065806f0f5a 0x9d6138809500ba 0xbd43df829d08a9 0x197c2ee8a5c8507)) (q (w 0x1bc141833907fa 0x17400980cb0336 0x66e13a8271012a 0x66c37c808f02bd) (w 0x9c404a806f05ea 0x4c424806e8337 0x66c3ac86eb012a 0x11ac3aa419b80ba)))) (q (q (q (w 0x24643aa42718732 0x1f8c42f866704e2 0x324458888c90bb2 0x1cd404086eb0026) (w 0x174366809500ba 0x8d42fd831684e3 0x324441c875b04eb 0x17439a82710eaa)) (q (w 0x25a2138c09505ea 0x2bc03d897d0a46 0x65c24b836106ce 0x1e44dd83331432) (w 0x4bc03284c509d2 0xc544788baf0bea 0x19627a81830522 0x72416c842b1ac9))) (q (q (w 0x1945f182171552 0x1bc26c803905ea 0x32c0cd82711922 0x9d402e8013012a) (w 0x1eb2032c5d305ea 0x199c24e84670abe 0x1f8c0cb84970ff2 0x27cc50c83330bae)) (q (w 0x66c0098c911376 0x1314097829104e2 0x17d45d788f10982 0x174134892b088a) (w 0xbd403283190196 0x19404a85b680cb 0x2f8c04a823a815f 0xbd415a8319030a))))) (q (q (q (q (w 0x19605784ef00ca 0x66465181bf03fd 0x17642ff85d70b5a 0x2be29a8038812b) (w 0x2ba065caa100c9 0x60e1e1846f0a4a 0x4920ccc8510071 0x104c57a412588c6)) (q (w 0x6fe4418b108337 0x212a0e4c3650071 0x22c0b98c551a7a 0x3b40b186ee8477) (w 0x9c6231877901c6 0x1b4428f83850ec5 0x26e41dc8989026a 0x1c2c5d5802d04e2))) (q (q (w 0x1bc231877b0ef2 0xb60ad80310efe 0x4bc09a8d390ec5 0x25ec2a5833084e3) (w 0x2eac28f83c3077a 0x26e44d989690da2 0x118c3bc8271132e 0x1bdc1d481cc84eb)) (q (w 0x1dfc233846b08e6 0x1f8c3c088490cce 0x23c58a88390dde 0x3e413a806f000a) (w 0x1c2c3bd802d0e9e 0x1dfa0e6c4630ef2 0x1e0442484e714da 0x1bc00288390dde)))) (q (q (q (w 0x9d6231877b0ef2 0x1b4428f82330339 0x9d413889971366 0xb43a780f906de) (w 0x1dec0e687790e16 0x1774668402d88c6 0x306403786730426 0x67607c85991072)) (q (w 0x201a0e6c22f1585 0x6340ac42718b32 0x1db20acc18f0322 0x2c420c8c76f13ee) (w 0x26f213ac3b110c6 0x22cc01c42838122 0x194274819a855f 0xaee01b82b71576))) (q (q (w 0xe215fc3d30071 0x94401c424d849a 0x94e129803884a3 0xe2165c5450071) (w 0x14c401c42d18a92 0xb5e297803885ab 0xe2171c5330071 0x210401c430188e6)) (q (w 0xc1e29680388607 0xe218ac5290071 0x151c01c43198a82 0xd361e78038863b) (w 0xe21aec3d10071 0x95c01c436187b2 0x96e12d803884af 0xe212cc2590071)))))))) (q (q (q (q (q (q (w 0x145423a43659266 0xe164f3803886cf 0xe21ccc94b0071 0x27ac01c43cf939e) (w 0xf4e537803887a3 0xe21ecc8050071 0x19f401c43f58d6a 0x10265368038880f)) (q (w 0xe21c5c38b0071 0x14542364337866e 0x110628a8a04884b 0xe222aca8f0071) (w 0x2abc01c40e781ce 0x11b65ac803888bf 0xe2239cb7f0071 0x2cf401c44759682))) (q (q (w 0x12865d08038892f 0xe2255c8bb0071 0x319c01c44b7935a 0x13662c180388983) (w 0xe2273ca730071 0x1d0401c450b925e 0x1a603480388a1f 0xe2292c9f10071)) (q (w 0x326c01c448b8916 0x14a665480388a4f 0xe2296c5151461 0x2fec01c452f8c82) (w 0x14ce46280388a63 0xe20b2c51502c9 0x13fc01c441d883a 0x14d64bd803889ff)))) (q (q (q (w 0xe205ac5150169 0x178c01c45399876 0x150654a80388a77 0xe2143c2870071) (w 0x1f7c01c45438e0a 0x151e33880388a8b 0xe2107c20f0071 0x253c01c45038a06)) (q (w 0x59e0b380388a93 0xe22a5c6910071 0x2d6c01c454d95de 0x134e26980388aab) (w 0xe219ec33d0071 0x1c7c01c455b8bbe 0x15f628a8bd28acb 0xe2153c2a70071))) (q (q (w 0x81401c457f8c3e 0x23628a808c840b 0xe22c1ca410071 0x1454351458799fa) (w 0xfe28a803e8b13 0xe228ac6210071 0x21c01c42b18562 0x54e0a98038810f)) (q (w 0xe204bc0970071 0x2a0c01c43e587ca 0x16ce4ad80388b17 0xe20e8c1d10071) (w 0x27401c44a7894e 0x16de57d8038813b 0xe20b0c1610071 0xb401c416382c6))))) (q (q (q (q (w 0xe60918038805b 0x1d6a091c83b0edd 0x220c0be43118622 0x16f61d789a88b73) (w 0x115c2e7c56d0ec1 0x125403745d18826 0x174e3a7826710b6 0x127c1488b0115b5)) (q (w 0xbd455487590032 0x254c20c875b0ba6 0x18b43fc889108ae 0x119c339866b08c6) (w 0x173c3aa875f088a 0x304449540198ba2 0x10522e8c0190b9e 0x174e2b687610c52))) (q (q (w 0x12543ad8d030ea9 0x22a42b687610ea6 0x17462e8874f0ba6 0x104c2b686290ec1) (w 0x118c22045d18ba2 0x174e2e784130883 0x2f8c10b89530621 0x14dc26d826909d2)) (q (w 0x15b43b0892b1456 0x254c3ad43118ebe 0x1d7c20a86eb13c2 0x1fbc3ad45d58e9e) (w 0x15b43b085d515d2 0x1d643aa83110e9e 0x1bc2e9875f158e 0x14b200cc0190ba2)))) (q (q (q (w 0x642c4431186de 0x2bfa2e8c93b0033 0x1d6c2e8895309de 0x306423583a9088a) (w 0xba4252847a8ba3 0x11ee18685070a0a 0x16ac33a83351095 0x13dc0ec821100f6)) (q (w 0x894115822900de 0x1d6c1d7847b042e 0x1c843ab875f1276 0x11242ba80130ea2) (w 0x1d3456880650e9e 0x19b4316857111d6 0x111400c85d10ce6 0x1942c442118e0e))) (q (q (w 0x54407a42298032 0x484116891f10ce 0x18a44a9875b1a96 0x1d5c36681df00de) (w 0x119c33987510e42 0x52403e800c81eb 0x127c5988b430eb2 0x23ac433850705be)) (q (w 0x1f60ec84670cda 0x1f410b82f918a1 0x1d7c1d7826f00de 0x1d5c4a98ac10eb6) (w 0x162407a87510e42 0x1c1c10882290e9e 0xdbc22b842480fb 0x2aa45e040f5865e)))))) (q (q (q (q (w 0x21ec03e8c9107fa 0x84407a84670cce 0x2cc207ac0190026 0x25cc097815185f2) (w 0x1624314807d0dd6 0x19cc2ee80190026 0x1baa03ec21108ce 0x1f40378005174a)) (q (w 0x119c33985dd01ea 0x1d5410880190026 0x264c5d240198b9e 0x1d3c13380c280fb) (w 0x1d3c1338aca81eb 0x8a618084ba8423 0x102a107c2f3041d 0x299452f422d88c6))) (q (q (w 0xcd617f8bec85e7 0x102e0038b6b16c1 0x20442378537096d 0x140c199875913ee) (w 0x15542c8438b8716 0x2044405853709b6 0xe2c04b8759093e 0x115c15f88330eb6)) (q (w 0x199c3ee889108a6 0x1114233866b0ff2 0xf841da438b8ebe 0x30643d83af0182) (w 0x3642a280cf0a4d 0x10961b7854687c3 0x199c4a98a850ec1 0x2c5441c87e30eb6)))) (q (q (q (w 0x1c1c07180290e6a 0x1d5415f846317e6 0x1ada212c4ab084a 0xccc3468735011e) (w 0x151c1b584250822 0x24dc253843d025e 0x1d6a212c463057e 0x26a41d483af0d02)) (q (w 0xdbc26187550826 0x10441998341068a 0xdac23682bf08c6 0x6ea229c4ab0a8e) (w 0xdbc60c875b12a6 0x199c3aa84ab0a8e 0x38c21281770fc6 0xafc21e812f08a6))) (w 0x42588c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6044886001461046055642087851098151),(2,14966702233),(9,14362787926),(12,977381185167450166),(13,74960485185570016083058752),(14,15238852613418789494818),(15,132506990543024),(16,14362820694),(17,12987588791864161697846),(20,102816082485383),(22,1004408280489803840),(24,127005874454574),(27,2039994),(28,16711999602),(31,122058274218099),(33,66800826302568819349110920),(35,139104395854000),(36,1072086299601892661888882589710),(37,139104395952245),(39,1540357528612429906),(44,999917328266371207),(46,1581239),(48,131954280898624),(50,139102583791803),(52,118208976740466),(54,15054128499942016950338),(55,1425454),(56,124528251822921401642786841),(58,100615582834826),(62,436896997979840537),(67,69520134538887693346193522),(70,122059549524083),(73,27649777761),(74,10588822941716588077070),(75,127008157302898),(77,227053110976534),(78,1040432681274695794),(79,1121528813870252208),(80,36574175471421786637598734),(81,1121528813870055600),(84,1085498366912831537),(85,8892118859784725340299),(86,515044717463179285298995609736),(87,124258908258418),(88,47521665582371876790987580115622445062),(89,1837656672307961926),(90,16912957555),(91,127006881923186),(92,1288183428814151699),(93,849264348114804446113095409689),(95,282281462375981986830377828375),(96,8376924878735887951176224786104354),(97,435608955238972840955574955966514650595338),(98,34457485285851971472023567),(100,1504264402646474766),(101,139104194404539),(104,139104932872306),(107,544965794837250073),(108,124259243802738),(111,111605128052750),(112,72544035498902456233623639),(115,8486344548204064129138),(116,123615100178949695544115210),(120,16980517069),(122,239478555724504343815591098379219916448675210616553482),(134,238050106269721),(135,139103389196475),(137,3837386685925720252463),(140,1540278906014588953),(142,98416693690502),(144,100065222246415),(145,8855301948774091194429),(146,1004422028143952046),(147,136349106503695),(148,9150422813657874776121),(149,972865490711134344),(150,7969862722541807894664),(157,130870426222781869297434679),(158,508942495779250218),(160,96723363809133160428929071),(167,6862580653671873708057),(168,139100771704986),(169,127003996086386),(172,247723820377620494),(173,1004408282301333551),(174,139103187722425),(175,56826413068072139926716430),(176,136903694426226),(177,100615582826610),(178,1117023007769780336),(179,124259780747378),(180,6752228993240006836360),(182,9150449853955188408377),(184,9150666030035837517881),(186,463918592119980049),(193,97863179329587),(195,1071959527463968938),(197,91280651564806763794784270),(200,886437612163849164542370693178),(202,138550948626460),(204,1139547609016713330),(205,1139547609352470712),(206,67404108445089189312782391),(208,74962256289212361784475745),(209,122607359049743),(210,10846928735012546469894),(211,1540294300318195734),(212,1693419987324641335),(216,8523413698177427456135),(217,1292595222442278960),(220,8781686107067412504746),(221,138550948839478),(222,1612416770911297606),(223,247725469846388753),(224,8191345276106266869906),(225,277330306866150151540575690786),(226,8486502191233452327059),(228,1035946121862733938),(230,9187347839653445312657),(232,999917328803168370),(233,544997684231807032),(234,1342104577746755594),(235,12550856879),(239,130869909619371662761017361),(242,216198623455789070),(243,188023401275414),(244,36574175471427284195876889),(245,6509740049),(246,193529482362960),(247,130872972157190267312922638),(249,132505379938449),(251,76170812975722256273170514),(252,118209782145162),(253,11142342363015744405542),(257,508963389251969038),(258,896319142465953906),(259,9150666050927229141048),(260,1504281447962853390),(261,614090803521047506708350033967),(263,869297542957056114),(264,792356585627828945952193339446),(266,71937986173611153112129687),(276,9298240004066326732914),(278,118761685926086),(283,102816619552918),(284,34458075653723773915750434),(285,2028481148843523742933278383104015),(290,72544035116048654251974678),(291,1378164162030886930),(293,6604326223994952278045),(294,12282388594),(296,12550824050),(297,12013690994),(298,842273747041968275),(299,102816619585650),(300,100617327632498),(301,102816350888050),(304,292766964886224918),(307,1116998272919207993),(309,1288077326143430681),(311,279804675603069025610187005986),(312,8523400165387843002538),(314,53332488142865),(315,138554572750960),(316,4464621029226963197977),(320,8191300209317694275598),(321,61057211016662830317445259),(322,2398342468351690096654),(323,1139528917520367730),(329,139104060137642),(335,999914572507381774),(338,12282150951),(339,1076463127560872050),(340,157239827234838),(343,129757875617906),(344,134152969150578),(349,16980582593),(351,14430134386),(357,16712114290),(358,1589801458478759958),(359,4169432588351288385583),(360,16980549746),(361,213864340357195),(362,134155586650226),(363,134155586912370),(369,134154512908402),(371,139104395681975),(373,105565599539264),(374,62126769528879),(375,307039355139028683867243692060),(377,8892402629997194133705),(384,15504007282),(385,842271545871089778),(386,2039867),(387,124808731189362),(388,126456320385126),(392,129756130787443),(394,134705409843314),(396,139104933027954),(397,292764215570276366),(398,139104664330354),(404,102816619372694),(406,1035949974918717653),(410,139104597450945),(411,1139547609486778482),(413,8855473044873370066970),(414,842273745968218226),(415,8523395679932774949014),(417,1139543212044017839),(419,10589570629969407123512),(420,122608969900166),(421,8486502191235264069766),(422,118211795902578),(423,9150404801458388541468),(424,6899870498174692049030),(425,136128400686889749762659555718424179056646),(426,7564079388915934544008),(427,1085463728604979342),(429,1080966171660525626),(430,14295916658),(431,227054990278726),(432,14161174642),(433,157234122432526),(434,118211057238130),(435,15436898419),(438,181424519471114),(442,1598832846251032610),(445,16912957541),(447,11437526291493953937430),(448,1818639),(449,1540295401709166614),(450,15168323698),(452,508960088569348143),(453,5132063715086895583741486452973622),(455,139104395690141),(457,1139547610493182105),(458,102816284008587),(459,139100771770507),(460,842273746773524594),(462,999917328870719511),(474,188023401275474),(475,176477455400982),(476,463924093771759633),(477,138550948528144),(478,1085494517279613073),(479,594272881453273220781851115656),(480,1540340479806595097),(483,436896998114328598),(484,4169256925423617753102),(485,1522279351851835410),(487,136903292018802),(488,15503868018),(489,1139534964968824946),(491,106115490013344),(492,127558852591730),(493,770141927713751054),(496,124259243548786),(497,136904768446639),(498,6899870498173819601010),(499,508960089173049358),(501,9335052415876452712462),(502,6899883986427813683214),(505,1139532765072941213),(506,124259109585010),(507,74962256325246109491781767),(512,124825907931285499985453078),(513,97317986623510),(515,139104060350578),(516,129757875880050),(517,4827785482279489269639976083374219),(521,136903762043084),(522,119311441690777),(525,139104395690160),(526,134155586707570),(528,26297162157928486757777430),(530,8117535766416706125878),(532,842270994436988975),(537,7084387479603508543502),(544,1139528916983570547),(549,16980517064),(552,105565599457344),(554,8191327264456335057010),(559,999910180501217394),(562,37783396483986388673069136),(566,15168364658),(568,23757471843),(569,9335052412577918435442),(570,1017916329385050226),(571,4464630027627306311705),(572,102816149790862),(574,139101174235289),(579,8486502191785355919569),(581,128107534303346),(583,8892402627796626956433),(585,188022327492633),(586,1441254696840339512),(587,846779544618819698),(589,130869909619371662828232738),(592,124257230536818),(595,118207097659506),(596,15168037003),(597,118761685311602),(600,106398090698943959571112023),(601,9298194947179332100238),(603,134155586953330),(604,1139516821147566234),(607,3800470679780097130543),(608,842274297670066290),(612,58035154348203282918801422),(613,138550948593688),(614,10589570629969407123481),(616,139104396001435),(617,1099002568859426930),(619,139104060408021),(620,842274297670320242),(622,136351925117048),(623,122060556353741),(624,1071983720075436198),(625,102816686727334),(627,139103388975218),(629,16980517040),(638,10588976095993111519288),(639,15168151666),(644,292764765259087889),(645,1098993770350174322),(646,999920077314154653),(647,136903292051570),(650,118208037216370),(651,1860050975252471830),(654,93696068076206599713513494),(655,1080969470195408960),(658,1139547610761724018),(659,118207835979890),(660,139103389048946),(661,1085473625417654417),(662,129755929460851),(663,139103724560498),(664,139104932913266),(665,127007150391410),(666,134155922456690),(668,9003087595286742491250),(669,69520134534379144305754226),(670,391858252256043022),(671,1071952929722081295),(672,124257096065138),(673,968374535534567538),(675,120960709116018),(676,842273747041992818),(677,127558852329586),(678,846779546565034098),(680,8855274904080005603375),(681,124258371461295),(682,14094409842),(684,106115422945456),(685,6936818045460558168178),(688,139102651064474),(690,1121514514984001650),(693,9298194958721854963759),(697,224308694499386),(699,391843957598208014),(702,138548666589208),(703,950343094393421938),(705,120960776331378),(706,36574175471417937675730958),(707,139102986150002),(708,102266796138550),(709,102816619257970),(714,96723363809152957745594416),(718,14351864145614343323654),(719,100617059246218),(720,14647012050793696149510),(721,1747451633954258978),(722,282280554242609088729612304402),(723,14942159955973048975366),(724,15089733908562725388294),(725,1842027226129039394),(726,3449143),(727,9298239982621621100591),(728,3514655),(729,999917878961684594),(730,11179569179659203969038),(731,139104060145778),(732,2029367048981885141006),(733,40686628233238),(734,62128917135430),(735,16107307089),(736,3449113),(737,3514649),(738,3547417),(739,102815746203675),(740,163425615864559321056148537350),(741,508966138500882524),(742,188022327369750),(749,1121530462063755417),(750,3547423),(752,1787984030600593442),(755,217711624732730),(756,8228094636420488282251),(757,3186983),(758,102816619552915),(760,3186987),(762,16980476089),(763,219910647988282),(764,157233853964302),(765,16980517049),(767,3481903),(769,34155991687194967395319822),(770,3186995),(771,8191345217275750178830),(773,1292580925569687590),(774,9187577548526832779416),(775,1085497268072161446),(776,75263823593769874975285383),(778,3547447),(779,1139532765609566362),(780,12322934004627232448526),(782,1693419988129865753),(790,3547457),(791,8191264180520675368982),(793,8523400165938068603033),(794,307039356319737415769300418588),(795,3285347),(796,14942313105852063088706),(797,15052993570294320398402),(798,139100771729565),(802,1085473625686122641),(803,1080990361923018823),(805,43985431379982),(806,3514703),(808,3187027),(809,139104932790425),(812,8855473044873369821198),(816,16175087821),(817,139100771729562),(818,1441187618846343197),(820,1139543212379734217),(823,4612231007312976248857),(826,62128917102606),(827,34456821090471478885957638),(828,1139547607473184921),(832,9150670557827942711496),(835,9298275991627162722397),(838,102816082608270),(839,16980345011),(842,1135033562417520711),(843,12282175635),(844,193531027005537),(845,8892407104456205975686),(848,216198623455821838),(851,1040428282691068039),(853,544999333096554552),(854,508960090381213718),(855,188030850195478),(859,40686628061198),(860,16175128798),(861,123623216985055448724119566),(862,16174915754),(863,8486502173637977514081),(864,1585406169941024832),(869,6936818041062713122950),(874,1139547611030405303),(884,9335174029561080512725),(891,9298023790046486437952),(926,463918595878346769),(929,4464634536726974881817),(932,1657452763560812561),(933,999910181373714586),(947,138553901662310),(999,129755929600175),(1000,1139516820946133137),(1001,436899746758737942),(1002,1080969473349263407),(1003,1504264404458881094),(1004,14832836817),(1008,8855473083357954695207),(1009,3383583),(1010,2629919),(1013,95665095450683),(1014,1117019159009239136),(1016,9150621010532305518689),(1017,2941215),(1018,157784281120816),(1019,130873119857255742324539417),(1020,3449209),(1024,1117012018828288152),(1028,3383599),(1029,62129655578721),(1031,544999333096456248),(1032,1693419988130340967),(1033,96768768483467),(1035,7084297404314104045593),(1036,1585335794821365789),(1037,98416425255046),(1038,3481959),(1039,4464580488031405129753),(1041,134702456782998),(1043,138552827338838),(1044,29058351118),(1047,56630687506446),(1048,828762948495417479),(1049,9335137990867450216649),(1051,1441214007528063023),(1052,62128916914198),(1054,8191322754810400415879),(1057,1139543212044009646),(1058,3514711),(1059,9297861653862831333457),(1060,56630687686681),(1063,139104396050640),(1065,1139543212849643722),(1066,292766964349321230),(1067,1121530463808848073),(1068,3514721),(1071,3481935),(1074,10537361542),(1075,436899745752383536),(1078,9298240007915624022157),(1080,1544765462205054998),(1081,252231818856939542),(1082,3449175),(1083,2810143),(1084,157785757630486),(1085,3383639),(1086,69520318997255801788555286),(1088,8486326530506415587462),(1090,999917878961627271),(1091,3547439),(1092,2810191),(1095,1040432131183337622),(1096,16980353224),(1097,2892119),(1098,1116998272918749241),(1099,138548129792015),(1101,14315123807345938333762),(1103,1080982122230399088),(1104,74961592138866218084008086),(1105,1139516821147631770),(1106,131953274781743),(1108,1116992773347090489),(1110,12953297049),(1112,2250768520160596934678),(1115,3383631),(1116,157233853964305),(1118,9298280537558256320614),(1120,2744607),(1123,72846562344924362912047160),(1124,47833453633550),(1125,14228742344),(1126,1044962120432017583),(1127,1040432130981970062),(1129,589329282504743856253903773718),(1131,13208413754460270542886),(1132,292764765326065678),(1133,7563885732483294199948),(1134,8781492448984833335435),(1135,216198623187353614),(1136,9150670558927857172656),(1137,1035930179346415643),(1140,1085497268072161425),(1141,3481969),(1144,12550873242),(1146,7626493056676983223124225614741570),(1148,1693488165703065656),(1150,2398346971951317467150),(1151,1116976274834137143),(1152,14832697501),(1153,102816351076506),(1154,13208332681418425950255),(1159,842269348726972551),(1160,1139532765609959624),(1161,139104597450972),(1162,1139532765609935048),(1163,2398346976349900914710),(1165,12550873263),(1167,53332488175633),(1168,16980476124),(1171,106115422896285),(1172,131953878524016),(1173,1139544860908855483),(1174,4169401060403439853593),(1176,1116998270905163831),(1178,3449191),(1179,999917328870465671),(1180,8191349782456284315798),(1182,12483190880),(1183,102264246001680),(1184,122059885076619),(1186,102264782872600),(1187,12953452704),(1192,13577312604388260847663),(1193,139104395927756),(1198,139103120760986),(1199,29058318350),(1200,999917328870744214),(1201,12550750362),(1203,12322934004626560786446),(1204,47834258948118),(1205,19261038684),(1206,1818670),(1207,16175054894),(1208,122059885224090),(1209,157236001456153),(1211,25300221966),(1212,138554572169328),(1214,252231819058135054),(1215,1121530462198112440),(1216,1441220604597829661),(1217,75264635318068610969821394),(1220,436896997980028950),(1221,138555109081203),(1222,8855473062466562695215),(1226,53331682869262),(1227,6509772817),(1228,157234122432534),(1229,47833453641753),(1230,136351925076083),(1232,1139540462862303411),(1236,53331683262534),(1237,102815746965565),(1240,47834258915342),(1241,53331682869270),(1244,47833453641750),(1245,47833453879322),(1248,23623114825),(1249,563003284097794077),(1251,1974494),(1253,8892402596457726746766),(1257,869295894964674705),(1258,999917878962176135),(1260,1504264404458881038),(1263,1657386792527863856),(1266,544999333566357584),(1268,15089945614032249954338),(1270,1121515067021918378),(1271,508963389251969106),(1273,157236001693722),(1275,13208413754460270772294),(1280,9150666051479267958950),(1283,157236001693710),(1284,53332488568849),(1285,166029410254886),(1286,114905475268678),(1288,999914579554689163),(1289,20334911585),(1290,436896997980028953),(1291,121510599155912),(1293,1396163716999209010),(1295,193521630584924),(1297,544999330948808729),(1298,19193348113),(1300,139104395796656),(1303,8523395679382683443335),(1305,238048629981240),(1306,139104395927753),(1309,8781442908838840983698),(1310,12655605966224876904504),(1313,86749319959964239933218841),(1314,118207768879242),(1318,76472749435901402505854990),(1319,1071983718196101225),(1321,122105197422657603369189401),(1322,184171888844814),(1323,999917328870269063),(1324,11806781000567619321912),(1325,113652309244507547402813512),(1329,1085473625686147217),(1332,8892402627796627103889),(1336,1360149214235320362),(1338,106115489857689),(1339,183624683593798),(1340,7261830577983853547571568783458310),(1341,1012735900393173226457181380626),(1342,12619095225769386475590),(1343,1139543211641413819),(1346,193522435891229),(1347,3579082717203458818077),(1348,28790497360),(1349,139101174431904),(1350,252231818856939545),(1353,139104597278907),(1355,139104597409985),(1357,21542740060),(1358,4464548965583463874585),(1359,12282282134),(1360,1949911),(1362,1974487),(1363,9335119975917305544858),(1365,122060556165259),(1366,8892402614601480544361),(1368,120960373448843),(1370,463901551636111385),(1372,1139543210836107409),(1373,139104932954299),(1375,100954161410866409458188302),(1376,136903761952921),(1382,1139540462862344349),(1384,139104932823227),(1385,563016480116449336),(1387,102816619511958),(1394,139104597016685),(1395,157233853972505),(1398,1040432681274515591),(1400,31131869222130632009891854),(1401,35738087718959),(1406,69521130654015936266649614),(1416,19193315345),(1418,19193520150),(1419,11806956639300933394492),(1424,15089733922307694616582),(1426,8781672607813335302286),(1427,14905419607257471377442),(1429,103366643802269),(1430,183623811121199),(1432,103366643802266),(1435,122060556288147),(1437,62128917135374),(1439,106115221422237),(1443,8006855301971831169081),(1444,1139532765609918618),(1446,8855486620552499224726),(1447,1657454962584191024),(1448,589329282504743856253971128342),(1449,114912589840528),(1450,1040449725516693654),(1454,1040432681274695830),(1455,64684099083895969310842941),(1458,8781668103664690380938),(1459,14351864157160289263626),(1460,1441218405574606903),(1461,1040449725651321031),(1462,117657945956491),(1463,10552240255272455733265),(1470,1035927976296177703),(1473,1135039063466459306),(1474,130857051988138),(1475,1504258906229702670),(1481,1080966175620202523),(1484,16912957536),(1489,842269899086971035),(1490,157236001628185),(1491,8781690634858845749382),(1493,1035945574924869696),(1497,22482264144),(1501,23623114769),(1509,67103352950441142543122578),(1510,8523413698176957669511),(1512,139104060244156),(1515,122060555919499),(1519,391858252927287366),(1520,139100771664029),(1526,139104597450940),(1530,12550627462),(1536,8597218688323234226386),(1537,1071953480082833547),(1538,1818799),(1539,118761685827734),(1541,15503966383),(1542,122056126210131),(1543,102265051635847),(1544,16443203759),(1546,1080963972637270070),(1548,23623245921),(1551,139101174431920),(1552,1134986279256858705),(1553,702640713217220636),(1557,1135033558256771143),(1558,74962293209700666021634215),(1560,1044962119425318983),(1561,9298276032309361516649),(1564,1071986468854382766),(1571,819740354534367366),(1576,103366643810479),(1578,15089733908563463725062),(1579,999920077112828061),(1583,1085463728873414798),(1588,102816686727318),(1589,842274297670328455),(1590,118211594469526),(1594,842274297670394009),(1597,1040432681274720431),(1598,25233924197),(1605,1139516821147631786),(1608,117659959230487),(1609,963872585039691799),(1610,8486186851289478258711),(1612,9150620988537844391975),(1615,183623408468015),(1616,1504258906229653551),(1622,292764765258956817),(1623,1441214007528095791),(1624,1441187618913443865),(1625,12550643758),(1630,16443203767),(1631,122408351372412926619615298),(1632,26391433494550),(1637,139100771704989),(1640,157239760052279),(1651,19193520154),(1652,102816686727191),(1653,1121530463808970936),(1656,1396207697397170198),(1658,16175055023),(1665,21542871137),(1667,16980516957),(1668,292766964819116057),(1669,1585405616964206689),(1677,13208332681419566800943),(1678,12550856861),(1680,1139547061072363632),(1681,292764765326270486),(1683,1292558934397468686),(1684,211692274780913678),(1692,12550791322),(1693,12550619182),(1694,53332153016342),(1698,194069641224206),(1700,1585405617769676897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8c1ac83f11195 0x33406984110b66 0x10f40338425001a 0x19e15f84630a8e) (w 0x23c090890f0e69 0x1f4c1ce83330cea 0x117c0a4800d126e 0x285c1b2812f0376)) (q (w 0x111415f84631122 0xd660338755075e 0xfbc0a6838b08c1 0xd6419584170eaa) (w 0x1d621c5c46300ce 0x116c3b0809708ca 0xebc222838b0e0e 0x1d7c033832b0eaa))) (q (q (w 0xd663ad8359082e 0x38c49c84570375 0xafc231812f02ee 0x1d5423386730bba) (w 0x1d821c5c067088a 0x1b3422d8a690422 0x11144cc8a090e0e 0x38c1b58413082a)) (q (w 0x122c293836512e2 0xafc231874d0716 0x19cc2ee862d0fb2 0x19c222875508ce) (w 0x3d2108c35909de 0x5ec02686cd14d2 0x38c37581771412 0x122c2938413082a)))) (q (q (q (w 0x1d5c1b58431070e 0x18b43ec87510e42 0x119c33985c50bba 0x13bc03384450eaa) (w 0x272c39a40f586b2 0x129c49b86cd011e 0x4bc006891f02f2 0x3d41b2845f1422)) (q (w 0x118c1ac84ef0422 0x119c33985dd057e 0x3d603384450eaa 0x1d8442780230ea9) (w 0x26643f186670ade 0x250428a874d0e0e 0x19c22280cd001a 0x30042d980e30956))) (q (q (w 0x3d42368301090e 0x6ea011c2bf08c6 0x1d344cc870708b6 0x25ac58a873507ca) (w 0xdcc0718067088a 0x118c2d9802306ca 0x8e3aa80f50956 0xce404786750ea9)) (q (w 0x13dc3ac875b0e6a 0x19e00984f509de 0xf2c50f835f0ccd 0x19541b6832706f2) (w 0xe9453d80510c86 0x4c3a887210fae 0x24a028c3af0046 0x5e2028c051116e))))) (q (q (q (q (w 0x19440428a7d10ee 0x18ec44d8b210b52 0x1d8207ac0f301ee 0xf7422383310cd2) (w 0x11ac1be83a901ea 0x1c843ab84671382 0x198401180130ea2 0xbcc19840f58602)) (q (w 0xc0433084e5080e 0xfe41e183848423 0xc0407a866710f6 0x215a07ac0230026) (w 0x13942928319146a 0x1d3c579873485e7 0x1b3410b82350466 0x2fc1d483b1008e))) (q (q (w 0x1d6c07a87590376 0x1d343a8872100a2 0x1d54011801301e6 0x10b412f859680a3) (w 0x14dc204853505aa 0xebc40589e509b6 0x6ec298875f0eaa 0xf6424e83010eb6)) (q (w 0x8c00983390eb2 0x14d207ac0510666 0xcc41ae83f504c6 0xf6407a8661095e) (w 0xccc19c87590602 0x146011801300a2 0xce43ac82110375 0x19e01180670026)))) (q (q (q (w 0xbba07ac68914b5 0x32bc16781f1038e 0x18b41d78951106e 0x306433688eb0ce6) (w 0x249c131892a838f 0x1d6c39a81c70e9e 0x1d8422d89531996 0x1d5c2c485710ada)) (q (w 0x1d5400c814d0e42 0x1d2c6658124829b 0x15b40a2836f0ec2 0xcbc19580190b12) (w 0x76c0064019829a 0x5360ad8030824b 0x71e2bd8a9b16d1 0x1244210823f05a9))) (q (q (w 0x21b20f8c1970666 0x60446d405b80b6 0x46c0a1841500e6 0x17400381090222) (w 0x47c0c08b3e80e7 0x4b402e80070212 0x17400381090302 0x1c08480dd00e6)) (q (w 0x104c5e5407380ba 0x46e077837e8223 0x266208fc53705c5 0x4b607c86650fca) (w 0xdf408a8353022d 0x60629b861c8287 0x138a167c4631809 0x1aba177c2ad18d6)))))) (q (q (q (q (q (w 0x1e22193c78901f2 0x9b4171432b88c6 0x22e446083a0865f 0xc8418f807f0762) (w 0x1b4c17e864486a7 0xbf645686f106a6 0x1aba17bc2f718a1 0x188c43d835988c6)) (q (w 0x1e521afc0eb1962 0xd7c16f82e50836 0x1b4c11982f70eca 0xbde17e877706a6) (w 0x1fc1d888b70741 0x8cc18686d30c46 0xd4e190831f042e 0xc8c18f853d0655))) (q (q (w 0x240409f816a86bf 0x5fc1de800d01b6 0x84c36981db035e 0xd7c03d807f0346) (w 0x1ddc27882e506a6 0x1e5417b86f105fa 0x2cac3b240db871e 0x28c3c940db81b6)) (q (w 0x18b4132823316d2 0x173403f865f0da6 0x118c3c480f90a7a 0xbf43bb80db05be) (w 0x28e3c58323063e 0x8cc4cc84790ec9 0x1fc32f86d30bba 0x3e429e85cd00f6)))) (q (q (q (w 0x1c341958323063e 0x295437840a38146 0x1cec002808f193e 0x28e190831f0146) (w 0x36e10b82df0835 0x5ae14b830f16d2 0x1dda051c0a3138d 0x144c10b8231061e)) (q (w 0x11ac2af83a9093a 0x21ec31686670d52 0xc8c18f83f90cbe 0x127424786d28347) (w 0xe7c241807f0752 0x196c42f881d074e 0xc8418f80f90d5e 0x28c3c68789064a))) (q (q (w 0x1d942b78794835f 0xea424e868d109e 0x1224241819700f6 0x217c40e83a7073e) (w 0xc94190831f0cb6 0x19341908c9e85cb 0x1cec0cf84890d06 0x28c3c6831f064a)) (q (w 0x13cc55081ae8147 0xc7c48240a38146 0x1f5c3c541af864a 0x1e3217ec64d05ef) (w 0x192449a84f5035e 0x6be190831f193e 0xc7c0028c910b75 0x166a195c73b0642))))) (q (q (q (q (w 0x9cc39d832b035e 0xcac0d78aa08657 0xc7c1fc41af8e76 0x217c17b432b8646) (w 0x27dc17e868285ef 0xc8418f80370f26 0x28c3c7878d064a 0x118c60281ae86a7)) (q (w 0xc8418f82fc86bf 0xc9a17ec0a30f1e 0x1ec1d3864910ea 0xd4c0d783210d1a) (w 0x1a0c244819706be 0x1e3418f832505fa 0xc9c17b865a85fb 0x28c3c78321063e))) (q (q (w 0x6bc17e84f91542 0xc0429482288147 0x8a61b78b64835f 0xc8418f83af17bd) (w 0x1e3c3c587890646 0x1d4415f83ce85ef 0x14ca17ec2f70146 0x1504006806906e6)) (q (w 0x27dc3c68a2f0602 0x192449a82fd0f26 0xc94190831f0fae 0x1e3c3c580a30ea2) (w 0xbde17b82bf08c6 0x23c17ecc5f0e75 0x17c48f86d30d6e 0xbdc190831f025e)))) (q (q (q (w 0x16ec17e405f8f16 0x38c03182750da6 0xc7c02f852706ca 0x1a417b878b0642) (w 0x2f5c55881c080bf 0x118c005805f088a 0x130c463405f857e 0xe1437883a90546)) (q (w 0x104c20a89a90f26 0xc7c277858306de 0x1ddc17b82bf0642 0x1e2c051875100ba) (w 0x2a454340638a8e 0x4fc34d87650e1a 0x11540828543028e 0x1743bb800904b2))) (q (q (w 0xbdc3c580a30ea2 0x52a054c44508c6 0x149c1cc893908b2 0x1d440068937020e) (w 0x17c15f84630146 0x17e03180a900c6 0x16ea031c9c705ed 0x1cec00286f101da)) (q (w 0xed2054c321063e 0xc8c01c878d05ca 0x2a417b805f0f12 0xe602f878900c6) (w 0x1e32031c4f30345 0x18c148809d05ca 0x17c3c4832b05ee 0x18e05187510f16))))))) (q (q (q (q (q (q (w 0x217c0318c9f0e75 0xc8418f832b0cb6 0x1e4a02fc05f0f12 0x1aba01cc05f0072) (w 0x17e3c6846305ca 0x1f5c324887506b1 0xc8418f805f0f1e 0x8dc3b2405f8f16)) (q (w 0xe405187510ae2 0x1e2202fc05f01c6 0x17c031c4630152 0x2762f6800c80bf) (w 0x16ec39d84a90052 0xc7c07185710eca 0xd9c05187510642 0x8943c740a98072))) (q (q (w 0x193c4e3813f83de 0x301439d808f193e 0x1743bb8321063e 0x2a402f80a30ea2) (w 0xc3c29f817a80bf 0x1b4a054c62d0bba 0xec403d878f1396 0xc7c1cf83a70fae)) (q (w 0x171c18641a38642 0x1ec10b862d0d6e 0x68c346820d0c9e 0xc8418f81ad03b2) (w 0x13d43c5805d0eee 0xe42b8876500be 0x4fa01cc0a30ea2 0x23c35c864f01c6)))) (q (q (q (w 0x1cec0318c9f0b76 0xc8418f805f0072 0x28c3a8805d0eee 0x17e254809c8073) (w 0x14644f240638356 0x2761d7849f13de 0x8401b899d127a 0xa456b40a3859e)) (q (w 0x28c02fc1d900be 0x3a2051c47f06ce 0x1442072c03901ca 0x11742cb40e983e6) (w 0x1fd40bc413f87e2 0x6ae0eb876e8347 0xa3418682151355 0x1f8c14886230512))) (q (q (w 0x1ec10b81790346 0xc40ec868d041a 0x7be27b81ad03ea 0xc242b880a30355) (w 0x1ec1d4864a8147 0x84e61682130a22 0xce449f807f0d6d 0xb3c10980210466)) (q (w 0x28c42984e506d6 0x17c01b80b50612 0x135a02fc4f706ce 0x3c430783311122) (w 0x2a7a078c1ad09ca 0x24f41d789b301c6 0x3c42b881ab035a 0x17e02f81ef016a))))) (q (q (q (q (w 0x168c2f585f10001 0x32bc0ff81e30542 0x1c8c1128a71106e 0x2f42000c08f0ed6) (w 0xc340cb82df0c1e 0x85c27541e383fe 0x43b784e503c6 0x17643f185ff0c46)) (q (w 0x2d44ce808f02f2 0x9cc2b8803708a2 0x11fc02f806f00ba 0x84e17c841a8003) (w 0x27c00f807102c9 0x15f43d7807d0752 0x13d42b682130f46 0x21ca00fc1f5000a))) (q (q (w 0x62c0a04213852a 0x2a9402e87870b5e 0x17643f185ff0c46 0x17c037808f02f2) (w 0x51c0a4800d020e 0x15b405a812f028a 0x774635800c80bf 0xf540828b548283)) (q (w 0x23c405a4105838a 0x85648180b48317 0x62c145828d0282 0x17c0048107016a) (w 0x62e082800c8283 0x62c0ee821505b9 0x17c05a84630282 0x2d402f8d3b03ea)))) (q (q (q (w 0x5064b180b480bf 0x23c59d89c712f1 0x295c346806f0f5e 0xdac05a8463126e) (w 0x51c21c800d0ada 0x5061b980b50282 0x50429689c709d9 0x85c5d1418b88c6)) (q (w 0x23ac047850500de 0x30641d7866d132a 0x25e421f812f0f5e 0x136c2b686bd0722) (w 0x118c05a81410a5a 0x146c16641418316 0xa7407586ab08ce 0x284c0cf8a0a8317))) (q (q (w 0x25e455084f50f82 0x17c3b087af138e 0x118c0ec806f0396 0x17e0a080b50ada) (w 0x50621f8b370295 0xb3c0a5c08f00dd 0x20040c480ac842b 0x13a418840ad907a)) (q (w 0x8de553852c8313 0xc042a588f905a9 0x9ec13e823f032e 0xcfa13ac5ad0ff2) (w 0xa262318331012e 0xd14146c2bf0821 0xd3420642cd88c6 0x25e23180970512)))))) (q (q (q (q (q (w 0x1a4293811d01b1 0x13d41668097170a 0xb4457240978602 0x16fc54585050626) (w 0x10cc11882b50f52 0x23ac03f8005042e 0x289449e8b990bb2 0x1b5c3888769026a)) (q (w 0x139410888e081b3 0x94c006411d8b32 0xc041fb84a909ce 0x1ea42df896703da) (w 0x2e6449e80d9023a 0x17643f1885f0cce 0xdc09a807f144a 0x16643b487110dae))) (q (q (w 0x36600284630042 0x12a400683610709 0x7b62cc830107ee 0x94e5c388e31329) (w 0xce409a80bf1371 0x1b6c36786c90d8e 0xa2601c825300fe 0x16fc23180211766)) (q (w 0xad606c800503da 0xb3e129807f127d 0xb565c989970db9 0x162446687490061) (w 0x1fc0648a070666 0x177447582d5127e 0x7d423586730cda 0x2ecc01085bf059e)))) (q (q (q (w 0x16fc06c800508c6 0x6b405b40c9856a 0x1622033c33300ce 0xe9403380b501e2) (w 0x19cc2ee8a0704a6 0x19e2358667116e 0x24fc1dd82110511 0x199c45b806700fe)) (q (w 0x324002859908d6 0x19e231802101b2 0x166449f82110775 0x38c49f816284a7) (w 0xce44dd89b90d9a 0x1b3c09a82530db6 0x840338c230762 0xdc06480d908c6))) (q (q (w 0x2c441b18c9280cf 0xa8c52c40c980fe 0x47c2ae40d98ef6 0x35c14e823f0486) (w 0xf0c06c805d0eaa 0x1f8c4d889770c46 0xaa43d6807f026a 0xdc23587690e22)) (q (w 0x1fe231802101da 0x1e9c5cc893d0421 0x1da4388813502ea 0xec42df802101da) (w 0x1fe231859900fe 0x19cc2ee80c916dd 0x32623180670042 0x32403f8bbb0de9))))) (q (q (q (q (w 0x12c52d407f80ce 0xebc01086e103ce 0x1a2401b89b3075a 0x111442384490c72) (w 0x1fe443a866708ce 0x1f8c2df83ad0756 0x3b413589b30bae 0x1b3c36c86c7026a)) (q (w 0x19c03f86d70d8a 0x12e01c84630042 0xb8404585a714a5 0x5ec09b81390186) (w 0x26cc03e8031162e 0x1c24381870701da 0x18b423180210e26 0x11ac33985c50bba))) (q (q (w 0x6140e640318072 0x3260978d3880ff 0x119c3d440d993e6 0x2e4c130411f888a) (w 0x1f1428a82a30246 0x8da0bac781006e 0x5241b98aab03ba 0x5d20e6c9791252)) (q (w 0x17423181cd0b16 0x40c37d81f901c6 0x220415f89368207 0x118c12b81d70732) (w 0xa1a0bac103012e 0x24541b78331049a 0x5d413b889f12c2 0x24a20bac10308c6)))) (q (q (q (w 0x2b211bc1750492 0x1b740e581890c22 0x103c2da85090402 0x24dc019802b079a) (w 0x85402e8781004a 0x75c0378463039a 0xa3c0cb89790c7a 0x24a411b828b0522)) (q (w 0x412012c10302ea 0x75c012800d028e 0x118c0ba8929039a 0xae1a280b6804b) (w 0x102a056c0eb0425 0xabc18084e907a6 0xaa05bc4f5035e 0x1e02015c2cd005e))) (q (q (w 0xc045c1402f845e 0x266a081c1dd09ea 0x208c17141058c8e 0x24a406a80d3019a) (w 0x51c49440d3828e 0x33606681c881ab 0x4bc066833b0f39 0x54c06a80d30eb6)) (q (w 0x1ea2069c1471252 0x111420b87c50e86 0x1f1435587a881ab 0x1bec3e2829d088a) (w 0x33c1718537006e 0x34c21e852701fa 0x185c13b40cf86c2 0x26620a9c36101a6)))))))) (q (q (q (q (q (q (q (w 0x1ea40a9871712d6 0xd84069843d088a 0x33c3ce80f90ede 0xc040d040cf8eb6) (w 0x2413b81990f52 0xd8406782590a82 0x2bc26782dc819f 0x110c06780090606)) (q (w 0x2be00580d306c2 0x24181832f092d 0x33e1b080d30016 0x54e06782d104ed) (w 0x1c5c37d88ad02e1 0x1aa44cc861d0aba 0x79c32f887b0bba 0x5d63e2827301f2))) (q (q (w 0x207450d85570905 0x79c32f865b0c2a 0x191c3ad80f902ea 0x8fc12c846f0f76) (w 0x54c17182d70a6a 0x33c3b780370f8a 0xd8405784630f3a 0x198c1278929015f)) (q (w 0x24a4057897901a6 0xa9c2cd40af815e 0x34e01c85a0819f 0x16a20a9c0390b4d) (w 0xe431a41758072 0x66601c889a8313 0x16720d0c0390c75 0xe459041af8072)))) (q (q (q (w 0x75e01c88f4839b 0x32fa109c03918a9 0xe45b342378072 0x94e01c85c88487) (w 0x1aea12cc0390ced 0xe4024426b8072 0x7601c801c8093 0x9ba061c0390185)) (q (w 0xe405f426f8072 0x4ee01c813a817f 0x1b2143c0390935 0xe40ef406d8072) (w 0x2c601c80b083bf 0x30211dc0390475 0xe40a140c18072 0x50e1b88a108073))) (q (q (w 0x17408181dd016d 0x2de12d8345001a 0x40e20a84050285 0x2fd403480b705b9) (w 0x42408182bf045a 0x2e02e84630016 0x2c05bc0af0019 0x2fd403482dc8017)) (q (w 0xcb42304103816e 0x1a421e89710972 0x96c03982bf17ea 0x118c0058103016e) (w 0x2c5fa85268017 0x151c1c680428017 0x265c36e818506aa 0x12ac25384150f52))))) (q (q (q (q (w 0x118c15f8411004e 0x164c18e88a0804f 0x1f1c22282f5066e 0xafc2318a8508ce) (w 0x199c3d4800b0956 0x9c37d8ae70fc6 0x9e005805d0eb6 0xcdc2c981810f89)) (q (w 0x119c3e3844505ea 0x1fe433387a9150a 0x5dc37d85d70fc6 0x12ac01380e30202) (w 0x2c02e875b0e2e 0x9ea013c145025e 0x19cc1718615047e 0xa7406a84670a6e))) (q (q (w 0x44437d87a90f8a 0x38c0808445142e 0x110c293843d12e2 0x2401382bf0956) (w 0x118c02e875b0016 0x17e402681768013 0x18b42ee85c50186 0x1bec23388ff0ce6)) (q (w 0x40422281110eb6 0x10f44b880e3020e 0x118c39687b30a4e 0x119a005c0af057e) (w 0x1704333811502ae 0x342457385d70fc6 0xa3a013c29501d6 0x1f1a021c257020e)))) (q (q (q (w 0x10540b889c31222 0x9c37d80590aca 0x2c09781450e2e 0x12ac3d480090f02) (w 0xafc49b80430eb6 0x1a44b1400988c6 0x2bc0048bf5001a 0x2e15e80208013)) (q (w 0x16ca013c05d02b5 0x1740a6404388c6 0x1ce27c83f680d3 0x47206ac46303a1) (w 0x38c0b1410385e6 0x4d42b889b90223 0xaf423180210e3a 0x4462b88110822b))) (q (q (w 0xebc13b80ab0b3d 0x843d781111312 0x2ae15e800508c6 0x1b8c61080bf0771) (w 0x8439985710156 0x4543d782bd08c6 0x1743c382a30e02 0x21ec1cd83fc8157)) (q (w 0x1f34521807102f6 0xdc038c3a901da 0x1e1c2cc83af0f8e 0x446010870100ba) (w 0x30c15180370f99 0x4e431685dd0b8a 0x44423589b30ce6 0x1ccc3dc870101da)))))) (q (q (q (q (q (w 0x1743c382bd0042 0x141598c748223 0x4541828774822b 0x27c2018498822b) (w 0xccc19c87c7117a 0x232441c856b0752 0x14047870100fa 0x3e43d7859900de)) (q (w 0xf8a04fc7a30ec2 0x36208ec47f117a 0x306433981438bba 0x293c283411d823a) (w 0x285410b88eb0666 0x30641d7819d0cda 0x3244cd414d8b32 0x1c0408e81579856))) (q (q (w 0x50c32f411d8f46 0x1d8461580f907fa 0x125414889ec8287 0x1fe0ec807f0f0e) (w 0x28ec3e78217169d 0x82469c836b028e 0x217c311807f112e 0x7642ec87e311d6)) (q (w 0x27c08e859901b2 0x1f1c1d787a30ec2 0x12b41f1407f8f5e 0x1f1a03fc09f00fe) (w 0x1f8c35e86671832 0x118c3d180d903b2 0x50c03f8ac10f5e 0x1d8401b809f023a)))) (q (q (q (w 0x1fe3d784630f46 0x55c0d682ad09c5 0x32f4675409f8f46 0x20e43e3856b055a) (w 0x3b43ba809f00de 0x1fc08a87010222 0x1fe3d784630f46 0x1f441c80710f8d)) (q (w 0x1bc002870101da 0x1f63d787a30b32 0x30ac33981ad0151 0x1743c38a1508d6) (w 0x1c40d5409f81da 0x444151809f075e 0x1f343d185990e02 0x2ca038c05d0f0e))) (q (q (w 0x27a424e8c331862 0x1ee4407830f0abe 0x1743c387cd0e66 0x17a41618774813f) (w 0xb7c071881b1366 0x6b458b8b5d0c66 0x1fe404f82911062 0x18b4333887b0cd6)) (q (w 0x1e8c1d78c190ce6 0x1743c3807d00e2 0x27e23187af00fe 0x1f04408809d0181) (w 0x199c33587f9013e 0x1f343d187331832 0x27e3d7846300fe 0x14dc28c824d05c5))))) (q (q (q (q (w 0x9243ba40b38786 0x1f3414880ab0516 0x1fc3d18c2b0f82 0x2140ba411188c6) (w 0xeb40d0818904d6 0x1aac4078a7707be 0x3dc07980b30222 0x21ec0f383b501c6)) (q (w 0x1ccc3dc87e3116e 0x1f043d7807f0f9a 0x2ce23187a31856 0x1dd407d88dd0019) (w 0xa4405581111062 0x8cc289849d0abe 0x1aa423583a91842 0x1c43e685990cce))) (q (q (w 0x1fc02e878700fa 0x1f0404f87c70f5e 0x2cc23187a31856 0x1b8c1198c028157) (w 0x3ec07f8b11001a 0x9745ae40b381c6 0x8cc6854111911e 0x343f18c030cce)) (q (w 0x44407d80ff0166 0x27c3e380ab035a 0x1743c3807d00e2 0x118c03f87af0b32) (w 0x123405486b280e3 0xd2424e8b510352 0x8cc1de86a70a26 0x3e42cc83a91842)))) (q (q (q (w 0xa5c3d784630f46 0x1fc3e680710ec2 0x19ac200827480fb 0x27e235880f0cce) (w 0x1f343d7829700fa 0x1c43b080f900fe 0x27a03ec4630f46 0x27e3d1876101f2)) (q (w 0x14ac0c2826514c5 0x15643ba40ab9842 0x26cc04f81350522 0x1ebc456871d0156) (w 0x8c43d1876101f2 0x177466883568157 0x157c40f86b3032e 0xea46108513093a))) (q (q (w 0x2ac380829d013e 0x166403e87870462 0x1fc3e687af0f46 0x1f6038876108c6) (w 0x26c42bb852304e9 0x1c042fc829d0bae 0x3e40378005011e 0x225c11789d28157)) (q (w 0x17743c38701140e 0x19cc1488297053a 0x1f1c1d78c19013e 0x1ebc3d180ab00fa) (w 0x1d84231807f0f9a 0x6f4289407d80e2 0x1bc03d823306ae 0x20743e38b15140e))))))) (q (q (q (q (q (q (w 0x1b8c1d483af0bba 0xee44c4865f0cb6 0x1f43e08c2b03ce 0x1ebc038876101f2) (w 0x1c62cc84630f46 0xe203ec2bf0879 0x1c44e3407f853a 0x1e1c12b84290f8e)) (q (w 0x1ba04fc77500ba 0x27e3ba809f1236 0x14e4055c0710b35 0x6dc12b84d904da) (w 0xaf404f84d90982 0x13042ad828a8167 0xaf404f411584ae 0x32059c0b3022a))) (q (q (w 0xa2c0ec8255072a 0x27c05982570982 0x3e41dc409f857a 0x2aa08ec7a30167) (w 0x193c0ef806f09ee 0x1ccc3dc8897170e 0x1e1c3d183b10132 0x26608e876100ba)) (q (w 0x2ae14b851d0ab9 0x8f2014c02916b9 0x119a08ec1db0506 0x21ec42c83fb181a) (w 0x2c20a1c6230c56 0x45c05c83fd002e 0x184c2e185b1108a 0x94a00bc0eb1436)))) (q (q (q (w 0x13408b80b90022 0x2c618084a08023 0xa7a017c233005d 0x191c08c40b9875e) (w 0xea44ca41578df6 0x60616f885482b7 0x116c2c3419d81c6 0x6de0a2820e8343)) (q (w 0x10a0dec3330519 0x258419841d1882a 0x3f40e441df88c6 0x726119806e81fb) (w 0x826069863f06d9 0x83e0c2822f128d 0x2a22116cb1500dd 0x23c42b3422f8752))) (q (q (w 0x8f628782cb086a 0x60a129c56d00e1 0x67c68d827f047e 0x2cc42ee822c8307) (w 0x2a7423382df0ce6 0x1ba12ac4450856 0x2c540bb80c98192 0x118c0108255068e)) (q (w 0x574634425b8546 0x96c071802102bb 0x1e8402e87790f46 0x118c3cb856d08c6) (w 0x19cc086806e84cb 0x111421584671a72 0x30640b28920821b 0x25ca0b2c7e30cce))))) (q (q (q (q (w 0x594064cba50192 0x15c43d68773021a 0x622086c56d00e2 0x1aac407837d02aa) (w 0x53c1e285191446 0x24f43b58d3d0002 0x615185710ada 0x119c35585170ccd)) (q (w 0x21d41c1855c82cb 0x2e9403741898ff2 0x6242eb8627092a 0x43400081898546) (w 0xce443c400180d2 0x1dcc3df80c9021b 0x5942228a3c84d7 0x1144184812903ce))) (q (q (w 0x9aa094c571127a 0x147a0b2c5710312 0x2eac0378a150686 0x4a40b2877b004e) (w 0x118c000836704d6 0x15b4038857100ba 0x38c0ae8c928003 0x15b42b880710002)) (q (w 0x9ea000c46304ca 0x99c2d68875034e 0x1d7c06480650bae 0x15c464880130ee6) (w 0x35c11d897c8253 0x11dc0c5829d002e 0x24f42c487230ed6 0x6c3bd40178ae2)))) (q (q (q (w 0x4a400b80650312 0x4c648856d00e2 0x30a000c4630002 0x4e431685dd0b8a) (w 0x5e23589b30ce6 0x18aa00dc03908cd 0x13940b588c7045e 0xf0c28540398b32)) (q (w 0x1acc249855d0a6e 0xa8c12b87f70cbe 0x40e11981028187 0x49c03783af0f8a) (w 0xce44178849142a 0x118c3d0852f0f7e 0x1c20aec0010253 0x5763b9815d0ade))) (q (q (w 0x199c2338d1d0d0d 0x118c3d080c90fc6 0x326000815d0252 0x95c18081b108e9) (w 0x4a623180210b16 0x231c042813302b5 0x15cc12d84e501ca 0x16642ba863d0e1e)) (q (w 0x118c393800b0042 0x2d7c337400b8546 0x1c44e1870f028a 0x1e6c0e9879d0016) (w 0x401082570252 0x118c02e87790546 0x554062400b8192 0x17744b9817b0586)))))) (q (q (q (q (q (w 0x288c35586b307be 0xf0c29a85370aba 0x31607682a3029e 0x116c48940e580d2) (w 0x203c02585370253 0x101c46383a903e6 0x5a0a7c59909ca 0xebc3b687b10e56)) (q (w 0x56e07682a303a6 0x2e4c1fe845b1479 0x3b41518647020a 0x3940adc15b020b) (w 0x32400582a3029e 0x68401640e58002 0x396000805d01ca 0x2b4c54e857b0d55))) (q (q (w 0x1c4175815d8546 0x396064805d01ca 0x30c0138cb30059 0x32402e800101ca) (w 0x116c388400b8016 0x26e451e8135004f 0x326231879707fa 0x32419c852f0f4d)) (q (w 0x3b406187691732 0xa8c23187970002 0x174005877b0f5a 0x46416388708017) (w 0x234c2eb833313e6 0x3bc2cc830104ea 0x26c13d40c3853a 0x1acc35480e58c2a)))) (q (q (q (w 0x3be1808b5081db 0x9f4233801500fd 0x171430a8667022e 0x285432f887b0272) (w 0x3ba00ac1191376 0xebc082407f8b32 0x6ec00b80c5029e 0x324400980011152)) (q (w 0x1d7c3ab872108c6 0x48200bc00b0e9a 0x4d40bd80310fa2 0xebc33989b30bba) (w 0x1664108875b1832 0x2ae43ad40318e9a 0x285436683a9075e 0x1072077c3390772))) (q (q (w 0x1d64180803104d2 0x400b874f01de 0x118c0098c910376 0x68403840178016) (w 0x1dcc096856f0e36 0xe4062815a8063 0x22a4018815d00e2 0x2c23180130002)) (q (w 0x26c13f4031802e 0x19cc33381970c2a 0x8443e28c19029a 0x3162b780710b32) (w 0xea41d78ab90f89 0xce41dc8a150dc2 0x15bc03880c50f7e 0xf02062c7850ee6))))) (q (q (q (q (w 0xa74061807f0176 0x1d8c5d580148187 0x3be14e87250efa 0x41605d81e70ed9) (w 0xa74323872d0029 0x19cc0728666802b 0x14dc19a80151832 0x414076861d18fa)) (q (w 0xa7423180c301de 0x171400840158aea 0x26ec4648a850cbe 0xccc2eb866b0232) (w 0x15bc14e807f04ea 0x1714333801a8023 0x197c43d80850116 0x4644dd88c9142a))) (q (q (w 0x15bc39180110d2a 0xa7400a807106f6 0x32440098031018a 0x5c005800108c6) (w 0x4bc0a8806e8023 0x1c42668973174a 0x3244009825502ba 0x59a00ac75f08c6)) (q (w 0xbc23c40178602 0x1b3403d806f075e 0xee44178849142a 0x5400b87590672) (w 0x4c64880110002 0x281a00ac4630016 0x55c27e80d90296 0x57403880bb0072)))) (q (q (q (w 0x4454801704d6 0x2c2318c910026 0x6e00a8011057a 0x5e0088001002d) (w 0x19405d8bab0231 0x34ea017c2bd0aea 0xb43bf81451092 0x65c2d6811a8063)) (q (w 0x8c406c820d0bae 0x1c5201cc59903b2 0x8fc3338927150a 0x2e944248afd0fc6) (w 0x191a05dc013011e 0x1f8c46486671832 0x12cc06c803900f6 0xa7401880bb00de))) (q (q (w 0x118c009802f00e2 0x400d801704d6 0x2c2318c910026 0x4600a8011057a) (w 0x14d42a583c303e1 0xcd43bd401580fe 0x1fb419c87a90192 0x14dc24e80150f4e)) (q (w 0x2e64076861d0abe 0x563d6829d0ed2 0x1e9a00bc0d90459 0x157c08d81190902) (w 0x1fe42d6887504ea 0x5c00a401b853a 0x1d543d6801b0bae 0x4c0008c910022))))))))) (q (q (q (q (q (q (q (q (w 0x206a000c4630016 0x78a005cc7b0052 0x188c00f84e5042e 0x17643f186fb0bfe) (w 0x1bc58a8839011e 0x118c6348b6d0016 0x1bea005c9450dea 0x1bfc37c809d05ce)) (q (w 0x44a284630de6 0x139447488908023 0x32b437d83470d8a 0x246c0378389162a) (w 0x2514008800b0522 0x2e00086f50dfe 0x16b443a80ab07f5 0x5c2eb80118ff2))) (q (q (w 0x2c2be4015928a 0x118c37980150dd6 0x11a005c0010dfe 0x177437d8b150392) (w 0x197c36283a9075e 0xce40f383b91312 0x5429786f8802b 0x437a84630de6)) (q (w 0x15fc136850a8037 0x95c26081150516 0x119c44981e6803f 0xa440588ad30df2) (w 0x1c42658257003e 0x118c37986ff0036 0x6e00580010dea 0x8443358c190df5)))) (q (q (q (w 0xa600a86f904ea 0x132c569896b002d 0x1bac133802900e2 0x1bfc2cc800b0036) (w 0x1bbc37a84630de6 0x33a4648400b8002 0x17ec37d401b88c6 0x1bd448d806f0712)) (q (w 0x251400d82910dde 0xa2a00dc0010016 0x32440718291049a 0xa600d84630016) (w 0x13940a785f5003d 0x437786f50dfe 0x6c231800b1922 0x304407402f8052))) (q (q (w 0x1bec60c83af0cce 0xa429786f9005e 0x1bcc37f86e70036 0x2c64880010dea) (w 0x42be401b88c6 0xa4400f84ca8053 0x42318c910052 0x132c0a2833c803f)) (q (w 0xa400f89c30dca 0x38c648801b00e2 0x1bbc23186f50016 0x33c4500400b8002) (w 0x19cc33386150136 0xc0410886fb1832 0x324400a86f9128a 0x17437586f30b32))))) (q (q (q (q (w 0x2c03286ed0dea 0x15f400ac00108c6 0x6dc372401b8002 0x5c3f18667150a) (w 0x1c0402e86eb0996 0x1bcc37a8c910036 0x54005805d08c6 0x2e01b80018002)) (q (w 0x153c21588f10c19 0x2c000846315a2 0xac4006400b84a6 0xdc177858b0596) (w 0x108c478897e802b 0x8f428783e9086a 0x2c00084630596 0x9f2000c001006e))) (q (q (w 0x1c2005c0a9032e 0x49200dc56d00ca 0x233c5768b5d01f6 0x5ec054807b0522) (w 0x7e0d680010b32 0x38c36582170301 0x9c40978aed00f6 0x7bc48d88cf15ae)) (q (w 0x400281d900d2 0x118c00980210053 0x7c0718110805f 0x24f460c86730bba) (w 0x1a407880290356 0x1c42b88001000a 0x30643b7401f8ada 0x189c335816b0053)))) (q (q (q (w 0x16244ce84510022 0x341c0b840318ae2 0x199c24a8c1908ce 0x4bc4b140398c46) (w 0x1b02034c1d902ee 0x1a43f186670072 0xc62b680710062 0x30444b1842b1525)) (q (w 0xc407c858903b2 0x189a018c56d00e2 0x1da424a80f90022 0x1eb43bd88950eaa) (w 0x1400f80118062 0x7e01785710002 0xdc2b6867900e1 0x7e0008005003e))) (q (q (w 0x118c01080750651 0xbe23180130002 0x12a4018c59f0001 0x1d3405986ce8073) (w 0x10dc69c40698eda 0xd9c03480758aa6 0xd9c254802f0072 0x7c2b88001000a)) (q (w 0x1403a87688073 0xe41b385710002 0xdac5064039803e 0xce405a8853008e) (w 0x12a401785990eda 0xbe000800506ce 0x8cc2cc81d9030d 0x15c4017876880d3)))))) (q (q (q (q (q (w 0x1400f823300d2 0xd42017c0390002 0x18c1948437121e 0x28c25480010aa6) (w 0x18e1b38001000a 0x118c03180110025 0xe400f8001000a 0x1d2008c571005e)) (q (w 0x14008803706ce 0x802008c01f0002 0x19a00fc18f031a 0x44000802f841e) (w 0x18e45680008073 0x1400888ad0071 0x118c008801b0002 0x166430a800a8023))) (q (q (w 0xb4426985928017 0x4a200dc01109fe 0x8cc074403985a2 0x1cc1198bcc80d3) (w 0xf442548361001a 0x400280110602 0xdc000806700e7 0x5bc330807680eb)) (q (w 0x12a421a842703da 0xc041e8807309fe 0x406e80050022 0x2382039c03700ea) (w 0xc3203ac4e50466 0x85c2c982df076e 0xb8c40983c3084e 0xb44418800d01c6)))) (q (q (q (w 0xaac34b8163049a 0xb400080050022 0x84000801100ce 0x1de00881a108c6) (w 0xc611988130061 0x1ac09786951371 0xdcc048805b03b6 0x16640b1859f01c6)) (q (w 0x4401884630042 0x40338001000a 0xeea02dc07700e6 0x118c01087670772) (w 0x58c0718b9900e6 0x19e00880770002 0x21941b9811d1025 0x14155859f1062))) (q (q (w 0x16c03380310002 0x12a018c001000a 0x142025c0110342 0x44081405b81f2) (w 0x277a033c001000a 0x219c336812311d6 0x13140dc821708ce 0x109c2aa85b709b6)) (q (w 0x1400d8599088a 0x12c033802d0002 0x12e03980110062 0x188c027c87b009d) (w 0x6e41e18217061a 0x164c26282e305be 0x142cc89210d1e 0x6c00882d10002))))) (q (q (q (q (w 0x1d5444a824a8037 0x12c17187690e22 0x84016801b084e 0xc400882d108c6) (w 0x6e00881a100e6 0x197c016c1e70ecd 0x1426e82970016 0x1c423180210002)) (q (w 0x4402d81bb05d6 0xc403984630042 0x1492005c01b00e2 0x6e20f8ac109d2) (w 0xb8a005c0370015 0x9446088963086a 0x400281d90022 0x281a005c00b0023))) (q (q (w 0xbc00240318c16 0x2a000c00b0002 0x6008800100c6 0x1623881750cf5) (w 0x271a005c0011809 0x467a40118002 0x12e2d5806c805f 0x18e27288e90895)) (q (w 0x257a033c00b00dd 0x90c0d786730116 0x5540998131143e 0x90c042899480d7) (w 0x8ac2d1806b1366 0x1ae5b4830f05d2 0x1c627a80010b35 0x119c2bc823701e9)))) (q (q (q (w 0x1ce33986b31382 0xf4203bc4f50421 0x119c3b4407f86ba 0x23c11280488123) (w 0x2a60008c0a8137 0x82055c12f0a4d 0x7ec39640b18a4e 0x301442140b3831a)) (q (w 0x2ee000807106ce 0x180a060c00b1085 0x3fc0478225054a 0x127c05186bf00de) (w 0x1db41d781e90dda 0x1aa051c0010ede 0x340c051874d02da 0x26741d7803f0e12))) (q (q (w 0x2ec3b787230ed6 0x24f42b8800100e2 0x28e04c86e280d7 0x1ae228806b0169) (w 0x1c4205dc16b0045 0x1afa061c0010c2e 0xf9a062c001020e 0x179c3b780d30116)) (q (w 0x1c2409981311066 0x2d24071836b0ed2 0xafc29383650c2e 0x43ba8723025e) (w 0x1c2410985728193 0x435f800f0e46 0xed44448c9e81b3 0x185c21f83c306d6))))))) (q (q (q (q (q (q (w 0xce409780d908b6 0x1bc3b680c90042 0x1da40008775005e 0x366038806b0ee6) (w 0xebc33a81731311 0x3643b7876901bb 0x324010876d0672 0x5aa06cc07100d6)) (q (w 0x1da400080f90286 0x3963a680210ee6 0x127c0d4813b0d65 0x1d340b680e50ede) (w 0x1db4064802101b2 0x1ac03887730eea 0xc5461c40c9825e 0x13bc22d86170b1e))) (q (q (w 0x427d871b1a42 0x396062852681b3 0xc3447e81730285 0x11ca076c001025e) (w 0x85c000895d1452 0x4bc072802101da 0xbc03782c90586 0x244c18a884281db)) (q (w 0x3b4061802701df 0x4d4097802f01b2 0x3fc0bf8168804f 0x240454e803d0e02) (w 0x328453c40c3888a 0x196c251885f103a 0xf0c1b583b503ee 0x11c4061843d087e)))) (q (q (q (w 0x1a541dd867b0bde 0x8404c81cd02a6 0x4bc35f80e5001e 0x9cc16181370272) (w 0x4d438e87330f82 0x9c3e687af0002 0x844f787ac804f 0x116c30b807d0786)) (q (w 0x4bc3df871b0f8a 0x37204cc001026a 0x30e47187170672 0x2cec1d78173078d) (w 0x122415081a481b3 0x217c40e830b1942 0x197c32d84710c5a 0x54c1da867b0bde))) (q (q (w 0x1cb43dd8647039a 0xdac09b813901b2 0x116c30b843f0786 0x39400780210186) (w 0x9cc09a812f0d7e 0xbb43d440c38002 0x264061800b00de 0xbb44b640998586)) (q (w 0x9c04c80c38f8e 0x4064806b00e2 0x38c07c80b0804f 0x1c1c058c9170133) (w 0xa5c05840d9869e 0x3640d087cd0376 0x4d416382c3004e 0x9e035812f0192))))) (q (q (q (q (w 0x98203ac4f700e9 0x20cc34040b19162 0xfaa064c00109ca 0x441980c90752) (w 0x130c09f81de81b3 0x245416f81c106de 0x25840668b691122 0x8c23685270086)) (q (w 0x1da2066c001057e 0xccc52640ed818a 0x3b44b084111122 0x1dcc017806f011e) (w 0x2e2078c001057e 0x16f43b440b98002 0x104448a833306d6 0x3c43b780ed12c2))) (q (q (w 0x3b60008773057e 0x11c26a821707b5 0x2cb41d484e509de 0x1adc2ec836b10be) (w 0xbc037808f02f2 0x1db407680210672 0x11c431b85f681e3 0x5e42eb89350322)) (q (w 0x34c07989b881eb 0x22c01087230bce 0xce407880f5010a 0x1dcc3b680ed0042) (w 0x22e15f80d8810b 0x22445a980ef0875 0x13bc514804701d2 0x11e00084e5080e)))) (q (q (q (w 0x34e14282c10619 0x188c0698217008d 0xbc03781790fc6 0xbc037808f00d6) (w 0x1c40358027010a 0x9400587ea81a7 0x10ec1e183f881b3 0x47c3238abf06d6)) (q (w 0x84005806f05da 0x217c2eb887501b2 0x5e43f186670bb2 0x41c040d98002) (w 0x34c04280d901db 0x216035802700e2 0x240419980df0a8d 0x31460789610822))) (q (q (w 0x415f86bf01ca 0x425840d38f5e 0x1adc1b587af01b3 0x199c06980210672) (w 0x5e42eb87e310ea 0x23c4b740d38f82 0x1f34061800101a6 0x1ac03880850eea)) (q (w 0x2252042c001004e 0x181c058844512d6 0x5e4045802101f2 0x1c43df806b004e) (w 0x4042875f0ee6 0x49c034806e8187 0x13bc20380c3011e 0x1d62034c06b09ca)))))) (q (q (q (q (q (w 0x21d40b5805b03ce 0x188c05d80210bae 0x2ee038806b0fc6 0x30e15f80d50191) (w 0x1c402d802100ea 0x5e4047806f00d6 0x9c03480bb02ee 0x16c0104069810a)) (q (w 0x1f1405c87ac80eb 0x1da405c876e8177 0xa5c06680e30162 0x5e43f186230176) (w 0x105205dc023057e 0x10c4b086ff1222 0x17740bb80e301d6 0x1f143d68c190ce6))) (q (q (w 0x1da2069c001057e 0x33407180b10052 0x8c14b86230cce 0x24540198b248053) (w 0x38c4b084110696 0x34c01487e302ee 0x1ec047806f09ee 0xafc011846d0176)) (q (w 0x30643dd40298002 0x2254058403383ce 0x199c01987690eaa 0x5dc2eb87e310ea) (w 0x1c4014802100b6 0x1a40358085004e 0x19cc31686648053 0x111422c8467032a)))) (q (q (q (w 0x10543d7836f0a8e 0x3ac01087010086 0xa5c05880e301f2 0xa43ba87cd0ec2) (w 0x9e0358027010a 0x362014c0ff02c5 0x217c33383a706d6 0x175c2ec87e310ea)) (q (w 0x57401484ca8067 0x15d43b98b990d7e 0x15410440698002 0x1565c383a706ee) (w 0x1c40358069004d 0x15607b805480d3 0x1a6013856f00d1 0x1da456981c70d55))) (q (q (w 0x5b43a680270ee6 0x9e013856f00d2 0x1d8c09a80390e15 0x845d580328073) (w 0x1bc047808b02f2 0xe4038877f005e 0x9c3b1856f0f0e 0xce013877b00d6)) (q (w 0xe60108bab01b9 0x1d3c52282790995 0x39429385150c2e 0x4d43858039057e) (w 0x43bf8763025e 0xafc07680b88073 0x1a6013878100d6 0x8203dc0bf1365))))) (q (q (q (q (w 0x147c01c807b00d2 0x1c9403580330f02 0x1dec038877f0f0a 0x7c0244027804e) (w 0xcdc4c14033910e 0xe600082bf0632 0x137a013c037004d 0xf345b540498002)) (q (w 0x23420a840d081e 0x3ac01085710dda 0x1a600080e301f2 0xd6c1d88063127d) (w 0xb4c0a04063816a 0x1134224836b0332 0x18c23483a3088a 0x1f8c42f86671382))) (q (q (w 0x1bc58a808f0bb2 0x1dac01f87090152 0x449e80690ae2 0x3e404b8020807f) (w 0x9fa031c03f01c6 0x8a2034c201058a 0x13845d38331000e 0x1fc2368069032e)) (q (w 0x1e03784f50602 0x75a034c30108d9 0xf7c03984f1155a 0xdf436783a906b6) (w 0x7ac23583fb1832 0x270403480210122 0x1c3b587730ed2 0x16b443a85ff0cce)))) (q (q (q (w 0x17643f185dd0ff2 0x1bc58a808f0bae 0x18c01f847f0152 0x1742c48007806e) (w 0x1740038051007f 0x1bc41c875a80a3 0x1440dd80a900ee 0x174003803f0eaa)) (q (w 0x5f41628d26800f 0x116c566403f8b72 0x160c9800480a3 0x1eea031c12f0131) (w 0x5ec57887e30126 0xb2403182c7011e 0x23c578406b8ae2 0x18c03587a700e7))) (q (q (w 0x18e2b882c70592 0x130c20a80510e01 0xafc48085470092 0x124607834a8093) (w 0xafc021804992c2 0x3ac003809908da 0x407c802101c6 0x1f82035c56f0ae2)) (q (w 0x23c01f40779832 0x5dc3f1866700ee 0x904002407780de 0x9fc24280890106) (w 0x1ea45be87ed007e 0x24d403b85710f4e 0x1ac0bb85d70b5a 0x2c037805d00c6)))))))) (q (q (q (q (q (w 0x20e2002c037000e 0x1d6c011802100b6 0x1bc2b880050eaa 0x33d4002c05d0016) (w 0x2ac03a405b8002 0x1d9a031c0e300ba 0x2bc426188e300a2 0x8c236808f06ca)) (q (w 0x4bc037800700ba 0x1d9c03981ba80d7 0x238c25f870680e7 0x11c028846f042e) (w 0x8403984e51086 0x1bc003805d00d6 0x4d416382c900c6 0x3ac02440518ae2))) (q (q (w 0x10c011846d057e 0x38c003805d0a4e 0x1d42b8856f0002 0xfa024c57100ba) (w 0xfe3b3808f033e 0xfc0618235008d 0x15c4003805d0046 0xfe002806f006e)) (q (w 0xb427282ff0b6d 0x15c4003803f0042 0x1240bb85d710ea 0x16002805b00a2) (w 0x67c044825904fd 0x104095402d809a 0xf342a88331030a 0x23405c8603082a)))) (q (q (q (w 0x127c3b4821506b6 0x67c01b87730ede 0x1c3b6800b00de 0x1bb407c802101c6) (w 0x1402e874d01d6 0x6f42c2403f8002 0x8401f835b011e 0x1dcc3b480e301f2)) (q (w 0x1bc0cf876f006e 0x1db402e874d0016 0xfe0008007000a 0x18540bb802d02f5) (w 0xfc41c402d8bba 0x2c037876f0ed2 0x8c4470400b800a 0xd9c05a84e51086))) (q (q (w 0x74201fc4ef006e 0x17fc10081cb0d7a 0x67c04781790bb2 0xfc0558cf500de) (w 0x3e407580210dda 0x1d34003876d01c6 0x4002800b00ba 0xd9c06080b48043)) (q (w 0xbe017800a807f 0x9fc0ea8003048d 0x168c2d685f10c0a 0x34a40f0829b0bae) (w 0x23c6608873162a 0xfc017806f033e 0x1db4391876b0042 0x1dcc02e874d000e))))) (w 0xe0058005006e 0x204113819f03fd 0x1638b86c70e2a 0x3c0010885))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,1581242),(2,747788327763751478406345515036),(3,14094516378),(4,1080982120619196528),(8,241),(9,14362787926),(10,16711606386),(11,1288132303604080662),(12,119309226369078),(13,1139547609486270578),(14,1860211499453505570),(15,166029410197518),(17,118209714733110),(18,131955825238128),(19,1573050),(20,100615582703730),(21,127008022519922),(22,130870426294835065087451158),(24,391843957598109710),(25,15975330763532558262286),(28,1139547610359193714),(33,118761685434482),(37,106390084262519086766161954),(39,1860113102155735122),(42,6774579849564469983860747317428238),(44,999917328266371207),(46,1581239),(47,16913195123),(48,131954280898624),(50,139102583791803),(51,46),(52,15503908978),(54,1837662170403078241),(56,231),(62,999920077984972914),(67,69520134538887693346193522),(73,27649777761),(74,10588822941716588077070),(77,15975389329570308415522),(78,4464630041924179075159),(79,1135009922716500082),(80,36574175471421786637598734),(81,9298122862643030843489),(86,292764215503274009),(87,16107331696),(89,11142914320168420458531),(91,131950657454192),(92,115456305012750),(97,76473708761179823700836466),(98,8486470648441726771297),(100,76473708761179823701377232),(101,139104194404539),(103,999901933895573618),(104,139104932872306),(107,544965794837250073),(109,139104394649649),(112,72544035498902456233623639),(115,8486344548204064129138),(116,8892402629995918655633),(118,15),(126,1035946122064060530),(134,157786831511574),(135,139103389196475),(137,3837386685925720252463),(138,846779546632380530),(140,1540278906014588953),(143,193530154426480),(149,972865490711134344),(158,508942495779250218),(169,1823976541990764550),(172,247723820377620494),(175,56826413068072139926716430),(176,136903694426226),(184,9150666030035837517881),(186,1841990940500246534),(193,886458763679773548573985464342),(205,1139547609352470712),(206,851263347063390222),(209,292764765326098446),(212,1693419987324641335),(217,1292595222442278960),(219,106115422724210),(223,247725469846388753),(225,277330306866150151540575690786),(226,8486502191233452327059),(233,544997684231807032),(234,1342104577746755594),(242,216198623455789070),(243,188023401275414),(249,132505379938449),(252,118209782145162),(257,508963389251969038),(258,896319142465953906),(259,9150666050927229141048),(261,614090803521047506708350033967),(264,1139543212849684594),(266,1761295),(283,14942425704640249831496),(284,34458075653723773915750434),(289,1751930493898776586),(290,72544035116048654251974678),(307,1116998272919207993),(311,34155844189827761848049698),(320,8191300209317694275598),(323,15975330763532558262306),(329,139104060137642),(349,16980582593),(351,14430134386),(360,16980549746),(375,136901748514951),(384,15504007282),(387,124808731189362),(396,139104933027954),(397,292764215570276366),(407,115461405950066),(413,8855473044873370066970),(414,842273745968218226),(421,8486502191235264069766),(423,9150404801458388541468),(432,14161174642),(434,118211057238130),(435,15436898419),(442,1598832846251032610),(452,508960088569348143),(457,1139547610493182105),(459,139100771770507),(474,188023401275474),(479,594272881453273220781851115656),(484,4169256925423617753102),(491,106115490013344),(496,124259243548786),(502,6899883986427813683214),(505,1139532765072941213),(515,139104060350578),(521,136903762043084),(522,119311441690777),(525,139104395690160),(532,842270994436988975),(544,1139528916983570547),(566,15168364658),(568,23757471843),(574,139101174235289),(603,134155586953330),(604,1139516821147566234),(608,842274297670066290),(612,58035154348203282918801422),(616,139104396001435),(629,16980517040),(646,999920077314154653),(647,136903292051570),(659,118207835979890),(660,139103389048946),(662,129755929460851),(664,139104932913266),(669,69520134534379144305754226),(670,391858252256043022),(676,842273747041992818),(678,846779546565034098),(688,139102651064474),(697,224308694499386),(706,36574175471417937675730958),(709,102816619257970),(714,96723363809152957745594416),(721,1747451633954258978),(722,282280554242609088729612304402),(725,1842027226129039394),(726,3449143),(727,9298239982621621100591),(728,3514655),(732,2029367048981885141006),(735,16107307089),(741,508966138500882524),(749,1121530462063755417),(750,3547423),(752,1787984030600593442),(764,157233853964302),(767,3481903),(771,8191345217275750178830),(776,75263823593769874975285383),(780,12322934004627232448526),(782,1693419988129865753),(790,3547457),(791,8191264180520675368982),(798,139100771729565),(803,1080990361923018823),(805,43985431379982),(809,139104932790425),(812,8855473044873369821198),(817,139100771729562),(839,16980345011),(844,193531027005537),(848,216198623455821838),(853,544999333096554552),(854,508960090381213718),(863,8486502173637977514081),(874,1139547611030405303),(884,9335174029561080512725),(891,9298023790046486437952),(926,463918595878346769),(1002,1080969473349263407),(1008,8855473083357954695207),(1009,3383583),(1014,1117019159009239136),(1016,9150621010532305518689),(1017,2941215),(1020,3449209),(1028,3383599),(1035,7084297404314104045593),(1036,1585335794821365789),(1037,98416425255046),(1043,138552827338838),(1044,29058351118),(1047,56630687506446),(1051,1441214007528063023),(1052,62128916914198),(1054,8191322754810400415879),(1060,56630687686681),(1065,1139543212849643722),(1081,252231818856939542),(1082,3449175),(1086,69520318997255801788555286),(1090,999917878961627271),(1098,1116998272918749241),(1105,1139516821147631770),(1106,131953274781743),(1115,3383631),(1131,13208413754460270542886),(1132,292764765326065678),(1135,216198623187353614),(1141,3481969),(1144,12550873242),(1150,2398346971951317467150),(1154,13208332681418425950255),(1174,4169401060403439853593),(1176,1116998270905163831),(1178,3449191),(1184,122059885076619),(1192,13577312604388260847663),(1198,139103120760986),(1201,12550750362),(1204,47834258948118),(1208,122059885224090),(1212,138554572169328),(1216,1441220604597829661),(1221,138555109081203),(1222,8855473062466562695215),(1232,1139540462862303411),(1248,23623114825),(1258,999917878962176135),(1260,1504264404458881038),(1273,157236001693722),(1283,157236001693710),(1285,166029410254886),(1295,193521630584924),(1305,238048629981240),(1314,118207768879242),(1338,106115489857689),(1343,1139543211641413819),(1346,193522435891229),(1350,252231818856939545),(1355,139104597409985),(1362,1974487),(1365,122060556165259),(1370,463901551636111385),(1373,139104932954299),(1376,136903761952921),(1384,139104932823227),(1385,563016480116449336),(1418,19193520150),(1427,14905419607257471377442),(1443,8006855301971831169081),(1446,8855486620552499224726),(1470,1035927976296177703),(1490,157236001628185),(1493,1035945574924869696),(1520,139100771664029),(1526,139104597450940),(1539,118761685827734),(1546,1080963972637270070),(1551,139101174431920),(1557,1135033558256771143),(1571,819740354534367366),(1579,999920077112828061),(1589,842274297670328455),(1590,118211594469526),(1605,1139516821147631786),(1608,117659959230487),(1610,8486186851289478258711),(1612,9150620988537844391975),(1616,1504258906229653551),(1632,26391433494550),(1651,19193520154),(1665,21542871137),(1677,13208332681419566800943),(1681,292764765326270486),(1684,211692274780913678),(1694,53332153016342),(1698,194069641224206),(1700,1585405617769676897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569657 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20f2005c0010875 0x44b840218002 0xde000895c805f 0x2aaa01fc00113a9) (w 0x41a540478002 0x13600089408093 0x18ba028c0010d7d 0x4442405b8002)) (q (w 0x166000805880c7 0x1fc2035c00118ad 0x45a6406f8002 0x1d600081c480e7) (w 0x184203bc0010c0d 0x4140407b8002 0x206000850c80ff 0x33a041c00107e5))) (q (q (w 0x403e40858002 0x1f60fa81b48003 0x14ea044c1f501cd 0x7d403a408b83ea) (w 0x21e0fa808680eb 0x235a046c1f501c1 0x7cc06440918666 0x139420380c3057e)) (q (w 0xe0018026812f 0x1402005c3c30015 0xccc6034027844a 0x28e05187c08133) (w 0xa054c2bd0005 0x131c4d040ab8196 0xbec041863d08b6 0x92400140838006)))) (q (q (q (w 0x2d612780028163 0xa05dc2f10005 0x77400140bf85f2 0x30e0a480028183) (w 0xa064c1470005 0xb6400140cb828a 0x33e16d8002819b 0xa069c0a903a9)) (q (w 0x2a42b94047808e 0x226044800281ab 0xa06cc10f0005 0x12e400140dd95a2) (w 0x38655d800281bf 0xa072cbe10005 0x13400140e791e2 0x3be53f8002809b))) (q (q (w 0xa078cc6b0005 0x198c00140f58a1e 0x3fe294800281f7 0xa081cc8b0005) (w 0x1ac001408b8116 0x4162a4800280d7 0xa083c2930005 0xcf4001410f8a9a)) (q (w 0x45e05485a48223 0xa08dc3930005 0x10a4001411d87da 0x48e10280028243) (w 0xa043c0870005 0x162c00141259146 0x1960328002824f 0xa094c9630005))))) (q (q (q (q (w 0x57c001412d8982 0x4d622080028263 0xa040c0810005 0x214001413785de) (w 0x27e04f8002810b 0xa004c0090005 0x5c0014115822a 0x4e61cb8002802f)) (q (w 0xb2001c1b70005 0x2a14383402d8152 0x13c33340a98ec2 0x2a027c5bf08d6) (w 0x28c3d7400b86d6 0x97c12e83168147 0x4fe14b80308277 0x16520a0c361065d))) (q (q (w 0x1f8c47586230a0e 0x2eac26441438bb2 0x235a0a2c013011e 0x4c49a84150132) (w 0x3ac07c85fd0dde 0x67c6948a0b01c6 0x1dfc3c2874f011e 0xebc2c2409980ce)) (q (w 0x1054603877b0666 0x21cc377801301c6 0x1d3c0cf8a8d0226 0x192a089c49f00ce) (w 0x1e9a029c05700a6 0x20dc1e4819f1a06 0x1d5202bc067052e 0x1ca0a3c507182a)))) (q (q (q (w 0xa442b1827d01c6 0x1ce2a7819b0826 0x1be408dc49d0235 0x72c0944027804e) (w 0x2fb413180fa8293 0x1a7401340fb817e 0x1dfc26d80330636 0x1ec403382bb01c2)) (q (w 0x29401a40278f76 0x22941a0803d01c6 0xc5c198800d03ca 0x2d41eb81cb0182) (w 0x49406f80e70ac2 0xdc05f806700ca 0xf402b877e807b 0x19c03e80270f7e))) (q (q (w 0x29607680fb0f76 0x1dfc05ac0e7183d 0x85c20d87bb044a 0x19c3e080bf014a) (w 0x209c07c8cc0814b 0x3ec06fc06700be 0x1e12073c067033e 0x10543298c070122)) (q (w 0x9ba048c7810dde 0x20c44a834f02aa 0x1edc39887c50252 0xc3414882970336) (w 0x4c0bc8091061e 0x3e449a85b10c46 0x180440480e301d6 0x7fc46f803d0bfa)))))) (q (q (q (q (q (w 0x19c0cf80df006e 0x39c033807d011e 0x34a2048c56d014a 0x209c07c80670292) (w 0x19c06fc08f00be 0x46c37740e789d6 0x11143bd892d0b96 0x19c07080dd09b6)) (q (w 0x34c030805281bb 0x17842f980dd0132 0x1c943be8221043a 0x85c05a80370f02) (w 0x3e4098405380ce 0x1bec15c85db0026 0x19c0cf854f015a 0x29c1b44061817e))) (q (q (w 0x1140068341006a 0x90c20c80410256 0x2b443986fb01c6 0x4fc00985610662) (w 0x18425a87c502e2 0x1cb43d980af0b46 0x14c112821f0432 0xdc052819f00fa)) (q (w 0x19c10b80b50faa 0x67c07380df011e 0x85c033856d014a 0x85401e40358122) (w 0x25443aa403780ca 0x51a01ec0e109b6 0x1d6c01e875f093e 0xce3ab80330d3a)))) (q (q (q (w 0x1d8403380370e9e 0x2d43a740378ada 0x3b401b8217044a 0x1d643b080fb0eb6) (w 0x19c03e856d006a 0x14f429185b8806b 0x30ac0cf80f9011e 0x60c1ff40378ec2)) (q (w 0x209c01b87c0807b 0x4bc033856d00be 0xd9c2684037806a 0x1160c2847c8083) (w 0x13bc429843101dd 0x35c28d861c80a7 0x40a022c0450df2 0x80410b81cb0276))) (q (q (w 0x136c083406183fe 0x1a841d981cb0a0a 0x3264022898d0db6 0x1843f0819f0576) (w 0x1fe447585ff00a6 0x8540bc85d70bb2 0x4bc1b3806700ca 0x860108930808b)) (q (w 0x89402b80270f7d 0x11403387bb0efe 0xd9c01a803709a2 0x16e42908d1a804f) (w 0x3e40338027033e 0x4bc4f985d7126a 0x14e033808f006a 0xec02c8063077d))))) (q (q (q (q (w 0x3405686fb082a 0x19c3ea82170f02 0x36426880728077 0xccc010405786ce) (w 0x15c3c288d70226 0x1e401d8225001a 0x17fc013819f03fe 0x175c2ec85ad126a)) (q (w 0x14c009821502f2 0x30c02284d101b2 0xd9c03380cb0192 0x8601b8035025e) (w 0x40c347842f007d 0x74c3af402780ca 0x307c14882b70eaa 0x9c0e581fd042e))) (q (q (w 0x8540bc85d90bfe 0x19c00c812f00ca 0x6606180c9001a 0x1d6c11280330eb1) (w 0x643a7808f00ce 0x843ac80410eb6 0x6601a8067006e 0x860c780b30e49)) (q (w 0xc2a00cc0710031 0x14b2013c8d901b6 0x1c1a019c3730182 0x113c1b5844500d6) (w 0x19cc32789d9143e 0xde04180e4806b 0x1ba403d81390019 0x19c03a81350826)))) (q (q (q (w 0xee02f801900e2 0x1bbc14880f1102d 0xf341988059040e 0x1dec02880c50172) (w 0x33201fc05d0f0a 0x11c06180330b1a 0x2c408e40338182 0x19c10a8135007e)) (q (w 0x9403880190076 0x62012c05f0032 0x186201dc0710daa 0x1e8c04782870c9e) (w 0x1f1c3c385af0f5e 0xec3e087330f72 0x6402e80670ada 0x1de201dc02500e2))) (q (q (w 0x1e043c2877b013a 0x2c4090403f8efe 0x10602e803f00ce 0x32841da811f0015) (w 0x2e327865f0ce6 0x4cc0a98b27050d 0x177458a817901e6 0x1c5c05b800f0016)) (q (w 0x1cb4047879d0f76 0xcc01f80410f66 0x6402e8067006e 0x2e01d802500e2) (w 0x209c3e0809d0f5d 0x2c2b689791316 0x2e03880250076 0x2a007c33900a9))))))) (q (q (q (q (q (q (w 0x87c025400b8022 0x9633380198432 0x3a019c10d1629 0x1bc3bd400f817a) (w 0x133c067403780ba 0xf619c803c8077 0x13140038307019d 0x2fc18c85910986)) (q (w 0x2c07a40078016 0x1c0978968807f 0x4c648803f0786 0x2c29880d10072) (w 0x4dc085808a800f 0x19c03880850072 0xea003c0070016 0x42440d83e10282))) (q (q (w 0xafc1b28527009a 0x7406a40398016 0x8403382250016 0x81c41b86231012) (w 0x19c01c801d8056 0x2400382670aea 0xafc02440218016 0x840058069188e)) (q (w 0x15d40058009003a 0x76033800704ce 0x23c3ad87e10061 0x99c103820b0712) (w 0x8418080fe8043 0x2c033801d0026 0x2c04b401d800e 0x1dfa010c00b00d2)))) (q (q (q (w 0x9a015c6ef1092 0x2c5404787e30c46 0x13bc0058210804f 0xc4013802a8063) (w 0x7401080131922 0x76003826700ce 0x1bbc3a78ab50efd 0x9e1128d228043)) (q (w 0xdc10382910259 0x72c09781048057 0x2c047813d0346 0x672018c067044a) (w 0xa440438115011e 0x2c03382250062 0x1bec32c879c8063 0xac0188009011e))) (q (q (w 0x442015c00b00ce 0x2c540bc80e3025e 0x19c047800b00ce 0x44038802a8063) (w 0x1d82003c007003a 0xf2464a8b7d006a 0x9c41b862d011e 0x19c03880070042)) (q (w 0x200ec00b0012 0x24b422286f70196 0x19c3bd874f0dde 0x2df2000c00b0012) (w 0x2c5466087e30126 0x2e45a3402780ce 0x9c07182bf0086 0x19c04782250016))))) (q (q (q (q (w 0x74000800b0012 0x12a000c071000e 0x21f4694866703c2 0xa64075819f0fc6) (w 0x23c3bf80210bf2 0x1dec3a786ef0f0e 0x1f0200ec7250efa 0x2df40cf87b10032)) (q (w 0x199c04788d910e6 0x1d82010cb150fc6 0x843ab87550032 0x1f8c2ff8667003e) (w 0x23c46c8b150bb2 0x600880008033 0x1be200cc01900cd 0x16b40338295007a))) (q (q (w 0x1d62010c93510ea 0x84013c6eb1092 0x640338b150bae 0x7400080131922) (w 0x6038800700ce 0x7e4006812318d9 0x1de403a8127057e 0x1dfc033800b105e)) (q (w 0x1c403386ef011e 0x1c4c01240198002 0xb7c08780cb0e22 0x188c4c0830b061e) (w 0x17642ff801f0fc6 0x19c005808f0062 0x19c0058088803b 0x7c148801c803f)))) (q (q (q (w 0x64038800b013e 0x2e2000c0070002 0x19c3d38007811e 0x2a5c25e84b68033) (w 0x2c16880650156 0x1e00386f4803b 0x7e00582bf01e9 0x1fb4075883900cd)) (q (w 0x3ac0168685090a 0x1c033819f0016 0xafc00c846d08de 0x44004806700e2) (w 0x2c011801f0016 0x462003c00100ba 0x2e942eb8875048a 0x8401e87a68043))) (q (q (w 0x175c2d68875126a 0x1740098067174a 0x111403b40218002 0x1be437a808f0d5a) (w 0x4c03380210df6 0x44013800100ba 0x1c648801300ce 0x6038800100ba)) (q (w 0x582001c00b0005 0x2c00d80010016 0x89446f40078002 0x1dec5be808f0f52) (w 0x8637b86ac8037 0x1eec50387f31209 0x50a012c08f0c8e 0x127458a8225075e)))))) (q (q (q (q (q (w 0x89469182910ad2 0x8e446f40218042 0x1cb43f087b3004a 0x6c0108781011e) (w 0xcea010c0670016 0xdbc02d812f1072 0x3e400d80211582 0x7c009800100ce)) (q (w 0x9ba010c071000e 0x1d543b0875b089e 0x1c843ab874f0e0e 0x8600380670042) (w 0x23c0a283c30171 0xebc0d9402780ce 0xa442b4849d002e 0x19c01382251a46))) (q (q (w 0x19c00d80710026 0x4c07c8071003e 0x7841ba4017803e 0x2546948cc108e2) (w 0x1ecc01280f9140e 0x2c047872d0fc2 0x1164040402580ce 0x4c00b80248057)) (q (w 0xac5608071003e 0xd200bc0010042 0x1d843ad808f0136 0x1c843ab874f0eaa) (w 0x1e0038067002e 0x1a00ac00b0029 0x10a003c0150022 0xafc0268001148a)))) (q (q (q (w 0x177467340118016 0x31b419989050d0a 0x11b4006846f0202 0x4420a802f025e) (w 0x2407e804d0032 0x19c000800b057e 0x3264660401580e2 0x9c1128d23052e)) (q (w 0x4c03380f90036 0x1c400a8013004a 0x2840094015800e 0x1d640478225182a) (w 0x1d54011875f0eb6 0x2c03380150e9e 0x1dfa00ac00700e2 0x70c69140178066))) (q (q (w 0x34f43df82970352 0x175c3fc808f02b2 0x21d40f380f9162a 0x3e40338b150bae) (w 0x13ec03380170026 0x54552801301f2 0x21ca00bc071000e 0x3e400b889516fa)) (q (w 0x54552801300ce 0x1b3200bc071000e 0x19c10b822301d2 0xa1c33986988037) (w 0x19c27284070036 0x1d5c39084ef0016 0x19cc2bd8a328037 0x7e56984670d56))))) (q (q (q (q (w 0x177445b800f02f1 0x23f2007c6730cce 0x5d42d58b27039e 0x119c03682370b02) (w 0x7c150800f1382 0x3cc07b801b0ec2 0x1d7c3ac808f0066 0x1c843ab874f0eaa)) (q (w 0x19c5528013002e 0x1e00a800700e2 0x49c04280290019 0x1e000800b000e) (w 0x25410d80c7022d 0x740034015837e 0x61405d8a74802f 0x1200dc001000e))) (q (q (w 0x1f8c2ff86671032 0x160478a070bb2 0xccc41486851209 0x4040178c6d025e) (w 0x11b4006841508de 0x2402680190022 0x2c01182bf01fa 0x1c4033808f0002)) (q (w 0x1fa000c00700ba 0x1402780cb0786 0x6c04685bf011e 0x1c4003805d00ce) (w 0x1d6c1018758800b 0x23c00b80a3000a 0x6c0008013011a 0x1c4003805d00ce)))) (q (q (w 0xe00180068003 0x3302002cd451a91 0x3e4503873d002a 0x1ca436b87a716fa) (w 0x5c00580050f4a 0x4c033801b011e 0xc02e8071154a 0xca002c0070002)) (q (w 0x1d543ac80a9001e 0x23c00b80050e42 0x1c4552801300ce 0x1c000800300ba) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h44 h55 h59 h61 h79 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1155 u31 31) u55 55),Z2197,Z3542⟩,⟨(R u39 Z310 39),Z1370,Z2604,Z3789⟩,⟨Z547,Z1542,(R (R Z2881 u55 55) u64 64),Z3939⟩,⟨Z815,(R u34 Z1922 34),(R u61 Z3187 61),Z4075⟩⟩,⟨⟨(R u1 Z104 1),Z1189,(R Z2270 u112 112),Z3613⟩,⟨Z380,Z1412,Z2653,Z3847⟩,⟨Z609,(R u34 (R u1 Z1666 1) 34),(R u61 Z2930 61),Z3983⟩,⟨Z936,(R (R u39 Z1980 39) u47 47),Z3321,Z4122⟩⟩,⟨⟨Z185,Z1247,(R (R u109 Z2327 109) u125 125),Z3668⟩,⟨(R u1 Z421 1),(R u61 Z1456 61),(R u117 Z2730 117),Z3875⟩,⟨Z652,Z1781,Z2992,Z4026⟩,⟨(R u18 Z982 18),(R (R Z2059 u103 103) u112 112),Z3434,Z4157⟩⟩,⟨⟨(R u65 Z232 65),(R u90 (R u82 Z1322 82) 90),(R Z2381 u112 112),Z3745⟩,⟨(R Z507 u66 66),Z1502,Z2769,Z3916⟩,⟨Z702,(R u98 Z1837 98),Z3111,Z4049⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3489,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1162,Z2214,Z3560⟩,⟨(R u15 Z317 15),(R (R Z1389 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R Z559 u79 79),(R (R Z1628 u31 31) u64 64),Z2892,Z3945⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1937 98),Z3221,Z4081⟩⟩,⟨⟨(R u65 Z125 65),Z1197,(R u109 Z2304 109),Z3617⟩,⟨Z396,(R u90 Z1421 90),Z2670,Z3858⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),Z2946,(R Z3999 u112 112)⟩,⟨Z941,Z2011,Z3327,(R Z4137 u112 112)⟩⟩,⟨⟨(R u1 Z199 1),(R u90 Z1262 90),Z2342,Z3683⟩,⟨(R u65 Z434 65),(R u61 Z1467 61),(R u117 Z2738 117),Z3898⟩,⟨(R u109 Z664 109),(R (R Z1794 u97 97) u103 103),(R u90 Z2998 90),Z4032⟩,⟨(R u18 Z986 18),Z2080,Z3445,Z4165⟩⟩,⟨⟨(R u65 Z239 65),(R u90 (R u82 Z1329 82) 90),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3759⟩,⟨(R u15 Z517 15),Z1514,(R u117 Z2787 117),Z3922⟩,⟨Z719,Z1850,(R (R Z3122 u123 123) u128 128),(R Z4056 u112 112)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3496,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1179 u95 95),(R Z2222 u123 123),Z3577⟩,⟨Z329,Z1394,Z2636,Z3823⟩,⟨(R Z564 u79 79),Z1643,(R Z2909 u128 128),(R Z3952 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R (R Z3225 u125 125) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z129 65),Z1217,(R u109 Z2311 109),Z3632⟩,⟨Z403,Z1427,Z2681,Z3863⟩,⟨(R u15 Z619 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2960 u123 123) u125 125),Z4013⟩,⟨Z963,(R u39 Z2020 39),Z3337,Z4141⟩⟩,⟨⟨(R u1 Z207 1),(R u90 Z1268 90),(R Z2354 u45 45),Z3697⟩,⟨(R u65 Z447 65),Z1490,(R (R u117 Z2747 117) u125 125),Z3903⟩,⟨Z679,(R u34 Z1802 34),(R u90 Z3007 90),Z4036⟩,⟨Z1037,(R u109 Z2096 109),Z3458,Z1037⟩⟩,⟨⟨Z275,(R u90 Z1337 90),(R Z2513 u53 53),Z3763⟩,⟨(R u15 Z524 15),(R u90 Z1527 90),(R u127 Z2837 127),Z3926⟩,⟨Z723,(R u109 Z1887 109),(R u63 (R u61 Z3137 61) 63),Z4062⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),Z3517,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1184,Z2258,Z3589⟩,⟨Z353,Z1402,(R Z2645 u123 123),Z3830⟩,⟨Z592,(R (R Z1655 u95 95) u128 128),(R u61 Z2918 61),Z3958⟩,⟨Z922,(R u39 Z1959 39),(R u127 Z3260 127),Z4116⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1230 u84 84) u86 86),(R u109 Z2320 109),Z3639⟩,⟨(R u1 Z411 1),(R u90 Z1436 90),(R (R Z2697 u84 84) u114 114),Z3869⟩,⟨(R u15 Z632 15),(R u39 Z1763 39),Z2966,Z4019⟩,⟨(R (R Z967 u81 81) u84 84),Z2031,Z3359,Z4151⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R u109 Z2364 109),Z3719⟩,⟨(R (R Z483 u2 2) u26 26),(R (R Z1497 u95 95) u125 125),(R (R u117 Z2752 117) u125 125),Z3910⟩,⟨Z691,(R u98 Z1827 98),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4044⟩,⟨(R u117 Z1064 117),(R u109 Z2109 109),Z3464,(R u117 Z1064 117)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R u15 Z531 15),(R u90 Z1533 90),(R u127 Z2850 127),Z3934⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u34 Z1910 34),(R u61 Z3183 61),Z4068⟩,⟨(R Z1150 u31 31),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3536,(R Z1150 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1156,Z2198,Z3543⟩,⟨(R u15 Z314 15),Z1375,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z548,(R u90 Z1545 90),(R Z2882 u55 55),Z3941⟩,⟨Z817,Z1929,Z3194,Z4076⟩⟩,⟨⟨(R u65 Z116 65),Z1190,(R Z2271 u112 112),Z3614⟩,⟨Z381,Z1413,Z2656,Z3848⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R u61 Z2931 61),Z3985⟩,⟨Z937,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3323,Z4123⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1248,(R (R u109 Z2328 109) u125 125),Z3670⟩,⟨(R u1 Z423 1),(R u61 Z1457 61),(R u117 Z2732 117),Z3881⟩,⟨(R u109 Z653 109),Z1782,Z2994,Z4028⟩,⟨(R u18 Z983 18),Z2064,Z3437,Z4162⟩⟩,⟨⟨(R u65 Z233 65),(R u90 (R u82 Z1323 82) 90),(R u127 (R u109 Z2420 109) 127),Z3747⟩,⟨Z512,Z1503,(R Z2778 u53 53),Z3917⟩,⟨Z710,(R u98 Z1838 98),(R (R Z3118 u123 123) u128 128),Z4050⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),Z3491,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1167,(R Z2217 u123 123),Z3561⟩,⟨(R u39 (R u15 Z318 15) 39),(R (R Z1390 u95 95) u123 123),Z2623,Z3800⟩,⟨(R Z560 u79 79),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2898,Z3946⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1938 98),Z3222,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z126 65),Z1200,(R u109 Z2306 109),Z3618⟩,⟨Z400,(R u90 Z1423 90),Z2673,Z3860⟩,⟨Z616,(R u98 Z1735 98),Z2947,Z4005⟩,⟨Z960,(R u39 Z2013 39),Z3328,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z200 1),(R u90 Z1264 90),Z2343,Z3684⟩,⟨(R u65 Z437 65),(R Z1468 u31 31),(R u117 Z2739 117),Z3900⟩,⟨(R Z665 u79 79),(R (R Z1795 u97 97) u103 103),(R u90 Z3001 90),Z4033⟩,⟨Z1023,(R Z2089 u45 45),Z3446,Z4166⟩⟩,⟨⟨Z244,(R u90 (R u82 Z1331 82) 90),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3760⟩,⟨(R u15 Z518 15),Z1515,Z2793,Z3923⟩,⟨Z720,Z1852,(R Z3123 u128 128),Z4057⟩,⟨(R u18 Z1088 18),(R u98 Z2148 98),Z3498,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z1180 u95 95),Z2252,Z3578⟩,⟨Z332,Z1399,(R Z2641 u123 123),Z3826⟩,⟨Z565,Z1646,(R Z2910 u128 128),Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R (R Z3226 u125 125) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z130 65),Z1218,(R u109 Z2313 109),Z3633⟩,⟨Z404,Z1430,Z2690,Z3864⟩,⟨(R u15 Z620 15),Z1746,(R (R Z2961 u123 123) u125 125),Z4015⟩,⟨(R (R Z964 u81 81) u84 84),(R u39 Z2021 39),Z3339,Z4145⟩⟩,⟨⟨(R u1 Z211 1),(R u90 Z1271 90),(R u109 Z2361 109),Z3703⟩,⟨(R u65 Z449 65),(R Z1494 u95 95),(R (R u117 Z2748 117) u125 125),Z3904⟩,⟨Z680,(R u34 Z1812 34),(R u90 Z3010 90),Z4039⟩,⟨(R Z1046 u53 53),(R u109 Z2102 109),Z3460,(R Z1046 u53 53)⟩⟩,⟨⟨Z282,Z1341,(R u117 Z2525 117),Z3764⟩,⟨(R u15 Z525 15),Z1529,(R u127 Z2841 127),Z3929⟩,⟨(R u15 Z735 15),(R u117 (R u109 Z1898 109) 117),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z4063⟩,⟨Z1100,(R u98 Z2160 98),Z3521,Z1100⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1185,Z2259,Z3591⟩,⟨Z357,Z1403,(R Z2646 u123 123),Z3831⟩,⟨Z595,(R (R Z1656 u95 95) u128 128),(R u61 Z2919 61),Z3959⟩,⟨Z926,(R u39 Z1965 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4118⟩⟩,⟨⟨Z172,(R (R Z1231 u84 84) u86 86),(R (R u109 Z2323 109) u125 125),Z3641⟩,⟨(R u1 Z414 1),Z1439,(R (R Z2699 u84 84) u114 114),Z3870⟩,⟨(R Z643 u45 45),(R u39 Z1764 39),Z2968,Z4020⟩,⟨(R u18 Z972 18),Z2053,Z3395,Z4154⟩⟩,⟨⟨(R u65 Z226 65),Z1280,(R u109 Z2365 109),Z3721⟩,⟨Z486,(R Z1498 u125 125),Z2753,Z3912⟩,⟨(R Z692 u16 16),(R u98 Z1828 98),(R (R Z3093 u59 59) u64 64),Z4046⟩,⟨(R u117 Z1065 117),(R Z2114 u97 97),Z3465,(R u117 Z1065 117)⟩⟩,⟨⟨Z300,(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z541,Z1536,Z2859,Z3936⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u34 Z1911 34),(R u61 Z3184 61),(R Z4070 u112 112)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3538,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1158,Z2200,Z3553⟩,⟨(R u39 (R u15 Z315 15) 39),Z1381,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨Z554,Z1606,(R (R Z2883 u55 55) u64 64),Z3943⟩,⟨Z820,(R u98 Z1932 98),Z3196,Z4077⟩⟩,⟨⟨(R u65 Z117 65),Z1191,(R Z2275 u112 112),Z3615⟩,⟨Z387,(R Z1415 u26 26),Z2664,Z3849⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),Z2932,Z3987⟩,⟨Z938,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3324,(R Z4133 u112 112)⟩⟩,⟨⟨Z194,(R Z1259 u26 26),Z2329,Z3672⟩,⟨(R u1 Z424 1),(R u61 Z1465 61),(R u117 Z2733 117),Z3895⟩,⟨(R u109 Z654 109),Z1792,(R u90 Z2995 90),Z4030⟩,⟨(R u18 Z984 18),Z2067,Z3439,Z4163⟩⟩,⟨⟨(R u65 Z237 65),(R u90 (R u82 Z1325 82) 90),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3756⟩,⟨(R u15 Z513 15),Z1504,(R u117 Z2781 117),Z3918⟩,⟨Z713,(R u98 Z1839 98),(R (R Z3119 u123 123) u128 128),Z4051⟩,⟨(R u18 Z1082 18),(R u34 Z2135 34),Z3493,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1177 u95 95),(R Z2219 u123 123),Z3572⟩,⟨(R u39 Z319 39),(R (R Z1392 u95 95) u123 123),Z2624,Z3813⟩,⟨(R Z561 u79 79),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2906 u128 128),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3223,Z4091⟩⟩,⟨⟨(R u65 Z127 65),Z1202,(R u109 Z2307 109),Z3619⟩,⟨Z401,(R u90 Z1424 90),Z2678,Z3861⟩,⟨Z617,(R u98 Z1736 98),Z2958,Z4009⟩,⟨Z961,(R u39 Z2016 39),Z3333,(R Z4139 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),(R u90 Z1265 90),Z2344,Z3686⟩,⟨(R u65 Z443 65),Z1478,(R u117 Z2742 117),Z3901⟩,⟨Z671,Z1799,Z3003,Z4034⟩,⟨Z1025,(R u109 Z2091 109),Z3449,Z4167⟩⟩,⟨⟨Z247,(R u90 (R u82 Z1332 82) 90),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3761⟩,⟨(R u15 Z519 15),Z1516,(R (R Z2805 u86 86) u114 114),Z3924⟩,⟨Z721,(R (R Z1877 u45 45) u53 53),(R u63 (R u61 Z3125 61) 63),Z4059⟩,⟨(R u18 Z1089 18),(R u98 Z2151 98),Z3500,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1181 u95 95),Z2253,Z3579⟩,⟨(R (R Z348 u79 79) u103 103),Z1400,(R Z2642 u123 123),Z3828⟩,⟨(R (R Z588 u16 16) u44 44),Z1649,Z2912,Z3955⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1950 98),(R (R Z3227 u125 125) u128 128),Z4101⟩⟩,⟨⟨Z139,Z1228,(R u109 Z2315 109),Z3635⟩,⟨Z405,(R u90 Z1432 90),(R (R Z2695 u84 84) u114 114),Z3866⟩,⟨(R u15 Z621 15),(R u39 Z1751 39),(R (R Z2964 u123 123) u125 125),Z4017⟩,⟨(R (R Z965 u81 81) u84 84),Z2025,Z3341,Z4147⟩⟩,⟨⟨(R u1 Z212 1),Z1273,(R u109 Z2362 109),Z3706⟩,⟨(R u65 Z450 65),(R (R Z1495 u95 95) u125 125),(R (R u117 Z2750 117) u125 125),Z3907⟩,⟨Z681,(R u34 Z1815 34),Z3071,(R Z4041 u112 112)⟩,⟨(R Z1048 u53 53),(R u109 Z2103 109),Z3462,(R Z1048 u53 53)⟩⟩,⟨⟨Z288,Z1344,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3765⟩,⟨(R u15 Z529 15),Z1530,(R u127 (R u117 Z2843 117) 127),(R Z3931 u112 112)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1905,Z3177,Z4064⟩,⟨Z1129,(R u98 Z2161 98),Z3524,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1186,Z2265,Z3596⟩,⟨(R Z377 u16 16),Z1404,Z2647,Z3832⟩,⟨Z598,(R (R Z1657 u95 95) u128 128),Z2922,Z3960⟩,⟨Z934,(R u39 Z1971 39),Z3317,Z4120⟩⟩,⟨⟨Z174,(R (R Z1234 u84 84) u86 86),(R (R u109 Z2325 109) u125 125),Z3661⟩,⟨(R u1 Z417 1),Z1447,(R u117 Z2727 117),Z3871⟩,⟨Z650,(R u39 Z1765 39),Z2977,Z4023⟩,⟨(R u18 Z974 18),Z2056,Z3397,Z4155⟩⟩,⟨⟨(R u65 Z227 65),(R u90 (R u82 Z1316 82) 90),Z2374,Z3722⟩,⟨(R u90 Z497 90),(R (R Z1499 u95 95) u125 125),Z2767,Z3914⟩,⟨(R Z695 u16 16),(R u98 Z1829 98),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4047⟩,⟨(R u117 Z1069 117),Z2117,Z3467,(R u117 Z1069 117)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z542,(R u90 Z1538 90),Z2878,Z3937⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1916 34),(R u61 Z3185 61),Z4071⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3539,(R (R Z1153 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1159,Z2203,Z3559⟩,⟨(R u39 Z316 39),(R Z1388 u95 95),(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨Z558,Z1617,(R (R Z2884 u55 55) u64 64),Z3944⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1936 98),Z3220,Z4078⟩⟩,⟨⟨(R u65 Z118 65),Z1192,(R u109 Z2303 109),Z3616⟩,⟨Z388,(R Z1418 u26 26),Z2665,Z3854⟩,⟨Z614,(R u34 Z1723 34),(R Z2936 u59 59),Z3995⟩,⟨Z940,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z195 1),(R Z1260 u26 26),Z2341,Z3680⟩,⟨(R u1 Z426 1),(R u61 Z1466 61),(R u117 Z2736 117),Z3896⟩,⟨(R u109 Z663 109),(R (R Z1793 u97 97) u103 103),Z2997,Z4031⟩,⟨(R u18 Z985 18),Z2068,Z3441,Z4164⟩⟩,⟨⟨(R u65 Z238 65),(R u90 (R u82 Z1328 82) 90),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3758⟩,⟨Z516,Z1508,(R u117 Z2782 117),Z3920⟩,⟨Z718,(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),Z4054⟩,⟨(R u18 Z1083 18),(R u34 Z2137 34),Z3495,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨Z88,Z1178,(R Z2221 u123 123),Z3575⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1393 u95 95) u123 123),Z2633,Z3817⟩,⟨(R Z563 u79 79),(R (R (R Z1631 u16 16) u31 31) u64 64),(R Z2907 u128 128),Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R (R Z3224 u125 125) u128 128),Z4095⟩⟩,⟨⟨(R u65 Z128 65),Z1216,(R u109 Z2309 109),Z3620⟩,⟨Z402,Z1426,Z2679,Z3862⟩,⟨Z618,(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨Z962,(R u39 Z2019 39),Z3335,(R Z4140 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),(R u90 Z1267 90),Z2345,Z3688⟩,⟨(R u65 Z446 65),Z1481,(R u117 Z2745 117),Z3902⟩,⟨Z677,(R u34 Z1800 34),(R u90 Z3004 90),Z4035⟩,⟨Z1026,Z2093,Z3452,Z1026⟩⟩,⟨⟨Z267,(R u90 (R u82 Z1334 82) 90),Z2488,Z3762⟩,⟨Z522,(R Z1525 u26 26),(R u127 (R u117 Z2834 117) 127),Z3925⟩,⟨Z722,(R u117 (R u109 Z1886 109) 117),(R u63 (R u61 Z3128 61) 63),Z4061⟩,⟨(R u18 Z1093 18),(R u98 Z2154 98),Z3505,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1182,Z2257,Z3582⟩,⟨(R (R Z352 u79 79) u103 103),Z1401,Z2643,Z3829⟩,⟨(R (R Z590 u16 16) u44 44),(R (R Z1654 u95 95) u128 128),(R u61 Z2917 61),Z3957⟩,⟨Z917,Z1955,(R Z3228 u125 125),(R Z4115 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1229 u84 84) u86 86),(R u109 Z2317 109),Z3637⟩,⟨Z406,(R u90 Z1433 90),(R (R Z2696 u84 84) u114 114),Z3868⟩,⟨(R u15 Z630 15),(R u39 Z1752 39),Z2965,Z4018⟩,⟨(R (R Z966 u81 81) u84 84),Z2028,Z3351,Z4149⟩⟩,⟨⟨(R u1 Z213 1),Z1274,(R u109 Z2363 109),Z3716⟩,⟨(R u65 Z452 65),(R (R Z1496 u95 95) u125 125),(R (R u117 Z2751 117) u125 125),(R Z3909 u112 112)⟩,⟨Z690,(R u98 Z1826 98),Z3086,Z4042⟩,⟨Z1063,Z2106,Z3463,Z1063⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1349,(R u34 (R u18 Z2551 18) 34),Z3771⟩,⟨(R u15 Z530 15),(R u90 Z1532 90),(R u127 (R u117 Z2847 117) 127),Z3932⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u34 Z1906 34),(R u61 Z3182 61),Z4065⟩,⟨Z1135,Z2170,Z3527,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1187,Z2269,Z3602⟩,⟨(R Z378 u16 16),Z1411,Z2652,Z3833⟩,⟨Z599,(R u34 (R u1 Z1663 1) 34),(R u61 Z2929 61),Z3981⟩,⟨Z935,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3318,Z4121⟩⟩,⟨⟨Z176,Z1235,(R (R u109 Z2326 109) u125 125),Z3665⟩,⟨(R u1 Z420 1),(R u61 Z1454 61),(R u117 Z2729 117),Z3872⟩,⟨(R u109 Z651 109),Z1780,(R Z2990 u26 26),(R Z4025 u112 112)⟩,⟨(R u18 Z981 18),(R (R Z2058 u103 103) u112 112),Z3412,Z4156⟩⟩,⟨⟨(R u65 Z231 65),(R u90 (R u82 Z1319 82) 90),Z2375,Z3724⟩,⟨Z498,Z1500,Z2768,Z3915⟩,⟨Z701,(R u98 Z1836 98),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4048⟩,⟨(R (R Z1070 u81 81) u86 86),(R u34 Z2122 34),Z3488,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1367 u31 31) u59 59),Z2594,Z3787⟩,⟨Z546,(R u90 Z1539 90),(R (R Z2880 u55 55) u64 64),Z3938⟩,⟨Z814,(R u34 Z1917 34),(R u61 Z3186 61),Z4073⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2196 u47 47) u59 59),Z3540,(R (R Z1154 u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
