import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2499736 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473791) (lf 90119) (lf 90119)) (lf 7046832169) (lf 14832738507) (lf 68726792478797)) (node (node (lf 1140973575) (lf 117661569302606) (lf 1140973575) (lf 1140973575)) (lf 96768768688270) (lf 1728595) (lf 16712016089)) (node (lf 117110136348821) (lf 12282388647) (lf 123709622509769) (lf 3408159)) (node (lf 2214813711) (lf 175930450772000) (lf 1859683) (lf 3277139))) (node (node (node (lf 13355786375) (lf 138548129792016) (lf 13355786375) (lf 13355786375)) (lf 10994520702001000833034) (lf 12322848423038629232654) (lf 1135039063399415980)) (node (node (lf 113811198697611) (lf 1917034) (lf 113811198697611) (lf 113811198697611)) (lf 97318524526737) (lf 14832804051) (lf 139105067180253)) (node (lf 100615582834835) (lf 136351522816152) (lf 53332555767837) (lf 3359023)) (node (lf 2214830105) (lf 113812943986823) (lf 127558852591782) (lf 3309923))) (node (node (node (lf 1138699) (lf 117658213859356) (lf 1138699) (lf 1138699)) (lf 1053944578930204810) (lf 62127843434573) (lf 132506990739632)) (node (node (lf 114909770817677) (lf 136355548954736) (lf 114909770817677) (lf 114909770817677)) (lf 3557187603) (lf 12617996333166656897046) (lf 8658067553)) (node (lf 10805780629) (lf 138001260044443) (lf 1135030266232406172) (lf 3359035)) (node (lf 1417385) (lf 7047159881) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 13624369291) (lf 1490998) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 132505178595529) (lf 139104933028053)) (node (lf 10403094675) (lf 7852236853) (lf 53332287348809) (lf 3416479)) (node (lf 102265051635850) (lf 8389107757) (lf 106390194929471084095471648) (lf 3293509)) (node (lf 127005338443943) (lf 1486246156249423882) (lf 1630361895557480490) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (lf 15637749927) (lf 15906513101) (lf 13429788193594314162220)) (node (node (lf 3154239499) (lf 128656685744206) (lf 3154239499) (lf 3154239499)) (lf 3288719405) (lf 1522263958689046546) (lf 16846250171)) (node (lf 1677910035) (lf 100617260679318) (lf 119311441666201) (lf 3522847)) (node (lf 1288081172622131214) (lf 1745097) (lf 1917155) (lf 3424599))) (node (node (node (lf 11208417415) (lf 113259898847256) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 122609573945543) (lf 1974385)) (node (node (lf 927837190414786698) (lf 126458870415456) (lf 927837190414786698) (lf 927837190414786698)) (lf 132503030849681) (lf 16443449557) (lf 139104127525053)) (node (lf 118209782161559) (lf 33539064422427) (lf 12839366271999003951132) (lf 3522863)) (node (lf 53328528744465) (lf 118211393151111) (lf 62129454243913) (lf 3506535))) (node (node (node (lf 5033287691) (lf 128653330300956) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 62127843434513) (lf 7852417075)) (node (lf 7674638247921714299016) (lf 3959840787) (lf 119311441748167) (lf 1056889)) (node (lf 7969714099905612644488) (lf 1126003273486385306) (lf 794719) (lf 3350935)) (node (lf 1368103) (lf 13490512009) (lf 132506789159081) (lf 3457393))) (node (node (node (lf 95117487743115) (lf 131953610063926) (lf 95117487743115) (lf 95117487743115)) (lf 26941189316623) (lf 132505178595473) (lf 138555110105268)) (node (lf 14161207443) (lf 16443154611) (lf 66526426882073) (lf 3547567)) (node (lf 121506840682651) (lf 139100906021045) (lf 123710025212065) (lf 3162443)) (node (lf 127005875364007) (lf 113263389532298) (lf 130307900137643) (lf 3539321)))) (node (node (node (node (lf 1543626759) (lf 113259361976336) (lf 1543626759) (lf 1543626759)) (lf 1384585) (lf 15906480269) (lf 139104127639757)) (node (node (lf 5301723143) (lf 1753174) (lf 5301723143) (lf 5301723143)) (lf 7583703087) (lf 14228807826) (lf 68727329235005)) (node (lf 3691175955) (lf 16711606441) (lf 136903762026649) (lf 3260709)) (node (lf 2214830097) (lf 56630687899719) (lf 1612345848116297766) (lf 3244381))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 129204227498123) (lf 122609439662223) (lf 13577380161132188991536)) (node (node (lf 44533509398543) (lf 138553498501216) (lf 44533509398543) (lf 44533509398543)) (lf 1080961229026328744) (lf 16443416725) (lf 1139548160517701820)) (node (lf 963870386017198226) (lf 1414163272302936090) (lf 139103322218701) (lf 3309875)) (node (lf 123705863938201) (lf 963883583378350214) (lf 66528037642313) (lf 3309929))) (node (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (lf 11611234445) (lf 53331750363153) (lf 203416228479026)) (node (lf 1204243) (lf 102816485367955) (lf 999917878962176198) (lf 3162371)) (node (lf 3959660571) (lf 4094124085) (lf 15101321431) (lf 3473729)) (node (lf 30239724199943) (lf 15638143177) (lf 1117020816129196200) (lf 3391859))) (node (node (node (lf 95118293082253) (lf 117660227125306) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899384334) (lf 132506252353737) (lf 66528306077785)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 66526963769417) (lf 3178773)) (node (lf 121506572181645) (lf 139100905971869) (lf 123709890961617) (lf 3359055)) (node (lf 1035927981531660455) (lf 5436448843) (lf 1126029664987136202) (lf 3391869)))) (node (node (node (node (lf 4765048839) (lf 126453501706256) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 43435743043599) (lf 139104396091565)) (node (node (lf 113809185431691) (lf 136353804124246) (lf 113809185431691) (lf 113809185431691)) (lf 3288670225) (lf 7852433491) (lf 14020102025498824769596)) (node (lf 5838659591) (lf 100067639099544) (lf 136903761928345) (lf 3211559)) (node (lf 6509830169) (lf 12027664488512367419398) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 129205167022219) (lf 999913480378695822) (lf 132507057856689)) (node (node (lf 114908697059465) (lf 138553901154406) (lf 114908697059465) (lf 114908697059465)) (lf 1466419) (lf 48934106587159) (lf 2056415)) (node (lf 10330320810210796666888) (lf 138001394393267) (lf 139103053652125) (lf 3424567)) (node (lf 123156108116120) (lf 5436416071) (lf 136905372803303) (lf 3457387))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 15906250925) (lf 123709085573325) (lf 8121131061)) (node (lf 5570224147) (lf 1482805) (lf 999917328870719638) (lf 3260675)) (node (lf 102814874558611) (lf 68723570860061) (lf 1843297) (lf 3178821)) (node (lf 10846928735012546469894) (lf 1663051) (lf 58830516477995) (lf 3309941))) (node (node (node (lf 918828891648401546) (lf 128655343566906) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524477583) (lf 8855446076609906966728) (lf 1693423836756508760)) (node (lf 117108257235091) (lf 170427993702438) (lf 103972048106303450790821912) (lf 3244315)) (node (lf 8117414157133615939724) (lf 4094042145) (lf 1013431976714764448) (lf 3211601)) (node (lf 1384489) (lf 7315529805) (lf 1126029114627145898) (lf 3359103))))) (node (node (node (node (node (lf 141838208024582) (lf 3506559) (lf 141838208024582) (lf 141838208024582)) (lf 11879653543) (lf 15906480331) (lf 68727060930637)) (node (node (lf 3154255887) (lf 1687630) (lf 3154255887) (lf 3154255887)) (lf 96768768655502) (lf 5839167571) (lf 136905574121688)) (node (lf 810733705035423890) (lf 12282388631) (lf 136904298930391) (lf 3440927)) (node (lf 1812127759) (lf 696397) (lf 7181492323) (lf 3293523))) (node (node (node (lf 10134610055) (lf 85772107743256) (lf 10134610055) (lf 10134610055)) (lf 10994736874783114616842) (lf 114912858300615) (lf 1080994218401956012)) (node (node (lf 113811198697607) (lf 1966192) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849709) (lf 16443416787) (lf 139105067180221)) (node (lf 118207768879251) (lf 1531963) (lf 68725987057741) (lf 3440943)) (node (lf 2214830097) (lf 127008023060679) (lf 127008761233574) (lf 3359079))) (node (node (node (lf 1812045835) (lf 1277980) (lf 1812045835) (lf 1812045835)) (lf 1417261) (lf 53331750412361) (lf 132506990543024)) (node (node (lf 114910844559501) (lf 138554572243056) (lf 114910844559501) (lf 114910844559501)) (lf 32439284424723) (lf 12617996333166656798742) (lf 1056893)) (node (lf 10805780617) (lf 846779546229620890) (lf 1135028616360984732) (lf 3440955)) (node (lf 1482921) (lf 14027399367) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 13624500363) (lf 123157516910646) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 114912858284177) (lf 139104933028021)) (node (lf 12013707411) (lf 1482931) (lf 66526963769431) (lf 3449251)) (node (lf 102264984453258) (lf 8389107741) (lf 106390194929471083827036192) (lf 3342661)) (node (lf 100616656707719) (lf 129206509478091) (lf 130307900334283) (lf 3424633)))) (node (node (node (node (lf 9799024774) (lf 95667175669776) (lf 9799024774) (lf 9799024774)) (lf 1450153) (lf 14027432077) (lf 139104396091627)) (node (node (lf 5301723147) (lf 131955220676686) (lf 5301723147) (lf 5301723147)) (lf 3288719401) (lf 118211795902611) (lf 138555311341754)) (node (lf 1677910023) (lf 12282405017) (lf 136903762043033) (lf 3178789)) (node (lf 1288081172219478030) (lf 1745101) (lf 1892455) (lf 3490135))) (node (node (node (lf 13355901063) (lf 117657945423896) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 114912858267791) (lf 62129722695729)) (node (node (lf 927837190414786694) (lf 128657893703776) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030833297) (lf 14564368533) (lf 1139548161054703836)) (node (lf 118209782145171) (lf 32439015923739) (lf 12839492372788570325020) (lf 3211569)) (node (lf 6509830169) (lf 127007486173319) (lf 62129454243881) (lf 3539303))) (node (node (node (lf 2885902347) (lf 131951865233436) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 62128917192781) (lf 203417436569682)) (node (lf 7674638256168252850316) (lf 11289668611578937106450) (lf 119311441748119) (lf 8657969249)) (node (lf 1269787) (lf 9224218816401005428890) (lf 6376054863) (lf 3375425)) (node (lf 30239724216359) (lf 14564335817) (lf 1117024664621465800) (lf 3482023))) (node (node (node (lf 112709673787531) (lf 136351656640566) (lf 112709673787531) (lf 112709673787531)) (lf 25841409253391) (lf 132506252353741) (lf 136355885252788)) (node (lf 12013756563) (lf 1548469) (lf 66526963769429) (lf 3383707)) (node (lf 86322065875085) (lf 103916399599773) (lf 123710025179345) (lf 3195211)) (node (lf 127005338427527) (lf 128656552321162) (lf 138004481728715) (lf 3187075)))) (node (node (node (node (lf 4764852231) (lf 117657408552976) (lf 4764852231) (lf 4764852231)) (lf 1908905) (lf 8707854109071898132620) (lf 139104127639725)) (node (node (lf 43433863536647) (lf 123159664394326) (lf 43433863536647) (lf 43433863536647)) (lf 62125695688721) (lf 14363025554) (lf 68726792364093)) (node (lf 5838659603) (lf 16711606425) (lf 136904298930377) (lf 3309861)) (node (lf 270365) (lf 56630687948871) (lf 1612345848116068390) (lf 3342685))) (node (node (node (lf 110510650499207) (lf 128653061865496) (lf 110510650499207) (lf 110510650499207)) (lf 102816082649227) (lf 999913480378728646) (lf 13577380161132188794928)) (node (node (lf 82209907429036952849072140) (lf 128658296356966) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1080961229026328720) (lf 9003002018649834406036) (lf 1139544861982818492)) (node (lf 963870386017198214) (lf 1414162721943142426) (lf 123709890863261) (lf 3326259)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 66528037642281) (lf 3342697))) (node (node (node (lf 10403029131) (lf 113261375242286) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 62128917192721) (lf 2007157)) (node (lf 1812111379) (lf 102816619585683) (lf 999917878962176150) (lf 3187075)) (node (lf 3959644179) (lf 4094124077) (lf 15101321423) (lf 3506497)) (node (lf 56628540203047) (lf 14564270217) (lf 1117024664621220008) (lf 3424627))) (node (node (node (lf 112710479126669) (lf 1523770) (lf 112710479126669) (lf 112710479126669)) (lf 1360112928808026126) (lf 123709085524113) (lf 13872528070710125199448)) (node (lf 10182981059645553156114) (lf 16443220149) (lf 53332287234073) (lf 3277079)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 123709890961569) (lf 3457359)) (node (lf 1035923583082487942) (lf 6241755211) (lf 1126029664987136170) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 128652524994576) (lf 9597689991) (lf 9597689991)) (lf 58827831894059) (lf 12322848423588720623686) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 138552827412566) (lf 96216999387271) (lf 96216999387271)) (lf 7583703081) (lf 6241853525) (lf 14020102025498287898684)) (node (lf 5838921751) (lf 136351657132200) (lf 9150562459341049888920) (lf 3162411)) (node (lf 270353) (lf 12027736550504451858438) (lf 127558852821190) (lf 3490145))) (node (node (node (lf 756688309946753158) (lf 100066027552796) (lf 756688309946753158) (lf 756688309946753158)) (lf 837765199746654346) (lf 999912930287337614) (lf 132507057660081)) (node (node (lf 97317584773263) (lf 131957099724906) (lf 97317584773263) (lf 97317584773263)) (lf 32439284441139) (lf 48934106488855) (lf 2048222)) (node (lf 10330573015638421454868) (lf 138001394393259) (lf 1135030266232471756) (lf 3473719)) (node (lf 123156108116112) (lf 5973286983) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 11476787339) (lf 102266795671606) (lf 11476787339) (lf 11476787339)) (lf 12684992653) (lf 132505178595533) (lf 8389566517)) (node (lf 3422773267) (lf 4094074931) (lf 1777753) (lf 3293443)) (node (lf 102814874558603) (lf 4094074909) (lf 53332555800609) (lf 3195205)) (node (lf 10847144907794660253702) (lf 58829174317131) (lf 1630362445917470794) (lf 3342709))) (node (node (node (lf 918828892453707914) (lf 131953878499386) (lf 918828892453707914) (lf 918828892453707914)) (lf 96218744414351) (lf 8265082710607389065360) (lf 136905641238745)) (node (lf 99516339626131) (lf 170427993702422) (lf 123709622509781) (lf 3293467)) (node (lf 8117414155484147122316) (lf 175930450870320) (lf 1013431976714698912) (lf 3244369)) (node (lf 3288670247) (lf 7315628109) (lf 1941613) (lf 3383707))))) (node (node (node (node (node (lf 1138823) (lf 3539327) (lf 1138823) (lf 1138823)) (lf 1384615) (lf 13758980237) (lf 68727060930605)) (node (node (lf 5301739535) (lf 123159127523406) (lf 5301739535) (lf 5301739535)) (lf 96218677297294) (lf 5704933395) (lf 16980599019)) (node (lf 954862087250813074) (lf 12282290327) (lf 123709622509721) (lf 3473695)) (node (lf 1288081172622163990) (lf 178126521466952) (lf 194620672491619) (lf 3342675))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 10994736881380184383498) (lf 122609573945547) (lf 1135037413930401964)) (node (node (lf 783705509597364358) (lf 2031736) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524493969) (lf 14295916693) (lf 139104664527069)) (node (lf 100615582834823) (lf 33539064487979) (lf 53332555702301) (lf 3457327)) (node (lf 6509830173) (lf 118210990497927) (lf 1908841) (lf 3424615))) (node (node (node (lf 1812062219) (lf 123155772080156) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 62128917192783) (lf 132506722107568)) (node (node (lf 6493974569610265067656) (lf 138555109113976) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959873587) (lf 12617996332616565440534) (lf 8658034801)) (node (lf 14563942553) (lf 1126003273486450858) (lf 1826911) (lf 3522875)) (node (lf 1482925) (lf 14564270279) (lf 136905372803273) (lf 3408241))) (node (node (node (lf 7453250302387237781643) (lf 126456051843126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189349415) (lf 132506252353743) (lf 136905641074869)) (node (lf 10403111059) (lf 12685058227) (lf 53332287348761) (lf 3482023)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 123710025212121) (lf 3162439)) (node (lf 127005875314855) (lf 113813212455051) (lf 130307900334251) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 100065222246416) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 15906611405) (lf 132507057873101)) (node (node (lf 43433863536651) (lf 136353267253326) (lf 43433863536651) (lf 43433863536651)) (lf 62125695688745) (lf 14363033811) (lf 2072701)) (node (lf 3691192343) (lf 16711606453) (lf 136904298930389) (lf 3195173)) (node (lf 1318945) (lf 14228750536) (lf 57731273482279) (lf 3211609))) (node (node (node (lf 13356032135) (lf 1245208) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 122609573945487) (lf 62129454063665)) (node (node (lf 927837190347636870) (lf 131956428636256) (lf 927837190347636870) (lf 927837190347636870)) (lf 132503030800529) (lf 16443482325) (lf 1139548161054703804)) (node (lf 118209782145159) (lf 1414163272303001642) (lf 139103322218709) (lf 3162419)) (node (lf 6509830161) (lf 127008023044231) (lf 66527500755017) (lf 3178857))) (node (node (node (lf 5033385995) (lf 136349911810076) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 53331750395921) (lf 203417436569650)) (node (lf 7674638256168252850312) (lf 102816619602099) (lf 119311441649815) (lf 1056881)) (node (lf 1946378259) (lf 1126002723126591642) (lf 778327) (lf 3408193)) (node (lf 56628003282983) (lf 15638077641) (lf 1117024664621465768) (lf 3539313))) (node (node (node (lf 95118293049483) (lf 138550679928886) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899417126) (lf 123709085556881) (lf 138554908508340)) (node (lf 14161240211) (lf 1482901) (lf 53332287332377) (lf 3457297)) (node (lf 121506572230797) (lf 139100906021037) (lf 123710025179297) (lf 3293515)) (node (lf 127005875298439) (lf 128656686538890) (lf 129207851638955) (lf 3219847)))) (node (node (node (node (lf 2617434119) (lf 1179664) (lf 2617434119) (lf 2617434119)) (lf 15637749897) (lf 1695823) (lf 130307900154029)) (node (node (lf 5301985295) (lf 128657222615126) (lf 5301985295) (lf 5301985295)) (lf 3288702993) (lf 1744981) (lf 14020102025498824900700)) (node (lf 47832446984211) (lf 16711590041) (lf 123709622395033) (lf 3326245)) (node (lf 2214797329) (lf 56630151012359) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 936862535504150670) (lf 13577380161131920359472)) (node (node (lf 114908697059469) (lf 131956831289446) (lf 114908697059469) (lf 114908697059469)) (lf 1080961229026295952) (lf 1761367) (lf 1056863)) (node (lf 963870385950048390) (lf 103916399648939) (lf 139103322218653) (lf 3359031)) (node (lf 123705863905425) (lf 1035945575462789254) (lf 13282160193960348811304) (lf 3359083))) (node (node (node (lf 11476770955) (lf 1425454) (lf 11476770955) (lf 11476770955)) (lf 12685025453) (lf 101553310987325458780586000) (lf 8389599349)) (node (lf 1812127763) (lf 100067639189650) (lf 972895731106496662) (lf 3195139)) (node (lf 3959644171) (lf 4094124061) (lf 14967038159) (lf 3522881)) (node (lf 56628003266567) (lf 15638012041) (lf 1925227) (lf 3473779))) (node (node (node (lf 112711552868493) (lf 123157785346106) (lf 112711552868493) (lf 112711552868493)) (lf 97318524510375) (lf 132505178546321) (lf 1693423836756607080)) (node (lf 86321931657363) (lf 16443154581) (lf 66526963769369) (lf 3375385)) (node (lf 8117288054694580748428) (lf 1135011022429913260) (lf 123709890896033) (lf 3490127)) (node (lf 1035927981128999046) (lf 7315497035) (lf 1062978719843958954) (lf 3441021)))) (node (node (node (node (lf 10134560903) (lf 131951059927056) (lf 10134560903) (lf 10134560903)) (lf 58827026554891) (lf 12322848423588720623630) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 1835104) (lf 113809185431687) (lf 113809185431687)) (lf 7583703057) (lf 7852499029) (lf 139105067245805)) (node (lf 47832446984199) (lf 136351657132184) (lf 1810525) (lf 3244331)) (node (lf 6509830161) (lf 118211393167559) (lf 127558852821158) (lf 3514795))) (node (node (node (lf 900812294115631238) (lf 102265050841116) (lf 900812294115631238) (lf 900812294115631238)) (lf 1053944579064430763) (lf 1712209) (lf 132506789224625)) (node (node (lf 114909770817679) (lf 136355146301546) (lf 114909770817679) (lf 114909770817679)) (lf 3691421747) (lf 47834326425623) (lf 8658067577)) (node (lf 10330573015638421454856) (lf 102816351084699) (lf 1008927826794610844) (lf 3506487)) (node (lf 123156108083344) (lf 7047028807) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 13624270987) (lf 113261912113206) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 114912858316945) (lf 68727597867093)) (node (lf 5570256915) (lf 7852171315) (lf 53332287348821) (lf 3326211)) (node (lf 85772310036618) (lf 8389107765) (lf 53332287299617) (lf 3227973)) (node (lf 10847144912192706764806) (lf 58829174300683) (lf 1630362445917470762) (lf 3252619))) (node (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (lf 792729753094504590) (lf 8855378520966094717072) (lf 16712114409)) (node (lf 99516339658901) (lf 170427993604118) (lf 136903762043093) (lf 3326235)) (node (lf 8117414157133615890572) (lf 175930450870304) (lf 1013431976446263456) (lf 3342673)) (node (lf 7046766631) (lf 6241755149) (lf 68727060930667) (lf 3408255))))) (node (node (node (node (node (lf 1204359) (lf 83572547584016) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 14832771277) (lf 13429734148749316948012)) (node (node (lf 43433863553039) (lf 126457662455886) (lf 43433863553039) (lf 43433863553039)) (lf 1450033) (lf 5839151123) (lf 16980598971)) (node (lf 1237015) (lf 100617327796375) (lf 136903762043081) (lf 3490079)) (node (lf 1288081172622163982) (lf 1679561) (lf 1884387) (lf 3359063))) (node (node (node (lf 13355835527) (lf 102264782405656) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 114912858300559) (lf 1135039063399170220)) (node (node (lf 927820697673220230) (lf 2064508) (lf 927820697673220230) (lf 927820697673220230)) (lf 132503030849705) (lf 14832836821) (lf 139104664527037)) (node (lf 118207768879239) (lf 33539064487963) (lf 68725987057693) (lf 3506479)) (node (lf 2214797329) (lf 127008023109831) (lf 66528037642343) (lf 3457383))) (node (node (node (lf 2885804043) (lf 126454307012636) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 53331750412305) (lf 1085497268139327664)) (node (lf 7674566190327676371080) (lf 3691405331) (lf 122610110882003) (lf 8658034785)) (node (lf 14563877001) (lf 1126003273486450842) (lf 6510338127) (lf 3277117)) (node (lf 12081004712) (lf 15638012103) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 123709085573265) (lf 139104664330421)) (node (lf 12013723795) (lf 12148170901) (lf 66526426882121) (lf 3514795)) (node (lf 33537051025421) (lf 103916399665309) (lf 123710025212113) (lf 3342663)) (node (lf 100617059360903) (lf 129206509461643) (lf 138004616011947) (lf 3473785)))) (node (node (node (node (lf 1006706695) (lf 102264245534736) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 14832738445) (lf 132507057873069)) (node (node (lf 3154239495) (lf 138552290541646) (lf 3154239495) (lf 3154239495)) (lf 3288719377) (lf 117661972979858) (lf 68727329366077)) (node (lf 5838675991) (lf 12282306713) (lf 123709622493337) (lf 3227941)) (node (lf 2214830105) (lf 1630279) (lf 1612345848116297798) (lf 3277145))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 122609439694991) (lf 13577380161132188991568)) (node (node (lf 1187857) (lf 136354475212896) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 14832803989) (lf 1139548161054572732)) (node (lf 819738705199775878) (lf 1414163272303001626) (lf 123709890928797) (lf 3277107)) (node (lf 88521223381137) (lf 1035945575865450695) (lf 66527500754985) (lf 3211625))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (lf 12684992683) (lf 62128917192777) (lf 203417436438578)) (node (lf 7674638256168252833928) (lf 100617462112403) (lf 118211661586583) (lf 1056865)) (node (lf 1946378251) (lf 1548349) (lf 778319) (lf 3440961)) (node (lf 56628540153895) (lf 14027399305) (lf 1080992019110232232) (lf 3359091))) (node (node (node (lf 112711552835723) (lf 113262180548666) (lf 112711552835723) (lf 112711552835723)) (lf 1360113478899417102) (lf 132505178579089) (lf 2039929)) (node (lf 14161436819) (lf 2007221) (lf 66526426865689) (lf 3490065)) (node (lf 121508719763613) (lf 139100906021021) (lf 123710025113761) (lf 3342667)) (node (lf 819750800968704134) (lf 1679437) (lf 138004481532075) (lf 3375485)))) (node (node (node (node (lf 4764917767) (lf 123154966773776) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 44535523139599) (lf 139104396091597)) (node (node (lf 96216999387275) (lf 131955757547606) (lf 96216999387275) (lf 96216999387275)) (lf 7583703085) (lf 6241820755) (lf 14020102025498824900668)) (node (lf 3691175943) (lf 16711491737) (lf 136904298930329) (lf 3162407)) (node (lf 270361) (lf 56630687883271) (lf 128108608643239) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 136349643374616) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 999913480378728590) (lf 132507057856721)) (node (node (lf 88520417992841) (lf 136354877866086) (lf 88520417992841) (lf 88520417992841)) (lf 1080961228892078224) (lf 48934106587207) (lf 25636634718)) (node (lf 1253401) (lf 103916399648923) (lf 139103053717661) (lf 3408183)) (node (lf 88521156264080) (lf 1646665) (lf 13282196226605859799080) (lf 3391851))) (node (node (node (lf 13624254603) (lf 131953073193006) (lf 13624254603) (lf 13624254603)) (lf 11879686285) (lf 101553901283135817486237712) (lf 8121131093)) (node (lf 3422740499) (lf 102266662445202) (lf 999917878962077846) (lf 3227907)) (node (lf 10404224881745549475850) (lf 8389107771) (lf 123160269340878) (lf 3547567)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 59930565173291) (lf 3539315))) (node (node (node (lf 112711552966797) (lf 126456320278586) (lf 112711552966797) (lf 112711552966797)) (lf 97318524510351) (lf 132506252353681) (lf 1693423836756607064)) (node (lf 99516071190675) (lf 1499191) (lf 66526426767385) (lf 3490073)) (node (lf 8117414157133615939732) (lf 1135011022027194524) (lf 1013431976714764496) (lf 3539279)) (node (lf 1035927981531652230) (lf 6241787981) (lf 1126029664986939562) (lf 3539325)))) (node (node (node (node (lf 11208302727) (lf 136349106503696) (lf 11208302727) (lf 11208302727)) (lf 58827831861259) (lf 12322848423588720590862) (lf 1135039063399416012)) (node (node (lf 113811198713999) (lf 1884262) (lf 113811198713999) (lf 113811198713999)) (lf 91882494582086001678942224) (lf 14564368595) (lf 139105067245789)) (node (lf 84023517546404981246148614) (lf 136351657033880) (lf 68725987057749) (lf 3309867)) (node (lf 794657) (lf 127007486189767) (lf 1044962122311188646) (lf 3539297))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 1053937981860438154) (lf 53331750412365) (lf 132506990739664)) (node (node (lf 114908697043081) (lf 138554169589866) (lf 114908697043081) (lf 114908697043081)) (lf 3959857203) (lf 12617996333166656897094) (lf 8658067569)) (node (lf 10805780631) (lf 138001260109995) (lf 1135030266232471708) (lf 3522871)) (node (lf 160532187676712) (lf 7047094345) (lf 136904835915977) (lf 3342701))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 123709085573321) (lf 13724936103172250435636)) (node (lf 5570453523) (lf 4094074901) (lf 66526426882133) (lf 3350935)) (node (lf 102265051635858) (lf 4094009373) (lf 106390194929471084095537184) (lf 3260741)) (node (lf 100617059377319) (lf 1486230763086635018) (lf 1630362445917274154) (lf 3375481))) (node (node (node (lf 1140973579) (lf 138550948364346) (lf 1140973579) (lf 1140973579)) (lf 96768768688294) (lf 8855446076609772716176) (lf 16712114393)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 119311441764505) (lf 3359007)) (node (lf 2214813719) (lf 1441222253529661472) (lf 1013430876934635680) (lf 3162451)) (node (lf 3288670217) (lf 14027432139) (lf 62129722712141) (lf 3441023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x202e14e82911015 0x231e22285470835 0x10da464c3cb0719 0x1342465c43b0786) (w 0x1fec3d148cd871e 0x23463fd86fe919f 0x1f9439148d38e96 0x22a42d388ae8e47)) (q (w 0x235e27a883091ab 0x20d246cc7fb0e95 0x236e46088ad09ea 0x10da46ec05b0149) (w 0x1d5246fc09f08ba 0x235c45447558dd2 0x1b9c3a948d7916e 0x1f8a470c7070702))) (q (q (w 0x23963a788e38fca 0xe02473c3810cea 0x14241c648e9853a 0x23ae3fd87208a13) (w 0x1e663f187e50f31 0x158a476c6770ac6 0x23c60cf88ef8a92 0x1e5a479c5a70ce5)) (q (w 0x1fe435b48f591a2 0x1fec3ef48f78dd6 0x23ee3fd87f891f3 0x158c47ec6b70f2e) (w 0x240646787de91ff 0x240e2d388f30b1e 0x1e9a3a0c7fb0e81 0x241e2ca89058dca)))) (q (q (q (w 0x2062484c2050611 0x23ec3ef490b8106 0x24363ef867491f7 0x174a47cc8f90e69) (w 0x8c21c490f8412 0x244e1ff88c89223 0x1fec3e149158872 0x18d448cc7f9122f)) (q (w 0x118c1c6491b8d6e 0x1e6433b491d88ba 0x247e37487088f33 0xa12377c79d0ddd) (w 0x74c1364921846a 0x249610b83489247 0x1c840c3826f0296 0xe02375c6eb0dfe))) (q (q (w 0x200c35b46ff8522 0x1adc37488048e43 0x1f2c38247098e12 0xd5442549278e4a) (w 0x24ae1c784389253 0xdf4496c3551085 0x245648a843a925f 0x9ba498c5491139)) (q (w 0x66c40b49338436 0x1d2c1c04935833e 0x22441d3889e926f 0x24ee23384389273) (w 0x1742396c7eb0e59 0x10ca49ec3c70b32 0xd5c1bd493f87ca 0xa342d986309283))))) (q (q (q (q (w 0x250e00f803e851b 0x25161e183cb09ad 0x24fa3d1c9170f45 0x94c35649178d72) (w 0x1d043a5493f849e 0x251e305863e8e83 0x1d72489c49f1225 0xe143c889498fba)) (q (w 0x7a42ce45298a52 0x253630585f09297 0x253e1bf88d30311 0xd1a4a8c4650af9) (w 0x1e6a4a9c36f0d0e 0x25563a9879b8f3a 0x15f23b9c7cb0ee5 0x1b3c417495788e2))) (q (q (w 0x1dd63ce877492b3 0x15824adc6e30e71 0x1fcc3a6495d91ea 0x1b3c43a495f8fe2) (w 0x258e36188b092c3 0x2a4b2c6cf1139 0x21cc4b3c15902b6 0xe1436f876292d3)) (q (w 0x117c1c6496b8e2a 0x15e42be85310a5a 0x25be1d3843292db 0x15ea3ffc7ff0d6d) (w 0x143c1c6853108b2 0x25c62a9896d0a2a 0x25ce298852d0719 0x9fa284c4ff0a11)))) (q (q (q (w 0x25541bf497583d2 0x25e6372872492ef 0x57e0b0800902bd 0x1cd20b0c4590719) (w 0x239433b47358ff6 0x25f639a874a92f7 0x1c0c3c4c7e50f11 0x1fec3c3497f8986)) (q (w 0x26064ad87028f0f 0x20024c1c0e50269 0x1c9635b87250f96 0x1ba4394498584e2) (w 0x261e0f483088e53 0x21aa4c4c2c505fd 0x262e431885f09c6 0x1c1a4c6c7f30fe1))) (q (q (w 0x1d641c246e78dce 0x6fc36f87148e0f 0x1b843e8864e8dbf 0x1c5602c82848dc3) (w 0xd1407583010016 0x1aea4c7c2270692 0x154435d49918d0e 0xd1c02f83449327)) (q (w 0x265e4758796932b 0x9fa4ccc2330015 0xb14197499b846a 0x267e2a986ba933b) (w 0x25ca3b8c7fb0ee1 0x1dcc38249a188e2 0x22ba4d2c41f1347 0x1ce24d3c6cf0d92)))))) (q (q (q (q (q (w 0x17405247238e46 0xe32052c4390866 0x11642bd84330802 0x26a62a688908e73) (w 0x18c4d5c1e90509 0x28421c8437076a 0xd5c1aa884e935b 0xdfc46c87f8935f)) (q (w 0x23661b187f98d6e 0x26c643b8355108d 0xa8c321825304fd 0x169c2c949b388ca) (w 0x26de4708188936b 0x1ae411987150691 0x26e62c188aa8e2b 0x2844ddc2330501))) (q (q (w 0x26fe24584d2937b 0x190c32083cd0ba1 0x270e0a888469383 0x622401c79d1005) (w 0xf4432249c58e12 0x1b943e449c78796 0x1842fb85889393 0x93c12e85f69397)) (q (w 0x273e2048626939b 0x27461c4838b08fd 0x1b8c3f186550ced 0x1ed63fd87b48dc7) (w 0xeac21c47e38fbe 0xc7c0e1831c93a7 0xc7e1478380863b 0xfaa3e9c7e50fa5)))) (q (q (q (w 0x16c06249d587fe 0x1fec3e749d780aa 0x190420486248f9f 0x276610987fb8c8a) (w 0x7044edc1c50635 0x277e32a869893bb 0xaba4f0c6e90fad 0x257c1be49e38416)) (q (w 0x74c44f495f8d32 0x1f0a4f3c86113cb 0x1f7c33c49e98f9e 0xb8c175834693d7) (w 0xdf43a0832e93db 0x27c63f586d093df 0x27ce0df80030e16 0x19da4fac219043a))) (q (q (w 0x1fcc3e849f78cae 0x27e63e787de8fa3 0x9ca4fdc2870c85 0x1b4400149fd8436) (w 0xf0c1da46d18da6 0x27fe01584388da7 0x10da327c6550c9d 0x902369c43b0da6)) (q (w 0xb1417d4a01849a 0x28161a7837c9407 0x2162503c3470e96 0x249242cc87d0436) (w 0x11841c64925869e 0x1ba637487449413 0x16521acc3591085 0x1b9439d474583a6))))) (q (q (q (q (w 0x17c03085f89417 0x16c02e85f8941b 0x28462d38678941f 0x1d42509c60b0be5) (w 0x12b429e46e58dca 0x1b9637287c8942b 0x194c3e4c34f0d5d 0x286630586aa942f)) (q (w 0x1aba50dc4a90cd5 0x1ee250ec51d0ca6 0x95414047b98f96 0x80c1404a1f849e) (w 0x1e9e50587a69443 0x19aa505c59505f2 0x288e35886ab05e6 0x1cdc3dbc7f30f6d))) (q (q (w 0x289e2308438944b 0xcb231dc63b0c45 0x16ec31f4a298dd2 0x28b625686b09457) (w 0x163a3bfc7eb0efd 0x1fac3b44a2f8b4a 0x28c632a888e8ed3 0xa0a519c4650aed)) (q (w 0x1ad44744a35850e 0x215c147881c91d3 0x28e61318291146f 0x284251bc80b146d) (w 0x17f434d4a118d6a 0xe7427d838c9477 0xeca51ec4d909a6 0x28fe26c84d3078a)))) (q (q (q (w 0x2906280839d09ad 0x1e92521c5fd0c65 0xe9c21d47a58fca 0xa401684d88fcb) (w 0x291e253838c948b 0x2926203894509a6 0x278639f89e10ca1 0x135a525c1c5056d)) (q (w 0x83c2e849139226 0xe32526c63f0c86 0x14041c64a4f8952 0xea426c4a5189f6) (w 0xbf4391826c94a7 0x2956289838c8e47 0xc224fcc9f90ced 0x7041904a578572))) (q (q (w 0x2844480859094b3 0x296e250838c9203 0x297634182ef0cd9 0x18d252fc4e90ced) (w 0x7041594a35946a 0x82c18c42b3856a 0x164c3d382fc856b 0x298e250849094c3)) (q (w 0x299634182130b9d 0x9ba533c45f02c1 0x1a242f84a6992f2 0x29b610281f294d7) (w 0x27c43ac4a6f8612 0x27ca3acc3850006 0x15e215dc2bb0586 0x1242161c4d30942))))))) (q (q (q (q (q (q (w 0x11c41c649f181da 0x29ce24f849094e3 0x9c53ac4d909ae 0x15f4203857894ef) (w 0xe1c1c5851b14f3 0x25ae4b581be94f7 0x29f62bd83cb0af1 0xe32254c4a90d55)) (q (w 0xf141d84a7f8072 0x25de4bb855e9503 0x14fe29f838b0a81 0x1a0a2a0c4530ac5) (w 0x20c4064a838426 0x612428c851150b 0x19da543c54d021e 0x195447dc6b711f6))) (q (q (w 0x2a2e47e855e9513 0x2a361e683c30b41 0x622547c50309a5 0xdf24c0c2fb1302) (w 0xdf2548c6c306c6 0x11f24bdc6c912f6 0xe242bb85790366 0x10343124a938716)) (q (w 0x2a5e2fe85da952b 0x2a6601083c9007d 0x16e43224a9b8422 0xe144a4877a953b) (w 0x143c1c6445588aa 0x1694322477b8a2a 0x19e454fc2871293 0x143452a4aa18702)))) (q (q (q (w 0x29c62358a7094ab 0x191431f82591529 0x2c11481c69547 0xd12552c1eb03c2) (w 0x158a553c2e905e6 0x214223818711ea 0x2aae0a881849553 0x64640381911045)) (q (w 0x33c065801b007d 0x15541d384d8955b 0x28865108284955f 0x2ac621c80250149) (w 0x2ace0308059086d 0x2ad61f186110be1 0x2ade2d4844f0c5d 0x16724bfc97f0309))) (q (q (w 0x158a55cc1e50b7a 0x200c3c54abb8886 0x1ada401c4c30d6e 0x149c5454abd8ffa) (w 0x1fc43f987fc957f 0x1fce34a87f18d6e 0x1a0a3b1c7630709 0x1e8c2c747fd8c6e)) (q (w 0x1e743c547a38c5e 0x200e08d88028f17 0xccc560c6e91009 0x1d5c39f43338d6e) (w 0x1adc17d88050e7f 0x2b0e21e862e8eaf 0x2b16268802b09a5 0x2b1e21b80270865))))) (q (q (q (q (w 0x2b1a564c02b0875 0x1cfc17f4acb88ca 0x2b141d984d0959b 0x2b4626d84d0959f) (w 0x2b4e2198ac70769 0x299247ac8f5030d 0x140c2bb4ad58a06 0x2b6608d818495af)) (q (w 0x2b6e20684090aed 0x163a48cc9190d6d 0xac1844add8b4e 0x8142ce4adf8b46) (w 0x1672571c5c115c3 0x1d741c24ae583ca 0x167401683b08ebb 0xeac2d14ae78b36))) (q (q (w 0x166c48785a295d3 0x2bae2dc8682921f 0x2b4a576c38f09a9 0xe345338aef87c6) (w 0x1d863b0838495e3 0x16da579c46f0c85 0x2bd62c7859503fa 0x1ada57bc503159d)) (q (w 0x46c17d4ac19582 0x17c403183e895f3 0x2b041974afb8be6 0x15ec253857c9583) (w 0x231e1c988c695fb 0x2bfe19a824f0475 0x1342519c5531465 0x16e431f4b01874e)))) (q (q (q (w 0x2c1604281869607 0x269604289a5030d 0x25ba4a1c2071285 0x154456b496f8aaa) (w 0x23ce36288f295af 0x294a478c6cf11e1 0x15445204a538aaa 0x2b2e2a98aca9483)) (q (w 0x240a146c6c50519 0x154c4b649038d8a 0x1506365854092db 0x25da549c52f1525) (w 0x153c55449778d9e 0x26962a789a49553 0x236239cc3870e71 0x1b2449b48d98d86))) (q (q (w 0x1b6e36d8002960f 0xa36ec6dd0005 0x1b5c00146d58daa 0xe36c80028daf) (w 0x6fa36cc70b037d 0x1c3c0df470b8e1a 0x1c3e38881be8e1b 0xe120dfc713037d)) (q (w 0x1d7c1c247118eb6 0x1c4e40286b6870b 0x1bb235bc8010d6d 0x1e7437b46ed8f96) (w 0x1d6e3f587648def 0x1c6a38bc7eb0e2d 0x1fb43b5471b8fd6 0x1b563f686d48ebf)))))) (q (q (q (q (q (w 0x1c42385c7ed0e15 0x1f7436b47118fda 0x1c363ee870c8daf 0xa3aec7dd0eb9) (w 0x1f0438740038f82 0xe163e083848e1f 0x1db237dc7950df5 0x1e543c147658f2a)) (q (w 0x1b6e3ca86da8ed7 0x1bf23b0c7950ec1 0x1d2439946fd8e92 0x1b763a486dc8e67) (w 0x18ea3a4c2091279 0x1b0c4a0463b8812 0x1e0e2a68ad88edb 0x272a3cac0051359))) (q (q (w 0x154451e479d80be 0x1f2e0ce8aa88f83 0x19123eec54d1005 0x189412c81c10ba2) (w 0x24323f6ca4d0fd7 0x7c0f9480191ee 0x200e1aa837c803f 0x25aa402c40d0c85)) (q (w 0x8fa486c5ad0b5e 0x3a4537493d80be 0x23dc3a54941800e 0x246648c8632935b) (w 0xfaa4e5c6171499 0x10e42198a3d80ba 0x191412c86249553 0x9743114ad98c7e)))) (q (q (q (w 0xd8436f4b098d5e 0x2c361c7890e9617 0x15fa587c9ad0701 0x3a42474b118366) (w 0x2c560d9857a9627 0x8fa58bc53308da 0x1d2c1bf4b1980b6 0xe0447286789637)) (q (w 0x24662fe8918963b 0x2c7e095812d0015 0x2c8639086e70309 0xdf2591c9ad1521) (w 0xed421c49ad935a 0xfac592c05d000a 0x2c82594cad3164f 0xdbc3574b2b820e))) (q (q (w 0x2cbe1298626965b 0x2a598c10709ad 0x1d843d84b33804a 0x2cde36e87b2966b) (w 0x16d259cc60b15f5 0x2a5a59dc70b0f5e 0x19542c188f30fc6 0x130c03e892a8fc7)) (q (w 0x2cf63848b049257 0x180e302860312d5 0x25ea302c2b90c99 0x160c3d14b3f86ae) (w 0x2c2658486aa9683 0x19843554b438cc2 0x2d1e2dc8ae6968b 0x1fe25a4c48109a5))))) (q (q (q (q (w 0x1b9431a4b4b86ae 0xe4c2c74b4d8702 0x25060778940969f 0x412179c2f30d61) (w 0x2d460be817901c2 0xe6a5a9c4010be1 0x1b743b34b558026 0x14dc29c838c96af)) (q (w 0x1efa5acc6b10a6f 0x129c2544b5b8dbe 0xdf25aeca230953 0x17f434a41ab8356) (w 0x1344074849096bf 0x1ef43034b6189ae 0x2d8e2dd859a8c0f 0x166a5b2c6890d75))) (q (q (w 0xf0c31f4b678746 0xf343204b69878e 0x2d5420d4b6b8c86 0xa1c1c04b55883a) (w 0x2dbe1d185a096db 0x2dc61fb83f30835 0x1e463ae87910a55 0x107c20d804907c1)) (q (w 0x2dd620280c696e7 0x2dde1fd83f30bb5 0x2d7a5bcc6df0f65 0xf1c2ce4b5f8caa) (w 0xdb411f4b7b8b46 0xb9416a4b7d869a 0x6125bfc34d0692 0xf444a3495d92ba)))) (q (q (q (w 0xae417d4b818796 0x8e40ad83489707 0x2e1e538857a970b 0x189a5c4c29b0ed9) (w 0x2e2e2fc8a6b045e 0x15445c384fb0af1 0xe241e18b60971b 0xe241d18b60971f)) (q (w 0xe1c2dd8ad88747 0x2d260838b489723 0x251c57d85bb0b0d 0xdf25c9c6850c16) (w 0x2cba50bc8fb142e 0x2cbe2f885f9081a 0x135a47ec8fd0ac1 0xb40f743a5874a))) (q (q (w 0xb5a5cac59d0b36 0x7b45cbc30905c6 0x121c08984c49733 0x2e762e2838c9737) (w 0x2e7e28384fd0719 0x2d9a5d0c5bf0b35 0xf145734b678b7e 0x14441c64ba38b36)) (q (w 0x12b452e45118a32 0x2e962dc8aeb0a33 0x232625384071191 0x2e9e1c485c514b9) (w 0xdf25d4c60d0c7d 0xd5c1bf4bab86ae 0x1d843d88af4975b 0x184c1b686b08f63)))))))) (q (q (q (q (q (q (q (w 0x2ec61b486ae975f 0x1ec0644bb38cc6 0x2ede07582d4976b 0x29725dcc3450692) (w 0x1dba5ddc389079a 0x2dcc04580910dba 0x2ef61c98b9b083e 0x2efe36c871b0441)) (q (w 0x2f063ff87d30c95 0x160c5174bc38b06 0xb4c1844a2f8726 0x2f1e2d28592978b) (w 0x10f454e4bc98d06 0xd9c16683469797 0x2f3e0a58b20979b 0x1a1430983730d61))) (q (q (w 0x2f4e34286ba97a3 0x2f562e3820b0c81 0x198c0e34bd78c16 0xffc2008ad697b3) (w 0x173c0e1866c97b7 0x2f7e2a88b6097bb 0x190a5d4ca711751 0xaac3234be1887a)) (q (w 0x2f9612e86ae97c7 0x1ab25f3c0710189 0xe9c2cd4be98c32 0x10cc1e28ad297d7) (w 0x2fbe1f1838c97db 0x1caa5f8c5830b1d 0x135a14fc29f0e16 0x2992395c3a91222)))) (q (q (q (w 0x10ea488c3890cc2 0x16e40f94bf38132 0xaac3214bf58b8e 0x2d0c1c64bf78c1e) (w 0x2d165a2838c9687 0x288a5fcc0e7068d 0x2fee342838d0c22 0x2d825fec6851431)) (q (w 0x10da5ffc389073a 0xe2429e4c0180b6 0xa5c14d86de9807 0x16bc0e78590980b) (w 0x30260a58186980f 0x163a605c11b0311 0x940f74c0d871e 0x30462008a46981f))) (q (q (w 0x25bc609c4030c7d 0x10ca60ac45b0b72 0x116c5044c1787c6 0x2bbe1c38aee9413) (w 0x182c5c084a90719 0x25bc51e84388953 0xe745544a3d874e 0x1fae20187ea9833)) (q (w 0x2932609cc1315b1 0x100452d47eb8fd6 0x306e39782ca94b7 0x2ba260ec21f0bc1) (w 0xeac2d04ae983da 0x29cc5574c1f83da 0x135c0748b009843 0x243a611c3a70aaa))))) (q (q (q (q (w 0x288a612c59b07a2 0x71a613c38b0c2e 0xe7c5d04c298c32 0x30ae21e88fe9743) (w 0xe32616c20303dd 0xe2c3114c2f8812 0x19e431683809863 0x1e6c471874b0ac6)) (q (w 0x18b639087ff11ee 0x2fea619c65512f5 0xf145544bfb92e6 0xf145c08aa8986b) (w 0x1ccc3b14c37870e 0x12b41c647338596 0x1aac46486829873 0x15ec28989729877))) (q (q (w 0x1a943414c3d8afa 0x31063748330987f 0x18fa621c73f05f9 0x2952622c38d081a) (w 0x1b6c3ec4c4788b2 0x312633d863e8fb3 0x1ab2625c6170d56 0x3a40054c4d84b2)) (q (w 0x135a628c029189f 0x8cc1a44c538752 0xe04371874e98ab 0xd8c29389768dc7) (w 0x31663cf856098af 0x21a262dc2350699 0x85c1404c5d853a 0x135c24f891498bf)))) (q (q (q (w 0x1502630ca530752 0x16cc3014c638f36 0x1b9452145b38b62 0x1b9632a886a8c07) (w 0x31960a981550db9 0x1b62633c35d06f9 0xe32634c2890516 0x15dc635c5330a5e)) (q (w 0x31be1a8837c98db 0x31c6144828b037d 0xd3246fc3e311bd 0x2c6a639c34905ca) (w 0x30b258dc8f706aa 0xa0a616c02504f2 0xaa41404c758136 0x1a2411a834898ef))) (q (q (w 0x31ee32a867298f3 0x10ea63ec2a30501 0x7d41424c7f8142 0xb943574c819442) (w 0x321601682849907 0x28061418a010509 0x321e2868ba914a9 0x1672644c2a90505)) (q (w 0x127c5894c8b83c2 0x17cc20183e89627 0x15ea647c5f9191b 0x2c5c3bd4c9188ce) (w 0x32560ac81769927 0x325264bc6cf0e41 0x169c58e4c9581f6 0x3840be4b1d8522)))))) (q (q (q (q (q (w 0xf545564c9982f2 0x7d264dc0cf042a 0x2640054c9d8412 0x9fa650c09d193f) (w 0x3ac1a24ca383c2 0x9543214ca58692 0x5dc12d8078994f 0x16242d14ca982ea)) (q (w 0xea404e84389957 0x32be2a286ba995b 0x299228cc5190d05 0x18ba5eeca5d17ba) (w 0x118421949e993d2 0x32ce2fd85dc9963 0x18ca65ac2e905a9 0x314426b4cb78bf6))) (q (q (w 0x1e9c2ca4cb989a2 0xa8c4e047a785fa 0x1ca41374cbb8382 0x32fe1ff847a997b) (w 0xb9612a82e506ed 0x10e2660c0e70015 0x244c21c49d593aa 0x330e1198b7e9227)) (q (w 0x180e14e86031759 0x19025dac1c51769 0x8240f74cc584a6 0x2052663c59b0b46) (w 0xa3c4518cc988d2 0xb1417c4ccb8522 0xd540d1837e999b 0x294c24f84d68347)))) (q (q (q (w 0x11a440b4ccf8752 0x3346148828f115a 0x331a669c3a70b45 0x29b45cb4cd5874e) (w 0x7540e689f294db 0x33662a28bd299af 0x17d266dc5830c95 0x101c23f4cdd8b0e)) (q (w 0x337e394826c88ff 0x2aba670c3e70b11 0x244e1d387e51226 0x338e24f84c91229) (w 0x33961e883c709ad 0x339e17c82650659 0x33a654182eb0631 0x33ae01280270b45))) (q (q (w 0x3062676c6550ce9 0x2eb24a2c387128a 0x2df41a34c19851e 0x33be0e988a896fb) (w 0x10e2513c3a1144d 0x33c62308ad9078e 0x9b2679c5b90b39 0x10f44a44cf58392)) (q (w 0x33de2978a669293 0x1ac267cca670af9 0xeac655461d8c3a 0x15e4623857a99f7) (w 0x295a67ec9310a8a 0x10041f54cff8392 0x340e2c188a09a03 0x71a682c3c70769))))) (q (q (q (q (w 0xf141da4d0784c2 0x342e342899e9a13 0x18fa686c5830c99 0x100c2fc4d0f8b8a) (w 0x20c4084d118be6 0xe4c20f4d13812a 0x345e22486349a2b 0x218a68cc0951389)) (q (w 0x46c2604cef99de 0x34760be815c9a37 0x20fa68fc1991059 0x212a690c86f02a2) (w 0x17ca691c87b02a2 0xec46634d258c1e 0x2602693c3e9000a 0x1afc3174d298236))) (q (q (w 0x34b6222841c9a57 0xd5c514ca290e25 0x34c636d871e9a5f 0xa0413f80591665) (w 0x34ce16a83469667 0x2cca69ac2d50685 0x89c69bc349194a 0x1ab4256866a9a73)) (q (w 0x89c0e34d3b8d62 0x34fe01e81489a7b 0x35061a6824f068d 0x81417183010635) (w 0x35161d5802e9a87 0xd126a3cb7b0761 0x81413f4d4985d6 0xe3c2d14d4b8416)))) (q (q (q (w 0x353e1b68bb89a9b 0x2802516ca2d0cd5 0x32ea6a8c2850456 0x184c2f94d538c32) (w 0xd226aac6850456 0x12426abc227143e 0x356626b83b30712 0x19a26a4c2e31a91)) (q (w 0x114c4454669945a 0x29cc6ac4a2d888e 0x229427a882c9ab3 0x357653886449ab7) (w 0x16726afc1e7172d 0x182c3204d618b12 0x35960f383089ac7 0xe326b3c689191d))) (q (q (w 0x16643414d698916 0x34ce4f68d329ad7 0x35b64218527114d 0xd326b7c6551041) (w 0x39c69a4d7185aa 0x160c4324d738686 0x334205807a9aeb 0x182c11f4d77818a)) (q (w 0x1aec1a082849af3 0x35f620686229af7 0xa0a6bfc3690689 0x103c03c4d81840a) (w 0x359e11a8d669b07 0x71a6c2c2350bf1 0x35b444e4d879a96 0x35f66be86ae9adb))))))) (q (q (q (q (q (q (w 0x8d43fd4d898d5a 0x7ac1414d8b84fe 0x26c13e4d8d99d6 0x35863448d609b1f) (w 0x364623684730719 0x364e01180290505 0x14dc20389730a79 0x8ac6924d95895a)) (q (w 0x36661c5847a9b2f 0x366e129825904fd 0x9026cec4450ac1 0x352c6cfc28300b6) (w 0x368610582050382 0xa446d1c5a70c61 0x369e01b81489b4b 0x2e461c48a711721))) (q (q (w 0xbce30582f31431 0x28663568d950d61 0x1ab26cac5b90c81 0x36a6343866306d2) (w 0x1aca6d5ca710aed 0xe326d6c66305d6 0x154457b4daf88ea 0x2d8400383b295ef)) (q (w 0xf442e94db18922 0x17726d9c6810426 0x17042ce4db58436 0xec4003848e9b6f) (w 0x36e628e86b0891f 0x10da6ddc5bf0719 0x36f62a98467013e 0x2b4c1da84011551)))) (q (q (q (w 0x1b3c4b14dbf8d72 0x14dc1b986b292c7 0x160c48386b69b83 0x370e1e685d2920f) (w 0x20ba6e2c25d1381 0x22ba6e3c4e309d2 0x371e6e3883709ca 0x372644984f51055)) (q (w 0x372e1c4838b08f9 0x371e6e38dc91131 0x2b3a6e4c7c30c5d 0x9fa6e6c4d1078e) (w 0x128c2484dcf80b6 0x14b431186b29ba3 0x373c1414dd38716 0x375620880789b9f))) (q (q (w 0x5dc0be86b100a6 0xe1c3bd89569baf 0x119423b8d129bb3 0x83c10482829bb7) (w 0x33c61c38cf09bbb 0x377e1c383eb1195 0x227a6f0c5c70ff5 0x15f26f1c4c30726)) (q (w 0x25442e4de594a2 0x37a608788249bcf 0x18ea6f5c6670719 0x132c589463b84b2) (w 0x37b60768a629627 0x1f925d9c6871765 0x155458047e58aaa 0x2e163448b849603))))) (q (q (q (q (w 0x2eba5d6c6c31759 0x1afc5214baf8d0a 0x32561b38c949487 0x343a656c5551959) (w 0x15546674def88c2 0x277e35e89de999f 0x346a51dc6bf1475 0x8ac63e4d1b8a9a)) (q (w 0xbce34282f29be3 0x2c126b2c12d1ac9 0xf2c5c74b058a9e 0x1cae2aa872a971f) (w 0x2e6a5ffc55517fd 0xf2c61b4b9b8a9a 0x319e35e8c66986f 0x325a2a6c54d1815))) (q (q (w 0x1ae453a4c0b8a92 0x325e3658d9c94eb 0x6aa6cec6c51b49 0xe2c39c41ab8d9e) (w 0x28f62aa8a3c8e73 0x180a254c6850951 0x1a245c546038d9a 0x25162aa89449717)) (q (w 0x315a489c5551225 0x7046f041a5834a 0x2a2635e8a8898af 0x257a578c55315e1) (w 0x1af4400495f8d86 0x2a863648aa09003 0x2aa5dec54f1779 0x4ca054c0a9000a)))) (q (q (q (w 0x2ada055c131000e 0x141c5ff41318d96 0x2ade2a38d2c8267 0x1ce264bc547192d) (w 0x1b145af47398aa6 0x30663618c1896bf 0x1bfa661c0091985 0x131c6714d2d8d9a)) (q (w 0x2e4e1c38b92898f 0x31825a5c6c31695 0x1b0c6974c618aaa 0x2c763668b1c99c7) (w 0x1642697c2530c45 0x166464e4da58b06 0x94c1204de1805a 0x37d62f480631be7))) (q (q (w 0x37ce13f8dcf1be5 0xa0a6fbc3870c49 0xffc1f44df98392 0x37f62d287fa9bf7) (w 0x22e26ffc22b0b11 0x168a700c88f0726 0x77c4e04e038856 0x37dc2e84e0583d2)) (q (w 0x381e03186d29bef 0x174a704c90517e1 0x2312705c59d16f6 0x15da706c8b90b4e) (w 0xe241c584a108fa 0x38460e48da49c1f 0x17cc2f880630475 0x76638c81d89c27)))))) (q (q (q (q (q (w 0x1aea11dc24d0475 0x79c0054e158d16 0x205c22488849c2f 0x27fe05189fe9c33) (w 0x386e2f98d110c4d 0x387645985a71179 0x32da6a3cd470b45 0x195444d4cb79392)) (q (w 0x388632988ec9c3f 0x572711c00702b9 0x8c0534e2581ca 0x9fa713c2831b9e) (w 0xf5401f4e298456 0x38b6208807a9c57 0x2d92717c5e50c81 0x1a1c69d4e318aa2))) (q (q (w 0x38ce30c86b09a77 0x38d630c866917d1 0x71a71bc2530689 0x128c3364e39859a) (w 0x38ee32a88c28cdb 0x1d1a5dfc247177d 0x1840ae47478e1e 0x2b7271ecca50692)) (q (w 0x12b45ee4e3f8b06 0x2d3e2c18b4e9c83 0x34da721c5a70ce9 0x1b72722c689046a) (w 0x1b72723c14f029a 0xdac71c4e498216 0xa12725c34d0692 0x7a42c34e4d8136)))) (q (q (q (w 0x394660287629c9f 0x17ca729c6870d59 0x19a47294e558d12 0x13641e28a469caf) (w 0x35f47294a4789a6 0x30c43354d7d8d0e 0x30c66be86871cae 0xd141a68059143d)) (q (w 0x396612a8dce9afb 0x17ca72dca0f1241 0x76272ece1b04b2 0x37dc3fd4e5f8e16) (w 0x1af43f889de9bef 0x361e6a48d868fe3 0xc34730c311038d 0x1a1c1b483469cc7))) (q (q (w 0x399e1138ca49ccb 0x11ea734c5551105 0x39ae32086450c2e 0x61c736c1511085) (w 0x37a608d8de89cdf 0x227a509c6851425 0x289417c4e718b06 0xb142c181d31b6a)) (q (w 0xfd424c8b34944b 0x19341de82010b6e 0x16442ca85e10ca2 0x160c10d8a2504da) (w 0x1cec3dc890512f2 0xb1417c87370fa2 0x16e45ca473783a6 0x2cd608682fa944b))))) (q (q (q (q (w 0x2e5608d810d1055 0x71a530c1d314c1 0x1b1c47e4e7385de 0x5dc02980789ceb) (w 0x1b1c47f4e7782fa 0x9412082809cf3 0x153c20f4e7b800a 0x209c08788709cfb)) (q (w 0x2094087885e9cff 0x66440b4825972a 0x265c1374b95832a 0x3a060e98ccc932f) (w 0x1c4a741c95b1999 0x74c45b4cdf99be 0x11a43224e8590d6 0xe4c04a84209d0f))) (q (q (w 0x3a2e08d82fc9d13 0xdf2746c29106fd 0x10443134e8f832e 0x3a4e093800a9d23) (w 0x1418a830d025d 0x198c4d34e958012 0x65c4174e9792c6 0x3a6e04486da9d33)) (q (w 0x3a761478083136d 0xf61e780b90079 0x341e02d80511a0d 0x230274fc20b0561) (w 0x1dea750c6cd0d92 0x8341584ea38a66 0x20c2106c0cb018e 0xc0413f4ea5832e)))) (q (q (q (w 0xc5c0e34ea7868a 0x2962755c3151d53 0x7a46cd4a59838a 0x97c12c80ca9d5b) (w 0x3ac628f87609d5f 0x1a62759c6550d2d 0x2c2a2adc6550ab6 0x85c2ef4b0b86ba)) (q (w 0xa8415281c69d6b 0x148c28f87629d6f 0x2aee2788aba9d73 0x76a758c5231d61) (w 0x37747054ebb802a 0x8cc6be4ebd8b3a 0xdb41b481c69afb 0x3b0604e89d29d7f))) (q (q (w 0x283c761c2370501 0xc9431585dc9d8b 0x26ee04b89ba9d8f 0xa02764c7b90bb9) (w 0x33ac6a34ecb8142 0x3b3e050800a9d9b 0x28c768c1e70505 0x3b560aa86d09da7)) (q (w 0x181a6dbc1e11b6d 0x94c3fd46078e1a 0x11dc321470d9b2a 0x310662087129daf) (w 0xa9c76cc2a3038d 0x15240cf89ac9db7 0x154c233857c9dbb 0x324e2a98c931dbf))))))))) (q (q (q (q (q (q (q (q (w 0x15f42bc852f1b21 0x3b8e58b877b1dc3 0x345a772c51d1465 0x1f462f4d17853a) (w 0x3b9e03e828298bf 0x9f2774c1c904fd 0x45c3684eeb8392 0x3bbe22c877a9ddb)) (q (w 0x14da778c5bd1ac5 0x3bce30c86b116d6 0x18cc2b085fb1b71 0x1d443a989c90f36) (w 0x39462258e509b73 0x327277ac4eb0ec5 0x299c2bb4ef7804a 0x3bee24c865e9df3))) (q (q (w 0x357277ec7170db1 0x36442bf4eff8b8a 0x3c0e28b86611e03 0x3c165c3850d0af1) (w 0x3642255c4ab02f9 0x3c1e2bc857b0a1e 0x10da560c2c51581 0x390a23fc8cb08fe)) (q (w 0xa445a54f098d8a 0x16541de85b69e17 0x10341c64f0d8b22 0x27ca787c643138e) (w 0x45c4f94f118396 0x54c76a4f138222 0x3bb278ac6d91dab 0x154c4a84eed8222)))) (q (q (q (w 0x28a610d8a2892a3 0x15f278bcacd0e25 0x14cc5338f1994aa 0x14cc52a4f1b8a5e) (w 0x282278ec57b0afa 0x3bec3284f1f8cc2 0x19643264efb8c9a 0x16163d081bf0b0a)) (q (w 0x190a3d0c08f1d35 0x11dc58a4e9b8c16 0x3c3e2538f0e962b 0x1912790c4db0aed) (w 0x25cc2bc4f2388ca 0x249e493826e9e4b 0x31c2793c6cf1db9 0x171c0e34f299d62))) (q (q (w 0x1c443c684f89e57 0x93412c85f68f1b 0x191430d8b9c9e5b 0x11bc6d74b9d8c86) (w 0x71a797cb9d1b5f 0x1ab2798c2ad0556 0x2a82799c2ef05d6 0x160c3284c2b9856)) (q (w 0x3cde5b58a189e6b 0x14745454f398c86 0x3cf6090800a9e77 0x23f2583c8f7160d) (w 0x84c5724f3f8a3a 0x3d0623a8a2a95cb 0x18225adcb5b0c11 0x11d43224f4387ea))))) (q (q (q (q (w 0xa443fc4f458b76 0xfd43df86089e8f 0x36d66da85e10dbe 0x246a7a4c7db1df5) (w 0x3d045ac491b8b4e 0x271400a8ed496b3 0x1b9c04a8273030e 0x3d0635b89790e42)) (q (w 0x1b7c7a5c7b31e19 0x3d3e3d08c709e9b 0x33d610d8cf50b39 0x3c1a7a8ca550af1) (w 0x29c478e4f07836a 0xbe44304f538a5e 0x158c05883809eab 0x1b9c3cd874b0a9a))) (q (q (w 0x2184745873d0e6a 0x1532058c2830392 0xd3c6194f57810a 0x6340584f59868e) (w 0x230414e87f88163 0xd9c0e38ddd0ff6 0xa0411a8227069e 0x72415c8f169eb7)) (q (w 0x3c5c5e783469e2f 0x138c4c5811b1eb6 0x63425a82830162 0x2c60dd89630d72) (w 0x34a446882b9140d 0x258c35c88610a9a 0xdac0e34a0780fa 0x2a7adc3671e2f)))) (q (q (q (w 0x5642ab8f5d8146 0x281e25a8a0702b6 0x22926eacdd502f5 0x281c0584f5f89c6) (w 0x1532058c1bb031a 0xc7c503c74b11a2 0x3d86041896310c2 0x24961bf892504dd)) (q (w 0x6340588f6110a9 0x1bf406e81568163 0x1d8c03f87831a36 0x158c24e852308a2) (w 0x238c3cd86770abe 0x1d4c50388d10f0e 0x21841c0874b0e9e 0x229c14381650646))) (q (q (w 0x6340588f5f114a 0x392a058c1bb12c6 0x1bf635c82af049a 0x19dc1be86910abd) (w 0x238c3a58797140f 0x281a68dc70311a2 0x1cd43cd874b0fbe 0xae47ac4a078e7a)) (q (w 0x46c3c182fb0296 0x6344068d1b140e 0x138c41089630d72 0xa0a058c0b1103e) (w 0x281e4de8bc51eba 0x9fa68dc3011eb1 0x346e35c8d1b1a7a 0x5642ab8e17140d)))))) (q (q (q (q (q (w 0x1b8a503cd1b02b6 0x1b8e0c68a07050e 0x19dc2af86910ff1 0x1d3c3a988e30f36) (w 0x1b8c42a828f0702 0x1b8e0dd8963031a 0x71c113836b1d4d 0x318c3a94a078d72)) (q (w 0xa1c15183811186 0x1bf43224a07940e 0x52c2d288c3087a 0x61c33c85410ac6) (w 0x1d4c46888e30f36 0x20c1c0874b0e9e 0x71c5038855051e 0x63425a84e30dc6))) (q (q (w 0x155a2a0c1bb12c6 0x263c0f382850146 0x1b8e1b586b9044e 0x392c37ec25102f5) (w 0x1d2c46881870296 0x215414780830702 0x12d40e3836b0dc6 0x6ec4b186b9031a)) (q (w 0x2c4185830f0282 0x16f474340b1902a 0xd341278376931f 0x55a503c6b9068e) (w 0x31c237cc6d70df2 0x94c1a44c638db6 0x2a2a70bc25d1a37 0x3a9e2718d6d12c6)))) (q (q (q (w 0x3a9c4628b231099 0x258c0c680b1035e 0x3a9e05182828163 0x257a058c0b11139) (w 0x257e1b188af0caa 0x21527acc6e71815 0x7241348f5d8506 0x20527b1c28700fa)) (q (w 0x249c2a64f658106 0x32f665e8712924f 0x21544288f67851e 0x2152428c1c7044e) (w 0x114475c4b339666 0xe027b4c55f0ac6 0x6345e74f6b8532 0x21825e7c8610236))) (q (q (w 0x9440e34f6d8236 0x1ae478b834902f6 0x1bf41a44bcf979e 0xc5c0a08bce8dfb) (w 0x2f3e0588963062a 0x1e0a1b2c74706c9 0x1540bd47478e12 0x2f3c18980b09e2f)) (q (w 0x185630a85f68163 0x32d25e7c363107d 0x2c8c4214cb581d6 0x355c42a4f6f92c6) (w 0x3dce03e80951ee3 0x3dba726c2351c99 0x3652058c0b1031a 0x229a7b7c25d04aa))))) (q (q (q (q (w 0xb341bb40b18162 0x3dd6025827286ef 0x27127bbc22f0c29 0x28c1424f79810a) (w 0x3df6271881e9ef7 0x215408d8f651389 0x111440e4f7f90c2 0x2652516ca2d1022)) (q (w 0x20c7b349958d72 0x17042d04f6790aa 0x3e067b1854c8b83 0xd1a7c1c1af0a7d) (w 0x3e1635c816f02d2 0x190c51b4f878a7e 0xa1c0e3822704a6 0x1d2c2b08381087a))) (q (q (w 0xbec39e87350f36 0x20327c4c2b90236 0xd2410b8f8910a2 0x6340dd816f02d2) (w 0x2c44b1851d0d72 0x2c47c18317062a 0x3df2428c0b11f0e 0x1e6c42a855f0106)) (q (w 0xbec03e873d0506 0xe027bec11b1a52 0x21543aa8d8b18ba 0x262c2af8f610f3e) (w 0x12d40d78f7d101a 0x2c44b1851d031a 0x82c6a182b913ba 0x2144171831b0426)))) (q (q (q (w 0x2c47c380b10a7e 0x3d9a428c3130637 0x12d440f81c70dc6 0x1e62371c217059a) (w 0x138c2a0855f1ade 0x258c28e818d0dc6 0x5bc1a481af059a 0x4fc35c80b102d2)) (q (w 0x14fc18d8851061e 0x2c60588f870162 0x22720b7c28f124d 0x1d2c18f40b18162) (w 0x1afc456431b91ee 0x1b8e22388828a83 0x82c14147998ac6 0x1912493c20510a3))) (q (q (w 0x262e23485c7055a 0x89c4eec2a10501 0x3d8604a818898bb 0x77c1414f67821e) (w 0x77c4284f7d854a 0x21547a388a290a3 0x5a45d982d49f07 0x3d940b74f8782b2)) (q (w 0x5be42a8861102a 0x5ba7c4c315176d 0xdbc0d78349042e 0x391a0b7c18d0d72) (w 0x2c844e28763011e 0x1984358853d07de 0x215435c893f04a6 0x71c430811b1086))))))) (q (q (q (q (q (q (w 0x3e2e35c8349127f 0x3e2a0b7cf8702dd 0xc5c0e3836d176e 0x1374270818d02de) (w 0x34a20b7c0b1062a 0x6340d788611eca 0x1ac25dbc2b910aa 0x34a635c82531e76)) (q (w 0x3cee35c83491d56 0xda40e3898b1f05 0x3cec7c1c34f06da 0x2c40c68bb70376) (w 0x5be44e816f1f12 0x2ecc35882531d51 0x1ae41b78f85068a 0xd1418b893e976f))) (q (q (w 0x137427083150d72 0x29ae5f78a6a927f 0x24fc5f7c36d1d51 0x218a49fc89d062a) (w 0xc5c0e38d290e8e 0xd1c0a58345062a 0x1e0c43047478d72 0x1d1c0c68f829a53)) (q (w 0x5bc5db81bb127e 0x2594189818d0162 0x1d1e0e9898482df 0x5be2aa816f1121) (w 0x205249fc755063d 0x2ede42a89858636 0x1c4437f877908ad 0x1abc3298673077e)))) (q (q (q (w 0x238c28e85210a4a 0x1ffc54588ff0eaa 0x2712388c6b90e26 0xe023bccb0f1ec6) (w 0x3cee3aa891f1f02 0x3e060c681af176d 0xc3c7c1c30b038d 0x1ae41b68e369f0b)) (q (w 0x3e1e1a78edc9c6f 0x210c42a84150e22 0x138c7c081bb015e 0x5bc4d3818d114a) (w 0x1554448889d0162 0x74c1c989068163 0xd144ca823e82df 0x111447f47118d72))) (q (q (w 0x3e060588556932b 0xdb468d4f89896a 0x265c2b04d1b8d72 0x198479b8b9c932f) (w 0x346c1a48be9049a 0x38ca79bc6b906da 0x3e2e35c8e3386da 0xdb468dcd1b1cad)) (q (w 0x204272bc6b9038a 0xc6c40b4f8d8636 0x11146dc86fe9f1f 0x2a2a6dcc6b90522) (w 0x71a50ec8fb143a 0x71c1b686b91a36 0x2ee268dc30f0616 0x1ae470b4f918d72))))) (q (q (q (q (w 0x3e4e79886429c2f 0x15827cac91f030d 0x21546898a2d11ea 0x1d8c24a8b9c91eb) (w 0x10f4221843f1616 0x1584143828b1042 0x1e5c1c0831f06fa 0x23440c344958e96)) (q (w 0x52c47a84951f2f 0x265a24ac8551a26 0x23d642a8a2d1472 0x2dac321840708f5) (w 0x934128817b11ea 0x125470b8349042e 0x344c1b589630d72 0xfcc1c2449590aa))) (q (q (w 0x1dcc27c841d0f1e 0x1f2c38283bb0936 0x13e62238187134a 0x205427c814b0df9) (w 0x155c73484950a3a 0xdac33789630d72 0x4dc7c788551a26 0x21547c480b1031a)) (q (w 0x5060dd814112c6 0x10f444b8e171f25 0x61c2b08c970296 0x1d2c3a988d10f36) (w 0x210429380951522 0x12560e288811136 0x13e642583631185 0x32437ec05902b9)))) (q (q (q (w 0x190c129825f194a 0xd3c143843d09f2 0xdf437f83810ac2 0x3e5c35c874b0f2e) (w 0x3dca3c7c0950296 0xa1c5f047cb8d72 0x1bfc1c0856109f2 0x265e3a5879706fa)) (q (w 0x255664b89550dfd 0x3bc005822d00c9 0xf641c784d5005e 0x30405e841d083e) (w 0x365432181f1087a 0x228c70b81c10556 0x1f2c4cb877112aa 0x39a43c78a071c2e))) (q (q (w 0x7140c68855092a 0x6bc44e89631ada 0x51409f81430282 0x1eea05ecf890162) (w 0x2f475540c18da2 0x5061d984d4817b 0x1e7c1a4891f1811 0x28b447a8561042e)) (q (w 0x6344c241f18d72 0x10fc3ac449592c6 0x15840a6814f022e 0x23443cd81870312) (w 0x1d2c3a984eb09e2 0x2a442938abf029b 0x226c44c8841012a 0x2a423b8c88110be)))))) (q (q (q (q (q (w 0x22944218abf029a 0x2c8c41d414d812a 0x35b473488a7029a 0x257a0a6c9630ee2) (w 0x53445888451ada 0x63405e8495035e 0x2f642a8f890162 0x536223893f18b1)) (q (w 0xeec3c64495901a 0x107c2b183f30936 0x24fc3bb879f083a 0x2dbc7354771888e) (w 0x206477981c70b7a 0xb6c17c81c903a6 0xa24145836505b2 0x1cfc1c0837d050e))) (q (q (w 0x12540a687130eaa 0x59434683230d72 0x21541b781f106de 0x21542ab8f8d1a26) (w 0x126c1dd879083e3 0x107420f856307e6 0x111c49f87770f3e 0x3e340f888150d1a)) (q (w 0x6340dd8d1302ca 0x259405e80b110aa 0x107e18b8c2883e3 0x14dc79b89e316d5) (w 0x22b420f86b102d2 0x1ae418a8f8f0d9a 0x6ec1b78855031a 0x1d2a20fc0bd03e2)))) (q (q (q (w 0x269c18f84958dd6 0xa3c0dd836f083e 0x7c44428817010e 0x2154058818d0d72) (w 0x11bc29e41f1817a 0xaac330841f8c86 0x1ae47c58be90c32 0x14f46dc88a28a7b)) (q (w 0x39a45f7853d9d56 0x6bc0c68557062a 0xe022b1c89d0d9e 0x3bd224ac6b9092a) (w 0x15842af8e47087e 0x23443cd81871576 0x1d8a375c74b0ea6 0x107a290c5250a42))) (q (q (w 0x2fa430c8f8b095a 0x11bc50a441f8d72 0x182c74d86b11ca6 0xaac20f47778d72) (w 0xd24652815c883f 0xdf23c6c6b9047e 0x1b4437586d906b6 0x110c2788e208f1f)) (q (w 0x1b7428e85210d5e 0x1e3402086b90f1e 0xae44c08111022e 0xa2414587770e22) (w 0x210c4528495050e 0x218420f8855012a 0x269c42a8db91146 0x22743bbc9a71f0e))))) (q (q (q (q (w 0x6bc2b185571cd2 0x63442a80bd03e2 0x2f618980b18162 0x7c604a834f0929) (w 0x1bac475801504e1 0x7c41bf894f0e96 0x1b742904495812a 0x2aec06a814f002a)) (q (w 0x23ac3cd818704e2 0x253c3a5875311a2 0x53e04a81f106fe 0x2f44d3818d176d) (w 0x210c59188a683e3 0x1bae1b187f08ac7 0x3e123c6c9a70ac5 0xdb47c2478f883e))) (q (q (w 0x125414888a30f1e 0x3e2c7c244959086 0x210c0a782911146 0x229444e84950a3a) (w 0x6343c68e6910aa 0x2c47c080bd134e 0x2242058c1f1035e 0x25940c680bd9efe)) (q (w 0x46c0a88b20829f 0x1b3c43988611086 0x6bc0f8c891113a 0x53e058818d029e) (w 0x125668c8d211641 0x20523c6c0b110e5 0xc4c0a7478f851e 0x1f2e1ab88a6829f)))) (q (q (q (w 0x229c63284e31ed1 0x1e6c0c388a5102a 0x4643a5875311a2 0xa3c3e5894f06fe) (w 0x158a3e5c8151eca 0x21060c687cb035e 0x138c35c834f1439 0x217e3c787f9114a)) (q (w 0x310247acb1b1085 0x190c30588a10436 0x332c451835502a2 0x23d414882871086) (w 0x1e34420885f035e 0x53c4488855031a 0x32f20a7c557113a 0x1e367ac81870652))) (q (q (w 0x3e320a7c965029d 0x229a420c6cf0aaa 0x253e14788f59696 0x19bc36787710299) (w 0x12d44208815026e 0x53642a85551a26 0x23c41fe84eb0f21 0xff60598abb0ac2)) (q (w 0x1c1446886ed0f2e 0xff2382c4470d9e 0x111c36786ef0f36 0x1bbe194826e87fb) (w 0xff43a9872706fe 0x253c3468705030e 0x205414786cf114a 0x634439814d1cd2)))))))) (q (q (q (q (q (q (q (w 0x2c442a85551a26 0x22740a781bb02ca 0x6ee04a8e68829b 0x21cc0dd8f591cdd) (w 0x53c0588855031a 0x2c644e814d035e 0xc6a0a6cf6d1121 0x215440a819f0d9e)) (q (w 0x6ee39f8e8a829f 0x71a1fec6cf0e26 0x256c7454705862a 0x1c4c79d83fc8ee3) (w 0x2244430819f0d9e 0x1c4c3bc8c4287fb 0x24923bcc19f0d9e 0x1b3c2b148418d72))) (q (q (w 0x8b41a44563833e 0x2740f68d4491e3 0x2f32492c031024a 0x332c066494f8d72) (w 0x25a40188381050e 0x1d5448f818700fa 0x52c0cf86cf0e26 0x1c40bc49558646)) (q (w 0x392c116800a92bf 0x3324b1c6b90382 0xc404e802f0852 0x10a44b181c68853) (w 0xd1c16983010606 0x3b741c0834f050e 0x1ae43898755061e 0x25544a7819f0d9e)))) (q (q (q (w 0x14711442990aa 0xdf437f84f8929f 0x1d5437f88a289f3 0x71c1b6841f0e26) (w 0x21542b1830f0616 0xff4214819f0d9e 0x17ca0a7c0b1029e 0x38e473243fd845e)) (q (w 0x53c2ab4429838e 0x1ae41b588f0829f 0x1bfe5858eb88ac7 0x58a478c4150aad) (w 0x3dfa4aac005000e 0x2c824b1c19f0d9e 0x67c367814b029a 0x26161438b0e9303))) (q (q (w 0x19400549978196 0x5e407f853b0802 0xc4126825502e6 0x328403880c70196) (w 0x281e1a789ac8a77 0x1b3c29d80f502e6 0x5d229dc071033e 0x3fc1c64a159e7e)) (q (w 0x10f4231845d142a 0x1c40cf86cf0a76 0x285654181c68a77 0x2c44b1853b1d51) (w 0x3b7229dc3151122 0x14ec437888f06ae 0x14ee0a786cf1302 0x1b3c0b18099132d))))) (q (q (q (q (w 0x14446d34963833e 0x3d464c85390a6e 0x2d0a4c0c07106e6 0x117413085370c26) (w 0x1ae44b1898508c6 0x1c41b9819f0d9e 0x2f44c0816300be 0x25544c1819f0d9e)) (q (w 0x11741558ef288bb 0x1ae418a8ea906e6 0x11760cf86cf017a 0x118c01b8985019d) (w 0xdcc03881790a6e 0x1174755819f0d9e 0x2f6367819f017a 0x155a22ec37312bd))) (q (q (w 0x53c058853b017a 0x1872058c31311e2 0x2f61b986b90a72 0x14e607e837102ed) (w 0x53c058819f03e1 0x1b3c58740b18626 0x67c47a41f1833e 0x16943ef8c7a8a77)) (q (w 0x229c4518e8711ee 0xa1c14884e30d9e 0x21cc3e588a50a76 0x22f229dc19f0d9e) (w 0x1d541c047cb90b2 0x23c647b89ea90b3 0xa444518e870b4a 0x1b3c42f81f1050e)))) (q (q (q (w 0x2294271819f10aa 0x2c444888550a76 0x1b3c3c640b1829e 0x2c42ab414f833e) (w 0x21020f8ce690163 0x1d5439481870296 0x1b3c60587130dce 0x1e3604a853b833e)) (q (w 0xee41cd484190aa 0x9cc210841d03a6 0x1be43b38217009a 0xd3c1b18b0b0692) (w 0x52c19184b50d72 0x45c0c38edd0737 0x1b9c3ba87290222 0x1b3c6058713138a))) (q (q (w 0x107242fc095033e 0x74c026889f1796 0x85c0b282730df2 0xc8c35c83490a7a) (w 0x3afa29ec14b10c2 0x229c0c3853d062e 0x1dd43948111022e 0x1c4c4e2885f0dce)) (q (w 0x218445188151816 0x254058819f0d9e 0xa3c148828710aa 0x21540f888410516) (w 0x107a0f8c8a50626 0x2d6220fc6b91de6 0x1be444f80411af2 0x1ddc139816503a6)))))) (q (q (q (q (q (w 0xd244538217083e 0x1ca40c3814b0736 0x44408b86e70eea 0x1de46058713069e) (w 0x67c36786b91dba 0x218442a80950646 0xa44451828f102a 0x39a43c682870516)) (q (w 0x2c40f8866f10aa 0x107e39282728737 0x1bcc453835d0e1d 0x9cc00a811f1a36) (w 0x52c06a8349042e 0xa2c3738729030e 0x302c3898d190512 0x1b3c09b86b90a76))) (q (q (w 0xd3c17b8095033e 0x3c9c42a84b50cde 0x2c40f88e690736 0x61c1948f40823f) (w 0x302c0a786e718d2 0xd4404a819f0d9e 0x21544398f271cd2 0x2c644e80b1023e)) (q (w 0x263a08fc24d038d 0x1b347a3414f855a 0xe6e1f485f683e3 0x323a29dc21315c1) (w 0x1834579453d8d72 0x1b3c27186788de7 0x7e103801e8e1f 0x1c96320825d0ff5)))) (q (q (q (w 0x1dde1ba825b02e9 0x35323bcc2c519cd 0x2cdc2db478d8392 0x120e24187589083) (w 0xf741ed844303aa 0x34545cd8907097e 0x1dcc1c984e31d12 0x217e3ff87890d6e)) (q (w 0x2c0a47ac9fb04e1 0x83c08f495f8c2e 0x26060e98da492c7 0x22cc45d8e431179) (w 0x21ec721887c930b 0xa40a4498f90ee 0x27ae08d885c932f 0x27ee36586c11185))) (q (q (w 0x287643d821b1175 0x39ba570c09504dd 0x16842c347098e12 0x16940e485a095e7) (w 0x24ce49988a09637 0x20b2591c11b1705 0x13d44464b37821e 0x11144514b439052)) (q (w 0x2dbe071810496b3 0x2e0e41c84f51189 0x2ede0ce8199100d 0x5cc0bc84af0209) (w 0x27143c4892a895f 0x24ae47f843d0ffe 0x1e625e5c60b1c25 0x168a3ccc8151ab6))))) (q (q (q (q (w 0x190a5e6c305099e 0x2f8651e896f0806 0x20525f4cc2509ad 0x1a40644bef8526) (w 0x302e7b281889813 0x230a621c3e70015 0xe9c5f44c599512 0x2fce1f38bf297d3)) (q (w 0xe9c61283a3121d 0x2e5c0168a6c984b 0x2544414c7b9282 0x1343ac4c8f8312) (w 0x2c042518b609943 0xe9c26b4cbd874e 0x339e11c85f89997 0x23c2626cc4d1b11))) (q (q (w 0xe9c48a4d1b8b4e 0x351668d889e9a43 0x2aa26a6c5bd0ff5 0xe9c4b786430806) (w 0x2ac65588cd29af3 0x2a026d3c6530d65 0x25ba6dcc02b099a 0x7ca621cc231886)) (q (w 0x38ec68641f3805a 0x114c5214e139176 0x388e55588429c43 0x390e0f2820f0b39) (w 0x21c2723ca3b1145 0x20b2438c82709ca 0xf3c01f4e6b89ca 0x38aa754c0c50196)))) (q (q (q (w 0x97c7164e2b842a 0xf600d803c9c5b 0x2c2748c25f1d21 0xbdc6f440b18a8a) (w 0x158e0ad85629bd3 0x345272dc6891cb5 0x1b3468b4d158a96 0x3b763448f769a2f)) (q (w 0x2aea744c54b1d11 0x1b146d145478a8e 0x2f2e3428bca9577 0x2df2690c5551a41) (w 0x71471a4b7d8d0e 0x383e24f8e0e9b47 0x3bfa649c1af1925 0x6bc7714e358712))) (q (q (w 0x3bce2a58f669dc7 0x32f277ac19b1d39 0x1b1c4764cbd8aaa 0x15262a4895c91db) (w 0x34624aec5531e35 0x152c0b74d198a9e 0x152e2aa8be882df 0x309259ec54f1679)) (q (w 0x1b1c2a34be98aaa 0x2eee1e58bba8a8f 0x2c3a612c6c9063d 0x1afc48c4b0f8d92) (w 0x3bfe1558f2e9233 0x22d26ccc3891b31 0x297a709c8c11c26 0x20d446088971c76))))))) (q (q (q (q (q (q (w 0x3cbe55d88a29e37 0x8fa79bc253038d 0x2d944394f3b849a 0x3a7674e880e9e7f) (w 0x3d062be8afd0a35 0x3d1e4788a891c19 0x12ae29784ab0af1 0x3d6640a81951059)) (q (w 0x6440c781951011 0x15e42878b86831f 0x15f461a8f408323 0x3d962248d14986b) (w 0x386a53dca7b1869 0xb4c0054c3584ba 0x31667a38c589c37 0x306a7a3c1e91c15))) (q (q (w 0x19544534c1b8006 0x37de6fb89c09ecf 0x3da647b87ef1d65 0x3dce45884e31135) (w 0x19d26e2cdc51bed 0x1f1e3e38f7791c6 0x2cc2707ce0f0921 0x9dc21b4b31871e)) (q (w 0x1f7c6764f7f99ba 0x29441614ced8b4e 0x2ac2161c46d1b22 0x2292558c3a708ca) (w 0x1ac2797c89f1e5e 0x367c13f4f8192e6 0x2d5e5ab83989b3f 0x230444b84e31159)))) (q (q (q (w 0x3e2632b896a9f0f 0x26d27c6c6591219 0x16527c7c38f0392 0x12041c7865119fe) (w 0x356a67fc4d309ae 0x160c67f4f938252 0x3e660ef8dce9f2f 0x236a761c0971d85)) (q (w 0x23dc46b8b8319da 0x94475448d798b2 0x37fc13f48db8502 0x32403381b899db) (w 0x156446b4f9b819a 0xb4c0958a6e91af 0x10dc12c89ce9f3b 0xf9c050828119ba))) (q (q (w 0x3ae45af4f9f846e 0x19541c08985180a 0x1f7c3a584f118ce 0x3e5a4c2c8f70fde) (w 0x22e47b988bf0252 0x136c2ac8b65130a 0x1ffc3d28abd0fa2 0x12045e14985833e)) (q (w 0x2d9409484d31176 0x261445a8e3b1f0e 0x235c2ac8c5909b6 0x1a64291896a930b) (w 0x2d2c5c48357052e 0x13ac6338655131e 0x1fbc3ef874b09e2 0x3bc5cb469991ee))))) (q (q (q (q (w 0xd5c2ad4b898612 0x26d445c88770d32 0x23dc3ff87ef0f4a 0x2e240e484d7071e) (w 0x224409484db09a6 0x261462c88d709c6 0xdb4214455b9146 0x10a234cc6870692)) (q (w 0xd1a214c699045a 0x25442f46999c36 0x2641f3843690bf 0x21541488b0691af) (w 0x134c4484985833e 0x2a583c4db09c6 0x26144514bc381ca 0x8cc5038348930b))) (q (q (w 0x7245cb4a078d0e 0x135c1c7889f136a 0x136c27188911f26 0x1ffc3d280091a8a) (w 0x26142ad8a071a8b 0x160472d8d02940f 0xe3c4da8add0392 0x138c595889109ae)) (q (w 0x1ffc3d28d1b09b6 0x26146a2814b113e 0x281434c4985940e 0x281647b874b0d0e) (w 0x2c1c26b8f8f1711 0x136c27188910256 0x1ffc3d2800b1a36 0x2cae0d78172940f)))) (q (q (q (w 0x156c5028a07113d 0xb4c1a6455b930a 0x2c1c68d4a05846a 0x2c07680e5113e) (w 0x156e0cf855b130a 0x8cc1a4834f1e4d 0xd4c48649858d0e 0x1d2c0d58c6f11e2)) (q (w 0xdc0634a0791ee 0x22942ad88a29a8b 0xd2469283768ab7 0x1a2411c8a13069a) (w 0x34ec10b8cb286ef 0x10a41b783490386 0xedc29044298d0e 0x46408983b50dba))) (q (q (w 0x217c441892b1552 0x1a1c4c28c2710aa 0x39e4453851d087a 0x210c4508abf1516) (w 0x161c020855b06ee 0x148644884e3113e 0x10dc22b83b71649 0x1df40c3807d0106)) (q (w 0x46408986dd0df2 0x18a442f88831256 0x2ddc39086e70082 0x228444f85831516) (w 0x39e421e8abd0f6e 0x1cca22bc89109c6 0x193432585ad01be 0x319c28f86550ce6)))))) (q (q (q (q (q (w 0x115c42a8985114e 0x1f7c3e987b716ee 0x1ffc55e8a8b0e96 0xbdc45088f70b06) (w 0x2244271889f0646 0xd3c7b488a688af 0x17cc5c28a130bf6 0x59422b86890472)) (q (w 0x115e2ad85870a42 0x1faa290c0631801 0x1cce21c8437073a 0x201c03e8b4308d2) (w 0x41c09489c51a32 0x1f4c3d2858319fe 0x228418d84db0ffe 0x28fa3bec99109ea))) (q (q (w 0x34640838cff14e6 0x1cca42fc89f1106 0x217c04c84691322 0x156c1bb88a10b06) (w 0x1f4c3d285870012 0x227c18d88150ffe 0x264214873286ef 0x160c73c885f087a)) (q (w 0x242ad88a10efa 0x1edc3ff87d30f4a 0xddc18d8815157a 0x229a214c457113e) (w 0x284c2fd834f1d66 0x1a2411c85f3170a 0x23dc3f783770852 0x8e62c384570ab6)))) (q (q (q (w 0x229c4218d6d0dd5 0x1dac28f848886ef 0xb2c1a787310fe2 0x2f0415c80df0686) (w 0x1ffc3e983230c9a 0x2d9445044298caa 0x1d2c63384290b06 0xbdc4c288f7114e)) (q (w 0x12d411c88550466 0x2a11cc89f08ae 0x281400544299f3a 0xe2452644578d12) (w 0x1a1c5be860b1446 0x147421e8a89114e 0x22442718a8b1cf2 0x2c169855b0852))) (q (q (w 0x10f455044298472 0x1d2c3ff88e31cf2 0x3cf467f46eb91ee 0x136c2718d5b1122) (w 0x1ffc3d287d30dd6 0x10a422b88a10b06 0x8e611c889f0ab6 0xe32214cd59147d)) (q (w 0xa9c7cc44579396 0x1cce26d8cfe8e63 0x2f2c509824f1b45 0x100c526477d8d0a) (w 0x217e5548433070e 0x24ae1c5845b08ad 0x156c44884e30dd5 0xa9c0ef827e930b))))) (q (q (q (q (w 0x1fc42788f289397 0xd5c5448b4b18ce 0x156a502c8f70e96 0x10541ef4abf8dd6) (w 0x3e4c38384290ed2 0x10455f84eb09e2 0x17842ee83f50016 0x86c2c18abd0f6e)) (q (w 0x2814453877d1142 0x21542ad8587113e 0x30dc526476990e6 0x4ac4a08cff147e) (w 0x1f4c3d288ff087a 0x4ac399855b0ffe 0x160c2ee85fb0ed2 0x229c3be88a10436))) (q (q (w 0x1e943e987b7140a 0x156c42a87ff157a 0x1cce2c38873113e 0x1da647b874b1755) (w 0x33fc4a2892b0a11 0x25165e981290852 0x160c4a28d5b1855 0x1da44538bd31142)) (q (w 0x1d2c3ef87a50fa6 0x227c2ad88f70ffe 0x27dc503882c928b 0x136c545830b16ee) (w 0x272c2c181c719fe 0x354c5e982411142 0x1e943e987b7114e 0x1ffc55e87690fbe)))) (q (q (q (w 0x24439889f11ee 0x261439989450256 0x8e611c88730ab6 0x1cce47b874b142d) (w 0x1da6509824f1795 0x320a34ccc550d31 0x282421942e985d2 0x15644b48376940b)) (q (w 0x25a21bbc2390646 0xddc4c2815f128a 0x2cfa503c2390012 0xddc45388730caa) (w 0x2c1c076800a86ef 0x8e450383771786 0x251443943779322 0x1aca1bbc98506ee))) (q (q (w 0x1b8c40a494586e2 0x3b458386ea8dc7 0x156c11c837701ca 0xdde0de8e768473) (w 0x1bae03080590da5 0x8e24c2c42707d1 0x11a446b4239833e 0x120e243848291af)) (q (w 0x220a503c2391149 0x82c15b454f8a9e 0x940118b96942f 0x2afe0f68cfa947f) (w 0x2c1e0f380a31401 0xa0c142820b1a79 0x1c2488a52964b 0x4b42a78b43999e)))))))))) (q (q (q (q (q (q (w 0x1c53b4b859352 0x1334533843294ef 0x2f0e498854509f6 0x24c42a289730aed) (w 0x30ae1698b7c9803 0x29065208d690f81 0x19cc1c7848115a1 0x1f3c4718add19b6)) (q (w 0x15143f787f5119e 0x2b462d385830d6a 0x1f8e45187e3113d 0x2b4632a8ad116bd) (w 0x1ad434a8f770fe9 0xac40644b5f8b4e 0x320e2808bfe98ab 0x24c44888a671801))) (q (q (w 0x2d062fe8b409967 0x2c4c5c481c91201 0x2a480c4db0b4e 0x245c26c8b138256) (w 0x153c4d48b850a8a 0x233c3ef8a10922f 0x299c48b838f15ba 0x13ec26d854f14a2)) (q (w 0x22842c189011262 0x26a444f86870d0a 0x336c60b88a09203 0x26a42a284810992) (w 0xd5c4074cfb8a9e 0x215267fcc3311d2 0xf8c67f8dbd163a 0x240c2c188a10d12)))) (q (q (q (w 0x1f3c67d8917071e 0x19cc3f487df0eaa 0x15ec453818d0caa 0x13ec5288a671202) (w 0x24c435a854509b6 0x227c2d3854f1352 0xa1c1408a369203 0x1740318b4d122f)) (q (w 0x119c21e85a70d6a 0x15dc44f8579031a 0x4ac00589310a9e 0x228c48084d7170a) (w 0x28de4d48caf0a8a 0x28dc63f880b1699 0x1ad426b812b0016 0x119c21e85a71352))) (q (q (w 0x6345c2854f0aee 0x24c445189010af2 0x28de44f8caf0a8a 0x287c67dc2eb038d) (w 0x31ec5c486b303be 0x34f64d484cf0946 0x71c3338945036d 0x373c14081df0452)) (q (w 0x4a40058bef10aa 0xa1c69e84d30256 0x233c2fd87c30c6a 0xe3c2158add0f46) (w 0x1a144508583146e 0x169c4d486b50d0e 0x299c233843d113e 0x15e45c2854f0aee))))) (q (q (q (q (w 0x24c465788a31202 0x1f1c31747a38a8a 0x237466e85fb128b 0x1a2c1f38f9f0876) (w 0x227c2d38b850d6a 0x24042bb8467087a 0x153c65785451146 0x1e8c45386551262)) (q (w 0x17f44f48cda946f 0x133c53649e98d6a 0x22843448f9f146e 0x1204245800b13d2) (w 0x10f444f85a71352 0x228c480857714ce 0x24c42a78caf0a8a 0x1e8c4538655170a))) (q (q (w 0x28e43e3863493d3 0x1ad43458f9f10aa 0x119c21e889f0b4e 0x1954498854f0aee) (w 0x4ac00587a3114e 0x24044f484d3170a 0x26a465785451146 0x2d945a088a08f8f)) (q (w 0x27a4268838f0f8e 0x15dc21e87a3114e 0x24c435a85451202 0x228c2d389a9195e) (w 0x63c67f47a3913e 0x36f411d80ce8f8f 0x1d5402d8a9b0f8e 0x103c21b87e919ba)))) (q (q (q (w 0x19cc39c8533081a 0x15c42b98a511822 0x1ad42a284db0a0a 0x8ee32a85a71262) (w 0x2b6c5c4827b19b9 0x10dc1c6812b1282 0x151452d84a10922 0x2d7a207c6891262)) (q (w 0x14841f38cdd0bf6 0x103c269812b0016 0x1a2411d86550a8a 0x229c28e8ad11142) (w 0x320c5c287a312e6 0x227c2a788a31262 0x277a2b9ccaf1352 0x1f144c6887306b2))) (q (q (w 0x3e7c42a8a390c6a 0x14bc269812b0016 0x10f42338a670942 0x2284344823b0ae6) (w 0x14744b988a715a2 0x1ad42a285a70f46 0x153c64188a3113e 0x2e1449889a9195e)) (q (w 0xd6665b8cdc8477 0x71c69682310ea2 0x3e7c18888551016 0x199445186b50d16) (w 0x33f40c68467087a 0x12b456b84d10846 0x128c269812b0016 0x320c56a8cb317ba)))))) (q (q (q (q (w 0x8ec45285030a9e 0x26a465785451262 0x56c0324231970a 0x71c0db822d00da) (w 0x10ac00582310622 0x119c09581290846 0x2b5c67e84d309a2 0x2f7425684a30cca)) (q (w 0x22942818ad51966 0x26a42a78c830476 0x1b65c289310a8a 0x140c27d850108ad) (w 0x2ffc600423188ca 0x1b449884650462 0x10343f6423b9352 0x14be42f839d149a))) (q (q (w 0x15ce32180bb11b9 0x34323a8c17b036d 0x1ad415c865513f2 0x9e46fb47a3914e) (w 0x1e8c537830903be 0x100c45084371786 0x2294526860d0c36 0x136c281850114a2)) (q (w 0x1b449884650a8a 0x8ec5c2889f1352 0x71c1558c088f47 0xc340db800b0132) (w 0x134c09581291536 0x254455485430942 0x2a8c2e28c6d0b8e 0x11942a28b851466)))) (q (w 0xc4c0db45439262 0x10dc32180bb0f8b 0x31b42a18bdb15b6 0x15142978aa30b8a) (w 0x254411d89a908ca 0x24c403687a31466 0x477 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(15,126455515504777),(30,114910240563337),(54,131956831871071),(82,67103057766500568564629638),(84,113261375783055),(85,117659959230615),(88,123160269013145),(94,1139533315029967005),(96,200662080110598),(143,98967926169768),(152,13577312604388663763017),(153,136903627759817),(160,569517707998579937309006938246),(166,14362787863),(167,1085494517682217105),(175,12483526811),(176,1013426478418354376),(183,38689574294818503111663663),(199,85772108693537),(200,8892344075504718184601),(209,11806492700365230940177),(210,4612122919274195320861),(213,175928370495513),(221,238050106335270),(223,222104838832168),(236,14462490573459618586630),(248,508958438966288416),(249,1035937327380496551),(262,594274089419844137426158207116),(280,76473450457220447221768399),(284,5030607101225820640560995740950622),(285,1053968770534924383),(326,13577348635934796931113),(335,33851841631294956146851856),(345,131953275027600),(346,100067639173272),(349,17833685210871661313736710),(353,68010268676080447706546321),(370,1135011021960126620),(372,1139548159443640499),(377,1139543212648267957),(397,576512432504307729),(398,16644489368),(399,1441222252657115153),(409,4722789853673566847002),(428,8620605982891111937036053570519088),(434,37478951172067865624117276),(443,4543804506497413293108400376414352),(450,220457719136328),(461,75566571647576290148827274),(465,1040453574210543817),(466,8191327264457543041159),(510,9224435015574619644077),(519,2799063426060286712612211100047927272076140639),(527,4722789847075960176654),(532,69521425950597084236365958),(554,29017319088589939268976656),(555,76473708761179823500034248),(558,76472675437228434505547921),(575,594278926894230729243063615630),(577,3210107309380807507974),(583,7896161342680993431751),(586,510087516992149416944947429398),(596,1139543212648243404),(597,68010268667061703579771020),(599,465519862336850895076083253388),(611,977399330801049742),(636,96723363809133164656713760),(644,119311441690777),(648,136903761952921),(652,1135044010866090200),(656,999913480378474635),(660,3542193743102168596508),(663,41875712501564385193238004159382945999),(667,139103053611165),(668,76472675473257231524511897),(669,15503999145),(670,8670987650768647307402),(671,138553499295900),(672,1080987064529297504),(675,12987052816778052313120),(676,38689205310393581574504470),(677,74962256293718162583183510),(678,1288077325875019790),(679,1687647),(685,5030631862445897054113182163673182),(689,1004405532851937419),(697,596758433233539810640071352454),(706,1000367381845491118793814278184),(729,37783396483989687744757812),(736,1121523314097201318),(769,37783101309046964621672465),(770,203421664575586),(771,33853944816841031007174696),(778,9224430495480707129514),(782,9335178522163913654445),(790,38690090848694061817856032),(797,130307833077937),(807,1666400589724663858),(820,9224489064268377325748),(822,138554908500148),(844,75564800543959785588080774),(859,28455207006),(872,213856219643910),(873,69521425946094037854437510),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,229255959691314),(881,113259362132049),(882,1116992771535577142),(883,3514655),(884,3547451),(885,69521425946094034700296326),(886,3481873),(887,91276150149420264703877134),(889,1085496716571312273),(891,3514649),(892,2139948428184489377798),(893,3318043),(894,85772310036623),(895,4612122918723365871656),(898,136900741759129),(899,213310893555784),(900,5755960663430689718286),(901,216057524879400),(902,623997044324487282614945054891),(903,1693419987324903511),(904,70730388542092227409985708),(905,28992077918),(906,8228094636420488282251),(907,3186983),(909,3186987),(912,28723642462),(913,2029358046731506597910),(914,9298244509318241558704),(916,3547439),(917,972895730972352647),(918,3186995),(920,1085468127255666827),(921,626473225859272253133644562464),(922,3383607),(923,36271907141053175118094383),(924,1013423729370775712),(927,3547447),(928,2629947),(930,13208332681418425950255),(931,38689426680315922522431502),(932,136355079839911),(936,544750442739634438176733528204),(938,3547457),(939,576512433041326102),(940,3099395317538511470598),(941,3187015),(942,218258695880776),(943,3219787),(944,222656742391880),(945,224306009833544),(946,3318091),(948,76473450479738993235148974),(949,3318099),(950,175930249535536),(952,231453036568614),(953,3481935),(954,3514703),(955,5111711970866114490478215791067284),(956,94912114091322507063074863),(957,123709622419609),(958,76473708761182573218447534),(959,3187027),(961,1288077325875019802),(963,3383639),(964,3449175),(965,3514711),(966,127008760193063),(967,9664077871),(968,4575211411229903487004),(970,549710062648836114465542234251),(972,7140022261010161706786314215211040),(973,3514721),(974,1126029664449683595),(976,222654258888719),(977,1035947225199861855),(978,3449191),(979,3800470670434248212502),(984,7261399777570449922926840881152070),(986,3383659),(987,3416427),(988,3481963),(992,8302003222551797006486),(994,1121496923335000208),(996,1139548161054572605),(997,9150639005139001606187),(999,3383667),(1000,3416435),(1001,3449203),(1004,205060126621702),(1006,576509136654090295),(1009,72544035242168137932275786),(1010,1040449725315760270),(1013,623996742093032377856596467912),(1014,623996742093032377856596476104),(1016,563016480183779388),(1017,4722929496601989464156),(1020,576512433376854048),(1021,9298244509318241452204),(1022,9187577559523492823249),(1023,28186771550),(1024,563016481660272734),(1025,1441222253462421533),(1026,1085489020191482032),(1029,95667176218673),(1042,117659959230487),(1056,297139463225581012236298698758),(1064,100617059377294),(1068,238052857741344),(1071,614091105900292574227858055366),(1080,7896044216647773003834),(1123,100949475365906288218857546),(1124,14832836817),(1125,999912930287362190),(1126,999917878962176071),(1127,3383655),(1128,3383583),(1129,2629919),(1130,9150621011627119288416),(1131,8892389111500119351435),(1132,563001633689305117),(1133,3570137421548684402711922130141318),(1135,8670969627573977735313),(1136,157788508913696),(1137,3449209),(1138,3088705),(1139,4722911482203211169824),(1140,1441214009541132305),(1141,3383599),(1142,36574286124868479958515744),(1143,12987084341976047943712),(1144,576527279736995928),(1145,13872496542763753201752),(1146,91282791774511895117348878),(1147,27717009502),(1148,3088695),(1149,576527280542302296),(1150,4722803383716721328160),(1151,4722803383716452892704),(1153,36574286196931022469922886),(1154,3481959),(1155,4722848424660931493926),(1156,100617260703894),(1157,1035907085977903119),(1158,36573880323514957748928556),(1159,9150666051479267770566),(1160,9335174029561080512725),(1161,1040449725315334286),(1162,8191331766408306016398),(1163,1080957378722119729),(1164,4612194984015461744688),(1165,38690090848697360352673840),(1166,116562259992721),(1167,3547423),(1168,1058448728514674830),(1169,11142297321521979711530),(1170,8523328107792261324935),(1171,11745435790),(1172,1080949679992578107),(1173,76473708761179823164465352),(1174,10469482555),(1175,1441237651255943200),(1176,1835103),(1177,11142887295272188502030),(1178,15033565217),(1179,226507985649696),(1180,113812808974422),(1181,8302034746099316695182),(1182,1053937981860438171),(1183,1950129010549981201),(1185,109962371203209),(1186,38690090862213657732644944),(1187,1139543212648366288),(1188,132502963167313),(1189,1044962122311065775),(1190,9335178533710799323338),(1191,10470252679),(1192,1085491219751624864),(1193,1139513522008596634),(1194,12483518599),(1195,8892344075504450085024),(1196,123155503915032),(1197,3449143),(1198,9187491980133442781341),(1199,9335174030110903369933),(1200,123157785616442),(1201,128105185681579),(1202,1835137),(1203,102814874558598),(1204,86322065752122),(1205,3099395317540793450536),(1206,1139534415280070816),(1207,1040449725382910154),(1208,1139534414675706009),(1209,139103322218696),(1210,1040432131049119914),(1211,29319919527920163138961440),(1212,3481903),(1213,544999332492312608),(1214,2629943),(1215,28413003779752411122581526),(1216,13208350699117684908079),(1217,963870386218524806),(1218,941364485930737802),(1219,1040432131183337622),(1220,1396148323769171990),(1221,1121528812259319953),(1222,3416445),(1223,931005871798895159291025457210),(1224,16980361403),(1225,16779059415),(1226,38689795628729638756933664),(1227,65288156192370657376403591),(1228,842269349062525062),(1229,1058448728581857446),(1230,1414163272303042586),(1231,16779059407),(1232,1139543211977187537),(1233,2744607),(1234,2951834874649145196561),(1235,16644833409),(1236,1753183),(1237,1040432130981970062),(1238,70375052902432),(1239,138548934582331),(1240,1035930179346415677),(1241,8892344067255361183910),(1242,13208413754460270542886),(1243,4722789847625044770830),(1244,1053965465020031072),(1245,842269899086766219),(1246,932347939015483531),(1247,8191327264458348347539),(1248,9150670557827942449320),(1249,1035913683047768091),(1250,576512431497592846),(1251,132505715417264),(1252,3481969),(1253,1085468127255675049),(1254,1126029113016426669),(1255,1135039063399211180),(1256,1080987070167130256),(1257,8523395675534191083655),(1258,70730351734181270345859210),(1259,6494024117452704669832),(1260,9298244509314483323049),(1261,136351657074856),(1262,788225053955334286),(1263,1711436585998450748),(1264,170980635459634),(1265,97318457409680),(1266,126447528566823),(1267,126456051392551),(1269,927841584635559959),(1270,137451504312474),(1271,4722636731286236168218),(1272,14228807835),(1273,1918659564040838266886),(1274,32340684347767820887670790),(1275,1693423836756377685),(1277,138554572284001),(1278,11142315338119445266446),(1279,8191291231260732743815),(1280,8633913992245169733770),(1281,170428262178838),(1282,8892330559207405863110),(1283,614087780911355058662230728798),(1284,132505379938511),(1285,3800470670434248310822),(1286,1126029114626760843),(1287,1126029114626662539),(1288,13872496541113814605912),(1289,1139543212648317098),(1290,1121530462130831532),(1291,131953275011216),(1292,9335178530960275210428),(1293,136355885293748),(1294,8855491099955487432747),(1295,103915594293390),(1296,96218677321870),(1297,9335178537559157080276),(1298,75264524642109965081100456),(1299,8892330556458223648903),(1300,38689574254271261716135983),(1301,1085497268072218825),(1302,1080977169931051089),(1303,13208918154320001294415),(1304,1135020363916157006),(1305,1085491220020134095),(1306,911176765543606636347134902352),(1308,131951059410991),(1309,14020088508102268911676),(1310,8634116676221453066444),(1311,837770145803919495),(1312,8302003220902327795859),(1313,13577366650333239574576),(1314,999917328870465671),(1315,8191349782456284315798),(1316,8191349782456284356758),(1317,1080963428250878096),(1318,9150670557827942711496),(1319,134704738697416),(1320,123709622509772),(1321,968389382498336903),(1322,136904298930380),(1323,100616455241779),(1324,16644415640),(1325,121510196502728),(1326,1135044010866049236),(1327,13872528070710125060121),(1328,3837386676579804241942),(1329,14832787602),(1330,9187577558973267247304),(1331,123709286916303),(1332,1914056233065988110),(1333,71335294344907842708373691),(1335,8486326530506415587462),(1336,132506252378321),(1337,14564352146),(1338,1130521717258764434),(1339,999917324843737223),(1340,1013431976446238880),(1341,5030617005654268494683872586629272),(1342,1013431976714641568),(1343,954875282531164297),(1344,977398780709625990),(1345,136905573990569),(1346,819734300642893839),(1347,1288077324331466777),(1348,68727597678680),(1349,4722803383716721393696),(1350,127007620407462),(1351,9187491980683735875734),(1352,175930249314333),(1353,72543851211628798608523421),(1354,1135037413930541228),(1355,13356005721448725102666),(1356,109412682498185),(1358,1121528813870252208),(1359,132505110650929),(1360,113650834045464184061886496),(1361,9298244509318241820880),(1362,8523206506205483950226),(1363,1126034609567867050),(1364,8634076139976448901318),(1365,10551960980964577091606),(1366,515043509127709532471063355532),(1367,1040449725517127830),(1368,4888632711090813260835337293643920),(1369,999913480378343563),(1370,9335178530411660304589),(1371,12322934001327489499150),(1372,1085494518957400233),(1373,13577348635934797389872),(1374,27918336094),(1375,1053969320290738311),(1376,4722789854223926747162),(1377,13577744960948678787176),(1378,999917878962176135),(1379,999913480378728583),(1380,8191286724910715617415),(1381,1085491219147604103),(1382,1950088878576943126),(1383,69521425955105635693084872),(1384,532352000289197506794722418780),(1385,69521425946094587946287304),(1386,75264635363109005894017224),(1387,1121520017039089872),(1388,9298244509318241714380),(1389,1067476821644869837),(1390,13208413754460270772294),(1391,8523413676186859257991),(1392,1360130521396797482),(1393,136904701657257),(1394,127008761110697),(1395,8560329705974331457736),(1396,1040455772629557383),(1397,1121530463808970968),(1398,972895731106103367),(1399,71032878404550149388493005),(1400,71032878418060948539039944),(1401,127558584156326),(1402,891425031574052344718489616454),(1403,75264118786712700272099528),(1404,170430141227058),(1405,9224435015574619799756),(1406,1013431976244936864),(1407,851278747542053002),(1408,1040450275608510671),(1409,1121528814205984976),(1410,1288072926284955665),(1411,70729798237272470224715911),(1412,76473782561672416254984396),(1413,224858516987944),(1414,9150666051479267770439),(1415,66526762106912),(1416,8302025743848535466129),(1417,968374535333167238),(1418,8892344075504718160017),(1419,1013431975707648145),(1420,1053937981860438159),(1421,127006881423399),(1422,4464621029226359152672),(1423,118209782145162),(1424,576512431497625622),(1425,170436315504695),(1426,842272098110193806),(1427,4746653366775841286068112920764616),(1428,579425459811504063240736440520),(1429,56825306493165181198278796),(1430,9335178535359059812509),(1431,76171551088751611135893706),(1432,999917878961037335),(1433,792727003308638254),(1434,170427993702425),(1435,10201260055),(1436,76473782548158868056817868),(1437,33853797224871843798024232),(1438,576504185160417297),(1439,4612231017759880208416),(1441,118211392749703),(1442,76473782584188214428926152),(1443,75264524642109967228846280),(1444,999917878961135639),(1445,563001634427633696),(1446,4722875446807511826464),(1447,13208350699117685170255),(1448,544757697290793403921059741836),(1449,9224435015574619922637),(1450,6775131975356348764950071230414920),(1451,25994783138088232987738118),(1452,131947905556559),(1453,37480832969660159670714408),(1454,9335178537559157080281),(1456,999917878962192582),(1457,1085494518957547718),(1458,15772401851),(1459,1121523315976626377),(1460,132506990485703),(1461,132506990485680),(1462,175933739761696),(1463,954862089062776981),(1464,12322848430735546228806),(1465,827043686533885356516693344326),(1466,62871706699349633019265160),(1467,1630361895557636173),(1468,198465338834984),(1469,127008761258150),(1470,76473192009122789901680778),(1471,9224214310052061986962),(1472,1139543212648243401),(1473,9298275989428407902297),(1474,12282028127),(1475,8892344075504718610592),(1476,950361788238839958),(1477,76171182131347189529133243),(1478,1085491220020125856),(1479,122060220801225),(1480,9298244509318174744777),(1481,9335137998013806002377),(1482,123154966257689),(1483,837770147146154130),(1484,8523233532199885226119),(1485,188022327394323),(1486,9187564032779745624237),(1487,136903762043084),(1488,1121523315976560841),(1489,8560329705974532849870),(1490,9298280541963484373208),(1491,1135044011470029001),(1492,8892389116998885998797),(1493,1441222257891827744),(1494,1441220604195110944),(1495,1139539913106481325),(1496,9335178535359059812533),(1497,1139547609687875765),(1498,4219246331805963177450369021198472),(1499,83572548182049),(1500,9224218816401273946282),(1501,138555176919241),(1502,846851936088311591789258203212),(1503,18438258805648117498970122),(1504,576524530555273298),(1506,842273746773524627),(1507,1612416766616059942),(1508,108208048433055081739894822),(1509,76473450479738993033724076),(1510,8523413693781260034199),(1511,927827293534535741),(1512,1139539913106366621),(1513,16980467934),(1514,136905372827817),(1515,1139547611097555113),(1516,1139547611365474472),(1518,76171514195260714266558664),(1519,1013428677844304070),(1520,72846414748457629229113520),(1521,8892393620597372199057),(1522,9335178535360200933549),(1523,53199119357155448965939336),(1524,9150666051479267893455),(1525,1044962122311327951),(1526,69521425959608685430431946),(1528,1612347497450889286),(1529,8670969627573507727499),(1530,9187564044322335940742),(1531,1085496716772614289),(1532,9224218816399394660499),(1533,9335169523212338495688),(1534,1139544862318485724),(1535,118761685901513),(1537,1008927826257715356),(1538,224857711607857),(1539,13208413748962376736809),(1541,10552186180188405760022),(1542,1612398074985767010),(1543,819750800968704143),(1544,121510599155912),(1545,9298244509318241714379),(1546,9187564043225576104141),(1547,8670969628123868012742),(1548,11806479189566281744401),(1549,17531416866987303042629638),(1550,13355924648406880313355),(1551,1044962121035997319),(1552,8523373161384344993938),(1553,1040450275608486035),(1554,1441218404366417937),(1555,9335178537559492624589),(1556,1139543212782157992),(1557,626468388938756412872705859722),(1558,100067437764751),(1559,130306356682952),(1560,626472622134709627167821955244),(1561,563016479780864032),(1562,623997346519062210572633743530),(1563,9335137990867584409801),(1564,134705007132872),(1565,76473782584192613549408465),(1566,9335174021314206367904),(1567,9335174027911947329752),(1568,4722789854223926640666),(1569,71032915271017248799187078),(1570,8892375600151817486536),(1571,1121520016837714127),(1572,9187582063123053093072),(1573,626473226929692370600772370637),(1574,76473782561672416254722225),(1575,116008611299462),(1576,116009685147786),(1577,8191327264457945694343),(1578,4868293340527363209823885051658376),(1579,9298280541963685331113),(1580,623996742056120819229735501912),(1581,9224430485583491883162),(1582,842269349196734606),(1583,96768767647759),(1584,968387729405624455),(1585,1918682085887265816582),(1586,224854087524358),(1587,1441220608355901472),(1588,213308745850927),(1589,123709890822301),(1590,8302034751047790559389),(1591,1441222253462593568),(1592,222104838873135),(1593,1126002723327918234),(1594,792729752825897095),(1595,1085463728873414798),(1596,1058449279075868826),(1597,69521020050158875686846614),(1598,1085463729074946190),(1599,8191286724913870004363),(1600,8486322025257252274310),(1601,123709488226505),(1602,896312544523829383),(1603,9187564045425740357849),(1604,1085463728604979342),(1605,1044962122311000233),(1606,75566534713555746016280714),(1607,10552465403365302730774),(1608,8302034753246746378385),(1609,1013423726149181585),(1610,8117409665079062012051),(1611,12987016787981905813536),(1612,8117414157133615882380),(1613,70427603630808318149271692),(1614,1049465169229701254),(1615,932325396946477190),(1616,25390246454815972804149254),(1617,1040428282691272873),(1618,1126003273486385299),(1619,1085497266528559277),(1620,544755278406032920444406988938),(1621,128658364219558),(1622,968388282986668167),(1623,2048095),(1624,8892330556458291241158),(1625,626472924366146531821111279711),(1626,134702389682331),(1628,8191327264457341853834),(1629,9150670557827942441133),(1630,1103508916796055759),(1631,8265082710607321956496),(1632,98416425255046),(1633,9224214310052397531275),(1634,1085495065357689003),(1635,8523413684433464967302),(1636,132505178595344),(1637,8523395679932774998166),(1638,170428262178854),(1639,968391031765778567),(1640,8265082711149895884847),(1641,1040455773166624934),(1642,69823804979453883109982342),(1643,31131758528153741401669642),(1644,16980467807),(1647,4722789847626051567654),(1648,124808462950539),(1649,563001634427650090),(1650,1049460773398061206),(1651,9224430507025579335819),(1652,9187577545776375971992),(1653,127008760782983),(1654,1022413884181815462),(1655,8486511180284925698087),(1656,76171219020329538498928782),(1657,1121528813870399654),(1658,747785909949320968928634470447),(1659,1013431426220679325),(1660,8302034751048059052192),(1661,12684984488),(1664,128657693171850),(1665,15704318051),(1666,1049465171377447046),(1667,71333560143779537324466315),(1668,1035947225669755014),(1669,139103993340111),(1670,1666395640982986802),(1671,1121528814205796553),(1672,1126029114627170474),(1673,113259361722383),(1674,12322888959833724805134),(1675,1657386792259280913),(1676,576504186167099414),(1677,4722911480553876996184),(1678,544750442702745451429784289418),(1679,10201341985),(1680,8523373161384681005198),(1681,1080966175620202523),(1682,9224457533572756381866),(1683,4685796232026425186603036470329518),(1684,1288129554824822810),(1685,13577366650333306880080),(1686,175929444130848),(1687,1080994218401956011),(1688,164378196393990),(1689,9224218816401273733266),(1690,56826413423925238221193362),(1691,9224218816400871252138),(1692,9224218816400871252141),(1693,9335169523759611076788),(1695,4381495701185263034733794614706310),(1696,1126002723126616218),(1697,16644464807),(1698,62871558931738411075223692),(1699,8523413693231168536710),(1700,137451504312490),(1701,11745444009),(1702,76171219020334484220641449),(1703,76473782304935348033396906),(1704,6862977020473640075402),(1705,9335169526511208620205),(1706,1139539913509036205),(1707,9224214306203972616334),(1709,136349643186265),(1710,1085495068646342832),(1711,6863013050369096958087),(1712,1130531065322496166),(1713,1139543212648366256),(1714,968374537145409671),(1715,8670987641421523443850),(1717,9187577554024525258919),(1718,138553498763357),(1719,1134986279055695888),(1720,75564763627951990429139090),(1721,56826413423925238221193367),(1722,1035927977034801206),(1723,435806883542358030672054009992),(1724,596757829619396427690647609520),(1725,8191196638075767971982),(1726,9224214307853374431371),(1727,9335178504020361101482),(1728,96768768680078),(1729,995390085313699978),(1730,9224430507025579335855),(1731,1126002722925281450),(1732,76473782561672416254722220),(1733,623994626140594960057253593254),(1734,1040455770549117063),(1735,6494042137350181625991),(1736,123709286916241),(1737,96768768532615),(1738,1121528814205984944),(1739,9224457533572756398253),(1740,1008923428546789520),(1741,130303873360038),(1742,13577348635934797389871),(1743,8633913992795529773222),(1744,128655344132265),(1745,9335178537559492362413),(1746,1612347497450889254),(1747,1139540462862303349),(1748,1139547610761617589),(1749,8892344075504718643412),(1750,1139547610761887925),(1751,132505379938449),(1752,569519521424225368697598492872),(1753,16108036313),(1754,492749472607348385689250130003689879191592),(1755,1121523315976298665),(1756,119310837670039),(1757,1121524415823773900),(1758,1013423729169260689),(1759,5091464235976343886985853390094470),(1760,9335151509361906786461),(1761,1117024664621293736),(1762,623996742093032377855321178280),(1763,1117015867252736089),(1764,15200693639618629533776),(1765,1080981022584717456),(1766,70428415494743934782554318),(1767,96768768655499),(1768,16443400338),(1769,626471413208890032881357258924),(1770,4807475826508591366795195292188810),(1771,5132068666241372136679530912972944),(1772,8892344075503443116185),(1773,1085491219280551951),(1774,128104850071694),(1775,8634076139426289926282),(1776,128106460790951),(1777,103371643502711450154688534),(1778,8302034750498034778272),(1779,927841582420713487),(1780,83568722632727),(1781,1139545409590984885),(1782,14832787611),(1783,1121528814205788361),(1784,1085496714558021774),(1785,8744810635517526139046),(1786,130305752514731),(1787,623996742093032377854448730280),(1788,96768768458791),(1789,114912791191690),(1790,9298244509314483322985),(1791,124806315221163),(1792,9298194954321929101383),(1793,8523413690482456576143),(1794,74962293209700666021634215),(1795,569519521350402341061121892486),(1796,1914088672484712518),(1797,9150666051479267508390),(1798,9298276032309361516649),(1799,72543851211626049359200400),(1800,1612380483001057383),(1801,916151800548483178192161341490),(1802,138554170392762),(1803,1067475719784079514),(1804,8265069165717538734161),(1805,842273747645841542),(1806,9150639029324163661929),(1807,1135024761962668118),(1808,111225787599529899735777297),(1809,10552240223384739512342),(1810,85772310077578),(1811,7600851288121161212048),(1812,1058442681200779430),(1813,128103306305670),(1814,130302598029450),(1815,8892389116999019921579),(1816,129207717519547),(1817,9335178533709792370861),(1818,1121528813467541680),(1819,9335119977016817238189),(1820,842273747646120104),(1822,9224286370945775779996),(1823,13208413754460539248710),(1824,623997044472088255702203302088),(1825,1040455771018895529),(1826,1058449279075877039),(1827,14020606428656486285372),(1828,1841985993033531402),(1829,75564763632450092364177562),(1830,8670811983992216232071),(1831,124806852108455),(1832,34155733450810477590773809),(1833,1139544861982556347),(1834,1062978719843836074),(1835,9335169516612718272666),(1836,851276548451647627),(1838,76171551088751611135533226),(1839,16322417233370934451429382),(1840,136901480054956),(1841,16711606444),(1842,1139513522210095258),(1843,9224218816400804126867),(1844,14967038030),(1845,83569393999959),(1846,10469466139),(1847,10552240223384739512334),(1848,15435915363),(1849,16443080872),(1850,4464548966684787605536),(1851,544755279439118145865691332752),(1852,4464548966684519170080),(1853,70729023428980979902242951),(1854,1504246261309030414),(1855,963872585039691799),(1856,1396172513293557807),(1857,231451157520422),(1858,9150620988537844391975),(1859,1085495067438088337),(1860,12322888959833657655343),(1861,170430141227046),(1862,11806492730052850343968),(1863,175930450870297),(1864,138554573168781),(1865,968358042658816138),(1866,136901345599627),(1867,134705208270977),(1868,123155503644705),(1869,1139543212648169648),(1870,460557220666457442036373258262),(1871,131953275027628),(1872,16644964481),(1873,1013431426757140633),(1874,126454038577185),(1875,932341891634348167),(1876,435805674616520401644369838214),(1877,16711516313),(1878,1067480117562171565),(1879,8744693534779314937998),(1880,1824026575072108616),(1881,14020102025499160444988),(1882,1630397080600928330),(1883,98967926202513),(1884,1837537373954220104),(1885,10847144907794660253719),(1886,74962256293718159898493070),(1887,139100906021032),(1888,8523395675534191108231),(1889,1058442681200550027),(1890,9224430507023834407051),(1891,7342512083313423121744144143638577),(1892,1914089222441812010),(1893,932341891634380939),(1894,8523413693231168536719),(1895,932341339932188806),(1896,824255500577259655),(1897,932345739992227975),(1898,213858971246598),(1899,1085497267669303441),(1900,1085466478122492072),(1901,132503232192687),(1902,1058458625931436205),(1903,1013428677307007121),(1904,8302034751044568981649),(1905,1013431972486389905),(1906,1085491219751624797),(1907,96768768655375),(1908,96768768688167),(1909,792729753094307879),(1910,213858702778378),(1911,1013429227197423769),(1912,9335137998015349260457),(1913,10551929466763308433433),(1914,576512432504225809),(1915,1049465169229701263),(1916,8302034753247350784207),(1917,112443752373287389384572978),(1918,162181455118376),(1919,1121528812594897041),(1920,8302025743848803926161),(1921,626472924550591456755938697361),(1922,9187564039927511089312),(1923,1013431976714248337),(1924,1693419988130340967),(1925,4612194976866287083552),(1926,891425031574052344718489354278),(1927,1085489020795486384),(1928,136189122091238943172161781766),(1929,2029376059480614297610),(1930,2176950012070290743302),(1931,66497856824778177679360139),(1932,9187491980683266064544),(1933,931007081019907730490600194160),(1934,9187491980683265704093),(1935,9335174032310597722319),(1936,1013431976714698841),(1937,1085495068646301872),(1938,9335065933273479315616),(1939,794684),(1941,1121528814004240556),(1942,1126029113016328365),(1943,13577920662914649129008),(1944,132503232192657),(1945,139105000063157),(1946,1666390692912054322),(1947,130304208887976),(1948,9335178533710866120880),(1949,1053939631262097546),(1951,15772401722),(1952,614086269754220192650973413528),(1953,13429788193594314154028),(1954,1085494517279621265),(1955,74962256293718160435437736),(1956,123324084749819051956928562),(1957,1010267275345448851108805279782),(1958,7261399777570449922909246547361830),(1959,234214121812410383),(1960,9187491980684071370912),(1961,75264524615086170910752925),(1962,170436516528166),(1963,10551929466763845304337),(1964,10201727009),(1965,103916399558813),(1966,96768164479022),(1967,136345952133207),(1968,10551960991960700026902),(1969,3288653839),(1970,100949475365900790123339790),(1971,16912425077),(1973,1441222252254461969),(1974,12214525975),(1975,1121528813870096557),(1976,9224214305103185821742),(1977,9298167937122211668057),(1978,11142045110595588571147),(1980,4722789864667475001361),(1981,932341341542989959),(1982,824254950418817166),(1983,4787230567801684267853193982386351),(1984,9335178530961348952252),(1985,100616858042521),(1986,12282331289),(1987,9150666047630171045977),(1988,36574322923768938158719016),(1989,9335137991417541386413),(1990,36574323054390371930439724),(1992,8228094636420958159018),(1994,1950110317845626894),(1997,554660008236408864685138469000),(1998,69521167570066619963170950),(1999,623994324020014200917109104779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2499736,get4 s2499736 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2499736 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a400588d7036d 0x31b420784d30256 0x2544519823b1906 0x15144d48caf0f46) (w 0x1b44988465170a 0x8ee11a82ae80db 0xeca036c06d0a9d 0x308c005440f878e)) (q (w 0x35e405d8ab08a87 0x243c5c68cd303d2 0x29446088c170b12 0x1742a185030a02) (w 0x15144b783a70872 0x26a40368b851262 0x180e30188728f47 0x153a3d1c7a30a9d))) (q (q (w 0x1f1e3d1893108ca 0x18d246bcbcd1601 0x1ca44e482711636 0x1b435a87d70faa) (w 0x2d323eac7a3087a 0x195445286830b4a 0x215451c87d50c96 0x17ac3f28c7f00fa)) (q (w 0x63446b85810b12 0x150c2bc84d70902 0x229c5288b01197a 0x1ad42a283a71146) (w 0x1b43e3843d170a 0x1e8c2a7845908ce 0x151435d89a91262 0x308c5318b008f8f)))) (q (q (q (w 0x1e8c498857100da 0x16223eac54f1352 0x294426b88d717a6 0x11640368545074e) (w 0x1f543e387a30a9e 0x190a036c9a91262 0x348451e8403185a 0x21823d1c96f19a6)) (q (w 0x74c5df47c780da 0x165434b85db009e 0x301c2ee82c5057a 0x160c686838f0bf6) (w 0x1e8c44f885f149a 0x233c3da87cf131a 0x140433b87df0fc2 0x151451984db09f6))) (q (q (w 0x26a403689310d6a 0x229432a87c70a9e 0x10ca2edc5891142 0x1f8c48183d9071e) (w 0x228c32a854f0a8a 0x2fa4790889f0b06 0x26a449885450bb6 0x162445088a50a9e)) (q (w 0x227c2d389448bb7 0x11944518be90bfa 0x22842c485db087a 0x153c4d489310d6a) (w 0x29422edc8a50caa 0x183452847d587c6 0x14043ea896f149a 0x1cac2a147e19466))))) (q (q (q (q (w 0x24c44b783e70faa 0x2cfc474880e8fc7 0x23a6143827e91bb 0x1fa43aa868911b9) (w 0x15ec4cf818d11e6 0x21542a288df1262 0x233c52889b503a6 0x23cc21987df071e)) (q (w 0x24c42a284db0faa 0x15dc2a787c71352 0x1f8445187e3113e 0x153c4d489310a8a) (w 0x229c2ed88a50caa 0x26a4528893091bb 0x284405838091bf 0x135c35a80230a86))) (q (q (w 0x26a42a2854f074e 0x169433a480b831a 0xe9c35a8cb90b42 0x151446f89a90a9e) (w 0x1f9440585789203 0x1d543ef890107ce 0x120432587d70f9e 0x15145f48b010b02)) (q (w 0x153c45289a91262 0x37e23ebc8df1146 0x41c26882fd0856 0x299c22c8a410916) (w 0x333a405c9310a8a 0x299c405800b1b26 0x24c423285451f3e 0x18d41438a3910aa)))) (q (q (q (w 0x1fa43f3873f1392 0x1f1c4d486b50cea 0x1f5c44f85a711be 0x176c21e846708b2) (w 0x228c45288a70caa 0x153c49888dd08ca 0xa409f812e8bb7 0xe9c6118cd309ae)) (q (w 0x140c2a7806d0a8a 0x21523ebc9a91262 0x7240e987e7964a 0x1e9c35d868b0f8e) (w 0x1344083838f0856 0x160c25186650f82 0x16243eb889f14ca 0x11645dd87c71142))) (q (q (w 0x15144d4850314ce 0x267a3d3c54f1262 0x4bc01187e50bd6 0x308c3eb84d7027e) (w 0x140c0368545074e 0x17ae2a789a91262 0x1c8c39d821706b1 0x1ad40e98a3905fa)) (q (w 0xd6644f88a30f8e 0x32041158927038d 0x108c036835910aa 0x134456281070856) (w 0x299425186650f82 0x116453387a70bd6 0x15e4519843d08ce 0x176c2818ad71776)))))) (q (q (q (q (q (w 0x153c4d489310a8a 0x16243d18be886b3 0x17ae11889308bb7 0x178410b8b6d04fd) (w 0xe3c42a843307b2 0x164456e81c903a6 0x1f7c3aa88cf0f6a 0x228c50885a70fd2)) (q (w 0x176c44f85830bd6 0x15ec26d84fb031a 0x1b435a85450aee 0xd643e3854f1352) (w 0x2b5c45288a11262 0x2152219c9a91262 0x7240e987c3146a 0x10ac56e8a0b119e))) (q (q (w 0x10f43e386b5071e 0x24c423288a30b4e 0x278417d45db8a9e 0x135c26881070902) (w 0x1a1c43982c50bb6 0x116452887c70a8a 0x176e2a789311352 0x1f7c46788cd15b9)) (q (w 0x2c2432984a30cea 0x299c35a85450bb6 0x160c1ac845914a2 0x2fa444f85a71142) (w 0x228c45285891352 0x153c498843308ca 0x176c3eb8cb28bb7 0x117c22c8a5112da)))) (q (q (q (w 0x26a42c4843308ca 0x336449883590a9e 0xf942a1435986b2 0x310a219c96f147a) (w 0x100451e45db8e56 0x1514232852f12de 0x153c4d483591262 0x2fa4568889e8a5f)) (q (w 0x22842c4852f1146 0x25cc45388a50a3a 0xd644d4854f1906 0x25bc526452f9262) (w 0x3cfa2f5c401081a 0x1fdc391c73f1406 0x293408385fb0d2a 0x294425085db148e))) (q (q (w 0x151423285eb071a 0x1f1c4d4851d0d6a 0xd644b988a70caa 0x17ae2a788a51262) (w 0x20b43f4873f1669 0x24c426d850511e6 0x193a39dc7c71352 0x1cfc3e782fb1692)) (q (w 0x1cec33a87e90fbe 0x10345358873058a 0x26a435a85450716 0x25cc45386550f8e) (w 0x169c2a7893106b2 0x1fa239dc8a3113e 0x1ad42a286750e46 0x128452381070f8e))))) (q (q (q (q (w 0x161c2d3873b071a 0x19542a287e3113e 0x22941ac8973114e 0x320c29785eb1146) (w 0x1c8e49889a90a9e 0x21cc33a88f91405 0x227c2c38b8b0b4e 0x134458081070846)) (q (w 0x15c453384a11492 0x17ac451872308b2 0x25cc45386550a5e 0x24c435a85451906) (w 0x1f1c2a789a906b2 0xe744b94459914a 0x1f420688f4873b 0x296c2508437071a))) (q (q (w 0x1cfc17e810709a6 0x74c2c887ab0e52 0x1f1c2a783590a8a 0x26a449884590a06) (w 0xaa418a81b68a5f 0x26cc54a8643038e 0x31b41ac89730afa 0x1164281854f0a8a)) (q (w 0x14bc42a89a91262 0x228444f85830b8e 0x25cc28c8c9d0b4a 0x140c395843306b2) (w 0x26a42a784591262 0x3904532452f80da 0xd644b9852f0bd7 0x24c4281872b0866)))) (q (q (q (w 0x10ce4d4854f08b2 0x103421b85730be9 0xe3c530452f8802 0x128426984d1020e) (w 0x1f1c42a852f071a 0x161c44f872b0afa 0x15142a784330bb6 0x116428185190b4a)) (q (w 0x24c41ac89731352 0x10347bf86428a5f 0xaa45da45738802 0x240db8319013e) (w 0x134c09f812f1c56 0x14bc2b9838d0942 0x15f403685190b8e 0x176c636835912e6))) (q (q (w 0x153c219872b0a8a 0x26a449884590a06 0x25cc21985db0bd6 0x26a4281854f06b2) (w 0x153c5ff893108b2 0x26a449884590a06 0x12b45808a6480db 0x119422f8a670942)) (q (w 0x153c22c850300da 0x1b649883591352 0x21a445a81d305f1 0x10ce00283ea86b3) (w 0x1ea22ccc07037d 0x12b606380cd04ae 0x21a21acc35910ad 0x14be42e880d1a2e))))))) (q (q (q (q (q (q (w 0x8ea2a2c5b91745 0x17cc31f820f049a 0x80c62b423b8c86 0x28942dc859d0a9f) (w 0x2b8c33283188ae7 0x8cc64045db95d6 0x17d61e184d08bd7 0x230a35ac06d11ed)) (q (w 0x2282391c6c50d7a 0x37cc321473b9c8e 0x1af435f88c08f47 0x66c0c988088d7f) (w 0x1eae04288148f4f 0x1ed6441806d138a 0x1f065db8b95105d 0x20423e3c19f1109))) (q (q (w 0x210a0d6c885035a 0x65c41147cf8326 0x1f8e03689ac8faf 0x107e03681d3083d) (w 0x20123f4c19f1139 0x10047968805880e 0x1c07381409017 0x20be39188c48283)) (q (w 0x220a3ebc1930fad 0x6d42be485796b2 0x66c40848cd88e6 0x2376364888c919f) (w 0x211246fc6c91149 0x317a479c19f0326 0x3d12198c331050e 0x182c5b548f58552)))) (q (q (q (w 0x24061c789a491ef 0xe92481c3871805 0xa441bd43a5825a 0x21361b1884c924f) (w 0x213a498cbcf111d 0x1afc417484f8326 0x20be36188a68d7f 0x250640c81d31019)) (q (w 0x31d24a2c1c11a99 0x120457649a583d6 0x19c038823e9353 0x17060f085c0935b) (w 0xeb61d681eb0b45 0x34da4d9c563038d 0x27861be8287069e 0x27a625084a7159d))) (q (q (w 0x21a24fccd1304dd 0x22c2505c8b503a6 0x26da2a0c9fb0a82 0x27ee0368085053a) (w 0x22ba4f0c9e10701 0x28645264a11833e 0x27a46d84a358c16 0x28c444649e9959e)) (q (w 0xa1c03e8eea946f 0x1cfc1c0818905fa 0x28f60368755123e 0x29061848d651625) (w 0x7a418482b913dd 0x616036818493df 0x12fa0c4c06d0311 0x1b42af44bf80da))))) (q (q (q (q (w 0x61e03681868abf 0x15820c5c06d0315 0x1b4261456180da 0x131603684c48987) (w 0x1072260c06d0981 0x1b420d441d80da 0x108603684208837 0x26da4e2c06d1389)) (q (w 0x1b446c49b780da 0x291e0368a8a91b3 0x2a224bbc06d12ed 0x1b45554a6180da) (w 0x1d5e036875694d7 0x200247dc06d11f5 0x1b4389480180da 0x1ffe03687fe8e27))) (q (q (w 0x1c82536c06d1579 0x1b435b472180da 0x2a260368b728d6f 0xcca545c06d16a9) (w 0x1b4590433380da 0x2aae0368b709537 0x23fa558c06d1695 0x1b467148ff80da)) (q (w 0x69603681a4957b 0x2f02483c06d120d 0x1b44764ac580da 0x23f603688fc91db) (w 0x39ba3f9c06d0fe5 0x1b43f84ad180da 0x2bb60368b0e8fe3 0x39d2587c06d1cf1)))) (q (q (q (w 0x1b45144b1380da 0x246603689189453 0x1fe258dc06d1e15 0x1b466f47f980da) (w 0x1d1e03687469643 0x3bd259ac06d1881 0x1b47bc4b3f80da 0x2d260368f949683)) (q (w 0x2b020f8c06d03e1 0x1b462c4ac180da 0x2d560368d1a9697 0x378a384c06d0e11) (w 0x1b47114b5980da 0x2dae0368c0a96bf 0x23c23ccc06d0f31 0x1b424a48f180da))) (q (q (w 0x2dc60368c8e892b 0xc6a11cc06d0471 0x1b42ad431b80da 0x265603689948ab7) (w 0x246a316c06d0c59 0x1b44bf491b80da 0x2dce0368e9c92ff 0x1cca5c2c06d1ec1)) (q (w 0x1b4503473380da 0x281e6a481c680db 0x2e366a58b8b8d72 0x2c9a38ace590e29) (w 0x11943218ad30806 0x2e8e6258a54972b 0x21c5dac28110a9 0x1e2c261408780fa)))))) (q (q (q (q (q (w 0x183c7968642976f 0xad615a8646977f 0x36fc56980051a01 0x1a0c2e289729783) (w 0x2f3601281f49787 0x7d46e780a70505 0x10f403e8d14979f 0x11ac31b8afa97b7)) (q (w 0x9fc77b828097df 0x227c68a889097ff 0x20540428f649803 0x302604281889807) (w 0x302e11a8e3d0bf1 0x353a53bc02314ed 0x2cc473e4c238d0e 0x2bac177866c9663))) (q (q (w 0x19e03381749883 0x13ce27684f30ec5 0x13ca621c2ef0631 0x153c6b04c4b98ca) (w 0x35722a7c5b90d12 0xbbc33083190416 0x317e235895e98b3 0x269413f8dff1a8d)) (q (w 0xac1d84c758542 0x68c4698186991f 0x3c3c2be41a382a2 0x26fe09589be993b) (w 0x32be06480710371 0x1f0c2b083fb0c65 0x314a225c44b0f2e 0x39f2629c555025a)))) (q (q (q (w 0x15542694cb3812a 0x33942e741418282 0x5460a88186996f 0x1d6265ec1090db9) (w 0x329a667c49701ba 0x32bc0664cd98c32 0x336e3308aea995f 0x337658182591539)) (q (w 0x332a66fc60f1b29 0x34c0c24ccb8aaa 0x31a069c1090276 0x52c0c5416d82da) (w 0x339648f871299c7 0x26345364cfd8316 0x3a4412e817c99ff 0x1d543894d178c4e))) (q (q (w 0xfe1e9803e9a37 0x15fa1e9c21b0665 0x352e0da8d3d8ef6 0x24824c2c3ff1309) (w 0x25c62e4d4d83ce 0x35667bd8ece9a9f 0x35a616980e50699 0x1c546bcc3011af9)) (q (w 0x275421d47158d72 0x316e3448c5a93ab 0x168a6bece390699 0x119466e4de383d2) (w 0x2b7e0f68ade9bf3 0x388e30588f71f01 0x1904321858717dd 0x2fbe2a986b91b2a))))) (q (q (q (q (w 0x1f9e03e80950fcd 0x38ee2e3820b0c89 0x171c1888c590d05 0x15942b58ba298b3) (w 0x2c425d1c6b918b2 0xe3c6594b119b22 0x198c17586ae98b3 0x1ae47994e418d72)) (q (w 0x95412d80ce9c8f 0x396e36688a29cb3 0x39be71d856b1505 0x22f25d1c3171745) (w 0xa9c42a4e758b06 0x3a7672081c69cf3 0x97435486a71cde 0x71a737c96511be))) (q (q (w 0x11c45a24ecf9c8e 0x3b3c66c856708d6 0x259446f86b917aa 0x343c4b94b459cde) (w 0x39be35c86b10ace 0x295474e86a51785 0x39bc30b86191746 0x228c4b288df168a)) (q (w 0x321c5754b458d9a 0x2d144534ba38b72 0x3043044b458d86 0x8ee344823a8183) (w 0x339a737c40107d1 0x2d1435d4ce78d12 0x37c66f881c69d3b 0x33161518cc518f9)))) (q (q (q (w 0x10dc06480571c59 0x28cc64189729d9f 0x3bde41789a71deb 0x18643418e97038d) (w 0x20bc6f785c51e17 0x3ca677a89649e43 0x1b344564f3d905e 0x2d145b04f3f8d9e)) (q (w 0x3cfc5338577073a 0x3cf65a2882f1e7a 0xc6467481c51ba5 0x4fc541858911ae) (w 0x332c79f896d0cc2 0x2f4c750882f1222 0x273246bcb45105e 0x71c2688cd90846))) (q (q (w 0x1a1479984a10d5a 0x2a0c5a2860b17fa 0x235c77b882f0cc2 0x3cf479488d68847) (w 0x1cdc4314ce9905e 0x3ca636788a91156 0x2c0fa8dcf10aa 0x71c3958961061a)) (q (w 0x186431c86370d0e 0x122c25086b30d5e 0x1a0c77a866f0c52 0x336c21186611506) (w 0x108e41788d71dee 0x259231bc05d0015 0xaba46bcce90a06 0x9e46554ef599b2)))))))) (q (q (q (q (q (q (q (w 0x336450d86b29def 0x16f477b82af038a 0x1f8430b86430c7e 0x25cc1c683a71a42) (w 0x119427d850108ae 0x33a446b89a71d42 0x19843414457905e 0x2c640028e0689f7)) (q (w 0x11944b24501847e 0x186412786b28fc3 0xe345818aee91af 0x2152577cdef1412) (w 0x33a60e48b1984fe 0x191430b85c51651 0x2ca674d8643153a 0x33ee4178cd919f5))) (q (q (w 0x1ab435986851781 0x17142dc86390cfa 0x3c2c31f4d219652 0x20bc22b8cfb1a42) (w 0x237c3f08e3b168a 0x37bc2e28c3e8fc3 0x237c3f08a3312e6 0xdb41a447e1905e)) (q (w 0x1f863f08e5a9bdf 0x381e75085131e7d 0x33ee4d38e3b19f5 0x20bc5a28c371c0d) (w 0xa1442a4e078fc2 0x2b4c62f838c9def 0x71a785c4650a1a 0x3c2c4b24f33861a)))) (q (q (q (w 0x20bc22b87e11c0e 0x3c2e72d88df168a 0x19ec2e38ef50d65 0x116c30b8b290c7e) (w 0x1f8422b882f168a 0x3a842868f3e9deb 0x20bc1f184a9071a 0x3cf67858e070fc2)) (q (w 0x119479e892b164d 0x20bc5a289a71d42 0x2c9e7858e0708ae 0x1acc0e38371036d) (w 0x18fc15182a70cf6 0x115c28b8b291dea 0x20bc61e8e071822 0x1f8452a8403168a))) (q (q (w 0x1b344518f0b164e 0x381c3f0850d02c2 0x396a0b0c965164e 0x1f8422bca5518be) (w 0x259441788df02c2 0x15dc22b882e82c3 0x119c79f4457968a 0x10e233dc16108d2)) (q (w 0x25cc3218b690176 0xc3479447e19dbe 0x25840e3866f1606 0xaa442a87e1134e) (w 0x190c31f820f0556 0x1a1434381610d42 0x2d1433d8e9d105e 0x1aca3f0ce5b0c52))))) (q (q (q (q (w 0xaac0e38e9719f6 0x269c4c5882f0c86 0x2d1433d87e10aee 0x12ca4b0ce5b02c2) (w 0x1a0c69082ed0846 0x1a8c34e81c7071a 0x3c844b086190c2e 0x1f842bb89a71316)) (q (w 0x19ec74e882f02c2 0x2fb2211ce5b168a 0x2aa45cf8d090866 0x1f8673688728867) (w 0xac5cb882512fe 0xe3c68481f3000e 0xab415480bb0872 0x1a1c1188891172a))) (q (q (w 0x108c61b84db0d0a 0x396c74e8f07105e 0x2d142bd81b3031a 0x5860b089650cf6) (w 0x25940b0845711bd 0x25cc4b241618cf6 0x396c2118c3702c2 0x22120b0c82f168a)) (q (w 0x237a0f9c1610d9e 0x2594235823194aa 0x115e2988c268847 0x18fa118c23112c9) (w 0x258630b867b8d02 0x108c41788df0462 0x108e0cb8ef28463 0x222a118c2311cb5)))) (q (q (q (w 0x15e24bfc1610d9a 0xad24d3c5350366 0x373434142b58d4a 0x3c9267dcaeb164f) (w 0x19f415a495792ae 0x8c45a28a711b56 0xad641786610cc6 0x35c600480631ae1)) (q (w 0x2c0a6d8cdb10919 0x21c40a4e0794e2 0x163c3d487751a2a 0x25ca043c5830726) (w 0x1a962bb86a51456 0x1ea64b985751725 0x2562515cc3f0c8d 0x2f5c2c44959832e))) (q (q (w 0xad44b24b9395c6 0x237c1888a83062e 0x255a15ac2311cb6 0x396c118882f168a) (w 0xaac3204bd7831a 0x20bc18a81c70c32 0x24d415a88df1cb6 0x3bfa61fcbd712b2)) (q (w 0x3a5e30c8dc10cc2 0x256461f85c50e0a 0x20bc5eb893511e6 0x1c1615a88df1cb6) (w 0x1aca4acccdb1c0d 0x15dc1758bd78ffa 0x198c5e18c3f8cc6 0x8c472d896511be)))))) (q (q (q (q (q (w 0x343a5e1cb45105e 0x2d144ab89730aea 0xad45e181c70c32 0x8c472d88df12ca) (w 0x240426b4d0f905e 0x4fc43988911cda 0x6dc4508687010e 0x2ff435585a50c7a)) (q (w 0x13ec40a8dc111ae 0x10f423b84710cc2 0x227c68785771b56 0x2f0c0e3861912b2) (w 0xad4382896512ae 0x20bc5a28e5b11be 0x1cdc42a40878462 0x1f14443885d17fe))) (q (q (w 0x71c4378dc111ae 0x1aac2e3863d0d0e 0x255c36686c909f6 0x15dc23b8471187e) (w 0x336c3308bfd1112 0x8c44178b451b56 0x25fc0b088dd03e6 0x36ac33087fd010e)) (q (w 0x7cc0b088dd0aee 0x20bc118808712fe 0x3aac0db42b5968a 0x28ac29a82a90546) (w 0xad44b985c50aea 0x20bc5a2823112ae 0x25fc0b088dd03e6 0x93461144fb810e)))) (q (q (q (w 0x198c39b81c710de 0x13ec42a86830416 0x28ac36686c910ba 0x22244b985c50aea) (w 0x255c46e82b50f52 0x25fc5a2823103e6 0x5840438887105e 0xc4c15581b689f7)) (q (w 0x13ec188830d038e 0x255c2ba8a2b0a6a 0x7cc4b985c5168a 0x25fc0b088dd056a) (w 0x13ee4178231010e 0x15d427d86a515d5 0x7cc4bf8957056a 0x584118808711ba))) (q (q (w 0x2222043cb45105e 0x1a14437858919ea 0x158428e86b10d0e 0x1d2c3a988eb0f36) (w 0xa1c1518853063e 0x10f44088885035a 0x3bfc7b789591b2a 0x21c0e3861919ba)) (q (w 0x198c5c985b919b6 0x33740e3416195d6 0x2e4c33181611412 0x24da0b0caeb19b6) (w 0x38ec5ec41ad8d6a 0x7ce31f86830c32 0x8c60f985c71851 0x6b215acf2b03e5))))) (q (q (q (q (w 0x19f43598973126a 0x61a27dc5c5010e 0xa1c27d45758106 0xad466c86430556) (w 0x1ab2118c1f30462 0x2fc448542b58cfa 0x253c69944fb9142 0x2712352c687000e)) (q (w 0x20943eb870580fa 0x21c2aa87110506 0x18e435281f50d76 0x2ecc6d485370c16) (w 0x7cc2e385c50d0e 0xbac1718315038a 0x21ca352c231061a 0x1f041bb87118e12))) (q (q (w 0x1cde043807d0132 0x1f041bb84fb0e21 0x1ffc3d287371f36 0x21541c7848b0016) (w 0x2ca45548a330966 0x21c35d86a10f46 0xbac17681c50b4a 0x171430b838d0c72)) (q (w 0x171c0fa86a50c16 0xc547158663061a 0x203a1bbc1f30462 0x20c736800b1f36) (w 0x271454d80f100fa 0x128442a87d702be 0x1e8c41280ab0a6e 0xddc2aa85531c82)))) (q (q (q (w 0x171c04381f51c56 0xc3417682e3062a 0x185c1c686390462 0x1a9430581f30b8a) (w 0x326c7368b7286ef 0x6e43eb807b1536 0x2ffc412853710aa 0x171404385531c82)) (q (w 0x904186831503e6 0x13ee11881c50d4a 0x1f5c352c0870359 0x190c35982870a6e) (w 0xc54690872b06ee 0x1714118866305d6 0x1427d471183e6 0x185c305863906ee))) (q (q (w 0x8c438885551c8e 0x22720b0c16103e6 0xdf43a9879b0ac2 0x21c1a78465087a) (w 0x7ce2348465126a 0x1ff450c86ab0a3a 0x118435c8a090cc2 0x7ce0f981608463)) (q (w 0x21c43a88031089 0x28643438d1b11fa 0x118421e80870c32 0x71c2348465126a) (w 0x14dc3308bd686ef 0xddc27dc4611412 0x2a0a0f9c16103e6 0x5840f98a090cc2))))))) (q (q (q (q (q (q (w 0xdde47e889c83e7 0x36a2388cb5f10e5 0x247c33187110ffa 0x1cde21e85610f3e) (w 0x1ea60838a491049 0xc343d487371139 0x13ec5eb84a1062a 0x7cc3318a0905d6)) (q (w 0x11a42328935010e 0x1c420f9c1610462 0x21c1be423199ca 0x1cde04387e289f7) (w 0xd3c2348465126a 0x7cc28e8f1f17ae 0x182c50c416182c2 0x17c41ff8afa83e7))) (q (q (w 0x202c12786b08f53 0x220a3fec6191426 0x1ad43e1480b82c2 0xf0c2cd482f8c6a) (w 0x31ac2bf484595ce 0x33c01b814710a7 0x344c13848d780e2 0x154c44148dd8392)) (q (w 0x3b346ee859c91bf 0x8ac4ee49019c16 0x24de0cb8a869217 0x1872262c78b0989) (w 0x21c390461d86da 0x259635c8d4092af 0x2d224bfc2910359 0x21c04a87130326)))) (q (q (q (w 0x14d4113884310aa 0xdb471b86b1068a 0x1ae44b2814b114e 0x351441649dd91be) (w 0x1b9c59e8a87102a 0x25cc04387210326 0x1ae435885670ad2 0x216250cc5511122)) (q (w 0x21c38982910326 0x96469b8a2b90aa 0x57402c80531432 0x237c35c814b067a) (w 0x210c451836d05a6 0xd241138a2a9433 0xdb435c88431432 0x352c40a4a199146))) (q (q (w 0x24dc0cd843d105a 0x1f0c37388590c66 0x1ad439087130522 0x21542a88891010e) (w 0x385c79b8d370296 0x2f435885fb04b2 0x1ae44518a190a6a 0x714346836d13ba)) (q (w 0x1b8453640bd8382 0x277604a818a8dc3 0x1ada50cc5871acd 0x11a43214a2b8ee6) (w 0x26c01880cc9493 0xdc6358d4a967b 0x2d1606580cd0822 0x6466ec8c6b0321))))) (q (q (q (q (w 0x5225afcd2d112d 0x33c066816b0046 0x1d2c696416b8062 0x2f0e2de864496e7) (w 0x6125ebc9ed038d 0x9c1d84bd98296 0x30fe621868297e3 0xbf2621c7b90d6d)) (q (w 0x2f3413f4cf59ec6 0x3bc16a4bcd8502 0x233628a88cc9a1f 0x34ce7838d2192e6) (w 0x278269bc6cd12fd 0x11144774d41846a 0x36a60f58f7a9a8b 0x36225a4c07d1691))) (q (q (w 0x3882331c1c50cc6 0x35641424d89853a 0x14b42dd8d5c9ab3 0x80459d45bb92e6) (w 0x167c1e18bf09677 0x16f40f08bc30506 0x6460d881908b3f 0x18fc14385a511cd)) (q (w 0x10c37c48e78c86 0x2fc661684388087 0x24f61a3893d0689 0x1a6a6ecc3d90839) (w 0x21c4974cff99fe 0x13742708762925f 0x1d2c3ef8aa09bbb 0x381e105811e9543)))) (q (q (q (w 0x61a710ca511465 0x149c47e4e3799ca 0x2edc39046c18d82 0x27ca71dc393176f) (w 0x7fc007824905be 0x4f41c080d30276 0xd5c67f400f8312 0x4ee32a87f281a7)) (q (w 0x10dc21c83c51821 0x2b5c28189e8827b 0x50c01d42df8aa2 0x10e410280b70036) (w 0xe7c2be83d70b42 0x6e2a985130b7e 0x212a01dc1931005 0xa1c0d640b78326))) (q (q (w 0xf1667589aa8287 0x29b2007c00f06f9 0x310c2f04513810e 0x27a60c988488bc3) (w 0x24ba621c14d0985 0x1d54497c8730f9e 0x1f3c3524cff8e26 0x2a52649cc93050e)) (q (w 0x1c4a720c25d0d52 0x46c17f4acd959a 0x396e15188549c8f 0x270274ec6550c99) (w 0xcca750c1c10c32 0xa441364333858a 0x3c2e1538ca29deb 0x2eaa790c4a91015)))))) (q (q (q (q (q (w 0x2bba4beca0312fa 0x7bc2d04aef8c1a 0xcbc1a886d89e4b 0xaec3ab81831dda) (w 0xaee04387130dd2 0x1ea794c08b0122 0x81c0624f2b80a2 0x2dd61ff8b74840f)) (q (w 0x11e25fcc0e517f1 0x5741a444799526 0x14d40d8857a9e7b 0xa0410189209e7f) (w 0x2a9c7c84f45846a 0x328c50c4f618d5e 0x8d4152809f012e 0x3ac37e4f699e8a))) (q (q (w 0x261602e89848dfb 0x3dde6d78a090151 0x1456287851517f5 0x67c7bcc5351139) (w 0x5a40b64f818f9e 0x5b604a842082d3 0x66c7c08f031029 0x23247874f81831a)) (q (w 0x272c76c827e9e1f 0x111448c4ed9859a 0x1aec19f82849f1f 0x2f67c580bc9f27) (w 0x1ea24fcca3913f1 0x3a624e7c6b9139e 0x26e44544e99833e 0x290e1488a429373)))) (q (q (q (w 0x31ac58b81b31ea1 0x324128823e9ea3 0x299c62389109f2b 0x14c4343861c9f2f) (w 0x3e6614888a28c3b 0x34927cdc2331db1 0x34344504d258d12 0x343668688489f3f)) (q (w 0x1f447d0cf9f113d 0x3e9671d889e9f47 0x3e9e3c58b591105 0x230a7d4c22d04c1) (w 0x38644564fab8522 0x33843f24a2d945a 0x28e40d647e599a6 0x1a60348ea899c3))) (q (q (w 0x23cc6704e19800a 0x2640344ce18aa6 0x23cc0dc814319c2 0xc440e389b310aa) (w 0x150400282cd0162 0xc0414240698aa6 0x1a603482330142 0x1cc42a0cc7d038d)) (q (w 0x1cc616682330142 0xdf445383631011 0xc6c143874b1c32 0x6e4670c1ad0d6a) (w 0xb340e389b311e6 0x154c04388550162 0x385c65383489f5b 0x3eb41168059085a))))) (q (q (q (q (w 0x1a43988311038e 0x1f8a034c6b9059a 0x21c18989b30fae 0xd241a782cd0622) (w 0x1cc635c805b00b2 0x1f5c653c2870d49 0x385c0a58e369f5b 0x124c259867d0c82)) (q (w 0x29542a885671bb6 0x3ebe043846b14e2 0x1bc03283371f51 0x386423d8cbf0c36) (w 0x2eec7d68faf0372 0x1f5c0e3822d0e62 0x1a442a89b30206 0xb34188831305a6))) (q (q (w 0x3240db8ce080d3 0x19143218e2b04be 0xc4c3eb8087000a 0x26cc3eb8069194e) (w 0xc4c42a8731038e 0x3e6a034c2cd0622 0x2e32034c0690602 0x3982037c2330e2a)) (q (w 0x1d2c27c41b9859a 0xcde043822d8d6a 0xc4c42a85630fae 0x1a6034806f0372) (w 0x3952037c65913e9 0x43c0c441b9846a 0xa4431a447b905a 0x8b442a44f9810e)))) (q (q (q (w 0x2152116c0870fae 0x112473e45638542 0x1cc60d980cc8e2b 0x21524d9c20517ad) (w 0x119c78e48e991d2 0x2e3620a81b311be 0x1baa5ebc6871461 0x26ac3754cbf800a)) (q (w 0x133468446eb80be 0x71c0ef8d9e99c3 0x10ec1ff84389c57 0x3e6e21e882e9cab) (w 0x25ca7d4c14b02e9 0x11944b6857b186e 0x35a41278bf892db 0x238647089369ad3))) (q (q (w 0x36aa611c1c51845 0x188a4e3c38d138e 0x10a611cd2f1846 0x2cc06a811902ce) (w 0x10e58280851812 0x582059c5c70c89 0x28720b3c415173e 0xe2c5d44a1d8522)) (q (w 0x6e22f801a9753 0x349222fc6891b09 0x1c7ce4d25845e 0x2eae3618baa9b0b) (w 0xff2746c6cd1d19 0x1b2c6a243fd8d12 0x8e636382389a8b 0x153a225c6cb0895))))))))) (q (q (q (q (q (q (q (q (w 0x24615454f8d0e 0x3dae3648f6a9857 0x25b270cc1c11c31 0x1b344fd496d8aa6) (w 0x2ce63428b3893f7 0x5026b8c0611ae1 0x15446f2414181de 0x68e0c981a29bcb)) (q (w 0x25f20b5c1af02d5 0x145c28a497d8d86 0x1bae02c86ea8a2b 0x3c6a611cc230c3d) (w 0x154416146bf8d7e 0x2d363668b4c8587 0xdf248dc6c51235 0x12d462146cd8d9a))) (q (q (w 0x167e153859e9887 0x3aca23cc38908f1 0x1b3c3164eb38d7a 0x1b3e0e088da8c5b) (w 0x2d2a46dc6891a81 0x1b2447347238e46 0x2d2e0438cfe91cf 0xdfa364c6c90e65)) (q (w 0x23443a58733810e 0x8d41404d418312 0x33860158ce09e37 0x1ff211cc66f0471) (w 0x1b145aa47fd8d0a 0x27ee0cd89fa8d8b 0x4ea073c0e70281 0x1b0c069413b8d7a)))) (q (q (q (w 0x50600286ea81a7 0x28d235ec6cb1329 0x1a140f946c38d0a 0x1b2e3428e2283e7) (w 0x3c0a375c6891815 0x1a1c7b04995836a 0x11e61c58478946b 0x2d12367c2a10d9d)) (q (w 0x6bc46b4b45835e 0x1c8e337872291af 0xba5aac5531729 0x3cdc3584b958152) (w 0x388e1438ee69817 0x232e4658c2f086d 0x227a617cc7d10a9 0x224440a88a31eca))) (q (q (w 0x77e0ef88549dcf 0x9c439386e7030d 0x8bc29e4f038296 0x3d965158f649ec3) (w 0x38627cec56f0c85 0x30044674fad80b2 0x39ae73588ee919f 0x71a7d7ca0f1e89)) (q (w 0x3ebc6b342e985d2 0x189e3138afa9f5f 0x3ec65078e5d0501 0x1ea432189630c7d) (w 0x1f5a4b1cd110c1a 0x21827d9c18d02ee 0x5f27dac82d021a 0x57e0b1815f00a6))))) (q (q (q (q (w 0x25123bbc77702ed 0x328a0f7c1ef0406 0x2152645cc8b041e 0x2f943554fb798ba) (w 0x3ee61158bcc97cb 0x1ae420884050be1 0x3eee5688872880b 0x3ec635c8fb10a79)) (q (w 0xa127dec05902c5 0x29a7dfca010452 0x23f27e0c0070012 0x23ca0cec19d088e) (w 0x2ce27e1c18d02f2 0x254445496392c6 0x48e09180f09f8b 0x26bc41e836310fd))) (q (q (w 0x1447de817a935f 0x57e0af81769f8f 0x1eb225fc393097d 0x3cdc2fc475b8eb6) (w 0x100457d4fc98be2 0x2a622f8c57f0be2 0x2a6606580c9035e 0x321c00d8c390aed)) (q (w 0x154c2328ba91746 0x46c432401b8b72 0x129c4648c449747 0x2ce15380b2894f) (w 0x157c47784431d71 0x30e61b787d69753 0x5dc1a384b116dd 0x14a61fd852896df)))) (q (q (q (w 0x311678e84731ea1 0x3b7c78388cd1821 0x11e26dec5531b7a 0x293a23ccd9108ee) (w 0x293e29a89a714fa 0x3794528846708f1 0x1a845514479962e 0x129c5d24a7d8c7e)) (q (w 0x145c76f4de58b72 0x3f2e0c687a70fae 0x17e27e6c51d0fe1 0x18f42e74fcf842e) (w 0x6346534fd1879a 0x1ac435c85791fa7 0x36ea7eac25504b2 0x36ee7ea85310a5a))) (q (q (w 0xe4c46f8aa91105 0x21c35b89050b1e 0xf1c7e885310b4a 0x227c2c181c112e6) (w 0x36ee7ea88a11b76 0xf1c6dd8bdf1121 0x2f7e7ea852d12e6 0x9645ef86850569)) (q (w 0x21c47042b584aa 0x20b41a481a10296 0x1a7c126828710e6 0xc4c12a8fd50d06) (w 0x3f5429a8843056a 0x1a7e1c98e3e856b 0x2852470c5fd1a55 0x53250ac6b917ca)))))) (q (q (q (q (q (w 0x3e0404289c50626 0x20542a98883010e 0x154418a8a15132a 0x1bb43738042932b) (w 0x10e35b87210ff2 0x2244224829d0346 0xad45ce41a3810a 0xc3c75f8f851b46)) (q (w 0x3eec5688189029a 0x159c29685350d72 0xad62a888910aca 0x2140d188a319ca) (w 0x154c44180870aa2 0x68e29a87cf1086 0x33406786191e55 0x23443a58b6d1dae))) (q (q (w 0x15a42b38531056a 0xdc29a87cf010e 0xad64b981a3102a 0x1f3c1c0c0870701) (w 0x3e141898e568acb 0x6240c3814d0296 0x399c49746ed9f76 0x2cf403d800b1cb2)) (q (w 0x334067885500a2 0x1d2c2b282870522 0xad445186ed11a2 0x159c29885510d72) (w 0xdc29a87cf0ad2 0xad64b981a3102a 0x3341438d1b0ac9 0x205401b82b500fa)))) (q (q (q (w 0x159c29a89730346 0xd120d1c0870ad2 0x39ba15ac3490dfa 0x89c15a46ed80ba) (w 0x52c3f08d5706da 0x43c68c88551536 0x220c44881c7105a 0x21c2a885530d72)) (q (w 0xad629a81a30fae 0x205453f82a50199 0x21544e2807d010a 0x2244416810f1a32) (w 0x14b42a885531106 0x21c2b485670a62 0xad429a81a30fae 0x1d544018822856b))) (q (q (w 0x14b6389810f1cfe 0x22443eb80871536 0xae417d88608a63 0x1cfc54d814b1cca) (w 0x1f5c41280870e26 0x224459b8a9a8ad3 0x15a41668e650296 0x68c3eb80870aa2)) (q (w 0x24ba15ac2b50a6a 0x1f5c2b4c71111a6 0x14b415a85350346 0x14d40d187d7010e) (w 0x68e2a882b51122 0xdfa15ac355107d 0x64c1aa87090662 0x210c38986e90eaa))))) (q (q (q (q (w 0x1f3c7dd4331810e 0x1f841988855012a 0x21cc04387210dce 0xe4c56e433191be) (w 0x2ed21bfc89f114a 0x352a296c07d012a 0x11dc6a546fd9b22 0x2174582880c907f)) (q (w 0x2a6c390811b0dce 0x29fe2748aa0942b 0x2402568c21b1669 0x1b9c4ab4b3d83c2) (w 0x1abc17a817697bf 0x3df422e81c706e2 0x215440a807d0366 0x65c2118c090312))) (q (q (w 0x1ae40a5888310c2 0x154444881a30aa6 0xbbc35742f58662 0x2f7c17a893688bb) (w 0x2cdc41685511122 0xe1217ac5511122 0xb143ab438587de 0xbd46f483ef810e)) (q (w 0xbd643985511122 0x1e40a48035038d 0x5f400480e504be 0xe2c07f815f02ee) (w 0x1bf20afc66b1436 0x68c0be8dd700e6 0xcc417a81b10d72 0x28ae5158c008dfb)))) (q (q (q (w 0x68c358815f0d5d 0xcc417a81b10d72 0x21c7b2889e82bf 0x66c4064b37810a) (w 0x346e0cd881499cb 0x20fc0af834f0e6e 0x1ae40d18c2705ea 0x81464785a09a57)) (q (w 0xe2407f81490426 0x2fec1028a8c991f 0x15fc2a88553191e 0xbd40d881a30a2a) (w 0x372c5fd4a8d8662 0xd62a983cf006a 0x12cc1e7c0e90925 0x2062647c0ff0292))) (q (q (w 0x18bc59b881f0b4e 0x1a9c6478d911146 0x2a342c387a90bf6 0x14542bf843d006a) (w 0x6c435c81a30aa6 0x237c0af833105ea 0x21c35b89c91a56 0x218201ac5511122)) (q (w 0x1456083811b1212 0xb5c07580e302e9 0x3e945868bb685af 0x15fc26d82d70a2a) (w 0x2c241c384090822 0x1ae40d1866b1446 0x21c19882f50362 0x15444488d2b11be))))))) (q (q (q (q (q (q (w 0x28aa16bc0350b12 0x368429d8855012a 0xb5c287857f087a 0x68c2a880350b12) (w 0x21c19882f50362 0x57c1b981c711be 0x199c37e40358662 0x7141b880fd0d5e)) (q (w 0xcc417a81a30d72 0xd428b899482bf 0xd617a81a302be 0x3e420afc1a31329) (w 0x38c6ea42d78622 0x6cc18882d50012 0xbd6541833d16de 0x1ae46eb818d1535))) (q (q (w 0x21c01a836f0346 0x52c18888251622 0xbd41a38159020a 0xdbc2a886b105ae) (w 0x2a0c33086b902be 0x68c01a8bb3038e 0xbd63f389c485af 0x209446f8205010e)) (q (w 0x57c2a887d70622 0x68c01a8bb3038e 0xbd446f415f85ae 0x81435788251872) (w 0x1ae42a8867f0622 0xd404381a31766 0x2ecc0e3815f0a2e 0x20520afc0350346)))) (q (q (q (w 0x1dd41c788a30e2a 0x21c10787210b42 0x161c03e81e11946 0x8d47b48faf1e8a) (w 0x30e474642d78d72 0x215402c8349069e 0xcc610985a085eb 0x79417a80ad004e)) (q (w 0x17e430885871a96 0x108421e83d90bee 0x1dd435c81a31cfa 0x21c35a874b12ae) (w 0x237c16b80a900fa 0x2bca1b8c553006a 0x140f1853d0426 0x16945618d4a8a1f))) (q (q (w 0x18440f285a105ea 0x283c2fb85870bf6 0xe3c28780ad00ba 0x1ae40d180a906e2) (w 0x154c01a88df05ae 0x21c35a87c30e96 0x6341a78e8c85eb 0xf0c335857f0d5e)) (q (w 0x1ae41d88a810712 0x1ad43a581a30aa6 0xcc21b8c551010e 0x32451c41e583ca) (w 0x8542e58631079a 0xcc604385a5041e 0xe4063856d07ad 0x28e43d387f88073))))) (q (q (q (q (w 0x11cc01c43d7810e 0x40c2b684b28073 0x18ca081cd4b041a 0x40c21e850f8522) (w 0xcc41eb803917f6 0xd241a7836f0d4e 0x2450680570926 0x344429e85f90bf6)) (q (w 0xdc40f285870be6 0x237c16b88550d72 0x21c35a87c30aa6 0x71c17a855102be) (w 0x16820f2c1a3006a 0x21c31785a518b2 0x3340d9807a8663 0x82c40a83d78192))) (q (q (w 0x145621e80050042 0x85431883d71471 0x14542d085a5041e 0x17ec198843d0892) (w 0x237c35c83e90bee 0x78c4ab8775010e 0x154c002853d0b0e 0xe1c1c58bfa87af)) (q (w 0x215417a81e507ae 0xd446f81c705ae 0x21c35a87c30aa6 0x253c5bf41e582be) (w 0x28e446e42f5800e 0x154c2e180390b42 0x344c3d3818687af 0xcc414382068a2b)))) (q (q (q (w 0x40c21e856f0c66 0x1a9c1eb8bfb0a2a 0x1e742c385fb0c22 0x5740298059141a) (w 0x1b9c2498b7f0296 0x1ad43e189570eea 0xdc404387130e52 0x79451a836f05ea)) (q (w 0x71c16b88550d72 0xd42a888df0346 0x832029c15f0aa6 0x1a9c259856b0ada) (w 0xe2c1f4807b0bee 0xdbc0d185530d72 0x170c01c407b806a 0x1ec5118bfb1c5a))) (q (q (w 0x38407685150073 0x1b9c35c81a30296 0x237c16b885512ae 0x161c01a836f02be) (w 0x1ee2a980090a7a 0xb5c35c81a30071 0xd41b7815f11be 0xe62a9853d0b0e)) (q (w 0x38c01c87a71d19 0x2b403d834d01de 0xbd41b880530012 0x79451a834f06de) (w 0x71c16b88550d72 0x154c01a88df0346 0x57c04386b50e96 0x20740cd88588073)))))) (q (q (q (q (q (w 0x228a029c0871472 0xa4457040398072 0x1c4c42a87291146 0x237c0e382d7010e) (w 0xe410b8553006a 0xe41b4845c8073 0xe601a86b90346 0x22441bf8e711141)) (q (w 0x2b9c056c8a300f7 0x188c0e183870ba6 0x162435c86b11862 0x3be04387ff0f4a) (w 0x1a7c42a8b3d113d 0x229445087cf03e2 0x71c45185891122 0x3bc1a7836906de))) (q (q (w 0x154c04387ff0f4a 0xe446f8551006a 0x33f201cc1a302be 0x2184141811b00fa) (w 0xa9c18782051122 0x24f40a582ef038e 0x68c3578035068e 0x154401c80870d72)) (q (w 0x227c55c814c81df 0x205468d8f9f1682 0x144c3e880870b12 0xae4174883f1106) (w 0x194c613855301de 0xe435c81a30d5e 0x20b2077c55102be 0x21c44888a514be)))) (q (q (q (w 0x1ad43ef80ef0207 0x1ae43578653010e 0x3be2a8815f0346 0x1ad43a587cf06f9) (w 0x3bc1a7836f010e 0x82c77840ef806a 0x2ce417981c70b0e 0x154c01c8c2701de)) (q (w 0xe60af86b90346 0xe2077c14d1709 0x2f60d18035017a 0x2ebc7c5861d1845) (w 0x1ae40d1836d0d62 0xd605e80350072 0x2b8201cc6870d76 0x31c15940bd842e))) (q (q (w 0x1742a1415f84ae 0x176395896f0872 0x23fa0d1ca1f1f05 0x102454e41e58dc6) (w 0xe2c57742079b2a 0x21e42c18876841b 0xba66ba886685af 0x2c217ac4e311fd)) (q (w 0x1dd42104331979a 0xdc638f822486df 0x1a143058b531671 0x119c2328a3886fb) (w 0xf5e71c830886ff 0x203222ecf9b0afd 0x14560cd88190e8e 0x11722a1c19b1039))))) (q (q (q (q (w 0x145c2d2818d18d6 0x154c689851488bb 0xf342df8f1d0626 0x1e9c0c6808708ba) (w 0x11762a18a39126a 0x65c0cd8191100d 0x15b60f989468a2b 0xa0a2e1c031132d)) (q (w 0x6a447f45cb9c0a 0x169460641a9888e 0x18760518d4c8c23 0xc410882cd0641) (w 0x2c3a190c02f0612 0x188e46088ad1f0e 0x211a319cf3b1f29 0x16221b1c8b906c6))) (q (q (w 0x2542333cae916ca 0x1a9e2e685d107a2 0x1a9c340895d0af1 0x84c0c689350f4e) (w 0xe841e68aa88d4f 0x28ca2e7c5cf070e 0x1aec23285c51782 0x84c3408b650b9e)) (q (w 0x2d941f546e38cce 0x17342e88acb070e 0x84c33380050dc6 0x71c2f48d488b9b) (w 0xfac3448d250476 0xe1c1d084611962 0x186c1f5423b800a 0xe860028ac70c86)))) (q (q (q (w 0x1e6c6688e6b1025 0x10f439081ad0636 0x1b8c76988548dc7 0x2d940e381430742) (w 0x8ec2e88313061a 0x1a9c1098587010e 0x173a11dc5cd0cce 0x199c109823b16ca)) (q (w 0x257462385788477 0x346c0d645cd9e3a 0x285a2e7c0871472 0x79c7bd8283044e) (w 0x173e2e788550146 0x2272333cfa314d9 0x1bf66e386a791fe 0x10f447f893f102d))) (q (q (w 0x173c23289350e26 0x24fc40f4715810e 0x1c4c38a889d09c6 0x21c2e78465126a) (w 0x1c5449f88128e2b 0x119449a80870e26 0xc4c37147158b9e 0x21c23289350e2a)) (q (w 0x15d440a46e38b9e 0x1b9c1a783490296 0x1c5604387210ff2 0x145649a85150f4d) (w 0xfac34485e90e2a 0x191431f82870806 0x1442a86e3158e 0xc2211dc5cf0476)))))))) (q (q (q (q (q (q (q (w 0x18744ea802b1f26 0x1411d80a303ce 0x215418d88148477 0x24d404381431d4e) (w 0x1a920a1c23b0aa6 0x205442a85cf851e 0x24d40a181e70c3b 0x38e20a1c23b0aa6)) (q (w 0x22b211dc3090426 0x22ba371c8af163a 0x23fc31188a9163a 0x11a42338e991b8e) (w 0x21540a18087087a 0x92424e8f8c8e2b 0x19e40d581ad0cee 0x1ad43ef87130eaa))) (q (q (w 0x229447f8a4707ee 0x3a64371882d010e 0x18b445441ab9b8e 0x371c0d588b7116a) (w 0x34b445a41ab9d32 0x2c7401c86be8dc7 0x1b8c0d586b50fbe 0x229404387130eaa)) (q (w 0x36741fc84548d7f 0x139c26f82911236 0x2d7a1fcc82b106a 0x1afc45283f909d2) (w 0x1c4c3aa80af0dc6 0x21c20a86b50f86 0x2be0a181ab0ab2 0x20b20d5c197106d)))) (q (q (q (w 0x215405783f9832e 0x115635a8aa0815f 0x924145865912d5 0x23c424e83bf07ee) (w 0x2c3c3f181ad11f6 0x115224ec89d148e 0x11560438e991b8e 0x34942f482ad1af9)) (q (w 0xfac4a78ecf0d12 0x3d0401084030366 0x2b2c5138439149a 0x50c04e80050aa6) (w 0x17a422a88a48bd3 0x2be2c38715015e 0x22740cf84e30939 0x215444888a5010e))) (q (q (w 0x6445ba84ac88ab 0x11542a981b51596 0xc404e800508d2 0x33222ac143015e) (w 0x127623381b51926 0x3340af830f0561 0x3f4c256c09d0062 0x17a6057814308aa)) (q (w 0x1d41fe83eb158d 0x17a40648e2d1f0a 0x161c00284ad035e 0xc422a849d0162) (w 0xff60578143013a 0x1c4c3aa8d2d0c45 0x67c46a44ad810e 0x17a60438291105e))))) (q (q (q (q (w 0x12b42f4819f1159 0x115424e83fd087a 0x50c04e80af0062 0x3a6437e40af90aa) (w 0x2494043843d08ce 0xd221fec143015e 0x255c1a786e717b2 0x2fdc503445583e2)) (q (w 0x3a6422a88a3029e 0x1ae42a98abf0bda 0x41c1fe89d3086a 0xeac4928ae90642) (w 0x27442a80af03da 0x3a640d640af8286 0x21c141814f850e 0x50c04e80af03ce))) (q (q (w 0x154c4ff83d68643 0x31740f38f7d08ce 0x50c19083d7813a 0xc2c08f4321815e) (w 0x3dec7be82830642 0x50c04e80af03ce 0x32ba190c313015f 0x34b445143fd8aa6)) (q (w 0x127638984558eaa 0x154c62244ad810e 0x17a60c68e990fae 0x10d22f6c4ad10a9) (w 0xe841f583fd0042 0x3bfc6928f310716 0x142c385ed08d2 0x50c19085e9013a)))) (q (q (q (w 0x2bc188830d038e 0x307c2dc849c8043 0x50c04385e90042 0x8642a8321015e) (w 0x79c14183d7029d 0x50c04e83210042 0x35440e34021810e 0x28c0f380050042)) (q (w 0x28c0f382830416 0x100456340af861a 0x3b5449b4143880e 0x21ec0a7cc6f18d2) (w 0x1b9c3aa8291106a 0x21c4ab8713035a 0x20d2190c855001a 0x3b5454343a1926e))) (q (q (w 0xff663786d907af 0x7c43fc814f1069 0x21ea0a7c7130eaa 0x307a1fec83507fa) (w 0xf5c634449d8b72 0xf5e5d583511072 0x39fc4e28089001d 0x1d54413887510e2)) (q (w 0x3c3c35945e98e26 0xf5c0b086190cfe 0xa241fe81c70bd2 0x34b41a782870516) (w 0xc3418887e3035a 0x1bdc1898891001a 0x2bc42a89570dce 0x105404387130eaa)))))) (q (q (q (q (q (w 0x2c7c5a141ad8042 0xa4441743d7800a 0x2bc1fec8551146 0x307c2d28087087a) (w 0x21522f4c49d07ae 0xc4c74c80af12fe 0x1274451808707ae 0x2bf463687c4815f)) (q (w 0x305c760838d14aa 0x16242f480af0aa6 0xeac60f8ae90b7e 0xeae0038d5e815f) (w 0x1f845b581b31889 0x21c4ab8a9b0dce 0x28042f78ac8893b 0x79c7bd899f0756))) (q (q (w 0x17a62a980050146 0x17ec2868ee501a5 0x38d45aa864315e2 0x2eb40a7828706fe) (w 0x255c373800d06ae 0x34e04387130eaa 0x21c2328b6d1651 0x34c45383210aa6)) (q (w 0x2bc04387130eaa 0x17a442a83131122 0x2bc73f849c815f 0x17a442a83130aa6) (w 0x6342e687d6815f 0x2be1898553015e 0x2bc069c50318a5 0x6b2057c0d30042)))) (q (q (q (w 0x2be05783131d32 0x314c0968a7314a5 0x3062057c007015e 0x1458340d38eaa) (w 0x1405085ea829f 0x300418d8810835b 0x21c35b87731a26 0x89c151827e8637)) (q (w 0x1e741cd432183ce 0xe6e3078689045e 0x1e9c0c682c30af9 0x23cc3eb85050aa2) (w 0x1ac29080648587 0x19604c8ab307ca 0x10a035c0351a65 0x70c52543e5853a))) (q (q (w 0x33ac0f58ebc893b 0x16741098e0a8a1b 0xf5410a85d28b9b 0x23ec24d8694842b) (w 0xdec58587630cba 0x16c435a87ef0e96 0x16c635a87c30c62 0xeaa2f4c9af0fc5)) (q (w 0x30d42f945eb824a 0x15ec77785788be7 0x197614e881a8c47 0x2fac669863d17e1) (w 0xa463046bf874e 0x1bf66698cd5181e 0x2b3a38ac5030af9 0x36e461f45f58bea))))) (q (q (q (q (w 0xe9c13d89d48e3f 0x20476a479d99a6 0x11e2040c189030a 0x1c46e944798366) (w 0x2c5c6c88a4f0956 0x12ae29a80350af6 0x39123f3cc6f1e29 0x1a2411a85f31cba)) (q (w 0x205e0868b848be7 0x3c3a41bcc9d0af5 0x6d47838edf1926 0xc9c17d483f8aa6) (w 0x1c4c39f810d1536 0x22be13a87fa90e3 0x237601480231241 0x15f2484c6891771))) (q (q (w 0x7ca09ec553027a 0x16f471741f391ee 0x17e247bc59f1e16 0x249635c8281085e) (w 0x24f666e85b91089 0x261a47bc2a711ed 0x18c4ea495185c6 0x85c13e496b8876)) (q (w 0x265665e84f292ff 0x2f12386c5b90e19 0x13ac523499783d2 0x11340df8eb10ec2) (w 0x319c7b5829508a2 0x8e2226c6b50e96 0x10e2228c1e703d2 0x3a6a4e9c2831bc2)))) (q (q (q (w 0x274c32241f383e6 0x16e4215859a93a7 0x7ac72649ff953a 0x2a747918844940f) (w 0xc9c3ab4a0f8b72 0x285e0438a9b0fc6 0x3022511c63917fd 0x48452c4195832a)) (q (w 0xdd251ac2410016 0x12143284a4b9ede 0x1ef4368875d0582 0x18ac3048b5b0f76) (w 0x124009824b0402 0x36941398b21077a 0x1adc48287130e52 0x17841fa8a6d0fa2))) (q (q (w 0xd3c6d3424b8b06 0x121614788068583 0x172304c4650f51 0x1762a88465074e) (w 0x2ac2315c5350af1 0x30223aec29d0336 0x11f23ddc0851662 0x1ef62038551171e)) (q (w 0x2176406808510b9 0x293e40f80851119 0x2244529c4e91149 0x1b1e36388ee94bf) (w 0x294e2618a531059 0x29b616382bd13e9 0x1d0a540c10d1059 0xcb6162832d1d06))))))) (q (q (q (q (w 0x10da38ac5510e29 0x118442f474388ca 0x3eea230c5d1078e 0x229a393c7270dce) (w 0x183c5f7473b8e76 0x2ace03e8186951b 0x71a382c0870e09 0x31cc7a28abf9aae)) (q (w 0x2b2611a86891587 0x3ec0b98d831929 0x1e9c0e2815906ce 0x2dc3fc4173831a) (w 0x2b2e043887b1252 0x2b8604380951c6d 0x213a574c22b1f61 0x1f0c28789e90bfa))) (q (q (w 0x1f8435a88a315c2 0x254600450f810e 0x1dd427c85a5108a 0x1ad439088a30f86) (w 0x237c2c4843d0aa2 0x3aaa577c0870aa6 0x2bbc42a82810452 0x11dc577422988ee)) (q (w 0x2bc618a8eb710aa 0x8a4577809710a9 0x300204bc47715e2 0x10f42a888830f56) (w 0x21c2a987210eea 0x8c18981348453 0xf67e0803d0292 0x15442c48b470451)))) (q (q (w 0x4d62a98dcb0712 0x20623d5c8cf0635 0x2a340e348cf8336 0x372c18b8315026a) (w 0x154c18d41358aa6 0x3c9218dc43d0aa2 0xfa40028a8d8762 0xc6c5a385891e5a)) (q (w 0x95c12a817d0f4e 0x154c35c8855055e 0x154431e856f0ace 0x1a0c258803d0a82) (w 0x4d431e811f0626 0xe2c18a8dcb062e 0x15bc2a885530712 0x3d8ad6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,6491079259500535909021635657777162),(13,9187564045425673248975),(15,126455515504777),(16,963884132261617799),(26,16980386015),(28,16980385979),(29,175930450862109),(30,75263934310263664342671504),(31,977373488317800582),(33,316938947145468836611874881553),(41,1950190589711351855),(46,8892371098751481864399),(50,8191291231262745960587),(51,66496823744058005491163275),(52,76171514118675878886400139),(53,139103321661585),(54,74961887318280646809354337),(55,299616854535100679027463176198),(61,108208011494538642077917263),(64,14352854951277199802385),(67,129),(75,616564870026606083501919969419),(82,67103057766500568564629638),(84,113261375783055),(85,117659959230615),(86,108208011521562439939965007),(87,136903090692231),(88,123160269013145),(89,1121528812326477993),(91,131951865233441),(94,1360181101012058159),(96,307042983687456023622700843014),(105,15975443350224640409617),(115,8486475169636828995731),(119,10552501480542980923424),(129,1693489813695692916),(143,98967926169768),(145,64987511238522682488291475),(152,13577312604388663763017),(153,136903627759817),(157,68727597793372),(158,8302030243050049241230),(160,67103279127421206809239691),(161,999920627204333703),(166,14362787863),(167,8634008573885799587975),(168,1288061931168702478),(175,594274089530533616215502471304),(176,9335174030109896728654),(179,9335174030109829619916),(180,66800826086393288456257672),(181,534852967607865303783185719431),(182,1504245711217672239),(183,38689574294818503111663663),(185,6899897515923695812641),(194,157232310468630),(195,157232310468622),(196,157232310435854),(197,157231907782670),(199,85772108693537),(200,1085491220153868441),(202,1288072925815160849),(206,576514084792033297),(209,6973693514812562284686),(210,563003285641232413),(212,4722803380417313579025),(213,136349643374625),(214,8486434621845811880075),(220,1062978719843836079),(221,238050106335270),(223,222104838832168),(236,14462490573459618586630),(239,100616656707630),(242,7600707147089931075616),(247,623994626214580098034163835014),(248,62126433886240),(249,1139543212648005808),(259,1121528813870227632),(262,75264524660122166715080909),(266,136355549880457),(276,1035951624320327824),(278,1135039059170918552),(280,837755301188075542),(284,8486502173637977514081),(285,8597025012095827361942),(293,2596455471344333240213639438614566),(326,13577348635934796931113),(335,33851841631294956146851856),(345,131953275027600),(346,927827290380279867),(349,17833685179344263221166086),(352,1139540462861721661),(353,118207970197537),(363,1053968769124950074),(367,75264118786712700137881800),(370,1135011021960126620),(372,1053968768856514614),(377,1139543212648267957),(378,4722911471756710117408),(397,69521536667091972376616992),(398,16644489368),(399,1441222252657115153),(400,8892172917275381571719),(406,270248416926580774),(408,569520126145240954462455267481),(409,576493191587774490),(411,1135039057962065952),(428,93700606493217123155705906),(433,1135033560404377661),(434,37478951172067865624117276),(439,1932087675817869326),(440,14905446625006609326090),(443,1008876691449839648),(446,9335137998015014084814),(447,1013424829015400495),(448,21475229728),(450,220465839374408),(461,596758131703205315115503427739),(462,9335065932723656450247),(464,10552618557642833059866),(465,1040453574210543817),(466,8191327264457543311495),(469,837770147750133895),(470,1040455773166362759),(482,8523413676186657964167),(487,14363025559),(489,4722848400468722704410),(491,118211393020039),(498,316946805421555263878614745105),(503,3959873558),(508,1245217),(510,1080959576671322192),(514,1058470172212961421),(519,1049465170840576134),(525,1504246261309063238),(526,1504246261309063182),(527,4722830383870988599310),(528,1504245711217672206),(529,1288077327485755417),(532,69521425950597084236365958),(537,616564870211069025041126121676),(549,15200626076826045120544),(550,316950433453469267070961319953),(552,8191178623677325320289),(554,238060373925920),(555,9335178537559492665549),(556,1000363755068018761908720402476),(558,75264487757588882191147041),(559,1058470170803527855),(560,614091105900306089425726202024),(572,1013431976378736785),(573,1288113062150406158),(575,594278926894230729243063615630),(577,3210107309380807507974),(578,684626311486234648),(583,7896161342680993431751),(586,62266542601580736218923030),(590,131953543487632),(595,1085495068377948360),(596,1139543212648243404),(597,626470204061668936626499461265),(598,16106512416),(599,465519862336850895076083253388),(607,12618036865563303231567),(608,1540279456911474710),(609,1540279456911376406),(610,1932092074401251350),(611,977399330801049742),(633,1837521980254421017),(636,1657386792259289135),(637,21475328032),(640,579425459811504062688765771947),(644,119311441690777),(646,9150666051479267565703),(647,623994323982922518093678370863),(648,136903761952921),(649,416),(650,132506050494497),(652,1135044010866090200),(656,999913480378474635),(660,4021822604765838245916),(662,96768432398351),(663,111230030769542853118722102),(664,963872585308897306),(667,139103053611165),(668,76472675473257231524511897),(669,15503999145),(670,8670987650768647307402),(671,138553499295900),(673,131951059927073),(674,75264524642109967430238414),(675,12987052816778052313120),(676,38689205310393581574504470),(677,74962256293718162583183510),(678,1288077325875019790),(679,9261387053816064991401),(685,614090803521227667738425557089),(687,12987084341976316444704),(688,12987084341976316379168),(689,97318390079534),(690,21476114480),(692,102265050628118),(694,9335137998015416565948),(697,623997044324487282064853745838),(698,1288055334098911249),(706,1000367381845491118793814278184),(719,72846304045474638944657577),(728,316950433453541339510218293288),(729,37783396483989687744757812),(733,9335137995815923720368),(736,1121523314097250473),(737,65288156192370657376477319),(741,74962293209700666021634190),(742,1117024664487215270),(743,3154378769),(749,616566985868164852638689968280),(752,576519582752784426),(756,1135009371148779552),(757,837770147750158471),(758,16107552800),(760,5071186779644191149586023313948832),(761,9298240006267967332527),(762,69521425955105635693109454),(769,56219662807064271145664529),(770,203421664575586),(771,33853944816841031007174696),(772,75566756119536571267162321),(776,1612416773058781282),(778,9224430495480707129514),(782,11678122016),(785,8302034753246746378393),(787,623997346519053198424234623148),(789,9335065933273478987933),(790,544997683829080096),(793,579418808948415062281202778248),(795,111610229284998),(797,130307833077937),(807,1666400589724663858),(814,1053921485226065969),(817,76473782584190414391574709),(819,1053968765232775218),(820,9224489064268377325748),(822,138554908500148),(829,1121528814205870288),(844,75564800543959785588080774),(847,108203325476540737525571663),(850,393248),(851,1008876691181404192),(858,3383424),(859,3473536),(862,508960090113040416),(863,596756922740564275981603750065),(864,563003285104230429),(865,76473708761182573486997692),(866,66528037625944),(867,12987052816778656350240),(868,9335178522158275690528),(869,9335137998014946705584),(870,175929444237344),(871,52896887902249042893193350),(872,213856219643910),(873,69521425946094037854437510),(874,216055242899462),(875,218254266155014),(876,213308745809960),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,70376529477682),(881,11806997197535364636704),(882,1116992771535577142),(883,3514655),(884,3547451),(885,8670987631525918793884),(886,121509860958351),(887,91276150149420264703877134),(889,1085496716571312273),(891,3514649),(892,2139948428184489377798),(893,3318043),(894,69823804979453883109982376),(895,4612122918723365871656),(898,9596829718),(899,213310893555784),(900,702631914573660174),(901,216057524879400),(902,76171514199766513923522731),(903,1693419987324903511),(904,1288131758478589974),(905,3539072),(906,1121520016703488160),(907,3186983),(909,3186987),(911,616564264862611900152912478359),(912,3506304),(913,1135039062928728152),(914,9298244509318241558704),(915,1364692952143888398),(916,3547439),(917,972895730972352647),(918,3186995),(920,68009751991577410062631048),(921,175925887369248),(922,3383607),(923,491552),(924,1013423729370775712),(925,14020660535082456154172),(927,3547447),(928,2629947),(929,8892344075503846113422),(930,13208332681418425950255),(931,4722830383871055749134),(932,136355079839911),(936,544750442739634438176733528204),(938,3547457),(939,70372435574806),(940,3099395317538511470598),(941,2957639),(942,68727060520977),(943,3219787),(944,222656742391880),(945,224306009833544),(946,3318091),(948,76473450479738993235148974),(949,3318099),(950,175930249535536),(952,231453036568614),(953,3481935),(954,3514703),(955,623988277582909994478114914452),(956,94912114091322507063074863),(957,123709622419609),(958,76473708761182573218447534),(959,3187027),(961,1288077325875019802),(963,3383639),(964,3449175),(965,3514711),(966,127008760193063),(967,9664077871),(968,4575211411229903487004),(970,549710062648836114465542234251),(972,871584748658467005222938746912),(973,3514721),(974,4746655843865140855873666691719306),(976,222654258888719),(977,72846414644858892733243558),(978,3449191),(979,10470162465),(980,9224435015574619824334),(981,827013467373396149051293294606),(984,7261399777570449922926840881152070),(986,927820696665718806),(987,3416427),(988,3481963),(989,6775032976425482109485291602706449),(990,72543851207124648956903568),(992,123155504037921),(994,1121496923335000208),(995,123159127375905),(996,1139548161054572605),(997,9150639005139001606187),(999,1277985),(1000,3416435),(1001,3449203),(1002,8670983143871089336523),(1003,10470228001),(1004,205060126621702),(1006,576509136654090295),(1008,12483526683),(1009,8590426144),(1010,8523364149784292212875),(1011,792320312945785025142741753862),(1012,1835041),(1013,623996742093032377856596467912),(1014,623996742093032377856596476104),(1016,68727597662268),(1017,576529479565672540),(1020,70372771102752),(1021,9298244509318241452204),(1022,9335137998015013953709),(1023,3440768),(1024,68727597858920),(1025,1441222253462421533),(1026,132505983885488),(1029,1139547611097399374),(1035,10551893424772149936153),(1042,117659959230487),(1047,576522881690370096),(1051,8892344075503913009312),(1055,1085491219147202705),(1056,297139463225581012236298698758),(1058,8560329705974331482318),(1062,1116978477884440637),(1063,138548935098401),(1064,100617059377294),(1065,8302007725051442626717),(1067,131955220553809),(1068,238052857741344),(1070,927841588460568591),(1071,614091105900292574227858055366),(1080,4722641234886199083033),(1111,623994626214584597785366323367),(1123,100949475365906288218857546),(1124,14832836817),(1125,8744756606617729450126),(1126,1013431975439179921),(1127,126453501706273),(1128,3383583),(1129,2629919),(1130,9150621011627119288416),(1131,68009751991586206961049745),(1132,68722698223645),(1133,11806974655902627397664),(1134,1058448728514551943),(1135,15101321294),(1136,13577366650333239771216),(1137,3449209),(1138,3088705),(1139,8892393607397393727520),(1140,93469628833838),(1141,3383599),(1142,4464634536726706651168),(1143,12987084341976047943712),(1144,70376865202264),(1145,15033663521),(1146,1085494517279613073),(1147,72846451641945226757922985),(1148,3088695),(1149,70376865300568),(1150,576514084792041504),(1151,576514084523606048),(1152,614090803558139187331616596134),(1153,123160135016604),(1154,3481959),(1155,576519583088295974),(1156,8670816494189987397802),(1157,1058442131310518414),(1158,36573880323514957748928556),(1159,9150666051479267770566),(1160,9335174029561080512725),(1161,1040449725315334286),(1162,8191331766408306016398),(1163,1080957378722119729),(1164,563012083009585200),(1165,544997684231667760),(1166,116562259992721),(1167,3547423),(1168,1058448728514674830),(1169,11142297321521979711530),(1170,71032730835097308901007530),(1171,1441222257086529583),(1172,1080949679992578107),(1173,76473708761179823164465352),(1174,10469482555),(1175,21476360348),(1176,1135020366264647741),(1177,11142887295272188502030),(1178,15033565217),(1179,157236001456153),(1180,113812808974422),(1181,8302034746099316695182),(1182,75264524642109967228846253),(1183,1950129010549981201),(1184,8486322008206566809616),(1185,109962371203209),(1186,9298244509318174343337),(1187,1139543212648366288),(1188,132502963167313),(1189,1044962122311065775),(1190,9335178533710799323338),(1191,10470252679),(1192,1040432131384664214),(1193,1139513522008596634),(1194,12483518599),(1195,428),(1196,76473745654671270729228504),(1197,3449143),(1198,9187491980133442781341),(1199,9335174030110903369933),(1200,9335174030109963845837),(1201,76473782548158868056817844),(1202,1004405533187612826),(1203,102814874558598),(1204,86322065752122),(1205,8634076139426088837262),(1206,1139543211977072800),(1207,1040449725382910154),(1208,1139534414675706009),(1209,139103322218696),(1210,1040432131049119914),(1211,3579082729847909646368),(1212,3481903),(1213,544999332492312608),(1214,562982392705581078),(1215,792729752825872427),(1216,13208350699117684908079),(1217,963870386218524806),(1218,14027415695),(1219,1040432131183337622),(1220,1396148323769171990),(1221,1121528812259319953),(1222,3416445),(1223,931005871798895159291025457210),(1224,16980361403),(1225,16779059415),(1226,29319734988387194905903110),(1227,8523238035801190350995),(1228,842269349062525062),(1229,1058448728581857446),(1230,1414163272303042586),(1231,16779059407),(1232,1139543211977187537),(1233,2744607),(1234,1040428282691068039),(1235,9335065933273478963345),(1236,972895727079022663),(1237,1040432130981970062),(1238,8633859946850014077069),(1239,138550948626493),(1240,1035930179346415677),(1241,1126002722723913882),(1242,13208413754460270542886),(1243,576487142730153998),(1244,1053968771675086944),(1245,842269899086766219),(1246,932347939015483531),(1247,8191327264458348617875),(1248,9150670557827942449320),(1249,1035913683047768091),(1250,70370891841550),(1251,72846082666534654858330288),(1252,3481969),(1253,1085468127255675049),(1254,1126029113016426669),(1255,623994324019996187068489908396),(1256,1080987070167130256),(1257,596754201993319784273983955086),(1258,8634076139426088599690),(1259,6494024117452704669832),(1260,9298244509314483323049),(1261,136351657074856),(1262,1288072927291588630),(1263,1711436585998450748),(1264,96723289783476537747570720),(1265,97318457409680),(1266,126447528566823),(1267,126456051392551),(1268,128653330300961),(1269,927841584635559959),(1270,137451504312474),(1271,4685689757393953524968308997357594),(1272,14228807835),(1273,1918659564040838266886),(1274,32340684347767820887670790),(1275,1693423836756377685),(1276,11142914397690499817514),(1277,62127708749841),(1278,11142315338119445266446),(1279,75264524642109966758838415),(1280,8633913992245169733770),(1281,170428262178838),(1282,8892330559207405863110),(1283,8671010148973494280327),(1284,132505379938511),(1285,8855473083357954695207),(1286,1126029114626760843),(1287,75264524642109967967109296),(1288,136354475212833),(1289,1139543212648317098),(1290,62266394973584953698418714),(1291,32439284269078),(1292,8671005655820032925834),(1293,136355885293748),(1294,8855491099951259574315),(1295,103915594293390),(1296,96218677321870),(1297,72846525437937515333279914),(1298,75264524642109965081100456),(1299,8892330556458223648903),(1300,4722848401019082522671),(1301,8486466114600764563470),(1302,1080987069696835665),(1303,13208918154320001294415),(1304,1135020363916157006),(1305,1085491220020134095),(1306,614088988509009120326826672262),(1307,1135043459364593742),(1308,131951059410991),(1309,14020088508102268911676),(1310,130872677099391715593420822),(1311,837770145803919495),(1312,7932924208295196278922),(1313,13577366650333239574575),(1314,999917328870465671),(1315,576514084792107040),(1316,1085497266461343889),(1317,76171514199764861837590708),(1318,9150670557827942711496),(1319,1117005966950203407),(1320,123709622509772),(1321,12618689922693643943958),(1322,136904298930380),(1323,100616455241779),(1324,16644415640),(1325,121510196502728),(1326,1135044010866049236),(1327,136353803870233),(1328,8389599320),(1329,14832787602),(1330,9187577558973267247304),(1331,123709286916303),(1332,1914056233065988110),(1333,1288061931168702486),(1334,32340795046248860879224838),(1335,8486326530506415587462),(1336,132506252378321),(1337,14564352146),(1338,1130521717258764434),(1339,122060220260487),(1340,1013431976446238880),(1341,5030617005654268494683872586629272),(1342,9261351021170822717648),(1343,124528251687765581783891993),(1344,10200997911),(1345,136905573990569),(1346,819734300642893839),(1347,1288077324331466777),(1348,100957481266335730660638790),(1349,827042477460455760500823244872),(1350,4706091021030469692803787586338950),(1351,9187491980683735875734),(1352,175930249314333),(1353,72543851211628798608523421),(1354,1135037413930541228),(1355,13356005721448725102666),(1356,515043206896254627164032450700),(1357,70370891874326),(1358,1121528813870252208),(1359,132505110650929),(1360,15201202598604197003296),(1361,9298244509318241820880),(1362,8523206506205483950226),(1363,1126034609567867050),(1364,8634076139976448901318),(1365,1504253408134668358),(1366,515043509127709532471063355532),(1367,1040449725517127830),(1368,68723436552224),(1369,157239759601690),(1370,9335178530411660304589),(1371,12322934001327489499150),(1372,1085494518957400233),(1373,13577348635934797389872),(1374,68723436568618),(1375,75564763618942042261110926),(1376,576493741612130330),(1377,75566534537898315903877262),(1378,70376529608786),(1379,999913480378728583),(1380,1058448728514576526),(1381,1080966175620202544),(1382,576490992228941846),(1383,69521425955105635693084872),(1384,4722848401019082498074),(1385,69521425946094587946287304),(1386,75264635363109005894017224),(1387,1121520017039089872),(1388,9298244509318241714380),(1389,1067476821644869837),(1390,13208413754460270772294),(1391,1040455771018903687),(1392,43433863675930),(1393,136904701657257),(1394,127008761110697),(1395,8560329705974331457736),(1396,623994324019996187068288327853),(1397,1121530463808970968),(1398,8120565792),(1399,8855491121403414585391),(1400,616564870026606083503530647697),(1402,891425031574052344718489616454),(1403,75264118786712700272099528),(1404,170430141227058),(1405,9224435015574619799756),(1407,851278747542053002),(1408,1040450275608510671),(1409,1121528814205984976),(1410,1288072926284955665),(1413,224858516987944),(1415,544988887132012576),(1417,544988887400448032),(1418,8892344075504718160017),(1419,1013431975707648145),(1420,96768433111086),(1421,563012079788089376),(1424,576487143736950822),(1425,170436315504695),(1426,842272098110193806),(1427,616567892525618061064776859854),(1428,626472924403003990072066957488),(1429,56825306493165181198278796),(1430,9335178535359059812509),(1431,76171551088751611135893706),(1433,792727003308638254),(1434,576493741612023834),(1436,9335137998015013961932),(1437,33853797224871843798065196),(1439,70371898474513),(1440,576504185160384529),(1442,586851588373261827712784408718),(1443,75264524642109967228846280),(1444,238053864243226),(1445,1523868),(1446,508963937866612768),(1447,13208350699117685170255),(1448,544757697290793403921059741836),(1451,25994783138088232987738118),(1452,12618608822715979259926),(1454,9335178537559157080281),(1456,999917878962192582),(1457,1085494518957547718),(1458,15772401851),(1459,1121523315976626377),(1460,132506990485703),(1461,1288108661419540502),(1464,1288142746280001558),(1465,226506979008544),(1467,1630361895557636173),(1468,198465338834984),(1469,127008761258150),(1470,76473192009122789901680778),(1471,9224214310052061986962),(1472,1139543212648243401),(1473,9298275989428407902297),(1474,1288072927291637782),(1475,8892344075504718610592),(1476,950361788238839958),(1477,1004405532784935080),(1478,1121520016166199441),(1479,122060220801225),(1480,9298244509318174744777),(1481,1139547611097522345),(1482,510091144433862215064691474567),(1483,837770147146154130),(1484,8523233532199885226119),(1485,188022327394323),(1486,9187564032779745624237),(1487,136903762043084),(1488,1121523315976560841),(1489,1035927976699158551),(1490,9298280541963484373208),(1491,1135044011470029001),(1492,1010265462251925877840346210336),(1493,175930249535520),(1494,1441220604195110944),(1496,9335178535359059812533),(1497,1139547609687875765),(1498,96768432914478),(1499,576509136654090262),(1500,9224218816401273946282),(1501,138555176919241),(1502,846851936088311591789258203212),(1503,9224457533571548659885),(1505,1085494517749383337),(1506,842273746773524627),(1507,1612416766616059942),(1508,108208048433055081739894822),(1509,76473450479738993033724076),(1510,8486322025807343861928),(1511,569514684466392652439331405958),(1512,1139539913106366621),(1513,16980467934),(1514,136905372827817),(1515,9261193369337891561550),(1517,12323366372182095224911),(1518,76171514195260714266558664),(1519,287),(1520,72846414748457629229113520),(1521,8892393620597372199057),(1522,1139548161054572717),(1523,53199119357155448965939336),(1524,9150666051479267893455),(1525,1044962122311327951),(1526,69521425959608685430431946),(1529,8670969627573507727499),(1530,9187564044322335940742),(1531,1085496716772614289),(1532,1126003273486229651),(1534,1139544862318485724),(1535,8597218666330316988586),(1536,12323460986805389221902),(1537,12323073621713641726031),(1538,224857711607857),(1539,13208413748962376736809),(1540,1288072926284922897),(1541,76473782453557434271490216),(1544,121510599155912),(1545,9298244509318241714379),(1546,9187564043225576104141),(1547,8670969628123868012742),(1548,11806479189566281744401),(1549,17531416866987303042629638),(1550,13355924648406880313355),(1552,8523373161384344993938),(1554,1441218404366417937),(1556,1139543212782157992),(1557,76473192009125538680750227),(1558,100067437764751),(1559,1085462629361762350),(1560,626472622134709627167821955244),(1561,563016479780864032),(1563,9335137990867584409801),(1564,1139514622124163105),(1565,76473782584192613549408465),(1566,9335174021314206367904),(1567,9187523502580377649304),(1568,9298280541963484332243),(1569,1540331134025130054),(1570,9187491980680044454033),(1572,9187582063123053093072),(1573,29319734988405886872133638),(1574,76473782561672416254722225),(1575,116008611299462),(1576,116009685147786),(1577,972895730905047175),(1578,4868293340527363209823885051658376),(1579,9298280541963685331113),(1581,1058448728716075162),(1582,842269349196734606),(1583,9335174030110903509197),(1584,968387729405624455),(1585,1918682085887265816582),(1586,224854087524358),(1587,1441220608355901472),(1588,213308745850927),(1589,123709890822301),(1590,8302034751047790559389),(1591,1441222253462593568),(1592,222104838873135),(1593,1126002723327918234),(1594,69823362217046124644319377),(1595,1085463728873414798),(1596,1058449279075868826),(1597,69521020050158875686846614),(1598,1085463729074946190),(1599,8191286724913870004363),(1600,8486322025257252274310),(1601,123709488226505),(1602,896312544523829383),(1603,9187564045425740357849),(1604,1085463728604979342),(1605,1040455770481967273),(1606,75566534713555746016280714),(1608,8302034753246746378385),(1609,1013423727491358865),(1611,12987016787981905813536),(1612,8117414157133615882380),(1613,70427603630808318149271692),(1615,932325396946477190),(1616,25390246454815972804149254),(1617,1040428282691272873),(1618,1126003273486385299),(1619,1450016),(1620,544755278406032920444406988938),(1621,128658364219558),(1622,968388282986668167),(1625,1504246261309030447),(1626,134702389682331),(1627,72544146395566073649102998),(1628,8191327264457341853834),(1629,9150670557827942441133),(1631,8486502190685306970251),(1632,98416425255046),(1633,9224214310052397531275),(1634,1085495065290580110),(1635,8523413684433464967302),(1636,132505178595344),(1637,1040450275608486038),(1638,170428262178854),(1639,28110587807869520008265734),(1641,1040455773166624934),(1642,69823804979453883109982342),(1643,31131758528153741401669642),(1644,1139543210836074669),(1645,9335174030110903435477),(1646,1121528813870252205),(1647,9187564045425672847533),(1648,126458401448087),(1649,157240564826126),(1650,100065222246433),(1651,1058470170803527819),(1652,96768432128039),(1653,127008760782983),(1654,1022413884181815462),(1655,8486511180284925698087),(1656,76171219020329538498928782),(1657,1121528813870399654),(1658,1396146124343132175),(1659,1013431426220679325),(1660,8302034751048059052192),(1661,616567892931446430686386995406),(1663,12483526784),(1664,128657693171850),(1665,15704318051),(1666,1049465171377447046),(1667,71333560143779537324466315),(1668,1035947225669755014),(1669,139103993340111),(1670,111834272093205015187308572),(1671,116010692018355),(1672,1126029114627170474),(1673,113259361722383),(1674,12322888959833724805134),(1675,623994324093756131316914692244),(1676,576504186167099414),(1677,1179681),(1678,544750442702745451429784289418),(1679,10201341985),(1680,9335065933273814474897),(1681,1080966175620202523),(1682,1085496717980688557),(1683,4685796232026425186603036470329518),(1684,1288129554824822810),(1686,175929444130848),(1687,1080994218401956011),(1688,164378196393990),(1690,56826413423925238221193362),(1691,7583686688),(1692,9224218816400871252141),(1693,9335169523759611076788),(1694,8302025739450220544153),(1695,4381495701185263034733794614706310),(1696,270242368068960270),(1697,16644464807),(1698,12987016787981637378080),(1699,8523413693231168536710),(1700,137451504312490),(1701,8302025739450220486801),(1703,842269349196734603),(1705,9335169526511208620205),(1706,1139539913509036205),(1707,9224214306203972616334),(1708,932341341542989970),(1709,136349643186265),(1710,1085495068646342832),(1712,1130531065322496166),(1713,1139543212648366256),(1714,968374537145409671),(1715,8670987641421523443850),(1716,9224214310602019102867),(1717,9187577554024525258919),(1718,138553498763357),(1719,1134986279055695888),(1720,9224286370395684503691),(1721,56826413423925238221193367),(1723,435806883542358030672054009992),(1724,75564763632452841478873227),(1725,8191196638075767971982),(1727,9335178504020361101482),(1728,96768768680078),(1730,8486470650642897944723),(1731,1126002722925281450),(1732,13577366650333239713809),(1733,623994626140594960057253593254),(1734,1040455770549117063),(1735,6494042137350181625991),(1736,123709286916241),(1737,96768768532615),(1738,1121528814205984944),(1739,9224457533572756398253),(1740,1008923428546789520),(1741,130303873360038),(1743,8633913992795529773222),(1744,128655344132265),(1745,9335178537559492362413),(1746,1612347497450889254),(1748,1040445325121503367),(1749,8892344075504718643412),(1750,1139547610761887925),(1751,132505379938449),(1752,69521425955103986492752072),(1753,16108036313),(1754,492749472607348385689250130003689879191592),(1755,1121523315976298665),(1758,8301967174510170022033),(1759,5091464235976343886985853390094470),(1760,9335151509361906786461),(1761,1117024664621293736),(1762,623996742093032377855321178280),(1764,15200693639618629533776),(1765,1080981022584717456),(1766,70428415494743934782554318),(1767,96768768655499),(1768,16443400338),(1772,1504313881341321230),(1773,1085491219280551951),(1774,1837521980254511180),(1775,8634076139426289926282),(1776,128106460790951),(1777,1040455772025577647),(1778,9298280541963484373192),(1779,927841582420713487),(1781,1139545409590984885),(1782,14832787611),(1783,9335178504019824165018),(1784,8892389088408227872910),(1785,8744810635517526139046),(1786,130305752514731),(1787,623996742093032377854448730280),(1788,9187564043226247192749),(1789,114912791191690),(1790,9298244509314483322985),(1791,124806315221163),(1792,9298194954321929101383),(1793,8523413690482456576143),(1794,74962293209700666021634215),(1795,12081045675),(1796,1914088672484712518),(1797,9150666051479267508390),(1798,9298276032309361516649),(1799,72543851211626049359200400),(1800,1612380483001057383),(1801,916151800548483178192161341490),(1802,138554170392762),(1803,1067475719784079514),(1804,53199119357152700186869899),(1805,842273747645841542),(1806,9150639029324163661929),(1807,1135024761962668118),(1808,8892344074404871397580),(1809,96218407903247),(1810,85772310077578),(1811,7600851288121161212048),(1812,1058442681200779430),(1813,70729023460508926341406892),(1816,129207717519547),(1817,9335178533709792370861),(1820,842273747646120104),(1821,4722830402015615115286),(1822,9224286370945775779996),(1824,130307833176253),(1825,1040455771018895529),(1827,1396163716932059174),(1828,1841985993033531402),(1829,75564763632450092364177562),(1831,124806852108455),(1832,34155733450810477590773809),(1833,1139544861982556347),(1834,999912930488664206),(1836,7674696810111240904840),(1837,132503030833198),(1838,76171551088751611135533226),(1839,16322417233370934451429382),(1840,136901480054956),(1841,16711606444),(1842,1139513522210095258),(1843,9224218816400804126867),(1844,14967038030),(1845,106391080512799859534331936),(1846,10469466139),(1847,121509860958346),(1848,15435915363),(1849,16443080872),(1850,1117021358502240355),(1851,544755279439118145865691332752),(1852,132503030800430),(1853,70729023428980979902242951),(1854,1504246261309030414),(1856,1396172513293557807),(1858,9150620988537844391975),(1859,1085495067438088337),(1860,12322888959833657655343),(1861,170430141227046),(1863,175930450870297),(1864,138554573168781),(1865,968358042658816138),(1866,136901345599627),(1867,76473745654651475627057297),(1868,15033630753),(1869,1139543212648169648),(1870,1666400589724794930),(1871,131953275027628),(1872,9335169526511208628397),(1873,1013431426757140633),(1874,126454038577185),(1876,435805674616520401644369838214),(1877,16711516313),(1878,1067480117562171565),(1879,8744693534779314937998),(1881,1711436585998581820),(1882,1630397080600928330),(1883,98967926202513),(1884,1837537373954220104),(1885,10847144907794660253719),(1886,74962256293718159898493070),(1889,1058442681200550027),(1890,9224430507023834407051),(1891,7342512083313423121744144143638577),(1892,1914089222441812010),(1893,932341891634380939),(1894,8523413693231168536719),(1896,824255500577259655),(1898,213858971246598),(1899,1085497267669303441),(1900,72844680538322124993282214),(1901,132503232192687),(1902,1058458625931436205),(1904,8302034751044568981649),(1905,1013431972486389905),(1907,100954161410922488376451086),(1908,96768768688167),(1909,792729753094307879),(1910,213858702778378),(1913,10551929466763308433433),(1914,1360149213027319846),(1915,93469629595694),(1916,8302034753247350784207),(1917,112443752373287389384572978),(1918,162181455118376),(1920,8302025743848803926161),(1921,5718706861473148436494),(1922,9187564039927511089312),(1923,1013431976714248337),(1924,1693419988130340967),(1926,891425031574052344718489354278),(1928,136189122091238943172161781766),(1929,2029376059480614297610),(1930,2176950012070290743302),(1931,66497856824778177679360139),(1932,9187491980683266064544),(1933,1058448728581857422),(1935,9335174032310597722319),(1936,9335174030111171772494),(1937,1085495068646301872),(1939,794684),(1940,2914851306263646896143),(1942,1126029113016328365),(1943,13577920662914649129008),(1944,132503232192657),(1945,136901479989416),(1946,1666390692912054322),(1947,130304208887976),(1948,9335178533710866120880),(1949,1053939631262097546),(1950,75564800543952637487366282),(1951,9335065933272942092441),(1953,13429788193594314154028),(1954,1058448728514699406),(1955,74962256293718160435437736),(1956,123324084749819051956928562),(1957,1010267275345448851108805279782),(1958,7261399777570449922909246547361830),(1959,234214121812410383),(1960,9187491980682728808593),(1961,75264524615086170910752925),(1962,170436516528166),(1963,10551929466763845304337),(1964,10201727009),(1965,103916399558813),(1966,96768164479022),(1967,136345952133207),(1968,71032730835096759883374730),(1969,3288653839),(1971,16912425077),(1972,1058448728514699409),(1973,1441218403963764753),(1974,12214525975),(1975,1121528813870096557),(1976,9224214305103185821742),(1977,9298167937122211668057),(1978,11142045110595588571147),(1979,1085484072456011919),(1980,139103053258848),(1981,932341341542989959),(1982,824254950418817166),(1983,4787230567801684267853193982386351),(1986,12282331289),(1988,36574322923768938158719016),(1991,4612194984015663063088),(1992,8228094636420958159018),(1995,76473745650164372164190415),(1996,16106528815),(1998,8892393616750088159393),(1999,1666460512773005362),(2000,1666460520423522354),(2003,15828342356412694454294),(2004,8117288054694178029595),(2005,1135039055814598703),(2006,53199119357154349924098187),(2009,8117414153834745462817),(2010,12215058455),(2011,842268247806033966),(2012,71032878224385271357874344),(2013,1288131758478589966),(2014,102264984453263),(2015,8633913992245639692430),(2016,113259563843727),(2017,8265132240304329556001),(2018,1080977167783157775),(2019,544750443661985150461935739019),(2020,9224430507025579278504),(2021,1121520016166191137),(2022,121504424468540),(2023,1126029114627145771)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2499736 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x256c50a8e8b19c9 0x297209ac0870ffe 0xfa601e856b006a 0x4d47de81c91f7d) (w 0x154c2a888911f22 0x38469f41358296 0x15ac09a800701ca 0xffc35c85f70ade)) (q (w 0x154c1e6847d0812 0x5e43d386a481c3 0xacc15b825501c2 0x15bc2b38315023e) (w 0x11f4205820f050e 0xf453883e9079a 0x1a92070c3130aa6 0x4d642a845d1472))) (q (q (w 0x4d46c681eb19d9 0xc5c18a80e1038e 0xd42b58a5d14e2 0x3a2c2974135807a) (w 0x1ad43ff87c312b6 0x154c6e782b38392 0xfa604385511122 0xfa405382b30505)) (q (w 0x21c2a888910aa6 0x1c4c41780528567 0x4d415988551472 0xd452e85a514e2) (w 0x38401e856b087a 0x2f72070c0870626 0xf40708bbb14e2 0x7d201ec56b006a)))) (q (q (q (w 0x1f460040e18b86 0xace2a88283026b 0x4d621e85510269 0x345c12e8e3d125d) (w 0x71c3d48fc91e6e 0x15bc2b380350d72 0xfa62a9847708da 0x25457882b310a9)) (q (w 0xc5c07083e91802 0x161c46f856f087a 0x2f7453284b1062a 0x1ad43a5856b08e6) (w 0xf423b87210eea 0xc4c0438551006a 0xc44858a8c81c3 0x11cc2a885530172))) (q (q (w 0x52c03881748173 0x346404a818b0f9e 0xace04389570dce 0x2d40ba834d1695) (w 0x3b0c48589831982 0x2154150822b1b26 0x2e40a481070566 0x19f44228589038e)) (q (w 0x15bc2b385530d72 0x38418b803d11be 0x154418983150ad6 0x21c2d283fc8173) (w 0x25943bb8cfe8567 0x124c68780ed038e 0x159c01a80b90966 0xc542b583170ade))))) (q (q (q (q (w 0x2e604385510626 0x2bbc42a8d8d0015 0x3e42c4809715e2 0x11dc070838d0172) (w 0x25e01e847308da 0x37ec69382591d85 0x154435c8fc90f52 0x154c0e3846d08e6)) (q (w 0x165c63a82b281f3 0x1a0c04b81c701f2 0xc541c680b90962 0x10f42a885530626) (w 0xf423b846d08e6 0xf62b580e1062e 0x17ec35a8dc91145 0x2e60438926812f))) (q (q (w 0x38627c87cd0eaa 0x95c6fd806102f1 0x159c2a986b91e5a 0x21c24a40f98ade) (w 0x22ec08789fa87d3 0x228a22ec8331036 0x229c7ac88150c06 0x154c35c87a908ba)) (q (w 0x1544448843d006a 0x8ac159445d91be 0x71c22e85890c2a 0x29c423e840907fe) (w 0x154c35c8a5d0426 0x2eec01e856b087a 0x2bac11442b3806a 0x154c1598dcb0ad6)))) (q (q (q (w 0x33146ed88548453 0x1dd444181351802 0x154421e85530e42 0x3e45a5445d810e) (w 0x292c2c4860f0c82 0x8a433e845d108a 0xacc6e58551006a 0xd42f442298aa6)) (q (w 0x12c473b818f010e 0x8a41ba81c71506 0x15bc2b382b30716 0x8a601a803d0ad6) (w 0x1ae42f28ce30699 0xace04387210dce 0xbc0058d7119cd 0xb5415985db075e))) (q (q (w 0x209405585530d72 0x1f5a017cbd50aa2 0x1e40c4818b1f52 0x1c84373802f0012) (w 0x315c05488551a26 0x20941c58dcb1b16 0x2a0c1888a5d0962 0x84c102820b0422)) (q (w 0x159c2a885530382 0x2eec01e856f0ad6 0xbe0438229006a 0x2fd4422839b0b11) (w 0x35a44b28bc514de 0x154c35c800705a6 0x162203cc46b0aa2 0x2a65a38d950c1e)))))) (q (q (q (q (q (w 0x2a439087750f55 0x2d42054c0871a26 0x11f4205822d06d6 0x15bc2b385531b96) (w 0xace01a8bbb007a 0x1a0c03484b11a39 0x95431e8349068a 0x2a4538811f04ae)) (q (w 0x1ae442a82b300f2 0x159c21e85510aa6 0xd45dd856b0ade 0x9fc6bc80a680f3) (w 0x1ae419082a318fa 0x3b32054c2270aa6 0x7a44d5811f8b12 0x11f45ee83ff1dba))) (q (q (w 0x154c11380a91b96 0xd45dd856b0aa2 0xbc18c81c700f2 0x3462017c03d0452) (w 0x261470c4079810e 0x38445140a99bf6 0x25d442288550b4a 0x10f42a88775026a)) (q (w 0x154c0e0831911be 0x93c12a834f08ee 0x2e5c1b5822c81c3 0x287c0038943003a) (w 0x255c0708ea9018a 0x15bc01a825b04aa 0x11dc2c481c10632 0x4d676886ce81c3)))) (q (q (q (w 0x2f9c12883450a1d 0x1ae44a18301018a 0x215423b88df087a 0x8a601a856f026a) (w 0x74184833d12a9 0x2f9c0bc82611d52 0x7042b7856700e2 0x15bc09a8229045a)) (q (w 0x11dc23680350c3e 0x4d601a822c803b 0x4d411387e10a61 0x2b7c53241358aa2) (w 0x3ef419e84b10016 0x2d4464c817902fa 0x2d46838261026a 0x15ac2b78567003a))) (q (q (w 0x187c2c481c10632 0xbc070847708da 0x7601e80351776 0x20bc37383a1112d) (w 0x1a0c2d280870e42 0x5e40be814b0962 0x159c21e855116a2 0x8b401e856f0ad6)) (q (w 0x7414380c30542 0x11dc01a8bbb01c2 0x8b200ec03d005e 0xd4150825501f2) (w 0x98205ac477007a 0x1a0c11785a5012e 0x5f47d684b102c6 0x8b40388c9902f2))))) (q (q (q (q (w 0x11dc2b3843d006a 0x2d40548d91139a 0x742a9856f007a 0x21c017856b0d72) (w 0x25c1158974812f 0x2d40548fc90b0e 0x1ae40e08319003a 0xbc01e856f0aa6)) (q (w 0x1c843ba8cb2803b 0xe3c1d889a510aa 0x15442a985870b42 0x2547ae4097810e) (w 0x1c843ba8c0100fa 0x814105809715c6 0x237c00e81c70426 0xd42a88bbb005e))) (q (q (w 0xff200ec087087a 0xbf4430402f810e 0xa1c6c68d470392 0x256c01788a30c6a) (w 0x162435a87ff0f86 0x21c2a98551104a 0x3ecc1a38230805f 0x12cc24980ed02ee)) (q (w 0x15bc2b386b91b22 0x209417582ed05c6 0xbbc01e8551061a 0x25e043856b003a) (w 0xa0a054c0871389 0x273c42a85970e0a 0x5f40c7802f066e 0x127423e8a650816)))) (q (q (q (w 0x159c21e80350aa6 0xbac17681c50ade 0xf42a8830d104a 0xbbc34183cd0b4a) (w 0xbe04b856b003a 0x1c05acbcf10a9 0x12cc0c784930636 0x2bac538863d1cee)) (q (w 0x1a0c04b802f08d6 0xbbc17682eb061a 0x154c00e81c3038a 0x15bc2b585670aa2) (w 0x1d74439401d807a 0x229c40a88a3005f 0x25e422807a807b 0x1f8a061cde310a9))) (q (q (w 0x346c070c08706ae 0x3b64398035114e 0x271207cc22f1211 0x2140a680871a36) (w 0x4d646f88150aa2 0x1b6a0bbc08707c9 0x2c1420e81bf009a 0xa64089811918ce)) (q (w 0x1d2c3738775052a 0x1ad43908043138a 0x205468d8087010a 0x10f401a88a5114e) (w 0x7446f80ed0646 0x22ea021c5511122 0x14b46ec40ed9c3a 0x70412982591f92))))))) (q (q (q (q (q (q (w 0x1ae43d489cf038a 0x237c21e80350aa6 0x25a0bec04308ee 0x15442a981c11b86) (w 0x228c3ff87a5003a 0x237c390877502fa 0x25e043804308ee 0x1e9400e855100f5)) (q (w 0x1dd40be88a30ffe 0x10c23b88df0e42 0x24044d6418f810e 0x83c06289d71aee) (w 0x8543a483b1004e 0x63c422890f0ba6 0x742b785510aa6 0x5f4021847308ee))) (q (q (w 0x31604387210eea 0xe3c107852d1cf9 0x154c422890f0ba6 0x11cc00e843d0aa2) (w 0x63c021847711be 0x1c843ba8097018a 0xfd43f94043810e 0x1b743b78a891556)) (q (w 0x106c73e80490122 0x25e04387210eea 0x121c04b84b714c1 0x22944538655158a) (w 0x237c02185811122 0xd42a8843d003a 0x10c2c480870baa 0x10e1518e28803b)))) (q (q (q (w 0xccc162826b1599 0x21c1bd4097810e 0x5f604388ee818b 0x19da0c7c0870abd) (w 0x21c33c420f810e 0x85604386728427 0x18ba114c0870ce9 0x21c34a422f810e)) (q (w 0x986043869a8463 0x1a5a135c0870c61 0x21c2b042b3810e 0xc6e04386348633) (w 0x27da19bc087136d 0x21c5234375810e 0xe6e043875686f7 0x1ad21d0c0870fb9))) (q (q (w 0x21c47d43af810e 0xf960438712879b 0x1ada1fec0870ffd 0x21c54d43ff810e) (w 0x11760438c6e8837 0x241a235c08711fd 0x21c562446d810e 0x11f604388fc88e7)) (q (w 0x3a3a243c0870a91 0x21c5144495810e 0x13e604387f88963 0xc7a287c0871641) (w 0x21c3a3431f810e 0x14c60438b348a5f 0x2d022a0c087167d 0x21c0b74549810e))))) (q (q (q (q (w 0x157e043898e82df 0x1c222b0c0871581 0x21c3cc4567810e 0x15be04388f08ad7) (w 0x1b22adc0870ab5 0x21c4f7406d810e 0x107e043841e8b43 0x28f22e1c08713c1)) (q (w 0x21c3da45d3810e 0x17a604388588bcb 0xea1bbc08706ed 0x21c199403b810e) (w 0x17de04388028667 0x38ea007c087001d 0x21c2f04603810e 0x185604388da8bc3))) (q (q (w 0x39aa30fc087176d 0x21c370462f810e 0x18d60438a2a8c63 0xf4a0f2c08703c9) (w 0x21c5d443d3810e 0x19d60438ad08ce7 0x199a0cec0870339 0x21c49f4667810e)) (q (w 0x16c604385b08cef 0x6a233cc0870fcd 0x21c35341a9810e 0x1a5e04388708d2b) (w 0xbd2226c0870899 0x21c12542f5810e 0x4d609a8578810f 0x3bd2125c92910f5)))) (q (q (q (w 0x21cc45188a10436 0x1a9e4ad83fc8d37 0x8a235ac1c113b1 0x195411446b79bfa) (w 0x1b8626d856e8d9f 0xc62384c6a705fd 0x1a9c6664713887a 0x1c8602f8f168d4f)) (q (w 0x1ac435786171bd5 0xffc2c18ec88e8f 0x1ee473885dc8e93 0x3d7c44e475787fe) (w 0x85c2fd87568eef 0x1ae46d88ace8f33 0x1e663cc88a08f53 0x3ec0bd47ab8bce))) (q (q (w 0x33cc13a870c81f7 0x1ed6457859c8e1b 0x21823e6c5e70d15 0x1a9e0e488730d4e) (w 0x1f766f986390b39 0x1a9a3f1c10102f5 0x16243ee86a783d2 0x1eac2f38253047a)) (q (w 0xb0c0f2889c8fcf 0xfc26687210192 0x1a0c75582ed09b6 0x16c02a80050b36) (w 0x36dc79b869d0d46 0x8f413a87ab0b12 0x1f343508ad704a6 0x179c3f38d2f0812)))))) (q (q (q (q (q (w 0x1364285812e83cb 0x1ae40f28de116c2 0x34bc1c58491000a 0x1eac0f480090fce) (w 0x7962f38253047a 0x2184161c2c51c8d 0x224443983e50e7e 0x1eac0e481e903ca)) (q (w 0x7962f38253047a 0xa1c56b8fc30d49 0x16240f28df31a8e 0x15402f80050f56) (w 0x1a843518253047a 0x179c3f38d2f0812 0x1a9c75e41e58f9a 0x1eac2c487e703ca))) (q (q (w 0x179c129823d00b6 0x1ae4282857683cb 0x4ec42682608d3b 0x35b41d787ef114e) (w 0x98434e831c84c3 0x136c2b788a4863b 0x6342b5889d0aee 0x5e40bd80fd1532)) (q (w 0x1e6c34386b9063a 0x16f431c8f3712ae 0x331c2ce8d470b4a 0x16242fd857303de) (w 0x15402f80050f56 0x2a54119833b00b6 0x1a1c31086250812 0x5e612985e703ca)))) (q (q (q (w 0x18e46b081c90a1d 0x6dc42a80c9050e 0x8cc02d8055042e 0x10242bb803f170e) (w 0x5e455c8a950d72 0x1431087ab0b12 0x79434386250716 0x3cdc18585e704a6)) (q (w 0x1eac2c481791572 0x179c0f286870c42 0x17ec130403f84a6 0x3cdc186803f0d0e) (w 0x1a1c31081791572 0x16243d581e504a6 0xbb40bd403f8bce 0x5e455c8f37007e))) (q (q (w 0x1a1c19d8a950c42 0x94c02f805503ca 0xfe3d585e70b12 0x2e1a0bcc13b1149) (w 0x51635c8577028a 0x22943438f670451 0x169438683fd11c6 0x1eac2c4823f0f6a)) (q (w 0xfc12086870c42 0xffa01fc2530bce 0xe3c45089391c12 0x28141c383b5096a) (w 0x1fec2d28ac70716 0x8fc201843704ee 0x1ae4312845b0a42 0x79612985e7007e))))) (q (q (q (q (w 0x7be08389870299 0x8c452981451ad9 0x1c04381898d0f12 0x24e432a81ef0312) (w 0x3cdc07d8173114e 0x1e743868945114a 0xcfc2c481e50b16 0x9dc00583410676)) (q (w 0x8fc1c7807d013e 0x281421b8ac70482 0x116c20184110a42 0x1ae454a86250716) (w 0xfc12985e70bf6 0x21841aa832c81f7 0x2a943f188731086 0x1a84351821703d2))) (q (q (w 0x232c02a805f0012 0x373c0e48df500b6 0xfc35c85210c76 0x3ec343823d0482) (w 0x21da02ac5e704a6 0x24e202fc87908da 0x1b4c25a88a108da 0xe3c6e781c900aa)) (q (w 0x16c290843b0c76 0x90411e8df5000a 0x179c35c80fb0d0e 0x90202ac03f04a6) (w 0x188420486870a42 0x94c01f80551a5e 0x218202ac6b90bce 0x16e343887307de)))) (q (q (q (w 0x6342ae857d1139 0x10f410986a509b6 0x3d1c44f85a70636 0x162435c82870416) (w 0x238c1ff89c91146 0x3ee34288a507fa 0xc146e78a3504fd 0x3ec6c986850d0e)) (q (w 0x3e2207dc10700b6 0x3c242ff8add0772 0xd442c1891b039a 0x2e444f8f2f06a6) (w 0x1a6c14881c90b9a 0x22842c480fb10aa 0xf9439487551146 0x238c1ff89051392))) (q (q (w 0x1a1c43988a507fa 0x295c02d40fb8d0a 0x224425b84bb0ca2 0x2b7426d838f09ae) (w 0x173444f85830d8a 0x228c45085890d72 0x144c3e883ff120a 0x16e07d8685114a)) (q (w 0x227c07dc5a71b49 0x218434d88551e8e 0x16c0e48205199a 0x1ca445188a10b12) (w 0xffc48283e50e7e 0x1a1c4398685114a 0x7a434d885480b7 0x60413741458392)))))))) (q (q (q (q (q (q (q (w 0x1ca43aa82911a5a 0x7361f2821b07a6 0x34419981550da9 0x76c00582170e32) (w 0x7ec6e7827f1b1a 0x162c3428589050e 0x1a1c43988550392 0x24e442b889c81a3)) (q (w 0x5fc2a68fb51e7e 0xbdc35c81831cda 0xc6c21e83e5123e 0x1a1c43983ff1392) (w 0x1f6432f417f9146 0x194424c82e101b2 0x15842eb821f0c9a 0x344135817f0666))) (q (q (w 0x16742d185a5039a 0x333417d81c9002a 0x228c45085890d1a 0x1cfc162805b0cde) (w 0x1f441ff89c907ca 0x1a1c43986850a26 0x12f444840d18b16 0x1ae42d28cb70b1e)) (q (w 0x1364448417f820e 0x120435c838f097a 0xe143c041cd820e 0x310c4488489173e) (w 0x136c0e6858f0b52 0x21546d0817f0d06 0x333417d89e701b2 0x3e7c32886530932)))) (q (q (q (w 0x1f44068889f0b06 0x144c39f878b120a 0xb141f2895707fe 0x1a1445188a105ee) (w 0x34602d868710e6 0xe0422e8c051e91 0x210c622881482ff 0x67c0d081a7113a)) (q (w 0x20b40bf81a1831a 0x21cc34686b90626 0x22842c1866f0d0e 0x684416417f8d0a) (w 0xe0476387368343 0x6820d3c3ff0f72 0x5fc0d386b90626 0x344430805b1146))) (q (q (w 0xebc3a588a10b06 0x21cc34285130fa2 0x7ec72f417f8d0e 0x90c22e83811a6e) (w 0xc4418981c70342 0x36942c78019061a 0xffc3a5890502fe 0x228435c83af0b06)) (q (w 0x1a1c43986851146 0x5fe068886100b6 0x21546f98dc11085 0x1cdc69b828706aa) (w 0x1a1c43986850d4a 0x228c2ce8b7b0cfa 0x227c572830d038e 0x684342858902fe))))) (q (q (q (q (w 0x16c06888610626 0x2dcc42a41a78d72 0x69c0a281e911d6 0x1a1c35c83130342) (w 0x218402d88a30d0a 0x3460bf889f01a2 0x21e443b898110b5 0x5fe2278e50828b)) (q (w 0x13520d0c2c507a5 0x14a415941a79bda 0x1aca0e6c65513be 0x7478341db9892) (w 0xebc3a541e59a96 0x8c00540c5818a 0x3fc0b88f00840b 0x1cc05f8d3c81ff))) (q (q (w 0x52201bc03718d6 0x1ce039877b01fe 0x3b8205fc55108f1 0x329c32340ff8366) (w 0x2f8a0a4c5c50c32 0xbdc4ed417188ea 0x1a1c71942318382 0x368c53e86b2847b)) (q (w 0x37041b983d10796 0x9060e28a1b0c32 0x9860e2836d1a75 0x63478289a11879) (w 0x3a5c2e281708637 0x8c447989350c32 0x5c401a831a82e3 0x76c6d541718462)))) (q (q (q (w 0x14d4359866114e2 0x76e1b98619006a 0x199c118c2c510e5 0x36541518a248637) (w 0x162418d831d8382 0x8f43598bd10ca6 0xc6e1b9861905ee 0xc6c0b881490a6d)) (q (w 0x10f428e83768293 0xc6c0ed81710292 0x76e1bd889c8293 0x1a14120431b89b6) (w 0x9060a483731b46 0x162429b8b6916c5 0x5241b98da30d0a 0xfbc439432d8c32))) (q (q (w 0xe16269810706ef 0x205444188250a91 0xf2e4d38a330322 0xf2c44e84e311d9) (w 0xbdc25a88e7087a 0x9046d186b902e2 0xdcc19686b30ca6 0x22421e5c1490c32)) (q (w 0x1ae413083cb070a 0x19ac25182411b46 0xcb43598149038a 0x524452861906e6) (w 0x9046538ea08483 0x14ba0a4c14902e2 0x24b439b42418106 0xdce3438872865b)))))) (q (q (q (q (q (w 0xcb60a481710659 0xd542b0437386e6 0xf2e0e9850e870b 0x74c1e8c28b1e99) (w 0x7041138bcc87a7 0x100c1e988548807 0xbdc31486a5194e 0xaf41fe87a50486)) (q (w 0xdb472986530c9a 0x1f4c0b8861910e6 0x105479043d387fa 0xf4a204c7fd1672) (w 0x161c204866f1a06 0x11d61a7873687a7 0xf4c44f44b79b46 0xf4e1b98171096e))) (q (q (w 0xe164e18385108d 0xf943aa81710bed 0x102468644b787a6 0x18643568da30ca6) (w 0x1f4c1c284b708ea 0x161c1e982c507fa 0xe161b9814902e2 0x15b435884711205)) (q (w 0x16e45818f6f0b12 0x21d21e9c619063a 0x1aac28e85bb0632 0x238c3cd82290ca6) (w 0x21f427d874f0ea6 0x13ea204c6410b4a 0x102225bc22911ca 0x95466c843d065a)))) (q (q (q (w 0xf4c6d18261069e 0x5c430c82f7070a 0xbe20a4c3730292 0x1b120b8c2fb1d76) (w 0x6647bc426189c6 0xd4690882d0fae 0x16220ccc8f30f4e 0x19fc50d432d982e)) (q (w 0xe1624f848c86e7 0x14ec65182350b11 0x16242cf43d38416 0x8d408f440991ee) (w 0x2baa08fc27f0506 0x9fe15382a31ce6 0x30fa246ca070015 0x34dc45644bb9726))) (q (q (w 0x1316262895689b3 0x14a65a38545174d 0x14de1c485bf14b9 0x14ee51d898d0a25) (w 0x8ba2a4c5fd0e91 0x136c10a422f887a 0x15ae0e48e8a8abb 0x11f22b6c12d0755)) (q (w 0xa4c120417f82fe 0x1f40838ce28483 0x327c2aa843a8527 0x167e2658c5301d2) (w 0x15540c68cf91269 0x167c26581070152 0x41c05445a980fa 0x1e9a2dec07d0b77))))) (q (q (q (q (w 0x1442de818d02ea 0x1284252859f00b2 0x314c074800b0b52 0x20c05440598996) (w 0x155402c843a8b3f 0x3d642cf881480b3 0x1a922cfc1070252 0x18c14082871eb2)) (q (w 0x3a42658c530016 0x164094859f10aa 0x132c62980e90c6e 0x314c005459f80b2) (w 0x21ea2d4c0e90996 0x1b426c45bd9a6e 0x215474c84a314ca 0x247423484630fca))) (q (q (w 0x155421c828508ce 0xc1409484cb18a6 0x18c2d4859f0132 0x1661e780590b52) (w 0x15e02b806102e9 0x16602c84cf079d 0x2312033c1af00cd 0x20438344639ee6)) (q (w 0x1b9c453852310e6 0x255c235849b102a 0x1f8424344d988fa 0x6f46548d6d113a) (w 0x1f0408388dd02c6 0x37445fe812f000a 0x280c439416381d2 0x2dac381895b10c2)))) (q (q (q (w 0x2d9402c87c1020e 0x10f44e8816310aa 0x3a402c812f0e56 0x2d8425084a50716) (w 0xf3c2aa84cb099e 0xf9c382843a82c7 0x49c49a85550016 0x133c074810702c6)) (q (w 0x3a47494163879e 0x312c4394487879e 0x11ac4538523105a 0x34083841b08fa) (w 0x32b421e8b65113a 0x164243812f02c6 0x361e7855501d2 0x244466985e30d55))) (q (q (w 0x356c235459f8d0a 0x10ec006859f113a 0x32b4011843d08d2 0x374402c8487025e) (w 0x133c5b084a101d2 0x58c1e785550996 0x121c68f400d98a2 0x58c5f9889d001a)) (q (w 0x361e784cf0aaa 0x1afc050896b1d95 0x58e2c4855519aa 0x7dc050896b1901) (w 0x58e2aa8cb902c6 0x71a0fbccd503ed 0x7846a78be91d2a 0x7de01481f7035a))))))) (q (q (q (q (q (q (w 0x19c0fb88f30ad1 0x274404c843b00c2 0xa40978aa902c6 0x3a402c81071972) (w 0x12941c5800d0b12 0x132c2678b610942 0xa12014c3cf0aaa 0x1c420b1c0a112d6)) (q (w 0x10ea033cb6b00ce 0x1460ba805700a2 0x15e033818d11e6 0x62c430809710e5) (w 0x255c37380570296 0x14097816310aa 0x128425280e9020e 0x155426584cf16c2))) (q (q (w 0x16400683cf0052 0x2c01189d48053 0x341e78555099e 0x10ea014c0e90052) (w 0xfac074800b0046 0x132c2678b610716 0x3402bc3cf0aaa 0x23cc0ad8050801b)) (q (w 0x2a444214067831a 0xebc3a58097914e 0x58c3438b7e82c7 0x10ec20d814b00c6) (w 0x1420b1c0a900fa 0x106c0a58163027e 0x34002812f00ce 0x2d8425284a10052)))) (q (q (q (w 0x155402c80e9020e 0x361e784cf0996 0x15da014c0e90409 0xf3c265855514c6) (w 0x1aea028c0e9001a 0x10ec2aa82850bde 0x3d641c040678aaa 0xebc3a5846706fe)) (q (w 0x313c093806710aa 0x314402b80290872 0x341e784cf0aaa 0x128409f81348053) (w 0x132c028846714ce 0x14097800d079e 0x3607480590052 0x2452014c21b083d))) (q (q (w 0x1462aa84cd09fe 0x118a02bc5510161 0x16611482130caa 0x186c4e0860d1bed) (w 0x1ad46fb40679382 0x49e32a8f0881d3 0x4d61a78b23068d 0x46c01d88d314d5)) (q (w 0x3466541638326 0xd3c0f9400d9602 0x5d61c084fb050e 0x182c2548c1516b9) (w 0x66c352418b801a 0x81648283fe83ef 0x25ba1bfc5030019 0x6221e7c00d1192))))) (q (q (q (q (w 0x1d5448f83811c46 0x121e03e833688c7 0x123a252c7d512dd 0x424724448f8992) (w 0x14b46398eb68953 0x1a242c444c98d72 0x2ab412a82b08997 0x20a449b88808563)) (q (w 0x79c653827c899b 0x1f4266809510aa 0xfe44ab86e7030e 0xa846c744cd8042) (w 0x7de14e81f6899f 0xa762c789a90ca1 0x15a60c388d30701 0x84c10786591675))) (q (q (w 0x24847a281f48b3f 0x16fe11a8ac28b53 0x3a643eb84791eb1 0x13d627a837a88f3) (w 0x13622f1c1c11f71 0x130226cc46b09c2 0xde40bf45e7999e 0x17be69b888a82ff)) (q (w 0x236049808d0da1 0x9cc570804b1dd9 0x35c16d8c69011a 0x230417e82f915da) (w 0x17bc69b88691416 0xffc4bc83fd12b6 0x12c0c3408d8e6e 0x31c477687a104e6)))) (q (q (q (w 0xbf406b82db18d2 0x256c4bc86e706b2 0xffc4ab873715da 0x21a41318a0b07fa) (w 0x247419640939182 0x332c1d3849f0a12 0x2abc2a5883500ae 0x1534083810d1122)) (q (w 0x255c37388690152 0x3bb416d86d880af 0x9a404482fd05f2 0xa2451c828b00ae) (w 0xff439b8aed12b6 0x24c460886904c6 0x163c1dd821480af 0xdf417940938b5a))) (q (q (w 0xcb63438dee85e7 0xa1c439834f1a71 0x1ae41c08bab0e6e 0x10a1acc3e50eaa) (w 0xdf635c8d971c9e 0x330a24fc4e30d8d 0x152e35c8d67141a 0x258a2d6cf7d038d)) (q (w 0x52c2df42f385e6 0x16fe2a6878300fa 0x17be0e38e391afd 0x17de006850b17d1) (w 0x17fe659877512ad 0x3f0207cc36b01f1 0x542310cf451ed2 0x2b2c29886e704ce)))))) (q (q (q (q (q (w 0x92c425887b12ae 0x1ecc2da4531816e 0x27f47a7850e8c4b 0x22ea287c3ff12f2) (w 0xdc03946378b06 0x33401b80ca80e7 0x188a01bc4671926 0x33dc2bc40cb9d46)) (q (w 0x6c406584678afa 0x188e2a98c908197 0x1ce22dfc6890b7d 0x15445474639871e) (w 0xdce17783728c77 0x361a323c1650fc1 0x1a1c596465f8996 0x19f6342894c8cd7))) (q (q (w 0x3c1233fc5531df1 0x1a1c2f7469b9ea6 0x3e60e280f88bdf 0x3e5a34ece7b1b3d) (w 0x1a1417946a188ca 0x1a8e0048fc685e7 0x320b9c00902e5 0x1bbc39946a79842)) (q (w 0x1d5439481870d57 0x1ad64ab83e50dce 0x23cc3d38dbd0fad 0x35bc40f46bf831a) (w 0x1b562ef88b28d8f 0x2622380c2c705fd 0x3692382c6a51ec6 0x192417d4205840a)))) (q (q (q (w 0x724236420f841e 0x7a404f8c888c93 0x7a415487a28e33 0x6cc72c84ae8e43) (w 0x1c51f472b80e2 0x71c150815e8e73 0xc3c18581b5019a 0x1b341fc801d0062)) (q (w 0xebc3ae874b102a 0x229c43988a306ae 0x2e620afc739006a 0x12c44504753824a) (w 0x108c3a9882c8ebb 0x224400389570dce 0x1d4e2a988830aa2 0x2145cc81071a81))) (q (q (w 0xa0c68d8815050e 0xd5c3a988551912 0x7b445388731106 0x1ce42a98035000e) (w 0x346c558475382be 0x79c1418c89050e 0xae45df875c8f03 0x164a3aec3091f0a)) (q (w 0x1d740e48271153e 0x108c1ec882d024a 0x1e0442a8e89012a 0x1b9c3ba8979120a) (w 0xd5c1c9895707fe 0x1ae44538883113e 0x224401a8553003a 0x1d4c0af87390aa2))))) (q (q (q (q (w 0x108c413415f90e6 0xac4257473990de 0x6cc39580710066 0x108a019c1c5000e) (w 0xac6447883917be 0x8a42c085a50b39 0xc2432a82b90c9a 0x20b41898125114a)) (q (w 0x1f7c37387d30846 0x220c1d7895707fa 0x154c01a88a71122 0x32aa211c1ed0aa2) (w 0x1cae0f6802b11ba 0x38e41508d1b0d49 0xa1c1e9872b0612 0x154c2118855023e))) (q (q (w 0x47e0f6815f0aa2 0xf9448f83f916e1 0x154c083812503db 0x78c0128c54824b) (w 0x6cc11641e3803e 0x38e4108830f019e 0x27e40f183091d3e 0x2bec1c38405149a)) (q (w 0x57c00e80350d72 0xf94394812504c6 0x47c2c3853d042e 0x12ba0f1c553000a) (w 0x8b44fc8e910366 0xcf4105830f0c8a 0x8ec1668e3915fe 0xd400380050612)))) (q (q (q (w 0x494131815f003a 0x85c2a983e50e52 0xa1c3988d128423 0x26cc136827302ba) (w 0x8440e4801f004a 0x1429e821703c6 0x57c00e86b9000e 0xf94394858704c6)) (q (w 0xe020f1c553023e 0xc3c0748f9907f2 0x78c11f8b8b0416 0x98c0af8035000a) (w 0x78e08f83af0e96 0x5740cd88d70d8d 0xe041a783490cce 0x1ae40038005018a))) (q (q (w 0x1d2c0af801d006a 0xae40f18a59075e 0x82e08f81250612 0xf1c1ea816b1729) (w 0x385c2e8877b02ba 0x14321864500ce 0x154c00e8035000e 0x2f4105416b8382)) (q (w 0x98c0af816b1f32 0x78c52c83e50e52 0x47c2a981251106 0x9c40278cd6817b) (w 0x2547448b9b04de 0x2244333839305c2 0x220c05e8287018a 0x1ca409283090572))))))))) (q (q (q (q (q (q (q (q (w 0x255c3c5877507ca 0x154444f81e30486 0x31a05ec553023e 0xd24689815d0366) (w 0x3cec12a825704e2 0x1ae40038005050e 0x1ca4131815f003a 0x3cf2063c55307ca)) (q (w 0x5ae064873104b6 0x9b413882171a26 0x7435c8007000a 0x154c1f2872902be) (w 0x3e6412f8f9c8417 0x7468980c9019a 0x140b540cd8aa6 0x57c00e86b9000e))) (q (q (w 0x9746a1834482d7 0x85c0b58a390c86 0x31c10580cd04e6 0x2f40e4801f004a) (w 0x98c0af801d0d72 0x78c08f83e50e52 0x154c00281e31ec2 0x2f608f858702be)) (q (w 0x1400f80250c65 0xcf4019822c803f 0x27e400f83090626 0x85c79d82530c86) (w 0x494131801d006a 0x3d8418883e50e52 0x47c2c380bd1cc6 0x7e002855302be)))) (q (q (q (w 0x97c64d81b302b9 0xaac32186451c2e 0x9600e8007000a 0x8b4725814b0999) (w 0x43c409403384c6 0x947ac85cf100e 0x1ae418981ed0066 0x398c1888551006a)) (q (w 0x7c2a9815f017a 0x133c03e8ee6803f 0xc8411388df050a 0x1dd400f885503ce) (w 0x47c2a8815f12ae 0x241405688de804b 0x398c08f855107fe 0x26c6444033804a))) (q (q (w 0x41c0a5841a8137 0xc2c18483471eb2 0xa9c0e38e3905d6 0x79c04d86b90506) (w 0x3a41668eda817b 0xcc05e80230612 0x57c01a80251cc6 0x7c42a81e7023e)) (q (w 0x47c00f88551432 0x7e002855302be 0x21ca011c10f100d 0x1d2c45380259756) (w 0x4b46304033875e 0x31e6918530817b 0x20d2066c3dd1839 0x67c0cb88ad1dc6))))) (q (q (q (q (w 0x3c205bc0b70a86 0x147409d40e9870a 0x21e0438748823f 0x255a092c5fb0e91) (w 0x2baa0afc39306de 0x266a0b5c207173e 0x3b120f1c54b0b2e 0xbbc0b541ed8d72)) (q (w 0x93412a83488417 0x1f42b442118d72 0x26743a084fa845b 0x8cc71c8a40847f) (w 0x90e4ba81e9044e 0x1b2212dcd5515d1 0x724231425d8a3a 0x218403c82fd10aa))) (q (q (w 0xf9439f81371f6a 0x7fc079813884bf 0x54c76a86790de2 0x1a64439864708ba) (w 0x13b41a7824903ce 0x3c1c084fb08c6 0x215404580910296 0x1ae403c80a90836)) (q (w 0xebc37a874b07ca 0x39a412f89570dce 0xdd421f879081e7 0xd5c27a8b0f0a8e) (w 0x22946ad88730c8e 0x1ae418689ed09f6 0x1f7c3cb874b026e 0x39a412f814b075e)))) (q (q (q (w 0x10741f9847c8273 0x7fe4ab8775087e 0x215c3218e171cc5 0x21cc20e8287087a) (w 0x26540aa804d0702 0x52c08581371ab6 0x319433942ef8306 0x186470b88a710e6)) (q (w 0x190c32285c7038e 0x20545508f31114a 0x5f40d488a3087a 0x4e40ff82ef1a8a) (w 0x1e5c3a5814b0306 0x97c4ab8775075e 0x3cc08585551cd2 0x6a63ab88a08273))) (q (q (w 0x7a43cc42ef8bf6 0xaa463b86431d36 0x228c21e88a71912 0xcf66a2817d0ce6) (w 0x14b4453830d1815 0xa1c1a7851d0a46 0x10fc1c084fb08fa 0x12a419e8d5b132a)) (q (w 0x1f4045885510a2 0x2c140c38ae1102a 0x1ae4079810b0272 0xebc3cb874b026e) (w 0x39a412f89570dce 0x4de1568bc281e7 0x4e616582db09f5 0x3cc12fc3131059)))))) (q (q (q (q (q (w 0xcf642b8e7c855b 0xdbe65386450a5a 0xdd67c282270b85 0xe3c4ab877506dd) (w 0x214064881486df 0x944322833d00fa 0xf240e3836f049a 0x1dd420783b30786)) (q (w 0x3261c7830b12ae 0xeac0f380271649 0x32618580b10192 0x3cd21b7c6b906e9) (w 0x227c43988a1064e 0x255c37381870e6e 0x229a1bac3fd0fa6 0x3cdc33486ad06b2))) (q (q (w 0xdd403e852d0346 0x71c65384810d72 0x7b464641a38162 0x329c0d18fc90456) (w 0x32426a836f038e 0x161c1d7874b0616 0xab473485550d72 0xc3c09485510162)) (q (w 0x3d40758b2a8193 0x17ac5cb80a7135e 0x373c33486ad04a2 0xd3c4ba82430506) (w 0x1ae43528737050e 0x71c75681e90aaa 0x4a44a8830f130e 0xab406485510162)))) (q (q (q (w 0xa840a380ce8193 0x35b440a81af00e2 0x147405886b917ca 0x111c1858a1b038e) (w 0x136c235837b087a 0x39a42a8830f0192 0x1c6079882d055a 0x3adc14181c905f9)) (q (w 0x229c42181af0a72 0x147438385230a4a 0xb1c17d40c98936 0x60c40a80c90da2) (w 0x1f4042808b0122 0x39a4079882d0162 0x52c1f2873f0aa2 0x45c0888ca08193))) (q (q (w 0x32405481ff083a 0x11ac4ab87750936 0x1c12064ce6908fa 0x3aaa067c3e50e7e) (w 0x60c06788731aae 0xeec4528e7d00fa 0x1ae40a580c90a8e 0x39a4079882d0162)) (q (w 0xebc3cb846b0aa2 0x3aaa064c9570eea 0x3ae2a880b118ba 0x85c45087491515) (w 0x170c30a83f307f6 0x3ac45285470ec6 0x3cc41680b10d72 0x1d2c2a884b51cd2))))) (q (q (q (q (w 0x255c3ba83af0f2e 0x1d9c235847d0936 0x194c35788a681d7 0x2674318834f0d22) (w 0x12240758873058a 0x1ba435c84b5102a 0x11f424d851d07ca 0x4447348b0508d6)) (q (w 0x1b9c0c3807d0836 0x22c36e878512ae 0x106c0c381170222 0x255c3738e690192) (w 0x2182064c07110c2 0x2f0c0e340eb80e2 0x3d415381c681eb 0x152c10b81a881eb))) (q (q (w 0x4a62fd85871446 0x1ae470b89ed01e9 0x10f440a82a90c86 0x105c75a852c81eb) (w 0x228407a814b030e 0x255c373812903c6 0x17ec32283ff0f72 0x111c40a82a90c86)) (q (w 0xa7a07ac857087a 0xbe41a8835303f6 0x3aaa094c4fb15da 0x229454e8a2304a6) (w 0x3d443982c50252 0x205415486430c8a 0xf943a5873f10ae 0x111422380eb075e)))) (q (q (q (w 0x2c413180c9087a 0x15540798071105a 0x154444e8e690aa2 0x3262a8889c80e3) (w 0x322075c10d00f1 0x29dc038c071033e 0x3ce5c78c6a8193 0x14648980510019)) (q (w 0x21d207ac19f1151 0x381c1424147833e 0x136c00641a38506 0x294407985788353) (w 0x268c65940f380e2 0x78e7368560835f 0x21520f6c1931079 0x27c42a424384fa))) (q (q (w 0x189c3768eae84a3 0x9f62bf85f1165e 0x69a142c2a910a9 0x3cc3e741a78766) (w 0x11e4282857d14f2 0x3ce3f4818d00e2 0x5f2150c021029d 0x3ae46ee84c30772)) (q (w 0x24463242a78a46 0x11ac4a4856e855b 0xd663438bb085f7 0xdbe025804d0bc1) (w 0x210c45381a51139 0x1a60348e1a834b 0x22421bac22710a9 0xc8442a438580e2))))))) (q (q (q (q (q (q (w 0x20b427283848643 0xf2603885568777 0x3dc21ddc3bb1139 0x2a403c814b00fa) (w 0x297a1e9c6b90836 0xc341eac82d00e2 0xebc3a58024880b 0x103e01a8032804b)) (q (w 0xf4c0e344238776 0x71c034896487a7 0x7c01a8a870296 0x108c18889570dce) (w 0xeec1c283d5080a 0x1ae44f64069905a 0x255c3738a8687ab 0x2152202c0711122))) (q (q (w 0x3adc6c044798b82 0x6541e98855102a 0x1f44308883102e 0x255c37385530152) (w 0x108c202814b07aa 0xeec0388069104a 0x1a64168197105a 0x3a0cac2110c85)) (q (w 0x9741bd400f808a 0x97614383808423 0x21521ddc50d10a9 0x2b2442a43d38b86) (w 0x1e2410784c0880b 0x179a107c8e312b6 0xee4009804507ee 0x106c054837b0f16)))) (q (q (q (w 0x1a5444e89570c3e 0x1b9c3a5800e8027 0xebc20d80a90dee 0xe14087800f92ae) (w 0x3d140e3406980d2 0x1c1a1dcc45f085e 0xfe403443f78efe 0x2ce059885480d3)) (q (w 0x57a034c0691059 0x120c0458187009a 0x1dcc5558443097e 0x11ac08c891f0f12) (w 0xf941fe83ff06f6 0xe120afc3930c06 0x7a423143f98eee 0x378c6ff89748847))) (q (q (w 0x71c3528431050e 0x7a418789510346 0x41c7b680690162 0xfe41c283c90026) (w 0x10c418980688863 0xf561ea8abe8887 0x174a254c31500d1 0x218425481c70456)) (q (w 0x12fe034831707ca 0x3efc0e4823105fd 0x1cfc43084a9038e 0x8c6054807d07ca) (w 0x8c21eac6b907a9 0x52c03e83d5097e 0x110c058841b0152 0x5340348431062e))))) (q (q (q (q (w 0x4a118c0710886 0x1cfc5014431829a 0x4d609a81cc8887 0x2292118c7e90461) (w 0x5d4453420f841e 0x46c107874f1756 0x1ddc44841759122 0x355472e89248953)) (q (w 0x84c47c8ccc897f 0x3e1403442138b4a 0xe4c5558bbc8983 0x1a2261cc97088a) (w 0x3d5c40c44cd9d56 0x33c2a644cf90ca 0x255c37388651746 0x135608d8a02819f))) (q (q (w 0x161c276cd970981 0x1ae403480b10462 0x1ddc0ba886089eb 0x13d41c2807110e6) (w 0x8c42c38d97099a 0x133635c80690162 0x133411a8d490771 0x1a405883c91b2e)) (q (w 0x133611885870d72 0x12fa27ac30f00d1 0x71a25fc6b90456 0x228a185c30b09ea) (w 0x53450b44f58c5a 0x1304038887310c2 0x161c1e484cd097e 0x143603480b10462)))) (q (q (q (w 0xd64375803102d1 0x2a9c1b482b70b52 0x10bc21281c318e6 0x117c1dc85f3124a) (w 0x12fc260850d046a 0x2c435c83c9099a 0xc6118858700d2 0xe4c68a89490b25)) (q (w 0x1f42d28cc482d3 0xa8c1c981690b26 0xee6118889e86b3 0x19142d282051141) (w 0x94c0e48c7d085a 0x2c41518cbb1b36 0xc4c018823100d2 0xee403483c90982))) (q (q (w 0xf2618988a48773 0x1c444880cf10ed 0x1a475583f8819f 0x22447b6801287f3) (w 0xfe61dc807107f2 0x1dd41ac82051111 0x10961fe87a512ae 0x1f468a89eb0151)) (q (w 0x33c21281c90506 0x16944ab87751122 0x94c321843d0c82 0xfe40e082a30662) (w 0x8c401880690162 0x2e8a067c3b900e2 0x228426c8fbf1c22 0x1ac40678a49085a)))))) (q (q (q (q (q (w 0x169421e847d0a3a 0x94c12786410c86 0x1e940e082a30662 0x2c435c83fd07f2) (w 0x2244018823100d2 0x33e44e80710772 0x70623681c91911 0x2a40a5807d07a9)) (q (w 0x6164ab86e7030a 0x612127c2a30805 0x2c42548317029a 0x10c4058c07100d2) (w 0x1c406783b91122 0xf2413088a2819f 0x33c0348891113e 0x61644e80710462))) (q (q (w 0xf7468a80910eb1 0x11142618aab1736 0x94e64b8393118e 0x3d8c022844b0905) (w 0x1e0c16181d70ca2 0x21cc43082c50a9a 0x1b9c1d788a10b06 0x1f441f2873f12ae)) (q (w 0x228c448889f0a26 0x8c401880cf030a 0x113c235403180e2 0x228c01884e103af) (w 0x22740388891019e 0x224421881850162 0xc63f48071030a 0xaa46448bdb0c89)))) (q (q (q (w 0x41c21183e48163 0x10241be81c712a2 0x33e018855300e2 0xbe453802f1029) (w 0x20541ab844902ed 0xebc3a588a30d9a 0x61663a8f8482ef 0x237c1c288a702ee)) (q (w 0x1a403881e9019e 0x33e0188553006a 0x52c7c2860f0329 0x18720bbc06915c2) (w 0xbac5954195819e 0x1f8408380fd00e6 0x2b845c281770296 0x2fdc0e381b510aa))) (q (q (w 0x220c034830f003a 0x1b9c0678553032a 0x2152039c03112ae 0x1cc1f280cf08aa) (w 0x161c35c84ec80e7 0x1dbc1f040cf80e6 0x3f602686dd07e2 0xe1474481191a2a)) (q (w 0x2b845c2809501aa 0x1dd437385d5113e 0x33c42a807312ae 0x33e01885531106) (w 0x154c034825b0615 0x161c06785ed02ef 0x3e12039c03100e6 0x318a067c0691c2e))))) (q (q (q (q (w 0x1f2c453811918ce 0x12c32180cf1122 0x3541388273050e 0x2b8404a8b850296) (w 0xebc3a5885500e2 0xf9439489570dce 0x14a40e481e911be 0xd400e80711a8e)) (q (w 0x1624018801f0aa6 0x70440a40cf80e6 0x2a460488a100fa 0x103c01841958726) (w 0xa8c7748358836b 0xe140da8f85044e 0x255c3ba889f00d2 0x70606783fd0f4a))) (q (q (w 0x5a470b81c90475 0x190c3228385036a 0x52c08385e9050e 0x21545708095170a) (w 0x1dd43d288df0382 0x255c1f283fd0dce 0xc400e80cf113e 0x2547cc8270819f)) (q (w 0x7a442a83e50e52 0x1c40b4cd470392 0x1cc2c4801f0aa6 0x70601880cf11be) (w 0x1a4113c31300f5 0x1e9446f80711146 0x1cc0e080cf07fa 0x2d1476b40738062)))) (q (q (q (w 0x1f4221880f0552 0x2a43888c0910c2 0x1b9c1f2801d00d2 0x3db4039803112ae) (w 0x33e03880731122 0x1b9c06785bf10c1 0x1c4039889112ae 0x33c0778854819f)) (q (w 0x1c403989570dce 0x153467a8aec8383 0x1c4448886d0236 0xf9439f89570dce) (w 0x22941d787df0d9e 0x1694018803500e6 0x16245c8852915ce 0x1c42a980350382))) (q (q (w 0xc42a988830062 0x3be03880ee8383 0x33c44f8f6d0329 0x255c37380ef10aa) (w 0x70403880731122 0x33e01885531106 0x229c43085bf0049 0x237c0778855006a)) (q (w 0x1c444889570dce 0x120a012c03100e6 0x310c26288e10782 0x177c20c841707b6) (w 0x20542fe84c9042e 0x2440a581b51142 0x15343c18c090116 0xebc3e188610236)))))))) (q (q (q (q (q (w 0x215428987b70f16 0x228c4ab86e701de 0x33c01888df004a 0x229c03880731122) (w 0x3e12012c031006a 0x740128d1b17ee 0x612039c0690062 0x154c034807103d2)) (q (w 0x1db443940cf8062 0xae474e88a481df 0x259c725834d0622 0x85c6a3858101de) (w 0xa44138826f0392 0x228c0678855012a 0x1d2c35c87cf1a36 0x1ca428987d1075e))) (q (q (w 0x1c4453801f07ca 0x237c01a8553004a 0x9ba067c03100e6 0x3a2414883d91f9e) (w 0x215404a889f1146 0x237c067858702ee 0x255c3ba86b900e6 0x1c444883e50e52)) (q (w 0x19542ae40738062 0x31ac45285a50afe 0x1c45c8852915ce 0x16242a98035003a) (w 0x9bc16c89f4819f 0xa1c798809503aa 0x7f4058864510aa 0x11b42c781c90b4a)))) (q (q (q (w 0x227c1c985831736 0xebc3ef801d019e 0x1ca44ab878b0eea 0x22841fe87a507ca) (w 0x5a2058c5531106 0x2c44418589003e 0x154c45387cf1a36 0x1c44488073006a)) (q (w 0x89c0188025031a 0x346c44180b11146 0x1a403988a70f9e 0x1e940c68553006a) (w 0x1c4012889107fa 0x31ac0f2401f8062 0x1a415488f50de6 0x145c5d2857e80e7))) (q (q (w 0x21cc2738134819f 0x229410784df1406 0x21544ee814b019e 0x156403486b900e6) (w 0xebc3f783fd031a 0xf9439f89570dce 0x7c45388610236 0x7401a80711122)) (q (w 0x154c4418d1b0f9e 0x1ce01280310326 0x31ac2fd8ba702f1 0x136c2bf85f10a3a) (w 0x1ae4039858716b2 0x46c4ab878b031a 0x224400f88a710c2 0x1f3c00e803500e2))))) (q (q (q (q (w 0xc42a98883004a 0x145c29b885280e7 0x33e01a801d00d2 0x15fc15e85b3023d) (w 0x137c26d8af90452 0xff4452820f0caa 0xf9439f83af0fbe 0x14cc13e40ef8236)) (q (w 0x145c067857f0b0e 0x346c03988a301de 0x1a435c88a70f9e 0x6342a98035003a) (w 0x218403888910062 0x1462039c025003e 0x33c2bf889f145e 0x2c445180ef0a2e))) (q (q (w 0x1f3c68d88a11106 0x7c4308073114e 0x154c01a801d00d2 0x22441fe87a5031a) (w 0x760188071004a 0x106a00fc11b06ed 0x58c4214025829a 0x3bf40b8403190c2)) (q (w 0x9cc50e8270806b 0x1c62e28c6a80d3 0x1ce0f489510345 0x21cc4218355047d) (w 0x61c03e807310c2 0x255c42a81070dce 0x1f844798ae10836 0x41c03e80728163)))) (q (q (q (w 0x255c373841b030e 0x111c3908814819f 0x3be00e8bd3087a 0x2c4c2758aab0f21) (w 0x378c1c780ef161e 0x1dd43468bd30b12 0x744ab879b0a8e 0x47e5d588a681df)) (q (w 0x227443988a501de 0x1eea077c3e50eaa 0x534223813589b6 0x9241f781290b3e) (w 0x1a942a382c509f6 0x227443988a510c2 0x594314858b01de 0x1e6c3ba86e70162))) (q (w 0xf9439f875512ae 0x7413183af0fbe 0xd4425b40b18fd2 0x1d8c63485b50cae) (w 0x5436e86d10f66 0xef8516 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,220453289410566),(6,127008090284239),(7,48380659310614),(9,1008854700881346582),(13,9187564045425673248975),(14,223),(15,12482961463),(16,963884132261617799),(17,684626314036174864),(18,117659958247450),(20,3948067134974747598862),(23,138550948528241),(24,100066027823163),(25,16912957472),(26,767553653994712006260964032552),(27,68009715026031669142495374),(28,16980385979),(29,21475319837),(30,138554572750992),(31,138004615774379),(33,1085496714558021798),(40,1040449725315358862),(41,1950190589711351855),(42,16846266539),(43,74962256185607575356956704),(44,113648325319804159288877160),(45,139105067270384),(46,8892371098751481864399),(47,8634112156669644849190),(50,8191291231262745960587),(51,76171477306276165736333480),(52,91282754872004453815599118),(53,139103321661585),(54,9150621010532305518689),(55,299616854535100679027463176198),(56,9187564044325758935197),(57,1040432130981806222),(60,43433863675926),(61,108208011494538642077917263),(64,14352854951277199802385),(67,37480648475195075696345126),(70,74962256289203565623631904),(73,113652235457531251960594505),(75,175938773155872),(77,1085463728604979335),(82,67103057766500568564629638),(84,2147663886),(85,117659959230615),(86,108208011521562439939965007),(87,136903090692231),(88,74962293187205208544239695),(89,1121528812326428718),(90,569514684466392648589430013998),(91,131956294418465),(92,175929444237359),(94,968387731620216967),(95,123709487816849),(96,307042983687456023622700843014),(97,1040455772025577518),(98,491568),(99,1080966175620202543),(100,14429577351),(101,1013431975841865881),(102,13355924648407215857675),(103,1040432130980839450),(104,16980599024),(105,15975443350224640409617),(112,8389091360),(115,8486475169636828995731),(116,65592121722282586550730899),(117,355814610286411801),(118,9150666053128802877545),(119,11053855112893905863993725540120989920381892706314),(121,1761313),(122,126458870415393),(124,1058448728984494237),(125,13208413754460539248678),(126,3911074576429740081158),(127,1013431976445845649),(129,1693489813695692916),(143,175938772361248),(145,64987511238522682488291475),(146,130299309383722),(147,1693422187489140839),(148,53175407677989108540958468369702715408),(152,13577312604388663763017),(153,136903627759817),(154,6775032976425444648543591134920721),(155,1085494517749325969),(156,96725355237781912846336018),(157,68727597793372),(158,8302030243050049241230),(160,67103279127421206809239691),(161,999920627204333703),(162,886435798775119776134115835951),(163,123157785034785),(164,139104395567159),(166,14362787863),(167,8634008573885799587975),(168,1288061931168702478),(175,3800466176732373311520),(176,9335174030109896728654),(179,9335174030109829619916),(181,9187577559523090161840),(182,1504245711217672239),(183,3948067150369521066031),(185,842272645986779169),(186,614091105937113931103959703584),(190,1585320401054597152),(191,34155733486840923138981937),(195,157232310468622),(196,157232310435854),(197,626473226634517449871170658511),(199,1585320401323098144),(200,1085491220153868441),(204,139103053250593),(206,53332488609809),(208,481917599413035034),(209,98967791911054),(210,1135030261869379632),(211,4665501443627175622582528554221702),(212,127008023109721),(213,136349643374625),(214,8486434621845811880075),(215,1292577078822617135),(220,1062978719843836079),(221,238050106335270),(223,222104838832168),(230,940872213253296423671303733276),(235,508960090112991264),(236,14462490573459618586630),(237,123151477047328),(239,100616656707630),(241,85765933981751),(246,102265050841121),(247,1040449173613568023),(248,62126433886240),(249,1139543212648005808),(251,925713),(255,436892599731879950),(258,58830852251686),(259,1121528813870227632),(261,9187564043225575891120),(262,75264524660122166715080909),(263,15533275451155380887574),(264,9335178467730839502880),(265,8596727722286034378790),(266,1693419988130267224),(276,206716307144808),(278,78618302873626),(279,1657439569421631592),(284,8486502173637977514081),(285,8597025012095827361942),(286,1139543211641364653),(288,508963386433069073),(289,792727004046802990),(293,1080966175620202557),(295,8892366574258851537069),(296,113809185431598),(297,479174403896105774911953417842619031552032),(302,21476286496),(303,16711606296),(309,1657386792527921200),(319,9187564043225642967215),(322,132503030603822),(326,13577348635934796931113),(329,157240565883023),(334,7505377983709173423876106913333298),(335,33851841631294956146851856),(336,8634040110628063273095),(339,8276094731445308140653526317793302),(342,1842015682263474191),(344,9298086838244058259503),(345,1711436585663037500),(346,927827290380279867),(349,17833685179344263221166086),(352,1139540462861721661),(363,1053968769124950074),(367,75264118786712700137881800),(370,1135011021960126620),(372,1053968768856514614),(375,130307833249834),(377,1139543212648317134),(378,544988887064903712),(381,8892123343589384847392),(396,1585320401323032608),(397,123159865688096),(398,75264524664630714949877933),(399,175925014822929),(400,8892172917275247042606),(406,1139513521673158810),(409,32439284351002),(411,26390426730510),(414,100954161302771771527184398),(433,1135033560404377661),(434,37478951172067865624117276),(439,58830448975883),(440,14905446625006609326090),(441,2007257),(442,102815948431406),(445,53332488683552),(447,1121523315909517519),(448,21475229728),(461,3691397142),(462,9335065932723656450247),(464,48384350666807),(465,1040453574210543817),(466,8191327264457543311495),(469,837770147750133895),(470,1040455773166362759),(471,413),(477,9150666051479267237934),(482,8523413676186657964167),(485,463901001410535466),(486,8121122904),(487,1040453024387555530),(488,59485386977857125768472550465236992038),(489,11807042209896701739040),(491,118211393020039),(498,432),(500,7600896313664087523350),(503,3959873558),(507,186372858675272),(510,420),(511,424),(514,1058448727105191982),(525,2147696662),(526,1504246261309063182),(527,463901001343385614),(528,1504245711217672206),(532,69521425950597084236365958),(537,616564870211069025041126121676),(550,37783396411916696785518609),(552,8191178623677325320289),(555,9335178537559492665549),(556,1000363755068018761908720402476),(558,175925820301344),(560,614091105900306089425726202024),(561,1950154857059188758),(563,8302034751047723122845),(565,53332220182560),(566,58830784872486),(569,7785431122),(570,1548320),(572,1121523314097201198),(573,1288113062150406158),(574,53332488618016),(575,594278926894230729243063615630),(577,3210107309380807507974),(578,684626311486234648),(579,78618302873622),(582,71032915140390865211629706),(583,8006841807123250741447),(586,21475328025),(590,131953543487632),(591,12987052816778589241376),(594,71032915311550745426919631),(595,1085495068377948360),(596,136354475982937),(597,626470204061668936626499461265),(598,16106512416),(599,465519862336850895076083253388),(600,481918149437308975),(605,626472924403049035414726164632),(611,977399330801049742),(613,16846184635),(615,708171222421128775677394935840),(618,170430141259831),(633,1837521980254421017),(634,1080930437532680224),(636,4026925088),(637,21475328032),(640,579425459811504062688765771947),(644,119311441690777),(647,32340942624705050115883026),(648,136903761952921),(649,416),(650,132506050494497),(652,1135044010866090200),(656,999913480378474635),(660,76171514199764864320848078),(663,463901001410535438),(669,563012083009683516),(671,138553499295900),(672,3154296849),(674,75264524642109967430238414),(675,12987052816778052313120),(676,563012083009773610),(678,1288077325875019790),(679,9261387053816064991401),(685,74962256289212361784475745),(687,113648177709826069249294394),(688,32989308706842),(689,97318390079534),(690,21476114480),(691,85765866651662),(692,26390426763278),(693,170435510198327),(694,968376186748395655),(695,8121024600),(697,623997044324487282064853745838),(698,1288055334098911249),(706,1000367381845491118793814278184),(719,930967483681179397312951492652),(720,571983612963129055019895357466),(724,71032878246906568029356166),(726,6752319075129433923726),(728,37783396483989136042491944),(733,10133700622),(734,1080966169043001376),(741,74962293209700666021634190),(742,1117024664487215270),(743,3154378769),(745,15975668591229441146902),(749,616566985868164852638689968280),(752,58830449360938),(753,8671005642625155195053),(754,113259361599510),(756,29058531360),(759,9334894775044209459368),(761,9298240006267967332527),(762,69521425955105635693109454),(763,8855477611153751400601),(767,43985767284783),(770,203421664575586),(771,33853944816841031007174696),(772,75566756119536571267162321),(776,1612416773058781282),(783,48384350666774),(784,8670897558982810214547),(785,1013430876330262673),(786,15053047625036465766440),(789,9335065933273478987933),(790,544997683829080096),(791,12987192428367037726752),(792,7785300018),(794,1035945567408742414),(795,1080992560946405475),(796,1013423729370464327),(797,1121520016703504534),(803,12482486299),(804,91816402411590),(807,1666400589724663858),(814,1053921485226065969),(815,1022419931495760042),(817,76473782584190414391574709),(821,1139544860908806301),(822,138554908500148),(825,123323420671523352985853984),(826,481918149437284378),(827,238047421792273),(828,96716242483151407688146950),(829,1121528814205870288),(830,1139543212648317130),(831,1013430876934668495),(843,274752016553869337),(845,9187564039927510597789),(846,8633913992795529773191),(847,108203325476540737525571663),(848,9335174024063186772175),(849,66497856892332171687223435),(850,393248),(851,1040449725315334290),(853,792372901218956279758641651726),(858,265738769448304654),(859,931007080761626270971523440756),(862,508960090113040416),(863,113811198804001),(864,563003285104230429),(865,76473708761182573486997692),(866,66528037625944),(869,9335137998014946705584),(870,175929444237344),(871,206716575621224),(873,69521425946094037854437510),(874,109416420787237731149889578),(875,218254266155014),(876,213308745809960),(877,222652312666118),(878,224851335921670),(879,224853617901608),(880,14563614824),(881,11806997197535364636704),(882,1116992771535577142),(883,3514655),(884,3547451),(887,91276150149420264703877134),(892,2139948428184489377798),(893,3318043),(894,69823804979453883109982376),(895,4612122918723365871656),(896,1396146123604934675),(899,213310893555784),(900,30239925518358),(901,216057524879400),(902,623997044324487282064853688491),(903,1693419987324903511),(904,1288131758478589974),(905,1585381974309830688),(906,1121520016703488160),(907,3186983),(908,8892371088853662294161),(909,3186987),(911,616564264862611900152912478359),(913,1135039062928728152),(914,9298244509318241558704),(915,1364692952143888398),(916,3547439),(918,3186995),(921,175925887369248),(922,3383607),(923,491552),(924,86445796998757453740326959),(925,14020660535082456154172),(927,3547447),(929,8892344075503846113422),(930,13208332681418425950255),(931,76473782548150619974631605),(932,59380809392170),(936,544750442739634438176733528204),(938,3547457),(941,2957639),(943,3219787),(944,222656742391880),(945,224306009833544),(946,3318091),(948,76473450479738993235148974),(949,3318099),(950,175930249535536),(952,231453036568614),(953,3481935),(954,3514703),(955,136354474958935),(956,94912114091322507063074863),(958,76473708761182573218447534),(961,1288077325875019802),(963,3383639),(964,3449175),(965,3514711),(966,127008760193063),(967,9664077871),(968,4575211411229903487004),(970,549710062648836114465542234251),(973,3514721),(976,222654258888719),(977,72846414644858892733243558),(978,3449191),(979,10470162465),(980,75868581655987618347335880),(984,7261399777570449922926840881152070),(987,3416427),(988,3481963),(990,72543851207124648956903568),(994,1121496923335000208),(995,123159127375905),(996,1139548161054572605),(999,1277985),(1000,3416435),(1001,3449203),(1003,10470228001),(1006,596758736424482141547269578918),(1008,12483526683),(1012,1835041),(1013,623996742093032377856596467912),(1014,623996742093032377856596476104),(1016,68727597662268),(1021,9298244509318241452204),(1024,68727597858920),(1026,132505983885488),(1029,1139547611097399374),(1042,117659959230487),(1051,8892344075503913009312),(1055,1085491219147202705),(1056,297139463225581012236298698758),(1058,8560329705974331482318),(1063,138548935098401),(1067,131955220553809),(1070,927841588460568591),(1071,614091105900292574227858055366),(1126,1013431975439179921),(1127,126453501706273),(1128,3383583),(1130,9150621011627119288416),(1132,68722698223645),(1137,3449209),(1138,3088705),(1140,93469628833838),(1145,15033663521),(1154,3481959),(1157,1058442131310518414),(1158,36573880323514957748928556),(1159,9150666051479267770566),(1160,9335174029561080512725),(1163,1080957378722119729),(1164,563012083009585200),(1166,116562259992721),(1167,3547423),(1169,11142297321521979711530),(1173,76473708761179823164465352),(1175,21476360348),(1176,1135020366264647741),(1177,11142887295272188502030),(1178,15033565217),(1180,113812808974422),(1181,8302034746099316695182),(1182,75264524642109967228846253),(1184,8486322008206566809616),(1187,1139543212648366288),(1189,1044962122311065775),(1191,10470252679),(1193,1139513522008596634),(1195,428),(1196,76473745654671270729228504),(1197,3449143),(1198,9187491980133442781341),(1199,9335174030110903369933),(1200,9335174030109963845837),(1204,86322065752122),(1205,8634076139426088837262),(1206,1139543211977072800),(1208,1139534414675706009),(1209,139103322218696),(1211,3579082729847909646368),(1212,3481903),(1213,544999332492312608),(1214,562982392705581078),(1215,792729752825872427),(1216,13208350699117684908079),(1219,1040432131183337622),(1221,1121528812259319953),(1222,3416445),(1224,16980361403),(1225,16779059415),(1227,8523238035801190350995),(1228,842269349062525062),(1231,16779059407),(1237,1040432130981970062),(1239,138550948626493),(1240,1035930179346415677),(1242,13208413754460270542886),(1244,1053968771675086944),(1245,842269899086766219),(1246,932347939015483531),(1247,8191327264458348617875),(1251,72846082666534654858330288),(1253,1085468127255675049),(1257,596754201993319784273983955086),(1258,8634076139426088599690),(1265,97318457409680),(1266,126447528566823),(1267,126456051392551),(1268,128653330300961),(1270,137451504312474),(1272,14228807835),(1273,1918659564040838266886),(1274,32340684347767820887670790),(1278,11142315338119445266446),(1279,75264524642109966758838415),(1280,8633913992245169733770),(1281,170428262178838),(1284,132505379938511),(1285,8855473083357954695207),(1286,1126029114626760843),(1287,75264524642109967967109296),(1288,136354475212833),(1289,1139543212648317098),(1291,32439284269078),(1295,103915594293390),(1296,96218677321870),(1298,75264524642109965081100456),(1299,8892330556458223648903),(1302,1080987069696835665),(1304,1135020363916157006),(1305,1085491220020134095),(1307,1135043459364593742),(1308,131951059410991),(1309,14020088508102268911676),(1312,7932924208295196278922),(1313,13577366650333239574575),(1314,999917328870465671),(1316,1085497266461343889),(1318,9150670557827942711496),(1319,1117005966950203407),(1320,123709622509772),(1321,12618689922693643943958),(1322,136904298930380),(1325,121510196502728),(1326,1135044010866049236),(1328,8389599320),(1331,123709286916303),(1332,1914056233065988110),(1333,1288061931168702486),(1334,32340795046248860879224838),(1335,8486326530506415587462),(1336,132506252378321),(1337,14564352146),(1338,1130521717258764434),(1341,5030617005654268494683872586629272),(1342,9261351021170822717648),(1343,124528251687765581783891993),(1344,10200997911),(1345,136905573990569),(1346,819734300642893839),(1352,175930249314333),(1353,72543851211628798608523421),(1355,13356005721448725102666),(1358,1121528813870252208),(1359,132505110650929),(1361,9298244509318241820880),(1364,8634076139976448901318),(1367,1040449725517127830),(1368,68723436552224),(1369,157239759601690),(1370,9335178530411660304589),(1371,12322934001327489499150),(1372,1085494518957400233),(1373,13577348635934797389872),(1374,68723436568618),(1385,69521425946094587946287304),(1386,75264635363109005894017224),(1387,1121520017039089872),(1388,9298244509318241714380),(1389,1067476821644869837),(1392,43433863675930),(1398,8120565792),(1402,891425031574052344718489616454),(1403,75264118786712700272099528),(1404,170430141227058),(1410,1288072926284955665),(1413,224858516987944),(1417,544988887400448032),(1418,8892344075504718160017),(1419,1013431975707648145),(1420,96768433111086),(1421,563012079788089376),(1427,616567892525618061064776859854),(1428,626472924403003990072066957488),(1433,792727003308638254),(1443,75264524642109967228846280),(1444,238053864243226),(1445,1523868),(1446,508963937866612768),(1447,13208350699117685170255),(1448,544757697290793403921059741836),(1451,25994783138088232987738118),(1456,999917878962192582),(1458,15772401851),(1459,1121523315976626377),(1460,132506990485703),(1464,1288142746280001558),(1467,1630361895557636173),(1468,198465338834984),(1469,127008761258150),(1470,76473192009122789901680778),(1471,9224214310052061986962),(1472,1139543212648243401),(1473,9298275989428407902297),(1475,8892344075504718610592),(1476,950361788238839958),(1478,1121520016166199441),(1479,122060220801225),(1480,9298244509318174744777),(1481,1139547611097522345),(1483,837770147146154130),(1486,9187564032779745624237),(1487,136903762043084),(1488,1121523315976560841),(1489,1035927976699158551),(1490,9298280541963484373208),(1491,1135044011470029001),(1493,175930249535520),(1494,1441220604195110944),(1497,1139547609687875765),(1498,96768432914478),(1500,9224218816401273946282),(1501,138555176919241),(1507,1612416766616059942),(1508,108208048433055081739894822),(1509,76473450479738993033724076),(1510,8486322025807343861928),(1513,16980467934),(1515,9261193369337891561550),(1518,76171514195260714266558664),(1519,287),(1520,72846414748457629229113520),(1524,9150666051479267893455),(1525,1044962122311327951),(1526,69521425959608685430431946),(1532,1126003273486229651),(1535,8597218666330316988586),(1537,12323073621713641726031),(1539,13208413748962376736809),(1540,1288072926284922897),(1544,121510599155912),(1545,9298244509318241714379),(1547,8670969628123868012742),(1548,11806479189566281744401),(1549,17531416866987303042629638),(1554,1441218404366417937),(1556,1139543212782157992),(1557,76473192009125538680750227),(1558,100067437764751),(1559,1085462629361762350),(1560,626472622134709627167821955244),(1561,563016479780864032),(1563,9335137990867584409801),(1564,1139514622124163105),(1565,76473782584192613549408465),(1567,9187523502580377649304),(1568,9298280541963484332243),(1569,1540331134025130054),(1570,9187491980680044454033),(1574,76473782561672416254722225),(1579,9298280541963685331113),(1581,1058448728716075162),(1583,9335174030110903509197),(1587,1441220608355901472),(1588,213308745850927),(1589,123709890822301),(1590,8302034751047790559389),(1592,222104838873135),(1593,1126002723327918234),(1595,1085463728873414798),(1596,1058449279075868826),(1597,69521020050158875686846614),(1599,8191286724913870004363),(1600,8486322025257252274310),(1601,123709488226505),(1602,896312544523829383),(1603,9187564045425740357849),(1605,1040455770481967273),(1609,1013423727491358865),(1611,12987016787981905813536),(1617,1040428282691272873),(1618,1126003273486385299),(1619,1450016),(1626,134702389682331),(1627,72544146395566073649102998),(1628,8191327264457341853834),(1631,8486502190685306970251),(1633,9224214310052397531275),(1636,132505178595344),(1638,170428262178854),(1639,28110587807869520008265734),(1641,1040455773166624934),(1643,31131758528153741401669642),(1645,9335174030110903435477),(1646,1121528813870252205),(1647,9187564045425672847533),(1648,126458401448087),(1652,96768432128039),(1653,127008760782983),(1655,8486511180284925698087),(1656,76171219020329538498928782),(1657,1121528813870399654),(1661,616567892931446430686386995406),(1664,128657693171850),(1666,1049465171377447046),(1668,1035947225669755014),(1669,139103993340111),(1671,116010692018355),(1672,1126029114627170474),(1673,113259361722383),(1674,12322888959833724805134),(1677,1179681),(1681,1080966175620202523),(1682,1085496717980688557),(1684,1288129554824822810),(1686,175929444130848),(1688,164378196393990),(1690,56826413423925238221193362),(1691,7583686688),(1693,9335169523759611076788),(1696,270242368068960270),(1699,8523413693231168536710),(1705,9335169526511208620205),(1708,932341341542989970),(1709,136349643186265),(1710,1085495068646342832),(1712,1130531065322496166),(1713,1139543212648366256),(1714,968374537145409671),(1715,8670987641421523443850),(1717,9187577554024525258919),(1718,138553498763357),(1721,56826413423925238221193367),(1725,8191196638075767971982),(1730,8486470650642897944723),(1732,13577366650333239713809),(1733,623994626140594960057253593254),(1734,1040455770549117063),(1737,96768768532615),(1740,1008923428546789520),(1743,8633913992795529773222),(1746,1612347497450889254),(1748,1040445325121503367),(1749,8892344075504718643412),(1750,1139547610761887925),(1751,132505379938449),(1752,69521425955103986492752072),(1753,16108036313),(1754,492749472607348385689250130003689879191592),(1755,1121523315976298665),(1759,5091464235976343886985853390094470),(1762,623996742093032377855321178280),(1766,70428415494743934782554318),(1768,16443400338),(1773,1085491219280551951),(1775,8634076139426289926282),(1777,1040455772025577647),(1778,9298280541963484373192),(1779,927841582420713487),(1782,14832787611),(1784,8892389088408227872910),(1787,623996742093032377854448730280),(1788,9187564043226247192749),(1792,9298194954321929101383),(1793,8523413690482456576143),(1794,74962293209700666021634215),(1797,9150666051479267508390),(1798,9298276032309361516649),(1799,72543851211626049359200400),(1801,916151800548483178192161341490),(1802,138554170392762),(1805,842273747645841542),(1807,1135024761962668118),(1808,8892344074404871397580),(1810,85772310077578),(1811,7600851288121161212048),(1813,70729023460508926341406892),(1816,129207717519547),(1820,842273747646120104),(1824,130307833176253),(1825,1040455771018895529),(1827,1396163716932059174),(1829,75564763632450092364177562),(1834,999912930488664206),(1837,132503030833198),(1840,136901480054956),(1841,16711606444),(1842,1139513522210095258),(1843,9224218816400804126867),(1846,10469466139),(1847,121509860958346),(1850,1117021358502240355),(1852,132503030800430),(1856,1396172513293557807),(1858,9150620988537844391975),(1859,1085495067438088337),(1860,12322888959833657655343),(1861,170430141227046),(1868,15033630753),(1869,1139543212648169648),(1874,126454038577185),(1877,16711516313),(1881,1711436585998581820),(1884,1837537373954220104),(1886,74962256293718159898493070),(1898,213858971246598),(1899,1085497267669303441),(1900,72844680538322124993282214),(1901,132503232192687),(1905,1013431972486389905),(1909,792729753094307879),(1910,213858702778378),(1913,10551929466763308433433),(1914,1360149213027319846),(1915,93469629595694),(1917,112443752373287389384572978),(1921,5718706861473148436494),(1922,9187564039927511089312),(1923,1013431976714248337),(1924,1693419988130340967),(1926,891425031574052344718489354278),(1928,136189122091238943172161781766),(1929,2029376059480614297610),(1930,2176950012070290743302),(1932,9187491980683266064544),(1933,1058448728581857422),(1935,9335174032310597722319),(1936,9335174030111171772494),(1937,1085495068646301872),(1939,794684),(1940,2914851306263646896143),(1945,136901479989416),(1947,130304208887976),(1948,9335178533710866120880),(1953,13429788193594314154028),(1957,1010267275345448851108805279782),(1959,234214121812410383),(1960,9187491980682728808593),(1962,170436516528166),(1964,10201727009),(1965,103916399558813),(1966,96768164479022),(1973,1441218403963764753),(1975,1121528813870096557),(1978,11142045110595588571147),(1979,1085484072456011919),(1981,932341341542989959),(1983,4787230567801684267853193982386351),(1986,12282331289),(1991,4612194984015663063088),(1999,1666460512773005362),(2000,1666460520423522354),(2003,15828342356412694454294),(2005,1135039055814598703),(2010,12215058455),(2011,842268247806033966),(2013,1288131758478589966),(2016,113259563843727),(2018,1080977167783157775),(2021,1121520016166191137),(2022,121504424468540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2499736 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c1f0801702d9 0x9cc19585850eca 0xa2c14480ef13fa 0x2dc4355815502a6) (w 0x22942a381ff15c2 0x25444e87e910e6 0x1d5439480b110aa 0x1f4437387750f36)) (q (w 0x162c289895707ca 0x1682058c4150c52 0xb0411440ef820e 0x252c3ee85a50e6e) (w 0x2f4c3f085890a6a 0xebc3ef80cf03d2 0x6447da4163803a 0x2184162839b125e))) (q (q (w 0x741f2875510e6 0x21cc0b1811e82d3 0x20da0b1c3e50eaa 0xa1c0b8c4770366) (w 0x173c2f48567102a 0x21cc0b18855012a 0x20b20b1c01d07ca 0x1f3c0cb81778322)) (q (w 0x58c0b44179803a 0x3bc388416382f2 0x58c45240ef8fc2 0x3f045cb40b18162) (w 0x22946ad8c3282c7 0x7340b280ee82d3 0x13dc27788d1131a 0x2eac4bd874b0e9a)))) (q (q (q (w 0xd5c7c2882d02d2 0x2f4c02188a70caa 0x74452887303d2 0x6160bc87e881df) (w 0xf3a0cac01d17a5 0x340c58b811822 0x129402e418b8d0a 0x18f4290405d88ca)) (q (w 0x7a44d585cb1402 0x121c50041b5803a 0x743d18795050e 0x11a41438be08383) (w 0x86c394881504da 0x72442a83e50b9e 0x16244508cd31bc6 0x7020e6c3a70316))) (q (q (w 0xa8c0e382cf03de 0x10ac05087a30016 0x252c3ee8b7b036a 0xa842c48ab91bc6) (w 0x21cc0e681e917a6 0x329c17d41b5803a 0x20b441f889d0952 0x173c40a846914fe)) (q (w 0x22440da8855075e 0x220c4528873039a 0x3bc70a41b58162 0x3ddc60b40ef803a) (w 0x5a4028850909fe 0x341d3805d113a 0x239410a4051803a 0x18fc14385a5175a))))) (q (q (q (q (w 0x85202ec6550c86 0x1d544718bad153e 0x17ec15987f70fea 0x17632a835700ba) (w 0x229402888910eee 0x1e7a0b4c87306ae 0x11a424f881501a6 0x229444e8169087a)) (q (w 0xd5c028889110aa 0x3f34519405190e6 0x144232805d09b6 0x1464398357114a) (w 0x1e8476a80150311 0x247c6388c690a1e 0x2ac433a82c9057e 0x228410d84b107ca))) (q (q (w 0xd5c077885500a2 0x220c0da8873114e 0x5dc01840518162 0x5d4448877709d2) (w 0x21cc05888830316 0x740288861114a 0x136c0e4821280bb 0x34e0068cd317d6)) (q (w 0x1c3c24f83bf0b3d 0x3be452889d0eee 0x11940c88a7f1059 0x13ec1c0835301de) (w 0x1cd43cd874b0fbe 0x22440188af90e7a 0x162c02e858901a6 0x229405888830c52)))) (q (q (q (w 0x21cc0288861058a 0x6a40a64031803a 0x229c1ab897d1866 0x21cc05888830062) (w 0x614452805110c2 0x14606788548063 0x1aea02ec06b1029 0x229c02d80b1803a)) (q (w 0xf943aa86cd06ae 0xc601888a310e6 0x16e29a81b30c45 0x20b2067c7e90061) (w 0x65c3e78d1b1dc6 0xc600e80cf0062 0x1ce0f4816300e5 0x33e21f85230631))) (q (q (w 0x1ad2069c4f30ce5 0x34c411140ef9a26 0x247c3ba813482c7 0x741f2895708d6) (w 0x5a60ee8f74826b 0x2a414b829b1e51 0xe3c2ff41758d4a 0x62e035880882ef)) (q (w 0x19ca09ac4470269 0x33c2a3876309d6 0x29ac0458eec8353 0x6d63c8870702a2) (w 0xee1d7874b0075 0x106a0e0c1170311 0x1b720e6c0a9055a 0x7360e681170222)))))) (q (q (q (q (q (w 0x6241f480bf1a25 0x16c20f2c9570dce 0x3d620f7c441051a 0x740c680cb0c46) (w 0x84e2b6823883fb 0x2dc4452889d10aa 0x740364223803a 0x1b41d58c7a80db)) (q (w 0x227400e84d709a6 0x29cc5228b96844f 0x227400e806d000e 0x1b9c1118107044e) (w 0x57c441422392ae 0xc444884a9113e 0x21840188223113a 0xc42c382f28447))) (q (q (w 0x6740ff81b4844f 0x4a42a38657010a 0x1d2c452889f1f3e 0x255c37383af0f2e) (w 0xb141fe87d312b6 0x228404a80288253 0x220c44e8129113e 0x88c113803110e6)) (q (w 0x2242014c6290d1a 0x10ec21e83a905ea 0x289c49583eb086e 0x1ad2094c01d000a) (w 0x4a403e809d0f1e 0x229411c814f10aa 0x21cc0ca80290062 0xa644e8861003a)))) (q (q (q (w 0xa7204ec97f10a9 0x227c7cf85830ce2 0xbec44884db1142 0x1f4c14381070236) (w 0xff45768a170f4a 0x65401888a5058a 0xa644e88730052 0xbd2094ceeb10a9)) (q (w 0x84a0cec89110ae 0x21540ce8861003a 0xc401488a5095a 0xccc03e897e833b) (w 0x540fd8f15030e 0x285c1a883530392 0x2bb427d82f9050e 0xb140468855114a))) (q (q (w 0x1d2c014819d05ee 0x256c4ab86e7075e 0x67644e803107fa 0xf5c44884e309e9) (w 0x2720dac01d0472 0x61c199807d04d2 0x72400a81fb1e2a 0xa1c50b835106a6)) (q (w 0xb1457684fb05f2 0x1d2c45281b510c2 0x256c4ab86e7075e 0x67444e803107fa) (w 0x2ad2014c8730052 0x1d2c08f409d8d0a 0xa4019419d875e 0x6d63ef82288053))))) (q (q (q (q (w 0xc942ee8f430bc1 0x1b7c3df87db1df6 0xff43e9835106a6 0x88e0fd82048427) (w 0x1cdc35282130402 0x12436d42138b06 0x106c0c385e10022 0x3bec1648327064a)) (q (w 0xd4c36f81bf0fb6 0x1f4c4ab86e706a2 0x644418404987fa 0x39ba113c01d108e) (w 0x9dc2388b690872 0x182c36586c30d62 0x8c600e82370d0a 0x13e414386091d35))) (q (q (w 0x8c41a786850c16 0x161c3be8a130cfa 0x61a118c0290062 0x42433c86db00fe) (w 0x1b6414f80810216 0x136c07f407f837e 0xa642b780819042 0x2082084c01d0b5e)) (q (w 0x42403f85cf02e2 0x64441c86a5050e 0x18a44d7835106a6 0x1b9c1d7874b10fe) (w 0x42639b801d12ae 0x22e20b8ca811405 0xc411881098212 0x1d220dfc029114a)))) (q (q (q (w 0x16942fd820504ca 0x8c61438f231492 0x88a11bc1911085 0x211c411807f0b5e) (w 0x1a8c05342239092 0x1914791828108ee 0x4043a385d100aa 0x70c29a89c70712)) (q (w 0x367c702801d0c2e 0x88c4308e2b0d3a 0xebc3a5862902e2 0xff44ad89570dce) (w 0x354c13186a5050e 0x36d2053c01d046e 0x211c080c5830436 0x7458a42239092))) (q (q (w 0x206c0808818846f 0xa2c1118535046e 0x1a940538855051e 0xd3c1aa835106a6) (w 0x6fc31488a50052 0x21cc01885130f6e 0xa401881090e6e 0x7dc0c540a7914a)) (q (w 0x17ec11741018496 0x163c00c81d88213 0xa6c07d85830e16 0x26c442485a71a5a) (w 0x6cc25540198496 0x207414c807e8317 0x1fe41a818b1472 0x1aca0c5c18b1031))))))) (q (q (q (q (q (q (w 0x136c32985770212 0x62c2d386c51e12 0x6429a807f03ee 0x1f7c3e1874b02e2) (w 0x256c4ab86e7075e 0xd541a783fd0f4a 0x74352835306a2 0x136c36288a28033)) (q (w 0x14d40d88579113e 0x741aa80190202 0xa443981950e6e 0x6601880a7114a) (w 0x26bc39181f70101 0xa439b801d1186 0x29c00c8031114a 0x4ec1f9841c8033))) (q (q (w 0x10f443785fb010a 0x19147918641101e 0x13bc2d2890d01fe 0x26bc1b0828709b6) (w 0x1cdc3528a610452 0x1f7c014868d104e 0x319c32a89570eea 0x21dc00c83af0e96)) (q (w 0x1cda03fc01d0062 0x1a3403f8191135e 0x7400c8029114a 0x641d7874b1756) (w 0x1fe00e81908053 0x21ec1d785a70369 0x2294070865510ee 0x6600c80310052)))) (q (q (q (w 0xa600e8a090871 0x8e2040c2271151 0xaea053c01d025a 0x1a94045829b052e) (w 0x20c4035881881ff 0x53c42a41019152 0x743f587428213 0x4b600e846519e2)) (q (w 0x319c3d08c710d49 0x10820a7c3af0e96 0x46407ecd1501fa 0x62e1548a4882e3) (w 0x620c8c6df054d 0x3b8c75241b18fd2 0x6c40c988cf108e 0x6d600e80310032))) (q (q (w 0x228c0358127114d 0x6d40bc8d1b105a 0x22941d787df032e 0x2da00cc0190362) (w 0x329c6b140b7803a 0x229c5588874824f 0x81c26d828708d6 0x2eec6cc838d14ba)) (q (w 0x2a720d8c5b9087a 0x16e409381b1194e 0x19846d741278032 0x182c34289471876) (w 0x642dc81270066 0x2e7c66d838c824f 0x2d4439382708363 0xc4c42a81bd1a26))))) (q (q (q (q (w 0x71c18e8f6f0546 0x102c14382031b5a 0x81c4af8617080e 0x7245b381b10716) (w 0x278a0d8c01919e6 0x24f42a28a9d04fe 0x38520dac5b9108a 0x49c2c481b50362)) (q (w 0x28920d8c01d0032 0x4dc0e382a9061a 0x336a09bccdd153a 0x4dc6d7884509fa) (w 0x16240d88e150b72 0x49e00e8019024e 0x4de00e80d10d75 0x60c3c981ff0a55))) (q (q (w 0x11f40ba81cd0936 0x191c430815508d6 0x49e093813682ab 0xca0d8c29b0701) (w 0x2440e04127824e 0xbcc10988a08123 0x21cc314866f114e 0x1edc5d5889f0b0e)) (q (w 0x641d785130e96 0x3f20dac12710e6 0x24445b040fd8eea 0x47a0dfc3b70766) (w 0x47e1d7874b032a 0x7445381bf0f21 0x642b68b4b02ca 0x2244270825282cb)))) (q (q (q (w 0x160c5bb8bab02ca 0x34dc42a811f1142 0x126c3ba878b0f6e 0x144c3a5879709b6) (w 0xebc235847d12ae 0x227c42b88831146 0x5960da812710e6 0x22720dac90b0b59)) (q (w 0x154321416582ca 0x161c1798032837f 0x3fc0aa81868383 0x220c43088a30122) (w 0x255c37380e110ae 0x49c0e0809190e6 0x3c41640ff82ca 0x122426d850b0222))) (q (q (w 0x120443084b519f6 0x2be4448400f803a 0x194c24c8785001e 0x3347cf8651039a) (w 0x218445082c50b06 0x256c439889f1106 0x144c3db83fd0fa6 0x59409380910032)) (q (w 0x2e92007c89d01fe 0x134a048cde50a0e 0x81c0b58b9f0cda 0x9340f940cd803a) (w 0x3fe3b48a131796 0x22fa093c507174d 0x2af445c415581c2 0x7e00f889082cb)))))) (q (q (q (q (q (w 0x3ed20b5c85702f9 0x256c26a417d8a16 0x3cc0e0c89107fa 0x32e00e80ca839b) (w 0xe6a0c0c1810ddd 0x76607988910236 0x7421d8c851901 0xb842d589f283e7)) (q (w 0x1944326829d01b2 0xff43e987a5065e 0x80e08383e50dd2 0x28ec244852307ed) (w 0x1944194849915f2 0xb142c185491f3e 0xff43e9895b0fde 0x1f0c2fe813102a6))) (q (q (w 0x301c4524153875e 0xb8410186d902fa 0x91c10f864d1dda 0x158416283330b06) (w 0x45c1fe87d30f4a 0x91c0b1417d8836 0x15841998111008e 0x75a0b1c1870022)) (q (w 0x27c4e941d789e2 0x2d5a04fc01d08d2 0x80e08d81170222 0x29b2103c549010d) (w 0x256c05482ff011e 0xe5c4fa421f87fa 0x16ac16382bd040e 0x74c0a282ff00be)))) (q (q (q (w 0x256c43c885b10ee 0xdc2103c3fd0f4a 0x14bc02582450db6 0x44408b8183083e) (w 0x61c0268ab68447 0x3cc00f408b8116 0x2294271816a803f 0x89e00e8b2682d7)) (q (w 0x1342117c01d09ad 0x742be423f803a 0x96e00e85768497 0x15e2130c01d0871) (w 0x742bd426d803a 0x9f600e843a84df 0x134a140c01d086d 0x740524283803a))) (q (q (w 0xa3600e8794814b 0x2a4a147c01d1489 0x745694297803a 0xa7e00e8b168537) (w 0x2642150c01d16c1 0x741d142a3803a 0xaa600e8b86854f 0x2b6a156c01d171d)) (q (w 0x745f642bb803a 0xb0600e8c36857f 0x31b2161c01d1551 0x745b242c9803a) (w 0xb8600e8cb8859f 0x36aa17dc01d1b99 0x746bd430b803a 0xc7600e8cf08633))))) (q (q (q (q (w 0x1b4a192c01d1bbd 0x7423f4327803a 0xcae00e8f068653 0x29ea197c01d1dc5) (w 0x747bf4331803a 0x8e600e82388667 0x217a1acc01d0ab5 0x7463f4361803a)) (q (w 0xdde00e842886e3 0xe921bec01d1199 0x745944385803a 0xe8e00e8500872f) (w 0x10ca1d2c01d196d 0x744ea43ab803a 0xede00e8db08767 0x3d421dcc01d137d))) (q (q (w 0x740a043bf803a 0xf2600e8e548283 0x31121e7c01d197d 0x7410643d5803a) (w 0x50e00e8142841b 0x1921edc01d0be9 0x747824065803a 0xfa600e89c687c3)) (q (w 0x25aa1f8c01d08c1 0x7441b43f3803a 0xfe600e8f1887ef 0x1a6a201c01d0e85) (w 0x742284407803a 0x102e00e8e0e8813 0x1452207c01d08cd 0x7449d4417803a)))) (q (q (q (w 0x7600e862a883b 0xfe2210c7bd04d9 0x2152106c465041a 0x8d442a422b8456) (w 0x79e0f38854846b 0x2152051c0a310a9 0x98c15741eb83d6 0x8ce1198854855f)) (q (w 0x21520f4c1e910a9 0x9e442a427b84f6 0x286050885484f3 0x215213bc27710a9) (w 0xa9442a41e183c2 0x9d613a8854854b 0x2152052c2630149 0xa3442a4423937a))) (q (q (w 0x109650f8854851b 0x2152214ca2110a9 0x98c537442b9902 0x10be6618854885b) (w 0x2152218c26316f9 0xc6442a44339946 0x10de6c588548633 0x215221ccd6710a9)) (q (w 0x381442a443b9aca 0x110663b8854887f 0x2152221cd9310a9 0x252c42a44459356) (w 0x112e34e88548893 0x2892227ce6710a9 0x197c42a445184c6 0x117e7bd885488ab)))))))) (q (q (q (q (q (q (q (w 0x3612199c33310a9 0xdc442a446184c6 0x119e4e5885486e3 0x15ca07fc26301fd) (w 0x174c42a447184c6 0x11fe6db885488fb 0x21521d6c3ad10a9 0x37c442a44879482)) (q (w 0x126e5ff88548933 0x21521d1c2630745 0x316c42a449f98f2 0x12a61318c2a894b) (w 0x2152255c98710a9 0xf1442a41b98372 0x12d65e68854878b 0x215225bcda910a9))) (q (q (w 0x3c6c42a41418282 0x130676c8854897f 0x2152261c9bb10a9 0x3b6c42a44c59ab2) (w 0x133664588548993 0x2152131c2630df9 0x6b442a44d19b1a 0x134e2f98854835b)) (q (w 0x215226ac99710a9 0x102442a40438086 0x135e4cc88548813 0x215226ccebd10a9) (w 0x93c42a427f84fe 0x12362468854849f 0x215226fc70d10a9 0x118c42a44e39b3e)))) (q (q (q (w 0x139e2d4885488c7 0x2152274c5e310a9 0x1afc42a44ed8c42 0x13ce38c885489df) (w 0x21520d1c1a310a9 0x27c42a409b8136 0x1ce0398854813f 0x21520dac1b510a9)) (q (w 0x7cc42a44f59c4e 0x13de2b6885483e7 0x22420c5c18b10a9 0x1a2c05844ff81e6) (w 0x740cc826c8a03 0x4f4137401d831a 0x21fc32a855e827b 0x89406b8d308333))) (q (q (w 0xbf40238011048e 0x14bc4918ccd05f2 0x4614880b903a6 0x29547ac829f0fad) (w 0x9be00e80b98a2e 0x45c36c8ed502c5 0x1a9450b824906a2 0x58e1f2891f1e4e)) (q (w 0x38445888c30362 0x6542ea83af0e96 0x2c6c453429f90e6 0xa7c2de81951146) (w 0x6cc1ea429f8fd2 0x2b542518bdc8a0f 0x47c43945098c76 0x66c1ea880e823f))))) (q (q (q (q (w 0x7f20f6c18d03da 0xba286c18d12ba 0x229c1ab81e307aa 0xa7c0ca80b703da) (w 0xa7e08f818d0032 0x27620a809d1e41 0x672287c10d08c5 0x6414f8587013a)) (q (w 0xccc321419d90e6 0xcce306845b07c6 0x27a1f1ce5b09d1 0x1fa40ce409f850a) (w 0x6dc0388c3e89d3 0x634079820c80e3 0x6414f84e9033a 0x8363f4800f033b))) (q (q (w 0x1d2c41c86970929 0xbcc0708eab075e 0xf8c0ce801910e6 0xf8e17b829f0b0e) (w 0x161c1f180ff0065 0x7b400c40ff853e 0x78a1f1c0ff041a 0x161c17983e3135e)) (q (w 0x634203829f033a 0xa7c00c820d01fe 0xd2018c03101ff 0x33341a9835103f6) (w 0xf9439f87370d4a 0x1de43b64035858a 0xd5c3aa873f0dd2 0x4740e882fe833b)))) (q (q (q (w 0x7ee148826a83c7 0x47a106c97304b5 0x9445da43e38fd2 0x125628684ee880f) (w 0x16e4643851907c1 0xf8c08f818d053e 0xc607f8031032a 0x19bc2c180490e6d)) (q (w 0xebc3a581b10d1a 0x228c01888a1113e 0x229a024c8730032 0xc417b817d02a6) (w 0x228c44e81c1113e 0x124439803102aa 0x84c45a40ff8fd2 0x2a0208fc5130f6e))) (q (q (w 0x5d4424865d065e 0x54e444803b0d4a 0xd20bec6371169 0x2e3442141c18b06) (w 0x64451802f0076 0xbe439804901fe 0x22ea01dc503044d 0x46c0ba415382a6)) (q (w 0x47c0bac8911106 0x194c00c866f0076 0x704328864d0902 0xff43e982c502a6) (w 0x3fc439802f0d1a 0xec00c411f8062 0x194432684810ca6 0xff43e981c102ea)))))) (q (q (q (q (q (w 0xbc0aa82c501fe 0x228c4398031023e 0xee1378018805f 0x21f208fc02f01fe) (w 0xebc3ef81ed0332 0x3fe08f802f01fe 0x206a08fc4950031 0x6344f4819b07aa)) (q (w 0xbc0e680fe82a7 0x3fe4f38ef4805f 0x27d432882dd08e5 0x47408a8ef5097a) (w 0x81c0e987450b56 0xb5c0a2887910f6 0xf9439482f710ee 0xc41fe87d30f4a))) (q (q (w 0x2e8c1f7411d805e 0x12427f811d1d02 0xbc1f2873f05ee 0x1f421a886e8093) (w 0xe3c1ec8419087a 0x1d1454b8a4300d2 0x21e443d887f03a6 0xebc3e1887705ae)) (q (w 0xff43d283e50e52 0xbc01885130f6e 0x3a040b240698092 0x22fa08ec2c50436) (w 0x124034811d033a 0xc41f2873f005e 0x21cc2c58034805f 0x208200fc01f005e)))) (q (q (q (w 0x634427819b07aa 0x126256801e805f 0xd441a981151e21 0x12c402283ef1dea) (w 0x2284499821b0342 0x1cfc16281e30e52 0xa4427f803107ca 0x12c41bc8180808b)) (q (w 0xb1402288bb0342 0x7c1f2872910e6 0xe3200fc0490062 0xa1c2714045873e) (w 0x14d411b40498392 0x45615e836480d3 0x7240fa82f903f2 0xa1c12484e30896))) (q (q (w 0xc417b87370d4a 0x1cfc00f81490d1a 0x2de42db411d87ca 0x17c6d281f9077a) (w 0x138c22581c903ea 0x1a941af835b050e 0x19bc0a486290e6e 0xff43d2887710f2)) (q (w 0xbdc00f80190062 0x9241458114828b 0x1cfc39b86a505f2 0xa24491411587ca) (w 0xd6c1e841558432 0xb5c39b86a5022a 0x19bc346801f0c52 0x5541fe87a503a6))))) (q (q (q (q (w 0x21dc00c83e50e52 0x114208ac03110f2 0x22aa0b2c5891726 0xd40e7821302c6) (w 0x1edc1f2873f199a 0x1a3431480310a26 0x21cc00c801f0cde 0x333402486a4806b)) (q (w 0xf9439f81490062 0x27946664049803e 0x21cc01a83e50e7e 0xc417b803502ca) (w 0x47201ac019003e 0x12408ac115028a 0x206403489b08093 0x12418f81d30e6e))) (q (q (w 0x1d2c01a801f199a 0x4541f2873f075e 0x295475584ba8093 0xd402485b918be) (w 0x6400f814905ee 0x7a01ac147003f 0xec01a82c503b2 0x1c4c321401f803e)) (q (w 0x85c3a485fb0d26 0x1a941438c57096a 0xebc3cb874b09f6 0x1a941ae83d0806b) (w 0x1e941d7874b09f6 0x1260aa803b87fa 0x12d2034ce5b1739 0x304a08ac0b3037e)))) (q (q (q (w 0xa4140838f178e 0xa141fb40299412 0x2c2c312411d88ee 0xc400f8500828b) (w 0x176c09f80cc803f 0x283c6ae85030416 0x30b414040318b72 0x4fe2dc8a9d1826)) (q (w 0xf84281827f0061 0x2e442c48de50a52 0x51e00f88608063 0x71c11589170d49) (w 0xf20aac30d036a 0x654188815504a2 0x140201ec1470032 0x205201ec03d026e))) (q (q (w 0xf209bc8a11b12 0xd5439b41558fd2 0x4cc350820c82c7 0xc941da41658a06) (w 0x47c0aa41758766 0xee41c6403d807a 0x126208fc127173e 0x47c0054155861a)) (q (w 0x51c01e80a1015e 0xa6414a81908303 0x1e5c6a0845d031e 0x43c27287890e96) (w 0x11ec416870311a2 0x205445383570626 0xccc0ca81811122 0xc440aa825100fa))))))) (q (q (q (q (q (q (w 0x21cc01e81470032 0xb243e24181913a 0x29541fc8ba70323 0x554128818108ca) (w 0x640ca83330622 0x3cca0aac147007a 0x5d40318181985e 0x18e01e8109064e)) (q (w 0x13f422d80691e65 0x18e01e806302ce 0x14444488bdf08f5 0x584031807d02ce) (w 0x641888415007a 0x19ea031c14702aa 0x584031861708b6 0x18e20a8019007a))) (q (q (w 0x1a2a084c1511045 0x18e0aa80b100c6 0x71c2c48e5b19bd 0x64186831119e6) (w 0x51c03181e9007a 0x18e232813c807b 0xf400c84950fd1 0x3d6402d87d6807b)) (q (w 0xf209ec18d12e2 0x5563f48151895a 0x5540b3c50d1f95 0x1120a8c01902a2) (w 0x11648e826100ca 0x161c0a8809d114d 0x19643980e10032 0x11ac21e89610755)))) (q (q (q (w 0x640a8816109b6 0x386032889d082a 0xa1c40a85fb1491 0x227c5588c190e92) (w 0x21cc450821b114e 0x1940a883af0e96 0x1aca070c0e1007a 0x186466e8f6f1e3e)) (q (w 0xb042538311038e 0x16e420a8161061a 0x3a1c14385e882ab 0xf41f285cf101e) (w 0x51c0aa80328333 0xce00c815101c2 0xaba070cc130501 0x2ec052419d8176))) (q (q (w 0xe5c52a8d090792 0x10540b0896d02ca 0x236441e40a588ca 0x171440783bf0462) (w 0x21dc43f81990b9e 0x54401980a510f2 0x19400c8147015e 0x8c440a40bb807a)) (q (w 0x227c5588c191142 0x2941d7874b114e 0x51c05781510066 0x2ec01e80650032) (w 0x100c0ce83e080cb 0x304c55185891c86 0x37e400d8a9d02aa 0xf40a380650b72))))) (q (q (q (q (w 0x54401984650032 0x6c0b387e90037 0x3e007801b8032 0x1a7c51b8801111d) (w 0xce1ff89050b4e 0x206a01ec1631091 0x14d401e40659812 0x65456b805f08da)) (q (w 0x29741c783c30392 0x8bc5c4848b076e 0xc4431d83a506ee 0x640a384f70a06) (w 0x297201ec00f0036 0x2fc14b840b05f6 0x6c00785030e22 0x2b5c29a871080bf))) (q (q (w 0x17c488849107b6 0x247c01e81070256 0x140c00d814707ca 0xf644f800f0032) (w 0x208a02fc1f71021 0x1cdc4d7835500d6 0x3c2838711021e 0xf444883e5123e)) (q (w 0x300c02f40a58032 0x2941ff87730036 0x227c01e889110e6 0x28e4077403d9146) (w 0x17e01e85bd0036 0x31c57082b503e1 0x3c02f85071cda 0xf400c801b0b7a)))) (q (q (q (w 0x141c06889ae807b 0x13d202fc00f0162 0x7a400d8073194e 0x17c039c03d028e) (w 0x641d7874b0d9a 0x348c283807280bf 0x51c007803d00a2 0x34dc01ec05f0032)) (q (w 0x31c283805280a3 0xf400c805107ca 0x108438a403d801e 0x25408440518a06) (w 0x1fa401e40539de6 0xf5418987d680bf 0x218400c818d00be 0x3d6202fc01f007a))) (q (q (w 0xf443080190626 0x26a01ec05f003e 0x20ea02fc2390812 0xc4c00f885b02c6) (w 0x64007803d00fe 0x26e00d888280e7 0xb7c29a85c50a31 0x140c01e801b15ae)) (q (w 0x17940838376814b 0x29453883b909ee 0x140c01e801b0a0e 0xa1479b8ed68177) (w 0xd544048441061a 0x3eec39b8b0500fa 0xf9448f88730fc2 0x26c05d803d0622)))))) (q (q (q (q (q (w 0x2ee00c800f028e 0x3b5a011c0230bc9 0x8c2208285007e 0x26c23d807d010a) (w 0xf9448f80b10036 0x3c039803d1122 0x10f405240238176 0x26c04a85ff1f76)) (q (w 0x8bc1c789570dce 0x8c00d81e5020e 0xfe00c800f0a06 0x3bcc35a85070909) (w 0x255c373809500a6 0x255c37387390136 0x8c039801900a7 0xfc448800f0036))) (q (q (w 0x6400d80528047 0x162402181c6807f 0x112418681e90622 0xf42dc801f10c2) (w 0xc446148958803f 0x10e1868c5f14aa 0x204201fc03f1121 0xe3c2a08189035e)) (q (w 0x376c31d823f020e 0x2b5c620843d08ee 0x7c00d80910a06 0x8c00781470086) (w 0xc4c01f803d0032 0x8c00c801f028e 0x5e43f4800f801e 0xbd2007c00f007a)))) (q (q (q (w 0x1d846384019888e 0x7e7d389568037 0x22e445f8e0108d9 0xf6191800e8047) (w 0x22f445f80ed0d9d 0x3a01fc3af0fbe 0xb440074043859a 0x1ce1b4800e80a7)) (q (w 0x3a042c367001d 0x8d400740918d12 0x2960ad800e8137 0x3a05dc341001d) (w 0xd1400740c782b2 0x3b61a4800e81a3 0x3a077c34b001d 0x1a1c0074109868e))) (q (q (w 0x51e1a6800e8257 0x8920a8c343001d 0xf41654155807a 0x56e01e822082b3) (w 0x3a0abc03d02ad 0xdd400741618676 0x596119800e82c7 0x3a0b3c33f001d)) (q (w 0xcd4007417985a6 0x67619c800e8333 0x3a0d0c36d001d 0xf44b441af86d6) (w 0x6fe211800e836b 0x3a0e0c2a3001d 0xb3c00741cd9766 0x766652800e839f))))) (q (q (q (q (w 0x3a0f1c42f001d 0xc6400741e58862 0x7c621b800e83db 0x3a103cd73001d) (w 0x10e4007420b9a6a 0x84e4f6800e841b 0x3a10dcd61001d 0x392c00742219c72)) (q (w 0x89e718800e844b 0x3a115cd3b001d 0x399400742319862 0x8d6227800e8467) (w 0x1be211bc455001d 0x3edc007423f807a 0xa56230800e8493 0x3a14bc3d3001d))) (q (q (w 0x127c00742999772 0xa8e252800e853f 0x3a157c54f001d 0x3d6c00742b58952) (w 0x6e60dc800e8583 0x3a162cbf9001d 0x130400742cb897e 0xb3e5bf800e859b)) (q (w 0x3a168cbd7001d 0x130c00742d39a4a 0xe601c800e85af 0x3a16ecc39001d) (w 0x8ec00742f58cd6 0x6b60d6800e8477 0x3a17dc03d1835 0x8f4007431989a6)))) (q (q (q (w 0x86010800e847b 0x3a18fc321001d 0x31cc007432189aa 0x5ce0b9800e8647) (w 0x3a192c4d7001d 0x1234007424f849e 0xcce70d800e864f 0x3a19ac4cb001d)) (q (w 0x1014007433989ce 0xcb6196800e8677 0x3a19fc5ef001d 0x13b400740f981f2) (w 0x3e4a9800e8683 0x88a09cc03d0271 0x10a40e3403d807a 0x36417486508447))) (q (q (w 0x4a21a1c11101ae 0x46c2a682ff00fa 0x2f2094c73f123e 0xcfa05ec0210146) (w 0x2d241f242ff8342 0xcfc12e8242867f 0x192a1a2c3af0e96 0xd1e174886d0dca)) (q (w 0xeca1a4ce75116d 0xd3c27d434b805a 0xb84539828e869b 0x1c0648f5d005a) (w 0x3ec17c8864805b 0xa3e1438aec81f7 0x83205dc0bb0161 0x1cca1a8c091141a))))))))) (q (q (q (q (q (q (q (q (w 0x2b44414247848e 0xd440f1820c815b 0x228c129889e83c7 0x94e27084dd1106) (w 0xd4e141891113e1 0x45c22986c1047d 0x61c054881501aa 0xf640f9807d04a2)) (q (w 0x152454b8217009e 0x227c45088a70b06 0xf9448f88611146 0x161c18c83ff0f72) (w 0x80c3d68af4809f 0x70402741f39dda 0x1c1c38d815a809f 0x3e3c28f8131048a))) (q (q (w 0x325c04585490bfa 0x228c44f88a1019e 0x1e5c1f2891f1106 0x255c3ba83af0f86) (w 0x161c18c808b914e 0x22743f481c1009e 0x2442c381e2809f 0x85c0928f388263)) (q (w 0x3c9c1438297069e 0x22841f28aed0eaa 0x49609588a5113e 0x2c2c0498eb91625) (w 0x160c32a8f6b089a 0x229c40a8aed09f6 0x1d54452889f1142 0x24141d787df07ca)))) (q (q (q (w 0x1fea0adc09f07fe 0x13a0f1c24f0936 0x56e0e781c102b6 0x80e1c7807d0765) (w 0x227c4508035114d 0x73c0e0815b006b 0x27c49a889d009e 0x494027415b809e)) (q (w 0x301c5854125839e 0x229c27d85830352 0x220c452889f1142 0x1e5c1f2875510c2) (w 0x4941ff8905075e 0x49644e81cf02b6 0x49444e81c10069 0xd63f481cf009e))) (q (q (w 0x1b2027c0bd00d9 0x2274027820d000a 0x1922036c0350b0e 0x13c44e4125871e) (w 0xae414e404f806a 0x169c053843b09b6 0x227c03d86bd0b06 0xffc4828883114a)) (q (w 0xd6445183fd0fa6 0x1a7c508407b9142 0x13fc45080f50f8e 0xffc48288a300f6) (w 0x205400c889080f7 0x39e411040199106 0xc7c002843b005a 0x8e402f8019014f))))) (q (q (q (q (w 0x1ec452805f126a 0x2274027806d006a 0x9f40928ef68033 0x152412883d9042e) (w 0x229c2c18137152e 0x542027c89f1142 0x5940a0805f85d6 0x9240e381750442)) (q (w 0x1b6057831104a2 0xffc3e187b9009d 0x73c45181c1075e 0x1ee1288248809f) (w 0x1b6079806d1269 0x9440c580551769 0x116c0344125850a 0xc440c040698716))) (q (q (w 0x3cca09bc3250142 0x22820adc31102c6 0x1844130418b839e 0x4dc00541a981c2) (w 0x1a40e34137815e 0xc4409b830d023e 0x160c0d440698382 0x1a6034804e826f)) (q (w 0x6a621e83130c5d 0x1f4054810f04bd 0x70444881a9026e 0xffc48283af0f2e) (w 0x227c034804f039e 0x640e7806d0316 0x51a027c89d006a 0x41c181841b0296)))) (q (q (q (w 0xd4c1b98c4c80d3 0x32417f832d0486 0x1a41bb8e6303ce 0x4ac0e7831102b6) (w 0x71c0d0823480d3 0xc4418680690256 0x224412986bc80d3 0xebc3cb88a31106)) (q (w 0x1a44ab878b0eea 0x640e7804f0116 0x20142094069806a 0x71c237861b00ea) (w 0xfb4005830d023e 0x4d440a828505ae 0x29c0e083111106 0x13843d8406d839e))) (q (q (w 0x33c1c9815f09ba 0x228445388910b06 0xebc3cb8883113e 0x19bc03683ff120a) (w 0x1a40e08629039e 0x227402780350032 0x126c79140198fd2 0xc8c68583190992)) (q (w 0x161c048809b0262 0x13e0cc8230806b 0x115c710839d0585 0x267a034c12b08ca) (w 0x622036c0190256 0x1d64ab86e71f6a 0x299c33f8a5b0501 0x2282045c48b098e)))))) (q (q (q (q (q (w 0x228c44f88a70a92 0x70408fc2170193 0x294a09ac019006a 0x264a0afc891104a) (w 0x7c43218d0500aa 0xd84051827b04ee 0xd409a8465025a 0x62e0e081630032)) (q (w 0x1fec6fb82091eb9 0x1fb437082ba8333 0x22947e084771dae 0x37dc0cc85a50b92) (w 0x4d412e80190ff6 0x1d2c0e08163064a 0x6401a818b075e 0x62e01a811e826b))) (q (q (w 0x5320d0c34d0211 0xb540c481a114ea 0x110c0e1807d004e 0x1a941438df70332) (w 0x1b9c09a80070316 0x7041d789570e96 0x9e00c803502c6 0x3b209ac34b08bd)) (q (w 0x9c0c4c12b08ea 0x7241478b188317 0x54415c8e1301f6 0x62c01f84fb069e) (w 0x1d2c39f89050fa6 0xebc1f283ff07fa 0x9c4528019006a 0x70414781e281f7)))) (q (q (q (w 0xd401388a501f6 0x53405440278032 0x3ee05d8026806b 0x28e05183a904c1) (w 0xcac1be894f034d 0xada0a6c505017e 0x10a4165894f00b6 0x4d4215405b8672)) (q (w 0x73c19f8135835a 0x62e07d80270296 0xa0a0d0c0390031 0x245c57641a78816) (w 0x2a0403e814d149e 0x106c0c38891020e 0x52c00c8d2910c2 0x255c37380fb004e))) (q (q (w 0x1fc4a7414d8316 0x217473c8a8103ea 0x1f42208ef7176a 0x52c00c841b030e) (w 0x62c0a689570dce 0xbd2013c02701f6 0x3440ae8cb50a6a 0x6bc11b407f83b2)) (q (w 0xfdc13b806281a3 0x4f40c6811f08ca 0x18e00c8027039e 0x9443d380cb1eb1) (w 0x640138063026a 0x15c41984063839e 0x6340fe840f0196 0x47420b40fb81e6))))) (q (q (q (q (w 0xcc44f411d831a 0x70427f803f016e 0x4744528063039e 0xd2013c019004e) (w 0x1aa412d406380fa 0xcec14f813d884e 0x16c09e807e829b 0xf9c52a8613029a)) (q (w 0x34440dc81310632 0x9c048809b0bf2 0x47a02dc5870032 0x142203fc05b00da) (w 0x2a42818133020e 0x1fc09a807d006a 0x16c013801900da 0xab41db83da80db))) (q (q (w 0x1fc2518ad480ff 0x1fe28182ad07b6 0xe2428c83c70541 0x140c03f82df15ae) (w 0x32410b847c80ff 0x22441f288610236 0x9c03681a100fe 0x48a02dc05b0032)) (q (w 0xc940b380f70116 0x71a036c277038e 0x128424880e700be 0x4d403e85bb0506) (w 0x1b60e7801900da 0x1b46f68e250c75 0x264c03882c9022a 0x4cc56b87150146)))) (q (q (q (w 0x27c0d6824f0a06 0x9c00c84650166 0x50c1f5406d80b6 0x2e9c5198dbf0536) (w 0x80c1d0407188ca 0x136c0d68891006a 0x7044cf807110c2 0x16c00c8027035a)) (q (w 0xb2036c1cf00da 0x18f424d80b502ca 0x11dc25186831506 0x264c16f8af70f52) (w 0x20b2016c503174e 0x9d40e3850f062a 0xc5461f407f9cf2 0x78c73c863d038e))) (q (q (w 0x15ac7ae408b849e 0x1cfc127808b00fe 0x4c400f84db07ca 0x133c5a7806480ff) (w 0x146414288830b4a 0x1b9c03f825b022a 0x21841ff890512ae 0x60c00f84db00fa)) (q (w 0x22440988035004a 0x9c02d81c1005a 0x96058806d0032 0xb600c8027092a) (w 0xbc48c83790a75 0x10f413780b702a6 0x634136851d0496 0xb4098811d005f))))))) (q (q (q (q (q (q (w 0xb600c8027004a 0x209400f86390c3d 0xb426d851714aa 0x13fc0c68019004e) (w 0x6fa00fc02501e6 0x62012c33304ba 0x73c08f4027933e 0x9e013812b005b)) (q (w 0x9401ac47502a1 0x2f41f28755004e 0x56c00f4025803e 0x125407d87ce804f) (w 0x960e78019004a 0x121c034827b0259 0x2f40b283330032 0x9dc322405b803e))) (q (q (w 0x59402d81751a0a 0x11941b0801f017a 0x3384184405b8032 0x29f40968a3304f2) (w 0x396c11081470256 0x16c23383f10c8a 0x64232801f06c2 0x4cc0c8871480b7)) (q (w 0x2c409284650a06 0x304a032c01f0032 0x119403882bf0d02 0x1a600c81c10162) (w 0x1a4050831d0519 0x119402d81c100ca 0x73c00f8019004a 0x13e021804e804b)))) (q (q (q (w 0x1cdc16e806b0f4d 0x13c084800f069e 0x73c00f80190256 0x118a007c02d02c6) (w 0x2a016c309020e 0xc1c1bb404f83ce 0x1a941438b1903ce 0x16e079803502f2)) (q (w 0x882011c0231135 0xcca032c2a50ac6 0x19416b8b1903ce 0x241402d80ac80cb) (w 0x73c012800f07fe 0x2e4017400f803e 0x1a92017c1cf0032 0xbc01a830111d2))) (q (q (w 0x3e00f800f004e 0x58c0ef82751bed 0xb601683e480b7 0x18d421e82ef0c85) (w 0x664053807d1106 0xb402184c90666 0x58c0b281c100b6 0x64007811d042e)) (q (w 0xb60e78025003e 0xd3c27c82871b89 0x147409d802280b7 0x10f43f6838907d2) (w 0x17ec03e88830c6a 0x10fc0338bb506ee 0x13240e481e7060e 0x5440218179059a))))) (q (q (q (q (w 0x2294233803900b6 0x4740e78025005a 0x8e00f8019001e 0x9c00c811d0069) (w 0xb32012c00f0046 0x8c01380250602 0x2ec007c01f001e 0xa1c5598bb48047)) (q (w 0x964ab86e709f2 0xb6184829303d9 0xdc41c789b506c5 0x228c0058061014a) (w 0x724452801f017a 0x1f412e8bb480b7 0x8c007814b030e 0xf943aa89570dce))) (q (q (w 0x294027802c80c3 0x1840c98843018e 0x7c4ab86e7001e 0x5040798024805b) (w 0x2f4262833300b6 0x684011800f0296 0xb40bc83ff120a 0x79c1a24025803e)) (q (w 0x13c1bb80ac809f 0x8c0a5841b020e 0x3c0bc83ff120a 0x7c0e7802d004a) (w 0x13c07980ac809f 0x73c1ff8905004a 0x5e42648b32804b 0x8c012802d0086)))) (q (q (q (w 0x182011c00f003e 0x602012c023005e 0x255c373818700fa 0x47401383110296) (w 0x640078023004a 0x1ddc621400f803e 0x664ab878b1122 0xe3c1f9827b0b45)) (q (w 0xa8c2c48be90032 0x1e3417e4019801e 0x2184065882502be 0x11d4084812b012e) (w 0xf943c587550e7e 0x16240078be912ae 0x13ba00fc0190546 0xa8c00c801f01f6))) (q (q (w 0x3c1dd83248033 0x2c200fc2a30b12 0xcf4168402382c2 0x13642d2807d0452) (w 0x5fa012c00f0436 0x71c16c88a70dfe 0x243c1c7802503c2 0x18b426d84eb054e)) (q (w 0x162400781b103ae 0xf943aa89570eea 0x2bb409583af0fbe 0x224439b88a51146) (w 0x8c084889d02d6 0x644ab879b02c6 0xf7436d40238546 0x205405f8096804b)))))) (q (q (q (q (q (w 0x9e1f2875503ee 0x2244016c56b1a8d 0x4240958861004e 0x3c01188a308ea) (w 0x641f2873f0b12 0x8e00f80070546 0x3cc27f802d10c1 0x1cfc00f80070046)) (q (w 0x64007858907ca 0xb043e740078546 0xcd41a784cd0e6e 0x3c003814702a2) (w 0x1c0b380b0800f 0x224408d87088033 0x724430858917d2 0xae400784cd1c16))) (q (q (w 0x73c2c48019000e 0xf9439f8f54803f 0x16240078e0b0392 0x391c43040238572) (w 0x73c0118006804f 0x3bdc1528fc08047 0x70c0f0843305aa 0x1c007801f0046)) (q (w 0x9ec1f940078032 0x6604d83a719a6 0x26c7ae859907e5 0x7c13d8e02803f) (w 0x58c04d87fb0c86 0x329c3ef86b68047 0x195404d8163075e 0x1c0e088a70382)))) (q (q (q (w 0xb60038185114a 0x33a417c402f806a 0xf94576873f050e 0xbc15c8861114a) (w 0x1e0038185005a 0x6d42b2402d8176 0x1f41d68bb5050e 0x3c69481871122)) (q (w 0x162401680070296 0xf943aa89570dce 0x324c203402f839e 0x6d447987d70f4e) (w 0xb4003800f096e 0x34414c4035805e 0xd445998327093a 0x24400780c7014a))) (q (q (w 0xbc01680070f9e 0x6d43e74035806a 0xd42c483bb009f 0xd60178007001e) (w 0x2cca02dc11d1269 0x16c4798285018e 0x1c0178035023a 0x7a42e64007805a)) (q (w 0xbe19a80b0805b 0xb60078007005a 0x146c18580591131 0x238c1c5840114a6) (w 0x1d2c3a783eb0f0e 0x9dc31e83810502 0x15402d8023050e 0x351c162812109e6))))) (q (q (q (q (w 0xbac0058487020e 0x169411d838f0056 0x30c5bd81c70442 0x5942c48ab90b3a) (w 0x7040f4809b02c6 0x8e0078007005a 0x12ac02d8107066d 0xb3403e8287050a)) (q (w 0x7a401184451632 0x1e0078007005a 0xbb405580e9187d 0x71c029801f1d56) (w 0x1c00c816308fe 0x7e04d8589001e 0x1f40548eab1049 0x26c2c48019003e))) (q (q (w 0x660038163001e 0x7e1f281bb10c1 0x8e2cd8db3045d 0x8c2cc848f14b9) (w 0x8e5b380f10916 0xae2cd8db305c1 0x8c01585990e3d 0x3aac176801f1122)) (q (w 0x14c11981650392 0x26c2c4847f038e 0x640038163001e 0x1f475580748033) (w 0x1c19280191eba 0x9aa00ccca702c6 0x228445388a30bfa 0xa1c2d283af0f86)))) (q (q (q (w 0x7040f584d10b3a 0x7e04d8589001e 0x1c24a83151d31 0x227428387ce8047) (w 0xc9400c8173033e 0x162423f81c7003e 0x58c00780070136 0x17dc09740198176)) (q (w 0x284005401f8d4e 0x133410581c7084a 0x3c00c82cf066a 0xb617181508057) (w 0xb3c19a84cd0582 0x12cc26d8976806b 0x1561a782f1113a 0xb9c25984db0025))) (q (q (w 0x14fc6b6805502a2 0x4e41286651122 0x4c20e8a551ad5 0x1141c58665062a) (w 0xa1c77b8035056e 0x71400581bf0142 0x133400f84930056 0x1c0e082cf066a)) (q (w 0x2aba009c019001e 0x6bc0a882071a1e 0x7e1d38479038e 0x21b44318d891019) (w 0x4a43e1886910ce 0xca2015c3e5075e 0x95c0bd8d0100c6 0xae403d81c10056)))))))) (q (q (q (q (q (q (w 0x162426682c102a2 0x1c22015c891039e 0x5ec12b8b190392 0x32c4308c6b104a) (w 0x54415c80e30056 0x13345d081c70582 0x1c00f81cf0b12 0x4c0048019001e)) (q (w 0x346b6831a8013 0x3c00381c106fe 0xae0318bb4803f 0x64004801f194e) (w 0x24029805e8013 0x71a004c0190026 0x24407c82cf0682 0x7e160820a8027))) (q (q (w 0x1dc0bd851d03b5 0xa0c5cf850309b6 0x9a01ac1af000e 0x351c0e483e50e7e) (w 0x343c07180351122 0x6bc0a882070572 0x1624266801f038e 0x2400c800f0026)) (q (w 0x1fbc1a7873a8027 0x7e0e08d6d075e 0xa0c26d818f1139 0x7c0a882071a1e) (w 0x6400981c11ada 0x4e0e789570f36 0x5441038d0f0c75 0x64003801308ea)))) (q (q (q (w 0x54412a802a8027 0x16242668013038e 0x7e00c800f039e 0x7c013c2b9004d) (w 0x1cfc4488d470392 0x73c2c483e50026 0xb2004c009001e 0x2600c800905d6)) (q (w 0x61c03e8ca71769 0x240a589570dce 0xbc67540098032 0x88a009c1eb1dee) (w 0x24d200fc07b04a2 0x7e003801f092a 0xb04013c02702a1 0x13fc1f2873f0392))) (q (q (w 0x133400f8d470f9e 0x2407981cf0b12 0x13c00780190026 0x3c00c80130012) (w 0x13fc0428026803f 0x3cc0118d470392 0x1cfc3e7800f0b12 0x4c004801f07ca)) (q (w 0x8e0e7800f0032 0x8c0da83150fad 0x640098009003e 0x2cca004c00f000e) (w 0x2d1c066820701ca 0x396c6178bbb13fe 0xabc0e38cdd1ede 0x2c40e0858909be))))) (q (q (q (q (w 0x692009c00f039e 0x69200cc13f08ca 0x5440da80190062 0xa1c13f84db05c6) (w 0x4c0e282eb0ff6 0x162410d84df03d6 0x242dc81cf0162 0x2600780070382)) (q (w 0xa8c14f822505c9 0x69c0de40138122 0x131412b84af0762 0xc2411d8065033a) (w 0x30c1e283130642 0x1124058868116f6 0xc4458c80130b12 0x7a4186815b0382))) (q (q (w 0x66004800f000e 0x6418182c102a1 0x24003815b0622 0x2d340288a2c8033) (w 0x19426281b70762 0xcdc08383210612 0x2dec2d280190fae 0x16241e280c30892)) (q (w 0xc4c18881c10026 0x56c58c828700fa 0x7a4003830d0346 0x4e00488a3001e) (w 0x8b474c85071eb1 0x56c58c82870626 0xc340d180130296 0x3c00481e9000e)))) (q (q (q (w 0x643eb85688033 0x1f418980130296 0x68c0ad8b19050e 0x240f48007061a) (w 0x396c0e34013801e 0xc340ad8b190026 0x1c00481e90622 0x90440f4007801e)) (q (w 0x38344c04009916e 0x3e43688b9117e 0x3fa009ca0b1d15 0x15c00cc3ff12f2) (w 0x64003401f811a 0x7c27f88610026 0x85c00383fd12b6 0x7e01e81868033))) (q (q (w 0x8e0468d3700ad 0x1a00fc01f0151 0x640c440238046 0x65c0088100804f) (w 0x2184003819b033e 0xff43a5897912b6 0x2352008c3af07fe 0x40426d8981003a)) (q (w 0x66c0cf8197041e 0x4427f80070236 0xff4482895b0026 0x9c27f886107fe) (w 0x34dc0034011800e 0xd3c15c80ee803b 0x13fc08d80c50736 0x9e048829110c2)))))) (q (q (q (q (q (w 0x1f40d580370011 0x634003852f1576 0x7ec46a8291113e 0xebc3e180070bfa) (w 0xcc4464009833e 0x7bc443402b82de 0x290c004802b116e 0x210c01f800f0bfa)) (q (w 0x4c1488193004e 0x256c01184ff10c2 0xffc1fe87c3120a 0x1c00c8011075e) (w 0x3e00e88a28013 0x22ea008c2bd05f1 0x3a2a009c17d0092 0x141c423401983a6))) (q (q (w 0x1c0e9894119de 0x67c0c9819b1d16 0xff44ad886109fe 0x8a2004c009001e) (w 0x13c43d686590b6a 0x1341088eed13e6 0xd0c08685df0202 0x8ac05481870bf6)) (q (w 0xd3c144826904ca 0x309427d8aed1166 0x3a140e981d10396 0x1d2c4ab86e70256) (w 0xffc3dc83af0fbe 0x8e00383fd0fa6 0x9e17c82c70f41 0x21c236402b98e2)))) (q (q (q (w 0x107c0158922805b 0x256c00883ff12f2 0xa2c4fa402b87fa 0x14bc00f8343022e) (w 0x1f4c4ab86e70152 0xbe1fe895b0022 0xbe01782670d49 0x1e84139402b8056)) (q (w 0xb1c638811713ea 0xbe457681f905fa 0xac45b88b3038e 0x18a40a480230022) (w 0xff44ad83ff12f2 0xd341154023800e 0xebc3a587490bf6 0xce13285e88063))) (q (q (w 0x196439781390c99 0x5c001c9f50006 0x1d2c13380a90686 0x8741fe87d3075e) (w 0x16442d7859510ce 0x241417483e50066 0x982019c86507fe 0xcc2f4403588d2)) (q (w 0x219443588670062 0x65400383e50046 0x27417940238012 0x71c4c588888063) (w 0x254041802d1036 0x74c01781d3083e 0x3ac18b8830805f 0x19dc40c898b110e))))) (q (q (q (w 0x1a340a4802f038e 0xfd4060402f87ca 0x9cc3a485e103aa 0x2182019c3ff12f2) (w 0x1c0118031005e 0x7a011c0090b0e 0xbf200fc9570dce 0x445768c691dda)) (q (w 0xbe04483fd12b6 0x298411483c10289 0xc63a587df09f6 0x87410c8f13043d) (w 0x160c2368c07010e 0x441ff8905117e 0xde1fe895b03a6 0x8642c186db08b1))) (q (w 0x7c1a18117043a 0xffc48280a9083e 0x256c0e980110fa6 0x1b747a5401187fa) (w 0xd0c08b8201043a 0x1f4c054852f083e 0x24140e9859107fa 0x3d87fe)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,33800793647223340885150549926132570224121505464326),(3,46),(4,131956831862938),(6,127008090284239),(7,1966112),(8,4746653354683151522562576901996558),(9,3367739234934952335735729193894982578187059232),(12,1396172515172605999),(13,3099395317540793491503),(14,925728),(15,3911173644627768246286),(16,117661637206151),(17,9335088429278967316512),(18,14942344628300608061446),(19,14943258845828945854479),(20,7261726632733512506316498951528486),(21,579425458335264553661955883040),(22,4575274472068100735014),(23,4464359789658290520079),(24,1020100375767650848652570984480),(25,168798665355199339559292754966804099612682),(26,1085481322938507406),(27,623992506535616636819299754016),(28,2072801),(29,2535598339919610714126788218634272),(30,2609500278248021241536251017621714909687709710),(33,12282405043),(43,74962256185607575356956704),(46,139103321661456),(55,299616854535100679027463176198),(57,16980091061),(60,43433863675926),(64,8892366527523834789912),(70,74962256289203565623631904),(72,2056427),(73,113652235457531251960594505),(84,2147663886),(87,136903090692231),(88,250),(101,123708950945945),(102,623997044324473762466791555222),(103,12987070831176561827872),(105,1010265462141119302712112185369),(112,76171219020335036124225678),(118,137451571331226),(121,1761313),(122,126458870415393),(126,71282001464426045905797377294579384326),(129,1693489813695692916),(147,1135044011470020809),(149,2072827),(150,623996742093032377857737351310),(155,7261726632733512488302100442079335),(157,68727597793372),(163,137450900242586),(167,4612230979822970617871),(168,103366039781530),(170,1342130966025822218),(171,1270030489893355530),(172,1378131176279400466),(180,50184320121860138040179832348880232454),(182,1504245711217672239),(184,55497419014480169915064668454085869582),(187,109406776320047),(190,1080992568865325155),(195,157232310468622),(202,2072811),(206,16845873331),(224,253),(230,139104932823221),(231,235),(236,137451571331219),(242,9335106441476708581423),(249,59485386977857125768589656700469043210),(255,436892599731879950),(258,58830852251686),(265,16778698906),(266,1693419988130267224),(275,15772426455),(279,118761685827734),(284,1035928528602734689),(286,139104395952301),(287,126115634181390342),(291,1441178272057876512),(304,114363102445710),(305,69823804979453883109933103),(320,114363102478478),(321,118761685926038),(330,1035946124077326383),(340,1085491220020101280),(344,9298086838244058259503),(345,1711436585663037500),(346,9335106444225487724591),(349,130307229155533),(361,132506923581613),(367,75264118786712700137881800),(372,1053968768856514614),(377,1139543212648317134),(381,1992482575180009390086),(407,123705595469969),(409,100617327558790),(417,13651644583313924087827),(419,916151800548456154392152391734),(420,1117021365884354659),(432,74962293200719307437891782),(439,58830448975883),(443,8486470661086043586694),(445,53332488683552),(450,972895730502393991),(465,70730646913613844368941103),(471,413),(485,463901001410535466),(486,8121122904),(487,1035945575932190859),(491,118211393020039),(498,432),(507,1085491219214500000),(510,420),(511,424),(525,2147696662),(534,8486326530504804843567),(555,9335178537559492665549),(566,58830784872486),(568,623997044324487282064853745711),(569,7785431122),(577,3210107309380807507974),(637,21475328032),(639,704545),(643,136904298438801),(649,416),(660,76171514199764864320848078),(663,463901001410535438),(675,12987052816778052313120),(678,1288077325875019790),(698,1288055334098911249),(743,3154378769),(752,58830449360938),(756,29058531360),(770,203421664575586),(771,33853944816841031007174696),(792,7785300018),(807,1666400589724663858),(817,76473782584190414391574709),(822,138554908500148),(850,393248),(874,109416420787237731149889578),(875,218254266155014),(877,222652312666118),(878,224851335921670),(880,14563614824),(881,11806997197535364636704),(882,1116992771535577142),(883,3514655),(893,3318043),(896,1396146123604934675),(901,216057524879400),(907,3186983),(909,3186987),(914,9298244509318241558704),(916,3547439),(918,3186995),(923,491552),(927,3547447),(930,13208332681418425950255),(932,59380809392170),(936,544750442739634438176733528204),(938,3547457),(941,2957639),(943,3219787),(949,3318099),(952,231453036568614),(954,3514703),(961,1288077325875019802),(973,3514721),(976,222654258888719),(978,3449191),(987,3416427),(996,1139548161054572605),(999,1277985),(1001,3449203),(1012,1835041),(1014,623996742093032377856596476104),(1016,68727597662268),(1029,1139547611097399374),(1055,1085491219147202705),(1056,297139463225581012236298698758),(1127,126453501706273),(1154,3481959),(1167,3547423),(1176,1135020366264647741),(1180,113812808974422),(1195,428),(1197,3449143),(1209,139103322218696),(1212,3481903),(1216,13208350699117684908079),(1244,1053968771675086944),(1274,32340684347767820887670790),(1304,1135020363916157006),(1305,1085491220020134095),(1307,1135043459364593742),(1318,9150670557827942711496),(1320,123709622509772),(1332,1914056233065988110),(1342,9261351021170822717648),(1343,124528251687765581783891993),(1346,819734300642893839),(1352,175930249314333),(1388,9298244509318241714380),(1392,43433863675930),(1398,8120565792),(1413,224858516987944),(1473,9298275989428407902297),(1487,136903762043084),(1508,108208048433055081739894822),(1525,1044962122311327951),(1587,1441220608355901472),(1588,213308745850927),(1592,222104838873135),(1601,123709488226505),(1619,1450016),(1636,132505178595344),(1639,28110587807869520008265734),(1641,1040455773166624934),(1643,31131758528153741401669642),(1648,126458401448087),(1657,1121528813870399654),(1666,1049465171377447046),(1668,1035947225669755014),(1673,113259361722383),(1677,1179681),(1686,175929444130848),(1691,7583686688),(1746,1612347497450889254),(1768,16443400338),(1779,927841582420713487),(1807,1135024761962668118),(1824,130307833176253),(1840,136901480054956),(1860,12322888959833657655343),(1861,170430141227046),(1874,126454038577185),(1881,1711436585998581820),(1884,1837537373954220104),(1899,1085497267669303441),(1921,5718706861473148436494),(1926,891425031574052344718489354278),(1937,1085495068646301872),(1939,794684),(1959,234214121812410383),(1975,1121528813870096557),(2000,1666460520423522354),(2005,1135039055814598703),(2018,1080977167783157775)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2499736 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xff43e98343029d 0x256c01b82fd0022 0x223201bc1d307fa 0xe3c03e8095006a) (w 0x173c3a2803d103e 0x18a401b8349117a 0xc201ac3ff120a 0x22e432a8aed0516)) (q (w 0xebc3148035116e 0x1c940a84035800e 0xacc1fd8cce806f 0x37c17d82db0fe2) (w 0x75400b846c807f 0x2a40c3836f007e 0x19343f789570dce 0x241404983fd0fa6))) (q (q (w 0xfe1d787df07fe 0x218c16d8eb90fe1 0x379c09682fb0dba 0xfc03e808f0112) (w 0x219c326809301be 0x21b4174886b0dca 0x1f4c01a8865068e 0xffc1fe87df120a)) (q (w 0x2400381cf075e 0x3a2c1cc40458046 0x74c3a28591077a 0x19b41c78bc88093) (w 0x22445cf8283045e 0x1c0e981070236 0x7c2c1803c809b 0xe2c02682fc803f)))) (q (q (q (w 0x256c1ff89050052 0x1c03e81d307fa 0xef40f982fc8053 0x22242c1898108da) (w 0x7c04a80890052 0x2414337862903a6 0x1c1fe895b07fe 0x11401181cf113e)) (q (w 0x80442040238012 0x8141388017077a 0x11a409b402988da 0xf603e8de7150a) (w 0x202011c02310c1 0x1160cf8193032e 0x256c27f801910c1 0x24022800707fa))) (q (q (w 0x24410980098046 0x23469680568033 0x1d2c09580730cc6 0xbc0084023875e) (w 0x460e98d371182 0x19bc69b80131185 0x25e40e980230022 0xebc3a586e307fe)) (q (w 0x24003801910c2 0x4e53483fe8023 0x20c200cc1110e01 0x8e054810d062a) (w 0x31c40118269004d 0x2416c80350d4a 0x1c1fe895b0022 0x4ac1094023839e))))) (q (q (q (q (w 0x8e0048023004f 0x1242c1824702a9 0x1b5c36e871d0ece 0x74c00c808f012a) (w 0x1d2c1e5852f008e 0x256c1ff8905075e 0xbe003802307fa 0xb6400c8f4f003d)) (q (w 0x74c1fe895b0c52 0x2401a866f005e 0x1c01181cf0022 0x335a00cc009004e) (w 0x2a410e82190686 0xffc4bc801304e2 0xf2009c3fd0fa6 0x7e43383ff120a))) (q (q (w 0x19bc014828919ad 0xfa011c62905b2 0x8c43583470dca 0x61c009834306de) (w 0xb64436801f0152 0xffc4bc89570dce 0xba443283fd0fa6 0x73c00c802710ce)) (q (w 0x2600480070022 0x64c752832f1085 0x4600480f5119e 0x74c27f877107f9) (w 0x1c00488610022 0x4632a80308013 0x1b8c234893904c1 0x4e00388871032)))) (q (q (q (w 0x1f400981d30055 0x1e0c2ba8ae1030e 0x247c1d7874b0296 0x73c004800707ca) (w 0x9a417e400990c2 0x4e1f286a50e7e 0xa4414580111181 0x661d786a51f56)) (q (w 0x8fa00fcd371185 0xe3c0b683dd1522 0x22ec41a850b045e 0x44408386a50522) (w 0x1d543ba8117021a 0x1534448801f030e 0xf9405489570dce 0x220c00381c1039e))) (q (q (w 0x8c69b8fc48047 0x162c00c4023800e 0x7040048023000e 0x8e4fa82728033) (w 0x1a9414580111149 0x229c00383af0b16 0x162400384710c52 0x73c0e080090032)) (q (w 0x2fac10482628023 0x4c054401999a6 0x162400c88910236 0x1c0048011039e) (w 0x2c2c069400990c2 0xfc23940119e4e 0x344c78181508027 0x33414382ab049a)))))) (q (q (q (q (q (w 0x71c7b783050602 0xc4429481c9061a 0x73c2c481c119e6 0x66003800f0012) (w 0xdbc01982650051 0xf9439480d50b06 0x18a4450889f004f 0x1e4570868d0cde)) (q (w 0x5c2015c095039e 0xa24015402f8726 0x1c00780190d4a 0x8f40e68e608057) (w 0x221426d837b0a3a 0x3c004802b1016 0x33c008402b8072 0x22ac41989570f36))) (q (q (w 0xdbc66b4011917e 0x9c2c1835d0076 0xa2c14480d50022 0x2b8403c866f0e6e) (w 0x227c18980950d4a 0x8a008c1cf0c52 0xa2c634871703ba 0xef43ad83988047)) (q (w 0x9a42368da51e1a 0x1812018c583011e 0x72466b83090cb6 0x41c06a836f0052) (w 0xa2c01880a9030e 0x255c37385830512 0x1f4c3d283e50e52 0xc4c414403187fa)))) (q (q (q (w 0x1eba01ac0a9021e 0x3c3430083df0ebe 0x99c13487490bc2 0xa2c01880350112) (w 0xff42c187a50d4a 0x444438889111e 0x460e7866f0c52 0xb7c117843d02ed)) (q (w 0x225201ac1270a06 0x3544ab8775005e 0x1c04a807915c2 0x1cdc34787488073) (w 0xae4326803b84ca 0xdbc01481c90612 0xd401c8583004e 0x41c06a8289113e))) (q (q (w 0x2b8435287290fa6 0x19bc1f283fd00f2 0x1c31481cf012a 0x6401580111106) (w 0x460078009000e 0x31a436d871702d1 0x229a00cc28b18e2 0x1764326402b8382)) (q (w 0x540ac816d04e6 0x31a4011872d002e 0xe60aa8272806b 0x6438d8001002a) (w 0xf614480d518d2 0x229201fc52702ad 0x1dd401a40458022 0x1ca41fe87d312ae))))) (q (q (q (q (w 0xf401ac09507ca 0x1140158c670caa 0x1a943aa872901aa 0xbdc1f2807915c2) (w 0x2400380950b16 0x37406d864e8057 0x1f4c20d80a9029e 0x175c09d404587fa)) (q (w 0x54326803f04e6 0x35401181590002 0x1bec1fe87d30306 0x6634872d18e2) (w 0x5606b80d90c61 0x31c400087a1030d 0x63528045002a 0x1d54394891f18ce))) (q (q (w 0x1c0e7888907ca 0x2234518858b05ee 0x704015888f0022 0x24c4759403f8012) (w 0x3b5c1fb85fb0366 0x1fbc6538477111e 0x22142e783af1022 0x704015888d007e)) (q (w 0xae008800f000e 0x6a01fc1951189 0x2e0a00dc6590cae 0x6c1e681c7061e) (w 0x1e6c2a386a50426 0x2b844ab81ff0296 0xbcc01f82d30122 0x22c42c38007012a)))) (q (q (q (w 0x3f201fc58705e6 0x2b844ab81190226 0x89c44d839300f2 0x25417988b9007e) (w 0xfe2ea80070b0e 0x2401f82f3111d 0xac2c38011001e 0x17a41448026807f)) (q (w 0x2b8403c88bd116e 0x3e82023c3e5012a 0x79415c85e90036 0x8e40ff8547000a) (w 0xff43e989570f36 0x2b840a583e5012a 0x13ea002c047113a 0xe146e889730f92))) (q (q (w 0x4ac52883770506 0x1f7c02e81028037 0x944504049875e 0x31c44488e890232) (w 0x173c2f480490cb2 0x3541f289570eea 0x6c003807915c2 0xad40028457113e)) (q (w 0x41c1f287550256 0x11c570814b00f2 0xa002c0070c52 0xcc132846d072a) (w 0x160c144828b06de 0x1445c88bf0bd2 0x1e457080d5008e 0x1d5431482f7012a))))))) (q (q (q (q (q (q (w 0x1c1fe87d307ca 0x5c037864c8007 0x9940a3846d0572 0xa241458033042e) (w 0x17a40a580d506de 0x1b9c1f280a9030e 0x160c1fe87d312ae 0x99c134802c800b)) (q (w 0x222409580050d4a 0xc443888d111e 0x3c3148009007e 0xe008802b000e) (w 0x22dc2f48c670079 0xba002c7290eaa 0x181c09d401781aa 0x193c2448383092e))) (q (q (w 0x31a43b5872d02b2 0x17a4144828b18e2 0x5c00dc75518ce 0x1f4c4ab877505ee) (w 0x3541f2809507fa 0xe200bc07915c2 0xa246348cd70e36 0x2292012c7290bd2)) (q (w 0x1e45708005002e 0xf9431482f7012a 0x852002c5d5000e 0x193c32684b90b1a) (w 0x1cb400d827302b2 0x17a40128c690096 0x1ca44ab86e7030e 0xff43e983af0fbe)))) (q (q (q (w 0x541f2875518ce 0x540a78017808a 0x221c4468a37008a 0x18a417b85d5000a) (w 0x1cda002c68d000e 0xa240148cd706ba 0x22dc1a485e906de 0xf943948095117a)) (q (w 0x6e03c8ae101aa 0xf9445980350bd1 0x9603c8ae101aa 0x195400b85830025) (w 0x195463380250027 0xf943aa80950036 0x11400a814e802f 0x223451b80130037))) (q (q (w 0x1a340028017110e 0x1c008802b0006 0x3c314800905ee 0x1ebc01d8f0c8007) (w 0x1e94337865b0e16 0x1a94145828907fa 0x22d401388ba800b 0x61c2f482890522)) (q (w 0x1b9c1f2866f0152 0xc0401b401192ae 0x9cc0a58287042e 0x16e439481870bd2) (w 0x5e2c48cf30392 0x1f40418cc901c1 0x1c00785b9002e 0x255c37383e5039e))))) (q (q (q (q (w 0x5e0e080090006 0x5f421680050c09 0x34dc08388bb116a 0xff43e980a90022) (w 0xe4430084828023 0xc4239846d0e92 0x1a94002826904ce 0x7445d88b502fa)) (q (w 0x44044808f003e 0x2bc3378415000e 0x22fc01388b8800b 0x20c401888328023) (w 0x31c436d81190216 0xc4c39b801106ba 0xa2421683330082 0x61c2f4810701aa))) (q (q (w 0x1b9c33780070152 0x4631483e512ae 0x190c2c985fb0da9 0x1a94143826904ce) (w 0xa042d2838f07b2 0x20c66480e104c2 0x5c002801100fa 0x144c3d287b70382)) (q (w 0x2bc20a800707fa 0x160e780090006 0x226444d8e1f0035 0x61c00c86a48023) (w 0x1140898119029e 0x319c39489570dce 0x3200bc3e50eaa 0x2fac2d288a50dc2)))) (q (q (q (w 0x224a006c1cf0b12 0x1b9c00b88950002 0x1d54633872912ae 0x6453865507ca) (w 0x208453f883f1071 0x20aa00cc4651136 0x1a9441f80230216 0x22540088813002a)) (q (w 0x319c32a8017008a 0x22942e780010032 0xebc3aa8729001a 0x162c17b800707ca) (w 0x1400481cf0382 0x1932000c003001e 0x114047801505f6 0x22c40098c670caa))) (q (q (w 0x229411c89b91152 0x1d5417b800b0082 0xa541fe87d307ca 0x2640828750801b) (w 0x10b40058043033a 0xaa467085050296 0x103420882bb030e 0xd84526807d0716)) (q (w 0x4b464180b10fda 0xf5c0e0800d08ca 0x3c3148007052a 0x1400089570dce) (w 0x2e0e780090006 0x8445282391139 0x3b41e7815c801b 0x390429a83a303b2)))))) (q (q (q (w 0x28cc12c8ad914fa 0x3424791863f070e 0x11941b08d05076a 0x73c0058021001a) (w 0x24003800f0002 0x346a000c0050006 0x43f487cf0a0e 0x163e780008007)) (q (w 0x346a004c0f30205 0x2632a8009065e 0x24158832f1041 0x13fc1d787df114a) (w 0xc00281c10336 0xe00080070fd2 0x20b2003c7e90001 0x1c00281970196))) (w 0x10006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h31 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u32 := (R (R (R Z4069 u45 45) u96 96) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2499736 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z983 18),(R u98 Z1936 98),Z2761⟩,⟨⟨(R u15 Z305 15),Z4103,(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1179 u95 95) u119 119),Z2064,(R u92 Z3117 92)⟩,⟨Z504,(R u92 Z1369 92),Z2254,Z3462⟩,⟨(R u15 Z726 15),(R u32 (R (R Z1631 u28 28) u31 31) 32),Z2488,Z3703⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3917,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1044 u17 17),(R Z1984 u55 55),(R Z2801 u114 114)⟩,⟨⟨Z342,(R (R Z4128 u45 45) u109 109),Z342,Z342⟩,Z1211,(R u98 Z2148 98),Z3211⟩,⟨Z541,(R (R u92 Z1446 92) u96 96),Z2342,Z3536⟩,⟨(R u32 Z789 32),Z1779,(R (R Z2645 u119 119) u123 123),Z3773⟩⟩,⟨⟨⟨Z194,Z3950,Z194,Z194⟩,(R Z1074 u81 81),Z2014,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z394,Z4163,Z394,Z394⟩,(R u57 Z1245 57),(R Z2193 u59 59),(R u63 Z3267 63)⟩,⟨(R u92 Z603 92),Z1493,(R Z2379 u109 109),Z3589⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),Z2682,Z3823⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4040 u45 45) u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2043,Z3003⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),Z2228,Z3331⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1515 32),Z2459,Z3639⟩,⟨Z950,(R (R Z1877 u33 33) u45 45),(R (R Z2726 u55 55) u61 61),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3896,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R Z2779 u50 50)⟩,⟨⟨(R u15 Z314 15),Z4109,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1184 32),(R (R Z2086 u33 33) u45 45),(R u127 Z3165 127)⟩,⟨(R u15 Z513 15),(R (R Z1393 u95 95) u123 123),Z2258,Z3467⟩,⟨(R (R u15 Z749 15) u31 31),(R u98 Z1736 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3719⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,Z1989,Z2859⟩,⟨⟨(R Z350 u79 79),Z4135,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1218,(R u98 Z2157 98),Z3223⟩,⟨Z548,Z1455,(R Z2351 u45 45),Z3543⟩,⟨Z795,Z1790,Z2653,Z3791⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3956,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2021,(R u57 Z2922 57)⟩,⟨Z402,(R u57 Z1254 57),Z2198,(R u63 (R u32 Z3271 32) 63)⟩,⟨Z613,(R Z1497 u95 95),(R u63 (R u15 Z2392 15) 63),Z3613⟩,⟨Z917,(R u98 Z1829 98),Z2692,Z3829⟩⟩,⟨⟨⟨Z276,Z4046,Z276,Z276⟩,Z1135,Z2047,(R (R Z3013 u114 114) u121 121)⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2233,Z3339⟩,⟨Z701,Z1533,Z2465,Z3661⟩,⟨Z961,(R (R Z1900 u97 97) u109 109),Z2736,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3906,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u82 Z1010 82) 92),(R u98 Z1950 98),Z2787⟩,⟨⟨(R u15 Z318 15),(R (R Z4114 u45 45) u109 109),(R u15 Z318 15),(R u15 Z318 15)⟩,(R u32 Z1191 32),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3196⟩,⟨(R u15 Z524 15),(R u92 Z1429 92),Z2265,Z3493⟩,⟨(R u15 Z779 15),Z1754,(R (R Z2616 u55 55) u59 59),Z3745⟩⟩,⟨⟨⟨Z172,Z3934,Z172,Z172⟩,Z1059,Z2002,(R Z2881 u55 55)⟩,⟨⟨Z363,Z4140,Z363,Z363⟩,(R Z1230 u96 96),(R u98 Z2163 98),(R Z3227 u128 128)⟩,⟨(R Z561 u79 79),(R (R Z1471 u31 31) u61 61),Z2369,Z3560⟩,⟨Z816,(R Z1794 u97 97),Z2664,Z3799⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4017,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1108 82),Z2029,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨Z406,Z1267,(R Z2217 u123 123),Z3317⟩,⟨(R u15 Z621 15),(R u32 Z1501 32),(R u127 Z2414 127),Z3617⟩,⟨Z934,(R u98 Z1839 98),(R Z2697 u114 114),Z3835⟩⟩,⟨⟨⟨Z287,Z4054,Z287,Z287⟩,(R (R Z1154 u31 31) u55 55),Z2054,Z3085⟩,⟨Z455,(R u82 Z1331 82),Z2240,Z3412⟩,⟨Z715,Z1545,Z2472,Z3680⟩,⟨(R Z965 u81 81),(R u34 Z1906 34),(R Z2747 u119 119),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3912,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,Z1971,Z2794⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,(R u32 Z1199 32),(R u34 Z2125 34),(R Z3200 u61 61)⟩,⟨(R u15 Z530 15),(R (R u92 Z1441 92) u96 96),Z2269,Z3500⟩,⟨(R u15 Z784 15),(R Z1768 u33 33),Z2630,Z3760⟩⟩,⟨⟨⟨Z186,Z3939,Z186,Z186⟩,Z1069,(R Z2009 u119 119),Z2898⟩,⟨⟨Z386,Z4157,Z386,Z386⟩,Z1235,Z2174,(R u127 Z3255 127)⟩,⟨(R Z586 u28 28),Z1480,Z2375,Z3575⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1800 34),Z2678,Z3806⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1115 82),Z2039,(R u57 Z2969 57)⟩,⟨(R u1 Z421 1),Z1288,(R Z2222 u123 123),Z3323⟩,⟨Z650,Z1510,Z2435,Z3632⟩,⟨(R Z938 u17 17),Z1852,Z2719,Z3848⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4060,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1161,Z2058,(R (R Z3096 u28 28) u59 59)⟩,⟨Z489,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2247,Z3445⟩,⟨Z721,(R u32 Z1620 32),(R Z2484 u128 128),Z3690⟩,⟨Z970,(R u34 Z1917 34),(R Z2752 u119 119),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3885,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z997 82),(R u98 Z1937 98),Z2767⟩,⟨⟨(R u15 Z308 15),(R (R Z4104 u45 45) u109 109),(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1180 u95 95) u119 119),(R u57 Z2067 57),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z506 u66 66),(R u92 Z1370 92),Z2255,Z3463⟩,⟨(R u15 Z735 15),(R u34 Z1723 34),(R u57 Z2499 57),Z3704⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3918,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1046 u17 17),Z1985,(R Z2802 u114 114)⟩,⟨⟨Z345,(R (R Z4129 u45 45) u109 109),Z345,Z345⟩,Z1212,(R u98 Z2151 98),Z3212⟩,⟨Z542,Z1447,Z2343,Z3539⟩,⟨(R u32 Z791 32),Z1780,(R (R Z2646 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z3951 u45 45) u109 109),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1076,Z2016,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z395,Z4164,Z395,Z395⟩,Z1247,(R Z2195 u59 59),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u92 Z608 92),(R Z1494 u95 95),(R Z2380 u109 109),Z3593⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2683,Z3826⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4041,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,Z2044,Z3004⟩,⟨(R u65 Z440 65),(R u92 (R u82 Z1316 82) 92),Z2229,Z3333⟩,⟨(R (R Z670 u79 79) u109 109),(R u32 Z1516 32),Z2460,Z3641⟩,⟨Z951,Z1881,Z2732,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3900,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u92 (R u82 Z1007 82) 92),(R u98 Z1944 98),Z2781⟩,⟨⟨(R u15 Z315 15),Z4110,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1187 32),Z2094,(R (R Z3175 u109 109) u121 121)⟩,⟨(R u15 Z517 15),(R u92 Z1423 92),Z2259,Z3488⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1739 98),Z2594,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z1991,Z2872⟩,⟨⟨(R Z351 u79 79),Z4136,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1224,(R u98 Z2158 98),(R Z3224 u128 128)⟩,⟨Z554,Z1464,(R Z2354 u45 45),Z3546⟩,⟨(R u32 Z796 32),Z1791,Z2654,Z3792⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3957,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2025,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨Z403,(R Z1256 u17 17),Z2200,(R u63 Z3272 63)⟩,⟨Z618,Z1498,(R u63 Z2399 63),Z3614⟩,⟨Z922,(R u98 Z1836 98),(R Z2694 u114 114),Z3830⟩⟩,⟨⟨⟨Z277,Z4048,Z277,Z277⟩,Z1141,Z2051,(R (R Z3015 u114 114) u121 121)⟩,⟨(R u65 Z449 65),(R u92 (R u82 Z1325 82) 92),Z2235,Z3341⟩,⟨Z702,Z1534,Z2466,Z3663⟩,⟨Z962,(R (R Z1903 u97 97) u109 109),Z2743,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3907,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u92 (R u82 Z1011 82) 92),Z1955,Z2788⟩,⟨⟨Z319,Z4115,Z319,Z319⟩,Z1192,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3197⟩,⟨(R u15 Z525 15),(R u92 Z1430 92),Z2266,Z3495⟩,⟨(R u32 (R u15 Z780 15) 32),Z1763,(R (R Z2619 u55 55) u59 59),Z3749⟩⟩,⟨⟨⟨Z174,Z3935,Z174,Z174⟩,Z1063,(R Z2005 u119 119),(R Z2883 u55 55)⟩,⟨⟨Z377,Z4153,Z377,Z377⟩,(R Z1232 u96 96),Z2166,(R Z3229 u128 128)⟩,⟨(R Z563 u79 79),(R (R Z1473 u31 31) u61 61),Z2370,Z3561⟩,⟨Z818,(R Z1795 u97 97),Z2665,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4022,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2031,Z2965⟩,⟨(R u1 Z411 1),Z1273,(R Z2219 u123 123),Z3318⟩,⟨(R u15 Z630 15),(R u32 Z1502 32),(R u127 Z2416 127),Z3618⟩,⟨Z935,(R u98 Z1840 98),(R Z2699 u114 114),Z3837⟩⟩,⟨⟨⟨Z288,(R (R Z4055 u45 45) u109 109),Z288,Z288⟩,(R (R Z1155 u31 31) u55 55),Z2055,(R Z3092 u59 59)⟩,⟨(R Z484 u2 2),(R u82 Z1332 82),Z2241,Z3427⟩,⟨Z718,Z1546,Z2474,Z3684⟩,⟨(R Z966 u81 81),(R u34 Z1910 34),(R Z2748 u119 119),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3913,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1038,(R Z1979 u55 55),Z2795⟩,⟨⟨Z332,Z4123,Z332,Z332⟩,(R u32 Z1200 32),(R u34 Z2128 34),(R Z3201 u61 61)⟩,⟨(R u15 Z531 15),(R (R u92 Z1442 92) u96 96),Z2273,Z3517⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1770 u33 33),(R (R Z2641 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3944,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1070 u81 81),(R Z2010 u119 119),Z2901⟩,⟨⟨Z387,Z4158,Z387,Z387⟩,Z1236,Z2179,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R Z588 u28 28),Z1482,(R Z2376 u109 109),Z3577⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1801 34),Z2679,Z3810⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1119 82),Z2040,(R u57 Z2972 57)⟩,⟨(R u1 Z423 1),(R u18 Z1293 18),Z2223,Z3325⟩,⟨Z652,(R u32 Z1512 32),Z2448,Z3633⟩,⟨(R Z940 u17 17),Z1855,(R (R Z2721 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4061,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1167,Z2059,Z3111⟩,⟨Z491,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2250,Z3447⟩,⟨Z722,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z2485 u128 128),Z3691⟩,⟨(R u18 Z971 18),(R u34 Z1922 34),Z2753,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3886,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 (R u82 Z998 82) 92),(R u98 Z1938 98),Z2768⟩,⟨⟨(R u15 Z309 15),Z4105,(R u15 Z309 15),(R u15 Z309 15)⟩,(R (R Z1181 u95 95) u119 119),(R u57 Z2074 57),(R u127 Z3152 127)⟩,⟨(R Z509 u66 66),(R u92 Z1375 92),Z2256,Z3464⟩,⟨(R (R u15 Z747 15) u31 31),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3706⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1048 u17 17),Z1986,(R Z2804 u114 114)⟩,⟨⟨(R Z347 u79 79),(R (R Z4131 u45 45) u109 109),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1214,(R u98 Z2152 98),Z3220⟩,⟨Z546,Z1452,Z2344,Z3540⟩,⟨(R u32 Z793 32),Z1781,Z2647,Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3952,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),Z2019,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,(R u57 Z1248 57),(R Z2196 u59 59),(R u63 Z3269 63)⟩,⟨(R u92 Z610 92),(R Z1495 u95 95),Z2382,Z3596⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),Z2690,Z3827⟩⟩,⟨⟨⟨Z244,Z4044,Z244,Z244⟩,Z1130,Z2045,Z3007⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2230,Z3335⟩,⟨Z671,Z1525,Z2462,Z3642⟩,⟨Z952,Z1882,Z2733,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,Z3901,Z88,Z88⟩,(R u82 Z1008 82),(R u98 Z1948 98),Z2782⟩,⟨⟨Z316,Z4112,Z316,Z316⟩,Z1189,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3177⟩,⟨(R u15 Z518 15),(R u92 Z1424 92),Z2261,Z3489⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2598,Z3726⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3930 u45 45) u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z1993,Z2878⟩,⟨⟨(R Z352 u79 79),Z4137,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1227,(R u98 Z2160 98),(R Z3225 u128 128)⟩,⟨Z558,(R (R Z1469 u31 31) u61 61),Z2367,Z3553⟩,⟨(R u32 Z797 32),Z1792,Z2655,Z3793⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3959,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2026,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨Z404,Z1262,Z2205,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u15 Z619 15),(R Z1499 u95 95),(R u63 (R u15 Z2401 15) 63),Z3615⟩,⟨Z924,(R u98 Z1837 98),(R Z2695 u114 114),Z3832⟩⟩,⟨⟨⟨Z281,Z4049,Z281,Z281⟩,(R (R Z1151 u31 31) u55 55),Z2052,(R (R Z3016 u114 114) u121 121)⟩,⟨(R u65 Z450 65),(R u92 (R u82 Z1328 82) 92),Z2236,Z3395⟩,⟨Z706,Z1535,Z2468,Z3668⟩,⟨Z963,(R (R Z1904 u97 97) u109 109),Z2745,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z3908 u45 45) u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1012 82),Z1958,Z2789⟩,⟨⟨(R u15 Z320 15),Z4119,(R u15 Z320 15),(R u15 Z320 15)⟩,(R u32 Z1196 32),Z2117,(R Z3198 u61 61)⟩,⟨Z528,(R u92 Z1436 92),Z2267,Z3496⟩,⟨(R u15 Z782 15),Z1765,(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,Z1064,(R Z2007 u119 119),(R Z2884 u55 55)⟩,⟨⟨Z383,Z4154,Z383,Z383⟩,(R Z1233 u96 96),Z2170,(R u63 Z3235 63)⟩,⟨(R Z564 u79 79),Z1478,Z2371,Z3572⟩,⟨Z821,(R Z1796 u97 97),(R Z2670 u50 50),Z3801⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4024 u45 45) u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1113 82),Z2033,(R u57 Z2966 57)⟩,⟨(R u1 Z417 1),(R (R Z1285 u81 81) u121 121),(R Z2220 u123 123),Z3319⟩,⟨(R u15 Z632 15),(R u32 Z1503 32),(R u127 Z2425 127),Z3619⟩,⟨Z936,(R u98 Z1841 98),Z2700,Z3839⟩⟩,⟨⟨⟨Z289,Z4056,Z289,Z289⟩,Z1156,Z2056,(R (R Z3093 u28 28) u59 59)⟩,⟨Z486,(R u82 Z1334 82),Z2242,Z3432⟩,⟨Z719,(R Z1548 u96 96),Z2476,Z3686⟩,⟨(R Z967 u81 81),(R u34 Z1911 34),(R Z2749 u119 119),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3914,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R Z1982 u55 55),Z2799⟩,⟨⟨Z333,(R (R Z4124 u45 45) u109 109),Z333,Z333⟩,(R u32 Z1202 32),(R u34 Z2134 34),Z3208⟩,⟨Z532,(R (R u92 Z1443 92) u96 96),Z2329,Z3521⟩,⟨(R u15 Z786 15),Z1777,(R (R Z2642 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3945,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1071 u81 81),Z2011,Z2904⟩,⟨⟨Z388,Z4160,Z388,Z388⟩,(R u57 Z1239 57),Z2185,(R u63 Z3265 63)⟩,⟨(R Z590 u28 28),Z1490,(R Z2377 u109 109),Z3578⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1802 34),Z2680,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4038,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z2041,Z2977⟩,⟨(R u1 Z424 1),(R u18 Z1297 18),Z2224,Z3327⟩,⟨(R (R Z666 u79 79) u109 109),(R u32 Z1513 32),Z2453,Z3635⟩,⟨(R Z941 u17 17),Z1868,(R (R Z2722 u55 55) u61 61),Z3854⟩⟩,⟨⟨⟨Z300,Z4063,Z300,Z300⟩,(R Z1176 u95 95),Z2060,(R u92 Z3112 92)⟩,⟨Z497,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2252,Z3449⟩,⟨Z723,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z2486 u128 128),Z3696⟩,⟨(R u18 Z974 18),(R u34 Z1923 34),Z2755,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u98 Z1942 98),(R Z2776 u50 50)⟩,⟨⟨Z310,Z4108,Z310,Z310⟩,Z1182,(R u57 Z2080 57),(R u127 Z3154 127)⟩,⟨Z512,Z1381,Z2257,Z3465⟩,⟨(R (R u15 Z748 15) u31 31),(R u98 Z1735 98),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3716⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3924,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,Z1988,(R Z2805 u114 114)⟩,⟨⟨(R Z348 u79 79),(R (R Z4132 u45 45) u109 109),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1215,(R u98 Z2154 98),Z3221⟩,⟨Z547,Z1453,Z2345,Z3542⟩,⟨(R u32 Z794 32),Z1789,Z2652,Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3955,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),Z2020,(R Z2911 u128 128)⟩,⟨Z401,(R u57 Z1251 57),Z2197,(R u63 Z3270 63)⟩,⟨(R u92 Z611 92),(R Z1496 u95 95),(R u63 Z2390 63),Z3602⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),Z2691,Z3828⟩⟩,⟨⟨⟨Z275,Z4045,Z275,Z275⟩,Z1132,Z2046,Z3010⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2231,Z3337⟩,⟨Z679,Z1532,Z2463,Z3651⟩,⟨Z960,Z1894,Z2735,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3902,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),(R u98 Z1949 98),Z2783⟩,⟨⟨(R u15 Z317 15),Z4113,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1190 32),(R (R Z2112 u97 97) u109 109),Z3195⟩,⟨(R u15 Z519 15),(R u92 Z1428 92),Z2262,Z3491⟩,⟨(R u15 Z778 15),Z1746,(R (R Z2615 u55 55) u59 59),Z3729⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,Z1058,Z1999,(R Z2880 u55 55)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,(R Z1229 u96 96),(R u98 Z2161 98),(R Z3226 u128 128)⟩,⟨(R Z559 u79 79),(R (R Z1470 u31 31) u61 61),Z2368,Z3559⟩,⟨Z814,(R Z1793 u97 97),Z2656,Z3794⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3960,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1107 82),Z2028,(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨Z405,Z1264,Z2211,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u15 Z620 15),Z1500,(R u63 (R u15 Z2402 15) 63),Z3616⟩,⟨Z926,(R u98 Z1838 98),(R Z2696 u114 114),Z3833⟩⟩,⟨⟨⟨Z283,Z4053,Z283,Z283⟩,(R (R Z1153 u31 31) u55 55),Z2053,Z3071⟩,⟨(R u65 Z452 65),(R u92 (R u82 Z1329 82) 92),Z2239,Z3397⟩,⟨Z713,Z1536,Z2470,Z3670⟩,⟨(R Z964 u81 81),Z1905,Z2746,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3909,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,Z1962,Z2793⟩,⟨⟨Z329,Z4120,Z329,Z329⟩,(R u32 Z1197 32),(R u34 Z2122 34),(R Z3199 u61 61)⟩,⟨(R u15 Z529 15),(R u92 Z1440 92),Z2268,Z3498⟩,⟨(R u32 (R u15 Z783 15) 32),Z1766,Z2624,Z3758⟩⟩,⟨⟨⟨Z185,Z3938,Z185,Z185⟩,Z1065,(R Z2008 u119 119),Z2897⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,(R Z1234 u96 96),Z2172,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z565,Z1479,Z2374,Z3574⟩,⟨(R (R Z824 u79 79) u96 96),Z1799,(R Z2673 u50 50),Z3803⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1114 82),Z2034,(R u57 Z2968 57)⟩,⟨(R u1 Z420 1),(R (R Z1286 u81 81) u121 121),(R Z2221 u123 123),Z3321⟩,⟨(R Z643 u45 45),(R u32 Z1504 32),(R (R Z2430 u79 79) u109 109),Z3620⟩,⟨Z937,Z1850,Z2707,Z3841⟩⟩,⟨⟨⟨Z293,Z4059,Z293,Z293⟩,Z1158,Z2057,(R (R Z3094 u28 28) u59 59)⟩,⟨Z488,Z1341,Z2243,Z3437⟩,⟨Z720,(R Z1552 u96 96),(R Z2482 u128 128),Z3688⟩,⟨(R Z969 u81 81),(R u34 Z1916 34),(R Z2750 u119 119),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3916,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1043,(R Z1983 u55 55),(R Z2800 u114 114)⟩,⟨⟨Z336,(R (R Z4127 u45 45) u109 109),Z336,Z336⟩,Z1205,(R u98 Z2145 98),Z3209⟩,⟨Z536,(R (R u92 Z1445 92) u96 96),Z2341,Z3524⟩,⟨(R u32 (R u15 Z787 15) 32),Z1778,(R Z2643 u119 119),Z3764⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1072 u81 81),Z2013,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z392,Z4161,Z392,Z392⟩,(R u57 Z1242 57),(R Z2191 u59 59),(R u63 Z3266 63)⟩,⟨(R u92 Z597 92),Z1491,(R Z2378 u109 109),Z3579⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1811 34),Z2681,Z3817⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z2042,(R Z2991 u50 50)⟩,⟨(R u1 Z426 1),(R u18 Z1305 18),Z2226,Z3328⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1514 32),Z2458,Z3637⟩,⟨Z948,(R (R Z1874 u33 33) u45 45),(R (R Z2724 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4064,(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1177 u95 95) u119 119),Z2063,(R u92 Z3113 92)⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2253,Z3460⟩,⟨(R u15 Z725 15),(R u32 (R Z1630 u31 31) 32),(R Z2487 u128 128),Z3697⟩,⟨(R u18 Z982 18),(R u98 Z1932 98),Z2756,Z3883⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
