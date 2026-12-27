import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s1313607 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 32439015923739) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 114910844559503) (lf 127007486189767) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 85837127663781805736280084) (lf 62127843434573) (lf 2039929) (lf 131953878499386)) (node (lf 11142112670088899641358) (lf 66526963769431) (lf 3178789) (lf 11142112670088899641358))) (node (node (lf 10134610055) (lf 68723570860085) (lf 958565) (lf 3457393)) (node (lf 14161436819) (lf 15638012103) (lf 139104127639757) (lf 10940022812)) (node (lf 1228942) (lf 132506252353741) (lf 16980599019) (lf 126458199326806)) (node (lf 1466419) (lf 123709622493337) (lf 3309881) (lf 1466419))) (node (node (lf 5033517067) (lf 174826577149998) (lf 9076843046387410583718) (lf 3506553)) (node (lf 10268893331) (lf 129206509461643) (lf 132506990739632) (lf 13825761358)) (node (lf 15302295714) (lf 118211795902611) (lf 139104664527069) (lf 16913309820)) (node (lf 12416622741) (lf 8389402717) (lf 3211591) (lf 12416622741))) (node (node (lf 43433863553039) (lf 1745101) (lf 1080992019110461640) (lf 3539327)) (node (lf 84628054252200188107210760) (lf 1695823) (lf 8389566517) (lf 123156980039726)) (node (lf 90067113590792198824411146) (lf 12617996333166656897094) (lf 8658067553) (lf 90067113590792198824411146)) (node (lf 135252279607446) (lf 139103053717661) (lf 3391835) (lf 135252279607446)))) (node (node (node (lf 1204363) (lf 11584834533905444192282) (lf 15101296856) (lf 3309929)) (node (lf 1812127763) (lf 127007486173319) (lf 68727060930667) (lf 102264782405656)) (node (lf 121508719730829) (lf 62127843434513) (lf 13872528070710125199416) (lf 15435874371)) (node (lf 792729753094504590) (lf 66526963769417) (lf 3326245) (lf 792729753094504590))) (node (node (lf 13355901063) (lf 12685107381) (lf 2007269) (lf 3359091)) (node (lf 29139004497941) (lf 14564270217) (lf 1135039063399366860) (lf 117658213859356)) (node (lf 53328528777233) (lf 123709085524113) (lf 2072701) (lf 138552827412566)) (node (lf 12148170899) (lf 8265118743802991411352) (lf 3506491) (lf 12148170899))) (node (node (lf 10403045515) (lf 1540280) (lf 62129454243913) (lf 3391869)) (node (lf 14429659287) (lf 7315497035) (lf 7852548179) (lf 1876131)) (node (lf 15503581351) (lf 14564368595) (lf 1139548161054703804) (lf 138553901154406)) (node (lf 16443154581) (lf 8389369933) (lf 3359055) (lf 16443154581))) (node (node (lf 113809185431687) (lf 1630279) (lf 59930565173323) (lf 10939924496)) (node (lf 972878684850651272) (lf 12322848423588720590862) (lf 139104933028053) (lf 128654538260526)) (node (lf 129205167022219) (lf 135804250415303) (lf 3162371) (lf 129205167022219)) (node (lf 66524279021593) (lf 6510338127) (lf 3318163) (lf 66524279021593)))) (node (node (node (lf 1543626759) (lf 102816351084699) (lf 1859683) (lf 3457387)) (node (lf 10134659219) (lf 1035945575462789254) (lf 68726792478765) (lf 123155503644696)) (node (lf 990895282651873420) (lf 62128917192721) (lf 136905641238745) (lf 15369617486)) (node (lf 96218677297294) (lf 119311441764505) (lf 3359023) (lf 96218677297294))) (node (node (lf 109960827576454) (lf 139100906021045) (lf 1612345848116297766) (lf 3277173)) (node (lf 117108525703317) (lf 7181279307) (lf 13577380161132188991536) (lf 128653330300956)) (node (lf 417827) (lf 8855446076609772716176) (lf 14020102025498824900668) (lf 131956428636256)) (node (lf 4094074931) (lf 6241738779) (lf 3547567) (lf 4094074931))) (node (node (lf 13624369291) (lf 614467) (lf 66528037642281) (lf 3506557)) (node (lf 14429642899) (lf 14832738507) (lf 203417436569650) (lf 16107044899)) (node (lf 3825541159) (lf 14832836821) (lf 1056863) (lf 136355548954736)) (node (lf 16577405095) (lf 68725987057741) (lf 3490127) (lf 16577405095))) (node (node (lf 13892706443) (lf 56630687948871) (lf 1630361895557480490) (lf 117657408552976)) (node (lf 3959644179) (lf 114912858267791) (lf 1117027413064843444) (lf 12482797626)) (node (lf 1053944578863022218) (lf 972895731106496662) (lf 3350935) (lf 1053944578863022218)) (node (lf 1515673) (lf 1843297) (lf 3473761) (lf 1515673)))) (node (node (node (lf 4764917767) (lf 1126003273486450842) (lf 128658163130530) (lf 3285391)) (node (lf 12013723795) (lf 7047094345) (lf 110016824868412175078228012) (lf 128653061865496)) (node (lf 10335993998) (lf 123709085573321) (lf 1121531563521933496) (lf 136353267253326)) (node (lf 11879702673) (lf 136903762043081) (lf 3506479) (lf 11879702673))) (node (node (lf 2885804043) (lf 16980091037) (lf 128108608413863) (lf 3408249)) (node (lf 954862087519248530) (lf 7181262859) (lf 132507057856689) (lf 11677319203)) (node (lf 1466531) (lf 5704933395) (lf 139105067245757) (lf 15705350250)) (node (lf 12416622771) (lf 1558297153620230170) (lf 3260741) (lf 12416622771))) (node (node (lf 112160656171146) (lf 11953940565911115726914) (lf 136905372803303) (lf 3408255)) (node (lf 1761431) (lf 15906513101) (lf 8389599349) (lf 102266258800686)) (node (lf 7046897705) (lf 14832803989) (lf 2056439) (lf 7046897705)) (node (lf 16577257623) (lf 123709890928797) (lf 3473751) (lf 16577257623))) (node (node (lf 13892968591) (lf 98530627489893313900199942) (lf 138004481728715) (lf 126453501706256)) (node (lf 12550627475) (lf 114363102445710) (lf 2040055) (lf 12483076154)) (node (lf 1433647) (lf 1777753) (lf 3547567) (lf 1433647)) (node (lf 16711622837) (lf 53332287299617) (lf 3309923) (lf 16711622837))))) (node (node (node (node (lf 1138823) (lf 11584834534455804051498) (lf 106390194929469984315408416) (lf 3457383)) (node (lf 936828446616682632) (lf 127008023060679) (lf 1126029664986939562) (lf 10200834072)) (node (lf 103914386186389) (lf 53331750412361) (lf 66528306077785) (lf 136351925076026)) (node (lf 97318524510351) (lf 53332287348761) (lf 3227941) (lf 97318524510351))) (node (node (lf 11208351879) (lf 68723570860061) (lf 1876195) (lf 3482023)) (node (lf 7748434236364146507923) (lf 14564335817) (lf 139104396091597) (lf 95667980976156)) (node (lf 10335993998) (lf 123709085556881) (lf 16980598971) (lf 128657222615126)) (node (lf 3959857203) (lf 136904298930377) (lf 3359035) (lf 3959857203))) (node (node (lf 9597722763) (lf 12685090993) (lf 1108012517094375590) (lf 3187075)) (node (lf 118207768879251) (lf 113263389532298) (lf 132506990543024) (lf 14362001443)) (node (lf 1368103) (lf 14228807826) (lf 139104664527037) (lf 128658296356966)) (node (lf 16443187381) (lf 6510321693) (lf 3342663) (lf 16443187381))) (node (node (lf 9731956875) (lf 1876173) (lf 1117020816129425608) (lf 83572547584016)) (node (lf 828746454143238280) (lf 44535523139655) (lf 68727597867093) (lf 11677769774)) (node (lf 102816082649227) (lf 12617996333166656897046) (lf 8658034801) (lf 102816082649227)) (node (lf 135251876954262) (lf 1135028616360984732) (lf 3440987) (lf 135251876954262)))) (node (node (node (lf 1335435) (lf 103916399648923) (lf 15101296848) (lf 3342697)) (node (lf 3422740499) (lf 127008023044231) (lf 62129722712141) (lf 10201096216)) (node (lf 846763051944411276) (lf 62128917192781) (lf 13872528070710125068344) (lf 16107044931)) (node (lf 96768768688294) (lf 66526963769369) (lf 3309863) (lf 96768768688294))) (node (node (lf 13356032135) (lf 12685107357) (lf 1892455) (lf 3391859)) (node (lf 46731190542357) (lf 1663051) (lf 1974385) (lf 123155772080156)) (node (lf 53328528744465) (lf 132506252353681) (lf 70926889558109) (lf 15369764960)) (node (lf 12550824083) (lf 9150562459341049888920) (lf 3522875) (lf 12550824083))) (node (node (lf 11476787339) (lf 1540272) (lf 62129454243881) (lf 3416479)) (node (lf 118207768879239) (lf 7315529805) (lf 7852548147) (lf 15435874339)) (node (lf 15503515783) (lf 14832804051) (lf 1139548161054572732) (lf 131957099724906)) (node (lf 9002857885867424759956) (lf 6241755165) (lf 3408207) (lf 9002857885867424759956))) (node (node (lf 11745239183) (lf 47834058006599) (lf 1630362445917470794) (lf 95667175669776)) (node (lf 1269787) (lf 12322848423038629232654) (lf 139104933028021) (lf 131953073193006)) (node (lf 837765199679471754) (lf 119311441649815) (lf 3187075) (lf 837765199679471754)) (node (lf 1405154423310975000) (lf 778327) (lf 3375457) (lf 1405154423310975000)))) (node (node (node (lf 2617368583) (lf 138001260109979) (lf 7181492323) (lf 3244397)) (node (lf 10403094675) (lf 1646665) (lf 68727060930637) (lf 10201374744)) (node (lf 8117414155484147122316) (lf 123709085573325) (lf 136905641238713) (lf 126457662455886)) (node (lf 1450033) (lf 123709622509769) (lf 3408175) (lf 1450033))) (node (node (lf 109961364447366) (lf 139100906021021) (lf 1612345848116068390) (lf 3309941)) (node (lf 117110136348821) (lf 7181295691) (lf 13577380161132188794928) (lf 131951865233436)) (node (lf 811043) (lf 1728595) (lf 14020102025498824769596) (lf 136354475212896)) (node (lf 7852171315) (lf 1558297154291384394) (lf 3178821) (lf 7852171315))) (node (node (lf 13624500363) (lf 680003) (lf 108807456308923179341512744) (lf 3539325)) (node (lf 14429642899) (lf 15906480331) (lf 203417436438578) (lf 16107462768)) (node (lf 7046766631) (lf 16443449557) (lf 1056831) (lf 138554572243056)) (node (lf 16577405079) (lf 68725987057693) (lf 3359063) (lf 16577405079))) (node (node (lf 113811198697611) (lf 47834057990151) (lf 138004616012003) (lf 123154966773776)) (node (lf 10537361555) (lf 114363102478534) (lf 1135041811574325428) (lf 113262180548666)) (node (lf 3288703019) (lf 1108004270019068054) (lf 3449251) (lf 3288703019)) (node (lf 2039993) (lf 53332555800657) (lf 3490145) (lf 2039993)))) (node (node (node (lf 4765048839) (lf 1126003273486385306) (lf 827491) (lf 3375473)) (node (lf 14161207443) (lf 7047159881) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 10335993998) (lf 132505178595529) (lf 1121531563521802424) (lf 138552290541646)) (node (lf 16174686383) (lf 119311441666201) (lf 3522863) (lf 16174686383))) (node (node (lf 5033287691) (lf 139100905971869) (lf 127008828350631) (lf 3424633)) (node (lf 1237015) (lf 99740291179273090748661770) (lf 132507057660081) (lf 11678277678)) (node (lf 1859747) (lf 712787) (lf 139105067180253) (lf 16107044965)) (node (lf 12685058227) (lf 1810525) (lf 3293509) (lf 12685058227))) (node (node (lf 1171471) (lf 1679561) (lf 132506789404873) (lf 3441023)) (node (lf 14429642887) (lf 14027432077) (lf 8121131093) (lf 11677491246)) (node (lf 1400875) (lf 16443416725) (lf 2048246) (lf 1400875)) (node (lf 101167016493206) (lf 139103322218701) (lf 3490135) (lf 101167016493206))) (node (node (lf 7600842263877932630150) (lf 98531217785703672605851654) (lf 138004481728683) (lf 131951059927056)) (node (lf 12550627467) (lf 113813011087502) (lf 16577781975) (lf 15369453626)) (node (lf 34637770743847) (lf 53332287348821) (lf 3383707) (lf 34637770743847)) (node (lf 16711622809) (lf 106390194929471084095537232) (lf 3342691) (lf 16711622809))))) (node (node (node (node (lf 1204359) (lf 11584834534455804051482) (lf 123709890961617) (lf 3211625)) (node (lf 936845489248256140) (lf 127008023109831) (lf 1126029114627145898) (lf 10939990040)) (node (lf 121508719730843) (lf 62128917192783) (lf 66528306077753) (lf 138550948364346)) (node (lf 97318524477583) (lf 66526426882073) (lf 3260709) (lf 97318524477583))) (node (node (lf 13355835527) (lf 68723570810909) (lf 1908965) (lf 3506545)) (node (lf 1220629) (lf 15638077641) (lf 1080994218402152652) (lf 102265050841116)) (node (lf 18143888220177) (lf 132505178579089) (lf 16846250171) (lf 131955757547606)) (node (lf 11289668610479358230546) (lf 123709622395033) (lf 3391803) (lf 11289668610479358230546))) (node (node (lf 10403029131) (lf 12617973936) (lf 1908841) (lf 3219847)) (node (lf 10268893319) (lf 128656552321162) (lf 132506722107568) (lf 14362632278)) (node (lf 10846892702916925472774) (lf 1744981) (lf 139104127525053) (lf 131956831289446)) (node (lf 12685058197) (lf 8389369941) (lf 3162443) (lf 12685058197))) (node (node (lf 113809185431691) (lf 1876181) (lf 1117024664621449416) (lf 85771570872336)) (node (lf 972878684850667668) (lf 12322848423588720623686) (lf 68727597867061) (lf 15369355310)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 8658034785) (lf 129205167055019)) (node (lf 1515577) (lf 794719) (lf 3473755) (lf 1515577)))) (node (node (node (lf 1335443) (lf 138001394393267) (lf 15101264080) (lf 3359083)) (node (lf 3422773267) (lf 963883583378350214) (lf 62129722712109) (lf 113259898847256)) (node (lf 990878240020267148) (lf 62128917192777) (lf 13872528070709319761976) (lf 117661569302606)) (node (lf 96768768688270) (lf 123709622509781) (lf 3244331) (lf 96768768688270))) (node (node (lf 13745036271623) (lf 16980091067) (lf 57731273482311) (lf 3424627)) (node (lf 86321931657363) (lf 5302231115) (lf 62129722695761) (lf 15369207836)) (node (lf 319523) (lf 8265082710607389065360) (lf 68727329366109) (lf 126458870415456)) (node (lf 837768498751226002) (lf 9150593986187708924056) (lf 3309887) (lf 837768498751226002))) (node (node (lf 13624270987) (lf 1507504) (lf 66527500755017) (lf 3441021)) (node (lf 14429659287) (lf 7315628109) (lf 7852417075) (lf 15436374118)) (node (lf 1035923583015338118) (lf 16443416787) (lf 1139548160517701820) (lf 136355146301546)) (node (lf 12416606359) (lf 8389369885) (lf 3440975) (lf 12416606359))) (node (node (lf 13892722831) (lf 56630151028807) (lf 1630362445917470762) (lf 102264245534736)) (node (lf 1946378259) (lf 114912858300615) (lf 136905641074869) (lf 136351119769646)) (node (lf 1053944579064422562) (lf 118211661586583) (lf 3293443) (lf 1053944579064422562)) (node (lf 1515701) (lf 778319) (lf 3408225) (lf 1515701)))) (node (node (node (lf 4764852231) (lf 846779546229620890) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 14161191059) (lf 5973286983) (lf 68727060930605) (lf 15369175064)) (node (lf 990895282651824268) (lf 132505178595533) (lf 136904835801273) (lf 128656685744206)) (node (lf 62125695688721) (lf 136904298930391) (lf 3440943) (lf 62125695688721))) (node (node (lf 1138699) (lf 12685058205) (lf 1612345298024710182) (lf 3252619)) (node (lf 954848893111279762) (lf 5302214667) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 1368227) (lf 5839167571) (lf 14020102025498287898684) (lf 138553498501216)) (node (lf 4094107701) (lf 1558297154291384346) (lf 3195205) (lf 4094107701))) (node (node (lf 112709673787531) (lf 811075) (lf 108807751456828358694338600) (lf 3359103)) (node (lf 1237127) (lf 13758980237) (lf 203416228479026) (lf 16644333688)) (node (lf 3825606697) (lf 14564368533) (lf 778303) (lf 138555109113976)) (node (lf 12013854871) (lf 68725718556701) (lf 3408215) (lf 12013854871))) (node (node (lf 11745222791) (lf 56630151012359) (lf 130307900334283) (lf 9664503824)) (node (lf 10537361547) (lf 936862535504150670) (lf 16712130791) (lf 117660227125306)) (node (lf 7315234859) (lf 1108004270018969750) (lf 3482023) (lf 7315234859)) (node (lf 16711622809) (lf 53332555800609) (lf 3514795) (lf 16711622809)))) (node (node (node (lf 9597689991) (lf 1126002723126591642) (lf 860261) (lf 3408241)) (node (lf 12013756563) (lf 14027399367) (lf 139104396091627) (lf 136349643374616)) (node (lf 1261718) (lf 132506252353743) (lf 1121531562716496056) (lf 123159664394326)) (node (lf 16174686353) (lf 136903762043033) (lf 3162419) (lf 16174686353))) (node (node (lf 2885902347) (lf 1135011022429913244) (lf 1108013067185963206) (lf 3449251)) (node (lf 47830433718291) (lf 129206509478091) (lf 132506789224625) (lf 12482723875)) (node (lf 434221) (lf 5839151123) (lf 139105067180221) (lf 16108003440)) (node (lf 16443154611) (lf 6510321749) (lf 3342661) (lf 16443154611))) (node (node (lf 43431850270731) (lf 1745097) (lf 136904835915977) (lf 3473791)) (node (lf 84628054144109948558278664) (lf 15906611405) (lf 8121131061) (lf 113261375242286)) (node (lf 58827831894059) (lf 9003002018649834406036) (lf 8658067577) (lf 58827831894059)) (node (lf 135252279705766) (lf 123709890863261) (lf 3539287) (lf 135252279705766))) (node (node (lf 97316511015053) (lf 98531217821732469624815622) (lf 1126029664987136202) (lf 136349106503696)) (node (lf 837755303000948874) (lf 1712209) (lf 2023655) (lf 126456320278586)) (node (lf 11142112670088899674150) (lf 66526426882133) (lf 3522841) (lf 11142112670088899674150)) (node (lf 1531963) (lf 106390194929471084095537184) (lf 3359079) (lf 1531963))))) (node (node (node (node (lf 1335431) (lf 11584834534455803985946) (lf 123709823844560) (lf 3228009)) (node (lf 936845489248239752) (lf 118211393151111) (lf 1941613) (lf 95667712540696)) (node (lf 121508719730837) (lf 53331750412305) (lf 13872528070710125199448) (lf 14362001475)) (node (lf 96218744414351) (lf 66526963769429) (lf 3309861) (lf 96218744414351))) (node (node (lf 11208417415) (lf 68723570745373) (lf 1941733) (lf 3539313)) (node (lf 15944596496403) (lf 15638143177) (lf 1135037413930598604) (lf 113260167282716)) (node (lf 53328528777241) (lf 132506252353737) (lf 138555311341754) (lf 136353804124246)) (node (lf 12550840499) (lf 136904298930329) (lf 3473723) (lf 12550840499))) (node (node (lf 13624254603) (lf 12617973936) (lf 66528037642343) (lf 3375485)) (node (lf 1253527) (lf 1679437) (lf 1085497268139327664) (lf 15033720928)) (node (lf 11745419399) (lf 7852433491) (lf 1139548161054703836) (lf 136354877866086)) (node (lf 16443220149) (lf 6241820701) (lf 3342667) (lf 16443220149))) (node (node (lf 9731956871) (lf 125358554317000) (lf 1925227) (lf 9663963152)) (node (lf 972878684850667656) (lf 12322848423588720623630) (lf 112434676557187076642734132) (lf 126455514972206)) (node (lf 129204361715851) (lf 12617996332616565440534) (lf 8657969249) (lf 129204361715851)) (node (lf 66524279119897) (lf 6510338135) (lf 3490139) (lf 66524279119897)))) (node (node (node (lf 89070240874630) (lf 138001394393243) (lf 123709823844560) (lf 3391851)) (node (lf 5570453523) (lf 1035941177416278150) (lf 68726792478797) (lf 117657945423896)) (node (lf 990895282651873428) (lf 53331750363153) (lf 136905775456473) (lf 123159127523406)) (node (lf 96768768655502) (lf 136903762043093) (lf 3326251) (lf 96768768655502))) (node (node (lf 40133852274697) (lf 103916399665309) (lf 1612345848116297798) (lf 3506547)) (node (lf 117108525670547) (lf 58829174317131) (lf 13577380161132188991568) (lf 126454307012636)) (node (lf 352291) (lf 8855378520966094717072) (lf 14020102025498824900700) (lf 128657893703776)) (node (lf 1482805) (lf 6241804363) (lf 3350935) (lf 1482805))) (node (node (lf 11476885643) (lf 581699) (lf 66528037642313) (lf 3473789)) (node (lf 1237139) (lf 14027432139) (lf 203417436569682) (lf 15704809578)) (node (lf 3288670247) (lf 14295916693) (lf 1139544861982818492) (lf 138554169589866)) (node (lf 12416508055) (lf 68725987057749) (lf 3457359) (lf 12416508055))) (node (node (lf 11745222795) (lf 56630687899719) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 3959660571) (lf 114912858300559) (lf 1135043461982748852) (lf 138550143057966)) (node (lf 1053937981793255562) (lf 1108004270019068102) (lf 3326211) (lf 1053937981793255562)) (node (lf 16711622837) (lf 6376054863) (lf 3440993) (lf 16711622837)))) (node (node (node (lf 2617434119) (lf 1126003273486450858) (lf 126459139874978) (lf 3342701)) (node (lf 10403111059) (lf 7047028807) (lf 110016382146554406048989228) (lf 126454038577176)) (node (lf 10403111055) (lf 114912858316945) (lf 1121531563521933528) (lf 131955220676686)) (node (lf 62125695672337) (lf 123709622509721) (lf 3457327) (lf 62125695672337))) (node (node (lf 1812062219) (lf 16980091061) (lf 128108608643239) (lf 3375481)) (node (lf 954862087250813074) (lf 58829174300683) (lf 132507057856721) (lf 138548935098396)) (node (lf 1400995) (lf 696403) (lf 139105067245805) (lf 15436914790)) (node (lf 7852204085) (lf 1558297154291318810) (lf 3227973) (lf 7852204085))) (node (node (lf 112159850864778) (lf 630857) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 14429642887) (lf 14832771277) (lf 2007157) (lf 16912769148)) (node (lf 7046832169) (lf 16443482325) (lf 210015311609918) (lf 7046832169)) (node (lf 16577355927) (lf 139103322218709) (lf 3424599) (lf 16577355927))) (node (node (lf 13892706439) (lf 56630687883271) (lf 138004616011979) (lf 15369109520)) (node (lf 12550643867) (lf 114363102478478) (lf 16712130775) (lf 123157785346106)) (node (lf 7315267629) (lf 1108003719927611542) (lf 3514795) (lf 7315267629)) (node (lf 12416622745) (lf 53332555735073) (lf 3162467) (lf 12416622745)))) (node (node (node (lf 11208302727) (lf 1548349) (lf 893029) (lf 3441009)) (node (lf 14161240211) (lf 14564270279) (lf 132507057873101) (lf 138548666662936)) (node (lf 1261710) (lf 123709085573265) (lf 1121530463204868280) (lf 15369683030)) (node (lf 131953275027600) (lf 136904298930389) (lf 3277107) (lf 131953275027600))) (node (node (lf 5033385995) (lf 4228341807) (lf 1108013067185963174) (lf 3473785)) (node (lf 47830433718279) (lf 113813212455051) (lf 132506990739664) (lf 12483584058)) (node (lf 10773348927599370633250) (lf 679955) (lf 139105067049149) (lf 16644874360)) (node (lf 12685090997) (lf 6510321741) (lf 3162439) (lf 12685090997))) (node (node (lf 43431850270727) (lf 1876169) (lf 136905372803273) (lf 3506559)) (node (lf 84628054252200188107210772) (lf 14832738445) (lf 8389566549) (lf 117659421818926)) (node (lf 58827831861259) (lf 1761367) (lf 8658067569) (lf 58827831861259)) (node (lf 135252279705750) (lf 139103322218653) (lf 3359067) (lf 135252279705750))) (node (node (lf 97316511015049) (lf 118211393167559) (lf 1126029664987136170) (lf 138548129792016)) (node (lf 1286173) (lf 53331750412365) (lf 2023639) (lf 128655343566906)) (node (lf 11142112670088899674126) (lf 53332287348809) (lf 3522845) (lf 11142112670088899674126)) (node (lf 33539064487963) (lf 106390194929471084095471648) (lf 3408231) (lf 33539064487963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5e33981950dc1 0xb923acc41f0931 0x99a3adc30507d2 0x195c2fe475d8546) (w 0x1cb422387328bfb 0x1cc41c5869a8ebf 0x3ac10c47618ea2 0x1d9631e863a8ec7)) (q (w 0x1d9e31d863d0c3d 0xe6c1334769896a 0x164632b85908737 0x18ec3b5c63d0bdd) (w 0x141a3b7c4010edb 0x19542ab4771888e 0x18ec28547738af6 0x195c2f547758ae6))) (q (q (w 0x1de632b86548eef 0x10043bdc5570bd6 0x1dfe2fe86368efb 0x19e22d1c6570b45) (w 0x180a3c0c7450622 0x1e1621a87838aea 0x155c3bcc7790c6d 0x1e260f281de8f0f)) (q (w 0x1d723c5c02105f1 0x186a3c6c2f9059e 0x184a3c7c6550cae 0x96424c85b70c6a) (w 0x1e463b487708933 0x1c723c9c65f0aad 0xbea3cac3e507d6 0x5740bf478d8f1a)))) (q (q (q (w 0x1676321859c8f2f 0x14c23ccc0d90245 0x8862ae84e50442 0xdd23cdc01f0065) (w 0x12c23cec29d0546 0x1224223850d0ece 0x87c3b1479f8aba 0x1e8624e84be8ec7)) (q (w 0x17b23d1c19b0499 0x10323d2c6490c96 0x13ec2ad47a7863a 0x1eae064811c8f53) (w 0x1b7a3d6c0c90241 0x1e408f47ab8f56 0x1ec6362800e8f5f 0x17ca2bdc57b0c8d))) (q (q (w 0x188c2e747b38bea 0x7ec1d3851e8b9f 0x1ed621284290e7e 0x17423dbc3270819) (w 0x1ee62cc85d18bea 0x17ac2efc6570bbd 0x15de2bb85a88f77 0x179a3dec64b0b49)) (q (w 0x177c32345778aee 0x1f061f587288f7f 0x3a3e1c6d7001d 0x1afc00747c58d8e) (w 0x1f2611e82488f8f 0x162412c85710b79 0xf5c18c82668f97 0x1f36204840d07b6))))) (q (q (q (q (w 0x155a3e7c28505e5 0xc4c205465b8cb6 0xe8413383db0fa3 0x99a3e9c7cd074a) (w 0xe6a3eac3db07ae 0x1f4c38643918722 0xe6e1f583ed0e3e 0x1c3a2cbc5750b2d)) (q (w 0x191a3e9c7c500e2 0x1e437047d78b22 0xc4c13347d98e1e 0x1f761f5871e8fb7) (w 0x77a364c6c9001d 0x10a42a347df89fe 0x18f42eb47e1884e 0x174e32b85d28fc7))) (q (q (w 0xb642a347e58c6e 0x189a3f3c26709e2 0x1972313c4b50af2 0x31c07147e98c46) (w 0x15e42cd47eb83e2 0x1fbe32586488fdb 0x1c7c36282290281 0x1c408f47f18dea)) (q (w 0x1d0436b81408fe7 0x1c7c36281408daf 0x1fd62d982588d8b 0x1afe35f86fb0281) (w 0x16223fbc1d90321 0x156a2b8c13f0ae2 0x1bc08f45898a46 0x3e4060811c8ff3)))) (q (q (q (w 0x16462c885ea8ff7 0x1ff6038806f0db9 0x1ffe09a813903c5 0x200607d806f0245) (w 0x200e07d80f9001d 0x1722402c0790245 0x195c2e4457b8af6 0x178632585e08b93)) (q (w 0x20261da88078baa 0x202e393855d0e51 0xc7419387110fa9 0x1bbc0cd8752901b) (w 0x15842ae8732901f 0x1b1c39581409023 0x1e0e3c185d88d8f 0x502409c3650866))) (q (q (w 0x77240ac51b038e 0x205440bc1350272 0x14041d384f90f6a 0x2e23dac1f10492) (w 0x41e0e28359020e 0x102c17982d104cd 0x20660dd81dc902b 0x41a40dc3131029)) (q (w 0x3a407384090122 0x52440c814081d3 0x40c05c4107902e 0x4741aa81c50126) (w 0x92406387eb01d2 0x5240c840e983e2 0xbdc14880530fd7 0x64240bc07305f2)))))) (q (q (q (q (q (w 0x111c219481982c6 0x207e35d800e903b 0x1ffe27f87ff001d 0x532360c6c1001d) (w 0x6f40d6414d826a 0x197e2fa865e9043 0x208e11481a7042d 0x209621284290a31)) (q (w 0x1bb22bac5750c41 0x1cd2310c6df0702 0x12a2413c6ab079a 0xcc2414c42705b2) (w 0x1832198c25d04c2 0x20ae31b860d8cae 0xbe2416c7670a19 0x574103482f8512))) (q (q (w 0x18f431648318446 0x18a632b86288c5b 0x14ca32bc28705f1 0x3cc08e483389b2) (w 0x20de0df823c906b 0x193241cc6370a19 0x15ce31d85330ae6 0x18ee06b80d1001d)) (q (w 0x1c3a41dc427094d 0x190c2b4483d87da 0x2106325862a907f 0x17fe315864b0bfd) (w 0x2315c2a90061 0xa422b4c56b0ad2 0x1dd4326456b853a 0x210e3f7861c8eeb)))) (q (q (q (w 0xbda422c4d909a5 0x164a2b5c2fb0ad6 0x6422d2c5a50c96 0x4dc0c8484782e2) (w 0x1bb2423c847026a 0x20f2424c70302ba 0x87c124483d87ca 0x213627f87949097)) (q (w 0x4822bcc5790b55 0x108c20b45ab81ae 0x168c323484f8276 0x214603b81208b47) (w 0x14c2429c3d30a5d 0x1342424855890e 0x20b425a48578096 0x216624e8546905b))) (q (q (w 0x216e027804b023d 0x5aa42ec4fd082d 0x13c03b80791006 0x200e09b811d0242) (w 0x13c242fc09b0239 0x188c308486186a6 0x15340e385468c23 0x218e02781908c47)) (q (w 0x192c3074865908e 0x219e25d84a48c1f 0x472434c45b097d 0xf943e9486b81a2) (w 0x1f4e41e82e100ee 0x1532436c487097d 0x190c2e2486f86ae 0x21c626c871a8b8b))))) (q (q (q (q (w 0x207a439c31d080d 0x21a43ac07700f2 0x122429a42a98552 0x9fc1c6826690ef) (w 0xa3a43cc37706e6 0xddc1b9887b853e 0xe4c13f837490fb 0x220624484b290ff)) (q (w 0x99a300c63d0c01 0x1e417b463d86a2 0x221623184be9107 0x99a443c0510589) (w 0x99a444c38d0726 0xa7c133488b8746 0xdc64448370911b 0x99a447c88906e9))) (q (q (w 0x70c27948918696 0x472449c5170a3a 0x225e0f18895813a 0xd0a44cc3850a15) (w 0x118428b489b8696 0x227e0b38190913b 0x14d23edc3190fb5 0x574244817f0fae)) (q (w 0xbd2450c5550aa2 0x11f217ac31f00da 0x189c2cd48a38a4a 0x189e1f587b08b37) (w 0x274452c14d03c5 0x22a6067811d114f 0x1c42342c685001d 0x6fc12548ab87da)))) (q (q (q (w 0xcc04148ad849a 0x20fc2d948af80c6 0xb441fc2590002 0x38405580a7005e) (w 0x1b02017c12501be 0xc9c13340a787da 0x37e031811e8157 0xd0a070c3ed0d19)) (q (w 0xddc1ba88b18692 0x35c09088b3804a 0x103416b8408916b 0x96c13083ab116f) (w 0xfb41f5870c9173 0x47c04b81209177 0x1f2e3e5813e917b 0x22fe20582a30811))) (q (q (w 0x1b7a460c3530a8d 0x1bd21f7c6dd07de 0x3bc35448c387d6 0x231e1f58720918b) (w 0x1a3a464c3eb0dbd 0xf3429a48cb87d6 0x233e1f58724919b 0x234636e83e90dc1)) (q (w 0x1002469c29f0519 0x17d431248d58622 0x235e2a586ee8c4b 0x77a21dc43b109d) (w 0xc8c20541a98352 0x155c3bc850a91b3 0xff246dc4d90ef3 0x178432c48dd8ef6))))))) (q (q (q (q (q (q (w 0x23862ab83b311bf 0x238e1f285610782 0x20fa20bc4fb082d 0x129a472c2ad056a) (w 0x80426a44a785ba 0xdac1ae48e788e2 0x1224235436d86da 0xcf419a883e91d3)) (q (w 0xcf627a8518866b 0xe961d283a104cd 0x2aa445c39f1115 0x129c25f40ab8642) (w 0xe2c3b7850c894f 0x74019476f888e 0xdda019c087010a 0xf041db4087850a))) (q (q (w 0x14402482f691d7 0xed43dd83fc91db 0x133c2fa862e8f77 0x16bc2e348ef8bce) (w 0x171e00082bb0ade 0x482478c4a108f9 0x18942f948f380da 0x112418684ae8be7)) (q (w 0x189642b807a8893 0x175e2eb876b07f9 0x1dae09380f50d45 0x92242bc38b07f9) (w 0x197c2ed48f58472 0x19642ab465f8aae 0x1bbc11986a291ef 0x235c119c3c10786)))) (q (q (q (w 0xf0446e48d78782 0x235e1dd88d691f3 0x155c324864b0cb1 0x962325c52f0c93) (w 0x1fa430145bd8b7a 0x1bac223842f0aae 0x196625b85168c07 0x195632a877707f5)) (q (w 0xb922edc5f50bb5 0x15e4330477785fa 0x23ee2ab82090fd3 0x12ba2d1c5a30a69) (w 0x1bac22387710ece 0x88c35147678dce 0xdbc014837291fb 0xbdc01282f291ff))) (q (q (w 0x240e11182049203 0x102a482c1e50499 0xa3c1b7490785fa 0x2404148490991fe) (w 0xe5444e490b85e6 0x243e1ca8406921b 0x532488c7870ee1 0x244e0ee81df004e)) (q (w 0x155a48ac10f0d45 0x190c2d9478f8f1e 0x10ba2d9c2590bee 0x12ec12645f7888e) (w 0x16de2db8258922f 0x246625788430a5d 0x10f421f802b0519 0x2476232843c9237))))) (q (q (q (q (w 0x18ea48fc4590a2d 0xaf4485463b8d76 0x248617e840e8d77 0xdbc1bb80cd0759) (w 0x16ee2dd82589247 0x141a24cc1770931 0x54c22b49258eda 0x155a0a9c42f086a)) (q (w 0x17d42f344578caa 0x17d63f485568bcf 0x1b9a32ac9110dd5 0x195437346038c06) (w 0xfbc1c689088cab 0x14c16143ef91a2 0x8123f4c47f08fa 0x151c37742058bea))) (q (q (w 0x23461dd83c10beb 0x12d2493c0eb0769 0x237c1da492985fa 0xd4420648df8aae) (w 0x862496c40b1257 0xb92497c0f70456 0x1114283493184e2 0x24d6142836e9267)) (q (w 0x48249bc459097d 0x1f941b049398092 0x24ee0f9851a8fcb 0x13c20d6c1390359) (w 0x10a427944f18852 0x106609d841889e7 0x5b20b5c13702d5 0x4dc0b8416d826e)))) (q (q (q (w 0x5be09b816e82e3 0x1292277c42909dd 0x109423044a5884e 0x11962128464927b) (w 0x118a254c4270951 0x4e44104463884a 0x21d603888749043 0x2172430c42910c1)) (q (w 0x4ec20b485d8276 0x247e27a891e882f 0x1dc2043c4fb010d 0x107422947718ac6) (w 0x9f6127827c88a7 0x115215dc2510575 0x10842734455883a 0x4c609881a489cf))) (q (q (w 0x126a096c12d0289 0x107c24b4145883e 0x5860978160834b 0x9e213dc24f04f5) (w 0x4cc20a4279849e 0x105621388668267 0x23aa24bc06f113d 0x159c46a449b87ca)) (q (w 0x41e121810690cf 0x23922e3c2510b8d 0xf9447c425184a2 0xcd61298334913f) (w 0x206a3ddc3e50f75 0x15943b7481b84b6 0x1f9e3f087e68edf 0x22b6c56d0001)))))) (q (q (q (q (q (w 0x160409f40018ade 0x16062c1813e8adf 0x4fa2c1c585027d 0x16b4120413f8b0e) (w 0x16162da82588483 0x155a12cc5b904b1 0x19742ab45878cc2 0x15f62d8857c8aaf)) (q (w 0x16fa2bfc5b10afd 0x19142c245ad8c86 0x16c631a86068b0b 0x16da2c0c6350b01) (w 0x18642c145b58c6a 0x96630c82588b07 0x16ea2b6c5e90ad9 0x16bc2c745b78bd2))) (q (q (w 0x62d780008b1f 0x3a09ac135001d 0x4dc007413b8276 0x4e609c800e826f) (w 0x3a2d7c6cd001d 0x1a8400745b98da6 0x16fe36a800e8b77 0x3a2f4c6cf001d)) (q (w 0x1c0a0400f8cd2 0x2e0058140800f 0x4ca006c00d0281 0x1062099c41b04aa) (w 0xb6420a41418846 0x41e27e810684ab 0x205a20ac23f1061 0x158444f44198006)))) (q (q (q (w 0x181e131881a8837 0x1dc230cc26905e5 0xacc49846358fca 0x19162f085ca8c87) (w 0xbf418e86430db9 0x198607789028cbb 0x19a600580070271 0x1a8a350c3bb0815)) (q (w 0xeec1ee83b501de 0xf7447e85328d9b 0x13c0b746cf8776 0x1404d88a48da7) (w 0x14cc3b183b48dab 0x1dcc47b86470bc2 0x1e3e3c784b28ec7 0x47a3f2c4a31109))) (q (q (w 0xedc02d881781d6 0x1e4c2e785e705ce 0xb1240dc2b30aae 0xbe41798831809a) (w 0x235649a86dc913f 0x155a41dc83b097d 0x1bac47488e58c22 0x1efc1db48eb8dd2)) (q (w 0x23f6134891c91f3 0x3d408f80430219 0xee41e483349207 0x17408f80eb076e) (w 0x19ac139826b00b6 0xbf419582e505ce 0x17635c86e30816 0x16f410f83c90a69))))) (q (q (q (q (w 0x64c0cb85710496 0x12cc3358451089e 0x102c17e831f095e 0x65e35c86db0dc6) (w 0x2da19ac5e111ed 0x4340888091038a 0x12c0b74091823a 0x5be4218530821b)) (q (w 0xaac15987cf0db9 0x34003881e8793 0x7dc49fc00b1263 0xee24a0c6e50492) (w 0x31c45c494381d6 0x1224375494581b2 0x2526307846a928f 0xdda3c7c4890f1d))) (q (q (w 0xc74205494b8516 0x253e10f824a929b 0x191c25a85330326 0x25462f285df0aea) (w 0xaac1778817076d 0x4da40bc47d0fd2 0x23241b880d701a2 0x11fc16082ed102e)) (q (w 0x20a44a8847d0fd2 0x1224374884f0696 0x1bac1dd82fd1232 0x1b9413383d70dde) (w 0x1bbc26c86eb088e 0x1b9c372826707ae 0xe140f8868686e3 0xba240bc6ed0dbe)))) (q (q (q (w 0x17e02f895184ea 0xedc4a9c33f04a1 0x18924aac3ed076a 0x3ac08e811f01ae) (w 0x113440b805f12aa 0x177c3b285090a16 0x191c32681e50b92 0x121c25d852f049a)) (q (w 0x136435c86e30fd2 0x19ac17e884f0dda 0x1b741f686e70656 0x19141d9405f863a) (w 0xacc1f6833b0cba 0xb9206bc31d0dba 0x13fc36f444d84d2 0x156c02f86e901ae))) (q (q (w 0xf5c37783bb068a 0x99c37683710dce 0x24ac133405f8dca 0xed2312c6e506e3) (w 0x201c1b147bf8f7e 0x17c3124817876a 0x14bc2bd82e480bf 0x14ca2bdc4890566)) (q (w 0x2ec1b346258c92 0x2474495c11d04d2 0xed426780eb0822 0x23524abc6e50676) (w 0x235646483ed09f6 0x9224acc4fd0ab5 0x256402f495b83ca 0xacc4a485ca80bf)))))))) (q (q (q (q (q (q (q (w 0x1ba420984890c86 0x92a2e5c6dd0fd2 0x13e444e4643833e 0x1b94133835706a2) (w 0x13d42ad494980be 0x252602f894912bb 0x24fa486c4f71219 0x147c4afc6e503f2)) (q (w 0x1ba43f484b712c3 0x247c373831d01ae 0x156c27b86df125a 0x252448f884f0776) (w 0x1b94133835706a2 0x13dc2ad405f80be 0x14240c9890481af 0x19342ba8765096a))) (q (q (w 0x1b6411185330c9e 0x246424486e90a4a 0x1bac26c86e7088e 0x50447e857a920b) (w 0x1bb426c86e50dd2 0x1efc299457b8dd6 0x255a47ec22301de 0x191c2e985df0c52)) (q (w 0x149437484890a5e 0x156419d88fd0db2 0x252637586ed09b2 0x1b7c4abc0d906e5) (w 0xeec17e89051292 0x1b624a4c6ed0ab2 0x88c24486e90a4a 0x10324b1c5330a5e)))) (q (q (q (w 0x36443c49499292 0x252446488d507de 0xf64351834b06a2 0xf5c377805f0ab2) (w 0x20ea4a4c6e504ce 0x16dc120446388c6 0xb94297826b091e 0x17942ef85cf0c8e)) (q (w 0x1b74159881b0766 0x1b6c37182fd063a 0x136436f833b11fa 0x11a429742418776) (w 0x25963f783b3099e 0x18dc31c85df0c52 0x904206496789b2 0x23f436c85250dd2))) (q (q (w 0xeec1a286df0676 0x17c1ec86a306a2 0xf5c37786ed09b2 0x255c4a486e504ce) (w 0x17c2ac834b06a2 0xbda120c6e504ce 0x2214231887508ee 0xfbc43c831d01a2)) (q (w 0x252412088c911aa 0x99c1a583d706a2 0x24ec02f85590dca 0xd4402f855906ae) (w 0xed202fc6e504ce 0x9062998661099a 0x23dc32387bd0bc2 0xfbe07782230ee6))))) (q (q (q (q (w 0x111c3f484871231 0x118e26c86e7109e 0x1d8c42081a109a5 0x33c40f447791ee) (w 0x33c43a44cd81aa 0x11341b74661823e 0x1b9a226c333075e 0x17c2044763923a)) (q (w 0x235648d86e690f3 0x151c4a4c487095d 0x13642ec86ef0aea 0x111c138863506c2) (w 0x1364244876692d3 0x25b622288d492d7 0x25be17380370771 0xbbc4b8c0bb0241))) (q (q (w 0x1ba42e9847d06c6 0x172c3b884890c6e 0x13f442e86e70ece 0x1b9429484d91052) (w 0x1212177c2fd0dd6 0xee405d82ab1006 0x186c2e985df06c6 0x111c4b484af0dba)) (q (w 0x1a8c36c86e701de 0x8b424384fd10ba 0x152c2a384a50472 0x1bac37282ef0dde) (w 0x156c49682fd0676 0xd4c1bc86ed00be 0x99c43c838d0dbe 0x15cc28542ef8dca)))) (q (q (q (w 0x172e2db86088ae7 0x1ba40f289170fd1 0x173c31b865d0a16 0x9c41b085d90ba6) (w 0x1b9427e885d0dce 0x48232ec31d0dba 0x74c005800700f6 0x152c25d8237049a)) (q (w 0x197426c86ef0a8e 0x156c496831d0656 0xcec1a9837900be 0x1b94133838d0dbe) (w 0xbbe17786ed10f2 0x176232ec4fb0dcd 0x104c1b0846b0c22 0x176619d82b304e2))) (q (q (w 0x1baa3b3c04d103d 0x19c090480392d6 0x1dc441588e8922f 0x207a415c4d90826) (w 0x23a61b988ff012e 0x1d8a4b4c47d0dd1 0x1d8e372826904e2 0x25ae204838d1191)) (q (w 0x17c372826705de 0x25ce1e688fc85df 0x1b9412482351261 0x133c20887629263) (w 0x18dc2e9862906c2 0x1bb449881e50a16 0x9423b1c6dd0ab2 0x174139826b017a)))))) (q (q (q (q (q (w 0x174c2ef836106c6 0x79428586370b92 0x1b8c48187631262 0x1b741aa83450d72) (w 0xe84343805f0676 0x1b94133838d0dbe 0x1364177887906f2 0x87c299405d8dda)) (q (w 0x79432382490ec7 0x259c1d9850b0bbe 0x1b6429286e90566 0x17435183cd12e6) (w 0xde417786ed09b2 0x21e41c686df0676 0x17636e86e504ce 0xb9c1b1805b12e1))) (q (q (w 0x17942f185cf0fc6 0x1a8c11c810e8bcb 0x17941dc80eb01de 0x148c37486d90566) (w 0xde402e86ef0a42 0xbbc20582fd06aa 0xe3436f833b00be 0x1b74372826710f2)) (q (w 0x125424987ca80bb 0x7a422781970bcb 0x191c285850703ce 0x1b6c371861b0c6e) (w 0x102c18e86eb0d72 0x78c03b814c832f 0x10440d08121123a 0x133c26982690176)))) (q (q (q (w 0x174c314836106c6 0x1bb41a284d9032e 0xe8434383790ab2 0x21e41c686df0676) (w 0x17418e86e504ce 0x65e02f82ef0816 0x141412681930969 0x67c12647cb83ca)) (q (w 0xbc409081cf1263 0x111c373891d087e 0x1bac37686e5088a 0x18dc3e5850c92eb) (w 0x9bc2de47cb8c36 0xac448e80010dce 0x9a405e80bf0572 0x177c1b083630772))) (q (q (w 0x1b6c37186e50ba6 0x1f2c28349778d72 0x2ec08e47cb8c6e 0xd8c4bdc0eb12f3) (w 0x1f2c2e9897712fb 0x1484374814112ea 0x1bb41a281970dde 0xe8434383790ab2)) (q (w 0xe3436f833b05fa 0xc7c372826710f2 0x102c02e831d0dd6 0x99a02ec05f05de) (w 0x17402f86e512d6 0x17e075810e80bb 0x21e20cbc489095d 0x1b94133805d073e))))) (q (q (q (q (w 0xbbe19d86de80bb 0x146c2a581bf127d 0x9021d0c6e509d2 0x17d2120c3cd01de) (w 0x1722fac4d709b2 0x28436a4879916e 0x188e31187e68dab 0xeca3f3c1c709e1)) (q (w 0x7c412448ef91de 0x141c209896c92d7 0x504159896711de 0x25cc36c85250dd2) (w 0x136436e86df0676 0x142c0f287de92db 0x193407e8765013a 0x47409086cf0092))) (q (q (w 0x136429280d90db2 0x129c37546cf87ba 0x191c2838963088a 0x1b942f185df0eca) (w 0x4724bac3bb0a52 0x25d41db80eb128a 0x25b436786e90566 0xeec1ee82d70d46)) (q (w 0x21e41bc86dd00ba 0x1b3e37684d90ab6 0xccc174826906ed 0x1b6409088fd00b6) (w 0x191c29280d90b92 0x25b448289630af6 0x1bb426c86dd079a 0x7c4498457b8dd6)))) (q (q (q (w 0x484012837691fb 0x3d41a180d9103e 0x23f445c809101e6 0xb6c190857b0d46) (w 0x1b3c20582fd0646 0x21e41bc805d04c2 0xd0c1bb40918ab6 0x12403d8005004a)) (q (w 0x22e44a2811d0242 0x102c191832111fa 0x98404886ef07b6 0x179c493409180ba) (w 0x133c062862f023a 0x120c2088169026e 0x14ba0b4c55908fa 0x111432884a7128e))) (q (q (w 0x259c1d985070bce 0x1fec0b486e90566 0x22e419d89730db2 0x136429486e50dbe) (w 0xb4416e83bb0dda 0x1741ee86a305ae 0x1ba4159882a82d3 0x1b9c442847d0dd6)) (q (w 0xb5c0b484fb082e 0x17437282dd05a2 0x22e20b4c5590dda 0x102c190832311fa) (w 0x105c40189688907 0xb64190848309f6 0x5a420582fd059e 0xde4376805d0dca))))))) (q (q (q (q (q (q (w 0xb6431141698ab2 0x5a437783db0816 0x17413080910ab2 0x12fa048c8790dba) (w 0x1e1c2834169888a 0x136424f84bf088a 0x120e15988e085b3 0x15ee2a387e70a99)) (q (w 0x11c423581750289 0x18be372893e8c47 0x8ce1dd82330a99 0x2367c2390a99) (w 0xee401e87e78112 0x23fdc2b308de 0x1354045825112de 0x1b3c24387fb0266))) (q (q (w 0x16dc2de86a30bf2 0xeec1df83bd0786 0xfec138826b04e6 0x17443d9836106c6) (w 0x1f8c31685e10c1e 0xc1432d88f70f26 0x1ae436d86e30dd6 0x16f2401c33b0dba)) (q (w 0x9ac13983bf0ff6 0x183c1b083630766 0x196c47b87e30bc2 0x99c37483450566) (w 0x1b9424384a3093a 0x20ae35c86db0dc6 0x1534482c2390d45 0x20ac49fc3bb0786)))) (q (q (q (w 0x251637086dd0676 0xd841d982e307f5 0x1e4c3f185e10f66 0x9f2171c65b11ee) (w 0xb9c3ad827d802a 0x5cc1034947860a 0x152c09f86d9043e 0x1b8c26b84dd11ae)) (q (w 0x133a46bc3bb0d72 0xec409988d7075e 0x17042fc89470566 0x114422785850b6e) (w 0x1b8c25784b3088e 0xc141de83bf0db6 0x196c31685870af2 0x1dcc30d87930ba2))) (q (q (w 0xec424386ce8763 0x1a8c1dd835f0dda 0xeec36748d78786 0xc1422b49638d46) (w 0x114e0ac845292cf 0x104c26487790a0e 0x184c311865b0eca 0xcdc2c285b50c0a)) (q (w 0x23dc30782b30906 0x130c0ce866a92d3 0xfec4b6c2fd060e 0x9c427e86e692df) (w 0x235c36f833b06c2 0x11aa46bc65b0fc6 0x127437482b30826 0x24fc3738975890e))))) (q (q (q (q (w 0x1bac4a286df09f6 0x1b8447b860f11ae 0x67426148d78dba 0x19ac374849d0987) (w 0xc0c17f830712d2 0x1e4c3d983fb05fa 0x1bac37786db0dc6 0xb8a4a2c6ed12ce)) (q (w 0x235c4a242e38676 0x1bbc36e86e10ab6 0xb94209827c91af 0x1ba4159846b05ce) (w 0x121c1d886eb093a 0x1e4c30785d1127e 0x16142e086ed11ee 0x1b6c37183bf07e6))) (q (q (w 0x1bb41c383810712 0x5400085c292ef 0x251c19f803d12ff 0x11bc1db875b05ce) (w 0x183c2f082b30906 0xc143c985d111ee 0xcfc01b897e88df 0xedc3ad82e7128e)) (q (w 0xdca4bfc3050766 0x260e19989818192 0x17e40998985899e 0x11bc4bf82ad0b6e) (w 0x1b8c2578503088e 0xe041c486b90db6 0x18b41c58687070e 0x174447b85e10cb6)))) (q (q (q (w 0xc143b9861b0f26 0x3ac02d811a88df 0xccc13483b505d2 0x46e064898106ea) (w 0x17841c58687060a 0x261e3c985d111ee 0x127437489830905 0x26264b683fe9307)) (q (w 0x260c4c483f90235 0x1a1c36e89870dd6 0x174447b85e10716 0x18ba08dc7930f66) (w 0x261e1258983846e 0xc1422384b50326 0x16c4a889549317 0xfe43d587ad01d6))) (q (q (w 0x262c37589751312 0x186c08d84fb0dce 0x178430785d10f66 0x1b8c47b87930ee6) (w 0xe041c486dd0d72 0x25dc1c58687070e 0x46e37686210dba 0x251c3ad842d095d)) (q (w 0x183c2e8861b08d6 0xfe647b87930ee6 0x1bbc370811b11ad 0x115e1bc84568237) (w 0x1eb637086eb060a 0x1b841bc88030761 0xec636e86eb0dda 0x121c46883530af5)))))) (q (q (q (q (q (w 0x1eb41dd86e10762 0x25121d8c6ef0dba 0x1ecc4b747ad86f2 0xd4446048038f26) (w 0x1b743d686e09183 0x1ea437347ad8236 0xcec41548d792ea 0x23dc30788d70dbe)) (q (w 0x235e460857a9057 0x1eb41dd83791056 0x1b74370811b0762 0x239c1dc411b8dde) (w 0xcdc19f883e8763 0x11c4245815f0762 0x111c209826d095e 0x9a400a891d0dce))) (q (q (w 0x1bac182875b05ce 0x1ae436d86e30dca 0x207a3d6c2b30dda 0x23fc08f81110086) (w 0xd7436f86a3015e 0xccc19d80eb01de 0x17841598483076e 0x170413e482b91ee)) (q (w 0xfcc2c282e705ca 0x2cc317427d8712 0x17c1dc40b386ba 0x2cc02fc333069e) (w 0x99c41583c30d46 0x14dc29e853b0946 0x15d43d682b30dca 0x183c3c985d10aae)))) (q (q (q (w 0x196c31688f70bc2 0x1ba40a085230db2 0x1a1a059c5590a42 0x3ac3d5896f0716) (w 0xacc24183b70676 0x1e4c3d988f70bc2 0x113420983b0869f 0xefc15983f304fa)) (q (w 0xb92226c35f077a 0x14de1b7826912da 0xd0a02fc23900bd 0xee4075805f10be) (w 0x178415985370666 0xeec3c985d111ee 0x17e1a783c30d46 0xcec1a7c97d0771))) (q (q (w 0x17a29bc6df0c42 0x155c2ba87ad0166 0x18b430787930ba2 0x178429b85590282) (w 0x1bb432d87e311ee 0x1b6429086e90566 0x3bc48a405f8a46 0x256c3bc40b381d6)) (q (w 0xd5405983b90992 0x14ec251846b04ce 0x1ba437284870a7a 0x178429186d90a42) (w 0x2ce1bc88f70c1e 0xfec18182ff12d1 0xd4c11c854e8a6f 0x111416d84be9057))))) (q (q (q (q (w 0x21840e48507022a 0x8e41bc854f09ae 0xf0c351882b04ce 0xde405985370776) (w 0x15d43d684ab00be 0x178430785d10f66 0x1e4c2ab862d0eca 0x1b64159865b11ee)) (q (w 0x148429186e90282 0x1b94377811b0ab2 0x1bb437086db0dc6 0x554284405f8dba) (w 0x4ca059c451096a 0x6d42688509088e 0x17e4059813f0362 0x14cc24a84930b6e))) (q (q (w 0x15d41c483870a5e 0x259c31687650fde 0x136432d88f70aae 0x122429740b3860a) (w 0xf0426c80b30237 0x17a059c8f70fde 0x1bb405983f105c2 0x6c637186db0d72)) (q (w 0x12bc23784470cb9 0xdba16dc379060a 0xa0c267846f8666 0x111c28186e70266) (w 0x17e43ac8177096a 0x1b8c2da85b70c26 0x5de1bc82930db6 0x1d6c1d9826908dd)))) (q (q (q (w 0xde41828177055a 0x105c3f44177870e 0x1b94374852102ee 0x188412d86ef05c2) (w 0x25fa0bbc4870dda 0x17440bb82b31316 0x1bbc32d862d0bce 0x1b8c36d86b90166)) (q (w 0xe043c981b10526 0x15d44b3862105b6 0x25da0bbc6ed0aae 0x2cc37786e90a42) (w 0x1bb437186db0d72 0xcfc1d842db82ee 0x11c401c81610002 0x9f424682750826))) (q (q (w 0xacc1fc875b05ce 0x174435c838105b6 0x183c32d862d0bce 0x16142e085bd11ee) (w 0x1b8c1df85b50b1a 0x1e4c0d882930db6 0x5dc1de86ed060a 0xb6e11c824a8073)) (q (w 0x121c25983878326 0x9742ab85750af6 0x1a8c1dd83050362 0x1ba429081770786) (w 0x1ae437680b30dde 0x4fa059c6e30db6 0x10c425a84dd029e 0x123422384130ee2))))))))) (q (q (q (q (q (q (q (q (w 0x180418283f9128e 0x155c2ba865b0eca 0xee401b87e687f3 0x541fc833b06c6) (w 0x2cc159875b05ce 0x16dc2de85c10072 0x5dc1df83bd0b0a 0x176c2f381b10526)) (q (w 0x1b8c18287930ba2 0xe637686b90db6 0xdd41b7809b0685 0x105c0bbc2830167) (w 0x96c12e87e9109e 0x1bbc02f8521093a 0x18841bc83f10dca 0x14cc10f89408363))) (q (q (w 0x23dc3f781b109b2 0xb84376838b0d0e 0x6920d8c6e90dd6 0x3ac3d541a58c26) (w 0x13ec22d843c87f3 0xfe41db44178506 0xe2c34381b10566 0x1e4c2f380390702)) (q (w 0x127440141b18dda 0x111443643f98dde 0xfe426c85070a5e 0x23dc3f7865b0eca) (w 0x1e4c3d983fb05fa 0x564248813e87f3 0x141c2978533036a 0xcdc26c88db0b6e)))) (q (q (q (w 0xfe437484830a6e 0x6c41fd830305fe 0x23dc3d987650fde 0x1b6c37187930cb6) (w 0xe437586ed0d72 0x3ac19983b482b3 0x156a0d8c7ab1302 0x67412541b58a4a)) (q (w 0x19ac351823905ff 0x9f21fcc12b024e 0x12744ba86e90566 0xef41df86db0dc6) (w 0x9f61c083c10dde 0x12461e0893f0ddd 0x148c374844d0db1 0x9f424885590a42))) (q (q (w 0x17442f3862d0c1e 0x1b8c3c9865b11ee 0xf0437786ed0db6 0xde401c86eb02b2) (w 0x105c02f427d8c42 0x12744ba81410dce 0x113637783f105c2 0x1bbc248c2391281)) (q (w 0xfe44b68400892b 0x1bbc22684950d0e 0x1ba2226c7930f66 0x1b6c243849d0ff6) (w 0x50421e44958d72 0x116c2bd85590a42 0x16f424a805f04ba 0x9cc134826b0dce))))) (q (q (q (q (w 0xcec1b1836104e2 0x179c307844d0dbe 0x1b8c3c988f70bb6 0xeec1f882e10db6) (w 0xf0c35183bd077e 0x1bac0ac83c10dde 0x10f201cc27d0072 0x7dc317405f8506)) (q (w 0x9f60ce84c482b3 0xb9401d80110001 0x114c285401185d2 0x8d4317403b8a0e) (w 0x1614302803a8507 0x8ee11d862e889b 0x932229c4fd03bd 0x36c4a54495833a))) (q (q (w 0x12d41668498898b 0x184a166c447095e 0x95c01d44998b62 0x14cc3d283fc8077) (w 0x46e26c811a8a6f 0x163622182a1087d 0xdd20b4c169085d 0x1e82145c4fb0516)) (q (w 0x207a2d8c2a3054e 0x77a061c0cb0186 0xde416c40cb813a 0x174376832110f2) (w 0x24216cc0390dc2 0x16d601c86e105c2 0x16d2302c0ab0815 0x184e01c86e1117e)))) (q (q (q (w 0x134c1da81ff0a65 0x23dc31685e10fde 0x184c1dd81ff8cb6 0x1bbc26c86df0676) (w 0x181232ec6d90dda 0x17413087598dca 0xeec19d84828f4b 0x1b8416c86e90f4a)) (q (w 0x1d6216cc6df0072 0x1e9601c86e104ba 0xcec3d283bb08ed 0x1bb426c86df0a4a) (w 0x11de377865d05b2 0x120c3d2c3bb0c09 0x97423b86e90676 0xe437086e505b2))) (q (q (w 0xd8216cc6df0dde 0x149410c447784e2 0xed4374821f01d6 0x22fc1dd811b0a66) (w 0x16d419d84d30342 0x197436f80390dc2 0x1fbc2f0865b0c5a 0x136416c86eb11ee)) (q (w 0x86216cc6ed0dde 0x124c257465d8da6 0xe3420443018602 0xc8402e44938c0a) (w 0x2ca369c407064e 0x1eda3d6c25d053a 0x5da3f3c0910726 0x1f9a0bbc25d09f6)))))) (q (q (q (q (q (w 0xe437082d905c2 0x200e3d6840c8ff7 0xbf43d6855908c5 0x46c3748177081a) (w 0x96c1c986130776 0x1bac47b87ef0b6a 0x1bbc37682e10ff6 0xb6601c86e105b2)) (q (w 0x942048c8bf0121 0xd8c1b3837d04e6 0x3ac076811d0176 0x1f8c2f083b50766) (w 0x1b8c19d865b11ee 0x3b614986ed0d72 0x15d437489490fd1 0x111c2ab881b0ab2))) (q (q (w 0x1b9c42782fd0f5a 0x1f9c0bb840d0dd6 0x1a8c07686df0726 0xeec3ea83db07be) (w 0xb6417086e50122 0xe637680390dc2 0xffa048c95d0dcd 0x4ac33540ed8ef6)) (q (w 0x47c31d868700c6 0xa4e36f811d0f56 0x91a16cc5cb08a9 0xe0c343437d83e6) (w 0x207c06880c10dbe 0x47408f802100c6 0xf6e02d811e8183 0x78c0f081b90359)))) (q (q (q (w 0x115606a814b0373 0xdcc231c0d1103d 0xe3c13345b591fe 0x117402f43998732) (w 0xa7c48d405f89ea 0xd5c44945cb887a 0x184e22c84f5123e 0x1d761a882d70eb9)) (q (w 0x1eae12e845f1125 0x224a3f3c49f097d 0x13cc28d47fb88ba 0xa6c0ab82d89037) (w 0x13420abc4af0966 0x15c40b084e10346 0x58635c86e30b1e 0x16f41e784df0a5d))) (q (q (w 0x12cc0b9844b02c2 0xabc224846d095e 0x23ac1828489056e 0x104c36d86e30dd6) (w 0x18b43b986470c36 0x1ba447b860f0cb6 0xdd40e7844082c3 0x13ac0f78518855f)) (q (w 0x4b42b6858a856f 0xb6627a87fa825b 0x110632d862d099d 0x1b9c138897906cd) (w 0xed4075895d0893 0xe43c985db0bce 0x1b8437783c10676 0x1b7c06b80388897))))) (q (q (q (q (w 0x6ac0f140d78896 0xc1400883668897 0x247c12886eb04e6 0x133c26a84d7011a) (w 0xcec35c842b0266 0xab42db85f90b7a 0x13ca139c6db0dc6 0x9cc1da44e1838e)) (q (w 0x17442ed85e70c5a 0xdec3c9865b11c6 0xe419d82e306fe 0x1b8437783c108ce) (w 0x13b6276862e84e7 0x1b9422c891f1126 0xccc474456d8ab2 0xa4c07580f5076a))) (q (q (w 0x17ac2f386a307fe 0xf043b9879307de 0x1bac182858b8dbe 0x1bbc01c82730ada) (w 0x149436c85590dc2 0x25ec1b3427381ae 0x176c19d8271076a 0x106a2b6c7930bce)) (q (w 0xed407582930182 0x19ac3d589090666 0x162c18283070dd6 0x179c01c82e10dca) (w 0x1b9c2b686df0f26 0x1b6413986ef0782 0x1b8406b85590a4a 0x35e275862e8183)))) (q (q (q (w 0x2572139c23b0a95 0x15b606080390a42 0xf0c35180d704e5 0xe437082738776) (w 0x1e822c5c0c10a42 0xc1421986eb088a 0x944008801705fa 0xdec04482ad0b7a)) (q (w 0xed41d9836706fe 0x1b8c19d827105c6 0x176c2e886b90db6 0x196c30087930bce) (w 0xb4406b8858855b 0x148424e847d0fd2 0x1fee4af851c8b1f 0x20ae24384af088a))) (q (q (w 0x1fa242cc0d70071 0x217e427893d04b6 0x145a42cc8590181 0xc14415885910be) (w 0x1b7c27b858f0dd6 0x1dcc30d858b055a 0x14842b686e7109e 0xe417086e10182)) (q (w 0xab61dd840e8183 0x228c36c86cd0da5 0x179c15683b30556 0x224c22c884f0f26) (w 0x174130849f0642 0xe406086e50f56 0x98402e42ad8676 0x22c008440f84ba))))))) (q (q (q (q (q (q (w 0x17ec2db826b06ce 0xad409640118bf2 0xb94045814f002e 0x4cc13883670866) (w 0x14b426784d30022 0xf1449084b5095e 0x1ae436d86e30776 0x21e2008c3010676)) (q (w 0xe420786e505b2 0xed407584490182 0x179c300862d0022 0x196c30d85d10bb6) (w 0x1bac22287730f26 0x119c37282ad1126 0x1bbc060840f0072 0xeec49340118676))) (q (q (w 0xd9c05d8409023a 0x9c43c985db0bce 0x4427a80178dce 0x4601c80c10676) (w 0x1b9444982a110f1 0x1b7c27b840f0166 0x4606080390022 0x1f5425080d70a8d)) (q (w 0x4b629086e500ba 0x11740a7c0d70a2d 0xe406084f5025a 0x30419d80170022) (w 0x13dc40188788023 0x30401c80110dbe 0x122426489188023 0xacc37588eb060a)))) (q (q (q (w 0x5e37483c10906 0x9b401e848f107d 0x10bc238846b04ea 0x5c22c86e70826) (w 0x179c300860f0936 0x196c47b8337067e 0x1b6c37184830f26 0x1ba415980390d72)) (q (w 0x145a00bc4450782 0x1b7c27b889309da 0xe437284830676 0x1bbc00b83c10dd2) (w 0x8ca01ec0110dc2 0x3c400040c18a46 0x9ac1dc85bd006e 0x2ca00ac0150676))) (q (q (w 0x1b7c11d854f09d2 0x1a8c06086d9002a 0x1b8c1dd83bd0786 0x5613486b90db6) (w 0x259c19d829512fd 0x121c24580150906 0xc143ad84af05ce 0x10ac27a84590dd6)) (q (w 0xacc01c86b90db6 0x186c222803d0dc2 0x1e4c2f385d10ee6 0x200ac0110dd2) (w 0x1b641d8815f067e 0xefc1de80c10b7a 0x11c435c86db0dc6 0x120a01bc46b090e))))) (q (q (q (q (w 0x1b7c27b803708de 0x9a4138827504da 0x543738413085e 0x179c300862d0c1e) (w 0xacc3c9865b11ee 0xf437080110dd2 0x53a00ac4450072 0x7cc28e412d89ea)) (q (w 0xcec36f84f70467 0x121c06086d90762 0x4b4373841308d6 0x23dc2f3862d0c1e) (w 0x1ba415987930cb6 0xe401e86e10022 0x5409642ad802a 0x872096c03d0072))) (q (q (w 0x68410086d90a46 0x13dc28b84d709a2 0x11c436f80eb02b6 0x18b4307833b076e) (w 0x196c47b84830bce 0x4b437384130f26 0xe401e8015055a 0x5600886e90566)) (q (w 0x14ba01ec3bb1241 0x12bc01e84830992 0x1dcc475861b0c8e 0x1bac24480150566) (w 0x111422c80110dd2 0xe437284f51126 0xf63778015081e 0x9c436f84f70165)))) (q (q (q (w 0x121c0b4812d84d2 0x180430780ab08d6 0x104c32d88f711d6 0x1b94377803d0dce) (w 0xe400886e90566 0x102201ec015081e 0x54372803d0faa 0x10f20b4c03908ba)) (q (w 0xeec49082e504d2 0x174427a833b0906 0xacc00a81690f26 0xe400881410dd2) (w 0x9a43bb890e8403 0x1b7c02f82af0faa 0x1b943c985d10402 0x4437482b30282))) (q (q (w 0x540b4851d007a 0x51202fc03909ea 0x12b40ba81530932 0x11ac23882990596) (w 0x180430782e5085e 0x1e4c32d88f70ba2 0x17c3738413025a 0x54207803d0a52)) (q (w 0x1b8c00886e90566 0x254a008c0390a02 0x2341284015866e 0x5426784d509be) (w 0x19ac192827c802b 0xe74343841b0256 0x1bac36f84590732 0xe4372896705c6)))))) (q (q (q (q (q (w 0xf61e0801106f2 0x156a02fc0a10685 0x8ec2a7412d8a42 0xf0c24386a302d3) (w 0xc144b384af0776 0x11643b986eb0c36 0x441bc84450a22 0x80601c803d0dde)) (q (w 0xbf418287a10dd5 0xab615b862e84fb 0xf4377803909ea 0x3ac08e403d8402) (w 0xabe24e86ce8403 0x130a01ec03d0dc1 0xc1c1cc866b093e 0xfec37586df05fa))) (q (q (w 0x1b941e0896705c6 0x1b8400883790072 0x1baa15ac7730bd6 0xb2e1fe896707f2) (w 0xe74250868711a2 0x1b841bc86e50732 0x148428887730bd6 0xe400882b50dde)) (q (w 0xb8e19d847685b3 0x9d413680370595 0xacc20986ef085e 0x111416c86e9002e) (w 0x179c3b985eb0dc2 0x183c32d862d0c02 0x1b7c1ce868711ee 0x1b9c3c985db05c6)))) (q (q (q (w 0x4401c8379007a 0xfec0938962802f 0x1484250827d0802 0x17ac37082b50dde) (w 0x1a1c37283990ee6 0x176c17186df073a 0xde401e86e70f26 0x9f600b80110072)) (q (w 0xbf4335819d098d 0x58420d83fb0256 0x1dcc2f586e10782 0xb8c36f839d0d0e) (w 0xe41bc87930bb6 0x11ac24380170022 0x1b9c47b860f0826 0x9f437482b3007a))) (q (q (w 0x17ac16586e0802f 0x1b7c1ce86870ee6 0x1b9c3c985db05c6 0x1bbc0088379007a) (w 0xda0b0c039002e 0x104c159827504da 0xc0c009803684eb 0x9d417282eb086a)) (q (w 0x104c00b86ef02c2 0x183c13e86e90566 0x17442f386010c5a 0x1b9c3c9865b11ee) (w 0x16ca009c6e1007a 0x1354269813309be 0x2ec13581df0342 0x18b4171836306c2))))) (q (q (q (q (w 0x143c3c9865b0bb6 0xde436d86e30a2a 0xcec372888b058e 0xe400983950dbe) (w 0x9ac00a40178022 0xd841d983b5017e 0x176c2f3862d06c6 0x5619d87930cb6)) (q (w 0xee201ec0ab0fcd 0x2fc13582510402 0xd8c1b080bb017a 0x542ed85e7078a) (w 0x13d42e584110f26 0xde417086b90dc6 0x1b7c19d83a70d0e 0x4401c8013072a))) (q (q (w 0xb8a00ac467002e 0x104422040178cbe 0x151c26b85110b96 0x1bbc29084a10faa) (w 0x222c1d182e1002a 0x1b9c27a833b0dca 0x4c1ca86df002e 0x5601c801106f2)) (q (w 0x1e4c2ed85e7069d 0xcec00a86e90566 0xde400983950dbe 0x152a008c0390022) (w 0x4e1dd83c3120a 0xfec29782fd10d9 0x561e085eb0c8e 0x90200bc2ab0c31)))) (q (q (q (w 0x1b408f40398446 0xeca100c0eb02c3 0x174c2ef8361002e 0x9064bd83b4802f) (w 0x9462ed85e706c6 0x48213ac2850879 0x19ac3b5806d0c76 0x242a13ec12b0526)) (q (w 0x9f2149c2f3053e 0x1a1c46e827d86be 0x1b8400886dd073a 0x9443c942b586f2) (w 0xb1e36f82518676 0x9ea15ac379056a 0x42e385c304ae 0xed400c803f0112))) (q (q (w 0x177c1b183610766 0x2261fd85eb0ba6 0x10ba12bc3330b69 0xb2e13486e70826) (w 0xdba16cc2f30f9e 0xb2e19989350596 0xb9616c82ab11c6 0xbdc43a80d11069)) (q (w 0x238a175c0110dba 0xbac15582c104ae 0x1b6412bc3ef0d46 0xbae00886dd0a4a) (w 0x1b7417286e90ab6 0x196c30084450022 0xc061a0887485cb 0xa1e143878b06e9)))))))) (q (q (q (q (q (q (q (w 0x1ba2172c2e50ddd 0x1bac2ad848905d6 0x191c2978487097e 0xb9428b84d70ee6) (w 0x13a444e42e58dde 0x11f4250849d04ce 0xbcc3e7827f109e 0xf841d042eb8a42)) (q (w 0xaac16583b28607 0x11140a742cb85b2 0x1b7409686e90596 0x1e4c2f382e50022) (w 0x6c20a7c65b0c02 0x1a1c3c985e706be 0x1dcc2f583ff04fa 0x1b8415a814f05fa))) (q (q (w 0x23c20a7c0110dba 0x1eb4059826705da 0x19440f41b18a42 0x4b4377406580d2) (w 0x1fd42e282ba80d3 0x3ac49582f28577 0x135c0fd851a85b3 0xb2409686ef0a5e)) (q (w 0x1b6c37184670576 0xb6436e42bb807e 0x65c37542d98022 0x65e119844508b2) (w 0x15a42228277085d 0x135426b808d0a2e 0x139a046c413099e 0x6ce26784d50366)))) (q (q (q (w 0xc6c119c4e904cd 0x55c3758315123e 0x65c37781b308d2 0xb6417e808d0dce) (w 0xac43fa82590c62 0x1b8c37282bb0dd2 0x4436e86b90db6 0x186c1bd837f0a02)) (q (w 0x18042ed87730c8e 0xe0c343865b0c5a 0xed401f82ab04a2 0xcec3c985e70766) (w 0x2362908302807f 0x1b840a7803f0dbd 0x7d428e403f856a 0x9a40668374829f))) (q (q (w 0xffa0abc6df085e 0xbe20cbc3110252 0xa143e782870ece 0xfe27c803e83eb) (w 0xccc1bb802108c5 0xff42f585df0766 0xb041c8868704fa 0x1f3c17c82ab057a)) (q (w 0x4436e86e5050a 0x6413d425986f2 0x1a213bc36306c2 0x964163406989b2) (w 0xdd212cc6e106f2 0x24d414281f50136 0x1b7c310825083eb 0x1b8412c81f504a3))))) (q (q (q (q (w 0x96600886dd007e 0x148413384a10af5 0xa1e17e845684f7 0x11e423a85f511dd) (w 0x104403282fb0556 0x2474198834b0682 0xa140bb83330166 0xac637686e5126a)) (q (w 0x1b7c310833b0111 0x96417e82870562 0x1b7435c86db0856 0x119c01f86e10022) (w 0xde403486548113 0x1b6412b86ee80d3 0x4436e85250a42 0x1d8c12542578ab6))) (q (q (w 0x96629086ef09b2 0xbb4160863b06e9 0x64c243825908fa 0x95c17e84b5095e) (w 0x23dc3f780110dba 0x1a412885570aea 0x224373884f088e 0xfc37686e10dd6)) (q (w 0x1d94499801480d3 0x136400ac65b0ee6 0x156c1bc85210dde 0x260434340898dda) (w 0x540ff838b0666 0x1bbc26c85250db2 0x9fc05940158a42 0x22400a41ff84ba)))) (q (q (q (w 0x12c17b40158dda 0x156a044c2c1090a 0x1b840348251002a 0x1941984015807e) (w 0xa1449a80b30682 0xdd4061868680d3 0x1432061c3790716 0xecc2f187650f12)) (q (w 0x18ec49183330142 0x8c162881f04c2 0xf241bc82a7009a 0x1bb40fa87cf05f2) (w 0x110c22286e9007e 0x540a08275050a 0x21a12bc0110dba 0x1b74180825981b2))) (q (q (w 0xccc12c42878022 0xa1c17d82ab0766 0x1b841fd85eb0bbe 0x247418a826705fa) (w 0x95c152803f050a 0x1b7400a814104ea 0x1a1a12bc6e50022 0xde41c58375019a)) (q (w 0x1b841428257050f 0x4436e803f0dda 0x95e01f86e104a2 0x9e2158c76d07f9) (w 0x10c42c2801b0b82 0x111c186830b09b6 0x1b8c37586030caa 0x180437380110db6)))))) (q (q (q (q (q (w 0xccc1bb42b58cb6 0xaac02683b30c76 0x1a8a15dc2f305f2 0x19ac09489410506) (w 0x11ac15582f700da 0xaec13f8885090e 0xad413e86870dca 0x4436e88dd07f6)) (q (w 0x179c3b985eb0826 0x1b9c47b860f0f26 0x261215ac35f0dda 0x1a1c16582bb8a06) (w 0x1b7415a83790716 0x1e4c2f384130022 0x1b9c32d862d0c02 0xaec0ab42b58dda))) (q (q (w 0xfec1bc838b0d0e 0x104c1af82b505fa 0x18b430087730bd6 0x55e37686e70cb6) (w 0x1234258817308d9 0x10c42db8151027e 0xc2c26d84dd0a1a 0x1bac32a8447061a)) (q (w 0x104c35c86db0dc6 0x18043b986370c36 0x1b9c47b860f0cb6 0x1ba40ab825082a3) (w 0x5ce2c285c082af 0x1b8400a825702ad 0x260c1244015807e 0x520acc15902af)))) (q (q (q (w 0xcec00b401589fe 0xfc00a8250802f 0x70c27840158dc2 0x9460f98248807f) (w 0xbda12bc2d10c79 0x19440f82b58582 0xb1e15e82f28577 0x99a165c25b0d75)) (q (w 0xb6624e85b11182 0xa143e7883105f1 0xbb6028811e85cb 0xb44448430185f6) (w 0xc9622c82748607 0xbea143c285050d 0xa1c37642898512 0x1132143c4fb064a))) (q (q (w 0x18dc20085070532 0xf0437742998bd6 0xbe219bc6e1002a 0xbf4335834f80da) (w 0x1dcc2f5840110ce 0xd9e37580110dba 0x207c01088b1010d 0x1f3c0fa82f9009a)) (q (w 0x9621bdc28509f6 0xa14372878d0692 0x1b84142836684b3 0x24d21b3c0110dba) (w 0xa1427d83750136 0xd9e1b386de8723 0x1274290823b0a99 0x44c04a8922873b))))) (q (q (q (q (w 0xb941bd82d504c2 0x25614284fb0f9e 0x153c1a683531269 0x25418a84b704ce) (w 0x10f419284170476 0x1b941b3839d0282 0xf0c35183370776 0xa1427d86e1002a)) (q (w 0x25636f80110dba 0xb9604f8097010d 0xee419982591269 0x177c43a82fb0556) (w 0xdec17e84010bd6 0xa1404a80eb05ca 0x1b7436f86e109f6 0x19432b40958022))) (q (q (w 0xe3c04640658576 0xda40f0408d89ee 0xd741b6814303ca 0x111c26b84330a1a) (w 0x2bc04686ed0caa 0x9a413f82670682 0x1b417b82f9057a 0xcdc1dd86e500ca)) (q (w 0x1b7400a83c30d46 0x180431b86e70022 0x19ac20082fd0cb6 0x1bac3b985eb10ce) (w 0x6c21740658dc2 0x11ac01b84ad0862 0x104c0a881b3075e 0x1e4c2f386e70a52)))) (q (q (q (w 0x180447b88410c1e 0xc342db86330cb6 0xef436d86e30dd6 0x54600a86e1077e) (w 0x10040a880650dd1 0x1b8419b87730bd6 0xb040b540658dbe 0x1274060847d08fe)) (q (w 0x6c00041518a42 0x10c42178617067e 0x11140a283b102be 0x30425f81750db2) (w 0xaac251846b08e2 0x1ae436d82f3113e 0x104c25583bf0a52 0x3cc05140c18dd2))) (q (q (w 0x2bc26b81a106da 0x21d426784d50682 0x99c15583af05ee 0x12fc24384a308d6) (w 0x9a413f842f088a 0x180420082fd0182 0x17ac2f3860f1082 0x1dcc3c988f70cb6)) (q (w 0x1940a886e90826 0x1b9404a86e7109e 0x1b841e186a30dbe 0x1b7400a83bb066e) (w 0xb0406140658022 0x1a404682fb0dda 0xa140fa80b3073a 0x1a61bc86e109f6))))))) (q (q (w 0x2561f983890599 0x99c0d882bd05d5 0x1bb427b808d03fe 0x1bac3b9861b012a) (w 0x1a4373884f02a2 0x1b6c37186e508ce 0xf0c35183bd0a52 0x1b7400a83bb0dc2)) (w 0x34c3790022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(8,6420043450085575999534),(9,76473782561636123176312878),(10,67706265941869320231960622),(11,124829265653041931548819543),(23,3122240455364105195389349438561857214248787978),(25,7674746351355872551052),(27,276899940508884174517031575104895641277942930583437318),(28,7708172398800220013483080171347997),(29,7627077366491404415415201427030093),(30,72846451646456524242059469),(31,136355885252793),(46,8301953677456122576942),(47,14228807859),(50,4543690593040740099217890539323424),(52,42041602287616946405830625444613308462),(67,1040449725517127830),(68,9224430507025982152843),(72,1126036807718060078),(83,927821796849270879),(85,1085492869623087313),(89,1108004270019084486),(96,18582440458206760778505640349832518577852550686355529034080302),(101,1107986673806000275),(107,1139547611365490734),(111,10335953035),(112,113259898986520),(116,15100747912),(118,38689205319407381120532512),(131,1040456870933176495),(134,128654538793103),(141,114852675792889122701271132),(150,16980558059),(152,1378133375302656018),(153,194620672491619),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(159,14905419600110310195234),(160,1917155),(166,126455515504774),(167,1121531562716496025),(168,5132046387855538933572723572187182),(169,7302553858654636807934968194465862),(171,139100570370094),(172,139099899109422),(176,13892796561),(180,76473561164703735578075182),(181,102266259726474),(182,128655344124075),(183,13614273655877214765116),(184,128655344099466),(185,12064621030353373036610),(187,127008090284233),(203,871548477452536443168008413201),(210,14610325769466728251436),(212,1107986675550830739),(214,102266662445202),(217,112443752373287389384835154),(218,16510705851),(220,1107987774055825554),(256,13892722715),(258,38689094494810157191938074),(272,14020088512500382261301),(281,9335174032309725266120),(285,1139514621251788846),(288,1558297154291384343),(296,2039996),(298,130307833077937),(299,1026942225639629000),(313,76473782584154121313165358),(314,9076843046387410723023),(315,6937391252185562137352696987500616),(316,12027664488512367419398),(317,76473708734157126761087176),(318,64987400540012498458517529),(321,103915527053358),(323,4888632711090444258377321321013294),(324,1040445326933213319),(325,1040450275608019079),(329,8486479672687237652682),(332,308306694747581626541518732726845764498032503428759584),(340,8006823787225169404044),(342,9335174032859749269550),(343,9335178533710799274141),(344,113945981302062516437450784),(346,1058460275534053515),(347,1139547611433074869),(355,1058460275534569670),(357,8671005660219488985293),(364,76473782548158868191125708),(365,16979984541),(369,12618036868861905264719),(370,1040449725315375251),(374,13624262795),(375,117659421794350),(378,1013423729169449105),(383,16174776465),(384,113812742193291),(385,1026942225236975816),(408,1080987070167130256),(410,190773858123838),(411,76170591560763370100998190),(414,1121530463204991160),(423,114363102445713),(440,8412728729037709082824),(445,69823399119559063571152942),(446,16711647408),(451,16979828785),(456,1040450275608486035),(460,1121521666105204940),(461,1139534415145410655),(466,1026944424662892697),(493,1261583),(508,76473450204948487867736089),(519,1013427025824710702),(522,94905289007684416478355482),(524,7896143326083057836171),(541,15235342503),(544,4722888954308798857278),(549,1107988323811639443),(553,127005942497430),(554,1108012514409595015),(562,136355549880520),(567,1108004270018969683),(584,1139506373773697070),(585,1085492869623152855),(586,16174743697),(587,129204361674891),(594,131957302051020),(595,76171219020335037466517712),(596,138554573168844),(610,1108012516356276359),(614,95667646185518),(624,138554908508349),(631,138555110105268),(632,136355885252788),(633,138554908508340),(667,2596457949339663019897467078934560),(683,233105055793214),(693,8486466158039661658246),(695,14315123789751604543522),(696,15089887040847405711394),(697,316950433453554841513812787256),(698,3481969),(699,2842939),(700,3547451),(701,9335178537559157080276),(702,3547417),(703,3547421),(704,14647165183078376472610),(705,14794739135668052885538),(707,237503102304318),(708,16980558011),(710,1108012517094400166),(712,2892079),(715,3481903),(717,11179303431549678649392),(718,3186995),(721,11622025295916046188604),(722,2580783),(725,14429569159),(726,3187015),(727,1035908187906162790),(728,1139543212648243401),(731,14942313105852063088706),(732,1080944184179867760),(733,702641815480746012),(734,15052993570294320398402),(735,1116972981198831736),(740,3383631),(741,74357498236005668777279694),(743,3481935),(744,3514703),(745,3383639),(747,103670111835338168452448288),(748,32644945196749206133071951),(749,3514711),(751,3383643),(752,3416411),(754,20771479616325677961960456857401491490),(755,3514715),(756,1053922586415644778),(761,3023201),(763,13208413754460270772294),(766,3383655),(767,3039591),(768,3449191),(769,39881505258598139833405193757630382126),(770,1085492869623152852),(771,1013426478284120262),(774,3383659),(775,3416427),(776,3481963),(777,76171514199764864455123160),(784,9150548926544216793134),(785,901329760961728956335557017674),(786,38690238436155800974508092),(787,963850593868234847),(788,3383667),(789,119306676412550),(791,12081020974),(794,2454458798286921186300601679102022),(801,131954013225104),(802,2842959),(804,209465555796030),(805,38690238436163497690366014),(810,39881505258598139833486258552131010606),(812,75264709168105747360973009),(813,230906032537662),(814,75566497648920365718945963),(815,188574834868286),(816,113809789476910),(820,125356406628498),(834,684627416971264024),(848,15101198429),(863,12483723322),(864,927821796849270862),(866,14362771542),(867,15033860192),(868,125903880405126),(870,7018270862681871870265954081923118),(874,1108011966331732115),(875,16912908412),(939,8264925050529462878257),(940,8892344074404669800494),(942,125359158403281),(943,9150621011627119288416),(944,9150666047626010296409),(946,3449209),(948,13909421554458692288560),(951,2454451367624149564049094705676313),(952,13872496542763753201752),(953,227057741840446),(954,14056995511447220584504),(956,38690090862203211029659704),(957,194072393007166),(958,38689205319405182097276960),(959,3088743),(960,8855473062466563088465),(961,2941271),(962,1914086473058533414),(963,207266532540478),(966,8412692695292820635790),(967,316950433158366405036788400176),(968,2596448045819939077707670179414064),(969,235304079048766),(970,15034138719),(971,91277847263391892245962766),(972,14429667470),(973,109962371203209),(974,1108003719860527254),(975,309521583996834513706558095408),(976,1139543212648366288),(977,16174743727),(978,1085492869623087197),(979,132506252411087),(980,16779108567),(981,76171514222288360150073545),(983,13892968602),(984,963850593868234838),(985,3514721),(986,16711950489),(987,132506252411081),(988,2744623),(989,38689205310397982976507930),(990,3416379),(991,1715923141249351706),(992,138552827412575),(993,1134987379708313724),(994,1008886590141939808),(995,837749804301860922),(996,1135009373028253852),(997,124524082331787358938792016),(998,1139536065151566031),(999,1040449725382910154),(1000,123709823770829),(1001,123155101376607),(1002,1139536065151606984),(1003,3121455),(1004,1008884938055467054),(1005,1026944424327389391),(1006,15369683039),(1007,118209849475222),(1008,139105000005852),(1009,3449175),(1010,626472622171585122908373622984),(1012,9224435015574619799756),(1013,127005338452110),(1014,3547439),(1015,3416445),(1016,117660428451898),(1017,13892796555),(1018,14315123807345938333762),(1019,1112485326637686926),(1020,11745312907),(1021,9187586561773535608878),(1022,78624410157102),(1023,968356393055764614),(1024,102816082477195),(1026,113811198787734),(1027,2842967),(1028,1544786355409272858),(1029,1135043459901562966),(1030,9335137992517120303182),(1031,1135004421198839854),(1032,136354475286653),(1033,257522661479598424338324570134),(1034,68917073707744516361486534),(1035,28413151358217949630644246),(1036,842269348726947979),(1037,76171514222274615180722356),(1038,13208413754460270542886),(1039,783706608773414958),(1040,134702658117778),(1041,137451504312490),(1042,136905708314808),(1043,1135030261869445213),(1044,138554573168849),(1046,316949224232533276310196650032),(1047,1040445877024571527),(1049,14020102025499160313916),(1051,1135011022429954204),(1052,15200693644016407478328),(1053,9298244509318241714380),(1054,15034073183),(1055,2028448957264014187361744988487686),(1056,3416435),(1057,3121521),(1058,1666400589724663858),(1059,8633913992245169733770),(1060,9150422825756194070571),(1061,1507389),(1062,16577724511),(1063,1884387),(1064,13892763783),(1065,114852675792886373586575389),(1066,14020592919508079771708),(1067,871548477747684348347361263641),(1069,1400971),(1070,16577757411),(1072,136355885293748),(1073,788221204657979531),(1074,8633913992245169840270),(1075,106389641527148872540094481),(1076,1085497268072218825),(1077,14429667475),(1079,9335178535909889581244),(1080,1135020363916157006),(1081,1085491220020134095),(1082,113809252540462),(1083,114852675792884724251983932),(1085,1035947225132884102),(1086,74357424376962983069401222),(1087,9076811512392650924182),(1088,111225898334040836727767088),(1089,114363102478511),(1090,74962293209726508034818248),(1091,128656552321179),(1092,1026944424662982860),(1093,1121521666642092236),(1094,1026940026280837319),(1095,74357350635025433150144662),(1098,12013715603),(1099,135251071516819),(1100,113643749955257344492765209),(1101,14832787602),(1103,1053956675907190982),(1104,20771479611372406942638275606601916430),(1106,9076834010047607652486),(1107,74357424192285158019326086),(1108,1108011963848482950),(1109,15369617503),(1110,1482928),(1111,62871522002217068255076486),(1112,14564352146),(1113,9076766440658155200647),(1114,135254359818375),(1115,15101264077),(1116,1117016417008984216),(1117,14362984543),(1118,1204366),(1119,15101296841),(1121,117660227199034),(1122,963856087936098331),(1123,126458199326815),(1124,117659421892654),(1125,117657945497624),(1126,14020102025498287636509),(1127,131955757547615),(1129,977398780709625990),(1130,4990047234988744283280159147868206),(1131,9335178537559157080281),(1132,123709823754385),(1133,38690238458673798842925112),(1134,38689205319407381657403424),(1135,4722789871817656352794),(1136,4722789871817656451134),(1138,199569951146046),(1142,114363102093451),(1145,13892763793),(1146,16980050077),(1147,228707009282110),(1148,1715923141249286170),(1149,38689094494809606832078874),(1150,131953073528976),(1152,114363102478471),(1153,120956816359563),(1155,15101296721),(1157,8486466158589753508040),(1158,616567892894588977933727752392),(1160,316949224343254281396377288766),(1161,1108011964519825582),(1163,10067517575),(1165,74357498236005668575887560),(1166,614092617278932528298211213510),(1170,13023977843319485825112),(1172,13577744960948678754352),(1174,15101239504),(1175,137451504287901),(1176,131953744789648),(1178,9076838534540707905743),(1179,1121528814205984976),(1180,10403102859),(1181,136905708437720),(1182,131957033582792),(1184,103365771206702),(1185,1558330689530249290),(1190,132506252443855),(1191,1441853),(1195,135254427492562),(1196,2048231),(1198,16779256039),(1199,136901614223406),(1200,9187577554574280867886),(1202,69293514628535288417087116678217302098),(1203,316946805790553202896428195902),(1205,1540249),(1208,1163287),(1209,38690238436155800303394845),(1217,139100905914414),(1219,139100033499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313607,get4 s1313607 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313607 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3448e81cf0a35 0x110c14380b306ea 0x13ec142893502ee 0x255a046c3790dca) (w 0x145c26b84cf0666 0x10bc376844509ee 0x210420983790c06 0x1b9c32d860111ee)) (q (w 0x6cc27b846e812b 0x6c21884470dda 0x16dc2d6863304f2 0x25413482950fea) (w 0x14a436d86e30dd6 0x541de83bf066e 0xde400886df0dc2 0x180447b88410826))) (q (q (w 0x5a204ac6e70cb6 0x28e27b84e90cb2 0x1a1c06484ff06e9 0x99c05186ed0716) (w 0x1b9406083150636 0xde41e186a30776 0x133c1d786228147 0x182430a81530a06)) (q (w 0x9a4217829b0b6e 0x180404a84ab0146 0x196c2f3860f1082 0x1b9c209879311ee) (w 0x1a43748141011a 0x1b6c37186df00ca 0xcdc29480110dba 0x1b8400a83bd077e)))) (q (q (q (w 0x1a6290827280cb 0x23621e82a71239 0x1fd42d6865f04ed 0xcec00886db0dc6) (w 0x28e11c854a812b 0x148437080130029 0x24942004013866e 0x135c04a830d089e)) (q (w 0xcdc03486ed0026 0x1b8400a83bd077e 0x4e375842b00ca 0x2563fa85ad04ed) (w 0x1a8c1dd82af0025 0x148437080150786 0x9a41a74013866e 0x219c1b082fd0cd6))) (q (q (w 0x1e4c2f585db0802 0x213c0a886eb0ee6 0xcdc00886dd0026 0x19419d86e1002a) (w 0x100418680948027 0x1dcc3c985eb0bb6 0x4436d86e30dd6 0x13d422c82ac8167)) (q (w 0x128c26b81688183 0x9a414b889f0a0e 0x174c3b28361012a 0x1b6c37185eb0bde) (w 0x44a061c6dd0856 0xa640e485df1286 0x8ec2a784d709e2 0x98425182ab05aa))))) (q (q (q (q (w 0x1b6c371889f05e6 0x51637684ab0856 0xee4155806d05ed 0x2bc08941518402) (w 0x21d403880f300ae 0x2fc01680dc815f 0x405280b10d0e 0xee401a811301e2)) (q (w 0xaac1628051008e 0x14f413380af05ee 0xc3c2de81690946 0xa6426b81510cd6) (w 0x17542e9857d0bc2 0x9a414083610bba 0x1b640618401028a 0x1b6c37186e50a46))) (q (q (w 0xf0c35183bb0d72 0x2cc06086ed0956 0x541df83bd0856 0xcdc032833b0026) (w 0xb600886dd0dc2 0x11e13084a30af5 0x174c14c84d70145 0x11c44f826906c2)) (q (w 0xeec36d86e3005a 0x1bb425583c30d46 0xef421580b30182 0xcec0098015077e) (w 0x1b74370833700ca 0x79447a402d8022 0xd8404a82970a1a 0x17ac2f785d30eca)))) (q (q (q (w 0x1b6c37182fd0802 0xb406086ed0856 0xcdc008842b0166 0xf0c35183bd077e) (w 0x19419d86e1002a 0xdc15c8000805b 0x64137808b0b7a 0x21041b1836109aa)) (q (w 0x23dc2ed85e70c1e 0xb437384130f26 0x1b6c37180130dd2 0xef41df83370d72) (w 0x19419d86e1002a 0x153c28982488003 0x1dcc30d84af090e 0x111400a83bb0dd6))) (q (q (w 0x13d411d814f08b2 0x1b8400a83c30d46 0x1b8403483368027 0x21040d94019802a) (w 0x64374841311ee 0x1a1c31980130dce 0x18841bf83830b6e 0x41bc83f30702)) (q (w 0xef4032835f0676 0x1b8436d86e3077e 0x619b8529002a 0x12d2009c2610949) (w 0x6618888670be6 0xd8a016c2831281 0x1b7c4b880378676 0x1961bd8875008f)))))) (q (q (q (q (q (w 0xaac14282ef0771 0x80403682f705f2 0x8e4079810e80d3 0x19ac0958687015a) (w 0x176c2f3806500d2 0xcdc1fa83bb0f26 0x400a83c30d46 0x19600886dd0dc2)) (q (w 0x3d440f82c50511 0x1a6290887502c2 0xa1436f897106c9 0xb6a045c2fb04d2) (w 0xb1404580958102 0x148418b80690012 0x4ac248868680d3 0x1e4c2ed80690cd6))) (q (q (w 0xf0c351806507ea 0x1b840008337002a 0x11a034c0110dba 0xfd432f855b09f6) (w 0x2543708001002a 0x541e186a3066e 0x11e03280690dc2 0x152c12484f5007d)) (q (w 0x11c19882390ab6 0x1a8c1dd806500d2 0x1b8419b80150786 0x9f40ac8686807f) (w 0xd8c0368970808f 0x11e02386df0676 0x11a032c33b06c1 0x419b801507ea)))) (q (q (q (w 0x176c00886dd0dc2 0x111c25a40478f26 0x92c0fd81930dda 0x4ac34382390492) (w 0x1dcc30d80470cd6 0x41fb803f0dce 0x541e186a3066e 0x1a1a01fc6eb0dc2)) (q (w 0x1a8c01f83f9005a 0x400a83370786 0x136432a40018dc2 0x103c3ed840a802b) (w 0x1b9400886dd0002 0xfe067811c805b 0xbe443a804781e6 0xf7402e840d053e))) (q (q (w 0x420787db005a 0x1a637280110dba 0x52045c65f00c9 0xe5414286ed110a) (w 0x1b74000840f0fb6 0x561bc86e50022 0x9a400a808b0dbd 0xf8c12d860705ba)) (q (w 0x1f6c206840b06f2 0x4436e8001081e 0x5603486ef0dca 0x102a034c577040d) (w 0x1f6c1d1808b8faa 0x1b9400886dd081e 0x9ea04ac001002a 0xeec47040a38faa))))) (q (q (q (q (w 0xbcc19d82ab005a 0x28c1c9829f0dbe 0x4436e840f0fb6 0x25400080150dca) (w 0x1f6c0458014805b 0x4436e86e5081e 0xa7c44f40158002 0xb400a825b0117)) (q (w 0x1b74000840f0fb6 0x77200ac6e50022 0x16c444f402d8342 0x103204ac25b053e) (w 0x1b7420787db002a 0x600086e50022 0x4612d82d90115 0x5625f851502ad))) (q (q (w 0x28e29e895f0491 0x15843778015802a 0x159c37585650dda 0x2b6275851a814b) (w 0x156431780a512be 0x158437785650dda 0x14444c18548814b 0x152a057c7a1093a)) (q (w 0x2c6317898309d6 0x99c4c182dd0a91 0xd4437282a70a22 0xcf42ec86e68167) (w 0xe644af86df0183 0x12fc24385410946 0x2bc37480b10166 0x159437686e506f2)))) (q (q (q (w 0x158437785670dd6 0x128c11940af814a 0x117c4c1854d0a96 0x13ac28f40c38dca) (w 0x152206ec95f0c5e 0x91a06bc98301ae 0x260c06b84b912be 0x29405780dd81ba)) (q (w 0x159c37585650dda 0x153a052c5610dde 0x1d744c1862f09d6 0x261a051c0a30dca) (w 0x156405187fb097a 0x3c64c1854c815f 0x1ba436f83530181 0x12741cc826712be))) (q (q (w 0x30c07884870946 0x1b941bc82a30eba 0x159c37585650dda 0x30605285610dde) (w 0xb5c2a4835704cd 0xa9425b80c31306 0x150c12340c38dca 0x35c25d895f0a3e)) (q (w 0x29405780c10186 0x1bac2b286ed0dba 0x1b842b086ef0ace 0x1b3411486d8814b) (w 0x17542f0840b0492 0xe5436f833b05c6 0x1b9c37283791116 0x1bb4317895f08b2))))))) (q (q (q (q (q (q (w 0x42af86eb0aba 0x294057c6dd081a 0x176446a40c18002 0xf436f86e90282) (w 0xe8c4458395073e 0x121c4af851d06f2 0x1b942ac80c1097e 0x157c37580a50dba)) (q (w 0xf6000855d0dda 0x127c36f85d90dd1 0x1b941bc888b072a 0x1574376855f0dd6) (w 0x15743768091090e 0xf405784bf081a 0x157c37580a50dba 0x93201ec0010dde))) (q (q (w 0x157437684bd12be 0x1bbc2af86eb007a 0xd5c4b040918002 0x2ac1cf80910812) (w 0x157437586ed007a 0x29437286ef0abe 0x7b4124403d8002 0x260c052c62f0123)) (q (w 0x81a01ec03d015f 0x5405840c18af2 0x99c16e84be8163 0xd4437280110166) (w 0x159437680150162 0x159c37585610dde 0x5627c85188023 0x99c06184e912be)))) (q (q (q (w 0x4418a831b0146 0x1bbc2b286ed0dca 0x462b386eb0ac2 0x15644af80ad0c5d) (w 0x1bac377801101ba 0x15942b385610dda 0xa4a008c03d0002 0x102c16882dd126e)) (q (w 0x1bb4372888b072a 0x157c375831d0aba 0x44370803d0002 0x157c375831d081a) (w 0x1b8400086ef007a 0x1f543e840a38022 0x1b94058c3a31116 0x28c00886e1007a))) (q (q (w 0x158c4a686ea8167 0x405986ed007a 0x2543ea80110dc2 0x1bb42b186eb063a) (w 0xf400086e50166 0x1f3405180110dc2 0x1b8401e80a30dca 0x116421e40018022)) (q (w 0xf6189888a8023 0x13c051c4810a4d 0x98408f84a900a2 0x156c40f83a900c6) (w 0x52c06c80cf018e 0x6ec0ee81df086e 0x24f431789310452 0x143c28a82a70492))))) (q (q (q (q (w 0x30e15384648167 0xd4c27940b38166 0x13e42ad40d78a32 0x560e3801481bb) (w 0x7740f080cf0359 0x5600a862e81e3 0x14da089c3d30a6d 0x9220a2c3d30252)) (q (w 0x564af80b3002a 0x1b4059c0c70241 0x49c36e814f8d0e 0x1ecc1fd83fd060a) (w 0x514299866b0ca2 0x136414186a307a6 0xde410f80010aa6 0x54e223879082a3))) (q (q (w 0x1bb437081510491 0x134419c813082a3 0x17ec2ce8133099e 0x5662f285710ade) (w 0x18ba0a8c1510dd5 0x13642b9415f83da 0x57c0a841618aa6 0x179200ac6ef002a)) (q (w 0x5620a8c4e509c6 0x8941118451089e 0x14bc2838771044e 0x154c26c85330236) (w 0x17b43f785eb0c52 0x1a1a0acc5ef0eca 0x7a40a740b38166 0xc442f286dd0cd6)))) (q (q (q (w 0x12c42868305061a 0x1ae436d86e3096a 0x114428681550aa6 0x7a4286414f8aa6) (w 0x146a0aac55308a2 0x113c25a416989f2 0x5420bac553061a 0x13942718175029e)) (q (w 0x14d426b81690dda 0x15d43f787650a66 0x1b8c2f885ed0bde 0x64c2a986b90db6) (w 0x4124821f049a 0x1b409380b2829f 0x19ac31782350d46 0xfec18283110dba))) (q (q (w 0x9242a9814f07fa 0x71c31740b38002 0x24c20a7c24902d2 0x324073812100fe) (w 0x1bb4310838b0d0e 0x9341e080b3029e 0x3bc1da40b38dd6 0x1b8400a80b28193)) (q (w 0x13e428e40158dde 0x560af80148167 0x26e013809b0269 0x1dc41b084c9085d) (w 0x5a619d87ba829f 0x4da0bac1650439 0x17920d8c04f004e 0x23720d9c44f08a2)))))) (q (q (q (q (q (w 0xcec40441c98716 0x1d9428341f580ca 0x7fe03c82f883f7 0x8061dc880706c1) (w 0x102a112c0790241 0x7dc1244233863e 0xb44446423b846a 0x92212cc2f705f2)) (q (w 0x1dfc219426f846a 0x1d943b842738a1a 0x9ee012837484ef 0x105213ec2dd1109) (w 0x504221427f81de 0xa2618d82f2850f 0x26e1b7809b06e9 0xa5604c80210271))) (q (q (w 0x60214bc5ff09a1 0x1e441e42998b36 0xab604c81388537 0x1e5406c829b0241) (w 0xabe0a481e08537 0xae609b81350321 0x229a15dc0710601 0x48408e87d300ee)) (q (w 0x20f414d884d01b2 0x20dc125429b8f2a 0xb1641484bb057b 0x472166c5a5040d) (w 0x1f12068c0d105ca 0xaec06887d30b56 0xf943ca883d050a 0xa1422140d18536)))) (q (q (q (w 0xb560a681b88537 0x9fc1e682230b45 0x17cc201427f8aa2 0x209439f42db9102) (w 0xbbe42184b485d7 0x9e217dc84f0901 0x5f20b9c24f02e6 0x9d439b42798fda)) (q (w 0x21ea13ac423084a 0xc061bb8373004a 0xc3e16a80230371 0x9601180250885) (w 0x1ec218bc4d90a11 0x48c18dc0d5019e 0x80c0a1802c864b 0xb63f6857902fa))) (q (q (w 0x7840ee80d50559 0xcce0a1817c8407 0x20ba19bc05b0241 0x22540ef407780ee) (w 0x104c2364339819e 0x24b412c433f82ba 0x8ce18f8233081a 0x1f321a0c0d100da)) (q (w 0x5340ed40b18162 0x3540678626869b 0x102401e840a869f 0xa84148435d81a2) (w 0xd860dd81ac8543 0xa421b3c29f0521 0xc15d804f0fd6 0xb4c2424369823e))))) (q (q (q (q (w 0xc2425a436d88fe 0xdfe1e983fc86f7 0xdb61b684a908fd 0x2c00381370315) (w 0xe260058007026a 0x3141ccc0750241 0xedc32282e6873b 0x1eea1d8c5550743)) (q (w 0x341c443b38702 0xacc47c88768713 0x4821dec5550aa6 0xac428543bf8046) (w 0xf1603c814c8563 0xf121e4c12110a2 0x31c08e43c58046 0xfbe2c6828c87c3))) (q (q (w 0xeca1f9c33b12e5 0x13c21d9c5530676 0x9741a143f590de 0x13ba1fbc375051e) (w 0xf0c35b43f587ea 0x51c0c843f98782 0x3ec07c87c48807 0x131418044158dee)) (q (w 0x3e437d800c882f 0x10be06c81208837 0x321e2c0870789 0x8fc317426584ca) (w 0xc040a481ed0836 0x2740f1842f078a 0x36427f87ff013e 0xfde45883f6878b)))) (q (q (q (w 0x10d635a838b0d01 0xf1606c89390789 0x472224c0a10359 0x6e21e2c0d9078a) (w 0x36427f83c5000a 0xefe1e280d9077e 0xf1603788630245 0x21aa226c865023d)) (q (w 0x1bc007445781f2 0x1ffa22fc07500d6 0x19c3ff446381b2 0x1ffa033c0d900c6) (w 0x19fa234c0fb1166 0x154c158446b89b2 0x115c45a42b18aaa 0x47c025821a88df))) (q (q (w 0x13fc237447181f6 0x36408e446f877e 0x115c237846301f6 0x155440b4463877e) (w 0x11d61e6833b08df 0xa5608f82950431 0xa5223bc5d7006d 0xd441f1429588e2)) (q (w 0x122e11482488907 0xf8a246c2dd0949 0x209a247c25b04ba 0x1c4400643f987f2) (w 0x126624788be8923 0x1022246c48d0a95 0x99a24dc3bb06f2 0x63a191c3230652)))))))) (q (q (q (q (q (q (q (w 0xca61568021004e 0x146428d82a708c1 0x974230851c8943 0x118625084f306a6) (w 0xeda252c4470961 0x145406144af8566 0x12c60ae846c8187 0x242c14882d1113d)) (q (w 0x1cd42b28754896f 0x7cc0ee44b99022 0x104c3c285568987 0x131e0f880e4898b) (w 0x134e38183850d11 0x13fc37683850dbd 0xed226ac68709f2 0xcec13882e90c8a))) (q (q (w 0x3ac1dd87470e32 0x13f402d807905fa 0x484206811d0812 0xde41c183850e66) (w 0xcec32280c889bf 0xbf41dd868105d2 0x103420480f304e2 0x1a5c34886850d1a)) (q (w 0x12402d807500f2 0x47409084fd0702 0x13541bc84df0d3a 0x13fc34744df847e) (w 0x92c2a282c489c7 0x12140c3818303b6 0xec415987230fd2 0x1c3404e80f30586)))) (q (q (q (w 0x1bc03c80eb0f62 0x48408e805b00ea 0xeec17e84ff0ab2 0x125c037844c890b) (w 0x12140ec831b09cb 0x1c7445b840d0812 0x13f4393884f0716 0x1216271837909fe)) (q (w 0x3540ec84e50b7d 0x15541c284df019e 0x7f411f84d5090a 0x764272868489c7) (w 0x138c26f80cf01aa 0x13542aa81fd090a 0xcec0644485847e 0x121627c848489ab))) (q (q (w 0x93226fc2a508c9 0xefc09081e1030a 0xb1417d43bf81b2 0x78c3918149030e) (w 0x66c04e82b3049a 0x1c34197803f0762 0x1ac3d8831b0586 0x16c03a806f00f2)) (q (w 0x6220c3c3bf05fa 0xcba0c4c24d039e 0x13c0c4819b0332 0x47c18d83690313) (w 0xf6446281870242 0xeec38f82670faa 0xae20c3c1fd077e 0x41407e42c386d2))))) (q (q (q (q (w 0x33c06a82c30312 0x22dc2068121023e 0x16fa082c3790812 0x20da0c4c685070a) (w 0x14fc0c4803f01e6 0x66c126855b03e6 0x1bc03c806b065e 0x22dc206810500ea)) (q (w 0x622082c3790812 0xda409080cf01aa 0x6640f9832f00f2 0x41412582490336) (w 0x12140fe83bf030e 0xde420488b7081a 0x8d411b848e820b 0x2ca0c3c1ed0492))) (q (q (w 0x340c440b383e6 0x61c003800b0d8a 0x97c006418984be 0xefc05981888587) (w 0x10342048105054a 0x41624281fd06f2 0x340c4c1350405 0x71c162c0070016)) (q (w 0x7cc412851b0492 0x1cac1c082ea86d3 0xe041c286908763 0x1a741c1873289c7) (w 0xefc39344e389c6 0x1c741c5868e89cb 0x138c27283bf09cf 0x7f41bc810506d2)))) (q (q (q (w 0x33c44b4105890a 0x11260de844889cb 0xa9449e84bd0319 0x138c273872689d3) (w 0x139e0de81dc89c7 0x13b61b984490fbd 0x4d2277c7ff0f61 0x12c0c544f38016)) (q (w 0x1b7c06c879c8097 0xa9405986ed070a 0x103c45b840d04ce 0x13b227ac6e506f2) (w 0x1b7c0f9893b01b2 0x1b841c583830dda 0x1214082868709ea 0x8fc2a981fd06f2))) (q (q (w 0x9240e2862e820b 0x7c41bc80c7098e 0x40c12e80b88707 0x4740e280310126) (w 0xe7406384c701ce 0xe0c124824d0332 0x4140f8823f06f2 0x12e025818e8173)) (q (w 0x39e12d83a50f6d 0x1564078820d03b9 0x3ec07c84ee8207 0xbe2082c0d90f32) (w 0x138a106c2a109d2 0x67a1c1c3790a3a 0x2172055c0ab0646 0x27c44d439d8846)))))) (q (q (q (q (q (w 0xade27c82b6890b 0x34218dc0d90635 0x157c440439b8736 0x13b60068668898f) (w 0xda27ac55d1065 0x13e449d403787d6 0x316062891689ef 0x1eaa171c3ed05c5)) (q (w 0xa8c04a450384be 0x560688014812b 0xb62192c7990649 0x1422a42d98a42) (w 0x143e27f88a488ab 0x128212cc35104b1 0x8420b44a1904a 0x14462b18910882f))) (q (q (w 0x236a289c003115d 0x159c4b345158aba 0x147e20f85e48a2f 0x6ca100c3eb0401) (w 0x15840a241b3883a 0x54620f8150828b 0x1f2a16dc55f05b5 0x8fc016441f8ac6)) (q (w 0x14a627d8934805b 0x19214dc4fb0535 0x158c08d406587d6 0x115627e84548237) (w 0x105a296c75d04b1 0xfa428b441789fe 0x7d61f581f487d3 0xba228bc3eb002d)))) (q (q (q (w 0xf9c138830700c2 0x92c0df838887cf 0x13d22a0c24d0a6f 0x3bc0b44543879a) (w 0x104c21841698786 0x7b411b82468a9b 0x1c6c183867e8ad3 0x199418386a68adb)) (q (w 0x15ce44584f68adf 0x15de2fe82710865 0x1fa20d4c0cf0351 0xb8a2bdc263084e) (w 0x1eec2f1872d0fc6 0x15542a9833b076a 0x7cc28686ec8b0b 0x57c126458b83ca))) (q (q (w 0x22e41f186048b1f 0x167611f815e8b37 0x5322d1c4d90289 0x40c2d2c1ad000a) (w 0x167412645ad8376 0x109421384c08b3b 0x16ce0f9824c8b63 0x1d222a0c5b10a81)) (q (w 0x16722dac71b04e2 0x114c0a6459d8a82 0xd840ed44538376 0x44a2dec0050042) (w 0x1282089c5550aa6 0x15aa2e0c4f90292 0x2641b045c380a6 0x3c22e2c1e103ba))))) (q (q (q (q (w 0x7822e3c4f903e6 0x204a2ebc4f90b82 0x163423245d98aaa 0x1d436445e5887e) (w 0x9c436045f38a6e 0x2ec067831b06ca 0x63c27285f28beb 0x6ec12245f38096)) (q (w 0x7f42f981dd01e2 0x1f8c300814e848b 0x9c417485cd0eca 0x1f64399871d0612) (w 0x8fc2aa875f0ce6 0x5c20a7c05b0172 0x93403c85370af6 0x12c1228559073a))) (q (q (w 0x9160fe818f0316 0x32174c3bb120d 0x111c3aa457b8352 0x12409a45cd8e92) (w 0x120a2f9c11d0242 0xcbc205840d0a7e 0x107a241c2c31172 0x1ccc38e870f0aee)) (q (w 0x120c398875f0e5a 0x50c05c824b0ab6 0x47407983c903a2 0x7c40f684630be6) (w 0x16742d981470292 0x9340e7812100d6 0x1c441c44483848a 0x17f421986c504e2)))) (q (q (q (w 0x1cf439f8447083e 0xf240a180b90a6e 0x16cc0a481ed08c6 0x91412681cf0b3a) (w 0x49c1e185848867 0x1a5c39087130d5e 0xfc41e480b90866 0x47407980eb0906)) (q (w 0x5240f884630be6 0x91412681cf028e 0x19f403581208867 0x1ae3a887190612) (w 0x102a139c55304e5 0xb0e16188b906e2 0x1c3a1b8c73d0019 0x1c72241c7110586))) (q (q (w 0x120c138871f0586 0x120c18284908907 0x17cc1b8844704e6 0xbf40a381430172) (w 0x1ac23181ed03ca 0x9340e781490792 0x16742d98433048a 0xb0c182872c80d7)) (q (w 0x1ac1b887370e26 0x118c1e481f10be6 0xbf412681ed039e 0x51c2d9859d0866) (w 0x168a035c2450292 0x91605c85550446 0x9841a5832f080d 0xeec27a427384ba))))))) (q (q (q (q (q (q (w 0x8fc035858e8587 0xdc60a1854c80d7 0x11fc23e805302d5 0x2be05780148793) (w 0x2ba219c3f10956 0x12ac241c23f07e2 0x153611f81568923 0x1b7a2bbc5270ab5)) (q (w 0x6ec19d81df01b2 0x1554351823d0192 0x161611f815f03fa 0x13d432385df0506) (w 0x13f4270833d0dda 0x92410f8553081e 0x8fc0af854d0dde 0xeec055840a8507))) (q (q (w 0x1244370840f0506 0x8fc372806b0aa6 0x31c2cd4491888a 0x8d419e81df01b2) (w 0x55c12481c70376 0x13f43728553081e 0x1bac317815f088a 0x1bb2270c23f0922)) (q (w 0xcf4351858f848a 0x92440781c7046a 0x674335844502ae 0x1244375862f02be) (w 0x8fc27086e100d6 0x4a41e183fc8923 0x19ac05c85550aa6 0x138611f806b033a)))) (q (q (q (w 0xeec19d80ef08dd 0x2ec06c86df0c0a 0x103c12481bb03be 0x2e42a984e10dc2) (w 0x11be27e823f0dca 0x37c15380450a25 0xeec26680c70506 0x6ec206840b03be)) (q (w 0xbf421982490dc2 0x11bc375819f096a 0x8fc03581930aa6 0x186c2f5849109fa) (w 0x9242a6823c8507 0x154c2c5443383fa 0x10ca237c23f0172 0x124431b846f0506))) (q (q (w 0x1462141c23f0d46 0x135c12286ed08b2 0x2e42aa8223028a 0x120c0ce866b09fa) (w 0x8fc03586a30dc2 0x9142a6880e848b 0x1ac37084830956 0x177c2c24245847e)) (q (w 0x102c1dd81570506 0x1ac27e82490156 0x9143728553081e 0x91611f815f047e) (w 0x9140af826f0c5d 0x1b943d24245847e 0x10ce20787588507 0x12fc253849f07c5))))) (q (q (q (q (w 0x141c22284330156 0xa0c299864d0eca 0x244c27c86ed09b2 0x924377821f0376) (w 0x2e42a9840f02ae 0x18bc13782450dca 0xa0e11f806b02be 0x6ec48984f90b1d)) (q (w 0x9140ab82490dde 0x9bc351819d0cd6 0x1b84035815f0c5e 0x244a141c23f0506) (w 0x7b412484338376 0x120e11f82450c5e 0x18dc036846f1261 0x2e42aa80170a5a))) (q (q (w 0x111c27f86df0dca 0x1b9c24184f90dda 0x8fc14186eb048a 0x55c37744918776) (w 0x18d431b84d908de 0x1b7417182710ba6 0xbf4206840b0922 0x1b7c19d80b90aaa)) (q (w 0x13e4376844709fe 0x1bac12286e70906 0x145a0abc23f0506 0xb8c36e87db0d42) (w 0x103c0ab841f0ba6 0x1b7c37280b90aa6 0x13e4376844709fe 0x1bac12286e70906)))) (q (q (q (w 0xa0c057823f0506 0x3540c440af847e 0x55e08f812100a2 0x8fe10181470269) (w 0x14c40281cf0321 0xae2122c88311da 0x2012141c0cf01aa 0x1e447680530fee)) (q (w 0xa0c09042e39106 0x2bc03c82e308df 0x19dc2bd815685c7 0x1ac0cc866f00f2) (w 0x9142374157815e 0x1e444182e302ae 0xc4418281990cde 0x55e17e80af00d6))) (q (q (w 0x3a122c07908dd 0xb8e09088bd01aa 0xb8c22f818509c9 0x61427286c088bf) (w 0x1b02241c07500f2 0x91409088bd01aa 0x129e2bd823e8923 0x117c184848308dd)) (q (w 0x1ac0cc80af00d6 0x71c28c445f815e 0x92449e83ab0907 0x61e1a881ed030e) (w 0x2c38883090ced 0x13c44187eb030e 0xefc08f80c700a2 0x7f4090840d0816)))))) (q (q (q (q (q (w 0x66403782fd0956 0x61e03580af08be 0xa7c2ec80b30ebd 0x1064106872d0286) (w 0x1fac0c880bb0e3a 0x9a402988050f32 0x1c3c0ff888311da 0x6640c386730612)) (q (w 0x2e422f800300de 0x55c17e80af00d6 0x19cc184870e830f 0x47c0ec8862877f) (w 0x61c057806f0242 0xb8c18484908833 0x9c407581f485c7 0x3c3388679007e))) (q (q (w 0x7b40ed41f58612 0xc2601f800d013a 0x1c44360845f819e 0xb8c03a818503ea) (w 0x2e4122840b0776 0x61c27f84fd05fa 0x1ac05781990832 0x3ac19d820083eb)) (q (w 0xa0c13482ab100a 0x1c741df81ff1106 0x6640fa872d029e 0xbf4057806b0172) (w 0x13fc27c84fd02ae 0x77a0a7c419030e 0x55e27c8519037a 0x13d20c3c4fd055d)))) (q (q (q (w 0x7ec30f41f58446 0x60c0b3846e83f7 0xe742ac836d02cf 0x4840ec844c8307) (w 0x1d0c223874c83b3 0x12d42e684c70306 0x2bc03581930aa6 0x13e427e814f0956)) (q (w 0x6142fa81da8403 0x1554037807500f2 0xabe057806b0172 0x76a0c1c18303b1) (w 0x61415785af019e 0x174c0c1806f00ea 0x8dc0dd82010c36 0x2bc03581fd0492))) (q (q (w 0xae20c1c4fd0956 0x766003800b001a 0xabc22385d3083d 0x340ec85af0b7e) (w 0x2e4003800b09da 0x60c27c84fd029e 0x13543564201815e 0x1b5c3f088f50776)) (q (w 0x187c3b2877109b2 0x111c20f84b50bbe 0x1b1410087370e7e 0x64c05c85550aa6) (w 0x13f42ac814f00d6 0x60e0c184ff09f2 0x54a100c09d03b5 0x1ac0c980b90aa6))))) (q (q (q (q (w 0x7ec25a4153829e 0x1ac0c980b90aa6 0x342d741fb829e 0x922157c0070016) (w 0x111c41642e3838e 0x2e42a985af0b7e 0x13f40a7806b0326 0x74c1e281e509f2)) (q (w 0xe640c181d1015e 0x7460c180af03a6 0x64c05c85531059 0xaba1ccc14f00d6) (w 0xe621e2c73703da 0x60c1e281e5088e 0x7b4006441989fa 0x74420c873f089b))) (q (q (w 0x16fa0c1c4f90306 0x746003800b001a 0x7b40f984198e7e 0xfbe1f7844288df) (w 0x15aa065c0cf0195 0x2012248c0030582 0x1e411f82830196 0x138639f84a689ab)) (q (w 0x60c2708825094d 0x1462253c0af08de 0x41c12442e385c6 0x209400582e3127a) (w 0x11bc0c1806b094e 0x120a171c0af0956 0xb8c1b48249054e 0x11bc0c188250016)))) (q (q (q (w 0x11d43aa42e3894e 0x92435a823701de 0x2ec23780b904de 0x1cfc00580d90e4e) (w 0x922171c4a705c6 0x1cfc1b4c00b0376 0x60c17181df094e 0x6f4005447588de)) (q (w 0x77c23a88250b82 0x11bc25382e303c2 0xb8e0c184ab015e 0x2bc23ac06f0241) (w 0x10fc21184ec894f 0x111c1e2814903c6 0x60c0f28399088a 0x462270c0af05c6))) (q (q (w 0x78411f81850196 0x1ac057818309c2 0x7b40d4823e8233 0x2bc0c184a70232) (w 0x50c26484308233 0x186c2e983630bfa 0x2e42aa81190176 0x14d2253c2e303f6)) (q (w 0x16d413583cd0a3e 0x1abc10f82370e26 0x76413782490576 0x16bc39b86cb02aa) (w 0xd1c0db84a70d2e 0xb8c2a981fb0732 0x61406a80cf018e 0x73c057806b0292))))))))) (q (q (q (q (q (q (q (q (w 0x187c3b2861d0fde 0xd94134836304a6 0x46405d861b0ba6 0x14d20aac0b90aaa) (w 0x16d41e6853302a2 0xaec357821f046e 0x1b2c0ec826f0492 0x113c22885af0e6e)) (q (w 0x94c1348155088e 0x174c3f7836306ca 0x15542a9861b0c3a 0x33c05d82e30172) (w 0x1ac0a4818501aa 0x55608c81cf015e 0x153c0e583590169 0x5442e688f5046e))) (q (q (w 0x1144227850109ae 0x111c3658709090e 0x6cc1e38532816b 0x1abc10f82370b9a) (w 0x17543f7826f0492 0x6bc05a833b06c6 0x1cdc38486cb03b2 0x55425a84b3088e)) (q (w 0x64c05c85550aa6 0x2ec1718501029e 0x5240c280cf018e 0x7540e780af00d6) (w 0x54446640b58232 0x8dc386872904da 0x92415d86a9043e 0x1fbc40e826904de)))) (q (q (q (w 0x186c30e81e90bfa 0x54c22384b50732 0x1a3c36187070e42 0x73c05a86c50f62) (w 0x64c2a981430292 0x33c06382e3029e 0x2bc08c80d901aa 0x136439440b580d6)) (q (w 0x54624b8140829f 0x7940ee83610491 0xb8c0c181fd0732 0x54e05a8119019e) (w 0xf140ee873706d1 0x3542d780b50306 0x54c2238119019e 0x54409d415385c6))) (q (q (w 0x35405a81530bca 0xb8c2808119019e 0x2d605784ab0306 0x220c01e83310751) (w 0x16342f283ef09ee 0x1e6406381bd0282 0x14c027818703ba 0x125c005819103da)) (q (w 0x52427e800300de 0x8fc0f68006807b 0x14e0cd873d0b72 0xf4029844d0405) (w 0x13f40cc819b0e7a 0x2d4057806b0292 0x14e23187de807b 0x15aa08cc245015d))))) (q (q (q (q (w 0x4640018051085e 0x47c0578079007a 0x2ba08cc0af00f2 0x117c2dc41518ff2) (w 0x54408f8075030a 0x1ac057819b0e7a 0xc242dc4151816a 0x1cf403a8185022e)) (q (w 0x22f42dc41178336 0x2d40cd8151022e 0x211a0a9c06b015e 0x54c0a3819102ce) (w 0x1ac05781fd022e 0x11d408bc151016a 0xb240174153815e 0x14cc29a83b70a0a))) (q (q (w 0x17043a98751079a 0x92410f81c7046e 0x17542be85e10fde 0x9c41b285d90bba) (w 0x31c06c869b0e4a 0x1acc0a181530176 0x13c07a81ed0322 0x45c01a806f0016)) (q (w 0x46438b815101d6 0x1c2c39e873b0e8a 0x6640cd867b0da2 0x2e42aa8553007a) (w 0xbe05a80af00d6 0x13da01ac38b0561 0x35c059403d871e 0x8a432e882280d7)))) (q (q (q (w 0x1404b834c815f 0x2d606687de812f 0x2e61c583d30561 0x15d429982e90969) (w 0x1dc431c863f0fde 0x45e211853681af 0x46639f84d90e81 0x342df84d90f85)) (q (w 0x46608c80070016 0x1c005800d0275 0x69c27641518846 0x556006813482a7) (w 0x13643a941838016 0x6de1e686b4835f 0xbe20e5c4470a11 0x154c0cb41fb8056))) (q (q (w 0x148c2a441978aaa 0x215a129c3f5048b 0xef2135c5550aa6 0xe1401b426d879a) (w 0x148c24682448593 0x94c00984f085c7 0x782009c2e30a46 0x1472129c0230042)) (q (w 0x10c2151c2a50546 0x1efc27a4297852e 0xa9619d8555079a 0xb8e27e814903b9) (w 0x77a174c5d30591 0x1442184c4fd02a6 0x192427a4331870a 0xd361e983478aba)))))) (q (q (q (q (q (w 0x421b0c64710a9 0x8c410c40118ab2 0xb340bf42198a46 0x228434c82fb02b6) (w 0x654344822301de 0x1a6c342866308ae 0x221402d807100da 0x155434a890105ee)) (q (w 0x1a0444186870f9e 0x222412b82dd07ba 0x1a5407088cb0726 0x56e28084050776) (w 0x1d741a585291195 0x8c606886950fb6 0x1c444483910d09 0xa143e782f905a2))) (q (q (w 0x8c403b80d10d2a 0xe5420640779196 0x342118c8cb01a2 0x56c20642d1881a) (w 0x56e11880d10d3a 0x1a7c3ea83930f99 0x34434a88cb02b6 0x9240f2831682b7)) (q (w 0x1fbc3b284f5043e 0x154425a861d0c3e 0x47c45e81b08463 0x1e40c6818f0242) (w 0x8c40c981950d0e 0x1a7c486869d088e 0x1a6c1ab86631196 0xc743ed831f0faa)))) (q (q (q (w 0x1a5c0ad82fd0632 0x3441dd869500ee 0x354342407781c2 0x3434240e1819e) (w 0x1a5400386950016 0x2c00385e882b7 0x4da0c7c739001a 0x1b020d8c00d000e)) (q (w 0x1c44006800b000e 0x401786d88463 0xc5e291821685f7 0xb1628082eb0589) (w 0x7cc27c8249046e 0xc5e11683168697 0x1ecc09483c307fd 0x4542b287930b76))) (q (q (w 0x1f1402b800f0b7e 0x9841ad80d1005e 0x1afc005800d000e 0x70c43084f10812) (w 0x153c0ce82fd0852 0x148c1a584c1097e 0x7460f681d08387 0x1f1401785650391)) (q (w 0x2c00680070d7e 0x7440f881ed02b6 0xf0c3e241c981a2 0x2c00680070b76) (w 0x1c3e2435b83da 0x1a440fb800b001a 0x7de33986ab024a 0x1c2dd8129001d))))) (q (q (q (q (w 0x198a1b1c00b001a 0xd8a094c129024e 0xd6c0e481f703da 0x43c02280568393) (w 0x15944724057822a 0x16bc20987c50962 0x1afc09a802f087e 0x2c0068007031e)) (q (w 0x7440e480570382 0x95420580d105f6 0x109c0a0819d0336 0x70c251824b090e) (w 0x148c29085590696 0x43e29e84c080af 0x2c00741158486 0x8c412f8061001f))) (q (q (w 0x36421f856b065a 0x221c06780d5039e 0xb5c02d811f0242 0xfec2c8817e8383) (w 0xe2c2b280d10382 0x70617e83bb07e2 0xacc07780610741 0x1f5445586ad0cee)) (q (w 0xc7419383df101a 0xbc20c81c10d8e 0x63c35f815b02ba 0xd2c0f881ed02be) (w 0x14840a085230ab2 0x66c0ce81930776 0x14ec25f82fd0982 0xaba02bc11500ae)))) (q (q (q (w 0x43c12341158e6e 0x8dc124410f80ae 0x5fc3dc82e68383 0x70e0e0818e82ff) (w 0x156448985ad0491 0x148c02b810f0336 0xc741b585ca8393 0x6b425f840903be)) (q (w 0xce411b853d0a7e 0x10f402b85230492 0x7242ac85210282 0x7240e086c68393) (w 0xdc38641c980ae 0x31c06c856b0706 0x10fc0f080bb01aa 0x16c0a182ab0566))) (q (q (w 0x179c3cb817d076e 0x169c2d485970bb6 0x5f60ae802f01a2 0xfc40be884b040d) (w 0x7720bec15d005e 0x161c0d087ed0666 0xf0c35a856511f6 0xbc1f880d102fa)) (q (w 0x212c016417d82ba 0x3bc35a85650b0e 0xbc1f880d102fa 0x9e42c3402d82ba) (w 0xd2c01681c282fb 0x64c29081410ab2 0x7241f880d105f6 0x23d4087819b0a46))))))) (q (q (q (q (q (q (w 0x70435f402d80ae 0xb602b8523005a 0x15e017855f0aad 0xe92087c02f0409) (w 0xe5c38f86a907ba 0x7fc14f840c8387 0x1a603483b68393 0x16da0e8c7870a11)) (q (w 0x136428841f7879e 0x90e14a811c840b 0xf440fb427981ee 0xa56308846c83ef) (w 0x9e2155c0f501bd 0x116419e42798456 0x6962c081a4855f 0x15e244829500ad))) (q (q (w 0x1032060c0c10b0d 0x241c2634295863e 0xcb611d86c485af 0x1b12199c8370499) (w 0xccc125433d846a 0xc441e980ec8667 0x3b62af80d10e3a 0x394071801f0c55)) (q (w 0x1dca00fc1bf038a 0x138c46e40e3805e 0x153c2908254838b 0x1b1212ac40b0a96) (w 0x16c0c0435b846e 0x137426843658242 0x4ce2fc813f0266 0x92209fc32b0815)))) (q (q (q (w 0x12c194436986b6 0x12e0a4818703ba 0x118202bc41300ad 0x146a194c4a1037a) (w 0xadc275893d054e 0xcdc3cb42b789f2 0x77219bc7ed005e 0x14421c1c1bb037e)) (q (w 0x1e5a1c7c3470936 0x76a166c15d059a 0x1b1200fc1bb003e 0x66c489439783da) (w 0xe6627c81f308b2 0x21121b4c39706d1 0x79428a43a18676 0x1dec1fc83fc874b))) (q (q (w 0xef61888752876f 0x65e1e98159032d 0x18921e3c55f0e61 0x2c0d843cf8782) (w 0x10a421382448363 0xf463f18036848b 0x19fa1eec3050ef9 0x23c09843ef8782)) (q (w 0x4c607786a6811f 0x8621fac1531225 0x3a10cc00b02a6 0x1d32007c007001a) (w 0x6cc25a44299092 0x1a9c1178230889b 0x1c00685ba845f 0x342dc445f8016))))) (q (q (q (q (w 0x1de2230c00b000e 0x72c38144758702 0x10620e5c6fd0e02 0x15843a9448d846e) (w 0x109c0d844978ace 0x1dcc1b0449b86da 0x1ca4076867086c3 0x1df2076c7250d52)) (q (w 0x1cf423044a38622 0x1a341c5871888c3 0x13061c58702894f 0xc1c33e838b0cc5) (w 0xc1e1fe83ff094e 0xc5a0e0c1ed0381 0x9140d8c1530362 0x3e33b800e862f))) (q (q (w 0x4a4340812b0cc9 0x56c093845e8253 0x1a7c1c5875487ff 0x13263bd8306894f) (w 0x1a221dbc3f1076d 0xf4c35944c18982 0x67423044dd8ea6 0x7161fc81c489c3)) (q (w 0xb6e3a882db0e99 0x13c634681270d4d 0x141636b85150831 0xfa434d81270d65) (w 0x49c35643e989e2 0x14ca1ffc3ff02b6 0x13c63948727029e 0x42c0888359016d)))) (q (q (q (w 0x42e17584ec816f 0x1d9432584ad0a0d 0x12741e441118cb6 0x14844ac884f06b3) (w 0x145e27e81b4893b 0x7841bb802b10f9 0xfbc1e083bc8057 0x13ca1dec40107fa)) (q (w 0x1aa1f7c249046a 0x2a0abc1f302ae 0x52c0aa819d0b62 0x10060ce85b103da) (w 0x13ce382815d0e9d 0x9d404681771239 0x1d42046c42b050a 0x1d1c3a6842900ae))) (q (q (w 0x13ba02bc7030eaa 0xb520bbc1b90296 0x6e60dc830f03f6 0x7ee27f84f90e4d) (w 0xb560f9882507e9 0x8c2057c1a7015d 0x206a1eec46107ba 0x1ac49e825d054e)) (q (w 0x7cc48981a704bb 0x19ec235877087eb 0x143a214c67d0f02 0x55228ec4ed000e) (w 0x20e20aac00b000e 0xa7c1d6451f8ee6 0xd0a1d6c37306ee 0xf60508449007a)))))) (q (q (q (q (q (w 0x1e4c3d9811107f5 0x44611d84608143 0xdae014836b11a5 0x9421fdc3470d69) (w 0xabc0358449838e 0x4ca294c4fd08b2 0x4f411081a30912 0x11440fb85a103d6)) (q (w 0x191c4208507089e 0x1dcc47b80a10c6e 0x1a6c34e84d90a2a 0x1a0c34586890d3e) (w 0x126c1e440a18d26 0x12ca099c23502a2 0x1164059413d889a 0x67c0e3837c8347))) (q (q (w 0x7de27c825c83d7 0x88648985a501e1 0x46a00cc1950031 0x16e42dd85e907a6) (w 0x1ab422f411b8f86 0x10a418884dc86fb 0x1dcc31b88dd0efa 0x11341c080ec889b)) (q (w 0x117a076c50107e2 0x113635682490452 0xc92228c3f10389 0xc96001825301fa) (w 0xec433b812b08ed 0x3640c4833d0016 0x56c36b83c10176 0x9bc12481ad03be)))) (q (q (q (w 0x421d8c3f1008e 0xa8c14f886908e6 0x55c1a980d90752 0x13f40d18459055e) (w 0x1aa401c87288023 0x440e241578dea 0x17a0d1c3f112b2 0xa1404383750692)) (q (w 0x68c06c81df0992 0x11541d883f90252 0xfc44ac801109fa 0x694305803a80bf) (w 0x79c113852f0ae2 0x44c3f7876503d2 0x13642f685ef0172 0x1a9438184c104d6))) (q (q (w 0x1a2435e86f90e0a 0xfe4008805f005e 0xfc423383b10252 0x115427e842b0956) (w 0x464ac852712b2 0x36401e81b90055 0xf9c00b86f28057 0xbc33686fd0dea)) (q (w 0x17ac2e4802b076e 0x14641bc84bd07fa 0x4a41fc824709ee 0x6a413781bb1042) (w 0xfc40bc82211226 0x9bc11040178022 0x5340d483248057 0x3640f0835f0442))))) (q (q (q (q (w 0x1bd431483a08077 0xbc2f587050e06 0xec271845107fa 0x4a448983f90342) (w 0xfc40bc80170056 0xbc1b040178022 0x1afc36b81190792 0x5e41378249043e)) (q (w 0x4a4228402b909e 0x14bc24383c88077 0x136413585ed0fde 0x1c14352870307a6) (w 0x4a401d802f0d12 0x156427f84f90056 0x444278179002e 0x15b41e9856e8057))) (q (q (w 0x10d201ec8dd0efa 0xf418384a707a6 0xf63b985eb0252 0x1b5c08c802f079d) (w 0x9bc124821f0d7e 0x133c2cf808e80bf 0x89c314858309a2 0x44c2f581e903ce)) (q (w 0xf4c26c826b0562 0x1bf435287030826 0x1af437c87050dfe 0x4a401d802f0d12) (w 0x13fc27c84e300be 0xfc4008802b002e 0x199418886b28023 0x19fc2518752802f)))) (q (q (q (w 0xee42d816a8057 0x4402fc1791261 0x1ac0f585188023 0x19fc00c8752810f) (w 0x1df41e980168033 0x94c0c4408f91ba 0x1d4c2e6801882d7 0xae047802a8033)) (q (w 0x68e0c4814b0405 0x245a0d2c06305d9 0xaac0c441b981aa 0x16ba0e2c0470372) (w 0x13f42df84e3040a 0xbc0e284ff09f2 0xaac3e385b90f86 0x6e41f88495008e))) (q (q (w 0x69405141c58022 0x156c13081890952 0x36422e84370752 0x114c489851b0a32) (w 0xec0dd8383038e 0x944126819d047a 0xd32051c3390372 0x1f0c2dd85bf005e)) (q (w 0xfec35b41898f8e 0x138c05088dd024e 0x1a92050c3f107f2 0x1c0c0f4c6f5054a) (w 0x3ac050802f0e0a 0x10ac0c48063023e 0xe0c229891301b2 0x87c0ce823d0376)))))))) (q (q (q (q (q (q (w 0xce40dc8249049a 0xfc400881c50146 0x88c0c440a182f2 0x28e3e387c30b76) (w 0x23720c4c067085d 0x7a438241eb87d2 0x15ac07581eb005e 0x18c0d2811f07f2)) (q (w 0x15c0ed80cf0146 0x8f401d836d0376 0x138c0a6821f033a 0x13f41ce8249049a) (w 0x2842ac84ff09f2 0x5e400881b9038a 0x1240b5401187e2 0x11c063811d0242))) (q (q (w 0x76c011814c8143 0x28427e823b035a 0x2860638121008e 0x284124801f0479) (w 0x88c087416b818e 0x1f1c3e185bb0342 0x124075833903be 0x28a0d2c11d0242)) (q (w 0x13e427e814d0402 0x5ac06280a1034a 0x31c08e81210092 0x1aba008c1790022) (w 0x1a0435986b50ede 0x1ec17287fe8143 0x1445440a38092 0x111c017851e818b)))) (q (q (q (w 0x16fc3e385b9034b 0xe435a41ad8b5e 0x4820e2c7030eaa 0x7a606c811d0146) (w 0x464017838b0ef1 0x7940ad86bf0832 0x440f981f103da 0x31418781208023)) (q (w 0xc6a0f5c4ff01b2 0xd2100c0bb08ee 0xd60ad84190232 0x940f182130245) (w 0x14a012c4fd0296 0x13e4261405381b2 0x38606380e083c7 0x822103c02f040d))) (q (q (w 0xbc3cb4209805e 0x4161af81048427 0x214a113c0230b79 0x158c252426b8ac2) (w 0xa8e01782cc853f 0x114a157c52106b1 0xd2413942b1837e 0x25e04e809684e7)) (q (w 0x1a205cc1270171 0x6fc00f4069805e 0x30601780c0803f 0x1aa166c3e508ed) (w 0xbc01c406b83e6 0xb9641283288073 0x39a09ec55d0279 0x13f402540e784be))))) (q (q (q (q (w 0x97e1f684ae8097 0x232176c55f0f1d 0x14a416a408d89f6 0x1ffa16ac4f903e6) (w 0x115c08e802501f6 0x109c276402581b2 0x85e411847f042e 0x1dcc33b83630225)) (q (w 0x13d41c08647028a 0x4641be86c507a6 0x8a40ce86d70832 0x924126821f0456) (w 0xdf41ff837e8227 0x10c09b8214828b 0x47405b8021039a 0x3dc1158047023e))) (q (q (w 0x142c32087b3028a 0x1b5c20c811909c6 0x44c0f281ed03e2 0x440bc83f105aa) (w 0x47423481208227 0x13fc06c814588ae 0x9aa089c0110226 0x1b5c08c837d0912)) (q (w 0x1dc2135c18f08c2 0xb5638b871310e2 0xb6e33e831105b5 0x1d0a183c3110851) (w 0xc1c26384b5088e 0x1c409c42db85b6 0x19f43338158861f 0xb6c0ca80a10cea)))) (q (q (q (w 0x1d942f88575060e 0x1c1a00cc0190bde 0x2262050c24f00ca 0x1a6c3a88725035e) (w 0x47c086821a82b3 0x17a086c0f70456 0x138c10041af8226 0x47c08e8063018e)) (q (w 0xecc325421b87e2 0x1ec43e1848909b2 0x3e42df85e90b72 0x6e410d80eb01f6) (w 0x38409385ba849f 0x47c08e803f00c6 0xcec3df42db8372 0x3e42df87b10236))) (q (q (w 0x93c16d80eb01f6 0x6e41f8810d07f2 0xb6c1fc821a821b 0x434124820f0456) (w 0x2c0d1410d87e2 0xce411483f50237 0x43427c882504a2 0x44c0088179035e)) (q (w 0x87c16684f0821b 0x8042f684710fde 0x2ec06384e307fa 0xfc41fc8525023a) (w 0x1f0c1d9808e8403 0x3ec07585bf0f62 0x16fc3d8838101f2 0x9e2047c0f901f6)))))) (q (q (q (q (q (w 0xecc46e420f8a4a 0x3e42df87b10702 0x6e410d80eb01f6 0x1d943b885ae8437) (w 0xed407085e30612 0xe0426c833b024e 0x1ec43e185bb0d92 0x3ec07c85bf0b72)) (q (w 0xfe410d82db01d6 0xfd2070c1b907e2 0x6bc07084f912ba 0x5e40868525041e) (w 0x472070c1130022 0x17940e7814b011e 0x2840ac801909fa 0x17ac2f785d30eca))) (q (q (w 0x4a401583f9077a 0x5041f884e303ca 0xae11586428033 0x7cc08981790032) (w 0x6600880e103e2 0x3e42dd81270d09 0xfe412782db01f6 0x92a086c1b907e2)) (q (w 0x11c08f80b700fa 0x6408680f70456 0x7cc0f681130022 0xf200cc0e103e2) (w 0x23c06a8851006a 0xac09483f90402 0x7c40f2811302f2 0x3840f981ed07e2)))) (q (q (q (w 0x86a01ac0110032 0x7b41f883f907fe 0x4407081f103e6 0x73408e4035806a) (w 0x149401a80f7125e 0x6607080110032 0x36427f81450021 0xf0c00b40118032)) (q (w 0x6c200bc8dd0efa 0x8b4122824903da 0x1afa01ac0110033 0x1f6362837d02d2) (w 0xf74047c02f0d7d 0x23d401a807c81c3 0x1f60088249046e 0x394024809301f9))) (q (q (w 0x138c063811d0242 0xd41f8807d06f2 0x161a03ec01111ea 0x63c063802f066e) (w 0x64c03e83ff0d7e 0x23d4124824d046e 0x190a049c0350022 0x23c00b80e58472)) (q (w 0x132c104401782f2 0x15e430784b101d6 0x23dc3be84ad023e 0x147c0ae806d0b0e) (w 0x63c070802f08ea 0xda423086bf0832 0x5e1f884e3002e 0x1792047c0e50251))))) (q (q (q (w 0xaac09a81ad09fa 0x23c0dc83ff008e 0x7b40f884e3002e 0x5e40a0809303ca) (w 0x5e01a801107e2 0x6840c0814303b5 0x48408787ed00b6 0xbc06380eb0b0e)) (q (w 0x24c435f83ff05b6 0x87c11b819300fa 0x5e447a8249049a 0x1e0203ec011006a) (w 0x4b44ac81d311e6 0xbc29080e10efa 0x25640d6408f8d7e 0x92c0cf81b90556))) (q (w 0x23c1ff8239008e 0x138c017851f088e 0x7c423086bf0832 0x148403e81e503da) (w 0x441f88179002e 0x17806a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(3,15302295687),(5,15302295691),(6,15302295699),(7,12080775184),(8,1134977481351872559),(9,76473708756678421285134516),(10,1135039062526509102),(11,74962256217103084928352303),(12,2072763),(15,851279845644222608),(18,1130530515231367355),(21,1080966726584344720),(22,139105067213032),(23,516155),(25,7674746351355872551052),(26,842243505572790319),(27,188022394642454),(28,940939013525417482114633785373),(29,12483674283),(30,41875712414885005511735492242702057534),(31,1261715),(35,1286291),(37,127005942481071),(41,14429863999),(43,5111781310923889784485484396740702),(46,8301953677456122576942),(47,131953744543791),(50,188022394642502),(51,118207299068047),(52,28413151295152709897109530),(53,1135044011805704372),(59,121506236194840),(67,623997044508981744946650661008),(68,9224430507025982152843),(69,8634053621978312048841),(70,9150666051479267893455),(72,1540277),(74,1139543211440201929),(75,1035929081043181715),(77,9076770979995400331402),(80,188030850367555),(81,571993284332815051387739168902),(82,12617891886),(83,927821796849270879),(85,8412728724089973645486),(86,9335174032858675609781),(87,1126028562253914286),(88,1139547610225057999),(89,16712007896),(90,118209849475225),(91,56826155056903920744022156),(92,309521584107469920160161439769),(96,4722789854223926640666),(97,131957033476281),(98,135255366680723),(100,12765570287955020832797),(101,135252279517331),(104,1835103),(107,306275400412377992779987674037384301215792),(110,2048249),(111,10335953035),(113,227057741840443),(115,132506252288153),(116,15100747912),(118,2810220604306748317510756454888249918067556384),(120,1107987775264030886),(129,1130507422668325030),(130,118210050506886),(131,1040456870933176495),(133,1107986675483959416),(136,131951932678256),(138,15436513382),(139,124806986334383),(140,138555109572725),(141,9076838541135697051794),(148,702645114417979425),(150,16980558059),(152,927827290380263451),(153,623997346519053178081927086237),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,61147023406922231373257586619848196130),(159,132506252443793),(160,1917155),(166,126455515504774),(167,1135024761962668118),(168,1859764),(169,15302353075),(170,15302295719),(171,517286693199944764086651078539628591628350),(173,12080840728),(175,12416565294),(176,37783396389402547879116856),(179,129204495966379),(181,9297996783847052877968),(182,128655344124075),(183,13614273655877214765116),(184,128655344099466),(185,247614002861602096447494873094),(186,9224430485583491883162),(187,74357461139813751919296598),(190,38689094494803559316799526),(191,1906744597028558015456429025345550),(193,125356406530182),(195,127005942472854),(196,14429601937),(199,15704948842),(203,170161290326065381124458857642632738480145),(209,1108012514275377290),(210,316949224232528776009641058360),(212,135252279730323),(217,2535600816102142132265419658395682),(218,16510705851),(219,1116978477884440669),(220,1187975),(224,2072757),(225,8302030247994227081244),(226,517286693199944774362520545263978321526846),(228,1013424279260831919),(229,7626800101776549144912080545464376),(232,38690090862208708990451768),(236,125356406595726),(241,16711565478),(244,1040449723100692614),(245,126458267123886),(250,14020088512499308519453),(251,9298280541413661147316),(253,16576872534),(255,114363102445743),(257,135252279607434),(258,37783396483986388471709758),(259,1414163272302936090),(262,576949579437753854169768378502),(263,15772115101),(265,11142315338119512449038),(267,9224430507024639811754),(268,1139536062600921227),(272,9076834014446325498030),(274,13892968598),(275,851282596503609479),(279,927845439637143580),(280,13825900622),(281,1026944423991320718),(285,12147990681),(287,1107986675148144778),(288,1558297154291384343),(289,137451571470490),(290,139103590383803),(296,2039996),(297,135252279419015),(298,9335151503315935133873),(299,1026942225639629000),(300,8412710712440176369806),(302,76171514222287810528215220),(303,1558304301116940314),(306,14295662739),(309,940910601334190783686788743265),(310,309519165923708232782015864858),(311,12349513885),(313,8855450582408893153424),(314,1108011416844623974),(315,15532703509397612847192),(317,9076770979992178909319),(318,614091105752709613889171071176),(319,37782916841614473863487517),(321,96217402032266),(323,1108014166697361574),(324,1085481323207401670),(325,1040450275608019079),(329,8486479672687237652682),(330,123709555335313),(331,4280113056093288415270),(332,2596428235151315378489095767769102),(333,1040455773166624934),(335,13577348635934797389872),(336,1049465171377447046),(337,32340979549718945017839630),(338,37783396366870805645336602),(340,8006823787225169404044),(341,10537279627),(342,98416425255046),(343,9335137998015013798062),(344,6973684507063484596358),(346,1058460275534053515),(347,9335174029561080250549),(348,788210208669253766),(349,13893157003),(350,1135009373095329948),(353,1711489362825257020),(354,136905707946164),(355,1058460275534569670),(356,1540297598852866070),(357,8671005660219488985293),(360,14497218655),(362,931007080724714784914846449742),(363,111229477430239698453618736),(364,9335137998015148269772),(369,127005942497455),(370,76171514222287810528215219),(372,1860053172396171286),(373,135255299653752),(374,37783101309054662612598832),(375,14056995507048368701488),(378,1013423729169449105),(381,102266259095598),(383,16174776465),(384,74357424376962983069401231),(385,1026942225236975816),(391,932343538955444358),(395,139100838912180),(397,10134569046),(401,1026944424327389329),(406,117658281517142),(408,299616552525258933874517852185),(409,138550948790428),(410,190773858123838),(411,15975555966604409176111),(412,16510288019),(414,117660429033558),(415,13355929156956256165935),(416,125358218289247),(419,4612231005665520762940),(421,2072825),(423,117657878741087),(429,139102583758934),(430,1121521666306465887),(434,11142508994552756822054),(435,1035947225669755014),(436,16980295766),(437,119310837670039),(438,9298285045013624406186),(440,1612380483001057383),(445,111225898279992691517685777),(446,12080873500),(449,135252615274662),(451,16979828785),(452,125356406603951),(455,4563851682405733387387878521684028),(456,1040450275608486035),(459,14362812502),(460,1121528814004224177),(461,139102583464031),(462,2023651),(466,6825858323752717844542),(470,614092616688564651548300476566),(479,8265069165717538734161),(482,15436554342),(483,1080987064529297504),(484,9224435015574619635886),(488,231453103939606),(493,1261583),(496,1261721),(503,8412544051762749915270),(505,38690238436155800638939165),(507,609136020496085260904162279558),(508,138553498763357),(511,810733705034997793),(512,1085494516205805713),(513,96218677100679),(519,1013427025824710702),(522,1008891537675518010),(523,968389382431170695),(524,16644472952),(525,98966449578042),(527,15200662114420969373776),(537,9076834016095592947886),(541,15235342503),(544,4722888954308798857278),(548,16712114357),(549,1107988323811639443),(550,102816686506012),(554,15503671431),(555,14429937811),(560,16107602032),(561,14429921343),(562,136355549880520),(565,1134986279055695888),(567,1515640),(568,137451571470475),(570,316949224343182218854067060792),(577,9187586561771723751605),(578,14832787611),(581,12550865077),(582,139104865460344),(583,138553297805468),(584,8671005660219421343883),(585,1085492869623152855),(587,138554572284001),(588,138553566240924),(590,1139543212647989422),(592,9187586568372216447160),(596,138554573168844),(603,579425459774610575093317304454),(604,138555109933185),(610,38689574294822350798438438),(614,95667646185518),(617,9150422813659485626426),(618,1107999320136081546),(623,136355549880529),(624,98967925956720),(625,1117015867252736089),(626,16510140563),(627,1108020210857058470),(628,8597218681173656813710),(631,675620217716523094),(632,940910601334073631816454684732),(633,9298212957725321977899),(634,1711436585998450748),(635,16712106200),(641,9298280544712934490313),(642,76171477031481813823373368),(647,8486470645694491443334),(648,36574286196931022201487422),(649,7674746338161263214731),(650,4612231005665252327480),(651,15772475579),(654,8486529212831015223446),(655,38690090808160015501213752),(667,125356742148271),(672,16174678191),(673,1711436585998188573),(683,233105055793214),(692,16980025520),(693,8486466158039661658246),(697,1121530462936506572),(698,3481969),(699,138554975797434),(700,3547451),(701,135255232544915),(703,3547421),(707,237503102304318),(708,16980558011),(725,14429569159),(727,1035908187906162790),(728,16175112368),(729,2039984),(732,1080944184179867760),(736,9187577558970179903655),(737,69521130766643865874161798),(738,1107989424665723046),(739,136901681381542),(742,9298276032309361516649),(743,3481935),(744,3514703),(745,3383639),(747,9187577558970179903638),(749,3514711),(751,3383643),(752,3416411),(754,9150693078025170075814),(755,3514715),(756,1053922586415644778),(763,13208413754460270772294),(766,3383655),(768,3449191),(774,3383659),(775,3416427),(777,76171514199764864455123160),(787,963850593868234847),(788,3383667),(791,12081020974),(801,131954013225104),(804,209465555796030),(813,230906032537662),(815,188574834868286),(816,113809789476910),(820,125356406628498),(848,15101198429),(863,12483723322),(864,927821796849270862),(866,14362771542),(867,15033860192),(874,1108011966331732115),(875,16912908412),(939,8264925050529462878257),(943,9150621011627119288416),(944,9150666047626010296409),(946,3449209),(948,13909421554458692288560),(952,13872496542763753201752),(953,227057741840446),(954,14056995511447220584504),(956,38690090862203211029659704),(961,2941271),(966,8412692695292820635790),(969,235304079048766),(972,14429667470),(973,109962371203209),(975,309521583996834513706558095408),(977,16174743727),(979,132506252411087),(980,16779108567),(983,13892968602),(984,963850593868234838),(986,16711950489),(990,3416379),(992,138552827412575),(994,1008886590141939808),(995,837749804301860922),(996,1135009373028253852),(998,1139536065151566031),(999,1040449725382910154),(1002,1139536065151606984),(1003,3121455),(1006,15369683039),(1008,139105000005852),(1009,3449175),(1010,626472622171585122908373622984),(1012,9224435015574619799756),(1013,127005338452110),(1014,3547439),(1015,3416445),(1016,117660428451898),(1017,13892796555),(1022,78624410157102),(1023,968356393055764614),(1024,102816082477195),(1029,1135043459901562966),(1034,68917073707744516361486534),(1036,842269348726947979),(1038,13208413754460270542886),(1042,136905708314808),(1053,9298244509318241714380),(1055,2028448957264014187361744988487686),(1056,3416435),(1059,8633913992245169733770),(1060,9150422825756194070571),(1063,1884387),(1064,13892763783),(1072,136355885293748),(1080,1135020363916157006),(1081,1085491220020134095),(1082,113809252540462),(1086,74357424376962983069401222),(1087,9076811512392650924182),(1089,114363102478511),(1090,74962293209726508034818248),(1092,1026944424662982860),(1093,1121521666642092236),(1095,74357350635025433150144662),(1100,113643749955257344492765209),(1103,1053956675907190982),(1106,9076834010047607652486),(1108,1108011963848482950),(1109,15369617503),(1110,1482928),(1112,14564352146),(1113,9076766440658155200647),(1116,1117016417008984216),(1117,14362984543),(1118,1204366),(1121,117660227199034),(1123,126458199326815),(1124,117659421892654),(1127,131955757547615),(1131,9335178537559157080281),(1132,123709823754385),(1134,38689205319407381657403424),(1135,4722789871817656352794),(1142,114363102093451),(1145,13892763793),(1147,228707009282110),(1150,131953073528976),(1153,120956816359563),(1155,15101296721),(1161,1108011964519825582),(1165,74357498236005668575887560),(1166,614092617278932528298211213510),(1172,13577744960948678754352),(1174,15101239504),(1176,131953744789648),(1179,1121528814205984976),(1182,131957033582792),(1191,1441853),(1196,2048231),(1202,69293514628535288417087116678217302098),(1205,1540249),(1209,38690238436155800303394845)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313607 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb407583db0425 0xbc0ae85870182 0x8dc0c986bf031e 0x1f6124824d043e) (w 0x1c243833f0b5d 0x1f842a3800d0016 0xeec222802d12b2 0x237428f84d70c1e)) (q (w 0x63c017847511ee 0x79435f84190d8a 0x1f40f884e303da 0xd400b8179093a) (w 0xcfa047c3f10022 0x152417f8679090e 0x4ac016823912b2 0x135c307844507fe))) (q (q (w 0x11d447b851f011e 0x1b140c7815b005e 0x7c427186bf0832 0x127403e81e503da) (w 0x441f88179002e 0x15ec08d4017806a 0x209412882370442 0xd400b81f309f2)) (q (w 0x147200bc01102f2 0x2bc4ac822d048a 0xd627f812d0a46 0x115c1258067033d) (w 0x9941d6407d845a 0x5dc19c809f03e2 0x13fc1af807d03d6 0x47409080490382)))) (q (q (q (w 0x94c3ff407d81b2 0x48402484ff0672 0x32047c0d9023a 0x25640bb802d084a) (w 0x70427f835f03d6 0x36408e81210092 0x7cc06c807d006a 0xfc40088017011e)) (q (w 0x6cc298401182f2 0x1d943f783d50a0e 0x196c47b834703ce 0x136401782230a2a) (w 0x17844208964802f 0x141c21684ce806b 0x174c314876500ca 0x19619d86470c9a))) (q (q (w 0x104c236817b0861 0x186c2fe860d0ee6 0x5aa03ec489053e 0xce40d1409383e2) (w 0x18c3e240af89fa 0x3860dc811f007e 0x1aac02382ab0f89 0x38420a833b12e6)) (q (w 0x7b424540e18372 0x1aaa086c6c701cb 0x1364363826f07e6 0x4408686f70e6a) (w 0xbc04984e3074a 0x1364070810d0dee 0x5e4399871d0e6a 0x150c35840938022))))) (q (q (q (q (w 0x111c31c807d0fde 0x13d2070c4d90ee2 0x38435983cd00ca 0x111c03e406589b2) (w 0xf340b0851481c3 0x56c1be8419070a 0x794321810d843e 0x5e402f802b03da)) (q (w 0x143417e8768821f 0x99c0ca8385125a 0x19fc34f87530b9a 0x126408787410eaa) (w 0x5e402f81e50056 0xbba087c0931172 0xf3449684f105fa 0x87c24c86a904ce))) (q (q (w 0x1c7c3948249041e 0x1f439183970e4a 0x1c843928195088e 0x43c39487270ce2) (w 0xeaa03ec0931172 0x482087c40d125a 0x10fc21e81cf05e2 0x1264232810f065e)) (q (w 0x145c0a089310056 0x23f445c807d09fa 0x17a2015c09302f2 0x1a2203ec5af01c2) (w 0x13d4017864705d2 0xbc32f40e1868e 0x44e34f87050592 0x67c15e411b81c2)))) (q (q (q (w 0xe1428a86d6824f 0x1afc0ad8419005e 0x23f40938643067a 0x7b40f281790056) (w 0xfcc340402b80be 0x17e26c838509a6 0xcd2093c3cd068d 0x44c3aa412b805e)) (q (w 0x1aa40178126828b 0x1c9c37a833d024f 0xa920acc21f0e52 0x2041a3811f01d6) (w 0x1064362810f079a 0x8a424c844d0dae 0x924126821f0456 0x2c006807c82c3))) (q (q (w 0x63c1c2879f0e6e 0x1b5c0ad84190d8a 0x5a6125819309c2 0x8ac36b810d0d89) (w 0x11fc07c8136821b 0x12a429284710486 0x4de427810d02d2 0x15d40c983bb05ad)) (q (w 0x18fc0c7824b006a 0xcec28b810d0c72 0x106436281371132 0x1b5c0ad84610232) (w 0x22e40b081e503da 0x436049802b0372 0x3a4090807f0499 0x16e203fc0c703e2)))))) (q (q (q (q (q (w 0x6e401f80df00fa 0x1184155807c81bf 0x9b4176407d847a 0x1c4c3a287430d5e) (w 0xa4415d806505fa 0x126407e805f021e 0x3ac04b807d04de 0x1fc0dc817901be)) (q (w 0x5641268193043e 0x3bc35b40658492 0x13cc13780c100fb 0x15c03287050dae) (w 0x87c015807f021a 0x15e0bc80930492 0x19611e81030265 0x1941c185590791))) (q (q (w 0x5e402b814d109e 0x924254810d0372 0x24c015807f1172 0x8f415580ae80af) (w 0x25e1e686a480cb 0x25c017833b0881 0x32206fc4d90236 0x1c0c19d81038256)) (q (w 0x37c35a811b836e 0x56421e8411028a 0x2ec18f828d043e 0x12640ef8465021e) (w 0x13f4032826f0376 0x1fc08681b900ae 0x15e04982490056 0x1b1401783850ef1)))) (q (q (q (w 0x1afc0ad81190832 0x37e0f281ed00cb 0xac03f810d00ae 0xf341be402b8126) (w 0x47407580f7076a 0x174c2ef82c90176 0x1b1444c833b0c6e 0x1b5c0ad81190832)) (q (w 0xb2202bc1e503da 0x191c2e985df0482 0x1b141e6833b09ea 0xdf436b815b0832) (w 0x92410f822b0452 0x1fc018405780ae 0x39c0748121003a 0xc602b801d818e))) (q (q (w 0xc400e80df0491 0x1ea02bc0930056 0x48408e82270092 0xb2420580bb063a) (w 0x1e4c1a385db0776 0x1b1435f802f043e 0x5e436b815b0832 0xf4432d407f803a)) (q (w 0x2ec0708097005e 0xac40ed405f80be 0x17c08940978376 0x46c3aa405f8176) (w 0x17c04b40e18d6a 0x48202fc0e1043e 0x17a04bc0d5044e 0x49c37a405f82f2))))) (q (q (q (q (w 0x9bc02f87290e4e 0x25c10f801d00fe 0x24c015803100ae 0xc400e80de80af) (w 0x15a018c0930056 0xac018824d033a 0xc60f280648057 0x106202bc2290831)) (q (w 0x8a4363405f846a 0x1cd401c86aa80cb 0x8d4363407f8dee 0x191c3de85e100fe) (w 0x1bdc017877311ee 0xac128801100ca 0x3409a81e280cb 0x8a408580070016))) (q (q (w 0x7cc27c88250a02 0x1c00683ee80ff 0x144a003c23d01e2 0x1f1c2b9832300aa) (w 0x146c1cf87b5104a 0x55a006c1f309f2 0x1f8c3de85e1006e 0x1dcc32d88f70c8e)) (q (w 0x19419c800d005e 0x77c05d814b046a 0xe0c28d837908ba 0x6ec48981c70a32) (w 0x209403f8931000e 0x13e40bc81f304a2 0xe6428c40078056 0x7cc27c81bb038e)))) (q (q (q (w 0x1ac22c8220801b 0x93403f8007001a 0xac27c81f304a2 0x44363400782f2) (w 0x151448384b28057 0x2042054055890e 0x32405d83bb0242 0x235a032c33b0592)) (q (w 0x574204818f0a42 0x3bc06480c10776 0x186c2f080550676 0xdf4017877311ee) (w 0xac1ad86bf08c2 0x87c11682390326 0x1c0e08249049a 0x9541ef837c8057))) (q (q (w 0x176c2f384d700ca 0xe1401787930ef2 0x67c362815b0d7e 0x218412a40558832) (w 0x73c1b240658812 0x5e402a406b8286 0x92c18b80110d8e 0x7940f880070382)) (q (w 0x4bc41f40558056 0x2fc06083cb0082 0x28406483b9017a 0xe1419d82c901de) (w 0x23dc2f0865b0fc6 0x107422784db005e 0xe14017851f0ef2 0x11840ad86bf06fa))))))) (q (q (q (q (q (q (w 0x8b411c848d06b6 0x7940f88055043e 0xae00381c10056 0xcec18b81030d7d) (w 0x1941dd83df06fa 0x70400886c70496 0x57407780c08083 0x127435f837d031e)) (q (w 0x10410f822d0472 0x7040bc802b0d8a 0x554078402b800e 0x2094128822d0083) (w 0x70401584f903e6 0x22c0874007800e 0xca015c8b9081a 0xdf2019c40d0552))) (q (q (w 0x46436b815b0172 0x13f40a485e480ab 0x14940b2821680cb 0x1cc4102872c8103) (w 0xe1434b408b8e6a 0x7d434f40938e42 0x88c27840978d02 0x25c1c287290d52)) (q (w 0x12d417e84070776 0x111c3b9861b0c8e 0x1a9204bc379005e 0x1af437b866d032e) (w 0x1c1438086f90de2 0x5941b640a1805e 0x38439340b98a4a 0x1d943b88114817b)))) (q (q (q (w 0x12241c285310c9a 0x46436b846102b6 0x87c114818f0d8a 0xbec114862e817f) (w 0x141402a86c68193 0x9240f281ed08de 0x2e405f805680ab 0x138c427805501c3)) (q (w 0x19341c0827680ab 0x9ac20c8119022a 0x2e43f884610d8e 0x1540f882490452) (w 0x1560fe8015109e 0x145c0a481410bc9 0x1e7c0c740e789fa 0x138c36b808108c2))) (q (q (w 0x7b42378193078a 0x924125896b03ca 0x39c42780550456 0x3b202ac007002a) (w 0x2f4050808b0252 0x242045c4e30332 0x1942118151020e 0x7e063801e8143)) (q (w 0x7c412480e9847a 0xccc0cc80a10116 0x45401785108117 0x1afc23084190232) (w 0x138c06f8249046a 0x1442076c0a10116 0x46408a802f0702 0x44435f86c70832))))) (q (q (q (q (w 0x284076832d0476 0x7c4018408b8116 0x22c456824d0063 0x156003801500aa) (w 0x1c02ec49900b9 0x1e7a045c0551172 0x56c23086c5070a 0x11bc1e2818f0dae)) (q (w 0x92404081e503da 0x22c07080818326 0x39c02e408b909e 0x15400388b90116) (w 0x92400380c880bb 0x5bc14f408b83e2 0x45405c818f0912 0x118410f8193109e))) (q (q (w 0x15c08c80e70452 0x92411486d70116 0x20202ec05d03e2 0x25ac0af80e7109e) (w 0x1c02e822b0492 0x39c05c80be80bb 0x7c40af81170832 0x174456824b049a)) (q (w 0x724087405d800e 0x107c1bd82fd05aa 0x20631b861b088e 0x25c20482c30ea5) (w 0x111c06b408b86f2 0x1c0437e84d309b2 0x25e01786f50e0a 0x1dcc288808108d5)))) (q (q (q (w 0x1acc01c87008103 0x1ef42f080810ea6 0x6643b988f70c8e 0x9240c9821f012e) (w 0x1c17d80a101be 0x1bf201cc05d00aa 0x1d1434b86af002e 0xe436587090e92)) (q (w 0x17400382fb0142 0x22c26984f0802f 0x19241bc84090776 0x15404b80170126) (w 0x37c124821f0326 0x1c02e82fb0142 0xcc200bc05d017a 0x118420c8119005e))) (q (q (w 0xcf435f811502b6 0x37c1248017046a 0x1c02e82fb0142 0xe60398490802f) (w 0x7c4124819901d1 0x464017838e8103 0x44436b86bf022a 0x28402a8081046a)) (q (w 0x87c003805d05f6 0x15600b81f10492 0x92402a801f0831 0xbec0cc801703e2) (w 0xc200bc00700ba 0x5c12688ad00ba 0x7e06480a4802f 0x7e00f819b0a81)))))) (q (q (q (q (q (w 0x92200bc007002e 0x23c00b403180be 0x3140c4819e80ab 0x5ca02ec01709fe) (w 0x6e2fb84310036 0x191c02fc4630ee5 0x63c08c84890a62 0x93410f84610dae)) (q (w 0x17400b88ad0496 0x206139834280bb 0x1cd426c875f03a1 0xc02045c7310e66) (w 0x48422b80670102 0x13fc06c84630116 0x172040c1e5002e 0x17600b84ff036a))) (q (q (w 0x8fc0a3806f0209 0x14c23181ab03c2 0x202029c4ff01b2 0x62403c80f7007a) (w 0x23c22b8121023a 0x17400b80d900a6 0x14242238114807b 0xa5a02ec4610232)) (q (w 0x54c39b84470826 0x10640c784610232 0x7840a181a70342 0x7c405a84ff019a) (w 0x13fc0da8017007a 0x13fc2bb403d802e 0x72c02f863680df 0x17202fc1e509b2)))) (q (q (q (w 0x17c01787730c6e 0x7940f6803d002e 0x1540f686d700aa 0x161c2bc81c480bb) (w 0x23dc2f087730c8e 0x17401e8703005e 0xc40f68418807b 0xa2a018c05d007a)) (q (w 0x62405184171162 0x36422b811d0242 0xc428b8141011a 0x253c060403d802e) (w 0xdcc1bc850480bb 0x4840f48067013e 0x79422a80d9023a 0xf402a846303da))) (q (q (w 0xf600b84ff0062 0x50423d80a10315 0x5c0a480650f52 0x7a2018c03d0062) (w 0xde413d403d88aa 0x118c07d850509de 0x47409081e503da 0xd7c06c808f08ae)) (q (w 0x9ba02ac01709fe 0x1540f5405f83da 0xf340fa4055802e 0x6d40a0802480cf) (w 0x1392012c95909fe 0x9401e81770802 0x23c08e81210092 0x15427f835f01b2))))) (q (q (q (q (w 0x17200bc031002e 0x47419b80eb0326 0xbc2c3815d01b2 0x1560bc801e804b) (w 0x6400bc031002e 0x8b407280128033 0xbec0f580068027 0x7fc11840318032)) (q (w 0xbf42fb826904e2 0x186c32d84b50c02 0x104c071802f088e 0x63c35f84610832) (w 0x93408a81930d8a 0xc400b80190382 0x121c0b3847e80bb 0xbc2ab8575053e))) (q (q (w 0x64c35f84610832 0x14840e0824d022a 0x5c00c884f00ba 0xe140d2405d8062) (w 0x1afc2308419022a 0x7b40f8815b0d8a 0x17600c805d03ca 0x1dc420984db0035)) (q (w 0xc2c08a818f088e 0x180420f8305061a 0x196c3b984210eca 0x118401784470a22) (w 0x1afc36381150832 0x4b41af80190382 0x6e00b805d09fe 0x78413481431039)))) (q (q (q (w 0x13fc06681f106ea 0x9a40a184c48103 0x3340f8837503c2 0x1d2c3808761005e) (w 0x22e1bc84ff0e8a 0x56c32d86010101 0x45420c838b005e 0x22c0e086c70d7e)) (q (w 0x4b400c801b06f2 0x6e00b805d09fe 0x2060788371031d 0x102406983d70685) (w 0x9a41bc837506de 0x104c0f285f70a3e 0x111c0c784ff0102 0x1afc017865b0c02))) (q (q (w 0x640e081150832 0x5c02e84ff025a 0x70423040198036 0xc200cc0170032) (w 0x63a00cc01900aa 0x4740c4841b004a 0x1c0e080d9007a 0x5c27e812d05f6)) (q (w 0x13f409680130032 0x192009c0170032 0x13f409680130282 0x124a009c0170032) (w 0x1c0e086c70faa 0x13f42c482fb0022 0x2564016845b084a 0x1e00c8013002e)))))))) (q (q (q (q (q (q (q (w 0x1c0cd85690711 0x4c4ac802d084a 0xfa003c0170032 0x34c287401381f2) (w 0x53422540178356 0x6e1fb887c8033 0x2212012c7e504cd 0xbcc12d826305a6)) (q (w 0xc54012402d913e 0x1242b5403184c2 0xd3c428403d80a2 0x16ac02ac8bb0006) (w 0x17400288b280bb 0x1602a80db09fe 0x15606887d5080d 0x64c0ca818d081d))) (q (q (w 0x47a02ec0d10aa2 0x1960388005007a 0x24a2040c3eb06d1 0x19c40878575032a) (w 0xd0424c88fd0c9e 0x232404087c100ce 0x1aa437a812100f2 0x154401f80f301f2)) (q (w 0x1ec446787dd01a2 0xfac393831b000a 0x48403c88a88103 0xc6c00287b1000a) (w 0x202045c3eb00ca 0x22c27c81fb088e 0xfac46388cf00ca 0x274112850e80cb)))) (q (q (q (w 0x36400287ff007e 0x1c4090408180ca 0x19603280d90102 0x21f400d809f007d) (w 0x19445d84ff01b2 0xe4c012401b800a 0x9618e8395071a 0xd9c01882d90059)) (q (w 0x1406e87a7012a 0x1f7400d80d1063a 0x14841a5802a8063 0x34418e839b0062) (w 0x96c41d40318036 0xb601682a10522 0xf8a032c40b01a1 0x2060328351008e))) (q (q (w 0xb2c04486270f4e 0xc7400280dd005a 0xc4427801b01a2 0x20416086268113) (w 0xb416587a70526 0x6c068831d000a 0xd3c00c402d8062 0xd9c15f81ff0c4e)) (q (w 0xc74002888b0526 0x15643ee801b01a2 0x12da00cc02d0112 0x149c00c88730a06) (w 0x6c068831d000a 0xb404485590062 0xb2c44587a68033 0xc743ee802d0032))))) (q (q (q (q (w 0x12fa00cc01b01a2 0x152016c425084e 0x34418e802d004a 0x4e400b8526804b) (w 0x220c17b88a500e2 0x2224442849f05a6 0xb42ad8005072a 0x36443f8025063a)) (q (w 0x6c00c84ff01a2 0x229436a830e802f 0xdcc181888305ee 0x21fc016801710e6) (w 0xc7400c84ff01b2 0x5e068801b000a 0x22ea00cc1d70439 0x9f44444025802e))) (q (q (w 0x19416883950726 0x5c068801b1156 0x22ac4444031804a 0xc8414780d906ea) (w 0x9427f8031064e 0x14068801b002e 0x232413f88c2802f 0x13bc03c848901f2)) (q (w 0x4840e187c10092 0xac1cd83e1018e 0x102c20680050e46 0xad200dc3eb01a2) (w 0x123c087402580e2 0x189c057804703e2 0x1400d812d004a 0x34400b84fd0816)))) (q (q (q (w 0x1c40f980ae8037 0x6c1d1825705ee 0x5c3ee840d0816 0x74068401b81a2) (w 0xa2423c843c804b 0xeac015845b0502 0x156c3d3892d004a 0x1c94068801709fa)) (q (w 0x184a012c3eb0036 0x24dc16e853b1116 0x6c3928065004a 0x3441f587dd0ab6) (w 0x6e45d801709fa 0xe4404d813b0535 0x124c48e4025850a 0x222412b82c70282))) (q (q (w 0x13401283950726 0x9d43e7828505f2 0x13f4215800501a2 0x1202012c01b002e) (w 0x52421d806f0076 0xddc3ff84e508ae 0x12412b87d505ba 0x4841c98889090a)) (q (w 0x14068840d023a 0x6c01280d91156 0x6e032801709fa 0x48404f8049014d) (w 0x13940534025823a 0x4840f480490292 0x3441c68323023a 0x13f406c801b000a)))))) (q (q (q (q (q (w 0x92015c8ab002e 0x13f40158373000a 0x223a012c0d9002e 0x941898275050a) (w 0x13f421580d101b2 0x22ec012c01b002e 0x53c3ba80668057 0x10fc0a085210f82)) (q (w 0x24c426f81e5039e 0x13c07d87eb1186 0x240c090811f0d52 0xc7c27e855100e2) (w 0x99c204835506f2 0xd7439383130632 0x34418e801712b2 0xfac3ee802b0036))) (q (q (w 0x1fbc0334031804a 0x60429085930f82 0x232421e81950282 0x524461805b05e2) (w 0x3e409086a90286 0x30c01f80f309ca 0xc405787b10636 0x1554204835d0e4e)) (q (w 0x19c43ee84fd000a 0x5c1f58959063e 0xac18e8025119e 0x4f2018c01b01a2) (w 0x15fc2ba81010152 0x13c439386530c9e 0x230c092822309ee 0x13c07d807700ba)))) (q (q (q (w 0x48408f80c701d6 0x1b0c17e855100e2 0xd1418f86710e0e 0x10141dd831d119e) (w 0x1aa43ea87c106ae 0xc64133803107b2 0x6c01583130fba 0xee1f5802501a2)) (q (w 0x65427887d700d5 0x230c464822309ee 0xfc27280f90292 0x1aa401d80af0f62) (w 0x1f541ec83570f82 0x99c01883bb080a 0xfac3ee88cf0ce2 0xc7418f83190626))) (q (q (w 0x15542a880250056 0x5c27e800501a2 0x5e3b980058036 0x6e2b1855d0ea5) (w 0x962ae855f0ea1 0x14077822300d1 0x6c3aa402b8566 0x1b1c2b284188037)) (q (w 0x6e012801a8063 0x9624b83c70e69 0x1c6201dc00511bd 0x141da403f90e2) (w 0x15600282e6809b 0x5fa000c0050001 0x1417d405d800a 0x19e002806880cb))))) (q (q (q (q (w 0x42034c00502f9 0x1400f4011800a 0xd60028034803f 0x100a002c005000d) (w 0x3bc03340078042 0xacc0ae805c80cf 0x7bc273851a80bb 0x1be059800480d7)) (q (w 0x62038c52502e9 0xcec01d40198ab2 0xc03985c28077 0xda039c16d02e2) (w 0x50c05d84310f06 0x1de0dd838303be 0x152040c3230815 0xb3c3f4408985fa))) (q (q (w 0x5c30d408b88fa 0xa7421e4017896a 0x6fc241408d9236 0x4d428989308127) (w 0x7740ef80270b82 0x71c0dd84f90af6 0xb7c23081f90492 0x1cf41d3888b0746)) (q (w 0x1204bc40d0816 0xf34358409b83c6 0x13e4002409d8e9e 0x28603f8250813f) (w 0x1e4476804f09d1 0x8340b180728147 0xc05187990072 0xe603c81ef09aa)))) (q (q (q (w 0x1ce28c82a71279 0x80a044c0890815 0xec38e40a389f2 0x29e0cc824c814b) (w 0x482052c0ef0149 0x3ec07c84cd10ea 0x472054c02f0db2 0x2a636e80a90cc2)) (q (w 0x124128820b0f8d 0x13e4065802f04a6 0x13e40ef812103e6 0x1262a9800503e6) (w 0x5340cf843905e9 0x1f241c1800d0126 0x1f1c05880f500a2 0x944126807f0de6))) (q (q (w 0x32c02480d5082a 0x13e428082eb005e 0x1262a9800503e6 0x28437987f30f8d) (w 0x1401780d5019e 0x12408e80490aa6 0x12605485530022 0x14641b383530f19)) (q (w 0x209403c803900de 0x13e40f984d50006 0x1fac01e4039800a 0x36414187af009e) (w 0x1e4090807901aa 0x84404d403d8092 0x3e415c81470322 0x12401786f30aa6))))))) (q (q (q (q (q (q (w 0x1bca027c123007a 0x1b04017803d0026 0x12401e804f00ea 0xf437980491002) (w 0x20643794013805e 0x33c36087fd005e 0x1240bc801301aa 0x146c38c404f807a)) (q (w 0xfa028c379070a 0x175422280350126 0xf34028803700ee 0x8c4117833b038e) (w 0x85438d87150826 0x7540e7821900e2 0x1fac00c8713009e 0x1a343fe80fb02c6))) (q (q (w 0x35406780c70d82 0x14c38680130176 0x5e401e87110de6 0x4e2a9802f0092) (w 0x77c2eb81bd0215 0x140f98501013e 0x170422482308033 0x94201ac00503e6)) (q (w 0x27c41286690706 0x140f1809903e6 0x7da01ac019006a 0x17142e08539038e) (w 0x140f9804b048e 0xe201ec09f0ab6 0x7cc0a481f701b2 0x17141284039800a)))) (q (q (q (w 0x140f98039007f 0x7cc01f4039813e 0x12604f8005007f 0x17040c284eb03b1) (w 0x27c41280390092 0xd401e800503e6 0x20940c140198032 0x27c013800503e6)) (q (w 0xe60f98930806b 0xbf400b403d800a 0x64c222843905f2 0x1412888ad0126) (w 0x8cc3984017813e 0xd40a6803d002e 0x140f9809f104a 0x5e01380010022))) (q (q (w 0xe201ac15d00d1 0x124002801700da 0xc7c4968814802f 0xd60a180348093) (w 0x5e00b88f30079 0x140412881bb0215 0x6401c403d83e6 0x4c401d4039800a)) (q (w 0xe5446c870d0776 0x17c0e384f70ae6 0x1c3c01c82510462 0x400880170de6) (w 0x140f988250032 0x60a009c013013e 0x157c38d80178382 0x7cc27c88250e2e))))) (q (q (q (q (w 0x24c21c80488033 0xa540c189130746 0x9c41280a704a2 0x78c27c81f303be) (w 0x13e441280168073 0x6401c802503e6 0x7cc0f181df004e 0x106200bc01309f2)) (q (w 0x6c0e084610ac6 0x13e401e80168033 0x4a00bc0130032 0x5c49840138032) (w 0x3c200dc01303e6 0x7cc27c81490382 0xe415b80408073 0x7cc27c88250036))) (q (q (w 0x7cc0fb401b8026 0x13e422484a08073 0x94201cc03903e6 0x209401c804b020e) (w 0x6c49881f309f2 0x4e00b801303e6 0x5e0f683830491 0x106400dc55d0dad)) (q (w 0xee01f80170073 0x7cc0f180170215 0xec002803d8a02 0x77c01381828077) (w 0x7cc41285010216 0x944006824c804f 0x12fa013c1f3004e 0xf8c40a82dd0872)))) (q (q (q (w 0x5340c1805f0932 0x24b420582590046 0x12e418e802d0f4e 0x4c01d8027000a) (w 0x126402f80388047 0x1e9c205829304ae 0x27c25c831d005a 0x8c27f84f909fa)) (q (w 0x12e400240238026 0xd2c0e08030804f 0xd2c01dc0050063 0x2543ea403f8046) (w 0xc7401687cd0816 0x4c011803f005b 0x8c0e082308047 0x142ae8718807f))) (q (q (w 0x93400682308083 0x1c6c02081f304a2 0x8e0118013007e 0x16c429b80130f46) (w 0x4e00980230336 0x284011c0190009 0x284009403f8026 0x8a400d80568083)) (q (w 0x12601c80910037 0x704018802d0461 0xfc00980050092 0xf3401540138082) (w 0xb627c806a8057 0x17200dc22d0035 0x13e401e4031805e 0xfe0f782b6807b)))))) (q (q (q (q (q (w 0x1f22013c03b004d 0x7b401c403b8866 0x157433e40418492 0x11407e404b8cfe) (w 0x6c11c811f117a 0xbfc04288ad0072 0x9c00c832b033a 0x12c0e0800e8037)) (q (w 0x6c009801f00c2 0x3e002801900b6 0x42416f806300b1 0x4fc00280330036) (w 0x7c417f80270656 0x19a00cc19d049a 0x1adc3a784f30566 0x1d34424802a8037))) (q (q (w 0x5e400d855d0d6a 0x1c0c2ae87048037 0x1f42ae86b48057 0x27400d403381de) (w 0x11600e80268037 0xea00dc01b0055 0xb840458559011a 0x43c25d84bd02f2)) (q (w 0x126402281ed011e 0xcc151801b004e 0xe445681930056 0x124020821f001e) (w 0x6e009801f000a 0xde429580370e51 0xeec1d78409099e 0x13419d880a806f)))) (q (q (q (w 0x1f8c2e88055006e 0x16542cc85e11082 0x50c05d81810b26 0x10441ce801703be) (w 0x126408782fd0036 0x64c0198045011e 0x7b445681bb0056 0x154c01c80410092)) (q (w 0x7c0078027000a 0x173c044401b8026 0x81c03385a70776 0x1a8412f402b81de) (w 0x84c17e85930bc2 0x92c0c980318062 0xacc0ae802b043e 0x1afc15780ef031e))) (q (q (w 0xc5a015c15102f2 0xdf40158033845a 0x3c013801b0382 0xe200dc013003e) (w 0x4c0028031070e 0x6c02f801f001e 0xe4002400f804e 0x7c0bc82af0057)) (q (w 0xc600d805f02a2 0x1ec11c8043016d 0x47400280210072 0x3ac00e8047023e) (w 0x1afc018818f001e 0x5e400c801305c2 0x9c00d805f003e 0x14019802a800b))))) (q (q (q (q (w 0x16011801b00be 0x71c250400f8696 0x3c05082510f92 0x140f984f90856) (w 0xf442ca401981fe 0x50c1bc80bb0302 0x5c27b81df0002 0x71c0dd8193020e)) (q (w 0x284128824d0f92 0x13e40f9850105d6 0x1d2407f8553000a 0xb12000c0190abe) (w 0x6600284f903e6 0x13da000c00f0001 0x1ca43e48395038e 0x94405081f30e6a))) (q (q (w 0x3fc000800f000a 0x202000c55f0ace 0x2ac3cd808305be 0x1704153839f1262) (w 0x71c04984f70ae6 0x1cd43e487b5002e 0xbac128824d001e 0x1427c81f30a02)) (q (w 0x28402d855f0ace 0x607f80050002 0x17041cf80ab012d 0x1f2400b81c709ee) (w 0x944126800f004a 0xbac07f80010142 0x1427c81f30a02 0x1adc2af86b28003)))) (q (q (q (w 0x4007801900be 0x1405085c68003 0xfc1b58286801f 0x78400982e1015a) (w 0x6e00281f309f2 0x2ac44582df0a25 0x14041758081015e 0x13e404982a70f6a)) (q (w 0x640e384f7073e 0x1412881f3049a 0x71c25085c11262 0x7cc27c8019002e) (w 0x21a00bc00504a2 0x11ec423401d888a 0x12003c0070886 0xfc00c401f8b66))) (q (q (w 0x2840024021800a 0x4b400d80188047 0x8400284f90292 0x3c01a872e8037) (w 0x1bdc01781c1025a 0x13e400d80650022 0x64c00b8001000a 0x1427c8589003e)) (q (w 0x13e41728912801f 0x6e007800503e6 0x8600281f30145 0x840a583390f89) (w 0x13e400a80110036 0x5c000800503e6 0xa4003401b801e 0x2842ad82ad04a6))))))))) (q (q (q (w 0x13e40a482e3030e 0xb2003c00503e6 0x13e40fb81bd00e6 0x6c003800f03e6) (w 0x4d2010c00503c6 0x13e4007825d0352 0x51c002800703e6 0x2a003c01b0042)) (q (w 0x140417584a1038e 0x1427c81f304a2 0xf4002400b800e 0x18400e82988037) (w 0xb843ab8673077e 0x50c00281f309f2 0x1bdc01787310026 0x6c0a480150022))) (q (q (w 0x5c000800f0016 0x6241fc80a48027 0xc1f786ab005e 0x140417580070012) (w 0x1bdc00984f903e6 0x52400a80010022 0x5c00d800f0016 0x942000c023000a)) (w 0x1400f8019001a 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h45 h55 h57 h59 h61 h79 h80 h84 h86 h91 h95 h96 h97 h109 h111 h119 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1313607 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1464,Z2460,Z3787⟩,⟨Z389,Z1778,(R Z2749 u119 119),Z3918⟩,⟨Z694,Z2014,Z3071,Z4061⟩,⟨(R Z1154 u55 55),Z2229,Z3488,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z125 65),Z1507,(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u65 Z452 65),(R u98 Z1828 98),Z2787,Z3942⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2051,(R u127 Z3152 127),Z4118⟩,⟨Z1235,Z2262,Z3586,Z1235⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2644,Z3863⟩,⟨(R u79 Z539 79),Z1894,(R (R Z2907 u119 119) u128 128),Z3994⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2094,Z3220,Z4152⟩,⟨(R u82 Z1328 82),(R u45 Z2332 45),Z3644,(R u82 Z1328 82)⟩⟩,⟨⟨Z310,(R u98 Z1739 98),(R Z2696 u84 84),Z3886⟩,⟨Z590,Z1958,(R u57 Z2972 57),Z4025⟩,⟨Z1044,(R Z2191 u59 59),(R u63 Z3267 63),Z1044⟩,⟨(R (R u91 Z1392 91) u95 95),Z2374,Z3735,(R (R u91 Z1392 91) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1473 u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3799⟩,⟨(R u1 Z417 1),Z1791,Z2755,Z3924⟩,⟨Z717,Z2021,(R Z3093 u59 59),Z4091⟩,⟨(R Z1176 u95 95),Z2240,Z3496,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1527 96),(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨Z471,(R u98 Z1840 98),(R Z2805 u86 86),Z3950⟩,⟨Z792,Z2055,Z3177,Z4123⟩,⟨(R u91 Z1264 91),Z2271,Z3595,(R u91 Z1264 91)⟩⟩,⟨⟨(R u65 Z231 65),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2653,Z3874⟩,⟨(R u79 Z545 79),(R u34 Z1911 34),(R u57 Z2920 57),Z4004⟩,⟨(R u91 Z961 91),(R u98 Z2145 98),(R Z3225 u128 128),Z4157⟩,⟨(R u82 Z1334 82),(R u45 Z2337 45),Z3680,(R u82 Z1334 82)⟩⟩,⟨⟨Z333,Z1746,Z2706,Z3899⟩,⟨(R Z617 u80 80),(R Z1983 u55 55),Z3003,Z4029⟩,⟨Z1069,Z2204,Z3317,Z1069⟩,⟨Z1414,(R u63 Z2390 63),Z3756,Z1414⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1490,Z2488,Z3806⟩,⟨(R u65 Z434 65),(R Z1796 u97 97),Z2762,Z3931⟩,⟨(R Z721 u80 80),Z2031,Z3111,Z4107⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z3536,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1533,(R (R Z2616 u55 55) u59 59),Z3847⟩,⟨Z498,(R u45 Z1860 45),(R Z2881 u55 55),Z3956⟩,⟨(R u18 (R u1 Z838 1) 18),Z2063,(R Z3199 u61 61),Z4137⟩,⟨(R u18 Z1293 18),(R u45 Z2285 45),Z3620,(R u18 Z1293 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),Z2665,Z3878⟩,⟨(R u79 Z551 79),(R u98 Z1936 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4009⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),(R u63 Z3235 63),Z4163⟩,⟨(R u91 Z1376 91),Z2343,Z3686,(R u91 Z1376 91)⟩⟩,⟨⟨(R u79 Z341 79),Z1763,(R (R Z2726 u55 55) u61 61),Z3907⟩,⟨(R u45 Z637 45),Z1991,(R Z3015 u121 121),Z4051⟩,⟨(R Z1074 u86 86),(R Z2218 u111 111),Z3328,(R Z1074 u86 86)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z2435,Z3761,(R u96 (R u91 Z1426 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1496 u95 95),(R (R Z2539 u97 97) u121 121),Z3823⟩,⟨(R u65 Z446 65),(R u34 Z1811 34),Z2778,Z3935⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2042,(R Z3119 u128 128),Z4112⟩,⟨(R u96 Z1216 96),Z2257,Z3542,(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z206 1),(R u96 Z1542 96),Z2630,Z3859⟩,⟨(R Z510 u66 66),(R u45 Z1872 45),Z2898,Z3981⟩,⟨(R u82 (R u65 Z864 65) 82),(R u57 Z2074 57),Z3210,Z4144⟩,⟨(R u82 Z1316 82),(R (R u45 Z2302 45) u61 61),Z3637,(R u82 Z1316 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 (R Z1729 u2 2) 34),Z2678,Z3882⟩,⟨(R u91 (R u79 Z557 79) 91),(R u98 Z1943 98),(R u57 Z2966 57),Z4018⟩,⟨(R u18 Z985 18),(R u98 Z2161 98),(R u127 Z3253 127),(R u18 Z985 18)⟩,⟨(R u91 Z1387 91),Z2368,Z3721,(R u91 Z1387 91)⟩⟩,⟨⟨(R u79 Z346 79),Z1768,Z2743,Z3912⟩,⟨(R u79 Z656 79),(R (R Z2009 u111 111) u119 119),(R u127 (R u91 Z3051 91) 127),Z4057⟩,⟨Z1129,Z2223,Z3339,Z1129⟩,⟨(R u96 Z1433 96),Z2453,Z3773,(R u96 Z1433 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1469 u61 61),Z2461,Z3789⟩,⟨(R Z401 u80 80),Z1780,(R Z2750 u119 119),Z3920⟩,⟨Z703,Z2016,Z3085,Z4063⟩,⟨Z1158,Z2230,Z3491,Z1158⟩⟩,⟨⟨(R u65 Z126 65),Z1510,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨Z455,(R u98 Z1836 98),Z2793,Z3943⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2052,(R u127 Z3154 127),Z4119⟩,⟨(R u57 Z1242 57),Z2266,Z3589,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1643 96),(R Z2646 u119 119),Z3866⟩,⟨Z542,(R (R Z1900 u97 97) u109 109),(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨Z917,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3221,Z4153⟩,⟨(R u82 Z1329 82),(R u45 Z2333 45),Z3651,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1740 98),(R Z2697 u84 84),Z3895⟩,⟨(R Z612 u80 80),Z1959,Z2977,Z4026⟩,⟨Z1063,(R Z2193 u59 59),(R u63 Z3269 63),Z1063⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z2380 u109 109),Z3737,(R (R u91 Z1393 91) u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1479,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3800⟩,⟨(R u1 Z420 1),Z1792,Z2756,Z3926⟩,⟨(R Z718 u80 80),Z2025,(R Z3094 u59 59),Z4095⟩,⟨(R (R Z1177 u95 95) u119 119),Z2242,Z3505,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1529 96),Z2594,Z3835⟩,⟨Z472,Z1852,Z2859,Z3952⟩,⟨Z795,Z2057,Z3189,Z4134⟩,⟨(R u91 Z1273 91),Z2273,Z3596,(R u91 Z1273 91)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2654,Z3875⟩,⟨Z547,(R u34 Z1917 34),(R u57 Z2921 57),Z4005⟩,⟨(R u91 Z963 91),(R u98 Z2148 98),(R Z3226 u128 128),Z4158⟩,⟨Z1337,(R u45 Z2338 45),Z3682,Z1337⟩⟩,⟨⟨(R u79 Z334 79),Z1751,(R (R Z2721 u55 55) u61 61),Z3900⟩,⟨Z618,(R Z1984 u55 55),Z3004,Z4030⟩,⟨(R Z1070 u86 86),Z2205,Z3318,(R Z1070 u86 86)⟩,⟨(R (R Z1415 u27 27) u32 32),(R u63 (R u45 Z2394 45) 63),Z3758,(R (R Z1415 u27 27) u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1492,(R u57 Z2499 57),Z3813⟩,⟨(R u65 Z437 65),Z1799,Z2767,Z3932⟩,⟨Z722,Z2039,Z3112,Z4108⟩,⟨Z1182,Z2254,Z3538,Z1182⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1536,(R (R Z2619 u55 55) u59 59),Z3848⟩,⟨Z504,(R u45 Z1866 45),(R Z2883 u55 55),Z3957⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,(R Z3200 u61 61),Z4139⟩,⟨(R u18 Z1297 18),(R (R u45 Z2297 45) u61 61),Z3632,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),Z2670,Z3879⟩,⟨(R u91 Z554 91),(R u98 Z1937 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4010⟩,⟨(R u18 Z974 18),(R u98 Z2157 98),(R u63 Z3236 63),Z4164⟩,⟨(R u91 Z1377 91),Z2345,Z3716,(R u91 Z1377 91)⟩⟩,⟨⟨Z342,Z1764,Z2731,Z3909⟩,⟨(R u79 Z645 79),(R (R Z2005 u111 111) u119 119),(R Z3016 u121 121),Z4053⟩,⟨(R u18 Z1077 18),(R Z2219 u111 111),Z3333,(R u18 Z1077 18)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z2446,Z3762,(R u96 (R u91 Z1427 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1497 u95 95),(R u34 (R u18 Z2551 18) 34),Z3826⟩,⟨(R u65 Z447 65),(R u34 Z1813 34),Z2779,Z3936⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2043,(R Z3120 u128 128),Z4113⟩,⟨(R u96 Z1217 96),Z2258,Z3543,(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z207 1),Z1545,Z2636,Z3860⟩,⟨Z512,Z1875,Z2901,Z3982⟩,⟨(R u82 (R u65 Z866 65) 82),(R u57 (R u45 Z2076 45) 57),Z3211,Z4145⟩,⟨(R u82 Z1319 82),Z2329,Z3639,(R u82 Z1319 82)⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z2679,Z3883⟩,⟨(R u91 Z558 91),(R u98 Z1944 98),(R u57 Z2968 57),Z4020⟩,⟨Z1023,(R u98 Z2163 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z1023⟩,⟨(R (R u91 Z1388 91) u95 95),Z2369,Z3722,(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨Z349,Z1769,Z2744,Z3914⟩,⟨(R u79 Z658 79),(R (R Z2010 u111 111) u119 119),(R u127 Z3061 127),Z4058⟩,⟨Z1140,Z2224,Z3341,Z1140⟩,⟨(R u96 Z1439 96),Z2456,Z3774,(R u96 Z1439 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1470 u61 61),Z2472,Z3794⟩,⟨(R Z403 u80 80),Z1789,(R Z2752 u119 119),Z3921⟩,⟨Z707,Z2019,Z3086,Z4064⟩,⟨Z1161,Z2233,Z3493,Z1161⟩⟩,⟨⟨(R u65 Z127 65),Z1519,(R u98 (R u82 Z2583 82) 98),Z3831⟩,⟨Z459,(R u98 Z1837 98),(R Z2802 u86 86),Z3945⟩,⟨Z788,Z2053,(R u127 Z3165 127),Z4120⟩,⟨(R Z1256 u27 27),Z2267,Z3591,(R Z1256 u27 27)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2647,Z3868⟩,⟨(R u79 Z543 79),(R (R Z1903 u97 97) u109 109),(R (R Z2910 u119 119) u128 128),Z3996⟩,⟨(R Z938 u27 27),Z2117,Z3223,Z4154⟩,⟨(R u82 Z1331 82),(R u45 Z2335 45),Z3661,(R u82 Z1331 82)⟩⟩,⟨⟨Z330,(R u98 Z1742 98),(R Z2699 u84 84),Z3896⟩,⟨(R Z614 u80 80),(R Z1979 u55 55),Z2978,Z4027⟩,⟨Z1064,(R Z2195 u59 59),(R u63 Z3270 63),Z1064⟩,⟨Z1394,(R u63 (R u45 Z2385 45) 63),Z3738,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1480,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3801⟩,⟨(R u1 Z423 1),(R Z1794 u97 97),Z2757,Z3928⟩,⟨(R Z719 u80 80),Z2028,(R Z3096 u59 59),Z4103⟩,⟨(R (R Z1179 u95 95) u119 119),Z2250,Z3521,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z146,(R u96 Z1530 96),Z2597,Z3837⟩,⟨Z486,(R u45 Z1854 45),Z2871,Z3954⟩,⟨(R u18 (R u1 Z833 1) 18),Z2059,Z3194,Z4135⟩,⟨(R Z1286 u121 121),Z2275,Z3611,(R Z1286 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2655,Z3876⟩,⟨(R u91 Z548 91),(R u34 Z1922 34),(R u57 Z2922 57),Z4006⟩,⟨(R Z966 u84 84),(R u98 Z2151 98),(R Z3227 u128 128),Z4160⟩,⟨(R u91 Z1370 91),(R u45 Z2339 45),Z3683,(R u91 Z1370 91)⟩⟩,⟨⟨(R u79 Z335 79),Z1752,(R (R Z2722 u55 55) u61 61),Z3902⟩,⟨(R u45 Z625 45),Z1985,Z3007,Z4032⟩,⟨(R Z1071 u86 86),Z2211,Z3325,(R Z1071 u86 86)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R u63 (R u45 Z2396 45) 63),Z3759,(R u96 (R u91 Z1421 91) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1494 u95 95),Z2511,Z3816⟩,⟨(R u65 Z441 65),(R u34 Z1801 34),Z2768,Z3933⟩,⟨(R Z723 u80 80),Z2040,Z3117,Z4109⟩,⟨Z1192,Z2255,Z3539,Z1192⟩⟩,⟨⟨Z194,(R u96 Z1538 96),(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨(R Z507 u66 66),(R u45 Z1867 45),(R Z2884 u55 55),Z3959⟩,⟨(R u82 (R u65 Z859 65) 82),(R u45 Z2065 45),(R Z3201 u61 61),Z4140⟩,⟨(R u18 Z1299 18),(R (R u45 Z2299 45) u61 61),Z3633,(R u18 Z1299 18)⟩⟩,⟨⟨Z277,(R u34 (R u1 Z1669 1) 34),Z2671,Z3880⟩,⟨(R u91 (R u79 Z555 79) 91),(R u98 Z1938 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4014⟩,⟨(R u18 Z981 18),(R u98 Z2158 98),(R u63 Z3246 63),Z4167⟩,⟨(R u91 Z1381 91),Z2348,Z3718,(R u91 Z1381 91)⟩⟩,⟨⟨(R u79 Z343 79),Z1765,Z2732,Z3910⟩,⟨(R u79 Z646 79),(R Z2006 u111 111),(R u127 Z3049 127),Z4054⟩,⟨(R u18 Z1083 18),(R Z2221 u111 111),Z3335,(R u18 Z1083 18)⟩,⟨(R u91 Z1430 91),Z2448,Z3763,(R u91 Z1430 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1499 u95 95),(R u34 (R u18 Z2557 18) 34),Z3827⟩,⟨(R u65 Z449 65),(R u98 Z1826 98),Z2781,Z3938⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2045,(R Z3122 u128 128),Z4115⟩,⟨(R u96 Z1228 96),Z2259,Z3553,(R u96 Z1228 96)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1551 u86 86),(R Z2641 u119 119),Z3861⟩,⟨Z516,Z1881,Z2904,Z3985⟩,⟨(R u18 Z894 18),(R u45 Z2077 45),Z3212,Z4146⟩,⟨(R u82 Z1323 82),(R u45 Z2330 45),Z3641,(R u82 Z1323 82)⟩⟩,⟨⟨Z304,(R u98 Z1736 98),Z2681,Z3884⟩,⟨Z587,(R u98 Z1948 98),(R u57 Z2969 57),Z4022⟩,⟨Z1038,Z2166,(R u63 Z3265 63),Z1038⟩,⟨(R (R u91 Z1389 91) u95 95),Z2370,Z3724,(R (R u91 Z1389 91) u95 95)⟩⟩,⟨⟨Z382,Z1770,(R Z2747 u119 119),Z3916⟩,⟨(R Z669 u109 109),Z2011,(R u127 (R u91 Z3062 91) 127),Z4059⟩,⟨(R Z1151 u55 55),Z2226,Z3439,(R Z1151 u55 55)⟩,⟨Z1447,Z2458,Z3784,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1471 u61 61),(R (R Z2482 u111 111) u128 128),Z3795⟩,⟨(R Z405 u80 80),Z1790,Z2753,Z3922⟩,⟨Z716,Z2020,(R Z3092 u59 59),Z4081⟩,⟨Z1167,Z2235,Z3495,Z1167⟩⟩,⟨⟨(R u65 Z128 65),Z1520,(R u98 (R u82 Z2586 82) 98),Z3832⟩,⟨Z460,(R u98 Z1839 98),(R Z2804 u86 86),Z3949⟩,⟨Z790,Z2054,(R (R Z3175 u109 109) u121 121),Z4122⟩,⟨(R u91 Z1262 91),Z2268,Z3594,(R u91 Z1262 91)⟩⟩,⟨⟨(R u65 Z227 65),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2652,Z3873⟩,⟨(R u91 (R u79 Z544 79) 91),Z1905,(R Z2911 u128 128),Z4000⟩,⟨(R u91 Z960 91),(R u34 Z2125 34),(R Z3224 u128 128),Z4156⟩,⟨(R u82 Z1332 82),(R u45 Z2336 45),Z3670,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2700,Z3898⟩,⟨(R Z616 u80 80),(R Z1982 u55 55),Z2991,Z4028⟩,⟨Z1065,(R Z2196 u59 59),(R u63 Z3272 63),Z1065⟩,⟨Z1410,(R u63 Z2388 63),Z3739,Z1410⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1483,(R (R Z2487 u80 80) u128 128),Z3803⟩,⟨(R u1 Z426 1),(R Z1795 u97 97),Z2761,Z3929⟩,⟨(R Z720 u80 80),Z2029,Z3105,Z4105⟩,⟨(R (R Z1180 u95 95) u119 119),Z2252,Z3525,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z159,Z1532,(R (R Z2615 u55 55) u59 59),Z3840⟩,⟨Z492,Z1855,(R Z2880 u55 55),Z3955⟩,⟨(R u18 (R u1 Z836 1) 18),Z2060,(R Z3198 u61 61),Z4136⟩,⟨Z1288,(R u45 Z2281 45),Z3613,Z1288⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),Z2664,Z3877⟩,⟨(R u91 (R u79 Z550 79) 91),(R u98 Z1932 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4008⟩,⟨(R u18 Z971 18),(R u98 Z2152 98),(R Z3229 u128 128),Z4161⟩,⟨(R u91 Z1375 91),Z2341,Z3684,(R u91 Z1375 91)⟩⟩,⟨⟨(R u79 Z340 79),Z1754,(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨(R u45 Z628 45),Z1988,(R Z3013 u121 121),Z4033⟩,⟨(R Z1072 u86 86),(R Z2217 u111 111),Z3327,(R Z1072 u86 86)⟩,⟨(R u91 Z1424 91),(R u63 Z2399 63),Z3760,(R u91 Z1424 91)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1495 u95 95),(R (R Z2538 u97 97) u121 121),Z3817⟩,⟨(R u65 Z443 65),(R u34 Z1802 34),Z2776,Z3934⟩,⟨(R u79 Z761 79),Z2041,(R Z3118 u128 128),Z4110⟩,⟨Z1198,Z2256,Z3540,Z1198⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1539 96),Z2624,Z3858⟩,⟨(R Z509 u66 66),Z1868,Z2897,Z3960⟩,⟨(R u82 (R u65 Z862 65) 82),(R u57 (R u45 Z2070 45) 57),Z3208,Z4142⟩,⟨(R u18 Z1303 18),(R (R u45 Z2300 45) u61 61),Z3635,(R u18 Z1303 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u34 Z1719 34),Z2673,Z3881⟩,⟨(R u79 Z556 79),(R u98 Z1942 98),Z2965,Z4016⟩,⟨(R u18 Z983 18),(R u98 Z2160 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u18 Z983 18)⟩,⟨(R u91 Z1383 91),Z2367,Z3719,(R u91 Z1383 91)⟩⟩,⟨⟨(R u79 Z344 79),Z1766,Z2734,Z3911⟩,⟨(R u79 Z647 79),(R (R Z2008 u111 111) u119 119),(R u127 Z3050 127),Z4056⟩,⟨(R u18 Z1089 18),(R Z2222 u111 111),Z3337,(R u18 Z1089 18)⟩,⟨(R u96 Z1432 96),Z2450,Z3765,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1500,(R u34 (R u18 Z2560 18) 34),Z3828⟩,⟨(R u65 Z450 65),(R u98 Z1827 98),Z2782,Z3939⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2046,(R Z3123 u128 128),Z4117⟩,⟨(R (R Z1231 u84 84) u86 86),Z2261,Z3559,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),(R u63 Z1568 63),(R Z2642 u119 119),Z3862⟩,⟨Z521,Z1882,(R (R Z2906 u119 119) u128 128),Z3986⟩,⟨(R u18 (R Z900 u2 2) 18),(R u57 (R u45 Z2083 45) 57),Z3213,Z4150⟩,⟨(R u82 Z1325 82),(R u45 Z2331 45),Z3642,(R u82 Z1325 82)⟩⟩,⟨⟨Z307,(R u98 Z1737 98),Z2690,Z3885⟩,⟨Z588,(R u98 Z1949 98),(R u57 Z2971 57),Z4023⟩,⟨Z1043,Z2170,(R u63 Z3266 63),Z1043⟩,⟨(R (R u91 Z1390 91) u95 95),Z2371,Z3733,(R (R u91 Z1390 91) u95 95)⟩⟩,⟨⟨Z385,Z1777,(R Z2748 u119 119),Z3917⟩,⟨Z671,Z2013,(R u127 (R u91 Z3063 91) 127),Z4060⟩,⟨(R Z1153 u55 55),Z2228,Z3458,(R Z1153 u55 55)⟩,⟨Z1453,Z2459,Z3786,Z1453⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
