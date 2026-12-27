import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2500260 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 1777753) (lf 3522863)) (node (lf 113809185431691) (lf 68723570860085) (lf 1859683) (lf 3506539)) (node (lf 10805780631) (lf 15638143177) (lf 139104396091627) (lf 126454038577176)) (node (lf 827445) (lf 62127843418129) (lf 14020102025498824769596) (lf 14362001475))) (node (node (lf 13355786375) (lf 3691421747) (lf 136903762043081) (lf 3178821)) (node (lf 7674638256168252850312) (lf 1450145) (lf 128108608643239) (lf 3178869)) (node (lf 221195) (lf 113263389532298) (lf 13577380161131920359472) (lf 131951865233436)) (node (lf 127005875298439) (lf 5839167571) (lf 8658067553) (lf 14362124374))) (node (node (lf 2885804043) (lf 30239992635415) (lf 190221686226970) (lf 3211601)) (node (lf 14161207443) (lf 56630151028807) (lf 108807751456828358694338600) (lf 3383707)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 203416228479026) (lf 11677491246)) (node (lf 12550791339) (lf 6241820693) (lf 3547567) (lf 16912449637))) (node (node (lf 9731940491) (lf 33539064422427) (lf 139103053717661) (lf 3440993)) (node (lf 5838659603) (lf 1035941177416278150) (lf 130307900334283) (lf 9664503824)) (node (lf 2214797329) (lf 999913480378728646) (lf 13872528070710125199448) (lf 126456051843126)) (node (lf 1941693) (lf 1540279456911474758) (lf 3473695) (lf 1941693)))) (node (node (node (lf 9799024774) (lf 1450159) (lf 66526963769431) (lf 3473719)) (node (lf 113811198697607) (lf 1548475) (lf 1917155) (lf 3342701)) (node (lf 10805780617) (lf 1663051) (lf 16980484331) (lf 138548666662936)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 139105067180253) (lf 16107044931))) (node (node (lf 11208417415) (lf 3959873587) (lf 136903761928345) (lf 3293509)) (node (lf 3422724115) (lf 680003) (lf 127558852591782) (lf 3252619)) (node (lf 102814874558611) (lf 6241755211) (lf 132506789224625) (lf 12214255651)) (node (lf 1035927981531652230) (lf 5839151123) (lf 3162371) (lf 136353804124246))) (node (node (lf 5033517067) (lf 1396146124410372118) (lf 6510321741) (lf 3424599)) (node (lf 1220629) (lf 56630151012359) (lf 136904835915977) (lf 3506559)) (node (lf 2214813719) (lf 1695823) (lf 8121131061) (lf 11677769774)) (node (lf 15772115115) (lf 16443416787) (lf 3178773) (lf 138553901154406))) (node (node (lf 1171471) (lf 1414163272302936090) (lf 138553297830044) (lf 3539297)) (node (lf 84023517546404981246148614) (lf 7047028807) (lf 1126029664987136202) (lf 136349106503696)) (node (lf 53328528744465) (lf 999912930287337614) (lf 136905641238745) (lf 138550679928886)) (node (lf 26941189349391) (lf 122610110882003) (lf 3309861) (lf 26941189349391)))) (node (node (node (lf 1543626759) (lf 16174686383) (lf 53332287332377) (lf 3391803)) (node (lf 1187857) (lf 16980091067) (lf 958565) (lf 3457393)) (node (lf 1946378259) (lf 7181295691) (lf 16980484301) (lf 102265050841116)) (node (lf 56628003266567) (lf 114912858284177) (lf 1139548161054572732) (lf 13825212494))) (node (node (lf 110511187370119) (lf 102816619585683) (lf 1117012018962432152) (lf 3342663)) (node (lf 3422773267) (lf 827469) (lf 62129454243913) (lf 3506553)) (node (lf 102265051635850) (lf 7315628109) (lf 132506722107568) (lf 786467)) (node (lf 1400875) (lf 14363025554) (lf 3260675) (lf 15704342624))) (node (node (lf 10403045515) (lf 100617260679318) (lf 8389369933) (lf 3391835)) (node (lf 116558434312338) (lf 118211393167559) (lf 136355080093896) (lf 9663963152)) (node (lf 157232310468630) (lf 1504246261309063182) (lf 68727597867061) (lf 136351119769646)) (node (lf 1450155) (lf 14564368533) (lf 3375385) (lf 136355548954736))) (node (node (lf 5301739535) (lf 138001260044443) (lf 53332555800609) (lf 3424615)) (node (lf 118209782145171) (lf 7047159881) (lf 1126029114627145898) (lf 95667712540696)) (node (lf 10805780625) (lf 53331750412361) (lf 136905574121688) (lf 12483035194)) (node (lf 1360113478899417102) (lf 119311441649815) (lf 3309863) (lf 1360113478899417102)))) (node (node (node (lf 4764917767) (lf 16174686353) (lf 66526963769369) (lf 3178813)) (node (lf 6493974569610265067656) (lf 16980091037) (lf 1612345848116297766) (lf 3391859)) (node (lf 3959660571) (lf 99740291179273090748661770) (lf 62129454063665) (lf 10469769244)) (node (lf 88859811120682653817520134) (lf 1080978823360118984) (lf 2056415) (lf 131955220676686))) (node (node (lf 109961364447366) (lf 4094074931) (lf 6241738779) (lf 3408207)) (node (lf 12013707411) (lf 1745101) (lf 57731273269289) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 15906480331) (lf 6644457523) (lf 16643981347)) (node (lf 58827831861259) (lf 7852433491) (lf 3416479) (lf 15435874405))) (node (node (lf 13624369291) (lf 2039961) (lf 68725987057741) (lf 3539291)) (node (lf 3691192343) (lf 118211393151111) (lf 1630362445917470794) (lf 9664225296)) (node (lf 1318945) (lf 114912858267791) (lf 16645005524) (lf 113261912113206)) (node (lf 1548465) (lf 9003002018649834406036) (lf 3522845) (lf 1548465))) (node (node (lf 3154239495) (lf 1126003273486385306) (lf 12986944727638820388896) (lf 3309929)) (node (lf 1253401) (lf 15638012103) (lf 68726792478797) (lf 113259898847256)) (node (lf 417827) (lf 53331750412305) (lf 138555311341754) (lf 131953878499386)) (node (lf 96218744414351) (lf 999917878962176150) (lf 3359023) (lf 96218744414351))))) (node (node (node (node (lf 1138823) (lf 1450033) (lf 53332287348821) (lf 3277107)) (node (lf 113809185431687) (lf 68723570860061) (lf 7181492323) (lf 3178861)) (node (lf 14563877015) (lf 14564270217) (lf 132507057873101) (lf 128653061865496)) (node (lf 1315106070263562274) (lf 62128917192777) (lf 14020102025498287898684) (lf 786499))) (node (node (lf 10134610055) (lf 3959857203) (lf 119311441666201) (lf 3195205)) (node (lf 7674638256168252833928) (lf 12617908384) (lf 128108608413863) (lf 3277173)) (node (lf 483355) (lf 128656552321162) (lf 132507057856721) (lf 136349911810076)) (node (lf 100067236438150) (lf 696403) (lf 8658034801) (lf 126458199326806))) (node (node (lf 5033287691) (lf 170427993702438) (lf 190221015138330) (lf 3244369)) (node (lf 12013756563) (lf 56630687899719) (lf 108807751488355205353373736) (lf 3408255)) (node (lf 8117414157133615939724) (lf 14832738445) (lf 2007157) (lf 113261375242286)) (node (lf 11745452171) (lf 7852433429) (lf 3383707) (lf 128658296356966))) (node (node (lf 10537246859) (lf 32439015923739) (lf 139103053652125) (lf 3473761)) (node (lf 3691175943) (lf 1646665) (lf 138004481728715) (lf 126453501706256)) (node (lf 6509830169) (lf 936862535504150670) (lf 1693423836756607080) (lf 128655075131446)) (node (lf 1941645) (lf 1540279456911474710) (lf 3490079) (lf 1941645)))) (node (node (node (lf 1105927) (lf 11879702673) (lf 53332287348761) (lf 3506487)) (node (lf 783705509597364358) (lf 12685107357) (lf 827491) (lf 3285391)) (node (lf 14563942553) (lf 5302231115) (lf 139104396091597) (lf 10469269532)) (node (lf 56628540153895) (lf 132505178595533) (lf 139105067180221) (lf 16643981379))) (node (node (lf 13355901063) (lf 3691405331) (lf 1117012018962530504) (lf 3342661)) (node (lf 1812127763) (lf 811075) (lf 127008761233574) (lf 3375481)) (node (lf 102814874558603) (lf 7315497035) (lf 132506990739664) (lf 12482723875)) (node (lf 3288670247) (lf 679955) (lf 3187075) (lf 138552827412566))) (node (node (lf 9597722763) (lf 12282388647) (lf 8389402717) (lf 3490135)) (node (lf 10182981059645553156114) (lf 98530627489893313900199942) (lf 136905372803273) (lf 3539327)) (node (lf 2214813711) (lf 44535523139655) (lf 8389566549) (lf 126455514972206)) (node (lf 15771984011) (lf 14295916693) (lf 3277077) (lf 131957099724906))) (node (node (lf 1140973579) (lf 1414162721943142426) (lf 14967038159) (lf 3162467)) (node (lf 118207768879251) (lf 5973352521) (lf 1126029664987136170) (lf 138548129792016)) (node (lf 88521223381137) (lf 1712209) (lf 16712114409) (lf 12482797626)) (node (lf 26941189316623) (lf 119311441748167) (lf 3326245) (lf 26941189316623)))) (node (node (node (lf 2617368583) (lf 132503030849681) (lf 66526426865689) (lf 3473723)) (node (lf 114909770817679) (lf 139100906021021) (lf 1892455) (lf 3482023)) (node (lf 1946378251) (lf 5302214667) (lf 1974385) (lf 10469531676)) (node (lf 56628540137479) (lf 132505178595473) (lf 1139548160517701820) (lf 13825253454))) (node (node (lf 110511187435657) (lf 12483739827) (lf 1117012018828214424) (lf 3162443)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 62129454243881) (lf 3539321)) (node (lf 102264984453258) (lf 7315496973) (lf 1085497268139327664) (lf 15435874339)) (node (lf 32438747488267) (lf 1744981) (lf 3293443) (lf 16107044960))) (node (node (lf 11476787339) (lf 1499289) (lf 8389369885) (lf 3440987)) (node (lf 1237015) (lf 127007486189767) (lf 136355549880520) (lf 95667175669776)) (node (lf 157232310468622) (lf 1504246261309030414) (lf 112434676557187076642734132) (lf 138550143057966)) (node (lf 1548459) (lf 16443482325) (lf 3424537) (lf 138554572243056))) (node (node (lf 43433863553039) (lf 846779546229620890) (lf 70925010313297) (lf 3457383)) (node (lf 118209782145159) (lf 7047028745) (lf 1941613) (lf 100065759117336)) (node (lf 88521156264080) (lf 62127843434569) (lf 16980599019) (lf 12483076154)) (node (lf 1360113478899384334) (lf 118211661586583) (lf 3244331) (lf 1360113478899384334)))) (node (node (node (lf 4765048839) (lf 16174686353) (lf 66526426767385) (lf 3309885)) (node (lf 7674566190327676371080) (lf 16980091037) (lf 1612345848116068390) (lf 3424627)) (node (lf 3959644179) (lf 129206509478091) (lf 13577380161132188991568) (lf 10469810204)) (node (lf 100617059360903) (lf 941365585509941392) (lf 2048222) (lf 136353267253326))) (node (node (lf 1138699) (lf 7852171315) (lf 5570650139) (lf 3457359)) (node (lf 14161191059) (lf 14228750536) (lf 66528037642313) (lf 3391869)) (node (lf 121506840682651) (lf 14832771277) (lf 203417436569682) (lf 16912449571)) (node (lf 10994520702000933650442) (lf 6241853525) (lf 3449251) (lf 15704342629))) (node (node (lf 13624500363) (lf 16644489368) (lf 53332555702301) (lf 3318163)) (node (lf 5838675991) (lf 127007486173319) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 2214830105) (lf 122609573945487) (lf 16913440980) (lf 117659958689846)) (node (lf 1450125) (lf 1761367) (lf 3359007) (lf 1450125))) (node (node (lf 5301723143) (lf 1126002723126591642) (lf 12987084341976316444704) (lf 3342697)) (node (lf 10330573015638421454868) (lf 13490512009) (lf 68727060930637) (lf 117657945423896)) (node (lf 811043) (lf 62127843434513) (lf 2072701) (lf 136351925076026)) (node (lf 96768768688294) (lf 972895731106496662) (lf 3408175) (lf 96768768688294))))) (node (node (node (node (lf 1204359) (lf 62125695688745) (lf 66526426882133) (lf 3408183)) (node (lf 113811198713999) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3244397)) (node (lf 119307280490633) (lf 15638012041) (lf 16175177963) (lf 131951596797976)) (node (lf 1368103) (lf 53331750363153) (lf 139105067245805) (lf 15435874371))) (node (node (lf 11208351879) (lf 3557187603) (lf 136903762043033) (lf 3227973)) (node (lf 1204243) (lf 581699) (lf 127558852821190) (lf 3309941)) (node (lf 3959644179) (lf 1679437) (lf 132507057856689) (lf 138548935098396)) (node (lf 126455515504774) (lf 5704933395) (lf 8658034785) (lf 128657222615126))) (node (node (lf 2885902347) (lf 170427993702422) (lf 1810525) (lf 3359063)) (node (lf 14161240211) (lf 56630687948871) (lf 136905372803303) (lf 3441023)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 8389599349) (lf 117659421818926)) (node (lf 15772016811) (lf 14564368595) (lf 3244301) (lf 131956831289446))) (node (node (lf 112710479126669) (lf 1414163272303001642) (lf 121510263619740) (lf 3490145)) (node (lf 5838659591) (lf 5436416071) (lf 138004481728683) (lf 128652524994576)) (node (lf 6509830161) (lf 999913480378728590) (lf 1693423836756607064) (lf 131953610063926)) (node (lf 1062952877965000844) (lf 1540279456911376406) (lf 3522847) (lf 1062952877965000844)))) (node (node (node (lf 1006706695) (lf 16174686383) (lf 66526426882073) (lf 3522871)) (node (lf 927820697673220230) (lf 16980091067) (lf 860261) (lf 3375473)) (node (lf 7969714099905612644488) (lf 58829174317131) (lf 16980517101) (lf 95667980976156)) (node (lf 30239724199943) (lf 114912858316945) (lf 1139548161054703836) (lf 16912449603))) (node (node (lf 13356032135) (lf 3959840787) (lf 977398781112287384) (lf 3162439)) (node (lf 3422740499) (lf 630857) (lf 1908841) (lf 3424633)) (node (lf 85772310036618) (lf 6241787981) (lf 132506990739632) (lf 13825064995)) (node (lf 7046766631) (lf 118211795902611) (lf 3195139) (lf 827488))) (node (node (lf 10403029131) (lf 12282388631) (lf 6510321693) (lf 3539287)) (node (lf 86321931657363) (lf 98531217785703672605851654) (lf 136355549880550) (lf 83572547584016)) (node (lf 2214780943) (lf 43435743043599) (lf 8389566517) (lf 128654538260526)) (node (lf 102816082649227) (lf 14832836821) (lf 3293461) (lf 136355146301546))) (node (node (lf 1140973575) (lf 138001394393267) (lf 14967029966) (lf 3309923)) (node (lf 118207768879239) (lf 7047094345) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 10805813401) (lf 53331750412365) (lf 16712114393) (lf 113262180548666)) (node (lf 25841409253391) (lf 119311441748119) (lf 3162407) (lf 25841409253391)))) (node (node (node (lf 4764852231) (lf 1450129) (lf 66526963769417) (lf 3506491)) (node (lf 114910844559501) (lf 1548445) (lf 57731273482279) (lf 3506545)) (node (lf 3959660571) (lf 58829174300683) (lf 62129722695761) (lf 113260167282716)) (node (lf 88858040197222780681601030) (lf 132505178579089) (lf 1139544861982818492) (lf 126457662455886))) (node (node (lf 83572548509830) (lf 12215279762) (lf 6241804363) (lf 3342667)) (node (lf 5570453523) (lf 1679561) (lf 66527500755017) (lf 3187075)) (node (lf 1286173) (lf 14027432139) (lf 7852548179) (lf 15704342563)) (node (lf 58827831894059) (lf 5973385299) (lf 3326211) (lf 16643981408))) (node (node (lf 13624270987) (lf 2039991) (lf 68725987057749) (lf 3473755)) (node (lf 1677910035) (lf 127008023060679) (lf 1925227) (lf 100065222246416)) (node (lf 157232310435854) (lf 1504245711217672206) (lf 139104933028053) (lf 102266795671606)) (node (lf 1400973) (lf 14832803989) (lf 3490073) (lf 138555109113976))) (node (node (lf 3154239499) (lf 1126003273486450858) (lf 53332287299617) (lf 3178857)) (node (lf 819738705199775878) (lf 14027399367) (lf 68727060930667) (lf 102264782405656)) (node (lf 319523) (lf 44535523123217) (lf 16980598971) (lf 126456320278586)) (node (lf 1360112928808026126) (lf 999917878962176198) (lf 3309867) (lf 1360112928808026126)))) (node (node (node (lf 9597689991) (lf 1466419) (lf 136903762043093) (lf 3350935)) (node (lf 7674638247921714299016) (lf 1548465) (lf 1612345298024710182) (lf 3506547)) (node (lf 221203) (lf 113813212455051) (lf 13577380161132188991536) (lf 126454307012636)) (node (lf 127005875364007) (lf 1080978823225868432) (lf 8658067577) (lf 138552290541646))) (node (node (lf 2885787659) (lf 7852236853) (lf 190221686292554) (lf 3490127)) (node (lf 10403111059) (lf 1630279) (lf 66528037642281) (lf 3416479)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 203417436569650) (lf 100067235512366)) (node (lf 10994736874783047434250) (lf 7852466261) (lf 3482023) (lf 16107044965))) (node (node (lf 1207006482650996746) (lf 1531963) (lf 68725987057693) (lf 3375457)) (node (lf 47832447000599) (lf 127008023044231) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 2214830097) (lf 113813078204559) (lf 2039929) (lf 12214599734)) (node (lf 1941681) (lf 48934106587159) (lf 3408159) (lf 1941681))) (node (node (lf 5301985295) (lf 1548349) (lf 12987084341976316379168) (lf 3391851)) (node (lf 10330573015638421454856) (lf 14564335817) (lf 13429734148749317144652) (lf 10201333784)) (node (lf 434217) (lf 62128917192781) (lf 14020102025498824900700) (lf 138550948364346)) (node (lf 96768768688270) (lf 999917878962077846) (lf 3440943) (lf 96768768688270))))) (node (node (node (node (lf 1204363) (lf 62125695688721) (lf 53332287348809) (lf 3424567)) (node (lf 113811198697611) (lf 1423205656064065564) (lf 1884387) (lf 3309933)) (node (lf 14563877013) (lf 8560262142083443769480) (lf 139104127639757) (lf 136349643374616)) (node (lf 30239724216359) (lf 62128917192721) (lf 139105067245789) (lf 15704342595))) (node (node (lf 13355835527) (lf 32439284424723) (lf 136903762026649) (lf 3260741)) (node (lf 1812111379) (lf 614467) (lf 127558852821158) (lf 3342709)) (node (lf 3959644171) (lf 5436448843) (lf 132507057660081) (lf 11677319203)) (node (lf 126456052375686) (lf 712787) (lf 8657969249) (lf 131955757547606))) (node (node (lf 5033385995) (lf 170427993604118) (lf 6510321749) (lf 3408215)) (node (lf 14161436819) (lf 47834057990151) (lf 132506789404873) (lf 3473791)) (node (lf 8117414157133615890572) (lf 8707854109071898132620) (lf 8121131093) (lf 11677728814)) (node (lf 12550758539) (lf 14832804051) (lf 3244303) (lf 136354877866086))) (node (node (lf 13758603405) (lf 1414163272303001626) (lf 138553297895580) (lf 3514795)) (node (lf 5838921751) (lf 5973286983) (lf 138004481532075) (lf 131951059927056)) (node (lf 53328528777241) (lf 999913480378695822) (lf 1693423836756508760) (lf 136351656640566)) (node (lf 1433647) (lf 1540278906820018198) (lf 3178789) (lf 1433647)))) (node (node (node (lf 2617319431) (lf 11879702673) (lf 66526963769429) (lf 3359035)) (node (lf 927837190347636870) (lf 12685107357) (lf 893029) (lf 3408241)) (node (lf 1269787) (lf 7181279307) (lf 16175177933) (lf 100066027552796)) (node (lf 56628540203047) (lf 132505178595529) (lf 1139548161054703804) (lf 117661569302606))) (node (node (lf 22541666230281) (lf 92484965266054652776169490) (lf 1117012018962530456) (lf 3211591)) (node (lf 5570224147) (lf 827465) (lf 66528037642343) (lf 3449251)) (node (lf 102265051635858) (lf 7315529805) (lf 132506990543024) (lf 14362001443)) (node (lf 7046832169) (lf 14228807826) (lf 3227907) (lf 15435874400))) (node (node (lf 13624254603) (lf 12282290327) (lf 8389369941) (lf 3359067)) (node (lf 117108525703317) (lf 98531217821732469624815622) (lf 131957033582792) (lf 85771570872336)) (node (lf 1812127759) (lf 1504246261309063238) (lf 68727597867093) (lf 131953073193006)) (node (lf 129205167055019) (lf 16443449557) (lf 3211543) (lf 138554169589866))) (node (node (lf 3154255887) (lf 138001260109995) (lf 53332555800657) (lf 3342691)) (node (lf 118209782161559) (lf 5436416009) (lf 1126029664986939562) (lf 10200834072)) (node (lf 10805813393) (lf 62127843434573) (lf 16712016089) (lf 117660227125306)) (node (lf 1360113478899417126) (lf 122610110881991) (lf 3211559) (lf 1360113478899417126)))) (node (node (node (lf 2617434119) (lf 1974449) (lf 53332287234073) (lf 3522875)) (node (lf 114910844690577) (lf 2072765) (lf 1612345848116297798) (lf 3539313)) (node (lf 237595) (lf 7181262859) (lf 62129722695729) (lf 117658213859356)) (node (lf 88859811084653856798556166) (lf 132505178546321) (lf 3129472) (lf 128656685744206))) (node (node (lf 109960827576454) (lf 12483715218) (lf 6241804315) (lf 3359055)) (node (lf 10403094675) (lf 1745097) (lf 66527500754985) (lf 3219847)) (node (lf 51131384569883) (lf 14832738507) (lf 7852417075) (lf 16107044899)) (node (lf 58827026554891) (lf 6241820755) (lf 3350935) (lf 16912449632))) (node (node (lf 11476885643) (lf 16711606425) (lf 53332555767837) (lf 3490139)) (node (lf 1677910023) (lf 127008023109831) (lf 59930565173323) (lf 102264245534736)) (node (lf 157231907782670) (lf 122609573945547) (lf 16913465589) (lf 12214362166)) (node (lf 1941675) (lf 16443416725) (lf 3522841) (lf 1941675))) (node (node (lf 5301723147) (lf 1126003273486450842) (lf 12987084341976316444752) (lf 3211625)) (node (lf 963870385950048390) (lf 14564270279) (lf 62129722712141) (lf 10201096216)) (node (lf 352291) (lf 62128917192783) (lf 16846250171) (lf 128655343566906)) (node (lf 97318524477583) (lf 8191327264458147414166) (lf 3326251) (lf 97318524477583)))) (node (node (node (lf 11208302727) (lf 32439284441139) (lf 119311441764505) (lf 3547567)) (node (lf 7674638256168252850316) (lf 1548449) (lf 128108608643271) (lf 3539315)) (node (lf 3959644171) (lf 129206509461643) (lf 13577380161132188794928) (lf 128653330300956)) (node (lf 127005338427527) (lf 1728595) (lf 8658067569) (lf 14362083414))) (node (node (lf 1812062219) (lf 1499191) (lf 190221686292506) (lf 3539279)) (node (lf 12013723795) (lf 47834058006599) (lf 108807456308923179341512744) (lf 3359103)) (node (lf 8117288054694580748428) (lf 14027432077) (lf 203417436438578) (lf 102266258800686)) (node (lf 10994736881380117200906) (lf 7852499029) (lf 3514795) (lf 16643981413))) (node (node (lf 86321394720907) (lf 33539064487963) (lf 68725718491165) (lf 3408225)) (node (lf 3691175955) (lf 963883583378350214) (lf 1630361895557480490) (lf 9664462864)) (node (lf 6509830173) (lf 122609439662223) (lf 66528306077785) (lf 12214640694)) (node (lf 1548429) (lf 48934106488855) (lf 3440927) (lf 1548429))) (node (node (lf 81605370723237347941498886) (lf 33539064504349) (lf 12987084341976047943712) (lf 3457387)) (node (lf 10268893333) (lf 15638077641) (lf 13429788193594314358860) (lf 10201374744)) (node (lf 827433) (lf 53331750395921) (lf 14020102025498824900668) (lf 13825065027)) (node (lf 96768768655502) (lf 999917328870719638) (lf 3457327) (lf 96768768655502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5e36f82070e8d 0xaea3ecc377069d 0xbd41b247db85fa 0x1b042ed47dd86d2) (w 0x17f635785fc8bb7 0x1f7e3d784af0f69 0x12bc3f0c4190e01 0x1ecc20c87048fc7)) (q (w 0x48c0a847e58fa2 0x1fa6029808a8fcf 0x1eba3f5c38d06c9 0x9da3f0c7c70fc2) (w 0x1abc35647ed821e 0x1fc609187708fdf 0xaea3f9c2fd0865 0x1b042fc47f58846))) (q (q (w 0x1fde35786608bf3 0x1fe623f86ad8d5a 0x19723fdc4af0ac1 0x1ffe0aa87fd8bb6) (w 0x170e2e186bf0b2d 0x1afa400c6c10cb9 0x201632e88038d82 0x202623f88078b2e)) (q (w 0x1b8a307c6c10c1d 0x19ca405c7c5070e 0x203e24e880d8b7a 0x165c401c8030d55) (w 0x204e01183669023 0xd9c40ac3350fb5 0x1afc360868c902f 0x206e2cb85211033)))) (q (q (q (w 0xe461c683910575 0x1a3240ec5c10bc9 0x113439045f98bf2 0x20863648596903f) (w 0x208e2cb85c10d95 0x1a4c2f045e58bca 0x39c3f348258bfe 0x20a60918152904f)) (q (w 0x7c240bc81706d1 0x128c268482b836a 0x12f428e482d85f2 0xbf41fe482f840a) (w 0xe2c15d483185ea 0x1fb2419c2f505c2 0x3640aa47ed84fa 0x75c2c7483582c6))) (q (q (w 0x1404295483783a6 0x20561e288149073 0x20ee14c828b0ef9 0x18ea41ec6670cc9) (w 0x20fe363863b8d26 0x181a31ec6670c79 0x1ff423e45bb8b76 0x193e360864e9083)) (q (w 0x16fc30a48438cba 0x184635e8610908b 0x211432b48478bba 0x212632786b8908b) (w 0x17ac15985b70c55 0x213616b83609097 0x1832362c6c50b2d 0x77415148239046))))) (q (q (q (q (w 0x214614b8593109f 0x7ea3fac41f0fe9 0x16f42ff4853833a 0x4c4003812e90ab) (w 0x91c2df860a825f 0x1abc32441318bc6 0xf9442cc5df10af 0x1916360864490b7)) (q (w 0x1a5a42ec5bb0bbd 0x1b1a34bc5210b82 0x165c2ff885f8d26 0x1802431c1f310c3) (w 0x82415148658b82 0x942434c29710cf 0x10243b3486b833a 0x1972436c75d0eb6))) (q (q (w 0x1af435d486f8c8a 0x16fe2df85e290e3 0xaca439c2890ea9 0x16dc2f548758c42) (w 0x1a6429f45b78306 0x15d42cd45b98b72 0x21de14682768bd7 0x21e613b805704e9)) (q (w 0x21ee146857504f1 0x181243ec1cf03f5 0x8a4133487f8c22 0x18de36086369103) (w 0x1af432848838cba 0x221e1688366910b 0x1782444c3a7087d 0x16743da488b8c76)))) (q (q (q (w 0x169c3da488d8b42 0x16943b3488f8b46 0x21a43a348918eba 0x17f430348938f6e) (w 0x181e10b82a28bfb 0x17840aa4895852e 0x22a2ffc5ff0b7a 0x225e1b3836100aa)) (q (w 0x7ea44cc85b02a9 0x126a44dc52f03ae 0x120c3d8489d895e 0x228608b8718913f) (w 0x228e3d785a50f8d 0x229604381cd03f9 0x14aa453c5ff03e5 0x20ce15d88330a1e))) (q (q (w 0x14bc29682ff09a1 0x1b2633386c89153 0x17940aa45e38bc6 0x1ecc2d287d09157) (w 0x16f434848ad911e 0x1d1420487508d23 0x1c6422987b6915f 0xe3c26383069163)) (q (w 0x74c0f084ee9167 0xadc15c839c916b 0x22e616d8366916f 0x22ee14181b504d1) (w 0xc8a34dc6af0d35 0x13cc29648bd866a 0x230616c8366917f 0x1812461c5450b01)))))) (q (q (q (q (q (w 0x87413a48c58d7a 0x23263558566918f 0x16a22fec5fd03e9 0x42f388cb8d6a) (w 0x233e0db88cd8306 0x1592468c4ad0ac5 0x10642b248d38a8e 0x1a6635e869891ab)) (q (w 0x16a62d585a90001 0xd9a2d5c8710d1d 0x151429f468f8056 0x17ee35e85fa91af) (w 0x1d4246cc2290489 0xaea46dc77b036a 0x170430b48dd871e 0x185e0c7849c8b83))) (q (q (w 0x15f246fc60f0d71 0x16f430448e188ba 0x238e02c84f08b7b 0xbfc1cd48e580ae) (w 0x159a473c52d0a5e 0x140427546ad8d5a 0x23ae0d8820091d3 0x23b62a1827d0b21)) (q (w 0x163243fc87f0485 0x8a42a048ef8a02 0x23ce1e7855891e3 0xfde3fa80eb07ed) (w 0x164247ac06f0dbd 0x1f2a47bc4450a86 0x1a4c33f48f9895e 0x74c0ec81fc8cff)))) (q (q (q (w 0x16f62de86728d27 0x181447dc6bd0cf9 0x23fe2e0826491fb 0x19f22fcc5f903e1) (w 0x13cc29545fb8bf6 0x24061e985928cfb 0x1e72319c6b50c65 0xa342c849038a8a)) (q (w 0x241e27a8582920b 0x19c2484c4f50a3d 0xb5c1b446718d5e 0xa401683fe9217) (w 0x243e1e682ba921b 0x20c619d883107f2 0xff2488c2d106c1 0x13442954815902a))) (q (q (w 0x245616c83fe9227 0x942462c8c50ca1 0xf1c15d4917843a 0x246e2ad85709233) (w 0x91a48ec40d0ac9 0xeba48fc49b0b7a 0x133c2b84921878e 0x180634b8600899f)) (q (w 0x188234bc1a504a1 0x188615980011196 0x232e10f82271199 0x18c491c2950279) (w 0x249e06283ae924b 0xff4494c3c5075d 0x60a496c3ff1257 0xf3c2c6484b9096))))) (q (q (q (q (w 0x24be08c8716879f 0x119e23382b908d1 0x1a52234c38708fd 0x1bc36a49318cce) (w 0x11ea49ac73d1267 0x24e60a889378ffa 0x177249dc0db02a1 0x200c2b2493d8d7a)) (q (w 0x200e2a285658b2e 0x1b0a49fc80708f5 0x165c21e8941910a 0x25162d0844b1287) (w 0x912017c02f01f9 0xe9c114843f118a 0xc2c1898620918b 0x252642e8154928f))) (q (q (w 0x98c2a0494b848a 0xfc41ec494d89be 0x13d426c494f87e6 0x8417d803892a3) (w 0x254e26285308043 0x21be1f2886f08fd 0x1f9c328c93d0ca1 0x188249ec1230882)) (q (w 0x14c21d0c3a90742 0x45c2204955895a 0x77429549578622 0x1ff423f49598a62) (w 0x4540a8495b82a6 0x10643fc856692bb 0xb5c1ff47f9895e 0x112c220495f88d6)))) (q (q (q (w 0xd9c012889692c3 0x10fc421847a92c7 0x165c2f1815292cb 0x1a724b3c07d0bc7) (w 0x25a632b853b0cce 0xc642da861d0c69 0x24c4332496b8002 0x12c41c1851a8ccb)) (q (w 0x25b613b873e9263 0x54442ec85d0489 0x19243fb847a92df 0xf8c42c81548c93) (w 0x25c61bb851a8fef 0x5424b9c44d127d 0x11fa42dc0e710b6 0x58c378497586e2))) (q (q (w 0x165c364864a92ef 0x165a1f2c3e50d93 0x117449f49798d86 0x25f6149870c92f7) (w 0x25fe225844d0ea6 0x1b0a4c0c44b127d 0x165c35dc6bb0d7a 0xaca361c57d0d7b)) (q (w 0x217c339462b8c56 0x12bc24b86738b2e 0x148c2b8485f8e9e 0x1afc40084769307) (w 0x192e333864a9003 0x1b2a1f2c0e707c9 0x165c13589858b82 0x183630f860c930f))))))) (q (q (q (q (q (q (w 0x26262cb82450d96 0x262e1fa802b07f1 0x15fa4c6c02306d1 0x99a35dc5970d76) (w 0x1834124498f8506 0x262c17083f49323 0x26563fe81529327 0x261a4cbc8110ff5)) (q (w 0x50438649998246 0x26760b286d29337 0x165a4cfc0e702a1 0x56415148199032) (w 0x12ac01582509343 0x189631282b29347 0x16ae28d85ab0af9 0x1294253802d05bd))) (q (q (w 0x269e26984a4934b 0x25da4d4c4c50ae1 0x9aa4d5c00901d6 0xaf41fd49ad8246) (w 0x26c612c86f0935f 0x197423e89b382c6 0x1afe2cb86bf0d82 0x48c22046c18896)) (q (w 0xffc0778432936b 0x18a415949b787ea 0x12740d684c28c53 0x20042cb49b9892e) (w 0xd44441847c9003 0x25f439f49bb80e2 0x1b4a4bec123022e 0x26fe0b289bd8436)))) (q (q (q (w 0x165a32bc6670cad 0x39c1224985930a 0x270e4cb874e9383 0x1d2a42fc85f0e95) (w 0x16c19049c39386 0x99a4e2c4eb09d2 0x16343a94985930a 0x2726222844b138f)) (q (w 0x20162cb880508f9 0x250421f49cb8896 0xa2c13b49418b2e 0x273e162834e939b) (w 0xfd24e8c4ad0ac1 0x131429549d385ae 0x20fe41f859693ab 0xd4a4ebc07102a5))) (q (q (w 0x11ac42649d9857a 0x6f60bb81bc909b 0x12fa3fdc5a30ff5 0xa9416744bf891a) (w 0xc661538318859f 0x13020dfc177037d 0x123426144c1891a 0x154e24885528987)) (q (w 0x652117c179045d 0x123c27f419582ea 0x13f624784fc89ff 0x6620ddc1770375) (w 0x5d40cb419982ea 0xb3615282cc832f 0x1212165c2a50595 0x94c439448582f6))))) (q (q (q (q (w 0xb4e16988b290e7 0x2352459c46b1229 0x168c41748d58b4a 0x11a62d38468905f) (w 0x233a48ac2a712d5 0xa9c4a348cf82ee 0xe8615483a0928f 0x1f9a3fcc5a50ff1)) (q (w 0x16cc000496b82c2 0x16d62da80008b67 0x22d6c5ad0001 0x16c400045af8b5e) (w 0x16c62f381828003 0xaca0c1c5e90305 0x189c15945e78c46 0x17a636585968567))) (q (q (w 0x174a2cbc6c70b2d 0x199c2ea45d38d5e 0x175e30f85d68bab 0x19aa2ecc61f0bb1) (w 0x1ad4316461f8d6a 0x17b635a85ec8c47 0x179a2d6c6b70b59 0x1aa42d745e78d6e)) (q (w 0x189635486248b5f 0xaca000c68b0001 0x196c2e642b38d16 0x16ce32d85b28b9b) (w 0x17da313c65b0c51 0x18742da45f78c3a 0x122c15584848b6b 0x18761e48558890b)))) (q (q (q (w 0x272a314c5a11301 0x53c1aa462d8b42 0x215c31d844307ce 0x25e43628597110a) (w 0x199e18889ce8cb7 0x14c231cc8850c71 0x19ae48981dd09a2 0x158a345c119131d)) (q (w 0x24ea354c5c30d56 0xd0429746af8246 0x12d425b884a8683 0x1406086968d6b) (w 0x16043f6843e8d6f 0x170c4bc86b9110a 0x1b2e40c851e8d8f 0x267a3f6c65102a5))) (q (q (w 0x142c4894981822e 0x272e4458152931f 0x15419149cf86aa 0x27761b3836113b7) (w 0x25444efc67f0b2d 0x16d24f0c74d0e9e 0x278e0aa80e501c2 0x279616382bf0c41)) (q (w 0x25e24f3c2950545 0x114c4ab49e9910a 0xc44426874293d7 0x272c1a849ed8612) (w 0x27be038837b1397 0x110a4f8c06902a5 0xa342c949f3821e 0x27de27a86ca93eb)))))) (q (q (q (q (q (w 0x27e641085bf02a1 0xa8a4fdc6bd0b01 0xeac4a349fd84fa 0x280621f844113ff) (w 0x10f2501c4f30d85 0xaf41a746398c72 0x281e279857c940b 0x10fa424c849087d)) (q (w 0x21242c04a098ca2 0x1b0a424c2830232 0x18ec1aa4a0b89ea 0x283e08c8940941b) (w 0x16043458537087d 0x1a6410e853e9423 0x2502363c9790d8e 0xf5c0a04a13874e))) (q (q (w 0x25f408b85910e1a 0x8a44b74a15821e 0x286606989f8942f 0xfd250dc2930b21) (w 0x28761cf8435140a 0x2250fc0dd07c5 0xfc2214a21804a 0x36c1f14a2386a2)) (q (w 0xb1c15f8946944b 0x28a63138678944f 0x1a1a515c1170bc5 0x22516c4fd0c4e) (w 0x17944eb4a2f80aa 0x28ce08a89d69463 0x212a424c4531091 0xa241514a3589f6)))) (q (q (q (w 0x1cf251cc217146f 0x146a51dc22904aa 0x13d428d4a3d9032 0x1554284858c947f) (w 0x290e06d88aa9483 0x29162da86310599 0xfe2523c4c51349 0x14142964a49873e)) (q (w 0x114c08c8a109497 0x293611489889423 0x293e08b8453087d 0x271e2a18545138d) (w 0x194a35bc0c70d6d 0x25a421e4a518d36 0x50c05b80d092d3 0xc444a14a53828e))) (q (q (w 0x29562ac858c9287 0x136252bc62f059d 0x25fc2c94a5989fe 0x271c2b2497f888a) (w 0x297605585b494b7 0xc4426e8443008a 0x251c51185b494bf 0x297c2428541015a)) (q (w 0x18ac3368a5b09e6 0x111422484470c4e 0x11dc16282bf058e 0x18f441e83e107c6) (w 0x215c34d888511f6 0xddc36289791042 0x1c9c3a087490e9e 0x288e3a283a70e86))))) (q (q (q (q (w 0xb1c2248a5f0c55 0xf841f1843d057e 0x25e442b888511f6 0x1d341d983110d8a) (w 0x13cc28585010576 0x298639387410e92 0xe9c530844514b5 0x29863a387430ea2)) (q (w 0xf8421e834b08ed 0x208442b8885107a 0x29841a5c6c512f2 0x1d1c3a283a71446) (w 0xb3a511c7510e86 0xd443ec8a61802a 0x15240c14a6386ee 0x14ea532c7270e92))) (q (q (w 0xc442428a65086a 0x189c317866d14c6 0x12bc25e84bb0bce 0x11243a087490a36) (w 0x1b1434d8377088e 0x170c34688210c7a 0x29942798a5a94cb 0x299e22283db0ea2)) (q (w 0xdc4020807b0c41 0x129415e834f06aa 0xeac29a8561095a 0x120c3a58a150886) (w 0x142c26c84dd0576 0x1c9c3a0874909e6 0x29a626a84890622 0x296e2228a5b0ea1)))) (q (q (q (w 0x296c2808a690e99 0x1fbc44288fb0c7a 0x1d4436289791042 0x1d3c2238449088a) (w 0x288c3a1874714ce 0x296e1bb88009447 0x2964533c5350ac9 0x250c1d186250d0a)) (q (w 0x29a64bc88fb0622 0x1d3428089bf0a5d 0xdac1b8836d14d2 0x208449f883d08ee) (w 0x1d3c3a987410e92 0x1d1c511875114b6 0x1362511c7530e86 0x14043a683110906))) (q (q (w 0xe9c1a54a6b89e6 0x29b614c85928697 0x1134537c70d088a 0xd3c2418a6094e3) (w 0x1d3418884d906a2 0x13cc532874f0a02 0x208447d863d14e2 0x179c317875112f2)) (q (w 0x1d043a4844908de 0x1d442078409082a 0x542da863094cb 0x298c1d5804514e7) (w 0x137422087d906a2 0x23ec44283111286 0xddc410863d12f2 0xeac01f8a7294eb)))))))) (q (q (q (q (q (q (q (w 0x11043ec835114c6 0x55a539c377087a 0x251c03d83530032 0x121429d83ab0876) (w 0x29cc18586270cda 0x146c2af84af14ea 0x105439387410e92 0x17a440e840f0812)) (q (w 0x25e444286c50d36 0x170c34688210c7a 0x118c15d4a7586ee 0x29e62c98a7788c2) (w 0x29ee0af870d0532 0xddc23e8a7509e6 0x1c3253ec821107a 0x11044ab8a1508c2))) (q (q (w 0x140415d874d0622 0x26f42974a158a16 0x11f44dec36b06f2 0x1d3c50a8a7b14ff) (w 0x25e4442874314fa 0x1c3250ac821107a 0x29e608b897d14f2 0x1d443a18a651429)) (q (w 0xd440a5847c942b 0x221431e883d0882 0x29ee18889791042 0x1d4c3a38a151445) (w 0x288e2db8688942b 0x14ba53ec4011001 0x26f423b4a818436 0xf3a541c821107a)))) (q (q (q (w 0x253422143cf879a 0xe8c1d58620929b 0x137c27b81b9129a 0x12bc24182c10a36) (w 0xaf400a89a70e96 0x1d3c1bb87d906a2 0x1d4439387410e92 0xc444da4a858622)) (q (w 0x2982543c979110a 0x179c1a8834f0c5e 0x2a12530c41508de 0x18f42cb86910a1a) (w 0x25e444288fb1042 0x15d439f86c50d36 0x2a262b9874d0912 0x298450e84831299))) (q (q (w 0x111c224831108de 0x12b42b34a1d87b6 0xaf41a7836b0a56 0x48c2214a8b87ea) (w 0x2874545839f151b 0x1a6c18887410e92 0x23ec44286c50fde 0x2a1c410863d12f2)) (q (w 0x2a2e1d38a8c950f 0x2a245434a8d8e8a 0x18f42cb8691150a 0x122434d88fb1042) (w 0x1b144bc8885151a 0x15cc3a683110ea2 0x2a1e2cc85750e7e 0x266e08781191335))))) (q (q (q (q (w 0xf444cd8a670885 0x162428584d90576 0x15cc3a684f30b16 0x23ec44285750e7e) (w 0x29a22c4c40112f2 0x162e23b837106da 0x16524cdc2990b29 0x1134386829911e6)) (q (w 0x10042c4858b088a 0x1a445428513150e 0x221447d863d107a 0x25e441085970d36) (w 0x122439f83110d8a 0x28542b985750e9a 0x1d1c3a087490ea6 0x1b0a2c4c7430ea2))) (q (q (w 0x299e2798a158a8a 0x1212534c4bd0ac5 0x8e429e8563095e 0x189c3368a690306) (w 0x103c2be858109f6 0x1a6c3f78871082a 0x1514362897914b6 0x2a1627a857c94d3)) (q (w 0x21c4225854514d2 0xd242c44a6992f2 0x1d04393875114d2 0x5b43784a878e92) (w 0x11fc22684190e1a 0xfd2544c15908fa 0x2a3e15e8a8d873e 0x119414c85590b1d)))) (q (q (q (w 0x1d342b98a9194aa 0x13cc15b82b50ea6 0x1d043938a6914f6 0x20f45448a870e92) (w 0x296c53a83771042 0x15cc5324a758ea2 0x1c9c53487530e9a 0x29d43a887490e82)) (q (w 0x16d41d5894c94cb 0x120c26f80410376 0x1f641a88a610592 0x1c9c2048a650622) (w 0x1b1434d86570c7a 0x17cc315897911f6 0x1d043a484490c4a 0x20f45448a8705c6))) (q (q (w 0x111c3a883771042 0xa641514a6594ea 0x2954279851f0406 0x2a1c15b85970d22) (w 0xddc410883d1512 0x29d4226870d088a 0x29a43a9874d0ae6 0x1d243a087270ea2)) (q (w 0x15240d5818294d3 0x120c3fd84990a42 0x19c41bb8a63095e 0x165c34886c50fde) (w 0x110c01f8a5c8ff7 0x543fd83a707c6 0x29a418887d906a2 0x189c315862f14ca)))))) (q (q (q (q (q (w 0x29d422484470bce 0x20f45448a8705c6 0x208431e864b0cae 0x1c9c3a0874906ee) (w 0x3041d742e38ea2 0x2a423fdc3fd07ea 0x15cc28082b5056e 0x14b252ec7530b12)) (q (w 0x15f427989bf11a2 0x1b143f78a5d0a8a 0x29763a8897910e2 0x15f2531c50114fd) (w 0x298c3a9854509fa 0x11f41b686250d0a 0xd243a0874914ba 0x10544bc88710e9e))) (q (q (w 0x13f63a68751081e 0x27e40a980111401 0x1b4c0b5870d022e 0x1d240ac847d06f2) (w 0x131c2524a018e4e 0x120c52c4a5d85aa 0x1d3c2c48a5d0e96 0x1354244897911f6)) (q (w 0x160413e860694c7 0x1d3c1a48a630a8a 0x1d44188897910e2 0x29ec1b686250d0a) (w 0x10643788a0109fa 0x1d244578415081e 0x195c2df82e30e82 0x13f63a88821107a)))) (q (q (q (w 0x28063a985011505 0x15842be84ad0cf9 0x1b143f78a010a8a 0x11dc1b5897910e2) (w 0x162a500c821107a 0x13f4500874d1006 0x1d043a48821107a 0x13f6171874f0ea2)) (q (w 0x68a2c5c5770b35 0x86c1514a0181de 0x1b4c386829914c7 0x29960ac816902ce) (w 0x29ac3a6831114c1 0x11243a087490a02 0x10242258753088e 0x112c538875294c3))) (q (q (w 0x1d3450e873e94d3 0x29a42cc85730aea 0x195c34d88fb14c2 0x208436289790c7a) (w 0x1d4c3a887410e92 0xb8c3a784fd0896 0x1b4a50ec8af0802 0x56423f837902de)) (q (w 0x12243a58a5d0b12 0x1d4c1a4850114d6 0x181a52ec821107a 0x29863a981590532) (w 0x166429582f90ff5 0x162415b842314aa 0xdac1bc86d302d6 0x1d4c1a48a6108fe))))) (q (q (q (q (w 0x26f64de847e94c3 0x297453086f114ca 0x2976410883d0ea6 0x13cc2808a5f0e99) (w 0x129252fc7270e82 0x131c52a85730912 0x5644de4a61856e 0x18ac52f8a610b12)) (q (w 0xb1c15e82bf0e96 0xe9c1f183e1058a 0x20f447d8a5d0e8a 0x20844bc864b0cae) (w 0x11141a487410e92 0x113438684470892 0x1d3c27e844b0ea6 0x1292171ca1d05c6))) (q (q (w 0xbfc29644fd85aa 0x86c29845898a5e 0x10c00885b4937b 0x25da50ec353069e) (w 0x5424bbc9ab01da 0xaf41fe49ab81a6 0x136252fc49714bb 0x2a12530c3310652)) (q (w 0xbe42534a698a8a 0x8d413d4a6b8956 0xbf4180883894e3 0x3b4075800894eb) (w 0x10fc12f858094f7 0x1a6c44288710a7e 0x129253fc6c512f2 0x3944a34a83857a)))) (q (q (q (w 0x2a2616283e0950f 0xf9c21e811d150d 0xe9c3634a87887e 0x72413c46c78a8a) (w 0x120429d4a918512 0xadc17a87fa9527 0xadc16a87fa952b 0x29260698a4885ab)) (q (w 0x1d1a54bc5430ac9 0x222c1a842e385c6 0x2a6e0d784c09533 0x68a260ca290981) (w 0x2a7625384a5005a 0x26c211bc23704a1 0x208441e847d02ce 0xe6a54fc37705c6))) (q (q (w 0x2a86296852b0432 0xaea551c4cb0575 0x13f2552c421083a 0xbdc4d244c98992) (w 0x109c15d44fd894a 0xcec3ed4aa78852 0x132c48d47db879a 0x7642964aa9856e)) (q (w 0x2aae28084c50b26 0x2ab628488b50b25 0x109c2c985070575 0x1c3437882990852) (w 0x20f423f815f02c6 0x100417183771042 0x10a60d784c0884f 0x6ec2a682230a79))))))) (q (q (q (q (q (q (w 0x1c9c3a485f70b6e 0x11542a5857c8983 0x146c25984c10c56 0xc54186893109b6) (w 0x1d3c4f0837709ea 0x1a3424187410e92 0x1b1434d85c30d72 0xc363a6897911f6)) (q (w 0x1306014824f0345 0x8d2557c50913e9 0x9d4558c2790186 0x1b1434d853a9567) (w 0xae45038aa0956b 0x13144d4891b0a86 0xddc3604a078ea6 0xaf43ec4ab78e9e))) (q (q (w 0x2ae61cf843b07ea 0xb1c1bb8a1d07cd 0x2c44d489470e9e 0x121429d85410a86) (w 0x18ac1d387270926 0x1d2418586270cda 0x12b424d40b18e82 0x281a50ec5710617)) (q (w 0x112c1a48aa90d7a 0x2adc17187470ea6 0x281e17187470ea6 0x271255dc10f13f1) (w 0x1d3c1a482b90a0a 0x140e2818a80957b 0x1d3c1b58abd0576 0x1b041bc86d306ee)))) (q (q (q (w 0xddc3a78aa905c6 0xb8c50384870d82 0x10fa503c7470ea6 0x192c32b869b0162) (w 0x208436289450c7a 0xe9c1a584070806 0x1d4c22584d505c6 0x141455040b18e8e)) (q (w 0x2adc262891b0572 0xd24058874505aa 0x16643a3875305c6 0x100c54340b1940e) (w 0xe9c1a582c5080e 0x195c32587270e92 0x2aa44c94a879042 0x10fc1bb839f0e9e))) (q (q (w 0x2a1c3a281230d82 0x2c43a588210cae 0x281c2cc85770e7e 0xb8c1a487530896) (w 0x142453640b18e8e 0x85c2964a078ae6 0xb8c28084c5150f 0x1134503870c956f)) (q (w 0x15cc2cd4abd888a 0x2af41bb86be957f 0x1d1c0588ab70e9e 0x2af43a34ab785c6) (w 0x14ba561c0b11583 0x2714275833503a2 0x2b162b9850109d2 0x1c3450384631389))))) (q (q (q (q (w 0x1d3c2848573153e 0x2b0c1a48487158a 0x2c63a380b1156e 0x16aa54fc1230e7d) (w 0x27841bb84f50a6a 0x112c4a183110e9e 0x13e431045358e9a 0x136416482c1008a)) (q (w 0x1d2c241849709be 0x23ec4b08535098a 0xe8c1d586570ce2 0x250c41086c512f2) (w 0xb8c39387410e92 0x12b4225874d0622 0x13d4550874e8a6b 0xae42a1857d09e6))) (q (q (w 0x1ae448d8571056e 0x1d3417183490b86 0x1d1c3a985350896 0x15d44bf45ab8162) (w 0xfc09285b49237 0xe9c15f84430c56 0x15543fd497f802a 0xa6c2c985950b32)) (q (w 0x246c39f897f0e8a 0x1114223844d0e1a 0xaf439387410e92 0xe9c1738a7292ff) (w 0x13dc4bf894314b6 0x1f6428d835109e6 0x124c262874f06ee 0xc4417187270e82)))) (q (q (q (w 0x1a3425685ab0e8e 0x208432b863d0b86 0x16d24f0c0b10e9a 0x1cfc4a681b90756) (w 0x1124223891b0c56 0x137c39387410e92 0x6ea539c4d909e6 0x1142d985f50246)) (q (w 0x29cc4a184410756 0x125c26f82c90582 0x23ec4f0874b0906 0x25e432b86710d36) (w 0x1c9c3a088210d8a 0x1d1c058874d0622 0x29e24f0c4ad0b56 0x110421e8ab90b32))) (q (q (w 0x146c174842894f3 0x1d3c1bb87d90a3e 0x1d043a484f30a1a 0x2812214c4930aba) (w 0x281629584a506d6 0xddc3ec897f06a1 0x11242148a050e9e 0x28ec29e497f888e)) (q (w 0x246c39f85710a86 0x1d2c24184d909e6 0x195c34d88fb12fe 0x1b144bc868d0c7a) (w 0xc4424485c31042 0x16ac3a380b10e9a 0x1d3a4bfc9e105c6 0x10a453c8a05940a)))))) (q (q (q (q (q (w 0x1d1426482bb064a 0x18f432b83a70746 0x170c41089430d1a 0x2c43a683110912) (w 0x15c42aa897f0e8e 0x10a62d582e313c2 0x98c39f857504f5 0x15c42a1853d043a)) (q (w 0x110426f810f0362 0x25e432b869b11f6 0x1d2c24188210d8a 0x16ac4f0897f0852) (w 0x2c43a6831105c6 0x10a61d189fe8163 0x5a436983951379 0x2a9421286f10c52))) (q (q (w 0xd2c3a78745098a 0x2c420082e314b6 0x2afc3a944c98896 0x266c38645ab8992) (w 0x146c222844d09e6 0x1d3c346837714b6 0x12b42b484c50b86 0x13243a980b10802)) (q (w 0x1114213497f85c6 0x15cc058840114b6 0x20e43ed8aaa884f 0x2c417184270e9e) (w 0x13243a9857312fe 0xddc41c874e884f 0x1444502483986d6 0x2a9425282bd0fb2)))) (q (q (q (w 0x13243a980b105c6 0x1f66410863d12fe 0x25fc058834909f9 0x14c24f0c5ab0912) (w 0x1f644f049ff86d6 0x1d322d5c5ab0912 0x1d4c2d58311157e 0xfbc25244c98992)) (q (w 0x1324213848909fa 0x1d1c058834912fe 0x2a9428186d287df 0x1d3c3a2836b06f2) (w 0x112c52d834b08ee 0x1d1c058840105c6 0x1d3a1a5c5c30cba 0x109e23d8a5b14ca))) (q (q (w 0x109428386f11392 0x19743a38401154a 0x1d4c2b985690b86 0x132617180b10696) (w 0x109a281c3a71511 0x125c16482c114e6 0x14d418884830ea6 0x1d1c25684c90e9a)) (q (w 0x19c432b85c30cba 0x25e447d86c50d36 0x140c3a284250de2 0xfbc3a588210c96) (w 0x132605882e30802 0x11fc23b816714dd 0x1d4c2b985071072 0x170c32e87470696))))) (q (q (q (q (w 0x1d1421286f1154a 0x1d2c410864b0a06 0x2c4171840107de 0x86c299434b8992) (w 0x11dc0b4836b0da6 0x1d1c225830d0c52 0x109437885c30cba 0x208432585030e8a)) (q (w 0x132405882e30802 0x23ec24184d909e6 0xc441f7874b12f2 0x1d1a0b4c34b0e9a) (w 0x1bc42e1865d084e 0x192c2818745084a 0x10041f7874b1042 0xb8c0b487530162))) (q (q (w 0xb241608a728163 0x29ca160c4830622 0xd5424e83710026 0x1d4c05882c1069e) (w 0x1d34188848302d2 0x19c434d88fb0696 0x1b144bc863d0cae 0x1d1c1f7874b1042)) (q (w 0x5a636485028163 0x1642160c29b0e19 0x3640a842e383c2 0xd2e1bb8a3e861b) (w 0x11dc2be836b0cf9 0xfbe225865d0d72 0x10fa213c50d0b1d 0xa0c50844c9829e)))) (q (q (q (w 0xf8c0a4843e8a07 0x14d632586570a67 0x12922b4c36b1001 0x58c49f45ab85ae) (w 0x10043a384250de2 0x208429a893e8d93 0x1f663a28535874e 0x1b2620087470d92)) (q (w 0x245431882ad0599 0x6402380ab0b6a 0xf8c1f0843d087e 0x1974322864f055b) (w 0x26cc314480188ee 0x1d2c24184969073 0xd84426897f857a 0x274c4bf83f49393))) (q (q (w 0xc244a2897f873e 0x1a441449e19392 0x1d0c508c365140b 0x48c4b04a3b8162) (w 0x1b02532c309147f 0x1cfc5328a3b08ea 0x208432b85bf0aee 0x27843a6859b0d83)) (q (w 0x20e425680b10e86 0x10fa4f0c6c50ce2 0x204c1fe4a3b8246 0x27843a9481385b2) (w 0x1d34360883893c3 0x14ac3a7859b09ea 0x170c35c857d09e6 0x1d4c4f085710a86))))))))) (q (q (q (q (q (q (q (q (w 0x20e62aa84ce8d83 0x10f24f0c4611481 0x25fe4e4830912fe 0x88c3a784b11095) (w 0x15d42c2873f0a56 0x12b439387410e92 0x6b41d183250b36 0x127429d853d0576)) (q (w 0x1fec24182bd05a2 0x16ac2a185550e96 0x12244bf84ad0ae2 0x2c43a18abf0e9a) (w 0x19c441086570d82 0x20e20d6c6c50d36 0x2041b44585856e 0x6b41b586be8d83))) (q (q (w 0x220d6c7470d92 0x1fa235fc0830102 0xc241b484ed0046 0xfd41fe839f087a) (w 0x21d431983188d93 0x1fa624384e88c67 0x14ec2a0823b0aa5 0x27262aa82ba9073)) (q (w 0x14d44d8c40b1361 0x29be284858e9483 0x2a024f0c57313c1 0x29043a24a798a0a) (w 0x287a0d6c747035a 0x95c54e4a1f8816 0xec11585b484af 0x25dc31885410e7a)))) (q (q (q (w 0xff4165839f01de 0xaf4173801b07ea 0x1c9c3a084970932 0x28bc1b3403b8e8a) (w 0x3be16b884d1026 0x14f2517c0bf04ed 0x552520c54d0442 0x10f41cf83ff01a6)) (q (w 0x19a432e881d0c9e 0x1fd4378816308f6 0xd9c184831b00d2 0x2c43a182d7109a) (w 0x641664a898802 0x1f62166c3e307c2 0x1f663a384011512 0xb5c07780c107f9))) (q (q (w 0x48c0ab40ef93a6 0x1d1445785349543 0x1d1c3ec80ef0a6b 0x1f660588743035a) (w 0x29f2156c3a70559 0x271c4b44a7d86d6 0xda418484e309c2 0xf1c1d684810d7e)) (q (w 0xe7c3fd89a7116e 0x1d444e982d705aa 0x22bc1d3880092d3 0xdac53e89690e8a) (w 0x1c9c3a084930fb2 0x6b43a380b10e86 0x15142b147d989aa 0x1fbc2b987531003))))) (q (q (q (q (w 0x1d2c257859b0d8a 0x6b43a8874f0fb2 0x25a62b988ee8fb3 0x15a620085691511) (w 0x1cfc3a9854514fd 0x1b224e3c5770ae6 0x299c32b869b1526 0x2c43a188210d8a)) (q (w 0x271c47787530a8a 0xe7c1c983c70792 0x15a44e980ef0ff6 0x15a6058874305ae) (w 0x170c3f789d107dd 0x1d4c2a283ef8d8a 0x1d442cd84010ae6 0x29ec0e584ec8d93))) (q (q (w 0x15f437883f909e6 0x21c420c839f14ca 0x25e41f78a7f0cae 0x15142bb873f1042) (w 0x1fea1f7c5730ea6 0xfba477c2b705a2 0x166c3a884870d92 0x1fa21f7c7510ad2)) (q (w 0x14d22b4c3090926 0x6b43a387d907de 0xff453d86f087df 0x159a364c4010832) (w 0xe7c21e86530fde 0xc8c0d182b9136e 0x10041808055004a 0x3bc426836713da)))) (q (q (q (w 0x12b43a681ad0ea2 0x12242d582d70956 0x3be058874307de 0x1d443a386ad08ed) (w 0x3bc0d6836b095a 0x1d0c1f784890b56 0xc50040ef8162 0x106436483fd0de2)) (q (w 0xb5c25580ef0802 0x12240d687510e8e 0x14d4058874307de 0xb2a077c1ad0e8e) (w 0x12642f3801b0c5e 0x12bc1c1837d0a8e 0x1d243a7885f1386 0x19c43a580b10e82))) (q (q (w 0xe7c1ff46538d8a 0xc2402a843d12ee 0x14c2364c36106ce 0xaf424b84ad137e) (w 0x194c364c74b0d92 0x2c43a1893f08ee 0x195c2e1865d0906 0x1d2c36286711042)) (q (w 0x25fa3ecc3db0ea2 0x2c43a1874f095e 0x1b1433888210cae 0xfe23f4c4010e96) (w 0xe7c21d89779356 0x157c279853b09b2 0x1fa4364897f1226 0x1d0c3ec840111de)))))) (q (q (q (q (q (w 0x195c2df84830162 0x1b1434d86711042 0x1d443a5897911f6 0x1d3c1c9899c8d93) (w 0x1064378803b095e 0xdac23b847d0802 0x2c43a183db0d92 0x19c42e1865d0906)) (q (w 0x1d443a586c50d36 0x1b2625785668077 0x1d2c2e186ab0e9e 0x1d3401d85348fb3) (w 0x14d62f3862e8077 0x1d1c1f780ef0075 0xadc232403b835a 0x12dc0c5849881df))) (q (q (w 0xfbe0878152835b 0x10f23f4c0e702a9 0x13541d382ad0ad2 0xd92156c64f0c8a) (w 0xaf424b45698612 0x267601281a292ff 0xa8a19bc337121d 0x26de146890f842a)) (q (w 0x26fe41086570881 0x1afc004831f06c9 0x1fae18d87ea9387 0x244246ec38b11b9) (w 0xf3c15d4911871e 0xd9a1e7c50114ea 0x271e16b884d13b6 0x10ae15a82b90855)))) (q (q (q (w 0x14ba4e8c2d113b9 0x48431949db842e 0x1b1c53f873e93db 0x1d141d387510a8a) (w 0x1d144d8893e8d8f 0x1d0c23587530d8e 0x1d1c01d85990162 0x16643a386c71366)) (q (w 0x2c43a1803b08d6 0x180c11746c78ea6 0x180e2628256845f 0x10f421f832713d9) (w 0x268610a89a09363 0x26c24d9c1650da6 0x170c32e847d13d2 0x135449f84070806))) (q (q (w 0xe9c05887410e92 0x53c00a83e69363 0x47431589e30b6a 0x10f421f837d062e) (w 0x16fc325865708fa 0x208420384030cba 0x1d243a6893f0b86 0x1d3c1d387270e82)) (q (w 0x19724d8c7451362 0x22ba156c47b055a 0xab420586f104b2 0x2c439387410a02) (w 0x189c35242ad8e8a 0x10f441c830f13db 0x20844bc86570d32 0x1bc4301874b0906))))) (q (q (q (q (w 0x22bc20384030816 0x1d34244893f0812 0x1d241d389b1055a 0x11ac3a285990e82) (w 0xab62bd80b10e86 0x43c4be812312d9 0xec1568746861f 0xb044d9403b8d8e)) (q (w 0x1b1c01d815f055b 0x199423f403b8e8e 0x112c3a942c18a36 0xd9a332c7470076) (w 0x16fc23f836b140a 0x1cfc2e188210cba 0x1b1e05887430aea 0x166a494c92912bd))) (q (q (w 0x11ac16b86c708d6 0x2c43a186650e8e 0x1cf4118830e8d8f 0x54c41488350e7e) (w 0x1b1e3638744861f 0x25b606280bd12bd 0x11ac4e186bf1181 0x3340b581409183)) (q (w 0xc3c0a986f112fa 0x1b243a8430f80d2 0xc6c16882bb13c2 0x2304187836506ce) (w 0x1c3433284450ae6 0x1d0c235803b089a 0x16fc355874b0162 0x1b4c23f836b1042)))) (q (q (q (w 0x1d3c2e1865d08d2 0x6c24b430f8e8e 0x136453985150932 0x120c3ec8839086a) (w 0x208432b874b0af6 0x19c44bc869911f6 0xe0c31386a50d8a 0x111c3a087490e9e)) (q (w 0x1b2601d87470892 0x278429c86530ea1 0x10422182bb04d6 0x16d4184831b05a2) (w 0x1a4008836506ce 0x43c39f81530fce 0x230418780a50252 0x1b4c31586c90e9a))) (q (q (w 0x11fc234836b0706 0x19742df86570c22 0x1d3c2e1882112f2 0x199439387410e92) (w 0x113438684470892 0x1d1423587470076 0x16d2187c0b10e86 0x125c34483ab0036)) (q (w 0x13fc4a681b90932 0x246c295873f095a 0xc2428584d909be 0x1c9c3a0836113ba) (w 0x120c28984490af6 0x27c41b246538e9a 0x13cc26c83090872 0xaf424b84ad0a56))))))) (q (q (q (q (q (q (w 0x19c423f836b0ca6 0x16fc32b88fb0d32 0x20844bc86c50cba 0x2af43a684830b86) (w 0x11ac363874b061e 0xec33287470e8a 0xea187c0b10e86 0x13041fe452b9582)) (q (w 0x100423582d70956 0xe7c21b89768983 0x12b42b885430a76 0xec42f84970ea2) (w 0x1004058874308d6 0x1a6441085bf0906 0x1d2c362867112f2 0x12bc54688388d13))) (q (q (w 0x1a94165801b0932 0xb9c43a86270c46 0x1d243a78689057a 0x1124332857b0e82) (w 0x11ac3a3803b088e 0x100405887430e8a 0x19c44bc86990906 0x266a344c74b0d8a)) (q (w 0x29ca363c5551306 0x26ac21c815500da 0x1d4420a83fd01a6 0xe3c36982bb0d8e) (w 0x111432983930716 0x1004235844d0e1a 0x2962329c74d0906 0x26e42af853b086a)))) (q (q (q (w 0xbc431386790d0e 0x144c32982bd092e 0x23ec34c86710d12 0x25e436285bf0cae) (w 0x13043a584831042 0xc3c295874d0912 0x1d0c3a087490e8a 0x1124332857b0162)) (q (w 0xc3e3a3803b088e 0x13062528301134d 0x14ae43a86230599 0xf8429582e90acd) (w 0x197433086450fde 0xec55e86648abf 0xe0c29546538e8e 0x208432e864b08fe))) (q (q (w 0x1d043a4874f0b86 0xdac4ac452b8162 0x215c330847f0d0f 0x131425282bd07c2) (w 0xa6c54b85948d13 0x1b1e3a889dd0a16 0x48c22183091421 0x1934323881d110a)) (q (w 0x1cfc36382bd07c2 0x113438684450aea 0x111c249852b0d12 0x194c244803b0892) (w 0x1d1c332830f074e 0x2952323c0b10e86 0x1642363c2b90a16 0x191c2b285430532))))) (q (q (q (q (w 0x1d44226870d088a 0x111c249852b0d12 0x194c244803b0892 0x1d1c332830f074e) (w 0xdac2af847e8c8f 0x1d4424987410e92 0x14342c9455f8d12 0x1c34222829b0d13)) (q (w 0x157c3238599089a 0x199405884930a56 0x1d1c01d84470892 0x194c244830f074e) (w 0x29cc18b85b48163 0x6416180ad0c56 0x1a641f183e10a82 0x25e4325865711f6))) (q (q (w 0x2c43a584831042 0x1d043a486530e9a 0x111c22486650e4e 0xc3c1d387470076) (w 0x246c54f84428163 0x146c41c84f309ae 0x25e434686570d32 0x15ec3a785c31042)) (q (w 0x1d343a3803b088e 0x122412b84c5095a 0x95e3a3803b157a 0x120c4bc86991071) (w 0x95c3a586530e9a 0x102c31386f10d4a 0x11bc20488af080e 0xc3c1ed83a70162)))) (q (q (q (w 0x1d043a48449088e 0x19942bd803b0e8e 0x95e4f688388163 0xab2161c3a707c5) (w 0x2c4332803b089a 0xe9c1f0403b8e8e 0x36c1d387f68163 0xc3e14b8594855b)) (q (w 0x1d3c1f0c50d13b5 0x135e2d087530b4e 0x164c2c8850b1391 0x2a1a265c4cb052e) (w 0x24f2295c50d0ade 0x1cf4378844501b2 0x15ac12a82590b2a 0x14a414b82a302b2))) (q (q (w 0xc442ba873f0a1a 0x2a1c3a185730e9a 0xf4c15d455f8a1a 0x132c14b833b0b1e) (w 0x2a1a265c2ff0a46 0x132e26585238a1a 0x16943a884d70abe 0x16843a985a70e9e)) (q (w 0x210c23c44d78e8e 0x191e2448a9c8abf 0x199a329c0d91295 0xea31cc3110c72) (w 0x1fb44ab44d789ae 0x17041344665822e 0x169429587508ccf 0x169c3a785a10ea6)))))) (q (q (q (q (q (w 0xc3e286830e8a57 0xaf412285bd092d 0x16f641883f501a6 0x1d14364c0dd1189) (w 0x1cf437882290b7a 0x95412c84830232 0x15c43a6873f095a 0x132c22285730aea)) (q (w 0xc3c23083c70e1a 0xaec2aa89a90e96 0x14ac1f0838b071e 0x16843a8874f0ea6) (w 0x135c01d85a50b4e 0x169c3a3430f8e8e 0x16843a344d78076 0xf82295c03b0ea6))) (q (q (w 0x1d3c29583e18996 0xc3e187859909ae 0xc3c3a885a50e8d 0x41c0a3403b8076) (w 0x15442a78a34861f 0x135e08c843e8997 0x14ae01480c10011 0x11343b482930e1d)) (q (w 0xe9c4b245718896 0x1b4e0e7827a8b7b 0xc8a378c9d907f9 0x160a1c6c369071a) (w 0xf1440b470d8506 0x1c9e45982d907fa 0x1cfe25d84bd1469 0x16d23a1c5450ecd)))) (q (q (q (w 0x16ca3a3c11b023e 0x14ea3a4c11d0242 0x7dc0d1474b8a8a 0x11344b2474d804a) (w 0x1f6610981fc8e9f 0xda23f6c20d03f9 0x69c10047f7810e 0x217e02189149063)) (q (w 0x802457c02d0401 0x164a460c1ff03a2 0x36c44c491b8aea 0x24f610981fe9133) (w 0xc82421c8430879 0x13c627884eb0672 0x10c24a6c88306a1 0x279a217c42f056e))) (q (q (w 0x192c1614431842a 0x50c05b814692ef 0x9e40618274816f 0x197432282c292fb) (w 0x46445d447988f2 0x82410a808a9307 0x54a4d5c007000a 0x237c48349b1822e)) (q (w 0xd9a45dc2831176 0x14f246fc2d90106 0x14ac1fe49b38452 0x83445449c387ea) (w 0x276643281f09393 0x17e2300c60103e5 0xe6a2fcc909036a 0x2fc00449e1866a))))) (q (q (q (q (w 0x22f645e836693db 0x29c240ac81506cd 0x68c25549f1839a 0x280611482428347) (w 0xff2502c1b50f61 0x284616c88b3078a 0x99a502ca050ee1 0xb5c255487f90fe)) (q (w 0x295616b81a2946b 0x233252cc1a5046d 0x14fa532c1910312 0x121c2764a678452) (w 0xa9429a82ca94e7 0x29d619d839c8a6b 0x257a53dc86503dd 0x205616b890b102a))) (q (q (w 0x29f61e283eb102d 0x2336155848b1199 0x29fe18082f907f9 0x172543c18f0909) (w 0x8da02ec5af0b8a 0x29722e2ca59004a 0x9c2554a5d8802 0x10cc1fc4a89804a)) (q (w 0x2a4e0c787ae951b 0xe3c4ac82f906cd 0xe3e1b5895485f3 0x87e10f828104c9) (w 0x245a4aac5110b25 0x17bc0cc4917830a 0x120c29e4a9f8b5a 0x1f403786da9557)))) (q (q (q (w 0x169c1bb82c0956f 0x2ae603e88aa8583 0x11fa549ca930eb9 0x25362d38377129a) (w 0x1c5255ec0e707c5 0x1c82560c76d022a 0x11ea561c779022a 0x14142754ac588ba)) (q (w 0x2b2608b8720958f 0xd42565c0e71295 0x169c4b84acd86ee 0x13ac0f0827892e3) (w 0x23fe47f85e8959f 0x2b460dd85b30be9 0x7ea4fac57513e9 0x1445104ad383a6))) (q (q (w 0x9da510c1fd03f6 0x8d41394ad5846a 0x9e44be8a2095af 0x163c1e9855895b3) (w 0x212256ec59315b7 0x74c13b48498a8a 0x29ac16f427b84f6 0x15cc56d8aae85bf)) (q (w 0x12aa557c2910a12 0xa445594adb857a 0x2406480855895bf 0x2722018c0310219) (w 0x1a4c13c4ae18a1a 0x24042ab4ae38382 0xde41c387989203 0x112c226872495cb)))))))) (q (q (q (q (q (q (q (w 0x2ba628288a895cf 0x2bae39184190dd9 0x1c4253fca7f09a1 0xd42576c771089a) (w 0xc441a74aef8c6e 0x2bce188835095e3 0x195257ac2bd06a9 0x195621e82bd141a)) (q (w 0x2a32278c57709e1 0x283615a82b9075e 0x2b5a546c5450dd5 0xb0a05fc273017e) (w 0x120c3b046498c92 0x13c60e784f095ef 0x1192458cae71161 0x2be61e98a770676))) (q (q (w 0x75c2cc8593106e 0x7740fd4afb83a6 0xddc23e4afd83ae 0x2c06257851c95ff) (w 0x2be62c78af90b25 0xd42581c4c50a59 0xc44582c8210c7a 0x2c2603481fc960f)) (q (w 0xaea585c3110881 0x13d451e4b0d872e 0xc042694a3d8b3e 0x6d426d43018ade) (w 0x1edc2d287d4961f 0x29dc4cd4b11911a 0x120c40785969337 0x26fe08c89be901f)))) (q (q (q (w 0x2c4e001802d1385 0x1bf217fc2ff09a5 0x1ed258ac409081a 0x2c5e58a87070816) (w 0x2c663cf84190df5 0x1ea258dc3a70885 0x1f3a58bcb171632 0x102c3814b1d8622)) (q (w 0x14c0fd4b1f8f62 0x2c861e483ae80a7 0x7ec591c19d1151 0x7fa592c1d303c2) (w 0xc8c3ee405380a6 0x56c1864b27856a 0x17de2fb8634861b 0x1d6231ac2fb006d))) (q (q (w 0x1d62594c76506ee 0x1d42da4b2b80fa 0xddc4ad4b2d8c56 0x24860628920965f) (w 0x242a548c5771521 0x2c5458c490b88d6 0x274e23589d2962b 0x2442484c59f1211)) (q (w 0x11ac46f491188d6 0x28462358a1091bf 0x241a461c59d1185 0x7143f649078b3e) (w 0xbf617e8a949633 0x23ba409c46b1025 0x15cc55648ef88d6 0x23360bd88cc952b))))) (q (q (q (q (w 0x2bfa496c5991259 0x11ac4e34aad8b4e 0xf3e2b983ce938f 0x18ca1a5c5a70695) (w 0x167c45d4633854e 0x205623588149177 0x265a568c17715a1 0x167440149978b46)) (q (w 0x296e2d38a5a9007 0x132a39fc48d0e7d 0x5d453244cb891e 0x1ad624686b494cb) (w 0x23ba498c5a71261 0x168c53444218842 0x27c600389f094d3 0x1c9a1f4c3e914f9))) (q (q (w 0x167c2fc472788d6 0x16bc2e3807e8bf3 0x1edc0af872480ff 0x29f624184988b8f) (w 0x128e01684a3034d 0x2bfe3ce83790dd5 0x2cc636783790e29 0x7f2599c2c50935)) (q (w 0xcd419044e789ce 0x2cde1ac84aa966b 0x134a59cc4e50911 0x1f52269c4a714d6) (w 0x166a535c7c9095e 0xdec3c84b3b8af2 0xb7c2554b3d8dbe 0x2cfe161879e85bf)))) (q (q (q (w 0x137a5a0c5450f55 0xd640464b438622 0x2d1e1e483f8968b 0x2a625a4c0050259) (w 0xc1401c4a998622 0x2d2e2ba8590860b 0x2b725a6c39302e5 0xe9c29d4b4f8aea)) (q (w 0x1434480842696a3 0x2d560eb827496a7 0x1f4a2adc3c90ab5 0x114c3914b578a8a) (w 0x2d6e257856296b3 0xd9a5aec43b0a81 0x4442da4b5f805a 0x35c2da41118226))) (q (q (w 0x18ac2a685b68227 0x2d8e1c3847c96c3 0x2d96145812904e5 0x13aa5b3c5750b1d) (w 0x24045b34b698aee 0x13aa5b5c1dd1203 0x1af44614b6d83ba 0x24c04646bd8b3a)) (q (w 0x208431e835496df 0x2dce2f2882896e3 0x63c3ac4b7580e2 0x15cc4744b778f2a) (w 0x2de62ba827491d3 0x20aa5bdc4c51539 0xc443c84b7d90ca 0x2c3c47e824296ff)))))) (q (q (q (q (q (w 0x23f61148483031e 0x28a25bcc28d16f1 0x6bc261832b0772 0x137c2a0853d05d2) (w 0x23f40f78499093a 0x203442a8483036a 0x181434c86090cfe 0x23f60c782290486)) (q (w 0x5ca514c28d16cd 0x69c4cd81ff0126 0x69c0294b81800a 0x1b243d14b838012) (w 0x4641e38b831316 0x1d84222871d08ca 0x1c62364c7011336 0x182c08c864b143e))) (q (q (w 0x3741d388d9118a 0x6140d881fa918b 0x184424c826b143f 0x2e163048605101a) (w 0x120c5c280d90489 0x231411487a5125e 0x102c2af843e925f 0x1d6c3ae83a70232)) (q (w 0x15022afc92f0e1e 0x120c08c843f14a2 0x1bb437d83a70452 0x262c2af86f30e06) (w 0x2e0c4cd82bb078e 0x14b425685890d92 0x14bc19d844506d6 0x37420584788abf)))) (q (q (q (w 0x2e0c48c898a88f3 0x1bd43aa84790ede 0x5645c0855f0ee2 0xec222833b0546) (w 0x28a42ca85990ae6 0x13142b7836b084e 0x14b42c4852f0ad6 0xa5c10b825904aa)) (q (w 0x102c156455f8a1a 0xab6565875d0de6 0x2d9c364c56b0a59 0x24662868217052e) (w 0x24be07380d90df5 0x11e646284790ee1 0x1e8c3c087a111f9 0x23f2462c7a50ede))) (q (q (w 0x1c0c38086f50dfe 0x11e646284790dee 0x1d6c3ac83a70c71 0x264c23c87630ec2) (w 0x5bc1c98465078e 0xcec1b584450a26 0x63c48f447982b2 0x1d540da87628c73)) (q (w 0x266c23c8172918b 0x14bc15184c50ade 0x15cc2c3852d0b12 0x157448c83e10b32) (w 0xa5c10b825904aa 0x16521f0c55f0a1a 0x85c14b83e10d92 0x169440243e18a1a))))) (q (q (q (q (w 0x157e2d2880888f3 0x2c4a2c3c8231401 0x45c38846c98b32 0x91a48fc1231233) (w 0x36c3b749499292 0x36c3ad49938dea 0x1c02497c92f0de6 0x1d62528c18f01b2)) (q (w 0x1b7a589c76315e6 0x20a25b3c16102c6 0x28025c0c1f1104a 0x1bc5c04b83831e) (w 0x29ee53d85e89703 0x20a25becb7d0bd1 0x16fc5c2c06f02ca 0xe4c2984b879042))) (q (q (w 0x2ab403e87fe9713 0x2e362cf85969717 0x91a5c7c07d06a9 0x4541864b9181ce) (w 0x7be0d881ee9727 0x1e425cac0ed0011 0x1f45504b9780fa 0x2e6603a85b29543)) (q (w 0x299a59fc64b167d 0x12545004a67874e 0x17a4355860d0ac6 0x83c15144958b86) (w 0x9d412581fa9737 0x167c1bd89f6973b 0x2a062808a8086f7 0x2e7e3ad892f142d)))) (q (q (q (w 0x1d6a5d0c19d15f9 0x1bc0a94ba38452 0x2e025d3c123174b 0x11543134b81836a) (w 0x2eae2a2857e9753 0x18aa5d6c545132d 0x25d222ac45908aa 0x11645d44975882a)) (q (w 0x2eae27a8baa9753 0x2200bc017032d 0x2d044d941978252 0x20e04188b89367) (w 0x26522b4c0690ad1 0x19fc26d48b9821e 0x2ebe225847c932b 0x265a5d8c08703f9))) (q (q (w 0x117438b49979682 0x241e13e828b120e 0x2c0a5d9c11f0b51 0x26545c64bb583ae) (w 0x199c2f44bb789ea 0x22fe25688be8ccf 0x20125dcc1231309 0x5b44f34bbb86f2)) (q (w 0x2efe0c281fa977b 0x1f9c5e0c259125d 0x167430a87a90b7e 0x2f0e0918bb904ce) (w 0x2e7c5e2c2091779 0x48c5e182830e2e 0x2e7e3b7875b0452 0x58c38b8bc50df5))))))) (q (q (q (q (q (q (w 0x211c0ab4bc382be 0x2f0c3cf4bc784d2 0xe1c5d74b9f973e 0x11744024baf8b3e) (w 0x167c3cf83871793 0x2f3607185a89797 0x14342c9858914ed 0x2f463288956979f)) (q (w 0x26225e9c025034d 0x113426b425f84be 0xee61dc855297ab 0x16fc0d88b091051) (w 0x8a40918821130e 0x182c2df87e697af 0x2c5c2b24bd991b2 0x49e093898697b7))) (q (q (w 0x24fa5eec2291309 0x29d41b24bdf962e 0x2f0c5eb47dd8fba 0x1694104875b0ede) (w 0x1f9a53ac7a90f3e 0x11ec3348bc3903a 0x9644978a4c97af 0x1e7c2d3876f0eb6)) (q (w 0x1eac53a83e10f4e 0x11344024a4d973e 0x2e7e071815494eb 0x126424e82e90985) (w 0x23463f788d097c3 0x90a5c4c21b1711 0x89c4c34be3830e 0x53c12442278236)))) (q (q (q (w 0x61c4664be583ea 0x261c08f8be5031a 0x1834432821f044e 0x2802113c5e90b82) (w 0x121433785b7030e 0x13545dc8281092a 0x17a4306872f0f42 0x6d43d242818452)) (q (w 0x26cc11482270502 0x1ea4362869b1682 0x1dbc52687450eb6 0x89e3d5879f0b42) (w 0x147208dc11b1765 0x96437d428189ea 0x46c2d84495906a 0x87c5f2818d030e))) (q (q (w 0x17043068865130e 0x7b4500411b8bd2 0x183408d8495043f 0x8a441085e90b7e) (w 0x1e043cf85a1044e 0x1d143ad872f0f42 0x89e3b787ab149a 0x232a24ac0df1799)) (q (w 0x26ce0d9818d030e 0x17a247fc1b511fd 0x34c12349919322 0x16c430f84849767) (w 0x17a43068b82979b 0x14f41dc854097cf 0x187c35384850773 0x49a30fc5b10b6e))))) (q (q (q (q (w 0x150405785b30366 0x16ca093c9790d32 0x63c1214be9824a 0x12142a4853c97d7) (w 0x2fa45f6c66d0306 0x2f8c0d98a01031a 0x8a444088ff04ca 0x17a430886990c1a)) (q (w 0x1e843c08be712f2 0x1d143ad876f0e5e 0x1e7c3d485a5149a 0x23fe10181f284cb) (w 0x1dbc11485a71771 0x9941f087a70eb6 0x2e62132c79f044e 0x16942c34b9980f2))) (q (q (w 0x169c2c34bb98f52 0x63c5dc83e10f4e 0x29343a2875b0ede 0x1e7a5f3c79f044e) (w 0x2ee63b7875b1772 0x266611485a51331 0x14fc33785490b6d 0x2fb409380af090a)) (q (w 0x16cc0ab89790d32 0x6cc13081ed17da 0x61c1148999036a 0x16fc34c8bb9031a) (w 0x1ea42d2882112f2 0x1dbc39787a10f02 0x1e7c52687450eb6 0x90a093cbe704ca)))) (q (q (q (w 0x9862d385e90c1a 0x1d6c4c38bc104bd 0x2bc46c425f9746 0x14fc242866f0b6a) (w 0x6cc30f823d0a7a 0x6340c3825f036a 0x1a643068ba304c2 0x1e843c089790bd2)) (q (w 0x15ec3ad876f0e5e 0x1d145f3855d04ca 0xf843d385a7149a 0x49e3cf8227024e) (w 0x2fb2113c5010a5d 0x17940ab425f8b66 0x7440ee84ee84c3 0x14c42878aa284cb))) (q (q (w 0xe54586461f8a5e 0x2ea433c461f8c3e 0x293606987e69333 0x1b72551c483176d) (w 0x120c2a04b0d80de 0x14bc2c48af89747 0x2ee6222893e9753 0x11925e0cbc30bd1)) (q (w 0x288c27f4bc394ee 0x131c1cb85309447 0x131e1848362872f 0x137a5f3c50915b9) (w 0x2f825f4c97911f6 0x1f44144bef8cf6 0x15a62b484dc97e3 0x16842258937174d)))))) (q (q (q (q (q (w 0xccc01e805c97e7 0x9a42c180d501ae 0x1704438895d0272 0x19a432f881d0bb2) (w 0x1c9201ec1150506 0x112c3ea405d8a8a 0x9a631487d48273 0x11fa199c3a70a7d)) (q (w 0x11c31945d98ffe 0x2fd620486288cbf 0x11b25fbc0691155 0x20940fa4bf9810a) (w 0x75c13c482582aa 0x11ea5fec1e117f7 0x229a5ffc8071162 0xaa41f34c0180de))) (q (q (w 0x7fc01d4c03854a 0x80c034818503d6 0x301e15e8362980b 0x2176073885d133d) (w 0x2c0a604c5e5133d 0x22aa605c1e103b2 0xe9c5274c0d80e2 0x26042ee8885181f)) (q (w 0x304e04482009823 0x304638c8c110f6d 0x11ec2048c0f0e45 0x17742ed88850cba) (w 0x1fa403786ce982b 0x305e58885e51302 0x24d423d87fd1361 0xec60b886d0e1e)))) (q (q (q (w 0x1ff64588b1107b6 0x26043918409127d 0x102423d4c1782b2 0x176c60a865d0faa) (w 0x5644588b11182e 0x45c2de4c1582da 0x22c460a886d0e1e 0x2c440b6815907b6)) (q (w 0x117423c45bd84b2 0x1b6c1bb86e6982b 0x94c2de4ae595ca 0x24e608b8938982f) (w 0x11ec1c384090fa1 0x30443ae4c1988fa 0x30460ac816d182e 0x304243cc59910f1))) (q (q (w 0x2ae43cd4c1184a6 0x306e2cf87b2982f 0x7f24fdc44b13f5 0x30760e0820b8416) (w 0xcca60fc07d02a9 0x24da199c9790d32 0x10fa610c981089a 0x26021eec65707ba)) (q (w 0x308e3ae87190bca 0x14ba612c06f0dcd 0x142c2c94c278a1a 0x218a614ca770576) (w 0x125443a4863831e 0x26c41da832700ea 0xbac40e843f0882 0x20142f4893f110a))))) (q (w 0x45c22689f912f2 0xc9c03c8b2c9857 0x11044d883ab076a 0x2214175881d087e) (w 0x25e440285e9127e 0x596c117089a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(11,10847144907794660253719),(16,13355909257),(23,84628054184646193696653329),(24,65289410570967669760229511),(29,1425454),(30,480499972275826670437391612152669622444048),(41,96768768655499),(46,1134992876125462556),(63,1582191371073917348503010435743750),(65,8523395675534191108231),(88,188022394642502),(91,8117414157133615882380),(95,6936818044912077586583),(119,121509726724252),(136,15089733908563463725062),(137,123615100178949695544115210),(141,21270183481367067735327128900281384994),(147,117660227911766),(151,12483526811),(152,157783609884694),(156,1135043453593067613),(180,576517383058546767),(193,1819509228529057826),(202,10846928735012546469894),(203,842259452384067718),(204,10847144912192706764806),(209,8523413684433464967302),(214,13208413748962376736809),(221,1342104577880973322),(222,1342130966160039946),(223,1342130966965346314),(247,1360181098931675174),(261,96218677125262),(271,11437247068317661093903),(275,1139543212648169648),(279,14757656497436332810258),(283,837770147146154130),(299,61479310120979048118855463603131711554),(303,4125802576008095012938088918062896432929652742),(304,70370489188366),(306,137454725710001),(308,9298275971834409844768),(317,137451504287898),(320,111225898334040836727963696),(342,6715299437805748617230),(345,14794739153262386675778),(352,34156139369260888915304480),(353,188022394642454),(357,12027664488512367419398),(358,846849518089030855946956030024),(359,12027736550504451858438),(361,8892371093803075444872),(362,1040453574210543817),(367,8523413693231168536710),(369,1139548161054712028),(380,1085489569880154254),(382,122060220801225),(383,136355549880529),(384,16108036313),(386,128103306305670),(389,1612416766616059942),(390,1288059731944095769),(391,66498926812497295967461516),(396,12175328513094859710474),(409,70376529518642),(411,121510599155912),(416,1085489020191482032),(421,111225787599529900205940815),(445,4612194984014454849553),(454,579423041480217957366827696266),(455,132502963167313),(456,116562259992721),(459,1085494517279621265),(464,247614305056154502556540813318),(476,112443752373287389384572978),(487,1139543212648243404),(494,15827720795342619492375),(496,16980582641),(498,576509136654090295),(500,977399330801049742),(503,157240564908046),(507,67103316034431699526033555),(528,136903627759817),(531,1139548161054744764),(532,30226208005707572233650182),(533,136354006221005),(535,136354006220952),(536,10738704529),(554,123315045737123898500644930),(563,16913244316),(564,12987016787981636993041),(572,544988887400448032),(578,194620672491619),(586,14351864157160289263626),(593,128106460790951),(607,13282160193960348811304),(608,9150666051479267909830),(609,13282196226605859799080),(611,936862535235256395),(612,1558296054108184591),(613,2535600817311215543840439949131810),(615,9187577558973267247304),(617,1117024664487215270),(619,1558296054108479517),(627,9261323982526869790862),(632,8670987641421523443850),(638,8560329705974532849870),(639,1639378441600868428),(641,114860719424489438734409757),(657,16980517096),(661,116009685147786),(665,104584701383991391014240289),(666,247614002861602096447494873094),(681,13724936103172250435636),(685,16913440979),(687,544988887132012576),(690,70376865300568),(692,896335691500381770113010188303),(696,6973711533054597242934),(706,9335174029561080512725),(707,70372704051238),(708,132506990485680),(709,15772401851),(715,3473536),(724,14351864145614343323654),(725,1044962122311327951),(726,14499438098204019736582),(727,14647012050793696149510),(728,1747451634491129890),(729,14942159955973048975366),(730,15089733908562725388294),(731,1842027226665910306),(732,229255959691314),(733,3449143),(734,9297978756802749931607),(735,3514655),(736,3547451),(737,3383424),(738,69520097640890996886749327),(739,138548935098401),(742,3318037),(745,3449113),(746,3514649),(747,3547417),(748,38689205292379183064989710),(749,3383583),(753,70370891874318),(754,2351232),(755,14499591248083033849922),(756,3539072),(757,16980361403),(758,3186983),(763,2711851),(764,309519165923712734181814820878),(765,2973999),(766,1400645325454360590),(767,166578159271950),(768,316946806048744545341571121166),(769,9187564043226314031257),(771,16174776480),(774,3547447),(775,3383611),(776,3416379),(779,13208332681418425950255),(782,16645005523),(783,1121528812594921617),(784,2028448957264014187361744988487686),(785,3187015),(786,14647165200672710262850),(787,14942313105852063088706),(788,68725987016736),(789,15052993570294320398402),(790,68725986951200),(793,262473514573395310948597170186),(794,109411071762566),(795,3383631),(796,3837386676579804241942),(797,3481935),(798,3514703),(802,3383639),(803,1053969871657156782),(804,38689205310397983312052246),(805,3514711),(807,3383643),(808,2842911),(809,247725469443760142),(810,7342218517587398574094),(811,3514715),(813,4722758341122505392198),(815,262473514573395310948597170203),(818,3948017606372419149838),(819,576493741612023834),(821,1117025214175772872),(824,3449191),(825,2941056),(830,132506722107501),(831,3481963),(835,16175136849),(836,1139548160853246140),(837,1414199006430904349),(839,8191291231259122057351),(840,3481969),(841,12685009038),(843,8486326530506415587462),(844,3416435),(845,3449203),(852,70376865300584),(854,1589841045326987352),(855,1288077326143455257),(858,299613227610234533880162320418),(859,1035943925054292115),(861,576529479565672508),(862,68727597662268),(863,113809252556943),(864,8191286724913869758603),(865,576529479565672540),(866,3440768),(867,9335178537559492624589),(868,1130522268155568263),(869,576522881958805552),(873,9224430485583491883162),(888,827011049595584431782963568654),(902,114852675792881974466011165),(915,968387729405624455),(927,2535600816102142132265419658395682),(929,1116992771535577142),(931,15089733922307694616582),(932,1823994135250690054),(933,1666400589724794962),(934,100067437764751),(935,38689205292380282576674842),(1003,783705507583754289),(1004,1085463728873414798),(1005,14832836817),(1006,72543740526655808182812814),(1007,1117019159009239136),(1008,1117019161626460249),(1009,69518842983037269615321177),(1010,1117024659184681049),(1011,157234122457110),(1012,1288077325875019790),(1013,8670969627573977489550),(1014,132502896590990),(1015,3449209),(1016,12483035163),(1017,1117012018828288152),(1018,119311441690777),(1019,8191286724913870004363),(1020,36574175471427284195606553),(1021,999917878962192582),(1022,5111781293392251457495048880054304),(1023,194065949966350),(1024,1693423837025083496),(1025,8389599320),(1026,576514084792041504),(1027,2891904),(1028,576514084523606048),(1029,8855473062466563088465),(1030,3481959),(1031,576519583088295974),(1032,3088512),(1033,972895730972352647),(1034,1040449725315334286),(1035,8191331766408306016398),(1036,3022976),(1037,576522881690370096),(1038,3547423),(1039,1080949679992873053),(1040,3506304),(1041,2547840),(1042,1734183115005916004366),(1043,1288077326143643680),(1044,157234122457102),(1045,11142315338119512449038),(1046,136355079839911),(1047,13577348635934796931113),(1048,8486322025257252274310),(1049,72846340956976084959158406),(1050,1288082823433101326),(1051,139105000128683),(1052,112443752373287389384835154),(1053,103914385932346),(1054,3514721),(1055,2744448),(1056,10589007612394074669088),(1057,194069976989770),(1058,2842939),(1059,2580767),(1060,4722929499349023416349),(1061,247613398103517356856889901090),(1062,1040449725382910154),(1063,15906341024),(1064,139104999932064),(1065,1040432131049119914),(1066,3481903),(1067,3449175),(1068,2810143),(1069,3247018808627060539418),(1070,391843407506702362),(1071,262466865186225991416331493382),(1072,2482304),(1073,4722830383871055749134),(1074,3547439),(1075,12617900192),(1076,16979976352),(1077,1040432131183337622),(1078,1117010367546597430),(1079,316941969755201819257287737366),(1080,3416445),(1081,103914116956214),(1082,14315123807345938333762),(1083,1139548157229023386),(1084,1004406083547447435),(1085,139100771664026),(1086,1058448728581857446),(1087,2213875031463086571546),(1088,1414163272303042586),(1089,2892111),(1090,3416411),(1091,8191322757010028044430),(1092,190221686333466),(1093,2744607),(1094,16644055165),(1095,16644055153),(1096,136351656714294),(1097,87969252507694),(1098,16980517024),(1099,67103057766500568564629638),(1100,3247018808625516978190),(1101,1085481871218172070),(1102,13208413754460270542886),(1103,128649773473888),(1104,10469769243),(1105,136354877939814),(1106,932347939015483531),(1107,1771099121151471960078),(1108,1117025214578606256),(1109,70370891841550),(1110,16644964481),(1111,896312544523829383),(1112,16912711773),(1113,968389382498336903),(1114,137454725710013),(1115,131955691233424),(1116,194074204438542),(1117,309519165923766777377276010522),(1118,70730351734181270345859210),(1119,132502963200105),(1120,11745411214),(1121,1711436585998450748),(1122,8633913996085943459883),(1123,1126003273486385203),(1124,1855553423341846616),(1125,2028404386284037923460473700827142),(1126,3652689535766555082758),(1127,2170465435547780508135207559380998),(1128,1896143544818540660),(1129,1693423836756377685),(1130,1693419988130209817),(1131,1666400589724663858),(1132,170428262178838),(1133,9150422825756194070571),(1134,132505379938511),(1135,968388282986668167),(1136,114852675792886373586575389),(1137,9224430507023431590027),(1138,1126029114626760843),(1139,8892393606303452627088),(1140,1139543212648317098),(1141,96218408665131),(1142,1139548159443116093),(1143,118761685901513),(1144,1666385743700254775),(1145,16645005529),(1146,79171280035855),(1147,1139548157295632477),(1148,8855491064220957352039),(1149,3416427),(1150,2434166483349566530422012729810991),(1151,1360184397399375886),(1152,9335178537559156818107),(1153,1135020363916157006),(1154,1139548161054572731),(1155,7707845544853093525944491200749654),(1156,13577366650333239574576),(1157,1040449725315760270),(1158,999917328870465671),(1159,12617777297),(1160,1085485721589465289),(1161,9150670557827942711496),(1162,262466865186225991416331452422),(1163,100615380688935),(1164,102265050841115),(1165,1139540462862303419),(1166,13872528070710125060121),(1167,12483526683),(1168,14832787611),(1169,720662262378037388),(1170,720662262378037387),(1171,14228807835),(1172,8523373161384344993938),(1173,8191322758658691088530),(1174,1130521717258764434),(1175,117659959230487),(1176,13577312604388663763017),(1177,819734300642893839),(1178,819750799357165583),(1179,10589007612394074734624),(1180,38689205310397979621040150),(1181,1288077324331466777),(1182,1085463728604979342),(1183,576514084792107040),(1184,70374918864922),(1185,576519582350196815),(1186,68725986967626),(1187,247613398214211335395356065798),(1188,247718872373968910),(1189,247725469443735566),(1190,34155733468823776722681870),(1191,73752592532275843088703636),(1192,13356005721448725102666),(1193,1121528813870252208),(1194,1139548159443837116),(1195,1558304301116940317),(1196,16175136976),(1197,38689205292379183065022478),(1198,1288061931168702486),(1199,1040449725517127830),(1200,1558314197057093658),(1201,67103057766500568564818064),(1202,38689205310397982976507930),(1203,576504186167099418),(1204,1139544862318485724),(1205,1288061930698883089),(1206,1040449725315375251),(1207,247725469443768342),(1208,13577312604388730871887),(1209,576514084523212829),(1210,106390195037559123547332640),(1211,235851150450710),(1212,3408000),(1213,4722929486155286315037),(1214,1126003273486385299),(1215,1612398074985767010),(1216,1288077325875019805),(1217,11585118287070851620893),(1218,576493741612089370),(1219,576493191252230170),(1220,70372435574806),(1221,999917878962176135),(1222,8191286724913869807751),(1223,76473708761179823231574216),(1224,576490992228941846),(1225,963872585039691799),(1226,1914089222441812010),(1227,76170222387182869926314070),(1228,109110167356652005697847362),(1229,1139544861982654621),(1230,100067236438159),(1231,1288077325875019802),(1232,12617654305),(1233,8523413676186859257991),(1234,8560329705974331457736),(1235,9150666051479267770566),(1236,1121530463808970968),(1237,11879473295),(1238,172627285393450),(1239,972895731106103367),(1240,157232310493198),(1241,2028404386284037923464322595741730),(1242,190221686227003),(1243,139100771582097),(1244,7302553858654636807934968194465862),(1245,316941969902744246100085178385),(1246,132506722107537),(1247,576511334804840477),(1248,170430141227058),(1249,8191327264457341853834),(1250,9224435015574619799756),(1251,8634116676221453066444),(1252,1117025214578606255),(1253,2951834876848168452110),(1254,1126002723126485146),(1255,2914918868503589240846),(1256,70730351770212816748380361),(1257,1040450275608510671),(1258,1121528814205984976),(1259,1288072926284955665),(1260,1950085030084952078),(1261,16175169744),(1262,8634076139976448901318),(1263,2973824),(1264,941365585442832528),(1265,1012721393541574235948188811274),(1266,16617114724944771795730637837180223498),(1267,11812470941),(1268,2842752),(1269,1558314197728223261),(1270,98416425255046),(1271,4169319985712998858769),(1272,9224214310052397531275),(1273,190225914150986),(1274,139104060407995),(1275,4722929494952654798896),(1276,70370891874326),(1277,576529479565582396),(1278,11812470845),(1279,132506721845329),(1280,170428262178854),(1281,1067423488820543580),(1282,1053944573828915243),(1283,139103993299101),(1284,157786093273114),(1285,4722929496602325114972),(1286,74961592138862365900980370),(1287,576511335341711389),(1288,968391031765778567),(1289,70374918905882),(1290,576529479901216860),(1291,265742616732319766),(1292,83021718093850),(1293,9335178535359059812509),(1294,108208048433055081739894822),(1295,96768767647783),(1296,792729753094414482),(1297,307042983687564127608225726498),(1298,1540279456911474713),(1299,247614305093061503154592694290),(1300,139104597409979),(1301,70370891898894),(1302,277331515939669829996165791810),(1303,9224218816399394660499),(1304,576504185160417297),(1305,10551893426970166534161),(1306,1040455773166624934),(1307,12550799520),(1308,16174768288),(1309,190221686292539),(1310,563012083009781840),(1311,1558314197057093691),(1312,1666400588180938805),(1313,576508583206920206),(1314,2068998919981883390543564107759622),(1315,75264524642109967228846280),(1316,999917878961135639),(1317,132506923630768),(1318,157240296693792),(1319,190223900885021),(1320,8486186851289478258711),(1321,66498742345056558871937164),(1322,69823804979453883109982342),(1323,14462706768234112671750),(1324,69520097640890996886749318),(1325,508960090381549647),(1326,999917324843294791),(1327,886432171481282684979732340834),(1328,1630361895557636173),(1329,132503768924305),(1330,255045873673483133110011969546),(1331,1666395639640449079),(1332,14020088512500718198876),(1333,9298276032309361516649),(1334,1139548160517701789),(1335,1139548161054695612),(1336,9224214310052061986962),(1337,1062978720112394410),(1338,576514083986341917),(1339,139103053611165),(1340,132506923434129),(1341,576487143736950822),(1342,1612347497450889254),(1343,9150634525731852050582),(1344,1139543212648169617),(1345,127558852821063),(1346,114852675792886373922201692),(1347,13060772240176380764199),(1348,127008760782983),(1349,190221350682683),(1350,1134986279055695888),(1351,999917878961135687),(1352,15772115098),(1353,1035927976296177703),(1354,139103993299146),(1355,134698765328472),(1356,1292591922296774670),(1357,13282196222757367775281),(1358,1044962122311057582),(1359,2068969203979630533421375311396870),(1360,1288072928097067030),(1361,563012083009773610),(1362,136903762043084),(1363,136903761952921),(1364,1135044011470029001),(1365,1666395640982986802),(1366,12987016787981905813536),(1367,139104865837243),(1368,9224218816401273938090),(1369,1126003273486483626),(1370,70376529608786),(1371,113259361722383),(1372,576504186167099414),(1373,85220741349398),(1374,1540279456911474743),(1375,16980467934),(1376,927843788289327131),(1377,1080966175620202523),(1378,106390195055573522660458525),(1379,1126032413766205610),(1380,131951865233435),(1381,391843407506702350),(1382,12322934001327489499150),(1383,9224430507024572563610),(1384,19949416053143155257720838),(1385,103915661418662),(1386,9224218816401273733266),(1387,6936818044912077586578),(1388,9224218816400871252138),(1389,127008760971335),(1390,1139548161323139260),(1391,1139548157229056170),(1392,1139547061341700271),(1393,1126002722925133966),(1394,1080977169931051089),(1395,138548934877277),(1396,1117025214511497392),(1397,9150287705671201398812),(1398,102265051127866),(1399,1860030631871332366),(1400,1504261104783188038),(1401,1504261104783187982),(1402,1504311682250915854),(1403,1035927977034801206),(1404,9335178530960275210428),(1405,1139533315298623659),(1406,15906234534),(1407,9298086833846011830353),(1408,111225898316026438285582384),(1409,1121528814205984944),(1410,576504738070741006),(1411,576519581544865806),(1412,96768768688143),(1413,1558304301116940314),(1414,963849490866233359),(1415,13355929156955920621615),(1416,16913465473),(1417,100953939941889616323723278),(1418,117657945710681),(1419,136353804386393),(1420,132506923163790),(1421,190221350682650),(1422,1135035757279961163),(1423,1053925882802675799),(1424,16443400338),(1425,74962293209700666021634215),(1426,9150670531986265079983),(1427,8634076139426289926282),(1428,8855364996965891448886),(1429,927841582420713487),(1430,316942876781513329819408138269),(1431,316946805790526174148079861774),(1432,7600761199081552486428),(1433,13208337187767973437478),(1434,114912791191690),(1435,8523413690482456576143),(1436,16846184619),(1437,138554170392762),(1438,927820695659610193),(1439,1932161894329286678),(1440,1135024761962668118),(1441,1630361895557521450),(1442,7711635318310874202246),(1443,9039904513996642492566),(1444,85772309971079),(1445,1139544860908814523),(1446,8892272009660383592600),(1447,1139547061005811899),(1448,203417436569687),(1449,1139548161323180220),(1450,1126030211588513970),(1451,1135039055613829232),(1452,1116978477884440669),(1453,13872528070710125273191),(1454,1666385743230418971),(1455,8191291231260195799175),(1456,2535590908651896467661003906416674),(1457,106390195001530327400448017),(1458,842270998262947987),(1459,9663946777),(1460,1062978719843836074),(1461,9335178537555935584433),(1462,1126029114626941098),(1463,7711666852854114631814),(1464,576504187979350030),(1465,70372703862798),(1466,576504186972405777),(1467,8486430115490425069607),(1468,139100771729578),(1469,9187564043226314096814),(1470,4722848400468588486670),(1471,113256879095883),(1472,3947868970543292350481),(1473,1396172513293557807),(1474,1288082823701717009),(1475,576514082577178641),(1476,132506722099345),(1477,34155733486838173420224534),(1478,28455182449),(1479,1504245711217672239),(1480,170430141227046),(1481,1288061932712206361),(1482,968358042658816138),(1483,113256140496911),(1484,14942159963120948363279),(1485,103365838373009),(1486,75564800543959785655361706),(1487,1288059732145324039),(1488,130307631538351),(1489,1666390692912054322),(1490,1288055334098911249),(1491,1288061932175360017),(1492,9335178533710866120880),(1493,114852675792889122701271100),(1494,563016481458937944),(1495,12987070839973862440977),(1496,932341891634380939),(1497,170434436194342),(1498,1121528813869990059),(1499,563012083009732650),(1500,995365892903338016),(1501,4722803382616336891921),(1502,11812446361),(1503,96768768688167),(1504,70372703862806),(1505,1139532215988355272),(1506,11745337497),(1507,2213875024314650247182),(1508,4722929486154749444125),(1509,64682143544355127275266065),(1510,32040297805993101930856482),(1511,9335178533707644797085),(1512,1292591923102081053),(1513,126456052375695),(1514,1558298802887548957),(1515,38689205310397981433004054),(1516,32439284269078),(1517,9150548914451669524596),(1518,576493741612130330),(1519,74961296707188075134681120),(1520,891425031574052344718489354278),(1521,1396146124410445865),(1522,767614100285683728870908674075),(1523,1139548161323131068),(1524,576519582752784426),(1525,1396172513025081391),(1526,8195009592078263245186414760230946),(1527,1010267275345448851108805279782),(1528,1288072928097067040),(1529,37782510927656667318583313),(1530,563016480385064992),(1531,78623671582742),(1532,1004420376393031823),(1533,1126030211588513946),(1534,137454859804826),(1535,9297861645066738270240),(1536,1771099121151471960081),(1537,188022327369750),(1538,3288653839),(1539,936862535503691847),(1540,576508584750481434),(1541,136905372786877),(1542,576504185160384529),(1543,190223900925981),(1544,138549270880343),(1545,932341341542989959),(1546,4612231007313982652445),(1547,74961001451192103322517526),(1548,7140022271285145518106149774426129),(1549,131950053400672),(1550,102816082436238),(1551,1288072927291637782),(1552,38689205292383032899272733),(1553,6715317474747333926944),(1554,1080943082922696719),(1555,139104395854000),(1556,76473782548146221928120477),(1557,2596396046594157233916535447486493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500260,get4 s2500260 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500260 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30b63e885010f99 0x30be37385010dc9 0x111454bca970b21 0x1024618c599127e) (w 0x1e1c39a8b2c9867 0x1d9261ac71f0f76 0x2d5261bc6d5070e 0x15925aac5990522)) (q (w 0xf744fc4c398812 0x24e21eec93f1042 0x10dc1f14939889a 0x208449f89f90c96) (w 0x16640eb8ab09877 0x30f61bb88089563 0x30fe2cc829117f5 0x1a22620cae51011))) (q (q (w 0x31162cc8c438522 0xa4461fcc3f1201 0x26043914c478b32 0x166461f4c498ece) (w 0x312e0698ab8987f 0x273a626c5991565 0x1c524e7c07d0622 0x1dfc39687931856)) (q (w 0x112c3e94c4f8eb2 0x314e22586ea98a3 0x4b25fec59917f9 0x14ba62ac09d00a2) (w 0x280e316836b1406 0x313262bc2e107f5 0x11345e84c598392 0x2b243e5807d02a6)))) (q (q (q (w 0xe542324bd18e42 0x113433244658a5e 0x116c22b862a8ccb 0x31141e9846488b7) (w 0x8642cc84270a1a 0xaa44a18786884f 0x316e40e89b088cb 0x1cb43c98b2d0e29)) (q (w 0x48c1ee4c5d8efe 0x1dcc615871098bf 0x31863aa872b0ed6 0xf76388811707b9) (w 0x178a631c1b5130d 0x6d433345e3822a 0x1244246856098cb 0x31a62f28ba698cf))) (q (q (w 0x13bc113858913c1 0x2fc2635c5990a02 0x4743104c6d8bca 0x15f41978a2c98df) (w 0x31ce5588b5498e3 0xe842da80e107c5 0x150c2b082ed0c56 0x111422484470b22)) (q (w 0x24fc40487ef10ae 0x48463ac5990d8a 0x22ac40e80e502a6 0xc9c2204c778bd2) (w 0x11244bc8805110a 0x71e0e3827898f3 0x2d220cbc12b032d 0xd5c2974b498006))))) (q (q (q (q (w 0x166414781c686af 0x16244f0852e838f 0xc002813293c3 0x31f6314876898f7) (w 0x255263fc1230ea9 0x255614d859908c6 0x2fd63be8bf50ef5 0x32063ea844b18bd)) (q (w 0x31d603c807518e9 0x197a641c8db0f99 0x173c0744c85864e 0x173e43081f481d3) (w 0x21860bb817503e9 0x2b6a2fec5fd0491 0x2dfc26f83550902 0x10a421f4c878f22))) (q (q (w 0x63c59944298882 0x75c55882749667 0x2002558c5990a5a 0x13d43cc4c89895a) (w 0x6d45a14c8b8f2e 0x1ef43c4884a991b 0x1ae44614c8f8e6e 0x112c3e7460f8c1e)) (q (w 0x16640e984ea9187 0x16241e98bc29923 0x2f0e2cc858f0b26 0x2b72649c22910fd) (w 0x63c5c84c958b32 0x61447f80a0992f 0x68c2558a89003e 0x2860c28ada803f)))) (q (q (q (w 0x255a47fc1b51359 0xe9c29949ad889a 0x48418b84428a67 0xd5e1ab88b49933) (w 0x2b7264dc22911fd 0x57c3884c9d83ba 0x32860c78a7c993f 0x1ddc3b18b830f85)) (q (w 0xc4446784de9707 0x1dcc3bd8019096e 0xa9411582210eda 0x90c50082470932) (w 0x19c42dd818f101e 0x120c4bc88fb0d8a 0x1d5464687589947 0x25e447d84831946))) (q (q (w 0x1dd464d8760991b 0x1b142dd8b83191a 0x24025c1c9790c22 0x31ce2cc828d18e6) (w 0x22b45a9c29716a5 0x9646398b83191b 0x137a651c03b0b32 0x6d4114898716ba)) (q (w 0x25e447d86c50d36 0x1c7c0af8c3496bb 0x13e44d68724994b 0x5dc0db85b50c56) (w 0x137c26c80b30746 0xb2418889430882 0x120c4bc88fb110a 0x1c5227ccae7054a)))))) (q (q (q (q (q (w 0x13e4627cc4f02be 0x28e447c856289f3 0x1f3c652854502da 0x170c35587cd0f86) (w 0xa8c0e88c4c91f3 0xa2c653c16d194b 0x203c17484f89953 0x19c40c78499091a)) (q (w 0x23e465484830d8a 0xec65182591706 0x12bc558876489f3 0x31342b181d1095a) (w 0x1d9c3b488730a8a 0x2e0c12e8ca309f2 0xec2e186ab04b2 0xdac33e87c489f3))) (q (q (w 0x112c5838acd0d86 0x158c256807d0622 0x1f1c3ca87c90a8a 0x1aac31d88f909f2) (w 0x2e0c65185c30b2e 0x9ea27cc03b04b2 0xa2c626467d8b32 0x137c3b887190362)) (q (w 0x23ec5bf8b5d13d6 0x1edc2418979110a 0x1e443d8875d0f5e 0x13e6651803b09f2) (w 0x13e4439c2591621 0x243c37244f99946 0x56447cc16504fa 0x8a40918bf1130a)))) (q (q (q (w 0x1d8c2f4881d0eee 0x96464e4ab18f2e 0x16640b682990546 0x26b464d871096bb) (w 0x2214308803b16ba 0x326c3b64b8392f2 0x25e43088ab11706 0x26b43874b838076)) (q (w 0x22145c1875916ba 0x2ac601d8ab112f2 0x22025c1c11502a5 0x5b40918bf111f2) (w 0x1e5c3e785030e3e 0x170c35c87770ec6 0x20744bc88850c22 0x326c01d48f98bd2))) (q (q (w 0x5b400f86d69947 0x1c4415e836b06f2 0x1f44f5835506a2 0x1df43b6803b0622) (w 0x25e444286111946 0x165c31d85e910ca 0x1da41888a3e9947 0x23e465187550eb2)) (q (w 0x122401d8979110a 0x46a47ccab109f2 0x9645b54a3f8452 0x2ac614685990546) (w 0xc441a889ad1661 0x165c442863b186a 0x3132651cab712f2 0xa8c10181f10362))))) (q (q (q (q (w 0x5640b68c349957 0x2194144807d1956 0x7a61ac7970bd2 0xd541b58b31057a) (w 0xa2c03e89ad06a2 0x7e188803b194a 0x5640b681711945 0x21944bc8885003e)) (q (w 0x30d42cb863b0bd2 0xec24484f911f2 0x23e4654803b189e 0x57c62d8658803f) (w 0x326c3b848f9935a 0xec3d889790c22 0x2ac2598c01f0eba 0x27ac4d887b702b2))) (q (q (w 0x32a438c87b100fa 0x17a4442881d1662 0xec00f879112f2 0x1f2c1f087cc803f) (w 0xf843cd49eb8f9e 0x17041354b318f32 0x48c4d682290cb2 0x1d9c3bd872311b6)) (q (w 0x16844f58b5d04b2 0x169459885a70b4a 0x7c439801f0b4e 0x2c4430187d28cb3) (w 0x321a46dc5a10b4e 0x18ec33f81f5030a 0x1f447f861310aa 0x2cc611481b50f22)))) (q (q (q (w 0x2c442cf86030f65 0x2cc43b846038f6e 0xec32c87b10eba 0x2f443cc465989f2) (w 0x19943914b3187c2 0x5c455b8b310f36 0x236c4f58ab102b2 0xec2d385a50b42)) (q (w 0x13e432c8ca9003e 0x45c4f748db8912 0x1e441f087b30622 0x3252598cca90e32) (w 0x1b7c59888ad0a1a 0xa34558815902e2 0x196446d86030f62 0x7e24484f9003e))) (q (q (w 0x1dea27ccba70db5 0x180e3ba877916b6 0x26c232cc15f1855 0x1b3a46dc44d1082) (w 0xa8a558c15f02ca 0x260c3914b3182e2 0x260e3bd87cd0faa 0x30ae2d385a10fa5)) (q (w 0x30d63bc81b50f95 0x1db2627c8290ef9 0x1f45604c5b80fa 0x1e6410386da990f) (w 0x5b451987188db7 0x94c00f4a3382b2 0x1d645608bdc803f 0x2f743b44ac18eda))))))) (q (q (q (q (q (q (w 0xc2427784f30b06 0x48c33384410362 0x1ae441086570b32 0x19643884ca38b86) (w 0x1d54395876b0ee6 0xddc46d4ca39946 0x32a60af895c994b 0x166428289e11169)) (q (w 0x32ae4148aec93c3 0x32b641088050b7e 0x20a4657c9b10e21 0x2b9455b8cac9963) (w 0x89c2c48afa995b 0x22540b882a118d6 0x1f45824afb8a02 0xdac1848ac1160b))) (q (q (w 0x16644f38a79116a 0x5c410d82a304fa 0x27864f082a294f3 0x2c4445888411051) (w 0x1df460a877a9583 0x14bc1b58ac10e22 0x5b40ac8ab70a0a 0x9645888a7913c2)) (q (w 0x85c00f8afb0076 0x14b43558c8893c3 0x85c2828a798b86 0x2c444f087b70f6a) (w 0x278612c801f15f6 0x26419a80330731 0x12a42434033813e 0x7401380a305fe)))) (q (q (q (w 0xcc02a808f004a 0x7840ef88b51922 0x7c2cc81710546 0x2f9a00ec25913c2) (w 0x7c2cc8033852e 0x305438a408f84b2 0x2ac4582879b0f3a 0x28c204fc8ad15ca)) (q (w 0x1c6436f811502ba 0xc2404f87910ee2 0xec2cc8295116a 0x22b4656409f915a) (w 0x1b7c08a8a308147 0x28c3c887710e32 0x27c151815902da 0xec00f801d011e))) (q (q (w 0x7612c89e1115a 0x16640ee829d15b9 0x14f2047c259003a 0x147c29084bb0996) (w 0x1e6c3ce81871366 0x1dfc3c987590f32 0x7cc1a881770eda 0x1a4431d869b03e2)) (q (w 0x17a42cb86c510ca 0x2b9404fc2030076 0x27a051c03b156e 0x23c05187b3167a) (w 0x9941848ab7115a 0x7740e884eb0902 0x278401d8259042a 0x7600f8599003a))))) (q (q (q (q (w 0x23e145816d0545 0x7c00e828918b1 0x7e5e586dc803b 0x7204fc15d0e31) (w 0x784297401d84a6 0x2ac43fe40a38726 0x28c0938259052a 0x77e00e846b052e)) (q (w 0x6d40378123178d 0x1d743b886df01ce 0x49c05181df0f62 0x74235803b04fa) (w 0x196439041df853a 0x1d9439b87bd0f12 0x171c28a8582853b 0x102449f84770ace))) (q (q (w 0x170435586b91306 0x20842f485c3107a 0xa54458829d04b2 0x49c14b8c2b04fa) (w 0x132e62f8c608977 0x199a25dc46b0975 0x1edc0da81230b3e 0x12ec3d887710f66)) (q (w 0xec13e81df052e 0xe2c29741df803a 0x77c10b850d1786 0x5b430344bb803a) (w 0x24fc2048c808ffb 0x9640ac8b1117ea 0x22d623581270546 0x1baa265cab10995)))) (q (q (q (w 0x16844f5877d1702 0x86c55884cb0b4a 0x22c428988b50406 0x260e23581270ffa) (w 0x1c6414188730ccd 0x1edc0da81230ffa 0x12ec4c187b10ee2 0x12ee0ef801d0076)) (q (w 0x1dec374816518bd 0x163c22285431872 0x22b40ee821510a2 0x16640b682a304b2) (w 0x30cc6244667824e 0x9640ac88210b7e 0x1b4432c49838546 0x1b3c36a86d90dc2))) (q (q (w 0x1114367c805070e 0xa8410a88511562 0xec2cc829d1306 0x1b6412c88ac8db3) (w 0x7423581270cce 0x2762333c4bb03be 0x22b436f85e900de 0xa8c12c82150406)) (q (w 0x85436f46d982da 0x26ce0ac815d0546 0x209c2ee86111935 0x6d436c87191366) (w 0x199c3d8875d0ee2 0x7423581270076 0x1ba2333c4bb03be 0x1b9c62986e514d2)))))) (q (q (q (q (q (w 0x30ac2e186b90dd6 0x2fd441588c28db3 0x1b640b28c1900de 0x17a441e8865042a) (w 0xa8c12c82031042 0x132a36ccc2b02da 0x1b6445888b5042a 0x1b6623581271856)) (q (w 0x1edc0da859f147d 0x1ec43ae87710f66 0x1b643d687310f06 0xec0ef84bb0cce) (w 0x85c11341df803a 0x164c2c783d311ba 0x12ee2cc8501052e 0xd5a265c8730995))) (q (q (w 0x77c2cc82170a0a 0x199e3fe8357803a 0x49c45a821b0995 0x3082265c8b108d6) (w 0x132c01d46d982be 0xd5c00e81df0976 0x21cc5ee43578cce 0x228438c82830eba)) (q (w 0x199c1ab87710f6e 0xd5e0ef801d0976 0x12ee15185991939 0x22b42358983024d) (w 0x2d7412c84bb0542 0x308c00e8357052e 0x11ac09384bb02b2 0xa5c5ae8259115a)))) (q (q (q (w 0x314a25dc357003a 0x195c2df89b5170a 0x1b5c0b28bf48997 0x85413283090996) (w 0x55a132c8210b32 0x39c091821511ea 0x16fc132875d0ee2 0x96445681271042)) (q (w 0x5b414a82a304cb 0x77c00e846b0076 0x328a265c4bb06ae 0xd5c0ef803b1856) (w 0x9f425d84cb1162 0x22842cf8bdc8ccf 0x1d743b887b30f6e 0x12ec26583570cce))) (q (q (w 0x99445a466784fa 0x2f72132c8b108d6 0x228438c859f0506 0x1d743b887b30f6e) (w 0x12ec265866704ca 0xec00e81df06ae 0x1e043d0865883bf 0x99638b875b0e5e)) (q (w 0x26221abc25918e5 0xd5c0ef44bb918e 0x77c0b68a3886af 0xd5c2de8a388997) (w 0x132c01d826503be 0x964588801d08d6 0x59431444cb86ae 0x27043b4886d0daa))))) (q (q (q (q (w 0x1b740b28bae8cb3 0x87432c87ab0f4e 0x20f40e8821504ea 0x23c36288210b76) (w 0x77c144859904b2 0xd5c615801d08d6 0x2ac4367408f8996 0x16f414e82a3042a)) (q (w 0x77c144808f1162 0x132c1ab8c2b0076 0x132c615808f04ca 0xd5c01d801d08d6) (w 0x99610a8a36811f 0x1ecc0e8859f0975 0x30441448a390546 0x1d743cf87b701ce))) (q (q (w 0x16640ef8357011e 0x4b200ec01d08d6 0xf72047c27710f2 0x94c00e412d98be) (w 0x77e0b28bf2803b 0x1bd214ecbc10de9 0x30ea1abc6f917e2 0x1ea21eec40b01b6)) (q (w 0xa641ee84bb9862 0x132e0f3801d162e 0x1bdc3838c7518ed 0x132c37f86ef0df6) (w 0x79c00e8255162e 0x1b32265c29908d6 0xa8c0b28163042a 0xa6426585bd82b2)))) (q (q (q (w 0x1c8a265c1e7003a 0xf7414e46599272 0x1bb4226812c853b 0x1c5a096c29d01b6) (w 0x4b658b812d12e6 0x1c1a14ecabb187d 0x36c25d46679862 0x4b4146829d0cce)) (q (w 0x79c00e8255162e 0x1bb2096c4cb08d6 0x4b414ec16302be 0x4b60f3801d0996) (w 0x1e6a25dc217179d 0x2cbc5e844cb9862 0x5ca333cc5d00fa 0x1e6a213ca39084e))) (q (q (w 0x3292367c6f90832 0x1f9436787fd80fa 0x43c213866715d6 0x79c00e8c3f155e) (w 0x11fc1bb881e884f 0x32c42ed865d08f6 0x1a22333cc5d00fa 0x176c32e847b088a)) (q (w 0x199c62e807d1962 0x30b44ed46678b32 0x1c0c54086cc8d13 0xde43f286890832) (w 0x26b446d8aad06d6 0x176c442865d089a 0x1b3c03e8cb10bba 0x74213866715d6)))))))) (q (q (q (q (q (q (q (w 0xa7412a829703ce 0x2b92213c1e7003a 0x3114333c85102de 0x197423d847f088a) (w 0x132c03e81530bb6 0xa6461f810f0b32 0x93430e83fa8997 0xaf42c9859116aa)) (q (w 0xddc5568353088a 0x4ec51c45918b32 0x19742c887e5188a 0x54c2f085db0c76) (w 0x132c20086cf00fa 0x79c00e8c3f021e 0x199a265c2550532 0x166423d847f088a))) (q (q (w 0x199e0b7890e8b23 0x176c32e84bb0b21 0x48c3338ab702a6 0x12ee14c85990eda) (w 0x2a7a344cbf10dad 0x14840f984bd02ea 0x2fc43bc4521840e 0x14863fc852090e7)) (q (w 0x148443cc1230ef5 0x11c153868910e6 0x54c1a880d501ae 0x18dc348835702aa) (w 0x19743318865103a 0x199c2c88ae50cd2 0x1f414c81e7003a 0x164640e8bf08a43)))) (q (q (q (w 0x239a25dc5210975 0x2554333850d042e 0x12ee25d85218532 0x2fc4331c4190ef5) (w 0x1f321abc6cf06ae 0x111454a87030832 0xd4455683090622 0x199c2908ae50fca)) (q (w 0x18ec32e86cf0532 0x1f41ab85e10bb6 0x11b426584bb0d9e 0x79c00e823f04aa) (w 0x106436644bb884e 0x11f436783790dd2 0x16f425d44cb88f6 0x109c14c81e7003a))) (q (q (w 0x199c629412d825a 0x109e23f847b06f2 0x13e42358ba70db9 0x13e6235876c8977) (w 0x112c3ce846b0f55 0x12ec2ed865d08f6 0x148640384268977 0x12ec27cc4f90edd)) (q (w 0x1b3225dc5210cce 0x48c5d3893b0cce 0x55403786d68a43 0x179429089930cce) (w 0x79c00e84bb07b6 0x1c2420c87d48977 0x199c40384ca8a43 0x2c5c23585210896))))) (q (q (q (q (w 0x9540f3801d0976 0x178662d8cae8977 0x160a331c6630de9 0xc4424883bd145a) (w 0x1ae41758377054e 0x20144df8c7913f6 0x198c09182830b86 0x2bac290846b0d9e)) (q (w 0x22c40f3801d162e 0x95425d83bd97fe 0x160e22e87228977 0x22d638a845d0f39) (w 0x79c00e85bd0975 0x11ec2258afe8977 0x1cb401e48c788fe 0x20745f887150f3a))) (q (q (w 0x11a462848db8cd2 0x1482473c47b18a6 0x1eaa265c4cb0896 0x1f524aac7090816) (w 0x132c46345838b06 0x112c213879c8997 0x3152213c47b15ce 0x78c5a4897d060a)) (q (w 0x26f42978bfd03ae 0x11f43f2821506d6 0x199c3678ae7155a 0x742cc84cb084e) (w 0xc1612a84bb03ce 0x112c38483dd0f55 0xc142358b1708f6 0x201c0f3801d04aa)))) (q (q (q (w 0x109e40388e6860b 0x79c00e85bd0609 0x12ee5a6852e860b 0x95414482950779) (w 0xa5414e43bd860a 0xc140f3801d077a 0x1b3c1bb87e4860b 0x2f7a1dec47b08fa)) (q (w 0x58c36645bd9162 0x322c3ce466782ca 0x4b60968304918f 0x2c2a0ccc1ab0331) (w 0x3420d5c1530ca2 0x34609e814307aa 0x15820a1c44b17ad 0x1b143f786c30a2a))) (q (q (w 0x50e0a1876c860b 0x11fc1768999097d 0x174c32e8561005e 0x5542ef85db0fde) (w 0x298a1eac16300de 0x58c1ee46c382de 0x25f61f08b5292e7 0x321c0a849838aea)) (q (w 0x81c2fc499982aa 0x10c22fcc06f070e 0x20744cc443182de 0x112c5c549b38cd2) (w 0x22c44d983bc937f 0x79415081469367 0x21ca4e0c29500c6 0x32c2344c689040e)))))) (q (q (q (q (q (w 0x197440e864f0992 0x22c44d983bd0cd2 0x207446d85e08993 0x13241de82a90cd2) (w 0x1ffc26544c99162 0x1b3c0a147ff956e 0x1a2436d41438f3a 0x19a4432881d03e6)) (q (w 0x1df2344cab70996 0x17e437446db8246 0x148420c87e50f9a 0xce429748738cc6) (w 0xe4c10d89c7109a 0x26ce0378c5291b7 0x5124ecc4c107f9 0x1c5a031c29500c6))) (q (q (w 0x1b7401e89db8862 0x2c5c22581df08f6 0x1eac39787810ede 0x18a01ec16301f2) (w 0xff20efc9c100ae 0x8601c80210606 0x54403781230dad 0xae4219430382aa)) (q (w 0x14842818aea9383 0x10c4458847b0cc6 0x184444288710cba 0x1f40aa85dd0bb6) (w 0x58c07c87ff0286 0x253c26888328287 0xdac222889705a2 0x3ec23f847b0192)))) (q (q (q (w 0x177c2ed85d30cba 0x179418145d381a6 0x2ffa419c1630fff 0x2f0433148718862) (w 0x58c07c883310e2 0x24fa419c25501a6 0x2c5c36e8b4107aa 0x1eac3c087a10f52)) (q (w 0x124c51a816301f2 0x3e443943d58912 0x1e940da8a7a90e7 0x53c135494f8ede) (w 0x20742e08cb10bc2 0x10c427686690362 0x127c0a1832108fe 0x14b44af836b0736))) (q (q (w 0x85c28288a90a5e 0xbdc20084330572 0x31c10e83ff07f2 0xf411b8251000e) (w 0x58c4198255025a 0xe6a0a1c97301f2 0x162429781e5067e 0x85c28282950362)) (q (w 0x219440e8cb103ea 0xc862658ab70cd2 0x258c1fe83c511b9 0xeba19fc95f05ae) (w 0x694002890d1422 0x6140f38321067e 0x26402a84ec8643 0x794296829f0942))))) (q (q (q (q (w 0x86c03081cb0a0a 0xaec1d683fe80c3 0x14bc2968395105a 0x8403080090a0a) (w 0x2ba410d81a1072e 0xf40a183210436 0x25cc4198255025a 0x200a01ec0f902c6)) (q (w 0x1eac3d48061962e 0x50e495890c8133 0xf6096803d1675 0x1de20e5c4310991) (w 0x314c1c3806f1052 0x1794403847b08fe 0xfe42008bff0862 0x8dc12880c70132))) (q (q (w 0x25cc4198255025a 0x79601e80f902c6 0xc863d58b170c51 0x61434480910395) (w 0x3e40b18255007a 0x138c3f9884c8123 0xb5c1fe84c1078a 0x166c190809112be)) (q (w 0x25cc4198255025a 0x79401e80f902c6 0x1e9c4cb87a28123 0x1f4a0e5c7a9162e) (w 0xddc45a43959006 0x160a1cbc47b08fe 0xe5e23d8397072a 0x72a24fc07d1299)))) (q (q (q (w 0x694002802d0286 0x4b40f381e50122 0x3e44b9883304aa 0x21cc6204091807a) (w 0x58c12a803d0122 0xe5c20c85828287 0x9542188807077a 0x50c01e80f902c6)) (q (w 0x1b7422e89da8287 0x2c5c3d385f9127e 0x6963d5876f0f4a 0x50c0f2c2d713b1) (w 0x2440d28489025a 0x25cc4198255007a 0x1f420a1c0f902c6 0x1f5437487cd0bf2))) (q (q (w 0xe1c54641a58ef6 0x6941ca88090aca 0x2440b1825510e6 0x117453541a5807a) (w 0x1fbc2b2856700ba 0x6d43e744c98d8a 0x13241ca45e18efa 0x1f32264c47b0b06)) (q (w 0x2bac08a85831176 0x198c29084190fca 0x69421888070992 0x95401e80910286) (w 0x1b0201ec16301f2 0xb544d34091863e 0x1f420a1c2d70982 0x1f1c3e68c831546))))))) (q (q (q (q (q (q (w 0x68400441a58faa 0x2d7c52c44c1846e 0x132a11bc2370b8a 0x58c43885c5900e) (w 0xf522fcc0f904aa 0x9542898973049e 0x34c01e812d0b16 0x1a2646d809887ab)) (q (w 0xf5404c833f1469 0x25cc0f385f90d12 0x4b42c5848904aa 0x15922fcc0f9007a) (w 0x34c60b8ab91206 0x1ba2344c25502c6 0x24fc1bc85830862 0x157a2c1c79b1012))) (q (q (w 0x29fc10b858313fe 0x58c07c86890132 0x4b42fc825512e6 0x11ec4d981548b07) (w 0x21c407988070ba6 0x58c09681e701a6 0x155c07c89730132 0x174c53f89588ba7)) (q (w 0x160c404836b0132 0x3e409685f904aa 0x176204cc97302c6 0x1e9c3c7807d06ee) (w 0x10c440383968b07 0x3e40b182550b8a 0x50c19043978132 0xe5c190c58b0912)))) (q (q (q (w 0x58c07c812d04aa 0xe5e04c803d12e6 0x2a440e488e30011 0x20f421884c88b8b) (w 0x20f447382551042 0x58c04c83971042 0x19741bc8aee8133 0x2bac21884cb0dd2)) (q (w 0x1b3c03e83110cca 0x162c3e680f902c6 0xff21cbc419025a 0xe5c16b88db07aa) (w 0x3e42c58255162e 0x4b404c8401007a 0xc9c0238620872f 0xff415e835506a6))) (q (q (w 0x34c06a80d702a6 0x58c3678c1700fa 0x2c5c20b84110802 0x1efc39c878b01f2) (w 0x134434343d58832 0x18f41ea88ef0c5a 0x148458b88210b7e 0x3e4096839704aa)) (q (w 0xe5e04c840102c6 0xef2264c9bf0a41 0xd4c31b865d0896 0x132406983fd057a) (w 0x1f44367807d06ee 0x4b412a8521162e 0x1064200816301f2 0x1fea1dec3970132))))) (q (q (q (q (w 0xf2616b89d30792 0xc82264c2d707f9 0x3e409683bd04aa 0xe5c4b9803d02c6) (w 0x147c1be85348643 0x136c0f681e9093a 0x17121dec48309ea 0xef42e2c7cd0aee)) (q (w 0x3cc07888ab00f2 0x1a343e887bf01a6 0x19c44bc88fb0b86 0x1712078c3490d8a) (w 0x1a5c10e85410906 0xff41cf86b705b2 0x1a641ea80f107f2 0x20844bc85bf0c7a))) (q (q (w 0x9542908b170fc2 0x79c1cb8321090e 0xf40b180f9025a 0x106420b84110802) (w 0x232201ec9730132 0xe4c3cd40998b86 0x20745d38bf10dd2 0x14bc1b5847f0cd2)) (q (w 0xf843bd850d042e 0x28d446d833e81e3 0x12b404c80f081e7 0x260c0b1803d0a46) (w 0x48c50c40f1807a 0x1b3c15e89ce8643 0x48c19080f307fa 0x1f3458b840103ce)))) (q (q (q (w 0x4b455f848907c2 0x26e454788388643 0x179c15986770d46 0x19c426f84db0656) (w 0x25e436288fb0d32 0x320c19087e10906 0x144c2bd81e70cc6 0x1efc3c58b170802)) (q (w 0xf840968abf0f9a 0x104420b84191306 0xf40b180f901e2 0x7d40cc81f081e3) (w 0x19a42d988650be2 0xddc24f847f062a 0x35406b81b500fa 0x160c3b787a50f1e))) (q (q (w 0x58c39787810f4e 0x11fc45c80628333 0x18e5728173156e 0x29ba18ac9390e39) (w 0x1ff43914321852e 0x10ca19fc79b0fa2 0xe5e1fc83ff05ee 0x205a1dec4af0131)) (q (w 0x93c26943d585ae 0x166c2b9848904aa 0x127e078803d025a 0xc061f583010949) (w 0x27403485e51961 0xa8c03183eb8862 0xa5c2ca81e303ba 0xebc1cc83cb078e)))))) (q (q (q (q (q (w 0x18e09684c1141a 0xaec2888bb90b29 0x187414b8063075a 0x684010830105aa) (w 0x2afc244825509a6 0x22e40a24063825a 0x2b940b98ab708fe 0x78c0ee82a307d6)) (q (w 0xf441e683990b2a 0xe5c17b88f30572 0xa5c03183f907fe 0x122426981a10042) (w 0x66412a812d157e 0x25cc0b180f9047e 0xf455f849301e2 0x262010c49f025a))) (q (q (w 0x1ea44a788090a32 0x134c0f281850f4e 0x58c24f802104aa 0xf455f848912e6) (w 0xd5a010c0f1025a 0xddc367807d1532 0x9543f286cf0f9a 0x106455f816301f2)) (q (w 0x9540a18b1680c7 0x2afc244802100c6 0x3c401e80f9025a 0xce2b980328043) (w 0x26403e84af0f29 0x10c419f8cb1103e 0x202449f85bf15ca 0x1bc2031c2551042)))) (q (q (q (w 0xddc41080d30c7a 0x2c5c367807d1572 0x18c12a84010fca 0x3c40b180f9025a) (w 0x115c29a40638042 0x126424b87170322 0x2c3c36e85150862 0x23ec338838706fa)) (q (w 0x202449f84830706 0x1dbc3d289790d8a 0x6663d087a30f4e 0x27e445580790e8d) (w 0x20e41cf83f901a6 0xcac313862b0d4a 0x23ec34c8b0f09be 0x320c3e689790906))) (q (q (w 0x1f843c587390f7e 0x79655f8b170cc6 0xb564798b470ab1 0xc5217bc16f0281) (w 0x24fc32c881f077a 0xc0414c82f68603 0x3ec3ff810f0192 0x111441085d513f2)) (q (w 0x32aa064c163127e 0x2e41b2814500d2 0x78c34b83230186 0x8dc00280070a22) (w 0xa5c2228abf0b2a 0xdac06480d305aa 0x2084404893f0b7e 0x58c0968abf0332))))) (q (q (q (q (w 0x32612a834903ce 0x104420b841903c9 0x18c12a80c90802 0x3e409681e70042) (w 0xf42bd897302c6 0x4b42f5402181e2 0x11da010c03d0042 0xf6410883d060a)) (q (w 0x8437a8b870d99 0x1f2c5ab8aaa80c7 0x94c21880628193 0x1bbc37f8b2c80c7) (w 0x18c376829d0dee 0x1c1a031c2530042 0x3c6129802104aa 0xb5c37c837906a5))) (q (q (w 0x18f406983fd057a 0x2f6c41088ab0802 0x1b3403785451006 0x1c2409680f10aba) (w 0x2cb437640f98042 0x1bbc37f80f90862 0x1c0a07cc0210dee 0xe7c548853b0906)) (q (w 0x34c0a983f9021e 0x1a6441085bf1156 0x2e24366419992f2 0x1f403787050df2) (w 0x158c0cc84ad0fc6 0x170c5ed84010d56 0x3e438085451006 0x3c42ae8063025a)))) (q (q (q (w 0x1aa2078c0210e12 0x10c436640f98a8a 0x84078829d02ca 0xe1c36540f184a6) (w 0x240438284f3040e 0x95414685751306 0x8412980f100c6 0x1bb414e8b2c80c7)) (q (w 0x1bdc03186cd0862 0x8412986ff0dde 0x1c1420587a68043 0x3c658f87a480c7) (w 0x66637a840b0edd 0x78e376840b0e2d 0x1dec3ea85030e45 0x8de14a860683cb))) (q (q (w 0xc820e3c12b038d 0x168447043018ae6 0xc562d18b00860b 0x28b2190c46b07a9) (w 0x123c511433f891e 0xe5e23583c886af 0x232a1ccc577159d 0x15d45b543ad82f2)) (q (w 0x50e23581428793 0x27da1e6c5a512e9 0x86430f43d18b3e 0xfae14d8bce87ab) (w 0x1f1222bc37906a1 0x1d3a064c7d10192 0x29fc291449f8232 0x140e27a87b08983))))))))) (q (q (q (q (q (q (q (q (w 0x1bc3c88b890dbd 0x36c4ae451180fa 0xa0625682808a33 0xc5627a88190629) (w 0x283a291c4530d79 0x1f545ac877b074e 0x2cfc41045838e46 0x1e7c58b86fd01b6)) (q (w 0x174e1188b648b8b 0x176604c880314d5 0x1ed43db88b10d79 0x5760ae89b08bf3) (w 0x1712303c161174d 0x25722e2c2530042 0x1843db461d82b6 0x1712030c0210f6a))) (q (q (w 0x1f7c04c45c584aa 0x17641ca461f962a 0x18de13487b4872b 0x109a32cc19d09a5) (w 0x1eba213cb1702b2 0x19963db87b3175a 0x19de3b784090ee1 0x16f2343c8030f6d)) (q (w 0x564343842702de 0x2c5c31b8253162e 0x7ea213c15904a6 0x8ba31bc4e50542) (w 0x2b0c49d40018002 0x1a1a117c7a70e0a 0x12b4298836b1012 0x290c38346878132)))) (q (q (q (w 0x7f403486870f52 0xec10888a903ae 0x109c1298b1702b2 0xd6416f46878b8a) (w 0x2ce4544852f0956 0x8440fd81ff03ae 0x1a1c2cd803b033a 0x28da213c4270b8a)) (q (w 0x134a343c03b0412 0x1a1a344c19d0912 0x1b7a343c5c5084e 0x16f204fcab1013e) (w 0x160c58b8665053a 0x94c0e988530396 0x279a0e5c2090546 0x1a1c0e585838412))) (q (q (w 0x72e21385c50076 0xea2dec2090075 0x72c10b82a3164a 0x1c720e5c5c5084e) (w 0x20244bd880b02de 0x1c0428c871c884f 0x1c8a332c7a30eea 0x1ea4383877b0a32)) (q (w 0x1f2421387ae8d0f 0x7c38b442782b2 0x1edc20487aa803f 0x67456982a28d47) (w 0xc543d846b78412 0x1ecc3d787b50f6e 0x2eac3d843158042 0x1aa2360c7b30f6e))))) (q (q (q (q (w 0x1b2e3db85450fbe 0x6c29a46f18f66 0x84378472f8932 0xec378c0210f6a) (w 0x1d3e0ad87188e8f 0x1b2e3d986cb0f69 0x1f8e3e282070dc5 0x1fce45280890011)) (q (w 0xfe413980c51441 0x8240fd824f0496 0xa241ca84010396 0x16ba3fec7470382) (w 0x54c0aa80ab01ae 0x1240dd80690be6 0x254426d81fd02b2 0x120c27a81c10546))) (q (q (w 0x1c1c3e682090512 0x1e2c3ea87d10f8e 0x207447d87fd0e72 0x79c12e85e912f2) (w 0x2ae129858b0e8e 0xea0ddc7e1084d 0xc561018209062a 0x62627b81891095)) (q (w 0x3e4213c5210d95 0x1f941ca8253095e 0x3e612983950fc2 0x15fc53083bf16c1) (w 0x1ed22d7c2830e1a 0xa8c3748159175e 0x16bc39182950862 0x1e2c39c84b30962)))) (q (q (q (w 0x197424184f50f7e 0x2e3433f85c30d72 0x16bc5df84988b5f 0x203433f84db0362) (w 0x6945c684f50906 0x1f443e3877b0f9a 0x2ac18a80f90faa 0x6961c38c5281f3)) (q (w 0x1c6218ac41912f5 0xe1c36645af95d6 0x59c18a45f38832 0xc5614185f882cf) (w 0x1c8414185230e41 0x151440886028a47 0x212438e45f98156 0xff41cf82bd113a))) (q (q (w 0x7ec0c2824f07f2 0x1004378803b038a 0x17e45c685d9101a 0x17e615080f90396) (w 0x2ac2fc85230ef1 0xd5444e87948a47 0xff418482bd06ba 0x1a40c2824f09da)) (q (w 0xa8c0fe81fb03c2 0x1bc401d8209038a 0x121c5c6863b101a 0x3e429183950802) (w 0x94c1ca87e50396 0xd7629087b681f3 0x94c07c87d30bb2 0x12bc355880081f3)))))) (q (q (q (q (q (w 0x6ee0b681bb0b86 0x84291c5830075 0x3e607c81bb0d96 0x6ee12987e50ac9) (w 0x176601d80210f65 0x3e607c8b570375 0x1aac12984270acd 0x3e43e98a6b0b86)) (q (w 0x17a42e081e481f3 0x25e444285c30d72 0x1ba20ddc0f90156 0x5640b787b5175e) (w 0x1ba4303803a83cb 0x94c38384310b06 0x207432e81bb03ca 0x1dec3e885e90b86))) (q (q (w 0x2ae07c87d50156 0x20bc36082850b6d 0x117c34686b90c56 0x282c2e1841b0826) (w 0x1bf427a85451006 0x1c643d687830e62 0x1edc12980210f62 0x17642c5803b0042)) (q (w 0x2ac2c584890cb2 0x1c6418a877081f3 0x6ee01d80210f6e 0x18dc24440f981f2) (w 0x3e40ce859b0cb2 0x1adc07c41e58156 0xdea07cc0ab03ca 0x1e443d986df0fae)))) (q (q (q (w 0x843db81e58f62 0x1b7a18ac16f0076 0x1ec43c887b306f6 0x1bac0b08a3086f7) (w 0x43c1bd879d0e12 0x76c0e885d301a2 0x84151820304a6 0xa2c2c583150076)) (q (w 0x162c24481430862 0x34607c80ab0396 0x6cc13184bd04bd 0x20ac0f881530ac6) (w 0x1aac34c80d701aa 0x25e44558865103a 0x97e2a285e90b86 0x1bf436f87d700de))) (q (q (w 0x1eb43c187310f66 0x5bc0b687710f6e 0x3e4055849302b2 0x98e068803b0042) (w 0x79601d802103c9 0x1df4375820716f9 0x2adc3d981e50f9e 0x72c01084890286)) (q (w 0x79605580d10076 0x26ac1ce824f1419 0xbfc17e82a30952 0x138c4858361052a) (w 0x166c12982d70286 0x1f5c5b3825e849f 0x1eb43c187310dfa 0x94c249803b0ee2))))) (q (q (q (q (w 0x843d9803b0042 0xec0f2824f156e 0x2ac07c80d104c6 0x5845ba425f8396) (w 0x1df43ce87090dd6 0x94c0f2824f04be 0x72c05580f904c6 0x34607c843101a2)) (q (w 0x7ea07ccb750f21 0x122427281618412 0x7960ce86590b36 0x1ed2068c0d10156) (w 0x344127c7510042 0x1eda055c0ab03ca 0x5ca068c7530042 0x274426841e584a6))) (q (q (w 0x2d3425d85310a1e 0x944364827684bf 0xe7c29f821d0d2e 0x1514401840107f2) (w 0x22ac0a980d3021e 0x25e403785bf0d32 0xec01086df1042 0x72c0f2828b01a2)) (q (w 0x312c1fc41e582b2 0x200c12f84010f22 0x120c34c853b073e 0x1ebc3d889790a8a) (w 0x5c4068803b0042 0x5640f2821b02de 0x28e405581cb0b16 0x104c35a41e58156)))) (q (q (q (w 0x94c40185630dfa 0x14f426f832b0446 0x151424181b5161e 0x1ebc3c187310f62) (w 0x1aac010877101a2 0x25e434c88fb0b86 0xa8457440d18076 0x3460f280ab01a2)) (q (w 0x54c0698a7f0a21 0x1dc408a861d02b6 0x94411b871884a3 0x208412985bf0dfa) (w 0x34405580210396 0x34612781e50076 0x34c4ab80f30f21 0x1c6441089f90cae))) (q (q (w 0x12243d888a11162 0x344010858b02b2 0xb3a0f2c1cb0156 0x2c1c5b8863106ea) (w 0x4843c88b7f0b6a 0x35406b815301e6 0x1bc455881d01a6 0x1ec436f86fd0bd2)) (q (w 0x5bc0b687830e62 0x122401d802103ca 0x124c0e583db0b16 0x3460ac80ab01a2) (w 0x31a436f41e58376 0x840f2816f0ee2 0x3460ac80d10076 0x6ea0f2c2530df9))))))) (q (q (q (q (q (q (w 0x8dc05580d11472 0x280a068c0ab01a2 0x45c392872300ba 0x14c202ec8b11142) (w 0x27e41b580d314fe 0x84412f41bb8c5a 0x59c3ce424f8b16 0x1e6c3c887150df2)) (q (w 0x59e41086571616 0x59c3d881bb0f9d 0x22c402e8253049e 0x72c068858b0422) (w 0x9ca02ec1590156 0x92c3f9808d0256 0x7ec0fe85d30336 0x22a402e81d702de))) (q (q (w 0x2ac0688211053e 0x2cea02ec0ab1472 0x2ac068821115d2 0x2a24046405d80ba) (w 0x24c2cd8b39146a 0x75c0e9852f0546 0x6740fd81ff00a6 0x2ac068821100ba)) (q (w 0x12bc160405d8396 0x3462f5805c8157 0x1ec4415821511e9 0x59e43282030ee2) (w 0x2c3c24c85490311 0x120c2b184130836 0x1bf43d887df077a 0x1ed43d687830e62)))) (q (q (q (w 0x23ec3b887b30f5e 0x1b1433887ef12f2 0x34401d802104a6 0x178a0c4c05d157e) (w 0xef433241bb82b6 0x1b8a0e5c22f0d0e 0x20f430f83bd08d2 0x323a117cb171042)) (q (w 0x234c2a4880906fe 0x1ecc37384b5096e 0x2f6c04c822f0f8a 0x8be58b86c50fde) (w 0x1f443da84690dd1 0x2c5c0e5816f045e 0x208441e85bf02b2 0x1eca0e5c0d104a6))) (q (q (w 0x8be3e887a70812 0x21a2127c6770ef5 0x72e0c4805d0396 0x212a128c3bd0f5d) (w 0x15242a387330f0a 0x2642b283bd097a 0x24fc404832d0706 0x1b143f78c6704a2)) (q (w 0x5bc226872284a3 0x1ed449f84690dd2 0x944410883d02b2 0x152435a425182b2) (w 0xcb404c856511a6 0x170c49f88090d56 0x1e243e887c50f66 0x21a40ac82510e6e))))) (q (q (q (q (w 0x1bd2128c05d0312 0x34c52f425f84a6 0x16bc381895d0906 0x303429a42638802) (w 0x11e41fe8a6101a6 0x17cc36682bd0036 0x120c0b784970932 0x94c38186ff04c6)) (q (w 0x56420083db095e 0x16fc20a840f0832 0x19c44bc88fb1042 0x29d438e401b8d8a) (w 0x1f840b8816d1016 0x94420c825f0036 0x1740e58abf02b2 0x29341fe401b81a2))) (q (q (w 0x16fc3388497057a 0x1f7c24188210d8a 0x6c3b887af0f62 0x2afc0ac82510802) (w 0x6e068805d0396 0xaf42a089170939 0x29341fc83fd073e 0x1b142df86990ce2)) (q (w 0x1dec241882112f2 0x34400d87c70f9a 0x100402e81cb157e 0x1f9200dc15904a2) (w 0x6c43441cb84a6 0x1740c482510396 0x6260c288c08037 0x16fc0ac8a4d0981)))) (q (q (q (w 0x1742e287711042 0x34401d80210036 0x2b8400d805d112a 0x1e4200dc05d0036) (w 0x564244814318da 0x171401d80210ee2 0x6c55f80d10076 0xf2415140d180ba)) (q (w 0x59c15141cb851a 0xec01082970bd2 0x17455f80d10396 0x59e14b890e81a3) (w 0x6c55f868901a1 0x2fc43c840d180ba 0x17a440e8a4d01e6 0x8455f84890ee2))) (q (q (w 0x3442f5803b0b8a 0x22540ac805d0036 0x2d12079c0d100ba 0x225461380270126) (w 0x674255805303fe 0x34424480f30422 0x6e02e801b157e 0x301a013c16508d1)) (q (w 0x10c58d405d86d6 0x3ce057844281a3 0x16d2128c3091635 0x150212fc62b01a2) (w 0x2e8a131c17902f6 0x263c15d4277874e 0xad419c89128583 0xb0217ec9dd06c2)))))) (q (q (q (q (q (w 0x2722160c2b90716 0x74c47443158a0a 0xdd64818aaa86c3 0x22ca1bdc1c10401) (w 0xe765088005075e 0x90a1e4c05506cd 0x6b40c144278442 0x7360e6883088bf)) (q (w 0x11a63f386511475 0x11e63338b670df9 0x173a25dc0711069 0x21044eb44c1831e) (w 0xcec1a044e386f2 0xa5436186d48677 0x139628187b28683 0x432281c13102a1))) (q (q (w 0x1622288c0cd01d6 0xad407745478a02 0x16de423826a81df 0x17163c885a50f35) (w 0x6d464185a50f61 0x11e22e7c25d0076 0x2e6a2e9c1591736 0x45c18645d982de)) (q (w 0x17ce52787148bc7 0x13022fcc9b10e29 0x63c36a460380fa 0xde44dd46078dc6) (w 0x187e1cf89ae8c3b 0xfe41fe839f0ca9 0x1e442d0879c8c6f 0x196644588348cab)))) (q (q (q (w 0xb7616e819f0955 0x307a272c4e50f6d 0x5b412d466581b2 0x18760b2861c8ccf) (w 0x1d920f7c20303dd 0x1d92343c7c5031e 0x1eda301c7c50c06 0x307a344cc2b1836)) (q (w 0x1e6a098c0d90262 0x183c13346979206 0x1ad60fe803a8c1f 0x7f235bc85907cd) (w 0x714360c1fb17a6 0x1e741d385f28d97 0x1f9c48c45f38f1e 0x17fc0f846f182a2))) (q (q (w 0x1c362ba8ade8bff 0x1d463d587478382 0x4fa3a9c07102a9 0x105c315405f80be) (w 0x112423e478f8822 0x3542da47f386da 0xedc05986208ffb 0xf0405386208167)) (q (w 0xede2828b02814f 0x51a1e0c46b0991 0x22f41b44095812a 0x1b4e2bb86d28993) (w 0x268a016c02d0991 0x2841f341a18342 0x2862dd88570492 0x1ffe114811510b9))))) (q (q (q (q (w 0x110a400c4830f99 0x207441446518ca2 0x204606c8bd8900f 0x20662ef85bb11b1) (w 0x2c2a40fc2010075 0x15541ea482b8cae 0x20a22aac50d1336 0x2be2416c1230ca2)) (q (w 0xcd44e245018a02 0xbd425244e989d2 0x2ddc5c84833934a 0xb361d382cc9083) (w 0x103451248498c46 0xc642fb81bc881b 0x28ec22180490652 0x1a742e0865704d6))) (q (q (w 0xc6609185410d3e 0x1be2105c1c50415 0x192c1f345f784b2 0x16e62dc89788d3f) (w 0x113c2218c9918dd 0xb1c15f888508a2 0xc4432d89791286 0x12442458ab4857f)) (q (w 0x5dc0bd84de858f 0xb1c15282be89bf 0x23ec26f83a70cb6 0xf9a15fc31112f2) (w 0xb1e2218157069a 0x35c442841b0851 0x45c4fc89791006 0x14ba1a6c45302b6)))) (q (q (q (w 0x128452544df8726 0x212e0e7820d03f6 0x1c5c129815b0df5 0x56413281270862) (w 0x1b740b2879e90a7 0x744559485390a6 0x21c622587aa90b3 0x9e230ec3110c39)) (q (w 0x82456c42798516 0x1aea439c1c10512 0x1bea35dc4f50b3e 0x99438b81710bc6) (w 0x1e7c1c386dd0862 0x45c4fc45e387a2 0x229649788aa9117 0x992459c0c70469))) (q (q (w 0x99409348b582e2 0x1c5c2d3888a9173 0x24bc45c816f0f3e 0x222e4298127116a) (w 0x214c2ff81b11565 0x2c34093828d0aea 0x22d63a286dd040e 0x2acc45cc1d7169d)) (q (w 0x24bc12c88bb8aea 0x49c146888b116a 0x21662ba88589117 0x24ba323c5770c8d) (w 0x91c15186dd02e2 0x29ec3068203040e 0x167c3a2875b0bd2 0x180245ac88b0f56)))))))) (q (q (q (q (q (q (w 0x1b745868207070e 0x218a300c1710f3e 0xa8c1328203161a 0x18063a284af0c02) (w 0x2acc36288d10c8d 0x1d6c30087a31682 0x49c44587ab0b3e 0x22d2300c2590f52)) (q (w 0x7a300c6010362 0x7441518bbd02e2 0x158c25686471566 0x1e8c5a086c50fde) (w 0x9643d48601031e 0x167c3a2875b10a6 0x7e093888b0f56 0x167c42981eb1149))) (q (q (w 0x222c3a2801f0f56 0x191c14087a483d7 0x165c34881270aee 0xa0644587ab0b3e) (w 0x2acc0e485e30f49 0x17a440e81eb0502 0x1d143ad818f0f46 0x49c44587ab0b3e)) (q (w 0x24bc411824683d7 0x167c3ad801f03d6 0x49c144888b0f56 0x7ae1bb847e803f) (w 0x24ba140c19f1825 0x5c45cd45e3978a 0x214c5e589070dba 0x7045bc46018f3e)))) (q (q (q (w 0x1c5c49786010f56 0x90c123821d0bc6 0x16ec00f875b024e 0x170c35c87a50d8a) (w 0x7c2cf87508bc7 0x21ca2f1c5e3024e 0x49c00f85e30aee 0x7c0e081608bc7)) (q (w 0x7e2f18185024e 0x136a0b0c85307dd 0x13721f7c48313be 0x178e2cb867f0622) (w 0x49c00f89830f4d 0x7e60fc8ad88c03 0x254c0e0835903f9 0x1ea426284a5041a))) (q (q (w 0x13144d484fd0d23 0x1a4452344fd8f52 0x13f43d4856d1552 0x7c3d38601024e) (w 0x1a46108853089fb 0x90c10e816104e5 0x7ec0c281fd00d2 0x158c359881d0c1a)) (q (w 0x1eac2ce875b0512 0xd644194161824e 0x5842568531094a 0x84400f87a703fa) (w 0x2d040e0801f0f4e 0x586300812709fa 0x49c0e082110d81 0x5860b0801f0f4e))))) (q (q (q (q (w 0x7c3d3884b090d 0x58609381610912 0x2aca27ec28d169d 0x1224300c5770392) (w 0x1ace0938289024e 0x1e7c402898310e1 0x7c3d38853024e 0x2d0435446dd86d6)) (q (w 0x7c4ac87a68d53 0x1d341b347178dba 0x1ea425686a88e9b 0x7c3d38717098a) (w 0x7c3d381271306 0x1e943398ca08d53 0x14bc0f784ea8ce7 0x15dc2f488650a0a))) (q (q (w 0x1aa43d1818f0ce6 0x49c36e8717095a 0x1d1400f87a70eb6 0x1e7a0b0c6b302c2) (w 0x260c3d541ef8b42 0x1e9c093816103de 0x1ab4562401f803e 0xed40218620824f)) (q (w 0x31e426b89b5015e 0x16fc0a980110cae 0xbac08a89f91042 0x18aa0b0c805127e) (w 0x18aa0f7c403080e 0xa8a1b9c37306de 0xf843b443b583a2 0x13ae2d08bc889af)))) (q (q (q (w 0xdfe1bf838510e9 0x7f2339c2590e09 0x95400d46a98412 0x1ace2cc88728d5b) (w 0x1b763e784530e3d 0x2c4238bc0e70491 0x83401d4745991a 0x1d6e28688a88ea3)) (q (w 0x1a2a3d1c229130d 0x1a2e1148b93108e 0x2e723d3c59f1041 0x166410481c10512) (w 0xaac26c87868f57 0x2f45174823854e 0x25604b80949067 0x25e07386b70fd1))) (q (q (w 0x1ade3db8acd0f39 0x1b32423c89f0f5d 0x75404e484b8816 0x7562bb8ac6813b) (w 0x1eca031c0630f65 0x182438cae5167a 0x95401d8b11003a 0x152446740618f56)) (q (w 0x354417856309b6 0x1a34355867f01ae 0x1f7c2e1859713f2 0x1bf43d987b1108e) (w 0x843c187b50f5a 0x43c0ac84d30076 0x1d1427981cb0912 0x9545a78aaf188e)))))) (q (q (q (q (q (w 0x1eac00e82890496 0x2dc20e5c59912fa 0x104c4a388d70c3e 0x35434d84010836) (w 0x2ae400586c50aca 0x1bf43c880090a8a 0x1ed43d687310f6e 0x11e45888021156e)) (q (w 0x15942d781c70862 0x1bf43c88545069a 0x1ed43d687310f6e 0x184235803b0042) (w 0x1eac00e8231043a 0x72c12a8b11049a 0x1a5441e8bae8017 0x71e0e78b6880c3))) (q (q (w 0x22c20e5c3ef0f5d 0x285424481a1032e 0x7243d881cb0f6e 0x9d40d8867d0042) (w 0x139400582890b32 0xa2413a81c90042 0x9d20d0c00b0b32 0x2c2cc82891172)) (q (w 0x29e40d041cb84aa 0x75c01081cb0f6e 0xa242cc827503a2 0x72c58841a18016) (w 0x2c420d0c2550342 0x1ed401088ad1752 0x9d40e881d70342 0x95400585990512)))) (q (q (q (w 0x3252005c7ab0076 0x201c33141a1852e 0x2b942d2855f0bd2 0x1a40ac850d010e) (w 0x21a410481d703fa 0xc1c53b8a968397 0xd6c1af842f162e 0x5cc0e5808d08d6)) (q (w 0x13342d28599006a 0x8240eb81fd0a1a 0x2ac3b6403590d2 0x2ae3ba87790cc6) (w 0x21405585a516e5 0x66c0fe8069006a 0x2e840eb825302b2 0x21a41048afd0a1a))) (q (q (w 0x2c0d084f3052e 0x1c8c47c879a806b 0x66e0348431010a 0x686091831113dd) (w 0x1e6c23583dd0f51 0x7f40cd86e90342 0x75c45687d10f9a 0x2c3bd850d0a12)) (q (w 0x1c1c43481590412 0x166456e803504a6 0x24dc3574035852e 0x1e6c23587a9162e) (w 0x1ba4383812309c6 0x160c0ac816f02da 0x2c44005877b0896 0x5820cdc0350faa))))) (q (w 0x1ce43c587bf1622 0x1dec39187d50896 0x66c391815f0016 0x94c14e419b806a) (w 0x343 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(5,14966808759),(11,10847144907794660253719),(13,136354341511296),(14,14966702233),(15,14362787926),(16,100613904670767),(19,1585329197751664657),(22,70730351734161475378430087),(23,84628054184646193696653329),(24,65289410570967669760229511),(25,16980574443),(26,9335169516612449853537),(29,1425454),(30,316950433453554853059289120856),(41,96768768655499),(46,932356183070220359),(47,66496823744058005491163275),(48,13614260138479987195921),(49,1080981568514555993),(63,1582191371073917348503010435743750),(65,8523395675534191108231),(71,75566091820550744108662930),(72,8670969627573507727499),(74,66498631664601462463430801),(75,3210102802481504583694),(76,70376865202264),(78,7674638262215566803080),(79,10470162465),(80,1042415336882693115867868577814),(81,1085481322334781585),(83,16617236399593237087901235419493253126),(85,337599989490908799588583466238848088358944),(88,188022394642502),(89,16617236416925606785221221818539524102),(91,8117414157133615882380),(95,6936818044912077586583),(100,916151800548483178192161341490),(104,1558293301570953227),(116,118477903405421912725274630),(119,14832705692),(120,1053959970750283865),(121,1558286154745438227),(124,7600635071901156507665),(136,15089733908563463725062),(137,123615100178949695544115210),(141,21270183481367067735327128900281384994),(147,316950433453500801067063181341),(150,1004403330808291375),(151,12483526811),(152,2914833287466688184345),(156,1135043453593067613),(161,9150666051479267893455),(174,157232109068302),(176,2596396046595116514154561315012637),(179,16979853457),(180,576517383058546767),(193,1819509228529057826),(196,11745214503),(202,10846928735012546469894),(203,102814874558598),(204,7896044216647773003834),(205,9150589463893900197985),(208,100615783718945),(209,8523413684433464967302),(210,9297807593624872656977),(213,3948017606372419125262),(214,13208413748962376736809),(221,576493189842804750),(222,1342130966160039946),(223,1342130966965346314),(227,1062978719843836079),(230,69520134529876093897367686),(234,1085496717980688554),(239,1062970468875796619),(241,7895909108658951888924),(242,12281708568),(245,106390195001530327132397600),(247,123314123386405015691821122),(252,75564800543955937297490063),(261,129204361502862),(271,11437247068317661093903),(275,1139543212648169648),(279,1117024663345430617),(283,16174547101),(295,1117010367815032890),(296,190229135417370),(299,61479310120979048118855463603131711554),(303,3858165046749624543627380540409872119138213894),(304,70370489188366),(305,24830951459),(306,12550668433),(308,9298275971834409844768),(315,1666390692912095282),(316,1126002722589614234),(317,137451504287898),(320,1040445325121503367),(334,85772108308513),(342,6715299437805748617230),(345,14794739153262386675778),(351,576529478961520719),(352,76473708761179823164465352),(353,188022394642454),(355,856757880894989669439354650646),(357,12027664488512367419398),(358,103375185313602399407554632),(359,12027736550504451858438),(361,8892371093803075444872),(362,1117027412662214806),(366,1040455773166362759),(367,8523413693231168536710),(369,1139548161054712028),(379,8117414155484147122321),(380,1085489569880154254),(382,614091105900292574227858055366),(383,136355549880529),(384,16980541675),(385,10552375358860546015254),(386,14020088509751603503133),(389,1612416766616059942),(390,1288059731944095769),(391,66498926812497295967461516),(394,1117025214511497391),(396,32040150150964174559526958),(400,8523373161384681005198),(409,70376529518642),(411,121510599155912),(413,132505983885488),(415,33853944816845430664527938),(416,1085467576290951184),(421,111225787599529900205940815),(427,37480832969660159670681634),(430,1135043455740772441),(432,1139543212648317117),(441,123314603015258981840576578),(442,916151798998420677817390448690),(445,102816082608270),(447,117269494288329120636485649),(454,579423041480217957366827696266),(455,132502963167313),(456,116562259992721),(458,76171477301772560941129816),(459,1103508916796055759),(460,1058470169796755610),(462,118211392749703),(464,247614305056154502556540813318),(470,247607957310063223078670909446),(474,12617867424),(475,1121528814138876080),(476,112443752373287389384572978),(478,576527280341049432),(480,1040450275608486038),(484,8191291231262612177035),(486,12987052816778052313120),(487,1139543212648243404),(488,563012083009585200),(490,136905372631185),(496,16980582641),(498,576509136654090295),(500,977399330801049742),(501,1139548160852885661),(507,67103316034431699526033555),(518,1540297598853333017),(528,136903627759817),(531,170427993727014),(532,856684733725530249477381898246),(533,136354006221005),(535,136354006220952),(536,1286289),(554,123315045737123898500644930),(555,12322861933837510909966),(557,123314123386407213708361757),(559,8194979881517209706587076493213730),(562,1053912687723536451),(563,16913244316),(564,414376249654509590),(572,10201727009),(578,194620672491619),(586,14351864157160289263626),(591,38689205292380284388638749),(593,128106460790951),(605,10551974502760118951953),(607,13282160193960348811304),(608,4722830383870988599310),(609,13282196226605859799080),(611,936862535235256395),(612,8634076139426088599690),(613,7140032177226189380179675566579744),(615,9187577558973267247304),(617,1117024664487215270),(619,1121528810581229622),(623,1085497266461343889),(626,1135039063197065312),(627,9261323982526869790862),(628,9224435015574619824334),(629,563003285104230429),(632,8670987641421523443850),(636,1004404977257005114),(638,139104865845435),(639,1639378441600868428),(640,76473782548158866915918012),(641,247718872374001686),(648,65289927079803932852248712),(652,10551929455767185498137),(656,9298275989428407902297),(657,10738704430),(661,116009685147786),(665,12766687180663011598369),(666,247614002861602096447494873094),(675,1139543212648112304),(681,13724936103172250435636),(682,9335174030108822577297),(685,16913440979),(687,544988887132012576),(690,70376865300568),(692,896335691500381770113010188303),(696,6973711533054597242934),(705,11745362077),(706,9335174029561080512725),(707,70372704051238),(708,132506990485680),(709,15772401851),(712,1950102073320529952),(715,3473536),(724,14351864145614343323654),(725,1044962122311327951),(726,14499438098204019736582),(728,1747451634491129890),(729,14942159955973048975366),(730,15089733908562725388294),(731,1292565532004139034),(732,70376529477682),(733,3449143),(734,1450030),(735,3514655),(736,3547451),(737,3383424),(738,136353267327054),(739,138548935098401),(742,3318037),(743,9150638998538911440939),(745,103365838307361),(746,3514649),(747,3547417),(748,103365838348433),(749,3383583),(752,9298212957725321977899),(753,576520133112619050),(754,2351232),(755,14499591248083033849922),(756,3539072),(757,16980361403),(758,3186983),(761,12766281923774676959310),(763,136903022723096),(764,10552465437452243566606),(765,2973999),(766,16624574905800796888285198),(767,1771099123350495215630),(768,129205234262198),(769,594280738806801738289658585130),(771,8486322008206566809616),(774,3547447),(775,37783396389387154447810586),(776,3416379),(779,13208332681418425950255),(782,4722848421362262466577),(783,972895727079022663),(784,2028448957264014187361744988487686),(785,3187015),(786,14647165200672710262850),(787,14942313105852063088706),(788,68725987016736),(789,15052993570294320398402),(790,68725986951200),(793,262473514573395310948597170186),(794,109411071762566),(795,549710667369743574252695142414),(796,3837386676579804241942),(797,3481935),(798,3514703),(802,3383639),(803,9261310487121888723118),(804,38689205310397983312052246),(805,3514711),(807,3383643),(808,157785422118938),(809,247725469443760142),(810,138552290582606),(811,3514715),(812,1508759205174255630),(813,4722758341122505392198),(815,262473514573395310948597170203),(817,9150422813660022513722),(818,10551893424772149936153),(819,136351656976541),(821,1117025214175772872),(824,3449191),(825,136905304703000),(827,963872582959571002),(830,122608097312922),(831,3481963),(835,8855473083357954695207),(836,16913399937),(837,562982392705556505),(839,8191291231259122057351),(840,132506722107567),(841,12685009038),(843,1135043459364593742),(844,3416435),(845,3449203),(847,1932092074401251350),(849,1135024762164027481),(852,11745443982),(854,14899667072),(855,1288077326143455257),(857,14966808751),(858,96768432914478),(859,100954604024644386245132302),(861,563013732679901244),(862,68727597662268),(863,113809252556943),(864,1035927981665935530),(865,132503768899729),(866,3440768),(867,9335178537559492624589),(868,1130522268155568263),(869,1058472368484516015),(871,9150512885652569923662),(873,1058448728716075162),(876,4722803380417850695709),(877,138550948364315),(878,1135035759427666013),(888,1288131758478589974),(902,139100771762346),(907,1396163716932059174),(915,968387729405624455),(919,487301631484064890391735115939970007236679),(927,2535600816102142132265419658395682),(929,1116992771535577142),(930,16779247745),(931,139100771762351),(932,1823994135250690054),(933,1666400589724794962),(934,67103057766500569101770919),(935,85768349687833),(936,16174686254),(937,1288072926284922897),(941,1139547061341700272),(967,123314123386405014953541657),(977,576493191587774490),(979,28723617905),(1003,783705507583754289),(1004,1085463728873414798),(1005,14832836817),(1006,72543740526655808182812814),(1007,1117019159009239136),(1008,1117019161626460249),(1009,8855473062466562695215),(1010,1117024659184681049),(1011,157234122457110),(1012,1288077325875019790),(1013,8670969627573977489550),(1014,132502896590990),(1015,3449209),(1016,12483035163),(1017,12987084341975443939360),(1018,119311441690777),(1019,8191286724913870004363),(1020,36574175471427284195606553),(1021,999917878962192582),(1022,123615100178949695544049670),(1023,391845606865502237),(1024,1117021358502240355),(1025,8389599320),(1026,576514084792041504),(1028,576514084523606048),(1029,8855473062466563088465),(1030,3481959),(1031,576519583088295974),(1032,32439284269081),(1033,972895730972352647),(1034,1040449725315334286),(1035,8191331766408306016398),(1036,157783878459414),(1037,576522881690370096),(1038,3547423),(1039,93469629595694),(1040,3506304),(1041,199027308986435),(1042,1734183115005916004366),(1043,1288077326143643680),(1044,157234122457102),(1045,1932103070188691482),(1046,369335855334293518),(1048,8486322025257252274310),(1049,1126003273486229651),(1050,1288082823433101326),(1051,139105000128683),(1052,112443752373287389384835154),(1053,103914385932346),(1054,3514721),(1055,2744448),(1056,767592345192441872949510070319),(1057,194069976989770),(1058,2842939),(1059,128658296299616),(1060,117580653989884650916003912),(1061,5608458770086332391440),(1062,1040449725382910154),(1063,15906341024),(1064,139104999932064),(1065,14362001441),(1066,3481903),(1067,3449175),(1068,1139514072368595121),(1069,3247018808627060539418),(1070,391843407506702362),(1071,262466865186225991416331493382),(1072,166029410197518),(1073,4722830383871055749134),(1074,3547439),(1075,12617900192),(1076,16979976352),(1077,1040432131183337622),(1078,1117010367546597430),(1079,316941969755201819257287737366),(1080,131955220938833),(1081,16778748079),(1082,14315123807345938333762),(1083,1139548157229023386),(1084,136351925075995),(1085,139100771664026),(1086,1058448728581857446),(1087,2213875031463086571546),(1088,1414163272303042586),(1089,2892111),(1090,3416411),(1091,8191322757010028044430),(1092,190221686333466),(1094,16644055165),(1095,16644055153),(1096,136351656714294),(1097,87969252507694),(1098,16980517024),(1099,67103057766500568564629638),(1100,3247018808625516978190),(1101,1085481871218172070),(1102,13208413754460270542886),(1104,10469769243),(1105,136354877939814),(1107,1771099121151471960078),(1109,70370891841550),(1110,16644964481),(1111,896312544523829383),(1112,16912711773),(1113,14161461427),(1115,131955691233424),(1117,1139547057784578230),(1119,132502963200105),(1120,11745411214),(1121,1135035756072149085),(1122,8633913996085943459883),(1123,9298240005716868702286),(1126,3652689535766555082758),(1127,2170465435547780508135207559380998),(1129,1693423836756377685),(1130,1693419988130209817),(1131,1666400589724663858),(1132,170428262178838),(1134,132505379938511),(1135,968388282986668167),(1138,1126029114626760843),(1140,1139543212648317098),(1141,96218408665131),(1142,1139548159443116093),(1144,1666385743700254775),(1145,16645005529),(1147,1139548157295632477),(1149,3416427),(1150,2434166483349566530422012729810991),(1151,1414189110826254383),(1154,1139548161054572731),(1156,13577366650333239574576),(1160,1085485721589465289),(1162,262466865186225991416331452422),(1165,1139540462862303419),(1166,13872528070710125060121),(1167,12483526683),(1168,14832787611),(1169,720662262378037388),(1170,720662262378037387),(1171,14228807835),(1172,8523373161384344993938),(1174,1130521717258764434),(1175,117659959230487),(1176,13577312604388663763017),(1177,819734300642893839),(1178,819750799357165583),(1182,1085463728604979342),(1183,576514084792107040),(1184,70374918864922),(1185,576519582350196815),(1186,68725986967626),(1187,247613398214211335395356065798),(1188,247718872373968910),(1189,247725469443735566),(1192,13356005721448725102666),(1193,1121528813870252208),(1194,9298122867041077305433),(1196,16175136976),(1197,38689205292379183065022478),(1198,1288061931168702486),(1199,1040449725517127830),(1200,1558314197057093658),(1202,38689205310397982976507930),(1203,576504186167099418),(1204,1139544862318485724),(1205,1288061930698883089),(1206,1040449725315375251),(1207,247725469443768342),(1208,13577312604388730871887),(1209,70375254450201),(1211,235851150450710),(1212,3408000),(1213,4722929486155286315037),(1214,16980590833),(1215,1612398074985767010),(1216,1288077325875019805),(1217,16980517051),(1218,576493741612089370),(1219,576493191252230170),(1220,70372435574806),(1221,999917878962176135),(1222,8191286724913869807751),(1224,576490992228941846),(1225,963872585039691799),(1226,1914089222441812010),(1228,86445796998759650079014934),(1230,100067236438159),(1231,1288077325875019802),(1232,12617654305),(1235,9150666051479267770566),(1238,1558304301452484637),(1240,157232310493198),(1242,190221686227003),(1243,139100771582097),(1244,7302553858654636807934968194465862),(1246,132506722107537),(1248,1117012018358452376),(1249,8191327264457341853834),(1251,8634116676221453066444),(1253,2951834876848168452110),(1254,1126002723126485146),(1257,1040450275608510671),(1258,1121528814205984976),(1259,1288072926284955665),(1262,8634076139976448901318),(1265,1012721393541574235948188811274),(1266,16617114724944771795730637837180223498),(1267,11812470941),(1268,2842752),(1269,1053910490579599466),(1270,98416425255046),(1272,9224214310052397531275),(1273,190225914150986),(1274,139104060407995),(1276,70370891874326),(1278,11812470845),(1280,170428262178854),(1282,1053944573828915243),(1283,139103993299101),(1284,157786093273114),(1285,4722929496602325114972),(1289,70374918905882),(1290,576529479901216860),(1291,265742616732319766),(1293,9335178535359059812509),(1294,108208048433055081739894822),(1295,96768767647783),(1299,247614305093061503154592694290),(1300,139104597409979),(1301,70370891898894),(1305,86444136643141245315014673),(1306,1040455773166624934),(1307,12550799520),(1308,16174768288),(1309,190221686292539),(1310,563012083009781840),(1312,1666400588180938805),(1314,2068998919981883390543564107759622),(1316,999917878961135639),(1317,132506923630768),(1320,8486186851289478258711),(1321,66498742345056558871937164),(1322,69823804979453883109982342),(1323,14462706768234112671750),(1325,508960090381549647),(1326,999917324843294791),(1328,1630361895557636173),(1329,132503768924305),(1330,255045873673483133110011969546),(1331,1666395639640449079),(1332,14020088512500718198876),(1333,9298276032309361516649),(1334,1139548160517701789),(1336,9224214310052061986962),(1337,1062978720112394410),(1339,139103053611165),(1341,576487143736950822),(1342,1612347497450889254),(1345,127558852821063),(1346,114852675792886373922201692),(1347,13060772240176380764199),(1348,127008760782983),(1349,190221350682683),(1352,15772115098),(1353,1035927976296177703),(1357,13282196222757367775281),(1358,1044962122311057582),(1360,1288072928097067030),(1361,563012083009773610),(1362,136903762043084),(1363,136903761952921),(1366,12987016787981905813536),(1369,1126003273486483626),(1370,70376529608786),(1371,113259361722383),(1372,576504186167099414),(1374,1540279456911474743),(1375,16980467934),(1380,131951865233435),(1381,391843407506702350),(1384,19949416053143155257720838),(1386,9224218816401273733266),(1387,6936818044912077586578),(1389,127008760971335),(1392,1139547061341700271),(1393,1126002722925133966),(1395,138548934877277),(1398,102265051127866),(1400,1504261104783188038),(1401,1504261104783187982),(1402,1504311682250915854),(1403,1035927977034801206),(1404,9335178530960275210428),(1409,1121528814205984944),(1412,96768768688143),(1413,1558304301116940314),(1416,16913465473),(1417,100953939941889616323723278),(1418,117657945710681),(1419,136353804386393),(1420,132506923163790),(1421,190221350682650),(1422,1135035757279961163),(1423,1053925882802675799),(1424,16443400338),(1425,74962293209700666021634215),(1427,8634076139426289926282),(1428,8855364996965891448886),(1429,927841582420713487),(1432,103365905424529),(1433,108202698242195238399959087),(1434,114912791191690),(1435,8523413690482456576143),(1441,1630361895557521450),(1444,10470252679),(1445,1139544860908814523),(1446,8892272009660383592600),(1447,1139547061005811899),(1448,203417436569687),(1450,1139541012819435698),(1451,1135039055613829232),(1453,13872528070710125273191),(1457,106390195001530327400448017),(1459,9663946777),(1462,1126029114626941098),(1463,7711666852854114631814),(1465,70372703862798),(1468,139100771729578),(1469,9187564043226314096814),(1471,113256879095883),(1473,1288061931168702478),(1476,132506722099345),(1479,1504245711217672239),(1480,170430141227046),(1482,968358042658816138),(1483,113256140496911),(1484,14942159963120948363279),(1485,103365838373009),(1487,1288059732145324039),(1488,130307631538351),(1490,1288055334098911249),(1491,1288061932175360017),(1492,9335178533710866120880),(1495,12987070839973862440977),(1496,932341891634380939),(1497,170434436194342),(1498,1121528813869990059),(1499,563012083009732650),(1501,4722803382616336891921),(1504,70372703862806),(1506,11745337497),(1510,32040297805993101930856482),(1514,1558298802887548957),(1518,576493741612130330),(1520,891425031574052344718489354278),(1521,1396146124410445865),(1522,767614100285683728870908674075),(1524,576519582752784426),(1525,1396172513025081391),(1526,8195009592078263245186414760230946),(1527,1010267275345448851108805279782),(1528,1288072928097067040),(1531,78623671582742),(1532,1004420376393031823),(1533,1126030211588513946),(1536,1771099121151471960081),(1537,188022327369750),(1538,3288653839),(1540,576508584750481434),(1541,136905372786877),(1543,190223900925981),(1545,932341341542989959),(1550,102816082436238),(1551,1288072927291637782),(1554,1080943082922696719),(1555,139104395854000),(1556,76473782548146221928120477),(1559,9335119933581074186256),(1562,8855491099955487432747),(1563,8855256889684113629238),(1566,4722875442959758254112),(1569,1139548160853246139),(1574,1004406083547480234),(1575,10552672619530864033806),(1577,1134986277444886544),(1579,569517707998579937309006938246),(1581,927843781712404495),(1583,4722803382616873984032),(1585,4722848400468722704410),(1586,4722848401019082498074),(1587,1693423836756484184),(1590,576504186972528672),(1592,4237315833064222388369022851401518292576829506),(1596,576514083785015322),(1597,12483518599),(1598,9297978721614015414304),(1599,102266795638811),(1601,9150639005139001606187),(1602,262473514573408822846990909467),(1607,72539681625894416395173928),(1609,270248416926547994),(1611,1396172515172605999),(1612,190222692925451),(1613,1414189110826295343),(1615,837755299107913761),(1616,13208350699117684908079),(1619,8228094636420957970585),(1620,1288082823701569558),(1624,1288131758478589966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500260 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6840e5c1590b05 0x94c33141a18076 0x1414055424b8016 0x71427784f31742) (w 0x26b422087770612 0x1de2055c599022e 0x6743ba83150ff2 0x18743bb81c503f6)) (q (w 0x1c4421886d706f2 0x11ac12986f50156 0x2ae104876f09f2 0xea40c185cd0195) (w 0xbc07d854f0aa2 0x1bd44c9891d081a 0x148c218816d0dae 0x175c3958773026a))) (q (q (w 0x19843f786450cd2 0x197432780ab07b6 0x6843be844b08f6 0x303c388402f8076) (w 0x197432780ab005e 0x1df4225824b08f6 0xd4588819b0342 0x1c0a017c00b0076)) (q (w 0x1f9435c844b14d2 0xe542e185210832 0x75c0e282531646 0x2c4446081fd033a) (w 0x2ae10480350336 0x2c440cdc06916e5 0x68401780ab006a 0x56c0f2402f8076)))) (q (q (q (w 0x7f40eb8b22806b 0x95401740ab9182 0xd45c1402f83ce 0x1c6403487a70b7e) (w 0xa5c14a86930f6e 0xbc3d9800b0ee2 0x104c20d8874806b 0x178c27b80990b52)) (q (w 0x7143c887b100ee 0x440fe846b0362 0x2574034879f01aa 0x1eb43c18b830a32) (w 0x3e20d0c7710e62 0x1b7c04c8b1508d6 0x17940d087190862 0x1bf43da87710fbe))) (q (q (w 0x3e610482a302b2 0x3e40ce819b1181 0x94c01a82a302b2 0x1dc410488ad0f66) (w 0xd612a800b005e 0x1d12055c2090155 0xc444e540f98b32 0x94c3c885d30f62)) (q (w 0xdac1ad81d3038a 0x824591852f03f6 0x95401a80ab00d2 0x2c01787710246) (w 0xa8c0ac8b728337 0x2c3b8819b03c2 0xd407c80ab00d2 0xbe104802f04aa))))) (q (q (q (q (w 0x1e4406d846b0f3d 0x1c6201acbf10fce 0x11e460040ab8862 0xe6a0cdc6df0fae) (w 0x6ec38c41a18676 0x1e4403e86fd0ee2 0x10c423c8c6c8377 0x743b887910376)) (q (w 0x56c05541bb8076 0x1e7c06d8bc108f2 0x1bf43b881bb08d6 0x9544568021003a) (w 0x2ae005802f0076 0x56c53182950e31 0x1bf4055815908f2 0x2082055c02f003a))) (q (q (w 0x95401a85bf01f2 0x1dc400e86fd0156 0x2e005802f0076 0x95400580f90041) (w 0x1dc2005c02f0076 0xbe64185cf0b4a 0xd62e283e10ca9 0x67416f8a891181)) (q (w 0x36e0e081fc8157 0x3e61b4833506cd 0x56e3d987d7114d 0x6ee35682551159) (w 0x79635682551621 0x1652125cb110035 0x93621988f308c2 0x226213aca890115)))) (q (q (q (w 0x1c1c3d4830780de 0xc1c3cf43158dd2 0xc542d286fd0dbe 0xc8c13a8369057a) (w 0xf5c1cb81df162e 0xa6401d85950ab2 0xe2c1268a770912 0x14343ad8c270b12)) (q (w 0x56414c82530036 0x85c55f83e102de 0x1b7c2d286e883bf 0x77e0ef8894849b) (w 0x85c61382531699 0x6ec0f281df112a 0x1e4401a802083bf 0x860dd803b03be))) (q (q (w 0x77e0dd80350d59 0x6742448b3703fd 0x2c443ad8033184e 0x77c10882550036) (w 0x8600581bb0042 0x752019c5751209 0x169c5b141bb8392 0x77e2d381ea83ab)) (q (w 0x282a0ecc1d910b1 0x16844bd41e58b3e 0x2ce15480b283d7 0x22ea093c5a5024d) (w 0x128427642538522 0x1fb402a8a730a5a 0x8340e281fb0a0a 0x9d62d183bc80ab)))))) (q (q (q (q (q (w 0x30f2183c59d1429 0x15cc28043158b4e 0xd3615e83e6866b 0x270a1afc16d0769) (w 0x2a2416b80030642 0x7d2190ca55146a 0x92a1c5c4dd0bf6 0x6a1cac00b12fa)) (q (w 0xe5445643978016 0x1f44e54395872e 0xa84613836b0246 0x5642f587710076) (w 0x1ec45bf88ad112a 0x92c00d85a50ae6 0x841a483950b32 0x14c16e8b6e872f))) (q (q (w 0x2b840ce80ab03fe 0xe5c029c211184e 0x22b42b988950912 0xe542cc801b0496) (w 0x2ae3da80210692 0x5640cec5910c7d 0x11cc09181aa85bb 0x1f4188815906a2)) (q (w 0x14c01d41ab85ba 0x16944f5877b0356 0x15cc44a84890156 0x17ac447888d115a) (w 0xd242cc801b0496 0x2e005859b0042 0x2a010c50f0a5d 0x112c4aa400b84aa)))) (q (q (q (w 0x14e1ed847f08fa 0x2ae14e874f0df9 0x8342978b3509dd 0x15628281c500aa) (w 0x4cc097804d028d 0x4ce60e803a825f 0x6ae1488b551235 0x1632125c1230ed9)) (q (w 0x1c046425585c6 0x13942f142dd800a 0xb8e34487910f62 0x1e743e98b1d0d6d) (w 0xe5e0b28bba872b 0x5821dec01d08f1 0x16640474161889a 0xbd617a839a811f))) (q (q (w 0x56421885830779 0xef63fa85108737 0x1e621ebc44b0f39 0x1a441a43dd80fa) (w 0x2d9c3a986de87cf 0x4be097814087df 0x7a206c2bd0935 0xddc3bc44138016)) (q (w 0x23741e489108837 0x151435d42d185a2 0x10ce4f48b0a8793 0x23e2cc8833011d) (w 0x1ad2230ca0902a1 0x299a239c06900fa 0x1a64308888111da 0x1336005825a8943))))) (q (q (q (q (w 0x1c3a1d8c0c10761 0x125a271c9b10fd2 0xcbc26c44ed8e5e 0x120c3ba44f7864e) (w 0x2bdc3b145018eee 0x1446360801c8a1f 0x130a28cc2ef014d 0x17d40df44c38cf6)) (q (w 0x1141648620837f 0xb941d583a31686 0x120c585835509ee 0x18ec1888af31286) (w 0x208432b85970cfe 0x148618f87f689ef 0x272291c4ad12fd 0x2d443d0409d83a2))) (q (q (w 0x1b922a7c4910916 0xc1a13bc6e304ee 0x8c34745518896 0x16942d089ea8b23) (w 0xc04381cc8b5f 0x134e0cf84d2839b 0x197423b8515060d 0x15ec57345158b86)) (q (w 0x8e45f645c58e32 0x158c5ad84bd0e7e 0x13ec31385450b46 0x1b1435e83070d36) (w 0x168c389870b0e36 0x170c355854503ca 0x1c8c2d1840f082a 0x171401e85c50e32)))) (q (q (q (w 0x1c8c2a285a30e32 0x7962008802807b 0x16ac51a85290e99 0xa439344fb85ae) (w 0x168e51a8a55133a 0x3e616b80f90575 0x5dc0bd8b430e69 0x12941ac82f48b8b)) (q (w 0x1fb436080930912 0x14c419e81c11472 0x2b5a049c00b0a5a 0x9404682dd00a2) (w 0x70414481fb0fda 0x49c3b340258016 0x2e443ae870f10da 0x7c27185df0b76))) (q (q (w 0x42c0c280690782 0x7ec3f686c10202 0x24c256800b0382 0x96451b816d02b2) (w 0x1b02012c4cd004a 0x94262808d8382 0x1b02012c0930016 0x2c0e0825b098a)) (q (w 0x24c51c802502e2 0x1ec42198790804b 0x5dc0bd84da8127 0xbd62ba8876824f) (w 0x15a219ec28b0d85 0xd662cb88ab0cfe 0x202422383710c55 0x20f43f9878f127e))))))) (q (q (q (q (q (q (w 0x3cc4fc44339042 0x3ce4108657023a 0x92262c30912c1 0x151c19a40258422) (w 0xea407082c6866b 0xda402d84c8858f 0x13263fe878e8753 0x128e0ff84a306cd)) (q (w 0x14c2113c335044d 0x149436043358946 0x8941d285408947 0x1a0c34285a90c4a) (w 0x6bc28b84ff06ae 0x29ec1748043002a 0x17a44328a7d03ea 0x25e434c8597101a))) (q (q (w 0x8962418be90656 0x2bc2168c2b705a1 0xa0c4c24357907e 0x112443a43a58b3e) (w 0x6d408d44e3888e 0x1c1c1f087048237 0x1c2427fc5a50b4e 0x99423c45178b42)) (q (w 0x1c43ac452582b2 0x2c3a345478daa 0x15d4236859a8ad3 0x169c549819a8b3f) (w 0x1a1c2fe419b8076 0xec0cd8c250eca 0x27403482ac8337 0x5bc1c880ef0072)))) (q (q (q (w 0x6c400f83330336 0xe6005892f02b2 0x2763b285a70eb9 0x25f42cf8a9d0071) (w 0xed42a181c90912 0x20dc2b589f507a6 0x8740eb8b4f04b2 0x1c3456a800505ea)) (q (w 0x15a40058575051a 0xab628b86fc8073 0xaf40c284a90d0d 0x169c205885b0a06) (w 0x2a4a1e9c00b09fe 0xf4c2818185094e 0x7c49789f9013a 0xe4087803b0016))) (q (q (w 0x724244856912fa 0x20dc2b583b502b2 0x75c5a782590aea 0xe6146800b0e1a) (w 0xa3400581d90545 0x1ba40b287b483b3 0x15d40058ab287a7 0x1bc0ad44a7851a)) (q (w 0x1d7454986df01ce 0x30d42d38a0482b7 0xbe01d802f07c2 0x12a63d885a70b5d) (w 0xbc3b885a10bc1 0xbe25481b503ce 0x6341158221119d 0x6361238245030e))))) (q (q (q (q (w 0x1a2227fc2590de9 0xbc51c85178e1a 0x145a2cfc1b10016 0x145e01781b10016) (w 0x6362dd818d0951 0x16be3d785a10f91 0xf843c685a10f05 0x167427e878c8b9b)) (q (w 0x208c27985cd0f16 0x13f62ee88fb0a2e 0x16763e085a10f59 0x145c1f0818d831a) (w 0x2de410e894a8b9f 0x177c27e85cf1622 0x5640d8806f02aa 0x25ba27ec02f0b3e))) (q (q (w 0x2de443d821d021e 0x12245bd45cf82b2 0x168436f45e18016 0x2c442e6818c8bcb) (w 0x145c0d8802f0b9e 0x9dc165418d8b3e 0x2f8424e8b890972 0x16bc6508483095a)) (q (w 0x122433a863116f6 0x203434c85a90b6a 0x182430280a5043a 0xa7c1238ad704e6) (w 0x6c40bb81e70016 0x157428984a9036e 0x167c28b8b110b9a 0x179437542778caa)))) (q (q (q (w 0x7b40878276853f 0x307c0aa815100f2 0x173c0ac818d0bbe 0x6c42cf802f09fa) (w 0x22442d084d6831b 0x1c2213bc00b0eba 0x1bf225ccb1104b2 0x2c4425c85a104b2)) (q (w 0x9dc0c680d90e1a 0xbc00581b10a2e 0x1d742d08768805f 0x85c344418d8016) (w 0x8cc005885884ef 0x32c213bc2770016 0x8ca25cc91f0b6e 0x94e1f0800b04a6))) (q (q (w 0x3bc0b780d90335 0xfe42358a9d05c2 0x27d42b6856b07f6 0x1441981d7106e) (w 0x22cc2ba80390e1a 0xab42448233046a 0x94c456809d04b2 0x87401781e70016)) (q (w 0x131a0cdc2770546 0x16bc31c84dd057a 0x19fc4a984ad09e6 0x18241c98b8909be) (w 0x1bc1228655053e 0x194c06c806900fa 0xab40c68b110d12 0x5642548b1104b2)))))) (q (q (q (q (q (w 0xbc10e82770546 0xa24119419b8336 0x28a0cdc19b0016 0x1bc32a829f0436) (w 0x16943bd40a380fa 0x16843be42338ee2 0x75c26f42538ee2 0x1bc087829f04e6)) (q (w 0x4c441285030caa 0x23f4156825301b2 0xa8c0ac85cd04b2 0x12a4289819b005e) (w 0x6340c7855d0b3a 0x2aa098c2171622 0x28c4128159046e 0x17842d78131031e))) (q (q (w 0x3640f3802f1622 0x2c4412c818d055a 0x4c606c86f48147 0x12e211bc97d0145) (w 0x199c44a4277813e 0x9dc170c3e10016 0x22442ba82330452 0x1bc11b83e10016)) (q (w 0x28c1f0802f049a 0x86c28684de846f 0x8de01a80a3046e 0x136a126c6571475) (w 0x63c24181f50bf6 0x2244254802f1146 0x9de05183e10016 0x61431e8adb06a9)))) (q (q (q (w 0xc4426e838b0d02 0x12a411b802f0912 0x674579427784ee 0xa8c119836b02b2) (w 0x1f44be85750a5e 0x13cc10b83e1052e 0x28c254807d04ee 0x7445bc40a3846e)) (q (w 0x1de42d38770833b 0x4c612c8130846f 0x1bc36f85a71849 0x674091823684ef) (w 0x9da1c5c0a30336 0x21540f880a3042a 0x8a41c5826b0c26 0x28c101802f046e))) (q (q (w 0x315a017c19b033a 0x2a7404780ef1692 0x15b42b5813b1242 0x20dc244846b0356) (w 0xe45bc82f50b36 0x2042047c00b0aea 0x8dc12c82ad02b2 0x79c01782a3011e)) (q (w 0x272017c0a30336 0xa5c017800b0146 0x28c34480a3115a 0x8a408c887e805f) (w 0x9fc1118266811f 0x4660e982a28147 0x137a09dc0d91291 0x85c525419b8436))))) (q (q (q (q (w 0x137c4b5829e833b 0x37459980350357 0x182c2df8609101a 0x121c0dd82531402) (w 0x16bc0c78259055a 0x85c581819d095a 0xf84017818d0a0a 0x141410b81aa806b)) (q (w 0x19520d5c253005e 0x11ac27441f19542 0x6ac0f8421b8b32 0x7c10d83fd01a6) (w 0x16fc24d82bd006a 0x2804304860b101a 0xab424381bb04a6 0x16bc0c782590ade))) (q (q (w 0x674581852f095a 0xf840c682170a0a 0x1a2201ac02f0016 0x67601a802f157e) (w 0xd43448509005d 0xc244da82368357 0x177427784a7110a 0x11e42ff81550362)) (q (w 0x164c2228215156e 0x36401786890ae6 0xab40058035013a 0x1a240d582970406) (w 0x11ac0f3801d006a 0x206411b4155833a 0xa6414680ab1332 0xd404e80d90d12)))) (q (q (q (w 0x1c320d5c2ad0016 0x56440882370392 0xab40aa81ab0546 0x79c0ce801d08d6) (w 0x1a24005809d005e 0x93434e4155806a 0x164c22283a714ce 0xa5c18085090a86)) (q (w 0x7c0178573013a 0x55401c82370016 0x89a01ac0350d12 0xbc5888297042e) (w 0x1652017c035115a 0x7c16a83c10342 0x5c4085812310ba 0x8cc114825b0202))) (q (q (w 0x16242cc857509a2 0x22445d4852d0a5e 0x84415181590016 0x1434017803b115a) (w 0xbc2de4035915a 0x20443a3823682ab 0xf8404e802f0076 0xd412c82ad0016)) (q (w 0xa5c0aa82a302b2 0x1b0204ecb11006b 0xab20aac2a31816 0x2740ac82590276) (w 0x7f403481fb030a 0x634017803b0422 0x2740058155006a 0x4ee017803b0422)))))))) (q (q (q (q (q (q (q (w 0x5560c280691291 0x4ee01a813b0d11 0x62e0c581930759 0x4ea0c9c0350d11) (w 0xbc01d82110232 0x1a40c48a7c8233 0x8a43048653101a 0x704129815911b2)) (q (w 0x14b425681c50952 0x8440eb8b030b5e 0x4ec12c82ad01b2 0x4640c6802f0076) (w 0xbe0c98035013a 0x54c00580691061 0x124c00288210b7e 0x1ed201ac10f005e))) (q (q (w 0xd404ec72302be 0x30243b340358252 0x1f1c4b6886b0f52 0x30c094809d006a) (w 0xd6017810f017a 0x304a04ec02f17ed 0x1ea2016c089005a 0x564034895f1596)) (q (w 0x82451b81fd0d82 0x8c44f680c70ece 0x2260038005043a 0xd4044828904e5) (w 0xb60168008806b 0x6e017801b0399 0x12941b3852905fd 0xf4410887d08113)))) (q (q (q (w 0xb45d8820306d6 0x1f542bb87cd006a 0x2f643985990aea 0xd9418489450f69) (w 0xb5c3d483a7017a 0x21c5d8801b0112 0x15dc3ea8489005a 0xd443985990aea)) (q (w 0xb601789668037 0xd60ac85830155 0xa74044c43108f1 0x30e5fc801c817b) (w 0x208208cc02f1571 0xbc40d4129805e 0x63601788aa8277 0x1c820c9cc970075))) (q (q (w 0xc4c221419d807a 0x47416341a18242 0x71651383508357 0x1e8c11481ed1321) (w 0xbc23f41cd805e 0x86e017847a83e3 0x1582118c02f0acd 0xbc2b14233805e)) (q (w 0x936017851e846f 0x15f2129c02f0a35 0xbc28e4277805e 0xa7e017857e84ff) (w 0x11da156c02f08f9 0xbc2c042c7805e 0xbfe01788d285eb 0x24fa180c02f10dd))))) (q (q (q (q (w 0xbc4c44313805e 0xeb601789648717 0x196a1f2c02f07c9 0xbc2e143fb805e) (w 0x11ee017856488ef 0x1b1223ec02f0bd1 0xbc4bc447f805e 0x12a60178596894f)) (q (w 0x27e225cc02f130d 0xbc0b444c7805e 0x1346017880882d3 0x2ad226bc02f101d) (w 0xbc40244db805e 0x13a6017898489bf 0x1192277c02f14f5 0xbc62f4465805e))) (q (q (w 0x140e01786d889fb 0x218a282c02f18cd 0xbc6384509805e 0x146e0178c788a2f) (w 0x25ca28ec02f0c91 0xbc096451f805e 0x14a60178bdc825b 0x127a2b0c02f16e5)) (q (w 0xbc265449f805e 0x26601780988997 0x13022b1c02f1781 0xbc4a044c1805e) (w 0x159e01786028acb 0x284a2b5c02f0fe5 0xbc3d1456f805e 0xafe01782be8afb)))) (q (q (q (w 0x2fa22bfc02f1455 0xbc2f14581805e 0x58601781608b2f 0x14a130c02f04c1) (w 0xbc2dc4053805e 0x167e017895a8b3b 0x2a122d0c02f18c5 0xbc63245a5805e)) (q (w 0x24e01780928b4f 0x13da28ac02f0a29 0xbc1cb44f7805e 0xcce0178332872f) (w 0x10ca2c3c02f0b0d 0xbc1ac4433805e 0x3ce01780f286b3 0xd5a112c02f0449))) (q (q (w 0xbc08d4357805e 0x114c4158128805f 0x16be2a282368237 0x1d622dbc2290715) (w 0x120c4ca45b98b2e 0x1e543cb85c38952 0x173e200847a8b9b 0x1d8a2f0c1230af9)) (q (w 0x135c3ba45b98b72 0x12bc53e45e38eee 0x1dd465087548bcb 0x192c55e45e98eee) (w 0xc4a2fdc3a70252 0xc543b645fd888a 0x1d622ffc7790ee2 0x1c7a301c765062a)))))) (q (q (q (q (q (w 0x8a42d0460582be 0x1d7420085fc8c13 0x184e40187688bfb 0xc4a0f2c1e50ecd) (w 0x1afc1b3461d889a 0xe1c3ac86d505ae 0x2702310c36b062a 0xc543b24631856a)) (q (w 0x11340af821a8c73 0x10043ae84770cba 0x200c3b3463f8e1e 0x1926058801e8c8b) (w 0x54a327c9770251 0x138c2d4812101a2 0x3942af831305ca 0x195c2df864f01c2))) (q (q (w 0xe43b446558252 0x1d9c32a85330896 0x192c32b80b104b2 0x1ca43af801f0252) (w 0x19563ae84010eae 0xc3e31f8445061d 0x8ca32dc9b70ed1 0xc3c32d87430a2a)) (q (w 0xa2c0328a630eca 0x18fc20081650daa 0x26a187c7670eba 0x2dc0a386bf020a) (w 0x9c3ac86d500ca 0x15d4363876503be 0x1da41b584450ae2 0xc3c314855f0626)))) (q (q (q (w 0x4a423b883d0d56 0x19543fa84250ece 0x26e3ae863f0802 0x294a05bc8f31695) (w 0x1074231891b068a 0x2da082c293154a 0x18fc14981050bfa 0x1bcc28f801f02c6)) (q (w 0x1bcc0b18c7d0eba 0x26e3ae84010136 0x17f40b182590de5 0x14cc00f40b78eba) (w 0x7943b48a770846 0x192c32b81630de6 0x111405b81290626 0x2de3ae863f0802))) (q (q (w 0x11ec2a1884f0b29 0x184c082c4010532 0x2dc3b3863f0802 0x77e0af875c816f) (w 0x1b520f2c1650eb9 0x77c38781e50862 0x72c0ef870e83cb 0xc3e31d84a883bf)) (q (w 0x14a21a2caed09bd 0x15d46214515822a 0x157e0ac88948a67 0x14222fec4090c9d) (w 0x2be4297461380de 0x85c286859301de 0xcec2ca40ef852e 0x14342c485590576))))) (q (q (q (q (w 0x1dec3ff87228677 0x8a4091885c8ab3 0x1dc433b85028b13 0x162411f801f0e22) (w 0x140e11f801f0ab2 0xfe42ca83c70675 0x42c080850305aa 0x3bc2cc857504b6)) (q (w 0xf8414b8217112a 0xb842af850d047e 0xec091860881df 0x91400b8242852f) (w 0xb562b08754802f 0x21a437282970dad 0x7940ac81650862 0xb862ba85730016))) (q (q (w 0x1bd219dc40904e9 0x2db40d8835f0bc2 0x140e0b181590546 0x93a286c39b157d) (w 0x1434055424f84b2 0x734130450d8912 0x48c2e9803b0ab3 0x58c0ec87710532)) (q (w 0x2ac00581e501b2 0x143428141d982b2 0x23fc38186fd05c2 0x149437a85c10452) (w 0x174c01d81e508fa 0x76405582990016 0x61c10281f283b3 0x8160a684950b62)))) (q (q (q (w 0x8f45008a870a79 0x6cc2d982050cda 0x5242d085290afa 0x1a6c2db80e301be) (w 0x11f423f88650c1a 0xdac26841498452 0x1d7420081e50367 0xb860f28628840b)) (q (w 0x7a281c75d0802 0x2a9c3798aa50a3e 0xb3400f450d8eba 0x14962498759138e) (w 0xde43b289bd0da9 0x157e256836b06ee 0x7dc042852f186d 0x28d407c83390642))) (q (q (w 0xb3400f846b109a 0xad41b584930eb2 0x2643b341f78572 0x157c3b2850b13aa) (w 0x1da431181f706ee 0x1d5c3af844b09c6 0xdac23f88570912 0x10043ae831309a2)) (q (w 0xefc23d41f783ca 0x21d431185248673 0x81442b832d0672 0xf3c189847f09a2) (w 0x7943ab875f0802 0x19143b443398eba 0xce63b384010672 0x1d7c00f884909c5))))))) (q (q (q (q (q (q (w 0x11fc42b83130eae 0x10040f284d10706 0x138a1dfc75d0eca 0x54c06b81210b52) (w 0x1bcc0528069031a 0xb5c3fa862106ce 0x16fc1c183bf08d6 0xc4c09484d1040a)) (q (w 0x1ca43af84930802 0x1d643ae81e50eae 0x271c32440a58eca 0x1da419c83cf05ca) (w 0x143428180a510ae 0x1d6423f84d1040a 0x2963ae81e50802 0x135c5d380130329))) (q (q (w 0xaf43aa82d5096e 0x1d8c17e85eb09da 0xf3c23587610a1e 0x1d943ac80a50bda) (w 0xe1c1bc838506fe 0x1bcc21786d50a3e 0x1d7c082816d02de 0x814268863f0eae)) (q (w 0xc4c2248447088a 0x4a42df847f0ce2 0x18a43b4850d0ece 0x2960f284010eba) (w 0xae415a86550859 0x8f42a94105814a 0x8b4092853f09d2 0x16a403a8828824b)))) (q (q (q (w 0x189c43a86a5024a 0x2c4223801905ca 0x1344189864f074e 0x16fc23f869b10ae) (w 0x157408287550252 0x1d7c200801f0856 0x1d740f287570e52 0x416052873d064a)) (q (w 0x18c431f816b016d 0x15cc0fb40b7814a 0x1d943ac86c70582 0x1b541c38379070a) (w 0x79420084d1016e 0x18fc23182b50eba 0x10d412b4125814a 0x16041c284470d36))) (q (q (w 0x143c268831308fe 0x1d8c0f287570ebe 0x7c44418b12832b 0xc843ac837900e6) (w 0x79424488c5032a 0x141c53640738e7a 0x167a0cac4630ae6 0x1d6459583790246)) (q (w 0x7940ca807308d6 0x1da439e83250572 0x1d92039c55d0eaa 0xad43ae83770aaa) (w 0x15520cac0a50c7e 0x143c2c04205856a 0xc6c3b188c503ee 0x7de39e80a50612))))) (q (q (q (q (w 0x141c3b188c50b85 0x21341a3876109e6 0x8143b2838303ee 0x1941b581950eb2) (w 0x49420080730daa 0x1da431f8463020a 0x13443ae80a50e7a 0x1963ae81e50802)) (q (w 0x1942ba856d1435 0x2943b4863f08c6 0xe1c05b86d480e7 0x30a43b2807309a2) (w 0x1da403285750526 0x1d7431f81e50802 0x140c05282b9056a 0x141c0d885b880cb))) (q (q (w 0xa4c48d8c4d09e6 0x11ac170876908c6 0x2943ae863f0802 0x17ac170876880e7) (w 0x1d74200842d00e6 0x1ce05282b9056a 0x191423585eb0ed1 0x10ac26883790eb2)) (q (w 0x2943ae81e50802 0x4142128654820b 0x18fc039816b0daa 0x38412f40738136) (w 0x111c09182e50032 0x2214058864f0ac2 0x11fc25384d110ae 0x1d7c200801f0626)))) (q (q (q (w 0x1d740f287570e52 0x1cc3aa80a5064a 0x14e42c087628137 0x9ac221846b0fd6) (w 0x10402186d50eb2 0x1844091806b00ee 0x158403484a7110a 0xdfc03f410583ca)) (q (w 0x4142da85a90866 0x158c22380d701aa 0x1d7c18984d10ac2 0x10040f287570e52) (w 0x1940f380a50eba 0x109437980730eaa 0xd942a340658136 0x1a4268836b016e))) (q (q (w 0x1d7403987550ac2 0x26e0f2840100ca 0x166423586c70c05 0x3cc2d4412583ca) (w 0x26c36a830906fe 0x443b48125016e 0x158c3148105088e 0xc4c26884450ac2)) (q (w 0x1cc3aa80650856 0x1d5c394875f0802 0x196052875d03ca 0x7943ac86390eb9) (w 0x26e63e875c80e7 0x1d72052c69b08fd 0x128438740b78a52 0x1114576844d15ce)))))) (q (q (q (q (q (w 0x1b7a082c4a70ade 0x4e43da41259096 0x65634f81288273 0x324a0fbc1170add) (w 0x48c29442058246 0x95e1038612845b 0xab212fc28b0545 0x48c32842939086)) (q (w 0xb0636b8303056b 0x4fa15ac2b50fcd 0x1dc2170c04f00b2 0x5ac02f42fd856a) (w 0x5ae35187d480bf 0xc6e36f8c530559 0xda41b583090525 0x112c011802b0b22))) (q (q (w 0x166c10884e68057 0xa4e06080f50046 0x1bc416802b0ef9 0xc2406982fd0582) (w 0x11e41f9802306d2 0x11ac060800b01ea 0xec2c5839f0762 0xda445b89690526)) (q (w 0x2c07a80231026 0x1fec1e380c11642 0xec423583ed07e6 0xb06235858a8527) (w 0x10fa192c16d027d 0x1dc219cc8b1123e 0x22021a3c2ad08d2 0x1d7417e87710872)))) (q (q (q (w 0x1b6c440877c86ff 0xd1c1bf844b0ed2 0xce40b6812f04fa 0xdac30888850cba) (w 0xc0c44b85dd0bb6 0x2219cc39f03ce 0xb0419c803b0a42 0x11ac3fd83c70796)) (q (w 0x22dc04e83668583 0x14402583248673 0x27c004831f06d2 0xb044b48338863f) (w 0x34c14980ed063e 0xf2c0608b210016 0xfb41f987fb078e 0x2e52149c3b108d6))) (q (q (w 0x1b6a160c3b10182 0xbf406984c70056 0xda4184858b01a6 0xb0407a83f30046) (w 0xec423580c10016 0x13842c6402b873e 0xc7e2b98585146a 0x134415a85eb0cc5)) (q (w 0x11ac1b4830901a6 0x17ac17e43258046 0xc24015831f064a 0x8c1b5839306d2) (w 0x34c16080f511be 0x304590800b073e 0xfb41f987fb078e 0x14ac14983b108d6))))) (q (q (q (q (w 0xbf60b186f48057 0x974116827d025d 0xa8a116c29d02b2 0xbf404ac28b012a) (w 0x5641e5829d045a 0xa4c16080f511be 0x2c0f280c1078e 0xfb41f987fb0056)) (q (w 0x110a116c3b108d6 0x50408781290cae 0x2114221429d8516 0x1dc413e81231102) (w 0x8b4055829d025e 0x3d401183690612 0xac0ac81e50582 0xf2c00580c1073e))) (q (q (w 0xfb41f987fb078e 0xa4c04883b108d6 0xae1d883f308d6 0x1834048c18f048d) (w 0xea45d8412f88fa 0x11ac52a84fb010e 0xea4418422d8912 0x270c11681a9010e)) (q (w 0x29540d4422d88d6 0x6a41078bb08353 0x22dc040836900b6 0x270c01489dd045a) (w 0xae401584890016 0x11ac1f683f30ff6 0xea410040298762 0x17c37841a9810e)))) (q (q (q (w 0x12c1b4405f8606 0x2bb2025c13f05c2 0x247c0ab843f039a 0x17c0ac81e50096) (w 0x14402c836880bf 0x4a42df865700be 0xc07a81a90076 0xf2c060839f01a6)) (q (w 0xfb41f987fb078e 0xac1d8802908d6 0x4bc01d40298016 0x24235898c80bf) (w 0xae406080290646 0x11ac1f683f30ff6 0xda2014c02b0762 0xc8c069818d00d2))) (q (q (w 0xfb41f987fb0572 0x4be01583b108d6 0xd8c23c80950155 0x240ac802301da) (w 0xae40608323025e 0xfcc3fd83c70796 0xac1d8846b07da 0x4ac02540238052)) (q (w 0x10f418483688057 0xac04f88b10102 0x4a432b81590066 0x195c458843c8057) (w 0x15d453840338252 0x43c184805b0066 0x6340348369098e 0xcc080804a8067))))))))) (q (q (q (q (q (q (q (q (w 0x3d401584c7021e 0xf1c01480230006 0x34c3fd8b210796 0x11ac00580c1073e) (w 0x8e1d883f307da 0xa61c380611211 0x2b5a015c18f09ad 0x20c2019c28b06be)) (q (w 0xc00589d30386 0x205a025c0870046 0x12c23583f1083e 0x48c2ac404b810e) (w 0x1dea02dc7610eea 0x8a412c8779113a 0x1d52030c18f0492 0x16c03081e50ac6))) (q (q (w 0x2c23f86710b76 0x85c02887dc80b7 0x76c10a813d028e 0xa540b682a301fe) (w 0xc07b80f508d6 0xaf402d40618016 0x11ac005803307ea 0xec02c80d313a6)) (q (w 0x8c03080f50096 0x12e005800301ee 0xb4415d80cf1245 0x16418e804f0096) (w 0x11ac07a816d00c2 0x40c005800301ee 0x12e005800301ea 0xc07a816d1249)))) (q (q (q (w 0xc07a80ff0016 0x34c130404f8016 0xec55b804f021e 0x14402b804b0d52) (w 0x82025c431009e 0x62c1234021842e 0xa243458770809f 0x8242c182a30e32)) (q (w 0x2c3ae82590dfa 0xf22028c8690f6e 0x82443487b713fa 0x1443da87b10f66) (w 0x2f14047871880a3 0x9f4005875d04b6 0x74c0fd81850ee2 0x14410882a31472))) (q (q (w 0x15c58186c080af 0x84415181e103a6 0x13a028c00b00a2 0xe2c26385bb023e) (w 0x1ebc046877108fe 0x13e3ae87ad0f06 0x2ed43f6815503f5 0x96437e80d9009e)) (q (w 0x1440ac800b0eba 0x145438c404f8422 0x3bc3ae40578ee2 0x943db40598016) (w 0x45405b405b80b2 0x96c5e287190506 0x1643db805b0ee2 0x232027c00b009e))))) (q (q (q (q (w 0x166028800b0542 0x17c400b82210305 0x1e0c39883290c4e 0x16ec24981e70f5a) (w 0x16e005875d08fe 0x37c11081211199 0x91c121815301c6 0x7ec0fe818500d2)) (q (w 0x16c4a884dd0362 0x8dc17883bb097a 0x5642a283071006 0x16ec3f781290b7e) (w 0x1d7425388fb08fe 0x63202dc7b30016 0x36c37e806901b2 0x1d7402d87b504b2))) (q (q (w 0x1443d881590016 0x13c27287b700b2 0xe84541819480b7 0x267c3f4803f00da) (w 0x12242d5801f01ce 0x21c425682ed0702 0x83c13f83d10dbe 0x16fc346805b0406)) (q (w 0x1eb4398812908ee 0x1440ac800b0eba 0x1edc02c87b10f66 0x1662b4804f09ca) (w 0x7c02dc0e70b6d 0x1643b8800b0eba 0x2c46c875c80c3 0x1b623f85bb0ee2)))) (q (q (q (w 0x211c1d2845f0771 0x1eb439882290146 0x16cc35087af0ee2 0x1a40358815092a) (w 0x1c6436f81151706 0x36437e816d02e2 0x1b406980e301be 0x16fc338869b0b82)) (q (w 0x1cc4094847f08fa 0x564005875d0f06 0x13c02c87710f66 0x1b7a027c06100a2) (w 0x36437e81711466 0x1d74094806d0b7e 0x13c3c887710016 0x3f2027c05100b2))) (q (q (w 0x16619680fb0a32 0x1d2a030c1c506a5 0x11fc34d82a90556 0x119447b84da80db) (w 0xe4146846b0efe 0xaac2cc806d0f1a 0x1e32040c4d50552 0x1b604085eb00da)) (q (w 0x8fc244802516f5 0x1e2c1f0878d09aa 0x6d42c0406d80da 0x1dac15582a70076) (w 0xd541ad877e8103 0x7f427980690a5e 0x18f447d81b11046 0xa9409484a70b02)))))) (q (q (q (q (q (w 0x84426a82ab054e 0xcd2043c06d0102 0x1fa4180806906d6 0x1bda046c0e7047e) (w 0x5640b6808d0816 0xa9465487130b06 0x300c326881d0422 0x236027876b01ce)) (q (w 0x8e4e980230781 0xaa415380d30569 0x2054034882c811f 0x1e0415482a7011e) (w 0x1c4a046c76b011a 0x564028858302be 0x2c241aa4051811a 0x4a42c0863d0362))) (q (q (w 0x84404380510efe 0xa9c152806d0102 0x1bda028c4d50556 0x2b8c00e806d8a3e) (w 0x267c034876b021e 0xaa41528097104e 0x300c326881d0b32 0x206235878101ce)) (q (w 0x1c4c37b8bc50039 0x206040815f02c6 0x2f1410883b704b5 0x21e0288787047e) (w 0x1c4c22681170ac9 0x21e3c182a9010e 0x1f45c786590ded 0x1dfc0438741003a)))) (q (q (q (w 0xa9c15287830102 0xaa415588f08103 0x2361878b8e810f 0x232043c0a5010d) (w 0x652046c2a7054a 0x162c3c3408f81ce 0x1dac0408051012b 0x2343bf4051810e)) (q (w 0x71c25186908103 0x8fc043876b039e 0x1daa046c051090e 0x149c3604097810e) (w 0x21c3b581cf038e 0x2340288487047e 0x23640684a8810f 0x21c3a0818f093a))) (q (q (w 0x1443c282ab054a 0x13cc108852c810f 0x19fc24b84d9095a 0xa9423f84a90ce2) (w 0x21c3c382ab054e 0x1d0205bc0510f0a 0x21c3c380b70056 0xae15280510f0a)) (q (w 0x14601c846b0bd5 0x12a433f89510129 0xac3c482ab054e 0x1e0a028c0510f1a) (w 0x11ac00e878100da 0x25c3a0808100a2 0xa9c4f986d280a3 0x1c343c6406d8552))))) (q (q (q (q (w 0x12a40d8867f12a2 0xa9c03687870b02 0xac3c4823f0556 0xae02881290cae) (w 0xac10e80a50a81 0xae04b82a90556 0xae015800b0ead 0x14601187db1099)) (q (w 0x1b603b812102a5 0x20601580d50225 0x131a043c5770911 0x150204ac6fd01b2) (w 0x1f4a04bc4970c3e 0x7c43148313034a 0x492052c4770cba 0x2940298063070e))) (q (q (w 0x2052029c4770cba 0x30600f80b781a6 0xfc08e80151489 0x6342638195080e) (w 0x36e01583a70c9e 0x160456880e30489 0x16ec24185370876 0xac08e812108fe)) (q (w 0x125c173823281eb 0x102c0f840f7896a 0x1b424a84e281ff 0x134418985bf06e2) (w 0x27c2080c02b0252 0x40e2cc84f111ca 0x11bc27182e706ad 0x10e422b41138056)))) (q (q (q (w 0x47e094863d072e 0xd542d6837114ad 0x63431e80e306a2 0x4743f4802b0252) (w 0x49609485bf0242 0x2792095c1b10971 0xd7c559412f8056 0xa2c0058ca6827f)) (q (w 0x2c145813e82ab 0x12b432387c4827f 0x1fbc11b8c250a12 0x82423f8b570076) (w 0xa8c09f82030aea 0x96414587650fa2 0x50a09fc00b02da 0x18020abc023084a))) (q (q (w 0x120c3e5418b851e 0x4a431e8060834b 0x1b4035838880c3 0x138c31284950c86) (w 0x233a0d4c02b088e 0xac2d941c38056 0x71e01585b4838b 0xaca0e6c02b13c5)) (q (w 0xac313422d8056 0xa0e0158874847f 0x179a149c02b0c55 0xac2d4429d8056) (w 0xa9601585ac8543 0x1d22153c02b0e7d 0xac56842a98056 0xace0158a648557))))))) (q (q (q (q (q (q (w 0xcfa088c02b0221 0xac22a42b58056 0xb460158b988583 0x116a170c02b0929) (w 0xac28b43018056 0xc76015878e8607 0x7ba053c02b014d 0xac1b941ef8056)) (q (w 0x5860158160863f 0x13da03fc02b00fd 0xac21943258056 0x601580008673) (w 0x138a112c02b0449 0xac264433f8056 0xbe015802e868f 0x1620a4c02b0291))) (q (q (w 0x1c025402b8056 0x16600583408097 0xc820b0c15f02c1 0x24a4011432188d6) (w 0x56e0ad803a8683 0x1b5a1a9c0e70319 0x2e9449a86e50c12 0xec09485bf02a6)) (q (w 0xd6e150828286ab 0xbfe12282ff0456 0x1baa187c30f0729 0x1edc2e381650862) (w 0x9d452e889c86c7 0xaae1558b4286e7 0x2ca046c08d14f9 0xfc00a82e5065a)))) (q (q (q (w 0x20d44cf80ff0626 0x16fc23b865d02c6 0x4a432580dd07c6 0x3422480a681ff) (w 0x3ec10d81f105de 0x182c2ea883d01fa 0x194c122896f007e 0xaa01fc0d902c6)) (q (w 0x86c0f8800d0242 0x20f407e8151106a 0x3640b185d50b7e 0x112429b83ac801b) (w 0x172c150822d0242 0x2a41e180cb0b92 0x3f407d82f3001e 0xbfa007c23b02c6))) (q (q (w 0x484009844905da 0x54441a821b03e2 0x17442eb85db0cd2 0x23541188247001e) (w 0xfc00686b10c16 0x3620c816301b2 0x190403580770711 0x112419f829d0542)) (q (w 0xa842d8400f888e 0xfe0b286e68057 0x170a053ca1f0485 0x11c42b740a9844a) (w 0x32e0a6814b0586 0xfec2038403128d 0xb140b483a70356 0x4a432b864b0b7e))))) (q (q (q (q (w 0xe8c20a835a81f7 0x86c15683270086 0x20f40a989b517aa 0x3f622685bf0cae) (w 0x182c30a80a704d5 0x14cc1eb40a78452 0x52e2358791088a 0xeac1498317038d)) (q (w 0x159428d84410022 0x195c08b857f098e 0x2f1438a414d8252 0x1b3c20a840f029a) (w 0x1cb43c9879b0626 0x1e5c1f0846b0f22 0x1e720a5c14b08d6 0x52e235814b004a))) (q (q (w 0x52c0a8c59900a9 0x11ac0a8414b88d6 0xe8c1d5835a82c7 0x25842b282eb062e) (w 0x1e741eb862d0c52 0x195c28d872d0f26 0x8341f541698252 0x158c38a801102d2)) (q (w 0x1e4c2cc81610ac2 0x92c3b687910e5a 0x11ac0b187970296 0x280443984f88297) (w 0x58e0c287590b32 0x1fa0b4c10f0cf9 0x45c0ea84410086 0x1cb438a85f9089a)))) (q (q (q (w 0x18341ed81628087 0x58e235800b08fa 0x38c06f81550085 0x19743cc81e70f22) (w 0x4a432b85bf08ee 0x11ac00587590296 0x45c0aa87148087 0x10e2358043098e)) (q (w 0x1be441a806906f5 0x4a42df87910086 0x58c235800b0eb2 0x15f403488ea8087) (w 0x10c3b6824b1052 0x16fc005875902c6 0x1d62021c46b0252 0x1e443b68811025a))) (q (q (w 0x10c00e86f90076 0x146c1a3414b88d6 0x1e403a8313098e 0x1c542fc844d022e) (w 0x4a42df872d0f26 0xec096879082c7 0x2732096c46b0086 0x131c087838b043a)) (q (w 0x4b43ac80d902c6 0xec00e86f90296 0x11ac2cc87910086 0x4b60e383388087) (w 0x35c06a87290ebe 0x16fc03681190cca 0x4740e340d58252 0x2040c684c700f6)))))) (q (q (q (q (q (w 0x1b4394875f0672 0x4b206bc1290b7e 0x7fc10786e10da2 0x1a403d81850456) (w 0x12ec41a82470716 0x35406b803b01b2 0x183409485bf00da 0x47415040d788fa)) (q (w 0x2040c684c700f6 0x20609485bf00da 0x35e021800b01ad 0x4b60a9807b0851) (w 0x45c37a833d0dd9 0x1b341bb87050246 0x6a4096414b86f2 0xdc40a584c702a6))) (q (q (w 0x16fc37786ff06ee 0x19742b581290cae 0x1c0a096c6f308ee 0x131c1708113140e) (w 0x16fc03686ef0dfe 0x113437684450252 0xb9c150833e8297 0x10e41a78351002a)) (q (w 0x1c240a58163823a 0x4b431684df09a2 0x4a42df863d00da 0x4b637986ff0dde) (w 0x10c0a5c06d02c5 0x18f42df84d109be 0x28a436b41638252 0x150c2be8c53185e)))) (q (q (q (w 0x4ec2ce81b1041e 0x301412081ff0402 0x20e4242849b030a 0xb9c178834f086a) (w 0x18b419f8113079a 0x71c150866f0d4e 0x38c06f806900ee 0x58c263815313ae)) (q (w 0x35c005812d003a 0x16fc23b865d0086 0x1a6c33881290c7a 0x134426f83bb08fe) (w 0x73c27985b88277 0x15c462685930362 0x3a20b1c4450b32 0x23b42ce40e9854a))) (q (q (w 0x3a405683ab09d2 0x54c03d81630eaa 0x1b40a58769098e 0x742cc813b0c5a) (w 0x10c06b800b025a 0x16fc26883db08d6 0x137c22281290c7a 0x5d4121872881d3)) (q (w 0x5443dd413b82f2 0x25c421a8c8f09b2 0x5fc0c082af0a76 0x1234245848f0562) (w 0xeec09d80e90922 0x1a34306869b0cfe 0x11fc25484df09a2 0x4b400e847708fa))))) (q (q (q (q (w 0x11ac02180d70016 0x2acc23982d481d3 0x84c29781d703c2 0x742cc87650daa) (w 0xdac06b800b025a 0x10c074837906ee 0x154402a8b1c8277 0x1dec3bc812507d6)) (q (w 0x15840a98cb10e56 0x2acc28884730926 0x16640eb81e103ba 0x13cc09485bf003a) (w 0x103c189405586ee 0xa0a0a8c283024b 0x58e1708101081e 0x35c00580550259))) (q (q (w 0x11ac09d804301d2 0x16fc036816280ab 0x49414941638252 0x1ec08e81c7001e) (w 0x1cdc0b1818d098e 0xdc41bb87d10f7a 0x4a42df806d06da 0x3c108852e801f)) (q (w 0x2c096801d00aa 0x10c074836b01ae 0x2c09682590276 0x11ca007c04301ae) (w 0x16fc0a9857d0362 0x83c36f40558252 0x158400e807101af 0x1560918055012a)))) (q (q (q (w 0x154038c00b0eb9 0x3c3b8800f0086 0x3a60e0847280ab 0x166414781f915c5) (w 0x12ac1888af4824b 0x49443e84890f62 0x1ec442382aa824b 0x43c09284870206)) (q (w 0x54c07180df0e32 0xec074818d0afe 0x12a433f863d04ba 0x1d7409485bf00da) (w 0x199400e86fc81d3 0x4a42df80e903ce 0x10c235800b0eba 0x462074c055001e))) (q (q (w 0x7437e807101b2 0x40e00780430076 0x3a402189d701ad 0x3c09485bf0206) (w 0x35c0aa88a081af 0xfba02ac00f00aa 0x15437e80d9041e 0x2c3ae81290b7e)) (q (w 0x10c00780e90206 0x10e04480aa801f 0x183c1cd88691161 0x1ed444981230452) (w 0xa8c12c877104fa 0x740f38159146e 0x824038800f0086 0x1560078043003a)))))))) (q (q (q (q (q (q (w 0x3c038c15910cd 0x81464f4089803a 0xa540e981fb030a 0x77c0ac827d146e) (w 0x35e00e82090016 0x2f402a800f0112 0x792007c00f00aa 0xf202ac00b0292)) (q (w 0xf62ae86bd08a6 0x18ba044c2d10305 0x67439240bd854a 0xa54598804281d3) (w 0x15602a803a8207 0x1af2081c2150205 0x2ecc1b94125850a 0x14a2096c00f031e))) (q (q (w 0x9f402b8c9f123e 0x40c144800b03ca 0x59437240579342 0x3ac02580088277) (w 0x15c04f80430097 0x52614a809e81d7 0x55663d81db04bd 0x19c1de863507ed)) (q (w 0x1340aa8009018a 0x5640078141028e 0xa5402b809f0086 0xc2004c057013e) (w 0xff2018c42301da 0xdc007842305f6 0xde07580570086 0x56402b81490545)))) (q (q (q (w 0x82402a8770809b 0x1cc43d681970f66 0x4343fa8343027a 0x85c0a4809f0012) (w 0x5640758037009a 0xb1a02ac0570086 0x11dc13a865d1016 0x1e72028c44500a2)) (q (w 0xfc028880314b6 0x29dc026821700aa 0x1004211833707a6 0x3ac01b810d04b2) (w 0x15c04f804302b2 0x4ea01bc009088a 0x27c438818b07a2 0xb644968ab2807f))) (q (q (w 0x1392002c0ed000a 0x1401f83070316 0x31ec12c813f07a6 0x76c0e88217027a) (w 0xa54222800b0406 0x5640188a7706c6 0xdc02b809f0012 0x27c14a82a30086)) (q (w 0x3aa002c05702b2 0xeba004c04301da 0x27c06683f9019e 0x10c002810700ae) (w 0xea002c009001e 0xfa41ff4009810a 0xe32018c00f07fa 0xde001808305b6))))) (q (q (q (q (w 0xfe30281030275 0x3c2638a490ac9 0xfe44c5804a8087 0x2f8c0de404b801e) (w 0xb840e285b10bea 0x37c2be80a30082 0x32a45c1811501c6 0x4b45e6404d8452)) (q (w 0x21a43e5803b17c6 0x15043e78549112a 0x12c1cf88d70b3a 0x8a4026871f02da) (w 0xfc3dd87350eee 0x183440e800b0ec6 0x9643e6847d0b82 0x11fc33884a70d32))) (q (q (w 0x235c2f587ce809b 0x1461cf84a70d32 0x156145835f16f1 0xad40238aad0c65) (w 0x10c20a840f065e 0x18a43168277128a 0x1543e788c30a8a 0x12c1cf8051043a)) (q (w 0x1f34007803f0f76 0x11dc35c865d04b2 0xa9c11b404b809a 0x117420a840f0606) (w 0x15140f584eb060a 0x1aac01f87bb0e6a 0x17aa028c4770d72 0x4940284055801e)))) (q (q (q (w 0x1c7c02a87cf08ba 0x9643e6804d0096 0x17ac01287ce8097 0x38c06f80fc804b) (w 0x1c7c08a80a7142e 0x1eec39a8211178a 0x1f340058763007e 0x40408c404d84b2)) (q (w 0x13401d83210f2e 0x1d8c01f87bb0e6a 0x107c20084890016 0xc543cb404d8096) (w 0x122401f87cb02ae 0x17ac461831280a3 0xfc028804d0eee 0x1360258401001e))) (q (q (w 0xfc268836b0041 0x14602587f50802 0x1f0c02882750f95 0x100412c87cd009a) (w 0x9643e6404b8096 0xe4461851d0812 0x2c3b180e7007e 0x1dda026c04b0f4a)) (q (w 0x1e9401f804d0b12 0x12e00587630096 0x136268838f0131 0x27aa028c0ff07c9) (w 0x1f2c01f8629009a 0x1b941c387cb0422 0x113438f82990bb2 0x18a418984d10f9e)))))) (q (q (q (q (w 0xf9c3b1404d807e 0x15602587030016 0xf842cd80250af1 0xcfa012c7cd001e) (w 0xddc19c84df0102 0xfc3dd87350f2e 0x106401287cb082e 0x13402580f10e06)) (q (w 0x2c36481a6804b 0x4a42df80551182 0x3c01280230b36 0x12c026840101e2) (w 0x10742448320804b 0x136012800b0046 0xfc2f588110eed 0x1d8c007804b0e06))) (q (q (w 0x32144a240558016 0x2ecc1fc839f0aca 0x18b42008411082e 0x1543e788c30c52) (w 0xfc3dd847d0c1a 0x3c1a4804b0e06 0xec02687c3031e 0x1360058763004a)) (q (w 0x1d8c3dd873500a1 0x3c400587a50e06 0x1e5a026c04b009a 0x2c01f804d01aa) (w 0x9401d804b0e06 0x1eec39a800c804b 0x943e6800b0ec6 0x1872006c04b0e06)))) (q (q (q (w 0x943e68419007e 0x360258703001a 0x135a01fc11d098d 0x1602009c013002a) (w 0x5a200ac045008e 0xccc2b78199043a 0x11d4237800f09fa 0x11e37e800f0df6)) (q (w 0x764025c4df0df9 0x1362a18047088a 0x1462cc815910a1 0x120c1268a9b04a5) (w 0x13cc23b84db0d1a 0xa6c33c8b1f0b26 0x1124376823f140e 0x16641d3804b089a))) (w 0x101c20186ff162a 0x3c02386fb0dfa 0x255402680510a86 0x23c00f0dfa))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,143617366974359995321851920390),(2,1761313),(4,113809185431598),(5,183),(6,15704342625),(7,1827031),(9,58830784421895),(10,58830448975883),(11,93702598165046504173453352),(13,9150517408498885935224),(14,14966702233),(15,14362787926),(16,16174940365),(17,127008090284239),(18,136904902000737),(19,1585329197751664657),(20,37783101309056309732311057),(21,30225064131912073161555974),(22,43433863675930),(23,309517352276634317415055220770),(24,968387732626915470),(25,6899902025021552533650),(26,11745296417),(27,70730683843130786994831495),(28,16980295867),(29,1425454),(30,702630269467631676),(31,2147663891),(33,972895723186290714),(35,74054934383868232076042264),(39,15704907872),(41,623994323244899626162036858912),(44,132501687681040),(45,5838954551),(46,932356183070220359),(47,95664424280086),(48,247614305093066008950760161294),(49,1080981568514555993),(50,14564114486),(54,157235464634379),(56,12617900065),(57,1080977172481114166),(63,193132550029904561722414415878),(67,16846184635),(68,30225064163440570161840143),(70,58830852251686),(71,47834259308599),(72,1396172513025056790),(73,1053955568945561626),(74,684599923609698330),(75,7505377983709173423876106913333298),(77,1135007167561515040),(78,9596829718),(79,10470162465),(80,1042415336882693115867868577814),(82,9298239956231530414112),(83,15791205656841020694554),(84,2515283741154743727621145616498722),(85,10470228001),(88,188022394642502),(89,2028471242300489109506482273075206),(91,1040449725315268631),(94,1472695771055865862),(95,6936818044912077586583),(96,8523328107241766830103),(97,1004420374916636815),(100,916151800548483178192161341490),(101,1540284404713398287),(104,1558293301570953227),(107,1004406631020896289),(109,30831187460379394424700950),(116,1135043461646614556),(119,16980516919),(121,4966318099),(122,289710311758856785499586412571),(123,113652235457531251960594505),(124,69823657405504043890573454),(125,31133529640788441071632390),(126,583944648238247788721427264646681865633798),(128,247617327555184481319606550551),(130,75564726734450643971006490),(136,1841990941238583302),(137,117269752556264099083395151),(141,563008782595235866),(143,436892596376313870),(147,199018853261347),(148,428),(149,94012204007450),(151,2028456387322359838346022978994186),(152,1121498565689401367),(153,102814069145646),(156,138555109081181),(161,9150666051479267893455),(165,454664764135704246773122379615954704531483),(166,2170465444918431516323609156255773),(168,960678044181284150342656262176),(173,594280738807008921465844850720),(174,157232109068302),(176,450413293010698269),(177,20106601917391464455243027384373608471),(179,16979853457),(180,122608097312795),(181,1135043459901522009),(193,1819509228529057826),(196,11745214503),(197,129205167112349),(198,2147663886),(201,1396211548909396023),(202,47834259308566),(203,102814874558598),(204,7896044216647773003834),(205,132506990534801),(208,190221015179275),(209,8523413684433464967302),(210,1080992560946405475),(213,12766687287315572318227),(214,13208413748962376736809),(217,114905475383328),(221,132506923581627),(222,1342130966160039946),(223,1819512527466618890),(225,264949393471234821048244518918),(226,1823976541990764550),(227,1841990940500246534),(229,11745337377),(230,123623216985037856403734538),(234,12987016787981905428497),(241,7895909108658951888924),(242,12214255649),(245,563003285641101341),(247,15052993577442018517068),(251,6174728221),(261,129204361502862),(269,1585320401323098144),(271,11437247068317661093903),(275,1139543212648005808),(279,1117024663345430617),(281,1693419988130267224),(283,206716307144808),(294,1657386792527724592),(295,963872585107054650),(296,190229135417370),(298,139105000128732),(299,508963386433069073),(304,1745010702),(305,24830951459),(306,12550668433),(308,9298275971834409844768),(316,1126002722589614234),(317,137451504287898),(319,1657386792527921200),(320,1040445325121503367),(321,1747451636638908488),(329,1837523629186318408),(331,95664692748343),(335,1711436585663037500),(336,1751918947952836614),(338,1769933346462318598),(340,222653386547206),(342,1585320401323032608),(345,31133529438104464922918922),(351,68726658097231),(352,15053106169082507141192),(353,188022394642454),(357,12027664488512367419398),(358,103375185313602399407554632),(359,12027736550504451858438),(361,8892371093803075444872),(362,837769589873180686),(366,113259563843727),(367,8523413693231168536710),(368,1751930493898776586),(369,9298240005716868595754),(378,1711436585662906428),(379,8117414155484147122321),(380,1085489569880154254),(382,837753100084658209),(384,15052993577442286829597),(387,68727597793372),(389,1612416766616059942),(390,1288059731944095769),(391,9298240005716868825102),(393,53332488683552),(394,508960090113040416),(396,32040150150964174559526958),(397,12987642814167827873808),(398,15052993577442018426905),(399,15053052125886106181711),(400,69823804979456633566838958),(402,32342566154381060164829198),(409,7785340978),(410,596754201993319784273983955086),(412,15052993577441346977817),(413,544997684231807063),(414,132503701790865),(415,1747451637511462984),(416,1040449725315334290),(418,6862891410293506129952),(419,2028481147634191950828891317288966),(421,111225787599529900205940815),(422,1540340479806816278),(425,47832447057934),(426,70729023456002026030497818),(427,58829241442374),(428,549708249222767296874497179670),(429,247613398103517339262421909510),(430,1135043455740772441),(432,1139543212648317117),(442,916151798998420677817390448690),(453,3691397142),(456,116562259992721),(460,1058470169796755610),(461,14966562849),(462,118211392749703),(474,12617867424),(476,112443752373287389384572978),(484,563016481458970684),(486,12987052816778052313120),(490,136905372631185),(491,1135020362305347662),(494,1080977167783157775),(518,1612398074985766950),(521,1753174),(525,8855274878243026100282),(528,136903627759817),(531,170427993727014),(536,1286289),(560,414376247842521110),(563,16913244316),(571,413),(572,10201727009),(574,432),(575,420),(591,3579064712150798041117),(595,416),(596,424),(607,13282160193960348811304),(608,463901001343385614),(609,15053083657681976754216),(610,1558357079889813530),(611,2147696662),(613,871585959134056320822714048544),(614,2031768),(615,9187577558973267247304),(616,53332220182560),(617,9150666051479267565703),(619,58830784872486),(621,7785431122),(623,53332488618016),(626,1135039063197065312),(629,563003285104230429),(631,26391433527334),(639,136901680381976),(640,1053968769124950074),(642,206716307021912),(644,463901001410535438),(647,1053968768856514614),(648,8486506676690668044441),(653,53331481591834),(657,1612416773058781282),(660,32989308706842),(666,247614002861602096447494873094),(675,927841588460568591),(679,24832032869),(685,16913440979),(688,3959685134),(689,3959685142),(691,72544035498868367010684970),(693,1585320400450592800),(695,6174728218),(702,32439284351002),(704,58830449360938),(706,9335174029561080512725),(707,3959873574),(709,15772401851),(715,59380809195562),(721,8523413693780991590574),(722,14020088509751939129436),(723,481918149437284378),(727,206716575621224),(728,1747451634491129890),(733,3449143),(734,1450030),(735,3514655),(736,3547451),(737,59380809392170),(738,199027308748835),(742,8634112167667311427626),(743,14563614836),(748,103365838348433),(753,8634112156669644849190),(754,13208413754460539248678),(756,886435798775119776134115835951),(757,16980361403),(761,12766281923774676959310),(763,136903022723096),(765,5906292791),(766,66526963752982),(767,8855364999164310536224),(771,8486322008206566809616),(772,481917599413035034),(774,3547447),(779,13208332681418425950255),(785,3187015),(788,68725987016736),(790,68725986951200),(793,262473514573395310948597170186),(795,549710667369743574252695142414),(798,3514703),(802,1116992771535339574),(805,3514711),(807,5906292758),(811,3514715),(815,262473514573395310948597170203),(821,1117025214175772872),(824,3449191),(825,136905304703000),(831,3481963),(835,8855473083357954695207),(843,1135043459364593742),(844,3416435),(845,3449203),(852,11745443982),(855,1288077326143455257),(857,14966808751),(858,96768432914478),(862,68727597662268),(864,1035927981665935530),(869,1058472368484516015),(878,1135035759427666013),(902,139100771762346),(907,1396163716932059174),(929,1116992771535577142),(936,16174686254),(1004,1085463728873414798),(1007,1117019159009239136),(1008,1117019161626460249),(1009,8855473062466562695215),(1010,1117024659184681049),(1012,1288077325875019790),(1013,8670969627573977489550),(1016,12483035163),(1018,119311441690777),(1024,1117021358502240355),(1025,8389599320),(1030,3481959),(1034,1040449725315334286),(1038,3547423),(1039,93469629595694),(1043,1288077326143643680),(1044,157234122457102),(1048,8486322025257252274310),(1052,112443752373287389384835154),(1053,103914385932346),(1054,3514721),(1056,767592345192441872949510070319),(1065,14362001441),(1066,3481903),(1071,262466865186225991416331493382),(1072,166029410197518),(1074,3547439),(1075,12617900192),(1078,1117010367546597430),(1080,131955220938833),(1081,16778748079),(1084,136351925075995),(1085,139100771664026),(1091,8191322757010028044430),(1092,190221686333466),(1101,1085481871218172070),(1104,10469769243),(1111,896312544523829383),(1112,16912711773),(1113,14161461427),(1119,132502963200105),(1122,8633913996085943459883),(1123,9298240005716868702286),(1134,132505379938511),(1140,1139543212648317098),(1149,3416427),(1151,1414189110826254383),(1162,262466865186225991416331452422),(1167,12483526683),(1171,14228807835),(1175,117659959230487),(1176,13577312604388663763017),(1177,819734300642893839),(1182,1085463728604979342),(1192,13356005721448725102666),(1194,9298122867041077305433),(1196,16175136976),(1199,1040449725517127830),(1200,1558314197057093658),(1206,1040449725315375251),(1208,13577312604388730871887),(1214,16980590833),(1216,1288077325875019805),(1217,16980517051),(1231,1288077325875019802),(1235,9150666051479267770566),(1244,7302553858654636807934968194465862),(1254,1126002723126485146),(1259,1288072926284955665),(1267,11812470941),(1291,265742616732319766),(1294,108208048433055081739894822),(1308,16174768288),(1309,190221686292539),(1310,563012083009781840),(1312,1666400588180938805),(1320,8486186851289478258711),(1322,69823804979453883109982342),(1328,1630361895557636173),(1332,14020088512500718198876),(1333,9298276032309361516649),(1342,1612347497450889254),(1348,127008760782983),(1349,190221350682683),(1352,15772115098),(1353,1035927976296177703),(1358,1044962122311057582),(1361,563012083009773610),(1362,136903762043084),(1366,12987016787981905813536),(1369,1126003273486483626),(1371,113259361722383),(1380,131951865233435),(1387,6936818044912077586578),(1398,102265051127866),(1401,1504261104783187982),(1419,136353804386393),(1420,132506923163790),(1421,190221350682650),(1422,1135035757279961163),(1427,8634076139426289926282),(1428,8855364996965891448886),(1429,927841582420713487),(1432,103365905424529),(1447,1139547061005811899),(1451,1135039055613829232),(1469,9187564043226314096814),(1471,113256879095883),(1473,1288061931168702478),(1476,132506722099345),(1479,1504245711217672239),(1483,113256140496911),(1485,103365838373009),(1487,1288059732145324039),(1490,1288055334098911249),(1495,12987070839973862440977),(1499,563012083009732650),(1506,11745337497),(1522,767614100285683728870908674075),(1525,1396172513025081391),(1526,8195009592078263245186414760230946),(1527,1010267275345448851108805279782),(1528,1288072928097067040),(1533,1126030211588513946),(1554,1080943082922696719),(1575,10552672619530864033806),(1577,1134986277444886544),(1581,927843781712404495),(1599,102266795638811),(1612,190222692925451),(1613,1414189110826295343),(1615,837755299107913761),(1616,13208350699117684908079),(1624,1288131758478589966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2500260 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1664023897d00c5 0x11e37e800f12aa 0x3c37d83a71475 0xa445fd858e8097) (w 0x43c32b804b0332 0x25542cc856f0252 0x3c37d80470dfa 0x1362cc82548097)) (q (w 0x11c02684450095 0x11e00786fd12aa 0xe2c0cc821d04f5 0x2c379892f0246) (w 0x112c2cc856f021e 0x3c37d80470dfa 0x12e439803a808f 0x104a026c1c10075))) (q (q (w 0x146023840b001e 0x4a42df86af008d 0x15600780510f3e 0x1dc410e81690129) (w 0x1d7406e80550716 0x1443cf80470016 0xe6c0554047801e 0x10c436b4047808e)) (q (w 0x192c02382c280a3 0x134c01d40478252 0x1f5415f879a80ab 0x18a438440578f9a) (w 0xb34311833e80c7 0x134432580b105ca 0x7a040c1290626 0x1ec2023c92f008e)))) (q (q (q (w 0x8243654025804a 0x2c02340838016 0x217c0a94047801e 0x195c2df851b1636) (w 0x2842ef40958252 0x39c11483a7104e 0x266007841310da 0x8a41d384810631)) (q (w 0x740f3886d0132 0x2660078413008e 0xc642ef84810141 0x8a407383a7104e) (w 0x28e073838a8143 0x7bc07080e5038d 0x20604080db0a36 0x232055c38309a1))) (q (q (w 0x6c40c285c3117e 0x33e15f8762818b 0x158206acaed08c1 0x1d5463f808101a2) (w 0x98c09486570eba 0x2061d384a70d32 0x39c4cf80db0fe1 0x1a642a782630102)) (q (w 0xe9c09484a70b7e 0x96404c4081803e 0x11b41a48047093e 0x1d74007801f074e) (w 0x2f1438740998016 0x2c02387550132 0x2f1448f80d48133 0x11c04c80e70142))))) (q (q (q (q (w 0xe9c236834903ce 0x1acc007800b003e 0x30c105409989aa 0x27a050c047001e) (w 0x284061c047178a 0x2c04040998132 0x11b4050c3490926 0x1c2068c6b3001e)) (q (w 0x11c02780d101ae 0x1c6023801d0132 0x131c07381050eb9 0x3c005801f0b32) (w 0x11c00e8bc5123e 0x2e6c0e98510801f 0x2c0ac80c3041e 0x3a04cc047003a))) (q (q (w 0x7403880990d66 0x71c18f400f808e 0x11e28287be803b 0x1ca43aa81610e1d) (w 0x58a038c75d0ebe 0x1dcc3bd8755079a 0x1dc4094883d0ad6 0x158403480b68133)) (q (w 0x30e02d81e4816f 0x3461b684590559 0x3560de81c50be9 0x25c206bc00f0b35) (w 0x173206ec48d091e 0xca442f40e58b2e 0x442b78a8b01c2 0x3c46e836681d7)))) (q (q (q (w 0xe4444382ba81db 0x100402140f1801e 0x1db207fc44b0c52 0x1ec5cf41038836) (w 0x3cc03682a080f7 0xc442df81130592 0x4a4268835709be 0x1dd43b681030eee)) (q (w 0x89a081c7730e56 0x4161b088e903a2 0x5ec39a8bb70e75 0x18c37e410782ee) (w 0xea031c401084a 0x6c4354410d809e 0x2fc42be80690076 0x4a42df81230ac2))) (q (q (w 0x158c06c85f70227 0x71c19c84fe822b 0x1b43958773007e 0x1ec09881290b7e) (w 0x16fc08a87710eda 0x182400b41158252 0x3fc143817d17da 0x1e6c3c9879102c2)) (q (w 0x71430c85ef0226 0x5dc02082e1054a 0x48c2b0857d0a52 0x11fc34d85bb0926) (w 0x104c07180df0452 0x5e08a856301ce 0xfc150833f02a1 0x15ac03d806d0132)))))) (q (q (q (q (q (w 0x1dec3b8876d079a 0x45400b87730e56 0x11dc094865d0b7e 0x176401d40178016) (w 0x158401682950a8e 0x1d5463f875900e2 0x176200bc0170016 0xe141ad407b852a)) (q (w 0x2dc36b8121088e 0x98c07180df010a 0x257c1cf847f0d36 0x1fc42688313065a) (w 0x1a409485bf02a6 0x8c20080d3102a 0x21600b80e70826 0x14ec14c8545189d))) (q (q (w 0xc84045848105ee 0x1fc41898445010a 0x11c0a98cb110f2 0x2ec35585bf0d36) (w 0x4a423f800712da 0x2c1a0839d08ee 0x257c1e2839f0802 0x104c40a80690046)) (q (w 0x11e00b80d301ce 0x10041b381b30fe1 0x216007802305ae 0x104c26385fd0fe1) (w 0x131c0348879010a 0x11e0238017031a 0x109403488290de9 0x3642098023102a)))) (q (q (q (w 0x202045c0d301ce 0x6342638069010a 0xd24249800b0116 0x11c09485bf002e) (w 0x8c20e80f8808f 0x8c0504081801e 0x11c005801700ca 0x1402d8852802f)) (q (w 0x2c00b804783ca 0x214c00580c280b7 0x96401a4085800a 0x140518852806b) (w 0x2c2fd81e48117 0x1dc417e824f10a6 0x5e00b800500b6 0x1d944628bb70ed1))) (q (q (w 0x1ec202dc50f0ec6 0xbc3e4400d801a 0x2f940ba818f0f72 0x6d402d82290c12) (w 0x11f4432847f0b76 0xa1c0e2861a805f 0x1e403a80ad0446 0x4d42b188ff0b4e)) (q (w 0x1ca40388c7f05aa 0x2c042847d0b82 0x1704017857b1936 0x3400b800b08fa) (w 0x22bc418402f8076 0x1d9a02dc00f06d2 0xd1c25786f304b2 0x1d64039834b01a2))))) (q (q (q (q (w 0x6c40dc830900b6 0x342878aa312a2 0x1d7c3b0802f009e 0x197400587650e52) (w 0x129c47d84770d1a 0x16e0088069002e 0x2bc11e84b30055 0x99c2a0853d012e)) (q (w 0x170423f869b0ce2 0x1da2015c0d308fa 0x2c2b182d500b6 0x1bcc0b6886680b7) (w 0x1b54013806b068e 0x4402d82990bb2 0xb542b1851b0cba 0xbc027847700e2))) (q (q (w 0x31fc3b287290ebe 0x3fc3e4405b8016 0x18c0d6826880d7 0x8f401585b10802) (w 0x6e429e82e10922 0x14a4114857d0906 0x38c23f869b0ce2 0x3408384c701b2)) (q (w 0x3fc3e9402b809e 0x267c209806b0056 0x16fc017804f0246 0xae00b805b0252) (w 0x1c040b08bc50e39 0xa1a031c7b90e66 0x186435083b901fa 0x14f41708491047a)))) (q (q (q (w 0x15f424181770372 0x11fc34d85290452 0x131c07180df0252 0x48c26380d900c6) (w 0x5c02d802b0af6 0x214017804f001a 0x5dc02080d48057 0xbe008857d01be)) (q (w 0x1da2020c5bf02a6 0x104c2cd857301fe 0x16fc0a9802f0eba 0x13540f384c70252) (w 0x25202dc00f0016 0x1d7402d80e101f6 0xbc3b0875f0e52 0x131c2df81530022))) (q (q (w 0x135400b800b0252 0xbe09181e70056 0x48c0a9821f0af9 0x16ec09485bf0076) (w 0x18e017805b88fe 0x133a038ca930b0d 0xadc1fc85850ab6 0x10540554073801e)) (q (w 0x18cc07981c6810b 0x1cc3b380850526 0x3ac20980f10766 0x1e403a87eb0a36) (w 0x1d6436a80d300d2 0xb45d284c702a6 0x4a42df865718fe 0x5c01d84d500ca))))))) (q (q (q (q (q (q (w 0x2c3b287290ebe 0x2c031875d001e 0x2c023802f0056 0x1a409581fc8057) (w 0x48c05385bf02a6 0xbe01582110452 0x14d2023c00b18fd 0xecc19582e907be)) (q (w 0x160426b8a7d09a2 0x6141b588dd0b86 0x7f40ff83350362 0x275c03480110a8e) (w 0x19c402384c702a6 0x1b54094847f0b7e 0xbc3b0875f0a1e 0x84400680170016))) (q (q (w 0x1f62017c00f0056 0x16fc0a980690256 0x8441148123014e 0x25645f85c280c7) (w 0x1a449e80c50fb1 0x16fc03d870f1706 0x2c03187610252 0xac0178211002e)) (q (w 0x66c3ac402f801a 0x13cc023802d06aa 0x1d8401d81b50b86 0xbc0058017052e) (w 0x29a017c02b001a 0xba020ca170082 0x16c023c0170106 0xe4c262836480b7)))) (q (q (q (w 0x54c3ac86d500d2 0x195c63f802d174a 0x41409487690b7e 0x16c007803b090e) (w 0x5c005802f008e 0x13c14b402f8056 0x11e005875d001a 0x102027c02f0fe1)) (q (w 0x2c3ae81e70422 0xac017804709aa 0x1c401d402b809e 0xbc005875d0056) (w 0x22c0f2402b802e 0x794114800b0056 0x1b02015c00b0056 0x2c10882a303a6))) (q (q (w 0x1dc2017c159002e 0xba416540418206 0x1ddc3ba85e314fa 0x14f407a8540808f) (w 0x1041a480470482 0x38c06f82a50c5e 0x1d543ba872b01ce 0x5423f869b0ce2)) (q (w 0x102023c7770a02 0x20e2020c0170056 0x10dc223833f082a 0xa8401381d5175e) (w 0xaa401f86a500fe 0x63400980410692 0x1dcc2808015008e 0x1ddc3b887750e56))))) (q (q (q (q (w 0x11fc34d84770cba 0xac3bc80170016 0xf343bd401383ce 0x298417082590506) (w 0x17fc55680770776 0x1dc439587730eda 0x23ec23b865d0eee 0x16fc0a98779094e)) (q (w 0x131c06c86f50252 0x140400587550026 0xc2013c02b002e 0x9c0c485e3057a) (w 0x267c20984c701a6 0x4c0a980690eaa 0x2c01581290b7e 0x2f41654013802e))) (q (q (w 0x9e07380e301be 0x70a018caa30151 0x92403c822b0442 0x4c423f85bb031a) (w 0x1794259877b0062 0x1cac3b985e90bc6 0x63c23f86710eee 0x5c3ba800b0eaa)) (q (w 0xac3bc80130076 0x96419d877a8027 0x4c002885305fa 0xac3b887750ef2) (w 0x4841aa4013802e 0x1cac1a48b89004e 0x2bca018c00b0eaa 0x316c080832508de)))) (q (q (q (w 0x1cac3b980310eda 0x4a431e87770ee2 0xba425681e70026 0x1dd43aa818f0bc6) (w 0x2c23f86710bd2 0x1df2018c02b002e 0x226c1b580ef09d6 0xc0402481c6807f)) (q (w 0x13cc26f85c309b2 0x12b4298852d06d6 0x6142f18a7d05d2 0x8445e28711007e) (w 0x37c37a80310076 0x1cac3b980e301b2 0x1ddc3b887550eea 0x129c47d847f0ce2))) (q (q (w 0x5c28080130016 0x2e2436b40318056 0x17a462d806f095a 0x29f201fc0170016) (w 0x7f40c281b1012a 0xfc01d821103fe 0x1dd4018818d00d2 0xac23f86710eee)) (q (w 0xea018c013002e 0xbc0c9403f8122 0x4c018800510a6 0x5c3ba847f0b76) (w 0x4e015800b0eaa 0x130402281c5037d 0xbe06f80e3029e 0x146c3bd80850505)))))) (q (q (q (q (q (w 0x1fd407883b300e6 0x1d462d87eb05c2 0x1b5c017815300d2 0x1dd4395877304ae) (w 0x1de400984d50ee2 0x34c00b81290b7e 0x36437a80e70826 0x3c015800b0eaa)) (q (w 0xc4041803a8063 0x622018c0170026 0x16ec3aa824700d2 0xac020c18d08fe) (w 0x1dd401f80310016 0xc423f85bb0eaa 0xc600b800b0056 0xc464f816500a1))) (q (q (w 0xd12018c02b0ee2 0x32c4034833506d6 0xc43b88211178a 0x36437a81290b7e) (w 0x3c015800b0eaa 0x258403a8914807f 0xbc3be81530a36 0xd2401f803b020a)) (q (w 0x13543b887750e56 0x16fc01884870026 0x38c00b81290cae 0x2c015875501be) (w 0x32c40348b18807f 0x16fc0188013178a 0x1d5406c86f50252 0xb2022c02b0016)))) (q (q (q (w 0x1db4022803b005e 0x5c3ba872b007e 0x1354005802b0eaa 0xac02080138026) (w 0x10341b3403f8016 0x1b5c5c48393095a 0xec0c78c5b00de 0x4c0c68069007e)) (q (w 0x5c3ba847f0ce2 0xc4005802b0eaa 0x39c02f4013801e 0x144298c9f0396) (w 0x1d5400b87750026 0x4e01587710016 0x181c3438baf0f91 0x81c0144017831e))) (q (q (w 0x1e541ba879a8053 0xc631687688057 0xfe20080230fc1 0x86a020c4210101) (w 0x116094883d1162 0xd9a023c00f07f9 0x3c1b44049801e 0x1460078364809f)) (q (w 0x17aa02dc00f07f1 0x3c2c5405f801e 0x1c600782f880c7 0x18da039c00f164d) (w 0x3c1ac4077801e 0x3e007803680f7 0xea01bc03f162d 0x79c54e403f833e))))) (q (q (q (q (w 0x2060f381a280ff 0x2dea041c1e714a9 0x1b0401d408583ce 0x246140803a8117) (w 0xea04ac1e70b45 0x2f1401d401b8036 0x2660f3815a812f 0x214a01ac0350075)) (q (w 0x122c29e403b800a 0x6943e240a18922 0xaf418589588147 0x212053c8dd01da) (w 0x7ac3ce40ab8912 0x4a05bc7910e2a 0x13400940bb84ba 0x1f1c55187d4809b))) (q (q (w 0x13942e140c38fa2 0x1c3400940c58f5e 0x31606287b081a3 0x4a06ac5770025) (w 0x9c400940e18392 0x3b6145801281d7 0x4a077c5750025 0xa3400940f184e6)) (q (w 0x3d6144801281e7 0x4a07cc26f0025 0x2ec41d40fb84da 0x17e02f801281fb) (w 0x4a07fca390025 0x18c00941019522 0x40e1cc801280c7 0x4a082c87b0025)))) (q (q (q (w 0x2b5c00940bf817e 0x44e5a78012820f 0x4a08ac1330025 0x65c009411984ca) (w 0x4865598012823b 0x4a091c2790025 0x12c0094125939a 0x4ae0dd80128097)) (q (w 0x2096c33d0025 0xe400940018176 0x4c64c180128073 0x4a00dc01b0025) (w 0x21c00940338066 0x4e0c58012810f 0x1502017c0bb005d 0x37c05680af0a1e))) (q (q (w 0x1da43a1853a815b 0x20043e340af8a1e 0xdc551835c8177 0x314c53486ea806f) (w 0xde01b87e48267 0x4d63b08aa30ed1 0x4ee0b6816f0995 0xc206ec0dd0f25)) (q (w 0x3ac06b40319652 0x2ab42e2814a81d7 0x11f440e8377062a 0x4a431e84770cba) (w 0x1a3406e84a90cfe 0x161449340dd88ee 0x19d44dc413d80b6 0x173209fc2e1004e)))))))) (q (q (q (q (q (q (q (w 0x56407f4147918e 0x2600481148293 0x4564ac85230091 0x53c0e6414b8906) (w 0x5462b781ef1932 0x1ad2045c5bd0115 0x13404541558b7a 0x1d8c09a87648117)) (q (w 0x1da41e48764826b 0x1c7a0abc7670ec6 0x56e56487250b4a 0x15bc58d83110db9) (w 0x54c00884c682c3 0x22a008c1290b7e 0xe9c047408b8016 0x192c00f80b110da))) (q (q (w 0x3d4078408f8252 0x3e406b40b1809a 0x102405240f98162 0x50c00f8009021a) (w 0x17c08084890036 0x22c200dc0f90116 0x43443882ad0276 0x16f412d82a31662)) (q (w 0x3ec00d8129107a 0x17c080804b0162 0x5642de82a28037 0x2c402580fb0036) (w 0x1da406787588037 0x1c3c08b811a814b 0x33e3b187690eb2 0xaea025c0d50095)))) (q (q (q (w 0xf6416988dd0042 0x2cc4085846705ba 0x155c12d8109012e 0x3d435a80c70172) (w 0x34407f8751046a 0x2c4026808b0036 0x552010c0eb0037 0x43c04bc15300d2)) (q (w 0x4a42df80210036 0x3a40af810c818f 0x24402f8063023a 0x6c06380210116) (w 0x22c02a811c8043 0x43c0b085f280ab 0x4a432b803b000a 0x8402f848900aa))) (q (q (w 0x3fc00d804b018e 0x35a00dc0c702b2 0x2c00d4021810e 0x150c08b815a8037) (w 0x2fc459895e8097 0x1ad202ac0ed01e2 0x9642de892f013a 0x134045801b00aa)) (q (w 0xa8c12c817280ab 0x6c00485bd01ea 0x3b4083400980aa 0x1114189810c80ab) (w 0x2a942008067028a 0x19e076801b00b6 0x1834043c7170149 0x7c16f818508fa))))) (q (q (q (q (w 0x87445980b900ce 0x15407680f1017e 0x22c02f80130912 0x24a009c009009a) (w 0x16c200821b1142 0x3d407880bf1166 0x134009805f1162 0x240318129107a)) (q (w 0x2c410e80868027 0x183400f82df030a 0x18c244847d0026 0x26004808b00be) (w 0x43c09485bf012d 0x2a22004c04d0012 0x4e01f881f0042 0x4c00480350035))) (q (q (w 0x26005808b009a 0x22c400680370625 0x5640b8816f018a 0x4e0d880f5076a) (w 0x7d403781331849 0x31400680170186 0x1ae4094883d026a 0x564254885508ee)) (q (w 0x38400980f5076a 0x4e02f81b10012 0x39200bc0171525 0x13043e187c909ea) (w 0x6e0a3856700fa 0x6c40048063026a 0x262009c01300be 0x2412c847900a6)))) (q (q (q (w 0x12c2674021803e 0x11dc35c84210086 0x7c4c081e2806b 0x22c41898401006a) (w 0x4d40b8816f018a 0xd60ac81290b7e 0x1bc3f18aa30dd5 0x5c0fa84ef184a)) (q (w 0x4a441e8135004a 0x46200bc4a910aa 0x8201ac1b1006a 0xd40048017000a) (w 0x38402f81b10026 0x17c07081350036 0x40a009c0090362 0x6e0098017890e))) (q (q (w 0x863e382570dd1 0x1f243e78a6b1941 0xde010803d006b 0x2cc201ac0350ed1) (w 0x3d4266803d842a 0x30940ae86e6807f 0x3b40ab80e9006e 0x203409485bf04fa)) (q (w 0x843a140378952 0x173c02d40218a8a 0x14f419980bb003e 0x22cc06480350042) (w 0xdc07880bf043a 0x20340098105007e 0x6c23f869b0952 0x2fac3e4401b8012)))))) (q (q (q (q (q (w 0x29441c540218ed2 0xde23f85bb0486 0x49c2a589310299 0x1ae434684f50b4a) (w 0x1d94254867f08ee 0xdc3b0875d0e1e 0x56401288b10042 0x87405084310232)) (q (w 0x41407a80f1007a 0x5c23f869b0b76 0x1f2412b86ea8043 0x1d8c3b280290ed2) (w 0xdc0f2875d0daa 0x3d4078821d04b2 0x41400d80170042 0x44a009c0090026))) (q (q (w 0xbc0a9401783ae 0x4c4009401b831a 0x16fc430801a8043 0x6e25488550252) (w 0x7140d6848d0305 0x38c0db84831942 0x2184260801b015a 0x12a44068855031a)) (q (w 0x16ec0c784270d36 0xe4c18d402588fe 0x1c4335802986d6 0x222017c129107a) (w 0x120c11581ad0e5a 0xbc3cb802b0f26 0x94034807d00de 0x16ec254880d084e)))) (q (q (q (w 0x240c7847f0d36 0x6dc0e38bee804b 0x130405680e3035e 0x11fc34d818d0a12) (w 0x12a4406818f0932 0x1e6c5c486e88057 0x12b4015807d00de 0x1ce405d87cd0932)) (q (w 0x2034289818f004a 0x19e2012c0090952 0x8dc17884bf0552 0x11dc35581871006) (w 0x8da017c0e30a8a 0x7cc0fa81c3035e 0x38c017c02f084e 0x16fc0c68153015a))) (q (q (w 0x215423b86ab0252 0x11fc34d85bb0952 0x15143e187b90e66 0x1c41c9866a806f) (w 0x1f403787950dc6 0x1f1c3e4803700d2 0x962898009004a 0x1af414f83310165)) (q (w 0xde05a80010472 0xdc0c8801909ad 0x16fc0c68153002a 0x1a6c29e86b90252) (w 0x12a440680f708fe 0x1af201bc4770d56 0x71c3ae82390582 0xdc03c80750002))))) (q (q (q (q (w 0x1d8c29e80f7016a 0x1da428787670e86 0x1ca43af8761015e 0x1aac406869b004a) (w 0x18c23b84a908fe 0x601080130012 0x11c2ad82bd1439 0x39c00f8aa500b6)) (q (w 0x96004818f01a6 0xaa014c0290091 0x2154430801b0906 0x94123401b8952) (w 0x12a440680a70572 0x1a40c7847f0b76 0x4fc12340258012 0x120c65084d705d2))) (q (q (w 0x943cb87930e5a 0x63c00d807d00ea 0x12a4406855d0a26 0x6e004847f0b76) (w 0x63406c82590e01 0x1c19140258036 0xae40f081d7020e 0x8641ea80510a5e)) (q (w 0x1bc3ca86e30726 0x6c012806900fa 0x401080630012 0x10dc17a40078026) (w 0x153429e84db0472 0x11dc35c875f0566 0x130a012c47f0d36 0x6417481af038e)))) (q (q (q (w 0x9426b808d03e6 0x6340a980ad002a 0x1da4394855d0a26 0x12a442a81290b7e) (w 0x143c3b0847f0d36 0xe4c0a540158ec6 0x540348b2b1266 0x12a4406812b0ec6)) (q (w 0x8400080070ec2 0x600984870012 0x40ac80ff0025 0x1e17480268003) (w 0x1eba009c17102cd 0x16fc4cf801f00d6 0x9a00ac10f0252 0x135c36886e9096a))) (q (q (w 0x19ac00683931942 0x203400d8071031e 0x9a00cc0090952 0x1b4465084d70962) (w 0x126200dc18f0dca 0x1cdc0518617000e 0x860c784a9101a 0x9c02384250ddd)) (q (w 0x328426b84b1057a 0x63c06c80d3001a 0x123425981c2804b 0x32842f280c31482) (w 0x9401a800d0906 0x12a440680190042 0x2b45d28011005a 0x1a4263847f0d36))))))) (q (q (q (q (q (q (w 0x267c00f815300ea 0x63c08781290b7e 0x240008063002a 0x328400384d68023) (w 0x63c00887970e5a 0xb4254880d002a 0x16fc0a98075098e 0x408780630252)) (q (w 0x4c38040078012 0x2a426b40118dc6 0x6c438186ff0dde 0x8400d81210026) (w 0x12a440680f30262 0x1d406c80ef0af6 0x54c06c8011031e 0x43c2638ba5005a))) (q (q (w 0x1c004847d103a 0x5a003c0630002 0x4c40798121027a 0x34c03280ef0072) (w 0x40878007098e 0xc2402e849c8023 0x25440f681e9049a 0x1a343b2813509ea)) (q (w 0x23ec23f867108ee 0x1d8c3b0850f094e 0x452009c76900d2 0x1a400880130726) (w 0xb40a986d50eb2 0x1c2878761174a 0x11f423f881d0ce2 0x240008063021e)))) (q (q (q (w 0x460208142800f 0x2074263899f0181 0x2a24041401388fa 0x7a008c0090022) (w 0x874092401586a6 0x96406e86fc802f 0x4a42df81530ce6 0x17dc031818d01b2)) (q (w 0xc7200cc18d01b2 0xc3408884eb06fa 0x1be438a8b97016e 0x1e7408c817102de) (w 0x1f41ee87930e5a 0x17c00c8ab700f2 0x6600481290b7e 0x6dc1a8844f0039))) (q (q (w 0xb8c5bf87ad14d2 0x18f406e800d0f6a 0x219443084770d72 0x63407180df08fa) (w 0x2409485bf02a6 0x1f445ab802e8037 0xc3c00d87bd0f96 0x124c23b86ab0c1a)) (q (w 0x37c23e886510c2 0x16fc0a9818d01c6 0xca00dc0090252 0x1c540b68141019a) (w 0xa7c222813704fa 0x1a5c3cd86f9060e 0x43c00d879d118e 0x16fc0c6815301b2))))) (q (q (q (q (w 0x6e23b86b90252 0xc1c00483d7172d 0x1f43ce879b118e 0x17c00380190036) (w 0xb3a00cc00900c6 0xd4403682e5017a 0x18f42498b1d171e 0x219400488610fd2)) (q (w 0x63407180df08fa 0x1da00dc1290b7e 0x1ed418883130802 0x12b400685af0272) (w 0x11dc355801b00fe 0x6340698009010a 0x4a42df87e9003e 0xbc3cd401b8912))) (q (q (w 0x1e4c3cb879d0d2e 0x218406f80e30036 0x16fc249818d02a6 0x11f430688650252) (w 0x21428984770d56 0x10a00dc0090912 0x8cc200811708a6 0x11dc355807f095a)) (q (w 0x1a5c3cd87150be6 0x2adc03e812d0f3a 0x1c00c80850036 0x4a432b848900be) (w 0x11200cc0630012 0x12042008541002e 0x44011839f0f6e 0x34c00f810f12be)))) (q (q (q (w 0x16fc0c687e902a6 0x35423f869b0252 0x6e1da8122802f 0x45c39280fd02de) (w 0x1bc00986eb021e 0x2406a801700d2 0xe9c1a68080802f 0x1bc3758489001e)) (q (w 0x7c07387e900d2 0x192c00b84890022 0x3e00481290b7e 0x18c24480110029) (w 0xdac0f4807a802b 0x1a3427a8a3d04fe 0x36c3d9401788ee 0x1fc25680170e6e))) (q (q (w 0x53c00683490926 0x4400f80690026 0x3c00a80630912 0x24003805f0032) (w 0x3e0b582c2801b 0x1a403782bd0051 0x11dc0c6808f0cba 0x25400f80e7010a)) (q (w 0x2400680630912 0x36003801900be 0x162008c0310eb9 0xb459580cf023e) (w 0x18c008875d0eb2 0x4602f800d0012 0x15bc201865f0879 0x18a41d382eb06fa)))))) (q (q (q (q (w 0xd243af862d0896 0x8c00f81290cae 0x1da403280070022 0x1d7426a805f001a) (w 0xdf40a84013801a 0x26c22583a701b6 0x1ca4249875d0c5a 0x195c2df83490ebe)) (q (w 0x8c00f87650252 0x4c3b1876900ca 0x1c008805f0eca 0x21b43224013801a) (w 0x8c00980630156 0x3403287690022 0x2c004800700be 0x4bc1b78060800f))) (q (q (w 0x1f40ca81a1080a 0x1cec1d3864f0356 0x16fc3e987d50f3a 0x3609486570c96) (w 0x460ac8119013d 0x9644f3821508f1 0x1c008c1590022 0x129425682368027)) (q (w 0x11dc355808f057a 0x153c01c800d0a8a 0x39c002847f0d36 0xe402b803b03ca) (w 0x1c01d80050026 0x3603184890012 0x360068149000d 0x984306807d1081)))) (q (q (q (w 0xec0f280e708fa 0x40878009000e 0x3a2006c00b001a 0x4e01d88b103ee) (w 0x35407681590035 0x1a4128804e802b 0x195c00a810f04c2 0x2c0f280e70252)) (q (w 0x2a2403940158076 0x122404089a70006 0x3404782bd002a 0xe400880130016) (w 0xe0048007000a 0x1ebc3ef8a930119 0xb9c1dd84510c66 0x222458d80cb045e))) (q (q (w 0x44047800f0c9e 0x153c09486570c96 0x1401c847f0d36 0x794073826100ea) (w 0x4087803b0016 0x1c00480030016 0x56407f800d0692 0xe)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s2500260 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1181 u95 95) u119 119),Z2223,Z3543⟩,⟨Z330,Z1507,Z2488,Z3808⟩,⟨(R u92 Z597 92),(R u98 Z1839 98),Z2781,Z3934⟩,⟨(R u18 Z898 18),Z2027,(R Z3200 u61 61),Z4081⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1239 57),Z2257,Z3632⟩,⟨Z404,(R u96 (R u92 Z1649 92) 96),Z2624,Z3842⟩,⟨(R u45 (R u15 Z633 15) 45),(R (R Z1900 u97 97) u109 109),(R Z2884 u55 55),Z3957⟩,⟨Z963,(R u45 Z2065 45),(R u63 Z3267 63),Z4116⟩⟩,⟨⟨(R u1 Z206 1),Z1355,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3690⟩,⟨(R u65 Z447 65),Z1752,Z2671,Z3881⟩,⟨Z720,(R u98 Z1948 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4020⟩,⟨(R u86 Z1051 86),(R u34 Z2135 34),Z3339,Z4151⟩⟩,⟨⟨(R u86 Z276 86),Z1455,Z2374,Z3760⟩,⟨(R u15 Z525 15),(R Z1795 u97 97),Z2732,Z3910⟩,⟨(R u15 Z782 15),(R Z2005 u119 119),(R Z3092 u59 59),Z4044⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2191 u47 47) u59 59),Z3464,(R u86 (R u82 Z1120 82) 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u96 (R u86 Z1210 86) 96),Z2229,Z3577⟩,⟨Z345,(R u96 (R u86 Z1528 86) 96),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3817⟩,⟨(R u92 Z608 92),Z1852,(R u86 Z2788 86),Z3939⟩,⟨Z924,Z2034,Z3211,Z4095⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),Z2269,Z3639⟩,⟨(R u1 Z414 1),(R u34 (R u1 Z1668 1) 34),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z650,(R u34 Z1910 34),Z2904,Z3983⟩,⟨(R Z969 u81 81),(R u45 Z2077 45),Z3317,Z4122⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1367 u31 31) u59 59),(R u45 Z2331 45),Z3719⟩,⟨Z459,Z1765,Z2681,Z3885⟩,⟨(R u15 Z725 15),Z1958,(R u57 Z2969 57),Z4026⟩,⟨(R u86 Z1058 86),(R u98 Z2151 98),Z3412,Z4157⟩⟩,⟨⟨Z300,(R (R Z1471 u31 31) u61 61),(R (R Z2379 u109 109) u112 112),Z3764⟩,⟨Z536,(R u34 Z1802 34),(R Z2747 u119 119),Z3916⟩,⟨Z795,(R Z2010 u119 119),Z3111,Z4049⟩,⟨Z1132,Z2197,Z3495,Z1132⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1217 96),Z2236,Z3591⟩,⟨Z353,(R u86 Z1535 86),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R u15 Z619 15),(R u45 Z1866 45),(R u86 Z2799 86),Z3945⟩,⟨Z936,Z2044,(R Z3226 u128 128),(R Z4105 u112 112)⟩⟩,⟨⟨Z176,Z1273,(R Z2274 u112 112),Z3651⟩,⟨(R u1 Z423 1),(R u34 Z1724 34),Z2653,Z3863⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),(R Z3999 u112 112)⟩,⟨Z1023,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3323,(R Z4136 u112 112)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1393 u95 95) u123 123),(R u45 Z2337 45),Z3735⟩,⟨(R (R Z509 u66 66) u90 90),Z1777,(R (R Z2697 u84 84) u114 114),Z3898⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1982 u47 47) u55 55),Z2978,Z4032⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2158 98),Z3432,Z4163⟩⟩,⟨⟨(R u15 Z309 15),Z1493,Z2448,Z3787⟩,⟨Z554,(R u34 Z1813 34),(R Z2752 u119 119),Z3922⟩,⟨(R u96 Z820 96),Z2016,(R (R Z3118 u123 123) u128 128),(R Z4056 u112 112)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2205,Z3505,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u86 Z1224 86),Z2242,Z3598⟩,⟨Z400,(R u96 Z1542 96),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R u45 Z628 45),Z1875,Z2878,(R Z3952 u112 112)⟩,⟨Z941,(R Z2058 u112 112),(R u127 Z3255 127),Z4110⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1293 18),(R u45 Z2285 45),Z3682⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2657,Z3873⟩,⟨Z695,(R u98 Z1937 98),(R u57 Z2932 57),Z4013⟩,⟨Z1043,(R u34 Z2125 34),Z3331,Z4141⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u92 Z1439 92) 96),Z2343,Z3741⟩,⟨(R u15 Z518 15),Z1790,(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨Z777,Z1991,(R (R (R Z3015 u90 90) u114 114) u121 121),Z4038⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2166,Z3458,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1497 u95 95),(R Z2457 u47 47),Z3799⟩,⟨Z565,(R u98 Z1828 98),Z2761,Z3928⟩,⟨(R u18 (R u1 Z838 1) 18),Z2020,(R (R Z3175 u109 109) u121 121),Z4061⟩,⟨Z1167,(R Z2219 u123 123),Z3536,Z1167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1182,Z2224,Z3559⟩,⟨Z333,Z1510,(R u57 Z2499 57),Z3810⟩,⟨(R u92 Z601 92),(R u98 Z1840 98),Z2782,Z3935⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2028,(R Z3201 u61 61),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1242 57),Z2258,Z3633⟩,⟨Z405,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2630,Z3847⟩,⟨(R u45 (R u15 Z634 15) 45),(R (R Z1903 u97 97) u109 109),Z2897,Z3959⟩,⟨(R (R Z964 u81 81) u84 84),(R u57 (R u45 Z2070 45) 57),(R u63 Z3269 63),Z4118⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3691⟩,⟨(R u65 Z449 65),Z1754,Z2673,Z3882⟩,⟨Z721,(R u98 Z1949 98),Z2965,Z4022⟩,⟨(R u86 Z1052 86),(R u34 Z2137 34),Z3341,Z4153⟩⟩,⟨⟨(R u86 Z281 86),Z1464,Z2375,Z3761⟩,⟨(R u15 Z529 15),Z1799,Z2743,Z3912⟩,⟨(R u15 Z784 15),(R Z2007 u119 119),(R (R Z3093 u28 28) u59 59),Z4045⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2193 u47 47) u59 59),Z3465,(R u86 (R u82 Z1121 82) 86)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1211 86),Z2230,Z3578⟩,⟨(R Z347 u79 79),(R u96 Z1529 96),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u92 Z610 92),(R u45 Z1854 45),Z2793,Z3941⟩,⟨Z926,Z2040,Z3212,Z4099⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),(R Z2270 u112 112),Z3641⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨Z652,(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3985⟩,⟨(R u18 Z971 18),(R u57 (R u45 Z2083 45) 57),Z3318,Z4123⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1369 92),(R u45 Z2332 45),Z3722⟩,⟨(R Z484 u2 2),Z1768,Z2690,Z3886⟩,⟨(R u15 Z726 15),Z1959,(R u57 Z2971 57),Z4028⟩,⟨(R u86 Z1059 86),(R u98 Z2152 98),Z3417,Z4158⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z1473 u31 31) u61 61),(R u127 Z2425 127),Z3765⟩,⟨Z542,(R u34 Z1810 34),(R Z2748 u119 119),Z3917⟩,⟨Z814,Z2011,(R u92 Z3112 92),Z4051⟩,⟨Z1135,Z2198,Z3496,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1218,Z2239,Z3594⟩,⟨Z388,Z1536,Z2594,Z3830⟩,⟨(R u15 Z620 15),(R u45 Z1867 45),Z2859,Z3947⟩,⟨Z937,Z2047,(R Z3227 u128 128),Z4106⟩⟩,⟨⟨Z185,(R (R (R Z1283 u81 81) u90 90) u121 121),(R Z2275 u112 112),Z3661⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),Z2654,Z3864⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1924 34),(R Z2911 u128 128),Z4005⟩,⟨Z1037,Z2117,Z3325,(R Z4137 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 (R u92 Z1426 92) 96),(R u45 Z2339 45),Z3737⟩,⟨Z512,Z1778,(R (R Z2699 u84 84) u114 114),Z3900⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1983 u47 47) u55 55),Z2991,Z4033⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2160 98),Z3434,Z4164⟩⟩,⟨⟨Z310,(R Z1494 u95 95),Z2449,Z3789⟩,⟨Z558,(R u34 Z1815 34),Z2753,Z3923⟩,⟨(R (R Z825 u79 79) u112 112),Z2017,(R u127 Z3152 127),Z4057⟩,⟨(R (R Z1154 u31 31) u55 55),Z2211,Z3521,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u96 Z1228 96),Z2243,Z3603⟩,⟨Z401,(R u86 Z1546 86),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R u15 Z630 15),Z1881,(R Z2880 u55 55),Z3953⟩,⟨Z960,(R Z2059 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z4112⟩⟩,⟨⟨Z194,(R u18 Z1297 18),(R u45 Z2294 45),Z3684⟩,⟨(R u65 Z441 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2664,Z3874⟩,⟨Z701,(R u98 Z1942 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4015⟩,⟨(R Z1044 u22 22),(R u34 Z2128 34),Z3333,Z4143⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R (R Z1444 u84 84) u90 90) 92),Z2344,Z3756⟩,⟨(R u15 Z519 15),Z1791,(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R u15 Z778 15),Z1993,(R (R (R Z3016 u90 90) u114 114) u121 121),Z4039⟩,⟨(R u86 (R u82 Z1114 82) 86),Z2170,Z3460,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1499 u95 95),(R Z2458 u47 47),Z3800⟩,⟨(R Z588 u28 28),(R u98 Z1829 98),Z2767,Z3929⟩,⟨(R u18 (R u1 Z840 1) 18),Z2021,Z3177,Z4063⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2220 u123 123),Z3538,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1189,Z2226,Z3574⟩,⟨Z336,Z1519,Z2511,Z3813⟩,⟨Z606,(R u98 Z1841 98),(R u86 Z2783 86),Z3936⟩,⟨Z917,Z2029,Z3208,Z4091⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1245 57),Z2259,Z3635⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨(R u45 Z637 45),Z1905,Z2898,Z3960⟩,⟨(R (R Z966 u81 81) u84 84),(R u57 Z2074 57),(R u63 Z3270 63),Z4119⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2329,Z3716⟩,⟨(R u65 Z450 65),Z1763,Z2678,Z3883⟩,⟨Z722,(R u98 Z1950 98),(R u57 Z2966 57),Z4023⟩,⟨(R u86 Z1053 86),(R u98 Z2145 98),Z3375,Z4154⟩⟩,⟨⟨Z288,(R (R Z1469 u31 31) u61 61),(R (R Z2377 u109 109) u112 112),Z3762⟩,⟨(R u15 Z530 15),(R u34 Z1800 34),Z2744,Z3913⟩,⟨(R u15 Z786 15),(R Z2008 u119 119),(R (R Z3094 u28 28) u59 59),Z4046⟩,⟨(R u86 Z1126 86),(R (R Z2195 u47 47) u59 59),Z3467,(R u86 Z1126 86)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u86 Z1212 86),Z2233,Z3579⟩,⟨(R Z348 u79 79),(R u96 Z1530 96),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z613,Z1855,(R u86 Z2794 86),Z3943⟩,⟨Z934,Z2041,(R Z3224 u128 128),Z4101⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1254 57),(R Z2271 u112 112),Z3642⟩,⟨(R u1 Z420 1),(R u34 Z1719 34),Z2647,Z3860⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨(R u18 Z974 18),Z2094,Z3319,(R Z4133 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1370 92),(R u45 Z2333 45),Z3724⟩,⟨Z486,Z1769,(R (R Z2695 u84 84) u114 114),Z3895⟩,⟨(R u15 Z729 15),Z1971,(R u57 Z2972 57),Z4029⟩,⟨Z1063,(R u98 Z2154 98),Z3418,Z4160⟩⟩,⟨⟨(R u15 Z305 15),Z1480,(R (R (R Z2430 u79 79) u109 109) u112 112),Z3773⟩,⟨Z547,(R u34 Z1811 34),(R Z2749 u119 119),Z3918⟩,⟨(R u96 Z815 96),Z2013,(R u92 Z3113 92),Z4053⟩,⟨Z1141,Z2200,Z3498,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u96 (R u86 Z1222 86) 96),Z2240,Z3595⟩,⟨Z395,(R u96 (R u86 Z1540 86) 96),Z2598,Z3831⟩,⟨(R u15 Z621 15),Z1868,Z2871,Z3949⟩,⟨Z938,Z2053,(R Z3229 u128 128),Z4108⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R (R (R Z1285 u81 81) u90 90) u121 121),(R u45 Z2281 45),Z3670⟩,⟨(R u1 Z426 1),(R u98 Z1735 98),Z2655,Z3866⟩,⟨Z671,(R u98 Z1932 98),(R u57 Z2920 57),Z4007⟩,⟨Z1038,(R u34 Z2119 34),Z3327,(R Z4139 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 (R u92 Z1427 92) 96),Z2341,Z3738⟩,⟨(R u15 Z513 15),Z1780,Z2700,Z3901⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R Z1984 u47 47) u55 55),Z3003,Z4034⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2161 98),Z3437,Z4167⟩⟩,⟨⟨(R u15 Z314 15),(R Z1495 u95 95),Z2453,Z3793⟩,⟨(R Z559 u79 79),(R u98 Z1826 98),Z2755,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),Z2018,(R u127 Z3154 127),Z4059⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2217 u123 123),Z3524,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1235,Z2252,Z3613⟩,⟨Z402,(R u96 (R u92 Z1643 92) 96),(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨(R u45 (R u15 Z631 15) 45),Z1882,(R Z2881 u55 55),Z3955⟩,⟨Z961,(R Z2063 u112 112),(R u63 Z3265 63),Z4113⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1306 18),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3686⟩,⟨(R u65 Z443 65),Z1746,Z2665,Z3875⟩,⟨Z718,(R u98 Z1943 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4017⟩,⟨(R Z1046 u22 22),(R u34 Z2131 34),Z3335,Z4145⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),Z1447,Z2345,Z3758⟩,⟨Z522,Z1792,(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨(R u15 Z779 15),Z1997,Z3071,(R Z4041 u112 112)⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2174,Z3462,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z320 15),Z1500,(R Z2459 u47 47),Z3803⟩,⟨(R Z590 u28 28),(R u98 Z1836 98),(R Z2776 u22 22),(R Z3931 u112 112)⟩,⟨(R u18 Z891 18),Z2025,(R Z3198 u61 61),Z4064⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2221 u123 123),Z3539,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1192,Z2228,Z3575⟩,⟨Z342,(R (R Z1526 u22 22) u32 32),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3816⟩,⟨(R u92 Z607 92),Z1850,Z2787,Z3938⟩,⟨Z922,Z2031,Z3209,Z4093⟩⟩,⟨⟨(R u65 Z127 65),Z1247,Z2265,Z3637⟩,⟨(R u1 Z411 1),(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),Z3849⟩,⟨(R u45 Z638 45),(R u34 Z1906 34),Z2901,Z3981⟩,⟨(R (R Z967 u81 81) u84 84),(R u57 (R u45 Z2076 45) 57),(R u63 Z3272 63),Z4120⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1366 u28 28) u31 31) u59 59),(R u45 Z2330 45),Z3718⟩,⟨(R u65 Z452 65),Z1764,Z2679,Z3884⟩,⟨Z723,Z1955,(R u57 Z2968 57),(R Z4025 u112 112)⟩,⟨(R u86 Z1057 86),(R u98 Z2148 98),Z3385,Z4156⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1470 u31 31) u61 61),(R (R Z2378 u109 109) u112 112),Z3763⟩,⟨(R u15 Z531 15),(R u34 Z1801 34),Z2746,Z3914⟩,⟨Z790,(R Z2009 u119 119),(R (R Z3096 u28 28) u59 59),Z4048⟩,⟨Z1129,(R (R Z2196 u47 47) u59 59),Z3488,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u96 Z1216 96),Z2235,Z3589⟩,⟨(R Z352 u79 79),(R u86 Z1534 86),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨Z618,(R u45 Z1860 45),(R u86 Z2795 86),Z3944⟩,⟨Z935,Z2043,(R Z3225 u128 128),Z4103⟩⟩,⟨⟨Z158,Z1256,(R Z2272 u112 112),Z3644⟩,⟨(R u1 Z421 1),(R u34 Z1721 34),Z2652,Z3861⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3995⟩,⟨(R u18 Z983 18),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3321,(R Z4135 u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1375 92),(R u45 Z2335 45),Z3733⟩,⟨Z498,Z1770,(R (R Z2696 u84 84) u114 114),Z3896⟩,⟨(R u15 Z735 15),(R (R Z1979 u47 47) u55 55),Z2977,Z4030⟩,⟨Z1064,(R u98 Z2157 98),Z3424,Z4161⟩⟩,⟨⟨(R u15 Z308 15),Z1491,Z2446,Z3774⟩,⟨Z548,(R u34 Z1812 34),(R Z2750 u119 119),Z3920⟩,⟨(R u96 Z817 96),Z2014,(R u92 Z3117 92),Z4054⟩,⟨(R (R Z1151 u31 31) u55 55),Z2201,Z3500,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u96 (R u86 Z1223 86) 96),Z2241,Z3596⟩,⟨Z399,(R u96 (R u86 Z1541 86) 96),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R u45 (R u15 Z622 15) 45),(R u45 Z1872 45),Z2872,Z3950⟩,⟨Z940,Z2056,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4109⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z1286 u81 81) u90 90) u121 121),(R u45 Z2283 45),Z3680⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),Z2656,Z3868⟩,⟨Z681,(R u98 Z1936 98),(R u57 Z2922 57),Z4009⟩,⟨Z1039,(R u34 Z2122 34),Z3328,(R Z4140 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1430 92),Z2342,Z3739⟩,⟨(R u15 Z517 15),Z1789,Z2706,Z3902⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1986,(R (R (R Z3013 u90 90) u114 114) u121 121),Z4036⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2163 98),Z3439,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u15 Z315 15),(R Z1496 u95 95),(R Z2456 u47 47),Z3794⟩,⟨(R Z564 u79 79),(R u98 Z1827 98),Z2756,Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),Z2019,(R u127 Z3165 127),Z4060⟩,⟨Z1161,Z2218,Z3525,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1236,Z2253,Z3620⟩,⟨Z403,(R u96 (R u92 Z1644 92) 96),Z2623,Z3841⟩,⟨(R u15 Z632 15),Z1894,(R Z2883 u55 55),Z3956⟩,⟨Z962,Z2064,(R u63 Z3266 63),(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3688⟩,⟨(R u65 Z446 65),Z1751,Z2670,Z3880⟩,⟨Z719,(R u98 Z1944 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4018⟩,⟨(R Z1048 u22 22),(R u34 Z2134 34),Z3337,Z4149⟩⟩,⟨⟨Z275,Z1453,Z2349,Z3759⟩,⟨(R u15 Z524 15),(R Z1794 u97 97),(R (R Z2726 u55 55) u61 61),(R Z3909 u112 112)⟩,⟨(R u15 Z781 15),Z2002,Z3085,Z4042⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2179,Z3463,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z323,Z1506,(R Z2460 u47 47),Z3806⟩,⟨(R u92 Z594 92),(R u98 Z1837 98),(R Z2779 u22 22),Z3932⟩,⟨(R u18 Z893 18),Z2026,(R Z3199 u61 61),Z4079⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2222 u123 123),Z3540,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
