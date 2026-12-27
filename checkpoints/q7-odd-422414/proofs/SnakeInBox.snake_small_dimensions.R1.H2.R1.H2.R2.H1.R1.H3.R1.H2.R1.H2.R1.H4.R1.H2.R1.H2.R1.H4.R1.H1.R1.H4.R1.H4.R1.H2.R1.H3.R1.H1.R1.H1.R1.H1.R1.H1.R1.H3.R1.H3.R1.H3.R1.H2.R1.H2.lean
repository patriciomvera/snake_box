import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2574694 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133051376877596) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 368681) (lf 99740291179273090748661770) (lf 134706483585203)) (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 8633913990596238000266) (lf 123709085556881) (lf 3547567)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 6510321693) (lf 3408207)) (node (lf 87421711769739) (lf 4094074909) (lf 66527500754985) (lf 3391869))) (node (node (node (lf 4764917767) (lf 133051511095326) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 14832738507) (lf 134706483601589)) (node (node (lf 87420906365067) (lf 13826023502) (lf 87420906365067) (lf 87420906365067)) (lf 1360112928808026126) (lf 1089987672217763986) (lf 3178785)) (node (lf 30238247673863) (lf 1396146124410372118) (lf 53332555800609) (lf 3375457)) (node (lf 85837127663781805736280076) (lf 1663171) (lf 9150666052578913616040) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 1876131) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 12322848423588720590862) (lf 1990891)) (node (node (lf 7600842263877932630150) (lf 123159127523406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1974417) (lf 14161600663) (lf 3522863)) (node (lf 12282159239) (lf 12416639157) (lf 8634112179769926238370) (lf 3178857)) (node (lf 18144022421519) (lf 56630151028807) (lf 62129722712109) (lf 86871619387416))) (node (node (node (lf 13624254603) (lf 123156980039726) (lf 13624254603) (lf 13624254603)) (lf 58827026571307) (lf 62127843434513) (lf 1056865)) (node (node (lf 1543675923) (lf 15436914790) (lf 1543675923) (lf 1543675923)) (lf 102816485367955) (lf 6241738779) (lf 3326269)) (node (lf 101165338624136) (lf 33539064422427) (lf 1612345848116297766) (lf 3539313)) (node (lf 53328528793625) (lf 5973352521) (lf 16175177961) (lf 136349643374616)))) (node (node (node (node (lf 1597575) (lf 95668115193886) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 129206509461643) (lf 1099011914909499570)) (node (node (lf 25840603766799) (lf 12482797626) (lf 25840603766799) (lf 25840603766799)) (lf 4094009357) (lf 8265082710607389065360) (lf 3211535)) (node (lf 86321931657363) (lf 12416622741) (lf 1008927826794610844) (lf 3539279)) (node (lf 102815008776339) (lf 12685107357) (lf 108807751456828358694338600) (lf 3539325))) (node (node (node (lf 13355786375) (lf 12214255651) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 15906513101) (lf 2039929)) (node (node (lf 96217938927759) (lf 1597541) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 7852433491) (lf 3309861)) (node (lf 10268893331) (lf 100617327796375) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 103914386137229) (lf 11953940565911115726914) (lf 59930564976683) (lf 9664225296))) (node (node (node (lf 1138699) (lf 15704809578) (lf 1138699) (lf 1138699)) (lf 1384615) (lf 114363102478534) (lf 8658002029)) (node (node (lf 44532435656719) (lf 128656685744206) (lf 44532435656719) (lf 44532435656719)) (lf 63225610018867) (lf 14094483606) (lf 3326259)) (node (lf 48930482233367) (lf 12416639129) (lf 827491) (lf 3391851)) (node (lf 10551960966121102950414) (lf 13893181639) (lf 7584194605) (lf 100065759117336))) (node (node (node (lf 11476885643) (lf 128654538260526) (lf 11476885643) (lf 11476885643)) (lf 58827831861259) (lf 53331750363153) (lf 3162371)) (node (node (lf 5570224147) (lf 16108003440) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 1558297154291318810) (lf 3195205)) (node (lf 32437673631771) (lf 1414163272302936090) (lf 128108608413863) (lf 3473779)) (node (lf 53328528777233) (lf 15638012103) (lf 1990771) (lf 95667980976156)))) (node (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 6241755211) (lf 66528306159669)) (node (node (lf 43432789794827) (lf 12483076154) (lf 43432789794827) (lf 43432789794827)) (lf 1548461) (lf 8855446076609772716176) (lf 3391773)) (node (lf 117110136348821) (lf 9002857885867424759956) (lf 794719) (lf 3211609)) (node (lf 837756402579759242) (lf 851282596235411612) (lf 136904835915977) (lf 3441023))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 127005875314855) (lf 15906480269) (lf 13872528070710125199416)) (node (node (lf 113810124955787) (lf 15704342595) (lf 113810124955787) (lf 113810124955787)) (lf 1433745) (lf 7852499029) (lf 3162411)) (node (lf 10268893319) (lf 100617260679318) (lf 1843420) (lf 3260771)) (node (lf 990878240020267148) (lf 1679561) (lf 1630361895557480490) (lf 9664503824))) (node (node (node (lf 5033287691) (lf 16241680498) (lf 5033287691) (lf 5033287691)) (lf 1384585) (lf 113813011087502) (lf 1711438234930479196)) (node (node (lf 9731956873) (lf 15033213024) (lf 9731956873) (lf 9731956873)) (lf 63225610002451) (lf 53332287332377) (lf 3473719)) (node (lf 84628054252200188107210760) (lf 16711622837) (lf 1876195) (lf 3309933)) (node (lf 10671571094) (lf 13893165191) (lf 1067481769849749676) (lf 113259898847256))) (node (node (node (lf 15944059559947) (lf 102266795671606) (lf 15944059559947) (lf 15944059559947)) (lf 96218878664843) (lf 114912858316945) (lf 3227907)) (node (node (lf 10134659219) (lf 16644874360) (lf 10134659219) (lf 10134659219)) (lf 3825639475) (lf 6510321741) (lf 3342661)) (node (lf 32437673615379) (lf 12685107355) (lf 1044962122311188646) (lf 3342709)) (node (lf 319523) (lf 15638012041) (lf 1666395641519816786) (lf 13087506460)))) (node (node (node (node (lf 1543626759) (lf 15369224222) (lf 1543626759) (lf 1543626759)) (lf 1026919682631073954) (lf 5436448781) (lf 8121131061)) (node (node (lf 43433863536647) (lf 131953878499386) (lf 43433863536647) (lf 43433863536647)) (lf 25841409253391) (lf 12470512450370236071954) (lf 3440927)) (node (lf 17044108140563) (lf 30239992635415) (lf 778271) (lf 3473755)) (node (lf 33537319477275) (lf 614467) (lf 136905372803241) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298439) (lf 44535523106831) (lf 136905574121656)) (node (node (lf 113811198697607) (lf 16241279043) (lf 113811198697607) (lf 113811198697607)) (lf 16174653585) (lf 14295916693) (lf 3408175)) (node (lf 12282159251) (lf 66524279136297) (lf 63229100089443) (lf 3408231)) (node (lf 990895282651824268) (lf 1876173) (lf 15772442827) (lf 131951059927056))) (node (node (node (lf 80396297311661228071944203) (lf 102266258800686) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15637749897) (lf 53331750412361) (lf 1056863)) (node (node (lf 14026940557) (lf 131956428636256) (lf 14026940557) (lf 14026940557)) (lf 92487031319405306755432466) (lf 66526963769369) (lf 3473723)) (node (lf 828746454143238280) (lf 16711622809) (lf 1892455) (lf 3441009)) (node (lf 18144022470681) (lf 1646665) (lf 13577380161132188991568) (lf 126454038577176))) (node (node (node (lf 95118293049483) (lf 123157516910646) (lf 95118293049483) (lf 95118293049483)) (lf 129204361715851) (lf 132506252353743) (lf 3350935)) (node (node (lf 10403111059) (lf 136354877866086) (lf 10403111059) (lf 10403111059)) (lf 7852204085) (lf 761933) (lf 3162443)) (node (lf 3959676955) (lf 1548349) (lf 66528037642343) (lf 3449251)) (node (lf 1368227) (lf 7181279307) (lf 16443662563) (lf 15369207836))))) (node (node (node (node (node (lf 1138823) (lf 136349911810076) (lf 1138823) (lf 1138823)) (lf 434221) (lf 129206509478091) (lf 16309313747)) (node (node (lf 17043571204107) (lf 131953610063926) (lf 17043571204107) (lf 17043571204107)) (lf 1417261) (lf 132506252353737) (lf 3383707)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 123709890928797) (lf 3440975)) (node (lf 102815008792731) (lf 11658617006051033448476) (lf 66528037642313) (lf 3416479))) (node (node (node (lf 4765048839) (lf 136350046027806) (lf 4765048839) (lf 4765048839)) (lf 30239724199943) (lf 15906480331) (lf 136905641074869)) (node (node (lf 113809185431691) (lf 15033172035) (lf 113809185431691) (lf 113809185431691)) (lf 11745452199) (lf 1744981) (lf 3178789)) (node (lf 30238650327059) (lf 101717107957927) (lf 53332555735073) (lf 3408225)) (node (lf 103914386186389) (lf 1728707) (lf 1925227) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 15435874339) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 12322848423038629232654) (lf 1990843)) (node (node (lf 7600842271574581174410) (lf 13825253454) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 1080959579624636560) (lf 1720518) (lf 3162419)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 8929260084949279064226) (lf 3211625)) (node (lf 17044242358287) (lf 56630151012359) (lf 7315742797) (lf 10200834072))) (node (node (node (lf 10403045515) (lf 11677769774) (lf 10403045515) (lf 10403045515)) (lf 32438747488267) (lf 62128917192781) (lf 8658034801)) (node (node (lf 3422724115) (lf 15704342629) (lf 3422724115) (lf 3422724115)) (lf 102816619585683) (lf 5570650139) (lf 3350935)) (node (lf 1269787) (lf 32439015923739) (lf 1612345848116068390) (lf 3359091)) (node (lf 53328528793617) (lf 7047094345) (lf 16175177937) (lf 86871887822876)))) (node (node (node (node (lf 1204363) (lf 100066161770526) (lf 1204363) (lf 1204363)) (lf 1482915) (lf 1053954476615417994) (lf 2007157)) (node (node (lf 43432789811215) (lf 13087752250) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 8855378520966094717072) (lf 3244303)) (node (lf 99516339626131) (lf 16443187381) (lf 123160135106716) (lf 3162451)) (node (lf 102815008776331) (lf 103916399665309) (lf 108807751488355205353373736) (lf 3359103))) (node (node (node (lf 10134610055) (lf 12215148598) (lf 10134610055) (lf 10134610055)) (lf 88859811120682653817520134) (lf 14027432077) (lf 66528306077785)) (node (node (lf 113810124972175) (lf 1876163) (lf 113810124972175) (lf 113810124972175)) (lf 1433773) (lf 5704933397) (lf 3326245)) (node (lf 87421443301511) (lf 101167352135846) (lf 106390194929471084095471648) (lf 3514795)) (node (lf 121506572181645) (lf 1646787) (lf 1630362445917470794) (lf 13087408144))) (node (node (node (lf 1006739467) (lf 16107044899) (lf 1006739467) (lf 1006739467)) (lf 12416524455) (lf 936862535504150670) (lf 8658001981)) (node (node (lf 10035389081661512728588) (lf 131955220676686) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 63225878454323) (lf 1622166) (lf 3359031)) (node (lf 48929945346057) (lf 16711622839) (lf 860261) (lf 3457387)) (node (lf 10551960965571011592206) (lf 15503794375) (lf 110016382146554406048989228) (lf 102264782405656))) (node (node (node (lf 13624369291) (lf 131953073193006) (lf 13624369291) (lf 13624369291)) (lf 90067113590792198824411146) (lf 62128917192721) (lf 3187075)) (node (node (lf 3422773267) (lf 16241279077) (lf 3422773267) (lf 3422773267)) (lf 8929043885775664726162) (lf 1558297153620230170) (lf 3227973)) (node (lf 2080612379) (lf 1414162721943142426) (lf 127008828350631) (lf 3539315)) (node (lf 53328528744465) (lf 13490512009) (lf 64329148555347) (lf 100066027552796)))) (node (node (node (node (lf 1597587) (lf 113260301500446) (lf 1597587) (lf 1597587)) (lf 1482925) (lf 7315497035) (lf 7852679253)) (node (node (lf 43433863536651) (lf 15369453626) (lf 43433863536651) (lf 43433863536651)) (lf 1417357) (lf 1728595) (lf 3490077)) (node (lf 954862087250813074) (lf 1499191) (lf 6510338127) (lf 3359067)) (node (lf 837755303000948874) (lf 1548473) (lf 136904835915945) (lf 3473791))) (node (node (node (lf 13355901063) (lf 1597603) (lf 13355901063) (lf 13355901063)) (lf 100617059360903) (lf 8707854109071898132620) (lf 13872528070710125068344)) (node (node (lf 113811198697611) (lf 15705071722) (lf 113811198697611) (lf 113811198697611)) (lf 1974447) (lf 7852433429) (lf 3244331)) (node (lf 12282175639) (lf 1515577) (lf 15101296848) (lf 3309923)) (node (lf 990895282651873428) (lf 1745097) (lf 15906726115) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 16643981347) (lf 2885902347) (lf 2885902347)) (lf 1908905) (lf 1712209) (lf 1711438234930479164)) (node (node (lf 114908697059465) (lf 15369764960) (lf 114908697059465) (lf 114908697059465)) (lf 63225878437907) (lf 66526426865689) (lf 3522871)) (node (lf 84122774184073) (lf 136901614280857) (lf 1908965) (lf 3285391)) (node (lf 10671571086) (lf 127007486173319) (lf 1080994217999302828) (lf 123155503644696))) (node (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 102815948431499) (lf 123709085573321) (lf 3260675)) (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 794717) (lf 3162439)) (node (lf 2080595987) (lf 12550824091) (lf 127558852591782) (lf 3252619)) (node (lf 352291) (lf 1044949476249747592) (lf 1666395641519816754) (lf 113260167282716)))) (node (node (node (node (lf 2617368583) (lf 126454441230366) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 7315628109) (lf 112434528969722038816768052)) (node (node (lf 43433863667727) (lf 133053390143546) (lf 43433863667727) (lf 43433863667727)) (lf 166029410254886) (lf 16309199059) (lf 3473695)) (node (lf 30238247673875) (lf 1396146674501828646) (lf 6375989279) (lf 3490139)) (node (lf 33537051025421) (lf 680003) (lf 9150666052579048063144) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 15033720928) (lf 84122371432583) (lf 84122371432583)) (lf 6715398561535624495238) (lf 43435743043599) (lf 16712106168)) (node (node (lf 113811198828687) (lf 16241942642) (lf 113811198828687) (lf 113811198828687)) (lf 1384593) (lf 16443482325) (lf 3440943)) (node (lf 100615985488007) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3424615)) (node (lf 1302559) (lf 1876181) (lf 1062978719843958954) (lf 133050571571216))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 62127843434569) (lf 25636634718)) (node (node (lf 14026940553) (lf 133055940280416) (lf 14026940553) (lf 14026940553)) (lf 102816619602099) (lf 66526426767385) (lf 3506491)) (node (lf 84122707067016) (lf 9150418326558640242840) (lf 57731273482279) (lf 3457393)) (node (lf 18144022470673) (lf 5436416071) (lf 1657395039200706664) (lf 128653061865496))) (node (node (node (lf 112710479093899) (lf 12214640694) (lf 112710479093899) (lf 112710479093899)) (lf 6862972516324592599178) (lf 123709085573265) (lf 3449251)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 7852236853) (lf 761885) (lf 3293515)) (node (lf 3959644179) (lf 4094124085) (lf 62129454243913) (lf 3187075)) (node (lf 1400995) (lf 7181295691) (lf 16443662547) (lf 126454307012636))))) (node (node (node (node (node (lf 1204359) (lf 10603487262) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 113813212455051) (lf 16309313715)) (node (node (lf 25839664226315) (lf 133053121708086) (lf 25839664226315) (lf 25839664226315)) (lf 4094009387) (lf 123709085524113) (lf 3490059)) (node (node (lf 15944596496403) (lf 136355683172466) (lf 15944596496403) (lf 15944596496403)) (lf 16443154611) (lf 123709890863261) (lf 3457359)) (node (lf 102814874558611) (lf 12685107381) (lf 66528037642281) (lf 3441021))) (node (node (node (lf 9597689991) (lf 11677319203) (lf 9597689991) (lf 9597689991)) (lf 56628540203047) (lf 13758980237) (lf 1103514964915290292)) (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (lf 11745452175) (lf 5973385299) (lf 3195173)) (node (lf 30238650327047) (lf 101717107957911) (lf 53332287299617) (lf 3440993)) (node (lf 121506572230805) (lf 1859779) (lf 59930565173323) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 15436374118) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 114912858300615) (lf 1925307)) (node (node (lf 7600842271574581174406) (lf 15369617486) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1466419) (lf 14094483606) (lf 3277107)) (node (lf 1253401) (lf 136901614297269) (lf 8929278099347788546210) (lf 3309929)) (node (lf 10551960966121102983190) (lf 12027628456416746422278) (lf 7315742765) (lf 10939990040))) (node (node (node (lf 11476787339) (lf 15369355310) (lf 11476787339) (lf 11476787339)) (lf 58827831894059) (lf 53331750395921) (lf 8658034785)) (node (node (lf 1812127763) (lf 15705350250) (lf 1812127763) (lf 1812127763)) (lf 133603213631667) (lf 1558297154291384394) (lf 3547567)) (node (lf 17044376608787) (lf 1414163272303001642) (lf 1612345298024710182) (lf 3391859)) (node (lf 18143888220177) (lf 7047159881) (lf 16175145169) (lf 10469269532)))) (node (node (node (node (lf 1335435) (lf 102265185058846) (lf 1335435) (lf 1335435)) (lf 1417385) (lf 1679437) (lf 8121131123)) (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 1417387) (lf 8855446076609906966672) (lf 3522833)) (node (lf 99516339658901) (lf 12685058197) (lf 123160135041180) (lf 3277139)) (node (lf 711654513434574986) (lf 12685058205) (lf 136905372803303) (lf 3383707))) (node (node (node (lf 11208351879) (lf 12482723875) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 15906611405) (lf 66528306077753)) (node (node (lf 113811198713999) (lf 15435874371) (lf 113811198713999) (lf 113811198713999)) (lf 1433769) (lf 6241853525) (lf 3211559)) (node (lf 100615985504407) (lf 101167352135830) (lf 106390194929471083827036192) (lf 3539297)) (node (lf 121508719730837) (lf 1679555) (lf 1630362445917470762) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 16107462768) (lf 1812062219) (lf 1812062219)) (lf 15637749927) (lf 114363102478478) (lf 7852630109)) (node (node (lf 10035389081661512728584) (lf 133054732320846) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 32439284424723) (lf 14094483606) (lf 3408183)) (node (lf 48932092846103) (lf 136901614297257) (lf 893029) (lf 3539307)) (node (lf 87421577519247) (lf 13490512007) (lf 132507057873069) (lf 10201096216))) (node (node (node (lf 13624500363) (lf 133052584837166) (lf 13624500363) (lf 13624500363)) (lf 90068884478223274941366282) (lf 123709085573325) (lf 3195139)) (node (node (lf 5570256915) (lf 16242221170) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 1810525) (lf 3260741)) (node (lf 1946378259) (lf 12685107379) (lf 127558852821190) (lf 3178869)) (node (lf 10625756950164884652048) (lf 15638077641) (lf 64329148424243) (lf 102265050841116)))) (node (node (node (node (lf 873787397950750854) (lf 123155906297886) (lf 873787397950750854) (lf 873787397950750854)) (lf 1876141) (lf 6241787981) (lf 7852679221)) (node (node (lf 25840603750407) (lf 126456320278586) (lf 25840603750407) (lf 25840603750407)) (lf 1941677) (lf 7718215763) (lf 3359007)) (node (lf 954862087519248530) (lf 31339772796951) (lf 6510338079) (lf 3391835)) (node (lf 837756402512576650) (lf 1540280) (lf 128108608430249) (lf 3506559))) (node (node (node (lf 13356032135) (lf 13825064995) (lf 13356032135) (lf 13356032135)) (lf 127005875364007) (lf 1695823) (lf 13872528070709319761976)) (node (node (lf 96217938911367) (lf 16107044931) (lf 96217938911367) (lf 96217938911367)) (lf 1417361) (lf 14832804051) (lf 3309867)) (node (lf 100615985488019) (lf 31339772813337) (lf 1843408) (lf 3342691)) (node (lf 990895282651873420) (lf 1876169) (lf 15906726091) (lf 126453501706256))) (node (node (node (lf 5033385995) (lf 16644333688) (lf 5033385995) (lf 5033385995)) (lf 12416524425) (lf 53331750412365) (lf 1711438234930348092)) (node (node (lf 14026940559) (lf 126458870415456) (lf 14026940559) (lf 14026940559)) (lf 92484965266054652776169490) (lf 66526963769417) (lf 3359035)) (node (lf 101715094462613) (lf 12416524441) (lf 1941733) (lf 3375473)) (node (lf 10671538318) (lf 15503777927) (lf 1974385) (lf 10201374744))) (node (node (node (lf 9887797121271134814221) (lf 13087719478) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 102816082649227) (lf 132505178595529) (lf 3293443)) (node (node (lf 12013707411) (lf 131956831289446) (lf 12013707411) (lf 12013707411)) (lf 7852171315) (lf 6510321693) (lf 3211591)) (node (lf 32437673615371) (lf 12550758555) (lf 127008761233574) (lf 3375481)) (node (lf 417827) (lf 1663051) (lf 1666395641519685682) (lf 123155772080156)))) (node (node (node (node (lf 4764852231) (lf 128653464518686) (lf 4764852231) (lf 4764852231)) (lf 30239724216359) (lf 7315496973) (lf 136905641320661)) (node (node (lf 81605370651179753903570950) (lf 136351925076026) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 166029410254862) (lf 14295916691) (lf 3490079)) (node (lf 17044108140551) (lf 1396146674501828630) (lf 1843297) (lf 3539291)) (node (lf 51131384569883) (lf 811075) (lf 8855486620552901755048) (lf 86871082516496))) (node (node (node (lf 92919001325703) (lf 1876003) (lf 92919001325703) (lf 92919001325703)) (lf 8486285992611741450374) (lf 12322848423588720623686) (lf 16712007864)) (node (node (lf 6420178585566483398790) (lf 16643981379) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1974441) (lf 14832803989) (lf 3457327)) (node (lf 10671546503) (lf 66524279119897) (lf 106994141352965631956762658) (lf 3457383)) (node (lf 18144022454295) (lf 1026937276964864194) (lf 1941613) (lf 136349106503696))) (node (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (lf 32438747504683) (lf 62128917192783) (lf 1056889)) (node (node (lf 936828446616682632) (lf 136354475212896) (lf 936828446616682632) (lf 936828446616682632)) (lf 100617462112403) (lf 12691900403601361141784) (lf 3522875)) (node (lf 101165338640532) (lf 1531963) (lf 57731273252903) (lf 3482023)) (node (lf 53328528793629) (lf 5973286983) (lf 1657395039200706640) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 15369420854) (lf 95118293082253) (lf 95118293082253)) (lf 8633913991695816810658) (lf 132505178595473) (lf 3482023)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 7852171285) (lf 6510321749) (lf 3342667)) (node (lf 3959644171) (lf 4094124077) (lf 62129454243881) (lf 3219847)) (node (lf 1466531) (lf 5302214667) (lf 16443662515) (lf 128653330300956))))) (node (node (node (node (node (lf 1335431) (lf 10940039198) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 129206375243915) (lf 16309182643)) (node (node (lf 25839664226311) (lf 136351656640566) (lf 25839664226311) (lf 25839664226311)) (lf 7315234859) (lf 132506252353681) (lf 3326221)) (node (lf 29139004497941) (lf 12685090997) (lf 123160135106764) (lf 3490127)) (node (lf 102814874558603) (lf 12685107373) (lf 108807456308923179341512744) (lf 3473789))) (node (node (node (lf 10134560903) (lf 11678277678) (lf 10134560903) (lf 10134560903)) (lf 56628003266567) (lf 14832771277) (lf 1117027413064843444)) (node (node (lf 113809185431687) (lf 1876035) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 6241820755) (lf 3227941)) (node (lf 87421443301523) (lf 101717107859607) (lf 106390194929471084095537232) (lf 3473761)) (node (lf 121508719730843) (lf 696397) (lf 59930565173291) (lf 102264245534736))) (node (node (node (lf 900812294652559497) (lf 15704342563) (lf 900812294652559497) (lf 900812294652559497)) (lf 7046897705) (lf 114912858267791) (lf 16242262202)) (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 32439284441139) (lf 1720470) (lf 3309875)) (node (lf 31338296188951) (lf 12416639145) (lf 1876069) (lf 3359083)) (node (lf 10551960966121102983182) (lf 12027736542807803314182) (lf 7584194637) (lf 95667712540696))) (node (node (node (lf 13624270987) (lf 126455514972206) (lf 13624270987) (lf 13624270987)) (lf 58827026554891) (lf 62128917192777) (lf 8657969249)) (node (node (lf 3422740499) (lf 16107044965) (lf 3422740499) (lf 3422740499)) (lf 133602945163411) (lf 1558297154291384346) (lf 3178821)) (node (lf 17044376608779) (lf 1414163272303001626) (lf 128108608643271) (lf 3424627)) (node (lf 53328528777241) (lf 14027399367) (lf 132506990739664) (lf 10940022812)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (lf 1482921) (lf 5436448843) (lf 66528306159701)) (node (node (lf 25840603750411) (lf 123157785346106) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 8855446076609906933904) (lf 3522841)) (node (lf 117108525703317) (lf 16443220149) (lf 121510263619740) (lf 3342675)) (node (lf 837756402579759250) (lf 12684992669) (lf 132506789404873) (lf 3408255))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 14832738445) (lf 13872528070710125199448)) (node (node (lf 96217938911371) (lf 15436636262) (lf 96217938911371) (lf 96217938911371)) (lf 16174669993) (lf 7852466261) (lf 3326247)) (node (lf 10671562903) (lf 101167352037526) (lf 15101296848) (lf 3162467)) (node (lf 846763051944411276) (lf 1745091) (lf 1630362445917274154) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 16241279011) (lf 2885804043) (lf 2885804043)) (lf 1515689) (lf 114363102445710) (lf 7315628093)) (node (node (lf 9731956877) (lf 136353267253326) (lf 9731956877) (lf 9731956877)) (lf 63225878470707) (lf 66526963769429) (lf 3424567)) (node (lf 84628054252200188107210772) (lf 12416622745) (lf 958565) (lf 3260781)) (node (lf 87421510402190) (lf 15503843527) (lf 1080994218402152620) (lf 13087473688))) (node (node (node (lf 7453250302387237781643) (lf 136351119769646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102816082665643) (lf 132505178595533) (lf 3219847)) (node (node (lf 5570453523) (lf 16643981413) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 6510321749) (lf 3293509)) (node (lf 3959660571) (lf 12685107371) (lf 127558852821158) (lf 3309941)) (node (lf 1335331) (lf 14027399305) (lf 63228563054643) (lf 10469531676)))) (node (node (node (node (lf 2617319431) (lf 10604027934) (lf 2617319431) (lf 2617319431)) (lf 1876149) (lf 7315529805) (lf 8121131093)) (node (node (lf 43432789794823) (lf 128655343566906) (lf 43432789794823) (lf 43432789794823)) (lf 1433647) (lf 7718199315) (lf 3408159)) (node (lf 1237015) (lf 31339772698647) (lf 778319) (lf 3440987)) (node (lf 1286173) (lf 581699) (lf 136905372803273) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 13825761358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 127005338427527) (lf 44535523139599) (lf 16712106216)) (node (node (lf 113810124955783) (lf 16107724912) (lf 113810124955783) (lf 113810124955783)) (lf 1974445) (lf 16443416787) (lf 3359023)) (node (lf 10671546515) (lf 66524279136309) (lf 1859683) (lf 3359079)) (node (lf 8117414155484147122316) (lf 1745101) (lf 15906726059) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 100067235512366) (lf 5033517067) (lf 5033517067)) (lf 15637881001) (lf 62127843434573) (lf 1711438234393477180)) (node (node (lf 9731940489) (lf 128657893703776) (lf 9731940489) (lf 9731940489)) (lf 92487031301390908245950482) (lf 53332287234073) (lf 3391803)) (node (lf 101715094462601) (lf 16711622825) (lf 2007269) (lf 3408241)) (node (lf 87421510402190) (lf 8486430125394151096454) (lf 62129722695761) (lf 15369175064))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 129205167055019) (lf 114912858284177) (lf 3326211)) (node (node (lf 14161191059) (lf 133056342933606) (lf 14161191059) (lf 14161191059)) (lf 4094107701) (lf 761941) (lf 3342663)) (node (lf 2080595979) (lf 846779546229620890) (lf 1908841) (lf 3424633)) (node (lf 811043) (lf 5302231115) (lf 1666395090623021106) (lf 10469810204)))) (node (node (node (node (lf 2617434119) (lf 131951999451166) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 14027432139) (lf 136905641320629)) (node (node (lf 81605370723237347941498886) (lf 13825065027) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 166029410222094) (lf 16309182611) (lf 3522847)) (node (lf 30238650343447) (lf 1396146674501730326) (lf 53332555800657) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 9150634525732254580904) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 1335397) (lf 92919001391241) (lf 92919001391241)) (lf 8486322021408760414342) (lf 12322848423588720623630) (lf 136905574121656)) (node (node (lf 7600770206283894702214) (lf 16644595832) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 16174620817) (lf 16443416725) (lf 3506479)) (node (lf 12282224791) (lf 66524279021593) (lf 133606435250403) (lf 3539303)) (node (lf 18144022454287) (lf 1630279) (lf 7584194667) (lf 85772107743256))) (node (node (node (lf 11476770955) (lf 113261375242286) (lf 11476770955) (lf 11476770955)) (lf 25841543503883) (lf 53331750412305) (lf 1056881)) (node (node (lf 1204243) (lf 15435874405) (lf 1204243) (lf 1204243)) (lf 133602945179827) (lf 6241804315) (lf 3244349)) (node (lf 101165338640520) (lf 33539064487963) (lf 1612345848116297798) (lf 3506545)) (node (lf 18144022437905) (lf 7047028807) (lf 1657395039200673872) (lf 133051108442136))) (node (node (node (lf 918828891648401546) (lf 126456051843126) (lf 918828891648401546) (lf 918828891648401546)) (lf 8633859947400709554314) (lf 132506252353741) (lf 3514795)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 6510321741) (lf 3359055)) (node (lf 87421711769747) (lf 4094124061) (lf 66527500755017) (lf 3375485)) (node (lf 1859747) (lf 7181262859) (lf 134706483716307) (lf 131951865233436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x241e1cb839d0abd 0x24260f881f70ac1 0x242e2af83bf0985 0x1cda486c0890539) (w 0x1e3434a490f8f1a 0x24463bc86ba8d2b 0x15e446e49138e76 0x13643ec491591aa)) (q (w 0x1f7248cc579122f 0x246e48188d909b2 0x113248ec0650179 0x245c46a491f88e2) (w 0x1de43bb491791f2 0x248e0bc888e9243 0x1ada492c53f0ad9 0x1de439246b78f1a))) (q (q (w 0x18ba392c52d0eee 0x1a5439047778af2 0x196a494c1c9124f 0x1dd2495c6830f16) (w 0x1e34390492d8f1a 0x24c63c6878a925f 0x24d632d89338e42 0x1e3436a49378a5a)) (q (w 0x1ed249cc7210dab 0x1e7249dc8f508d6 0x1aa249ec81f08d6 0xea410286ef0e3e) (w 0x250633e873c927f 0x92c19649438aca 0x24c64988774928b 0x24b436549478cb6)))) (q (q (q (w 0x252612685a0925b 0x1d524a5c02b089d 0x253e3c5894d8f1a 0x254623884770779) (w 0x1a7a4a9c4050779 0x89414d469f8d02 0x1ade35b875492ab 0x196a4abc4f50ffd)) (q (w 0x1a7433f87958f2a 0x1af43ae869a92b3 0x257608b832c92b7 0x257e23581eb0a59) (w 0x71a4b0c1310995 0x146440a496382f2 0x99414e49658a22 0x25a6404880d12cf))) (q (q (w 0x1b0a4b5c3cf0f69 0x4fc0eb46c38ef6 0xfa42b4859e92db 0x25c6185862692df) (w 0x197430c837b0ca5 0x25d62c285da92e7 0x1cda4bbc3e70995 0x11bc1de4737929a)) (q (w 0x25ee17f82e892f3 0x1c8a4bec4790bcd 0x14d24bfc7810f06 0x1c4426e498188f2) (w 0x4bc0e844dd8cde 0x1c4609781d48cdf 0x74a4c1c66f1011 0x1a0c3bf49858176))))) (q (q (q (q (w 0x26263958728930f 0x1e4c382c75d0e09 0x23c41ac863e9317 0x14d231fc5530aae) (w 0x1cac383498d8906 0x1b3a4c7c6bf0e0f 0x249c29549918cf6 0x1c4e3c687129327)) (q (w 0x19fc36d49958e42 0x26663c186d6932f 0x1dfa4cbc9970e35 0x229400a499b8e26) (w 0x20bc00a483b9076 0x5fc0c0882f9116 0x267e1488390933b 0x19e437849a1872a))) (q (q (w 0x26961e784489347 0x19ec3c8c7910cb5 0x26a633e86bc934f 0x26ae41d80b11181) (w 0x63e0c8800b031d 0x520c8c46d0779 0x26b61de88419082 0x524d7c9910d31)) (q (w 0x1e4a415c8751056 0x196c35e89b18eba 0x5624d9c29f0d7b 0x1b024dac349025a) (w 0x26de14f86c18d02 0x5824dcc7830f01 0x19fc34e49bb86b2 0x26fe05881d2937b)))) (q (q (q (w 0xaac10c49c18316 0xa7c33f86be9387 0x1b9c1d4467f8d3a 0x81433c86aa8d3b) (w 0x1aae05781d28cf3 0x6244e2c12703a1 0x270e15689c2938f 0x27260fc81fd0661)) (q (w 0x272e1cf83a30999 0xc841b389990d99 0x261e4c386fe939b 0x1c844e7c78d0dfd) (w 0x274e3c1871493a3 0x113a4eac3cf089d 0x17bc2b249d78792 0x2766382869a8bdf))) (q (q (w 0x276e330865d11b9 0x18ea488c9110d9d 0x94c10c49dd8666 0xa4431d863d061e) (w 0xea426e86e893bf 0x7e40fe832a89bb 0x12f40d6811493c3 0x19c05e49e3861a)) (q (w 0xcaa4f2c44f0892 0x3c44f149e78602 0x8d44f389c293d3 0x146c40449c393c2) (w 0xe942ba49e190be 0x146441149e7873e 0x27b62bc856293d7 0x27be413885d0029)))))) (q (q (q (q (q (w 0x27264e589c90029 0x3cc25e81a50229 0x228441b801493e3 0x27ce29c881c906f) (w 0x14e446b49f59042 0x456181811493ef 0x7224fcc16b0fe9 0x131a4fdc29f12b6)) (q (w 0x7e411e49fd893a 0xc142fe82ec847b 0x28064ac81c893ff 0x280e2a985570c71) (w 0x1d6a502c41f0921 0x13ec3fa475b8cfa 0x155421485d2940f 0xecc1db84909413))) (q (q (w 0x1d1e3c687469417 0xda2506c3d3089d 0x1d9a507c37f04ca 0x1e343b147678ef2) (w 0x28463ba86348ec7 0x284e09e81370029 0xc6a50ac5550ba1 0x145c4604a179222)) (q (w 0x286e3bd86689433 0x287610280010d46 0x1e9a50fc26104ce 0x2886446880d0156) (w 0x208a511c4d90c65 0x1e0c3b24a258c1a 0x28a613282a0944f 0x1ce63b287830e71)))) (q (q (q (w 0x2515c0d102b1 0x1d5a334c66b0cd2 0xcc227466b9372 0x28be30685f4945b) (w 0x1ae2518c28d0501 0x1b5e36b8a338f06 0x28d644e826510dd 0x131250cc5111431)) (q (w 0x11d41de4a37877e 0x1a0634086dc9473 0x75a36ec33b1445 0x8942b24a23822e) (w 0x7fc2a885429477 0x28f636a877e8a87 0x194251fc0b703a9 0x4f441d4a418a02))) (q (q (w 0x291623585de9487 0x17da37fc94d0dfd 0x1940e9494d859e 0x4a42624a4780d2) (w 0x292e159881e9493 0x1d2a3b2ca330ec9 0xb3c1b34a4d8eba 0x294613285ae949f)) (q (w 0xd92529c7830e91 0x1adc14e4a558d02 0x1d2651987488d6f 0x10d405b85111355) (w 0x14444474a339432 0x16f42f34a578312 0x296e28888d494b3 0x1c2a50bc225142d))))) (q (q (q (q (w 0x2976373870b8ef6 0x14ba37cc77b0df1 0x2ec4f74a5f88f2 0x16fc32b4a61816e) (w 0x29961e484ca94c7 0x12d429784450995 0x299e53284c7077a 0x1cea534c5bf0bb9)) (q (w 0x251411e473b8ef2 0x25161e784508ef3 0x29ae01880350999 0x1122536c0bb0899) (w 0xd42654a6f8792 0x176a539c03114e3 0x29d614d85610b4e 0x29de2f382530b3d))) (q (q (w 0xa6a53cc3d10999 0xcc2488c31f1222 0x12d41de4a7b858a 0x18f4185862494fb) (w 0x4040e8430b8c6e 0x18da540c4c714ff 0x18f2541c5770c16 0x1cf453a4a858aee)) (q (w 0x19ec33e87550d76 0x1b2c36786d10d06 0x196419d8579063e 0x95c2ce467b844a) (w 0x18f233ec6370c76 0x9e4154468384a6 0x29d652685ae8d97 0x28220c8c4730321)))) (q (q (q (w 0x2ec2284a09852a 0x2a2623c8448950f 0x8f2545c39f0985 0x1de41984a8d8496) (w 0x1f3c3e280148ef3 0x2a2e1d18a8a8f8b 0xb0a547c5171189 0x372548c20f0426)) (q (w 0x2a4e05082bb008a 0xea40008a1b0dcd 0x286e18083948dcf 0x287254ac97b05d2) (w 0x189a54bc2c7059a 0xe3c0d74a99861e 0x145c4674a9b80f2 0x131c25a8530953b))) (q (q (w 0x81e1038014953f 0xd6a550c517106d 0xef2551c395049e 0x155c1854aa58906) (w 0x2840e94aa78c6e 0x2aae28b88769553 0x14c2556c5170fa1 0x752557c535084e)) (q (w 0x2ace0e98ab181f2 0x14d255ac2910729 0x13ec32b4ab787da 0x150255cc6590b7e) (w 0xedc28645418aa2 0x11ac296450b8a16 0x2aee03584508a1b 0x1d7a55ec0b103a9))))))) (q (q (q (q (q (q (w 0x95c31d475f8e56 0x2243d24abf8c6e 0x14a2561c8571583 0xb741964ac5924e) (w 0x2b263c18696958f 0x24c632d89310c65 0x24d42944acb8c1a 0x2b3e4e9878e959b)) (q (w 0x13cc568c65b09ca 0x1b9a569c5110cc2 0x15ca1fbc3f707fa 0x72256ac3ed07ce) (w 0x17424d7c31d135e 0x16fc2d545d1885a 0xa41f5804495af 0x2b660bc81c4808b))) (q (q (w 0x2b6438acac90e29 0x2a92564c17909d2 0x5ac274447f88fe 0xa542e84aa587f6) (w 0x1d7438c4adb8bce 0x1904250474b8e96 0x249e493852c8ebb 0x18d256ec1690389)) (q (w 0x18d62bc84d90e4a 0x1c963cc81db0f7d 0x13a256fc3cf0999 0x9241544ae189e6) (w 0x113c01689e495c7 0x1ac031844c95cb 0x139c4ca852895cf 0x2bae12a804295d3)))) (q (q (q (w 0x100433b86e30df9 0x1d7c39446fd8002 0x15ec23385d88e53 0xc744d386ce8af7) (w 0x1d7e05081ce8d9f 0x17624d3c9590389 0x6043f44aed88ba 0x2bbe0f081e71012)) (q (w 0x14a2578c4590a59 0x92411e4af389b2 0x2bde0f087c695eb 0x2b3257cc78f0cb5) (w 0x13cc5664afb8a02 0x2bfe1c4839495fb 0x1e063c087830f1d 0x2c06328878f8cb6))) (q (q (w 0x562378c6f10751 0x1dfc329403b8076 0x196c4d8873c9607 0x1cf643585790abe) (w 0x24be3c5892f0a4d 0x1cde2ec87370abd 0x26c632d87810cad 0xdac582c6810f2d)) (q (w 0x1b943694b078cb6 0x130c01984c68da7 0x2c2e22984489613 0x194a586c02b08a1) (w 0xd9a3c0c65b0f02 0x1b4c1904b0f86fe 0x2c241eb84c29623 0x2c564a387769627))))) (q (q (q (q (w 0xcac19680310479 0x2c660f18808962f 0x157a4a7c94f0cb5 0xb043d14b1b8af2) (w 0xcaa58fc1e3163b 0x92c31e4b21868e 0xea2591c5930ade 0x19ac32846eb8dd6)) (q (w 0x25242ba4b258bb2 0x163431b49498ada 0x2ca6390852a964f 0x4a457bcaf71011) (w 0x217441380151426 0x2cae0bc836a9427 0x1f1c1ac89df0729 0x1e34390852b03c2))) (q (q (w 0x209c279865b0f16 0x9342ce478b90ca 0x209e30586548f1b 0x13a24efc4530a65) (w 0x1bbc1d44b2d82f2 0x2cbe28c865a8ddf 0x1abe1d489a30d5d 0x157c2b282450b15)) (q (w 0x162e497865a848b 0x22c21f89d10a55 0x268e52e83a8925f 0x196a38dc72b0e35) (w 0x2c5443549d1960a 0x1cf639e886694bb 0x29da52eca5d10cd 0x21745894b0588f2)))) (q (q (q (w 0x27464e883669663 0x13cc59789330a55 0x2cbe49a852a9267 0x2b3e32d8acf09cd) (w 0x130a599c5770c5d 0x18c0ea4b35879e 0x22c5004b3783a2 0x262e4c5865a9673)) (q (w 0x22c0e34b3b887a 0x2cfe1a5863a967b 0x4522a1c3a50a85 0x7fc2a0411581ea) (w 0xbb60fe82ec8a83 0x90211dc1f90475 0x155c312424183f2 0x15160ff85448c4b))) (q (q (w 0x1282175c1fd05d5 0x7ec13d44a18746 0x9f60fd827c84f7 0x9fa140c1fb0501) (w 0x7e411f427f83f6 0x25be2a9896e847f 0xba21ebc39f07ad 0x155c4b842e983fa)) (q (w 0x189e2ab862692e3 0x166a205c3a10815 0x154c2ce459b8aa6 0x16862a985a08b3b) (w 0x173a2e9c5550ba5 0x154c2cf45cf8aaa 0x25ee0fe897a8b3f 0x25924ffc1fd13fd)))))) (q (q (q (q (q (w 0x2c45304a339466 0x28c60fd8a3094c3 0x1d7254cc4bb1531 0x7cc136475d8746) (w 0x1dde331877684db 0xf1a2c3c54b0b0d 0xe6420043c7872e 0x16262a585888803)) (q (w 0xb6230dc54f0c35 0x7d416b42d983ea 0xb560fa82d485af 0x12622e5c54d0b95) (w 0x7cc13544998736 0x8ae0f8822a84d7 0x14f21e2c3970789 0x7dc29d453d83ee))) (q (q (w 0x1b7633286dc8a77 0x1b2a56cc51915b1 0x144457046cb815e 0x257e333895e95c3) (w 0x2a524bac66312e9 0x199c2864a9583fa 0x270e1c989c28a1b 0x1bf25a0c5030a61)) (q (w 0x7cc50f46fd8732 0xfde1cc83f6943f 0x2ba25a1c51115f9 0x272c5334ae98a22) (w 0x24ce28a893294cf 0x2b6231ac6650c69 0x19d40004b4583be 0x19de33b80008ceb)))) (q (q (q (w 0x2336c66d0001 0x19cc00046718ce2 0x16634280588003 0x812339c6a30409) (w 0x1a9c10246858d4a 0x81635482048d47 0xea2352c6e90751 0x1e5c32d43a98dda)) (q (w 0x196e3c9865a8d4f 0x1a4a348c7830d21 0x1cac02c46938e56 0x1a36372868c80b3) (w 0x1cba347c6e50d1d 0x1dec37946a98ef6 0x1ac63bd86b08dcb 0x1a12336c77d0cd9))) (q (q (w 0x1df435246858efa 0x19c63b986708d4b 0x1baa351c7730d45 0x1d4c39846e98ee6) (w 0x1bb63a9874e8dd7 0xea2000c7530001 0x1c7c37d43a98ea6 0x19d638f86748de7)) (q (w 0x1a1a377c71f0ddd 0x1b8c36446878dc6 0x1b8637186e08d93 0x5233bc6e30ced) (w 0x82c00a41f983f2 0x7fe0ff80148417 0x520f7c1ef0029 0x7f400a41fb83f6))))) (q (q (q (q (w 0x826104801483fb 0x52371c83f0029 0x211400a46fb900e 0x1cae42880148e3f) (w 0x52397c84d0029 0x215400a47318fce 0x1d4e42480148e9f 0x86200ac7a10029)) (q (w 0x3410c4007800e 0x460088218801b 0x14f210cc8330431 0xe7429d453d873a) (w 0x14f62a4853c8a77 0x210229dc5490a75 0xe942a047739156 0x15162a885448ef7))) (q (q (w 0x2a623bec24d12dd 0xe940ff47838aae 0x7be41881ee83ff 0x862371c8a90dc5) (w 0x204437d42199156 0x1c7e457871e8df7 0x1cba395c8bb0e55 0x1fc4398472f916e)) (q (w 0x1d3e45f874e8e63 0x523a9c8b30ea5 0x146456440158f56 0x1e5e3308b428f27) (w 0x1c023d0c6611265 0xa5450a47e793a6 0x2c3a403ca770fe3 0x16f4582483182de)))) (q (q (q (w 0x1dfc55c865710d6 0xd9c4cc86d515f2 0x140c3f4816f06fe 0x21a4298886509da) (w 0x25ea419c2c50c82 0x3ec419863b064a 0x21941de84c71626 0x150432188590c12)) (q (w 0x131a419c64110ba 0x18ec1a5897b01f6 0x190c419865d10de 0x190442e85410c12) (w 0x20fe25d85309067 0x217443283bd1066 0x217443283bd0936 0x3400381fc9067))) (q (q (w 0x20ce55788329083 0x2b42422c9d315f1 0x160449f484987f6 0xc3c1ca484d8afe) (w 0x1407e877890a3 0x22a61df844a90ab 0x16ba455c94f0bb9 0x45c263493386c2)) (q (w 0x2a6633a86c692df 0x71a55cc6d30639 0x2b462218ac993b2 0x102a582c16303a5) (w 0x113c2248b0f80ce 0x2d1e59a885e9687 0x196a5a4c7f10bcd 0x21a44358ad7149a)))))))) (q (q (q (q (q (q (q (w 0x2d3624d8b349697 0x10f45a7c4530a69 0x1c6438284c3077e 0x12d43f4816f09d2) (w 0xfec42c84ed0a06 0x195c4cd84e896a3 0x2d4e1bf84fb02de 0x2c9a5aac3bf1291)) (q (w 0x16c0d84b578c3a 0x2d6e0c081d316b3 0x21a442f8b510a61 0x217443283bd0c82) (w 0xef44198b4d0c86 0x2d1a5a8c85d10ca 0x2d4424d8b478a2e 0x217443283bd1066))) (q (q (w 0x2a9627d8aa49067 0x6d4078830d0225 0x10fa078c1d10362 0x1c4f74b519316) (w 0xadc5aec00d0022 0x21941ca8355069e 0x2b26564843e96bf 0x3045b0c0050325)) (q (w 0x2d8e0ea81d1166e 0x2b2604584611591 0x21a443585bf1361 0x2d9642284e89363) (w 0xb9e17381350659 0x2b6a419caaf1065 0x16fc5a94b678b1a 0x22ae2df88aa96d3)))) (q (q (q (w 0xcaa5b5c133098d 0xf542664b6d8492 0xfde24b83f696df 0xfec32889870879) (w 0xccc1ca49878b7e 0x2dce3ad85de96e3 0x21641bf86550f0e 0x2c942df88690c8a)) (q (w 0x21ac30688670af2 0x15145aa898696eb 0x1834432885d10d2 0x261e435886d10de) (w 0xdfc5aac78f0ca9 0x261c3228b7790b2 0x114c5ba8b3510be 0x21b4437860d09da))) (q (q (w 0x191442c49879066 0x19441bf85bf10d2 0x261c29a4b758caa 0x215c19d8630930f) (w 0x4bc09f85790f8e 0x2d1c263880910ce 0x1e1449089870a32 0x12d4276886b16ea)) (q (w 0x21bc30685030fd2 0x21941de883310da 0x8342cf478590ba 0x261e53b8b490ba2) (w 0x12d45bac9811625 0x1e1442e8865077a 0x2dde3068b7696f3 0x66c0e980810195))))) (q (q (q (q (w 0x195440481630332 0x274c4dc8aa509d2 0x10f438487010d1a 0x13b422984870f46) (w 0x1c1422140cb87f6 0x21a406585348333 0x217c1df8b770c8a 0x13b45bc8b350986)) (q (w 0x183428187e9096a 0xef4419886d10de 0x32e3c2885d10ca 0x261c53085b50899) (w 0x202423c813714ee 0x14645a38b31098e 0xef425a87850196 0x139a065c85d10ca))) (q (q (w 0x66e32a88310bda 0x2be43bf899913a6 0x16d60b7837f1256 0x1bfc21e478590b2) (w 0x16fc1fd8b4f0bb2 0x217c3c2864510d2 0x2194435867d166a 0x15dc3f4883310da)) (q (w 0x1e1626183bf0c6e 0x13b43c28b2716e9 0x12ec0658503096a 0x1e1642e8865077a) (w 0x2d1c59889810cf9 0x12d425d80cb0f0a 0x14c442e8865077a 0x1e160e288088197)))) (q (q (q (w 0x25724c3c1170995 0x1bbc3a8495d858a 0x2d1e1458b318b96 0x1a1634287430b0d) (w 0x7523a1c06713dd 0x3e44f74b75814a 0x2cea5bbc4c71612 0x45c0ea4b3b87f6)) (q (w 0x17242e3893e96f3 0xe5414882c296f7 0x2dfe1bc839496fb 0x17624a7c94f0bb1) (w 0x124c2634b818b7e 0x2e16305863a9707 0x5bc0cd4b878666 0xd2c31e419b89f6))) (q (q (w 0x5ac27d84e69713 0x2e3655780ca9717 0x128442ac10310a9 0x1c5e3b38716971f) (w 0x44a5c8c3490729 0x2e4e0dc81b501e6 0x2e561df84930985 0x21945ae4b9789ca)) (q (w 0x268e4d1849896bb 0x162a1e3c01d078d 0x117c58e458b88ba 0x4bc2634b998a4e) (w 0x21a424988489737 0x14dc2fb4b9d9626 0x2e6c0df8808973f 0x124c274843f0a56)))))) (q (q (q (q (q (w 0x21244e987071312 0x2e861fd8af90f2a 0x2e625d1c25902bd 0x2d725ccc7951312) (w 0x9242b74ba58572 0x2ea62c285de974f 0x17cc31885790a75 0x2ea410282f305ee)) (q (w 0x17242e386ef0e66 0x135426786510caa 0x1d9c49089b90eb6 0x1e4457c865b0b16) (w 0x19425d5c45d0c1a 0x18345d58bad8b7e 0x21bc57c89b909e6 0x2eae431885b104a))) (q (q (w 0x12825d7c5790bbd 0x2ec626584c301fa 0xde45af4bb38796 0x2be44dc860d0caa) (w 0x2ed643784d90f8e 0x194432a828b0b95 0x2eac5da886a976f 0x2eae5d5886b1732)) (q (w 0x2e6c0b1849309cd 0x8ea5dac8091306 0x2eaa5dcc0310266 0x19044344bab89e6) (w 0x5cc38684989777 0x2e6c27483a91012 0x2e8424989d308aa 0x218c1fd884915f2)))) (q (q (q (w 0x13643e38bbb10b6 0x2eac43684d5099e 0x4bc26543a990de 0x10fc1e3843c9743) (w 0x25861ea8960878f 0x2e625d5c3a90b15 0x13cc5d5886b0752 0x2e661c68b5c8753)) (q (w 0x3725d5c38d0019 0x4c457b4425884a 0x2dba509ca13027a 0x4bc3c24af78282) (w 0xefc2654785822e 0x106c20885aa96df 0x2efe1e584c2977b 0x1d463778751176d))) (q (q (w 0x15ba5d6c60d1759 0x7125dbc57507d2 0x132a5e0c1170d3e 0xc041754bc387aa) (w 0xf361e683bc978b 0xcb24c9c9930389 0x11fc2994bc781fe 0x139c1af86549793)) (q (w 0x1d9c4e989b90bea 0x13a21afc79115f2 0x27a40b049339266 0x2ec24f4c39502be) (w 0x2eca5e5c3b307ce 0x2f2c29a4bb38766 0xec42c78b48979b 0x2f4608b8b82979f))))) (q (q (q (q (w 0x2f341d48b8d10c1 0x196a5e9c3a910c2 0x2f562bc8b7396e6 0x219c492884910d1) (w 0xf9c261849317aa 0x13b4435845307da 0x21bc298898d0a6a 0xea44308bd31066)) (q (w 0x2f4e172832a8753 0x18e258ec1e91639 0x4f45e14bd78c16 0x2840f587a297b3) (w 0x260c0e98a130f8e 0x27ba4c1c80903a2 0xac0508bdb826e 0x3c25eec1d103a6))) (q (q (w 0x2040e940f18972 0x15b401a823a97bf 0xbfc1764be18ade 0x8e45f1c331065e) (w 0x2f6c2634be58276 0x2e942444bdb9612 0x2f0a5f3c5e7049e 0x12ec1854be98282)) (q (w 0x2fb62c68b2717d7 0x2fbe1d985970615 0x18ea2c8c5910615 0xd641ca4bf18c4a) (w 0x2fd61ac863c97e7 0x52e066814b0391 0xcba2c4c7450b11 0x4cc31e84cb0ad2)))) (q (q (q (w 0xecc1f6830a97ef 0x19cc358826a97f3 0x1e443b385f08d63 0x2ff62bb856297f7) (w 0x2a0c2ec4bff8c6e 0x26e4393875b0ca2 0xc3c3124a838e46 0x300e0b189a69803)) (q (w 0x16cc2e68b2316b9 0x18f431183b717ce 0x21942c68b270616 0x139c2498b768b9b) (w 0x14ac4c181630302 0x16d4390871b0fd2 0x2024279892b0f2a 0x11743c5886d1647))) (q (q (w 0x10d45d985cd10d6 0x191442c88610752 0x139c0b18bdc8b9b 0x1e8c5f78b130926) (w 0x2c8c22e845f10d6 0x10d4432885d1012 0x21b43ca871b0752 0x2fbc5894b7789e6)) (q (w 0x139c22e849310d6 0x1c6c5bb81790f16 0x191442c85cd0f2a 0x10d4432885d09e6) (w 0x18f22e6c8610752 0x32a5bbc599049e 0x1892065c3b3076e 0x2e325eec59d041e))))))) (q (q (q (q (q (q (w 0x2c922e6c5cd179a 0x2d2c22e85bf0bd6 0x13cc42483fb10d6 0x1b9a5a5c86910da) (w 0xf0c1e080530b86 0x14e42af85b10b56 0x2b845a5858d10ce 0x125c38d873b14a6)) (q (w 0x1e543c88af9092a 0x209442d88631092 0x21a41fd886d0752 0x21aa1e0c57709e6) (w 0x19442de85bf17ce 0xecc1db860b0c46 0x1dfc18586370c7a 0xea421a88651256))) (q (q (w 0x21841e084f310d2 0x16445c643c18b9a 0xf0406583a910ca 0x2d2e1df8bb08b23) (w 0x2d2c2af8577154d 0x219c29c87910e76 0x1734434886d0b22 0xf061e080cb0752)) (q (w 0x7421fbc49507ed 0x47c0e2459182c6 0x2d2e14981b88b9b 0x29625c0c45d1701) (w 0x1dfc293865108a6 0x24ac52cc4f30e42 0x21ac2c68b270c16 0x218427983a90b16)))) (q (q (q (w 0x1d545c08bba971b 0x15dc2c6892b10d6 0x2f3643083c10752 0x268c22c83dd0879) (w 0x170c57084a501da 0x190443483fb1092 0x1c6c31b860b0ca2 0x24ac3ca877f0e0e)) (q (w 0xf042f4885b10c6 0x2e3443084f30752 0x124c5894b8d979a 0x2f9e32083c0979b) (w 0x21ac5c08c0590d2 0x15dc495875510c2 0x165c3208b9c980f 0xf0421a885d180e))) (q (q (w 0x2e3443084f30752 0x19442df8bba971b 0xf045c686370c16 0x1dfc43084f30752) (w 0xf744d14b9d9256 0x2eee293843d094a 0x117c3d1824f1749 0x170c57080ed1776)) (q (w 0x2f9c43483fb1092 0x187c3288b9d10d6 0x2e3431b863d0c16 0x1c843bf87070e36) (w 0x216c431892b0f2a 0x13cc1d483c10bd2 0x2adc4194b8d90c2 0x2c5a55bc3c1171a))))) (q (q (q (q (w 0x16fc6024b9d85ca 0x182c495877f0ca2 0xea61d48ab70c6e 0x20cc1d4898d10d5) (w 0x14c21d4cb8d0782 0x2e341d483c189da 0x2ade35486728753 0x74a0cdc37f0335)) (q (w 0xf3c2b64b8d8156 0x2ac50981d4974b 0x20244c187a315de 0x209a4c1c1e103d6) (w 0xd641ca863b06f2 0x24ac4c1877f0f8e 0x209e1d4885f0f2e 0x5e42498bdb1011))) (q (q (w 0x2eee57084e515df 0xefc43385390abd 0x2f9e22489a517b7 0x124c59a8bdb0985) (w 0x2f9c1fa8ad317b7 0x4dc0bf81d0980b 0x258c4048a61180f 0xea442f844d0102)) (q (w 0x2b4c5778ae094c3 0x2c8a577c3f50812 0x2bbc53085250f16 0x191442c85b50fd2) (w 0x1c6c4de83a910be 0x301443485b58f2a 0x209c2bb83a910be 0x2bbe43687910e76)))) (q (q (q (w 0x132a591c6230c75 0x209a4a5c3d11296 0x21ac2df88690b6a 0x1dfc32885bd0bce) (w 0x18dc305886d1256 0x2f6c27245b595de 0x1142413cbe707ea 0x1e2c5da4aef8146)) (q (w 0x260c3e387950e36 0x114c49587210a56 0xea442f88610b6a 0x132c5dc85748b6b) (w 0x1e2e1e78ba50b26 0x2ed605380a313dd 0x1be634e86f90801 0x2ee62cc858d0479))) (q (q (w 0x215c02482d10ced 0x4cc50986f70bee 0x130c26583c50926 0x15841df83dd0046) (w 0x2096412885b0abe 0x26944a58743089d 0x3f42654743879e 0x1d0e59a83cf0e86)) (q (w 0x11425edc3a910be 0x282c24e8bb50b72 0xf3c5d98bb11292 0x217c5ed8865166a) (w 0x2dc25dac5b50752 0x30163188be786f2 0x1e44490860d0caa 0x15e44368af91372)))))) (q (q (q (q (q (w 0x21bc4358bb510ce 0x2ccc52c4bb58b6a 0x29663c8892b1242 0x105c4048b1f0a55) (w 0x19443a887c71736 0x135426784d90926 0x29641af89891372 0x216c431879515f2)) (q (w 0x191442c85d50b46 0xf245d8435f8c1a 0xd7c43747518766 0x194226435f90da) (w 0x21841af8bb494b3 0x252c4f7435f8b6a 0xf3c2f289489667 0x2e945ed83ed0b6a))) (q (q (w 0xea442f835f0a8a 0x19525dac85d10ca 0xfb44a44c098c1a 0x8c37a83c49817) (w 0x118c30785610d4a 0x1cf452e857908ce 0xea442d886310d6 0x183e3c8873b10ce)) (q (w 0x284c39ec4930999 0x113c1fa806709ca 0x2e643f44a138892 0x1e8c0f48b5f057a) (w 0xfd4404844d0156 0x16f42d58295163e 0x219450983c914ee 0x183c509c9830f8e)))) (q (q (q (w 0xea442f8acd0a4e 0x1c6c49587210a72 0x219c57c8a530f2a 0x15e4413460f90de) (w 0x1c6c1d4885f10d6 0x219c3c8873b0f2a 0x1e142634a5d90da 0x17c42d5849309c6)) (q (w 0x209c53b862b0b7a 0x1d443e38a5d1426 0x217c432860f09b2 0x1c6c4de85390752) (w 0x1e443b3873b0f2a 0x21bc4338af914a6 0x2e6c58c460f90da 0x17c423e84930f46))) (q (q (w 0x20942bc862b10d6 0x149c29584d90f8e 0xea442f860f08a6 0x1cec49587210a72) (w 0x21bc43387910ece 0x1bd2307c86910da 0x2ed430746a58d4a 0xd7e2da886106be)) (q (w 0x16062c082210ac1 0x157a2dac3f50899 0xd2c1ca460f877e 0x1bbc3b7861a8f0b) (w 0x94c30f8b5c8edf 0x2fd431d83950522 0x217c4c187c706b2 0x24d4294886f0752))))) (q (q (q (q (w 0x1d0a412c35f10c2 0x24d4293882788a6 0x176a509c3a910be 0x15e452ec92b0eaa) (w 0x16fc50988671633 0x284e435864110d2 0x14fc4928c0b17b5 0xea442f83cf10ca)) (q (w 0xd7c50988248a7f 0x15dc2b9482590c2 0x2c7e0bc8b649427 0xea442f88271505) (w 0x209e32088690b7e 0x1e2c29589830f8d 0x2cd43a1860308a6 0xea442f886b104e))) (q (q (w 0xfe43b7478b90de 0x15ec3288933095e 0x1d543bf871b14a6 0x24ac3ca8af906f6) (w 0x216443485bf1362 0x216c43186430c82 0x1e2c433886b0bd2 0xbec257876e87f3)) (q (w 0x1e2e204844c8edf 0x127c413c139098d 0x195c3b786509363 0xd7c1fc88248edf) (w 0x18ac2ec43f990c2 0x1e3c49586510eaa 0x21ac29f88690b7e 0xea442f874308a6)))) (q (q (q (w 0x19041af453f8c52 0x21a42df8a5c9733 0x14fc43385791732 0xfe4435835f104a) (w 0x14fe201891e87f3 0x2022412c4230bcd 0x113404080b112c6 0x11bc51c491f880a)) (q (w 0x2cd42ff8ba49473 0x18222ffc58d164e 0x1874263863b064a 0x247c5994a5d8936) (w 0x165c5a44b3388de 0x29ba5ccc3bd08ea 0xaf45ae4a6f88ea 0x2d7c3f4838d071e))) (q (q (w 0x127c2634b1d963a 0x260c58e87c696bb 0xfe44308acd1307 0xdaa58ec3a910be) (w 0x268c3b780ef0b52 0x13a429584a507c2 0x274c4dc872109ce 0x258c34b86951332)) (q (w 0x1e8c40481e302f2 0x113404080a30162 0x21645cc8405081a 0x26c43218a5d13de) (w 0x17a442d886310ca 0x21a42ff885d0a82 0x217c4a5886f0c82 0x169448547a38752))))))))) (q (q (q (q (q (q (q (q (w 0x247c5998bbb093e 0x179c2bb864310b2 0x14ac1f0876f0b7a 0x1c842f4885b10c6) (w 0x1c6c4de892b0efe 0x219c3c8873b0f2a 0x21bc32088690bfe 0x260c20683a910be)) (q (w 0x25ea2d2c3a910be 0x18ec304864301f6 0x126c30e890b898e 0x21943d185a51732) (w 0x17fc42e86410a82 0x16961d4885f10de 0x126c30e8a5d1215 0x15042d2846f1732))) (q (q (w 0x219442e85ff0c82 0x2c7443783a910be 0x11be1fc835f10c2 0xf3c4d28b0f089d) (w 0x169603581d28a83 0x126c51c45ff88a2 0x219442e8b350e86 0x1fa41fa8a608e87)) (q (w 0x16f432b837f1266 0x2194295845314ee 0x2be452989d30c52 0x2d0a3d1c6a70d3e) (w 0x114c1d887e98792 0x1dfc4c1852b0f46 0x2164434892b0e42 0x217c3a186430c82)))) (q (q (q (w 0x108c3f847438752 0x1fc618082e88f47 0x29da412c8251691 0xfd422847a38f46) (w 0x2d0c1f48b4890b3 0x242e23a83b10c82 0xfe41af874310c1 0x108453e435f88de)) (q (w 0xb5636282d487f3 0x157a237c58d1749 0x13cc1af43e387c6 0x3f459a435f90c2) (w 0x2b7a3a1c3cf0996 0x18ba48fc10101f2 0x92411d49338eea 0x27be39485de9307))) (q (q (w 0x56a52ec3550729 0x6442994a618252 0x2c3e09a81d094fb 0x32c58ec1910a69) (w 0x217443283a910be 0x265c1b440cb86be 0xea6162832a86bf 0x1e4a361c6c305b1)) (q (w 0x12ec1de4b33823e 0x2e66330886096bf 0x2c4a5dac0cb0a6a 0x16342988bbb896a) (w 0x21bc432885d08fe 0x2e645da84830cba 0x2f6e065865f10d6 0x1974437883f0c6d))))) (q (q (q (q (w 0x2ed423f8bdb0196 0x219442e865f10d6 0x26ba41fc0cb1732 0x1a041b4485d823e) (w 0x26be33080ca90cb 0x20fc32f898110d5 0x32e4d788610196 0x18ec1ca84bb1801)) (q (w 0x26be1878638907f 0x5725ccc0ab03a9 0x3445be4bb5861a 0x2f6e0b784e681a3) (w 0x300601880fd03f1 0x102a605c17f1055 0x195a238c45108e2 0xf442654c0d86fe))) (q (q (w 0x160c2c28b7a981f 0x304e09e81d49823 0x1132605c1811815 0x5dc33a4c158166) (w 0x140c1de4c1782e6 0x344154c198a0a 0x17c260dc87d0022 0xa9c4c14c1d8c1a)) (q (w 0x1c60d4c1f805a 0x308605984509837 0x308e571823f0551 0x15ba518ca310551) (w 0x60c0e9422d845a 0x309e20f840a984b 0x14ca60dc87d1835 0xd3c1ca4c2988f6)))) (q (q (q (w 0x30b61c683949857 0x11606e82510089 0x30be1c7838d1835 0x132a618c62b0ca1) (w 0x30d60ea8c33805e 0x30de1c383851835 0x20aa61cc16f141d 0x306a61dc0f915ce)) (q (w 0x71a61ec34f06aa 0x31060b58c3f8a32 0x298a621c1e90fc5 0x31161bf8a0f147a) (w 0x311e1e880a70895 0x1582624c21b053d 0x2fac31b4c4b8e76 0xc2c5ee867c97d7))) (q (q (w 0x2f763608c488617 0x31362618c010995 0x25e2627c357000d 0x1ada4bcc44914de) (w 0x286235bca6904ca 0x290a628c9650176 0x7540e98a570316 0x7f2629c88f12ca)) (q (w 0x4f44b24c5581f6 0x8fc106828098af 0x308c0348a311846 0x309e613844e8503) (w 0x1a45184c59950e 0x7544b24c5b8552 0x17143294c5d98a2 0x31860c081d298bf)))))) (q (q (q (q (q (w 0x1a454383cf1845 0x4dc41d81d300d6 0x286462e8c57027e 0xaa2628c96518a2) (w 0x2a1a62bc1fb03f2 0x303a543c39f0742 0x14446284c5d827a 0x17fe05885fe98a3)) (q (w 0x15b42ba824d0475 0x2dc07f877898c7 0x4fc0ea81d11466 0x319e08084c698cb) (w 0x2822634c9a9053d 0xda22f1c5bb0bc6 0x99414d86d78dae 0xb3c46d864111ae))) (q (q (w 0x21841ca8379139a 0x58c2888c5318a2 0x178a635c96503a6 0x1a43208ae70a86) (w 0x99414d45e380d6 0x1b444d485e311ae 0x314c6358333063e 0x4dc4d5883b03a6)) (q (w 0x259450c8435027a 0x144443082250ab2 0x31a443045e398a2 0x99446b4c5398a2) (w 0x236c1bc864106d2 0xc8419982cf072a 0x314c36886d9063e 0x204519816314ae)))) (q (q (q (w 0x25942f181d503a2 0x31442888861044a 0x236c32088d68bc7 0xda416782650da3) (w 0xdfc628886106ce 0x5fc3fa8c530db2 0x204519816314ae 0x178c08b81d503a2)) (q (w 0x31442888861044a 0x247c0e845e392ca 0x304c41d4861826e 0xf3c2ff88611466) (w 0x21862888a1912ca 0x218450c8c5118c9 0x178c43c496592ca 0x14444308a5b12ca))) (q (q (w 0x218648a88d88bc7 0x7423a4c7490b5d 0x4dc3e24965826e 0x28ce1e785749433) (w 0x2b5252bc3cb0779 0xf3c6314a5b8436 0xcb2629c71f18a3 0x8f4107824b05da)) (q (w 0x87c50e4c6597c6 0x14e42f84c69844e 0x31b650188f098d7 0x1a961cb86a50789) (w 0x11341e484270921 0x289c2fa4c6f88a2 0x31ce360829a98e3 0x238263ac2cf0635))))) (q (q (q (q (w 0x31de2a88553174a 0x132a63cc6031669 0x152450e4c7b879e 0xf3c2b94c7d873a) (w 0x3206112853a98ff 0x2f8a641c08d053d 0x15d2642cc65005a 0x2402643c02d005e)) (q (w 0x25dc3f44c8988d6 0x114c2da47e98762 0xd9410d83a89917 0xea636086810536) (w 0x113a646c22511a9 0x11d623a8b4907d2 0xd92647c58d0add 0x642648c2c706f6))) (q (q (w 0x325629a8c938a06 0x194a64bc0b71419 0x1ab41154c998b7e 0x1cc50e46ad8cda) (w 0x4140cf407180e2 0x14e42f9407382da 0x23404d879c82db 0x204c04487ac9937)) (q (w 0x27840654c9d9936 0x327e23085de93c3 0x2802650c6bd0541 0x8944d94ca38136) (w 0x32366468878994b 0x1fca653c18303a1 0x32a6446881302d2 0x226440f81690ffd)))) (q (q (q (w 0x32b622e843e9957 0x1a9a576c66715d9 0x19d435a4a5594aa 0xac43dd4caf84d6) (w 0x34003872a9963 0xaac0034cb391da 0x1c4174cb5855a 0x2da265bc893001a)) (q (w 0x4465b4b6987f6 0xddc32182ea996f 0x32ee25a84a09973 0x2064003800d0df5) (w 0x29a437f843e997b 0x32f265fc46107f6 0x82a65ec8190022 0x2c3a660c0af016a))) (q (q (w 0x15d207fc33101fe 0x11ac4654cc3877e 0x62441d4cc588be 0x752663c88f0316) (w 0xfec5a94cc9827e 0x200c26c87be96a7 0x223c27a87ec9997 0x333e01881d4999b)) (q (w 0x14f2668c9cf087d 0x10f2669c6790e6a 0x2ecc1de4cd587f6 0x14cc21581b899af) (w 0xac43d34cd98a0a 0x25960c4896499b7 0x2d405480af0029 0xefc0cc871899bb))))))) (q (q (q (q (q (q (w 0x4fc4e4419989ca 0x8ce119833099bf 0xef2627c351189d 0x2944e44ce1893a) (w 0x2722671c13f0142 0x2332672c18b1866 0x18343dd4ce78c1a 0x14c4557850e99d3)) (q (w 0x33b617f837699d7 0x33be1bb80fb1971 0x1e92678c53910fd 0x2d46094cf3811a) (w 0x33de1c2839499eb 0x74a67cc25102b1 0xb841bb4cfb8316 0xaac1568011070a))) (q (q (w 0x10bc03f4cfd854a 0x122a217c1af0366 0x33fe29a8ceb0766 0x34061d883b30a1d) (w 0x14c2503c4f3140d 0x16fc40e4d039a02 0x341e5e1887e9a0b 0x191432185450add)) (q (w 0x120424283bc9a13 0x16ec32085428903 0xecc3c6863c9a17 0x123a3c6c63b0c4a) (w 0x1222246c48d0762 0x1174295448f876e 0x343e2bc85da9a1b 0x344615c82bf1979)))) (q (q (q (w 0xecc1d5847f179d 0x145c1fd8b50979f 0x344e1a8863a96a3 0x13a268ac7670bed) (w 0x12ec6754d1787f6 0x141eb4d198a62 0x253a68dc4a11762 0x16b24a7c65f0b7e)) (q (w 0x1ac0ca4d1d84ca 0x34861a5832a9a3f 0x250e29c89430cb5 0x16825b2c16f16c9) (w 0x13643e04d2387da 0x349e09f832e9a4b 0x2d7a07fc13501fd 0x14d4557853107da))) (q (q (w 0x180408182ec96bf 0xedc2454601860a 0x18042634d298766 0x34ae1a58b3f065a) (w 0x2c4a696c3050655 0xbb2697c4c307d2 0x34c6197832b01f6 0x132a699c3ef0085)) (q (w 0x4cc1974d3587d6 0x32f269cc2491a6f 0x32f269dc38f071a 0x327269ec2bd056e) (w 0x32f269fc479090e 0x20826a0c35706a2 0xdb41954d438c82 0xec423a4d459a62))))) (q (q (q (q (w 0x17360ec85cc88eb 0x313c00680110ea5 0x313e1ab835111ca 0x351e26183e90c79) (w 0x10a6a4c35915fd 0x57c01a83eb87d6 0xadc60d4d4b8996 0x117443b4d4d857a)) (q (w 0xaec60d4d4f9106 0x12041614d51856a 0x4340b04d5388fe 0x355e04d88769aab) (w 0x3566378808f0ced 0x356e093812b1055 0x30022a2c3a50a89 0x40465d4c018746))) (q (q (w 0x17462aa85d09977 0xfe261ec3491879 0x4b46ad43f98746 0x2cb628c8b2c9ab7) (w 0x2102534c65f14d1 0x197460448418022 0x298e32f8a629813 0x8ca6aec12b16e9)) (q (w 0x14645c542338282 0x2cf628d8b3c9717 0x258a552c5171549 0xed45f749638a32) (w 0x31f60fb8c7c97df 0x268a686c6671a19 0x145f249a38736 0x2e063338b8097cb)))) (q (q (q (w 0x311237cc3990df1 0x7cc6574c458cbe 0x2d7e2a98b5e995f 0x2a4a58ac6631629) (w 0x19745654a938006 0x2c9632f8b249597 0x2b222c5c6670b15 0x198c5d44ac98a36)) (q (w 0x2dee2a68b7a9753 0x31a2608c54b1821 0x152c4264c6983e2 0x2a0e32f8a82909b) (w 0x30e06180030189 0x15ea062c2191081 0x144c656457b8cce 0x32b62898d0c9083))) (q (q (w 0x162a5d6c6631759 0x145c424458b8a26 0x316605d8c589093 0x2eba35bc65f0d6d) (w 0x1a2c04f4d0d8cc6 0x1ac2054d5f8ce2 0x32de4498cb69ac3 0xe34085817f085d)) (q (w 0x26bc1ca410b8016 0x14e42b0442f86a2 0x35960018b609ac7 0x359e3cd845f0fe5) (w 0xcb2563c135158d 0x1411e4d698602 0xc046a28d6b85da 0x35b61eb84ca9a8b)))))) (q (q (q (q (q (w 0x2c3a6b7c02b065d 0x8640fc4d7182fe 0x2edc2d04d73801a 0x2f1c5874bb78ade) (w 0x2bc6304135826a 0x12d4245852e961f 0x298a5e3c3b3076e 0x163431c4d7589f6)) (q (w 0x1ebc23088c09aef 0x35ee05481d49af3 0x35f605c80b30df5 0x35fe31c83050659) (w 0x30226c0cd3b0729 0x15e44824d8386fe 0x4462b4d8591ee 0xab410c8cb5001a))) (q (q (w 0x4438f4d878556 0xab41558cb5001a 0x34008874e9b13 0xd2c6c5c8f1000e) (w 0x363612782ab0682 0x1dea6c7c13f1395 0x286c1964d918c82 0x2bc0ea4a1b8682)) (q (w 0x36561fd85b09b27 0x10c62f384311691 0xe52310c6210c11 0x4cc1964d978682) (w 0x1d2e3a585b09b33 0x366e1a583870729 0x2e765ce824917a5 0x2f4e478860d11d9)))) (q (q (q (w 0x443a7860d1965 0x36765e98007001a 0x1c006801103fd 0x8d45db4d9f8aa2) (w 0x368e16d80c49b43 0x346d2c01103f1 0x12dc3124da78432 0x1eec23088cc9b53)) (q (w 0x36b630689009b57 0x20026d7c4fb1005 0xa143584db189f6 0x1a8c36f83829b67) (w 0x1b7e30688868d47 0x18c26dac4bb0615 0xd42274db78af2 0x41408380709b73))) (q (q (w 0x19da038c1a1033e 0x298a082c16702ca 0xaec65e410796fe 0x5961ca8387070a) (w 0x20320b3c49316d5 0x19ac5344dbb8c8a 0xb6c1bb466b94c6 0xaec6d1438b8716)) (q (w 0x190c4104dbd856a 0xe240c283769b7f 0x370e09c832c9b83 0x35ba6e2c0630df5) (w 0x61c1c54d6f805a 0x371e1298b888717 0x368a6e2c02b1b89 0x3726196832f0462))))) (q (q (q (q (w 0x372e32e878f1811 0x25fe294897f1811 0x20726e6c5991711 0x37464108dcf8c82) (w 0x164e1ab85930c79 0x374e298825113d1 0xa726eac2cf0639 0x12d459a46d78dae)) (q (w 0x178c3e787d70322 0x2c43a187c49baf 0x375c64b83cf089e 0x178a6ebc5190f82) (w 0x19043ef4dd98a6a 0x19ae3358c090fb6 0x18c430686430fbd 0xdfc1ca87cb0666))) (q (q (w 0x26e4490866b06f2 0x19642ef87570eb2 0x19f43df87e10af2 0x6443ee84bb0a06) (w 0x3764229847308f2 0x1f3c3eb8dd70fb2 0x19ae55685e309da 0x1f1250cc13d1431)) (q (w 0x1c3eb800d0022 0x1c3a94dd78fae 0x376e4728011001a 0x7ea6eec95912c5) (w 0x20da6efc011000e 0x2314008800d000e 0x231c11288769bc3 0x379633f89629bc7)))) (q (q (q (w 0x1d26132874912cd 0xa6a6f3c58d17c1 0x259a3b2c5f30eca 0x15dc5eb4de98d82) (w 0x37ae1fd88c097af 0x241de84b51611 0x37be04688cc9bdb 0x37c643882651101)) (q (w 0x37ce33284d91599 0x37d62f1888f0f96 0x178c46d8df30fbd 0x1cc427a883a9be7) (w 0x44003883a9bef 0x79c3cc4df9801a 0x17403f4dfb83d2 0x24da03fc1b90366))) (q (q (w 0x5e43f14dfd8cca 0x14644094dff82de 0x5ac3f64e018a2e 0x77c0f087ae9c07) (w 0xa744ad89629c0b 0x381e006801492b7 0x382626c86650a4d 0x1c0a6fcc8d31bf1)) (q (w 0x1c38f47039322 0x382e470800d0022 0x10fa659c0111965 0xe524c7c29d131e) (w 0x256a706cb171a8a 0x4fc1964e0f8112 0x384e63986a69c23 0x3856443822511f1)))))))) (q (q (q (q (q (q (q (w 0x383a6f4cde90d4d 0x24a270bc26503c6 0x2b4270cccad0136 0x197c32d4ad18a36) (w 0x387601581d09c37 0xbe41024e1f83a6 0x2302710c54f0486 0x26c4fd4e238136)) (q (w 0x186c36487709c4b 0x10a364c2f505ae 0x18da069c3ef01a6 0x23ca3b8c5570aa6) (w 0x259c4408e27844a 0x16fc68e4e29853e 0x197c23088aa9c57 0xd7e1af84e89c5b))) (q (q (w 0x38be0bc8089038d 0x18c2707c2651c1d 0x13f43774e31928e 0x38d62918a629c67) (w 0x38de27f84fd0de1 0x38ca578c4d515e1 0x1ccc29e44ff89fe 0x183430c8cd29c67)) (q (w 0xa7400d822a8c33 0x94c5db422b8536 0x30c42934e398ade 0xce419b86789863) (w 0x38f627f86509c77 0x194a71fc1831719 0x2712316c5db0c5a 0x29c5064e4182fe)))) (q (q (q (w 0x283605481d2814f 0x14aa721ca4d0b59 0x6045544e4589e6 0x39260ba86689c8f) (w 0x386a725c5770add 0x1a9a726c5bf1c86 0x11ec29a486590ca 0x14c428184809c9f)) (q (w 0x86c1904e518a6a 0x16a42744e53822e 0xf844d145a98cae 0xe346154e55894a) (w 0x39663ad8e1a9caf 0x28c2689c61f1a25 0x11ac7224a318062 0x120429a4e458cbe))) (q (q (w 0x397609286689cb7 0x38400c83e10dcd 0x195420c804b0966 0x71c0e285290a56) (w 0x26243bf81a1033e 0x1b6c36a8693137a 0xdfc0b4850106ce 0x264a025c6610a2a)) (q (w 0x198428a817909e6 0x106614981ae81c3 0x2f6a259c3071769 0x198c6db46d589ea) (w 0x39864ac8b3c9cbf 0x3472731c4f5165d 0x87418d4d1d8a7a 0x70c1904e658672))))) (q (q (q (q (w 0x5c47244e678542 0xdf4111821d0ce6 0x2c1c1b28c911cce 0x1a9c34086d30d82) (w 0x39260918e5c9923 0x98c111821d152d 0x13542934e5d84ba 0x39ae1a883949cd3)) (q (w 0x2952736c4f30ca9 0x18442f94a5584ca 0x39be39982050a76 0x39c604a808f0ce9) (w 0xd92739c3590c75 0xc143c64e7584ca 0x29ec1b54e778c76 0x20410d81cf02c6))) (q (q (w 0x1a0413289670536 0xc1c19541cf8d82 0x26c4b14a7b8602 0x1c3e38784989cf3) (w 0xcba528c3fb14a1 0xa840e4821b022e 0x1b5e13286d69cf7 0x19842798ac51c5d)) (q (w 0x16341598b169cfb 0x18344004e7f8696 0xb6654c82d89d03 0xb6254cc0550df1) (w 0x2b8a16cc1f501d6 0x2e41544e838166 0x3a1e1f880429d0b 0x33143d6845d0f71)))) (q (q (q (w 0x3a262358b2e998b 0x2362745c095182d 0x13cc5aa4e8d8cbe 0x355e6ab880a96ab) (w 0x722747c58d0c79 0x346ef4e918136 0xd4c31d4ddf8432 0x44006818c86a7)) (q (w 0x103c04a8d589d27 0x13a46208497094a 0x274c1f0869f09ce 0x2be459786a7159a) (w 0x200c482816b09ea 0x356645e88ef10a6 0xcaa659c8ed1965 0x5ac3ff4e9583f2))) (q (q (w 0xe6c42488b09d2f 0x2f765ee832e9d33 0x269a74dc69f1881 0x45c5ee4e9d82f2) (w 0x27425eeca010d4e 0x5bc3f94e9f858a 0x3a8e1188d309d43 0x3a962a7854b0c5d)) (q (w 0x3102753c2c51b31 0x105c5a34ea9937a 0x13a25a3c6510caa 0x2be459789d3081e) (w 0x368c58b4eab89e2 0xc002818c9d5b 0x1c0088e06831b 0xc00281949c0f)))))) (q (q (q (q (q (w 0x3ac60bc88709d5f 0x3a52759c10f0361 0x28d447f4e9583fa 0x2a662078a98946b) (w 0xd0e1a182df1b31 0x3ad60c381851075 0x274275bcc110bbd 0x11647344eb9859e)) (q (w 0x13a41fb84e69cd3 0x3aee25e815a87ef 0x3af646485bf1195 0x3400380110e61) (w 0x1d7e0c0875e9d7f 0x3400380110e5d 0x239c45a893e9d83 0x874342493f9096))) (q (q (w 0x5ec0be86748d0b 0x3b1630f86389d87 0x2caa763c21b1985 0x16fc5924b2b84ca) (w 0x9943a58b2c964b 0x3b261468dde8e97 0x358a765c1dd0fd9 0x26c4644ecd844a)) (q (w 0x3b4615d8cb69d9f 0x2b2274dce9b0e39 0x1eda769c3fb02d6 0x3b5644b881d1c5e) (w 0x3b5e4098e2f0f59 0x23cc47d8db711fd 0x22646db889c9db3 0xadc6cf4edb912a)))) (q (q (q (w 0x26ce64e89b29dbb 0x3b7e0ee81e30f35 0x227447f8c391005 0x3b8e0f187a69dc3) (w 0x3b9644c826511f5 0x1ebc6bc808d0d6d 0x38b43d74ee79182 0x3a6e74d8aa49dd3)) (q (w 0x310e76f8c430f39 0x3bae446809b1019 0x3bb640686b7103d 0x1fb2777c1dd15b9) (w 0x3bce4b18ef19882 0x1fd277ac5011959 0x86c2b94ef783b6 0x45c7774ef98aee))) (q (q (w 0x39f60f18e7c9df7 0x1b2277ec1e301c1 0x66c32a80e30956 0x26e40cf88311716) (w 0x1a5c348899913a6 0xdfc04481db1882 0x1f2c73c87c08957 0xd046c546c98fa2)) (q (w 0xe5415a82bb1dff 0x3c0e15a8dd69e03 0x3c160f081dd0f7d 0x3c143e081e70fc5) (w 0x3b064748ec09e0f 0x3c263e884d9119d 0x1e9a785c45d126d 0x7c43564f0d9cf2))))) (q (q (q (q (w 0x1ab62ef829f0b0a 0x39e4787c4d91139 0x1e62788cf090d92 0x3c2422f87bd09b2) (w 0x52a789c5290a56 0x15ca0a5c69f0d1a 0x1ecc7034f15877e 0x1efc0f5879a9e2f)) (q (w 0x79c75f4dfb9bf6 0x2243d34f199bae 0x3c7649a8f129e37 0x3bc64068eeb1de1) (w 0x200a787cf0f0f95 0x13cc2944f1f8a02 0x3c8e2798f129e43 0x3c9615a82c11d81))) (q (q (w 0x3bd63df8ef50fb9 0x14ac784845d1235 0x24d4793c51d0a52 0x78c0f587c09e53) (w 0x1e740f087989e57 0x79c3f94f2d9e56 0x2b2c6594f2f8fa2 0x1f740f387fe9e63)) (q (w 0x375c0f387f89e67 0x29ec6984f199e32 0x3cde75e86569e6b 0x6bc0da84bd0225) (w 0x13cc5628ad89e73 0xad415b8cc4958b 0x3cf663680c49e77 0x18ba79fc38d1965)))) (q (q (q (w 0x1e444908b010bae 0x2b16562888c9e83 0x3d0e6518ca9134d 0x7240e2809b1951) (w 0x22423586b69953 0x38662798e189e8b 0x3d1e65b84f30f25 0x3d261c780790371)) (q (w 0x3d1a7a5c0e11e1d 0x3d1e6f08ddb07f6 0x6da7a6c3f50f25 0x2bcc7704f4f8a0e) (w 0x1a5c34a89990e42 0x2ba2579c51d140e 0x2bcc7888ef102f2 0x7840a2851d140e))) (q (q (w 0x5e426c8ae89dc3 0x10840374ae989e6 0x32dc5748d8a9e23 0xe3c20c4ae983c2) (w 0x32744948f228833 0x38947848ac49253 0xcac08b821b158b 0x327414f4f51865a)) (q (w 0x3d562fd8b3e9ea7 0x2e227abc29716f9 0x3d5469084c30ad2 0x17f62fe8b3e9eb3) (w 0x5147a84f599eb2 0xb045db4f5183c2 0x51408b83291252 0x181430384c703c2))))))) (q (q (q (q (q (q (w 0x15d27a8cf591ea2 0x3d4a7adc3270982 0x3c9c39686c1056a 0x7e415b8f4909da) (w 0x3d6c198821b0472 0x180c7708ae90226 0xe8c249849f0936 0xd0432081e1028a)) (q (w 0x3d1a7a4cf510696 0x7840a28929056a 0x45c7a484c69e8f 0x3d441a0834b1e8e) (w 0xadc0624f498c82 0xc8c5db856f0aa6 0xd041a58f490c0a 0x17f458b43239ea2))) (q (q (w 0xc8c14b834b0bfb 0x181c4b78f469e93 0x190414b8b1705be 0x10627a8cf490646) (w 0x126c7708ae90226 0x147578a6b0926 0x51414b83310ef2 0xd047a381170646)) (q (w 0xc8e3208f491ea2 0xc8c20cc607098d 0x3d441a08f47022e 0x24a2191c6411e92) (w 0x45c7ac89298576 0x29ae1a38231065e 0x131c12686010c71 0x130a770c32d065e)))) (q (q (q (w 0x5047aa8d4707ae 0x29ae53583471dc2 0x24a653581171251 0x327479189b70e59) (w 0x3b86124832e94d7 0x51419183471252 0x135c4d1432383c2 0x139c29480ef09a2)) (q (w 0x26644e987211656 0x38434b8695081e 0x13cc0f08ad90f26 0x2cac3db492982f2) (w 0x1a040e480890f4e 0x3d1e790872d0d3e 0x17f614b8f590bf9 0x246c47f8f450f79))) (q (q (w 0x14747a38f0f09b2 0x24a27a4c1e1028a 0x376c65b8f518a8e 0x3bbc6654f53818a) (w 0x2bcc5668f559e1e 0xad47a94f5d940e 0x28e408883109ebf 0x17945d283a50bf2)) (q (w 0x367c5d24111871a 0x32da188c2b70bca 0x44418845f981c2 0x11447a687a68223) (w 0x2bcc0e480810112 0xc460f0851d140e 0x4446918c791749 0xf3c5728c770622))))) (q (q (q (q (w 0xa5c58b832b0ab2 0x3d22088c3230c82 0xb1416f8f53056e 0x17f432085e90222) (w 0xe346b94111822e 0x225a6b9c2b5072a 0x252429b8ad701c2 0xfd422984770e8e)) (q (w 0x14a4228844f0e42 0x7147aa80811d2e 0x35cc5038af30392 0x15641e78c770582) (w 0x147414b8b170656 0x50408b81e1028a 0xb7c7af44778272 0x19042fe811108ee))) (q (q (w 0x44608b83230bd2 0x136448d8e450f79 0x2b7a23bc1450a3a 0x181c53c45fd8c0e) (w 0xcb419785fd047a 0x44619182970222 0x4441938c791465 0x85451c4af38646)) (q (w 0xe8c249849b15d2 0x31e64f284c315d3 0x2d2422982b70bf1 0x13043048971076e) (w 0x242c2cf82c118f2 0x50408b834103c2 0xd2c19286410ef6 0x347c20f8f4e8b3f)))) (q (q (q (w 0x6dc21385069217 0x1e4485845100c6 0xe3c30483a30412 0x282c2fc89710226) (w 0xa5c4f2831108a6 0xc460f081450a3a 0x376c65b86e31251 0x14747ae45f9801a)) (q (w 0x6da485c1e1028a 0x824573838f00f2 0x12fc25d8a0b0bf2 0x1304304855712e2) (w 0x45c28e8311073e 0x3d442fc40798bd2 0x1e415a8ddb196e 0x2bcc3bd859f1216))) (q (q (w 0x45c19281410272 0xd2c1a085e9052e 0x1e619186410222 0xb045748ae50661) (w 0x6de56f85fd079e 0x29e41e88ae915c9 0xb0420c83310ef2 0x1e41918297036e)) (q (w 0x6de08883410696 0x31dc3f486031291 0x19042ac8adf079e 0x11de23b8f208623) (w 0x10641988a730ef1 0xa5c03c81b70622 0x1e6088834b0646 0x71404481790f4d)))))) (q (q (q (q (q (w 0x1cb434f81118392 0x45c6e382bd08ee 0x3b8403c82bb03c2 0x7fa03cc079068e) (w 0x1e20dbc1390282 0x16345c440798c86 0x20dc70c872e8647 0x12fe0f08f4288ef)) (q (w 0xc8c25f8d7316f9 0x12fe1a58a03052e 0xe8407084531349 0x2df22cfc82f03f2) (w 0x167c20489450146 0x7846e184bf0646 0xd2c14b8b171a42 0x17e61a58b7c897f))) (q (q (w 0x242e28081691889 0x191a494c0a31289 0x1e46908031097e 0xc043c244bf822e) (w 0x12fc07d8a7985da 0x3d2c49344bf80f2 0x269404084530392 0x2b142cf8409128a)) (q (w 0xa5c1958b170436 0x45c25f81410272 0x28022cfc14503c2 0x3cc46c54927993a) (w 0x7844ac8110958b 0x2bce15a8ac495d3 0x2ba45798e9d1e1d 0x5142cf83330682)))) (q (q (q (w 0x12fc08b807903c2 0x167e1c78baa897f 0xf3c5d285e513c9 0xc403c8545052e) (w 0x1e425f864695d3 0x2bce2a28a32897f 0xbb45d5ca7b0729 0x12fc07d83250652)) (q (w 0x117c3dd44bf80f2 0x2b944d94c79919a 0x2ee401a82c10bca 0x29e24d9c21b052e) (w 0xd2c19684cd0206 0x2e244d98e770ad2 0xd2c501832d065e 0x26ce76b888c899b))) (q (q (w 0xcc453cc103098d 0x2b9603c84bf17c6 0x2b166c584d91589 0x214c477804b1005) (w 0x1ef25dcc89d117a 0xbb268fc89d1cfa 0x2b12770c32d14f2 0x286c7708333056a)) (q (w 0x12fc266821b14d6 0x31ec0a281e100f2 0x240250dcae5097e 0x29c411e4a6b9596) (w 0x12fc14b8ae51436 0x3a043bb87fa897f 0x29c665188ca9437 0x2522562c40915dd))))) (q (q (q (q (w 0x15641e78c771766 0x2f8c11c89c89293 0x32146dc8c6495cb 0x83c7514aef97c6) (w 0x2bf60f08afc97c7 0x45c6328855098d 0x2e243de80891402 0xa5c698822f049a)) (q (w 0xaec1a38be3041e 0x78425f8afd09b2 0xefc39e422f80f2 0x24d4791424d822e) (w 0x19145748af2897f 0xb0463d822f00f2 0x280c15b8eac8e7b 0x328c46748558696))) (q (q (w 0x29ae5358902926b 0x2ba632285451291 0x2e242ce83b317e1 0x2bce1a58b1705b6) (w 0x334225fc2c1097d 0x12fa5f8c72108be 0xc8c39e814503c2 0x103c02a86e6897f)) (q (w 0x132c1df84430882 0x45c08c811d038e 0x78478489350136 0x22f40a284d709a2) (w 0x1cf626c88ef10a6 0x2f448e838b1b15 0x1e8c226894b056e 0x35643d084530582)))) (q (q (q (w 0x1c1c39e86450ea2 0x21544788795137a 0x1e40f08297097e 0x2f657e84d9045e) (w 0x348431185691761 0x2e245018da3001a 0x11dc6cd834b0c76 0xe2e08b8be90272)) (q (w 0xe2c1968dbd16f9 0xe2e14b834b1406 0x273c39084f31e4d 0x45c26583bf0882) (w 0x3c2404d845d1c32 0x7840a2838b1206 0x2bf426c822f00f2 0x12dc5d8438b817a))) (q (q (w 0x18ec23bc3cf166a 0xe2c574834b097f 0xe2e05e822f00f2 0x15942ee84630d49) (w 0x14e42df85ad0532 0x214e32288fe8ad3 0x45c50080950ad2 0x24ac3aa890311de)) (q (w 0x1e4439d8af914a6 0x14e44294569886a 0xf443bc82c50bee 0x15a426384cb0926) (w 0x26f43838a270e7a 0x245c482879515f2 0xa5c05e838b15e6 0x1e40f081450a3a)))))))))) (q (q (q (q (q (q (w 0x136426b84d1045e 0xe2e15e80bd95fa 0x233c51986450a89 0x372448181171c32) (w 0x84410682310b26 0x250c429491d868e 0x132c19783bf0436 0x26f4383873d0ad2)) (q (w 0x371c48b89050f2a 0x2f41a3838b123a 0x2bf426884d709b2 0x51428e8079045e) (w 0x1c6d2407983c2 0x284205ec00d0432 0xe2e2bc822f9256 0x15a61ca82bb1a75))) (q (q (w 0xad465e473d80f2 0x1cf4429c341068e 0x3c1c795879d00f2 0x1cf603c81450f2e) (w 0x163458b86011625 0x2dca2cbc5990b2e 0x165c40f845d0aee 0x208c1a58b890c76)) (q (w 0xa5c408873d09b2 0x3d5a2cbc0791026 0x209c4ff473d8696 0xc8c2cc8b170c02) (w 0x209e1a5863b1712 0xd2c31d8f5908ed 0x1e742358b72923b 0x209c40f8b890aee)))) (q (q (q (w 0x351a49ac079052e 0xaec58b859d0c02 0x18ec413891d126a 0x165c14b834b1712) (w 0x209e26c87968b2f 0x247603c85971046 0x247479582c10f39 0x186248ec079028a)) (q (w 0x25d4531865106fa 0x1d1c3ad89b91c56 0x14a439087270e46 0x190440e84f30b7e) (w 0x207c4118817100a 0xdf410246198ab2 0x1dfc27f8b7b0ca6 0xcfc19e846709fa))) (q (q (w 0x2b2c6fe8acd1256 0x205c402880f144a 0x343a19ec82309b2 0x2b34495864d0eaa) (w 0x208430c881b162a 0x207c41184d9067a 0x18664298568867b 0x1e544c48f410a4d)) (q (w 0x3cac30c879c8e47 0x165c48e833d1e0e 0xcf603c880d028a 0x165e30584f30ca1) (w 0x1d6c5c084771025 0x207c2df85970f0e 0x2e2431d85770b1a 0x20743cb84d91046))))) (q (q (q (q (w 0x1e419e86430c8a 0x186657f8f068b2f 0x165e19e81450b2e 0x2bca429cdcd10a9) (w 0x21565c4885304a6 0x1e5a48ec4d91046 0x190c2cb891d0c32 0x1e419e8145052e)) (q (w 0xccc5658dbe8b2f 0x136419e834b1046 0x1e42cb834b1046 0xdfc04486d680f3) (w 0x23ec65587ff0f72 0xe3c760433d9132 0xe3c6ed45979cae 0x1a7c77d46199cae))) (q (q (w 0x14a4162872d065a 0x18643fe85010096 0x225c458884711c6 0x440fc8d20923b) (w 0x8640628007126b 0x27fe72b838f001a 0x28466eb838d1e0d 0xda2574c3430721)) (q (w 0x13cc0bc85291272 0x9941ca83791273 0x190403c87cb0fb6 0x32dc132893895fb) (w 0x24e61bc8e57071e 0xb142fe8e751de1 0x1a7c34081331b32 0x24e450385290e5a)))) (q (q (q (w 0xe5448e83790a3a 0x3d1a48ec64115fa 0xcac08b82c50576 0x190448e8231065e) (w 0x1e6415d8a10923b 0x381a49cc3950522 0x78c76f87b31cae 0x1e2471a8a689423)) (q (w 0x32dc13283a90ec2 0xde472b86190b2e 0x284416083950522 0x34da57ec3950522) (w 0x24e45748afd0462 0x24740f183950522 0x1ffa48ec64100f2 0x22d442588e70096))) (q (q (w 0xc3c3c24ae99132 0x13345e0872c95fb 0x39f40bc89390a52 0x133603c87cb09e6) (w 0x2cfa49cc04b0f35 0xa441c88b73861e 0x1334501878513fe 0x3662266c91d17c6)) (q (w 0xb043cc4bc18602 0x33463e58e7d1957 0x32cc1bc84f312fd 0x25fe72b8395071e) (w 0x351e63d8c9d1de5 0x1cb434f8111022e 0x347c4bf8a070a52 0x33442668be30a3a)))))) (w 0x68fc079123a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(29,6789090952341408063623),(34,7674741834561635860620),(37,2028481140682241370808809882378269),(44,129660024460957366941220875),(56,25942769225118331704186684376394212782683042488326),(57,85837127663781805736271891),(60,55314185995010661887107097),(63,66498447197157976588845200),(83,1040445877024596103),(94,1026919682631073959),(97,927837191354318991),(98,1026919683100868776),(101,11677712430),(104,8855265913380808024201),(105,941344690694856838),(112,3579028670707583410198),(120,544757393989323757898312097932),(127,100616455315603),(130,123615100178952994481725446),(131,1711469021054722140),(133,6678496061240477114512),(136,708157922834935254932917575702),(138,116560246309013),(154,101167351980179),(165,8782516118010110054670365691617294),(178,842274295992426526),(179,12282175571),(182,13651113095330943262770),(198,86871888846983),(199,102265185861787),(200,8412728724089973891266),(204,60147527928089909834366990),(205,940939013525417476617075646493),(219,124806851911818),(231,130872972197769397162958895),(247,80273610948643),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(268,107214464712872),(277,91284746525816695866867752),(278,1044962122311000233),(279,4722911475605470642232),(281,100617260753031),(285,819750800968704134),(286,1035923583082487942),(287,1035927981128999046),(288,1035927981531652230),(290,7302553858654636807934968194465862),(294,5570617367),(309,10994520702001000833034),(310,10994736874783114616842),(317,837765199746654346),(318,1053944579064430763),(319,1053937981860438154),(320,579425458483194356600140841094),(362,14757656497436332810258),(363,11289920813158069854226),(364,282270278373146871828672757766),(371,1094475876803010707),(372,837769598330101906),(373,1089971177462849682),(374,1089973376486105234),(389,75264561576132711257112776),(392,9150679567226287808662),(401,136905372786871),(414,4868357717035666945564256164503583),(417,133602945179801),(425,136905573703833),(431,28413151295152709897109530),(453,38690090848697360352739384),(468,130873009199294454394380330),(480,1843293),(482,1468216364308684806),(483,827042477460491789297842208840),(486,8412670172896100368519),(491,1035941177416278150),(497,13208332681419164295238),(501,896308694488260742),(507,57491443542418452453582141574273515526),(508,1026942225236975816),(512,12175328513094859710474),(517,128656552321162),(524,16308920470),(530,7674768884196946591880),(535,16712007861),(536,1085496168627699853),(567,1121528813870399695),(568,70729872118832601561677962),(570,1085496166949920910),(571,134706416640207),(575,8892357587952331268290),(576,8412728724089973784721),(582,1080987069898670224),(583,8265100726655300206736),(588,1522279351851835410),(592,133055135768722),(597,174244512190231568575475185294560410681361),(601,103915996782742),(607,1121529363626057912),(614,2776757229032380846761614706580850589009567775),(622,297135835857880420980431011864),(639,14942313113000029519938),(645,15034196124),(646,106389641527148872540094481),(669,194620672491619),(670,194621209362531),(671,1058459725644046478),(672,1053969320358043852),(673,16242229475),(674,16242262243),(692,828749203392045086),(701,13577312604388663763017),(704,13208413748962376736809),(707,13282160193960348811304),(708,14905509701243808317480),(709,508960090381549647),(712,10671538203),(713,16711999657),(715,8855288428079671877744),(717,1117024664621465768),(718,1080992019110232232),(719,1026924630164873355),(720,1117024664621220008),(722,111611101692043),(724,7708172342584394498539039651880986),(730,114363101986891),(741,13429734148749316948012),(742,86441664338046867269173273),(743,131957302050988),(744,130307833176236),(745,131957301805228),(753,1835103),(759,108203104070562660382826534),(764,9187559513234917884048),(766,1094501716937040022),(767,113812742332555),(768,134704335896755),(775,1612398074985767010),(780,8633927499195157258346),(781,13724918087124272185396),(784,8966135550450710519986),(786,134706416484532),(787,136355885252788),(790,940945655755205035361619640377),(794,2454451367624149564049094705676313),(799,15369183352),(813,28455207006),(820,14351864145614343323654),(821,121506236194840),(822,14499438098204019736582),(823,10671571097),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,2454451368833296749082463522988054),(830,9187577558973267345608),(831,157783073013774),(832,3547451),(833,16711614633),(834,152463948567078497995445275019153089290274),(835,3350797),(838,3547409),(839,3547417),(840,3416349),(841,3514653),(842,3383583),(846,14315123807345938333762),(847,3547423),(849,247606446115881701997610811420),(850,30226244894692669781499910),(851,28992077918),(852,3187043),(853,96217939001483),(854,275397879770156433177810635598755673327022054937018374),(855,10884029409635961733186),(856,2028384577127457100133599765872650),(859,4169446089802912227342),(862,20335034462),(864,3547439),(865,14352080331592878678034),(868,708163969013848118371912253464),(869,1058442130840871051),(871,4722789852024635015190),(872,123152953589856),(873,3547447),(874,12765583799853414572061),(875,3947873480190233624590),(878,13872496542762679066649),(879,1116992770998689846),(880,3350845),(881,80273610948709),(882,3187015),(883,2028448957264014187361744988487686),(884,14647165200672710262850),(885,3285347),(886,3285357),(887,14942313105852063088706),(888,15052993570294320398402),(889,3318091),(892,262473514573395310948597170186),(893,711649014735487006),(894,262466865186225991416331452422),(895,3023183),(897,2744631),(898,3481935),(899,3514703),(901,3187027),(903,1837531325767770130),(904,10671562894),(905,3383643),(906,2842911),(907,3039579),(909,3514715),(911,1035908187906162790),(913,316949224343254278097842438232),(914,5756068777307792465944),(916,3023201),(917,1089951383434608754),(919,1080944184179867760),(920,702641815480746012),(923,316946806196426614562297086022),(924,3039591),(925,3449191),(926,9187559513234515034159),(929,15503843475),(931,3383659),(932,3984978645767281827854),(933,32342381650901629103628319),(935,1116972981198831736),(936,16242041033),(937,1053922586415644778),(941,3481969),(942,129206845071506),(943,716158662482206859),(945,3383667),(946,35063091961341453690814502),(947,3449203),(951,517250467801930458530140274575428035346498),(952,2040037),(953,125903880405126),(955,13872496542763753201752),(956,8486326530506415587462),(957,15705358563),(958,136355079839911),(960,576524531226361916),(961,136355885326525),(962,16711647415),(965,1058460275534053515),(966,616567288431679170616388649127),(967,25569525854),(968,28186771550),(969,3394534208372723671062),(970,28723642462),(971,6510280736),(976,53331682918431),(977,614091105900292577526392905928),(994,684627416971264024),(1011,2842959),(1012,128656753631382),(1016,851282596369686674),(1027,614091105900292577526392914120),(1042,1085496168627699915),(1043,66526963302425),(1045,819735405792378934),(1047,837749804301860922),(1048,172627285393437),(1049,1094498417932353582),(1051,927821796849270862),(1053,1008886590141939808),(1055,136905439813816),(1056,12322934001327489499150),(1058,23287824478),(1060,576519582350196815),(1062,2454431560583041301546289728946210),(1064,16443179189),(1065,9187564042673941045422),(1066,9187568546273568415918),(1068,113812742193227),(1070,232749654376493142173167067150),(1072,9150666050929376960608),(1074,4722789854223926640666),(1108,936862535503691847),(1109,576522881891811408),(1155,196819561537603),(1156,196819561537571),(1157,34156102444226650631823389),(1158,1360112928807968785),(1159,3383655),(1160,2066283060076317294614),(1161,2941231),(1162,9150621011627119288416),(1163,9150621011629736509529),(1164,69518842983037269615321177),(1165,9150666047626010296409),(1166,2709854993436788977337007551762905504491626527),(1167,127007485812883),(1168,3449209),(1169,1008908577555079195),(1170,1094503917638443206),(1171,4178567610930710583473727466627094),(1172,1040445326933237899),(1173,27717009502),(1174,3088695),(1175,21269615559050743809829540848082346001),(1176,4722911482202540408888),(1177,15200693644017212915800),(1178,41376846238571189365592172508507881606),(1179,4722803383716452892704),(1180,212360125091070870369099394373318292529168),(1181,8855473062466563088465),(1182,8855148803293056737310),(1183,594245071879327059109264850984),(1184,3481959),(1185,38689869460746878073749542),(1186,127007486197902),(1187,25301090398),(1188,9150675063626660593871),(1189,13960339591),(1190,13651108582383788974135),(1191,508965588745044048),(1192,8412670175645416308881),(1193,68916594069877852527411339),(1194,1360143716006092842),(1195,1080949679992873053),(1196,19261292638),(1197,2176927492972105424910),(1198,101167351095319),(1199,106389641527148872540037137),(1200,15503401095),(1201,1288061931168718862),(1202,12550660243),(1203,1360145915297783822),(1204,91280762353413126405472270),(1205,932354533937168400),(1206,100615985512590),(1207,1720343),(1208,136355885252793),(1209,1711434386102509621),(1210,1657391190910009385),(1211,14027399318),(1212,72846193301955953345216706),(1213,837771247731761298),(1214,1085497268139466959),(1215,329423906831205058529575159917117730127904),(1216,16175079631),(1217,100067236438150),(1218,113811198828698),(1219,1622039),(1220,3514721),(1221,22482518110),(1222,16175079625),(1223,28412708595820634780811278),(1224,3449143),(1225,2596388618048186500197491214073878),(1226,2892123),(1227,2842939),(1228,3416379),(1229,3121499),(1230,6862904954082770862138),(1231,103916332548252),(1232,102266930888860),(1233,34458075586179676921987090),(1234,127007553347786),(1235,4722789838828884672534),(1236,3481903),(1237,67705712620638843091812430),(1238,64080595611984007657504902),(1239,1121523863249158325),(1240,16308953235),(1241,5801279234161443749699749771862048),(1242,824246153252077704),(1243,238047421841422),(1244,3416445),(1245,136899466526856),(1246,3514655),(1247,113810125045899),(1248,113812004135051),(1249,1040456870933225647),(1250,87421510426771),(1251,102815008759955),(1252,824241204979908742),(1253,1597590),(1254,18136064257745605194104854),(1255,3383631),(1256,4722789854223926706202),(1257,3416411),(1258,127007553347726),(1259,114363102470286),(1260,2744607),(1261,16644833409),(1262,16712106041),(1263,15101296721),(1264,113261375897646),(1265,121508719665298),(1266,62871780463815627174445190),(1267,15503745190),(1268,121508384153736),(1269,136350046027871),(1270,13208413754460270542886),(1271,1589841044790116432),(1272,121508115734677),(1273,8633787858466026315806),(1274,8929278060856559296542),(1275,8634085096041432768608),(1276,1008892084880662555),(1277,28411490926041094410125326),(1278,14295416979),(1279,75264044837589223843537049),(1280,4722789838828884639758),(1281,16711983288),(1282,8855446076609705607312),(1283,15033663581),(1284,16108069073),(1285,1080987070167130256),(1286,96217939001489),(1287,11585037195888474431514),(1288,51990009038567735256424479),(1289,127006881923177),(1290,130307833036972),(1291,11179190810219624415279),(1292,716155913770188824),(1293,931004058040897553765512183836),(1294,2028404384168011861222355525255174),(1295,2170465435547780508135207559380998),(1296,6862832853051513225232),(1297,87421510336535),(1298,1116979576859156510),(1299,3416435),(1300,11142315338119445266446),(1301,6789090952341408063631),(1302,936862532081139847),(1303,1666398390298755122),(1304,70729023424464184121835655),(1305,127008761307302),(1306,9150639005139001606187),(1307,14094090311),(1308,8892357580805304344770),(1309,13208332681418425950255),(1310,3121467),(1311,113810125013127),(1312,14020102020550485614621),(1313,8264857500385557954656),(1314,13577380161131920498705),(1315,11476918411),(1316,115462009725075),(1317,96217871548446),(1318,3481963),(1319,11585073225236054728730),(1320,13355929156954645553199),(1321,3416427),(1322,38689574254271261716135983),(1323,8523422699330777702594),(1324,936862535503929483),(1325,127007620407335),(1326,12617851033),(1327,132506252443855),(1328,84122572841096),(1329,1711429987989159996),(1330,13893181590),(1331,8412728721340859244694),(1332,202317723689040),(1333,74962330121164173783793720),(1334,936862535503962271),(1335,132505044336841),(1336,4868288374862345200125448921800726),(1337,1368199),(1338,1914089222441615402),(1339,74962293209726508034818248),(1340,12013715603),(1341,103916131229862),(1342,8412728728488221728962),(1343,116009148268691),(1344,10671538323),(1345,13024522774475814174800),(1346,16711614569),(1347,113812541137055),(1348,1085491219147604166),(1349,195),(1350,1035929630799093894),(1351,15369617503),(1352,131953543463056),(1353,62871522033746114272919691),(1354,102266796662930),(1355,16616688732438838669006218255830958086),(1356,262473514573408822846990909467),(1357,779209057533853835),(1358,136353267253343),(1359,15101239446),(1360,927821796849270879),(1361,1116996073896181912),(1362,1558304300244131869),(1363,136905439903956),(1364,87421510361227),(1365,113261912252470),(1366,113259898986520),(1367,1843405),(1368,87421577486478),(1369,10671513742),(1370,1507501),(1371,13097638680886774136866),(1372,1950089428668399638),(1373,932353984919879819),(1374,113810125013131),(1375,16712106153),(1376,6715263390866586460175),(1377,6715398548333900587023),(1378,1058459725174284427),(1379,828762948898119827),(1380,34155069322960886986653713),(1381,544998783139381304),(1382,4722803383716721393696),(1383,576512435524616218),(1384,23879015370781403396653070),(1385,6510231626),(1386,127007620407462),(1387,1630365194696540234),(1388,1288061931168718870),(1389,8892384613399460028624),(1390,86441664356061815668711446),(1391,127007687565462),(1392,190222021771290),(1393,96218677321870),(1394,73148535320217264954949770),(1395,114363102093451),(1396,594267439663483219693518716959),(1397,900821639964467334),(1398,13577312604388730871887),(1399,4908912639373555927299068930474130),(1400,871548477747684348346489184288),(1401,616567288431679148076333121704),(1402,126455515504774),(1403,127007687368839),(1404,27918336094),(1405,4722803383716452499485),(1406,136905640829109),(1407,12550865053),(1408,576524531226361948),(1409,1855553423006335036),(1410,10671472667),(1411,4722789853673566847002),(1412,1720455),(1413,113813011087441),(1414,932356186828890247),(1415,96217939026059),(1416,1950088878576943126),(1417,1035943376842195138),(1418,4464634545523806421080),(1419,8486331036855090659496),(1420,4722911480554212614238),(1421,13208413754460270772294),(1422,1026944424327372994),(1423,4722789871817119457311),(1424,100617260703910),(1425,136903493353653),(1426,4280153590689361002576),(1427,136905574195431),(1428,124524082223690521716064288),(1429,11585037195888675905567),(1430,1558296053571608607),(1431,4722803383716721328160),(1432,2271899778577775247328590166507564),(1433,27808024235001996764241945),(1434,15503868111),(1435,10671538315),(1436,38689094571355955815170065),(1437,4722848419712189718598),(1438,10551893412126692425745),(1439,16712106167),(1440,15101239453),(1441,1053956675907190982),(1442,10551803339583986515985),(1443,517250467720795867750913541548476402827330),(1444,1085496168627699916),(1445,990895283725639828),(1446,133606166667471),(1447,1843281),(1448,576519581544865806),(1449,38689611206324897330978845),(1450,576524530488164412),(1451,1121529914053157077),(1452,8117274542246028501131),(1453,990879339733221515),(1454,16308682899),(1455,134705812611266),(1456,837755303000883335),(1457,62266542682662579257655440),(1458,4722789871817119457309),(1459,75264524655623515829674192),(1460,38689795673765634426495005),(1461,14094360729),(1462,101167352135849),(1463,1228871),(1464,1540153),(1465,136901882732725),(1466,87421241925767),(1467,16712081577),(1468,10671472663),(1469,279807395206457740615961870370),(1470,1080965077316993168),(1471,1507389),(1472,13577312603838975057999),(1473,1228883),(1474,16711614581),(1475,16711065657),(1476,16712007863),(1477,190221014786077),(1478,113810125045905),(1479,8929260076152112210094),(1480,12617965721),(1481,66498742345067553988214924),(1482,680007),(1483,1558297154291318855),(1484,113810125013137),(1485,14094164121),(1486,8966153550553824026798),(1487,1666456664415027250),(1488,13288857753),(1489,1049439879589732502),(1490,127558852821199),(1491,127558852821161),(1492,1657391190909780009),(1493,101167352160422),(1494,14020070494803673833564),(1495,13577380165530571038800),(1496,16242081990),(1497,16242237641),(1498,851281496790737046),(1499,9150666051479267508390),(1500,614074480292085332888923668511),(1501,8486497686535857045698),(1502,1630361895557636173),(1503,15503868105),(1504,851281496925184153),(1505,15503376519),(1506,1089975025887764626),(1507,8855450582408893153424),(1508,8892357587952868163778),(1509,16242057417),(1510,1035941177416237139),(1511,8892384612849704247497),(1512,679959),(1513,136355684065397),(1514,4722911480553876996176),(1515,136901546647657),(1516,15503450247),(1517,12765570287955020832797),(1518,455617247536057157522909552654),(1519,10671570959),(1520,8560329705972183711912),(1521,8929264565456276480169),(1522,8929264565456209174663),(1523,499769),(1524,15503646855),(1525,1121529363693338845),(1526,9187568552323835527389),(1527,136905439977673),(1528,106691282672723124969152526),(1529,16711647385),(1530,16712007833),(1531,1121523313157791897),(1532,1121529363424747721),(1533,4722888963654916227154),(1534,1612416766616059942),(1535,13208990287230585585702),(1536,116009685147786),(1537,5719067175281458667542),(1538,13872528070710125199421),(1539,10671595667),(1540,1711434386572542012),(1541,6715331001493094449206),(1542,14020102016151365050397),(1543,13892763783),(1544,299615645683329272013247643682),(1545,10671472775),(1546,936862535503962251),(1547,14942159955973921529862),(1548,8412728729037172129949),(1549,819754099772031030),(1550,1666398390298886226),(1551,12215181455),(1552,932356186829086859),(1553,8486322025257252274310),(1554,102815008792718),(1555,8634008583232654786698),(1556,123709823770769),(1557,12617949337),(1558,12349513885),(1559,851280396406726710),(1560,63145469524913213398990408917239693392),(1561,10067501191),(1562,10671538311),(1563,851283146125410358),(1564,1414189110826229789),(1565,62871780391747587306209334),(1566,101716369547318),(1567,1288047087694594062),(1568,1288047087694618638),(1569,711654512695975969),(1570,34156102421708652494954522),(1571,936862535503716487),(1572,166037463359502),(1573,1896072624640639014),(1574,108864671637642),(1575,1121524962492252266),(1576,8523413689381267292294),(1577,559611466383555490753245397094),(1578,873796744135131270),(1579,7158124910807975280774),(1580,8634008580482332352650),(1581,8633913992245169840270),(1582,13892837511),(1583,14020102020550418202669),(1584,87421711663243),(1585,8523413684433464967302),(1586,599232499111764944048062873734),(1587,10403102867),(1588,2089335797133173826439968242941962),(1589,13651113095330943262802),(1590,15369437304),(1591,72543814313632103021019278),(1592,1878064824006098994),(1593,238047421874214),(1594,11437499272096421175334),(1595,15369625702),(1596,8929151952371149709393),(1597,15503843478),(1598,29922832695026112912244742),(1599,127558852665510),(1600,13060772240176380764199),(1601,1360130521329614865),(1602,599232499111764944048062873743),(1603,127008760782983),(1604,8929305058264664907793),(1605,113808983597131),(1606,8486511180284925698087),(1607,1121528813870399654),(1608,174241189120177733403786993010358222077983),(1609,68917073748277462763585693),(1610,8412728729037641891997),(1611,1040445877024710791),(1612,14020102020550821240892),(1613,711647911263723535),(1614,927828394320977935),(1615,13577380161131920351249),(1616,4722789847075960176654),(1617,38689094571364202219560982),(1618,4722830405312002252814),(1619,102815008792726),(1620,47524079486250547640262190856686264342),(1621,132501351890960),(1622,12987016787981905813536),(1623,163425616307353245215308726278),(1624,133052651946000),(1625,1089970077414260850),(1626,125356406595719),(1627,837768498281513018),(1628,56826413423925238221193362),(1629,133055739748507),(1630,810742502202261534),(1631,38689795673765634426150926),(1632,7158151948349799022735),(1633,127008760971335),(1634,1080977169931051089),(1635,8264857502583775559738),(1636,12282224782),(1637,9150287705671201398812),(1638,1008908581582118970),(1639,91819892392071),(1640,4888521274117426970726504964808728),(1641,282281160255261575416230772770),(1642,12322906978080524984390),(1643,8929264588547899883714),(1644,1013422628717961364),(1645,102266325909520),(1646,788217355763310608),(1647,824246152782233734),(1648,8412665669296540106899),(1649,824246152782291087),(1650,56524034291472454583992463),(1651,1089984367642452046),(1652,1089950282781990928),(1653,15101231260),(1654,6936818046562083356826),(1655,56826413423925238221193367),(1656,8486321992267675230262),(1657,6715263404610951700495),(1658,11745353863),(1659,12550865077),(1660,828755250437603476),(1661,102815008669835),(1662,8412557566959477219471),(1663,8855450578560132284560),(1664,14832705692),(1665,15101141148),(1666,1053929181807484958),(1667,819737604614045750),(1668,1044962120163614886),(1669,1062978720112394410),(1670,1657391190909968464),(1671,13577380165530571079783),(1672,1085466476847177758),(1673,16712097973),(1674,1896078671618916402),(1675,12765628835850359529498),(1676,16443515036),(1677,8929260076152112398536),(1678,896375582583995310105178890287),(1679,180358712537643519488567788312978854875343032775082015),(1680,136901480038566),(1681,1117024664621293736),(1682,5829855740962542395422),(1683,101167352037535),(1684,1080981022584717456),(1685,136901681406102),(1686,1103483076057931942),(1687,1049465171109068994),(1688,8929061902373466046630),(1689,941344690761965702),(1690,13490110601),(1691,101167352037529),(1692,101167352062105),(1693,851272699154243614),(1694,132503232036894),(1695,8892344068353730928655),(1696,1121498023584841758),(1697,129203220398110),(1698,4908912633630383511871285630451880),(1699,47524586546490638932275044444421750815),(1700,136901748301977),(1701,6789158515682003042448),(1702,132503366434870),(1703,8855364996965891448886),(1704,100067638911030),(1705,564568667813847574484354433192),(1706,828761847775830152),(1707,7600878300365559554063),(1708,41210976598732458075182406539967463455),(1709,716156463526002742),(1710,87421443252359),(1711,1582191371073917348503010435743750),(1712,128656552321179),(1713,13208386729564038815782),(1714,102265051635847),(1715,7600761199081552486428),(1716,851281496925184150),(1717,599232499111751435999570624679),(1718,1035941177415876742),(1719,101167351849095),(1720,100615985537171),(1721,564556274700693874521679208582),(1722,1711429987988897821),(1723,1121530463808970936),(1724,8265069165717538734161),(1725,96217938968721),(1726,7637740263321761865758),(1727,9187523484988258820246),(1728,828754701017391134),(1729,14020070494802264154141),(1730,9150675058121249792105),(1731,125356406595726),(1732,1035953270701809766),(1733,1116991675178483832),(1734,101717107925112),(1735,13087727775),(1736,16309338339),(1737,96217938968715),(1738,1630361895557521450),(1739,12617965749),(1740,101167352135833),(1742,9150675030637351862389),(1743,124806650757288),(1744,74962256293718160435437736),(1745,8412557571359201657000),(1747,8412526040113757872262),(1748,134706416476340),(1749,8929151952371149840465),(1750,1090003059340124272),(1751,136349911810141),(1752,133051376877661),(1753,2028392006581302911773276692037642),(1754,616568195199875894981846343880),(1755,113643749955257346237980728),(1757,129203219939358),(1760,842270998262947987),(1761,101167352135827),(1762,5829869268257387700254),(1763,16711606441),(1764,69823878640316744065187990),(1765,544998783139414076),(1766,136905372393641),(1767,133601266843678),(1768,86869069873182),(1769,123707407540377),(1770,11437499272096421175318),(1771,810742502202212376),(1772,1704031),(1773,1053941280395296874),(1774,4722789853672358797326),(1775,1026919682631098536),(1776,927840490828922958),(1777,8486430115490425069607),(1778,2176927490773082169358),(1779,75264524642109965081100456),(1780,4722848419710780170254),(1781,1008919573410086987),(1782,1026942224767189127),(1783,8929151935873978343439),(1784,8633913996085943459883),(1785,73148276912643758413807648),(1786,67706708771828323725033504),(1787,8264843986837359870045),(1788,1008905284121591904),(1789,702645114417979425),(1791,86871888060443),(1792,13825720415),(1793,837755296490446875),(1794,1008885483583037465),(1796,106389936675054052161749017),(1797,1035926881885814886),(1798,73148498426729669506482344),(1799,3947868969992529895441),(1800,101167352135839),(1801,576512432504389670),(1802,9150620988537844391975),(1803,3948040113376446373905),(1805,28455084126),(1806,87421510344839),(1807,10671571079),(1808,14905496164052754554914),(1809,8265069139324829949967),(1810,28412671558197507069829142),(1811,8634112112688173015079),(1812,91282533493058972573622286),(1813,13355951674954057474095),(1814,508965588073832465),(1815,86441664356070062073045009),(1816,4722911482203211546680),(1817,222109000056931),(1819,15052993577442286829634),(1820,1117024664487215270),(1821,123617129618052973334986786),(1822,8215316762598689769444536159371330),(1823,932347937874485393),(1824,87421711753363),(1825,1914089222441812010),(1826,12987016787982039646225),(1827,87421711687819),(1828,117570471175457090184601610),(1829,127008760971369),(1830,508965588342390826),(1831,15101190289),(1832,1026944423119003793),(1833,1396207703839662130),(1834,34458075608697675394416658),(1835,12147990681),(1836,24764096606),(1837,1026944424327266449),(1838,2028404386284037923464322595741730),(1839,13872496542763753201720),(1840,38689094571355955815202833),(1841,4722803383715915628573),(1842,11437526291494759424041),(1843,6288294709540321106910483858055195),(1844,871548477747684348347361648713),(1845,16711647413),(1846,1711438234930389052),(1847,549957784193497929607120731413282958934050),(1848,122406174417886809864421391),(1849,16712106137),(1850,11585037196439035723823),(1851,616567288431679170616388640935),(1852,10551893426971173191711),(1853,50184158065644464861326854018845368334),(1855,9187564044322940010664),(1856,1089956879851757596),(1857,932341341543014539),(1858,932341341542989959),(1859,1049431081818857606),(1860,38689795628729639024984081),(1861,122406174417886809864495119),(1862,131956428775520),(1863,136905372786872),(1864,86441664446142054620454934),(1865,68915413320611903885770907),(1866,7158165463545855164550),(1867,1080949679992332315),(1868,1053912687723536451),(1869,3947959033738672971790),(1870,4722789853672358797334),(1871,6604510890821396422682),(1872,927827290380263451),(1874,1693423836756484184),(1875,101167351930931),(1876,1932061834408599566),(1877,4722803383715714301978),(1879,102265185853575),(1880,837769589873172507),(1881,8117526745474831425676),(1882,8264983604474263158880),(1883,61147084254151043250624084243110068258),(1884,38689869402176441069002778),(1885,995412625906122888),(1886,1080992567254687822),(1887,8412526040113757782044),(1888,1080962878159519856),(1889,14942159969718018203654),(1890,1121529913448792245),(1891,127008760193063),(1892,125356406562984),(1893,6862891410292029530143),(1894,108203104088588605979025455),(1895,8634004026296579121167),(1896,837768498281324602),(1897,34156102363147012858421265),(1898,5801348558803643731001742266327072),(1899,5801279225698446278374502944858144),(1900,7626800101776696917023053826572344),(1901,7626800101776549144912080545464376),(1902,132506386333864),(1903,702640713216827423),(1905,6862837367096501084191),(1906,8855491099955487432747),(1907,554659402592731775373863772207),(1908,67705159069678050342584399),(1909,7600896314764337471503),(1910,594267439737247668644169891854),(1911,86441775194167088290963478),(1914,871582328962153342751822053400),(1915,8264843959342521901073),(1916,127006881423399),(1918,3579028670707516227601),(1919,9150418327107859185784),(1920,1116996073963004024),(1921,810740302105157656),(1922,702645111263338527),(1923,711654513232846881),(1924,9150512885652569923662),(1925,38689795628729638756933664),(1926,708157922834867700938507018256),(1927,9150422813660022513722),(1928,66800715464475091397607563),(1929,58491062362195244701993486051009331232),(1930,127558852329543),(1931,810742502202146832),(1932,54408008319310178454085665),(1933,6862837345655286128655),(1934,5030547658946294225975398674169888),(1935,1116978477548707933),(1937,7140022261010161706786314215211040),(1938,98967321976944),(1939,58491062446391488167112047417361137696),(1940,5030631855189759344536765025976352),(1942,711652313672720417),(1943,7600761203479598972961),(1945,8855139800492855271457),(1946,8929075414271926919334),(1947,940906974040069925068044091452),(1948,56826155056903920744022156),(1949,113261308289105),(1950,6789212565475876470904),(1951,8929075406574271570034),(1953,34231393810884068181906870472183898134),(1954,34156102444226650631823377),(1963,1080965076914143279),(1965,8523413691580491948183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574694,get4 s2574694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b7c508838f0729 0x1e466882c11a3e 0x1c8a668c91d17c6 0x1f7c306872389e6) (w 0x362a68fc7e10fba 0xe424bfce5712fe 0xe54148897f1782 0x362a4bfc0791a3e)) (q (w 0x395c2cb8d9d0e46 0x200c6e588008b2f 0xde41488597140e 0x347c4bf81dd072a) (w 0x1e428e84cd19a2 0x384a266c91d17c6 0x30b46eb459784ca 0x1e643df82b50e47))) (q (q (w 0x1f743ed8f451216 0x27fc1ca490b8f96 0x3adc2ee491d9406 0x27fe1658e6e92ff) (w 0x32aa3c0c5bf0f01 0x2f063e587db1c2e 0x2f0409984191b31 0x14aa5e0c0790c82)) (q (w 0x1a544dc8721168e 0x13cc0f18e2f0d2e 0x183426784d51956 0x1f343e587df0fc2) (w 0x352a655c5d50faa 0x395c6988cd18266 0x26f40998d469a3f 0x2f8c68f8c430f2a)))) (q (q (q (w 0x5a42554d478582 0x12ae44e87bd1006 0x1e42d18d471955 0x32ae5e084cd0646) (w 0x351e0f180891cf5 0x1a5c6cdc999141d 0x2f0465586469b4b 0xad44288dd69783)) (q (w 0x1cf65f1863b0e7a 0x98c072801f0d59 0x351c0e38a01053e 0xc4c0f1808908d6) (w 0x26f449587550ab2 0x7e35386c10f2a 0x1d0c4d284090f89 0x1ab42928f268d5b))) (q (q (w 0xbbc4bf84530a3e 0x7c3cc82b51bae 0x2fa449587210eaa 0x2f8c39e87e1099e) (w 0x1f343e184cd0c82 0x1e45e087dd0f96 0x362c2798dca803f 0xe5472b83791966)) (q (w 0x2f8c48e8d1f056a 0x12e408a44cd8c82 0x4cc6cc84c702ba 0x7e00f84cd022b) (w 0x1f743ed8f450f31 0x8c466844cd8f96 0x1ab62668133065e 0x7c35682bb1215))))) (q (q (q (q (w 0x1a9a39ec0791782 0x376c65b82650752 0x395c1ca83790576 0x1ab439e8115056a) (w 0x7e00f8bc100f2 0x1e640f189591c5d 0x34c2356c0790f96 0x291239eca030f1a)) (q (w 0x40c63248518af2 0x132c263832f006a 0x1904485c1331b32 0x1ab600f86ad052e) (w 0x1efc025895d1ddd 0x1f343e187d51e0a 0xad415d8722923b 0x2c5c6b58d308e47))) (q (q (w 0x190415d8e0c92b3 0x1ab6356801f052e 0x1f2c3ed8e170f31 0x1e439180790d5a) (w 0x24740b48da48e47 0x1f2c3ed87230f7e 0x32da391c6ad00f2 0xde430c838f14aa)) (q (w 0x343a30cc2c5072a 0x24763db87b90b7e 0xa5c58b82df0c31 0x16fc58c46199a72) (w 0x3b046ed88e112bb 0x2c5c16f8f3d018a 0x15e44a74a45852e 0x1ab400f86189633)))) (q (q (q (w 0x12c3fd46198e46 0x225442188ad11be 0x2dac300863a9783 0x7c14b8723162e) (w 0x229c02587f88c03 0x31465b8547107a 0x2c5c16f82b7058a 0x7c30c8c43052e)) (q (w 0x1ec449c87a68097 0x15e44288909120e 0x1d5439d804b15d2 0x18045dc892b0f22) (w 0xa5c58b82c51782 0x34e400f86191886 0xa44522404b8e46 0x12c15d82c1072a))) (q (q (w 0x5b2025c6ad003e 0x180648088fb1b5a 0x23dc479860d1931 0xa5c485461991ea) (w 0x12c391801f0d5b 0x1d842358a68803f 0xaec1d4881f0f3a 0xe541bc8d3b1a7a)) (q (w 0x1e43e082651cae 0x7c4068641103a 0x4cc2fe8d988097 0x37fc1af83fb1026) (w 0x14041bf8641103a 0x2074132804b0fc6 0x203403c87c10c82 0x7c6c045fd803e)))))) (q (q (q (q (q (w 0x208a391c5fd17c6 0x14041bf8bf71b96 0x17f441087230fc6 0x7c40680790f82) (w 0x20747538a548bfb 0x203403c87c10c82 0x203402587e306fe 0x395c69e404b803e)) (q (w 0x1e435687c08e47 0x7e00f85fd0096 0xd1c1a082b71bad 0x12e03c801f0692) (w 0x1f0432082b50999 0x12c1a383411bae 0x133603c801f0692 0x194c27f89ff16f5))) (q (q (w 0x24ac3bf860d1b96 0x38f22fecaf9144e 0x17f2356c20516f6 0x1ab41bd89730b7e) (w 0x1dfc31885790b0a 0x24ac26784d50eea 0x183402587dd1596 0x1f5419984cd0fbe)) (q (w 0xd2c3f087cd0f86 0xd1c1a08dd70506 0x1e400f83490f96 0x12e15d8ebe803f) (w 0x452266c34917ed 0xd2c57f45fd8692 0x2a0a3e6c01f0d5b 0x16fc3e88ef508ba)))) (q (q (q (w 0x19143ed83230fba 0x1f343df8501003e 0x190c1a584bf00f2 0x190c42a44bf803e) (w 0x1e414b87e1097e 0x368c6cc44bf803e 0xd2463682b7057a 0x21562df8b008f9b)) (q (w 0x1dfc57f8f1f020d 0x133448188ff1256 0x12fc1a486450f9a 0xa5c5ce4107803e) (w 0x7c25f8349020e 0x83c3c68d36899b 0xa5c501885315e6 0x13346ac801f0692))) (q (q (w 0x12fc1a4801f15fe 0x1ab43f04107820e 0x371c75f44bf9e0a 0x280c3c28385070e) (w 0x200a266c3491a92 0x12fc1a484cd15fe 0x7c03c810703ba 0x12fe0448bdc820f)) (q (w 0x13363ef8b7f1b95 0x1332356caff003d 0x1ab43df85010c86 0x13360838079003e) (w 0xf3c3e8845f0881 0x1c1c08b84cb077e 0x1e6404487951402 0xd1c6eb82b500f2))))) (q (q (q (q (w 0x1e3603c84cd0682 0x18c448c82b70fb9 0x1834565892b0eea 0x7c3c686430fbe) (w 0xd1c6eb8333020e 0x41e03c84cd0682 0x1ab41a083471e05 0x41c0f18f050f32)) (q (w 0x2bfc08a410780f2 0x7c08381158692 0x8c4129856e820f 0x1ab60998dc8899b) (w 0x23823c6c7f91d7d 0xe1c02547cd82da 0x2bfc3fc8395070a 0xadc40c86ac8097))) (q (q (w 0x59c5fd46ad8692 0x206c42989f5144a 0x208414b86450d5a 0x7c03c87c10c86) (w 0x3a2440f4167820e 0x310c3f1850102ce 0x1e43e0834915fe 0x59e083879d003e)) (q (w 0x1f040b3834902c9 0x7e03c801f020e 0x7c09f84190659 0x35bc0c9896c80f3) (w 0xbb470841078006 0x3a520b2cd71185a 0x3c720b3c3a10812 0x281c6fd813f18f6)))) (q (q (q (w 0x7c03c832302ca 0x4fc0e841658a3a 0x30b415e89588833 0x8f456381068d5b) (w 0xaf409f832f12b2 0x1e400f82970d5a 0x14046b3407982ca 0x5965668937020f)) (q (w 0x59478985011995 0x59649587211bf6 0x26fa266c6050999 0x92469346ad8302) (w 0xa5c03c801f16fa 0x9ee523827a80f3 0x16923fcc2bb0431 0x338c66445a58142))) (q (q (w 0x3ccc2c58f2e90a7 0x4d44294907959a 0x272203cc079003e 0x18c17389099ade) (w 0xb9e09681d103aa 0xeac5f180431369 0x3a5464282ed0606 0x18c09a832d1ade)) (q (w 0xb9c09681d103aa 0x18c09a89c885cf 0xb9c6ae81d103aa 0x7c14b8079025a) (w 0x7c6b88cde80f3 0xb9e0c08418825b 0x30d2176c38f1695 0xb9c096813b8276))))))) (q (q (q (q (q (q (w 0x29443f9412d803e 0x37d444e42e78ffa 0x30448f89c88757 0x18c5b0841980c6) (w 0xa5c09f81d103aa 0x3fa485c12d003e 0x64a48cc005047a 0x7440ea893980c6)) (q (w 0x242c4b6c919027e 0xd1c00f8297025a 0x66c482412d80f2 0x742485c89d1006) (w 0x35c409f8ae50302 0x74420c81d4936b 0x27fe5f289f5827e 0x4fc48c8c8503a9))) (q (q (w 0x291e6b88852948b 0x4b409f8a8110a5 0x234467412d803e 0x37bc3dd4a838f7a) (w 0xcc41b981d6958f 0x34a1b9c239190e 0x2ec6be40d3804a 0x2ba60e68dc495cb)) (q (w 0x388250cc12f1431 0xaec7924af383e2 0x2dae1da8bce9697 0x33525cec8e11b11) (w 0x144436a4bb98a2e 0x2f061a28d7e8dab 0x3892085c2130215 0xd546e94bcf8a36)))) (q (q (q (w 0x2bc62898af097d3 0x39fa520c6611481 0x198c68745998b32 0x31962888e4497ef) (w 0x214264cc6651cd1 0xed45fc48518cc6 0x32ae1838d6897f3 0x36ca358c1f30d61)) (q (w 0x15345984cd583e6 0x343e0fa8e5c9663 0x264a68fc1db1da5 0xdb46a245158a2a) (w 0x2a5e0fa8a969327 0x328a5aac66116a9 0x280c73b4ca38a36 0x146e28d8e609a4f))) (q (q (w 0x30c20a5c1df0295 0x19744bf4c318cca 0x1c60f2807092ff 0x2bc2574c0f915d1) (w 0x144c64c4af18cca 0x32663308e6c8a27 0x38ba68bc5171a2d 0x197c4554d378a32)) (q (w 0x14462888b549157 0x27221fbc51707ed 0x25940e883730316 0x117c21f4373827e) (w 0x32cc6ce87cc96ab 0x1f3616280c51bb6 0x752247c3b3091d 0x33964b281d119ca))))) (q (q (q (q (w 0x1806481860111e9 0x7c09f8ce50259 0x339627a879a825b 0x34e63d381eb0f95) (w 0x35160b18bdf12cd 0x28162278a0508a1 0x1ff26a3c28d04fd 0x29544e88d5982de)) (q (w 0x1c7434083669acf 0x32141a381349ad3 0x291609f81d5148a 0x75403181351211) (w 0x235a484c13f03a2 0xb043d74c858b7e 0x20326b7c0891ad7 0x20ea6bec6431872))) (q (q (w 0xd0467b4d7f9c8e 0xaf415b8df91b03 0x369653488969b13 0x372a6d9cbe316f9) (w 0x36f61bf8db989f6 0x1fb26dfc75b17ed 0x45c2c84dc589f6 0x374e03180c08b23)) (q (w 0x1eda171c2e31b81 0x1e6a6e0c7db03be 0x281c6e54def83be 0x31026fac8dd11b6) (w 0x20040448dfd83b6 0x1b5a703c8210f76 0x1c943e04e0d82f2 0x207c0ec87fe8e4b)))) (q (q (q (w 0xe1c1c28d8a9c23 0xe1c1c28cb29c2f 0x38861c68df89c33 0xad4712c38d1b15) (w 0x1c940ec8dee9c5f 0x26f40ed8adc9bdf 0x12cc3ca87f5022e 0x1ebc6fc888f071a)) (q (w 0xb0415e88151b12 0x2b761a483950522 0x3cf4003800d1269 0x18a41c28dc70432) (w 0x24d6148834b1406 0x34c400380111ae5 0x166431c4dc78722 0x16661a58301061e))) (q (q (w 0x18e60ea8dd303a1 0x8ac207839d0d5d 0x9945348e2b0b5e 0x160c30b822b8b7e) (w 0x24c475285850af2 0x24ac3ba8755045e 0x196c4d48af914a6 0x1abe2df8bf68c2f)) (q (w 0x25d44b9854919a5 0x1ada669c5bf1c56 0x5bc6224dd388c2 0x38f60b787fa9c6b) (w 0x361216ac00105a9 0x2dea722c22f1596 0x13ec7404e5d89b6 0x365a730c6570ca6)))))) (q (q (q (q (q (w 0x36842a88d9f1386 0x20524e1c2ab055a 0x310e62187af1dee 0x34ce29a8d3302c1) (w 0x32a535ce4514d5 0x2d1440f4da18566 0xfcc5028d789cd3 0x158c229846b077e)) (q (w 0x3892502c5790bbe 0x38961ca82ad0556 0xab4155838d1d81 0x257446b4e6d872a) (w 0x257646c88d511ba 0x39de3de84bf1045 0x2d2c40f84bf0f71 0x39ee5a785de897f))) (q (q (w 0x38443ee4e7d8af2 0x12fa73fce7d1c23 0xde430c8e7f1cfa 0x1dfc3aa8395070a) (w 0x76473b44bf9256 0x385c40188230576 0x24241ca84bf0fc2 0x14c225fc12d12ba)) (q (w 0x340c1048aaf1bda 0x744161818b042a 0x246409f8d8f10a6 0x23d4179884c8c33) (w 0x170c42588b50c02 0x18c476c86511156 0x381c141860d1b96 0x12d45898e4f0586)))) (q (q (q (w 0x340c67583af0946 0x14d4298845309da 0x1dd43bf8a27137a 0x18644958af90f2a) (w 0xd1c199812d12ba 0x233c05b82088c33 0x7540e88e2d0316 0x213645f8919027e)) (q (w 0x208c3ca80891d51 0x3c043de81e5109a 0x1f8447f88031b16 0xd1c1c986191206) (w 0x335225fc4bf0682 0x18c4121805705ee 0x15842d585ad0ca6 0x243c3a389b91242))) (q (q (w 0x176c3aa87570eb2 0x15e42df85390c1a 0x21bc433886d10d2 0x239230cc86b10c6) (w 0xef45e988e910aa 0x140c5e58bb1073e 0x2abc29a853109da 0x4b425f895d0e8f)) (q (w 0x1a9225fc35d0c32 0x1fd2011c5610046 0x2454718461983b2 0x236c46c88dd0c1a) (w 0x131c5e384a0909b 0x21340ea896519c6 0x12fa431c333027e 0x218a25fc6430c8a))))) (q (q (q (q (w 0x214c05d818302ca 0x24244b281d503a2 0x1e1a431c4bf027e 0x1abc76047879b7e) (w 0x219e1568b9d1bb6 0xaac495875519ee 0x77c08b8c0290d3 0x385c3de832d06ee)) (q (w 0x23c415682b11b46 0x14e42df85ad04b6 0x23e43f088ff1046 0xaac43489051206) (w 0x2be45298863097e 0x219e155886690c7 0x367431885791c15 0xefc4c348699d82))) (q (q (w 0x12fc155886890d7 0xd04199892b0eea 0x218c6c68863068e 0x4543228643097e) (w 0x34c41248958822b 0x3b0472c8866897f 0x191a431c2ab055a 0x39ec46b4867822a)) (q (w 0x1d542bc86af025a 0x2d1440e49159256 0xcb43ed8117027e 0xac416f8343123a) (w 0x32c357889710c6 0x24ac34f8755122a 0x245643381150d4e 0x994669837d0751)))) (q (q (q (w 0x4fc5a2881a9233 0x1ed419687d9022e 0x2e7415882df0686 0x210c2f489190196) (w 0x1d6c526877f0d3e 0x23cc70d86a71256 0x219c08a8915112a 0xea613283a8922b)) (q (w 0x4fc73449198196 0x1ee419687dd022e 0x218c15882df0686 0x2dfc1d4491d9132) (w 0x1a7c47d891d0196 0x45448a88990d4e 0x14d4642491590ce 0x15e45fb85df08a6))) (q (q (w 0x8aa48ec92b0eaa 0x334c26d84d30402 0x225447987d90c2e 0x294c48e884311be) (w 0x2be436087550efe 0x32c09686a71256 0x17a408a831310c6 0xd241a0833310ce)) (q (w 0xb143044201922a 0x224664881e8457 0xaac06589670102 0x1a9c36082b50f72) (w 0x80447d88991d82 0x45448a8341068e 0x200c6d78c0c8403 0x38941bc89188c2f)))))))) (q (q (q (q (q (q (q (w 0x218e44e86a7072a 0x28d4715855b1c25 0x362c15585db0196 0x185c4318341068e) (w 0x24ac3ad8a4d0efe 0x23fc2df889d1c36 0x332441146179206 0x23e2431c0810112)) (q (w 0x80608a82010c2e 0x1e9c23589ef18c9 0x15e403c80cb0562 0x342c152844c80f3) (w 0x252c09c81668c2f 0x223430b840314ce 0x224c2ef8c9f08a6 0x125419f8e5c8807))) (q (q (w 0x24845c58edb0eee 0x100c3aa87590e26 0x183441688890b7a 0xcfe44c88950af2) (w 0xbbc19f87870ca1 0x226415582ad196e 0x223c6e2860d112a 0xac40ec87a700f2)) (q (w 0xc046cc8b170f96 0x3cd414882490722 0x1fb44848395101a 0x80444d8899112a) (w 0x66c3fa4079822a 0x5345a2433f91b6 0x1efc3cd87e30c62 0x14d2201ca1b1d02)))) (q (q (q (w 0x33fc19f46178916 0x59c1058165080e 0x39842de85bb0742 0x2be4340877f13a6) (w 0xac415186a71256 0x36646e18b170466 0xa4412483910602 0x8041ca83791e6a)) (q (w 0x190403c81150a86 0x251c76d40798402 0x596199889b0c1a 0x23dc3fd837f1b95) (w 0x14c422984ed175e 0xccc096884d0a6a 0x1e40b28e1b0eb6 0xaac0654233822a))) (q (q (w 0x24ac3ba88690466 0x1e419983470682 0xdfc2768dca8467 0x24043ff833f8a62) (w 0x59453582331236 0x45403c83490666 0x596162883080f3 0x1e6100864100f1)) (q (w 0x13b402385311409 0x1ecc668875b1282 0x361c70d8dcb076a 0xa9c6598e0b0b36) (w 0x12fc15882ad0436 0xde479a838f071a 0x11e08a8079072a 0x375a119c2b5196d))))) (q (q (q (q (w 0x32c72284d90556 0xe7c1de4787825a 0x140c10a8bcb1762 0x2abc29a853110d2) (w 0x1e1c495884d0eea 0xd241a0833300f2 0x12fa023c047068e 0xe5473684bf871a)) (q (w 0x114c0a54787822a 0x207c46c80890a6a 0x29140968a6b0d4e 0xad43dc82ab0196) (w 0xd241a38ec10fba 0x11c3c383330682 0x804320811500f2 0x1a9c340890a808f))) (q (q (w 0x2be44e9892b0efe 0xe5203cc047022a 0x258a25fce25097e 0x2914411808903be) (w 0xad415587bd0196 0xd241a38d8b0fc2 0x1a7c03c84bf0682 0x11c08a889d0d4e)) (q (w 0x204a023c2010c82 0x1e640e879d1c5a 0x1b0414f821b176d 0x32742a286a7022b) (w 0x223c1bf8df48403 0x66c3f147878fea 0x11840a5484d901a 0x1b24565884d1e1a)))) (q (q (q (w 0x1dfc4e98e071366 0x24ac57c869f0d02 0x2f8a0a5cc9d0d4e 0x281c62246c9868e) (w 0x205446b8169109b 0x3bb2433c7f5111e 0x20743ce881308c2 0x5a41b34869993a)) (q (w 0x13ec71a491586fe 0x2466406881d0fc6 0x185a48ec12d1be9 0x15c41e58947955e) (w 0x15c65be823104a6 0xaec6ed8d9d0f01 0xa441bc891d0ae2 0x15144a48395070a))) (q (q (w 0x15c23c0c0470c8a 0xe541c288d91696 0x2524065812d0f02 0x1e0602386450a8a) (w 0x165e40685971039 0x1f2c77581d917b9 0x3b3c14f491d8fda 0x20021d4c6c10752)) (q (w 0x1a9a4aec7df03b2 0x25242cb891d0752 0x6da2cbc0cb0a8a 0x59e4a481671252) (w 0x6de4108db90fc5 0xa7c04d819b0fe5 0x1b04340877f13a6 0x2574353892b15f2)))))) (q (q (q (q (q (w 0x59c0db891d1e86 0x36646e181170b2e 0x86c11c83011956 0x36cc0658f350722) (w 0xe541bc82910f02 0x10620b3c0471212 0x7440ea88531786 0x207a11cc13f12ca)) (q (w 0x25dc245407980f2 0x45c20ccaaf0a6a 0x8022cbc8d914e2 0x8e40b380cb068e) (w 0x11c32285451292 0x14c427688548403 0x3b046ce8ddb1bf2 0x32c0968201056a))) (q (q (w 0x59c1a383410c8a 0x1e0604d86d68403 0x378465b837f02d2 0x214e15a878d1bb6) (w 0x24764e58a9f0901 0x7544fa8c6719c5 0x8045f2813f03a2 0xc9c2654929808e)) (q (w 0x6da4aec3cf0ae6 0x6de40687e306fe 0x6dc6f7814b0b2d 0x1e1c68185a112ba) (w 0x36f465b414b8666 0xad40dbc78d1966 0x24a40a583470682 0xd1c10080cb025a)))) (q (q (q (w 0x52e02381670692 0x23620b3c919103d 0x7645e7420190ce 0x2322433c7cb111a) (w 0x32a45e786971b36 0x1e043e8491982d2 0x5a448c81d90fb6 0x16fc3ff478190ce)) (q (w 0x1ff41d4874d05ce 0x393c0b387810fda 0xcb410d81170402 0xb7c1a18a7b1522) (w 0xe541bc82910722 0x32c09686411212 0xd0e0318b6085cf 0x18c1a189b11391))) (q (q (w 0xd0e09f81d103aa 0xf3c2b983270621 0x1d3649381668753 0x225c4468e2d0f4d) (w 0xcc43028bb68f03 0x3792302c74d022e 0xcf430287810436 0xcf664e81671bde)) (q (w 0x26e438284411e6d 0x59a302c6970d36 0x32c1a3834110a6 0x340c2d083a9067a) (w 0xd241a383430402 0x190c065812d05ce 0x11c0a581678c82 0x23620a5c0471386))))) (q (q (q (q (w 0x80646b88c11dd2 0x20dc3a98e2d0e5d 0x2d042508af7002a 0xb8c79c81870402) (w 0x2e441618293051a 0x32c09683470682 0x8061c48645072a 0x80415a87471bf1)) (q (w 0xd041a380cb025a 0xe242a28949072a 0x52c02386450c86 0x161433a8e6e8403) (w 0x18c4131825d06c6 0x4644b3829d038e 0x1dd45138333023a 0x2f7450086c10d3e))) (q (q (w 0x1834353892b15f2 0x238c47e87db05c7 0xb9e6f488471162 0x1e041738de91b81) (w 0x77c2cb42e7993a 0x32a19ec7dd0f72 0x252403c833d05ce 0x26d409685590a8a)) (q (w 0x36cc1a480cb0296 0x257203cc0470402 0x25242dc84491a46 0x2abc66b42e7879e) (w 0x204440a85979682 0x381417147479032 0x228c41c87d311b6 0xb8e065888f11a2)))) (q (q (q (w 0x2edc4f385510b2d 0x156417185979892 0x26d46d987470692 0xcf4065812d0d92) (w 0xd2409687470d7a 0x36cc03c82e7193a 0x8044da80cb0d92 0x32f203cc0470296)) (q (w 0x26da171cd3b1b2e 0x252446286a70136 0x3cd46cf8dc70436 0xad43648395071a) (w 0x39e40a481ca85cf 0x3784353809b0d3e 0x375c4a4893102f2 0xd246cf8cb71b3a))) (q (q (w 0xb8c17383330682 0x1b244da8079056a 0x804065814b008e 0x6045e189c880f3) (w 0xb9e09f8d7103a2 0x235a19ec869103d 0x2c8235ec88f1dce 0x13365be8231099a)) (q (w 0x168469183b10a81 0x22321d4c6410752 0x1d1e44b87a7197e 0xde41c78e0d1bb5) (w 0x33645df83bc8e9b 0x2edc4f381130c06 0x295a089c3270272 0x44c4e584cb155e))))))) (q (q (q (q (q (q (w 0x1d3416182151682 0xd241a086bd0e8e 0xd1c1d4833d193a 0x1904173812d099a) (w 0x383a089c0cb008e 0x23ec3ee87b903be 0xea419e81131132 0x32c2668349068e)) (q (w 0x44e02382e70c82 0xe346b980c50655 0xc441ca81410272 0xaec2ac8c770752) (w 0x26c3a64311856a 0xe541c68cb71bc2 0xfec3a44327856a 0x376c6f085bf0136))) (q (q (w 0xc9c1a08cb71d82 0xaec15a82e30622 0x1e432082e70226 0x52c02382010196) (w 0x1e44e1804680f3 0x29a408a876080f3 0x1ef42b88461068e 0x26c481864511fe)) (q (w 0x385a089c8cf10de 0x208c0898f010576 0x19142a289490472 0x26a42cb890a8227) (w 0x1a6c4cc89d31372 0x5e40ef81c70d2e 0x218c3f089ff1046 0x1b246d987bd0692)))) (q (q (q (w 0x4b446e8113113a 0x45603c804710de 0x1f820a5c3931211 0x26c6ee81d90bfa) (w 0x22744018e4f119e 0x2374780814b1046 0x3c047178079025a 0x11c08986c9022a)) (q (w 0x1e4437812d11ba 0xfd44d288ce8227 0x1adc3a48dd308a6 0x44a08ac5bf10c6) (w 0xaec717804702ce 0x227408a87bd1e02 0x44c320864311fe 0x1e4481804710de))) (q (q (w 0x1f32023c0471386 0x1e61ca8b17070a 0x2fec4c0898d1799 0x32cc6ce8e0b0a72) (w 0x1e41a082191bb6 0x4b46c48af9144e 0x191415e82b71b42 0x35bc0e34079808e)) (q (w 0x44e447816903b2 0x37e408ac3411859 0x1f4c08987f5056e 0x20543ca8add137a) (w 0x44e02382bd025a 0x20343f1833f1041 0xe544c98b168297 0xaf415b81b70682))))) (q (q (q (q (w 0x25620b3c079008e 0x2e3a0e3c395071a 0x26342988b130a06 0x32c52281131302) (w 0x1e40e383410432 0x11c15e8167056e 0x385c6cb8d8a80f3 0x12fa089c2bd056e)) (q (w 0x1a0448582b71dfe 0x1e54353877f0e36 0x1e415e81131256 0x275464e4079808e) (w 0xcaa0b3c0811a7e 0x2f7440c8da31892 0x71e35386c1056e 0xfd4100c3cf1511))) (q (q (w 0x32c09687868473 0xc4627d8d8285cf 0xc9e322854506e5 0xc9e19382c113fd) (w 0xd0465e8c410f19 0x71e3ca81c7137a 0x71c19ec2c102cd 0x36242fe8dd703b2)) (q (w 0x36043c68cbd025a 0x6da0e3c2bd056e 0x37bc5ee8341056e 0x52c2fe82bd02ce) (w 0x71c17382c1038e 0x52e0238079064e 0x1dd410d8e4b0c61 0xccc49586c1053e)))) (q (q (q (w 0xb041ca86a702ce 0x36041c485451b3a 0x4b415e86451b12 0x3a7a0dbc047056e) (w 0x71e1ca832d06f2 0xd2456581491bad 0x72c08b81c70666 0x5e43ca89bd12c6)) (q (w 0xadc08a8cb705c6 0x4546598df9067a 0x4b40a582b7036e 0x11c03c8327057a) (w 0xc4c16084aa8297 0x237429884ed0226 0x362a089c047025a 0x208c08982b7022a))) (q (q (w 0xaf419380cb0296 0x219203cc04700f2 0x20741bf82651bfe 0x3102089c80d0fc6) (w 0x52e3f687a70112 0x2240e18a0f0f35 0x3b54088814b12c6 0x1e5435389bd0d02)) (q (w 0x17f416081131bde 0x190415e896d0196 0x44e03c80470c86 0x6de353813f039d) (w 0x11c4b38d3f0a69 0x376c0db86a70d82 0xadc08a8cb71bf2 0x32c09682bd0226)))))) (q (q (q (q (q (w 0x11c03c86410c86 0xfec1008ed68227 0x1b6c1af89bd07ea 0xdfc6be8dff09f6) (w 0x20343f1881d04ca 0x13a411c888c836f 0x5ac34b89d3154a 0x37143f688970296)) (q (w 0x172c37686c4838f 0x97420e82fd05ae 0x67c03986570caa 0x245427d83690342) (w 0x259c3fe87db06fe 0x26644dc89a902f2 0x258c34b869b0d22 0x26a44b34073838e))) (q (q (w 0x367c643419f8d36 0x5fc03182b71392 0x7440ea83410686 0x68615e813f1212) (w 0xb043d78c431a6d 0x235c61c86db137a 0x4b444788150fea 0x7940db41c78196)) (q (w 0x73e3f187c10f3a 0x59c0e78def00e5 0xc4c0e385fd0582 0x32c32085e90baa) (w 0x14f4327874a80e7 0xb5c36286eb0e92 0x2cac1b480e705e6 0x110a0b3c17904ca)))) (q (q (q (w 0x26a438282a11d8e 0x37841fd81670db2 0x67c0e5811718f6 0x37e4132833d02f2) (w 0x32dc1718d9f1bb6 0x68403982b7022a 0x190c15e80cb025a 0x17a432081130ab2)) (q (w 0xacc023831300f2 0x2db458b4047808e 0x1f8c0f2879c80e7 0x345a03ccdef0e4a) (w 0x5bc27a8cad132a 0x4b60a5880c8227 0x3fa0a5c4531151 0x113207fc135151a))) (q (q (w 0x10240598d0b1412 0x22c45bd413584f2 0xbdc5bd4167908e 0x686723872e833f) (w 0x1cc20e3ca8718ad 0x3720e7c1890306 0x2e0c27340418082 0x269c08b87950e36)) (q (w 0x8063f38bb881bb 0x8e60c4818b0e9d 0x35b2171ce470e9d 0x17da173c4a10766) (w 0x296217ec1f503ee 0xb9c263432780da 0x7d4583882c85cf 0x108c53b433d83e6))))) (q (q (q (q (w 0x2d0c22483b10772 0xd0e1fa8b0a867f 0x1e9a1a3c3db0ac5 0x345c409437388be) (w 0x14e46ca43a9903a 0x132c24d83cc883b 0x206a1e6c0091612 0x50460744238a32)) (q (w 0x146440c41419c02 0x12fe28b88c68957 0x232a09dc13b0281 0x2ec0e341418a2e) (w 0x133628c86fa838f 0x20222b8c519103d 0x64422445978a32 0x17f6033844e8b97))) (q (q (w 0x178c24d84c10b95 0x130400785fd0b97 0x3c2f1849b0322 0x188616f86208c9f) (w 0x268232bc61d0cf9 0x140c25d8609064a 0x37640c886210a62 0x190c320877b0c9e)) (q (w 0x3804266800f0956 0x4ec2f18139027e 0x193e24d84c68c43 0x101460a46918322) (w 0x126c30383bd0ef2 0x26c426684c71396 0x272c09d84ab0d22 0x1af62f1862114ca)))) (q (q (q (w 0x1af44d88abd1391 0x1de235ec6210276 0x127c4e486071b26 0x188435e8e01098e) (w 0x338426346218276 0x31aa35eca650026 0x243c3b18b1b172a 0x2072362c5390efe)) (q (w 0x1b145d646c98a32 0x14c42f146c58c1a 0x1bb628c88208dd7 0x1c961cf83a10891) (w 0x1d1e311834b0e79 0x1d2600780130999 0x4b4604837f0805 0x1d6434f89b91242))) (q (q (w 0x165c2ef87610eae 0x4cc2668079026a 0x12d428184c70272 0x3764229847b0322) (w 0x13b436286c90c8a 0x108c32c85790dd6 0x380437684ab0ae2 0x4ec3a485e30c42)) (q (w 0x19f43a3830a825b 0x12ac3108e010ea2 0x2e22201c12d13d6 0x14e42df87370aee) (w 0xefc20186450d92 0x12dc29784c308a6 0x27ac33e830b0976 0x12ac3768751025a))))))))) (q (q (q (q (q (q (q (q (w 0x19642118e010ae2 0x122a096c6210bc6 0x2ec07f440397f2 0x4ec4e4813b03aa) (w 0x4fc55e812d027e 0x29fc17340ff825a 0x4b407f813f098e 0x209207fc13b0c42)) (q (w 0x201a096c7a30aa6 0x10b4266cb490aa6 0x10b619f83c914ee 0x188607f89810bc5) (w 0x1cde2a985550bcd 0x22323a3c6211c01 0x13ec606474b8a2e 0x132a3a6c7f3111a))) (q (q (w 0x120c1eb8747027e 0x178c07f86211bb2 0x2c43c540ff8276 0x31340ff8a3287af) (w 0x19c310c3cf0e86 0x1d1e28b885e80cf 0x1d323abc5170f59 0xa3413d474d9d7a)) (q (w 0x4040318aa084f7 0x1d660e881d5051b 0x38023b1c5170fe5 0x1de66ec85e308f2) (w 0x2cd44a48f5b0c75 0xa7c77c85de8f03 0x1dac3b486c10eb6 0x376422980ff0cb2)))) (q (q (q (w 0x183459f89ea8ed3 0x2042cb87690be2 0x15142dc89451842 0x132c24987810a6e) (w 0x1bb459a84770c42 0x4ec1e785710e92 0x11de70080ff0ef2 0x31dc3a48b4d0321)) (q (w 0x380407f85590276 0x11de23b85e31bb2 0x131c23b813b0eb1 0x4fc63d8477027e) (w 0x375207fc47701fe 0x202a09dc1170666 0x203223bc0ff0a32 0x243a445198a32))) (q (q (w 0x4c0a189ca8b2f 0x15e459245b98012 0x23c45e988e111ca 0x10842a0474991d2) (w 0x11e42168421934a 0x12ac70086eb0bc6 0x25243628422885b 0x1b242a2842d0ae2)) (q (w 0x380437689eb09da 0x2fa4699442d8dd6 0x178c199833b0cd6 0x37522a0c4770dd6) (w 0x14642a08631125a 0x45c21186450af2 0x12d425e84c7166a 0x11b423d81911bda))))) (q (q (q (q (w 0x10b43bc85711bb2 0x178c32c87510c1a 0x11dc2558e010dd6 0x10b637689eb0b2e) (w 0xb143b085411571 0x1dec2bc86090bb2 0x45c59a85bf0846 0x15c424d84bd0976)) (q (w 0x11cc0c886911bda 0x114c236847908f6 0x178c32c86c91bb2 0x11dc2558e010dd6) (w 0x108e21689eb0b2e 0x108e21186410859 0x19f2216cdb50cf9 0x11de25a84bb166a))) (q (q (w 0x11e428cc4730322 0x12ac2cb84231bb2 0x108e2f186eb1c02 0x240c255c08d1ba5) (w 0x23fc3de886f113a 0x4c5504541919e 0x59a2b8c009001e 0x4f45ba41678b7e)) (q (w 0x1b1628b8ebc8b2f 0x1b2632c8e99113d 0x35ea376c5171191 0x4dc5ae4759825e) (w 0x1af23b5c4230ed3 0x28fa35ec423026e 0x81c5db47798256 0x145c466478183f2)))) (q (q (q (w 0x108c09e83cc8a2f 0xe521e6c3b50762 0x18223c1c78312e2 0x187424d863b12f6) (w 0x1e1e62e84228c3b 0x22043f58a0f10e1 0x379c2c68ba68f17 0x15ac11589cc8f37)) (q (w 0x1d2c154837f0436 0x58c0c580690c8e 0x3fc55586ab015e 0x2c4c25d8c190ec6) (w 0x4dc55081170986 0x15c41de84b5098e 0x2a3c2f18ded0846 0x1c2115cdd9084e))) (q (q (w 0x1b6c04686931186 0x5bc1bf8a0f0dae 0x24440f88223043a 0x9943b180ff1556) (w 0xcec27686c90dda 0x1d5c54e80ff1556 0x2ab46ec85e3090e 0xaf42f28be08ad7)) (q (w 0x15ac3a586430a8a 0x2e6c08b8b131832 0xef425a84c701fe 0x2a3c2f184230ae2) (w 0x8ac3a38dd9084e 0x62c622874a8ad7 0x122c0a08aa902c6 0x1d8c27686ed0ad6)))))) (q (q (q (q (q (w 0x131c09b8aa11832 0x108c2b883bd096a 0x109c54785e31bda 0x15ae11587471bb2) (w 0x99425f8a5b1221 0x178c24181410cf6 0xcec6ec8977022e 0x340a241c0ff1556)) (q (w 0x120c3a380af18c2 0x2e843a58aa1155a 0xf9c1e686430ed6 0x1bb4211856b1796) (w 0xf3654e8dd90bc6 0x1a0461c8cfb0e95 0x1b1405085d90ec2 0x15dc550848b0282))) (q (q (w 0x18dc3a38137164e 0x12ec11584c71626 0xef46f68763096a 0x114c21186591832) (w 0x178c2b88a8f0dda 0x5061e68dd9084e 0xf9c31b85fb0985 0x5045e5822b87da)) (q (w 0x5063758dd9079a 0xa321e6c75b14d1 0x2e6c38881d11866 0x4f4550428d825e) (w 0x2c4a241c423026e 0x172a25fcb570936 0x188463b8abd07f2 0x11cc2118559166a)))) (q (q (q (w 0x37642f187871516 0x12d425d86088ad7 0x143c35689ac8b97 0x1dec3218a950b96) (w 0x108c07f876b0ad6 0x1e1c545847308da 0x15ae0a08dd90bc6 0xe54105820706b5)) (q (w 0x191c1b8818b0bb3 0x12d4261844703a6 0x25243a481910d7a 0x3fc0a2856b0a8a) (w 0x11e423684530846 0x178c3c384ed1516 0x7521b8c1411bb2 0x15ae09784cb088e))) (q (q (w 0x376421183710cd6 0x14c21b8c6eb0282 0x1dc423b46599832 0x1dc40c886eb08ef) (w 0x376423c84731516 0x5062f183710282 0x30d21b8c2751845 0xf9c261467b827a)) (q (w 0x23a445b83bc8d8b 0x1bb604086b68d93 0x293a3a3c6410281 0x1b4c3408dd50b22) (w 0xdfc28b8c090f12 0x13b421187630e8e 0x2f2a2c8c0ff1556 0xcec2c88c190e8e))))) (q (q (q (q (w 0x15c45558a9d0e96 0x37642f180ff151e 0x58c1b345918cd6 0x28436681d31332) (w 0x45c241848b063a 0xdfc58984c7164e 0xef44ee8763096a 0x2f2c1678b5f1832)) (q (w 0x1d2c3a3851717d6 0x3fc54785711556 0x376421385e30846 0x50432286eb0b22) (w 0x1a45048d0a81ff 0x111c22281d30326 0x1af425a8b350986 0x50421181911832))) (q (q (w 0x2a2c239847908da 0x11166ec85e301fe 0x75463080f91359 0x33ac5d8844703a6) (w 0x108c3c384450776 0x37642f1847308da 0x14c407f8a8b0e8e 0x2dc0eb40ff8bc6)) (q (w 0x19140a04445827a 0xa3421140ff81fe 0x15ac6ec414181fe 0x3fe0a0842301fe) (w 0x33ac0c9813713f9 0xa3601789ac8283 0x1c4409f813d0bb1 0xa34265442383aa)))) (q (q (q (w 0x69c2118ae912ee 0x6ec0a0850302fe 0x3fc49541a7884e 0x23fc54186d6851b) (w 0x22c44718d0e8847 0x359c4c88265063e 0x111e07f879110ca 0x22043d2808d0dad)) (q (w 0x1974223448390ee 0x139a28bc4230906 0x88c1cc86770e1e 0x274c166831f09d2) (w 0x1e4457c86cf1322 0x1e2a19ec0ff067a 0x13b457c833d1332 0xdfc401433d81fe))) (q (q (w 0x121c28b833d0cba 0x8061008d16867b 0x32a28bc88d112e 0x1240b182b3067a) (w 0x1f6a2b5c0ff0302 0x197419d886504ca 0xde406584230906 0x15ac19983950566)) (q (w 0x15ae07f8163090e 0x23fc4818c451005 0x1fac62288828ae3 0x1fbc54b45919102) (w 0x8741bf837d0fee 0x264422386cf063e 0x1efa223c0ff0f22 0xcec3ed87dd188a))))))) (q (q (q (q (q (q (w 0x1d342208099088e 0xa3432d877f0e0a 0x32c2b885910cba 0x145c2b5848b0562) (w 0x45c09f84c3077e 0x75438884a3096a 0x6040318d0119d6 0x17a427681a70092)) (q (w 0x114c0b186430c82 0x69e07f8535084e 0x130c2b3813f0c39 0x195c31b800b098e) (w 0x34640a084b5097e 0x1dc41158c19077a 0x190c29a8427034e 0x31540ff85ca8283))) (q (q (w 0x33ac09b813d034f 0x1d3a223c14103a2 0x3b04115871f1632 0x1d4c4d6847f15aa) (w 0x81c0fc820b0412 0x114c09b813d0ee6 0x140c282853503a2 0x3fc0a08641088e)) (q (w 0x15ae4228d16888f 0x1c2436089671ab1 0x15c607f8ea10882 0x108c36b833b0fb5) (w 0xccc1ca83790906 0xcf62298571067a 0x2274220865d1315 0x130c1df833d111a)))) (q (q (q (w 0x128c25a8833097e 0x45c09f812f0102 0x33ac35584530916 0x14d455781d103a6) (w 0x190c32085e91a02 0x5042238aa90092 0x9944c7433d81fe 0x2314472889307f6)) (q (w 0x108e07f845308fe 0xa747148da51dc9 0x197432d875b1352 0x8ac07f80cb0a82) (w 0xf9c26186030ada 0x32c211848b07da 0x1aac0408453027e 0x3184282853503a2))) (q (q (w 0x111c554833d0a06 0x3fc32186410282 0xbc01584ca8283 0x16fc32f8b52867b) (w 0x1fcc68b87fc8847 0x26644e9836906fe 0x111e0bc8ad90d2e 0x20743f18423103d)) (q (w 0x2112211c0ff1026 0x1df419844838cba 0xcc626384cb0c0e 0x240a241c4831a2d) (w 0x23222a0c65d0cbe 0x1a6c13287050882 0x34fc0db8111088e 0x121c22986430c82))))) (q (q (q (q (w 0x13b40dbcda101fe 0x340426381171626 0x33ac25a84c3077e 0x111e07f81410a6a) (w 0x172c699834f1db9 0x1e40948a9517d2 0x12f40a08643088e 0x131c55783bb1bda)) (q (w 0x340429a8487096a 0xac4065444799d6 0x11042ecc09b0ae3 0x197c46545e381fe) (w 0x178c32bc74d0c0f 0x1a5c34d89b90e0a 0x1ff22f1c42315b2 0x19ae07f87f31676))) (q (q (w 0x38443ed8b690fa1 0x1a6e07f842303b2 0x3fc2a0878f0cad 0x176607f85d88caf) (w 0x195c2ec86050395 0x45c2a0866b06fe 0x5e42768643077e 0x176607f86410846)) (q (w 0x159c30e80fb0b95 0x131c26186430c6e 0x17642454605896a 0x114c5578141088e) (w 0x181426184c70a6a 0x346468084b51626 0x5ac28b444799d6 0x6dc28bc80d0fda)))) (q (q (q (w 0x3fc320864308a6 0x1ff20dbc48700f2 0x5e434d87f30402 0x178c70884230cbe) (w 0x111c09981b70916 0x131c1df81170a2e 0x114c25a8b130986 0x340429a8aaf19d6)) (q (w 0x504321864109da 0x23c40bc84828267 0x231440c877111ca 0x1904276853508fe) (w 0x3fc0a081330a06 0x8064c68c18836f 0x2072211c0ff1d39 0x139a223c8131092))) (q (q (w 0x111c241c0ff02f2 0x150424987950e36 0x19041f3822b0986 0x5e42b5422b81fe) (w 0x231440c88e50cbe 0x14d41158c190d92 0x1414281864109da 0x3fc0db81410266)) (q (w 0x6de44982008283 0xf9c26184931091 0x6dc44c865f0a6a 0x224c44688971832) (w 0x190c32084ed0282 0x1c5424141338266 0x4fc198414195b2 0x6044248752836f)))))) (q (q (q (q (q (w 0x744249849f067a 0x19040978b9b03aa 0x3c240f58acc8457 0x3fc46087ad0fa2) (w 0x172c3c186088663 0x34bc2b38137152a 0x6dc32184c3098e 0x117c0f58b2e836f)) (q (w 0x3fc46b87b70fb6 0x3782198c3311092 0x124c1988e570456 0x190427689db036e) (w 0x21220dbc1330a16 0x313c6f08df90cc2 0x124c2fd863b06a2 0xaf40db8b671a5e))) (q (q (w 0x2b6c09984ed056e 0x6de16086410e6e 0x391c2638137034d 0x109c283848f096a) (w 0x4cc285867b036e 0x1c4c5cb8bb8834f 0x6de07f83fb139e 0x205206ec17901b9)) (q (w 0x235c3e98deb1666 0x3fc3ca422b90f2 0x3fc78e822a8663 0x376c132895a8457) (w 0x8aa247c2bd1a7a 0x395c1ca835113b6 0x327415b848f071a 0x2052115c2b313c2)))) (q (q (q (w 0x127e79687d31c0a 0x34f4282ca111bf1 0x145e15e849f1cae 0x145c24781150455) (w 0xadc15989e1193a 0x4cc0d3850b09da 0x2ca20d3c2c10c82 0x32a115c0ff036e)) (q (w 0x1aac6308cc50dda 0x232c41b81811c8e 0x123e07f88c11192 0x1ebc06580811ba5) (w 0x60472386ab18c2 0x3fc46c88d71076 0x11740d08cc48bb3 0x17643308b2f0343))) (q (q (w 0x19043b4867b091e 0x124c24145e381fe 0x45c39084c70e26 0x3fc33080e10a56) (w 0x18161c68e6a8bf7 0x2304409866101b9 0x39e42b840dd81fe 0x2b2434f87af0c3b)) (q (w 0x205459681790e3a 0x3fc46c88d71bd6 0x1c7434f861c8caf 0x1174662881f165a) (w 0x3fc276822b07f6 0x11742fd461d8cc2 0x195c30e881d11f6 0x190427685e301ba))))) (q (q (q (q (w 0x19ec24740dd8a16 0x27a2247c6410ed2 0x37842f1c03f06aa 0x1f443d68e57056a) (w 0x123c40981e103c6 0x7ac3ee448f9182 0x391c0e887b9025e 0x17722fdc72f0302)) (q (w 0x6dc30ec5bf0eaa 0x4bc0f587da836f 0x60472381d10f6e 0x6842fd81b70ea6) (w 0x1da433d85d90cc2 0x15c46bc41a18c82 0x1c4c526861d14a2 0x197c2df8b2d0e32))) (q (q (w 0x236446b8deb102a 0x2c7c40f457181fe 0x11740db45d981fe 0x19841fd85d9036f) (w 0xad42f18dda8bb3 0x78c3ed87b71cae 0x15c42ec881d03c2 0x13b406e848f0342)) (q (w 0x4cc0d3850b0c82 0x395c15e8cb681bb 0x117c1158d39056e 0x142c27682c10f4e) (w 0x19843208897111a 0x190c06e8133111e 0x6840db88988343 0x223c44688970cc2)))) (q (q (q (w 0x1904276813301ba 0x3fc42240dd8c86 0x5bc1bf835e8267 0x69e1fd81a181fe) (w 0x6de16082b70a2d 0x11a115c3cd0e4d 0x2a2c06e404781fe 0xd7e13281a681bb)) (q (w 0xec61d883b30a0d 0x117c0468bf10a55 0x89465043cd81fe 0x15ac46b448f81fe) (w 0xb043d245179182 0x145e07f85168ad7 0xaf415b86051bf1 0x121624285348ae3))) (q (q (w 0x345a2ecc7710cf9 0x207a2f1ca631336 0xd5c34145fb9a0a 0x19ae07f8b2e8caf) (w 0x5234dcc8511b1 0xad470546bd811a 0xe52364c6050576 0xfec56b46cd85fe)) (q (w 0x1bb673c88148dd7 0x1544108855317c1 0x1c4e0848a608e1f 0x1c76409845d103d) (w 0x52393c0810e21 0xb0424f474783b6 0xc9619283948e93 0x1d2e3f98b8b1025)))))))) (q (q (q (q (q (q (w 0x1d363da82250f49 0x1d5e07f845f125d 0x9fa3b0c4cf1345 0x66203ec07700fa) (w 0x3fc26384cb0926 0x1d8e3b882008333 0x15d23b5c1830cdd 0x20da3b9c3d5046e)) (q (w 0x1d5a3bec187030a 0x9d40fd475783c6 0x23d411288828f07 0x1e263308e8c8f0f) (w 0x3ca23c5c0ff0f21 0x2a44551478f81fe 0x1e5607f8ace8f23 0x1d5a3d1c3fb1039))) (q (q (w 0x2eec68d475787f6 0x233a3e6c0dd1626 0x28f4418480799ce 0x2ecc60c48098622) (w 0x71607f81c49067 0x14b20e4c0ff0391 0x3fc294452d81fe 0x72e07f81ca8a53)) (q (w 0x13a2422c0ff12bd 0x3fc27344e981fe 0x139607f84e489cf 0x149a295c0ff0a55) (w 0x3fc275452781fe 0x10fe07f843e89d7 0x10f2220c0ff0881 0x3fc221443d81fe)))) (q (q (q (w 0x214e07f8a008887 0x2b3242fc0ff13f5 0x3fc286486381fe 0x219e07f8aca8a1b) (w 0x1b3a31ac0ff0c69 0x3fc49846cf81fe 0x1a9e07f86a690d3 0x196a437c0ff15f1)) (q (w 0x3fc1e3465b81fe 0x228e07f8b06878f 0x66a454c0ff134d 0x3fc065419b81fe) (w 0x242e07f89368197 0x2f6a487c0ff16c9 0x3fc4a7491181fe 0x246607f8942922b))) (q (q (w 0x2c52493c0ff17f5 0x3fc2e6492981fe 0x24ae07f898e8b9b 0x372a496c0ff1601) (w 0x3fc4e8492f81fe 0x24de07f8e089263 0x39324a1c0ff1c59 0x3fc2d4494f81fe)) (q (w 0x256607f8a548b53 0x3242455c0ff1155 0x3fc618495b81fe 0x257e07f8e6292bb) (w 0x32924b1c0ff1c25 0x3fc755496d81fe 0x219607f886492f7 0x3c9a4c3c0ff1671))))) (q (q (q (q (w 0x3fc42e498b81fe 0x263e07f8eb890bb 0xe2a00fc0ff003d 0x3fc42a438b81fe) (w 0x264e07f8ddc90ab 0x4424cdc0ff16a9 0x3fc791411181fe 0x26b607f8da0934f)) (q (w 0x2bea117c0ff045d 0x3fc48349b181fe 0x26ce07f8f0a920f 0x3a424dac0ff17a9) (w 0x3aa419840ff81fe 0x2fbc5f687cc936f 0x260445d88ed0a5e 0x27261a88b229387))) (q (q (w 0x2ddc4e482b71965 0x270c45d88ed08fe 0x1cfe588873e9387 0x6824e6c2df1e79) (w 0x2a2c5e441a189f6 0x297c25f49d18ee2 0x270c4e883b3075e 0x1c63498070897f)) (q (w 0x270c25f898101b9 0x71456c8e02897f 0x270e32f8ec08d27 0x7224e8c35706a2) (w 0x2240e449dd8116 0x279e19e862093c3 0x4bc38880d102bd 0x21ac22040d186b2)))) (q (q (q (w 0x27ae03b81b090d7 0x27be45d88ed1065 0x27d626884d70de1 0x1caa4fdc3bf0881) (w 0x31840ea813d026e 0x1264385876c93fb 0x27ec2b9461b8c36 0xd14696863a8e17)) (q (w 0x1db625289a2868b 0x1d54295841b0bb9 0x11024ffc4630e42 0x13c42954a018136) (w 0x3b43734a0588aa 0x5fc3954a0f894e 0x1d7e3af8d5d03a2 0x29605280a10e55))) (q (q (w 0x1f7a50dc59311ed 0x1eec0f58a3d825e 0x49c3954a459c8e 0xaec65941278256) (w 0x29561c7838d14a3 0x7ac3dd80a513f9 0x4dc52281270fbe 0x20040f38a3c948b)) (q (w 0x9944b14a3d948a 0x1c3424c83a70dfa 0x89419082cd0002 0x254466894511ee) (w 0x1b4c0e584e90136 0xcc435389bd0e36 0x22e400f88850f2a 0x58c4108117109e)))))) (q (q (q (q (q (w 0xad4528401f8cce 0x6e2522c10d074f 0x32cc00f838d09da 0xad416082bb1202) (w 0x32c443687df148a 0x18c0c3806b1136 0x7e3dd804900ee 0x584024c34f1965)) (q (w 0x295e52282b50576 0x295a024c3550091 0x3e400f872b004e 0x7e40087bb0fbe) (w 0x1dc09881290e55 0x29540d74a579002 0x7c4008a57148a 0x78c0ee87df0f76))) (q (q (w 0x7e51e882103c2 0x3cfa51ec10d14a1 0x29140ac81af007e 0x562522c2b50092) (w 0x1245228a3d01ae 0x7743dd8801056a 0x7c0e8882103c6 0xfc72b8cb281af)) (q (w 0xad451e804902b2 0x78c0ee87bb1002 0x284c47b403f803e 0xa343aa896d193e) (w 0x241415b86651202 0xd241ac8049110a 0x9443688cd02be 0x2d405b802f005a)))) (q (q (q (w 0x5fc3af872b0f76 0x960ea80630102 0x3cc15a804902b9 0x20040f487bb014a) (w 0xfc41081d5004a 0x752012c01f01ae 0xb60e8817f014a 0x79c41087bb1002)) (q (w 0x943ef81e103d6 0x3640dc401f803e 0xbe34f86a6804b 0x23b4728403f8396) (w 0x2d600f88db1176 0xaac30282ad1965 0x15742b988f681af 0xa7c64f84410436))) (q (q (w 0x36646687bb158e 0x197c64f89ef1b09 0x1d5406c80cb01ae 0x1a9c14687070d82) (w 0x236c32f87bb0662 0xfb448088cd003e 0x804229847307ce 0x2d429885351832)) (q (w 0x7c46d88bb11da 0x3bc17a861a816b 0xdfc48888310caa 0x35c322889a81af) (w 0x1d543bf8a6911fa 0x1a9c146871b0d02 0x128c22986290662 0x22ec240853109da))))) (q (q (w 0x2d440081e50f76 0x7c46d88ed0fbe 0x226c163897e81af 0x247408b8645063a) (w 0x1b4c3aa8a6911fa 0x221419d86a7051a 0x22e406b8905008e 0x12042518453109e)) (q (w 0x20040f287bb1176 0x7c46d87df016a 0x7c46d853511da 0xd2629a88da81af) (w 0x197c06b455d803e 0x35c160890081af 0x2d440081e50f76 0xb58fbe)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(15,133048558166049),(17,59485062437019639940388342522091995207),(18,8117508748118953459857),(22,8928940290337905188978),(23,2351232),(29,6789090952341408063623),(31,576477796478664718),(32,7674750842310646415500),(34,7674741834561635860620),(35,16644497536),(36,1089972826193207410),(37,102816686415900),(44,129660024460957366941220875),(51,8523328118790129049734),(56,4783645973319047778370065694918802938540466182),(57,1035929081647349934),(60,711654513233231905),(62,8633859946850014077069),(63,66498447197157976588845200),(82,8928940284290255675506),(83,1040445877024596103),(90,133051108442145),(94,1026919682631073959),(97,927837191354318991),(98,1026919683100868776),(101,1425454),(104,9187559508286712832153),(105,114910240563337),(108,33618262294160234826144664376852332439432713601071),(110,16309264590),(112,3579028670707583410198),(120,544757393989323757898312097932),(127,10551893420373096783894),(130,123615100178952994481725446),(131,7600761199081552584785),(133,815238954265763984),(136,86445058939785592957034518),(137,34156102444237646553415709),(138,12282405021),(147,8928940288138948984946),(150,74962293200719307437859016),(153,2842752),(154,8855495627750747005067),(157,11437814574651831443511),(160,3394570237169742635030),(165,932356183070220359),(178,172635338530845),(179,70726329902555008782991400),(182,13651113095330943262770),(198,86871888846983),(199,102265185861787),(200,8412728724089973891266),(204,675590526942658574),(205,114860719424489438063321117),(207,2292182181531301811130908585295906),(208,40685889994781),(211,3948017606374231195677),(219,1085490666103087137),(226,1288047087694594070),(227,7637740263871517638790),(228,1288047087694561294),(229,1288046537603203086),(231,6899798441129537486876),(247,80273610948643),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(256,8892357587952935125149),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(268,107214464712872),(277,194071386480720),(278,1044962122311000233),(279,576527279736946744),(281,837768498012889146),(284,9150427321111833264248),(285,819750800968704134),(286,1035923583082487942),(287,1035927981128999046),(288,1035927981531652230),(290,7302553858654636807934968194465862),(294,5570617367),(309,10994520702001000833034),(310,10994736874783114616842),(317,102266259726495),(318,1053944579064430763),(319,1053937981860438154),(320,579425458483194356600140841094),(326,3383424),(362,1338782651207984607975840436797446),(363,11289920813158069854226),(364,282270278373146871828672757766),(369,74959267587867864047075448),(371,8929260072849483382918),(372,837769598330101906),(373,1089971177462849682),(374,120957890175124),(382,203417369329699),(389,75264561576132711257112776),(392,1711434386572271645),(401,136905372786871),(402,103366375399575),(403,114363102224523),(408,3506304),(414,1171591),(415,74962293200719307437891782),(417,113812741693515),(418,136901480063142),(419,13208337187767570735142),(420,133054866538592),(425,136905573703833),(431,3948017606374231236637),(440,69520134529876093897367686),(441,6862837367098044964922),(453,4722911480553876947000),(467,133052987744370),(468,104580717400720310513418266),(469,74961665795205130460020768),(472,15034196169),(480,1843293),(482,1468216364308684806),(483,100957333674368742474727496),(486,316941969902739739749866799121),(491,1058460275534192779),(497,13208332681419164295238),(501,896308694488260742),(507,7017998479299053651248222931468294),(508,1026942225236975816),(512,12175328513094859710474),(513,75264561576121164908560528),(517,128656552321162),(524,1080987619452698768),(526,13355960682153647923242),(528,1053969321230467279),(529,576493190044180502),(530,7674768884196946591880),(534,75264561576132711257186504),(535,16712007861),(536,1085496168627699853),(542,1504246261309063238),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(546,113810125045895),(547,70729761217653291098980382),(567,1121528813870399695),(568,70729872118832601561677962),(570,1085496166949920910),(571,9187559534128256377032),(575,8892357587952331268290),(576,8412728724089973784721),(577,1558296054108479519),(578,15101141137),(582,1080987069898670224),(583,4722830383870988599310),(588,1522279351851835410),(591,1008893188151312417),(592,133055135768722),(597,4169446089253156413457),(601,103915996782742),(607,136905372737650),(614,74962293200719307437867208),(622,297135835857880420980431011864),(626,190221686292554),(627,190221686292506),(628,190221686226970),(629,190221015138330),(639,14942313113000029519938),(642,554651545608169671683456901151),(645,15034196124),(646,12987016787981636993041),(648,7785422908),(649,12987052816778924777545),(650,316941969902744220258676195350),(651,70730425516612727025139738),(652,616566683526024983688022450370),(653,4722722284834474115089),(659,12987084341976316444752),(660,12987084341976316444704),(661,12987084341976316379168),(662,12987084341976047943712),(669,194620672491619),(670,194621209362531),(671,1058459725644046478),(672,16644964481),(673,16242229475),(674,16242262243),(686,133054866538529),(692,828749203392045086),(693,132503365402640),(696,1121528813400072288),(701,13577312604388663763017),(704,13208413748962376736809),(707,13282160193960348811304),(708,14905509701243808317480),(709,508960090381549647),(712,4868357715826667050696222863384602),(713,16711999657),(715,10671497351),(716,1121528811051475125),(717,1117024664621465768),(718,1080992019110232232),(719,1026924630164873355),(720,1117024664621220008),(722,111611101716619),(724,940939006663134092958282113050),(730,114363101986891),(732,107214598815896),(741,1094498969097773234),(742,10551785325185745502233),(743,131957302050988),(744,130307833176236),(745,131957301805228),(748,1121530463741853896),(753,4169446096401324277786),(759,108203104070562660382826534),(764,9187559513234917884048),(765,1080992564033462302),(766,936862535571259531),(767,113812742332555),(768,916150591401302634678472015922),(770,16711590045),(771,131955220815950),(775,1612398074985767010),(779,8855450578560132645008),(780,8264843959342521901081),(782,1855553422805000272),(784,1040445326396309638),(786,134706416484532),(787,136355885252788),(790,940945655755205035361619640377),(794,299615645461932312132019552281),(796,7600842272124739649670),(799,15369183352),(807,16309198998),(811,2039977),(812,1026944423521960093),(813,3473536),(820,14351864145614343323654),(821,576514084792041504),(822,14499438098204019736582),(823,10671571097),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1302663),(830,9187577558973267345608),(831,157783073013774),(832,3547451),(833,16711614633),(834,152463948567078497995445275019153089290274),(835,3350797),(838,3547409),(839,3547417),(840,73450656270311162935525526),(841,10552375365456609140758),(842,3383583),(845,1080992568462647392),(846,14315123807345938333762),(847,3547423),(849,247606446115881701997610811420),(850,30226244894692669781499910),(851,3539072),(852,3187043),(853,96217939001483),(854,113810125070475),(855,1657391190910001255),(856,247605539200129040543652315146),(859,4169446089802912227342),(862,44131105699797614385815567),(864,3547439),(865,14352080331592878678034),(866,14094573769),(868,1121522761589727334),(869,1058442130840871051),(870,12617949363),(871,576491542320398358),(872,123152953589856),(873,3547447),(874,1558298802887548957),(875,3947873480190233624590),(878,13872496542762679066649),(879,1116992770998689846),(880,3350845),(881,80273610948709),(882,3187015),(883,2028448957264014187361744988487686),(884,14647165200672710262850),(885,1630365194696540239),(886,708169408146739452767197585440),(887,14942313105852063088706),(888,15052993570294320398402),(889,3318091),(892,262473514573395310948597170186),(893,711649014735487006),(894,262466865186225991416331452422),(895,3023183),(897,2744631),(898,3481935),(899,3514703),(901,100953866267494516076961806),(903,127008962429102),(904,10671562894),(905,86321931640968),(906,2842911),(907,3039579),(909,3514715),(910,8855364983771751915550),(911,1035908187906162790),(913,1085454382152228894),(914,13960339651),(915,10671562767),(916,3023201),(917,1089951383434608754),(919,1080944184179867760),(920,702641815480746012),(923,16175112400),(924,3039591),(925,3449191),(926,616567288431679147526644490420),(927,1616822506151526422),(929,15503843475),(931,44131105699797611298676765),(932,1085490666103046177),(933,12766074727402136289358),(934,8486322008206566809616),(935,1116972981198831736),(936,16242041033),(937,1053922586415644778),(939,38689574267799654126313489),(940,96217938993297),(941,3481969),(942,129206845071506),(944,2454453842597533747582325095989266),(945,9187564039927443767453),(946,35063091961341453690814502),(947,3449203),(948,16308756627),(949,102815008792729),(950,34458075608697675058839570),(951,517250467801930458530140274575428035346498),(952,2040037),(953,127008761045127),(955,13872496542763753201752),(956,113810125037703),(957,15705358563),(958,7600900817820719300686),(960,614090803558139176332473483398),(961,7158178969948368552070),(962,16711647415),(963,8855473083357954695207),(964,16107962497),(965,3440768),(966,810742502202245148),(967,614090802635468669987398058016),(968,74962256100039186598527120),(969,3394534208372723671062),(970,70374918864922),(971,6510280736),(973,9187564043226314096814),(976,53331682918431),(977,1053929179525505054),(994,684627416971264024),(998,1035949424156147906),(1011,2842959),(1012,128656753631382),(1016,851282596369686674),(1020,107214464712849),(1027,1117025762320228430),(1028,544998780790259741),(1042,1085496168627699915),(1043,66526963302425),(1045,819735405792378934),(1047,837749804301860922),(1048,172627285393437),(1049,73148535509391543813816477),(1051,927821796849270862),(1053,1008886590141939808),(1055,136905439813816),(1056,12322934001327489499150),(1058,12987016787981636935697),(1060,576519582350196815),(1062,554644289876261411949855875098),(1064,13577348635934461796369),(1065,576478346570022926),(1066,576524531562012764),(1068,113812742193227),(1070,16926990841650492131713038),(1071,1734165097308804530190),(1072,9150666050929376960608),(1073,576514084792107040),(1074,576493741612023834),(1075,66528171720760),(1076,576527280542253112),(1077,1504246261308645390),(1079,3408000),(1105,576493191252230170),(1108,576478346570055702),(1109,7584178256),(1155,594273484292761453870071906392),(1156,12349530271),(1157,576514084523606048),(1158,1360112928807968785),(1159,576511334804840477),(1161,2941231),(1162,62129588469840),(1163,9150621011629736509529),(1164,4722884455657577693222),(1165,9150666047626010296409),(1166,1026944424125579409),(1167,127007485812883),(1168,3449209),(1169,1008908577555079195),(1170,1094503917638443206),(1171,576524531696156754),(1172,544999334170386520),(1173,2951834876849175216142),(1174,70376529690716),(1175,66528171753532),(1176,576493741612089370),(1177,15200693644017212915800),(1178,136901882765495),(1179,12987052816778924785689),(1180,837755303000948879),(1181,8855473062466563088465),(1182,8855148803293056737310),(1183,594245071879327059109264850984),(1184,3481959),(1185,62129588264977),(1186,127007486197902),(1187,1080987619453108368),(1188,9150675063626660593871),(1189,13960339591),(1190,13651108582383788974135),(1191,62129588420650),(1192,8412670175645416308881),(1193,68916594069877852527411339),(1194,1360143716006092842),(1195,1080949679992873053),(1196,4722848401019082522671),(1197,21269676336944938004379873687386734623),(1198,940940819793613608619046830160),(1199,576514083986341917),(1200,15503401095),(1201,70371898638374),(1202,12550660243),(1203,1360145915297783822),(1204,91280762353413126405472270),(1205,932354533937168400),(1206,576517380843626510),(1207,1720343),(1208,136355885252793),(1209,1711434386102509621),(1210,1657391190910009385),(1211,14027399318),(1212,72846193301955953345216706),(1213,576514083785015322),(1214,1085497268139466959),(1215,911160443089425731870242799650),(1216,16175079631),(1217,100067236438150),(1218,113811198828698),(1219,4722722284834474082321),(1220,3514721),(1221,7140022271288023457899419850735648),(1222,16175079625),(1223,4722884429816101527578),(1224,3449143),(1225,576493190044180494),(1226,2892123),(1227,2842939),(1228,3416379),(1229,12322861933837510909966),(1230,6862904954082770862138),(1231,103916332548252),(1232,102266930888860),(1233,34458075586179676921987090),(1234,127007553347786),(1235,871584748658467005222938746912),(1236,3481903),(1237,67705712620638843091812430),(1238,1974318),(1239,1121523863249158325),(1240,576514084523212829),(1241,4722875442959758254112),(1242,576527280341049424),(1243,576478346570080270),(1244,3416445),(1245,136899466526856),(1246,3514655),(1247,113810125045899),(1248,113812004135051),(1249,1080962878159519873),(1250,87421510426771),(1251,102815008759955),(1252,16711852213),(1253,1597590),(1254,73449032767664997121982584),(1255,3383631),(1256,1121528261027135617),(1257,3416411),(1258,127007553347726),(1259,114363102470286),(1260,2744607),(1261,16644833409),(1262,10551893412126692392977),(1263,15101296721),(1264,10551749296938616537105),(1265,121508719665298),(1266,62871780463815627174445190),(1267,1040445326396350602),(1268,121508384153736),(1269,8117274542246028517515),(1270,13208413754460270542886),(1272,121508115734677),(1273,8633787858466026315806),(1274,123314123386405014953541657),(1275,8634085096041432768608),(1276,1008892084880662555),(1277,1504311682318065678),(1278,1089958531535323250),(1279,15200693639617891115040),(1280,12322785372643577421855),(1281,16711983288),(1282,12987084341975443939360),(1283,15033663581),(1284,16108069073),(1285,1080987070167130256),(1286,96217939001489),(1287,16617236416925606785221221818539524102),(1288,51990009038567735256424479),(1290,130307833036972),(1291,11179190810219624415279),(1292,87421308977176),(1293,1121529359464546406),(1294,2028404384168011861222355525255174),(1295,2170465435547780508135207559380998),(1296,6862832853051513225232),(1297,87421510336535),(1298,1116979576859156510),(1299,3416435),(1300,11142315338119445266446),(1301,6789090952341408063631),(1302,936862532081139847),(1303,1666398390298755122),(1304,70729023424464184121835655),(1305,127008761307302),(1306,9150639005139001606187),(1307,14094090311),(1308,8892357580805304344770),(1309,13208332681418425950255),(1311,113810125013127),(1312,1711431637323751453),(1313,8264857500385557954656),(1315,100615985537169),(1316,115462009725075),(1317,96217871548446),(1318,3481963),(1319,11585073225236054728730),(1321,3416427),(1326,12617851033),(1329,1711429987989159996),(1332,202317723689040),(1334,936862535503962271),(1335,132505044336841),(1337,1368199),(1338,1914089222441615402),(1339,74962293209726508034818248),(1340,12013715603),(1342,8412728728488221728962),(1344,10671538323),(1345,9150512881256066572303),(1346,16711614569),(1347,113812541137055),(1348,1085491219147604166),(1349,195),(1352,131953543463056),(1353,62871522033746114272919691),(1354,102266796662930),(1355,2028404386284037923462673126735878),(1356,262473514573408822846990909467),(1357,779209057533853835),(1361,1116996073896181912),(1362,1558304300244131869),(1363,136905439903956),(1364,87421510361227),(1367,1843405),(1368,87421577486478),(1369,10671513742),(1370,1507501),(1371,13097638680886774136866),(1373,932353984919879819),(1375,16712106153),(1376,6715263390866586460175),(1377,6715398548333900587023),(1378,1058459725174284427),(1379,8929151952371149299727),(1384,23879015370781403396653070),(1385,6510231626),(1386,127007620407462),(1387,1630365194696540234),(1388,1288061931168718870),(1389,8892384613399460028624),(1391,127007687565462),(1392,190222021771290),(1393,96218677321870),(1394,932341339932188702),(1395,114363102093451),(1397,900821639964467334),(1398,13577312604388730871887),(1399,4908912639373555927299068930474130),(1400,12987052816778052313120),(1401,1819518574713471015),(1402,126455515504774),(1406,136905640829109),(1407,12550865053),(1409,1855553423006335036),(1410,10671472667),(1412,1720455),(1414,932356186828890247),(1415,96217939026059),(1416,1950088878576943126),(1417,1035943376842195138),(1422,1026944424327372994),(1432,277331515939597768003812868140),(1434,15503868111),(1435,10671538315),(1438,10551893412126692425745),(1439,16712106167),(1440,15101239453),(1441,1053956675907190982),(1443,517250467720795867750913541548476402827330),(1445,12080783472),(1447,1843281),(1448,576519581544865806),(1451,1121529914053157077),(1452,8117274542246028501131),(1453,990879339733221515),(1457,62266542682662579257655440),(1461,1085496168560730313),(1463,1228871),(1464,1540153),(1465,136901882732725),(1467,16712081577),(1468,10671472663),(1469,279807395206457740615961870370),(1470,1080965077316993168),(1472,13577312603838975057999),(1473,1228883),(1474,16711614581),(1475,16711065657),(1477,190221014786077),(1478,113810125045905),(1481,66498742345067553988214924),(1482,680007),(1484,113810125013137),(1485,14094164121),(1487,1666456664415027250),(1489,1049439879589732502),(1490,127558852821199),(1492,1657391190909780009),(1493,101167352160422),(1494,14020070494803673833564),(1495,13577380165530571038800),(1496,16242081990),(1497,16242237641),(1498,851281496790737046),(1499,9150666051479267508390),(1500,1504261104783188038),(1501,8486497686535857045698),(1502,1630361895557636173),(1504,1121523862846480534),(1506,1089975025887764626),(1507,8855450582408893153424),(1509,16242057417),(1512,679959),(1513,136355684065397),(1515,136901546647657),(1516,15503450247),(1519,10671570959),(1520,8560329705972183711912),(1523,499769),(1524,15100879001),(1525,1121529363693338845),(1526,9187568552323835527389),(1527,136905439977673),(1529,16711647385),(1530,16712007833),(1531,1657391190910009447),(1532,136905439715529),(1534,1612416766616059942),(1535,13208990287230585585702),(1536,116009685147786),(1538,13872528070710125199421),(1539,10671595667),(1540,1711434386572542012),(1541,6715331001493094449206),(1542,14020102016151365050397),(1543,13892763783),(1544,299615645683329272013247643682),(1545,10671472775),(1547,14942159955973921529862),(1548,8412728729037172129949),(1549,819754099772031030),(1550,1666398390298886226),(1551,12215181455),(1552,932356186829086859),(1553,8486322025257252274310),(1554,102815008792718),(1555,8634008583232654786698),(1556,123709823770769),(1557,12617949337),(1558,12349513885),(1559,851280396406726710),(1563,851283146125410358),(1565,62871780391747587306209334),(1566,101716369547318),(1567,1288047087694594062),(1569,1008893188419747873),(1570,34156102421708652494954522),(1571,936862535503716487),(1573,1896072624640639014),(1574,108864671637642),(1575,1121524962492252266),(1576,8523413689381267292294),(1577,559611466383555490753245397094),(1578,873796744135131270),(1579,7158124910807975280774),(1580,8634008580482332352650),(1581,8633913992245169840270),(1582,13892837511),(1583,14020102020550418202669),(1584,87421711663243),(1585,8523413684433464967302),(1586,1585329197751205905),(1587,10403102867),(1588,2089335797133173826439968242941962),(1590,15369437304),(1591,72543814313632103021019278),(1592,1878064824006098994),(1593,238047421874214),(1594,11437499272096421175334),(1595,15369625702),(1596,8929151952371149709393),(1597,15503843478),(1598,29922832695026112912244742),(1599,127558852665510),(1600,13060772240176380764199),(1601,1360130521329614865),(1603,127008760782983),(1604,8929305058264664907793),(1605,113808983597131),(1606,8486511180284925698087),(1607,1121528813870399654),(1609,68917073748277462763585693),(1610,8412728729037641891997),(1611,1040445877024710791),(1612,208914994700348),(1613,711647911263723535),(1614,927828394320977935),(1617,4722722293080878473238),(1619,102815008792726),(1622,12987016787981905813536),(1623,163425616307353245215308726278),(1624,133052651946000),(1625,1089970077414260850),(1626,125356406595719),(1627,837768498281513018),(1628,56826413423925238221193362),(1629,133055739748507),(1630,810742502202261534),(1632,7158151948349799022735),(1633,127008760971335),(1634,1080977169931051089),(1635,8264857502583775559738),(1637,9150287705671201398812),(1638,1008908581582118970),(1639,91819892392071),(1644,1013422628717961364),(1645,102266325909520),(1646,788217355763310608),(1647,824246152782233734),(1650,702640713217318928),(1652,1089950282781990928),(1653,15101231260),(1654,6936818046562083356826),(1655,56826413423925238221193367),(1656,8486321992267675230262),(1657,6715263404610951700495),(1658,11745353863),(1659,12550865077),(1660,828755250437603476),(1662,8412557566959477219471),(1664,14832705692),(1665,15101141148),(1667,819737604614045750),(1668,1044962120163614886),(1670,1657391190909968464),(1671,247607957310063223079140941863),(1672,1085466476847177758),(1673,16712097973),(1674,1896078671618916402),(1675,1558304301116940314),(1677,8929260076152112398536),(1678,896375582583995310105178890287),(1679,4169446089251277217809),(1680,136901480038566),(1681,1117024664621293736),(1682,5829855740962542395422),(1683,75264561576132708304052391),(1684,1080981022584717456),(1685,136901681406102),(1687,1049465171109068994),(1689,68008866511830876163276934),(1690,13490110601),(1692,6862873421734660751393),(1693,851272699154243614),(1694,132503232036894),(1695,8892344068353730928655),(1696,1121498023584841758),(1697,129203220398110),(1698,11142549551689152978971),(1699,128654538793098),(1700,136901748301977),(1701,6789158515682003042448),(1702,132503366434870),(1703,8855364996965891448886),(1704,100067638911030),(1705,564568667813847574484354433192),(1706,828761847775830152),(1707,7600878300365559554063),(1709,716156463526002742),(1710,87421443252359),(1711,1582191371073917348503010435743750),(1712,128656552321179),(1713,13208386729564038815782),(1714,102265051635847),(1716,1562782060006227994),(1717,132506184318992),(1722,1711429987988897821),(1723,1121530463808970936),(1724,8265069165717538734161),(1727,67705712670180088998838368),(1731,125356406595726),(1733,1116991675178483832),(1736,16309338339),(1738,1630361895557521450),(1739,12617965749),(1742,9150675030637351862389),(1743,124806650757288),(1747,8412526040113757872262),(1748,134706416476340),(1749,8929151952371149840465),(1750,1090003059340124272),(1752,133051376877661),(1755,113643749955257346237980728),(1757,129203219939358),(1764,69823878640316744065187990),(1766,136905372393641),(1767,133601266843678),(1768,86869069873182),(1770,11437499272096421175318),(1771,810742502202212376),(1773,1053941280395296874),(1775,1026919682631098536),(1776,927840490828922958),(1777,8486430115490425069607),(1779,75264524642109965081100456),(1781,1008919573410086987),(1782,1026942224767189127),(1784,8633913996085943459883),(1785,73148276912643758413807648),(1787,8264843986837359870045),(1788,1008905284121591904),(1789,702645114417979425),(1790,1288046537804488718),(1791,86871888060443),(1797,1035926881885814886),(1800,8855148809893817745441),(1802,9150620988537844391975),(1803,1116996623987441784),(1804,1089975026223218802),(1806,87421510344839),(1807,10671571079),(1808,8264992619920727711840),(1809,8265069139324829949967),(1811,8634112112688173015079),(1812,91282533493058972573622286),(1813,13355951674954057474095),(1817,222109000056931),(1819,15052993577442286829634),(1820,1117024664487215270),(1821,123617129618052973334986786),(1822,1035913683047768091),(1823,932347937874485393),(1824,87421711753363),(1825,1914089222441812010),(1827,87421711687819),(1828,117570471175457090184601610),(1831,15101190289),(1832,1026944423119003793),(1833,1396207703839662130),(1834,34458075608697675394416658),(1835,12147990681),(1837,1026944424327266449),(1839,13872496542763753201720),(1842,11437526291494759424041),(1843,6288294709540321106910483858055195),(1845,16711647413),(1847,549957784193497929607120731413282958934050),(1848,122406174417886809864421391),(1849,16712106137),(1850,11585037196439035723823),(1852,10551893426971173191711),(1853,1657448366521327720),(1857,932341341543014539),(1858,932341341542989959),(1859,1049431081818857606),(1861,122406174417886809864495119),(1863,136905372786872),(1865,68915413320611903885770907),(1867,1080949679992332315),(1869,3947959033738672971790),(1879,102265185853575),(1880,837769589873172507),(1881,8117526745474831425676),(1882,8264983604474263158880),(1885,995412625906122888),(1886,1080992567254687822),(1888,1080962878159519856),(1889,14942159969718018203654),(1890,1121529913448792245),(1892,125356406562984),(1893,6862891410292029530143),(1894,108203104088588605979025455),(1896,837768498281324602),(1901,7626800101776549144912080545464376),(1905,6862837367096501084191),(1909,7600896314764337471503),(1918,3579028670707516227601),(1921,810740302105157656),(1923,711654513232846881),(1927,9150422813660022513722),(1928,66800715464475091397607563),(1930,127558852329543),(1931,810742502202146832),(1932,54408008319310178454085665),(1933,6862837345655286128655),(1943,7600761203479598972961),(1945,8855139800492855271457),(1946,8929075414271926919334),(1947,940906974040069925068044091452),(1948,56826155056903920744022156),(1949,113261308289105),(1950,6789212565475876470904),(1963,1080965076914143279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35e0ae812b1a65 0x2fa406b82b70091 0x12f440081db1042 0x11fc3dd85311832) (w 0x23b44c6855d090e 0x2d400f88db1176 0x14c44f8815a81af 0x83410980d30257)) (q (w 0x236c0ea80b503a2 0x7c46d8535003e 0x2d22aec0b5025e 0x34c4f4461b825e) (w 0x754298853517d2 0x236c2ae80490c36 0x2d22aec0b5003e 0x186e00f88db17d2))) (q (q (w 0xa4430d8bb51965 0x36230dc0b5072a 0xa3438386c10eaa 0x6441f383310d4e) (w 0x76c40085031832 0xaac15a886d0f76 0x14c429a84531a46 0xd6402489050cc6)) (q (w 0x22ec476861b06aa 0x240405a801f11b6 0x3662ae882101ae 0x20040d78163007d) (w 0x21b43dd81db0112 0xe4c15582b50526 0x12408b855d1042 0x241433180d902aa)))) (q (q (q (w 0x35c48080b506b2 0x186e72788cc8727 0x5a44de81cb0136 0x21b470c889b0662) (w 0x1eec658865f0576 0x35c480880103b6 0x36408b855d1042 0x7c46d8393072a)) (q (w 0x395c5f48cb281af 0xe4c1ca829101ae 0x7e05a801f11b6 0x131205ac2651145) (w 0x1f9c21f40d793f6 0xe4e613845081b3 0x6e2262c6ff087d 0x1c5427544318862))) (q (q (w 0x199638d8d168abb 0x1bfe11282cf0ec9 0x1c56145828706d1 0x2cf23afc2cf0641) (w 0x30fa3b2c43f13b2 0x25b443847e78112 0x22a2488ce29112a 0x19aa4ecc66b13f2)) (q (w 0x1d6c32d49ef88a6 0x27e6638886e93e3 0xfda2e6c16b0b99 0x29d432d43f789b6) (w 0x284e1c48cb893f7 0x28f60c18e1d1849 0x32e2522c98d0cb1 0x13cc2944a519cae))))) (q (q (q (q (w 0x295e1fd899a94ab 0x207252cc35515fd 0x203440a881f0226 0x26ba089c7e31026) (w 0xd447624a5b860e 0x2986526865a94bf 0x16fc32f828d1605 0x299e2798cac94cb)) (q (w 0x14aa081c10305d5 0x92c5f04a6b88d6 0x92e3228d090a8a 0x113a538c7070661) (w 0xfec4fd4a75983e 0x724092810493f7 0x19744114105987e 0x29fe1fd84ea94f7))) (q (q (w 0x1bc23b2c08b0ec9 0x3b2222bc45b08ae 0x257a22dc395049e 0x18344964a8d8cc2) (w 0x92e321824a951f 0x1d9254ecb8309cd 0x23ec4658cc507f6 0x150402347658f72)) (q (w 0x2a86187863a953f 0x1cf4555cafd0c75 0x298653085b08e7b 0x228a556cb110d4d) (w 0xcec3de4ab9859e 0x197c1984abd8f32 0x1e4c1a185149593 0x45c63d434382f2)))) (q (q (q (w 0x240425f89048a2b 0x17723c9c65f0cba 0x107c21244c5898a 0xadc15e8cb2884b) (w 0x2b3628a88f69597 0x132a2cac59507e5 0x117431a4acf8052 0x217e044885e8c6b)) (q (w 0x1ed256ecc4b0f15 0x250e47988f51286 0x206c46a81e10fb1 0x27de4fb88d495d3) (w 0x20744098b81103d 0x2be625b84a095ef 0x24d41924afb8c76 0x2bf62798814864b))) (q (q (w 0x2c066628d7911b1 0x28cc4a284090a89 0xcbc6e48d269607 0xb94062834d1b9a) (w 0x1e2a16dc32505b6 0x129437c42e59242 0xcbe2798756864b 0x235c460835f0fe9)) (q (w 0x396a1a6ca07111e 0x1184220435f8ee2 0x2ec55889848eaf 0x24d649a87849563) (w 0x11c1a582350e79 0x8d479a8784846b 0x361a11ac0470696 0x348431d82a70c3e)))))) (q (q (q (q (q (w 0xab41558235139a 0x11c1a58a030c52 0xe7c1d08450846b 0x114420f844e854f) (w 0x107e1488784873f 0xd2c50182491b4e 0x11a124c031008e 0x27522fcc20f0bf2)) (q (w 0x280c59f862312a2 0x17e415380470696 0xc4124820f047a 0x9260188af4847b) (w 0x9241a5823116f9 0x1c9409c820a8463 0x8c4051803101aa 0x369a09cc047047a))) (q (q (w 0x1e1409c82bb0522 0xd2c50180310462 0x273479a4139808e 0x18a415d82b50f0a) (w 0x8c60238d210696 0x2df211eca0714c5 0x4e411882498cae 0x11a09cc0470696)) (q (w 0x92209cc1391a56 0x8c602382350696 0xaec1488b731bc1 0x8d409c82310f0a) (w 0x195c2a04139808e 0x150409c42318272 0x107c5558ec0846b 0x197c11a82310696)))) (q (q (q (w 0x2ad479e41398272 0x18a41a58d21068a 0x8d61a08baa8463 0x8d4153c65d1b15) (w 0x8c609c8231056e 0x348411a82b71e79 0x8c402386290696 0x179457742318272)) (q (w 0xb7c1828bc11aee 0xb761a5832905ba 0xb74039c32300e5 0xadc05e42dd8696) (w 0xb7616e834b1406 0xb74023898113b5 0x4e415e81390462 0xb7632e88ce8463))) (q (q (w 0xadc6f042df808e 0xb7c15e87850b32 0x4e415982310272 0x4e449a8a9e8273) (w 0xb6c15980728463 0x4e41a58a03056e 0x197470b40738462 0xb7e1538d9705b7)) (q (w 0x4e402382bd056e 0x73a039c0730462 0x199c53541398316 0x8c63308a54839f) (w 0x69a191ca8b1899 0xecc23b41a789f6 0xd1633389fe8653 0x29da20fc73715b5))))) (q (q (q (q (w 0x2a2c58944778e6e 0x17e63b88bea8b33 0x2eea311ca8b1a5d 0x181c79b47258766) (w 0x1cf632f88548e6f 0x26d242ac6611361 0x2a2c3e649358cc6 0x26c61cd8a0e8f9b)) (q (w 0x10b2185c7710615 0x197c30e442d8ee2 0x26d64e885408c3b 0x1c921c5c6630715) (w 0x197454743af875e 0x26ce33389b28e4b 0x27361aa834f000d 0x116a4e8c09b0195))) (q (q (w 0xdf462f49d59cae 0x280e0b787f493ff 0xe541a082b7054d 0x19743de4a0f8a82) (w 0x29ae160854094ab 0x1cc4d6808d14a9 0x29ae023854114d6 0x13a253bc65d1139)) (q (w 0x197440140d981b2 0x19fc0e54a8f82de 0x8d419681170436 0xc044d6834114d6) (w 0x29dc5478a0f054e 0x11c15b82bd05be 0x8d44848a7a846b 0xaf402382a70682)))) (q (q (q (w 0xa9c0234235856e 0xaf415b8235022a 0x8d602d8f38822b 0xcaa08ac115153d) (w 0x18a46368f3d017a 0xa445b981150696 0x45432b81150f0a 0xb7e64187ae822b)) (q (w 0x2b72180c7cd0a5d 0xcae46a88db13ee 0xcb678386190fa5 0x6540c7805d0371) (w 0x65619d8868831f 0x2232116c2530459 0x29fa1a0c81302f2 0xbc61f434b82f2))) (q (q (w 0x186657e866a805f 0x230446b869b13f5 0x78c3d0467f8f12 0x19aa3c2c8130f5a) (w 0x214a3d0c1e308be 0x36dc4114909823e 0x37fc4324a0f9036 0x29fe1728a0e94d7)) (q (w 0x35e254fc17b1ca9 0x2052555c43f1082 0x388c40a46198c32 0x207c04d88ca95b7) (w 0x18d619d863495bb 0x3af20c7c18f0365 0x2bbe2ef85db08ba 0x326257ace571885))))))) (q (q (q (q (q (q (w 0x67e26784d5033e 0x38da583c45d1131 0x14b6294852d08b2 0xf2451c85fd14dd) (w 0xddc18181ae94df 0x6442fe89a48607 0x17f61e78b35096a 0x16a2585c4bf14f5)) (q (w 0x21bc535877f13a6 0xdfc535cdff051a 0x13b45858643101a 0x20644088c190fc6) (w 0x2032585cdcf0bd2 0xa343bf8c0d0c86 0x2c2c40f85fb0cbe 0x30643f184ed0c82))) (q (q (w 0x1baa585c8191022 0x197c40984470bd6 0x1d0c25045eb903a 0x294c2f58b35096a) (w 0x13b440e873d10de 0x207c32f8b0b1042 0x1d0e16788088bd7 0x21bc4e9819b1b75)) (q (w 0x1a04146877f1042 0x202640f865f0d4e 0x204460c87e31616 0x20822f5c5eb1032) (w 0x2fb441184ed125e 0x2c4640c85eb1616 0xe54589c3851a79 0x15dc1254b158666)))) (q (q (q (w 0xacc14687750c62 0x2c544118811072a 0x1d0c4068b1106f2 0x2fb44118a7b144a) (w 0x202c58588210bd6 0x204460c87e3022a 0x16f423b45eb9032 0x34fc4b644778e4a)) (q (w 0x13b415984770196 0x208c53d85eb1036 0x207a23bc80b1042 0x1f0419d847714fe) (w 0x289453d88230bd6 0x301223bc80b1042 0x15e4146892f0eea 0x30ac69e4a7f9042))) (q (q (w 0x11dc53f881f1626 0x13b44058743101a 0x17ac40d8c190fc6 0x20445128a7b1046) (w 0x11de08a88211032 0x1f8a33ec60b0cf9 0x20644088c191012 0x207433e873c9013)) (q (w 0x2064276881f1012 0x1f3223bc4770bd6 0x11dc2f5867d9302 0x11da2f5c64108ef) (w 0x1d1c39848099616 0x3c00988110e8f 0x347c4404a7f8012 0x2c2e44187eb0f4a))))) (q (q (q (q (w 0x10fa588c0030725 0x37fc3f64b1387f6 0x76c3fe4b1582d6 0x9944324b178f6e) (w 0x2694033844e9633 0x8c2af40679296 0x218c083890a8047 0x26961a88cf6820f)) (q (w 0x103e20784170b55 0x2c6e12382430ac1 0x2c7e44b85391129 0x2c42590ccf11101) (w 0x2ec1548c23006a 0x2c8e13289549623 0x1b9a592cc190a65 0x12546ca80530786))) (q (q (w 0x110c20783db092e 0x2c4c42485391a2e 0x196c526870507f6 0x21921edc3310e36) (w 0x2c4a207c9311a1e 0x24ec33546e78e0e 0x2c9e12c8e868e0b 0x183a594c4091841)) (q (w 0x27c42ef460f8aee 0x166e4c0859a9657 0x207a507ca25141d 0x258a596c7b90112) (w 0xac5164b2f84b6 0x13a42538498945b 0xcc437e871b09d6 0xdc224cc66712f6)))) (q (q (q (w 0x2eda1b8c0030166 0x1682253c56f04ae 0x1c9212cc3f104b2 0xa3439085270bae) (w 0x45471d87ea87e3 0x1f943fb87ed06fa 0x199e27987f48baf 0x161460882f31cdd)) (q (w 0x183433186311b6e 0xd741c14b338b92 0x1b8459982f70bae 0x17242e386f10dde) (w 0x1e2c49787250ece 0x198c3f787e50fee 0x1dd41c1c60d0e7a 0x198c26784d5051a))) (q (q (w 0x175e33387f51006 0x175c14683f11265 0x183433187f50cce 0x125449345d79006) (w 0x304433c87350a76 0x24bc39282f70b92 0x198c3f787e50fee 0x18bc123860d0e7a)) (q (w 0x183449486630c66 0x91e401866305ca 0x198c2c183e10bbd 0x1aa45d7853a85cb) (w 0x14d42298ba90ce6 0xbcc33187e50fee 0xe0c25289f9124e 0x1d543ba85c905ca)))))) (q (q (q (q (q (w 0x91c146892f0e4a 0x200c30686630e7a 0x91e2eb83c10bae 0x259c4aa8e711c65) (w 0x207a172ce2b04ca 0x2345894383922a 0x58c337458388c2 0x28640f580148c67)) (q (w 0x323a333c137027a 0x29d2354c0bd1b3e 0xf3c5d28a330bca 0x31440188c0e8dc3) (w 0xe7c1de47ef9466 0x1b1636285989253 0x24a2499cae70e3d 0x1392494c3cf18ee))) (q (q (w 0x126c4944995932a 0xe3c0084a75966a 0x36544234b33871a 0x19aa0fbc1f303ee) (w 0x2cee3308b3989e6 0x4f459ec18b0e55 0x1caa59fc1d503a6 0x7440c58b45867a)) (q (w 0x2c4a5a4c965167e 0x1e4c1988707169e 0x191405888fd119a 0x2045a4802b0e56) (w 0x25fa5a4c965167e 0x301c395497f93e2 0xbaa4f8c5971c8e 0x1b325a6c11512ca)))) (q (q (q (w 0x236a5a6cb4d070a 0x1b341754b539692 0x25b45664b55978a 0x454442865f10a6) (w 0x2b2c4804acd8112 0x286a565c01f159a 0xe541908e19044a 0xccc48286991322)) (q (w 0x47c42e833b01fe 0x10a34cc115110a 0x36ac5a8485d84a2 0x241448088fd0cc6) (w 0x1241ac82b70c8a 0x7c34c87df02ba 0x1eec0448acb119a 0x2d3441082c510da))) (q (q (w 0xe9c07a82e101f6 0x3d608a8b5505c2 0x1a7c482865d0d4d 0xe5415d8e18874f) (w 0x1f9a024c2b50092 0xe9c02487bb003e 0x27541bb404990da 0x5ac40043a78712)) (q (w 0x1240b188ed074e 0x2cf40e9404981ea 0x1a664e380a51aba 0x36c446d89db0799) (w 0x191447e83fb1692 0x49c3958a3f119a 0x1eec33781830316 0x208400f89c70d32))))) (q (q (q (q (w 0x3862024c86d0092 0x1241ac83950d06 0x45448488848093 0x2d2441041278fbe) (w 0x19a21e6c049024e 0x38c00b820504be 0xc7c377869d053a 0xbd42c2814f02a2)) (q (w 0x1b4c258846708c6 0x65411786c10d1e 0x1a9c431890b0d9e 0xf3446d84d90676) (w 0x23ac45c884f120a 0x1243ef8115110a 0x259459f401790da 0x73c46687bb0156))) (q (q (w 0x38e1988989195a 0x2964b280a5167d 0x177c37780390b11 0x12b41a280cd12da) (w 0xe6422846b09ae 0x38c01c80a50f75 0xa3434689890eb6 0x22e435383310cb6)) (q (w 0x1f7c08a888511d6 0xe631481271042 0x49c410801716a6 0x5e43680491202) (w 0x62c3958a3f020d 0x2940e889650306 0x236c01c890509b2 0x208400b81171692)))) (q (q (q (w 0x240402487df024e 0x39ac22d401790da 0x240432f80168073 0x30944004017803e) (w 0x198400f80e309ea 0x5c4808b530102 0x1f418481ae814b 0xddc322845b072a)) (q (w 0x20041c488a902c6 0x23b4353869f0b9a 0x454442811f01ea 0x208400f80890f76) (w 0x1f7c4368017014a 0x5e480865f0092 0x15dc4b185a70045 0x23dc2de82250bce))) (q (q (w 0x151447e846f0ede 0x11a423284d10c8a 0x218c39d89b9120a 0x1e2c4378df30cd6) (w 0x45444288eb1172 0x27bc46d84350fbe 0x12416087bb11b6 0x236c279801710da)) (q (w 0x2964c0801680fb 0x1f6052801f00f9 0x14aa052c11f1945 0x236c1608c7909e6) (w 0x7c05288211692 0x1f446683311312 0x1f7c08a888510da 0x236a00bc0170092)))))))) (q (q (q (q (q (q (q (w 0x5c024c6610f26 0x1c543998d1c802f 0x228c1668a970cea 0x21441081d302c6) (w 0x88c10e80810112 0x213c4b18b23053a 0x45444288eb1172 0x1a9c34086c104ca)) (q (w 0x208203ec65b149a 0x2960b1817903a6 0x3654049871518f9 0xb3451988cd13f6) (w 0x20417780a51146 0x86c111821d11ee 0x258c591829d1966 0x1f43dd82bb056a))) (q (q (w 0x226c1328115110a 0x1a9c34086c10a8a 0x1f632d8a4d0b46 0x2084044801f1325) (w 0x2f9c36740cd8f76 0xa7c687840f01c7 0x3d635386c1053a 0x7540bf81811689)) (q (w 0x22e407a811703a2 0x33408a888511d6 0x41c04089fc820f 0x812083c89b019a) (w 0x8743678ec3066a 0xa7c12e83630446 0x1f7c35386c1053a 0x7440408117025e)))) (q (q (q (w 0x213c0838163014a 0x45444288eb1172 0x5c44d8049019a 0x6437e410790da) (w 0x15c209831f053e 0xccc432840f059a 0xdfc418890f181a 0x22e44278db11342)) (q (w 0x1f408a888511d6 0x1b0444d880102de 0x26e435386810da6 0x21b44c08a9110de) (w 0x10d40248017020e 0x3d408b8b6280af 0x20040b78057158e 0x23ac45c80cd020e))) (q (q (w 0x12444d8115110a 0x287202bc86d002e 0x974111821d05de 0xa7414f8cb304c6) (w 0x22e442782bb056a 0x1f608a888511d6 0x18c0c9808101be 0x1b0408b81d103aa)) (q (w 0x2412066c89b0d4e 0xccc19c83951542 0x103c12e8a97063e 0x1a9c36988651262) (w 0x22e44758115110a 0xaec15a8cb306fe 0x33407a80990126 0x45444288eb1172))))) (q (q (q (q (w 0x33644d880102de 0x208406fc01f1cf1 0xcc44de889b019a 0x37c0168820819b) (w 0x27c4410402d822e 0x23ac45c80f50136 0x26f40168115110a 0x20403e402d8662)) (q (w 0x334016817b014a 0x186c44d86a70d82 0x12400b886d00ae 0x2c8c24c8900805b) (w 0x1c3408a88850582 0x23dc45c884f0002 0x6404781230a2a 0x1a9c4c988a90d82))) (q (q (w 0x233408a8885003e 0x236c024886d02f2 0x5c44d8821005a 0x78c04489928003) (w 0x21b441080010f76 0x236c02480171136 0xf841924001805a 0x1e54487826304ca)) (q (w 0x123c335886312f6 0x247c40088f709ea 0x74439581631c82 0x1de409780810162) (w 0x45444288eb0e22 0x2a7202bc8cd003e 0x301c09b880102de 0x114c1eb894b0e56)))) (q (q (q (w 0x1c6c00f84f30cd6 0x1f646688fd0662 0x25ec05a82cd1345 0x1c6c475816f0daa) (w 0x319448040a58662 0x18143dd8cb3056e 0x195c052880113e2 0x136426b84d1120a)) (q (w 0x26243ef8115110a 0x23da052c01f0662 0x211448089550dc2 0x13d440089f10f76) (w 0x9942a280a510c6 0x2624360807d0b46 0x45444283310d4e 0x15c3ef88cd003e))) (q (q (w 0x5c44d886d0002 0x601688db0092 0x1b5443184590ed9 0x1c6c47584f512be) (w 0x15e1988989140a 0x10d44f88c791671 0x3a407a407d803e 0x257c36a8057086e)) (q (w 0x20040b784f5121e 0x23ac45c801f00fa 0xcc438d8115110a 0x5c06f889a80af) (w 0x21b40008331137a 0x15c410407d8092 0xb446d800100fa 0x5c44d886d0092)))))) (q (q (q (q (q (w 0x5e08f80fe8003 0x242c27784590de1 0x262450289f510c6 0x3a4275402d8662) (w 0xcc438d81731152 0x15e1fa8ae08093 0x203ec45d1519 0xacc64440a58566)) (q (w 0xe4a066c0011962 0x2002036c45100da 0xab46598e5712be 0x241426c87df0556) (w 0x7c330890b0002 0x177c1a88a84803f 0xaac15689011966 0xa343aa80010566))) (q (q (w 0x7e066801f0cc2 0x33645d98c1900fd 0x32cc1c683950612 0x23b472882ab055a) (w 0x7c46d80011176 0x17f46f68620819b 0x37e29a85310916 0x22ec47682b1155e)) (q (w 0x294000801f11b6 0x7c46d80cd1a06 0x2f2c00f8348819b 0x7c73d88da81ff) (w 0x198c2bc828d0eaa 0x240200fc0cd11ee 0x32ca00fc01f014a 0xab4155859d085e)))) (q (q (q (w 0x3fc06680010566 0x74a000c01f120a 0x1904000401f846a 0x33632287ca814b) (w 0x299207fc37f125d 0x37429841078c1a 0x29ba0a7c001024f 0x26343e641518766)) (q (w 0x36442e5417f8a62 0x5fe4c0817e846b 0x11e412fc3cf00cd 0xc965388bb885eb) (w 0x1f6c497837f0199 0x1efc26183bf064a 0x14c42768503096a 0xbd43e887e10cba))) (q (q (w 0x1f3c23f845302fe 0x33600085350fae 0x33419acbed0a61 0x1f6a066c17f0fae) (w 0x190432e87d1064a 0x126c3f084c3077e 0x114c23f80cd16ae 0x1f5c0bf82f50a6a)) (q (w 0x14e437540cd8f9e 0xd1632287da85eb 0x1c941a4c6430001 0x1f6c29884ed0b7e) (w 0x1f8406687dd0c8a 0x100c1a88f02879b 0x195c28c80dd107e 0x1f3c3eb8535155e))))) (q (q (q (q (w 0xf3629883cd019a 0x103e2138bcb0915 0x197c1bf816f131d 0x14c42078e510f7e) (w 0x1f3c3eb81270002 0xf343e581150f92 0x14d4209c0cd0fba 0x14d428c853088d3)) (q (w 0x3343e787d708d2 0x11b423d80de88d3 0x3343e787d708e6 0x11b63a187be81bf) (w 0x1f2c08a87c91682 0x11be23487e1079a 0xfb44bb8e530ae5 0x2abc245447b87ce))) (q (q (w 0x1b4c237848108f6 0x1f5c00082cf0d4e 0x198c1e687cb0f9e 0x4543e484690fc2) (w 0x49c06687dd01be 0x5943df40df81be 0x11cc0c88c19046a 0x1a9c340853101ba)) (q (w 0xf343e587cf0fae 0x37c23487e10cc6 0x11b2066c0cd0fba 0x1f3c3eb84731832) (w 0xf343e581150f92 0x33400084690fc2 0x33629a84130a62 0x24bc4c784df13f1)))) (q (q (q (w 0x1a7206fc60d059e 0x1f120b2c4ef09e2 0xf367238597180e 0xb92209c26512b5) (w 0x1b0452682cf059a 0xb96353865b0826 0x2572234c2bb1bad 0x149429084cf1822)) (q (w 0x1c8430688670c62 0x1984146877f0eea 0xac458c87c688db 0x11be32087db06fe) (w 0x416780e3131d 0x1f2c08a87c908de 0x7540b1818b022e 0x19843e280a103a6))) (q (q (w 0x35a071c5970fa6 0x1f7422e83310e0e 0x2ac08087d10582 0x4dc0ea81d10102) (w 0x19843df8f0701c6 0x28dc50040d78fa6 0xfc2498707022e 0x26c22e87950662)) (q (w 0x1f62071c7c10cc2 0xfc08b8adf12da 0x158c54287e088df 0xccc22883bf13da) (w 0x25143ec8225063e 0xfd423780810382 0x1cec249871b09d2 0x1e2c3ca83310da6))))))) (q (q (q (q (q (q (w 0x198408a87c90d4e 0x38c3e881790fa6 0x38e3e081790fa6 0xf3407182c10fb9) (w 0xac43e340e381ae 0x11bc27980e288df 0x3343e940e38fa6 0x1e94045887688df)) (q (w 0x1ef40f188dc8117 0x4543c8447b9046 0x89419d87d88933 0x339429444b19c2a) (w 0x340c33e450d8a1a 0x1e6c29882010a2b 0xa5c25f85e90a8a 0x235c47288b3022a))) (q (q (w 0x28d2100c8fb0cc2 0x148614b82010cba 0xadc6ed8c4f19ed 0x148432e88ff057a) (w 0x223a290c65f11f6 0x148413285898cc2 0x169e32e88be8b3b 0x172e10b8211054d)) (q (w 0x1dc43e680dd17d9 0x179412586c48b9b 0x169c08a82db072a 0x172c23f84b5057a) (w 0x14c44c685cd0b4e 0xa5c15b89810a6a 0x20fc15a89b48bfb 0x1dc428c80dd0806)))) (q (q (q (w 0x2a2c29a8aaf0a62 0x197c3dc44038a82 0x17f62fe84028c37 0x12fc310c5e90c8d) (w 0x17f453b865f1132 0x37e2290c52104ca 0xaf44d285fd8cc2 0x16743c489db056e)) (q (w 0x197c45b45218a42 0x191e33088d48b3b 0x17f2331c65d0fc1 0x3b3233ec387070a) (w 0x21e2341c9551226 0x2552346c1150cc2 0xa9c3cd8e0b142e 0xccc17f8d4d1b3e))) (q (q (w 0xb142908297022a 0x221a347c2b7057a 0x1a3c1ca46998cba 0x1b5608f80cc8d1f) (w 0x100e34784030f11 0xdb43f880fb14f1 0x100e20180fb822a 0x17f2347c1150d31)) (q (w 0x255234cc2bd0522 0xb3c1b286d91352 0xa4468985fc8db3 0x276c29086d90002) (w 0x19f42c483790d1a 0x296c34c467d857a 0x276c33e86470b1a 0x19f473589da8cfb))))) (q (q (q (q (w 0x1a6615b85fc8cfb 0x23e233ec67d057a 0xaf416d46d98cba 0x382c6cf879a8dd7) (w 0xe1c1c286eb057a 0x11e422646eb822a 0x20446383f50ddf 0x1fec36b81a70342)) (q (w 0xe541bc838d1c7a 0x382c1a888f3112a 0x1e6c29082b7057a 0x19f425f85e90a8a) (w 0x33dc386c297022a 0xadc15e8e0b06a2 0x12fc2f485450f36 0x1cae14b81150cfa))) (q (q (w 0x21dc1fa80810ddd 0x5bc0d381a10dae 0xe141c688710fd6 0x35341a8839506f2) (w 0x148439582251102 0x21da0d0c1150cfa 0xfd41fd83bf1512 0x21fc59085b10aca)) (q (w 0x1b5e25f81151102 0x1cae4d28d951bc1 0x10bc65b86490dfd 0xfd41df8a890e56) (w 0x16c42d685650aee 0x294c25f85390d06 0xa6c35d873b0d72 0x1c3437583948b63)))) (q (q (q (w 0x8042d88e0b06a2 0x1aec529873b0dae 0x1e6c0d0829b0d72 0x45425f85e90a8a) (w 0xadc15e85d5052e 0x318a0d0c5210cfa 0xddc1df8d470006 0x345c1fd81630886)) (q (w 0x197447f4201822a 0x274c3838200897f 0x23414e86b90d7e 0x14cc27687ef05ba) (w 0x169c08a824b0bca 0xb041ca84bf14aa 0x190c2a2867d0a42 0x100c14b82bd05b6))) (q (q (w 0x11e419f42018342 0x36542b282dd077e 0x1ae435d8a530e76 0x1b6411289550a72) (w 0x148432180010402 0x68425f868f0cfa 0x166c20f85328403 0x14e40a7440388f2)) (q (w 0x294c20182dd1b2a 0xaf436c89550d72 0x12fc34785210cfa 0x2a3c68b44038342) (w 0x14c42d384ed1832 0x23414e86b913a6 0x295415b85cb0a42 0x80453b84bf0582)))))) (q (q (q (q (q (w 0x19f42018b6b0342 0x11e421085328403 0x684201820105ba 0xa5c3f741a18cfa) (w 0x100e6ff83a88403 0x107e1fd865f11f5 0x922210c9a90539 0x6842a080c7052e)) (q (w 0x23420f892a897f 0x114c5a081910c0e 0x12fc4da82150a6a 0x6843c4859d0a42) (w 0x6842988788883f 0x33ac194848a897f 0x12fc29a8aaf1a06 0x1e24063841f0a82))) (q (q (w 0x8544e143298342 0xe5220fc2170422 0x12fe4da89c31542 0x74a290c1a10a82) (w 0x14822cdcab30326 0x684194861b056a 0x684194861b0576 0x45438783348343)) (q (w 0x5fc0d08641052e 0x26d415a840e8653 0x14c429a883f0a32 0x6843208329083e) (w 0x77c42f43299516 0xb3c0524335823e 0xccc1ca838514ee 0x1a3c0d08321063e)))) (q (q (q (w 0x2a7220fc9910652 0x7440b1853109da 0x1aec4e9841f022e 0x295419a8a7b0d72) (w 0x1a3c33185410582 0x260416e43358652 0x295419a829f011a 0xcd619485410582)) (q (w 0x375220fcd530a69 0xefc08b84410e06 0x179425a8573098e 0x14d4000845308fe) (w 0x29dc4c082dd011a 0x6842d386450c82 0x2954331868f0676 0x86c29882170652))) (q (q (w 0xca434782250db2 0x2f82290c3350582 0xa5c08a85b30bc2 0x1a3c11286d90342) (w 0x1b6a2cec329066a 0x2a3c418837f00e2 0x14cc59284ed1006 0x85c2d382cf0bca)) (q (w 0x23bc45e86630d1e 0x163c3228a770652 0x4111821d03e2 0x1a3c11286d90c82) (w 0xca40d082c114aa 0x19d4076836680e3 0x974131864b040a 0x289c14e85f70be6))))) (q (q (q (q (w 0x1c2438086c10d02 0x29dc16785370e16 0x4545f0868f0002 0x8740f8821b05de) (w 0x190447788bd0446 0xa5c34782250db2 0x11e454182dd08a6 0xb0419a80710bce)) (q (w 0x148419481a10b3a 0xca42a081a10c8a 0xd6c55a82a680e3 0x1c6194811500e2) (w 0x1c419482bd0a81 0xb6c61582a680e3 0x2c2469940ed856e 0x1b6c38d84e70926))) (q (q (w 0x2a3c3208001149e 0x30ac72b8379061a 0x3b453b82c10d1e 0x13b40d08541057a) (w 0xa9c038834f0a62 0x150415b8541057a 0x9c4f1815c81db 0x36c1f78043000a)) (q (w 0x2fa4298853513d2 0x1c4076835917e6 0x27245f783bc80e3 0x198445240ed9a26) (w 0x2ddc0768698854f 0xa9e2ab8071054e 0xb6e1ab83510bf9 0x158a16ec0710c7a)))) (q (q (q (w 0x16241df82cf0e7e 0x191c11286451762 0x68416e85770b1a 0x415383b70d1a) (w 0xb7603885fd0c3e 0x124c2b187390be9 0x45d884c7077e 0xc341678588861b)) (q (w 0x163432382250c8a 0x1c434681a10aee 0x415383b70c16 0x187c16e81170c7a) (w 0xb7603882db0bfa 0xedc10986410c49 0xc3415e82dc861b 0x18ea0d0c1a1054e))) (q (q (w 0xadc0d0807105b6 0x1c44ed80710f12 0x68615580ca80e3 0x1c406582b30a81) (w 0xb6e03889ac854f 0xab416d82ab097d 0x1c615380710196 0x45443b8d5119e5)) (q (w 0x308c21a8072854f 0xcc44de8c3f0102 0x624411800502c6 0x1ef2039c0710ab2) (w 0x7740ed88dd1c9e 0x62441180731006 0x247c47c4073830a 0xd41c9407380e6))))))))) (q (q (q (q (q (q (q (q (w 0xb6e05c8e85006b 0x1d3c478807319f9 0xb765718e830172 0xc3617082ab1b15) (w 0xb741868e1706ed 0xb6c3a7407380e6 0x1c4023837085b7 0x113c2f28d22808f)) (q (w 0x2cc02383cf0ada 0x190c322854505b6 0x23fa023c2dd00e6 0x249a039c07116a2) (w 0x29342d588490c9a 0xb6e03883fb0cb6 0xf0c37483e30649 0x29841358caf0d66))) (q (q (w 0x1c43c5873b07f6 0x13b44ef88dc84d7 0x13c68b8ae100e6 0x125c24a826b00a6) (w 0x16ac2e185c505b6 0x196c530871b149a 0x23fc29c83fb0662 0x23e432180010c8a)) (q (w 0xa5c1ae88ef117a 0x1ce0388047119e 0x49e0008e4f024d 0x9642d0825702c1) (w 0x1c404d802e84af 0x9660f587c4805f 0x2caa16eca111979 0xa445c9430d80e2)))) (q (q (q (w 0x10ac03f43298526 0xc1e18483070372 0x1c427c85c71259 0xd9e35e8836866b) (w 0x8942ba8943118d 0xd9c18f80310066 0x6240c581171322 0x15140e981d50f16)) (q (w 0xe5419980810c86 0x23478b43e380e2 0xf8e1f182b71bc2 0x58c27d813309d1) (w 0x376c1fd8cb90272 0xad46f08011000e 0xa9c08a8ec907c6 0x14cc469413380e2))) (q (q (w 0x1d6c534845308ba 0x143c27d84e90e32 0x8540b181830f1a 0x74c1fd83bb0772) (w 0x23940468f171696 0x2040998215118a 0x13ec58285e28267 0x4cc1bc83890f1a)) (q (w 0x376c6f08b4b0102 0x27ea1f1c2bb056a 0x37841f18cb704ca 0xaec5a58ddb0b7e) (w 0x2ab21f1c071056a 0x1c455c82cf0532 0x32f432283e28857 0x3784046809b1e2e))))) (q (q (q (q (w 0x32741c3813287c7 0x834099c3e3056a 0x2c1405a43e38426 0x9944b1821d152e) (w 0x1edc1f187a7097f 0x24c04c87b10f52 0x32741418081011a 0x1c410982a7056a)) (q (w 0x20425f888c8127 0x2324461889f193a 0x1c43d68085010e 0xa0c10680930266) (w 0x21610982a7056a 0x45c21540878c82 0x2040e981d502c6 0x432287a70127))) (q (q (w 0x84c153808d010e 0x21e04282b5193a 0x432280931119 0x84c1538641193a) (w 0x21615a8087010a 0x21e4e48a8b06bd 0x208a099cbfd0c79 0x182400042a79a4a)) (q (w 0x12fe2f4854487c7 0xbaa27cc6030001 0x17a425042eb8bd2 0x148603885288943) (w 0x18c2294c0710c5d 0x126c000454180e2 0x151603885dc8937 0x176a2c4c0710ca1)))) (q (q (q (w 0x1c4329458f80e2 0x14ae038852a8b3b 0x1952293c0710a4d 0x1c42ef45a780e2) (w 0x16ce03888528b63 0x2a9a2a1c5e90a85 0x1c443145c38bd2 0x172e03886ce8b8f)) (q (w 0x22edc5e91761 0x1c414645dd924a 0x177e0388868851b 0x1e2a2fec0710d4d) (w 0x1c4437460380e2 0xcc603883308c0f 0x2122304c0710cb5 0x1c4451461b80e2))) (q (q (w 0x189603888a88c3f 0x2eca0cdc0710335 0x1c43b7462f8bd2 0x19062f48bf88c63) (w 0x1d42321c5e91795 0x17a441f46478bd2 0x192e038890a8c93 0x17e2185c5e90615)) (q (w 0x17a465d45f98bd2 0x19460388b508c9b 0x249a329c0711231 0x17a4674465580e2) (w 0x1976038866a8cb7 0x36b232fc5e917a5 0x17a46ce46618bd2 0x19ae038892c8cc7)))))) (q (q (q (q (q (w 0x16a233ec0711261 0x1c44ac45a980e2 0x146e038851a8d07 0x25b2346c07112c5) (w 0x1c45a3468f80e2 0x1a9e0388ca28d33 0x219235cc07112f5 0x1c44c346bb80e2)) (q (w 0x1afe038898a8d7b 0x263a367c0711db5 0x17a44a446d780e2 0x1b6e03889928db3) (w 0x1802374c071134d 0x1c411746018bd2 0x1bae0388906845f 0x2211c0710845))) (q (q (w 0x17a417346918d22 0x37606e800085cf 0x1e52247c071091d 0x1c422346ff80e2) (w 0x1c063b48000888f 0x201a216c5e90859 0x1c450247038bd2 0x1c3603889108e13)) (q (w 0x238cc5e91a35 0x1c44ec472b9a26 0x1cfe2f48da88e73 0xd0a3a8c0711571) (w 0x1c4262434380e2 0x1d6e03889b6898b 0x29823b4ca5f0001 0x1c44fd476d80e2)))) (q (q (q (w 0xfe038803e8edf 0xcaa3c4c5e915f5 0x27e2195c0710bd2 0x17a4581478b80e2) (w 0x1e4e2f48af88f23 0xcba3cac07113fd 0x1c43c7432f80e2 0x1eb60388a6a8f1f)) (q (w 0x65205ac0710169 0x1c4296419580e2 0x11de2f484768a5b 0x2bba30cc0710c31) (w 0x1c458c47bb80e2 0x145e03885168f7f 0xfc2382c0710e09 0x1c41ed43f180e2))) (q (q (w 0x1e8603887a087b7 0xb23e2c07112fd 0x1c4597402d80e2 0x1f3e0388a0e8f8f) (w 0x23efca750001 0x1c407a464f8c9e 0x40e2f4810281eb 0x20ca024c0710091)) (q (w 0x8d400047ef8bd2 0x8d603883248003 0x103a192c0710c59 0x1c406f440f8bd2) (w 0x104e038841281bf 0x1432172c07105c9 0x2644301407180e2 0x2f1c250450d8642))))) (q (q (q (q (w 0x17a624986fe8943 0x1184373462d898e 0x1d4c41b872f0662 0x2bc05d8965002a) (w 0x33d40e98a0d0102 0x1dfa373c2b30c8a 0x199419847f1851a 0x4e40b1866589f6)) (q (w 0x71c41b86450ea6 0x1b9c0c48cf50316 0x13ac4e986068dcf 0x201e66f882a9003) (w 0x13ec1bf85a906d1 0x9e4611436982de 0xc32057c003015e 0xb3c286427988ba))) (q (q (w 0x208616785ca8b53 0x20ce30485391c85 0x1dba41fc8c71192 0x16dc41f825b0b7a) (w 0x1662422c5bd04b6 0x14bc46b45998e32 0x23fa38cc72509e6 0x16f42aa87190072)) (q (w 0x10a442285d106de 0x18842db828f142a 0x1b042fe40398b6e 0x16f615985ce8853) (w 0x17462f082a30add 0x9f401c84bf0b9e 0x15ba38cc5b7051e 0xe425f89830bc2)))) (q (q (q (w 0x1c642e782750006 0x178608a828f0b6e 0xe425f85d104fd 0xa3c2db85e10b9e) (w 0xa3c2de827c8073 0xe601c83490b6e 0xa3e44b86531129 0xb2c73a82fb0f15)) (q (w 0x358a2dbc5fd0d02 0x3b3443845bd8af2 0x35fa2e7c897112a 0x26cc44645d18b2e) (w 0x20722f0c899111e 0x32a38cc7fd03ba 0xb3c05a48458562 0x18c63381929093))) (q (q (w 0x213e388812f03a2 0x301c72385971055 0x7ac40587a510a7 0x1934263485f83c2) (w 0x219628080fe90c7 0x21e21f8c3f10a51 0x21b60f488698a62 0x1fac0f482b50f49)) (q (w 0x21bc61e8a2a90df 0x20ac0e881d501e6 0x79c3e48d5d1ab6 0x77440581e90f4a) (w 0x1c42437c7eb10f2 0x774405886f0142 0x79c3e481e90f4a 0x21be3f58aaf10f2))))))) (q (q (q (q (q (q (w 0x5bc2c8819b0149 0x21c43bf871b0d02 0x30dc14683310bfa 0xac461e8857072a) (w 0x140416082b50576 0x221629887eb10f2 0x22143e481e710d1 0x21b43d248858fd6)) (q (w 0x142c436c7eb110a 0x36c61e81608a17 0x24bc06e40db856a 0x14d422987c4910b) (w 0x21cc414850f0946 0x220c437850b10da 0x221c6a882ef0582 0x1f162858d51010e))) (q (q (w 0x1e940f287110f91 0x142a437c7eb0f8a 0x4ac337489b8a6a 0x34c4f4834f025e) (w 0x1f24437889b17d2 0x21b43e287a503ca 0x36a069c50b0fd6 0x21f429a8481097a)) (q (w 0x76c3d2886d10ea 0x1fac28581d90f92 0x3542069c0d31016 0x56206dc0d31cae) (w 0x4ae5ad82511ab6 0x4ac40581e310d1 0x1e940698395185e 0xbb461e412b81b6)))) (q (q (q (w 0x1312095c0d30256 0x1772176c5bf07f6 0xbb443f88810c5e 0xaac42b808d126a) (w 0x5844dd8c3d110e 0x122c1f683e707de 0x114c06d87a51106 0xbb643b812b084e)) (q (w 0xfbc0b082b71879 0x34c1768a450912 0x109c43e887501b6 0x395c6a642ed8256) (w 0xec4248448981a6 0xbb46498489084e 0x36c069887510fa 0x26fc41542ed8256))) (q (q (w 0x3904213c7791816 0x14d443c81e31016 0x34c06d87a505da 0x12460c0866e8913) (w 0x14d443c81e31016 0x36c3d280d305da 0x74443180dc898b 0x202c24484c51ab6)) (q (w 0xbb429a887903c6 0x4ae06d87a50256 0x220c58089351a0d 0xd646a688870a62) (w 0x20ac08680db072a 0x4ac0d281a30212 0x12440698d5b03a2 0xfd406c42ed81a6))))) (q (q (q (q (w 0x30c438806f02f2 0x306c4ea82ab1972 0x13b40d681ab034a 0x424086853117d2) (w 0x220c230808b0256 0x202c0f18879148a 0x21f443a80d305da 0x36606d87a510ee)) (q (w 0x69610d8429053d 0xaac42b80c3006e 0xf9c1f78c3d02aa 0x14d40d68c19072a) (w 0x78c43c808b0a62 0x21f443a82ed1016 0x36441580db0f4a 0xde069812b0212))) (q (q (w 0x43c43a887d1639 0x36601b80d30256 0x21e40f184271015 0x4ac084803701b2) (w 0xde06980db0f4a 0x36643a887d1ca1 0x36e29a86410cb1 0x36c2988c9501b9)) (q (w 0x36e069887d10ea 0x11cc55183791109 0x14d444384ed1832 0x21d443e80db0a62) (w 0x21e206dc03701a6 0x34c06d812b90be 0x306206dc0370f92 0x21f429885350c86)))) (q (q (q (w 0x219a0d5c0d310ea 0x221c0d5887909b2 0xe341ca833306a2 0x36c01b87c901a6) (w 0x1f2409580d28357 0x214c069412b806e 0x7540528a3085db 0x2c3c660882b184a)) (q (w 0x36c06981ab10ea 0x42c03f8503083e 0x30b41848cd905da 0x34c43a887d071a) (w 0x4ac06d8213041e 0x1e9406c812a81b7 0x1f2406d880b03be 0x16ca01bc0d3006e))) (q (q (w 0x325429840d38102 0x36e34f85fc81b3 0x3064239864301b9 0x14d443e88750a62) (w 0x223c666865c8257 0x83e046868e8357 0x1a3a176c1690dad 0x2c8c46a43e78102)) (q (w 0x109e3218598883f 0x200a214c0890d1d 0x2bac75d447382de 0x202a244c4bd02ba) (w 0x32248c8710db6 0x1cc2262c34f06aa 0x52285c83b03ba 0xe522ccc83b03c6)))))) (q (q (q (q (q (w 0xc2400645dd898a 0xfa32cc395049e 0x34e444747798856 0x11602284c28f8b) (w 0x304c0ea86671075 0x1f5c0f587b28f93 0x4dc52147d791a6 0x215e783881490a7)) (q (w 0x7a678b81e90f19 0x3924339821d053d 0xd8414e41c18382 0x14ec57985f286c3) (w 0xd841b2868304ba 0x89411186750e66 0xc840ba81bf02e2 0x1b0416787790b96))) (q (q (w 0x1d9c2fe86810da6 0x32042f941718c06 0x1ccc17b82fb18ea 0x97413186750382) (w 0x6f405a86d70ea2 0x1d9c0b881250246 0x17f430186c10da6 0x134434c4171859e)) (q (w 0x1dfc2958521195a 0x19943a941758e42 0x3ccc2bb8278837b 0xd441ca82c114b6) (w 0x9e63b386028383 0x10a01ec03d02b1 0x4346aa81b10762 0x17e02f8271001a)))) (q (q (q (w 0x169a1b0c4f311b9 0x1fc453143658efe 0x1a0e2df88328763 0x154c1dd85c311e1) (w 0x15542a9897c8777 0xf8c1a482e88b87 0xba62ab8551042e 0x1d543b88bf711e1)) (q (w 0x29447285bf051a 0x1ecc235861c8e67 0x1ccc4708be10562 0x239414685530aa2) (w 0x18761088115014a 0x32c5f08b231c15 0x1b0430e88e90566 0x21f42a985510bfa))) (q (q (w 0x85c08a82151126 0x187605288e50422 0x11ac27e8c110b61 0xde43d9892f0b3a) (w 0x183419b83950562 0x229c41e833318da 0xa343bf875510fa 0x397a27ec1150c3a)) (q (w 0x382c3b888f10cbe 0x13f463a821b0ade 0x1dd443e85530aa2 0x1b4c30e8893051a) (w 0x85c08a82150bfa 0x93451744fd8422 0xc841998c6d13da 0x2f84705822518ea))))) (q (q (q (q (w 0x154c2a884fd0196 0x224c43e861d059e 0x1d9c39d85fd0da6 0x85c08a82150c06) (w 0x75440c424d8422 0xc840408089022e 0x1ecc70582250d1e 0xacc16080cb17c2)) (q (w 0x17f4369824d11d2 0x1544449861d059e 0x84408a887d0aa6 0x32e2126c217042a) (w 0xe240c189c70f8e 0x7a40db87d7044a 0x32c5f08b3b1c16 0x179c15984530582))) (q (q (w 0x21f42aa85530aa2 0x844126851d022a 0x198a0dbc217042a 0x6dc474873d0ee2) (w 0xd2432288e509e6 0x85c10a8211049a 0x31dc1108672836f 0xdf41bd82691c92)) (q (w 0x19f430f831b0b96 0x21f4453883d0a8e 0x5e408a85fd0da6 0x14cc22988aa849b) (w 0xf8c249848309da 0x274c2ab8551058a 0x234c2e188e90c0e 0x2f9c1264269836e)))) (q (q (q (w 0x5e431082690cfa 0x1c92126c5a306ba 0xeec0db88d30782 0x32f412688930692) (w 0x16fc10b82150422 0x6dc46985c311d2 0x9a608a870e849b 0x198c1bc8b710a81)) (q (w 0x84410b80a50dae 0x1914449887d042a 0x454146877511e2 0x1dc463b83bb0af2) (w 0x234c05285c311d2 0x19144498179036e 0x84465e824d11ca 0x3752126c217042a))) (q (q (w 0x1a3a1e0c6d717ce 0x9a4705824d0126 0x85c1088215052e 0xeea049c11510fa) (w 0x224c32288e50b7a 0x382c39d82250126 0x85c14b82690c06 0x45443e82150422)) (q (w 0x6dc46985c311d2 0xeee37380ca8127 0xf0227ec24d0126 0x21f41e0c5fd0da6) (w 0x75408b898502c6 0x45404980cb0176 0x24e27e8893049a 0xba426085ff18b1)))))))) (q (q (q (q (q (q (w 0x45405d8ab103aa 0x9361268093014a 0x170c47480930e65 0x9a470581b711a6) (w 0x85c1088215049a 0x85c3b8835a8127 0x1a3a10ac1150422 0x15e44f6830d0872)) (q (w 0x180c39d822518da 0x24c46280cb10fa 0x2dbc4f64217822a 0xc7c31f8117049b) (w 0x1cec10b8333042a 0x8942fe86030da6 0x85608a80cb10fa 0x179c243820f0f65))) (q (q (w 0x45443e85550aa6 0x24c46281b711a6 0x83e065821511d2 0x154c1078be111c1) (w 0x83e10881150aa2 0x234c1dc83b50c2d 0xac42ea8093036e 0xacc1074093841e)) (q (w 0x6dc04988e8836f 0x6de4ca852a8127 0x24c0a8895312f1 0x28c4a8844a841f) (w 0x85604485b28423 0x1f7a10bc1790ab9 0x9a62ac879115aa 0x6c210bc21715b1)))) (q (q (q (w 0x223a174c06100d6 0x24c1084217842e 0x16cc04084508423 0x20744f087b6876b) (w 0x1ebc279852a8773 0x114c1fa81b689fb 0xac0198a2d08a2 0x151e40a81b789e6)) (q (w 0x6de08b81b7042d 0x1304015845107ea 0x4540a1849f0a8e 0x1546322849301fa) (w 0x154e5038b1509cd 0x14ae2958141111d 0x85c44784e1149d 0xde429584f310f2))) (q (q (w 0x274c3908553031e 0x1a5c34a84531332 0x124c14b811113ca 0x20bc2798342842f) (w 0x85c0658b291076 0x176c25a84b90c8a 0x34e069844e842f 0xd0e22484531675)) (q (w 0x85c40a86fb0812 0x11440318b58842f 0x166437d44098812 0x85c62184090a57) (w 0x45408b85510262 0x176c25a84b901fa 0x20ba10bc4c1014a 0x20ec27981410c8a))))) (q (q (q (q (w 0x124c08b81310df6 0x19140db414181fa 0x1304015845107ea 0x4540a081430a8e) (w 0x35a20a0c49301fa 0x5e4167848306f2 0x13cc322882f031e 0x4c437d883b0a16)) (q (w 0x50401b84b90926 0x29426085db096a 0x2b4a0dbc0fd022a 0xe24012440987ea) (w 0xac2048450804b 0x45407e81b70286 0x2002204c4930982 0x151e1c481b302c6))) (q (q (w 0x5e4527899709d5 0x151c0c7888f06f2 0xfd42048815065a 0x6dc0a1802b08a2) (w 0x3f42498141006e 0x176c25a84b9022a 0x85c56284c1014a 0x78c0e441418982)) (q (w 0x6de3dc88d9165a 0x1ed446a81e30429 0x1bec0158392842b 0x85e0a084c101fa) (w 0x1392204c06d0551 0x124c279854790b2 0xcc438d88150982 0x2cc34780ca8aa3)))) (q (q (q (w 0x206c10b85510102 0x24a210bc1151016 0x156460089e715aa 0x15461d184c100ce) (w 0x59417883630d85 0x139418f832101d6 0x1db438d86d309d6 0x2e9429b83310bfa)) (q (w 0x86c1fa83d907da 0x124c13489451252 0x156440a880f102e 0x32a134c3a30936) (w 0x15dc18641a5834a 0x2b940d2857307b3 0x207c2a882690102 0x3f408b849b1472))) (q (q (w 0x50440e81151016 0x85c260806708a6 0x20720d2c0930746 0x15dc37084530706) (w 0x19c0d284bf0ada 0x130408a83a3042e 0x12fc37040678282 0x85e0368c22834b)) (q (w 0xc8c0d282410166 0xac46288240834b 0xc45a181a51416 0xedc0a084bf022a) (w 0x1022018c4c10bb6 0x27ac34941a58166 0x16c22842418222 0x33320d8c1b105d2)))))) (q (q (q (q (q (w 0x2c540e584e70856 0x72e12080370362 0x1c6c0e580631575 0x6940658331137a) (w 0x12e40338493022e 0xc426085db096a 0x34520d2c1150282 0x20bc29c8603059e)) (q (w 0x2c3441587530e3e 0x3f424981a50816 0x28cc26085db076e 0x4540a084bf0062) (w 0x19c08b83b4834b 0x13042ed83b70816 0x9419641cb8282 0xac098844b093e))) (q (q (w 0x19546a48662804b 0x82c38f850b0a72 0x50c3a982070412 0xe8c20581cb004a) (w 0xedc07e80670926 0x13042ed84b50972 0x50425f80311466 0x6c2012c1a5022a)) (q (w 0x28c2a34031830e 0x1c6c0188c43140e 0x114c5a140318662 0x58c0d88a070e72) (w 0x69401280310c4a 0x176c1db84b9096a 0x5042608493022e 0x1041de402580ce)))) (q (q (q (w 0x28c108840500c2 0x69601283488063 0x84403b804107f1 0x24c1d189510146) (w 0x28e08b80d28083 0x20408882170195 0xc19885b3137a 0xfb427c8ba481a7)) (q (w 0x34c2ac80b31252 0x24c24d83a312a2 0x32c06d811081a7 0x694051895101a6) (w 0x126c0338141022e 0x4541d184c1004a 0xb943db40a38126 0x1e9c3d487b10f3e))) (q (q (w 0x235c35b888e81a7 0x6dc06981e30112 0x361a06dc331137a 0x2cc61082e9021a) (w 0x36c06541a58126 0x114c4a88c43034a 0x83c0338141022e 0xe8c26080250936)) (q (w 0xdc07e80030286 0x36e04981150146 0x8540db842901a5 0x26f462181a50196) (w 0x36c12f80310662 0x83c0338141022e 0xe8c26080250936 0xdc07e80030286))))) (q (q (q (w 0xc604981150146 0x84402084050a11 0x101428340418746 0x36e24187a681a7) (w 0x22446b8967111d 0x1c6c36080db03c6 0x308406583310bfa 0xc4276804101a6)) (q (w 0x126c03381410926 0xc0a184c1004a 0xd2405180fd022a 0x4c424f4031804a) (w 0x2041c940418b32 0x3f408b80410b66 0xc403381410982 0x311c212840a8083))) (q (q (w 0xc40a080270056 0x126c1d1804112a2 0x20ba013c093004a 0x9c21180a38692) (w 0xc403380fd022e 0x13042274027804a 0x126c1d1804112a2 0x28a033c093004a)) (q (w 0x1d4c38f848f04ca 0x32c03380810056 0xc42a8814101fa 0x9c01b80250936) (w 0x2b41c94025822a 0x5040188041004a 0x258982 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1035949424625729650),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,86441110935733452277014553),(15,465519862299957406928664150155),(17,7261360160768999016160686343028808),(18,1008922328900550807),(22,123314123386399516724035609),(23,355810211233259546),(26,8634008563437687357575),(27,12214255649),(28,15906488491),(29,6789090952341408063623),(30,6789163011584847675527),(31,17044175241230),(34,7748569343253120401548),(35,9150517408498885935224),(36,40684077965331),(37,102816686415900),(43,190229135499290),(44,129660024460957366941220875),(47,2542589876209045947158313298837071281978957958),(54,1053956125547126926),(56,106391228158818840012849184),(57,9150620991290315456632),(60,711654513233231905),(62,508960089508675613),(63,66498447197157976588845200),(66,113261307879439),(67,136904298635409),(69,7600878292668978028559),(73,229),(82,1925234),(83,1040445877024596103),(87,8671005642625087955083),(90,481917599077490714),(94,1026919682631073959),(97,927837191354318991),(98,1026919683100868776),(101,1425454),(102,15100739608),(104,9187559508286712832153),(107,8264843990136363687960),(108,1026944423991722141),(110,14832746610),(111,544998780857442359),(112,3579028670707583410198),(113,8264825971883792146456),(118,9187564041575570358453),(120,544757393989323757898312097932),(122,247607957310063220878708228110),(125,1548467),(127,544998783004925981),(129,950359589014364275),(130,8296213649545309759541139105619982),(131,544998784414605372),(133,815238954265763984),(136,86445058939785592957034518),(137,4868357728522233254449997796343838),(138,183),(147,15100682354),(149,123707273224246),(150,74962293200719307437859016),(153,13208990254245236752422),(154,8855495627750747005067),(156,842260551895662620),(157,11437814574651831443511),(165,932356183070220359),(167,15101182066),(168,8892357578055988297867),(178,14315123814493904764994),(179,70726329902555008782991400),(182,13651113095330943262770),(184,2332724712377252161974813143080991),(186,560804616641828504382578281631593993076761),(191,16175120609),(198,86871888846983),(199,66497856892332722047058066),(200,8412728724089973891266),(202,544999332492271641),(204,675590526942658574),(205,14021083914121372983325),(207,517249304646302032736186992203681981857826),(208,1417262),(211,481928594797707293),(213,8264979100319846187040),(222,70727547518295751067410458),(224,616548849213525716731762958369),(226,1288047087694594070),(227,7637740263871517638790),(228,1288047087694561294),(231,12987016787981905428497),(244,54408008319310177917214753),(247,80273610948643),(251,199027308748835),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(256,1040455772629549103),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(266,69521499417760624013467670),(268,107214464712872),(277,194071386480720),(278,127008761045161),(279,66527433523256),(280,193520556769312),(281,837768498012889146),(282,58829241442374),(284,9150427321111833264248),(285,819750800968704134),(286,14020534388105281364028),(287,1035927981128999046),(290,7302553858654636807934968194465862),(291,1116978477213294620),(292,1121528260960043152),(293,70126220807211690409509038),(294,13208544363248182157350),(299,9150666052577034182804),(300,45944568216195854193926161),(309,9774940824157369107820706218047308518519583424522),(310,10994736874783114616842),(316,371),(317,102266259726495),(318,1053944579064430763),(319,1053937981860438154),(320,579425458483194356600140841094),(326,413),(327,70730646787462470421659686),(339,9150296712870456139806),(362,1338782651207984607975840436797446),(363,11289920813158069854226),(364,282270278373146871828672757766),(365,517972787597033551),(366,445710404151797989648034963489),(367,91282164170820652770910246),(369,74959267587867864047075448),(370,2292177234606626555610944575389727),(371,8486430097902803140723),(373,819754100241612915),(374,4243021385370123362333),(378,13355960685452451438671),(382,203417369329699),(384,1035951623313670344),(385,56826413419416140163268748),(387,66498631651092863611281552),(389,9187559539075991535731),(390,7584153680),(392,1711434386572271645),(402,114861530212025706394124345),(403,114363102224523),(404,8117522254520862875800),(405,70730646958599258543751206),(406,8264852999535111446559),(407,481938491744444433),(408,428),(410,7785553997),(414,1171591),(415,74962293200719307437891782),(416,927843788423544859),(417,932356186828447776),(418,102814538612760),(419,13208337187767570735142),(420,1532018),(421,12765628829252417183775),(422,70730425516644616888909871),(425,136905573703833),(431,1121520016502046865),(432,136354475212893),(434,226507180703804),(435,62265066808017147323080719),(436,14021083914120836112413),(440,8486434621845811880075),(441,6862837367098044964922),(449,8855148782952561377310),(453,544997684231733304),(457,1053956125546889354),(463,113813212414094),(467,8412557568608946045081),(468,104580717400720310513418266),(469,74961665795205130460020768),(471,126458669998286),(472,62129588371516),(476,708172430461504676964849680406),(477,12550660142),(480,517946396431826966),(482,1468216364308684806),(483,100957333674368742474727496),(486,716158662616424472),(491,1058460275534192779),(492,15637291088),(493,2332742054721878788398806326329358),(497,1099002567986659442),(499,78621994049583),(501,896308694488260742),(504,930967483828811910443357143128),(507,470970902724739800522265028960922991009798),(508,1026942225236975816),(512,12175328513094859710474),(513,856725236946700818914455543838),(519,8855432565811024363635),(521,2170465435548038798584885272657951),(524,1080987619452698768),(526,13355960682153647923242),(527,747785305227620810179142410287),(528,233649375363086),(529,32437740757014),(531,1035944476555198579),(532,463901001343295505),(534,9187559539076595515507),(535,16712007861),(536,596757829656280904789178687636),(542,1504246261309063238),(543,1504246261309063182),(544,1504246261309030414),(545,1504245711217672206),(546,113810125045895),(547,8634004054886901760030),(555,123314603015258981840576578),(557,125356943507627),(564,810742501128413208),(566,2454456322406621128492783264612385),(567,10201333784),(568,70729872118832601561677962),(569,1116978477548396571),(570,1085496166949920910),(571,8302030238648714027038),(573,9150593953747551846433),(575,8892357587952331268290),(576,8412728724089973784721),(577,1558296054108479519),(578,15101141137),(580,66801010747487710352638086),(582,1080987069898670224),(583,463901001343385614),(584,6863008537417177366542),(588,9150666027836277719184),(589,14295916658),(591,1008893188151312417),(592,72543851162083700652507251),(595,9150666051479267647654),(597,4169446089253156413457),(600,614087779435475878840921088039),(601,103915996782742),(607,15705333875),(610,1026922431410020491),(614,74962293200719307437867208),(622,297135835857880420980431011864),(627,190221686292506),(628,190221686226970),(629,190221015138330),(638,12987516713378261499920),(639,14942313113000029519938),(642,554651545608169671683456901151),(646,30239925518358),(648,7785422908),(649,12987052816778924777545),(650,1085493969134788764),(651,8634085146068742012954),(652,616566683526024983688022450370),(653,355801964828901393),(656,1585320401323098144),(659,1585320401323098192),(660,1693419988130267224),(661,67705675727151245697269793),(662,1010265461218782103974638534688),(669,194620672491619),(670,194621209362531),(671,1058459725644046478),(672,1693419988130267192),(673,15436898419),(674,202317723697232),(692,828749203392045086),(693,132503365402640),(696,1121528813400072288),(701,13577312604388663763017),(704,13208413748962376736809),(705,12322934006825047416849),(707,13282160193960348811304),(708,208914994790492),(709,508960090381549647),(711,202317723697256),(712,4868357715826667050696222863384602),(713,16711999657),(714,8523332621290513440904),(715,10671497351),(716,67705232996282978609143839),(717,837756952335466634),(718,208914994790460),(719,1026924630164873355),(720,1117024664621220008),(722,111611101716619),(723,208914994659388),(724,517946396431925270),(728,202317723664464),(729,17594266599438),(730,114363101986891),(731,4243233067197262110767),(732,107214598815896),(734,108203325485551235583762470),(739,53332488683552),(741,30790016974870),(742,1121528813199147208),(743,7261682063565781206096727329161263),(744,8264857503684092895328),(745,131957301805228),(747,9150593952646094004252),(748,1121530463741853896),(749,14228701299),(750,1026924080677462155),(751,66528238829624),(752,72543814246066556087255072),(753,4169446096401324277786),(756,14160723994),(757,8670983146069105557534),(759,108203104070562660382826534),(764,136904768725107),(765,1080992564033462302),(766,432),(767,113812742332555),(768,916150591327488634579128811570),(769,420),(770,16711590045),(771,416),(772,424),(775,1612416773058781282),(780,1008893183318556702),(781,58830046773327),(784,15704998003),(785,128108541395150),(786,17594266632214),(787,136355885252788),(790,10067083290),(791,15503794291),(792,63140763971218915807341201539184787522),(793,10671562779),(794,299615645461932311582196629529),(796,7600842272124739649670),(800,136903225057395),(801,14027399283),(803,13893181555),(804,136904030224499),(805,53332220182560),(806,121510196109427),(807,14295416946),(808,58829241442318),(809,517972787932479526),(810,63779392733266),(811,2039977),(812,1026924080677429387),(813,648584874647511056),(814,53332488618016),(816,1080930438875078768),(818,58829173923866),(819,5866744738157469376545),(820,14351864145614343323654),(821,7785513052),(822,14499438098204019736582),(823,10671571097),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1302663),(831,8855491120852516995114),(832,3547451),(833,517976086736068650),(834,152463948567078497995445275019153089290274),(835,3350797),(838,3154460710),(839,56628540203022),(840,68917073694233166850736242),(841,10552375365456609140758),(844,63140682836628136580608174587552268354),(845,1080992568462647392),(846,14315123807345938333762),(847,3547423),(849,247606446115881701997610811420),(850,30226244894692669781499910),(851,355810211233259542),(852,75264524642111064458494120),(853,96217939001483),(854,113810125070475),(855,1657391190910001255),(856,247605539200129040543652315146),(860,53331481591834),(861,32989308600346),(862,355801964828868625),(863,871584749913088801011032358944),(864,3547439),(866,126457931768014),(868,1121522761589727334),(869,1058442130840871051),(870,12617949363),(871,931005871798895159290219675704),(872,123152953589856),(873,3547447),(874,1013393482733314071),(875,517946946456313882),(876,9150666051479267827827),(877,32437740757006),(878,13872496542762679066649),(879,1116992770998689846),(881,80273610948709),(882,3187015),(883,12550791327),(884,106394622638973023098249248),(885,72543149938081230081458264),(886,708169408146739452767197585440),(887,1085491219147604110),(888,15052993570294320398402),(889,3318091),(892,262473514573395310948597170186),(893,711649014735487006),(894,262466865186225991416331452422),(895,6174687258),(896,10671513714),(897,1117005965138223182),(898,72544035327726084820795424),(899,3514703),(900,1585320400450592800),(901,100953866267494516076961806),(902,91282533493061179851268110),(904,10671562894),(905,86321931640968),(906,1414190210337841178),(907,3039579),(908,8633787881006215995425),(909,3514715),(910,8855364983771751915550),(911,1035908187906162790),(913,1085454382152228894),(914,66528171884636),(915,10671562767),(916,3023201),(917,16711590002),(919,1080944184179867760),(920,702641815480746012),(923,114856808354500720858873916),(925,3449191),(926,63779258589276),(927,134704335847539),(929,544998780790300701),(931,47153494062834282639138847),(932,1085490666103046177),(933,12766074727402136289358),(934,8486322008206566809616),(935,1116972981198831736),(936,517946396431958042),(937,1053922586415644778),(939,12322933991431280402446),(940,96217938993297),(941,17594266656782),(942,129206845071506),(943,11437499272096353927190),(944,2454453842597533747582325095989266),(945,9187564039927443767453),(946,4868357723079779336619110674194458),(947,3449203),(948,136904768397426),(949,102815008792729),(950,58830449360938),(951,59380809195562),(953,127008761045127),(955,13872496542763753201752),(956,34758794277445106609111062),(957,15705358563),(958,7600900817820719300686),(960,614090803558139176332473483398),(961,7158178969948368552070),(962,7600770206280807219278),(963,8855473083357954695207),(964,1121512318041210995),(965,63779392602162),(966,810742502202245148),(967,74962256181087482048905248),(969,134704335569011),(970,1711431637256331309),(971,6510280736),(973,9187564043226314096814),(976,436899746691670033),(977,1053929179525505054),(982,5829873747664134701115),(989,111230030895656834744254561),(991,481918149437284378),(994,8264979098125117898785),(996,67705712620639393384841249),(998,126458669940936),(999,931005871429635979609993838622),(1011,10551749296938616569873),(1012,128656753631382),(1015,69823878811473871608455283),(1020,107214464712849),(1027,716152614362857526),(1028,1013431425616298014),(1040,517946396499173398),(1042,1085496168627699915),(1043,66526963302425),(1045,819735405792378934),(1047,837749804301860922),(1048,172627285393437),(1049,517973337956999210),(1051,927821796849270862),(1053,1008886590141939808),(1055,70730646877534465519370282),(1056,12322934001327489499150),(1058,1187886),(1060,4243233054552609906714),(1062,554644289876261411949855875098),(1063,102265252970649),(1064,13577348635934461796369),(1065,1008893737839968352),(1066,53332219789341),(1067,8264852999535111446558),(1070,109960827576454),(1072,9150666050929376960608),(1074,544998783340470301),(1075,66528171720760),(1077,1504246261308645390),(1109,7584178256),(1158,1360112928807968785),(1162,62129588469840),(1163,9150621011629736509529),(1165,9150666047626010296409),(1166,1026944424125579409),(1168,3449209),(1169,1008908577555079195),(1175,66528171753532),(1177,69520909405706185534914662),(1178,66528037625936),(1179,12987052816778924785689),(1180,837755303000948879),(1181,8855473062466563088465),(1182,8855148803293056737310),(1183,594245071879327059109264850984),(1184,3481959),(1186,127007486197902),(1187,1080987619453108368),(1190,13651108582383788974135),(1191,62129588420650),(1192,8412670175645416308881),(1194,1360143716006092842),(1195,1080949679992873053),(1200,15503401095),(1202,12550660243),(1203,1360145915297783822),(1204,91280762353413126405472270),(1205,932354533937168400),(1207,1720343),(1208,136355885252793),(1209,1711434386102509621),(1210,1657391190910009385),(1216,16175079631),(1218,113811198828698),(1220,3514721),(1222,16175079625),(1224,3449143),(1228,3416379),(1229,12322861933837510909966),(1230,6862904954082770862138),(1231,103916332548252),(1234,16711639221),(1236,3481903),(1237,67705712620638843091812430),(1238,1974318),(1239,1121523863249158325),(1240,2028471242300489109506482273075206),(1241,508960090113040416),(1244,3416445),(1246,3514655),(1248,113812004135051),(1250,87421510426771),(1252,16711852213),(1253,1597590),(1254,1026922431410020487),(1255,3383631),(1256,95662813470735),(1257,3416411),(1258,1026924080610386073),(1259,114363102470286),(1262,10551893412126692392977),(1270,13208413754460270542886),(1273,8633787858466026315806),(1275,8634112177563386011744),(1281,1008892084880891931),(1283,15033663581),(1284,16108069073),(1286,96217939001489),(1289,56523997492568146146705554),(1292,87421308977176),(1295,2170465435547780508135207559380998),(1296,6862832853051513225232),(1297,87421510336535),(1298,1116979576859156510),(1300,11142315338119445266446),(1302,114363102060679),(1303,1666398390298755122),(1308,8892357580805304344770),(1309,13208332681418425950255),(1310,102815008792711),(1311,113810125013127),(1312,1711431637323751453),(1314,1085492869622939805),(1315,100615985537169),(1316,115462009725075),(1317,96217871548446),(1318,3481963),(1320,465521978768750508364916793490),(1321,3416427),(1323,12322906979729724809230),(1324,102815679881369),(1326,12617851033),(1329,1711429987989159996),(1330,63779258589244),(1331,1585329197751590944),(1332,202317723689040),(1334,936862535503962271),(1337,1368199),(1342,8412728728488221728962),(1343,878288799226003489),(1344,10671538323),(1347,113812541137055),(1349,195),(1350,53331682918429),(1352,131953543463056),(1353,62871522033746114272919691),(1354,102266796662930),(1356,262473514573408822846990909467),(1357,779209057533853835),(1358,190225578688538),(1359,282280555386451356831061598235),(1361,1116996073896181912),(1362,1558304300244131869),(1364,87421510361227),(1365,827011653689239581708784320526),(1367,1843405),(1368,113811198828691),(1370,1507501),(1371,13097638680886774136866),(1374,9150269686871960772624),(1375,16712106153),(1376,6715263390866586460175),(1377,6715398548333900587023),(1380,3506289),(1383,10067452039),(1384,23879015370781403396653070),(1385,6510231626),(1387,1630365194696540234),(1389,8265069173412978876431),(1390,8855364983772758269967),(1391,127007687565462),(1392,190222021771290),(1395,114363102093451),(1396,8486511167094544711713),(1398,13577312604388730871887),(1400,12987052816778052313120),(1402,8264956583426120613921),(1403,911196413097220814963944988702),(1406,123155906273310),(1407,12550865053),(1408,1080987069696835665),(1411,8855274878243026100282),(1412,1720455),(1413,594281947732747471300585766943),(1415,96217939026059),(1416,70730646882074903283318943),(1417,1504261104783187982),(1418,837756402578743323),(1419,8633778867209890963487),(1421,1612345298024603689),(1423,8634112156672665083962),(1424,8634112154473641828406),(1425,11142315362309506523183),(1427,128102769434758),(1430,8855148803294063091727),(1432,277331515939597768003812868140),(1433,1026924630164873363),(1434,15503868111),(1435,10671538315),(1437,6510215200),(1445,12080783472),(1447,1843281),(1453,990879339733221515),(1463,1228871),(1464,1540153),(1467,16712081577),(1468,10671472663),(1469,279807395206457740615961870370),(1470,1080965077316993168),(1473,1228883),(1474,16711614581),(1475,16711065657),(1477,190221014786077),(1478,113810125045905),(1482,680007),(1484,113810125013137),(1485,14094164121),(1487,1666456664415027250),(1489,1049439879589732502),(1494,14020070494803673833564),(1498,851281496790737046),(1499,9150666051479267508390),(1500,1504261104783188038),(1502,1630361895557636173),(1512,679959),(1515,136901546647657),(1516,15503450247),(1519,10671570959),(1520,8560329705972183711912),(1524,15100879001),(1529,16711647385),(1530,16712007833),(1531,1657391190910009447),(1534,1612416766616059942),(1535,13208990287230585585702),(1539,10671595667),(1540,1711434386572542012),(1543,13892763783),(1544,299615645683329272013247643682),(1547,14942159955973921529862),(1548,8412728729037172129949),(1549,819754099772031030),(1550,1666398390298886226),(1553,8486322025257252274310),(1554,102815008792718),(1556,123709823770769),(1557,12617949337),(1558,12349513885),(1565,62871780391747587306209334),(1567,1288047087694594062),(1569,1008893188419747873),(1570,34156102421708652494954522),(1576,8523413689381267292294),(1577,559611466383555490753245397094),(1578,873796744135131270),(1579,7158124910807975280774),(1581,8633913992245169840270),(1582,13892837511),(1584,87421711663243),(1585,8523413684433464967302),(1586,1585329197751205905),(1587,10403102867),(1588,2089335797133173826439968242941962),(1591,72543814313632103021019278),(1593,238047421874214),(1594,11437499272096421175334),(1597,15503843478),(1599,127558852665510),(1603,127008760782983),(1605,113808983597131),(1606,8486511180284925698087),(1611,1040445877024710791),(1612,208914994700348),(1613,711647911263723535),(1614,927828394320977935),(1619,102815008792726),(1622,12987016787981905813536),(1623,163425616307353245215308726278),(1626,125356406595719),(1627,837768498281513018),(1628,56826413423925238221193362),(1630,810742502202261534),(1633,127008760971335),(1634,1080977169931051089),(1635,8264857502583775559738),(1637,9150287705671201398812),(1638,1008908581582118970),(1639,91819892392071),(1644,1013422628717961364),(1645,102266325909520),(1646,788217355763310608),(1653,15101231260),(1654,6936818046562083356826),(1655,56826413423925238221193367),(1658,11745353863),(1659,12550865077),(1660,828755250437603476),(1662,8412557566959477219471),(1664,14832705692),(1665,15101141148),(1670,1657391190909968464),(1672,1085466476847177758),(1675,1558304301116940314),(1684,1080981022584717456),(1689,68008866511830876163276934),(1690,13490110601),(1693,851272699154243614),(1694,132503232036894),(1695,8892344068353730928655),(1696,1121498023584841758),(1697,129203220398110),(1698,11142549551689152978971),(1699,128654538793098),(1700,136901748301977),(1701,6789158515682003042448),(1703,8855364996965891448886),(1707,7600878300365559554063),(1711,1582191371073917348503010435743750),(1712,128656552321179),(1713,13208386729564038815782),(1714,102265051635847),(1717,132506184318992),(1722,1711429987988897821),(1731,125356406595726),(1733,1116991675178483832),(1738,1630361895557521450),(1743,124806650757288),(1768,86869069873182),(1770,11437499272096421175318),(1773,1053941280395296874),(1775,1026919682631098536),(1776,927840490828922958),(1777,8486430115490425069607),(1779,75264524642109965081100456),(1781,1008919573410086987),(1782,1026942224767189127),(1784,8633913996085943459883),(1787,8264843986837359870045),(1788,1008905284121591904),(1789,702645114417979425),(1790,1288046537804488718),(1791,86871888060443),(1797,1035926881885814886),(1800,8855148809893817745441),(1802,9150620988537844391975),(1803,1116996623987441784),(1807,10671571079),(1808,8264992619920727711840),(1811,8634112112688173015079),(1819,15052993577442286829634),(1820,1117024664487215270),(1821,123617129618052973334986786),(1822,1035913683047768091),(1823,932347937874485393),(1827,87421711687819),(1828,117570471175457090184601610),(1831,15101190289),(1832,1026944423119003793),(1835,12147990681),(1842,11437526291494759424041),(1843,6288294709540321106910483858055195),(1848,122406174417886809864421391),(1849,16712106137),(1850,11585037196439035723823),(1852,10551893426971173191711),(1858,932341341542989959),(1861,122406174417886809864495119),(1863,136905372786872),(1865,68915413320611903885770907),(1867,1080949679992332315),(1869,3947959033738672971790),(1879,102265185853575),(1880,837769589873172507),(1881,8117526745474831425676),(1882,8264983604474263158880),(1886,1080992567254687822),(1888,1080962878159519856),(1889,14942159969718018203654),(1893,6862891410292029530143),(1894,108203104088588605979025455),(1896,837768498281324602),(1905,6862837367096501084191),(1909,7600896314764337471503),(1918,3579028670707516227601),(1923,711654513232846881),(1927,9150422813660022513722),(1928,66800715464475091397607563),(1930,127558852329543),(1931,810742502202146832),(1932,54408008319310178454085665),(1933,6862837345655286128655),(1943,7600761203479598972961),(1945,8855139800492855271457),(1948,56826155056903920744022156),(1949,113261308289105),(1963,1080965076914143279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c429a84b50321 0x94013c0930746 0xc626085fe804b 0x3192020c13f0049) (w 0x73a033ca690e52 0x220c3d287eb09ea 0x17fc42940a390f2 0x34e01284c1004e)) (q (w 0xfd4069849315a5 0x9c1a1883a81a7 0x34e06984c101fa 0x34a06dc0310049) (w 0x34e01280db027a 0x34c01280ab0ccd 0x36e07e80271076 0x3c6209fc5a9105d))) (q (q (w 0x4fc0e98183025e 0x9c41d811701b6 0xe8c10582070412 0x1040698037044a) (w 0x9407e81c70196 0x11441fa84ea81b7 0x942498163039a 0x5060528752827f)) (q (w 0x4fc0e980811452 0x17f438d86c10982 0x8941a4882f0662 0x32c02080d3006e) (w 0x36c01280fd038e 0x940e3804118a6 0x9409e80fd03fe 0x19a012c0250062)))) (q (q (q (w 0x894329403188d6 0x106415871f0ea6 0x24c15a8e570019 0xe244ea8a5080cf) (w 0xab402f40d38126 0x1a413884c50562 0xc08a8b351846 0x2cc00780d9004a)) (q (w 0x94261405f8126 0x225477e87b48167 0x223a06dc81b11aa 0x89419082cf1dc6) (w 0x26f410a8111006e 0x3f630189910662 0x202c40682250ebd 0x180c4c880fd1036))) (q (q (w 0x22540bc877881fb 0x2272088c81b10fe 0xb3c5fa889913da 0x8942b183210aee) (w 0x21c4211880a827f 0x2644088813f006e 0x4fe08a86030e76 0xdc43c80e110e1)) (q (w 0x18c63740e19016 0xad40d781b9056e 0xe540aa84c50526 0x1dec1f141a58126) (w 0x2a5409f81b1814a 0x189c1c4813f822a 0xaf41288161021e 0xe3c262800d0cae))))) (q (q (q (q (w 0x2cc1df8e57034a 0x32c00780d9022e 0x9459a814300be 0x2ce04981150006) (w 0x4fc1de84bb1d65 0x34c26183bf0792 0x45c0498b35022a 0x184202806b001e)) (q (w 0x2cc0a1805f0196 0x17e08a8003004a 0xe341c782bd0019 0x5441de810f035e) (w 0x1ac202806100be 0xc0a1800f0166 0x58202fc093022a 0x24c2cf406184a2))) (q (q (w 0x944059c39500d7 0x454001814302ae 0x58454d84c4827f 0x4540018143027e) (w 0x1a3c095413f8126 0x446317811101fa 0x6d20a8c11519dd 0xef20abc07b1e22)) (q (w 0x96c0a881570222 0x4542fe86c1053a 0x446049800f022e 0x1b042208de3053d) (w 0xf2c19885fd0e0e 0x2c041de83f3077e 0x6d4298807b091a 0x30c64e811101ba)))) (q (q (q (w 0xaec12982ad0196 0x17c0078ab5001a 0x43c086815302aa 0x4540018143027e) (w 0x1a3c06d407b8126 0x327408b811501c2 0x14c458083890196 0x36c1e5859481b7)) (q (w 0x36e298848d00d6 0x1c1c21f87851181 0x9f403783f50662 0x2c040658c9d0186) (w 0x1bc01c843281c3 0x123406180e1080e 0x3c29880db077a 0xab40498389071e))) (q (q (w 0x50c087815300be 0x6b403581150006 0xaec09f807b0352 0x18201cc07b00d6) (w 0xe3c03581a3098a 0xdc2d940618126 0xb3c406406f9016 0x63c06e803f0b96)) (q (w 0xe5408b833302aa 0xe40c3806102c6 0x454001814300be 0x1be08a811700de) (w 0x1ee04982ab0bb9 0x1ec0658c9d00dd 0x50c01c805f00c2 0x394202fc1150006)))))) (q (q (q (q (q (w 0x19c02f406f8126 0x50c01c806114ba 0x131201cc1150006 0xe415e80b3056e) (w 0x24c08a80030286 0x4c454582088073 0xc24183843080bf 0x19e04983bc80c3)) (q (w 0x11fa03dc0930321 0x24c00840b38126 0x36049800c8023 0x312003c093000d) (w 0x24c65a40c38126 0x36e0498480818b 0xfe2070c0931471 0x24c67e41118126))) (q (q (w 0x50e0498d86827f 0x3a4a0a9c0931bd9 0x24c6ef41558126 0x586049891c82af) (w 0x30620c7c0930d21 0x24c52241918126 0x6a6049845a834b 0x2f20d6c09312a1)) (q (w 0x24c4e640bd8126 0x6de04983a6836b 0x29f20e5c0930d51 0x24c599420f8126) (w 0x3b604980ec8423 0x146210ac0930fdd 0x24c06c42178126 0x90604984c481b3)))) (q (q (q (w 0x15ca049c0930cb1 0x82c64b80330bca 0xb04630810b03aa 0x42c1b487f48217) (w 0xa74040808d1182 0x1b04340821b191a 0x17f4346871b0efe 0x37e41328331051a)) (q (w 0xb0415b80cb0f5e 0x235c45282b3057a 0x2aaa085c88f022a 0x1c1c04080a91bd6) (w 0x94e46088d70662 0x316c10d8b79063d 0x45443c86031322 0x236405d825284bf))) (q (q (w 0x97e373810b04be 0x2614085825311b1 0x97c0e986e704be 0x97e1fa8a6c84a7) (w 0xc92134c6e70215 0x1dfc199839506f2 0x236434d828d0eaa 0x9c6134825311ba)) (q (w 0x163c6fc8577135d 0x9c41ca82ad0556 0x236434d828d0eaa 0x94e129833304d2) (w 0xaac1ca82ad1c41 0x9c6146875484d3 0xd5c13ec2ab1bf1 0xbb444742e986a2))))) (q (q (q (q (w 0x37e42bb83850ed2 0xaac1bc87f50b1e 0xba41ca8269055a 0x45443c869b04e2) (w 0x9c646c8253102a 0xac4040849f0b65 0x38e446a42e98552 0x14dc46e88d917ee)) (q (w 0x1a6c174825b0b5a 0x1d54529831f0436 0x180c14686071322 0x21e41a787d3023e) (w 0x45446b8253102a 0x93c13e833304e2 0xde450387ac849f 0x93c447839504d2))) (q (q (w 0x31fa127c8d704a6 0xd2412742538436 0x235436c8b00849f 0x12fc1588bf714d2) (w 0x1a6c1468755049e 0x235c46c827111ba 0xe7460e424f8566 0x99444483490736)) (q (w 0xe64301876d0ece 0xacc42d4271873a 0xacc6f3427184e2 0xaf41898349097e) (w 0x9c613888bd0b46 0xe6406582650ed9 0x31ea13ec889073a 0x9f2174cb35004a)))) (q (q (q (w 0x2532138c2710566 0x22c213ec39b073a 0x9f2176c271014a 0x9f6176827984f2) (w 0x22c413e86451111 0x9e4444427184e2 0x182213cc0a50c8a 0x216c11285651282)) (q (w 0xe5c13888ad0566 0x293456b4271873a 0xe6413c88b10c12 0x9c613888b5073a) (w 0x9c6138811510e5 0x2460488177187d 0x9e61a48645097d 0x20dc37d8c5713a1))) (q (q (w 0x18340ca427d8102 0xda183c4d905db 0xfc2189c307022a 0xdc2368339033e) (w 0x24bc392811506f6 0x1f2c3e187dd0c1a 0xa343ba877f0626 0x165c171419f84e2)) (q (w 0xc4e3de82e3980e 0x67e0cf87e103d6 0x9c40e48e8b0389 0x49458d831c838b) (w 0x16ac1438caf0d62 0x14e42f684e30eda 0x1cec4c8860714a6 0x9c40b981770c06))))))) (q (q (q (q (q (q (w 0x157c1ee8528863b 0x39240b243238afe 0x171c4de84590122 0xc9613883310c96) (w 0x147c0b283dd0469 0x13844cd434384e2 0xd5e19887070f42 0x1a3c2bb824b11e9)) (q (w 0x32c4908541165a 0xd2415586030cc2 0x296472b83331d82 0x3524441890315fe) (w 0x92e3b588b7022a 0x424389825502b9 0xdee09484c684ab 0x74a1cbc53911f5))) (q (q (w 0x4045cd43998182 0x3ccc290439b938a 0x124c5cf439d92ae 0x4dc54043a398a2) (w 0xed6009806e874f 0x95402183ef0a69 0x141da81290e26 0x36435e88ca800b)) (q (w 0x45444186d50026 0x143ee87b903be 0x4c03783a7103e 0x1474b8624800b) (w 0xfa021c3a7103e 0x393c422881f15ba 0x1ffc02181db0f72 0xe9c40f80051d2e)))) (q (q (q (w 0x45c27d862c8087 0x10c0028e970ffe 0x287a002c3a7103e 0x9c4338404384e2) (w 0xed6138867484ab 0x1a721dec2710ced 0x9c437843c984e2 0xfb613886688797)) (q (w 0x18c21f7c2710cd9 0x9c45bd43f184e2 0xfe61388c1087e7 0x32ba203c271182d) (w 0x9c4634440984e2 0x10961388b308817 0x38da215c27109fd 0x9c4738443184e2))) (q (q (w 0x112e1388e488867 0xb6222dc2710d31 0x9c476142d984e2 0x416138810488ff) (w 0x115a240c27109b9 0x9c46af445784e2 0x12e6138852c891b 0xb21edc27107b5)) (q (w 0x9c407a402d84e2 0xb5613882d481eb 0x9aa172c27105c9 0x9c40b2426b84e2) (w 0x11b6138846c82cb 0x5d2209c2710825 0x9c40b8417584e2 0x9c60dd832c82e3))))) (q (q (q (q (w 0xe2196c1bb1629 0x9c442b40398016 0x130608a8a9484e3 0x15aa262c1151545) (w 0x84c19444dd822a 0x85e23c82168653 0x30ea272c7630a61 0x2c00f44f9945a)) (q (w 0xb4e16980b4803f 0x220c43c81cf0f49 0x206c428882289ff 0x1972283c81f0f3a) (w 0x21243d3450988a6 0x30fc3f38ac30f6e 0x142e0658331137a 0xd1a28cc2d10641))) (q (q (w 0x2dbc22043478afe 0x16ac14384088a3f 0x163a290c3fb1b2a 0xa3434687550ab6) (w 0x96612c80148a53 0x71a296c3ed0ce5 0xaf416e4537999e 0x147424f82b71cae)) (q (w 0x1ee40f1881e85bb 0xe3c1c68f168a8f 0x7ee54581fa8aa3 0xb22a9c9210c05) (w 0x464414887b077a 0x2443538017023a 0x197200bc331137a 0x1c1c22a843f0822)))) (q (q (q (w 0xfb40b241198662 0x10f421f801d07ba 0x476048817309c2 0x171a208c4f30e49) (w 0xf2221ec3c9099e 0x2442258325099e 0x1b5a192c331137a 0x3b2c406445586f2)) (q (w 0x1f840f0882289c3 0x24dc160871c8aab 0x127c146872115fa 0x155e0f085550a3a) (w 0x156e15e82c10aa1 0xe522aec2c11bf5 0x156c16084c500c2 0x8ba030c2b7014a))) (q (q (w 0x156e3de8abd09b2 0xb8c26c833b045d 0x157403085770ab6 0x155c08a803703d6) (w 0x281c375406181ba 0x1cba2adc51d1996 0x391c2cb88370b16 0x149e6038527198a)) (q (w 0x13cc29384d90625 0x79c0f580610ab6 0x18614687210aae 0x1ef432d84d90329) (w 0x65418382e2832b 0x155c0f58115006e 0xbb4401419580c2 0x79c03081951996)))))) (q (q (q (q (q (w 0xc7a030c115006e 0x17f43fd86d3044a 0xac42d280cb128a 0xcec08b81370e62) (w 0x200c05585971732 0x79c28e82711bf6 0x6560308115006e 0x314430582c50361)) (q (w 0xcec41085df0b96 0x7fc08b802509b2 0x2e64171882f038e 0x301c08a8e3f0b2e) (w 0x199c51f41b18d5a 0x1ab40d882e3802a 0x45401b81eb180e 0xe2c160881e860f))) (q (q (w 0x127c63d881b0627 0xcec0f082a70a3a 0x1840ca83070aaa 0xc7a2abc115006e) (w 0x1b4c2bb8ae904a6 0x45c2fe822f0626 0xa9c28e849f0aae 0xc1c2aa833b03c2)) (q (w 0x45401b8061032a 0x127c15a8d4080c3 0x31d40a38320832b 0x6542b44147859e) (w 0x14740cac49f1e0e 0x253a117c06103c2 0x9942df871f0a52 0x2d2c0068ddb18a2)))) (q (q (q (w 0x32c15a81151b3e 0xf04052872b0562 0x45c09b81630576 0x2ac2cb8b9903a6) (w 0x301c35682e284a7 0x26743f642a79bf6 0x165c12981d30272 0xdc11782a70156)) (q (w 0x1840f381eb022a 0xad44d28f18845f 0x284a153c2bb0fda 0xad40ab8cb70306) (w 0x4541538605180e 0xa9e03082bb03ce 0x2f82067c0cf1e71 0x1a3c22e86c907b2))) (q (q (w 0xad46cf81151696 0x283404080cb0c0a 0x149a171c2bb03a6 0x2941e081490582) (w 0x45401b8d170ea6 0x1c847238c070b2e 0x13cc198871b051a 0xad46f082e302c6)) (q (w 0x8bc08a80370c0a 0x52603082a70576 0x704153c2b50f19 0x8bc79780610576) (w 0x199a0a4c14903ce 0x3c5a0e0c1d518c2 0x131a0f3c2b7057a 0xca479c849b039a))))) (q (q (q (q (w 0x18142a88f170526 0x73606e8657180e 0x1f142c9874d028d 0x18c00f83890aa2) (w 0xcf42fe82590da6 0x32c302851d039a 0x8bc0e08c0719ba 0x7ac03081491bf6)) (q (w 0x15a20a4c115006e 0x6520e6c2b51a82 0x14740f080610292 0x4540b8803680c3) (w 0x11a43028f068293 0xad428e8061093e 0x1bfa0b8c51d093e 0x1a940df87770952))) (q (q (w 0x148c22e8463003a 0x158c34783470a4a 0x1dd41128579126a 0x656301873b051a) (w 0x147424f80e30f95 0x11a2071c34900c2 0x147424f8061056a 0xce42e486a2837f)) (q (w 0x13cc236892f0822 0x1f740cb87c30faa 0x45401b8f070e92 0xac406581490a3a) (w 0x147424f87c30faa 0x38c0df82ef0f82 0x38e03081710fc2 0x35e28e80d71bf5)))) (q (q (q (w 0x17545d68345033d 0x5c63f0828d0efe 0x135414f868f0d09 0xbbc43385410196) (w 0xe5426283330566 0xde414581710fba 0x13cc306892f0822 0x1dd43e187d50fc2)) (q (w 0xdc2fe86c1051a 0x195c0354171822a 0xcf412c8063003e 0x20460381710c0a) (w 0x18406b83cd0382 0x2dc12c417181c6 0x3c4261419f8d5a 0xefc02d806316b6))) (q (q (w 0x1c1c19e844104b2 0x1f4406e845f0662 0x7040408171033e 0x35c60383cd0f32) (w 0x1742030c06101c6 0x28fc41d40d7980e 0x38e60386ad10a6 0x235c08584ab11b1)) (q (w 0x51c05240f1911e 0x5c664685fd0da6 0x60441d833d0f91 0x67e03080d7180e) (w 0x32c08a8171006d 0x15c42c98b7c82e3 0x2084199833b11ba 0x223c0788171014a)))))))) (q (q (q (q (q (q (q (w 0x1ebc2378115006e 0x2c3c065811701ae 0x23040cf81d110a6 0x32e20b8c06101c6) (w 0x16c0b883890606 0x7440e9885300ca 0x18408a8c07033e 0x331c554883a80b7)) (q (w 0x5c62cb835d12ca 0x13ec36b8c450da1 0x223c50187f506fe 0xb0446c8115006e) (w 0x11bc3fa81e50f5e 0x1ebc15880cb00c2 0x18423787f503ca 0x1fd40f287af02e2))) (q (q (w 0x16e030846f00b6 0x17cc1f6854f0ce5 0x7cc167825d04c6 0x6fe176889c833f) (w 0x7062cd80d50a69 0x98c090811b07d9 0x393c0a787510782 0x26740f681ef0d42)) (q (w 0x58c0e08197180e 0x1842378115006e 0x165c063805b0376 0x37406a85328383) (w 0xad43fc40d58156 0xccc3988c2d00de 0xb3c1e085cb02de 0x165c417811701aa)))) (q (q (q (w 0x7040e881d3026e 0x70602d8115006e 0xdb40f0c6cd05d5 0x7ae4b281150692) (w 0x1c7c397879b0e9d 0x1dfc1ed83b11812 0x1cc4146875309f6 0x3541bc83890c8a)) (q (w 0x2ac41b81eb06ee 0x1b8c08a81d30102 0xa5c0fd81ff03de 0x6f206ac59712ca) (w 0x393c41b81bd8c8a 0x35409c816312ca 0x35602d81c10b2e 0x6fc44e809907ed))) (q (q (w 0x159c1df86370882 0x225c2dd84c3075e 0x1d54383871b14d2 0x22644468891105a) (w 0x12ec1e0828d0662 0x14c427680dd0c9a 0x114c2438a0901b6 0x17468181171526)) (q (w 0x7540b1818b00d2 0x2847238aa91c9e 0xdc06a800f0b4a 0x16c030846f022a) (w 0x1e9c0f287ec8133 0x8941328c7281ab 0x1ec29a41c18bfa 0x14c406e82e90002))))) (q (q (q (q (w 0x75408b80d50782 0xdc0b1818100c6 0x264030846f022a 0x16c00584c1001e) (w 0x2c40a7805a8017 0xf020f5c00b03a6 0x65c06a81eb02de 0x1842378115006e)) (q (w 0x2c0e881170132 0x1fec7478b7c83db 0x51c40182250cae 0x172c36983330676) (w 0xa5c06a82cf0bfa 0x6420a3c115006e 0x14c429a81918c86 0x11bc0f681eb028e))) (q (q (w 0x45c007809900c2 0x2e005805b03a2 0x51e3dc81e50ffd 0xba42cd83e70f69) (w 0x166c1f387fa83d7 0xdc0f581e505d2 0x264030846f022a 0x2a444cf41eb8016)) (q (w 0xcf406041ed8932 0x3046b28e1e845f 0x26414b81eb0b36 0x2cc207400b8016) (w 0x14c429a850301ba 0x16c0058a8b01b2 0x13ec123400b8132 0xd240f5c629125e)))) (q (q (q (w 0x12641c4814706f2 0x26400582970c52 0x24ba12cc06108de 0x172c162837706f2) (w 0x74c08b84ed00ca 0x62c31c853101ba 0xcec14b80031382 0xe62175c115006e)) (q (w 0xa5c11742ed9c3e 0x540f28138845f 0xbb411781d5027a 0xbac4c08965052e) (w 0x264030846f04b2 0x1ef2117c05b0016 0x122a0f2c80303ca 0x14d410b8d010b9a))) (q (q (w 0x11bc0f28531155e 0x8bc02d809900c2 0x194676801e845f 0x28f406c83950182) (w 0x8bc61281830712 0x2c04c829700b6 0x64406e400b9516 0x36429880998a6a)) (q (w 0x19042e6840e8323 0x51c07f8246845f 0x37411781e50566 0x1b9c545819101aa) (w 0x184237800b0196 0x16c29884ed0a6a 0xa0409a81c681ab 0x317455880bb130a)))))) (q (q (q (q (q (w 0x45406a898105d2 0x2c06586e700b6 0x3563a1824680b7 0x2c06582b100b5) (w 0x20440ef87aa8017 0x4d6156855080b7 0x37410a89350f69 0x336429a807f08a6)) (q (w 0x1ee41a883090f7a 0xe5415682b31e2e 0x36415581df026a 0x1e4030846f00b6) (w 0x1f3a09ac00b0562 0x1fc06e82150aa6 0x32f440f830919b2 0xab415983331a82))) (q (q (w 0x1fe06c82ab072a 0x1fc0a3c2ad1a75 0xac403c805b026a 0x1fe005806108de) (w 0x9a209ac0a5049d 0x223c09a88210666 0x2054127811f0c8a 0x45401b807f04e2)) (q (w 0x1fe005806108de 0x1ba09acc8d0a19 0x6ba0efc1150b72 0x1de1c680770126) (w 0xb843228d4706ed 0xe3475a80771076 0x24e15a82bb1bf2 0xf542b9862f0b41)))) (q (q (q (w 0x1b4c18f821b191a 0x205408f81150bfa 0xd2423788dd0676 0x77c6fc89a50126) (w 0xad415d80cb0582 0x20e417288d68127 0x29444788d911a2 0x24c4478b711042)) (q (w 0x20546fc811f071a 0xb0415d82b503be 0x1842378115006e 0x24e03f80cb0016) (w 0x2943fb87e50291 0x14c424287cc83bf 0x77c32287ec83cb 0x24c030846f03b2))) (q (q (w 0x17aa0efc07f0196 0x9c40ef8531090a 0x20220efc00b0126 0x1fb2117c531090a) (w 0xdc12382e50692 0x1fc06587f70fca 0x8bc0ec87fd022a 0x184237800b04e2)) (q (w 0xa9a03fc09303be 0x21c72787cd0b26 0x76403f84850a62 0x11bc0498271045e) (w 0x384203fc00b00c2 0x2c049807f0582 0x16c06c809880ff 0x127c03c806108de))))) (q (q (q (q (w 0x1bd202dc00b00fe 0x16c298406187de 0x2e005807f093e 0x1ffa02dca8b0321) (w 0x191458b407f848e 0x196c3a187a70e7a 0x1fc0ed87b90f7a 0x3404404848b042e)) (q (w 0x29fc2768535155e 0x45401b805b0a62 0x34cc1208746810f 0xadc5f4815306f6) (w 0x12d44c68809155e 0x16c53f80b3097a 0x21c00585310a6a 0x41a484c0810f))) (q (q (w 0x63c03d82e90252 0x629a853101ba 0x2c02d8a7f010e 0x9e41588be0810f) (w 0x3bac01f4093822a 0x24c19688450ef2 0x1f34093822f17d2 0x95c0b081171c9e)) (q (w 0x36c25e84bb1ce6 0x121429a84870a62 0x2c0438a8b007f 0x1ba049c115006e) (w 0x21e04380931516 0xaec15a8e570431 0x4c401c82068127 0x382c253804a8133)))) (q (q (q (w 0x37e46c586e3032a 0x367c0068007017a 0x45401b8b4b197a 0xac406582b50582) (w 0xee098803a8097 0xec105818700ed 0x65c025834f021a 0xad415d80870126)) (q (w 0x6da025c00b1a92 0x12c0c2801105c2 0x12e15a82bb0016 0x1de086812902b9) (w 0x1dc105803902b9 0xee1a7810d0076 0x1b8c05282e51bb5 0x1c008800d03de))) (q (q (w 0x4437181ef0292 0x2d2c65e800d000e 0x24c025803b196e 0xaec08a80370016) (w 0xee15880cb056a 0x1e3465e81dd1bf1 0x1de4b78dd48097 0xc7a049c381125d)) (q (w 0x2ce112824d022e 0x21c15d82b50095 0x1c6446b404b8076 0x36e46c87f5109a) (w 0x236440f81dd0ffd 0xb9405287188293 0xdc187863b0bae 0x2c025834f022a))))))) (q (q (q (q (q (q (w 0x32c04382c10292 0x1fdc3f284e10562 0xd3c1ca803b03ba 0x36a0a9c00b0096) (w 0x5a41bf86d7014a 0xdc0a987f5111e 0x21c01d82c1022a 0x374206dc2b10196)) (q (w 0xdfc41183b110ca 0xa341b241538a02 0x14040a9863b0c16 0x2054005834f06fe) (w 0x36c3f1880d010e 0xec16081490096 0x12c1a78cf7010e 0x21c57a803b8016))) (q (q (w 0x1664408404b8016 0x36e004800f0026 0x1a0a4c1e30f6d 0xf609881b5007a) (w 0x2c09480390a55 0x54e043803b1886 0xe3c1aa85051a75 0x2b3c0ad41619886)) (q (w 0xd5467c41698262 0x1c4c1f58a48831f 0x54c2958101031e 0x6cc0dc805d02d2) (w 0x21c01d8c430016 0x5a4128821082d3 0x656043803b1886 0x654295825100d5)))) (q (q (q (w 0x310c0b4838f007a 0x2c02580870076 0x6540b08158832b 0x5a41c7803d02a6) (w 0x21c01d8c430016 0x34d442e41598096 0x5a60a9803b02c3 0x310c15b82dd1bf1)) (q (w 0x54c0b4815a832b 0x5242fd415b8016 0x2c0439286451156 0x303a0a4c4ed01ba) (w 0x191434d41698262 0x5a406e81490e4a 0x3abc6a4824b08f6 0x13b414982b7035e))) (q (q (w 0x564025803d071e 0x56c043803b1886 0xaf40ca403d8016 0x1c006852a81bb) (w 0xec02580dc800f 0x2645d140dd810e 0x2c9a04ccbf506b2 0xa60af84cb0052)) (q (w 0x1c014803900bd 0x36c1ac8bf50132 0x2c01e81090096 0x17e043803b1886) (w 0x266005813102a5 0x2c04c816102bd 0x2c0af8acf0076 0x78c28340db8132))))) (q (q (q (q (w 0x327422087848263 0x4c44b541499602 0x1cec059814905d2 0x180c3aa87070da6) (w 0x11ec14683310bfa 0xdc26583bf0a8e 0xccc04c805f022a 0x1c15580cb01ba)) (q (w 0xf408480db06aa 0xec621804b0016 0x1d7446b405f810e 0x131c46c810f1156) (w 0x310c06e810900be 0x2c01e80870076 0x1a3c0d040998132 0x2c0406482e911aa))) (q (q (w 0x17c3d78115006e 0x12c0848355000e 0x21c01d8c4301ba 0x264005803d01b6) (w 0x3cc0c78010800f 0x1c6c68b81408077 0x20ec279803d8662 0x58c031803b106e)) (q (w 0x2ac09385970cde 0x12e15a812f0e22 0x1c4202fcc8d05bd 0x68c0ae4087867a) (w 0x17a41f14099872a 0x13cc04c835912e2 0x7f4103883b03d2 0x1c44031803b03fe)))) (q (q (q (w 0x4327866f02c6 0x21c09789cb0096 0x822025c00b000e 0x18c043804b0e02) (w 0x4bc4e5866f0e22 0xe52025c00b000e 0xd3c003812f176a 0x12e02580b38016)) (q (w 0x4bc10380f3031d 0x326337871100c6 0x1c7c11c81cb01a1 0x32c27d868f125e) (w 0x19bc39883910dce 0x272c064809906f2 0xec38880630102 0x19bc09783950522))) (q (q (w 0x2c1cd80068077 0x20dc1e7871e8133 0x32c26581bd0d1e 0x1cc40b181930dce) (w 0x69425040c9825e 0x272c0378b9b01b2 0x1c5c51740d1825e 0x20ec2798b8309ce)) (q (w 0x1dac41782cf01a2 0x1d3c0b180810192 0x12c059803b06b2 0x18c04c8115006e) (w 0x1c097866f0e22 0x1c388833d0016 0x19340e840078016 0x37fc36b400b898e)))))) (q (q (q (q (q (w 0xee002872e806f 0x32a025c60b0bb1 0x58c22a4099815a 0x33c6768394815b) (w 0x391c0e981fb0712 0x25943b58183027a 0x209c3a740b3994e 0x1c5c6883705c6)) (q (w 0x165c6038a471056 0xf2064ce471432 0x165c7238c0702c6 0x20dc12981b0807b) (w 0x20ac1e084f3007a 0x165c603882f148e 0x58c7238a19022e 0xa2403a403d8192))) (q (q (w 0x98c1fe80590d76 0x48408d8687077a 0xb61988119005a 0x2d2c02cc45d1675) (w 0x3d401683cd1cae 0x20ac0638197000e 0x391c0f786e3148e 0x20dc0658597180e)) (q (w 0x2e640b180810152 0x20bc01e81d103aa 0xb62cb8c071c8e 0x11c201ec0b301ae) (w 0xe00180a707a6 0x1d627a80070cb9 0x1d4a053c2b71bb5 0x19bc19e80630202)))) (q (q (q (w 0x225a031c7111736 0x2e2c24187fd15fe 0x105c38d8481094a 0x2cec198866b07c2) (w 0x51400388e30f2e 0x18a42798063103a 0x2a61ac863b0c16 0x2ce3128bd10dfd)) (q (w 0x2c2409480390ea5 0x32b437c4039898e 0x105c145842500aa 0x2b4c05984d5099e) (w 0x1e5c59d85110b12 0xe424984f30c1a 0x18c40e800711c6 0x1dfc39080a911fe))) (q (q (w 0xce42a04039851a 0x133c22d816707f2 0x2a34520850109aa 0x238c423860d10aa) (w 0xa343bf8775000e 0xe43fe85010126 0x2a447f81151102 0x24e16087b68073)) (q (w 0x2ca01cc0390691 0x225c054c4f302f2 0x18c40e80070072 0x18e22e865c8073) (w 0x1c841588c650f6d 0x1c15988fb051a 0xccc1df81328193 0x45c012831f0986))))) (q (q (q (q (w 0x1bfc54c8ad2804b 0x135c01284c70926 0x13cc3cb8b3b09a2 0x17f430186d30e76) (w 0xe43ed800711c6 0xba44798225086a 0x45444080c90196 0x1ac0c0801e819f)) (q (w 0x1ff479d8074803f 0x5c40e820d003e 0x232401c87db022a 0x3240658007019e) (w 0x32b45bb88fa80d7 0xa3439088c9000e 0x376c27980d1819e 0x2e1422d406b80d6))) (q (q (w 0x171c65683e109a2 0x18143fe84f500ea 0x1dfc39088e306a2 0x232401c87db051a) (w 0x23ea03ac007019e 0x13d465680d1014e 0x33c464828d0e42 0x147a053c075000e)) (q (w 0x1d4c046845f027a 0x1ff401e8c070f6e 0x207403a806b014e 0x232419880170e0e) (w 0x454003851d019e 0x32406580390fb6 0x13640038796802f 0xe43ed801711fe)))) (q (q (q (w 0x1ae0b986248073 0x1d600d801d0ca5 0x14e02980550ed9 0x2b5a02ac26f0195) (w 0x5c46b40a78876 0x326233864a802f 0x33e0f981f10541 0x115a068c93d0cb9)) (q (w 0x10dc27440db877a 0x2bc419240dd8cba 0x1c24448889d10e2 0x372079c3311312) (w 0xcc44de8c3f09e6 0x3d626783ca81bb 0x186a079c0f3111d 0x227444b85130ec2))) (q (q (w 0x1c2427982311122 0x43e491817902e6 0x46616b84330d8d 0x19ca08dc2f301ce) (w 0x2e545dc41218896 0x9b41da86b48253 0x152c2a68aec8263 0xf2c26784b88283)) (q (w 0x7220a2c70915e2 0x1dbc41f4149824a 0x2bc4267845a82a7 0x18342798b3b0f2e) (w 0x1c84448889d111a 0x3720acc28d0efe 0x376198871b02f2 0x1e5c26784d508b5))))))))) (q (q (q (q (q (q (q (q (w 0xa343bf84f31676 0x117408e8cac82b7 0x586070844e82bf 0x59e0d689d700cd) (w 0x11e423a812d0ddd 0x2ce27980b282d3 0x22320c0c4151a19 0x25c0a4418f960e)) (q (w 0x12404883ec812f 0xfec4de83430786 0xcc432582350cba 0x2254446818f112e) (w 0x722024c891105a 0x273c396869f10d6 0x63c59d41498e42 0x65631186368327))) (q (q (w 0x2abc0c884b50a1d 0x2a2c08b84c70a62 0x65c0c88692832f 0x68e19889bd1516) (w 0x6b646483690fe5 0x1e9c39585930465 0x22340528017065e 0xd2a0d7c1a3111e)) (q (w 0xcc438d84c70926 0x13cc24141b1822e 0x131c0d884931182 0x108c08b80a5002e) (w 0x68c0d783310e36 0x1894390810e802f 0x108c44680a5051a 0x32a087c0170346)))) (q (q (q (w 0x37437681af849e 0xcc44de80a50376 0x23041a080b28363 0x6c60d181bb0362) (w 0x6c441680f31119 0x5c0d18115021e 0xbc422808a802f 0x21dc75888710db6)) (q (w 0xd6405487d28117 0x124c2fa860b0c76 0x45c3018767098e 0xb3c211810f823e) (w 0x32a0d8c0170346 0x6d635389dd19b6 0x1e220dcc331137a 0xd64263815d01ee))) (q (q (w 0x6e408b811f0f96 0x3de00b81b1111a 0x9b406e85a3049d 0xcc44de8e790196) (w 0x95435986d7050a 0x48c09286db009e 0x3760bc875103e6 0x5e406e80b31181)) (q (w 0x5e00b81a30846 0x1ac1f681650879 0x1c2404b809101e6 0x2274447888d15e2) (w 0x3dc00b8891105a 0xa341988721137a 0x22a00bc1a3022a 0x5e1748017022a))))) (q (q (q (q (w 0x26e44e989990359 0x259c29d819e8117 0x1b043018767053a 0x15dc78a40918bfa) (w 0xad472b8ed081bb 0x5e003801681e7 0x22044418df1129d 0xe446b40f79642)) (q (w 0x89446f841282cb 0xb3c4248e6703e2 0x180c4c8826501ee 0x5c08a85fd0d82) (w 0x46c3df40f782ca 0x6ec2488423016a 0x59408a8eb11052 0x1a3207bc0cb01ee))) (q (q (w 0x2d418c811b84ca 0x3dc0cfc1790c4a 0x3de00380cb02ca 0x27a014c0290c79) (w 0x1a2c2188cad039e 0xa204fc255077a 0xa608b83590562 0x1c07b80a9049d)) (q (w 0x43e167810e81ef 0x8a42d9801d13d9 0x68e301873b024a 0x60623181810cb9) (w 0x7cc02782850261 0x6436b87510246 0x6b605988788263 0xcc44de8c3f0262)))) (q (q (q (w 0x4542d182970c4a 0x3dc052817901ee 0x6c60e1868e8263 0x25520dcce650ce5) (w 0x23720dec32106c6 0x112c08786731cca 0x1d4404782f704ba 0x4d40bc8c3f0dae)) (q (w 0xcc44de82cf18ea 0x20e446886031322 0x4c406580a9191a 0x3dc0528115002e) (w 0x131c39f85d88153 0x32207bc3b31392 0x4540d640c989aa 0x1c08a80a91d62))) (q (q (w 0x4c608a8eb08153 0x32a09ac2b30151 0xb04285419f833e 0x6b608a819f0262) (w 0x30fa098c19f0261 0x26f407382f30232 0xcc405a87bf0c4a 0x67c41481ad0262)) (q (w 0x4540b281350196 0x1ec40dc41198152 0x31d417b82c10f7a 0x1f9c61f844b0532) (w 0x26440f9826304ba 0x180c3a886d7137a 0x382a098c2cf0662 0x43c098419f856e)))))) (q (q (q (q (q (w 0x4d40bc80a90196 0x46405281790c4a 0x11f402b844c821f 0x30fc43b87a50102) (w 0x1c6c758802f0fce 0x43c0658331137a 0x15e08a80a9026a 0x1f9c6b5410f9246)) (q (w 0x4d40658331137a 0x1c02b80a9021e 0x126024888e80af 0x358c054c3df0789) (w 0x43e44b8895051e 0x138c10184090ed9 0xc642f985f7063a 0x1bd40248435021e))) (q (q (w 0x2244092812307de 0x1cec4388895105a 0x2c7c02986030ece 0x15c024410f912e) (w 0x31942464049802e 0x1d4024843500d6 0x2c7c029810f0b66 0x225c4478895105a)) (q (w 0x5c08a828d0e42 0x12614b80571132 0x1e5c44e857b01e9 0x225444880290b7e) (w 0x47c3e5888f002e 0x103402b811510e2 0xef40c987e900ce 0x494091864f02ee)))) (q (q (q (w 0x21c4416888b022e 0xa343aa8897111e 0x12402b8899022a 0x22340af89b28053) (w 0xa34390882d1122 0x22641988707137a 0x118c0d183f080cf 0x1e5c279857b091a)) (q (w 0x1c842df8c651676 0x1ac146877f0eaa 0x16cc0268067086a 0x20b444880490052) (w 0x223c08a8871112a 0x15c44c8897002e 0x146c66d4029852e 0x2ca026c88d0093))) (q (q (w 0xa602b888f0052 0x49409180610789 0xb44164804280c3 0x26442d98321012a) (w 0x2fd43e540678c06 0x22743468067023e 0x173c2de85770afa 0x180c39d88971122)) (q (w 0x225408a8871044a 0x6c444a4067802e 0x15c00b811510e2 0xa4065888f0166) (w 0xbc416c406b80ae 0xc8418f8095011e 0x19c03586250b66 0x225401480cb044a))))) (q (q (q (q (w 0x454301899110e2 0x1c02b8899002e 0xb0478d870c8053 0x5c08a85fd0d82) (w 0xa44d680570052 0x22416087a68053 0x1ae052802880cf 0x1ae444e80c90791)) (q (w 0x112c0b384a301ee 0x2040478eeb0a7e 0x10a43d381b1187e 0x20b4448888b0376) (w 0x1ac014888f112a 0x5c19889bd1132 0x15c08a8871022e 0x32403089ec81eb))) (q (q (w 0xc2a087c6030e76 0x43a08cc0f70c8e 0x10d408c889d02ee 0x1ac4478895105a) (w 0x21c408b8899002e 0x1782087c057022a 0x43c098c88d02be 0x2264447882d1122)) (q (w 0x1c1c4de828d0e42 0x2272087c0570662 0x1ac44a8119049a 0x45c301873b1132) (w 0x43c026801700ae 0x13607a80cb00ae 0x43e14687550301 0x5dc61f808319b5)))) (q (q (q (w 0x12bc08783c90896 0x227436780c90716 0x225441688910232 0x1dd444c806b111e) (w 0x5c19889bd051a 0xc5c07a80cb022e 0x45402b8871009a 0xa34390815e809b)) (q (w 0x12419889bd0e0e 0x32c026888d0bc2 0x223c416889101ea 0x336a024c0571132) (w 0xa34390888f18ca 0x3da026c0571132 0x22740b38083804a 0x14fc07987cb0676))) (q (q (w 0x32c11280fd063e 0x222c0dd8693009a 0x1ac0148871112a 0x1cec4c88331137a) (w 0x1242d980810c06 0x4c400b811500ae 0x20b444880490c4a 0xa343908899111e)) (q (w 0x15c1988707137a 0x1361598049800e 0x1ae4570808f0df9 0x13406581b1187e) (w 0x223c44a882d086a 0x1c6c4de80290b46 0x48c09280170662 0xa608a805710e2))))))) (q (q (q (q (q (q (w 0x1ae06581b1005d 0x2254014888d009a 0x45402b8871002e 0x13403380ca8053) (w 0x12402b80290b66 0xf442444029800e 0x33ac01384c91a06 0x1b5406c8531007e)) (q (w 0x222c01481bb022e 0x1a4a013c11510e2 0x222c014802701b2 0x30aa013c331137a) (w 0xab41558cb70966 0x45443886d5022e 0x5c44a806b0052 0x22340da811510e2))) (q (q (w 0x5e19889bd004e 0x66a013c33b063d 0x17f43bf871b0d02 0xa2024c28d0662) (w 0x1c00b8423032e 0x2abc694850e802f 0x1a22014c5310a6a 0x64026c09d07de)) (q (w 0x5f415880cb0d1e 0x744402880d1036 0x10d400b811701ca 0x6f200cc163018e) (w 0x206c15880cb044a 0x1b0400b8b8d101a 0x15e0b185fd0da6 0x5c4068a2103a5)))) (q (q (q (w 0x6600c805680cf 0x45c56f8c0f0745 0xbe40484057859e 0x1a2c29d809d0be6) (w 0x88c1de82550e6a 0x15c6ea83210486 0x5ec0be82b10196 0x642ac8dd1059e)) (q (w 0x17f436981150b46 0x31c03386030ece 0x58c5c68805086a 0x1b044b44019802e) (w 0xa6a035c0170bfa 0x994035804d0446 0x5ec0be82b10196 0x17f43608019103a))) (q (q (w 0x201421a80c700ce 0x6600b8163171a 0x1be40408263091d 0xf841fa84a5089a) (w 0x2b8411886ff08a6 0x10d440d8afd0c32 0x168c19889890e36 0x205435c880d102e)) (q (w 0x5c15880cb0032 0x100424b8ad280cf 0xbdc10286f3076a 0xc846ea82230486) (w 0x1d4412e826300ae 0x19c6e886d7059e 0x10d408a82b10196 0x180c3b385fd0da6))))) (q (q (q (q (w 0x203440288170b46 0x6400b88150d72 0x2cec6458ae080af 0x64198871b111e) (w 0x292033c0570156 0x45c00c80670782 0xeaa02bc0571732 0x19e44784f30e22)) (q (w 0x20433c821d1451 0xf84252844d0796 0xdf437f83f508a6 0x2bf457082311676) (w 0x1ae405a87bf058e 0x205c402880d102a 0xcc44c4871b002e 0x21140b285fd0d82))) (q (q (w 0x30b46668a6280d7 0xad41bc8899196e 0x2461ca82c10576 0x26745738ccd0a11) (w 0x89444a8003105e 0x223c0488333063e 0xa343bf85fd0da6 0x45c055884502ca)) (q (w 0xe5cc8b8d01f2 0x152429e8715156d 0x874028876d0b5e 0x259c346801b009a) (w 0x7d416382cd1646 0xc4248265016a 0x10d400b884500d6 0x294c2fe86810d82)))) (q (q (q (w 0x59400c80c70c0e 0x14dc62d400380ae 0x664c280bb1562 0xe5200dc41f111d) (w 0x58c1bc81d10276 0x13616788491cea 0x26240658c651495 0x15e00b879d0662)) (q (w 0x1f040ae810d1a79 0x45c63a8333029a 0x45440d80fd044a 0x1f8c1748017101a) (w 0x3194118819b103e 0xcc44c4871b00ae 0x1dfc2fe86810da6 0x1e7440a880d051a))) (q (q (w 0x15e0528003002e 0x206c035c2250d19 0xacc068409184ca 0x5c40a80cb15fa) (w 0x2c8c174881a813b 0x203402b8165013a 0xc2fe86c1002e 0x114c12f8ae080af)) (q (w 0x45c1e0888f1676 0x261405d816303aa 0x56a04ec3310e36 0x2a0441740ab8c1a) (w 0x17f43698c5d004a 0x227405ac6030e76 0x11ac11283d70156 0x1e9c59d889508a6)))))) (q (q (q (q (q (w 0x2ee2d180cb1122 0x31e3a68c650f0d 0x45c1ca80ad03a1 0xb3c63a83210666) (w 0x31c2ea80aa815b 0xcc44c481151c2a 0x1b4c056822511be 0x181470540d18bfa)) (q (w 0x66c15e87fb056e 0x2b411280d1018e 0x262438d81150176 0x17f434086d30662) (w 0x168c065828d0efe 0xc02b809d05d2 0x66c07187f48177 0xcc438d80bb111e))) (q (q (w 0xa343bf85fd0d02 0x209422440bb80ae 0x225451d8577077e 0x22641748b1f0b9e) (w 0x1e9c59d845308d6 0x2ec0b2804d111e 0x1b4c08a809d0196 0x180c39d85fd0d02)) (q (w 0x29404ec0570006 0x2c4403480188177 0x1c044174019930a 0x19e62e80670162) (w 0x114c38089330cdd 0x2c8c1188b3b122e 0xcc44c48c5d00ce 0x32c0b285fd0d82)))) (q (q (q (w 0x592033c1150032 0x75200dc0cb0036 0x17f43698069804a 0x2d2068c6030e76) (w 0x34404080b11452 0x2d62fe86c1044a 0x1c1415e872b033d 0xccc12440d189e6)) (q (w 0x2040ea8117063e 0x342071c0cb053e 0x32c00d8067016a 0x17f436081150032) (w 0x27405d82e902ca 0x207a001c00300ae 0x71a00dc79d18ca 0x2e3202bcab1015e))) (q (q (w 0x13fc2298b9909f2 0x5c40584f31676 0x454198898910f2 0x16dc271836a80cf) (w 0x2762fe86810596 0x814205847f05a5 0x1fac0b78590816b 0x181415e8c1a8177)) (q (w 0x2ac3f58887056e 0x1dfc38d86810336 0x21ec14683310bfa 0x4542d185d510e2) (w 0x19c43c80a501a3 0x351438a4067822a 0x1a041ff809d016a 0x1db410f82270d82))))) (q (q (q (q (w 0x2c84419811b0bfa 0x45443f882910f6 0x31743808806813b 0x1ab408a80171016) (w 0x1a043bf83690fd6 0xcc42fe828d0e36 0x640658df1013a 0x202c438806702ca)) (q (w 0xba40018115002e 0x19743ac8b008007 0x89405640678f1e 0x1f0204ec71f105e) (w 0x219436e87e30e46 0xa343ba8823144a 0x39638e8618816b 0x3d600b80f3902a))) (q (q (w 0x1b4c33d83a70139 0x3c3c2f0409d8bfa 0x2b42588dd481ef 0x17f4369811501ee) (w 0x3f622f8b3a81f3 0x13cc32e82b11601 0x27604e80ca821b 0x43600180f5021a)) (q (w 0x3e608b812f01f1 0x89406386c91c79 0x262407c80ad0782 0x45c2fe86d30662) (w 0x32c59b81150326 0x3d408a810d015e 0x33d441d40f98006 0x32a086c115015e)))) (q (q (q (w 0xf4603810d00be 0x1c6c08a819b0fea 0x17f434086c10662 0x223c460828d0efe) (w 0x17e00180f501f2 0x1e740cd81cd0fc5 0x117c38d86810efe 0xcc42fe828d016a)) (q (w 0x5c40688130c32 0xb41128e3c81eb 0x56437480ad0782 0x17f436983311312) (w 0x2e1c18f40f98196 0x1164279822502ea 0x223459d88950f96 0x17f4369828d1122))) (q (q (w 0x38f4302801e821f 0x43c05683c1044a 0x45c09780f9057a 0xacc065809d166e) (w 0x17542d185fd0da6 0x434065401f81ea 0x2b43fa8c8d180e 0x1c6c36986810336)) (q (w 0xa3419885fd0efe 0x45400f8815111e 0x7e001805f002e 0x17e09784f30d7d) (w 0x7440b184f31539 0xcc438d898900be 0x17e00b800301ca 0x1cbc41b807d0e61)))))))) (q (q (q (q (q (w 0x1974580803d074e 0x2aa45be40f589e6 0x172c1e0833302c6 0x3d459b86cb022e) (w 0xb3c36980ad0436 0x5c07281930bfa 0x164c00b80e50cf6 0x17e001801f00be)) (q (w 0x14ec39a8e3b00ed 0x28bc2f9837d0926 0xb3c2ac860d01be 0x180c3b385fd0da6) (w 0x21406e875680ef 0x32c58087af061a 0x37e410d82ab056a 0x23742c98605015a))) (q (q (w 0x1a0441887f500ee 0xcc42fe87070da6 0x20e446c88c1059e 0x17c40a88d1111e) (w 0x7c2d18003002e 0x1d3c37180aa80bf 0x7440b18a9c810b 0x1c6c2798085026e)) (q (w 0xb0437440858662 0x21459b812f0157 0x2d419889890cf6 0x5c2d185d502b2) (w 0x72a042c00300be 0xaf42c682b7085e 0x20e403b88dc816b 0x2d404288d1111e)))) (q (q (q (w 0x7e00f85a300be 0xf2c30885c10cf1 0x2ef42f984ad15da 0x32b42bc80c90b02) (w 0x208c16789f31366 0x2034409881b103e 0xcc44c48817100a 0x1d9c39d828d0eaa)) (q (w 0x17e3038a530c06 0x63c07b87271625 0x3240114085911a 0x14e42bc84f109de) (w 0x231c46188cb119e 0x286206ec6030e76 0xb9c38f874f0c6a 0x5c02f8cf5074e))) (q (q (w 0x3d41d3872e81eb 0x3d600b805f19ea 0x1aac08b81630781 0x37407a80f7966e) (w 0x21402680cb00ce 0x1a0436983310e0e 0x5c0b2805f0bfa 0x5b202fc01f0006)) (q (w 0x19e46388cf0c1a 0x652042c04d0195 0x17cc2fb860b0926 0x206c16789f301bb) (w 0x3d63018767101a 0x231c167853901b9 0x3763018767111a 0x3e631b85771229))))) (q (q (q (q (w 0x3e430581290ca9 0x1c1c44c8b1f031e 0x3dc39740f98662 0x32c67a8059074e) (w 0x1b4c06e80f9009a 0x17c07a85fd0d02 0x5c001801f02ca 0x32c646811a80bf)) (q (w 0x59408a888f049e 0xf1a02fc01f00be 0x1c1c3d183430dca 0x2f7a06ec8170662) (w 0x2f640d58b13133a 0x63c44683310e0e 0x3d60b28017101a 0x32b406e83dd1771))) (q (q (w 0x204c40f871d1366 0x26243838165002e 0x232a06ec5590662 0x316c0e940f78b62) (w 0x2c0407b84410102 0x15d41588577077e 0x2b4065821b0ade 0x1c1c25f8165009a)) (q (w 0x17f434086d30662 0x3d406e828d0eaa 0x17e02f801f0006 0x2054447824f0109) (w 0x17f4369868100be 0x17e00f8165002e 0x5c40680911359 0x2cec085408582ca)))) (q (w 0x24421c870c8123 0x45415980cb1476 0x180c39d85fd0d82 0x2c7c44a888d010a) (w 0x123 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123708078497906),(1,123159195369504),(2,131956496031856),(3,33),(5,121506706407539),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,1523743),(12,70730646882077102776377503),(13,106394327274890660430479390),(15,8670978623222319603744),(17,7261360160768999016160686343028808),(18,886458769066763287439075631142),(19,11437526291493953937430),(20,1080987619452747920),(22,837756952402600033),(23,355810211233259546),(24,508965588274774033),(26,8634008563437687357575),(27,5829873752060033720375),(28,15704342625),(29,1080987614889164912),(30,123155973906577),(31,68009235401678003683598391),(32,4746653354684074017435684610555951),(33,264949393471234821048244518918),(34,7748569343253120401548),(35,9150517408498885935224),(36,7718002717),(37,1121528264047263861),(38,777520042288821534622306721839),(41,58830448975883),(42,102815948431406),(43,71032878336978560576905350),(44,62128917176352),(45,1843357),(47,8855446063959415119904),(48,193140409412957761349448032266),(49,508960090381475872),(51,916150590958427589092915658802),(52,7261870236194924886751148287385638),(53,56628540203050),(54,1053956125547126926),(55,123708078530705),(56,106391228158818840012849184),(57,9150620991290315456632),(58,517972787932028935),(59,571964872399117603029169659938),(60,711654513233231905),(61,1013426478418354370),(62,508960089508675613),(63,1117024659453141020),(65,487335862066534817218844251585624603549734),(66,72846414743958975927271479),(67,10671562887),(69,15385638513046738026555),(72,40047740026387970680176028159964536864),(73,132506855489552),(75,10551893424771143294983),(76,113809185431598),(78,69520097600350353097646135),(79,3925084979188555456416044043180431839082921990),(81,871582331471045677205097463840),(82,1925234),(83,109411956121223640170160143),(84,1468231208118312966),(85,106394622796628697407037472),(86,11437697461266552381478),(87,8671005642625087955083),(89,53328461684762),(90,16712081639),(93,594281947732747442711941267503),(94,98967590600871),(97,98968060395688),(98,12081029255),(99,7140002461224194863017067664433184),(100,544997683828957216),(101,1425454),(102,15100739608),(103,166029410197518),(104,72846451439228810384818208),(105,6899902025021552533650),(106,74959156745256790626099255),(107,1008893738242678880),(108,123708951249053),(109,2292159898610926774211236304338950),(111,544998780857442359),(112,1085484072456282306),(113,6288294768180233692989489680932902),(114,72543814246051163528232990),(118,1121528812058198197),(120,579423645094361308429138911249),(121,8855446074957416890398),(125,1548467),(126,53331615809553),(127,544998783004925981),(129,950359589014364275),(130,1012721392360838498943123038222),(131,544998784414605372),(133,8892384608998594437216),(136,121510196502728),(137,4868357728522233254449997796343838),(138,183),(142,3724613747799689189565418533813900939521941531),(144,2028377149487147582856308617043978),(147,15100682354),(149,123707273224246),(150,74962293200719307437859016),(153,13208990254245236752422),(156,842260551895662620),(157,11437814574651831443511),(159,842269347921682575),(160,1657386792058101839),(161,12081029262),(162,123323420653510604347793440),(163,851276547444940830),(164,13023761647441990115342),(165,932356183070220359),(167,15101182066),(168,6936818043812565958807),(169,70730646877534465519607850),(170,6641602578040927518875),(171,98967590625448),(176,8892285520461749043342),(178,15705309290),(180,74962293200719308578742414),(184,1008909131539685472),(191,16175120609),(198,86871888846983),(199,8855364999164914704442),(200,15101083805),(203,1843223),(204,675590526942658574),(205,14021083914121372983325),(208,1417262),(210,132506252230813),(211,481928594797707293),(212,12617941163),(215,128657893621806),(216,3800277003004276858903),(219,842270997390508185),(223,74960263522864768336977945),(224,481941788937347119),(226,122414290985279242134347798),(228,1288047087694561294),(230,1121483179171127326),(231,12987016787981905428497),(240,846776797517463667),(242,126458938376337),(243,132503231922192),(245,702628070041722940),(246,74962256091027588089315472),(251,199027308748835),(252,873790146729820294),(253,94018043199622),(254,873796743799586950),(255,124804368777350),(256,1040455772629549103),(258,14905419600110310195234),(259,873791246241448070),(260,873793445264703622),(261,873797843311214726),(263,1013430876666192066),(266,8523409193479026483315),(277,194071386480720),(278,127008761045161),(279,123705662513182),(280,193520556769312),(281,837768498012889146),(282,58829241442374),(285,819750800968704134),(286,14020534388105281364028),(287,1035927981128999046),(290,7302553858654636807934968194465862),(295,128657894269024),(309,1193230081073897596169519801971692696416436234),(316,1859771),(317,102266259726495),(318,62266837758503016538882063),(319,1053937981860438154),(326,413),(362,143617366974359995321851920390),(365,517972787597033551),(367,91282164170820652770910246),(372,1892559),(378,13355960685452451438671),(382,203417369329699),(384,1035951623313670344),(389,9187559539075991535731),(392,1711434386572271645),(401,113652235457531251960594505),(403,114363102224523),(405,70730646958599258543751206),(408,428),(410,7785553997),(414,1171591),(415,74962293200719307437891782),(420,1532018),(422,70730425516644616888909871),(425,136905573703833),(427,3579024151714457591822),(431,1121520016502046865),(432,136354475212893),(435,62265066808017147323080719),(436,14021083914120836112413),(440,8486434621845811880075),(441,6862837367098044964922),(449,8855148782952561377310),(457,1053956125546889354),(459,8855491060922825105507),(462,106394327265887860229415000),(463,113813212414094),(467,1302675),(468,104580717400720310513418266),(472,62129588371516),(476,708172430461504676964849680406),(477,12550660142),(478,1841990940500246534),(480,517946396431826966),(502,1751918947952836614),(505,34156176172663297475412002),(513,856725236946700818914455543838),(515,1823976542863319046),(516,17531121683048928624328710),(517,255045873156951779398740230154),(519,8855432565811024363635),(520,66528171884641),(524,1080987619452698768),(526,13355960682153647923242),(528,233649375363086),(531,1035944476555198579),(532,463901001343295505),(533,1824012831176761416),(534,9187559539076595515507),(536,1837523630058872904),(543,1504246261309063182),(545,1504245711217672206),(546,113810125045895),(547,8634004054886901760030),(549,14351814606019314769930),(557,7707602885330583078687521311957064),(567,10201333784),(569,1116978477548396571),(570,1085496166949920910),(571,8302030238648714027038),(583,463901001343385614),(588,9150666027836277719184),(592,72543851162083700652507251),(595,9150666051479267647654),(607,15705333875),(610,136352059785368),(614,74962293200719307437867208),(622,16173678608),(626,1121528813467484317),(629,190221015138330),(638,12987516713378261499920),(650,1085493969134788764),(651,8634085146068742012954),(652,11437499269896189689875),(656,7342497225311909192203862630547462),(662,247603725516224686323537100806),(672,1693419988130267192),(673,15436898419),(674,202317723697232),(704,13208413748962376736809),(705,12322934006825047416849),(707,13282160193960348811304),(713,16711999657),(718,208914994790460),(722,111611101716619),(723,208914994659388),(728,202317723664464),(729,17594266599438),(730,114363101986891),(734,108203325485551235583762470),(739,53332488683552),(743,7261682063565781206096727329161263),(745,131957301805228),(748,1121530463741853896),(749,14228701299),(753,4169446096401324277786),(759,108203104070562660382826534),(764,136904768725107),(765,1080992564033462302),(766,432),(768,916150591327488634579128811570),(769,420),(770,16711590045),(771,416),(772,424),(775,1612416773058781282),(780,1008893183318556702),(784,15704998003),(786,17594266632214),(790,10067083290),(793,10671562779),(796,7600842272124739649670),(800,136903225057395),(801,14027399283),(803,13893181555),(804,136904030224499),(806,121510196109427),(808,58829241442318),(809,517972787932479526),(810,63779392733266),(811,2039977),(814,53332488618016),(816,1080930438875078768),(818,58829173923866),(821,7785513052),(823,10671571097),(825,14315123789751604543522),(829,1302663),(831,8855491120852516995114),(832,3547451),(833,517976086736068650),(838,3154460710),(839,56628540203022),(845,1080992568462647392),(847,3547423),(850,30226244894692669781499910),(854,113810125070475),(855,1657391190910001255),(856,247605539200129040543652315146),(860,53331481591834),(864,3547439),(866,126457931768014),(870,12617949363),(873,3547447),(874,1013393482733314071),(876,9150666051479267827827),(879,1116992770998689846),(884,106394622638973023098249248),(893,711649014735487006),(894,262466865186225991416331452422),(895,6174687258),(896,10671513714),(897,1117005965138223182),(899,3514703),(900,1585320400450592800),(901,100953866267494516076961806),(904,10671562894),(909,3514715),(911,1035908187906162790),(914,66528171884636),(917,16711590002),(919,1080944184179867760),(920,702641815480746012),(923,114856808354500720858873916),(925,3449191),(927,134704335847539),(933,12766074727402136289358),(937,1053922586415644778),(941,17594266656782),(946,4868357723079779336619110674194458),(947,3449203),(950,58830449360938),(951,59380809195562),(953,127008761045127),(958,7600900817820719300686),(960,614090803558139176332473483398),(961,7158178969948368552070),(965,63779392602162),(966,810742502202245148),(969,134704335569011),(970,1711431637256331309),(971,6510280736),(973,9187564043226314096814),(977,1053929179525505054),(989,111230030895656834744254561),(1011,10551749296938616569873),(1042,1085496168627699915),(1045,819735405792378934),(1049,517973337956999210),(1051,927821796849270862),(1053,1008886590141939808),(1055,70730646877534465519370282),(1056,12322934001327489499150),(1058,1187886),(1063,102265252970649),(1065,1008893737839968352),(1072,9150666050929376960608),(1075,66528171720760),(1158,1360112928807968785),(1162,62129588469840),(1163,9150621011629736509529),(1165,9150666047626010296409),(1175,66528171753532),(1180,837755303000948879),(1181,8855473062466563088465),(1183,594245071879327059109264850984),(1184,3481959),(1187,1080987619453108368),(1194,1360143716006092842),(1200,15503401095),(1203,1360145915297783822),(1207,1720343),(1209,1711434386102509621),(1210,1657391190910009385),(1216,16175079631),(1218,113811198828698),(1220,3514721),(1224,3449143),(1234,16711639221),(1236,3481903),(1237,67705712620638843091812430),(1238,1974318),(1240,2028471242300489109506482273075206),(1241,508960090113040416),(1246,3514655),(1248,113812004135051),(1252,16711852213),(1262,10551893412126692392977),(1273,8633787858466026315806),(1275,8634112177563386011744),(1283,15033663581),(1284,16108069073),(1297,87421510336535),(1298,1116979576859156510),(1309,13208332681418425950255),(1311,113810125013127),(1318,3481963),(1321,3416427),(1323,12322906979729724809230),(1329,1711429987989159996),(1330,63779258589244),(1331,1585329197751590944),(1332,202317723689040),(1337,1368199),(1347,113812541137055),(1349,195),(1350,53331682918429),(1359,282280555386451356831061598235),(1362,1558304300244131869),(1364,87421510361227),(1375,16712106153),(1376,6715263390866586460175),(1380,3506289),(1384,23879015370781403396653070),(1385,6510231626),(1387,1630365194696540234),(1389,8265069173412978876431),(1390,8855364983772758269967),(1392,190222021771290),(1400,12987052816778052313120),(1403,911196413097220814963944988702),(1408,1080987069696835665),(1413,594281947732747471300585766943),(1421,1612345298024603689),(1424,8634112154473641828406),(1430,8855148803294063091727),(1435,10671538315),(1437,6510215200),(1445,12080783472),(1447,1843281),(1463,1228871),(1467,16712081577),(1478,113810125045905),(1482,680007),(1485,14094164121),(1494,14020070494803673833564),(1499,9150666051479267508390),(1500,1504261104783188038),(1515,136901546647657),(1520,8560329705972183711912),(1524,15100879001),(1529,16711647385),(1534,1612416766616059942),(1535,13208990287230585585702),(1549,819754099772031030),(1553,8486322025257252274310),(1556,123709823770769),(1557,12617949337),(1567,1288047087694594062),(1576,8523413689381267292294),(1578,873796744135131270),(1579,7158124910807975280774),(1582,13892837511),(1585,8523413684433464967302),(1586,1585329197751205905),(1587,10403102867),(1603,127008760782983),(1606,8486511180284925698087),(1612,208914994700348),(1613,711647911263723535),(1614,927828394320977935),(1622,12987016787981905813536),(1628,56826413423925238221193362),(1633,127008760971335),(1635,8264857502583775559738),(1655,56826413423925238221193367),(1658,11745353863),(1665,15101141148),(1672,1085466476847177758),(1695,8892344068353730928655),(1696,1121498023584841758),(1697,129203220398110),(1700,136901748301977),(1701,6789158515682003042448),(1703,8855364996965891448886),(1707,7600878300365559554063),(1712,128656552321179),(1714,102265051635847),(1722,1711429987988897821),(1770,11437499272096421175318),(1773,1053941280395296874),(1776,927840490828922958),(1781,1008919573410086987),(1787,8264843986837359870045),(1790,1288046537804488718),(1797,1035926881885814886),(1802,9150620988537844391975),(1803,1116996623987441784),(1807,10671571079),(1811,8634112112688173015079),(1831,15101190289),(1835,12147990681),(1849,16712106137),(1858,932341341542989959),(1867,1080949679992332315),(1869,3947959033738672971790),(1886,1080992567254687822),(1894,108203104088588605979025455),(1931,810742502202146832),(1963,1080965076914143279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x24406ec04d1359 0x1a043698165010a 0x32744b340858bfa 0x1b0415980cb0582) (w 0x59400b880d0bfa 0x8d416083728123 0x45433d8c63077e 0x12fc0b2888d0566)) (q (w 0x37404280910216 0x5942fe86d30d02 0x17c00f80030122 0x81202fc0a5003f) (w 0x18ac21589730f2a 0x2bc465685bf0b0a 0x207c4118af71366 0x205c402880d1026))) (q (q (w 0x1dfc3aa83311312 0xb45804085851a 0x223404580919676 0x18cc57040dd8c0e) (w 0x1643cb83fb1236 0xcc4042871b01ba 0x1e7202cc165002e 0x207c08981cd0062)) (q (w 0x1ffa018c165002e 0x1974656818f06d2 0xcc44c4871b09e6 0xa343bf85fd0d02) (w 0xc40b280dd0122 0xc602f800300b2 0x3c43d780d70699 0x205412788c10196)))) (q (q (q (w 0x17c00180170062 0x5c08588148063 0x111c54f83a880b3 0x1c242798b3b0f2e) (w 0x204c198871b1312 0x21600b8817101a 0x21c159800d0181 0x1ba415e87111cae)) (q (w 0x2232043c2b7005a 0x24e4388408b8116 0x21c38080ab0cde 0x16404283311312) (w 0x79c07e8de0810f 0xaf415b802d0c0a 0xadc1608f16805b 0x1974045845f0e56))) (q (q (w 0xb427982bd0c0e 0xc402c8085010e 0x7e00f800300be 0x21e4016cd4f1675) (w 0xc6001801f022a 0x29408a80d110f1 0x32b2018c01f0062 0x220c6a784f30456)) (q (w 0x59408a887710f2 0x2cec22f84dc80b3 0xc402c887710f2 0xe08a801f0006) (w 0x245a00fc0710739 0x9944d6403185d2 0x15c6b2898480b3 0x13471380ac80af))))) (q (q (q (q (w 0x1362fe86810da6 0x225444e85790b9d 0x1cec08a804d1132 0x3274347404d8c06) (w 0x203402d80d480bf 0x29400b881f1046 0x1c6097841880b7 0x15e4042cb4f0b61)) (q (w 0x2272043c28d0eaa 0xc4444a408b8336 0x64403f808b010e 0x4540578cf50076) (w 0x1a04198871b00b6 0x21e146877f0bfa 0x1740228a090b75 0x2aa405085a50c9a))) (q (q (w 0x11659b812f0a62 0x2b418f833b1139 0x385406f889480bb 0x12641bc805d044a) (w 0x45c097846f008a 0x32c04e827b166e 0x16c28e8115010e 0x2942a185fd0da6)) (q (w 0xa542e940458006 0xe841d681fb0b76 0xe94004800f0026 0x1f8a007c0450013) (w 0x2074009c36901b2 0xcc438d8017101a 0xa343bf85fd0d02 0x36472781ec808b)))) (q (q (q (w 0x64065804d0002 0x1e72000c115008a 0x15e41c18461045e 0x206c411881d1026) (w 0x19345cd4045903e 0x1c43378531024e 0xac40c8802880bb 0x4022804d0196)) (q (w 0x6000814f002e 0x22cc2bc8b4f1229 0x445b88bf115e 0x292000c003001e) (w 0x3643f1837f006e 0x35040a38394801f 0x1bc02f80cb0556 0x29440d819b0fc6))) (q (q (w 0x2b2438d880d001e 0xa343bf85fd0d02 0x1a2007c017103e 0x1b4c112868f0102) (w 0xa6301873b0bfa 0xa444a819b0ff5 0xa3438d86810efe 0x15c06583310bfa)) (q (w 0x3c08a80d9014a 0x14d42078530801f 0x53c00781e50053 0x29a2004c009001e) (w 0x207c3ce800f88c2 0x13b420140379026 0x4c01b806f0a62 0x1c6c00b880d103a)))))) (q (q (q (q (q (w 0x1d542fe86810662 0x4e004828d0efe 0x17f436986c101c5 0x1fea01bc1150032) (w 0x89444a88f306d2 0x6472780cb006e 0xcc438d811501b2 0xa343bf85fd0d02)) (q (w 0x794009c0130012 0x4c0a780130052 0x228400787aa8027 0x7040658a870562) (w 0x222c45b88af1166 0xa343aa80131022 0xc00b80010012 0xacc02f80ca8003))) (q (q (w 0x3e00b881b0582 0x6000817f0005 0x14c2009c1a5109d 0x1da01bc4e50a2a) (w 0x208c4068805102e 0x13600b8d430b46 0x169c03f838107e5 0x161427682150cd6)) (q (w 0x134c26d85410a62 0x22740df860d0676 0x1dfc3ba882d1132 0x17423780a5051a) (w 0x1e0202bc51d05d2 0x2cdc633805f83fe 0xcec6ea811703a2 0x15c0c8807f0116)))) (q (q (q (w 0x147402e867b08de 0x1b4c198871b05d2 0xa343bf85fd0d02 0xa5c11d4057814a) (w 0x1a613b80ca80bb 0x32a038c0b90195 0xa5c0604077846e 0x22e15780ca810f)) (q (w 0x32a048c29704fd 0x9d4065409d8552 0x2b615680ca8157 0x32a057c2a50195) (w 0xa5c16140b98546 0x34661180ca8183 0x318a06acc570195 0xa5c62840d7852e))) (q (q (w 0x31606280ca81bb 0x32a06fc13f0195 0xa5c5f040e38286 0x3d674280ca81e3) (w 0x1e6a07bc2970c71 0x1dcc06540f9852e 0x42e11680ca81fb 0x1262086c3710195)) (q (w 0x1cc065410f852e 0x11e02380ca80e7 0x32a089c7830195 0x1c00140198032) (w 0x1c17480008007 0xc007805a8197 0x14c2007c0cb009a 0x350c29a864108ee))))) (q (q (q (q (w 0x3e0078003002e 0x15a000c0070001 0x3c00080030026 0x15dc02e870a8027) (w 0x150404682bd08b6 0x13b44d684d309b6 0x14c433d81bf0676 0x1f2c44687a70c1a)) (q (w 0x32c08a8891113a 0x1dd416085d50b46 0xcc4383828d0efe 0x400180a500ae) (w 0x11ca026c013001e 0x45c1e08dd50676 0x694066867b01ee 0x1344d680030196))) (q (q (w 0xb042fe86d30026 0x3c0008057014a 0xdc00440018006 0x272411940098006) (w 0x32c001802906be 0x2c09d86488027 0x17f436980130a62 0x2405280b50b26)) (q (w 0x2a2c001800f0002 0x32c310814e8003 0x3fa000c0010006 0x4ac3f5853109da) (w 0xc43880a5022a 0x2608a8001110e 0x1dfc38d868106d1 0x220414683310bfa)))) (q (q (q (w 0x4ac3f588710012 0x2608a80010006 0x4ac3f5804910e1 0x29408a80010006) (w 0x5bc27d85e28017 0x1fac438837f10ee 0x2c44088830256 0x3e00181150002)) (q (w 0x3c00c84fb0175 0x202c09587eb10e2 0xc08a80170002 0x1640d3400f8016) (w 0x2204007898110ee 0x4ac3f588710016 0x3e00181150002 0xec2009c4fb0761))) (q (q (w 0x1fac29884ed06fe 0x220405a88830256 0x3c004800b022a 0x454001800110e2) (w 0x153c2a485f28003 0x158c5eb878a8007 0x132c26383bf0926 0x17f43698321022e)) (q (w 0x10b2004c6030e76 0x2e29a85310c82 0x23d2007c3bf01ad 0x2ff44124017872e) (w 0x3840b0844d077e 0xa6412844c8033 0x113a01bc5c5127d 0x27743db4049877e))))))) (q (q (q (q (q (q (w 0xd74000404d903a 0x1661a4800080af 0x231a02dc68311f1 0x41202ec68300fa) (w 0x514546876d086e 0x239c465881f002e 0x1c8402e88831096 0x1762fe869f051a)) (q (w 0x20ca02dc05b1205 0xda03ec8d50d36 0x1f446b4037899e 0x296170800080fb) (w 0x205ac3850001 0x1a400040bb8c8a 0x32e0c5800080d3 0x2070c1870001))) (q (q (w 0xdd400040f78306 0x4160c4800081ff 0x208cc3890001 0xddc000411b830a) (w 0x4a61b78000824f 0x202ac0550001 0xe1c00040ab8156 0x4c61398000825f)) (q (w 0x331a09ac0570811 0x33bc000413b80ae 0x50e65c8000827f 0x206fc0df0001) (w 0x15c35841459a92 0x53670b8000828f 0x209cc1390001 0x6dc000414f8efa)))) (q (q (q (w 0x436086800082b3 0x20adc05705a9 0x1cc000415d934a 0x57e02b826a80e7) (w 0x2023c0470001 0x34c00041138226 0x5460a8800081a7 0x20b0c3bb0001)) (q (w 0x9e400041679382 0x15e02b852082db 0x17da000c1710001 0x48c07380e91642) (w 0x2c8436f85f081cf 0x5be2798bac81d3 0x8841918465006d 0x20cc32987971676))) (q (q (w 0x220c33087b9002e 0xbbc1df816f11ea 0x2b405781570726 0x1dd40b2805b108a) (w 0x18244a0828d0efe 0x96c03e80ab00aa 0x16fc20840378176 0x2ae341887e80ab)) (q (w 0x1dba01bc007006d 0x1d9c30080670b7e 0x211437441578c06 0x1fc0ab82c502b2) (w 0x2ec146872100ba 0x1f40b2800700b6 0xde12d80370176 0x32641628379024d))))) (q (q (q (q (w 0x6bc02a86610c02 0x1dfc03980bb02ca 0xdc3018767051a 0x16e1e88392806f) (w 0x230a02ec0990899 0x1a433f41418282 0xdc02c415784b6 0x1a920acc0ff006f)) (q (w 0x15943cb8125094a 0x1ae419185f10632 0x198430080170c4a 0x239c47a881f1106) (w 0x10d40b1816500aa 0x25041468775008e 0x2ec30187670c12 0x1c02c803702b2))) (q (q (w 0x23d420e88ca80ab 0x21140b7876482b3 0x233a0b7c28d0efe 0x3940b7890314ce) (w 0xa34390816302ca 0x16401b80550176 0x2ec0d74037800e 0x47201bc03700ab)) (q (w 0x11744d98cad03ee 0xa3439085fd0d3e 0x182452683310e0e 0x47614687550282) (w 0x1a0c1d882850269 0x124c56982fd0dfa 0x2cec2798463098e 0x10d42d98117024a)))) (q (q (q (w 0x5dc0b986030ece 0x2b4c2f78320826b 0x113404f83f50452 0x114c233884711c6) (w 0x34412d8b3b0d06 0x70c1c983bf07a2 0x1b4c08681350102 0x250414687210bfa)) (q (w 0x5dc0b980bb0c12 0x13cc025866a813f 0x1e9209ac8f30b7e 0x31941fa845300ba) (w 0x22045908ad71676 0xa343908135013e 0x191c05d8609149a 0x27e3a0824480bb))) (q (q (w 0x27a030c44b00c2 0x1d41c983ed077e 0xf8403085b30102 0x5c47d8b3b0f2e) (w 0x212c47388f51106 0x18a40b9817700ba 0x18244a0810d086a 0x16d202ec0b30176)) (q (w 0x27cc22985ab0132 0x186440e85fb0036 0x293414687211036 0xdc02e80bb0c12) (w 0x3af441f401b80b2 0x11740ac88fa806f 0x15f4011405d806e 0xa1417d8613028e)))))) (q (q (q (q (q (w 0x232439b866b0a72 0x47423188c71d7a 0x1dfc3aa80bb0282 0x2cec3048941051a) (w 0x15a04cc17709e6 0x5c46588fb012e 0x2cc0b981770132 0x29342fe869f0176)) (q (w 0x2cec1f0805d0c12 0xb43908a4d0462 0x39405d828d0c12 0x154003801b00b2) (w 0x82a00bc115135a 0x113a00dc0e10236 0x14e4014c0290c1e 0x4e43328836805b))) (q (q (w 0x15608280cb02c6 0x1b200bc161002d 0x207202bc07107a2 0x113202ec81b0d06) (w 0x127403d820f0222 0x5ac040862512de 0x364323807f0eb6 0x44c002805d002e)) (q (w 0x1b600b80bb04b6 0x1ee06280b51855 0x15e05d805700d9 0x2ec02b80af02d1) (w 0xbd43da4057802e 0x26f40cb804d13ba 0x1b63048a4d0662 0x1b204bc12b1615)))) (q (q (q (w 0x17402b8037108a 0x2ec12d8113000a 0x56202ec9ad002e 0x25c36a804d00da) (w 0xcc44de884500f6 0x96c01b8609149a 0x204a01bc0bb008a 0x13640d881d083a)) (q (w 0x15c02e89ad006d 0x1abc3974037802e 0x34406f871f0ea6 0x15e086828d0eaa) (w 0x15c038803501e9 0x12842634035821a 0x72408b80df108a 0xcc44de80d10102))) (q (q (w 0xcf4539809c80af 0x1cc01a804500ae 0x26b400b80bb006e 0x1fac5528876806b) (w 0x16201bc12b1102 0x2ac4414035806a 0x4043c940579102 0x1b607f803480bb)) (q (w 0x221c44081071105 0x43402d80d080e3 0xc8c27b802280b7 0x27cc2bc8bad066a) (w 0x206c40e8a25103e 0x26f44a08c3f102e 0xcc430487750efe 0x2040238435051a))))) (q (q (q (q (w 0x58c05d89ad00b6 0x1892011c06d006a 0xd40b18017032e 0x8c05d8017008a) (w 0x8fc0d2818c808b 0x30fc040809d0116 0xcc44de8163002e 0x14bc2298650808f)) (q (w 0x125c143815f009e 0x16ac276841b092a 0x1341d489f309d6 0x206c40e88130f46) (w 0x29340228047102e 0x2ec19886090e36 0x58c00b806d0046 0x8e0038059006a))) (q (q (w 0x5c01189ad0015 0x12dc2ec401780b2 0x8e32186c5084e 0xecc2fc83e90bb5) (w 0x8e01183010a5e 0x5e08a8161002d 0x129a01ac4fb125d 0x1b6400b40458172)) (q (w 0xe52023c0bb097e 0x12fc00b8129008a 0x2f2022c0590176 0x42c5db80b5025e) (w 0x5c022812702da 0x2940d08010808b 0x2b402280fb03c2 0x1992022c9ad00b2)))) (q (q (q (w 0x220443b87eb02d6 0x3fc022404d9016 0x1ba41a78d4a80b7 0x21140718197035e) (w 0x20408b83311312 0x46c070805e80db 0x42c036405f802e 0x189461f8081013a)) (q (w 0x16c0228163002e 0x11c19889bd097e 0x17c3f1405b8176 0x2074409866501fa) (w 0x2ec25f804700b6 0x1160228163002e 0x112023c0bf01a9 0x45402c8007135a))) (q (q (w 0x16e1748016808b 0x232c5dc88451601 0x1c1c3aa87bb11f6 0x1a4198828d02ae) (w 0xa343aa808480bf 0xefc02d805f000a 0x2e42b785750aee 0x5c03484bf0226)) (q (w 0x12fc07e8016800b 0x131a002c00500d2 0x17e093813f0206 0x2114097800d008d) (w 0x11c1488010808f 0x5c25f810b00be 0x4602d80bb000a 0x49c18282ff0c75)))))))) (q (q (q (q (q (q (q (w 0x140228011016a 0xfec6618ad08023 0x7e437d875304fa 0x5c08d80e1029e) (w 0x13ec1d4404782c6 0x6840aa40698fc6 0x2ec25f810b008e 0x11e008805b002e)) (q (w 0x1b650380b30a2d 0x131c066805d06a5 0x189408b811f00da 0xcc438d806902c6) (w 0x6c05d8163009a 0x114008805b008e 0x2740b68c868023 0x1c008401b80ee))) (q (q (w 0x16400b80050036 0x160b08115135a 0x3232008c1290351 0x8f40b24017818e) (w 0x23e421487bc8037 0xaec0a640459046 0xde408c807f006a 0xaec15a80c2806b)) (q (w 0xd601a8047824e 0x1ee2022c1eb0089 0x207c596804d9bfa 0x464038807f008a) (w 0x17c19889bd06f2 0x1405d8011006a 0x376c6ba878c806b 0x4641bc82bb008b)))) (q (q (q (w 0x1dfc0238b4b025e 0x2afa023c0bb051a 0x12c532405b8e7e 0x45c1dc80230c8e) (w 0x16c2638331137a 0x11400d8be900f2 0x4bc1bc828d0efe 0x1343ff40238232)) (q (w 0x464011881f165a 0x11c02f8331137a 0x1400880350176 0x16cc0d88c3e8023) (w 0xc6a011c331137a 0x13f201ac2c9066e 0xedc266845308fa 0x262400c847502d2))) (q (q (w 0x6630489410662 0xb442c080430d19 0x232403388c30a72 0x25404d80890032) (w 0x250401a80230102 0x180c3b389910c12 0x1ef200cc005044a 0x6434780890582)) (q (w 0x101c3a24019800a 0x219c2a083e50b0e 0xa343ba821d062e 0xa7c022c1250c1a) (w 0x26f42d98c3f008f 0x210c30489a90662 0x11f4096844c8097 0x22446387b508ea))))) (q (q (q (q (w 0x23e402580810136 0x662ea80050032 0x14b2024c47d0091 0x1db403a85c500a2) (w 0x1a3a025c48f1066 0xb440258043003a 0x160451d85f3006a 0x208c40e89f3044a)) (q (w 0x201440b881b144a 0x264430489410032 0x6600286030ece 0x24bc2ce841b1361) (w 0x76077815b05e6 0x7411380210ca5 0x26f42d98c3f00a6 0x1d9c2f9877f0662))) (q (q (w 0x18244a083230c06 0x24ba00ec28d0eea 0xef443c82f30862 0x23c6ab816902b6) (w 0x3bc00e8081012a 0x1b7c44085f30646 0x202c0748b21110e 0x64414887b10fe)) (q (w 0x180c3ba89410ece 0x1405d828d0c12 0xccc00440198022 0x180c4c882250636) (w 0x2a42b04009800a 0x2ffa00ec2251476 0x131c265873f077e 0x860028225022e)))) (q (q (q (w 0x13630489410265 0x14604482bf0f69 0x13202dcd3f0c31 0x7429c87b70092) (w 0xb4419983bd0dee 0x84004831f03ea 0x180c4c886091282 0x26c04a8081044a)) (q (w 0x260028089011e 0xbc458d80430095 0x189418f832101d6 0x3b3432983df00c2) (w 0x232446188350a72 0x25404d808f0012 0x18a42ea82250046 0x180c4c886091282))) (q (q (w 0x1cfc7394009800a 0x45c08f87d9098e 0x382a010c0090b66 0x22402887b50572) (w 0x2600280090042 0x2504016845300b5 0x206c40e80050c12 0x344464e40218102)) (q (w 0x2440d868f0042 0x4400c80050176 0xbcc26f85a68013 0x102c30a85f30caa) (w 0xa343bf887b0506 0x306a011c6030ece 0x14c14f802316ee 0x26f42d98c3f01ce)))))) (q (q (q (q (q (w 0x1d9c30489a90662 0x2204590887f0c06 0x2b0423e802c8047 0x8c024c0811aae) (w 0x18244a080bb1102 0x64004887f1016 0x260038011000a 0x96c008c6cd024d)) (q (w 0x2d430489a912aa 0x1044614807c8033 0x26a448687b502a6 0x2eb427685bf0c12) (w 0xa343bf88f511e6 0x19cc22581c48047 0x8c1308267040a 0x23cc47c85bf12ea))) (q (q (w 0x6442188df11ea 0x1d5419889bd05de 0x208a00cc15d051a 0x207411285bd02ba) (w 0x250400c881b103e 0x18ec36f40198c12 0xb1418282ff0be6 0x2d402b825b024e)) (q (w 0x6459086030ece 0x6600480050176 0x1462011c4210c11 0x874090404b8246) (w 0xa7c2d9826104ce 0x13630489a90046 0x13404482c10f69 0x237c42182ef000a)))) (q (q (q (w 0x23cc40d80190012 0x14e4049404d8176 0x2241de86f7003a 0x89402580950136) (w 0x327200ec04f03e6 0x74010804b8582 0x18244a0806b0d1e 0x1402686031322)) (q (w 0x102a00ec0190176 0x16cc133826101ce 0x18244d48023053e 0x122010c6030ece) (w 0x220440586091282 0x21fc43d82ef0042 0x2ec00e88811016 0x2600480050032))) (q (q (w 0x22008c0b50021 0xad46f04009800e 0x8bc40a40198576 0x235406c803e803b) (w 0x231c3da87d90166 0x189408f87e7005e 0x58c0028331137a 0x5945b786528043)) (q (w 0x18941128117032e 0x2405d802102c6 0xe7c6b04021800a 0xefc347808108a2) (w 0x8e112881d0ca6 0x14010868f1035 0x2ec0118008807f 0x8e00280211036))))) (q (q (q (q (w 0x1434782c11935 0x207c053803e8093 0x293401188130092 0x207432989f30c12) (w 0x8440d82250176 0x52c2b24021800a 0x2b5c14c854507ea 0x1d5444180570b7e)) (q (w 0x294c301873b051a 0x220443f8b210c0e 0x11f401440238102 0x1e9443b80810046) (w 0x21fc3f3802f187e 0x1cec0108b211016 0x58c2fe86030d3e 0x2600280090176))) (q (q (w 0x6a010c11d08dd 0x840a28bf306f2 0x1f7200dc28d0efe 0x65c00d8e97028a) (w 0x47c19889bd187e 0x1d2a00dc0bb0b66 0x1f4426381450926 0x16cc08b811f0036)) (q (w 0x6200dc3310e36 0x6c64e809b02ba 0x13dc06d4019800a 0x23445d68267087e) (w 0x59446e867f1bd6 0x1dfc383811d032e 0x17f436080cf051a 0x30fc2d981250246)))) (q (q (q (w 0x6e0028331137a 0x156400d80471205 0x16cc2fe86c1019e 0x1419889bd187e) (w 0x6cc08480d28037 0x13b40ce83790fe6 0x233c3e887250b3a 0x58c00d8ebd0e06)) (q (w 0x26f42d98c3f023e 0x6e146877f0662 0x1fcc03784f315b5 0x860028c9d033a) (w 0x14c456d80c90861 0x843128123077a 0x230c56e8095011e 0x1dfc381859d106a))) (q (q (w 0x3af439284ed051a 0x6400d809b119e 0x6600280bb0012 0x6e1b083fb0331) (w 0xce418a80030085 0x1142a082a1006a 0x65c0b2801b0c1a 0x156415e80f10aee)) (q (w 0x1d9c14687750da6 0x30fc07c85d50c06 0x17f43608005019e 0x16cc0928123022e) (w 0xe25f8331137a 0x33c0018047119d 0x26f42ac85b3187e 0x17542fe86c10662))))))) (q (q (q (q (q (q (w 0x12c00284bf01f2 0x2ec00280090032 0x210400e879c8007 0x207400287a30b06) (w 0x204c40f83310e0e 0x3a00cc0030176 0xcec22187c112c2 0x3c42bb85410f46)) (q (w 0x3e45128823057a 0x1c1c25f80090032 0x1414687750662 0x3e00188130176) (w 0x327400e851d01e5 0xb040028003001e 0xe002800f193a 0x1405d84bf0401))) (q (q (w 0x299a001c0090006 0x4ac43c8d4f0292 0x21dc4418e9b0fd6 0x1372007c0bb1102) (w 0x202c0178d5706ae 0xdc43c401990ee 0x3c198871b0032 0x202c0028d570176)) (q (w 0x45400482e90006 0x2cec4294003800e 0xc002808703ae 0x7ec0fe81268013) (w 0x6605d8392801f 0x10200dc0f90009 0x164c060401d96de 0x8e53488d88043)))) (q (q (q (w 0x2843978063106d 0xf400081d3140e 0x8609880208003 0x5740a8812f0019) (w 0x4bc0a1402983a2 0x304017c1150426 0x8a010c5930042 0xa344c487550dd2)) (q (w 0x2c0400480210662 0x2ec0b280050002 0x110a010c0030cde 0x23043d78deb011a) (w 0x1c1c4c482c10dd2 0x35c00d83bf0662 0x1425f81150042 0xc33780bb02ca))) (q (q (w 0x600080028037 0x74c03286570051 0x5c16f88c08043 0xcc44c48a070cba) (w 0x8e58085fd0d82 0x8c08c8021021d 0x140008b010012 0x45400d80030cde)) (q (w 0xd9c52b80148003 0x59401088371076 0x416083310e0e 0x2600280030176) (w 0xb6c1e184970085 0x194c01a841d0b02 0x323446a89f711ba 0x1ba446888c110f2))))) (q (q (q (q (w 0x294c00082c10012 0x181c4c486d30e76 0x6c19885fd0c06 0x2ec0b28005022a) (w 0xc1d380030cde 0x470f80028003 0x15405d80388003 0x2600180010276)) (q (w 0x58c09e8a070c59 0x24001800101ee 0x24ec041830a8003 0x1cec2fe86d30cba) (w 0x50a004c6470c06 0x298c12d815d06f2 0x1dfc004807d11b2 0x28c00b8a07051a))) (q (q (w 0x4540b283311312 0x73c2de87bc8013 0x5600f80311236 0x2400a88610655) (w 0xcc44c48a07002e 0x4540b286030e76 0x1ab408c800e8013 0x12fc06e8008801f)) (q (w 0x2ec3378115000a 0x4222800f171a 0x101407640098006 0x56058800d089a) (w 0x7438f82250049 0x180c39d85fd0da6 0x5e22284bf01ba 0x56193802f0029)))) (q (q (q (w 0x114c00a80171055 0xc22280050cba 0x75a00acb77022a 0x26ac64688d5004a) (w 0x1b4c21a801510f2 0x281c301873b0bfa 0x1425f80dd001e 0x422280bb022a)) (q (w 0x10200ac0090006 0xcfc01683bf0162 0x171c32e803108a6 0x12fc06e86030e76) (w 0x1f4c5118026802f 0x21e44d58c8d11ba 0x281c0048015002e 0x17f43698435001e))) (q (q (w 0x1425f80dd02ca 0x2ec3378445022a 0xc1d380030002 0x1045ca86fe8013) (w 0x3dc06581631bee 0x317425f8201020a 0xc00280090176 0x60038001022a)) (q (w 0x4dc3a980130e61 0xde408c82c10076 0xad462a8091024e 0x74c01580051552) (w 0x2ec000800303a2 0x340c15e8946800f 0x44262800d0232 0x21c0108065005e)))))) (q (q (q (w 0x74c0e881370056 0x2c1ad8f568013 0x3744c082070416 0x1409b800902ce) (w 0x7440e9802b022a 0x2ec25f80010006 0x1e001866f000e 0x41406580550ea5)) (q (w 0xc00380bb0cf6 0x82410380c08013 0x1c00281050196 0xcc00c40058006) (w 0x32c00280b7147e 0x1c00080091c9e 0x2400089810006 0xa8b00b2))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h45 h55 h59 h61 h62 h80 h88 h95 h96 h107 h108 h109 h111 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574694 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3958,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z890 18),Z1875,Z2948⟩,⟨⟨Z300,Z4045,Z300,Z300⟩,Z1074,Z2052,Z3339⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),(R u62 Z2345 62),Z3682⟩,⟨Z646,(R u62 Z1519 62),Z2656,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3978,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,(R u98 Z1936 98),Z3001⟩,⟨⟨Z328,Z4080,Z328,Z328⟩,(R (R Z1155 u31 31) u55 55),(R Z2115 u109 109),Z3469⟩,⟨Z520,(R (R Z1367 u31 31) u59 59),Z2448,Z3758⟩,⟨Z695,(R u98 (R u65 Z1692 65) 98),Z2699,Z3899⟩⟩,⟨⟨⟨Z185,Z4004,Z185,Z185⟩,Z969,(R Z1983 u55 55),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z349,Z4105,Z349,Z349⟩,(R u96 (R u88 Z1228 88) 96),(R u107 Z2211 107),Z3543⟩,⟨(R u107 Z558 107),(R u96 Z1421 96),Z2537,Z3793⟩,⟨Z729,Z1752,Z2757,Z3919⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4025,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1027,Z2021,(R u63 (R u62 Z3267 62) 63)⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1267,(R u45 Z2285 45),Z3604⟩,⟨(R (R Z617 u80 80) u108 108),Z1455,(R (R Z2616 u55 55) u59 59),Z3832⟩,⟨Z784,(R u34 Z1810 34),(R u88 Z2898 88),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3963,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z902 82),Z1894,(R Z2962 u123 123)⟩,⟨⟨Z308,Z4051,Z308,Z308⟩,(R u18 Z1093 18),Z2059,Z3384⟩,⟨Z486,(R u82 Z1328 82),(R Z2377 u109 109),Z3688⟩,⟨Z656,(R u96 Z1529 96),Z2671,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,Z937,(R u98 Z1943 98),Z3071⟩,⟨⟨Z334,Z4089,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2125 34),Z3495⟩,⟨(R u107 Z542 107),Z1381,Z2458,Z3762⟩,⟨Z714,(R u34 (R Z1729 u2 2) 34),Z2710,Z3904⟩⟩,⟨⟨⟨Z194,Z4008,Z194,Z194⟩,(R u88 (R u82 Z997 82) 88),(R (R Z2005 u111 111) u119 119),(R u62 Z3188 62)⟩,⟨⟨Z362,Z4109,Z362,Z362⟩,Z1239,(R (R (R u107 Z2220 107) u108 108) u123 123),Z3561⟩,⟨Z572,(R u96 Z1426 96),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R Z749 u31 31),(R u107 Z1777 107),(R u62 Z2768 62),Z3923⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4029,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1043,Z2029,Z3317⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,(R (R u45 Z2300 45) u61 61),Z3633⟩,⟨Z621,(R (R Z1471 u31 31) u61 61),Z2630,Z3839⟩,⟨Z792,(R u98 Z1828 98),Z2912,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3968,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u34 Z1910 34),Z2969⟩,⟨⟨Z315,Z4057,Z315,Z315⟩,(R u88 (R u82 Z1113 82) 88),Z2063,Z3452⟩,⟨Z504,Z1337,(R u63 (R u45 Z2385 45) 63),Z3726⟩,⟨(R Z668 u109 109),(R Z1551 u126 126),Z2681,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,Z952,(R u98 Z1950 98),(R Z3093 u59 59)⟩,⟨⟨Z341,Z4093,Z341,Z341⟩,(R u96 (R u88 Z1216 88) 96),(R u34 Z2134 34),Z3517⟩,⟨(R u107 Z547 107),(R (R Z1393 u95 95) u123 123),(R (R (R (R Z2484 u80 80) u108 108) u111 111) u128 128),Z3771⟩,⟨(R Z719 u80 80),(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3910⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4012,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u82 Z1008 82) 88),(R (R Z2010 u111 111) u119 119),(R u62 (R Z3198 u61 61) 62)⟩,⟨⟨(R u88 Z385 88),Z4133,(R u88 Z385 88),(R u88 Z385 88)⟩,Z1251,Z2236,Z3577⟩,⟨Z590,(R u96 Z1433 96),(R u98 (R u82 Z2577 82) 98),Z3816⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u107 Z1790 107),(R Z2804 u126 126),Z3928⟩⟩,⟨⟨⟨Z249,Z4034,Z249,Z249⟩,Z1052,Z2041,Z3321⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1290 18),(R u45 Z2331 45),Z3641⟩,⟨Z630,(R u125 Z1483 125),(R Z2644 u123 123),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R (R Z2933 u59 59) u61 61),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1918 34),(R u62 Z2978 62)⟩,⟨⟨Z319,Z4061,Z319,Z319⟩,Z1141,(R Z2088 u43 43),Z3463⟩,⟨Z513,Z1355,(R u63 (R u45 Z2398 45) 63),Z3738⟩,⟨Z674,(R u34 (R u1 Z1666 1) 34),Z2691,Z3895⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z963,Z1965,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z345,Z4097,Z345,Z345⟩,(R u88 Z1224 88),(R u98 Z2152 98),Z3538⟩,⟨(R u107 Z554 107),Z1403,Z2499,Z3786⟩,⟨(R Z723 u80 80),(R u98 Z1740 98),(R u125 Z2743 125),Z3914⟩⟩,⟨⟨⟨Z218,Z4018,Z218,Z218⟩,(R u82 Z1012 82),Z2016,(R u63 Z3235 63)⟩,⟨⟨(R u88 Z395 88),Z4137,(R u88 Z395 88),(R u88 Z395 88)⟩,Z1260,Z2242,Z3594⟩,⟨(R Z612 u80 80),(R u96 Z1439 96),Z2594,Z3828⟩,⟨Z778,Z1799,(R Z2880 u55 55),Z3934⟩⟩,⟨⟨⟨Z281,Z4041,Z281,Z281⟩,Z1065,Z2045,Z3328⟩,⟨⟨(R u65 Z443 65),Z4156,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1303 18),(R u62 (R u45 Z2337 45) 62),Z3661⟩,⟨(R u45 Z634 45),Z1500,Z2652,Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),(R u45 Z1860 45),(R u125 Z2943 125),Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3959,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z894 18),Z1881,(R u125 Z2955 125)⟩,⟨⟨Z302,Z4046,Z302,Z302⟩,Z1076,Z2054,Z3341⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2368,Z3683⟩,⟨Z647,(R Z1521 u32 32),Z2664,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3979,(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,(R u98 Z1937 98),Z3007⟩,⟨⟨Z330,Z4085,Z330,Z330⟩,(R u88 Z1156 88),Z2117,Z3488⟩,⟨Z524,Z1369,Z2450,Z3759⟩,⟨Z703,(R u98 (R u65 Z1694 65) 98),Z2700,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4005,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),(R Z1984 u55 55),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z350,Z4106,Z350,Z350⟩,(R u88 Z1231 88),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3553⟩,⟨Z559,Z1423,Z2538,Z3794⟩,⟨Z735,Z1765,(R u62 Z2761 62),Z3920⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1037,Z2025,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z414 1),Z4143,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1273,(R u45 Z2294 45),Z3613⟩,⟨Z618,Z1464,(R (R Z2619 u55 55) u59 59),Z3833⟩,⟨Z786,(R u34 Z1811 34),(R u88 Z2901 88),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3964,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z903 82),(R Z1903 u109 109),Z2965⟩,⟨⟨Z309,Z4052,Z309,Z309⟩,(R u18 Z1094 18),Z2060,Z3385⟩,⟨Z491,(R u82 Z1329 82),(R (R Z2378 u109 109) u126 126),Z3697⟩,⟨Z658,Z1532,Z2673,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3984,(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,(R u98 Z1944 98),Z3085⟩,⟨⟨Z335,Z4090,Z335,Z335⟩,(R u96 (R u88 Z1210 88) 96),(R u34 Z2126 34),Z3496⟩,⟨Z543,(R (R Z1389 u95 95) u123 123),Z2459,Z3763⟩,⟨Z715,(R u98 Z1730 98),(R (R Z2721 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4009,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z998 82),(R Z2006 u111 111),(R u62 Z3190 62)⟩,⟨⟨(R Z377 u24 24),Z4110,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1242,(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3572⟩,⟨Z574,(R u96 Z1427 96),(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R Z750 u31 31),(R u107 Z1780 107),Z2776,Z3924⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4030,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1044,Z2031,Z3318⟩,⟨⟨(R u1 Z423 1),Z4147,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1285,(R (R u45 Z2302 45) u61 61),Z3635⟩,⟨(R u45 Z622 45),(R (R Z1473 u31 31) u61 61),Z2636,Z3841⟩,⟨Z795,(R u98 Z1829 98),Z2920,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z910 82),(R u34 Z1911 34),(R u62 Z2971 62)⟩,⟨⟨Z316,Z4058,Z316,Z316⟩,(R u88 (R u82 Z1114 82) 88),Z2064,Z3456⟩,⟨(R Z509 u66 66),Z1341,(R u63 Z2390 63),Z3733⟩,⟨(R Z669 u109 109),(R u96 (R u88 Z1643 88) 96),Z2682,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R u65 Z129 65),(R u65 Z129 65)⟩,Z960,Z1955,(R Z3094 u59 59)⟩,⟨⟨Z342,Z4094,Z342,Z342⟩,(R u96 (R u88 Z1217 88) 96),(R u34 Z2137 34),Z3521⟩,⟨(R u107 Z548 107),Z1394,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3773⟩,⟨(R Z720 u80 80),(R u98 Z1736 98),(R u125 Z2731 125),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4013,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u88 (R u82 Z1009 82) 88),Z2011,(R u62 (R Z3199 u61 61) 62)⟩,⟨⟨Z386,Z4134,Z386,Z386⟩,Z1254,Z2239,Z3579⟩,⟨Z593,Z1436,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1791,(R Z2805 u126 126),Z3931⟩⟩,⟨⟨⟨Z261,Z4036,Z261,Z261⟩,Z1057,Z2042,Z3323⟩,⟨⟨(R u65 Z437 65),Z4153,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),(R u62 (R u45 Z2332 45) 62),Z3642⟩,⟨(R u45 Z631 45),(R u125 Z1492 125),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1850 u108 108),(R (R Z2934 u59 59) u61 61),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3975,(R u1 Z100 1),(R u1 Z100 1)⟩,Z917,(R u34 Z1922 34),Z2989⟩,⟨⟨Z320,Z4062,Z320,Z320⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u107 Z2093 107),Z3464⟩,⟨Z515,(R (R Z1363 u31 31) u59 59),(R u63 Z2402 63),Z3739⟩,⟨Z679,(R u34 (R u1 Z1668 1) 34),Z2695,Z3896⟩⟩,⟨⟨⟨Z172,Z4000,Z172,Z172⟩,Z964,Z1971,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z346,Z4098,Z346,Z346⟩,(R u96 (R u88 Z1225 88) 96),(R u98 Z2160 98),Z3539⟩,⟨Z555,Z1404,Z2511,Z3787⟩,⟨Z724,(R u98 Z1742 98),(R Z2749 u119 119),Z3915⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,Z2017,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u88 Z398 88),Z4138,(R u88 Z398 88),(R u88 Z398 88)⟩,Z1262,Z2243,Z3595⟩,⟨(R (R Z613 u80 80) u108 108),Z1444,Z2598,Z3829⟩,⟨Z779,(R u34 Z1800 34),(R (R Z2881 u24 24) u55 55),Z3935⟩⟩,⟨⟨⟨Z282,Z4042,Z282,Z282⟩,Z1070,Z2046,Z3333⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1306 18),(R u62 (R u45 Z2339 45) 62),Z3668⟩,⟨(R u45 Z637 45),(R u62 Z1507 62),Z2653,Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R u45 Z1866 45),(R u125 Z2944 125),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3961,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),Z1882,(R u125 Z2956 125)⟩,⟨⟨Z303,Z4047,Z303,Z303⟩,(R u18 Z1081 18),Z2055,Z3368⟩,⟨⟨Z460,Z4165,Z460,Z460⟩,(R u82 Z1323 82),Z2370,Z3684⟩,⟨Z650,(R u96 Z1527 96),Z2665,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,Z935,(R u98 Z1938 98),(R Z3016 u126 126)⟩,⟨⟨Z331,Z4086,Z331,Z331⟩,(R u88 Z1158 88),(R u34 Z2119 34),Z3489⟩,⟨Z529,Z1370,Z2453,Z3760⟩,⟨Z704,(R u98 (R u65 Z1695 65) 98),Z2706,Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4006,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),Z1985,(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z351,Z4107,Z351,Z351⟩,Z1235,(R (R (R u107 Z2218 107) u108 108) u111 111),Z3559⟩,⟨Z565,Z1424,Z2539,Z3799⟩,⟨(R Z747 u31 31),(R Z1768 u43 43),(R u62 Z2762 62),Z3921⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1038,Z2026,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z417 1),Z4144,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1274,(R (R u45 Z2297 45) u61 61),Z3620⟩,⟨Z619,(R (R Z1469 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3835⟩,⟨Z788,(R u34 Z1813 34),(R u88 Z2904 88),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3965,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z906 82),Z1905,(R u62 Z2966 62)⟩,⟨⟨Z310,Z4053,Z310,Z310⟩,(R u88 (R u82 Z1103 82) 88),Z2061,Z3399⟩,⟨Z497,(R u82 Z1331 82),(R (R Z2379 u109 109) u126 126),Z3703⟩,⟨(R Z666 u109 109),(R u96 Z1538 96),Z2678,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3985,(R u65 Z126 65),(R u65 Z126 65)⟩,Z950,(R u98 Z1948 98),Z3086⟩,⟨⟨Z336,Z4091,Z336,Z336⟩,(R u96 (R u88 Z1213 88) 96),(R u34 Z2128 34),Z3500⟩,⟨Z544,(R (R Z1390 u95 95) u123 123),Z2460,Z3764⟩,⟨Z716,(R u98 Z1731 98),(R (R Z2722 u55 55) u61 61),Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4010,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R u62 Z3194 62)⟩,⟨⟨(R Z378 u24 24),Z4111,(R Z378 u24 24),(R Z378 u24 24)⟩,Z1247,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3574⟩,⟨Z575,Z1429,(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨Z761,(R u107 Z1781 107),Z2783,Z3926⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4031,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1046,Z2039,Z3319⟩,⟨⟨(R u1 Z424 1),Z4148,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,Z2329,Z3637⟩,⟨(R u45 Z625 45),(R u125 Z1480 125),(R (R Z2641 u119 119) u123 123),Z3842⟩,⟨(R Z801 u32 32),(R u98 Z1837 98),Z2922,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3972,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z912 82),(R u34 Z1916 34),(R u62 Z2972 62)⟩,⟨⟨Z317,Z4059,Z317,Z317⟩,(R u88 (R u82 Z1115 82) 88),(R u45 Z2070 45),Z3460⟩,⟨(R Z510 u66 66),Z1344,(R u63 Z2392 63),Z3735⟩,⟨(R Z670 u109 109),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2683,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3993,(R u65 Z130 65),(R u65 Z130 65)⟩,Z961,Z1958,(R Z3096 u59 59)⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,(R u96 (R u88 Z1222 88) 96),(R u98 Z2148 98),Z3524⟩,⟨Z550,Z1397,(R (R (R (R Z2486 u80 80) u108 108) u111 111) u128 128),Z3774⟩,⟨(R Z721 u80 80),(R u98 Z1737 98),(R u125 Z2734 125),Z3912⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4014,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1010 82),Z2013,(R u62 (R Z3200 u61 61) 62)⟩,⟨⟨(R u88 Z389 88),Z4135,(R u88 Z389 88),(R u88 Z389 88)⟩,Z1256,Z2240,Z3589⟩,⟨Z594,(R u96 Z1437 96),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u107 Z1792 107),Z2859,Z3932⟩⟩,⟨⟨⟨(R Z273 u2 2),Z4037,(R Z273 u2 2),(R Z273 u2 2)⟩,Z1063,Z2043,Z3325⟩,⟨⟨(R u65 Z440 65),Z4154,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1297 18),(R u45 Z2333 45),Z3644⟩,⟨Z632,(R u125 Z1493 125),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,(R (R Z2935 u59 59) u61 61),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3976,(R u1 Z101 1),(R u1 Z101 1)⟩,Z922,(R u34 Z1924 34),Z2994⟩,⟨⟨Z322,Z4063,Z322,Z322⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u107 Z2094 107),Z3465⟩,⟨Z517,(R (R Z1364 u31 31) u59 59),Z2435,Z3741⟩,⟨Z681,(R u34 (R u1 Z1669 1) 34),Z2696,Z3897⟩⟩,⟨⟨⟨Z175,Z4002,Z175,Z175⟩,Z966,(R Z1979 u55 55),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z347,Z4099,Z347,Z347⟩,(R u96 (R u88 Z1226 88) 96),(R u98 Z2161 98),Z3540⟩,⟨(R u107 Z556 107),Z1410,Z2512,Z3789⟩,⟨Z725,(R u98 (R Z1745 u66 66) 98),Z2753,Z3916⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4021,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1025,Z2019,(R u63 (R u62 Z3265 62) 63)⟩,⟨⟨(R Z401 u80 80),Z4139,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1264,(R Z2247 u43 43),Z3596⟩,⟨(R (R Z614 u80 80) u108 108),Z1447,Z2604,Z3830⟩,⟨Z781,(R u34 Z1801 34),(R (R Z2883 u24 24) u55 55),Z3936⟩⟩,⟨⟨⟨Z287,Z4043,Z287,Z287⟩,Z1071,Z2047,Z3335⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1308 18),(R u62 Z2341 62),Z3670⟩,⟨(R u45 Z638 45),(R u62 Z1509 62),Z2654,Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),(R u45 Z1867 45),(R u125 Z2945 125),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3962,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),Z1888,(R u125 Z2957 125)⟩,⟨⟨Z306,Z4048,Z306,Z306⟩,(R u18 Z1083 18),Z2057,Z3380⟩,⟨Z471,(R u82 Z1325 82),(R (R Z2376 u109 109) u126 126),Z3686⟩,⟨Z652,(R u96 Z1528 96),Z2670,Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3982,(R u65 Z116 65),(R u65 Z116 65)⟩,Z936,(R u98 Z1942 98),(R Z3017 u126 126)⟩,⟨⟨Z333,Z4088,Z333,Z333⟩,(R u88 Z1161 88),(R u34 Z2122 34),Z3491⟩,⟨Z539,Z1375,Z2456,Z3761⟩,⟨Z707,(R u34 Z1723 34),Z2707,Z3902⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4007,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z985 18),Z1991,(R (R u125 (R Z3175 u109 109) 125) u126 126)⟩,⟨⟨Z353,Z4108,Z353,Z353⟩,Z1236,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3560⟩,⟨Z571,(R u96 Z1425 96),Z2541,Z3801⟩,⟨(R Z748 u31 31),(R Z1770 u43 43),(R u62 Z2767 62),Z3922⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4028,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1039,Z2028,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z420 1),Z4145,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1277,(R (R u45 Z2299 45) u61 61),Z3632⟩,⟨Z620,(R (R Z1470 u31 31) u61 61),Z2623,Z3837⟩,⟨Z790,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3967,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z907 82),(R u34 Z1906 34),Z2968⟩,⟨⟨Z314,Z4056,Z314,Z314⟩,(R u82 Z1109 82),Z2062,Z3439⟩,⟨Z498,(R u82 Z1332 82),(R (R Z2380 u109 109) u126 126),Z3706⟩,⟨(R Z667 u109 109),(R u96 Z1540 96),Z2679,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3986,(R u65 Z127 65),(R u65 Z127 65)⟩,Z951,(R u98 Z1949 98),(R Z3092 u59 59)⟩,⟨⟨Z340,Z4092,Z340,Z340⟩,(R u88 Z1215 88),(R u34 Z2131 34),Z3506⟩,⟨(R u107 Z545 107),(R (R Z1392 u95 95) u123 123),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3765⟩,⟨(R Z718 u80 80),(R u98 Z1732 98),(R (R Z2724 u55 55) u61 61),Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4011,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 (R u82 Z1007 82) 88),(R (R Z2009 u111 111) u119 119),(R u62 Z3197 62)⟩,⟨⟨(R u88 Z382 88),Z4112,(R u88 Z382 88),(R u88 Z382 88)⟩,Z1248,Z2235,Z3575⟩,⟨Z588,(R u96 Z1432 96),(R u34 (R u18 Z2561 18) 34),Z3814⟩,⟨(R (R Z771 u80 80) u95 95),(R u107 Z1789 107),(R Z2801 u126 126),Z3927⟩⟩,⟨⟨⟨Z244,Z4032,Z244,Z244⟩,Z1051,Z2040,Z3320⟩,⟨⟨(R u1 Z426 1),Z4149,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R u45 Z2330 45),Z3639⟩,⟨(R u45 Z628 45),(R u125 Z1482 125),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨Z830,(R u98 Z1838 98),Z2932,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3973,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z914 82),(R u34 Z1917 34),(R u62 Z2977 62)⟩,⟨⟨Z318,Z4060,Z318,Z318⟩,Z1129,(R u45 Z2083 45),Z3462⟩,⟨Z512,Z1349,(R u63 (R u45 Z2396 45) 63),Z3737⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),Z2690,Z3886⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,Z962,Z1962,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z344,Z4096,Z344,Z344⟩,(R u96 (R u88 Z1223 88) 96),(R u98 Z2151 98),Z3536⟩,⟨(R u107 Z551 107),Z1398,Z2488,Z3784⟩,⟨Z722,(R u98 Z1739 98),(R u125 Z2735 125),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4017,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1011 82),Z2014,(R u62 (R Z3201 u61 61) 62)⟩,⟨⟨(R u88 Z391 88),Z4136,(R u88 Z391 88),(R u88 Z391 88)⟩,Z1259,Z2241,Z3591⟩,⟨Z599,(R u96 Z1438 96),(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R (R Z776 u95 95) u111 111),Z1795,Z2871,Z3933⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,Z1064,Z2044,Z3327⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1299 18),(R u62 (R u45 Z2335 45) 62),Z3651⟩,⟨(R u45 Z633 45),(R Z1494 u95 95),Z2647,Z3860⟩,⟨(R u18 (R u1 Z840 1) 18),(R u45 Z1854 45),(R (R Z2938 u59 59) u61 61),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3977,(R u1 Z102 1),(R u1 Z102 1)⟩,Z924,(R u98 Z1932 98),Z2995⟩,⟨⟨Z323,Z4079,Z323,Z323⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u107 Z2106 107),Z3467⟩,⟨Z518,(R (R Z1366 u31 31) u59 59),Z2446,Z3756⟩,⟨Z694,(R u98 (R u65 Z1689 65) 98),Z2697,Z3898⟩⟩,⟨⟨⟨Z184,Z4003,Z184,Z184⟩,Z967,(R Z1982 u55 55),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z348,Z4100,Z348,Z348⟩,(R u88 Z1227 88),(R u98 Z2163 98),Z3542⟩,⟨(R u107 Z557 107),Z1414,Z2525,Z3792⟩,⟨Z726,Z1746,(R u62 Z2755 62),Z3918⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4022,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1026,Z2020,(R u63 (R u62 Z3266 62) 63)⟩,⟨⟨Z406,Z4141,Z406,Z406⟩,Z1265,(R u45 Z2283 45),Z3601⟩,⟨(R (R Z616 u80 80) u108 108),Z1453,(R (R Z2615 u55 55) u59 59),Z3831⟩,⟨Z782,(R u34 Z1802 34),(R (R Z2884 u24 24) u55 55),Z3937⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4044,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1072,Z2051,Z3337⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),(R u62 Z2343 62),Z3680⟩,⟨Z645,(R u62 Z1510 62),Z2655,Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),(R u45 Z1872 45),Z2946,Z3957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
