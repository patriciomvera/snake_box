import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s2569657 : Store4 := (node (node (node (node (node (lf 155659) (lf 3825639475) (lf 1612345298024710182) (lf 133050571571216)) (node (lf 7674638256168252850316) (lf 35738221912093) (lf 134156727894194) (lf 16107552814)) (node (lf 17044376608779) (lf 1679437) (lf 3244315) (lf 136355683172466)) (node (lf 127005875298439) (lf 119311441649815) (lf 3342675) (lf 127005875298439))) (node (node (lf 13355835527) (lf 100617327796375) (lf 16175145161) (lf 138548666662936)) (node (lf 14161240211) (lf 175926223011888) (lf 206716307144808) (lf 12482797626)) (node (lf 51131384569877) (lf 183623811153990) (lf 3309863) (lf 51131384569877)) (node (lf 102816082649227) (lf 14967087315) (lf 3162467) (lf 102816082649227))) (node (node (lf 10403029131) (lf 106115288719513) (lf 130857051963562) (lf 286750)) (node (lf 47830836371463) (lf 14228750536) (lf 8389566557) (lf 136352327729216)) (node (lf 8117414157133615890572) (lf 14430150867) (lf 3473719) (lf 8117414157133615890572)) (node (lf 1071953480082866342) (lf 68725987057749) (lf 3277173) (lf 1071953480082866342))) (node (node (lf 96216999387275) (lf 11584825526706189451290) (lf 1085498367919587536) (lf 12482723875)) (node (lf 84122774184073) (lf 14027399367) (lf 3162371) (lf 15435874400)) (node (lf 811043) (lf 16443416787) (lf 3195205) (lf 811043)) (node (lf 16174686353) (lf 23623114844) (lf 3416479) (lf 16174686353)))) (node (node (node (lf 1204359) (lf 7852204085) (lf 1071984270166769830) (lf 10200793112)) (node (lf 1812111379) (lf 106115557187741) (lf 68727597867123) (lf 102266795671606)) (node (lf 10404224881745549475850) (lf 14027432139) (lf 3408159) (lf 10404224881745549475850)) (node (lf 1908903) (lf 999917878962077846) (lf 3490135) (lf 1908903))) (node (node (lf 84122371432583) (lf 100617260679318) (lf 16040960171) (lf 100066027552796)) (node (lf 117108525703317) (lf 106115490054320) (lf 136905641238745) (lf 126456320278586)) (node (lf 121506840682651) (lf 1712209) (lf 3359023) (lf 121506840682651)) (node (lf 102266259726474) (lf 14832787611) (lf 3359079) (lf 102266259726474))) (node (node (lf 11476787339) (lf 136901614297241) (lf 16175177933) (lf 12885426206)) (node (lf 118207768879251) (lf 5839052807) (lf 14020088509751603462204) (lf 1966147)) (node (lf 19193389078) (lf 16309215443) (lf 3211577) (lf 19193389078)) (node (lf 1450033) (lf 68725987057693) (lf 3375481) (lf 1450033))) (node (node (lf 95667176464518) (lf 102816351084699) (lf 1085497268139327664) (lf 1966115)) (node (lf 119307817394327) (lf 14564335817) (lf 3293443) (lf 16912449632)) (node (lf 10846928735012479320070) (lf 16443482325) (lf 3342661) (lf 10846928735012479320070)) (node (lf 32439284424723) (lf 13060808269526108487714) (lf 9663922192) (lf 32439284424723)))) (node (node (node (lf 2617319431) (lf 31339772796951) (lf 1621361843598295112) (lf 105563317338136)) (node (lf 5570224147) (lf 105565801365660) (lf 136905641320661) (lf 12214599734)) (node (lf 10537361547) (lf 14832771277) (lf 3522847) (lf 10537361547)) (node (lf 1908921) (lf 136903762043081) (lf 3318163) (lf 1908921))) (node (node (lf 10268844169) (lf 35737953558553) (lf 16040878283) (lf 117658213859356)) (node (lf 17044108140563) (lf 581699) (lf 136905573990584) (lf 138550948364346)) (node (lf 121508719763613) (lf 132505178579089) (lf 3506479) (lf 121508719763613)) (node (lf 90673421238059478307651596) (lf 14966939803) (lf 3506535) (lf 90673421238059478307651596))) (node (node (lf 13624500363) (lf 16711622809) (lf 1974511) (lf 827422)) (node (lf 118209782145171) (lf 127007083520135) (lf 139104127525053) (lf 14362083414)) (node (lf 106113677893777) (lf 1089988771796639890) (lf 3350935) (lf 106113677893777)) (node (lf 35737416605713) (lf 16980353229) (lf 3506553) (lf 35737416605713))) (node (node (lf 114908697059469) (lf 102816283967642) (lf 64329148424243) (lf 100067235512366)) (node (lf 6789122479188201341064) (lf 14564270217) (lf 3482023) (lf 16912449637)) (node (lf 11745419399) (lf 1761367) (lf 3342667) (lf 11745419399)) (node (lf 102816619585683) (lf 860261) (lf 102264245534736) (lf 102816619585683)))) (node (node (node (lf 11208302727) (lf 1396146674501730326) (lf 136904835915977) (lf 126454038577176)) (node (lf 10403111059) (lf 1581121) (lf 138554908754132) (lf 133053121708086)) (node (lf 837755303000948874) (lf 14832738445) (lf 3260709) (lf 837755303000948874)) (node (lf 32438747504683) (lf 136903761928345) (lf 3473761) (lf 32438747504683))) (node (node (lf 2885902347) (lf 66524816023605) (lf 130857723248842) (lf 16107405340)) (node (lf 47832447000599) (lf 11953940565911115726914) (lf 1024059) (lf 12885729344)) (node (lf 8117288054694580748428) (lf 131955422757008) (lf 3326259) (lf 8117288054694580748428)) (node (lf 166029477404710) (lf 122060556288154) (lf 3342697) (lf 166029477404710))) (node (node (lf 112710479093899) (lf 4094124059) (lf 1958063) (lf 16643981342)) (node (lf 963870385950048390) (lf 1646665) (lf 139104060407996) (lf 133055269191766)) (node (lf 105563922071696) (lf 6241820693) (lf 3506497) (lf 105563922071696)) (node (lf 132504104607919) (lf 139103053652125) (lf 3277179) (lf 132504104607919))) (node (node (lf 114910844559501) (lf 68723839311931) (lf 134706483716275) (lf 117659421818926)) (node (lf 7969822190145161576584) (lf 1679563) (lf 3490065) (lf 138553901154406)) (node (lf 15503515783) (lf 1540278906820018198) (lf 3490127) (lf 15503515783)) (node (lf 102266796662930) (lf 57731273252903) (lf 9664462864) (lf 102266796662930))))) (node (node (node (node (lf 286739) (lf 4094074931) (lf 1071984270166999238) (lf 136349106503696)) (node (lf 7674638256168252850312) (lf 68723839311917) (lf 134156727763122) (lf 133052584837166)) (node (lf 32437673631771) (lf 5436448843) (lf 3391773) (lf 138554706460786)) (node (lf 1450151) (lf 118211661586583) (lf 3359063) (lf 1450151))) (node (node (lf 11208417415) (lf 101167352135846) (lf 16712016073) (lf 10469228572)) (node (lf 14161436819) (lf 175926222979120) (lf 1693419988130267192) (lf 117660227125306)) (node (lf 51131384569869) (lf 22415016010) (lf 3162411) (lf 51131384569869)) (node (lf 12550791339) (lf 14967087307) (lf 3260771) (lf 12550791339))) (node (node (lf 11476770955) (lf 136902151184567) (lf 1941613) (lf 11677319198)) (node (lf 47832447049751) (lf 1630279) (lf 8389566525) (lf 138551351017536)) (node (lf 157232243359766) (lf 133605092925651) (lf 3506487) (lf 157232243359766)) (node (lf 1071953480082866318) (lf 53332555767837) (lf 3309941) (lf 1071953480082866318))) (node (node (lf 96216999387271) (lf 103916399648939) (lf 1085498367919587504) (lf 12885426211)) (node (lf 101715094462613) (lf 14564270279) (lf 3187075) (lf 1966176)) (node (lf 1315106070263595042) (lf 14832836821) (lf 3227973) (lf 1315106070263595042)) (node (lf 132504104607889) (lf 193520556802128) (lf 3383707) (lf 132504104607889)))) (node (node (node (lf 1204363) (lf 7852236853) (lf 1071983720075411622) (lf 95667712540696)) (node (lf 3422724115) (lf 139101174472891) (lf 68727597867061) (lf 105565330604086)) (node (lf 102814874558611) (lf 14832738507) (lf 3440927) (lf 102814874558611)) (node (lf 1515697) (lf 999917328870719638) (lf 3539287) (lf 1515697))) (node (node (lf 9731907719) (lf 1515577) (lf 15906660555) (lf 102265050841116)) (node (lf 116558434312338) (lf 106115490054304) (lf 136904835801273) (lf 16107651130)) (node (lf 86322065875085) (lf 6510223437) (lf 3408175) (lf 86322065875085)) (node (lf 3288703019) (lf 14832722075) (lf 3408231) (lf 3288703019))) (node (node (lf 13624270987) (lf 12953526425) (lf 16980484301) (lf 548894)) (node (lf 100615582834823) (lf 98531217821732469624815622) (lf 139104664527069) (lf 16241279043)) (node (lf 157232243359766) (lf 14430134419) (lf 3277113) (lf 157232243359766)) (node (lf 35737416622125) (lf 12839492372788570325020) (lf 3424633) (lf 35737416622125))) (node (node (lf 95667109314694) (lf 103366643826858) (lf 1990771) (lf 16241279011)) (node (lf 101715094462601) (lf 15638077641) (lf 3326211) (lf 1966181)) (node (lf 10847144907794593103878) (lf 14832803989) (lf 3342663) (lf 10847144907794593103878)) (node (lf 63225878470707) (lf 16309346531) (lf 9663963152) (lf 63225878470707)))) (node (node (node (lf 2617434119) (lf 31339772698647) (lf 136905372803303) (lf 10201096216)) (node (lf 5570453523) (lf 138551351550138) (lf 139104664576213) (lf 12214640694)) (node (lf 12550643867) (lf 15906513101) (lf 3178789) (lf 12550643867)) (node (lf 1908873) (lf 119311441666201) (lf 3375457) (lf 1908873))) (node (node (lf 13490135177) (lf 66524816023607) (lf 16040878251) (lf 10469769244)) (node (lf 17044108140551) (lf 614467) (lf 1121530463204868280) (lf 12885450816)) (node (lf 121506572181645) (lf 132505178546321) (lf 3522863) (lf 121506572181645)) (node (lf 1433647) (lf 14161633435) (lf 3539303) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 16175194343) (lf 15435874334)) (node (lf 118209782145159) (lf 127008023044231) (lf 139104597410012) (lf 14362124374)) (node (lf 106113677861009) (lf 1744981) (lf 3375425) (lf 106113677861009)) (node (lf 12953460911) (lf 14832738461) (lf 3539321) (lf 12953460911))) (node (node (lf 114909770817679) (lf 1548349) (lf 7718330419) (lf 102266258800686)) (node (lf 7969714099905612644488) (lf 8560262142083443769480) (lf 3514795) (lf 16108011622)) (node (lf 15503581351) (lf 188022327492678) (lf 3359055) (lf 15503581351)) (node (lf 133603213631667) (lf 893029) (lf 105562780467216) (lf 133603213631667)))) (node (node (node (lf 13355786375) (lf 1396146124410372118) (lf 16712016103) (lf 16107372568)) (node (lf 12013723795) (lf 35738222010417) (lf 138555110105300) (lf 136351656640566)) (node (lf 1286173) (lf 15906480269) (lf 3309861) (lf 1286173)) (node (lf 25841543503883) (lf 1117012018962530504) (lf 3490145) (lf 25841543503883))) (node (node (lf 5033385995) (lf 66524816023577) (lf 130857723248810) (lf 133051376877596)) (node (lf 30238650327059) (lf 1679561) (lf 942139) (lf 126456722931776)) (node (lf 8117414157133615939732) (lf 131955422724240) (lf 3375413) (lf 8117414157133615939732)) (node (lf 166029410254886) (lf 120960373571738) (lf 3244397) (lf 166029410254886))) (node (node (lf 112710479126669) (lf 3959840811) (lf 16040911023) (lf 16912449566)) (node (lf 1253401) (lf 5436416071) (lf 1139544861982818492) (lf 136353804124246)) (node (lf 319523) (lf 7852433429) (lf 3522881) (lf 319523)) (node (lf 132503030849681) (lf 1135028616360984732) (lf 3342715) (lf 132503030849681))) (node (node (lf 6493974569610265067656) (lf 33539064438813) (lf 134706483585203) (lf 11677728814)) (node (lf 7969822190145161560200) (lf 13758980235) (lf 3293463) (lf 16242311282)) (node (lf 100617059360903) (lf 122610110882003) (lf 3539279) (lf 100617059360903)) (node (lf 133053390700723) (lf 1612345848116297798) (lf 9664503824) (lf 133053390700723))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852171315) (lf 1071984270166999206) (lf 138548129792016)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 133605831098546) (lf 136351119769646)) (node (lf 32437673615379) (lf 6241787981) (lf 3522845) (lf 138555109113976)) (node (lf 1515687) (lf 999917878962176198) (lf 3424599) (lf 1515687))) (node (node (lf 13355901063) (lf 101167352135830) (lf 16040960227) (lf 10469269532)) (node (lf 29139004497941) (lf 106115557171361) (lf 206716307144760) (lf 12483035194)) (node (lf 10478164998020038606860) (lf 22415016006) (lf 3309867) (lf 10478164998020038606860)) (node (lf 11745452171) (lf 14967087259) (lf 3309923) (lf 11745452171))) (node (node (lf 13624254603) (lf 12416639129) (lf 1639370194458083372) (lf 12214255646)) (node (lf 84023517438318590189256710) (lf 5839069255) (lf 8389369917) (lf 14362001475)) (node (lf 157232243359766) (lf 16309199059) (lf 3522871) (lf 157232243359766)) (node (lf 1071953480082833550) (lf 68725987057741) (lf 3342709) (lf 1071953480082833550))) (node (node (lf 79174434898054) (lf 103916399648923) (lf 1085498367919390896) (lf 14362001443)) (node (lf 119307280507029) (lf 15638012103) (lf 3227907) (lf 16241279072)) (node (lf 1368103) (lf 16443449557) (lf 3260741) (lf 1368103)) (node (lf 1080969475564880016) (lf 23623114832) (lf 83572547584016) (lf 1080969475564880016)))) (node (node (node (lf 9799024774) (lf 93091568025198314593337364) (lf 1908841) (lf 100065759117336)) (node (lf 1812127763) (lf 139100906021021) (lf 112434676543674628493180980) (lf 12214362166)) (node (lf 10537361555) (lf 15906480331) (lf 3473695) (lf 10537361555)) (node (lf 1450121) (lf 136903762043093) (lf 3244381) (lf 1450121))) (node (node (lf 110510650499207) (lf 35737953558581) (lf 15906660523) (lf 105563585773596)) (node (lf 116558702747794) (lf 106115489988768) (lf 136905574121688) (lf 133053390143546)) (node (lf 103914386186389) (lf 6510223433) (lf 3440943) (lf 103914386186389)) (node (lf 4094009387) (lf 14967005387) (lf 3424615) (lf 4094009387))) (node (node (lf 11476885643) (lf 16711688377) (lf 139104396091597) (lf 14362001438)) (node (lf 118207768879239) (lf 127008023060679) (lf 139104664527037) (lf 16643981379)) (node (lf 88521223381137) (lf 133605092909203) (lf 3391803) (lf 88521223381137)) (node (lf 26941189365777) (lf 16980353237) (lf 3449251) (lf 26941189365777))) (node (node (lf 1187857) (lf 103366643826842) (lf 7852679251) (lf 16643981347)) (node (lf 119307280490633) (lf 14027399305) (lf 3350935) (lf 16241279077)) (node (lf 10847144912192639614982) (lf 16443416725) (lf 3162443) (lf 10847144912192639614982)) (node (lf 63225610002451) (lf 16242229475) (lf 95667175669776) (lf 63225610002451)))) (node (node (node (lf 4764917767) (lf 1396146674501828646) (lf 132506789404873) (lf 117657945423896)) (node (lf 12013707411) (lf 138551150198940) (lf 139104933028053) (lf 126456051843126)) (node (lf 12550627475) (lf 14027432077) (lf 3195173) (lf 12550627475)) (node (lf 1044936280432230536) (lf 136903762043033) (lf 3408225) (lf 1044936280432230536))) (node (node (lf 1138699) (lf 66524279136281) (lf 16040681643) (lf 10469810204)) (node (lf 30238650343447) (lf 680003) (lf 136904768684216) (lf 117660629778496)) (node (lf 121508719730837) (lf 131955422757064) (lf 3162419) (lf 121508719730837)) (node (lf 1360113478899417126) (lf 122060556353738) (lf 3211625) (lf 1360113478899417126))) (node (node (lf 1155085) (lf 4094124083) (lf 16175194287) (lf 1966110)) (node (lf 819738705199775878) (lf 117661167575174) (lf 139104597409980) (lf 126458199326806)) (node (lf 88521156264080) (lf 6241820755) (lf 3440961) (lf 88521156264080)) (node (lf 11879702673) (lf 16980353181) (lf 3187075) (lf 11879702673))) (node (node (lf 97317584773261) (lf 35738222026805) (lf 7718199347) (lf 105564793733166)) (node (lf 7969822190145161576596) (lf 1663051) (lf 3547567) (lf 133056342933606)) (node (lf 12282290311) (lf 188022327492630) (lf 3440975) (lf 12282290311)) (node (lf 133602945163411) (lf 958565) (lf 9664225296) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 101717107957927) (lf 136905372803273) (lf 133051108442136)) (node (lf 14161207443) (lf 1441187618913452080) (lf 2039929) (lf 138550679928886)) (node (lf 51129237069837) (lf 8707854109071898132620) (lf 3326245) (lf 51129237069837)) (node (lf 32438747488267) (lf 977398781112287384) (lf 3514795) (lf 32438747488267))) (node (node (lf 5033517067) (lf 11511308765289750364184) (lf 130857723052202) (lf 136349911810076)) (node (lf 47830836371475) (lf 1745097) (lf 207816020082746) (lf 16107700288)) (node (lf 8117414157133615939724) (lf 1728595) (lf 3359031) (lf 8117414157133615939724)) (node (lf 96218744414351) (lf 122059885199514) (lf 3285391) (lf 96218744414351))) (node (node (lf 112159850864778) (lf 3959840795) (lf 132507057856721) (lf 11677319203)) (node (lf 1261038683667218452) (lf 7047028807) (lf 1958111) (lf 138552827412566)) (node (lf 352291) (lf 14564368595) (lf 3547567) (lf 352291)) (node (lf 12953460881) (lf 1827031) (lf 3375485) (lf 12953460881))) (node (node (lf 7674566190327676371080) (lf 35738221977629) (lf 133605898215603) (lf 11677769774)) (node (lf 1269787) (lf 13758980235) (lf 3424537) (lf 16644964472)) (node (lf 127005875364007) (lf 119311441748119) (lf 3162451) (lf 127005875364007)) (node (lf 133053122240658) (lf 1612345848116297766) (lf 126453501706256) (lf 133053122240658))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 8781695141208057757862) (lf 85772107743256)) (node (lf 1204243) (lf 95509714816837451367415836) (lf 2007157) (lf 138550143057966)) (node (lf 32437673615371) (lf 5436448781) (lf 3359007) (lf 32437673615371)) (node (lf 1368201) (lf 999917878962176150) (lf 3473751) (lf 1368201))) (node (node (lf 13356032135) (lf 101167352037526) (lf 16040960203) (lf 95667980976156)) (node (lf 86321931657363) (lf 869298094524989600) (lf 206716307046456) (lf 12483076154)) (node (lf 103914654638235) (lf 22414966854) (lf 3375405) (lf 103914654638235)) (node (lf 12550758539) (lf 14832787659) (lf 3342691) (lf 12550758539))) (node (node (lf 10403045515) (lf 16711622839) (lf 16980517101) (lf 12482723870)) (node (lf 100615582834835) (lf 6912925767) (lf 68727329235005) (lf 15435874371)) (node (lf 19193389082) (lf 14295916691) (lf 3178809) (lf 19193389082)) (node (lf 1071952929991475342) (lf 53332555702301) (lf 3252619) (lf 1071952929991475342))) (node (node (lf 95667176464522) (lf 103916399583387) (lf 1085498367650955440) (lf 786467)) (node (lf 88520954929289) (lf 13490512009) (lf 3285391) (lf 16643981408)) (node (lf 56628540203047) (lf 14564368533) (lf 3293509) (lf 56628540203047)) (node (lf 1466419) (lf 1859683) (lf 85771570872336) (lf 1466419)))) (node (node (node (lf 1105927) (lf 1499191) (lf 1621353597059760200) (lf 102264782405656)) (node (lf 3422740499) (lf 139101174472861) (lf 139104933028083) (lf 117659958689846)) (node (lf 102814874558603) (lf 13758980237) (lf 3490079) (lf 102814874558603)) (node (lf 1908913) (lf 119311441764505) (lf 3293533) (lf 1908913))) (node (node (lf 10268778631) (lf 66524279136309) (lf 15906463915) (lf 10469531676)) (node (lf 1237015) (lf 106115221553312) (lf 136905574121656) (lf 136351925076026)) (node (lf 103914386186381) (lf 6510223377) (lf 3457327) (lf 103914386186381)) (node (lf 4094042157) (lf 14967005339) (lf 3457383) (lf 4094042157))) (node (node (lf 13624369291) (lf 136902151184537) (lf 138554573168844) (lf 786462)) (node (lf 118209782161559) (lf 118210990497927) (lf 139104664395965) (lf 16912449603)) (node (lf 106113677893785) (lf 16309182611) (lf 3277117) (lf 106113677893785)) (node (lf 35737416622097) (lf 14832803997) (lf 3473785) (lf 35737416622097))) (node (node (lf 1225023082331250700) (lf 103366643761306) (lf 7852679219) (lf 16912449571)) (node (lf 119309428007061) (lf 15638143177) (lf 3449251) (lf 16643981413)) (node (lf 12282355879) (lf 9003002018649834406036) (lf 3244363) (lf 12282355879)) (node (lf 92487031319405306755432466) (lf 827491) (lf 100065222246416) (lf 92487031319405306755432466)))) (node (node (node (lf 10134560903) (lf 1396146674501828630) (lf 16175145191) (lf 10201333784)) (node (lf 14161191059) (lf 138551351550108) (lf 136355885498580) (lf 16107618358)) (node (lf 12550627467) (lf 15906611405) (lf 3227941) (lf 12550627467)) (node (lf 1400875) (lf 136903762026649) (lf 3440993) (lf 1400875))) (node (node (lf 2885787659) (lf 35737953542169) (lf 15235375275) (lf 126454307012636)) (node (lf 47830836387863) (lf 811075) (lf 1024115) (lf 12885688384)) (node (lf 6936696433977169445004) (lf 114912656949392) (lf 3277107) (lf 6936696433977169445004)) (node (lf 166029477404714) (lf 122060556353690) (lf 3309929) (lf 166029477404714))) (node (node (lf 86321394720907) (lf 4094124075) (lf 1958119) (lf 16241279006)) (node (lf 963853893275631750) (lf 126457260597382) (lf 139104597278908) (lf 16107880534)) (node (lf 105563922071704) (lf 7852499029) (lf 3473729) (lf 105563922071704)) (node (lf 16174686383) (lf 139103053717661) (lf 3219847) (lf 16174686383))) (node (node (lf 114909770817677) (lf 35738222026781) (lf 134706483716307) (lf 11677491246)) (node (lf 7969822186296669536392) (lf 1486229663507824650) (lf 3383707) (lf 136354877866086)) (node (lf 15503646887) (lf 188022327394326) (lf 3457359) (lf 15503646887)) (node (lf 133603213598867) (lf 1892455) (lf 117657408552976) (lf 133603213598867)))) (node (node (node (lf 11208351879) (lf 101717107957911) (lf 16712081641) (lf 136349643374616)) (node (lf 12013756563) (lf 175926223011896) (lf 66528306077753) (lf 105565599039546)) (node (lf 51131384569883) (lf 5436432455) (lf 3162407) (lf 51131384569883)) (node (lf 10994520700901422022666) (lf 1117012018828214424) (lf 3539297) (lf 10994520700901422022666))) (node (node (lf 9597722763) (lf 12953526455) (lf 129757540335786) (lf 138548935098396)) (node (lf 30238650327047) (lf 1745101) (lf 2072701) (lf 133053792796736)) (node (lf 8117414155484147122316) (lf 12470512450370236071954) (lf 3424567) (lf 8117414155484147122316)) (node (lf 792729753094504590) (lf 1810525) (lf 3482023) (lf 792729753094504590))) (node (node (lf 112160656171146) (lf 3959775259) (lf 132507057660081) (lf 12214255651)) (node (lf 1261038683667218440) (lf 5436416009) (lf 1949918) (lf 827488)) (node (lf 417827) (lf 14832804051) (lf 3178821) (lf 417827)) (node (lf 16174817457) (lf 193520556802128) (lf 3391869) (lf 16174817457))) (node (node (lf 7674638247921714299016) (lf 68723839311925) (lf 134156727894226) (lf 126455514972206)) (node (lf 17044376608787) (lf 1663115) (lf 3522841) (lf 16913399932)) (node (lf 127005338427527) (lf 122610110881943) (lf 3277139) (lf 127005338427527)) (node (lf 133053390676114) (lf 1612345848116068390) (lf 16107307024) (lf 133053390676114))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb02383c3490709 0x178c2d4470985d2 0x1c2e2f185068b53 0x1c3e0a2870d8aa6) (w 0x16b4388c5cd0a59 0x1c562f185528e27 0x16bc25184f10b9d 0x156e27a855a8e2f)) (q (w 0x1c662d685cd0a15 0x143c15184f30ab1 0x1c7607e826c8e37 0x155438fc5cd0b95) (w 0x1c8e15184a30e43 0x174a392c2e9073d 0x1c9e28884a509ea 0xb02394c3eb0805))) (q (q (w 0x178c29443938726 0x1cb62e685968e57 0x12941f285cb8b96 0x1cc638585928e5f) (w 0x178c2e447338292 0x1cde2f185928e6b 0x16ba39cc5a90b91 0x61411245af89e2)) (q (w 0x14a239ec2290e77 0x1cd429e47158e2a 0x1cfe11582248e6b 0xf923a0c3090e11) (w 0x13d428847438b26 0x13e23a2c1470a23 0x68c0e344f98b3a 0x1d260cb826e8e8f)))) (q (q (q (w 0x14a40a381b701fa 0x892283c4f70a0e 0x5ec113474b83e6 0x11dc21c474d8196) (w 0x1d460f9826a8e9f 0x1d4e29785bf0a19 0x191a3aac2770c71 0x8923abc6430346)) (q (w 0x3341c44759818e 0x1bcc0bb86968eb7 0x1d7e0fb800c8ebb 0x85229ac5d50a69) (w 0xba41c447618466 0x12c21e476385c2 0x1d4c0a347658386 0x9643b4c1bb0ecf))) (q (q (w 0x9cc38e476b84ae 0x143414f81470e3b 0x14bc27b84f10aa6 0x2d40a444f78a52) (w 0x1db622384608a53 0x120a3b7c3950969 0x111c21c4771891e 0x1dd638681488ee7)) (q (w 0xa2435847778542 0xa3434f47798d86 0x166a3bcc779051e 0x1dee2ac859b8b3a) (w 0x16fc2bb477d87c6 0x1e060ef82ae8eff 0x14c42bcc59d0af1 0x13be277853e8f07))))) (q (q (q (q (w 0x1e1608681110019 0x1ba22a6c5e10a99 0xa823c3c6a5051a 0x13b42b447898efa) (w 0xe4a3c5c51d0572 0x5f40e0438f871e 0x1e363bd82a08727 0x6e4297c4f10a5d)) (q (w 0x178c29e45578aae 0x1e4639084a48f1f 0x150a3c9c78f0aa5 0x143c10c879589e6) (w 0x1e662e685848f2f 0x1e761bb879b8a16 0x17243cfc5e30b05 0x1e8e277850a8f43))) (q (q (w 0x1e9628787950435 0x14ca3d3c09901b1 0x1e642ba44f589ea 0x1b6a299c32506ee) (w 0x1ea635a868f0466 0x164a3d5c3d10581 0x17842ef47ad8f3e 0x13ce279850e8bbf)) (q (w 0x1a4435b82330dcd 0x15242eb85148a1f 0x1e740a1454982c6 0x7bc27385368287) (w 0x157c15c44e78a32 0x58c276851c8f5f 0x147602381c689db 0x9ba3d8c48f0961)))) (q (q (q (w 0x62425a47b3822e 0x1ede145826c8f6b 0x1ee6136804d04d5 0x323ddc72b0b25) (w 0x7023dec67b0342 0x68c21e47bf8346 0x1f0e0ec82a88f83 0xa823e2c3eb0875)) (q (w 0x178c2b947c78aae 0xc943e4c5930ae7 0x1be420986fe8f97 0x1f3e24784ac8f9b) (w 0x1b523e8c77f0a19 0x11923e9c6d70826 0x16bc2c347d5889a 0x14fe388853e8faf))) (q (q (w 0x1c461b581350159 0x19323ecc79d0291 0x7cc32347db8a66 0x196c25b84b90cae) (w 0x9e413b863e8fbb 0x18ec13b86ac8fbf 0x1f8e38d81488fc3 0x143427885770649)) (q (w 0x8f2278c7db0292 0x1f6e37785498a92 0x13740d0851d04dd 0x14ce29986b48a3b) (w 0x70a3f2c3d30271 0x1d4c0a447e78342 0x62423347e98372 0x194c08186368fd7)))))) (q (q (q (q (q (w 0x7c411247ed8d52 0xbbc23347ef818e 0xc4c22747f185d2 0x1fd60e782a28fe7) (w 0x19523fbc11302a9 0x79c13547f988ca 0x14fc0dd47fb832e 0x1ff62ea84e08a7f)) (q (w 0x1ffe0b180050a26 0x1962400c40d0945 0xa82401c65b0912 0x12402c1b70e2a) (w 0x129a270c4e309c2 0x201e10c84e38e6a 0x187a404c273053d 0x19d2405c2310466))) (q (q (w 0x1d22406c6710466 0x8d4252474984e6 0x20460b38400901f 0x204e026804f0881) (w 0x118c23282eb066d 0x1240258440902b 0x206611982a2902f 0x135a40dc4470875)) (q (w 0x134a40ec48704e6 0x8cc324481f888e 0x1eae1e687aa9043 0xd9424b4823876a) (w 0xa7c3c98216904b 0x209e1d4826e8f27 0x20a61df848709ad 0xd42415c115076d)))) (q (q (q (w 0x1054230482d86c2 0x20c60b38214905f 0xfea2bec5d50af9 0x17542b64833881a) (w 0x20d623386bc8adb 0x1a0441bc1cf0bfd 0x20ee11a86c09073 0x16b241ec3490779)) (q (w 0x9c1c545ad8b9a 0xd8c160483f8046 0x11840c784649083 0x21160f382709087) (w 0x211e25681910961 0x6da424c2ff0779 0x13bc10b484b8a5e 0x143fe855e909b))) (q (q (w 0x133c24d47fd8572 0xab40c582aa909f 0x214e0f9822890a3 0x9c242ac40d095d) (w 0x1e2c0b1485783e6 0x21661b284d28f17 0x12b242dc35d0769 0x133c14b485d8846)) (q (w 0x218617182d490bf 0xe1a431c78d07c1 0xbe41dc48658692 0xe3c3ad486787a2) (w 0xedc1b4847e8eb7 0xb8c1c34869868a 0x139c0b1486b8716 0x21b6102846f09cf))))) (q (q (q (q (w 0x21be25d83490df5 0xdd23e2c4570f89 0xf82438c1450f36 0xefc0a288738e62) (w 0xeda43ac3b501fa 0x46243bc3bd0616 0x51243cc09f04ca 0x7cc242487b816e)) (q (w 0xbac170840890fb 0x22061f5847e90ff 0x220e10b87a30291 0x125a442c285053d) (w 0x1e4414f488788f6 0x222e0ef84629113 0x1374446c41308cd 0x22463d683e4911f))) (q (q (w 0x53c155489386ee 0x225e2068466912b 0x8ec15184a70392 0x1cc639883e49133) (w 0x2276197889b828e 0x1e7244fc1030289 0x10e2450c87b016e 0xbfc22048a38896)) (q (w 0x229e1f584dd114b 0x229c24281a703f1 0xc82453c00b07d6 0x1622454c3e50f92) (w 0x9ba3cac2170f2a 0x1e8c10b48ab84e6 0x161439683e08f47 0x30c456c3770e5b)))) (q (q (q (w 0x190c1df82c7115f 0xf741dd86790cf6 0x22c633888a70cfe 0xdd4459c79b0291) (w 0x22de3988144916b 0x190c45cc0c30285 0x19e4163867901fa 0x19fc458867107ba)) (q (w 0x69c42b48a7914e 0x22ee20b84049163 0x124c22788bd82ee 0x137415f83eb08fe) (w 0x230619683e4917f 0x1a1a461c1dd055d 0xeec1e688c58972 0x22c4464c673118f))) (q (q (w 0x5a420048cb914e 0xdcc2c4859d0b62 0x15442908581067e 0x1427484eb0b22) (w 0x197433b80c1017a 0x3f401a86430286 0xd4c2358679058e 0x13422083e7041e)) (q (w 0x232c45f867f09ba 0x5a617f88a707ba 0x1d7c242842d04e1 0x12e433945819192) (w 0x124c34381150cbb 0x342c0809f0906 0x1d7c32e458182d2 0x11fc2498687090a))))))) (q (q (q (q (q (q (w 0x5a60b485810856 0x32c0ba8245044d 0x225232ec60b0b03 0x5d442948a78512) (w 0x15a62b482b8917f 0x88c089823f052d 0x8c13582710926 0x7cc45f842d0906)) (q (w 0x124c46248bf90fa 0x3f4450865c918b 0x22fc3398643118e 0x197633c82c70ce2) (w 0xf8245fc0fd0289 0xa3c44a48c7877e 0x231c45f83ba9193 0x178c2e685930a16))) (q (q (w 0x30c1bb85830b0a 0x19e4163865d0c86 0x19fc0b483dd0cf6 0x21f446286728b0b) (w 0xa24313465d88fe 0x1294264880d0792 0x160c2f185c90bba 0x30c137837704e6)) (q (w 0xb1c32e867103f2 0xec433c867b0c86 0x124c342868707ba 0x11fc24284870922) (w 0x19fc2c2842b085e 0x160e0b480090886 0x161622781791175 0xfac2eec47f0926)))) (q (q (q (w 0x13740b48583057e 0x160e1f3844082d3 0x85c1f087370a79 0x178e05c88928a7b) (w 0x1d7a2c4c59d0b11 0xb5c1c2459d834e 0x167c2ad88848cbb 0x15162ae85448e6f)) (q (w 0x23161c28025070d 0x11fc212c42509bd 0x232e0b483b506d2 0x5a4465842709bd) (w 0x232e0ef82a882d3 0x1a0232ec8c50cb9 0x5a4466c2c10892 0x5a41a288cc82d3))) (q (q (w 0x2336061814482d3 0xae42d085d50abd 0x233e0c582268abf 0x23462cb879906e9) (w 0x106c20281850969 0x101246ac3eb11a7 0xae246bc41b02ee 0x9c16a45638ac6)) (q (w 0x236e20188d9880a 0x100c46ec1890815 0x238620984ac91bf 0x10f2471c48f09a5) (w 0x1212472c19705ea 0x1eac47148e78866 0xddc3d683de91d3 0x159e2b382b891d7))))) (q (q (q (q (w 0x11fa476c2f90769 0x172c25048ef8936 0x23ce198846491e3 0xf8a47ac41f08c1) (w 0x51a47bc3230f92 0x15de2bb85bf0a1a 0x1a042dfc45109bd 0xb1c3e583e491f3)) (q (w 0x19ec47ec32911f7 0x23e41ee88430cf2 0x19fc0b4868108a2 0x2406150867491ff) (w 0xef2481c3630769 0x2dc3214905822e 0x242605b8892920f 0x22a2485c0c3042d))) (q (q (w 0xf34269490d8652 0x1cde39b83e0921f 0x10e4488c2f51151 0x2456144826c9227) (w 0x6a248bc3110769 0x26c006491984c6 0x247619483e49237 0x137c1ee841711b5)) (q (w 0x23fc22b83eb0d02 0x247e17c82c091ff 0x88a490c23b1111 0x2b2491c2250046) (w 0xf7441e4925812a 0x213e1b4884e907b 0x1232207c3f1081d 0xac4165448d87ea)))) (q (q (q (w 0xbde15982f68597 0x10420cfc15d033d 0x57c0f7441187e2 0xfce1f9844483df) (w 0x5b219fc2b5067d 0x56c0b5416d82b6 0x5860b083e882d7 0x21b21f4c66d0fb5)) (q (w 0x13a4002444587ea 0x13ae275800489d3 0x58a002c4e50009 0x14540b144e58a26) (w 0x145628b81628a27 0x58a28bc51902c5 0x149c0d841638a36 0x83629d820c8363))) (q (q (w 0xae228cc5610571 0x176425e42b98aca 0x12f62ed84bc8a37 0x13f2281c5e10a05) (w 0x157427f44fd8b9a 0x14162ae850489ff 0x147a293c5d50b41 0x1754291451f8baa)) (q (w 0x144e2eb85128a47 0x1228cc5d70a31 0x171c28a40058b8e 0x14ee2e385628a2b) (w 0x145a2aec5bd0b45 0x16f415c45178b7a 0x13ee2c884fa8573 0x13a22b0c5910b1d)))))) (q (q (q (q (q (w 0x16442b344e98b22 0x14e62a885388ac7 0x582275c55109d5 0x221a0b0c3ef056e) (w 0x57c22243ef86c2 0x15463eb83fa888b 0x1cf22b2c277053d 0x156c1504567813a)) (q (w 0x12943d083748b1f 0x168638f84a68b23 0xd8424245a38a16 0x15dc19345bd8902) (w 0x173622984de8b8f 0x52406080bd09d5 0x175e14184ec8bab 0x169a2ecc49111c1))) (q (q (w 0x1c8425345db89d6 0x11840e4840d0546 0x14440a445e188ca 0x15de2bb83228e43) (w 0x13623d0c1810019 0xcf41ba47d78516 0x21b605b88708fb7 0x1642443c55b053d)) (q (w 0x1e415645918172 0x4ea03cc289027a 0x2e41ba48e18152 0x24a600f800c924f) (w 0x12922c8c2350b21 0x172440ec29f103a 0x24ae2c5879f0ab6 0x24b628985b5081d)))) (q (q (q (w 0x32497c2c70285 0x24c61c388c50132 0xedc04c804f0019 0x24ce1c388c5076a) (w 0x154c44c49358682 0x24de285870b0e3e 0x134a49cc0cd0019 0xbd41da493b892a)) (q (w 0x28c2b3493d867a 0x24fe0f3826c8acf 0x11824a0c0210715 0x125c2694943881a) (w 0xf5c1ec82c0928b 0x21661b18858928f 0x16ec1f94949928a 0x16ee20a840287e7))) (q (q (w 0x252e17282e108c1 0x253623282eb08c5 0x119a394c4570e51 0xfac477494f83c6) (w 0x254e1f5843892a3 0x824246495588ae 0xd0c23f4957894e 0x255c25049598926)) (q (w 0x256e0bb822692af 0xcda483c9070c15 0x1144230846303c2 0x10344a282bd057e) (w 0x1a1426984870942 0xddc048833e92bb 0x1054394409186e6 0x252c394495f82d2))))) (q (q (q (q (w 0x124c17c82c1082e 0x114c22384d312a6 0x23fc16c82b892c3 0x19dc33e80910afe) (w 0xb4400642b98d06 0x15fe0f085ec85b3 0xf94194832f08ca 0x111c4ae85d10b36)) (q (w 0x128233ec3bf0d0e 0x10ac1dd4963881e 0x259e2cd83e492cb 0x25a629d858d0795) (w 0x25ae22482f90871 0x1f24b6c1e3055d 0x11443b6496f861e 0xf741a489328edb))) (q (q (w 0x1ca420a88fe9267 0xcf4396837292e3 0x4441ed472d8586 0x1dec1f04973907a) (w 0x167a4bac29f0ef7 0xaf447f4977910e 0xf7426f495192a2 0xaec15e897292f3)) (q (w 0x13824b9c8ff05fe 0x44441e497b806a 0x25fe3a2859e92fb 0x137a424c1171091) (w 0xbfc1dc498188ae 0x105c3b64983822e 0x137433e49858652 0x102233ec683096e)))) (q (q (q (w 0x10544a6894b0306 0x165c38f895d0f56 0x111c4c2867d07be 0x137434184b70d0e) (w 0xbfc1dd467d91f2 0x914112495d822e 0x261e49280f6930b 0x2dc4c4c73307c9)) (q (w 0x19f633e86809317 0xca434084471085 0x111c489498d89ba 0xfb4163898d0d02) (w 0x23e426e867d0cfe 0x1a0c25b86870cf2 0x244e17a83228cfb 0xdd20b5c52102d5))) (q (q (w 0x69c16c452188da 0xfac4a9844102d2 0xb6447f498d88ae 0xd3c339898d05fe) (w 0x258434389510972 0xaec22742d992e2 0x5a622b895302d2 0x25860c082d10815)) (q (w 0xb6633e82d90d01 0x1cb44a9895f02d1 0x115c33c8951074e 0xb942024169877e) (w 0xe8c26f49518816 0x115c23f84cb12a6 0x25c4340495f87d6 0xefc0b4895f0e5a)))))))) (q (q (q (q (q (q (q (w 0x5a633e867905b2 0xb6633a880d1255 0x9b2396c28b04dd 0xf824afc483099e) (w 0x10843b648d191a2 0x51a4b8c3290d02 0xeec288898d81fa 0x22a41f282f50b3e)) (q (w 0x23fc321898f92e2 0xb1c33984b90d0e 0x263c24d49918cfe 0x7cc24188ff057a) (w 0x5a44c8867f058e 0x263e32186790cfa 0xf9c215894307f5 0x250e47f82bd11de))) (q (q (w 0xa2c4c9c44709b1 0xca44a182d9132b 0xeec17a83210d02 0x14443bf85af117e) (w 0x30c1bb858b0b0e 0x1374321898f0ce2 0x19f4342899111f2 0x19e40b4867f058e)) (q (w 0x22fe2b9832485b3 0x213c4a1c11304d9 0xaec15e848307b6 0x12e433988ff03e6) (w 0x9dc431498f8d0e 0x26440ef86749323 0x1144223894d0392 0x20ce419876c932f)))) (q (q (q (w 0x19e44c788af0ce1 0x30c1bb48af877e 0x164c0f9879f0ce2 0x265c33983e112be) (w 0x22bc3d583d50c4e 0x1a0447c83a50c86 0xb1c33e82d9077e 0xb6633c81690cfe)) (q (w 0x189c457c3c907c1 0xbd419346278226 0x161c3bf83b911f3 0x1a1c25c86730c4e) (w 0xcf41b987990b2e 0x5a433f82c705b2 0xca4230495f8cf2 0x1a041fd840d07ca))) (q (q (w 0x9c424083e7085a 0x137433f81f30936 0x265e206894e931f 0x129425085ed101a) (w 0xf942608329065e 0x17243cc859707c2 0x1a0426e86850f3e 0x19cc313895f131e)) (q (w 0x19f41a286870972 0x1e642cb85870b5e 0xb1c16c833d06e6 0x17b633c81690cfe) (w 0xbd447f89710641 0x207a190c2c70772 0x189e22884470e9e 0xc841d986858d02))))) (q (q (q (q (w 0xcf41b985870efe 0x1a12190c67f058e 0x19f42f68321075a 0x231c33c816905b2) (w 0xcf41b987990b2e 0x5a433f82c705b2 0x7f413841698cf2 0xc86167838885b3)) (q (w 0x1db22f6c94b0709 0x16fa33ec2e905de 0x1a040b4868587ba 0xb3c3af827082d3) (w 0x111c33e85ec8e9f 0x43c13745ed88a2 0xd424afc1a7101b 0xdca4b8c3b90142))) (q (q (w 0x1ca433f498f867a 0x266e22784389333 0x1db24cec1f30445 0x5a433d499f882a) (w 0x26861e483e282d3 0x268e1e983cf0581 0x10e44d2c317089d 0x222c0e48900934f)) (q (w 0xbe4160841d129a 0x136421c849504e6 0x24062238451103e 0x1db24d4c2c70649) (w 0x26ae1948681083a 0x12ba4d6c4d104dd 0xb1c19349af8456 0xe441c682c09363)))) (q (q (q (w 0x26ce02681a8871b 0xb8c46d49b58882 0xe5c16049b78806 0xc4438449b98732) (w 0x62c25a470986c6 0x111c20989bb88c6 0x25c41da49bd88ae 0x26fe12884b492e3)) (q (w 0x19d24e0c44b0581 0xf94445859f0b1e 0x118413981c90652 0x111c20984d908c6) (w 0x15e44d849c388ae 0x271e14784d8938b 0x32451c2f91145 0x26f434049c9822a))) (q (q (w 0xbd44e249bd82d2 0x114448084390ab2 0xf92480c169088e 0x1a022ccc77f0b32) (w 0x240633f83ed1202 0x27163438679137a 0x112c26c8267087d 0x7f24e5c2f910ce)) (q (w 0x2736135826f013e 0xa7a4e7c429099a 0x13644e8c2730eea 0x19c405a8979139e) (w 0x94412386750c16 0x108c25a822b049a 0x24d442389cb0582 0xfb40b489c507ba)))))) (q (q (q (q (q (w 0x1a1c25d8673137a 0x19fa49ac683096e 0x164c2b989bd1352 0x5a43d589ab07c6) (w 0x2bc0a449bd877e 0xb961728389138b 0x91c30585290ce1 0xf7417284b504a2)) (q (w 0x167c28889bd0cf2 0xefc3d589ab07c6 0x1a1c321867b126a 0xb960b48683096e) (w 0x24d60b489c30d01 0x26f645184dd1395 0x240633c89351201 0x137c49ac45707d9))) (q (q (w 0x24041ee838d137a 0x5dc338490182d2 0x115c20481650436 0xdd416384750cfe) (w 0x2dc48485450f3e 0x182c33c859f0b26 0xe64177839107be 0xefc3d589ab05c6)) (q (w 0x1a1c33982e51202 0x19ec32184b70976 0x8a2172c68302d2 0x91c25a490183e2) (w 0x114420f89ba9357 0x10343b649bb888e 0x182c05c86709387 0x119a305c24704a2)))) (q (q (q (w 0x9443049cb8652 0x1ca417188fe939f 0x27561a7848493a7 0xed24ebc0b50289) (w 0x238a4ecc317061a 0x55c04249db87a2 0x89a4efc83913bb 0xe324f0c0cb0302)) (q (w 0x27661a483dd13b2 0x23fa4f1c1f304d9 0x279617281690722 0x279e17282ef11fd) (w 0xddc47f8399120d 0xcbc2bf8466920f 0x1e642cb83e50652 0xb1c3408451120e))) (q (q (w 0x19ec0b489d30cfe 0x279c4f2867905ca 0xe344ec89da8aff 0xb0c16389988cff) (w 0x157e2af8160920f 0x1d3a4ccc41f0d01 0x1d7c41e8485086e 0x231447f83851262)) (q (w 0x24cc1a483dd12e6 0x182e30588ea8e9f 0x23ae228818b08cd 0x12d447583290c15) (w 0x1d3c33c89070d02 0x266434384b90ce6 0x5a4172867b0afe 0xca444882b88c17))))) (q (q (q (q (w 0x241c34084b511d6 0xf041e289330cf2 0x1a1c4cc860b077e 0x19ec0b482e508d6) (w 0x123c42342b98afe 0xae4172857f0c17 0x1134471416982d2 0xae61a287ab0582)) (q (w 0xb960b0852709c9 0xb022bfc4490581 0x24ec1604673892a 0x4042ea46818f56) (w 0x21641cd45d5828e 0xf82343c4470cfa 0x11c410b45cb8b96 0x1d3e061814888e3))) (q (q (w 0x2102475c3290ed9 0x45c45848ff8616 0xd340688386920f 0x24ee248847e9263) (w 0xb024b9c34508fd 0x2166223867d10b2 0x9c24ccc4171115 0x158c2e149d383ee)) (q (w 0x23c647883e48b87 0x276615f844d1289 0x5224dfc41b137d 0x1c2425649db816e) (w 0x2d444149e589a6 0xb0418b846093cf 0x134c254846093d3 0xd9424c49eb889a)))) (q (q (q (w 0xff24f7c4af13db 0xfac46f49f187ce 0x8c04e800c93e7 0x1394291819e93eb) (w 0x27e60d3826e93ef 0x6da4fdc1a104dd 0xf2439b49fd832e 0xa141e488628e6f)) (q (w 0x280611d869a93ff 0x9c2501c59f07c5 0x1340064a058346 0x28261f58440940f) (w 0x25d2505c4b90d11 0x41c2754a0d8476 0x9fc14f4a0f820a 0x72c2724a118472))) (q (q (w 0x1f5619887d49427 0x9ba50ac1cb02c5 0x3f444e4a178226 0xd7423f4a198776) (w 0x18c0e24a1b86ca 0x287e0d1826e943b 0xed2510c3eb1435 0x1f62511c3b90142)) (q (w 0x1f241914a25816e 0x170e2e189568f93 0x7744abc24b055d 0x28a60fb826c944f) (w 0x28ae146810b0275 0x1ce6253873907fd 0xb024a9c44f12a5 0x115c51089b705de))))))) (q (q (q (q (q (q (w 0x1d7c4ea4a2d87d6 0x5cc0e04a2f801a 0x9bc04f826a9463 0x28d62c983e09467) (w 0x12dc35281f30dc9 0x1eac1db4a378972 0x28ee0b281b89473 0x5944034a3d89ea)) (q (w 0x201e201840b081a 0xeda51fc309066d 0x9c2520c2c106c6 0x7e42424a438442) (w 0xe1c17182d6948b 0xd2424242d78716 0x29260d687fe948f 0xb62525c3491489))) (q (q (w 0x21dc5204a4d8342 0x293e0be82269483 0x9cc13c826d0d45 0x294e0d4844094a3) (w 0xb0252ac3d50c61 0x65c4224a57859a 0x1c540da48458436 0x154c3c782148e2b)) (q (w 0x240e218890294b3 0x126252dc45114a5 0xc5c21f4a5d899e 0x102a52fc2f90772) (w 0x2902530c01f0042 0x29061c58387059a 0xee2166c2cd0711 0x298e482835106be)))) (q (q (q (w 0x1ffe0cc819d0ffd 0x28e2532c1670dc1 0x1012533c2c1068a 0x5940da4a698826) (w 0x225e1948896836b 0x11822bfc7f10afd 0x98c21f4a6b883a 0x29b626984d5074e)) (q (w 0xee2413c4d1104d 0x137a537c44109ba 0x29ba213c427075a 0x209e41384d704ca) (w 0x98c26f83a109ad 0x29b421388270852 0x120423f80a303f2 0xc342204427891e))) (q (q (w 0x20f436b430d8876 0x14b4277821b0186 0x195437981670376 0x12040f381690d2e) (w 0x65c0d1826905f2 0xbbc0fc8a1b0582 0x10a6240847f0146 0x209e09c82af052d)) (q (w 0xf92532ca650d21 0x137452f47c98f92 0x286c17782c1061a 0x1b5c061887094db) (w 0xdd2537c6970caa 0xd245374a718186 0x29b407e847f067a 0x9441ce44298852))))) (q (q (q (q (w 0xc9a537c2bb14db 0xdcc539c5870efe 0x29de36b8a75858e 0x186405c8795124d) (w 0x29dc493c6d50d2a 0x8ac19e81e705ea 0x1a5c418816894ef 0xb1c1b9858b0a8a)) (q (w 0x266c22c89270dae 0x29bc536839914ee 0xcf40f384270692 0x10a4257822b1436) (w 0x18e2214c48108fe 0x20c635586550206 0x1a94493c4b90dd1 0xdec20d89b69337))) (q (q (w 0x10a423f898108ae 0x10a60c584ae86f7 0x25ac16084230fe2 0xdee50d837b08a2) (w 0x211a536c0c31105 0x26c4379437b86f6 0xc34227843a94df 0x1496274852494ef)) (q (w 0x70c0e080471251 0x29e61378a331253 0x125a53dc1151251 0x29f626c84d506d2) (w 0x29fe0bd80cb0451 0x2a0624085bd0935 0x1292541c4550381 0x254416a45cb8b96)))) (q (q (q (w 0x2a1e1f5840a950b 0x2a2635d82c70d69 0x702545c3eb0809 0x102a546c18b030a) (w 0x7f41354a8f8586 0x2a4e2b983229523 0xb5a54ac44708c5 0x5ec1144a97869a)) (q (w 0x2a6e19783e49533 0x135254ec4570811 0x11643a34a9f891e 0x2a860d184408e8f) (w 0x4541de80a304d9 0x2a9612682ae9547 0x352553c1a31505 0x2872554c387118a))) (q (q (w 0xa5c1374a1d82e2 0x5c403181be9557 0x296414e4aad83aa 0xbac22e833494b3) (w 0x8c0e2445d8626 0x246c26e8aaf803a 0x1362558c2270446 0x6242574ab38f56)) (q (w 0x12641b287b4956b 0x4441dc4ab7956a 0xafc19b4ab985fe 0xaec19d4abb857a) (w 0x11e41f643398672 0x285e1468a168677 0x20ba55ec28b0551 0x114c231482f88a6)))))) (q (q (q (q (q (w 0xf540aa4abf8826 0x2b0e02781189583 0x2af2562c7090ed9 0x77c55e4ac7849a) (w 0x2b2e25d86569593 0x207a566c44709a9 0x26ec20e87ab0952 0x2b3c56289ba959f)) (q (w 0x1e363c683e4958b 0xca455982730c9e 0x77c22f864905d2 0xa7a22fc76d0392) (w 0xf942cf855b135e 0x192412684ae935f 0x125426b8273135e 0x118c22682c10c9e))) (q (q (w 0x1db4174832908be 0x2b1456789bb08a2 0x26be19982c088bf 0x1ca2562c113076d) (w 0x294a567c2ef05c6 0x5dc0b981f90016 0xfac22b84850b3a 0x2b4e20d840495a3)) (q (w 0x5cc0fc800b14b5 0x167420b840502ee 0xfac22b844112a6 0x29061ee8a4092a7) (w 0x5cc4a88a5b85aa 0x1441f584570352 0x24051809f0136 0x124c3ee81f895ab)))) (q (q (q (w 0xbe4160834508fe 0xfac56a800d05a2 0x105c32a4ad580a2 0x1d7c16982d111b6) (w 0x1441f5845715aa 0xb4c1a6800c95ab 0xb441a7800c95af 0x2b5424285bd123e)) (q (w 0x3256ac3eb00a2 0x2b6e1a78ad985fe 0x195256ec7830371 0x2b6c4778adf888e) (w 0x2b5421d82bd05a2 0x296a570c3eb08ae 0x296e004809f0136 0x124c52d85850019))) (q (q (w 0x10ec17f834508fe 0xc3457082c10b7a 0x16161f5845715aa 0xafc2de895912a5) (w 0x2704477495387d6 0xfac1698ad712a6 0x17724a9c58512aa 0x19522eec2bf068a)) (q (w 0xb542ee82c112d6 0xfac22b858512aa 0x20f402689528bbb 0x115c2c284410bba) (w 0xcbc32745dd87d6 0x254e03f85e9064a 0x254a4e0c4b90cb5 0x6ec29885790306))))) (q (q (q (q (w 0x205c0d280430c86 0x161422081970586 0x25440b282e705c2 0x296e1f584570bba) (w 0x23bc04f84cb0775 0x341a7847f090a 0x177415e82d114b6 0x132e1f5858512aa)) (q (w 0x115c2c2c2e311a5 0x236a2eec4cb07d6 0x2b5c2ee8a5b8836 0x177626583eb08ae) (w 0x106c202802715a1 0xbe426583eb08ae 0x124422b82c1061a 0x191a568c3eb0996))) (q (q (w 0x2b44168875f0972 0x196c1f585dd090a 0x341688a5a8bbb 0x11fc2408ad70146) (w 0x132c1f584570bba 0x115c46b842685a3 0x235c26545dd87d6 0xb0246bc3eb08ae)) (q (w 0x7e42ce830d0b0a 0x1c1f584570922 0x132c2ee82d10016 0xfac46b837b11ae) (w 0x1e0c0dd45858996 0x190c0c1818712a6 0x65c0d280430fe6 0x2b6c220459d82ca)))) (q (q (q (w 0x1774168800708ae 0xfac2c284850996 0x205c161859c91af 0x106c202805112aa) (w 0x132c2ee82d111ae 0x234a2cec45707d6 0x167422482c10fe2 0x255420d84050306)) (q (w 0x16142de88d700a2 0x115c26585dd05a2 0x115c46e42d187d6 0xb46168872907d6) (w 0x12d2265c9c10c8d 0x28c0ff42438486 0x1240e0458588f6 0x88c04d81fe8b3b))) (q (q (w 0x116426f45dd844e 0x1d960d2876491af 0xc8a2cec59d0389 0x17a419781b711ca) (w 0xb4432b48dd8c86 0x12bc1b2857e91cb 0x6240e2457f896a 0xb1c4494953831e)) (q (w 0x9bc0d0891a94b7 0x116c26f4ad184da 0x2b5e1df83b695ab 0x93e12782890555) (w 0x254492828903f1 0x112417c843c95b7 0x2b8e022805e95c3 0x29723c4c2770f11))))))))) (q (q (q (q (q (q (q (q (w 0xf743834a5d86d2 0x25ae228896a8e0f 0x289a3e0c4590f81 0x114c4cc4ae582a6) (w 0x93e0a7824e9333 0x28c2487c493121d 0x114454a4ae788b6 0x2a660698a98952b)) (q (w 0x1a23b2c4590ec9 0x26f2033c067000e 0x2c526406987a2 0x1e60a88078937b) (w 0x2936163832f0649 0x250224dc28b0935 0x2408c4941803a 0xfac46c4ae9800e))) (q (q (w 0x166c1f048d98e52 0x2bb6197860495d7 0xffa577c32f0bcd 0x169c0b04af1858e) (w 0x2bd625c86dc95e7 0x193a57bc2c70df1 0x741134af987ca 0x2bf6026892895f7)) (q (w 0x10e457fc0510351 0x2552581c43b1603 0x102a57fc7c515fe 0x68c53c4a85950a) (w 0x2c1e1b08386960b 0x164c45fc2c7117d 0x2c2e18d805e9613 0x9b2586c37f0739)))) (q (q (q (w 0x33c1124b0f8132 0x2c4e21684629623 0x22ea58ac3c90c9d 0x60c4ce48bb88a6) (w 0x153e28b854e962f 0x93458cc1d30551 0x68c22c8a789637 0x23161a488c4963b)) (q (w 0x3fe08080ff09d5 0xee2059c0b309d5 0x45c1384b1f8226 0x1fbc3a6800c9643) (w 0x2c9603181c69647 0x24d621e8935087d 0x894593c09904e1 0x267401182249653))) (q (q (w 0xea426b4b2b83e6 0xb8c42043a987de 0xe7a420c3870716 0x45c006439f85c6) (w 0x2bee00f8afa965b 0xbae17582e90969 0x71a24cc1f30931 0x7c45944b2f82f6)) (q (w 0x1d1c22c88169653 0x2cce0be82229663 0x2a1256bc33d15ad 0x10dc1dd4b3582ee) (w 0xaec24283db166f 0xdfc06b839d013a 0x27d4473437f81d2 0xdfc26f81a711cf))))) (q (q (q (q (w 0x90c257836513da 0x6240ba828b0512 0x60c1578267044a 0x12dc32b437f847e) (w 0x196c0d388e713eb 0x118c32a48e7844a 0x12dc32b8a81085a 0xa2c32d837f11ce)) (q (w 0xdfe11f81890306 0xdfc13880991659 0xdfe0ba823f044a 0x88a473c3290649) (w 0x90a1bfc23f06fe 0xa2c3ee424393de 0x26a4326437f86fe 0x195c168865312f2))) (q (q (w 0xf8c2c98573096e 0x196c32783c90652 0x27be14486230516 0x54c59cca4d0bd1) (w 0x1c7c25382350c12 0xf842c985970ae6 0x196432989790c9a 0x64420f8417055e)) (q (w 0x19144f78467081a 0xa2c32d83c906fe 0x193c0ef82890c46 0x23921bfc65508a2) (w 0x27b425a49ef896e 0x93420d8b3b895e 0x134028883c967b 0x2cfe2ab829c80a3)))) (q (q (q (w 0x2d06122816f044d 0x118c233844d066d 0x1c4e38981b89687 0x11a43a084dd1445) (w 0x133c26684951116 0x232c20f84af096a 0x123c257474183be 0x20b426e8822968b)) (q (w 0xbac51f84b5072a 0x12bc266888b08d2 0x2a940aa8b450e82 0x232c14781df083e) (w 0x222e19882c08e83 0x133424a846905d6 0x11a620f81df1196 0x1d04234841f095d))) (q (q (w 0x1d06145826a88d3 0x11a2465c4511035 0x2d430a4469849a 0x2dc3514b478186) (w 0x1a3a5a4c60f0c8e 0x2d1e5a3860d016e 0xc8a3ddc7bb036d 0x1bda3c1c1b70f06)) (q (w 0x10125a5c69b02ce 0x21041db4b4d88a6 0x2d3e1ee834910ee 0xba617082e90e0d) (w 0xa825a8c72713ad 0x2d4e35b85f9039e 0x275a5aac0c30431 0x1c5414e4b578206)))))) (q (q (q (q (q (w 0x2d66118829e8e2b 0x7a604681e90435 0x1b925adc31b089d 0x14bc4fe4b5d896e) (w 0x2d7e1ee86d093fb 0x1b425b0c1cf0fc5 0x2d8e1ee864f0186 0x1af229cc5390b89)) (q (w 0x63403e45c5906e 0x11644d948378102 0x2d9621c843f00d2 0x11925b3c1f30905) (w 0x2da6228844703c6 0x158a172c48b05c9 0x8ec14f4b6b8782 0x175e13f85d696db))) (q (q (w 0x2dbe1e283c10ad1 0x17725b5c3c516d5 0x2a41a84b7188d6 0x2dd64a9840496e7) (w 0x1eca5bbc22f09d9 0x6940e147b3834e 0x102c53082d496f3 0x1843f34a6192a2)) (q (w 0x2dee1e486308fcf 0x59c36a83eb1175 0x41c27048bb82ca 0x2dfe20984ae96fb) (w 0x2b4a5c0c4b90d45 0x2e0e22c83eb02e6 0x86a1f9c51507e5 0x53c4ab451582ca)))) (q (q (q (w 0x2e1e22a84de970b 0x13825c2c1d31709 0x176416044e1817e 0x223c19883331372) (w 0x2d1420f86d68bb3 0x1ad414f822b0f52 0x2e2620b8a94911f 0x26e25c5c1d70dad)) (q (w 0x12c454f84d7062e 0x121c4004b8d891e 0x118c36d87a9171f 0x115422388e309a6) (w 0x1c7c36b8b810dba 0x9cc098888f0aaa 0x1b72447cb810dba 0x1b741ea8b811326))) (q (q (w 0x2e2c4478b919702 0x2abc032488f8dae 0xb041cd833101f2 0x254c0c984930b3a) (w 0x134c47181910312 0x11542328463129a 0x2e4e5c086dd088e 0x2e4c4a384d11299)) (q (w 0x1b5c5c086dd08aa 0x1b5a447c88f1716 0x223e4478b919722 0x154c5c9c70b028d) (w 0x9dc1508103172b 0x2e664478290972f 0x18c435a81c9172d 0x223e351864d111e))))) (q (q (q (q (w 0x111c5cbc94d0f55 0x120a5cdc4551326 0x2e6c36b4b9d8742 0x2e0436e888f1732) (w 0x27464e886b4911f 0x2e661ea89930dad 0x2d1c5c086dd13a2 0x1a3c35a86150462)) (q (w 0x1c2c12e814493a3 0x142c12a884c9737 0x2e7e12c884d828a 0x274644789d10c99) (w 0x275c385855316b1 0x18c413b81031743 0x1a8c447861513a2 0x223e32686b50d1e))) (q (q (w 0x1b624e8cb9b0aa5 0x111c55f4ba38976 0x2e9e5d186a2974b 0x2ea620f89b90969) (w 0x2e9a5d5c251089a 0x40c0a3488f911e 0x2ebe14884d6975b 0x135a5d8c487103d)) (q (w 0x64454a4bb3891e 0xa3c15486d7176b 0x2ede4478b810dba 0x2ee65c0881f0db9) (w 0x29525cbc455172d 0xf842cf851116ae 0x1b441df868f0c2a 0x54c44e85f696af)))) (q (q (q (w 0x1a8c081824b055e 0x121c5dc86d69777 0x2eec30a823516a2 0x1a3c5db86310206) (w 0x1b44351888f03a6 0xf8a5a8c64d0db6 0x2e5c36b497f92fe 0x92c1544b9789a2)) (q (w 0x2d440e98b57172e 0x1a8c5c086dd111e 0x2ad40e04b518c9a 0x109c471848f085a) (w 0x235c26e84bb0db2 0x1b745a881d3049a 0x2ad644786a31702 0x1ec45a282ef0f55))) (q (q (w 0x93425d86d916af 0x1b744478b51156a 0x15fa447c6a31702 0x1b5c3e98abf08a6) (w 0x2bd435147d38daa 0x100416e8410956b 0xc5c16042dd87fa 0x2002208c4650fe2)) (q (w 0x84c0a448018e3e 0x2d460b381ba95eb 0x24d25bec10516f9 0x2ec2704b81889e) (w 0x2e5e0b083fc89c3 0x2d425dbc1610801 0x1cac3c7876104b6 0x1ea40b3829f0aa6))))))) (q (q (q (q (q (q (w 0x2ee634786b50db6 0x223c33c87690c99 0x59c3b4c25d04b6 0x1a8c44786790d1e) (w 0x2a5420e88e89777 0x2ef60e486d7088e 0xe644dc844b11d1 0x8c43d88615177f)) (q (w 0x2eec5de8a590456 0x59c5dc84bb0db2 0x223c33c868f0d46 0x1a8a5dcc6b5156a) (w 0x1e3c34787610ed2 0x1ea436d829f0aa6 0x124c4b947698d6a 0x25ce0b289510582))) (q (q (w 0x115c1f588a30ed2 0x2ad435184bb0db2 0x109a3b4cbb90daa 0x12ec36c8bbb87d6) (w 0x1a8c5dc86d50ed2 0xd5c2464769956a 0x18c41398b909773 0x1ad4351876904ee)) (q (w 0x2e46270864c8ed3 0x21fe229887f105d 0x11944a6890f1115 0x2ef622384511117) (w 0x7240e686d70bee 0x2f0e0ef8a949783 0x176a5e2c40d0dae 0xff41ff8161002a)))) (q (q (q (w 0x16842968b508bb7 0x52c32645a18db6 0x59c0dd853109e6 0x96c2d0821104ba) (w 0x19e455a8769178a 0x168634786a3111e 0x59c271c4e30429 0x2f1444786790d1e)) (q (w 0x168455a87690db6 0x41c27d80c4978f 0x540b085db0b4a 0x86c1fe83ff03d2) (w 0x153427785ad04c2 0x1b145a8852b0a5a 0x5611a81670cca 0x16cc2a28b910435))) (q (q (w 0x13942d3816107fa 0x540ce819916ee 0x2f142d08bc7045e 0x199436986c502ce) (w 0x2ad444786790d1e 0x1a8c25d86db0ed2 0x3160dd8678802b 0x3e407b814f0159)) (q (w 0x2bc39482e70496 0x203c10c840d0c2a 0x14b438f84ef0946 0xb04567868f018a) (w 0x1b541f584571146 0x31644780c48333 0x31429884f30295 0x121c1a781990422))))) (q (q (q (q (w 0x96c24084850b7a 0x223c34781e704ba 0x1b5432683eb156a 0x1da435184bb0db2) (w 0x65c40d86d6818b 0x1b641f584570376 0x1540d841998976 0x2f0426c813d0886)) (q (w 0x139414783d5029e 0x3f40818b7d0c62 0x199436986c504c2 0x2fc5a380bb0ffe) (w 0x13bc10a821b045e 0x14ac296872b0a9a 0x1b4c36280c50332 0x2ad433c868f0cca))) (q (q (w 0x1b543b4864d0db6 0x1a8c25d86d9002a 0xfac4518973111e 0x1b6400a86d508ae) (w 0x5655a86a30976 0x2ad400a84690dad 0x2f145cb40158ed2 0x124c26b405588d6)) (q (w 0x18c2062c7ab0582 0x666139827b1732 0x1542d984f50375 0x6642718b770b4e) (w 0x19943698167178a 0x31202ac6d90d1e 0x19343b5816512a2 0x1b5422b83eb1146)))) (q (q (q (w 0x2ad4447867900aa 0x95c12a82730ed2 0x1a8c25d86d9002a 0x9345ab8bb280ab) (w 0x12ec36c80550db6 0x1a8c3b4801504e6 0x11442324015956a 0x1932062c44700ab)) (q (w 0xd8c2084199968e 0x6c60e78b3e833b 0x28520f4c753036d 0xcc44d7421196d6) (w 0x1cac51d822684f7 0xa843bb8553015e 0x1674557891a85cf 0x138e0be8a4f0446))) (q (q (w 0x13ee0b787651561 0x13ea295c1d71769 0x542df844703ae 0x16862ce8ab089f7) (w 0x13ea2d2c3d509b1 0x2aca27dc6d70a56 0x13ec55a45db929a 0x1d964b5868089f7)) (q (w 0x19e23b4c0c70019 0x63c5a244fb89f6 0x2ecc17789468ed7 0x207a447c7b1168a) (w 0x2c0440d4973877e 0x9cc3c649af87da 0x1e3619486b50da2 0x13641df878914a9)))))) (q (q (q (q (q (w 0x63c3b683290f1a 0x111c35a86d10d46 0x1e323c4c1c9156a 0xb0419885f7039e) (w 0xa444a3881f0926 0x1e24062894d1566 0x13ec55a84470d6a 0x111c27d81b3135e)) (q (w 0xccc4174789956a 0x20be2238afe8f1b 0x6cc35187891746 0x6da27dcab509f6) (w 0x13ec36b46a384ae 0x1e260b283fe89f7 0x105620a833308cd 0x1a024a3c90f0581))) (q (q (w 0x238416049af8662 0x10641cc84b491c3 0x114436b4a3b8492 0x275227dc4fb14ab) (w 0x5bc2ee49d583ea 0x5940578226955f 0x118a57fc1491563 0x73c0db457f8afe)) (q (w 0x8cc14f4b018d86 0x2d5e361869d16a3 0x18a25bbc1cf10c5 0x13044444b918466) (w 0x2e661978742972f 0x26a40d18a310d29 0x9cc5824a31865e 0x19245d1c233053e)))) (q (q (q (w 0x14442b98a310e9e 0x28c62cf85930ab6 0x2a6a2d1c40d0b45 0x1c2c5cc4a319462) (w 0x19645e2c74f1783 0x28c65188bc78d36 0xa8411681d102c5 0x2dbc5b585d7053e)) (q (w 0x1c2c2c9855307c6 0x73c40c41d18e9e 0xa843a481b69033 0x167c2ad84f50e93) (w 0x73c5e4c32f07ca 0x166c54d4bcb8d16 0x2f143244bcd8ab2 0x2f465e68819179f))) (q (q (w 0x2f1c5e881131795 0x28c45e9c1691797 0x9cc2c74a3182b2 0x68c1f2826f0b3e) (w 0x1a2c08981c9065e 0x8cc5e682a28b1f 0x163e0e4858f179e 0x2f4434581131791)) (q (w 0x2f1c0e4858f02d2 0x2d022c7c1591462 0x2f1e0a48a31815e 0x9bc11381970369) (w 0x52413980fd015e 0x13d428882a1028e 0x2f045e341b58ab6 0x2f262cf8a9a9783))))) (q (q (q (q (w 0x5a40e78bd5836a 0x27bc3294bc19782 0xf942c985731352 0x256a5e0cbc1065e) (w 0x29340a486bb015e 0x167c2c985110ae6 0x2f04324832f07ca 0x2f5e0bd85a09783)) (q (w 0x2f5c006816f0b39 0x2f6657683e497af 0x5a40e781b50b3e 0x2f04361865b17ae) (w 0x6844064bc18fde 0x2f1c324480d9646 0x144440682730542 0x72454d859f0ab6))) (q (q (w 0x2c8e0578776901b 0x2f1e0b481c917a9 0x2f1c0c187dd0445 0x1afa406cbc1101a) (w 0x60c4ce8bc7896e 0x20365e0880d0d86 0xf825e0c1590b1e 0x164c252829f098e)) (q (w 0x142c385871f0aa6 0x131c3a785e8898f 0x17cc30285ef0466 0x2bc3a5860097ab) (w 0x167c2888149096e 0x267425b86008e97 0x17fc233818917af 0x17a43a583e50652)))) (q (q (q (w 0x1d2c0c18bd68e97 0x18143018bd517af 0x2f543014bc19782 0x2f04122858f17ab) (w 0x2f06030800c8b1f 0x68c0e18a33155a 0x47c14f4bdb83aa 0x166c2a988cd07c2)) (q (w 0x2f762a1878f09e6 0x9b25edc29717b5 0x119c37f4bdf852e 0x129c151840d0392) (w 0x1c2c194871f0aa6 0x2f860a288b70a16 0x2f8e2a9870b0e9d 0x3f4136827316ae))) (q (q (w 0x2f7410b81e717c2 0x18fc32d82330186 0x5345ed4be58d3a 0x14443a74be78b1e) (w 0xf845f5c59f17d3 0x1a2c5f7c3c917db 0x2fc632486c30c5a 0x30405e810109d1)) (q (w 0x2fce2888149028e 0x72c11c859f02c6 0x27fc5fac73707c2 0x197c34686290792) (w 0x14040844bf78d26 0x131c0a44109800a 0x2fe611980c30a03 0x8cc39b4bf797ee)))))))) (q (q (q (q (q (q (q (w 0x2fee5fb86450c46 0x85c07e81e717bd 0x30c5ee8be117fb 0x2f865fd8be497bb) (w 0x18f434d8bef0cb1 0x2f9c0b48be10e0a 0x2f962c7814d17e2 0x2f7c0f984b70c75)) (q (w 0x1d4e3a981ba97cf 0x2ffe0cb8bfb8292 0x8941388165015e 0x27e40064c018446) (w 0x1604601c29713f3 0x32603c7ef180b 0x2aaa604c1171656 0x16040064c0b834e))) (q (q (w 0x230419687ca981b 0xfb422047cb858a 0x89411382690302 0xec40068b2b0196) (w 0x6063f78c07022e 0x602603c4b70e01 0x7cc5e34c0f829a 0x163c6078be4978f)) (q (w 0x131c3a7862897cb 0x304611587370c46 0x30444c6873717cd 0x8ac39b84c70c46) (w 0x1afc1d78b66898f 0x1c7c25284870912 0x2f1c1f08bdf0b2e 0x131c3168bf10792)))) (q (q (q (w 0x8ac5ee44c78456 0x1a725e3c63f0d86 0x131c32d8bc7048a 0x2f1e3a7869a898f) (w 0x301c0f9898d17bd 0x22142a9870b178e 0x1b04382863d0cb2 0x5345f2822b098e)) (q (w 0x29b4327458f8b1e 0x9cc5f1829e978f 0x2f1c0f3864f04da 0x1adc348850f0226) (w 0x5940e787e8978f 0x89411187bd015e 0x9c412285810fde 0x1adc32785f9146e))) (q (q (w 0x163c3748bc70226 0x12dc0f74bdd82b2 0x1e3c5fe88cc97cb 0x30c44285530e16) (w 0x18cc32786910a1e 0x2f7a5f3c6e90d6e 0x2cb25fec6e9146e 0x30463f782250196)) (q (w 0x2ff412286e9146e 0x163c5ee814d17ce 0x2f7620f86968b1f 0xde2609c32f0bdd) (w 0x5a260ac2b1056a 0x73c4024c178346 0x17bc0d181691833 0x30763a78c1b832e))))) (q (q (q (q (w 0x17ec0d181cf02d1 0xc50a8c16983f 0x2dac3d7857d067e 0xf941e283c105b6) (w 0x30541f08a7106ee 0x307c14f822d0186 0x154c2c980038542 0x3074285870b0f32)) (q (w 0x9b413984b71836 0x107c233433f84e2 0xca40e08839078b 0x72425b83e50006) (w 0x164c10d81650542 0x1c2c27787990aa6 0x79c3a780c30a16 0x29dc4b589b88007))) (q (q (w 0x2f7425784b508f2 0xcfc00186991836 0x156c3fa4003896e 0x152c2cf8169047a) (w 0x304c28b83e30346 0x2fb4349865f0bde 0x7a43a7433f893a 0x9ba60bc1cf0a97)) (q (w 0xa0c13f84c5067e 0x306e06d800304e6 0x3076089858f029a 0xbd43cf898f0775) (w 0x307e1f288a90b26 0x307a610c2731831 0x194c089832f058e 0x53460e85e913de)))) (q (q (q (w 0xa1a60ec58f04a2 0x107c53b42878a9e 0x153e25884b508f2 0x2bb4611c7310e9d) (w 0x307434e865b029a 0x3a40c48226983b 0x92425884af184b 0x9bc021813e984f)) (q (w 0x70441c87769853 0x63c20f8227015e 0x30a413982630312 0x2a425a8581001a) (w 0x7cc613849913da 0x27b612487ef029a 0x89411180e90f69 0x92408989ed1853))) (q (q (w 0x30a24f6cc1d0b1e 0x307412489ed0fba 0x124449249ed8b1e 0x285260ec4b101ee) (w 0x158c3c982a1045a 0x131431a86250c52 0xf8416d83c90782 0x1e642a9859306ee)) (q (w 0x21c4285870b056a 0x1a5a615c145116e 0x30ac061843d0892 0x5a42a789b90602) (w 0x9a40f380fd155a 0x1d7c04f81fd0762 0x45c180c09f03fa 0x153e2c789ed02b2)))))) (q (q (q (q (q (w 0x2332615c29704d5 0x2f742bf4c2d90e6 0x2014617c1c90d2e 0x18a414281a302d2) (w 0x2042616c197185a 0x18dc2d68c31858e 0x68c1f5850b02d2 0x30b41e48629119a)) (q (w 0x15fa616c48507ce 0x1bec0f08c33883e 0x30ac1d78c2d096e 0x163c2a78c2d81fa) (w 0x30722a7c9ed02b2 0x101420584a9004a 0x1f342574c3588f2 0x5a40b386f9186a))) (q (q (w 0x9a410d8165164a 0x1f3261ac02903ce 0x30de25a8377058e 0xb0c57b81790811) (w 0x120c61b84a906ee 0x1e6427780c3186a 0x30d607e88cd0a16 0x59c0e487cd0329)) (q (w 0x5a40dd81b702ca 0x14bc61581970346 0x3f434e88cd0a1a 0xa461acc3503fa) (w 0x45c1d78115001a 0x5642c7854f0d3a 0x153e2c7825113da 0x12c44dc84490ca9)))) (q (q (q (w 0x9a4220843d08f2 0x72c18383f2986f 0x4941f184c9045a 0x166c2ef88850542) (w 0x16c42d5855b0a0a 0x1d5c0b384010b66 0x120c1f384871856 0x194c1638c37090a)) (q (w 0x190407e825313de 0x188c1428b150ca2 0xec41d789f50cb6 0x191412883078cb6) (w 0xfce4f6858f0a9e 0x1416286829b1095 0x68c0b481491106 0x153e139826f032e))) (q (q (w 0x2c922d5c1a31555 0x176431c46418346 0x19040b481670c6e 0x86c15081650392) (w 0x142c38584ef0aa6 0x79c0fb800d0e9e 0x18ec0618bdf1816 0x2fb41e484b7098a)) (q (w 0x163c4f6815907e6 0x2c5643981489097 0xeec23d847d06f5 0x2bc60e89b905f2) (w 0x7dc0068029162a 0x18a41e48bdf1816 0x163c42584b70d32 0x9444f6815907e6))))) (q (q (q (q (w 0x26e4258484b8b1e 0x30de21184b4964b 0xbe461cc9b90582 0x11ee248847b0776) (w 0x11ec257841f0ca9 0x163c25b865717be 0x30ee42583f313da 0x59c006864102d1)) (q (w 0x194c60581f702ca 0x1e3c4f78657042a 0x188c44281590aa6 0x8ac5ef81e7096e) (w 0x212c1f989ed1876 0x30ee1e486228c83 0x190642586410c89 0x30c44185050e9d))) (q (q (w 0x212e0ea8a1c8a0b 0x30f60f380c30a9d 0x153e139893f0a9d 0xb16162832d1125) (w 0x68c0b48a150eed 0x1e4c116829704de 0x1bc45ef81e7187a 0xb142b180c30cde)) (q (w 0x1b3c5f683c3078e 0x1a74061863f0de2 0x27b41f98641127f 0x6ea1f9c6410cb6) (w 0x3032320c1650072 0x3261ec2490fde 0x45c61e4c3f8196 0x301612487ef180a)))) (q (q (q (w 0x30f63f781171819 0x163c4f68c0507e5 0xcbc5f583e287e7 0x19245e285f293db) (w 0x5645f5c68b029a 0x2a243cc8376980b 0xec40a28a090a16 0x30c1b880fd04d2)) (q (w 0x12bc20f86bc9413 0x1924504825108f6 0x2a24408816888f7 0xfac2d681a30d76) (w 0x12142858c2b07ce 0x2f7c07e83af028a 0x30c25b86bf08f6 0xdc43458beb0c92))) (q (q (w 0xfce1f986c30b1e 0x3223dc2491851 0x309c416858112ba 0x11ec0f982490fde) (w 0xfcc23dc58f06e2 0x2826277851487e7 0x14525f5c1cf0eed 0x68c13881c103ce)) (q (w 0x142c0e4816909de 0x153c3a7877717d6 0x2d8c32781590226 0xfcc34886b70bf2) (w 0xb1c2938bb68a2b 0x8b43708a1302ce 0x154c37188850bb2 0x142c38581c90b5a))))))) (q (q (q (q (q (q (w 0x199c36f874f0eee 0x153e37280c3050a 0x2aac08b8aad0ebd 0x1ba40d184b70dca) (w 0x5a40d18c2b155b 0x18cc32784b70a9e 0x163c3488515029a 0x11ec1f986e90d6e)) (q (w 0x11ee504850a87e7 0x2f6228acaef07c9 0x163e1f085150792 0x15fa504c1df1865) (w 0xcbc2ff4bb78392 0x2a3e1f58a8e9853 0x27b634e89ed0c09 0x31063148aef1845))) (q (q (w 0x194c1978b0907c5 0x196c61d85e913de 0x1a5416189f29887 0x304c34c89a9064a) (w 0x1a724f9c4b70e9e 0x14442b989f30e9e 0x310c2c7859f0b26 0x1bd24f9c153029e)) (q (w 0x5244d480af12b6 0x167c2c985110ae6 0x180419783c907c6 0x310e0f984b70c76) (w 0x26a4057895b0df1 0x164c28885730292 0x310c57683e50b3e 0x2bc399858e9887)))) (q (q (q (w 0x53c6218733844a 0xfcc4f9824102a6 0x9ac0658a06988b 0xdfc3ee822504da) (w 0x27cc12087ef188a 0x98c5414c4587e6 0xdda3e1c1d90f86 0x311e1f5840b0586)) (q (w 0x59c0b487c30dc5 0x311c5ae47c382ca 0x86c0b287c30dc2 0x1d3c28584ef0f32) (w 0x193c34880c30dd2 0x2b4a3e1c24b03ce 0x65c2c14ad387d6 0x26c40dd840105ea))) (q (q (w 0x26da2c1c167058e 0x2b4c1bd87b50952 0xb1c1bb437b87d6 0x1b841bd86e48953) (w 0x142c3cc84a9096e 0x30c37483710e9e 0x29ec1dd437b8d22 0xbd419e81a303b2)) (q (w 0xc9c1bc81690dc6 0x1ed606182c70b06 0x16f41d7849b04d9 0x1b841f584850902) (w 0x16b4297877f0f6a 0x1d3c285850d0f32 0x1a44374837b16ba 0x31143e1864f0937))))) (q (q (q (q (w 0x16f61f9824b07e6 0x1ef23daca370dd1 0x304413887bd9802 0x9043f782250196) (w 0x311432785bd0f6a 0x106c20443f387e6 0xa0c13f833e8b7b 0x27b41df80db0006)) (q (w 0x4a413783bf180a 0xcfe1f981590262 0x1c1406182330a79 0x2f4a29ec6c30d3a) (w 0x4c4094826f0346 0x2f541f9833f02b2 0xefc5f6433f867e 0x724208869693db))) (q (q (w 0x307440283630e12 0x65c0d180af02d2 0x340148aab162a 0x1a6414281f71816) (w 0x12dc4f6868b0c52 0xcfc0a683a5077e 0x2fb434e441187e6 0x10461f983bf0822)) (q (w 0x2fc45fb8bdb02d1 0x27b45f6869a93db 0xcfc0a684110a7a 0xcfe0f383f3077e) (w 0xf4c4d189b9186d 0x16241bb441182b2 0x14f6163821b0a86 0x27fc18b81c90ff1)))) (q (q (q (w 0x2bc60e87091372 0x1d5c01481670a7a 0x7dc5558c0b001a 0x12dc4f786570ca6) (w 0x10440a683070c46 0x196c0f383f304a6 0xc1e19f86450c92 0x2f440e48ba302d1)) (q (w 0x156c0a682a30bd2 0xf8439b859f0c46 0x191418386590466 0xefc19f865b0c92) (w 0x4a4136430787e6 0xe945ef433f8262 0xfcc1838411867e 0x195c25b865a860f))) (q (q (w 0x1d5e12883068a7b 0x2f2c0b48aa70d2d 0x8ac0a68a6d0bde 0x1d5c0c5818503ce) (w 0x29b434d49ed860e 0x8ac0f389ed098e 0x2e8a3abc757060e 0xf840b4859f0ab6)) (q (w 0x9440c5865917a2 0x19241df814d0bd2 0x27b439b862293db 0x1d5c32d86490c8a) (w 0xfcc183822b0822 0x309c1b48498860f 0x2f5a3abc3f3060e 0x27b60a68307101a)))))) (q (q (q (q (q (w 0x27b4406c80d0c09 0xc1c122814d060e 0x564607830693db 0x301c3824aa793da) (w 0x2a9c263c4c71557 0x1d5c4f6830703e6 0x1f72183c3f30822 0x9040a781531886)) (q (w 0xdfa208c30713e6 0xe94208826d0e66 0x53c0a989f30482 0x19ea183c3f3060e) (w 0x17e40cb81a3182e 0x4c40a6812904de 0xfcc183864f0d6e 0x2ab42a7867a8253))) (q (q (w 0x1ba40ac8633096e 0x4a4183864f0d6e 0x4a451b86908253 0x2f9a094c3070dd2) (w 0x4a451b8307178e 0x2d72094c3070dd2 0x9b442f84118906 0x4a419f83a1074a)) (q (w 0x4a61f983070dd2 0x104219fc7b50f85 0xe84374837b109e 0xdee1d2826d0c9e) (w 0xdec3f785810f79 0xcfc138826d054a 0xc1c3278129074a 0x2e43c9412987e6)))) (q (q (q (w 0xbbc1ce42a58462 0xc1e25884af06c6 0x119a1f9c4230581 0x19ee20f841183c2) (w 0x1832399c05b0581 0x18423abc80b1402 0x18223dec80b1076 0x1f0e1b88b470172)) (q (w 0x2852405c4b70c39 0x202c310483b846e 0x4fc225805c90bf 0x13640fe800b014e) (w 0x26c07b405d9766 0x1ec424a81fd124a 0x27b60188251108e 0x27ce018825101ed))) (q (q (w 0xf82500c1ad036d 0x1c7c2cd84a51052 0x1fd2414c5550ab2 0x73c2ad81b50456) (w 0x2ab622386fc954f 0x2b4e24383bf0b95 0x9b25aec4d509b2 0xa34089805d80ba)) (q (w 0x27b25d1c15907aa 0x5342258bc79372 0x2f1a5e8c4dd0252 0xeea5e3c8e307a2) (w 0x26e43d58bd385f2 0x45405189ed0732 0x5345e88bc703fa 0x27b626e81291746))))) (q (q (q (q (w 0x7422e818f00fd 0xc44f984b50f4e 0x125405689b904a2 0xe9408a8b0b09ae) (w 0x112c1b8826d0f72 0xa7c1158b248f73 0x1a5c3a7870b0aa6 0x112c3dc8273099a)) (q (w 0x4a45d1814d088e 0x9b25e3c9ed09ba 0x238a5e8c4d9074a 0x118a5cec48f173a) (w 0x2f5626e841f03c2 0x29c40b284750435 0x8ac018841b032a 0x154c2c1829f0de6))) (q (q (w 0x1e642d6852f0efe 0x143438581c909de 0x30c3a787770a16 0x2f5426e86970df6) (w 0x2f1c5e88273173a 0x4a40b48ba313da 0x26fc35d49ed89ba 0x4a422585831372)) (q (w 0x14bc28585ad09ba 0x1a2c3a7850d0efe 0x2f1c5ea86bc978f 0x4a40b48ba313da) (w 0x117c32a49ed89ba 0x137409489ed1747 0x1eee3dd83e293db 0x2f525e3c3290189)))) (w 0xbd79756 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1544941850855478236827758390867758552362974844345177833503),(2,14647012050793696149510),(10,117660227911766),(40,133605092581515),(42,132506990543024),(46,42041886231439717445509694695314497680),(51,11678122127),(52,139103389196475),(60,66498631687124958158471313),(72,12619095225769386475590),(89,1012654900665982928595003260938),(98,139104395854000),(127,123615100178952994481725446),(132,163425615864559321056148537350),(148,76171108290306255799656535),(161,391851652568793110),(176,23757471843),(177,1819509228529090594),(180,1425454),(181,1819510327638024198),(182,1324114369164140550),(192,5111756546983619623359737935134873),(204,963870386016665623),(206,8892402621749917253808),(207,1342104577746755594),(216,2398346976349363945489),(218,1072112598092432315570832400415),(232,1393932703973586538351159781845928571465621521),(244,157783140196394),(247,11289920815357093109778),(262,124523639335178673135697940),(264,170157800778040553344717729201773397532706),(289,76171514204269011489194167),(295,1121502422637977753),(317,132505379938449),(323,307039355139028688265558638620),(338,3210026235790281293849),(348,9335174031211086110920),(354,53332153016342),(357,12027736550504451858438),(358,8523395679932774949014),(360,16309346334),(363,8486502191235264069766),(364,8929066404872709161106),(366,13283268087715086483494),(370,309521584144439989845096759330),(371,55617339503370884081901599),(372,133605092892873),(373,136903225057464),(379,181424519471114),(384,849340764626907228753649732328486816769231123328718815355013903687711),(387,9187577548526832779416),(390,130857051988138),(400,8191327264457543041159),(412,16107839632),(413,134705611301043),(415,623993718007384212983817961559),(445,41875509632898576666755178677861613655),(447,106115557187614),(454,136903762043084),(455,119311441690777),(457,8781690611216795689130),(463,1117012018828206232),(468,9335169510015715664027),(482,1121528814340014256),(500,74957828291419568188260376),(503,136355885244595),(505,136904835760332),(519,197919140266056),(520,1085498367650955409),(522,8892402627246401388689),(530,15906660574),(531,1139547611231699126),(532,136905574121649),(546,526953045662466066),(558,15906709713),(559,139104932995102),(564,139104932995265),(568,93696068076206599713513494),(573,1292624905967648790),(582,13724936101522781667380),(588,9298262511619103187123),(589,2810217880884860239769430195112200938942291999),(596,188023401275414),(606,224308694499386),(611,2810231495336818724947923283401968959112355927),(613,16912957470),(624,117570471175457090184601610),(625,8781690611767021273263),(626,1747451634491162658),(627,282280554242613596177798807570),(628,14942159955973048975366),(629,15089733908562725388294),(630,1842027226665943074),(631,3449143),(632,117653113454614),(633,3514655),(634,3547439),(635,11179569179659203969055),(636,3514641),(637,117660630597718),(638,3449113),(639,3547417),(640,37783396411907901162250262),(641,3416349),(642,215421214130975408019552419871),(643,15237857384421594095647),(647,1116998272918749241),(648,3547423),(649,1769969632628015138),(650,1585352840405852188),(651,1805998429646979106),(652,14499591248083033849922),(653,219910647988282),(654,8228094636420488282251),(655,3186983),(656,1540295401709166614),(657,3186987),(658,11031450212346624032774),(659,3187043),(660,157233854013465),(661,139104395665583),(663,3481903),(665,7896071198661306482710),(666,3186995),(668,3055923),(669,14647165200672710262850),(670,16913416222),(671,170977212579878),(674,3547447),(676,297135834677153679078179749912),(677,3209981193196400885791),(678,3416379),(679,22747105972328716177646547484361762717137662894109),(680,1544791853705740358),(683,176474837868582),(685,3547457),(686,3285347),(687,34458075653734221088358466),(688,3318109),(689,14942313105852063088706),(690,1441187618846343197),(691,14161469587),(692,15052993570294320398402),(694,3187019),(697,3383631),(699,43985431420954),(700,3514703),(702,3187027),(703,9187564047075007463600),(704,12282175623),(705,886466024577175432226432016431),(706,134704335896755),(708,3514711),(711,1585405617769676897),(712,4464634531228745654297),(716,22482264144),(717,3514721),(718,1071953480082833547),(720,71939314343690258917744806),(721,157795555942456),(722,139104060145821),(724,3383655),(725,9298023807094151676058),(726,3449191),(727,3481959),(733,8892402627248079315142),(734,1121527164602728614),(735,1974494),(737,62476231120297846563905718228315865154),(738,1080969473349263407),(739,40686628102170),(741,544999333096554552),(742,16175128798),(746,123623216985055448724135965),(747,15089999657227778498594),(748,616567590700032063271412637841),(749,9335137999664952344752),(750,1089973376754573478),(751,3416445),(752,72846562344924362912047160),(753,3579060207452397428761),(758,9335137990867450216649),(773,139104933011672),(787,9335147008512400974026),(800,1360178899841146891),(814,8486502191785355919560),(825,1139547611365736648),(829,1121528814340014225),(830,139104395927753),(831,1139547611231625431),(832,1139547610761756872),(834,1974487),(835,1139547061341593814),(849,1360120626530353199),(899,133605160050886),(900,14832836817),(901,3383583),(902,2629919),(903,176473696845846),(904,121508719665298),(905,197365558796326),(906,19647258430254539801444390),(907,1616858794464968760),(908,2941215),(909,157784281120816),(910,102816283074587),(911,3449209),(912,29058392086),(913,4464634540573453647920),(914,1117012018828288152),(915,157788039708728),(916,133606233923782),(917,3383599),(918,1139516821147566234),(919,544999333096456248),(920,19261038672),(921,954873082702602381),(922,3088695),(923,563003284097794077),(924,4464580496828504932390),(925,100617260687510),(926,12282380438),(927,100617260548153),(928,1139516821147631786),(929,27649646672),(930,29058392090),(931,102816082608270),(932,96725208244848651621761071),(933,4827676530861130296438885454716944),(934,828762948495417479),(935,157236001693727),(936,1094478076094898346),(937,157783073046566),(938,1080949676838461499),(939,1116992773347090489),(940,828762948696744083),(941,8191322754810400415879),(942,131952603349046),(943,1094477525801844870),(944,11437526296992653131814),(945,999917328803635350),(946,9335174030111239061704),(947,20334239770),(948,824242854582894726),(949,1139547611231355057),(950,139104396050640),(951,1121523864993988761),(952,1139547611231568050),(953,1139543212849643722),(954,21542199318),(955,292766964349394966),(956,851266649557827642),(957,21542740060),(958,176478126571600),(959,3481935),(960,132504104665248),(961,360328655341477930),(962,10537361542),(963,851266649558089786),(964,1612380482799722566),(965,247613398103517356856889933858),(966,1085497268072161425),(967,3383607),(968,176479737380920),(969,2398346976349900914710),(970,1544765462205054998),(971,1292563883072208918),(972,3449175),(973,2810143),(974,157785757630486),(975,3383639),(976,1040432130444902538),(977,1292563883072307222),(978,1292563332980850710),(979,963870386218524806),(980,9150548936445525671993),(981,16980353224),(982,2892119),(983,14315123807345938333762),(984,1139547611231617208),(985,12617998475),(986,138550747488352),(987,1139516821147631770),(988,2821383228234479900105603708665380781599891543),(989,3579082725449057820714),(990,1116998270905163831),(991,1071959527463968934),(992,129755929600175),(993,819738700904062999),(994,133606502359210),(995,292766964349526054),(996,6510215242),(997,6510272585),(998,1135044010932404326),(999,1139547611231748312),(1000,2744607),(1001,9187442420194495742038),(1002,9335137999662871871633),(1003,1139540462862344379),(1004,47833453682710),(1005,188030649032726),(1006,138550747488286),(1007,1134992872366907451),(1008,8929061886975671803965),(1009,292764765326139414),(1010,7563885732483294199948),(1011,8781492448984833335435),(1012,216198623187427350),(1013,1085498366040080551),(1014,1035930179346415643),(1015,842274297670213779),(1016,1085498366644265136),(1017,138554573168849),(1018,1441187618644942865),(1019,842261651407437968),(1020,1071986467646341150),(1021,103366642786347),(1022,2028448957264014187361744988487686),(1023,2028404386283927224983282201542662),(1024,1896143544348737592),(1025,1135043453391888414),(1026,292766964349526058),(1027,589329282504743856253971128342),(1028,175934544551992),(1029,133051108532248),(1030,23021304880204122664504039387504347270828679503959),(1031,1693419988129865753),(1032,13208332681418425950255),(1033,130857051578507),(1034,8892402629995381784720),(1035,130857051480203),(1036,11806461178466844139537),(1037,1139543212849643690),(1038,113650834099513976659910712),(1039,139104597450972),(1040,864757652734271518),(1041,1139532765609935048),(1042,136355885498585),(1043,5111711970866040685487522242003084),(1044,11843949209389470851128),(1045,999920077649698963),(1046,1103514963975757970),(1047,9335147008513138966702),(1048,131953878859803),(1049,108208195993492474487914566),(1050,8781695128561392156736),(1051,936836693155233932),(1052,1080959577744744497),(1053,1000285777286411089550051131417),(1054,133605092835482),(1055,999917328870465671),(1056,8191349782456284315798),(1057,132507124990160),(1058,93698650796001910482845718),(1059,16712106200),(1060,122059885076619),(1061,130853628944519),(1062,18438295717155610424459286),(1063,136355885326525),(1064,12953551008),(1065,1094477526070509718),(1066,136905573728361),(1067,1094477526070542490),(1068,139104395927756),(1069,999920078119674058),(1070,136905573990601),(1071,138554706690072),(1072,119311374540934),(1073,436899745752383536),(1074,1094496769738989718),(1075,139103120760986),(1076,1094498969164882074),(1077,999917328870744214),(1078,391858249638559769),(1079,131955825467451),(1080,391858249638559766),(1081,19261038684),(1082,67103131530935220597678102),(1083,122059885224090),(1084,851278746333962378),(1085,1288077324264357913),(1086,1094498968359362743),(1087,1085497268072161446),(1088,134156727935186),(1089,252231819058208790),(1090,1441220604597829661),(1091,238048629981240),(1092,544999330948808760),(1093,76473524293743486061379729),(1094,9187564047074940551344),(1095,9335174031207529119901),(1096,23019135056),(1097,436896997980028950),(1098,869298094524833945),(1099,1085498363892015185),(1100,931027632500577751654765961241),(1101,53331682910234),(1102,53328394534929),(1103,1288061931101593622),(1104,391851652568793113),(1105,139104194674893),(1106,130857051701387),(1107,869297544769020057),(1108,53331683262534),(1109,102815746965565),(1110,436899747228860438),(1111,193522435891229),(1112,1094477526070411403),(1113,23018594326),(1114,47834258989078),(1115,436893146400636950),(1116,391851654179446810),(1117,73451135836049853315932199),(1118,1085498367583994039),(1119,227056064061520),(1120,23623114825),(1121,106115221422225),(1122,1094496769738989703),(1123,23624130657),(1124,1139516820946133145),(1125,139104396001450),(1126,1288077325875011610),(1127,100617193570454),(1128,436899747228958742),(1129,1121527164602958040),(1130,1121529913851830488),(1131,1818799),(1132,8966189604093008986312),(1133,8781695141208057888968),(1134,6775072595343180205263154313560094),(1135,130857387704518),(1136,544755279881912061228758548633),(1137,1139547611231781084),(1138,15503081502),(1139,22416072774),(1140,1139547611231781064),(1141,139104396050513),(1142,122060556353741),(1143,9298276039463033012434),(1144,544999333566357584),(1145,8892402629995448893585),(1146,1121528814340243664),(1147,53332488618058),(1148,22416023622),(1149,56631359103056),(1150,114905878110295),(1151,121510599155912),(1152,842273746773524627),(1153,8818566106408933826770),(1154,999914579554689163),(1155,133603213631627),(1156,3579060207452397232153),(1157,11437373169657520209951),(1158,114905475268678),(1159,139104530301141),(1160,111606940434502),(1161,22416023632),(1162,869297544366366874),(1163,999914580024598730),(1164,851278747542053002),(1165,98416425255046),(1166,23624032353),(1167,14228742344),(1168,544999330948808729),(1169,101167352135815),(1170,116560246309013),(1171,16912220219),(1172,8781442908838840983698),(1173,12655605966224876904504),(1174,31738066351074601230237730),(1175,463918592455557142),(1176,8966117537701804040339),(1177,133605428494551),(1178,133056746307754),(1179,86749319959964239933218841),(1180,968358042658816138),(1181,1121529913046376658),(1182,122060555313227),(1183,343036531121466062362982664003794659450911),(1184,999917328870269063),(1185,103366643826845),(1186,9335169527061367455956),(1187,1139544312226873544),(1188,9335169527061367455961),(1189,1085498367919333575),(1190,1085498367919333552),(1191,8892402627796627103889),(1192,1071983720075436198),(1193,130857521504398),(1194,133606502359242),(1195,106114684551321),(1196,1139544311555875029),(1197,127005942538390),(1198,120960373448843),(1199,103366643654795),(1200,8781690634857973473415),(1201,13873572905823675138120),(1202,1067477921022230682),(1203,28790497360),(1204,307039356319737415769300418588),(1205,16175087821),(1206,1085473625417711761),(1207,62871706699349633019265160),(1208,8929224051753341321418),(1209,139104597450845),(1210,436899745752383544),(1211,194068164870200),(1212,1949911),(1213,14352192925980401221638),(1214,1094492920508293259),(1215,436899746758778906),(1216,1892574),(1217,122060556165259),(1218,100617260572822),(1219,534854176828931903333271257224),(1220,53331682910230),(1221,436896997979709465),(1222,19194404895),(1223,188030649032774),(1224,3579082717203458818077),(1225,139104395952316),(1226,1139543211641413819),(1227,8892402614601480544361),(1228,132506990731457),(1229,16912957536),(1230,1094477526137757862),(1231,1139543212379734217),(1232,1585335794821365789),(1233,14832697501),(1234,138554573168861),(1235,9298240007917235052746),(1236,183625354764368),(1237,136904768684215),(1238,9335119975917305544858),(1239,76473745654671269252628625),(1240,183625354764362),(1241,102266259726491),(1242,8781668103664690380955),(1243,8781695141208057913558),(1244,136903761952921),(1245,139104932995288),(1246,8929066404873044705419),(1247,136904701575321),(1248,16911917086),(1249,139104395853929),(1250,19194372127),(1251,1139540462862344349),(1252,102814740201606),(1253,1085498367650693201),(1254,1089974476467519658),(1255,119311374540951),(1256,1445687919401754646),(1257,1094477525197996179),(1258,133605830877331),(1259,1288059732078313497),(1260,9335169527061703000269),(1261,157236001497113),(1262,515041091276016255618669183112),(1263,326705636066649784126513519384186292019249),(1264,1040432681274515591),(1265,1094478076094898330),(1266,9335174031760506552529),(1267,252231819058208793),(1268,72846562326917117336223944),(1269,626472924403076050965243756749),(1270,5050872170602126458702038836650071),(1271,15503171614),(1272,1612413468148555814),(1273,9187451410349575798929),(1274,16241369118),(1275,30225285546889652440678410),(1276,846779544618811526),(1277,846779546028163211),(1278,233657696911407),(1279,563003284097728541),(1280,1360120625792147501),(1281,237501021913168),(1282,102816284008602),(1283,94018647244934),(1284,1121528814339891384),(1285,102266796220470),(1286,4464548965583463874585),(1287,123615100291544634567647238),(1288,1441220608355999797),(1289,117269494144196338226946082),(1290,122105197422654854925770786),(1291,139100771664029),(1292,8117513259411134734353),(1293,133605831155925),(1294,1071953480082661511),(1295,103366643802266),(1296,133606166700245),(1297,122060556288147),(1298,47833453682713),(1299,106113610752145),(1300,1094478076094660755),(1301,76472675500278829288685715),(1302,1094501717608415436),(1303,1094498966815457414),(1304,100617059246103),(1305,103366643761299),(1306,27649646684),(1307,100617327452256),(1308,1139532765609918618),(1309,1121523314298642585),(1310,238055474987055),(1311,114912589840528),(1312,1040449725516693654),(1313,6899906535768877908119),(1314,8966135548799832473746),(1315,133605831139506),(1316,2028404386888390116771249403281414),(1317,8966135551548611543186),(1318,1504258906900848657),(1319,1040432681274695830),(1320,64684099083895969310842941),(1321,8781668103664690380938),(1322,16040771670),(1323,1040449725651321031),(1324,19647258430258388293517350),(1325,463924093772234774),(1326,134706416558269),(1327,1017935575335125146),(1328,8781690634858845749391),(1329,599230082293228958457462407307),(1330,1035927976296177703),(1331,9335146998065966678170),(1332,9187564047074940698790),(1333,9187564047075276095689),(1334,391843957598208031),(1335,1504334232372830282),(1336,1540278906819895327),(1337,23018946630),(1338,56630687973450),(1339,1135039063466459306),(1340,8781496958631842013354),(1341,8781492448984833540251),(1342,1139547061408858300),(1343,824256600088977543),(1344,1135043461848514738),(1345,1085464278964977830),(1346,8781690634858845749382),(1347,1094505566838505638),(1348,1035945574924869696),(1349,1094505566905884838),(1350,130854300278954),(1351,1094505566838243399),(1352,8929070911221921038482),(1353,27716616266),(1354,139104396050608),(1355,73450730043779953600913542),(1356,968374537145409671),(1357,23623114769),(1358,127558852591782),(1359,1139547611231781052),(1360,1071980969685639343),(1361,999910180568653971),(1362,136902151110816),(1363,130873119879761644625322001),(1364,67103352950441142543122578),(1365,138555110080632),(1366,139104865853560),(1367,1089973376754573487),(1368,101167350997015),(1369,139104060244156),(1370,138552827920470),(1371,1135044011536875687),(1372,122060555919499),(1373,14295900304),(1374,1139516821147680944),(1375,1121528814205984944),(1376,1139532212565377168),(1377,914332989407846546),(1378,999920077649698973),(1379,1139547607875936432),(1380,1139543209829425336),(1381,16240828446),(1382,139104597450940),(1383,133606166700233),(1384,6936818041062713122950),(1385,1103503412861607992),(1386,15503966383),(1387,122056126210131),(1388,13624295558),(1389,7822288785896996495509),(1390,184171419263014),(1391,16980484126),(1392,132507124736170),(1393,112163810410637),(1394,12953264273),(1395,127005405601962),(1396,102265051635847),(1397,28790497372),(1398,1134986279256858705),(1399,702640713217220636),(1400,1612345848116207654),(1401,27381350499),(1402,1288060833200660511),(1403,1135033558256771143),(1404,23622975518),(1405,101167351849095),(1406,8781442908837834277003),(1407,1288130660778958879),(1408,91283197404676953634848785),(1409,1071986468854382766),(1410,1071960077957988527),(1411,9039904513996642492566),(1412,194070715228240),(1413,130302598029450),(1414,8228225254555254980759),(1415,846779546229465235),(1416,968375087236792473),(1417,8892402627797902033067),(1418,53332488216598),(1419,1094477526137757873),(1420,106115490054319),(1421,136902151209135),(1422,103366643810479),(1423,999920077112828061),(1424,102816283967627),(1425,680079281887772703),(1426,1121530461325557913),(1427,842270998262898835),(1428,842274297670353043),(1429,1094477526137757831),(1430,102814740267142),(1431,8781474434036232470663),(1432,1017916331868340363),(1433,1040432681274720431),(1434,8781690634858845888646),(1435,1022438075786420378),(1436,12323073616215680933918),(1437,1135044011537268920),(1438,1135044011537260737),(1439,2398346976349431128102),(1440,100617059246230),(1441,76473450493253091390259344),(1442,1139547611231748280),(1443,963870386016215063),(1444,963872585039691799),(1445,9150620988537844391975),(1446,1085495069049110694),(1447,133605092442262),(1448,1441218405574606903),(1449,11806780977473848311855),(1450,11437373169657520111647),(1451,96723363592974675926261820),(1452,1441187618913443865),(1453,138554573168781),(1454,9335115454171306532920),(1455,14966063190),(1456,2398328957001978265617),(1457,122601989398551),(1458,9335115475067665465499),(1459,1099011913835569335),(1460,1139543210836107409),(1461,122408351372412926619615298),(1462,1441218405574606873),(1463,123315045737123898500644930),(1464,837770698042949747),(1465,73147908243494456064647314),(1466,8781690634856228503694),(1467,3579082717203525918737),(1468,1071953480082636939),(1469,7895909093815544946774),(1470,117570471193471488694116358),(1471,1121530463808970936),(1472,9298249016214524870826),(1473,136905507004591),(1474,106114617417881),(1475,16175055023),(1476,139104396042416),(1477,117659623874646),(1478,9335174031207529119897),(1479,1693488165703065656),(1480,6715317470896962609180),(1481,27716214810),(1482,21542199322),(1483,4612231005113952993336),(1484,27649646609),(1485,1860019085119840278),(1486,9335174031210750664882),(1487,2250768520160596975638),(1488,2398346975798534291481),(1489,16980582430),(1490,1139547611097522352),(1491,133055269781590),(1492,1121528812058116249),(1493,1139547611097571481),(1494,157234122448925),(1495,9335151500565276999836),(1496,139104395952245),(1497,1139547611231649980),(1498,139104395665584),(1499,9187564047075007463473),(1500,13724936101522781741108),(1501,1139547611231740086),(1502,1139544312562188433),(1503,1139547611231625369),(1504,788210208870621318),(1505,139104396050625),(1506,436896996301987857),(1507,139104395591761),(1508,28991823889),(1509,5030513007204697240109697426907153),(1510,21542739985),(1511,7083986621301373984785),(1512,9335115473417257050290),(1513,120960373596314),(1514,1121528814205919377),(1515,9335174030110366048401),(1516,1585405616964206689),(1518,136904835514422),(1519,9298023807094353002650),(1520,343044174283866260905994667777462110789679),(1521,176477455179807),(1522,11289970354952994185234),(1523,623996740285039763058804392023),(1524,238050106335263),(1525,2398346971400487747601),(1527,4612122915423689891869),(1528,76169411005186843072979008),(1529,130881162227832766645657629),(1530,11419330872861255675187733209323914194412005220381),(1532,37783396411919996394332191),(1533,211692274780987414),(1534,76169411027719688576778336),(1535,770141377353998358),(1536,56524071293059637711331359),(1537,76169411027704845035520134),(1539,136355683213432),(1540,8965959894120512315538),(1541,9298023807092876591243),(1542,100615582793866),(1545,819734303528853558),(1546,188022327369750),(1548,292766964282376209),(1549,188591534528256620706513475447724432661495952678854687),(1551,8117261000106970841158),(1552,851216066855387153),(1553,436896997979906079),(1554,8597160120635142447257),(1556,131951059804241),(1557,9298023807094353117340),(1558,103679292556995511779219723847342538329928913448217281816429076511),(1559,9187550506585954893873),(1560,13208332681419566800943),(1561,1121528814339817648),(1562,6957799543822971230021574258989398299083489880561729545213986495474884639),(1563,136903694819512),(1564,1121512869139513497),(1565,702630267856855070),(1566,842274297670230169),(1567,824242854582960266),(1568,55011880825188303323258908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569657,get4 s2569657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeea5bbc27316ed 0x13641f78bdb885e 0xa3408984d704da 0x2fb650b83ef87aa) (w 0x2fde34d874f0cb1 0x1a5c46682330e4d 0x233432a4c058caa 0x8cc14f85530e16)) (q (w 0x121c26b82730d2e 0x301607e83a5180a 0x8cc607ca6d0ca9 0x1d0c39581b69823) (w 0x79c6088696982f 0x1d3c32a4c1184da 0xa7c2a9870b183b 0x9cc34b8c278466))) (q (q (w 0x304637e8c051822 0x104244bc89707c9 0x129c1f2840d0652 0x15542ac871f0b36) (w 0x310e26e8233053e 0x2d2a622c4471821 0x79c3d5821b0f1a 0x311e34d8bd109b2)) (q (w 0xca420b89a90ded 0x1ddc0e4846508c6 0x13bc3bf8c4704e6 0x2fdc061850b0a1a) (w 0x2fde26e869b0cb2 0x8cc5ae82731885 0xf94584869496bb 0x11942318329082e)))) (q (q (q (w 0x2fdc5ae81e11613 0x5a426e8c451822 0x11b420785c2988f 0xcac28c85b512c6) (w 0xf941f08355058e 0x1e642c98a7106ee 0x1f2c285870b0e3e 0x1b0434580c30e9e)) (q (w 0x311c35c86b30c92 0x111c5e84519897e 0x154c14f8273188f 0x1d3c0f3870b0dc6) (w 0x1a4428780c31106 0x56428c864f0d6e 0x137409489ed17da 0x13644168bda8a33))) (q (q (w 0xa3408984d71766 0x324f6ca1707aa 0x9bc2c08c49834e 0x12c421186729897) (w 0x31364dc8673896a 0x30e2627c2490896 0x13541e883690492 0xbfc21e4c3989b2)) (q (w 0x994491800c98a3 0x13746284c53822e 0x98c2c0800d18ab 0x1fbc32a8c531802) (w 0x313c61c8bd50492 0x3261cc16917ab 0x30e40ac4c4f8f66 0x146412487ef13da))))) (q (q (q (q (w 0x30e626e812906e2 0x312a62bcbab08c5 0x296a625c7ef187a 0x5dc03f86530652) (w 0x3402180490306 0x9c405780e71802 0x7cc4ce8b2b044a 0x2b6422040438fde)) (q (w 0x89c2c0817707da 0x296e13187ef09ba 0xdd4163846d0de9 0x1bf262cc4a106ee) (w 0x316e1f68c591036 0x1bec37e85210941 0x6542068c5b082e 0x142c0e4871f0f32))) (q (q (w 0x315262dc1490eee 0x88462d800d15be 0x296c05780e70196 0x1374094827304c6) (w 0x312413840e78fde 0x314c02180e71246 0x10e3f781691896 0x3462a84470d79)) (q (w 0x314c600858104c6 0x5a402186491896 0x4a461c8bed02b2 0x10e28c87ef09ba) (w 0x98c371844718a9 0x1604600800d01cf 0x10c3278c4b18a6 0x4a428c81690fde)))) (q (q (q (w 0x10e28c824509ba 0x249223cc4790881 0x17143dd436d86da 0x6e228cc1691852) (w 0x13d428887f515ea 0xf923ddc1cf0ab6 0xcbc3dd8af58b3e 0x1a3c32685f71873)) (q (w 0x5a402183dd0d6a 0x1b62624c04316be 0xe40cf4c5d896e 0x14440b381bb028e) (w 0x167c3e9852309ea 0x8b40e481cb1426 0x1b4c39b89ff07c2 0x94436e83c90cca))) (q (q (w 0x1ad4347864d0c62 0x2d7c3e9c25307ba 0x5a40218c49029a 0x31862b18a1498bf) (w 0x2dbc60c803d09d5 0xc8c46083e3098a 0x15ec2cf80bb017e 0x1ea43dd832f16c2)) (q (w 0x1a3c36e864d0bee 0x1b4c33286d10d6a 0x18c2631c3dd0d8a 0x1ad436e87a90e6e) (w 0x5345af83dd18cb 0x5a40218c5f18c6 0xcbc3dd8a0298bf 0x280e0d682868f77)))))) (q (q (q (q (q (w 0x280a02ec28d00b9 0x1fd415081b70472 0x1ad2501c55b09ea 0x141c2a94c6387ba) (w 0x319e5eb86d68a0f 0x141c1514c6987ba 0x176e26e85da8a0f 0x1b5c0f08c6b888e)) (q (w 0xf1c1e1856898db 0x3fc638c3e118df 0x5240a388c1017e 0x154c2ac870b0b36) (w 0x18c46368273053e 0x1ad434787a90c9a 0x1b1436986650da2 0x53463483dd18db))) (q (q (w 0x31260218c5f1892 0x19345e4caa71791 0x317e2fb86b50da2 0x28f62cf8a3d044d) (w 0x10c0b48c5f1891 0x1cee39d885298bf 0x8ac3f78c091801 0x1b640f9877b110a)) (q (w 0x5a436e83c9096e 0x6d42cf83e0910b 0x218c13985070456 0x1b5c0e48c6a9813) (w 0x1cc17f805298d3 0x300413180c500ee 0x16043f7800d022e 0x1b5c6348077848a)))) (q (q (q (w 0x5a43268c090392 0x164c4608c6e98d3 0x47c0a3870b09da 0x31ba639c27d0502) (w 0x234080801309d6 0x166c0a381b91182 0x154c2ac870b0e56 0x31ce63982a10eee)) (q (w 0x158c38585931181 0x9f408f8a15028e 0x264a08fc3c3078e 0x31cc0e486d700ee) (w 0x19344428c69077e 0x1ad462f814d0c62 0x1b1436986650da2 0x10e02181691892))) (q (q (w 0x89a03bc1cf1405 0x137412281e10fd6 0x10e1ee80428fd7 0x9e4501c0c317d5) (w 0x317e11584b49893 0x1a442fc8c490d49 0xb140e84c498dd2 0x17c435880c3065e)) (q (w 0x1a2433086a10d4e 0x2c0412b8bea83a3 0x143425c852f0c0a 0x1a72580c0c30e9e) (w 0x7445808c698972 0x132c0e8c4fb1892 0x2f165e285f09603 0x2faa624c6890d4a))))) (q (q (q (q (w 0x17f263ac1cf0d46 0x31d430085831776 0x12ec2d6852f0efe 0x30c3a7850b0a1a) (w 0x207c34b4c7789ba 0x31dc25d8699091e 0x56463ccc4907aa 0x2c045d18b0109f6)) (q (w 0x26a2580c04302d2 0x2c5256ec16715ba 0x2fbc3154c7b8792 0x2fbe34486470d62) (w 0x1f3437c841511b1 0x14bc3bf86ff0b06 0x14340e487030b5a 0x1ddc25c84bb0a16))) (q (q (w 0x105626e80c30e9e 0x2fbc63487df1382 0x31c62768c7097df 0xa0435386a10cc2) (w 0x164c06182c504fa 0x31c263ec74f0e16 0x1ddc14f81cb045a 0x1c2c2a9859318fa)) (q (w 0x18ac061874f058a 0x191c33086a10d4e 0x9542824c7d8d12 0x13742c1425584ae) (w 0x14bc28585ad18ff 0x32063a7850d0efe 0x3143d883311371 0x321637986f51907)))) (q (q (q (w 0x32145dd8ba50df5 0x7241158c81174b 0x154c12a8777053e 0x30c3a784bb0e16) (w 0xca44d44c819746 0x12ec5d280c5190b 0xa7c0e4822b0d2e 0x1dfc2a982a1174b)) (q (w 0x40c0a3850d0e16 0x3204322862904ee 0x5340b48bef18fa 0x320413b8414990f) (w 0x1a4432786a50c66 0x2c040a68169190e 0x2d4220ac04309f6 0x154c63a860304aa))) (q (q (w 0x1d3c286870b0a5e 0x96460c4b018186 0x1a442f7889d04be 0x13ec624cc491602) (w 0x193c5e6881898eb 0x19145e6c6590bd2 0x1054021816918ea 0x29c4049844498eb)) (q (w 0x72c38f8799094a 0x1d3c3f18a6d0a16 0x111606186af0466 0x1c2c382855316ad) (w 0x11143ef874f0972 0x2ab44458700990f 0xa7c1198c898dfa 0x1c2c3bb85530392))))))) (q (q (q (q (q (q (w 0x321c3a784bb04aa 0x321e06184dd088a 0x8e40e584ed18dd 0x164c14f82a107c2) (w 0x1f2c0a3870b0aa6 0x1a6c31482770206 0x197c34686910d12 0x321e27d8c870d26)) (q (w 0x309c2cd897307c1 0x222432d8559090e 0x9dc1198737053e 0x196432786450c8e) (w 0x31d40a68c870c46 0x10c27d8169082a 0x2eec2c186ba882b 0x17cc5e7868a92e7))) (q (q (w 0x10c20a86b709f6 0x1b0c4b986be9777 0x16b426e84b90976 0x14343bf852f0a16) (w 0x19243458103119a 0x258c5d886bc92e7 0xf0c2b185b7058e 0xf8418282db077e)) (q (w 0x1b045f888b9116e 0x30c35986b912e6 0x1c2c2c9850b0e3e 0x1a2c3168103119a) (w 0x1a7c5dd814d0c92 0x13ec0b484150d6e 0x107c35542db8086 0x28f41f24415896a)))) (q (q (q (w 0x6242ee497381d2 0x9244b98414947b 0x17c416d832f039e 0x67a4b9c04302d2) (w 0x51c01c85258a4a 0x59427a85110376 0x30405e81cb0b3e 0x2c544ff83e1044e)) (q (w 0x9241e4841501d2 0x10560b486a10cc2 0x28f625a87b11479 0xf941f0832d18dd) (w 0x2eee279859b0baa 0xa8c13e82810a91 0x2bc25e7c5590542 0x104c2ee86a902ca))) (q (q (w 0x92425a87b1081a 0x11fc4f886a895e3 0x2d1415c8b7f081a 0x104c1f642b9891e) (w 0x65c15c8a951036 0xe6411381650376 0x7243558af101d2 0x2eec29885b1179e)) (q (w 0x36c26e84150d62 0x1984124849d041e 0x53431586a70d42 0x13ec4b981690c8e) (w 0x12d2074c2db0086 0x105612482b9883e 0x18144b9c2591139 0x924173827913e3))))) (q (q (q (q (w 0x2dfe25c860495e3 0xb9a578caf1039e 0xca41e24bf18fbe 0x2362613c4dd1352) (w 0x309c37c87cd1476 0x40c0a3850d0efe 0x12ec31f86ff0e06 0x5345f881c90972)) (q (w 0x5a412484dd15e2 0x2ecc4b9860095e3 0x25ce17384bb04e6 0x10541cc841f1685) (w 0xf544b981c91072 0x5a412484dd02b2 0x13ec16d80e915e2 0x2e343f044158086))) (q (q (w 0x92417384bb04e6 0x111c1cc88e892e7 0x30945a248e98f62 0x2e3612486fb0f62) (w 0xca41df89eb1649 0x1ec424783e507c2 0x1bd2592c24909ba 0x31455f83291352)) (q (w 0x1dfc2c98b25088e 0x18ea592c50d0e16 0x2c940a3810311d2 0x25cc0e484bb171a) (w 0x5a45788415029a 0xb6c124804309f6 0x2e8c4e0441581d2 0x1b92074c0e9082a)))) (q (q (q (w 0xb9c25d8273111e 0x10562fc8159039e 0x1b8c25d8c830dc9 0x18cc13b82e70392) (w 0x12e43748415029a 0x1a9416d824902d2 0x3a4327804301d2 0x10560bb85dc81d3)) (q (w 0x20142a9825f1725 0x8ac558488f8542 0x14443fa81b90292 0xf942cf855b09ea) (w 0x18ac0a685f1065e 0xf245fa48e993fe 0x73c2f8814d0c56 0x1a9c350866111d2))) (q (q (w 0xf9403b859e91d3 0x17c40ac832f0236 0x2c5203bc6a70cc2 0x13b41138c6f015e) (w 0x9f4140822b02ca 0xa0615082a30372 0x119c163857311cd 0x16d4206840f0b26)) (q (w 0x47c28984a707c2 0x1f2c26e827d0536 0x72c0e48bbb0ba2 0xf845f9859e823f) (w 0x28542768c6f081f 0x1aac08f829f0472 0x156429882810396 0x1dc0a6862b1776)))))) (q (q (q (q (q (w 0x1a8435387cb11d2 0x1de27d86af0cc2 0x1a8e286852f0d45 0x1a8e3518259028d) (w 0xca4478488f911e 0x2a540628487081a 0x12e430283d5103e 0x7240e788390c06)) (q (w 0x3a403b8159111e 0x566021816905b6 0x9640a385a31529 0x9dc14d863d0c72) (w 0x222a2d1c1c90fbe 0x243c48f488b888e 0x1c04556843d129a 0x98438284bb032e))) (q (q (w 0xa7c1f482010972 0x1424385854d0aa6 0x18f437e8103028e 0x8e4638420189ba) (w 0x1564385829f0b26 0x1f2c0818bbb028e 0x1b3c378866f0c7e 0x239e062863887d3)) (q (w 0x15f42b182b10121 0x1282474ca13142a 0x9824b9c3f507e2 0x23a40ae815f0206) (w 0x1f2c47383c312e6 0xf9411c8329060a 0x154c2c9829f07c2 0x1c2c2a6871f0f32)))) (q (q (q (w 0x9860e485090a16 0x284c1f2823912ed 0x18944738b7d0652 0x304081862f0c6a) (w 0xfa41308149028e 0x168c10084b90976 0x53444781c90396 0x5a406d807702b2)) (q (w 0xb6c107804309f6 0x1d9c0db407781d2 0x1ba444586e482b3 0x1b8c2fc84b90976) (w 0x1a9444781c9039e 0x10c0b484dd00ee 0x15cc22388dc80ef 0x167c2c9865509ea))) (q (q (w 0x17a44e0832f07ca 0x10c03b864709ba 0x170c19489c28403 0x166c46083e50caa) (w 0x15641e383c30e3e 0x218c32d84bb0aaa 0x194413b84b90542 0x53431186590c96)) (q (w 0x3a403b86470402 0x2ef432b40e98086 0x195425c865b0976 0x3a40e481cf0bd2) (w 0x1dc02181690c8e 0x1ec203bc0770c9e 0x1b0c35f80e9977e 0xb6c12484b90976))))) (q (q (q (q (w 0x80602180770d3e 0xc940b28a8f0d75 0x13d42b981bb149a 0x12ec2cf85930d7e) (w 0xcbc44e83e504be 0x270c35e426189ba 0xf0c19485c305b7 0x164c1f083e5078e)) (q (w 0x142c38586c30e3e 0x40c0a384b90976 0x9842f9814d0c5a 0x5a410086c10f96) (w 0x1adc35986b909f6 0x192402180770d3e 0x253451f404380ee 0x1374223843d018a))) (q (q (w 0x594115822680ef 0x154c100c1b90546 0x986286870b0a5e 0x12d2021c3dd0085) (w 0x1a4c2a443e98826 0x15360e782e68a93 0xa1a312c1970375 0x13145cb462f9402)) (q (w 0x3c41b389248c6b 0x30c34e465181f2 0x1714001c7770006 0xa3b3c16909ba) (w 0x1d9c20f857f0392 0x1a72001c11309ba 0x79c0cb85051836 0xc139826d04de)))) (q (q (q (w 0xe089816909ba 0x1d9e2fb8c390d1d 0x180a001c1690006 0x29b246ec69b1406) (w 0x2fe430248e78466 0x1eea474cbcb0bde 0x180c38288dd098a 0x1b62474c8e90d36)) (q (w 0x12dc36b81b11176 0x6c636e87bb098a 0x23a42fb868f0f52 0x172001c1690006) (w 0x1760898bed07aa 0x23a42fb81b10d1d 0x174001822b04a2 0x107c379400382d2))) (q (q (w 0x5940b381950836 0x17442281ba80bb 0x14bc2a987490392 0x142c286870b09de) (w 0x30ba0d8c0c30e9e 0xa0c2a4484589ba 0x65c2838805040e 0x422474c65f04de)) (q (w 0x154c38581470072 0x23a24e1c0bd124b 0x23a634e849d108a 0x1ddc15080c11385) (w 0x9cc42289c3900a 0x6c432f868d11d2 0x46c12980db0062 0xb7416548458226)))))))) (q (q (q (q (q (q (q (w 0xec3c18327065a 0x52404681090426 0x13cc2bc8161028e 0x169c2b585b90b5a) (w 0x6dc2eb852d0a62 0x84e1298507100a 0x13740e48c330dad 0x65c23582128597)) (q (w 0x5a4136826f03fa 0x2492109c00f0012 0x20143bb82a10176 0x94c007821304e6) (w 0x29c006421382d2 0x1384078803505bb 0x13942798149015e 0x20140db82830a62))) (q (q (w 0x9bc2838197045a 0x138633286d30d8a 0xa8405d80bf1249 0x138413988050eee) (w 0x1b7401882cb0426 0x1b1436986650d1e 0x46c0b48253108a 0x2ee128849d0226)) (q (w 0xf544f680a71455 0x84443940bb8176 0x1c1411689c30423 0xb1436686ef0cda) (w 0x1d3c4738a6d0a0a 0x2bac29842138186 0xb2e4e181b7098a 0x1314270c4c30b95)))) (q (q (q (w 0xec4d8456b8536 0x5240b6808d0212 0x14442b981bb028e 0xf842cf859309ea) (w 0x28545098b6b0a3e 0x8e4245888882db 0xb2c2b5816d0a3f 0x1a3434e869b0f96)) (q (w 0x65c10986930cbe 0x94c136826f03ce 0x2fb4089811b02d2 0x8443824213801e) (w 0x8cc11686ef0cda 0x1e642a98c15053e 0xb143bb850b0e16 0x1d12108c0c30e9e))) (q (q (w 0xf840cf859f0072 0x284c0b68b6b0a46 0x147c0b6c1cb142a 0x1a7434d89c30f96) (w 0x844349865f0d1a 0x94c007821304e6 0x84e5f6811b02d2 0x1d240f3829b14d9)) (q (w 0x9cc297855304da 0x1d3c108850d0e16 0x9b44af875e8597 0x2dac0608b148b73) (w 0x147c0b6ca1502da 0x1a642dc82731386 0x1a7434d87cb096e 0xb2c349865f0d1a))))) (q (q (q (q (w 0x46c0b482530426 0x84e05d8bed0226 0x3e405487f10735 0x220c36b80af01e2) (w 0x9b428381e70392 0x18d41f042cb89ba 0x9cc14f85590b36 0x1ea436e80310596)) (q (w 0x5a4109868f0db6 0xc05d8bed0226 0x268c47042cb8086 0x1b5c23383330662) (w 0x1b5a366c11309ba 0x42401c81bb1176 0x51c0a4808d017e 0x12dc385872b0db2))) (q (q (w 0x1b34139829f0aa6 0x1b14332868f0dba 0x8ac10981910316 0xc05d8bed0596) (w 0x46c0b482530086 0x17ac4bd800c8007 0x2a6c04680c10bea 0x151c27981470292)) (q (w 0x167c103823d0a62 0x6d42838805036e 0x257c00640bb841e 0x9243f785810427) (w 0xb2e20f8bb6847b 0x17d42f585ff1386 0x137411e82730a9a 0x5a4124811b04a6)))) (q (q (q (w 0x8f45e485f6847b 0x2dcc1dd423d82d2 0x12c17589a3104e 0x3402b807b010a) (w 0x27b413982e70392 0x160460081f30fde 0x1ee01882490226 0x4f403e82eb1345)) (q (w 0x9bc00680570092 0x8f42c0803100f6 0x44c0b482490fde 0x7240e7874a80f7) (w 0x13141f0423d89ba 0x8f40da82e70b3e 0x5a426e8245101a 0x175c5b741b597da))) (q (q (w 0x91446083e30a9a 0x1b741978aa70b3e 0x1b1436986650bee 0x1ec5f68169036a) (w 0x1bea0dac0430006 0x156c508423d896e 0x19ac36586ed02da 0xca41f284b70b3e)) (q (w 0x1f2c0068057010a 0x151e0e4811b180e 0x268c16080a9104d 0x15c04283310666) (w 0x7242a3800d0dfe 0x7cc109827305ce 0x9142c087ef1802 0x83c0b482530062)))))) (q (q (q (q (q (w 0x3172109cbed0226 0x1b741228c0103e6 0x1ec5f681b50426 0x5a402181130006) (w 0x15243dd85e68007 0x5740d68285098a 0x141c0db82a1040e 0x179c1e4887280f7)) (q (w 0xa84139807a835b 0x14bc24e81ad039e 0x1ee38585530a1a 0x2f3a0d6caed0e61) (w 0xf240e783e30b36 0x197c31485ef1826 0x127403d874f0d26 0x1bc09183e280f7))) (q (q (w 0x166c31485ef1826 0x2014298850509f2 0x17140db4123836e 0x7f41358447032e) (w 0x6d60b48bb309b2 0x84e0e480771071 0x6d413982670542 0x1c2c0d6852f0aa6)) (q (w 0xe9408a81470a1a 0xbc45a141ad81fa 0x181420f81b1096a 0x7240e788390bde) (w 0x65c09141b589ba 0x48e136826f03ce 0x1a4c3468bbb0c51 0x1ddc2ac815d0186)))) (q (q (q (w 0x48c13982a1100a 0x36c03d81ad036a 0x5a43b3825102d2 0xc04616407b8006) (w 0x30aa0d6c4dd097e 0x320dac26704ca 0xebc26e869d186a 0x1ee2180c115022e)) (q (w 0xc045d984d903fa 0x6b40188115074a 0x111c49a41ad822e 0xdc09243018c72) (w 0x13b40f684e918de 0x2f5c37586fb02c6 0xb1410d815d001e 0x1740dd8bd70d92))) (q (q (w 0x2f5c34b80c3045a 0x72c3b88301001a 0xa5c150829f0392 0x6b4139826504ce) (w 0x13bc29785530062 0x142c286870b0a06 0xec408a81470a12 0x5a407e83af022e)) (q (w 0x23a201bc07b0006 0x36c25f80310362 0x2a5202ec4bf052e 0x6c434b8bdd03c2) (w 0xdc02e893f0062 0x94403d800302d2 0xdc63387d2806f 0xde001816900f6))))) (q (q (q (q (w 0x237202ecc4509b1 0x9cc02e407b96a2 0x163c2a983a500f6 0x3f40a3870b0b26) (w 0x22742f7405d82d2 0x1c1202ec0fd00ba 0x2f84108863d050a 0x2d745fb412589ba)) (q (w 0x5a40928c451822 0x31140e48464824b 0x2f846028c730652 0x18a434d83e107ca) (w 0x494349865f0d1a 0x51c385859300ba 0xc0b484dd01fa 0x47c301405d806e))) (q (q (w 0x73c41c85eb0bf6 0x30543a4807b0a2a 0x1e6429785530b26 0x1d3c285850d0e16) (w 0x2dda03dc1690186 0x17bc0e7812318e6 0x1a4c32f868d0c52 0x2c2203dc16900f6)) (q (w 0x31143a48c110392 0x2eec5f085590a62 0x197c34686290d36 0x17403d81250d26) (w 0xdc001816909ba 0x73c63987ba80bb 0x31943188c6d0bee 0x1b1436986650d1e)))) (q (q (q (w 0xc0b4803700ba 0x89c00c8650806f 0x302a02ec0cb1246 0x315a03dc00d165a) (w 0x48e0e48839083e 0x5a406d84dd0176 0x65c12487ef093a 0x48c17340bb84de)) (q (w 0x2cb403d80bb04e6 0x1743f7816909ba 0x10c00180370492 0x2ee3f78b2c80f7) (w 0x17405d87ef1805 0x10c03d8bd50492 0x1ee01b800302d2 0x300a05dc2451879))) (q (q (w 0x2ec02187ef00ba 0x131a091c003006e 0x13740918bdf03e6 0xc01b807b0176) (w 0x1743f789f88247 0x98c10982e6824b 0x5a4600812504e6 0x8840188c5a824b)) (q (w 0x9cc1318a5b015e 0x30040f981251896 0x1562092c16909ba 0x91409241639776) (w 0x10c03d80bb0246 0x1b7203dc0370006 0x4740a3412398ba 0x13e427983e300de))))))) (q (q (q (q (q (q (w 0xcbc5538bcf0b3e 0x17da037c20f039e 0x7cc091806f18ce 0x17400681171802) (w 0x36c24e82490fde 0x1be31886650da6 0x3ea08ecc731811 0x111c269894906da)) (q (w 0x31401883330f56 0x72405d8c0103e6 0x4740e785f70dae 0x1b4c332863100de) (w 0x18c444282450d8a 0x10c001803700f6 0x12e4355400382d2 0x131435840378dfe))) (q (q (w 0x6dc15083e104ae 0x1ac01480850392 0x1e9a037c169106e 0x26e407a80fb002e) (w 0x10f203dc05b0256 0x10c26e806f0fe6 0x143429783b103a2 0x51c38585930aa6)) (q (w 0xc0d4816901fa 0x107425a406f8222 0xc7205dc9b90582 0x50405480bb0892) (w 0xcc45d4411d8526 0xec403d806f023a 0x5a400181d1074a 0x4f2037c2510086)))) (q (q (q (w 0x2a41f9407b8526 0x26e414984b50276 0xda08ec07b00b6 0x4741e983cf0176) (w 0x10c0e8806f04a2 0x10f2037c00302d2 0x94462640bb89ba 0xec40d480bb0896)) (q (w 0x63c04240bb8222 0x1ec45ce845d01da 0xd445e9411d968a 0xafc02d87e5023a) (w 0x4761ea81f9189a 0xc402d89b901f5 0xf5408e80a70272 0x1bc63c80bb04a2))) (q (q (w 0xc27d81690086 0x2ee1248ba880df 0x210a08ec09f0eb1 0xda409d412589ba) (w 0x12c421182c10152 0x9244dc8293096a 0x5061248c4c8257 0x89c0ff81891689)) (q (w 0x16409c80e5044a 0x92451e8581001a 0x61c07841ad87b2 0x6b405380c7044e) (w 0x146412b86aa835b 0x7b65bf85f08363 0x6c426289f10d61 0x5a405d85c505ce))))) (q (q (q (q (w 0x43400640bb8492 0x9cc16e813a8363 0xc5409285c505ce 0xf4c03d80590636) (w 0x16043c281690176 0xf4c03d40bb8492 0x1e1405d812b00b6 0x9240d6407b8b02)) (q (w 0x1ec0a085810f0a 0x1be001804300de 0x13ec0b48bef03a1 0x17bc081889c80f7) (w 0x2f3a05dcc770c52 0x13cc3bf8553174a 0x40c0a3850d0e16 0x1a4c32f862904ee))) (q (q (w 0x1ec63e80bb1902 0xc27d816901b6 0x1ab203dc06f093a 0xb2c35540bb896e) (w 0x1ac4315828505ce 0x496124816909ba 0x72425c8c330dfd 0x5a426e812517e2)) (q (w 0xa4426c41258492 0x4ae0a083d1089a 0xefc5d741418d56 0x123c385859307c2) (w 0x4ac41886fb028e 0x1ec09281410976 0x1a22037c00300de 0x9545ab407b888a)))) (q (q (q (w 0x1c2c25c85530e0a 0x5a403d8c690e9e 0x27443c9412589f6 0x30c12a87768257) (w 0x6b626e8c888283 0x8cc5cf812b053d 0x5040e484bb035a 0x1ffa095cb010186)) (q (w 0x201411c80c1017a 0x121c13988890eee 0x1a5c223881f09b2 0x1a6c346865f0d26) (w 0x12ec44586988283 0x7240e786970bde 0x1ec1ea812b0282 0x49427d816909ba))) (q (q (w 0x1ec6438c4880f7 0xa8a03dc4fb02d2 0x271410041259052 0x167c2ad84f50a22) (w 0x27fc4e184c507c2 0x28541e4840e8257 0x4ac2b5851f02da 0x18ba095c7cb041e)) (q (w 0x5062ad84f50502 0x12840b6c40d0821 0x135c2f886ab090e 0xf941df8329065e) (w 0x5042cf85d307c2 0x137413981250472 0x1ac435386a10cc2 0x270c0b182a08283)))))) (q (q (q (q (q (w 0x1a9c09587cb0282 0x1faa0a0c6610d42 0x174c1948511138a 0xa1c10584a50e5e) (w 0x1a84330811f0536 0x17c435581cb0d4e 0x1904274411f839e 0x2bc06080bd044e)) (q (w 0x13d428881470292 0x10341ab84a082c7 0xca419584670ac6 0x167c2e983e107ca) (w 0x8ac11c8a1502c6 0x7460e487cb09ba 0x1c7c2cd8897094d 0x74414f85550ab2))) (q (q (w 0x724355811f03a3 0x1a9c357812b0282 0x47e26e86610d42 0x5a4351824505cd) (w 0x1c1425d81ac8257 0x73c30181c90972 0x5a408f812b02d2 0x50644781688257)) (q (w 0x6b6195835712d1 0x164c2528bb907c1 0x51c285870b0e3e 0x145c2e084bb04b2) (w 0x51a108c66f0de2 0x135c12c84870e4e 0x9e414d821107aa 0x72c13985a304ea)))) (q (q (q (w 0x1b3c0e886fe8423 0x72426e866f0de2 0xdcc163896283a3 0x31bc1e5835506ae) (w 0x174c1f283e10656 0x58c2da858b0b3e 0x285428984ed0ac2 0x1f2c0e5822b0472)) (q (w 0xf940d683e082c7 0x22242ac859b1776 0x58e3e58163053e 0x17ac334888b0cd5) (w 0x2f1c45441ad89ba 0x84e15882b30d92 0xfc43758bc711e1 0x6b4109816307ea))) (q (q (w 0x84425d84b903a2 0x4ac0a081c9039e 0x13ec037807b023e 0x1f52001c1690006) (w 0x97c0a3406f89ba 0xa03dc261100a 0x9144ad400387ba 0x10142168abe823f)) (q (w 0x5940b386e10826 0x13bc0e4821b0dc6 0x141428586e70eee 0x1374061874f11ce) (w 0x2fb2095c19703ce 0x28dc0f886e913da 0x9b4137812b0d22 0x4ae08986d102d2))))) (q (q (q (q (w 0xa7c37085d90a1d 0x1dfc2a986e30b06 0x17e40e485ad0a5e 0x1ddc285850d0e16) (w 0x1a44061874f17d6 0x914600414189ba 0x12dc3728141146e 0x44c09582730f0e)) (q (w 0x5a400182530da2 0x65c5d98a908257 0x1d240db83a5022a 0x1b8c5d585da82c7) (w 0x1b8a0b1c1630392 0x1b9c47381e7188e 0x1434297816902c6 0x1a443a7870b0aa6))) (q (q (w 0x153c5a941638006 0x2f9c37484b7050a 0x1d3c385855302c6 0xc31981690d22) (w 0x17602e8c4e82c7 0x10c0b182450fde 0x6b625b854e82c7 0x143c0d68bd70dd1)) (q (w 0x17e42a986e3053e 0x30c3a78beb0e16 0x2ff20d6c2730d22 0x39c60041b5836a) (w 0x16043f7800d18a6 0x58c0d681b5048a 0x1b440b4812b0c66 0x14fc10d40e78006)))) (q (q (q (w 0x1b9412a81408257 0x251a0a0c6910976 0x58e0378447129a 0xf5426c84470dc5) (w 0x1ba413982770c66 0x2c8c03d41ad8972 0x1b8c0b185f880f7 0x58e26e81c9039e)) (q (w 0x1ba40b181ad00f5 0x1ee25d86e50972 0x58e26e83eb1669 0x39c352807b0281) (w 0xf7400181690da2 0x1ee01880f08007 0x78420f82510afd 0x5b41ff40e789ba))) (q (q (w 0x14b42f486550b5a 0x2b740dc8329065e 0x27bc3298167058e 0x137432686450cb6) (w 0x29820a0c0030c86 0x8cc092416d89ba 0xc6403e41258cb2 0x19145d18124835b)) (q (w 0x3032092c1410006 0x257c089826d03e2 0x50632d89ff0c46 0x9243f789ed00b9) (w 0x6d6065876880bb 0x1d440f981a7130a 0x74456f8a7c83a3 0x10c001814100ba))))))))) (q (q (q (q (q (q (q (q (w 0xf7400181250c8e 0x49612882b880bb 0x50626e844911e5 0x5060a089b90249) (w 0x17241ef84c10949 0x119c19488bf0b26 0xb1c0b38739081a 0x196411989ef0ca6)) (q (w 0x137432d81410423 0x73c2f486450c9a 0x72400186430caa 0x111c1998ab28427) (w 0x19542f48213018a 0x190c02e81cf0392 0x8cc253405d8006 0x9562938a128427))) (q (q (w 0x191c32d81d113e9 0x29f2130c05d0006 0x19545d181d1088e 0xc02e82610c8e) (w 0xcbc56e405d87ba 0x194c0a081d18bd2 0x986326865b13de 0x27bc32981e103a1)) (q (w 0x195432d864304c2 0x986001864d0c8a 0xb443298167167d 0x1c7c25288030cae) (w 0x1964119829d0aaa 0x1914139864304c2 0x5042f442618006 0xc3218655039e)))) (q (q (q (w 0x195410882610392 0x191432d82610392 0xc32184dd0c9a 0x1c2409c414180ba) (w 0x9865c8863c8423 0x191432c8c431799 0xc321865508be 0xfc585427584e6)) (q (w 0x9e623280850106 0xf740a0827500b9 0x196c45889f48283 0x16043f78113001a) (w 0x8ac0c04275848a 0x196c26e86230e6e 0x6060a0800304ea 0x19540f0803104f1))) (q (q (w 0xf94194832f0bd2 0x137415085590b36 0xb1c5c4865284eb 0xccc62987ab183e) (w 0x17a401882790652 0x9d40e481cf0caa 0x137432682450fde 0x190c0c0828d04e6)) (q (w 0x50402e80430006 0x1761ee80030c8e 0x19a437586c90f15 0xc4e0805c8283) (w 0xf544c886228303 0x195422384d9077e 0x724635865484eb 0x60402e800304ea))))) (q (q (q (q (w 0x59c3898c3084eb 0xc5d181808503 0x1c5412d8a58850b 0x103432a8a950392) (w 0x194c0b382c70e72 0x8cc25d865705a2 0x2b62149c6590c8a 0x1e1411283bb018e)) (q (w 0x9142c0833b08ee 0x13741ea8b03103e 0x1954148844705a2 0xa4c25d865704a6) (w 0x13ec0018643050a 0x9d4139805d04a6 0x1374581405d8302 0x1761ee805c8303))) (q (q (w 0x193a040c3290101 0x1db2001c00300ba 0x176209844713ca 0x9d626e881b0d79) (w 0x13d43bf85af18fd 0xdda142c58b0b0e 0x1ad414280c31512 0x1aec33a864907ba)) (q (w 0x237a142c0030d16 0xa4e19382c309ba 0xf7c17a83bf0775 0x79c10d429b8646) (w 0x26dc469429d84d6 0xf7420d84dd0573 0xcf41dd42cb850a 0x102416184f085bb)))) (q (q (q (w 0x2a543b681830652 0x30c35e84dd0826 0x12dc36183dd0d6a 0x1a2c16583eb0d7e) (w 0xb2e00182850c92 0x11b419482db0941 0x1e642c9837507ca 0x1d3c285870b0e3e)) (q (w 0x1b041ee86b50186 0xb9e3a786b485b7 0x1afc129882f0d79 0x1adc345864905b6) (w 0xa4c18f83e48603 0x1e643bf859306ee 0x1754285850d0e16 0x1a7c25e8bed0c5a))) (q (q (w 0xf7435a80c30602 0x12fc16d86bf07d6 0x1a2c35b86b30cc6 0xb9c32442db8c92) (w 0x9a414d42e78d16 0xbd418f84850882 0xdd41bb8293067a 0x1c2c3cc877f0b26)) (q (w 0xfac26e850b0a1a 0xb9a149c3dd0d6a 0x1ad4061829307ba 0x12e435f869f07ba) (w 0xb2c16d86c3096e 0xc324868b0d6e 0x69c4524285850a 0x9142c087ef001a)))))) (q (q (q (q (q (w 0x1afc26e84bb0d3e 0xa4e001828507da 0x1fbc14dc9070019 0x12e434f82cb9656) (w 0x92407482db8d86 0x1af2074c2850006 0x31c00682ff0ee6 0x9d2173c4dd0196)) (q (w 0x9d629781bb032e 0x19f43b682ed01f1 0x128416086bd081a 0xcf423f84870926) (w 0x9d42e7858706e6 0x228c173822702ca 0x9d635d82c709ba 0xca42d788330d79))) (q (q (w 0xdc41bb85330b0e 0x1af2173c6bb058e 0x26a40e48329018a 0x16c427a85790372) (w 0x89c0b284010b66 0x9d41f382e7015e 0x91416d86bb058e 0xa4c07486c10086)) (q (w 0x318c0018675050a 0x7243f440438006 0x9d625c869e81d3 0x142c4ae87990fb5) (w 0x2bc49a814909a2 0x256c17f87b3034e 0x1a7c36187ef001a 0xa144f084bb096e)))) (q (q (q (w 0x192435a86bf0086 0x12ec34f40038006 0xa1412280028527 0x278459a400387ba) (w 0xc1f5828509ba 0xf7414282450086 0x10e4d486528007 0x1e02142c3dd0db1)) (q (w 0x60c20242db8496 0x137412582af031e 0x51c021864c85cf 0x167c2c985110ae6) (w 0x33c4c38b108087 0xc060a9896c85db 0x17da18ac183044d 0x1e04001431987ba))) (q (q (w 0x18a456e86368637 0xda651380028677 0x12ec17383eb0c75 0x7241ee80150676) (w 0xb4456542e7855e 0x19140e8865305a3 0xf7400a8731175a 0x232461481c905ce)) (q (w 0x308c00a41d1855e 0x744344864707ba 0x5a418d83691852 0x74618d86e30006) (w 0xb9e34e8c230cb5 0x12e43448c230c8d 0x545138c2905ce 0xf740e8831b0006))))) (q (q (q (q (w 0xeea0e8c1d11336 0x207c4ec804d08ee 0x10dc3d583370352 0x137403b80c5129a) (w 0x1de223818108d2 0x53c14a42e783be 0xaa40ef80028637 0x7440a982e70636)) (q (w 0x40c44d431b8006 0x1a2219dcc291882 0x5432a833b178a 0x7440a9831b029e) (w 0x1cc218dc3dd0006 0x249a19dc1531852 0xc6c37186a505ce 0x74600181d102a6))) (q (q (w 0xb9e25d84b90e05 0x2ee17380bb0d61 0x746001824b03a1 0xab6144814f0559) (w 0x1492173c24b1579 0xc6e01e808d017e 0x51c0a483230356 0x14442b981b90376)) (q (w 0x22ec2cf859309ea 0x12dc19786d907c6 0x17dc33286c50792 0xf7431886dd0d1e) (w 0xaa41bf8ae504a6 0x13741578129055a 0xabc0948b5f05ce 0x77c12582e709ba)))) (q (q (q (w 0xab60e8800302d2 0x1b5a173c1650329 0xd9c56d43698252 0x2bc13880f101f2) (w 0xd9e0a3814901fa 0x7241b38197182d 0xabc0c68731055e 0xda45728c290496)) (q (w 0xd9e1bf828b09ba 0x1b4419f837b0935 0xa2c1bf83dd06ce 0x92c156816909ba) (w 0x1d3a19fc00303a2 0xcee34b86d70676 0xe941d8847909ad 0x137439689cd04d6))) (q (q (w 0xaac19d865486cf 0xab4125833f07ba 0x27f428642ad8006 0x1b44094874f06ce) (w 0xf7415686910c9e 0xcfc15582a90392 0x13740b481d10496 0x248c3b441d18006)) (q (w 0x26243ee42ad844a 0x88c057899b1852 0xabc0ef8183044e 0x2b94120814f051e) (w 0x2bc4c486548677 0xf9219fcc29044e 0x5dc61488310086 0x1dc37183dd067e))))))) (q (q (q (q (q (q (w 0xcec14a8ae50482 0x1bca03bc00303a2 0x1dfc2ff86d7149a 0x1b8c32a81490a1a) (w 0x1774057833b82c6 0x1dc0ef8183044e 0x2b942c0824107ba 0xcea03bc00303a2)) (q (w 0x89c2ee80af019e 0x1dc15481df0306 0x74457285810482 0xaf417640778006) (w 0xc34233838f147e 0xaa41318a770882 0x6240c383ed157a 0x89c08f81f30306))) (q (q (w 0x2b9426e80cf1622 0x317208fc241114e 0x1b7400681171162 0x13740ef82af0252) (w 0x47c12087ef0b02 0x2d6c029411f8516 0x3408b81a718aa 0x1fbc56c828b023e)) (q (w 0x1fbc62785810482 0x1604572806700ee 0xe00181d10482 0x5dc20d8b450bb9) (w 0x19e0ee815480a7 0x1bec3ae8a870de5 0x228425d82c3058e 0x83c26e86ab1062)))) (q (q (q (w 0x1b5c0d980030c36 0x47e0ef80c480ef 0xb041f68493103d 0x2e2422381810f56) (w 0x554037811f0666 0x1dc08fc1df055e 0x1de14581b30006 0x4a635584bb0df5)) (q (w 0x19e15580670551 0x1de0d9800300ee 0x28940c0c2c70de5 0xf7411f807683a3) (w 0xcee565864680ef 0x1952033c00300cd 0x8fc033837f023e 0x19e0d9800300ee))) (q (q (w 0x13d42888aff0371 0x47e61483e480ef 0x72403b859f03be 0x8fc15582a902a2) (w 0x195219fc067051e 0x8fc14782a903be 0x318a033c33f00ce 0xd9e288833f93b6)) (q (w 0xda626e83291069 0x1084160835312d1 0x17cc0f0836900de 0xcac197832d0d7a) (w 0x1acc25f83e507c2 0x46c1b3859f0d72 0xc03386490c22 0x64c13c406f8366))))) (q (q (q (q (w 0x1af42f981e106d2 0xf9426e8329065e 0x55c19f870b0b26 0x19c324861100de) (w 0x196a033c1b30006 0x1b72037c62113b6 0x181a13cc3dd16f6 0xf2461d833f93b6)) (q (w 0xd9e0d9800300de 0xc621b4c3c90c79 0xf2431c4319865e 0x12ec30e436d8dfe) (w 0x1dc32a437b8c1e 0x7740ef811f0b3e 0x1de11f82a90392 0xf121b4c3690e09))) (q (q (w 0xebe26e83a583be 0xf3e0ee81511549 0xf9408f83290749 0x2b641dd43a589ba) (w 0x2a942c281f50262 0x5d40c184af0486 0x2bc11382250312 0x8fc0a3814901fa)) (q (w 0x282432a42438512 0xe942cf85110486 0xf3c03b823f09ba 0x128425c86ae8487) (w 0xeec215847f090e 0x1c7c3cc8375067a 0x2bb405781490a16 0x54411385dd0632)))) (q (q (q (w 0xabc2068189024e 0x13740ef846508ce 0xca403b8289047e 0x90c1f083bf07ca) (w 0x7740a882ae8487 0xc64121811e8633 0x97c0dd411f847e 0x2d2411381650487)) (q (w 0x14440a48147015e 0xc08f859f09ea 0x8fc03b82890366 0x1dc14484cb07ba) (w 0xca41d7836c823f 0x9e218cc3e107ca 0x1bc36e436786ce 0x2bc55b822680df))) (q (q (w 0x3f4600814903e6 0xc642cf8511028e 0x47c14a837f047e 0x2bc62c431980ee) (w 0x62420b8227133a 0x8fc26e894f081a 0x142c38f879906da 0xda41b383290b1e)) (q (w 0xa541f083e504f2 0x9e618c8077023e 0x7cc36c89db0c39 0x1bc11f84b71802) (w 0x14440a380fd07ba 0xa541bf82790b3e 0x6cc0018077023e 0x1afc20b872880df)))))) (q (q (q (q (q (w 0x12dc35e82c31512 0x1b0c3248371144a 0xc033806f0c22 0x19c0378c630366) (w 0x1be614898880cf 0x1ec450d84230739 0x10cc43e4077968a 0x47e2b3809913a6)) (q (w 0x137c112827981ae 0x289214ac1f31656 0x19c4c04319858e 0x16fc0e843678532) (w 0xdb614c806706ce 0xe9622884471605 0xb5a1d7c5cd07da 0xf3e113838b004e))) (q (q (w 0x2ad21ecc8750779 0x2b641ec43df86da 0xf3c05780d301a2 0x8fc1f9c3491302) (w 0xf7c14c806707eb 0xffe20f819487bf 0xa5611f83f50529 0x36c14c806707be)) (q (w 0xf7e197860081b7 0xfd614c80670b7d 0x2ea11ec23d0dfd 0x2b645c0440581b6) (w 0x1b5c069840f94be 0x340d3811707da 0x19c36b80d301a2 0x10ce1fa83670532)))) (q (q (q (w 0xaa41318265081d 0x8940ba818303e2 0xa640338433044e 0xfd41b383ed047e) (w 0x36e06d836d080a 0x10162c9832f1525 0x1b5a207c349079d 0xfce14c806707e6)) (q (w 0xd24523843107b1 0xfcc10f80af0dae 0x19c26f83f506da 0x103c36b43f38532) (w 0x1aaa219c29900ce 0xdb4219443d90de 0xfce1f9836707ea 0xe7e1c3839f0715))) (q (q (w 0x1fa1f9c23f07e5 0x2b641dc80470082 0x88c0c38183001a 0xf941df832903fe) (w 0x524385859307c2 0x2bc06980d100de 0x7fa020c29900ce 0x10411283cf0ace)) (q (w 0x2e9c11f829900ce 0xd9c1f983f506da 0x209458384968083 0x2bc0ee806e86db) (w 0x8fc1e7cabd062a 0x10ce1df898287e7 0xfca18ac3151579 0x10606d804107ea))))) (q (q (q (q (w 0xa6403385bf0ca9 0x281a020c04101b7 0x9b413582250132 0x7cc595837f07e7) (w 0x12e431044458a7a 0x126e02084798c1e 0xe06012838110c1 0x60c11380af00dd)) (q (w 0x14444188146898f 0xaba27cc3e50b3e 0x126c0a783f5098e 0x13e661484f8898f) (w 0x230a263c4c707ea 0x131c24d850382a6 0x1aa425c86f88937 0x126e24d84ca898f))) (q (q (w 0x10424d824108f1 0xfd4020861a8937 0x103e067840e8a0b 0x90a037c50300dd) (w 0xf942cf804309ea 0x10c2818c288087 0x1bc057822702ca 0xd9c1fa85050482)) (q (w 0x1be120840e8087 0x19c03780430d55 0xd9c1fa85050532 0x19c0d983ae8087) (w 0x12ec355406f8532 0x10c03781288487 0x202a021c0db0936 0xa640338621052a)))) (q (q (q (w 0xb2a037c0430082 0x1be021806f0482 0x8f206dca5f089d 0x1b72037c3f500de) (w 0xf3c0374295896e 0x1bc55e81df0086 0x1112037c23f0086 0x10c02086090482)) (q (w 0x2b2432a429980de 0x1bc30482410532 0x2bba020c0410086 0x286a021caed0792) (w 0xd24462839f1206 0x9061ee88c480df 0x1f0a14cc4531179 0x115c46c42cb841e))) (q (q (w 0xebe04d8b0e86cf 0x138a1e7c4591519 0x13742d043f588b6 0x11161238a3c881f) (w 0x170a029c24700a5 0x112c5b2449b92e6 0x140e197832289c7 0xb5a282c04b14c5)) (q (w 0x2452037c34900de 0x16fc37145078226 0xb1c32945098082 0x145616386a88a27) (w 0x1a9228bc3190c2d 0x12ec2f845198976 0x183a292c6010a3f 0x2dc44f45278976)))))))) (q (q (q (q (q (q (w 0x14f63bf89a88a67 0x1b1229fc5190dc9 0x1043714547982a 0x5bc22c87be8a93) (w 0x153e0f8800c8a9b 0x142628488d702d1 0x196c3108af71449 0x116421d45618dba)) (q (w 0x18dc29986528877 0x15ae36a86a90c32 0x14442cd814915f1 0x1bfa2bcc5d30ba2) (w 0x8fc20a4583896e 0x16161a483b4882b 0x1aa22d0c23f155d 0x16ce37a85a38976))) (q (q (w 0x1c042dac4bb0d5d 0x170e0e982ae8b83 0xe7a2e7c06116f1 0x7d4068848306ca) (w 0x28121a6c34d1262 0x1cea2e8c1f1022a 0x137c13c85d783e6 0x24d211ec037047a)) (q (w 0x45c17f81a701b6 0x34439e40db87da 0x36c006427983e2 0x9e611e827901b7) (w 0x8f413c834d0535 0x19243ef8a0c84f3 0x4441df86470c12 0x2bc41e83b507b2)))) (q (q (q (w 0xd34006806f05fe 0x2ec28489790692 0x2402037c279047a 0x8f606387ef030a) (w 0xa6a06dc06f01b6 0xdc03780db047a 0x36e0d08b2080df 0x201213cc2ff14c5)) (q (w 0x9c4136819704e6 0xd3608b89c88537 0x22c413cc00b04f1 0x153c13643d9819e) (w 0x9cc2198a0c8bb3 0x1af430d81a704de 0x219c1c744338a12 0x285c16b834105da))) (q (q (w 0x9e41138187034e 0x10cc1ec82450bae 0x10bc269427980de 0xefc24382ed8772) (w 0xf6611d8a0d1112 0x9cc1ec823d0c35 0x340f885d904e2 0x142435e806f04f2)) (q (w 0xefc468423d869a 0x9e61de83b9067a 0x3c21ecc4bb0d7d 0xa82219c0a7029a) (w 0xb1c1b945db972a 0xf842c9879f0bbb 0xee427d833d077e 0x1bec17f883d077a))))) (q (q (q (q (w 0x8f435585090976 0xf0c63045eb8de6 0x176c1f283e10656 0x9dc37586c90cd2) (w 0x8e40a3870b0b26 0x154c2c9829f1182 0x18e413b81470e16 0x17ac07e81110caa)) (q (w 0x1aac28486bd02d2 0x2d3c27d45eb847a 0x186c2e380c7058e 0x9dc32a8831141a) (w 0xbd41df83d50c72 0x1bec1a783bd076e 0x1aac28486bd0976 0x1cfc44445f5801a))) (q (q (w 0x120c31c848704ee 0x28425d86fb021a 0x342fa809f0132 0x142435e806f0bd6) (w 0x1be379823d0d56 0x8f622c81a51149 0xeda037c8d700dd 0xc4219427787aa)) (q (w 0x17ae0688b4e8867 0x1bf22fac4590b9d 0x5bc0e0406f80de 0x18f622a81d70c5f) (w 0xa42320c9fb0bb1 0x12e428a46438236 0x284242451595ee 0xd8c32e40a1813e)))) (q (q (q (w 0x19762df806e8ca3 0x171a1ecc3d90d3d 0x44c09f46a385ea 0x2c08b8a62827f) (w 0xe0e1c183bc8d9b 0x1b3e17d81170771 0x662376c34b1055 0x9cc44441998596)) (q (w 0x1f2165c4d9090e 0x1ef4345471380be 0x8400e83888e2b 0x1cc611a88068e4f) (w 0x1016197840507c5 0x25fa1e2c4510789 0x92c2e14739865e 0x1cee167875a8b87))) (q (q (w 0x253239fc31108c1 0xc823a2c44708a2 0x1d5435e432181a6 0x116c0b985bc8e93) (w 0x43c085800c88b7 0x7241398a78821f 0xd7c32845bd853e 0x1bcc0b3869686bf)) (q (w 0x4de07181368ca3 0x2d43a5c7970291 0x16f62de82a28eab 0x1fa3acc4471565) (w 0x62c3b54335866a 0x1d9e22888f48ebb 0x1d464f1804d0ea1 0x1da60b78a8d044d)))))) (w 0x740e3476b89ba 0x1e060f88221001a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14966702233),(2,14647012050793696149510),(10,117660227911766),(27,16913399994),(32,106115153797167),(33,9297861653862831333457),(40,133605092581515),(41,1139547610426065079),(42,132506990543024),(46,1139547611298930919),(51,1004403328727646255),(52,139103389196475),(55,74962256289212361784475745),(59,76473745663672971284643992),(60,66498631687124958158471313),(61,6789122479188201341073),(64,6493974569610265067601),(72,12619095225769386475590),(80,133605830647955),(89,1012654900665982928595003260938),(93,16913416378),(98,139104395854000),(109,102816284008587),(115,1121528813332930705),(116,797162975118221334),(127,123615100178952994481725446),(132,163425615864559321056148537350),(135,102814874558598),(142,828762947153240211),(143,8966194082950402990227),(145,138554707198038),(146,136905372663961),(148,16242311354),(149,2029367053930761338902),(155,465521373494125413362618785932),(159,8117414171977022865548),(160,8854815499535558017068),(161,391851652568793110),(172,216198623455862810),(176,23757471843),(177,8966158073946673963142),(180,1425454),(181,1819510327638024198),(182,8523413698179507732623),(192,131956831084615),(204,963870386016411671),(206,8892402621749917253808),(207,1342104577746755594),(214,66800826302568819349110920),(216,86322065784966),(218,100615582834826),(232,1080990360244838425),(244,157783140196394),(246,138550948528144),(247,11289920815357093109778),(256,96725208226832054089023535),(262,124523639335178673135697940),(264,65591937173778705698422924),(265,1693419987324641335),(286,15168037003),(288,133605160050823),(289,16107651187),(295,1121502422637977753),(298,107295856132375647535620130),(304,9150404801458388541468),(314,105565599539264),(315,1139532765609566362),(316,8191264180520675368982),(317,132505379938449),(320,3800470679780097130543),(322,133055873171542),(323,307039355139028688265558638620),(329,105565599457344),(330,138552827338838),(332,132506655146167),(333,6899884008967802060847),(334,93698687838172068329078806),(338,3210026235790281293849),(342,828762948696744074),(348,9187550532977523704022),(354,53332153016342),(357,76473598058191879439654968),(358,8523395679932774949014),(360,15502630942),(363,8486502191235264069766),(364,8929066404872709161106),(365,132504104468633),(366,120959836307539),(370,309521584144439989845096759330),(371,1044936280431984679),(372,133605092892873),(373,136903225057464),(374,9335151501666667552922),(379,181424519471114),(384,1085473625417654417),(387,9187577548526832779416),(390,130857051988138),(394,9334921798841802350742),(396,56630687555609),(397,12462851243135096229352136712359469079),(400,8191327264457543311495),(410,594272881453273220781851115656),(412,16107839632),(413,16241868830),(415,10552240255272455757852),(422,12550627462),(431,8486502194534135013576),(435,1094502268303753416),(436,9298275991627162722397),(438,9150688575524450263190),(445,133053390454808),(447,106115557187614),(448,14564253847),(449,8191322753710955905175),(454,136903762043084),(455,119311441690777),(457,8781690611216795689130),(463,74961592138866218084008086),(466,1139543212044009646),(468,9335169510015715664027),(471,103366643605651),(482,136905372598448),(487,12416573610),(492,133053793386560),(495,1089950282312065105),(500,1121528813870317752),(503,1139547057717338269),(505,6936818046012461826182),(506,1040432681274704047),(511,9187564017384435269768),(514,53332488568849),(519,8228076619823022727334),(520,1085498367650955409),(522,1089998116370202807),(530,15906660574),(531,1139547611231699126),(532,136905574121649),(537,6789108968389319221393),(541,129757540114602),(542,131955825467578),(546,1139547609419432119),(557,136904701427887),(558,15906709713),(559,139104932995102),(564,139104932995265),(568,93696068076206599713513494),(572,138550948593688),(573,1292624905967648790),(582,13724936101522781667380),(588,9298262511619103187123),(589,7626493056676983223124225614741570),(596,188023401275414),(606,224308694499386),(611,138553901662310),(613,16912957470),(624,4612231007314788196408),(625,1139534964297646235),(626,1747451634491162658),(627,282280554242613596177798807570),(628,14942159955973048975366),(629,15089733908562725388294),(630,1842027226665943074),(631,3449143),(632,117653113454614),(633,3514655),(634,3547439),(635,11179569179659203969055),(636,8855274910682847125535),(637,117660630597718),(638,3449113),(639,3547417),(640,37783396411907901162250262),(641,183624952004625),(642,599230082293161386320573096075),(643,106115422896285),(644,14899749047),(647,1116998272918749241),(648,3547423),(649,126449676247070),(650,1135033562417520711),(651,684603774652309535),(652,12483190880),(653,219910647988282),(654,8228094636420488282251),(655,102264246001680),(656,1540295401709166614),(657,3186987),(658,133053390389264),(659,102264782872600),(660,157233854013465),(661,139104395665583),(663,3481903),(665,10551929455767118389273),(666,3186995),(668,3055923),(669,14647165200672710262850),(670,233653133828176),(671,16241868896),(674,3547447),(675,188030850195478),(676,131954348843055),(677,3209981193196400885791),(678,102816619561135),(679,842273747645841542),(680,1544791853705740358),(683,176474837868582),(685,3547457),(686,3285347),(687,34458075653734221088358466),(688,1135033564297101436),(689,14942313105852063088706),(690,1441187618846343197),(691,14161469587),(692,15052993570294320398402),(693,86446682568592477694132326),(694,3187019),(697,3383631),(699,43985431420954),(700,25300697110),(702,3187027),(703,9187564047075007463600),(704,12282175623),(705,16913399923),(706,1094496770007425226),(708,3514711),(711,1585405617769676897),(712,4464634531228745654297),(716,22482264144),(717,3514721),(718,1071953480082833547),(720,1089977225179488431),(721,126456320385126),(722,139104060145821),(724,3383655),(725,9298023807094151676058),(726,3449191),(727,3481959),(729,133056343523430),(730,136351925076083),(732,8965964399367662289030),(733,8892402627248079315142),(734,96722847061618768717815864),(735,1974494),(736,136355683713144),(737,106114617442457),(738,1080969473349263407),(739,40686628102170),(741,544999333096554552),(742,16175128798),(743,1071953480082661515),(744,102816619552915),(746,123623216985055448724135965),(747,133603213631638),(748,6936818045460759527558),(749,292766964349394970),(750,188023401275474),(751,3416445),(752,72846562344924362912047160),(753,3579060207452397428761),(757,1094492919233200275),(758,9335137990867450216649),(762,96768768483467),(773,139104933011672),(786,166037731794982),(787,9335147008512400974026),(791,1071957328440713386),(794,563016480116449336),(798,132503433502890),(800,6936818045462168944774),(801,105565801365533),(808,1080990366620311591),(814,9150621010532305518689),(825,1139547609419579576),(829,1121528814340014225),(830,139104395927753),(831,1139547611231625431),(832,1139547610761756872),(834,1974487),(835,1139547061341593814),(849,111605128093722),(870,8929224048454000926859),(871,999920077314154635),(886,999920077985243283),(899,133605160050886),(900,14832836817),(901,3383583),(902,2629919),(903,176473696845846),(904,121508719665298),(905,515044717463179285298995609736),(906,9150449851754151936057),(907,1616858794464968760),(908,2941215),(909,157784281120816),(910,102816283074587),(911,3449209),(912,29058392086),(913,4464634540573453647920),(914,1117012018828288152),(915,999917878961627271),(916,133606233923782),(917,3383599),(918,1139516821147566234),(919,544999333096456248),(920,589329282504743856253903773718),(921,954873082702602381),(922,3088695),(923,563003284097794077),(924,436899743470403601),(925,8191322754810601742471),(926,12282380438),(927,8892402629997261201613),(928,1139516821147631786),(929,27649646672),(930,139104395796656),(931,102816082608270),(932,1080969474154668091),(933,252231818252902422),(934,828762948495417479),(935,157236001693727),(936,1094478076094898315),(937,157783073046566),(938,252231818252902425),(939,1116992773347090489),(940,139104395788476),(941,8191322754810400415879),(942,139104933011633),(943,1094477525801844870),(944,11437526296992653131814),(945,999917328803635350),(946,9335174030111239061704),(947,136905372827856),(948,1071957328373563542),(949,1004403333963006102),(950,139104396050640),(951,1121523864993988761),(952,1139547611231568050),(953,1139543212849643722),(954,21542199318),(955,292766964349394966),(956,851266649557827642),(957,21542740060),(958,176478126571600),(959,3481935),(960,589315982734222566295573029002),(962,10537361542),(964,1612380482799722566),(966,1085497268072161425),(967,3383607),(968,176479737380920),(969,2398346976349900914710),(970,1544765462205054998),(972,3449175),(973,2810143),(974,157785757630486),(975,3383639),(976,1040432130444902538),(977,1292563883072307222),(978,1292563332980850710),(980,9150548936445525671993),(981,16980353224),(982,2892119),(983,14315123807345938333762),(984,1139547611231617208),(985,12617998475),(986,138550747488352),(987,1139516821147631770),(991,1071959527463968934),(992,129755929600175),(994,133606502359210),(995,292766964349526054),(996,6510215242),(998,1135044010932404326),(999,1139547611231748312),(1000,2744607),(1003,1139540462862344379),(1004,47833453682710),(1006,138550747488286),(1008,8929061886975671803965),(1009,292764765326139414),(1010,7563885732483294199948),(1011,8781492448984833335435),(1012,216198623187427350),(1014,1035930179346415643),(1015,842274297670213779),(1016,1085498366644265136),(1018,1441187618644942865),(1019,842261651407437968),(1020,1071986467646341150),(1021,103366642786347),(1022,2028448957264014187361744988487686),(1024,1896143544348737592),(1026,292766964349526058),(1027,589329282504743856253971128342),(1028,175934544551992),(1031,1693419988129865753),(1032,13208332681418425950255),(1033,130857051578507),(1034,8892402629995381784720),(1035,130857051480203),(1036,11806461178466844139537),(1038,113650834099513976659910712),(1039,139104597450972),(1040,864757652734271518),(1041,1139532765609935048),(1045,999920077649698963),(1046,1103514963975757970),(1048,131953878859803),(1053,1000285777286411089550051131417),(1054,133605092835482),(1055,999917328870465671),(1056,8191349782456284315798),(1057,132507124990160),(1059,16712106200),(1060,122059885076619),(1061,130853628944519),(1062,18438295717155610424459286),(1063,136355885326525),(1064,12953551008),(1065,1094477526070509718),(1066,136905573728361),(1067,1094477526070542490),(1068,139104395927756),(1069,999920078119674058),(1070,136905573990601),(1071,138554706690072),(1073,436899745752383536),(1074,1094496769738989718),(1075,139103120760986),(1076,1094498969164882074),(1077,999917328870744214),(1078,391858249638559769),(1080,391858249638559766),(1081,19261038684),(1083,122059885224090),(1084,851278746333962378),(1085,1288077324264357913),(1086,1094498968359362743),(1087,1085497268072161446),(1088,134156727935186),(1089,252231819058208790),(1091,238048629981240),(1092,544999330948808760),(1094,9187564047074940551344),(1095,292766414593712159),(1096,23019135056),(1097,436896997980028950),(1098,869298094524833945),(1100,931027632500577751654765961241),(1101,53331682910234),(1102,53328394534929),(1103,1288061931101593622),(1104,391851652568793113),(1105,139104194674893),(1107,869297544769020057),(1108,53331683262534),(1109,102815746965565),(1110,436899747228860438),(1111,193522435891229),(1112,1094477526070411403),(1113,23018594326),(1114,47834258989078),(1115,436893146400636950),(1116,391851654179446810),(1120,23623114825),(1123,23624130657),(1124,1139516820946133145),(1125,139104396001450),(1126,1288077325875011610),(1127,100617193570454),(1130,1121529913851830488),(1131,1818799),(1133,8781695141208057888968),(1135,130857387704518),(1137,1139547611231781084),(1138,15503081502),(1141,139104396050513),(1142,122060556353741),(1143,9298276039463033012434),(1147,53332488618058),(1148,22416023622),(1149,56631359103056),(1150,114905878110295),(1151,121510599155912),(1154,999914579554689163),(1155,133603213631627),(1156,3579060207452397232153),(1157,11437373169657520209951),(1158,114905475268678),(1159,139104530301141),(1160,111606940434502),(1161,22416023632),(1162,869297544366366874),(1163,999914580024598730),(1164,851278747542053002),(1165,98416425255046),(1166,23624032353),(1167,14228742344),(1168,544999330948808729),(1169,101167352135815),(1172,8781442908838840983698),(1173,12655605966224876904504),(1174,31738066351074601230237730),(1175,463918592455557142),(1177,133605428494551),(1178,133056746307754),(1179,86749319959964239933218841),(1180,968358042658816138),(1181,1121529913046376658),(1182,122060555313227),(1184,999917328870269063),(1185,103366643826845),(1186,9335169527061367455956),(1189,1085498367919333575),(1190,1085498367919333552),(1192,1071983720075436198),(1193,130857521504398),(1194,133606502359242),(1195,106114684551321),(1196,1139544311555875029),(1197,127005942538390),(1198,120960373448843),(1200,8781690634857973473415),(1201,13873572905823675138120),(1202,1067477921022230682),(1203,28790497360),(1204,307039356319737415769300418588),(1205,16175087821),(1207,62871706699349633019265160),(1208,8929224051753341321418),(1209,25233924197),(1210,436899745752383544),(1211,194068164870200),(1212,1949911),(1214,1094492920508293259),(1216,1892574),(1217,122060556165259),(1220,53331682910230),(1221,436896997979709465),(1222,19194404895),(1223,188030649032774),(1224,3579082717203458818077),(1225,139104395952316),(1226,1139543211641413819),(1227,8892402614601480544361),(1228,132506990731457),(1229,16912957536),(1231,1139543212379734217),(1232,1585335794821365789),(1233,14832697501),(1234,138554573168861),(1235,9298240007917235052746),(1236,183625354764368),(1237,136904768684215),(1238,9335119975917305544858),(1239,76473745654671269252628625),(1240,183625354764362),(1241,102266259726491),(1242,8781668103664690380955),(1244,136903761952921),(1245,139104932995288),(1246,8929066404873044705419),(1247,136904701575321),(1250,19194372127),(1251,1139540462862344349),(1252,102814740201606),(1253,1085498367650693201),(1254,1089974476467519658),(1255,119311374540951),(1257,1094477525197996179),(1258,133605830877331),(1259,1288059732078313497),(1261,157236001497113),(1262,515041091276016255618669183112),(1263,326705636066649784126513519384186292019249),(1264,1040432681274515591),(1265,1094478076094898330),(1267,252231819058208793),(1268,72846562326917117336223944),(1269,626472924403076050965243756749),(1273,9187451410349575798929),(1275,30225285546889652440678410),(1282,102816284008602),(1284,1121528814339891384),(1285,102266796220470),(1286,4464548965583463874585),(1287,123615100291544634567647238),(1290,122105197422654854925770786),(1291,139100771664029),(1292,8117513259411134734353),(1293,133605831155925),(1294,1071953480082661511),(1295,103366643802266),(1296,133606166700245),(1297,122060556288147),(1298,47833453682713),(1300,1094478076094660755),(1302,1094501717608415436),(1303,1094498966815457414),(1304,100617059246103),(1305,103366643761299),(1306,27649646684),(1308,1139532765609918618),(1309,1121523314298642585),(1311,114912589840528),(1312,1040449725516693654),(1313,6899906535768877908119),(1314,8966135548799832473746),(1315,133605831139506),(1316,2028404386888390116771249403281414),(1317,8966135551548611543186),(1318,1504258906900848657),(1319,1040432681274695830),(1320,64684099083895969310842941),(1321,8781668103664690380938),(1322,16040771670),(1323,1040449725651321031),(1326,134706416558269),(1330,1035927976296177703),(1331,9335146998065966678170),(1332,9187564047074940698790),(1333,9187564047075276095689),(1334,391843957598208031),(1335,1504334232372830282),(1336,1540278906819895327),(1337,23018946630),(1338,56630687973450),(1339,1135039063466459306),(1341,8781492448984833540251),(1342,1139547061408858300),(1343,824256600088977543),(1344,1135043461848514738),(1345,1085464278964977830),(1346,8781690634858845749382),(1347,1094505566838505638),(1348,1035945574924869696),(1349,1094505566905884838),(1350,130854300278954),(1354,139104396050608),(1355,73450730043779953600913542),(1356,968374537145409671),(1357,23623114769),(1358,127558852591782),(1359,1139547611231781052),(1360,1071980969685639343),(1361,999910180568653971),(1364,67103352950441142543122578),(1365,138555110080632),(1366,139104865853560),(1367,1089973376754573487),(1369,139104060244156),(1371,1135044011536875687),(1372,122060555919499),(1373,14295900304),(1374,1139516821147680944),(1376,1139532212565377168),(1377,914332989407846546),(1378,999920077649698973),(1379,1139547607875936432),(1382,139104597450940),(1383,133606166700233),(1384,6936818041062713122950),(1385,1103503412861607992),(1386,15503966383),(1387,122056126210131),(1388,13624295558),(1392,132507124736170),(1393,112163810410637),(1394,12953264273),(1395,127005405601962),(1396,102265051635847),(1398,1134986279256858705),(1399,702640713217220636),(1401,27381350499),(1402,28991823952),(1403,1135033558256771143),(1405,101167351849095),(1406,8781442908837834277003),(1410,1071960077957988527),(1413,130302598029450),(1414,8228225254555254980759),(1417,8892402627797902033067),(1418,53332488216598),(1419,1094477526137757873),(1420,106115490054319),(1421,136902151209135),(1422,103366643810479),(1423,999920077112828061),(1427,842270998262898835),(1428,842274297670353043),(1429,1094477526137757831),(1430,102814740267142),(1431,8781474434036232470663),(1432,1017916331868340363),(1433,1040432681274720431),(1435,1022438075786420378),(1436,12323073616215680933918),(1437,1135044011537268920),(1438,1135044011537260737),(1440,100617059246230),(1442,1139547611231748280),(1443,963870386016215063),(1444,963872585039691799),(1445,9150620988537844391975),(1446,1085495069049110694),(1447,133605092442262),(1448,1441218405574606903),(1450,11437373169657520111647),(1452,1441187618913443865),(1456,2398328957001978265617),(1457,122601989398551),(1459,1099011913835569335),(1460,1139543210836107409),(1461,122408351372412926619615298),(1462,1441218405574606873),(1463,123315045737123898500644930),(1464,837770698042949747),(1466,8781690634856228503694),(1473,136905507004591),(1474,106114617417881),(1475,16175055023),(1476,139104396042416),(1477,117659623874646),(1479,1693488165703065656),(1482,21542199322),(1484,27649646609),(1485,1860019085119840278),(1488,2398346975798534291481),(1489,16980582430),(1491,133055269781590),(1494,157234122448925),(1496,139104395952245),(1497,1139547611231649980),(1498,139104395665584),(1504,788210208870621318),(1505,139104396050625),(1512,9335115473417257050290),(1516,1585405616964206689),(1517,1067474072060125338),(1521,176477455179807),(1522,11289970354952994185234),(1524,238050106335263),(1526,139104865443997),(1533,211692274780987414),(1535,770141377353998358),(1542,100615582793866),(1543,1080911743083274290),(1548,292766964282376209),(1550,157246269612087),(1552,851216066855387153),(1553,436896997979906079),(1556,131951059804241),(1560,13208332681419566800943),(1563,136903694819512),(1567,824242854582960266),(1576,130857722790027),(1583,136904768684089),(1597,563003281815871510),(1602,183632468435031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569657 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19123c1c01d165d 0xdca0cccb470332 0x59c09545518aa2 0x1e2e3cd83788f0f) (w 0x1b543298a6d0d29 0x1e9e0c48a828f2f 0xa7a3dcc1650fd1 0x290c0df47bb972a)) (q (w 0xf923dec1a1022e 0x7a40a447c387be 0x1c00580d683d3 0xd6404487fc8f97) (w 0xe40098a488113 0x51c0dc81b7011a 0x81c28884f50292 0xd66229888c840f))) (q (q (w 0x234009803909d5 0x5240a381b9036e 0xb5a009c70b0e56 0xa8201cc0090ace) (w 0x6de2ad82a3040e 0x8062ad84f50401 0x3ea103cb3d0de9 0x1ea2b3c1390e12)) (q (w 0x2c57e407b8496 0x4e407680848fa7 0x154c40e40ed80b6 0x4e6285870b0e3e) (w 0x144429447d58476 0x1f7e25285d30fb7 0x1bea3f5c2f90719 0x138c16047f38b7e)))) (q (q (q (w 0xf741da83b90682 0x14e40f744e38f56 0x13bc5aa448d891a 0x68c35645398a16) (w 0x88c3c082268ffb 0x1ffe22c81a302de 0x9cc05787770cad 0x7240e9851d0d7e)) (q (w 0x15340b78a8d0ffe 0x14760d184dd0ed6 0x2dc3eac7d50291 0x91c30e87010fff) (w 0x168435f8aaf048a 0x195c1ee86d907aa 0x1eea401c51d0176 0x1afc3f08aaf0456))) (q (q (w 0x200c31d81030b42 0x147628e86570d5a 0x8922d0c1f1164d 0x19c35b47bb848e) (w 0x43e08785b880cf 0x2c322dcc78b0295 0xbac1ce47e18006 0x75c0c58003096a)) (q (w 0x200e26e841f08c6 0x119a405c333135d 0x10a626e841f0852 0x1c5222fc45f0cb1) (w 0x3f42bb47158eae 0x20361da8a3905ea 0x1dfc1bc893d064d 0x30c285850d0f32))))) (q (q (q (q (w 0x3f42e3481b8e9e 0x28e4412c2f5103b 0x111c3b24827876a 0x1a942b286328ecb) (w 0x5bc20748298d6e 0x100a419c247105f 0xdd2201c8db05c2 0x5b45ba4835816e)) (q (w 0x1c7443d416d89ba 0x1c762ad8511053e 0x70241bc23f1631 0x273c25a483988b2) (w 0x2a341574845844e 0x218622881a303b2 0x1b42437c1470c99 0x75c573487587c6))) (q (q (w 0x229a442c1a310f7 0x44c00a488b8496 0x1c60388210911b 0xa1c272853517c9) (w 0x154c14f8203035e 0x1f8c06c870b010e 0x2bc00e81491106 0x1b4c07d80f30456)) (q (w 0x46c129868f0cca 0x193400a888b0d6a 0x6be13d86d6810f 0x3e402b818b010a) (w 0x29c05480d9001a 0x15e0a68031010e 0x6bc04282f30e65 0x8407c818b0322)))) (q (q (q (w 0x21c0548057003a 0x15a202bc031029a 0x12942a983570026 0x26e436d87a90546) (w 0xefc36b81e101da 0xf84194832d0656 0x6dc2cf85d307ca 0x53436286650da6)) (q (w 0x5444586b50da2 0x114c2334013911a 0x11442334087882e 0x3c4054839a814f) (w 0x29a076c19105de 0x3b40ca80ef00e2 0xffa077c031029a 0x72436b80ef04a2))) (q (q (w 0x7400f86790026 0x3be446803100c6 0x16e02d83310109 0x119c01f845500d5) (w 0x2a413d40f9810a 0x174a038c14d00e2 0x129c05781af8e42 0x1c407c840d01da)) (q (w 0x16c4dc86db0f52 0x544458031029a 0x193402b80ef111a 0x4c33c40718dae) (w 0x15c03881c903aa 0x271407940138c9a 0x4ec3d4880880af 0x15c35a87091372)))))) (q (q (q (q (q (w 0x2a42cf855b0a22 0x20c194827b07ca 0x53436b81e100b6 0x5444580310da2) (w 0x4e009864d111a 0x10a2018c36b0159 0xb5202bc48f123a 0xc1ce405b8042)) (q (w 0x20e05181fc80e3 0x1a3c32681990e95 0xff417284a28153 0x15043c785af0b92) (w 0x68c22c85bc815b 0x112c17c87c081db 0x3e607e886e81df 0x16a101c1a31195))) (q (q (w 0x21c0e2840705c2 0x16e22a841702e6 0x48c36b82030029 0x84444283ec8423) (w 0x244a108c6d7002a 0xca415085530ae6 0x9cc3b681c90d6a 0x273420b8b891332)) (q (w 0x111c00a893507da 0x103439142878dae 0xb8623284610392 0x136453e87091375) (w 0xfb420b876d088e 0x1ad40f085f71842 0x1b5c10886791712 0xa1e143819707da)))) (q (q (q (w 0xa1c234828b14f9 0xa1e36b8015088e 0x48a172c8010aa9 0x44c03c4287850e) (w 0x222203cc3c90c62 0x17dc40586db0f52 0x121c35a82731832 0x5440f899509b2)) (q (w 0x65c36b84470cf2 0x1b4420285f68663 0xcc41df83cd04f6 0x232c223843905ea) (w 0xa1c10886d70246 0x3140c7876c8423 0x84436b8123050f 0xaa2091c6d708a2))) (q (q (w 0x77c00a828b176a 0x75c58242118dae 0x1b5c00a833188aa 0x211c384842886af) (w 0x1b444bb805686d7 0x107c5c38b450456 0x2fc07f40578d6a 0x1b5a05fc1470292)) (q (w 0xca443a439b903e 0xe6c1df84d108ca 0x1ea414f85590b36 0x84435a812300ae) (w 0x1b5c0eb827308aa 0x118c172829e80af 0x123c26686db0f52 0x9cc0eb8057090e))))) (q (q (q (q (w 0x48c36b845506ae 0x1b4202bc2110d6a 0x9ec2cd85f71536 0x133414f82e10ab2) (w 0x2062172c48704e6 0x9ec2fb86d10efa 0x136417083bf0652 0x1b6c243879085c3)) (q (w 0x9ec2334357891e 0x206415185f70392 0xb0421083570737 0x1ea417282e1089a) (w 0x121c24784930db6 0x1ad409186d70d1e 0xb8602b86790422 0x119c0f0832f0bed))) (q (q (w 0x166c36883e30652 0xb04210839b0ab2 0x135426b8317077e 0xb9626b83cd0cf2) (w 0xd5e36d836b09bd 0x135c1ab823305c9 0xf8c194884285cb 0x207c1df84d10da2)) (q (w 0x9cc14f85590b36 0x1ad434786d705ca 0x107c5a242e58422 0xb84172822b0f52) (w 0x15c10881230dae 0x14da02bc6d708a2 0x23c0f781610aba 0x59c10a821907fa)))) (q (q (q (w 0xbd407e83bc811f 0xb041a284050e72 0x8462fb86d115c2 0x13cc1fe80bf15e5) (w 0x6ec29685310b5a 0x1b441e48211032e 0x185432680030602 0x11ac3628665046a)) (q (w 0x103402b86dd0246 0x107c36d84210366 0x105c36a81670322 0x23a05fc68f0dae) (w 0x13bc2d684a30916 0x22bc36842118e3e 0x1a3c05f82110b2e 0x1b74091846b04a6))) (q (q (w 0x107c36d840d00ae 0x1b5c20b86d5002a 0x1e9a05fc2890c62 0xb860b481a303ae) (w 0xb9636b84170da9 0x1ea414f82110aa9 0x11ac129868f0d6a 0x5402b86dd0246)) (q (w 0x5405f82118db6 0x107c1728273081a 0xb8436b84510dae 0x23a05fc0150dae) (w 0x9fc26180ad0e2e 0x19e40b382110506 0x1ad43d48451160a 0x105c0c886d50552))))))) (q (q (q (q (q (q (w 0x1a3c33286d30db6 0x1b74091846b04a6 0x103400a86d700ae 0x63c36b841f017e) (w 0x2b60ef86d6811f 0x1b541f581831699 0x2fe04781230dae 0x14c42cd83e10da1)) (q (w 0x59c3e381b9098a 0x19e405686b5017e 0x1b7434781c91716 0x8ac2bf40ad80ae) (w 0x11443b082150db6 0x59c0dc852d09de 0x1a3c056808f0dae 0xc6c19140bf83ce))) (q (q (w 0x15cc0a381490376 0x1b443a1870b0e56 0x295423383290c9a 0x1b1433280bf0396) (w 0x23c36b801504a6 0x2fe3478167015a 0x86c11583010331 0x84636b868f042a)) (q (w 0xca41f183bf00f1 0x166c22884670da2 0x15c36e82110a86 0x2b404780150dae) (w 0xf40e689f680f3 0x82428181b90376 0x16542b985df0992 0x18c41e483e30b26)))) (q (q (q (w 0x8ac15482730512 0x1b4c27a8545042a 0xca42fb82530cca 0x118c2218af502ce) (w 0x1b44053832908a2 0x79c05f86b500f2 0x5436b80570dba 0x1a3c0b380ad011e)) (q (w 0x59c0e787c6807b 0x185411880a880f3 0x1ad403c85f70026 0xf243188113122a) (w 0x119c19483e3098a 0x15c36e859f08a2 0x2b404780150dae 0x9c2009c68f02ce))) (q (q (w 0x13d428880f90c4a 0x1a3c0b380150026 0x100a009c03d0da2 0x1b54229846707d6) (w 0x48c04780ad0026 0x42c14b40138dae 0x1d7c006886104e2 0x119c2e7817100e6)) (q (w 0x68c0e18a83160a 0x2b40918057011e 0x4c33c86d708aa 0x1f4c032403d802a) (w 0x66439040738386 0x4c41f185670b3e 0xeec1df83db0e22 0x11f432686d11576))))) (q (q (q (q (w 0x1d7c40b804b007e 0xc4c0398a0513a6 0x118c58284670652 0x2a340e1801f007a) (w 0x68c5418455030e 0x1b5c0918057011e 0x540098679015a 0x154c2e488988027)) (q (w 0xed456183b6802b 0x1c08b8640807b 0x11640d1876880af 0x1e60c5854c80e7) (w 0x88a047c70f053d 0x5ec596407980f2 0x1cc2d0827100f2 0x1af43bb865480f3))) (q (q (w 0x11640e081c903a6 0x2bc13980790442 0x11c3c0407980e6 0x1164053c221038e) (w 0x1cc03c826b04de 0x34c00640738346 0x8cc34f407981a2 0x40c31d40a98d5e)) (q (w 0x56412c8804815b 0x15b401a82f6817f 0x42e184896e81f3 0x2c7a091c89106e9) (w 0x111c355413187aa 0x1fcc25d85a502b3 0x2bc01780f28413 0x2e9c436887106f6)))) (q (q (q (w 0xbe19e835d0682 0x8ac11d80fb06f5 0x3ce1b784871112 0x3cc108c8590d55) (w 0xafc44e85250056 0xcec017853f0b82 0x3f43c2812d024e 0x1a0425f877904e6)) (q (w 0xae15f83d502b2 0xac13b836109a5 0x12ec10483d502b2 0x334078402b8fe6) (w 0x2a741bd81930322 0x1a241f68ba105a6 0x116454c81711146 0x24d419d81ff0352))) (q (q (w 0x434096812712e2 0x219c17c80fd0f0a 0x1de401582c10896 0xf5425f820904e6) (w 0x24d2015c7f30976 0x2a641c581a90766 0xdec5d0868901a6 0x3f415d873b059e)) (q (w 0x15dc47586aa805f 0xcec15e89450846 0xaf4017897105ea 0x4340ff833b01fa) (w 0x9cc1ea802b0f0a 0x1fcc25d84bf0ef2 0x3c61238226805f 0xd4404e809701ed)))))) (q (q (q (q (q (w 0xcc4dc82510ede 0xce21182bd0576 0x25e5ac80b50ee9 0x1a244d5867d0d55) (w 0x108c019837b012e 0xac15e84bb128a 0x9dc25f877904e6 0x1fcc25d83d5005e)) (q (w 0x5641ea84d90676 0x1cea015c7f30976 0x2d43f1402f8576 0x60c3a340f38462) (w 0x4360d184590386 0x2b320acc23113cd 0x16420ffc99515a6 0x1fd2104c46f08ea))) (q (q (w 0x136a10ac1cf0aae 0x1e2c3a7427f84c6 0x157c1fd42838186 0x16bc192832d0656) (w 0x1c240ce42978efe 0xb3e02087b4833b 0xfb459842e182d2 0x113a172c22103e6)) (q (w 0x12cc49a8499057e 0xb9422d841b0702 0x68410f81f30c7a 0x116455042e58096) (w 0x2bec11087468613 0x4ea18dc21f0a9e 0x17c14683d50226 0xf5409f407d80fa)))) (q (q (q (w 0x1f40ab8075051a 0x145c368407583ba 0x79203ec6e10c9e 0x5a403e876d0082) (w 0xaec57d819500ea 0x2a7459d82ef05d6 0x34c11081f305de 0x87c18d8025002e)) (q (w 0x153c06582bd0156 0x5e10f8c3703e2 0x195c30e83190db1 0xc6436b40758dea) (w 0x2ae32a861b0de6 0x1d425b85610eca 0x34c1f680cb002e 0x2a7200bc1f30a9e))) (q (q (w 0x9411080170836 0xc3c57140178a9e 0x1d60d0863c804b 0xfa209dc45314d1) (w 0x24d41f682fd10b2 0x7cc0d388cb088e 0x35a09fc21f002e 0x2cea0cac38d1372)) (q (w 0x87c0f9813f083e 0x133c1be885c827f 0xb941dc89050f56 0x1c32083dd0096) (w 0x1b3a0f2c017022e 0x12d4257819514ba 0x19040f287bd031e 0x7c40f9811707ba))))) (q (q (q (q (w 0x35c10f8017000e 0x5a40f88017000e 0x5a402b801683cb 0xb940c781be80af) (w 0x88410f81f31676 0x21da172c0170342 0x9940d081c709ba 0xc72175c221002e)) (q (w 0x1334175804b007e 0xce40ca882d14ba 0x63c0ea84b5095e 0x4fc00381f103e6) (w 0x5c10f81e5019e 0xfe0b482e500ae 0xfc4198505037d 0x7c40f9805704ca))) (q (q (w 0x6840f280cf0442 0x35a01fc169002e 0x241202bc00307ba 0x1ecc00b413f86fa) (w 0x1f8409f86cc8343 0x6541b182ef0616 0x1c52e84b1095e 0x1c02b8982827f)) (q (w 0xfc0d981a1027e 0x7cc0f8821f002e 0x5243e88326802f 0x4fe61486e2807f) (w 0x2ada078c01701e1 0x3c60f980f1043a 0x5c0aacbed02a9 0xaac154831503ba)))) (q (q (q (w 0xa2c41b823f0006 0x5a20d0c2cf032b 0x18ba0d0c1a1106e 0x98c17084dd03a6) (w 0x320cac1950342 0x248c1f941a1875e 0x2ffc59441e5832a 0x7940b4837f00ae)) (q (w 0x88c0b2892302de 0x8fc0ca8225015e 0x7961d0847e832b 0x74c0b7823f081d) (w 0x137419487f8843b 0x8742a48168843f 0x10541f582988443 0xc03e81950442))) (q (q (w 0x5a4020821d07ba 0x2e41bb4041843a 0x87604f800c832b 0x18c2020c0410a11) (w 0x2eb4311860713b6 0x89a110c1491692 0x47c2eb4017802e 0x184443686b4823f)) (q (w 0x1154233423f8c92 0xb3e0ed84668533 0x148200bc0170445 0x7243bb42e18f3e) (w 0xbae163881a85cb 0xc8214cc41f0531 0x5a17ec2c1071a 0x35a185c175048e)))))))) (q (q (q (q (q (q (q (w 0x15c1dc430f8692 0x6863a881a0862b 0x22d2187c34f061d 0x92c153431b816e) (w 0xa344a1431d83ba 0xd5e1ee8584864b 0x1bb21b0c4571515 0x54c18e436b87ba)) (q (w 0xdfe5568aaa863b 0x28221c0c45115c1 0xaf41af439b849a 0xebe1f8892c86bf) (w 0x16a053c269014d 0x1eac406405b83ae 0x68c22c81c28767 0xfc624e865c879b))) (q (q (w 0x90201cc0d10071 0xb1c14143f3872a 0xd6c045848c87fb 0x203c06e8217040a) (w 0x151427f80b9046a 0x22e3cf85c90b16 0x1ee2102c92b06e9 0x2084322435b8392)) (q (w 0x19244ba864e87ff 0x108611a85ca882b 0xfa214c0af0bad 0x8ec3574443858e) (w 0x60c467444d8c1e 0x240058064889f 0xffe1ff865888c7 0x1bf2054c0a90d11)))) (q (q (q (w 0x11be34b86bd0466 0x192434589e70c21 0x75426e8a1c8917 0x12661198792891b) (w 0x127634a80c30ca5 0x128e34484bb0d31 0xaec15f845b00e1 0x86c274816a8967)) (q (w 0xbe4271416b8a8a 0x26041c6839107da 0x200c4f544c987ba 0x216422382bf07a2) (w 0x2ec26485bf08a2 0xac14844c98df6 0x219c49a84d9009a 0x2ec17c844b07a2))) (q (q (w 0x132425d80bb0422 0x2ec23486aa899f 0xf5455c802a89a7 0x6a449a402b8176) (w 0x133a271c2f90896 0x133e26484bb09a6 0x132425d82110175 0xd4450c85248423)) (q (w 0x12cc16a8009091a 0xf44451807107da 0x84415d82bf05f2 0x13741ee86470a7e) (w 0x2ec26484bb099e 0x13446b84e28423 0x2ec225893510ce 0x7140d4404d85f2))))) (q (q (q (q (w 0x2a7416a80070042 0x106c25a81850316 0x13741ee88a307da 0xbe42258935009a) (w 0x6a610880bb0576 0xb0c163845b0b65 0x12d4128837b144a 0x211c24a82c10846)) (q (w 0xcec0d482110176 0x4a20e2c3dd174e 0x164c1f28329050e 0xc1bd89db0e16) (w 0xf745d3833b0176 0xb240b542d58a7e 0x41c12e8105058e 0xf9445b88930b3e))) (q (q (w 0x12ec33586cb0186 0x5ae0e282d4820b 0xa8a0e2c47506e9 0xf8c2cf855b18be) (w 0x14fc14884d9077e 0x29ac4a683290392 0x111c1ec8681083a 0xac094846908a2)) (q (w 0x2ec10881a902d6 0x4a442c87ce8253 0x1a720b5c41d0576 0x12e436141a99416) (w 0x107419984108423 0x1c244f442c988a2 0x1cfa16ac45106c6 0x268c24883db062e)))) (q (q (q (w 0x114409482d5095a 0x14542a842d5883e 0x1040094317898e 0x182c094433389f6) (w 0x91c212842686a3 0xd441cc8391060e 0x2a7c3d58129091e 0xf5414843518252)) (q (w 0xd461a88363849a 0xd445a282ef0f61 0x132a1a8c1290f56 0xe44383437b816e) (w 0xb0c39485150666 0xbfc4be44258252 0xd442df803688b7 0x1454383833286a3))) (q (q (w 0x30408444698586 0x167c2888149017a 0x1014197803b07c6 0xb2435541098e72) (w 0xf6c08d81090be2 0x132c4cd82bb057a 0xf7419986610d42 0xa084c3bf06a2)) (q (w 0x30c5a481a91682 0x132c1ee8333015e 0xefc45683328237 0xd4408d899b07ba) (w 0xfac20989a68237 0x42408d851506ce 0xf7419984dd0746 0x1aaa084c12906a2)))))) (q (q (q (q (q (w 0x42608487ab02d6 0x171403e89910c71 0x21454681690916 0x2c54f8b0b085a) (w 0x7e41b1875d02ae 0xc1c115824d048e 0x182c38489b905e2 0xf7426e83bf07d6)) (q (w 0xf5424781e50212 0x79c3d5816b07a2 0x4a41a883a10ee2 0x268c20c872880fb) (w 0xddc31f82c30a2a 0x164c288879f113e 0x11e405b83e10b3e 0x4a41ee8333077e))) (q (q (w 0x266c26581090972 0xb52042c07d06a2 0x12d401b807d083a 0x426042807d04a2) (w 0x4241cc82d5006d 0x1f6203ec07d010a 0x1d340d480858186 0x22e40d441098996)) (q (w 0xd3c1dd80fd023a 0x1454265825100fa 0xda08dc1291706 0x46c00681a50702) (w 0x1c45c185150212 0xccc1cb83990252 0x9444dc82f9072a 0x266c44885dc80e3)))) (q (q (q (w 0xbe41da833d098e 0x4260948b8300fa 0xdc08dc1d70531 0x42619981090652) (w 0x47601b84490ecd 0xf9c23b8855062d 0x4a44aa833d087e 0x42408e83131366)) (q (w 0x94403883b50772 0xbe41ca833300fa 0x228426540719372 0x1d9c01b410981fa) (w 0x10ac26589090652 0x266c23c81090776 0x288428a83451276 0x1f40388371073a))) (q (q (w 0xc6426541098252 0x2b3c263807108f2 0x132a038c1290212 0x1fac1ab41099212) (w 0x1f409480710666 0x47621884de80e3 0xda0b5c9111335 0x79619781ed0592)) (q (w 0x10920b5c99b02d6 0x24cc19985150832 0xa66094807d00e2 0x24ec160816b82d6) (w 0x47617c8129023a 0x15d43cc837b06f1 0x1c4499833311f2 0xb0414c833d00fa))))) (q (q (q (q (w 0xbe4094811d068a 0x10343c442bb88f2 0x28ec25a8227098e 0x132a164c0710492) (w 0x2bc16481a90186 0x15d43cc85ad06f2 0xb0414c82bb11f2 0xccc08e833d068a)) (q (w 0x4a403e80711266 0x2dc1bb411d85f2 0x9242d884790b12 0x11a420681f907f6) (w 0x12c42568095098e 0xdbc1f383eb0906 0x5ac160893b0922 0xbe408e83ad0996))) (q (q (w 0x1f403889330666 0x107c01b411d8252 0x18ac25c863e82d7 0x132c0f289088533) (w 0x1f403889330666 0x124416041e58252 0x114423084ad0892 0x1c40948329006e)) (q (w 0x266c0b581e50212 0x1f403889330666 0x32084c4790252 0x204c4da840b02fe) (w 0x288c234845707d6 0x424161811d0772 0x476094807d00e2 0x47426e88d50a29)))) (q (q (q (w 0x1c449983330212 0xda084c12900fa 0x1c60848071024a 0x4260fc809f0775) (w 0x1fc09f818109e1 0x15c22e812f003a 0x89c14880af0776 0x704084804103ea)) (q (w 0xd74215842d0ee2 0x6240c9839d00ee 0xbbc255818f0836 0xf7419984dd1766) (w 0x238c22589b9088e 0x1c4247807d108e 0x4243b840578252 0x238c12384270856))) (q (q (w 0x1c403e8057168a 0xa7c35e407f8252 0x6641ba858b0ab6 0x934123807f067a) (w 0x26e402b8b450456 0x9cc47184470896 0x211c1ee83331766 0x4a4038848f00fa)) (q (w 0x8fc443858a80af 0x66407e833d06ea 0x109c21583b9076a 0x9cc115824d048e) (w 0xccc4dc80571766 0x238c2258847071a 0x1c403e8129091e 0x10ac42d82c080ff))))))) (q (q (q (q (q (q (w 0x1fc5a2807705de 0x123c42389b9071a 0x1c4471844b00ae 0x127202bc07d0252) (w 0x1c61ba8373058e 0xf841f2832d16dd 0x1f60eb882e80ef 0x21a03fc17302d9)) (q (w 0x5dc00b410983be 0x241ee8a96823b 0x1e3c2388374824b 0xfac05041298f3e) (w 0xcbc29e850c825f 0x12243ef416b8292 0xf94194876d0d86 0x174c253840d0d7a))) (q (q (w 0x1a2c36087db0b3e 0x1af20bfc6110e2a 0xb7c04441938eda 0x79606489388113) (w 0x1af454484470f19 0x15cc51a41f9864e 0x10142f981f9047f 0x115c54341f986e2)) (q (w 0xf741a48940849b 0xaee46383b48523 0xaee15d833d0bb9 0x228417a86110006) (w 0xcbc2f980631362 0x1e643bf85931136 0x51c285850d0e16 0x2a2435d86b50c92)))) (q (q (q (w 0x7c010824d0522 0xb5653985dc8593 0x177216fc57105ee 0xcac4d485750f32) (w 0x1a7c507810705be 0x1acc141868b10a6 0x8fc19342df8cc6 0xef41db82f5077e)) (q (w 0xcbc47d423f867a 0x184400180630be6 0x3f416f823f144a 0x192400e800f0592) (w 0xa4454486bb0d6a 0x1adc00f8021049a 0x6c602381b08043 0x9d411fc75f1409))) (q (q (w 0x1b0c164c02100d6 0x6c41de804b04ee 0x22c402b42df8042 0x2a24141868b0cba) (w 0xfdc1b886490042 0xcf41a7800d0d6e 0x6c601081b105be 0xbdc3bf83031351)) (q (w 0x40c5d685c70a1a 0x2f406084eb0ae2 0x198c35981030b72 0x1a2a16fc62d0c92) (w 0xb7c34f88570506 0x12c1de833d1512 0xdc432480350092 0x1eaa01ac1b107ee))))) (q (q (q (q (w 0xb2436186b703f2 0xedc1de83bf05ea 0x8401a800d069e 0xefc1f086b6806b) (w 0x1c2c17a85931446 0x2a2434f8bad0b8e 0x18b41fb83710c92 0x11c0068115001a)) (q (w 0x840d8803501fa 0x1a7c0628210806b 0xca435e811503b6 0x226c006806b00ca) (w 0x1adc32480fd008e 0x31436140498042 0xc2f984b903b6 0x1844194832f0d7a))) (q (q (w 0x1adc08188a11136 0x6c61b883f71512 0x26a420683290325 0x5842d6877f07f6) (w 0x17542ae850b0a1a 0x1acc36184bd0a36 0xdc41fb8a890cc6 0x7e643986b68327)) (q (w 0x1d3c0a484290d15 0x64c1e481f88423 0x18b40d8869f0422 0xd435b864908d6) (w 0x103420885f28327 0xa5c194832f0d7a 0x7e43bf83c11352 0x43c10887790a1a)))) (q (q (q (w 0x1acc35c846b0d3e 0x2a2435b84dd0042 0xa1a087c37107ee 0x12e436186bd11fa) (w 0xd435b8649021e 0x5cc03540358326 0x115c1f58817150a 0x841b880350d76)) (q (w 0x1c542e586b6806b 0x120c02b84870d82 0x79448d823f0bd6 0x12c1df806b001a) (w 0x1245a7883d076e 0xd435a83dd0692 0x1d7456340218042 0x288456782c0806b))) (q (q (w 0xcdc51f89168093 0x6da087c2e90692 0xb0c0ca4193839e 0x7e60e983cc8363) (w 0xaa455e82890b1d 0x220c385822b0b26 0x77c02086990292 0x30c34286d88423)) (q (w 0x195c02086990422 0x84637d81e70dca 0x1ea103c167040d 0x2af4103407b82a6) (w 0x142c27781dd0436 0x8ac11a87010a52 0x1ec30e80b513ce 0x1a0c04d80950422)))))) (q (q (q (q (q (w 0x195c0f380410d32 0x275c11a87a280f7 0x1ec0fe4207816a 0xc3f9407b8082) (w 0xa5e06186d88423 0x1b6428889db0cad 0xb261f086850b3e 0xefc1e489950e05)) (q (w 0x1bec30e86e50592 0x1ec283863b0422 0xca45b483de80f7 0x2ec2c983e50df6) (w 0x10434c85290e16 0x92c18087c28423 0x2eb438585930df6 0xc356802b0c76))) (q (q (w 0x1ec32b82110c3a 0x544428407b8dca 0xb2c40f4211851e 0xefc31a8703088e) (w 0x130c56687028593 0x172c506848704e6 0x187411d86fb0592 0xd6203dc07b0d7e)) (q (w 0x2a74194816501d2 0x164c161841307ca 0xc643858a250dea 0x1b6432b80b713b6) (w 0x1a0c37d845112f2 0x1b9403d87010c3a 0xbd41df88f680f7 0x16fa074c3bd076e)))) (q (q (q (w 0x1ee37d807b0006 0x1d1a165ca1f0d59 0x862011c023003a 0xeac26c42df846a) (w 0xbbe3a2875885d3 0x10e417a85770cad 0x1ec22a841707da 0x111c54a80c50652)) (q (w 0x12e4381807b03ae 0xc4e1248224860f 0x1a6218bc25300ad 0x1ec28e83dd052e) (w 0x1ab418386fa852f 0x1bea183c07b0346 0x1ea19bc07b10f6 0x11021a8c4dd151a))) (q (q (w 0x1bd41f682c70d46 0xa1418384dd066e 0x97450286ac860f 0x1a64277821b03ce) (w 0xa5c0a4851d0a16 0x137403d81c102ca 0x1c0219bc30701fa 0x1ab402b825916a2)) (q (w 0x1c2c34c81a30aa6 0x1ec0de8149081e 0x126438041bd860e 0x1ab402b825904ba) (w 0x1ec28e83cd0d32 0x255c35f8337037a 0xa120a6c307029a 0xa5c0a641bd8186))))) (q (q (q (q (w 0x6f45a08698829b 0x1ff20dec07b015e 0x1a64546888304ba 0x53411581bd048a) (w 0x180418384dd00f6 0x1ec0d18350829b 0x6f618381030d5a 0x7040f3847b0291)) (q (w 0x30c142c1a3140a 0x123400687ef0d32 0x137403d87e701fa 0x40c35683dd0db2) (w 0x53431d81bd060e 0xf7c4c4414d8c02 0x1b940a6806d052e 0x536197898880db))) (q (q (w 0xa5c0a681d50c01 0x1b40dec6e500f6 0x1ec12c82ca80db 0x1ab214bc27301fa) (w 0x84435f40ad815a 0x41431d82a507be 0x287c356810304ba 0x14741ee86990db2)) (q (w 0xc1c07e807b0366 0x1a62082c61d0dca 0x412108c0410a52 0x416183829700da) (w 0x1e4c02b81e71409 0x20cc34c80b50462 0x187418380fd00f6 0x1bea14bc1bd00da)))) (q (q (q (w 0x1c04506823b0592 0x1b430e86e5052e 0x2b2164c10504e6 0xb2435f828b051e) (w 0x2ec056c307020a 0xa2463d863a820b 0x2b438186e5020a 0x18740208699016a)) (q (w 0x13041f0410580da 0x1c2c38f8593094a 0x84411587010a16 0x1ec08282a91636) (w 0x6f4036861d0dca 0x2ea082c0ad0e06 0xc1c07e807b143e 0x8ec31a41bd815a))) (q (q (w 0xa5c3808211941a 0x41435f81bd04e6 0x1b430e80ad0e06 0x105c589406d8dca) (w 0x75c26e805b10f6 0x235c036865680b7 0x21ec35e406d80f6 0x19d41ec80410346)) (q (w 0x6441fa407b8082 0x1ec0be8361031e 0x28b203dc0410cea 0x1b2056c3eb12d6) (w 0x6f61618105849a 0x2c72126ca4700d9 0x242a147c1d30516 0x2b0214bc4a50e6a))))))))) (q (q (q (q (q (q (q (q (w 0xa2c4288ac703ba 0x21443fb826c8593 0xb2e56381dd0516 0xb2c041826917b5) (w 0xd416487d7139a 0x220a01ac28b0082 0x1862134c1e90ff6 0x9a45a58167046a)) (q (w 0x8ac5aa42698fd2 0x142c154816709de 0x9a40a481c90de6 0xa72134c0410caa) (w 0x2fec285819709de 0x1a5a14ec1670292 0x5a40cc828b04d2 0x1040098035051e))) (q (q (w 0xb260c0814284d3 0xb2e30d80b90d2d 0x12a2183c0410331 0x8d410c85430b12) (w 0x299437086910c2e 0x4c01a81690dce 0xcde183828f0082 0xa2c37b823503fd)) (q (w 0x86411a845e83ff 0x162c28885450a52 0x7fc0b382c706ee 0x4c01a826902d2) (w 0xcdc183828f0082 0x186414e860883ff 0xa3c0b4828b03fe 0xc6432241ff860e)))) (q (q (q (w 0x7fc34a860d0026 0xcbc44941ff8082 0xca40844269858e 0x1c2c34b859307ca) (w 0x1a440cc86450292 0x196214ec1ff0082 0x3f446686090412 0x151410b81e704da)) (q (w 0xb0c1bb858b0a22 0x273453e842d080e 0x64422b836100da 0x774154822b030a) (w 0x4c0cc80410516 0xa740ff8041006a 0xa2c428803502aa 0x1b8c44d8654806b))) (q (q (w 0xaac0a980fd027e 0x77c01a828b0496 0x55601a824b157a 0x5a4020854b0d2d) (w 0x72432a872d032e 0x92c55e815503be 0x104009828f006a 0x556242806c806b)) (q (w 0x1b20ffc1790019 0xe34339428f8ee2 0x1d603a86fc853b 0xaae061883d0db5) (w 0xc1e0e081d70df9 0xaac19bc7a50291 0x1a6c32c827103ce 0x60c0e1804b02ca))))) (q (q (q (q (w 0x12e22c830710ae 0x60e0e48a830df9 0x30c0e1cb4f0db5 0x6fc0c1801d0eee) (w 0x9cc42b869b02e2 0x2bc0e1418384de 0x154c38581490e9e 0x9cc0c181c90542)) (q (w 0x215c137869b0cb2 0x5c441c41838d82 0x12c3af818303a6 0x18f437e404b84e2) (w 0x60e004804b03fa 0x6fe0c18a330019 0x1b6c06181d50509 0xdac086865900ca))) (q (q (w 0x2aac21d845909a2 0x7c434d804b07da 0x8f40df8183001a 0x12e138804b07da) (w 0x118c0118a4f03f9 0x2a34086827100ca 0x5cc0c7836108b2 0x68c0258ae703aa)) (q (w 0x60c03a89bc8307 0x2b9c0b9818f06c2 0xcc2025c1a30096 0x1d637e804b04ca) (w 0x7240e985db0d81 0x116432c84631252 0x9ac139804b01fa 0x272203ac1a300ea)))) (q (q (q (w 0x12c023807500c6 0x12e4e9806c808f 0xe4a03ac12500d9 0x56c095412589ba) (w 0x1f2095c15d02be 0x1f14036415b848a 0x57e1a4806c82bb 0x1b20c1c48100d9)) (q (w 0x120c03641bf88fe 0x9961f5806c8387 0x1b2142c46b092d 0x11f403642ab8ebe) (w 0xcc623b806c860f 0x1b20fec46b03f9 0xd0c03643498926 0xd161a2806c8687))) (q (q (w 0x1b21a7c34f00d9 0x11ac0fd41f383e6 0xd46248806c83f7 0x1b20fbc1f700d9) (w 0x20f403641f583ea 0xd8e23583ec86bb 0x1b21b7c87d00d9 0x23bc036437190d2)) (q (w 0xdee4ac806c86f3 0x1b21c9c72900d9 0x19fc0364397921e 0xe8623589708733) (w 0x1b21e4c62700d9 0x292c03643d99436 0xfae533806c87bf 0x1b216cc46b05b1)))))) (q (q (q (q (q (w 0x11ac52e43ed945e 0x101e514806c87eb 0x1b2205ca8100d9 0x904036436786ce) (w 0x103e58b806c8483 0x29f2208cb2b00d9 0x2d9c036441988d6 0x1096522806c883b)) (q (w 0x1b2028c05100d9 0x11ac49a4427969e 0xdfe235837e8853 0x1b2218c46b1399) (w 0x11ac1b6416382c6 0x10e6440806c86db 0x2aba05dc46b0175 0x175c036443b88d6))) (q (q (w 0x11064ea806c887f 0x1b219dc46b0675 0xd5c03640a18142 0x112642b806c86af) (w 0x1b21b0c36100d9 0x11ac019445593c6 0x6860d0806c8067 0x217a1f9c3f300d9)) (q (w 0x47c036445d88d6 0xc3e187806c823f 0x128a026c46b0099 0x11ac015445f88d6) (w 0x116e22d806c8057 0x1b2097c12f00d9 0x8403640498092 0x8fe11f806c8043)))) (q (q (q (w 0x1b2230c90700d9 0x43c036446990ca 0x20e2358082821f 0x1b2148c29100d9) (w 0x1d24355406d815a 0x68c16c823e815b 0x11ae3d2814a847f 0xe8223bc2f90851)) (q (w 0xafe15f82f907a2 0x5460a8828910a1 0xe1216ec0fd05b9 0x252c2dd438587ba) (w 0x11ee52b88de8743 0x934050809b084d 0xbe41ab40a187be 0x2164457869c87bf))) (q (q (w 0x52438586970b26 0xf745628629015e 0xf7c348815f0c8a 0xb0c2e343df8482) (w 0xbd432283df0716 0x57c1db80fd06ae 0x21640d443df87ba 0x9041ab82f90d2e)) (q (w 0xd9448f43df87be 0xe2c23481c305c6 0xf7c0068099013e 0xf741ab83b7009e) (w 0x2714213404f82be 0xf842cf85110756 0x191402783bf0d22 0xb8c4c6835c85c7))))) (q (q (q (q (w 0xf842cf85110c8a 0x13e02783bf0d22 0x1a5a171c2c3007d 0x6141f443df88a2) (w 0x1e6c0a3413b8276 0x1ebc507857d0122 0x1a72048c0c10ad2 0xd4c1e082c1133e)) (q (w 0xf9418283290122 0x197c34983e11182 0x25ac02780130d1a 0xe84160409184ca) (w 0x9944b58447072e 0x103415e83668743 0x121c1d084a106f2 0x1c7c1b9833d0872))) (q (q (w 0x2442c985970f3e 0x994036813b0d36 0x19c2036c04f0026 0x78c0ed868b111e) (w 0xcbc06285ef0392 0x1a540d488fb0652 0xf7c344869700da 0x1b6348804f0026)) (q (w 0x1a5408281890725 0x4c03682c3058e 0x16dc4b1406d809e 0x1f3416786fe8123) (w 0x1ea082c32915da 0x1dec5a8413b80ce 0x2252167c4c3057b 0x1f9209bc14f026e)))) (q (q (q (w 0x4441c78059029e 0x1c06a80d901ca 0x63415740598082 0x1c06a80eb029e) (w 0x92c07d40e58082 0x1c06a814f01ca 0x4da072c0590082 0x4cc18a4045808a)) (q (w 0xe0c17940eb800e 0x3ac09e89a30672 0x63c18e80e1008a 0x38c15381d30006) (w 0x39402c80d9029e 0x116020800701aa 0x53c2e180031571 0x4d4020800701aa))) (q (q (w 0x11608880e5008a 0x354022814f05b5 0x2aa2022c041000e 0x2e416f4059871a) (w 0x38e24381c281c3 0x37a072c2310ea9 0x22618280dd0112 0x151a075c487101d)) (q (w 0x16a07dc6c50186 0x9cc177411187ba 0x8cc1518b510392 0xacc1588a728267) (w 0xadc1588810826b 0x15d42d684570d8e 0x4de15982b1064e 0xc3258199007d))))))) (q (q (q (q (q (q (w 0x137a09ec2b30562 0x83c33b813d026e 0x4f409b8978827b 0x3ec32541378cee) (w 0xad4158837281f7 0xf7446b8136827b 0x15d43cc80fa826f 0xac409b82b3064e)) (q (w 0x4de17c8a5281f7 0x192c15982b11039 0x109c057803e831b 0xacc158864b031a) (w 0x184c05b803e831b 0xfe15982b10006 0x63436281350279 0xf7409a8546827b))) (q (q (w 0x1a840d1876a826b 0x4f407d868d0976 0x1b1207dc135015e 0x3ec32583dd007e) (w 0x3ee2e8800c807f 0xfe01f85bf0d91 0x3ee0bd823d01f5 0x4d637480350d6d)) (q (w 0x2c601f80b10165 0x136a059c27b08c9 0x51a09ec36507ae 0x1cc355417b8e36) (w 0xa8405388aa831b 0x8ac2a98223044e 0x7240a3817b0e16 0x6cc03d81a30382)))) (q (q (q (w 0x63203dc45902fa 0x4442e640a78976 0x9cc43f8ab282f7 0x63e0dc82a102ca) (w 0xd6402a801506fd 0x1174374898b0652 0x115c25b8b890dba 0x83200ac1b30006)) (q (w 0x25a411b827d014a 0x11b423a83550282 0x2dc195832d116a 0x186c37183e507c2) (w 0x12dc00a86eb0dae 0xfc0d980030b26 0x12dc34286fe80ab 0xd2c0688a40814b))) (q (q (w 0x288c08c40398072 0x55c38940d18772 0x11da08cc75b0e4a 0x26b421441418896) (w 0x83620d83608367 0xae2111c4dd0f7d 0xf7426e823784ca 0x89c0cc42a3883e)) (q (w 0x211420442a7815e 0x106c26e824702ee 0xabe26e839a82ef 0x60a158c2650815) (w 0x5941328361171e 0x1c7c10b821903ce 0x124166418389de 0xe2a159c3dd0582))))) (q (q (q (q (w 0xad61ee82d302be 0x1241598343070d 0x874126404987ba 0x1241868051084e) (w 0x1261328457056a 0x193a10ec1a71195 0xc2b582211672 0x1b82110c3dd0666)) (q (w 0x1b8c02d8287190a 0x266c0a3850d0efe 0x193c35286330206 0x16e00183dd0666) (w 0x9364d487ed1135 0x4fc1ee83330b32 0xad647d86528567 0x4fc1ee83330566))) (q (q (w 0xacc132807e8567 0x1fe02d800307ba 0xade00182450875 0x1fc02d84f90675) (w 0x15cc0bd824c80ff 0xad2126c3e50b26 0x936126833b11ca 0xccc02d807f0006)) (q (w 0xe840f642b587ba 0x17ba15cc4dd0a3e 0xb1c45c81431462 0x17a408182b90bfa) (w 0xad4577832f0be2 0x16c00183dd0666 0xcfc311405b80fe 0x5245d68b4880ff)))) (q (q (q (w 0xae654d864e856b 0xb3635b823b1051 0x79c0f580e30949 0x1043488207046a) (w 0x15e42a9833d059a 0x1b9c081870b116a 0xf9435286330292 0xccc15c80b700ae)) (q (w 0x14641d040e387ba 0x40c49786e11336 0xccc05b86a50c66 0xae4071832f027e) (w 0x882071c3dd09ba 0xcbc16882b3049a 0x1fc15a864f0c8e 0x167c2c985110ae6))) (q (q (w 0x1fe1ee805b0666 0x1fc0718a9b0c2d 0x2ec44b1407f80b6 0xcb419986030952) (w 0x158c2db8057116e 0xf841df80430786 0xcac38f87990b26 0x142c385813f065a)) (q (w 0x40c05b8533116e 0x17c42f485fb0bce 0x16c03f85f90bca 0x10e01f83dd0666) (w 0x91c4d58189002d 0x1b8c165827880b7 0x8340bc83ec80ff 0x38e02b81a704ca)))))) (q (q (q (q (q (w 0x5e61df83e10dc5 0x23a0f5c42f04fd 0x116c11d80ad1062 0x1af432a80570dfa) (w 0x260c0d381b2815b 0x160c121811705fe 0x6cc23080ac8367 0x1e4057804107ba)) (q (w 0x10fc03cc0cf0c36 0x163432183ca815b 0xcac139853b141a 0x10ac45484db065a) (w 0xd4c1ec83650c36 0xbd417c82c1071e 0x1eac41182c30dc6 0x12e4234886b0716))) (q (q (w 0x1aac01b843d0dfa 0xf7437580ad00ae 0xfc03c80410d7a 0xb0c4128654815b) (w 0x21ac1c58a391046 0x30a402f89dc819f 0x7ac0c587c9142e 0xbc1b682f10dc6)) (q (w 0xb0417e87630642 0x1e402082f505f2 0xf740d9854f0b06 0xea20f5c0ad0486) (w 0x4c41dc88790616 0xd040d9854f03d6 0x1e42c18243019e 0x802067c0ad07ba)))) (q (q (q (w 0x167c0c5805f13be 0xc8401783e105e2 0x1eac1e886e30ec6 0x10435e83bf07aa) (w 0x89c067807302d2 0x6cc2a7858300f2 0x5d4056824307ba 0x90c1ee81b30a9e)) (q (w 0xbf408c40cf815a 0x6ec2ff81970282 0xe2432a84f7042a 0x20fc013801f0682) (w 0x6cc02086bd0032 0xc94039816907ba 0x8ac11481650b06 0x2b412180cf044a))) (q (q (w 0x45401c401980f2 0x90c0d98019001a 0x11ea00cc3dd015a 0x574132844b06f6) (w 0x82c1d7401f88ae 0x99453b40278396 0x228201cc1a708ae 0x26439e40738302)) (q (w 0x4541214079813e 0x2b604c8074813f 0x1b5a067c0c30951 0x142c3cc80cf00ea) (w 0x195404c80fd028e 0x27c03c86970de6 0x1d608a8243025e 0xe4437e84210dc5))))) (q (q (q (q (w 0x172c3714079877e 0x1bf411a83bf0dfa 0x70c24380570c36 0xedc21380c90136) (w 0xda04fc34f00ea 0x3261a7807504ee 0x32431c8873113d 0x1d41db83bf0dc6)) (q (w 0x195406186ab069e 0x27e34b809f0dae 0xa3c371826500dd 0x7d42208009006e) (w 0x9c2037c34f013e 0x241558155086e 0x1d41a783bd00de 0x289430d406f8016))) (q (q (w 0x38c50281810006 0x12c32a83dd0dae 0x2400582ab00ea 0x213c59b409f80de) (w 0x101c0e1809f0193 0x2415581550096 0x27e1a780750016 0x2324067cae50085)) (q (w 0x8ac23782350c36 0x1a5c14b86970dfa 0x195436b81e703ea 0x1bc1ee80570dfa) (w 0x38e04f8037090e 0x5a430d8b8508dd 0x30c440784a50c72 0x14442d785c9113e)))) (q (q (q (w 0x12a42c585870f3e 0xf9c37e820f0186 0x8ec156861a8233 0x10435e800b0456) (w 0xefc4b284d88263 0x4c444485cb04e6 0x46434b80410d7a 0x38c0aa82650de6)) (q (w 0x1b5c1a78075090e 0xdc35586550dc6 0xf7404f80570dfa 0x127c1fd40e380de) (w 0x161c2a285af1216 0x30c08c84a90b16 0xf9c37981810d2e 0x6fc21c81e703ea))) (q (q (w 0x15c37e80e30386 0x1b5c32a809f0d56 0x1be1a7806f07ba 0x1bc04fc0350b05) (w 0x1bc23781fb07ba 0x11b425240e3841e 0x1e3c2c485c914e2 0x1bf4071890b0a86)) (q (w 0x1b5c32a81e700de 0x303c36b40e387ba 0x27c121411987ba 0x160c0d18140813f) (w 0x1af4118861b0006 0x46403783dd013e 0x186c4dc824303ce 0x12c404f86bd0462)))))))) (q (q (q (q (q (q (w 0x1bc07181190456 0x90a04fc3dd03ce 0x1bc04f86970a9e 0x1ba04fc0090016) (w 0x290416b41318486 0x5761398b5082ab 0x20ac004891b1081 0x1d4051800b10ee)) (q (w 0x27ca0bac131013e 0xaf430d86fd1372 0x1a5c2188273054a 0x98c21784d48367) (w 0xef443b81e70366 0x160c35e86e3077e 0xd437184050bfe 0xbd40ba86d70b06))) (q (q (w 0x20ac0f883bd077e 0x246c051809f0262 0x1d40058009012a 0x10d426f409580de) (w 0x1d41de8271013f 0x26041f84131812a 0x1fa0bac2bd0d2e 0x5d437e80330f76)) (q (w 0x241768273074e 0x1b5c04e809500de 0x219c1a382c10696 0xefc176407f80ea) (w 0x9c413686e300fe 0xd2c01a86bd012a 0x1bc2c180750262 0x1c2c02a818080ff)))) (q (q (q (w 0x276c51281c90396 0x195430d86bd0536 0xf7400187b70dae 0x160c502816900fe) (w 0x15604a806f00ea 0x28c03a809f0779 0x72415486bc80ff 0x186c0f4822b02b2)) (q (w 0xc32a81990232 0x2400585d90d2e 0x5a4137819703ce 0x1d4137807f00ea) (w 0x246c1ee815480ff 0x27e05180090016 0x1d404f8a1f00fd 0x262a03fc07504da))) (q (q (w 0x186c0e485c50102 0x1ac0ab80250536 0xeec00186d70caa 0x1b8c35e83b706d6) (w 0xa3414583f502d2 0x242c18055140a 0x1d403f806f0016 0x186c04b8696804b)) (q (w 0x1bca035c0030e7a 0x186c05b84431302 0xee416082f50066 0x281436b806b057e) (w 0xfd414286bd0caa 0x1d42c180550516 0x27403f827300de 0x9601283470696))))) (q (q (q (q (w 0x8c425a89b90c35 0x133434086bd0846 0x8ac2c181410516 0x1a5c1db80e30232) (w 0x2542a7826307ea 0x1fc01281e70146 0x1bc03a800b0012 0xce0378243004b)) (q (w 0x137a02acbe316a1 0xfc002406b823e 0x1be01f84e8800b 0x1eba03ac03f09d5) (w 0xfc507407f807e 0x25601f849a8103 0x2daa04bc03f01fd 0xfc0db409d807e))) (q (q (w 0x1de01f8076813f 0x222051c03f0325 0x44c224403f807e 0x38e17d89048113) (w 0x3401c81a7003d 0x38a00fc1f705a6 0x9c201cc38f06fa 0xe141a68051003e)) (q (w 0x2c06a803902be 0x32005c04107ba 0x2e005801f8066 0x7c1a6805104e1) (w 0x1cb41af83da8073 0xd3402883b710ee 0x7c0fb804502be 0x2e1ee800b0072)))) (q (q (q (w 0x2c01cc34d084d 0xd5c18881ac8017 0x22742ff81530216 0x904148838f0dc6) (w 0xf740af838b0036 0x135c1a4839e8037 0x1bfc1df828b0732 0x57c1ee88af07c2)) (q (w 0x164c371800b0482 0x6c30d89d70e16 0x6e00580410d2e 0xe6426b80eb0df9) (w 0xf8437f83bf0516 0x1c7c2c986e3115e 0x51430d850b0e16 0x90400d80af019a))) (q (q (w 0x2c02086970c72 0x6e32a811301fa 0x70c2a281e7042d 0x1e41f084870b3e) (w 0x186c37186fd046a 0x3341df88ff00b2 0x109c1db8877015e 0x6c0af8241077a)) (q (w 0x10434b800b0012 0xefc58a400b87ba 0x109c1db80af0037 0xf82022c15f07ba) (w 0x13f42c980dd0242 0x2e844eb850b0e16 0x8a202cc231016a 0x209a03cc1f301a6)))))) (q (q (q (q (w 0x1cdc16186ff07a2 0x3341c7846f0716 0x16430d802f07e6 0x11407e81130c72) (w 0x904371800b0d7a 0x57c41f80790d2e 0xe12005c65507ba 0x195406a838f05c6)) (q (w 0x2bc02882f50892 0xe400683bd10ee 0x57c1ee800b069a 0x94c199400b8066) (w 0x11602080668073 0x4ea028c3dd08d1 0xf740b140598082 0x1e61ee810e80cf))) (q (q (w 0xda066c3ff0829 0x1884129800300fa 0x8ac02086c30476 0x1c1449b8148806f) (w 0x15c03ec329016e 0x10436184dd0dfe 0x2dc4c483330c42 0x35612983330c42)) (q (w 0x1fbc00680f101b5 0x37600182490e9a 0x37606e83170d61 0x1f341ac835b0811) (w 0xca416182c70dfe 0x18844c58a250ac2 0x1ba426e81690006 0x1b7432d869d0186)))) (q (q (q (w 0x13740828c2281c7 0x7541e640eb87ee 0x1b74075856081e3 0x2fa42c540eb8cb6) (w 0x1a7457b808481ff 0x38c4df80ea820b 0x1bfa085c6e90d3a 0x42c4dc81a30702)) (q (w 0x15c07180eb020a 0x196c1ee86dd0d3a 0x5dc2b040e38dd2 0x3761ee80e301ba) (w 0x18844c5807d0dfd 0x1ba436e84dd0006 0x262c03e818c81c7 0x1b7426e862101aa))) (w 0x2d0403ec0410d86 0x10436180e30dd2 0x3561ee865b01ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14966702233),(2,1787947744971800582),(5,131955825270898),(9,14362787926),(10,68460130415633351167406597780269293599),(11,1121499123901980838),(12,16107888823),(13,121502544683030),(15,16107257990),(16,105562713768000),(17,102816082485383),(18,16107659411),(19,2373301921865760393546729519439906),(21,122058274218099),(23,999917328266371207),(24,121506505072786),(25,1966227),(26,139102583791803),(27,76170554707805422116888633),(28,14362001467),(30,8191345276106266869906),(31,381132868187863046879576413756217935085574),(32,1581239),(33,122608030023824),(34,122607827943471),(35,1116995523670302840),(36,127008022642802),(37,842266599142613106),(38,122059549524083),(39,118209714733110),(40,118761685434482),(41,1139547610426065079),(42,4464503914743447609375),(43,2039994),(44,127008559784000),(45,136903694704823),(46,1139547611298930919),(51,1040454121751101554),(52,139103389196475),(53,999901933895573618),(54,6863008513227921547287),(55,1823976541990764550),(56,1540357528612429906),(57,8855473031125716385817),(58,1841990940500246534),(59,1837662170403078241),(60,118211526918258),(61,8523238035801189376026),(62,41875712456992497415660591066697703455),(63,1747451636638908488),(64,15089702383366206349318),(65,116010692010099),(66,47833453879327),(67,132506654998704),(68,842273747042017394),(69,849264348114804446113095409689),(71,2398346976348290105366),(72,14906662631545447956552),(74,930968390707639553604031447112),(75,15089589791726120427526),(78,14942425704640249831496),(79,130869909614858717284810783),(80,1017931725769457778),(81,130869909614858166656557073),(82,16913195123),(83,131953677688947),(84,9150449853955188408377),(85,131956832125080),(86,1035946122198278258),(88,15089589791725851959306),(89,8892402629995918655633),(93,16912957555),(95,2398342468351690096671),(98,139104395854000),(100,74962440743135703331070106),(102,9150449851750125371422),(103,1004408832259227801),(104,8191345271708220358794),(106,1135029713926013052),(109,102816284008587),(110,138555177033852),(112,11437526309087280939033),(113,623996741428859488418541346847),(114,292764214899236889),(115,1121528813332930705),(116,999914576332726352),(118,1441254696840339512),(119,139101979762863),(120,102816082436238),(121,292764215570325529),(124,213864340357195),(125,1017916332405285031),(127,188572083085343),(132,132506654998721),(134,12550791310),(136,132506655121583),(141,136905372598447),(142,1121523313359126711),(145,436896998114328598),(146,8523400165387843002538),(148,124825907931285499985453078),(149,30239724167190),(151,127003996086386),(153,11807055750379109621815),(154,963873132916768832),(155,8781668105313957822602),(156,10589570629969407123512),(158,9335115470120399896733),(159,16107307089),(161,391851652568793110),(166,53328394502161),(168,106115422724241),(173,1085490118025142425),(174,1441255792728088631),(175,14430134386),(176,23757471843),(180,1425454),(181,3800466176178858934289),(182,8523413698179507806374),(187,1121523315775291575),(188,23624286429),(189,16175128751),(191,614076294640189571752417296415),(192,131956831084615),(193,127247965455200005283831830),(199,6491118865425713389594492801515567),(202,1540278906014588953),(204,117659959230487),(206,1085498366912831664),(207,1342104577746755594),(208,6936818045460558168178),(212,138550948839478),(215,25300295702),(216,1540340479806595097),(218,100615582834826),(222,127004734013511),(226,1540294300318195734),(232,1080990360244838425),(242,118207768879242),(246,138550948528144),(247,11289920815357093109778),(249,102816619585650),(250,100617327632498),(252,106115422871694),(254,100067571810419),(255,127004801384586),(257,1139543212044017839),(258,626464155262985147793197694998),(260,4464630027627306311705),(264,4612231007312976248857),(265,1693419987324641335),(270,1139543212044017803),(271,1062972119417757726),(273,1004405533053411494),(283,9187550532977523605618),(286,15168037003),(287,56523997470041351178502278),(295,1121502422637977753),(298,107295856132375647535620130),(304,9150404801458388541468),(306,15504007282),(308,463924093771759633),(314,105565599539264),(315,1139532765609566362),(317,132505379938449),(320,3800470679780097130543),(321,391858252256043039),(323,16980517072),(329,105565599457344),(330,138552827338838),(332,138550948626460),(334,1139547609352470712),(337,1121528813870375026),(339,963871486468358167),(341,842271545871089778),(343,136905372721345),(344,1135043461042815090),(347,1004404983767179379),(349,106398090698943959571112023),(354,53332153016342),(356,8855473031125716385814),(359,37783396501997488311902263),(362,463918595878502470),(363,8486502191235264069766),(364,6899902032168378056819),(366,120959835725851),(368,1860050975252471830),(370,797172872199266326),(371,1044936280431984679),(372,1139540461721452699),(373,8191345217275750178847),(375,139104395690160),(379,181424519471114),(384,1085473625417654417),(387,124808731189362),(388,124258371461295),(389,136901748514951),(391,950343094393421938),(393,1121496924475826326),(396,56630687555609),(397,47834258989081),(402,139100771729565),(408,134705409843314),(409,14362820694),(410,594272881453273220781851115656),(411,247725469846462486),(413,12483190814),(418,14295916658),(420,139104664330354),(424,136905641074802),(427,120960709116018),(430,118211057238130),(433,15436898419),(436,9298275991627162722397),(439,1017928977057505394),(440,1017935575871864946),(448,16174915754),(455,119311441690777),(459,139104060350578),(464,1139543212849684594),(466,1139543212044009646),(473,9335052415876452712479),(482,136905372598448),(484,9335137989767670087794),(486,102816149790862),(487,12416573610),(501,9335052412577918435442),(503,1139547057717338269),(504,8486502173637977514081),(510,463918595878346783),(511,1116998272918429726),(513,8781695141208057888977),(519,842274297670410354),(520,842274297670066290),(524,1139547061005811827),(526,1098993770350174322),(530,8338874179505261527154),(531,118207835979890),(532,129755929460851),(537,6789108968389319221393),(540,134155922456690),(543,102816619348082),(544,124257096065138),(546,1139547609419432119),(550,9150422813657874776121),(551,12282372246),(554,846779546565034098),(558,138548666589208),(559,102266796138550),(560,102816619257970),(561,9866182799),(565,2029367048982220718102),(567,1117024661869609017),(568,93696068076206599713513494),(572,138550948593688),(596,188023401275414),(606,224308694499386),(611,138553901662310),(613,16912957470),(624,4612231007314788196408),(626,1747451634491162658),(627,282280554242613596177798807570),(630,1842027226665943074),(631,3449143),(639,3547417),(640,37783396411907901162250262),(643,106115422896285),(647,1116998272918749241),(648,3547423),(649,126449676247070),(650,1135033562417520711),(652,12483190880),(655,102264246001680),(656,1540295401709166614),(657,3186987),(659,102264782872600),(660,157233854013465),(661,139104395665583),(663,3481903),(666,3186995),(668,10588822942266880737311),(674,3547447),(685,3547457),(690,1441187618846343197),(697,3383631),(703,9187564047075007463600),(704,12282175623),(705,16913399923),(711,1585405617769676897),(717,3514721),(718,1071953480082833547),(721,126456320385126),(724,3383655),(725,9298023807094151676058),(726,3449191),(730,136351925076083),(735,1974494),(738,1080969473349263407),(739,40686628102170),(741,544999333096554552),(742,16175128798),(750,188023401275474),(752,72846562344924362912047160),(753,3579060207452397428761),(758,9335137990867450216649),(762,96768768483467),(794,563016480116449336),(808,1080990366620311591),(829,1121528814340014225),(834,1974487),(835,1139547061341593814),(849,111605128093722),(901,3383583),(902,2629919),(906,1116998272919207993),(908,2941215),(910,1072112597870639041122626953241),(911,3449209),(912,29058392086),(915,999917878961627271),(917,3383599),(919,544999333096456248),(920,589329282504743856253903773718),(923,563003284097794077),(926,12282380438),(928,1139516821147631786),(930,139104395796656),(931,102816082608270),(933,252231818252902422),(934,828762948495417479),(935,157236001693727),(937,157783073046566),(939,1116992773347090489),(947,136905372827856),(949,1004403333963006102),(950,139104396050640),(953,1139543212849643722),(955,292766964349394966),(959,3481935),(961,8781474434036232544391),(963,3800277004654618165270),(966,1085497268072161425),(969,2398346976349900914710),(970,1544765462205054998),(971,8486466144289054720050),(972,3449175),(974,157785757630486),(975,3383639),(976,1040432130444902538),(981,16980353224),(982,2892119),(987,1139516821147631770),(989,136901480038550),(997,117657945956491),(1002,76472675202989018623189014),(1004,47833453682710),(1006,138550747488286),(1009,292764765326139414),(1011,8781492448984833335435),(1012,216198623187427350),(1014,1035930179346415643),(1016,1085498366644265136),(1023,76472675203001115532845081),(1025,75264524664626316098306257),(1026,292766964349526058),(1027,589329282504743856253971128342),(1031,1693419988129865753),(1032,13208332681418425950255),(1034,8892402629995381784720),(1039,139104597450972),(1041,1139532765609935048),(1043,76472749435901402505855007),(1048,131953878859803),(1050,1540278906819698713),(1053,1000285777286411089550051131417),(1060,122059885076619),(1061,130853628944519),(1062,18438295717155610424459286),(1064,12953551008),(1068,139104395927756),(1073,436899745752383536),(1075,139103120760986),(1077,999917328870744214),(1081,19261038684),(1091,238048629981240),(1093,106115422724249),(1097,436896997980028950),(1101,53331682910234),(1105,139104194674893),(1111,193522435891229),(1113,23018594326),(1114,47834258989078),(1115,436893146400636950),(1116,391851654179446810),(1120,23623114825),(1125,139104396001450),(1126,1288077325875011610),(1131,1818799),(1138,15503081502),(1142,122060556353741),(1149,56631359103056),(1156,3579060207452397232153),(1158,114905475268678),(1164,851278747542053002),(1165,98416425255046),(1168,544999330948808729),(1173,12655605966224876904504),(1192,1071983720075436198),(1193,130857521504398),(1197,127005942538390),(1198,120960373448843),(1200,8781690634857973473415),(1203,28790497360),(1205,16175087821),(1209,25233924197),(1217,122060556165259),(1220,53331682910230),(1221,436896997979709465),(1223,188030649032774),(1225,139104395952316),(1226,1139543211641413819),(1227,8892402614601480544361),(1229,16912957536),(1232,1585335794821365789),(1233,14832697501),(1234,138554573168861),(1236,183625354764368),(1240,183625354764362),(1244,136903761952921),(1245,139104932995288),(1247,136904701575321),(1250,19194372127),(1251,1139540462862344349),(1253,1085498367650693201),(1261,157236001497113),(1264,1040432681274515591),(1282,102816284008602),(1286,4464548965583463874585),(1290,122105197422654854925770786),(1291,139100771664029),(1298,47833453682713),(1304,100617059246103),(1308,1139532765609918618),(1311,114912589840528),(1318,1504258906900848657),(1319,1040432681274695830),(1320,64684099083895969310842941),(1323,1040449725651321031),(1330,1035927976296177703),(1334,391843957598208031),(1335,1504334232372830282),(1338,56630687973450),(1341,8781492448984833540251),(1343,824256600088977543),(1346,8781690634858845749382),(1348,1035945574924869696),(1350,130854300278954),(1354,139104396050608),(1361,999910180568653971),(1384,6936818041062713122950),(1386,15503966383),(1387,122056126210131),(1388,13624295558),(1394,12953264273),(1396,102265051635847),(1398,1134986279256858705),(1403,1135033558256771143),(1428,842274297670353043),(1433,1040432681274720431),(1440,100617059246230),(1444,963872585039691799),(1448,1441218405574606903),(1456,2398328957001978265617),(1457,122601989398551),(1460,1139543210836107409),(1462,1441218405574606873),(1464,837770698042949747),(1474,106114617417881),(1475,16175055023),(1476,139104396042416),(1484,27649646609),(1485,1860019085119840278),(1489,16980582430),(1504,788210208870621318),(1505,139104396050625),(1512,9335115473417257050290),(1516,1585405616964206689),(1524,238050106335263),(1533,211692274780987414),(1542,100615582793866),(1550,157246269612087),(1553,436896997979906079),(1560,13208332681419566800943),(1567,824242854582960266),(1576,130857722790027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569657 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1f43cf8a310951 0x37402086c301c6 0x1b7437c865b0dd2 0x1f9c00640eb87ba) (w 0x3543a686b1018e 0x1034253822b006e 0xca457681db08ce 0x13742c985c907ca)) (q (w 0x1b0c071807d0e0a 0x196c37480dd0082 0xde07583dd0dfe 0x16742c981db17b1) (w 0x32c4e2800d0e16 0xdc0be8b41018e 0x1b0c071807d0dfe 0x1ba432d84dd0082))) (q (q (w 0x84a01bc3dd01ba 0x76c233840d035e 0x30c26e832915da 0x1ba432d83dd0dba) (w 0x37438280370d3a 0x165c094818280fb 0x32e1f2872f0b26 0x1c14374823300fa)) (q (w 0xdc34e80c301ba 0x1f61ee86dd0cb6 0x1b7434e80c30195 0x2bb412583008197) (w 0x1b7434e86e91846 0x129c5f485d281ab 0x32c1948467081a 0x76406a8621046a)))) (q (q (q (w 0x1b7426e807d0d86 0x37438286e90cb6 0x1f601b869d07ba 0x22d453684750305) (w 0x188429482350a16 0x1bfa065c0c30006 0x196c36e80cb00fa 0x1a741ee80dd0e0a)) (q (w 0x3fc254407d806e 0x1a74061807d0df2 0xf7436e865b006e 0x1f60af83b6806f) (w 0x16fa01fc235007d 0xf3a065c6ff006e 0xdc26f40d58346 0x10440d0822481bb))) (q (q (w 0x30c0b540e383e6 0x3fe36e865b01d7 0x28c0b4845901b9 0x1bc432d89a90af6) (w 0x1b0c36e832f0cde 0x28e07f869d0082 0x37611984710949 0xf82011c023149d)) (q (w 0x1e7c2cd837515ae 0x109207fc5530ab2 0x6040ca410584ca 0x694628410b8c36) (w 0x466194889a821f 0x19ea08fc2730eed 0x91c08e412189ba 0x16c222405380a6))))) (q (q (q (q (w 0x21e0eb8086823b 0xb02094c38f00a1 0xbda098c3dd10d6 0x259a002c0050ade) (w 0x1304407413b8652 0x156c0ae84d68283 0xf94397859f090e 0x55625b803682a7)) (q (w 0x193400d81390291 0x1b5a0abc23b07ba 0x55c057844f1712 0x1b6c02086b50dba) (w 0x246439e415987ba 0x80c1d184d902bb 0x1dcc223821d1196 0x2bc0ac83630dae))) (q (q (w 0x1ad425b86dd02ae 0x137436d83330da2 0x1bf20acc04107ba 0xf941948163850e) (w 0x19644ed870b0b26 0x5ae25b80370dce 0x12dc01b801b0fa9 0x172c170859282eb)) (q (w 0x264c32a417d87c2 0x814236892104e6 0xdc0ba817d077e 0x12920bac23b096e) (w 0x63638f87990a42 0x142c0ba89db0c9d 0x5ac0bac23b031a 0xb1c3ce416b80b2)))) (q (q (q (w 0x63632c86f713b6 0x12a40be83bf1255 0x146414985a3089a 0x5d40c6417d8976) (w 0x5a410186bc8327 0x6340be8193008a 0xdc020816b06c6 0x2e2432a416b896e)) (q (w 0x57420c417d889e 0x111c10e82031196 0x5f41b1865502bb 0x5ac05780b71692) (w 0x56425b84bb006e 0x71410b415987ba 0x1c540b5c4ef0f32 0x1a6c4ed80350a16))) (q (q (w 0x66400986590d5e 0x8d4536417d8976 0x64e22f833b0412 0x5d435b817f0c91) (w 0xdc0be8193006a 0x5640098199096e 0x4ec2ac415987ba 0x111c09dc1330bc2)) (q (w 0x79c536417589ba 0x19e003806682fb 0x9cc2cf855b16d9 0xcf420e417f87ca) (w 0x174c41a84a5090e 0x8ec0f9871d0b16 0x6861d086fc8327 0xc6437b41a589ba)))))) (q (q (q (q (q (w 0xf7436d8659034a 0xda0d9c159035b 0x6ce35781b30972 0x9cc3bb883b053d) (w 0x44c0d1845502d2 0xcb41b4809d0112 0x154c2c983e507c2 0x19b437789db0e16)) (q (w 0x196405b80410d82 0x6b401b83dd0db6 0x462044c1590366 0x111c05885e10202) (w 0xc9431884bd02ae 0xe419984dd097e 0x8ec1ee864d0cca 0x44c52882108073))) (q (q (w 0xe401b87370c62 0x56419981f30dae 0xf7402086b50476 0x6bc25240398112) (w 0xc6c19e8439090e 0x2394058c0b70476 0xf5440f411980b2 0x9ec3978043090e)) (q (w 0x111c1cb85e10652 0xf54495415789ba 0x604039883106ee 0x464039c0b70476) (w 0x22401c823b02ae 0x8ec0ab865502b2 0x28920d6c1590112 0xf740d686491512)))) (q (q (q (w 0x22401c81190082 0x1384506411982b2 0x9d40d6c23b0c6a 0x2240208119006e) (w 0x2f44194817e8233 0x32c32a84470bc2 0x137411d81ad0326 0x4340b440cb83e6)) (q (w 0x46406580450042 0xe4044804102b2 0x344b082c08073 0x10e422088a30692) (w 0x11626e826500ce 0x24ac08183d50c65 0xf7436883770286 0x11437040898c9e))) (q (q (w 0xc6c19e8089058e 0x2dc0c986a51336 0xf7436881590c9e 0xe435b86e70476) (w 0x9743ca40398082 0x142c16188cd032a 0x137413281830e62 0x85a022c2350172)) (q (w 0x174c2e485451736 0x2e613288068113 0x8641f08011007d 0x13fc2a2859301be) (w 0x24242c5879f020e 0x2e2008c1951172 0x55c039403f89ba 0x5643ab81a90162))))) (q (q (q (q (w 0x191434d83dd0026 0xe8434b40b98072 0x2da434b40cb89ba 0x9a448485ef0652) (w 0x32c34a40df858e 0x56405c868b01be 0x4c0cc81a90c8a 0xda05cc03907ba)) (q (w 0x262425c832902c6 0x1ca065c6af0cb2 0x6b401b81750162 0x6b401b81750caa) (w 0x4c0ac87570196 0x2e401c83dd0332 0x12e40d2803680e7 0xca45b486fc8163))) (q (q (w 0xb1c13489090c06 0x12e401b80b10dee 0x2c636086af0cb2 0x11401f808b0361) (w 0x2a240084045846a 0x8d433186b90d3e 0x22c25486a88197 0x604334801081bf)) (q (w 0x129c2068bc3046a 0x32c06f808912e6 0x12fc11a83dd008a 0x19545b485e88023) (w 0x194c44982690652 0x4447285130c92 0xfc1618a248023 0x1454512403f846a)))) (q (q (q (w 0x2c400884cb007e 0xf740cc801300e6 0x4605c803902b2 0x6c0d687ff006d) (w 0x1a6c1ee81990026 0x100c084401b8c8a 0x1a5c1ee84dd082e 0xc6434a403f84ca)) (q (w 0x56400d868b007e 0xf7401c80130c8a 0x12fc02281a08037 0x5f4158403f89ba) (w 0x5d40854045807e 0x6340d680370116 0x4c0ac8757008a 0x94c01c83dd0332))) (q (q (w 0xfa022c01b0022 0xf740cc801302b2 0x6f201fc01b0072 0x1e6410d819502ca) (w 0x276c0f3850b09de 0x4c0ac803f0562 0x6c01c83dd0332 0x22c5448194807f)) (q (w 0x1ce12984bf006a 0x18da044c3190d75 0x79c2c98507115e 0x276c18c87970e16) (w 0xdc11a80890026 0x6341ee801300e6 0x4c0ac8045007e 0x4401c83dd0332))))))) (q (q (q (q (q (q (w 0x5041f0403f8036 0x1e7c04585930b92 0x19644728513032a 0xf740098159007e) (w 0x6c00882530072 0x6541fc86e08023 0x1e640c184a701c2 0x6e11a871f09de)) (q (w 0x6c28581490c9d 0x66400886910dce 0xf7401c801302b2 0x2ccc011891a8023) (w 0x111c0e4818e8037 0x186c2978553002a 0x5a40a4850d0e16 0xf744ad87cb0036))) (q (q (w 0xa1a00ac5270c12 0x186c449801b8652 0xf7430a8619058e 0x1e343d540238022) (w 0x186c09c85e5088e 0x3540b4814916c2 0x149c01180150456 0x4430b86090c3e)) (q (w 0x1e6406e8374802b 0x142c011c71f09de 0x5422e40398292 0xf7430a80390c1a) (w 0x5600886090c3e 0x186a01cc8b30951 0xe430c803f8742 0xf7430a84dd008b)))) (q (q (q (w 0x32459440738022 0x341b7841d0132 0x10440718225061e 0x12a2045c46103e6) (w 0x18d430c83e10f5a 0x7cc045822b0562 0x187c039803708f2 0x185c30483dd0c2a)) (q (w 0xda039c0150022 0x1cc38a80450a02 0x185430f84dd002a 0x184430b860907ba) (w 0x113c5c440158022 0xf740cc80af0c36 0x186a022c011002a 0x149c022836302ba))) (q (q (w 0x540cc80af0022 0x19c3d0404587ba 0xca4143861a80cf 0x7d4033861911f6) (w 0x185411582a7044a 0x66405780110c2e 0x19e02283dd002a 0x185c30f843f02ad)) (q (w 0x66405780110c22 0x19c02283dd002a 0x1172022c0110c36 0x10fc23c40678022) (w 0x2bc0cc804500ce 0x5600883dd002a 0xe430c8527007d 0x185426e86090332))))) (q (q (q (q (w 0xf7400a80350082 0x5442f2403f8022 0x22bc1f28607065e 0x11e40a4870b0b26) (w 0x185c0cc86090c42 0xfc00a804107ba 0x5dc00940118022 0x16a00ac01107ba)) (q (w 0x4c008806910b2 0x1b5c1b183dd0666 0xf7414a83dd002a 0xfe02b8010802b) (w 0x142c3cc818106ed 0x1a408e89db10b2 0x2dc008805306c6 0x1160aa803f002a))) (q (q (w 0xa1c204803303fd 0xf9419484dd0836 0x444ed870b0b26 0x29bc223876680a7) (w 0xca418f895d00a6 0xf9419e82c3077e 0x164c1ba837707c2 0x143438587990efe)) (q (w 0x4405b89db0a16 0x8c40b5850a80a7 0x14c09a869113b6 0x11401f83dd097e) (w 0x560aa8015016e 0x65c0d18bfb02d1 0x8940b280d71652 0x44123830b002e)))) (q (q (q (w 0xf74009833303e6 0xfc057843e807f 0x541ee80130666 0x35c2bf8032807f) (w 0x5c21f840f0312 0x137412380570616 0x5400bc01107ba 0x1a5c1518694808b)) (q (w 0x142c3cc8377058e 0x14e05b801113b6 0xf7426e841b046d 0x1fc40e480f280b7) (w 0x12bc25a8351073a 0x441ee84dd083e 0x19e008805b03a2 0x13740e889cb1315))) (q (q (w 0x14c033818b0322 0x44022805b0112 0x212029c015007e 0x1a44033c6e1058e) (w 0x11400a805b00a6 0xda00ac011007e 0x5400884b71746 0xfc00a88e4807f)) (q (w 0x14e5d18010808b 0x2bc216821f1125 0x1eec2208b29081e 0x1184185800d048e) (w 0x4402980570fba 0xf7432685130c9e 0xfe022803f002a 0xca432a81210bd1)))))) (q (q (q (q (q (w 0x144c0cc85e304d2 0x4c322864f0ca6 0x5400883dd007e 0xd402b4015808a) (w 0x540aa83dd0022 0xda01fc01100b6 0x742022c4b7006a 0x1041ee8013055e)) (q (w 0x14e01f8011002a 0xca432a81dd0789 0x144c13488930bd2 0x4c00880530ca6) (w 0xfc02083dd0332 0x19c3274053802a 0xfc02980678d22 0xf7400a80410026))) (q (q (w 0x111c24a8802802b 0xf7422e805d0eda 0x186c0088413002a 0x21644dd403f802a) (w 0x5422e801112d6 0x5401f83630c36 0xfc02d8010807f 0x5e01f80168023)) (q (w 0xb1c00b81990fb1 0x185430480110c32 0x47a008c01507ba 0x27840578ad10392) (w 0x3543b5812501fa 0xc0d1805900f6 0xccc32680158022 0xada00bc3dd0026)))) (q (q (q (w 0x1aaa00ac011002a 0xa4c01185550266 0xfe25d845f0b6a 0x11bc029c329010d) (w 0x154c2c980ed07ca 0xf9402986bc80b3 0x524385859300b2 0xfe25b8037007e)) (q (w 0xfc06181110d2d 0x30c0118554807f 0x143c34886a501da 0x5401f86e70d6e) (w 0x5c25d80110006 0x540bd8654802b 0x26fa00ac0110006 0x12dc01b80ef1372))) (q (q (w 0x44001801500ae 0x52438680ec802b 0x22dc16e8122802f 0x440da8b408047) (w 0x441228b70807f 0xf7401f801280a7 0x14e0b78052807f 0x2d043c180650e8d)) (q (w 0x137402981a301f6 0x17c2029c23d0022 0x166354868901d6 0xec4086846305b1) (w 0x16402dc1a30612 0x8f401f805306c6 0x12ec008800306c6 0x14c02d4059802a))))) (q (q (q (q (w 0x4400186a500a7 0x5402c83630976 0x31417a890c80b3 0x1aa416380bb0ee6) (w 0xd8c11e803f09ba 0x10ca01fc0110006 0x16ac11f809b030a 0x29ec03180fb140a)) (q (w 0x68c10183cd0446 0x76c11e801109ba 0x12ec01f86a480b7 0x541b181db00b6) (w 0xfe02c80110006 0x16600880a70005 0xc241d8802505b1 0x4400186ab0346))) (q (q (w 0x5401f805906c6 0x29342f740258976 0xcc425800c807f 0x9419d405989ba) (w 0x17402d805280bb 0x541b180110006 0x4200ac0250caa 0x2e1400a8025819e)) (q (w 0x1140088003002a 0x4200ac3dd002a 0x76c059404582b6 0x5b2029c39709ba) (w 0x5cc00a83dd04ca 0x3202dc0110006 0x4400181d50bea 0x4fc011865480bb)))) (q (q (q (w 0x10c1ea86e30047 0x2bc0638ad900ba 0xc5a08581008a 0x1ce1ee83330022) (w 0x43c4cd89a50045 0x31c0068ad900ba 0x2d042c08045015e 0x4400184dd00e6)) (q (w 0x3d2022c3dd0666 0xeec00e8127025a 0x28fc4a983c900ca 0x1d1454a82ef021e) (w 0x75c2958447050e 0xc1ee84dd0d0e 0x5402183d50022 0x176061806c803b))) (q (q (w 0x174011803315b1 0x1141ee8333002a 0x19141ff815280db 0x82039c6490cb2) (w 0x71c0e0827305ca 0x1094215843709b2 0x8c0048171075a 0x1374039805d00da)) (q (w 0xf7419980110006 0x5402183d5008a 0x74371801d027e 0x542238052803b) (w 0x1c2011c0110006 0x8c02c40438f3e 0xc00e81d50bea 0x12a4263401d8022)))))))) (q (q (q (q (q (q (q (w 0xccc390858b0047 0xccc00a805d07ba 0x74022805b07ba 0x4200ec01d0996) (w 0x15c00e404581ce 0x34063843e803b 0x540f980db14fe 0x2f02029c0110006)) (q (w 0x3c202cc0f100c6 0x1841554047808e 0x18600a80f100c6 0xf7402980390025) (w 0x17bc2b98b9880c7 0x454025403f807e 0xc00a81a300b2 0x4c34a803f0022))) (q (q (w 0x16c00e805307ba 0x53403185fc807f 0x8413980548097 0x184078804704d6) (w 0xc00a81a30096 0xfc061805b0022 0xf7400e80530026 0x19543b680368043)) (q (w 0xf8420684c10652 0x166c25384a507ca 0x3b42aa85590e3e 0x19641ff80110006) (w 0x7402980210c92 0x143c5b180168043 0x8435b864f0d22 0x7402980110006)))) (q (q (q (w 0xcbc02285fc802f 0xddc1f282c70de6 0x142c38587990b26 0x30c00b805b0e9e) (w 0x740298013007e 0x46c32a402187ba 0x4400188fb0652 0xf7402980130ca6)) (q (w 0x5c00e805b0042 0x14c009805b00ce 0x1d3a00bc3dd003a 0x9400b401d8a72) (w 0x5c57280108043 0x445c28002804b 0x3da010c021002e 0x257401889a5033a))) (q (q (w 0x36411e810f060e 0x5c40c38a0500ca 0x74c231822314f6 0x68c0fc8a8d1116) (w 0xd4020801509ba 0x44001801707ba 0x235c001c021004a 0x5600185be8023)) (q (w 0x2e2200bc003170d 0x440b4402183c2 0x115c00184de804b 0x130404e80908063) (w 0x167c2e988c107c2 0xfe22b83a0806f 0xdc41a2812f0209 0x1a92022c00304ca))))) (q (q (q (q (w 0xc2e6404787c2 0x14e0018ad48097 0xcca02cc0fd084d 0x235c1d2405b884e) (w 0x186001803106c6 0x1aaa031c0110749 0x1812030c4bb00c2 0x18405d40658146)) (q (w 0x19e099804e80c3 0x1b600180d307e1 0x57c51c85ed0d55 0x1ce00186b101fa) (w 0x198431580970979 0x1ee00183f1001e 0xee419e82f505a9 0x3f403d83d504ee))) (q (q (w 0x1aa40398333058e 0x1abc35280030d62 0x4ca03dc03100c2 0x1a9400180c301fe) (w 0x1aac34483330d5e 0x184358807300f6 0x1b4213407381fa 0x219c3a283ea80f7)) (q (w 0x20140e480858006 0x5a412f825901fa 0xcc41d24087802e 0x10341734089903e) (w 0xa7c1fd84010456 0x164c0e4855b0b52 0xf84431802d0b3e 0x29d2016c3bf1346)))) (q (q (q (w 0xedc1dc833d05ea 0x7b42d38161005a 0xccc05180810a2a 0x3f41f8807b001e) (w 0x18fc33786f904b2 0x1c1437480030206 0x29d4379402d810e 0x9dc1dc833d05ea)) (q (w 0x1ec199863907aa 0x1b8c001810301fa 0xc401686ff0dfa 0x16a016c07300c2) (w 0x1e4c02dc0af0186 0x21e13086290103 0x9dc04281d70111 0x202042c00307aa))) (q (q (w 0x20638281a90466 0x162c2ad8b510d2d 0xcf419986fd00e2 0xf5413b808500fa) (w 0x96401680870102 0x3f4039810304ba 0xb600180610062 0xeca038c84d011d)) (q (w 0xc2f682870652 0x10ac09e813080e7 0x208c139803d05f2 0x21ac0568b510f56) (w 0x13c050842700a2 0x1a9201ec00302be 0xb0c413407d80da 0x1f4435838b0f56)))))) (q (q (q (q (q (w 0x1f6001815f0d5e 0xfc418c85810c1d 0x1abc35280030d52 0x1ca03ec07d0666) (w 0x2241da407382be 0x31405987ab147e 0x111c1cb84510e8a 0x95c15040818006)) (q (w 0x7240404087817e 0x51c3858553010e 0x1f4030801702d2 0x1f60188061005a) (w 0x29bc17a898f0769 0x6419981790302 0x14343bf850b0f32 0xc0a3870b0b26))) (q (q (w 0x1f6016803100fa 0x268c16186a306ad 0x1b4574886b0716 0xc0af83f100f6) (w 0xc15d406d8dd2 0x171c17a86e900f7 0x164c0368333058e 0x51c285870b0f32)) (q (w 0xc403e87050df2 0x143a036c02d00c2 0xbac03883bf10e6 0x51c03983330186) (w 0xc437b8061005a 0xc036869b0d5e 0x174254869480fb 0xccc28587990266)))) (q (q (q (w 0x184385855300ce 0x1e414340678062 0x1f4033814680f3 0xcca033c06d005a) (w 0x1c4355407d80ba 0x1bf4119803d015e 0x13c0a3870b0aa6 0xccc02e82c8807b)) (q (w 0x1b40168031007a 0x159201ec06700c2 0xf8414c859f0ab6 0xbe41ab83bf07a6) (w 0x1884028838f0dd2 0x2bc06180b50666 0x1c1434e823300e2 0xb4036803d0d62))) (q (q (w 0xbd403d402d80c2 0x1e643bf8593064e 0xf6285850d0e16 0xfc40d6858108f1) (w 0xc25f86af1336 0xc0c01d800480bb 0xb2002c9a9064e 0x1201dc03100ba)) (q (w 0x12e401d40058182 0xb3c2e5403b805a 0xb435786a50c6a 0x12e401d80a90d12) (w 0x214316402d805a 0xee34f80fd0206 0x51c1998a890079 0xec01886bb00e6))))) (q (q (q (q (w 0xb434f84b90d86 0xee01686b700c2 0xb601d802d0d79 0x111c143839704f5) (w 0xf602b802c8077 0x17622388a31029 0x295a030c00311d9 0xe3c1c383890682)) (q (w 0xccc25d860f009a 0xc05780c3016a 0xcbc010851e809b 0x342010c0bb0d56) (w 0xf0c17a807f01f2 0xf8c19183bf078e 0x1dfc2c988c10042 0x18ac0a4850d0e16))) (q (q (w 0x13425d86a70056 0xcca010c0030a32 0x8405780c30092 0x6ec12d821a8057) (w 0xb0400381368093 0x1240b28951150a 0x115c13280450142 0x282003c1690082)) (q (w 0x252022c04104ca 0xd5401b8453132e 0xc142f883290d56 0x11c0a683e506ea) (w 0x1a9446080450666 0x164c00386a70d5e 0x1c7c27787990a5e 0x142c286870b0a22)))) (q (q (q (w 0x841fb80530292 0x117c003c0570056 0xfc34b40218082 0x10400380210352) (w 0x52c12d8752800f 0xf544e3402188d6 0xde07e805a8057 0xdc12e87870de5)) (q (w 0x188201bc4bb04be 0x184215838f0056 0xfe0af89a306ae 0x21ac01f8ae905ad) (w 0x2840af8051007f 0x2d4003804100b6 0xc0618333015e 0x82022c4b90976))) (q (q (w 0xdc02281690ca2 0x1c00881690082 0x2e1c008c0410d2e 0x16403e40378006) (w 0x131a022c0af0082 0x1e1c21587ed0056 0x10402780a106ba 0x11e07e8169000e)) (q (w 0x12626387870351 0x7243f682810c51 0xe94040802b07ce 0x11c1998049088e) (w 0x1140b480070082 0x12ec081825d04be 0x57c05a803e8057 0x109c028804f0142))))))) (q (q (q (q (q (q (w 0xc05780070082 0x10403e84bb0972 0x59c010403f8976 0x78c0404021898e) (w 0x104027802100f2 0x440b484bb000e 0x8c0ef80808043 0x12ec00380210666)) (q (w 0xfc0a2850b0f32 0x4600880370056 0x2b9402e40218d56 0xd8c05d83a503b2) (w 0xe04094402388a2 0x143429781bb032e 0x2e1c0b48167028e 0xccc307802300b2))) (q (q (w 0x1aa405780c3016a 0x840208689000e 0x2ea011c0030022 0x82015c36300c6) (w 0x40f74017802e 0x148c29a821b033e 0x8bc28584e509de 0x1d2c0a48bfb0356)) (q (w 0x5c0b481670fd2 0x198435380230056 0x10434480070d52 0x8400880570d5e) (w 0x1e47d83328003 0xc2df80010ca9 0x4600183b48003 0x260a00bc00310cd)))) (q (q (q (w 0xc16b40218006 0xae00188488047 0x1c9a01bc0031545 0xc017403f8006) (w 0x11600180e8805f 0x42001c00300d5 0xf432a4011867a 0x11e025803d8002)) (q (w 0xf419d803b0995 0x1a01dc001005a 0x193c197833b00f2 0x12e432d8653007a) (w 0x401686470bd2 0x602b80470076 0x2003c0650df1 0xfbc000402d84a6))) (q (q (w 0xf60d380008077 0x2023c1170001 0x44c0004049822a 0x13614480008097) (w 0x2027c26f0001 0x7cc000405384da 0x166133800080af 0x2010c0210001)) (q (w 0x285c000405b80d2 0xae015800080bb 0x2031c9950001 0xdc0004065849e) (w 0x19e3a08000806f 0x139a034c2d90001 0x1edc000402d805a 0x1b6230800080d7))))) (q (q (q (q (w 0x201ac0350001 0xc00040718616 0x600580008007 0x2e34e88af0c51) (w 0x4fc1f280430b25 0x4617a80108087 0x1bf2003c0070dd1 0x1ce34b86bd16a2)) (q (w 0x20c04d80090045 0x160c035803503fa 0x154c39581ba8013 0x94139865100e6) (w 0x10bc20c4023832e 0x8c02981fd006e 0x1a2011c5830012 0xa72011c0230066))) (q (q (w 0x186c061801304a2 0x8c0cb80e517f6 0x1af432886970caa 0x1a401280170012) (w 0x2600a85830066 0x30c141847508d5 0x196c34e8af702ce 0x12dc05282950df2)) (q (w 0x5e00480fd004a 0x111c3b9805905d1 0xd8c011c4511196 0x1dcc1d580628067) (w 0x7f4033403788a2 0x1bca029c1bb032e 0x14bc01b805302ce 0xd8c01281470a1a)))) (q (q (q (w 0x1bca01bc04901fa 0xd8c00480170046 0x11ac2398c3080a7 0x30c012805302ce) (w 0x3f4466850b0b5a 0xfc19a40598012 0x186c1c78029005e 0x72435e800d01ca)) (q (w 0x6e402f80250b8a 0x1434297805302ce 0x16c02c8013028e 0x12402380370046) (w 0x3f41b180250096 0x1952006c0170012 0x5c00483630046 0xcc34b400d801a))) (q (q (w 0xc40048017001a 0xbfc01e84288013 0x5e00d83e4801b 0x13a00dc03b00b9) (w 0x84023800d09a2 0x64004400d807a 0x34038801e8033 0x8625b86ff0012)) (q (w 0x26c42ee81790021 0x462bd858b0b3e 0x8e11c827d053d 0x1bc0118a15013d) (w 0x5240a380bd0202 0x3c008855b0a22 0x1b5c3798639003e 0x1af437586690dfa)))))) (q (q (q (q (q (w 0x104012801b001a 0x8400c80310012 0x12004c6550b06 0x540044005858e) (w 0x1604680048013 0x2006c04d10a1 0x4055400f8012 0x600a80310012)) (q (w 0x1914327813b0cb1 0xac0f24011888e 0x41ca815f00a2 0x1c6440840198012) (w 0x19540c086f30e9e 0x58411682548037 0x1bac00d801d0fd2 0x195435e86690ca2))) (q (q (w 0x195200dc0250012 0x6e009801b0186 0x7e34b80310032 0xc4c0368003187d) (w 0x86004800100ae 0x7e0108015003d 0xac00081e500a1 0x6a010c00902be)) (q (w 0x6e34b8031001e 0x1292011c0390d75 0x15410987e3004e 0x4ac16286f70466) (w 0x30c0a4850b0e3e 0x52428587990952 0x8c00980c3004a 0x6c34280130186)))) (q (q (q (w 0x1d2a011c031003e 0x30c011850f14ca 0x6c3428013004a 0x332011c031003e) (w 0x4432d863509c2 0x19241ff864f0cb2 0x7c00d84510046 0x73c05985ee8023)) (q (w 0x5a011c0250392 0xe5c011809f0b3e 0x11440048025088e 0x221a00bc6930cbe) (w 0xf842e5859f0986 0x140a340238c6a 0x167c2c985110ae6 0x28540cd8804800b))) (q (q (w 0x274262807509da 0x1446083e100ee 0x5c34e80230472 0x1a5401c80bd0182) (w 0x1a4c34586910d36 0x4c00886450cbe 0x7c01880250d0a 0xc60640118036)) (q (w 0x4004801100da 0xe3c1e880608007 0x4004815f0042 0x734049802c8023) (w 0xd200bc337045e 0x2008c0030022 0x18e200dc00315ca 0x307438585931342))))) (q (q (q (w 0x4c3718697003f 0x5400c8007027e 0xc020800100ca 0x5600d80310022) (w 0x10c025833d0089 0x6c371813f003e 0x1a5c01880030082 0x3c0098011000e)) (q (w 0xc400180410036 0x17a45268652800f 0x164c28885730e9e 0x53c006400f8b3e) (w 0x163a000c0030002 0x5c00e400d801e 0x299406183fd0fd2 0x199c2fc86e10dce))) (q (q (w 0x24006864f0dbe 0x4c012801b0022 0x10400a80310d0a 0x2600180070002) (w 0x1a5400580050071 0x24322865f0d22 0xc434280130022 0xc00380010082)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  intro h7 h16 h31 h39 h44 h55 h56 h59 h61 h79 h84 h86 h90 h95 h97 h103 h109 h112 h117 h123 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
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
  have good : Claims4 f s2569657 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1290 18),(R (R Z2620 u55 55) u59 59),Z3915⟩,⟨Z403,Z1514,(R (R Z2960 u123 123) u125 125),(R Z4030 u56 56)⟩,⟨Z620,Z1905,Z3445,Z4165⟩,⟨Z963,Z2205,Z3706,Z963⟩⟩,⟨⟨(R u65 Z127 65),Z1381,(R u84 Z2692 84),Z3939⟩,⟨(R u65 Z450 65),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4051⟩,⟨Z690,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3505,Z690⟩,⟨Z1063,(R u109 Z2303 109),Z3765,Z1063⟩⟩,⟨⟨(R u65 Z225 65),Z1426,(R (R u117 Z2752 117) u125 125),(R Z3961 u79 79)⟩,⟨Z530,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u61 Z3183 61),Z4077⟩,⟨Z723,(R u109 Z2091 109),Z3577,Z723⟩,⟨(R Z1177 u95 95),Z2341,Z3847,(R Z1177 u95 95)⟩⟩,⟨⟨Z329,(R Z1468 u31 31),(R Z2906 u128 128),Z3985⟩,⟨Z593,(R u98 Z1826 98),Z3317,(R Z4135 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3633,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u84 Z1227 84),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3875,(R u84 Z1227 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z1303 18),(R Z2645 u123 123),(R Z3919 u79 79)⟩,⟨(R u1 Z411 1),Z1529,Z2966,Z4034⟩,⟨(R Z643 u45 45),(R u98 Z1932 98),Z3462,(R Z643 u45 45)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2221 u123 123),Z3722,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨Z172,(R (R Z1393 u95 95) u123 123),(R u117 Z2730 117),Z3944⟩,⟨Z498,(R (R Z1654 u95 95) u128 128),Z3111,Z4059⟩,⟨Z701,Z2011,Z3536,Z701⟩,⟨(R (R Z1070 u81 81) u86 86),(R u109 Z2309 109),Z3784,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z1430,(R u117 Z2782 117),(R Z3966 u79 79)⟩,⟨Z542,(R u39 Z1764 39),(R Z3203 u64 64),(R Z4095 u56 56)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u109 Z2102 109),Z3582,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨Z1182,Z2345,Z3858,Z1182⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z1490,(R Z2911 u128 128),(R Z4009 u56 56)⟩,⟨Z598,(R u98 Z1836 98),Z3325,(R Z4140 u112 112)⟩,⟨(R Z938 u20 20),(R u98 Z2160 98),Z3641,(R Z938 u20 20)⟩,⟨Z1247,(R Z2513 u53 53),(R Z3897 u79 79),Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1344,(R (R Z2673 u20 20) u56 56),Z3925⟩,⟨(R u1 Z421 1),(R (R Z1547 u86 86) u90 90),Z2994,(R Z4041 u112 112)⟩,⟨(R u109 Z653 109),(R u98 Z1942 98),Z3467,(R u109 Z653 109)⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2257,Z3756,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u84 Z184 84),Z1400,(R u117 Z2738 117),Z3950⟩,⟨Z513,(R u34 (R u1 Z1663 1) 34),(R (R Z3120 u123 123) u128 128),Z4064⟩,⟨Z713,Z2053,Z3542,Z713⟩,⟨Z1100,(R u109 Z2317 109),Z3791,Z1100⟩⟩,⟨⟨(R u65 Z239 65),(R u84 Z1440 84),(R u127 (R u117 Z2834 117) 127),(R Z3973 u79 79)⟩,⟨Z554,Z1782,Z3223,(R Z4115 u112 112)⟩,⟨Z817,(R Z2114 u97 97),Z3613,Z817⟩,⟨Z1196,(R u109 Z2363 109),Z3863,Z1196⟩⟩,⟨⟨Z383,(R (R Z1499 u95 95) u125 125),Z2922,Z4017⟩,⟨Z612,(R u98 Z1840 98),Z3335,Z4151⟩,⟨(R u84 Z949 84),Z2170,Z3670,(R u84 Z949 84)⟩,⟨Z1273,(R u34 (R u18 Z2557 18) 34),Z3902,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1366 u31 31) u59 59),Z2681,Z3934⟩,⟨(R u65 Z443 65),Z1606,(R (R Z3016 u90 90) u114 114),Z4047⟩,⟨(R Z665 u79 79),(R u98 Z1949 98),Z3493,(R Z665 u79 79)⟩,⟨Z1025,Z2269,Z3761,Z1025⟩⟩,⟨⟨(R u1 Z211 1),Z1407,(R (R u117 Z2747 117) u125 125),(R Z3957 u56 56)⟩,⟨Z522,(R u34 (R Z1729 u2 2) 34),(R u63 (R u61 Z3128 61) 63),Z4071⟩,⟨Z719,(R (R Z2061 u103 103) u112 112),Z3561,Z719⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R u109 Z2326 109) u125 125),Z3800,(R (R (R Z1154 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z282,(R u61 Z1457 61),(R u127 (R u117 Z2847 117) 127),(R Z3979 u79 79)⟩,⟨(R Z564 u79 79),Z1799,(R (R Z3227 u125 125) u128 128),Z4121⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z2135 34),Z3618,(R (R Z827 u79 79) u112 112)⟩,⟨Z1217,Z2375,Z3870,Z1217⟩⟩,⟨⟨Z395,Z1504,Z2947,Z4023⟩,⟨Z616,(R u117 (R u109 Z1886 109) 117),Z3397,Z4157⟩,⟨(R u84 Z953 84),(R (R Z2196 u47 47) u59 59),Z3686,(R u84 Z953 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2604,(R Z3909 u112 112),(R (R Z1282 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u18 Z1293 18),(R Z2641 u123 123),Z3916⟩,⟨Z404,Z1515,(R (R Z2961 u123 123) u125 125),Z4031⟩,⟨Z621,(R u34 Z1906 34),Z3452,Z4166⟩,⟨(R u84 (R u82 Z997 82) 84),Z2211,Z3716,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),(R u84 Z2693 84),(R Z3940 u79 79)⟩,⟨(R u65 Z452 65),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z3093 u59 59) u64 64),Z4054⟩,⟨Z691,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z3517,Z691⟩,⟨(R u117 Z1064 117),(R u109 Z2304 109),Z3771,(R u117 Z1064 117)⟩⟩,⟨⟨(R u65 Z226 65),Z1427,Z2753,(R Z3963 u79 79)⟩,⟨Z531,Z1746,(R u61 Z3184 61),Z4078⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2093,Z3578,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R Z1179 u95 95),Z2342,Z3848,(R Z1179 u95 95)⟩⟩,⟨⟨Z332,Z1478,(R Z2907 u128 128),Z3987⟩,⟨Z594,(R u98 Z1827 98),Z3318,(R (R Z4137 u56 56) u112 112)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u98 Z2154 98),Z3635,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨Z1228,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3881,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1306 18),(R Z2646 u123 123),Z3922⟩,⟨(R u1 Z414 1),Z1530,Z2978,Z4035⟩,⟨Z650,(R u98 Z1936 98),Z3463,Z650⟩,⟨(R u84 (R u82 Z1007 82) 84),(R Z2222 u123 123),Z3724,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u84 Z173 84),Z1394,(R u117 Z2732 117),Z3945⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1655 u95 95) u128 128),Z3117,(R Z4061 u56 56)⟩,⟨Z702,(R u39 Z2013 39),Z3538,Z702⟩,⟨(R u18 Z1077 18),(R u109 Z2311 109),Z3786,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u84 Z1437 84),(R u117 Z2787 117),(R Z3967 u79 79)⟩,⟨Z546,Z1770,Z3220,Z4097⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u109 Z2103 109),Z3585,(R (R (R Z750 u7 7) u31 31) u47 47)⟩,⟨Z1184,(R Z2354 u45 45),Z3860,Z1184⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1495 u95 95) u125 125),Z2912,Z4011⟩,⟨Z599,(R u98 Z1837 98),Z3327,(R Z4145 u56 56)⟩,⟨(R Z940 u20 20),(R u98 Z2161 98),Z3651,(R Z940 u20 20)⟩,⟨Z1248,(R u117 Z2525 117),Z3898,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1349,Z2678,Z3926⟩,⟨(R u1 Z426 1),(R (R Z1548 u86 86) u90 90),Z2997,Z4042⟩,⟨(R u109 Z654 109),(R u98 Z1943 98),Z3488,(R u109 Z654 109)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2258,Z3758,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1401,(R u117 Z2739 117),(R Z3952 u112 112)⟩,⟨Z517,(R u34 (R u1 Z1666 1) 34),(R Z3121 u123 123),Z4065⟩,⟨Z715,Z2056,Z3543,Z715⟩,⟨Z1129,(R u109 Z2320 109),Z3792,Z1129⟩⟩,⟨⟨Z244,Z1447,(R u127 Z2837 127),(R Z3975 u79 79)⟩,⟨Z558,Z1792,(R (R Z3224 u125 125) u128 128),Z4116⟩,⟨Z820,Z2117,Z3614,Z820⟩,⟨(R u84 Z1213 84),(R u109 Z2364 109),Z3864,(R u84 Z1213 84)⟩⟩,⟨⟨Z388,Z1500,(R u61 Z2930 61),Z4018⟩,⟨Z613,Z1850,Z3337,(R Z4154 u56 56)⟩,⟨(R u84 Z950 84),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3680,(R u84 Z950 84)⟩,⟨Z1274,(R u34 (R u18 Z2560 18) 34),Z3903,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1367 u31 31) u59 59),(R u84 Z2682 84),(R Z3936 u56 56)⟩,⟨(R u65 Z446 65),Z1617,(R (R Z3017 u90 90) u114 114),Z4048⟩,⟨Z671,(R u98 Z1950 98),Z3495,Z671⟩,⟨Z1026,(R Z2270 u112 112),Z3762,Z1026⟩⟩,⟨⟨(R u1 Z212 1),Z1413,(R (R u117 Z2748 117) u125 125),Z3958⟩,⟨Z524,(R u98 Z1735 98),(R u63 (R u61 Z3137 61) 63),Z4073⟩,⟨Z720,(R (R Z2062 u103 103) u112 112),Z3563,Z720⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R u109 Z2327 109) u125 125),Z3813,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z288,(R u61 Z1465 61),(R u127 Z2850 127),(R Z3980 u79 79)⟩,⟨Z565,(R u34 Z1800 34),(R Z3228 u125 125),Z4122⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2137 34),Z3619,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1218,(R Z2381 u112 112),Z3872,Z1218⟩⟩,⟨⟨Z400,Z1508,Z2948,(R Z4025 u112 112)⟩,⟨Z617,(R u109 Z1887 109),Z3428,(R Z4162 u56 56)⟩,⟨Z960,Z2197,Z3688,Z960⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2615 u55 55) u59 59),Z3910,(R (R Z1283 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1297 18),(R Z2642 u123 123),Z3917⟩,⟨Z405,Z1516,(R (R Z2964 u123 123) u125 125),Z4032⟩,⟨Z630,(R u34 Z1916 34),Z3458,Z4167⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z2217 u123 123),Z3719,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),(R u117 Z2727 117),Z3941⟩,⟨Z471,Z1644,(R (R (R Z3094 u44 44) u59 59) u64 64),(R Z4056 u112 112)⟩,⟨(R Z695 u16 16),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),Z3524,(R Z695 u16 16)⟩,⟨(R u117 Z1065 117),(R u109 Z2306 109),Z3773,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z227 65),(R u84 Z1428 84),(R (R Z2776 u53 53) u56 56),(R Z3964 u79 79)⟩,⟨Z534,(R u39 Z1751 39),(R u61 Z3187 61),Z4081⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u109 Z2096 109),Z3579,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R Z1180 u95 95),Z2343,Z3849,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1479,(R Z2909 u128 128),Z3995⟩,⟨Z595,(R u98 Z1828 98),Z3321,(R Z4138 u112 112)⟩,⟨Z917,(R u98 Z2157 98),Z3637,Z917⟩,⟨(R Z1232 u86 86),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3895,(R Z1232 u86 86)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1311,Z2647,Z3923⟩,⟨(R u1 Z417 1),Z1536,Z2990,Z4036⟩,⟨(R u109 Z651 109),(R u98 Z1937 98),Z3464,(R u109 Z651 109)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2252,Z3745,(R u84 (R u82 Z1008 82) 84)⟩⟩,⟨⟨Z174,Z1395,(R u117 Z2733 117),Z3946⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1656 u95 95) u128 128),(R (R Z3118 u123 123) u128 128),Z4062⟩,⟨Z703,(R u39 Z2016 39),Z3539,Z703⟩,⟨(R u18 Z1081 18),(R u109 Z2313 109),Z3787,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u84 Z1438 84),Z2793,(R Z3970 u79 79)⟩,⟨Z547,Z1780,Z3221,Z4099⟩,⟨Z814,Z2106,Z3591,Z814⟩,⟨Z1185,(R u109 Z2361 109),Z3861,Z1185⟩⟩,⟨⟨Z353,(R (R Z1496 u95 95) u125 125),(R u61 Z2918 61),Z4013⟩,⟨Z606,(R u98 Z1838 98),Z3328,Z4147⟩,⟨(R Z941 u20 20),(R u98 Z2163 98),Z3661,(R Z941 u20 20)⟩,⟨Z1251,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3900,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1363 u31 31) u59 59),Z2679,Z3929⟩,⟨(R u65 Z440 65),(R (R Z1551 u86 86) u90 90),Z3003,Z4044⟩,⟨(R u109 Z663 109),(R u98 Z1944 98),Z3489,(R u109 Z663 109)⟩,⟨(R u84 Z1021 84),Z2259,Z3759,(R u84 Z1021 84)⟩⟩,⟨⟨Z194,Z1404,(R u117 Z2742 117),Z3953⟩,⟨Z518,(R u34 (R u1 Z1668 1) 34),(R (R Z3122 u123 123) u128 128),Z4068⟩,⟨Z716,(R (R Z2058 u103 103) u112 112),Z3553,Z716⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R u109 Z2323 109) u125 125),Z3794,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z247,(R u61 Z1454 61),(R u127 Z2841 127),(R (R Z3977 u56 56) u79 79)⟩,⟨(R Z559 u79 79),(R (R Z1794 u97 97) u103 103),(R (R Z3225 u125 125) u128 128),Z4118⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z2122 34),Z3616,(R (R Z825 u79 79) u112 112)⟩,⟨(R u84 Z1214 84),(R u109 Z2365 109),Z3866,(R u84 Z1214 84)⟩⟩,⟨⟨Z393,Z1501,(R u61 Z2931 61),Z4019⟩,⟨Z614,Z1852,Z3339,Z4155⟩,⟨(R u84 Z951 84),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3683,(R u84 Z951 84)⟩,⟨Z1277,(R u34 (R u18 Z2561 18) 34),Z3904,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1369,Z2690,Z3937⟩,⟨(R u65 Z447 65),(R (R Z1628 u31 31) u64 64),Z3071,Z4049⟩,⟨Z680,Z1955,Z3496,Z680⟩,⟨Z1037,(R Z2271 u112 112),Z3763,Z1037⟩⟩,⟨⟨(R u1 Z213 1),(R Z1418 u20 20),(R (R u117 Z2750 117) u125 125),Z3959⟩,⟨Z525,(R u98 Z1736 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R Z4075 u56 56)⟩,⟨Z721,Z2064,Z3572,Z721⟩,⟨Z1167,(R (R u109 Z2328 109) u125 125),Z3823,Z1167⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u61 Z1466 61),Z2897,Z3981⟩,⟨(R (R Z588 u16 16) u44 44),(R u34 Z1802 34),(R u127 Z3260 127),Z4123⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),Z3620,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u84 Z1225 84),(R u127 (R u109 Z2420 109) 127),Z3873,(R u84 Z1225 84)⟩⟩,⟨⟨Z401,Z1512,Z2958,Z4026⟩,⟨Z618,(R u117 Z1888 117),Z3434,(R Z4163 u56 56)⟩,⟨Z961,Z2200,Z3697,Z961⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2616 u55 55) u59 59),Z3912,(R (R Z1285 u81 81) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),Z2643,Z3918⟩,⟨Z406,Z1525,Z2965,Z4033⟩,⟨Z632,(R u34 Z1918 34),Z3460,Z632⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2219 u123 123),Z3721,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),(R u117 Z2729 117),Z3943⟩,⟨Z486,(R Z1653 u95 95),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4057⟩,⟨Z700,(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),Z3527,Z700⟩,⟨(R u117 Z1069 117),(R u109 Z2307 109),Z3774,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z231 65),(R u84 Z1429 84),(R u117 Z2781 117),(R Z3965 u79 79)⟩,⟨Z541,(R u39 Z1763 39),Z3196,Z4091⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u109 Z2097 109),Z3581,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R Z1181 u95 95),Z2344,Z3854,(R Z1181 u95 95)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1481,(R Z2910 u128 128),(R Z3999 u112 112)⟩,⟨Z596,(R u98 Z1829 98),Z3324,(R Z4139 u112 112)⟩,⟨Z935,(R u98 Z2158 98),Z3639,Z935⟩,⟨Z1235,Z2488,Z3896,Z1235⟩⟩⟩,⟨⟨⟨Z88,Z1341,(R (R Z2670 u20 20) u56 56),Z3924⟩,⟨(R u1 Z420 1),Z1542,Z2992,Z4039⟩,⟨Z652,(R u98 Z1938 98),Z3465,Z652⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2253,Z3747,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u84 Z175 84),Z1398,(R u117 Z2736 117),Z3947⟩,⟨Z512,(R (R Z1657 u95 95) u128 128),(R (R Z3119 u123 123) u128 128),Z4063⟩,⟨Z705,(R u39 Z2020 39),Z3540,Z705⟩,⟨(R u18 Z1087 18),(R u109 Z2315 109),Z3789,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1439,(R (R Z2805 u86 86) u114 114),(R (R Z3972 u79 79) u112 112)⟩,⟨Z548,Z1781,Z3222,Z4101⟩,⟨Z815,(R u109 Z2109 109),Z3602,Z815⟩,⟨Z1190,(R u109 Z2362 109),Z3862,Z1190⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R (R Z1497 u95 95) u125 125),(R u61 Z2919 61),Z4015⟩,⟨Z607,(R u98 Z1839 98),Z3333,Z4149⟩,⟨(R u84 Z948 84),Z2166,Z3665,(R u84 Z948 84)⟩,⟨Z1260,(R u34 (R u18 Z2551 18) 34),Z3901,Z1260⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1364 u31 31) u59 59),(R u84 Z2680 84),(R Z3931 u112 112)⟩,⟨(R u65 Z441 65),(R (R Z1552 u86 86) u90 90),(R (R Z3015 u90 90) u114 114),(R Z4046 u56 56)⟩,⟨(R u109 Z664 109),(R u98 Z1948 98),Z3491,(R u109 Z664 109)⟩,⟨Z1023,Z2265,Z3760,Z1023⟩⟩,⟨⟨(R u1 Z200 1),Z1406,(R u117 Z2745 117),Z3955⟩,⟨Z519,(R u34 (R u1 Z1669 1) 34),(R u63 (R u61 Z3125 61) 63),(R Z4070 u112 112)⟩,⟨Z718,(R (R Z2059 u103 103) u112 112),Z3559,Z718⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R u109 Z2325 109) u125 125),Z3799,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩,⟨⟨Z275,(R u61 Z1456 61),(R u127 (R u117 Z2843 117) 127),(R Z3978 u79 79)⟩,⟨(R Z560 u79 79),(R (R Z1795 u97 97) u103 103),(R (R Z3226 u125 125) u128 128),(R Z4120 u56 56)⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z2134 34),Z3617,(R (R Z826 u79 79) u112 112)⟩,⟨(R u84 Z1215 84),Z2374,Z3868,(R u84 Z1215 84)⟩⟩,⟨⟨Z394,Z1503,Z2946,Z4020⟩,⟨Z615,(R (R Z1877 u45 45) u53 53),Z3341,Z4156⟩,⟨(R u84 Z952 84),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3684,(R u84 Z952 84)⟩,⟨Z1280,Z2594,Z3907,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1370,(R u84 Z2691 84),Z3938⟩,⟨(R u65 Z449 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3086,Z4050⟩,⟨Z681,(R u39 Z1959 39),Z3498,Z681⟩,⟨(R Z1048 u53 53),(R Z2275 u112 112),Z3764,(R Z1048 u53 53)⟩⟩,⟨⟨(R u65 Z221 65),(R u84 Z1425 84),(R (R u117 Z2751 117) u125 125),Z3960⟩,⟨Z529,(R u98 Z1739 98),Z3177,Z4076⟩,⟨Z722,(R Z2089 u45 45),Z3575,Z722⟩,⟨(R Z1176 u95 95),Z2329,Z3830,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u61 Z1467 61),Z2901,Z3983⟩,⟨(R (R Z590 u16 16) u44 44),(R u34 Z1812 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4133 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),Z3632,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u84 Z1226 84),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3874,(R u84 Z1226 84)⟩⟩,⟨⟨Z402,Z1513,(R (R Z2959 u123 123) u125 125),Z4028⟩,⟨Z619,(R u117 (R u109 Z1898 109) 117),Z3439,(R Z4164 u56 56)⟩,⟨Z962,Z2203,Z3703,Z962⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2619 u55 55) u59 59),(R Z3914 u56 56),(R (R Z1286 u81 81) u90 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
