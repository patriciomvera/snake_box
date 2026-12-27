import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2498006 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686315) (lf 53332287234073) (lf 3162439)) (node (lf 96216999387271) (lf 16443154611) (lf 1908841) (lf 3408255)) (node (lf 48932092846103) (lf 1745097) (lf 13577380161132188991536) (lf 128657893703776)) (node (lf 1482925) (lf 114912858267791) (lf 1139544861982818492) (lf 1482925))) (node (node (lf 11208417415) (lf 1360112928808026126) (lf 68725987057741) (lf 3490139)) (node (lf 7674566190327676371080) (lf 12282282134) (lf 1080992019110232232) (lf 138548129792016)) (node (lf 483355) (lf 7047028807) (lf 203417436438578) (lf 483355)) (node (lf 127005875364007) (lf 123709085573325) (lf 3326211) (lf 127005875364007))) (node (node (lf 9597722763) (lf 132503030849705) (lf 53332555800657) (lf 3391851)) (node (lf 14161191059) (lf 103916399648923) (lf 1126029664987136202) (lf 1425454)) (node (lf 8117288054694580748428) (lf 12175328513094859710474) (lf 136355885252788) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 8855446076609906966728) (lf 3473695) (lf 15637749897))) (node (node (lf 112710479126669) (lf 11289668611578937106450) (lf 1884387) (lf 3506547)) (node (lf 1237015) (lf 68723570860061) (lf 139104396091627) (lf 136351925076026)) (node (lf 6509830173) (lf 14832738507) (lf 68727329366109) (lf 6509830173)) (node (lf 129205167038635) (lf 14832804051) (lf 3424567) (lf 129205167038635)))) (node (node (node (lf 9799024774) (lf 11879686285) (lf 5570650139) (lf 3342667)) (node (lf 113811198697607) (lf 1499191) (lf 66527500755017) (lf 3539327)) (node (lf 87971199107220) (lf 56630151028807) (lf 132507057856689) (lf 128658296356966)) (node (lf 56628003282983) (lf 999913480378695822) (lf 8658067577) (lf 56628003282983))) (node (node (lf 110511187370119) (lf 792729753094504590) (lf 139103322218701) (lf 3440993)) (node (lf 7674638256168252833928) (lf 31339772715033) (lf 59930565173323) (lf 113259898847256)) (node (lf 102814874558603) (lf 15638012103) (lf 8121131093) (lf 102814874558603)) (node (lf 1035927981128999046) (lf 132505178595529) (lf 3482023) (lf 1035927981128999046))) (node (node (lf 10403045515) (lf 797232803100295312) (lf 12987084341976316379168) (lf 3539307)) (node (lf 12013756563) (lf 138001260109995) (lf 1126029114627145898) (lf 123157516910646)) (node (lf 8117414157133615890572) (lf 129206509461643) (lf 13872528070710125199416) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 1728595) (lf 3227941) (lf 58827831877675))) (node (node (lf 1140973579) (lf 102816619585683) (lf 1612345848116297798) (lf 3342709)) (node (lf 3691175955) (lf 139100906021045) (lf 139104127639725) (lf 1884262)) (node (lf 88521223381137) (lf 15906611405) (lf 14020102025498287898684) (lf 88521223381137)) (node (lf 129205167022219) (lf 16443416725) (lf 3359035) (lf 129205167022219)))) (node (node (node (lf 4764852231) (lf 8707709976289488486540) (lf 190221015138330) (lf 3457359)) (node (lf 1187857) (lf 1396146674501828630) (lf 132506789404873) (lf 102264245534736)) (node (lf 1269787) (lf 13893181639) (lf 132506990739632) (lf 131957099724906)) (node (lf 56628003266567) (lf 53331750412361) (lf 8658034785) (lf 56628003266567))) (node (node (lf 900812294115631238) (lf 96218677297294) (lf 139103053652125) (lf 3309923)) (node (lf 3422740499) (lf 33539064487979) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 102264984453258) (lf 15638012041) (lf 68727597867061) (lf 102264984453258)) (node (lf 7046766631) (lf 132505178595473) (lf 3162383) (lf 7046766631))) (node (node (lf 13624369291) (lf 1080961228892078224) (lf 123709958095056) (lf 3342701)) (node (lf 1220629) (lf 1126003273486450858) (lf 62129722712109) (lf 136351656640566)) (node (lf 1812127759) (lf 5436448843) (lf 2040052) (lf 1812127759)) (node (lf 58827831861259) (lf 14295916691) (lf 3162411) (lf 58827831861259))) (node (node (lf 3154239499) (lf 3825639475) (lf 128108608643271) (lf 3449251)) (node (lf 10268893331) (lf 139100905971869) (lf 139104127393965) (lf 2064508)) (node (lf 88521156264080) (lf 44535523139599) (lf 139104664527069) (lf 88521156264080)) (node (lf 1053944578930204810) (lf 122059885166742) (lf 3309885) (lf 1053944578930204810)))) (node (node (node (lf 11208302727) (lf 25841409253391) (lf 8389402717) (lf 3244369)) (node (lf 114908697043081) (lf 100617260679318) (lf 136905372803273) (lf 126453501706256)) (node (lf 3959644179) (lf 15503777927) (lf 7852417075) (lf 138554572243056)) (node (lf 127005338443943) (lf 62128917192781) (lf 3195139) (lf 127005338443943))) (node (node (lf 2885804043) (lf 62125695688721) (lf 1843423) (lf 3506535)) (node (lf 5570453523) (lf 1414163272303001626) (lf 138004616011947) (lf 126454307012636)) (node (lf 121506840682651) (lf 7181279307) (lf 136905641074869) (lf 121506840682651)) (node (lf 11342766217) (lf 132506252353737) (lf 3490077) (lf 11342766217))) (node (node (lf 112709673787531) (lf 3557187603) (lf 123709823778976) (lf 3482023)) (node (lf 99516339626131) (lf 1126002723126591642) (lf 68727060930605) (lf 123157785346106)) (node (lf 157231907782670) (lf 7315529805) (lf 16980598971) (lf 157231907782670)) (node (lf 102816082665643) (lf 6241820755) (lf 3457327) (lf 102816082665643))) (node (node (lf 5301985295) (lf 7852204085) (lf 127558852821190) (lf 3391869)) (node (lf 12282159251) (lf 1135011022429847708) (lf 1135039063399170220) (lf 131955220676686)) (node (lf 1008894837687255184) (lf 1504246261309030414) (lf 1139548161054703836) (lf 1008894837687255184)) (node (lf 7315234859) (lf 122059885166742) (lf 3195205) (lf 7315234859))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 66526963769369) (lf 3211591)) (node (lf 113809185431687) (lf 16443220149) (lf 66528037642343) (lf 3441023)) (node (lf 84122774184073) (lf 1745101) (lf 13577380161132188794928) (lf 131956428636256)) (node (lf 12081004712) (lf 999913480378728646) (lf 3129472) (lf 12081004712))) (node (node (lf 13355901063) (lf 97318524510351) (lf 68725987057693) (lf 3318163)) (node (lf 7674638247921714299016) (lf 100617260679318) (lf 1117020816129196200) (lf 85772107743256)) (node (lf 3959644179) (lf 5973352521) (lf 203416228479026) (lf 3959644179)) (node (lf 127005338427527) (lf 132505178595533) (lf 3350935) (lf 127005338427527))) (node (node (lf 10403029131) (lf 132503030849681) (lf 53332287299617) (lf 3441003)) (node (lf 10403111059) (lf 138001394393267) (lf 1126029664987136170) (lf 102266795671606)) (node (lf 8117414157133615939732) (lf 129206509478091) (lf 138554908508340) (lf 8117414157133615939732)) (node (lf 1400875) (lf 8265082710607389065360) (lf 3490079) (lf 1400875))) (node (node (lf 112711552966797) (lf 102816619602099) (lf 1917155) (lf 3539315)) (node (lf 1677910035) (lf 68723570745373) (lf 132507057873101) (lf 138550948364346)) (node (lf 2214797329) (lf 15906480331) (lf 14020102025498824900700) (lf 2214797329)) (node (lf 102816082649227) (lf 16443416787) (lf 3473719) (lf 102816082649227)))) (node (node (node (lf 1105927) (lf 15906250925) (lf 190221686292554) (lf 3359055)) (node (lf 783705509597364358) (lf 31339772698647) (lf 66527500754985) (lf 83572547584016)) (node (lf 84122707067016) (lf 56630151012359) (lf 132507057660081) (lf 131956831289446)) (node (lf 56628540153895) (lf 999912930287337614) (lf 8658067569) (lf 56628540153895))) (node (node (lf 92919001391241) (lf 96768768688294) (lf 123709890863261) (lf 3490145)) (node (lf 1204243) (lf 66524279136297) (lf 59930565173291) (lf 123155503644696)) (node (lf 85772310036618) (lf 13490512009) (lf 8121131061) (lf 85772310036618)) (node (lf 1035927981531652230) (lf 114912858284177) (lf 3514795) (lf 1035927981531652230))) (node (node (lf 11476787339) (lf 1080961229026328744) (lf 12987084341976047943712) (lf 3178861)) (node (lf 14161240211) (lf 138001260109979) (lf 1941613) (lf 126456051843126)) (node (lf 2214813719) (lf 113263389532298) (lf 13872528070709319761976) (lf 2214813719)) (node (lf 32438747488267) (lf 696403) (lf 3260709) (lf 32438747488267))) (node (node (lf 3154255887) (lf 100067639189650) (lf 1612345848116297766) (lf 3252619)) (node (lf 3691175943) (lf 103916399599773) (lf 139104396091597) (lf 1917034)) (node (lf 123705863938201) (lf 15906480269) (lf 139105067245805) (lf 123705863938201)) (node (lf 837765199746654346) (lf 14161600663) (lf 3391803) (lf 837765199746654346)))) (node (node (node (lf 4764917767) (lf 1433647) (lf 1810525) (lf 3490127)) (node (lf 88520417992841) (lf 1396146674501730326) (lf 132506789404841) (lf 1179664)) (node (lf 3959660571) (lf 15503794375) (lf 132506990543024) (lf 136355146301546)) (node (lf 56628540137479) (lf 62128917192783) (lf 8657969249) (lf 56628540137479))) (node (node (lf 900812294652502150) (lf 1450033) (lf 1135030266232471756) (lf 3342691)) (node (lf 5570224147) (lf 33539064422427) (lf 1630362445917274154) (lf 1277980)) (node (lf 1286173) (lf 1044949476249747592) (lf 13724936103172250435636) (lf 1286173)) (node (lf 7046832169) (lf 132506252353741) (lf 3244303) (lf 7046832169))) (node (node (lf 13624500363) (lf 1466419) (lf 123709958095008) (lf 3285391)) (node (lf 86321931657363) (lf 1126003273486450842) (lf 68726792478797) (lf 138550679928886)) (node (lf 157232310468630) (lf 6241755211) (lf 16712106216) (lf 157232310468630)) (node (lf 10994520702001000833034) (lf 14228807826) (lf 3244331) (lf 10994520702001000833034))) (node (node (lf 5301723147) (lf 4094074931) (lf 128108608643239) (lf 3187075)) (node (lf 100615582834823) (lf 139100905906333) (lf 1135039063399415980) (lf 123159127523406)) (node (lf 123156108116120) (lf 44535523106831) (lf 139104664527037) (lf 123156108116120)) (node (lf 1417261) (lf 14899888278) (lf 3350935) (lf 1417261)))) (node (node (node (lf 10134610055) (lf 1360113478899417126) (lf 6510321693) (lf 3359067)) (node (lf 97317584773257) (lf 12282380454) (lf 136905372803241) (lf 128652524994576)) (node (lf 221203) (lf 1035941177416278150) (lf 6644457523) (lf 138555109113976)) (node (lf 100616656707719) (lf 62128917192777) (lf 3227907) (lf 100616656707719))) (node (node (lf 5033287691) (lf 97318524526737) (lf 15101321423) (lf 3178857)) (node (lf 10134659219) (lf 1414163272302936090) (lf 130307900137643) (lf 128653330300956)) (node (lf 121506840682645) (lf 7181295691) (lf 139104664330421) (lf 121506840682645)) (node (lf 15637749927) (lf 123709085524113) (lf 3359007) (lf 15637749927))) (node (node (lf 95118293049483) (lf 3959873587) (lf 1859683) (lf 3506545)) (node (lf 99516339658901) (lf 1548349) (lf 13429734148749316948012) (lf 126456320278586)) (node (lf 1318945) (lf 5436448781) (lf 16846250171) (lf 1318945)) (node (lf 96218878664843) (lf 7852433491) (lf 3522863) (lf 96218878664843))) (node (node (lf 81605370723237347941498886) (lf 7852236853) (lf 127558852821158) (lf 3416479)) (node (lf 12282159239) (lf 1135011022027194524) (lf 1974385) (lf 136353267253326)) (node (lf 160532187676712) (lf 1504245711217672206) (lf 1139548161054703804) (lf 160532187676712)) (node (lf 4094042157) (lf 66526963769429) (lf 3227973) (lf 4094042157))))) (node (node (node (node (lf 1204359) (lf 15906218155) (lf 6241804363) (lf 3342663)) (node (lf 113811198713999) (lf 16443154581) (lf 62129454243913) (lf 3473791)) (node (lf 720660063086346376) (lf 14228750536) (lf 13577380161131920359472) (lf 136354475212896)) (node (lf 1368103) (lf 936862535504150670) (lf 2056415) (lf 1368103))) (node (node (lf 13356032135) (lf 97318524477583) (lf 139103322218709) (lf 3375457)) (node (lf 7674638256168252850316) (lf 31339772813337) (lf 1117024664621220008) (lf 102264782405656)) (node (lf 3959644171) (lf 7047159881) (lf 2007157) (lf 3959644171)) (node (lf 819750800968704134) (lf 114912858316945) (lf 3416479) (lf 819750800968704134))) (node (node (lf 11476770955) (lf 132503030833297) (lf 12987084341976316444752) (lf 3457387)) (node (lf 12013723795) (lf 138001394393259) (lf 1062978719843958954) (lf 1490998)) (node (lf 8117414157133615939724) (lf 113813212455051) (lf 2039929) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 8855378520966094717072) (lf 3522847) (lf 32438747504683))) (node (node (lf 918828891648401546) (lf 100617462112403) (lf 1892455) (lf 3277173)) (node (lf 1677910023) (lf 11658900734476825231388) (lf 132507057873069) (lf 1687630)) (node (lf 6509830169) (lf 14832771277) (lf 14020102025498824900668) (lf 6509830169)) (node (lf 129205167055019) (lf 14295916693) (lf 3506487) (lf 129205167055019)))) (node (node (node (lf 1543626759) (lf 12684992653) (lf 190221686292506) (lf 3408207)) (node (lf 927820697673220230) (lf 30239992635415) (lf 13282196226605859799080) (lf 85771570872336)) (node (lf 87971199107208) (lf 1468216364308684806) (lf 132506789224625) (lf 136354877866086)) (node (lf 30239724199943) (lf 1712209) (lf 8658067553) (lf 30239724199943))) (node (node (lf 110511187435657) (lf 96768768688270) (lf 139103322218653) (lf 3514795)) (node (lf 1543675923) (lf 66524279136281) (lf 59930564976683) (lf 138548666662936)) (node (lf 102265051635858) (lf 15638077641) (lf 8389566549) (lf 102265051635858)) (node (lf 1384489) (lf 132506252353743) (lf 3547567) (lf 1384489))) (node (node (lf 13624270987) (lf 1080961229026328720) (lf 123710025212113) (lf 3244397)) (node (lf 14161436819) (lf 138001260044443) (lf 68727060930667) (lf 128655075131446)) (node (lf 2214813711) (lf 128656552321162) (lf 16712106216) (lf 2214813711)) (node (lf 58827831894059) (lf 5704933395) (lf 3309861) (lf 58827831894059))) (node (node (lf 5301739535) (lf 102266662445202) (lf 1612345848116068390) (lf 3375481)) (node (lf 10256632912558071889926) (lf 139100906021037) (lf 139104396091565) (lf 1966192)) (node (lf 123705863938193) (lf 8707854109071898132620) (lf 139105067245789) (lf 123705863938193)) (node (lf 1053944579064430763) (lf 14966907031) (lf 3506491) (lf 1053944579064430763)))) (node (node (node (lf 4765048839) (lf 26941189349391) (lf 6510321749) (lf 3539279)) (node (lf 97317584773263) (lf 1396146124410372118) (lf 136904835915977) (lf 113259361976336)) (node (lf 237595) (lf 15503843527) (lf 132506722107568) (lf 138554169589866)) (node (lf 100617059377319) (lf 53331750412305) (lf 3162371) (lf 100617059377319))) (node (node (lf 1138699) (lf 62125695688749) (lf 1008927826794610844) (lf 3424615)) (node (lf 3422773267) (lf 32439015923739) (lf 1630361895557480490) (lf 113260167282716)) (node (lf 85837127663781805736280084) (lf 1663051) (lf 139104933028053) (lf 85837127663781805736280084)) (node (lf 7046897705) (lf 123709085556881) (lf 3277079) (lf 7046897705))) (node (node (lf 7453250302387237781643) (lf 3691421747) (lf 1013431976714698912) (lf 3375473)) (node (lf 99516071190675) (lf 1126003273486385306) (lf 68726792478765) (lf 1523770)) (node (lf 157232310468622) (lf 7315497035) (lf 2040040) (lf 157232310468622)) (node (lf 10994736874783114616842) (lf 1744981) (lf 3309867) (lf 10994736874783114616842))) (node (node (lf 3154239495) (lf 7852171315) (lf 128108608413863) (lf 3219847)) (node (lf 10268893319) (lf 1135011022429913260) (lf 1080994218401956012) (lf 126457662455886)) (node (lf 123156108116112) (lf 1504246261309063238) (lf 139104664395965) (lf 123156108116112)) (node (lf 3288703019) (lf 14094483606) (lf 3547567) (lf 3288703019)))) (node (node (node (lf 11208351879) (lf 1360113478899417102) (lf 8389369885) (lf 3391835)) (node (lf 114910844690577) (lf 12282380438) (lf 132506789159081) (lf 131951059927056)) (node (lf 3959644171) (lf 1646665) (lf 203417436569682) (lf 3959644171)) (node (lf 127005875314855) (lf 62128917192721) (lf 3260675) (lf 127005875314855))) (node (node (lf 2885902347) (lf 132503030849709) (lf 1827023) (lf 3309929)) (node (lf 10403094675) (lf 1414162721943142426) (lf 138004481728715) (lf 131951865233436)) (node (lf 121506572181645) (lf 5302214667) (lf 138555110105300) (lf 121506572181645)) (node (lf 11879653513) (lf 132505178546321) (lf 3408159) (lf 11879653513))) (node (node (lf 112710479093899) (lf 3691405331) (lf 7181492323) (lf 3391859)) (node (lf 117108525703317) (lf 68723570860085) (lf 13429788191944845393964) (lf 128655343566906)) (node (lf 2214830105) (lf 7315628109) (lf 138555311341754) (lf 2214830105)) (node (lf 129204361732267) (lf 6241853525) (lf 3277107) (lf 129204361732267))) (node (node (lf 96216999387275) (lf 12685058227) (lf 127558852591782) (lf 3359103)) (node (lf 819738705199775878) (lf 178126521466952) (lf 62129722695729) (lf 138552290541646)) (node (lf 1417385) (lf 122609573945547) (lf 1139548161054572732) (lf 1417385)) (node (lf 7315267629) (lf 53332287332377) (lf 3293509) (lf 7315267629))))) (node (node (node (node (lf 1204363) (lf 12685025453) (lf 6241738779) (lf 3162443)) (node (lf 113811198697611) (lf 1098981675319574676) (lf 62129454243881) (lf 3506559)) (node (lf 720660063086346376) (lf 1630279) (lf 132507057856721) (lf 138553498501216)) (node (lf 30239724216359) (lf 999913480378728590) (lf 2048222) (lf 30239724216359))) (node (node (lf 84122371432583) (lf 96218744414351) (lf 123709890928797) (lf 3408225)) (node (lf 7674638256168252850312) (lf 66524279136309) (lf 1925227) (lf 1245208)) (node (lf 102814874558611) (lf 14027399367) (lf 8389599349) (lf 102814874558611)) (node (lf 1035923583082487942) (lf 123709085573321) (lf 3449251) (lf 1035923583082487942))) (node (node (lf 13624254603) (lf 132503030800529) (lf 12987084341976316444704) (lf 3506539)) (node (lf 14161207443) (lf 102816351084699) (lf 1126029664986939562) (lf 113261912113206)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 13872528070710125199448) (lf 8117414155484147122316)) (node (lf 58827026571307) (lf 8855446076609772716176) (lf 3178789) (lf 58827026571307))) (node (node (lf 1171471) (lf 102816485367955) (lf 57731273252903) (lf 3309941)) (node (lf 3691192343) (lf 103916399665309) (lf 139104127639757) (lf 1835104)) (node (lf 6509830161) (lf 15906513101) (lf 14020102025498824769596) (lf 6509830161)) (node (lf 129204361715851) (lf 16443482325) (lf 3522871) (lf 129204361715851)))) (node (node (node (lf 2617368583) (lf 15906349229) (lf 190221686226970) (lf 3440975)) (node (lf 927837190347636870) (lf 1396146674501828646) (lf 136905372803303) (lf 100065222246416)) (node (lf 87971199090824) (lf 1468229558448218118) (lf 132506990739664) (lf 138553901154406)) (node (lf 56628540203047) (lf 53331750412365) (lf 8658034801) (lf 56628540203047))) (node (node (lf 110512261243017) (lf 96768768655502) (lf 139103053717661) (lf 3539297)) (node (lf 1812127763) (lf 1531963) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 102265051635850) (lf 14027399305) (lf 8389566517) (lf 102265051635850)) (node (lf 3825541159) (lf 123709085573265) (lf 3383707) (lf 3825541159))) (node (node (lf 11476885643) (lf 1080961229026295952) (lf 123709890896033) (lf 3309933)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 62129722712141) (lf 131953610063926)) (node (lf 2214780943) (lf 1679437) (lf 16712106216) (lf 2214780943)) (node (lf 58827026554891) (lf 679955) (lf 3326245) (lf 58827026554891))) (node (node (lf 43433863553039) (lf 1482805) (lf 1612345298024710182) (lf 3424633)) (node (lf 100615582834835) (lf 139100906021021) (lf 132507057627309) (lf 2031736)) (node (lf 123705863905425) (lf 1695823) (lf 139105067180253) (lf 123705863905425)) (node (lf 1053937981860438154) (lf 14899888326) (lf 3522875) (lf 1053937981860438154)))) (node (node (node (lf 9597689991) (lf 26941189316623) (lf 6510321741) (lf 3211601)) (node (lf 114909770817679) (lf 100617327796375) (lf 136904835915945) (lf 123154966773776)) (node (lf 3959660571) (lf 13893165191) (lf 1085497268139327664) (lf 136355548954736)) (node (lf 96218610196615) (lf 62127843434513) (lf 3187075) (lf 96218610196615))) (node (node (lf 1006739467) (lf 62125695688745) (lf 1135028616360984732) (lf 3457383)) (node (lf 5570256915) (lf 1414163272303001642) (lf 130307900334251) (lf 123155772080156)) (node (lf 85837127663781805736280076) (lf 5302231115) (lf 139104933028021) (lf 85837127663781805736280076)) (node (lf 11879653543) (lf 132505178579089) (lf 3391773) (lf 11879653543))) (node (node (lf 86321394720907) (lf 3959857203) (lf 123709957996704) (lf 3457393)) (node (lf 117108257235091) (lf 9224218816401005428890) (lf 68727060930637) (lf 113262180548666)) (node (lf 157232310435854) (lf 6241787981) (lf 16980599019) (lf 157232310435854)) (node (lf 10994736881380184383498) (lf 5973385299) (lf 3359023) (lf 10994736881380184383498))) (node (node (lf 5301723143) (lf 4094107701) (lf 127008828350631) (lf 3375485)) (node (lf 12282175639) (lf 1135011022429913244) (lf 1135037413930401964) (lf 128656685744206)) (node (lf 123156108083344) (lf 1504246261309063182) (lf 139104127525053) (lf 123156108083344)) (node (lf 4094009387) (lf 14899789974) (lf 3178821) (lf 4094009387)))) (node (node (node (lf 13355835527) (lf 1360113478899384334) (lf 68725987057749) (lf 3440987)) (node (lf 6493974569610265067656) (lf 100617260679318) (lf 136904835670185) (lf 136349106503696)) (node (lf 221195) (lf 5973286983) (lf 203417436569650) (lf 221195)) (node (lf 100617059360903) (lf 101553901283135817486237712) (lf 3293443) (lf 100617059360903))) (node (node (lf 5033385995) (lf 97318524493969) (lf 1843297) (lf 3342697)) (node (lf 12013707411) (lf 103916399648939) (lf 138004481532075) (lf 138548935098396)) (node (lf 6936696433977169445004) (lf 7181262859) (lf 138555110105268) (lf 6936696433977169445004)) (node (lf 15637815465) (lf 132506252353681) (lf 3440927) (lf 15637815465))) (node (node (lf 95118293082253) (lf 3959840787) (lf 194620672491619) (lf 3424627)) (node (lf 954862087519248530) (lf 68723570860077) (lf 13429788193594314162220) (lf 131953878499386)) (node (lf 2214830097) (lf 14027432139) (lf 2072701) (lf 2214830097)) (node (lf 102815948431499) (lf 7852433429) (lf 3408183) (lf 102815948431499))) (node (node (lf 113809185431691) (lf 12148170901) (lf 127008761233574) (lf 3383707)) (node (lf 1253401) (lf 1679561) (lf 13577380161132188991568) (lf 126458870415456)) (node (lf 1482921) (lf 114912858300559) (lf 1139548160517701820) (lf 1482921)) (node (lf 7315365933) (lf 66526963769417) (lf 3342661) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c7634982390d81 0x54a2ddc67f0b75 0xe941c3471f8242 0x19be338866e8e43) (w 0x151a2ebc67f0bad 0x16ec31247238906 0x160a393c1570e4b 0x18922d7c5af0cfa)) (q (w 0x19fc33e47298cfe 0x160c396c6250e57 0x17a2398c44b0e5f 0x16a431b45e98cfe) (w 0x19b2399c46f0c6f 0x1292395c5830e56 0x6c1c447358376 0x1ce633f86548e6f))) (q (q (w 0x160c282873b8cfa 0xe941d583048e7b 0x1d062d685c48e7f 0x13742fd866b0c99) (w 0x79411844dd85fa 0x1d160c7821a8e87 0xa823a3c1c305a9 0x3ce0798749833e)) (q (w 0x160a3a5c41b0d79 0x16b4344474d8d0e 0x17022e2c5c50b06 0xa723a7c5d90cb2) (w 0x4840aa475181c2 0x1d560e6821c8ea7 0x162429882dd0ac9 0x9418981a685bb)))) (q (q (q (w 0x59407381568a63 0x80c102857a8eaf 0x1d6e0b586e68eb3 0x11ea3aec4e10a1d) (w 0x1ba4247875f8342 0x1bbc37686c10d8a 0x1d8e27084c08ec3 0x1d9637882ef0da9)) (q (w 0x18aa3b3c3ad08ad 0x196430847698c5a 0x115a3b5c6850c23 0x18b4309476d8772) (w 0x169e2d385e08c27 0x186a2f0c7250891 0x1c96312861b8cfe 0x17fa2f5c67b0bd5))) (q (q (w 0x1dbe2e782fd0b46 0x10a421283a70609 0xe0a3b8c45308ae 0x1a0c2c14773862a) (w 0x1dc621d87708d07 0x1dd621484250609 0x4b23bbc5a90bb1 0xc12096c12f000e)) (q (w 0x16ac2f2412f8742 0x1a122f2c5c3052a 0x1de62c185d90cb2 0x16b42ed477b843e) (w 0x1df633d86788bb7 0xbf22d5c5ab0b85 0x168c2e7477f8bee 0x197429045a382f6))))) (q (q (q (q (w 0x12411845a58b4a 0x1e062ac85868b9f 0x1e0e169804f05a1 0x8aa2ebc5d70c49) (w 0x96c15c478583ca 0x1e2621d85868f0f 0x189433fc67f0c15 0x1e3633d861c8f17)) (q (w 0x11423c7c5890ddd 0x12643ba83050766 0x1e462a885550a6a 0x11ba3c9c3110711) (w 0x163c37747958a36 0x1e6630885c08f2f 0x1644377479b86f2 0x3c4085479d8dce))) (q (q (w 0x16a42e081568f3f 0x13404545d98bb2 0x183a3d0c3890706 0x68411847a38ce2) (w 0x1e9e241846c8f4b 0x16140f185cf05a9 0x1ea622e87008b9f 0x1ada3d5c27f01bd)) (q (w 0x78c11647ad822a 0x17662ec821e8f5f 0x1ec621882f3028d 0x128a3d9c3d107e5) (w 0x1ed62898511065a 0x1ae23dbc28104d9 0x18b434347b98226 0x17140ab45c38b86)))) (q (q (q (w 0x3bc134829c8d0f 0x16a62d486568f77 0x195e02884c708c5 0x1ef635b841d0e0d) (w 0x1efe101820f098d 0xf1e1808303078d 0xd323e0c6710cbd 0x1f0e1c4838b06be)) (q (w 0x1f16022804b013d 0x152a3e3c5270acd 0x19cc2ca454b8cda 0x5ec00085c70f93) (w 0x1f360e381cf0f97 0x232ec67b0cb9 0xe222cac5970b2a 0x149c29045978046))) (q (q (w 0x8040f847cf84b6 0x1f4e12d82908fa3 0x8823eac3a90609 0x16b42f747d7831e) (w 0x17be0c7846e8b5b 0x1f6602780510991 0x1f6e025804d0991 0x1f761ce82390a09)) (q (w 0x182a3efc4e10985 0xb6c2be460b8e72 0x13842bc47398a4a 0x1f8e07883f08fc3) (w 0x1912199c4810665 0xa0c2bc46458cb2 0x81c11646598afe 0x6dc11647e58406)))))) (q (q (q (q (q (w 0x1fa614085408fcf 0x177c320c67b0c81 0x5e61d881788fd7 0x190a3f6c50b09e9) (w 0x12bc32fc65f0ce2 0x16b415b47ef8a3a 0x1fce1f3857e8fe3 0x181a3fac48108d1)) (q (w 0xeb422846078ce6 0x1fe626685688fef 0xfda3fdc2ad0ddd 0x141e947fd8622) (w 0x200626685028fff 0xe2a338c6710c69 0xb843594803862a 0x201e0c08250900b))) (q (q (w 0x143c28981bf0945 0xab415086c49013 0x202e12982a2855b 0x1baa406c1cd0da9) (w 0xf84182480f898e 0x93c0be824c9023 0x1ba422e86ea849b 0x204e1f083d2849f)) (q (w 0x1302097c3a7025d 0x1f242fb48158ab6 0x114a2fbc2fd0002 0xf4a3e4c3f307c2) (w 0xee418248178196 0x115c1b284529033 0x1dbe3b7817a9037 0x1bc240ec49f0a99)))) (q (q (q (w 0xe74225481f8b1a 0x196e316865a9043 0x16f2411c2650539 0x1cbc22348258cf6) (w 0x20a63c68680904f 0x1064415c5830816 0xcf42fb482d8b1a 0x5b41e24337866e)) (q (w 0xc0c180845108a6 0x20c61b484f6905f 0xad625a82b50a45 0x12ba419c5250a8d) (w 0x123c28a4835899a 0x1876412861c906f 0x103a40cc3b31031 0x20c2412c33b022a))) (q (q (w 0x20e628a850f0416 0x66400481db0305 0xa0c16841db8346 0x57c351483b8502) (w 0xc541fc483d8d16 0x1064207483f887a 0x1f9e3f382309083 0x210e0288049070d)) (q (w 0x21162068725088d 0x170e2c185c302a9 0x17cc304484780f2 0x182600083410b42) (w 0x21261a184e70981 0x13fa315c65b0c55 0x13fa32dc4850736 0x124c23d484b8726))))) (q (q (q (q (w 0xe44225484d833a 0x21460db81a6909f 0x209a429c6810b05 0x19ec34048558832) (w 0x1a062c186798cf2 0x215e20c85638ac6 0x4122ffc5ff05f9 0x141c2a64859804e)) (q (w 0x19f439484448a0f 0x1ca62d686888cfb 0x179a42dc583057a 0xa4434485e78bea) (w 0x8c1f942918b06 0x7c1c145f587de 0x19e42b2485d870e 0xb8415c46798b06))) (q (q (w 0x21862f3829490bf 0x218e2fa831b07dd 0x69a391c72b0e45 0x1cae14d829d0042) (w 0x21961b4836708a1 0xf8c2a84867860a 0x1cee39d858290d3 0xa72435c48308d1)) (q (w 0x125c2aa486d818e 0x17ee2fd82fc90df 0x1cd623c873508fd 0xaf2438c48f0a99) (w 0xc1c1fa48738242 0x21de0dd84a090eb 0xbf243cc121081d 0x7f426e45fd8bfa)))) (q (q (q (w 0x11bc0d8848c89bb 0x19f42c141b188d2 0xddc3c584488cfb 0x18b4310478b80da) (w 0x1ca639485828c43 0xd2a43dc065028d 0x21f626184c100a6 0x18d2394c7290571)) (q (w 0x1cb422446358f46 0x1e8e20c872d8b06 0x103243fc61306f1 0x1fda414c5831052) (w 0xc541f747f78876 0x220e247850e9103 0x5523b5c76b0b05 0xc1c1bc488580da))) (q (q (w 0x1b43cd8154910f 0x1eae05f87aa8f37 0x11423b9c43d0ee5 0x3c43d948898872) (w 0x18e03187b09117 0x20823d8c4390ff9 0x109c41747fd8b26 0x167e2cf80009043)) (q (w 0x22d0c5a10001 0x166c00045998b32 0x62ce80008b37 0x5ea2cec5c702f5) (w 0x172c0bd45c78b92 0x5ee2e6817a8b93 0x160a17ec5f905f9 0x1a142c145cb8d12))))))) (q (q (q (q (q (q (w 0x16de33d85b68b07 0x18022dcc62d0b71 0x19cc2d845cd8ce6 0x174633985d08b63) (w 0xbf22ccc6750b31 0x19ac2cd42fd8cea 0x171e33585c68b37 0x22fcc66b0bf5)) (q (w 0x194c2e440018ca6 0x167e311859e8b93 0x16822fdc6230bf9 0xf8c3f445a18be6) (w 0x17f61b387ec8be7 0x2152300c04f0cad 0x16343d146238b1a 0x5f425185148c5b))) (q (q (w 0x2024329c4f70416 0x19ae08b885e8caf 0x1dba339c3690a25 0x140a33ac4890916) (w 0x18740aa467b8e76 0x1a260c282a08d0b 0x1e8e1bd879902a9 0xe241c1804d0699)) (q (w 0x145410584f68fd3 0x133433d47ed8a1e 0x20be07d80088cf7 0x21563a685ab02a5) (w 0x1e6a42fc6810acd 0xf3c19b488d82be 0x22462668562911f 0x159c33585190819)))) (q (q (q (w 0x146628c85669127 0x215244ac4cb0981 0xbbc2be489781c2 0x226e21c85869133) (w 0x2244ec0e107ed 0x17ec31e489f803a 0x22862d0863e8c7b 0x170a451c4e110f9)) (q (w 0x17ec32745c3822a 0x136e0ff84db0c9f 0x1542452c04d0011 0x123c2aa48a78a4a) (w 0x22ae29a85509153 0x224a456c3c907e5 0xa42449c41d022e 0x33443648af84b6))) (q (q (w 0x22c6141857e90db 0xb4a459c2830a81 0x1f0430f48b584a6 0x20ae19d882a916f) (w 0x15e62bc88b30afd 0x1302459c603061d 0x4418748b986c2 0x19f61c9867c9177)) (q (w 0x181245ec45d095d 0x10c418248bf8b42 0x168c32848c1885e 0x230e29385628ca3) (w 0xfdc1f780c707a5 0x231e2488478918b 0x1dc2d048c98626 0x233622d851e9197))))) (q (q (q (q (w 0x11e2467c55b0b0d 0xc9c28748d18626 0xcb428848d38652 0x22ec1ba48d58a26) (w 0x3dc1fb48bb86ee 0xd5c1a9837491af 0x2366070815286af 0x13fc282835d09b9)) (q (w 0xd4c25744dd8906 0xca423d435386ba 0xc641fb48db88fe 0xb5413e826a91bb) (w 0x17840a948df85b2 0x238609482d48bc3 0x3c400448e383d2 0xa72473c0f511cb))) (q (q (w 0x206422a48e98192 0x20540f084f891d7 0x78416a48158992 0x135e26b84fe91db) (w 0x2312477c43908a5 0x2312478c301064e 0x22b2189c3010626 0xf2429048f381c2)) (q (w 0x124423048f584a6 0x155c270875d10fa 0x43c05d80de91ef 0x14942a748f9821a) (w 0x171c2e981d491f7 0x11e401281a483ab 0x126418245c788f6 0x234624a88d08ba7)))) (q (q (q (w 0x143a47ec4990aa9 0x12542aa48ff89c6 0x240e2a185509203 0x241627487bf0afd) (w 0x241e1fb84750541 0x15fa2a7c5370a9d 0x15f2484c4e905da 0x9aa485c53705d2)) (q (w 0x243616882d50192 0x17462ce85d103a5 0x243e34187c10a39 0x2252488c48108f1) (w 0x11d41fa4895866a 0x15542a882a107c6 0x98c169491381ee 0xa0c2a1491585ce))) (q (q (w 0x13a4179857e922f 0x155c2c349198aae 0x247624d85549237 0x222248fc02b0219) (w 0x150a490c35f06c2 0x1542491c4a102fe 0xbcc0c149258a6e 0x10e4462492785e2)) (q (w 0x24ae49281829253 0x23fa447c3cb111d 0x1f0434148ff9032 0x145e1228516925b) (w 0x27a497c0e702a5 0x13b42bd493180be 0x224e17088929267 0x11e249ac4e30609)))))) (q (q (q (q (q (w 0x11742344937862a 0x103249dc3071273 0x14e42a8493d8242 0xc5c39b83f6927f) (w 0x250645583048e6f 0x224a1c07f0715 0x181c1a0494580fe 0x123c0d343418efe)) (q (w 0x9d429946078936 0xc124a3c51d0a46 0x91428949498a6a 0xe224a6c4e51297) (w 0xc543b98737114a 0x253e14182d28ee7 0xc543b980c707ed 0x155c3f047739102))) (q (q (w 0xc0418888c492a3 0x2556025838692a7 0xc3206bc0d7019d 0x11ac17e80150c06) (w 0x180e17e860292af 0x11aa4acc3010869 0x5520c5c48b0316 0xc1c234495b8222)) (q (w 0x257e1a4838692bb 0x143a390c3430e41 0xe8c3ea496186c6 0xea424c87ec8fab) (w 0xd8c3294963860a 0x25864b087ec8ca7 0x2042329c6531011 0x1774130481186c2)))) (q (q (q (w 0x1776129852284c3 0x20fa4b2c43d0b0d 0x60a41fc0cb0186 0x13ac2bc454f8a9e) (w 0x6dc0d249678606 0x1ff4315850492d3 0x120c282462b873a 0x25b61f3830492d7)) (q (w 0x1a1608a86851049 0x25024b7c5ad0575 0x10324b8c3a30752 0x31c0044973822e) (w 0xc5c1fb49758042 0x1b4c17786ae92ef 0xb62357c4190836 0x149c368497983ca))) (q (q (w 0x46408e85a092f7 0x46c08f859e92fb 0x10ac213830492ff 0x137a4c0c4510857) (w 0x9f416c498386b2 0x8944b4498585aa 0x2041174225803a 0x261e121822c92d3)) (q (w 0x26262ad81e505a9 0x8b24c5c4610991 0x8f4116450b8a16 0x263e043838a931b) (w 0x26463f381a90461 0x8ba4c9c5590afd 0x66423d49958486 0x1c96392840a932f))))) (q (q (q (q (w 0x132426183630695 0x11561d784549333 0x266e0a280bd0291 0x8aa4cec1bb0351) (w 0x324168499f8332 0x81c28949a185aa 0x50c10680649347 0x4540aa49a58282)) (q (w 0x26a60c28230934f 0x20e18b80830711 0x147a4d5c67108d5 0x248c2a849ad84b6) (w 0x132c25849238aaa 0x26c616d857a935f 0xfda4d9c28104d5 0x1ed24dac3ef12ea))) (q (q (w 0xf0a4dbc17d047a 0x9f417d49b986be 0x31400449bb840e 0x26fe0f188de937b) (w 0x6924e0c1a10541 0x69623c847f0376 0x11fa23cc25b051d 0xc540d249c3862a)) (q (w 0x5fc136829c938b 0x1f2a4e3c2a1034e 0x13120c4c1910312 0x180c18649c988c2) (w 0x272e2ed821a8c07 0xfda4e6c34908c5 0xca41fb49cf862a 0x274e0c7845e93a3)))) (q (q (q (w 0x11fa2bac575122d 0xe2248bc01d003e 0x1fb61d487ed0652 0x4ba4eac48f08f5) (w 0x4bc22b49d7884e 0x12f625e834c93b3 0x12c2278c4f10afd 0x202a4edc1cd08ba)) (q (w 0x11d40d3480b830a 0x1fd63fa854c93bb 0x147a4efc5570f11 0x126428749e188ba) (w 0x130c1b184c893c7 0x1e4035869493cb 0x27a61cb850493cf 0x1a4a4f5c0790d0d))) (q (q (w 0x130a4f6c6e702ce 0x45435e49ef89ca 0x27ce1c9837693e3 0x13fc4fac3930dc9) (w 0x212e2c9884a93ef 0x1b923f8c7f10b95 0x167c2ea49f980f2 0x12444f41d383a6)) (q (w 0xb3a44fc22d0456 0x78c00449fb84d6 0xb544d0889e93fb 0x15ec1f3854093ff) (w 0x227a501c57f1403 0xd9c27b4a05847a 0x2422503c5110a2a 0xbb427485571402)))))))) (q (q (q (q (q (q (q (w 0x2806176890c9213 0x41a3f9c7f30a81 0x13b44db40298052 0x282627484c2936f) (w 0x282e0ec87e505a9 0xfdc18d830107a5 0x14fe3f9853e941b 0x1fce1ca839d0df1)) (q (w 0x1afe20c841b0d7d 0x9b2507c8190a29 0x106c3584a11819a 0x13842884a138db2) (w 0x285e19d8374942b 0xa8a50cc33b06ed 0x156c4cc4a1b833e 0x28762ad81ee9333))) (q (q (w 0x287e16780c513f5 0x13d2510c45d0d95 0x7944cc436986d2 0x1ef635f87bc9333) (w 0xda62bd83690af9 0x288e48b81a3045d 0xc120cbc19712d1 0x8ba1dac3b50776)) (q (w 0x26f4512c01b0042 0xd943ba8434944f 0x27ba514c3e71182 0x21dc2aa4a2b83ba) (w 0x28b62a885430602 0xf0a517c3d307e9 0x13c16943c38606 0x161414082831076)))) (q (q (q (w 0x28ce1c984489463 0x41a51ac4830a01 0x22c43f04a37805a 0x28a42bf47e189c2) (w 0x123c28848b18af6 0x1d3430983769453 0x114251dc33b1473 0x13842bd4a3d9032)) (q (w 0x290619d840e947f 0x218a521c3bd0609 0x1418d4a458872 0x12c2523c3d3118a) (w 0x125c23d4a49839a 0x138c2488304892f 0x2936209857e9497 0xbe2527c43d070d))) (q (q (w 0x1b9a17bc2f70302 0xbcc2c042f9903e 0x1ccc2c1481f9182 0x944da473388ba) (w 0xcb42524a518006 0x28461408a1094a7 0xcb4250850d0459 0xc0418183c494ab)) (q (w 0x1c5252cc45114af 0xa0414d4a5b8676 0xfbc194886294bb 0x2986025822a94bf) (w 0x9b2531c3e307a5 0x2996150829b018a 0x8ba533c32f0061 0xefc4f34a6194c2))))) (q (q (q (q (w 0xb0c14d4a69875a 0x6ec1174a6b94ca 0xbfc3f64a6d837e 0x29be0ae892e8fdb) (w 0xb4c16a81e31379 0x1b3c1c986c694e3 0x29d606d810e94e7 0xa1a53bc0790d8d)) (q (w 0x159c06882530a4a 0x17ac3be81350572 0x1682068c2e10b6e 0xc122dbc5ff00e2) (w 0x82c2fe4a798a76 0x15d61f385748bfb 0x242a53dc0cb1025 0x10f4401490b8ab2))) (q (q (w 0x220621e88809007 0x2002471c55b11c5 0x10f404148018b16 0x29f621e89768107) (w 0x1fe23e3c5890f8d 0x7744c647f98b16 0x1f862ab87e094ff 0x1cda50dc0fb1435)) (q (w 0x10f44a94737887a 0x24162ab890492a7 0x2422519c5931465 0x156c40a49098302) (w 0x273e21e89ce902b 0x19f2391c58f0e45 0x164c4fb467d8b26 0x196e2c9865a93ef)))) (q (q (q (w 0x23da4dfc007137d 0x163c26e48f785fe 0x13d610284f489bb 0x2a062cd85b300f5) (w 0x11aa541c243141d 0x11d44ce4a8588ba 0xe543504a87804a 0x8140f84a898dfa)) (q (w 0x8ba25dc4bb00a6 0xd2a545c067030a 0x140d34a8d86be 0x13342584a8f84da) (w 0x13c44f4a918de2 0x11ec46d84a49527 0x1c3c241871a894b 0xf841e2845091b7))) (q (q (w 0x299254ac3010606 0x6145424a97833a 0x130402981ea9533 0x15742c341eb8986) (w 0x1a5c1cb86f29537 0x130c4f284f8953b 0xcd419d880e89f3 0x2a7e19d8410901f)) (q (w 0xfca550c33b0969 0x140954aa387c6 0x2a9e061812a954b 0xb4a554c1dd0455) (w 0x1c06182cf143a 0x30c0d38298943b 0x3dc14e4299800a 0x12de25b85109557)))))) (q (q (q (q (q (w 0x15fa501c5591405 0x14fc4994aad89da 0x8141684aaf89da 0x2ace13181829563) (w 0x248a55ac3e30a85 0x120c2a44ab787ce 0x156c0f289fe9573 0x2aee07285a093ff)) (q (w 0x2aca55ec39d0891 0x2afe16c82d505d6 0x2b061738263059d 0x66c561cab30539) (w 0x15642bd419b8042 0x2b1e2ad84c2958b 0xa8229fc53f1589 0x1552564c01d0036))) (q (q (w 0x98c2a14acb865a 0x2b060948ac0959b 0xa72567c20714c1 0x2b4613482cf0186) (w 0x2b4e27c820b0985 0xa6a56ac0f90539 0x6745594ad78342 0x1f1a56cc29d0542)) (q (w 0x17d2340c5890d02 0xb4a56dc54307c6 0xdea56ec55905d2 0xa8256fc74d0c26) (w 0x17143a94ae1832a 0x2682572c06d15c7 0x99414d4ae783b2 0x292432f851e95d3)))) (q (q (q (w 0x155c3ef465f88ba 0x197e12d865e8fbf 0x23ea2e3c48f0b8d 0x1f042df48fb8902) (w 0xcec37945bf8a3e 0x29243f5828e95d7 0x1fae12d845d031e 0x12341aa83db0c79)) (q (w 0x148c28f83210366 0x86c235846f096a 0x1ddc22e81cd0fd6 0x19742f186450c6e) (w 0x63c12d828f0bbe 0x177e0d48a608437 0x1cb22f1c0e107e5 0x1644398463d8b22))) (q (q (w 0x24be090892e8fd7 0x1ac2528c58514a1 0x2bbe0908aed822a 0x2bc60b181650d2d) (w 0x1d3e10e874f0ea5 0x17622ebc5d70439 0x1b6c073806b031e 0x1d3a579c6a50d22)) (q (w 0x272c2e5474f80d6 0x28cc03c87269397 0x2bd62c585828e4f 0x29ba57bc07906f5) (w 0x7845044a6f8226 0x6bc13c817a9413 0x2bee07a800895f3 0x2bf617c85370f39))))) (q (q (q (q (w 0x6045188a1d0011 0xa6c14e80210506 0x1842194a1d8502 0x167a57fc143027e) (w 0x1c743764b0180e2 0x1b340c787089607 0x92a582c21f0eaa 0x6f605280a1037a)) (q (w 0x552125c4130289 0x1d3a583c12100d6 0x107c2fd474f839a 0x2c2e29385649613) (w 0x135a586c5270e45 0x7cc27c44d78732 0x108420f85fe961f 0x213e1ff884e9623))) (q (q (w 0xb4a584c4211611 0xa9c2d14b1384ce 0x49c00445a38556 0x2c5e02b813e962b) (w 0x8b258cc12705a5 0x2ba45324b1b83ce 0x2c7620d863c95d3 0x12c23d7c07d0f5d)) (q (w 0x106422444b18c8a 0x2c86043822c963f 0x180e1fd83ff0c05 0x125a591c11d0b29) (w 0x38434344978332 0x13342588af4964b 0x2ca61df8512964f 0x60a4b7c96f0b95)))) (q (q (q (w 0x2cb61208b2b847a 0x10ec597c3af08ad 0x114c21383b49663 0x61414a4b3388ae) (w 0x162c1ce8b1e966b 0x2c7e0758594873b 0x2b400683230bed 0x159c1ad803707be)) (q (w 0x5540a984470892 0x1da433b8137026a 0x17b42f485b90b56 0xb8408984230572) (w 0x124c50a40378b1a 0x15fc46a88c0815b 0xcbc28a413589da 0x744ce41378662))) (q (q (w 0xf7e097845086b7 0x283a1edc3db0a65 0xed422c45b98932 0x1ca24cec5350bdb) (w 0x163c55c4a0f84b6 0x2ae63a0871e942b 0x55a59bc41b0e59 0xc842464b3981d6)) (q (w 0xa3a59dc46b08de 0x56259ec2ab030e 0x2c8a146c221051a 0x3a458f4b238232) (w 0x1d9e21d8766963f 0x1a0259fc3ff0889 0x10642b34b418832 0x1fc60e687f08acf))))))) (q (q (q (q (q (q (w 0x2762430c8610b95 0x13ac1824427884e 0x147c1ed85229687 0x494091859e87b7) (w 0x2d16119821e824b 0x144a580c0751601 0x24b428f4b4789c2 0x2d2658f859c925b)) (q (w 0x14525a5c5c502b1 0x7145a44b4d875a 0x2d3e3ba84529693 0x2d46100820b098d) (w 0x144c28a84ef0ba5 0x174e1db8a4289df 0x73415b4a4389de 0x2d5602f80a496a7))) (q (q (w 0x270414d8a61144d 0x11745934a278342 0x15441408a2c964f 0x2d5e46a88b0945b) (w 0x137a55ccab90b95 0xef428a46518ca2 0xcd41c244918922 0x2d6e56588b096b3)) (q (w 0x12d25aec4830e79 0x29925afc8530c82 0x18fc59d4b61832a 0x2d8e03c87528c7f) (w 0x29925b2c41310f1 0x5bc2294b678302 0x2dae0268b5096d3 0x1bc25b6c6230de1)))) (q (q (q (w 0x640854b6f8832 0xb9c175818296e3 0x2dd620c844696e7 0x1614470c1e311c1) (w 0x2de60948abe96ef 0xb525bdc0670d0d 0x2dfe1078b7d840a 0x2e0639787bd088d)) (q (w 0x85c5c1c22f0d81 0x8cc0338185170b 0x2e261838384970f 0x26ca5c5c0870fcd) (w 0x127c2aa49b38192 0x28a25c7c305171b 0xbea5c8c20f040e 0xa0c2a84b9384c6))) (q (q (w 0x2e5e0368686972b 0x2e6636089f90d0d 0x147a5cdc0890461 0xcc401844ab8956) (w 0x1a541c9869c973b 0x28c40c146958fe6 0x1e0e2c287828fe7 0x1542518c3e71599)) (q (w 0x162c3814b9f8aea 0x217e20c885e9743 0xec424d82470a29 0x76411d822c9747) (w 0x1fee3fd86a6974b 0x9aa5d3c07902ad 0x4e609381391216 0x7bc0a384e700c9))))) (q (q (q (q (w 0x9ac102800701a6 0x2e3a5d4c5850afe 0x1a4a273c18309ce 0x144a5c7c68700d6) (w 0x13ac2bf4bab89da 0x14d424c88c1060a 0x2eb62c285510aaa 0x1dfa3bdc18f0ef5)) (q (w 0xf5c1a88071163e 0x1d04206840f134e 0x172c413878d0646 0x106c42a88530e5a) (w 0x1d42db4baf822a 0x269c1e783d706a2 0xc8c3a0840d081e 0x1cb42e588270f1a))) (q (q (w 0x16de08a841b10a6 0x2ec656282810a7d 0x2ece34e84e10d35 0x1aca5dac5b70d75) (w 0xbb45584bb78b6e 0x2ea41694ab18b0a 0xb443c181ee9753 0xbb447647838b0a)) (q (w 0xe4c39848ed8b0a 0x16141768b7c9773 0x175e2eb844896fb 0x80429a8b5709dd) (w 0xbb45be82d51266 0xbb45564b7d8b0a 0x16144864bbb8b0a 0x1b1c5d786b4977b)))) (q (q (q (w 0x2f41f480de977f 0x2f0620c86a0817b 0x2dfa5e1c3e90f55 0x1d040aa4b7f8b0a) (w 0x1a5458185d6978b 0x2ebc36245d78d82 0x16543254bc78d66 0x2f2e3d688469793)) (q (w 0x18bc16a874112b5 0x1a542eb84490386 0xe5431645d78b0a 0x1b9c37286f10d26) (w 0xbe45e3495b82b6 0x56c4ad81690dce 0x60a4adc6c1087a 0x4445be8bcd923a))) (q (q (w 0x1124317874102aa 0x279c34985d7072a 0x2ea416a45d78d82 0x1e0a5d4c2ef0b0a) (w 0x2ea409c8ab109ce 0x104c2be857f0a6a 0x5d417786e50bae 0x10f40ad8585124a)) (q (w 0xe5431e413992b6 0x139e37286ef0d26 0x1d040aa84071471 0x139c34983950b96) (w 0x1b040ad89e70dca 0x60a09cc43d0272 0x138448e84c703c2 0x161419a833b0dd6)))))) (q (q (q (q (q (w 0x2304017810a89cf 0x2df45d481830276 0x5540ab811101c2 0x139c1bb86150e82) (w 0xe54037892502ea 0x164c37286930dda 0x10f40ad81390f3a 0x2302017c95b0d82)) (q (w 0xbc373413991fa 0x4ee0ad8bbe805f 0x10d628983b70869 0x24cc27682450a6a) (w 0x2f1a273c5851776 0x139a2ebc16902b6 0x2474492818305da 0x5a42eb85930dda))) (q (q (w 0x4ec37944e78dce 0x10d209dc79d02d2 0x24cc2768bbb07ce 0x2eda21ac2450b0a) (w 0x4ec5e586c10f3a 0xbc0b484e70f3a 0x10f40ad86c112b6 0x3745b881a6805f)) (q (w 0x3dc15081bb1226 0x1544566813b8aaa 0x139e0178aab02ea 0x14c423a8bad0941) (w 0x4ec17783d307ea 0x15540ba82a10376 0xbc3dd84e701ee 0x244c23a8a2e89cf)))) (q (q (q (w 0x2f0c0858027034e 0x15542a882a10376 0x139c0b48aab01ee 0x18b2273c02f0f76) (w 0xc1c43f453182b6 0xa742f983f50e9a 0x1cbc22484130afa 0xe5429886f10eca)) (q (w 0x279c37386e50d26 0xabc0ad858502ea 0x139c3ce86c1087a 0x1b9a017c02f01ee) (w 0x1e740178169176e 0xbe0ad86c109ce 0x2ab2273c1cd10b5 0x7344b7453185e6))) (q (q (w 0x17ce4928a648baf 0x131c5a388d51371 0x4d2397c58509c2 0x24740c182f316a2) (w 0x1e742c989250dda 0xcec375874d05f2 0x5d41ca8377066a 0x1b9437385850d26)) (q (w 0x2d5c5a34783887a 0x24940c182450f7e 0xbe43ce891d09c2 0x1bac19a86ed0b6e) (w 0x106c41288791466 0x18943c181690d66 0x16ec2d5878d0c22 0x27e43a985bd0b82))))) (q (q (q (q (w 0x10f437386d50dca 0x16140ad802f0d82 0x1e0e08d85f6805f 0x103a3dfc24516a9) (w 0x214c396878d06a2 0x77c16a487f882e 0x24562c289149267 0x5124adc1291629)) (q (w 0xc55249b980be 0x60c5598adc945f 0x161417589329473 0x2a9614081829267) (w 0x1efa556cbc3021d 0x1840a04ab18762 0x26e617989b8962b 0x13c25aac0dd0281))) (q (q (w 0x10c617985850862 0xc3a278c4930a29 0x175430281d70fae 0x46c08f897f0b42) (w 0x1de63bc82208faf 0x1a260e186890441 0x6ec00c89dd07e9 0x1544150810d1422)) (q (w 0x25fe07b85551556 0x1caa4eec2691631 0x28258cc17f04c6 0x132c45e4b5780ae) (w 0x15445668aaa96e3 0x64303413b8276 0x3dc2aa810d0542 0x247e07b891e8c0f)))) (q (q (q (w 0x2dfc00b8129011d 0x17c28980a9014a 0x103c447840c802f 0x2ea62c28bb0811f) (w 0x2aaa59fc391167d 0x4ec2a881091786 0x1064387413b81ee 0x1bdc26686f8975b)) (q (w 0x2ede17881829763 0x1f1a5ddc0dd0211 0x17fa2f4c5e90cee 0x106438a4bbf882a) (w 0x130c10181ea978f 0xd842bf41eb8b0a 0x7ae0f5887d0982 0x244618389111095))) (q (q (w 0x1aca0f5c58503d5 0x106c2be8bcb8eca 0x2f3e2af85850826 0x144a5e8c527121d) (w 0x8cc376838d16e2 0xcec3bd89f306ee 0x184c21e86e513f2 0x1b042c186450e9a)) (q (w 0x28225b8c6e90dd6 0x27cc3764a098b0a 0x161426487df066a 0x10f4372846117a7) (w 0xe4418587d697ab 0x21041bb837b10f2 0xcd44c54bd78832 0x7d45ea86f117ae))))))))) (q (q (q (q (q (q (q (q (w 0x27e43bd82210386 0x18842ed843d0dca 0x16143a685cb0c26 0x1b14374818f0dce) (w 0x1b043738b71094e 0x914349498b8d8a 0x2dc61c683950a26 0x235436a82ed1161)) (q (w 0x88411981cd0a26 0xddc30a85db043e 0x24740c184ed16e2 0x1b9c2c2833b124a) (w 0x1ba40c789f90dca 0x164c376879d05f2 0x1b1421e86eb0dce 0x118450481ea8c2b))) (q (q (w 0x1384492891d0306 0x164c376879d05f2 0x1b044c586150dce 0x2f56100818283d7) (w 0xdf45a38925123a 0x13842c287df0982 0x1bb430a81eb08c2 0x262c17c879d0b26)) (q (w 0x29a0f5c6c10dce 0x245c00c8185168a 0x118c00cc1a508fe 0xe341ca83070d26) (w 0x184c2ed837706f6 0x1bac19d874d0b96 0x6434941a58d82 0x66183838d072a)))) (q (q (q (w 0x7ac373802f0349 0x69636089f90dca 0x1b041bd801906ed 0x69621e81a48033) (w 0x195400c889513ed 0x172c2d786130bb6 0xdf637285850e9a 0x155445484810dda)) (q (w 0x6940f586e7005e 0x60a30ac6c113f2 0x26b436a48959412 0x131c3ac81e10a4a) (w 0x22a437689f3066a 0x1614492818309d2 0x21bc36286e50dce 0x23c09087d68eb3))) (q (q (w 0x131c0e18221031a 0xcd418f84cb09b2 0x27cc33e89f706f2 0x120424786ed0726) (w 0x1d6437884190aaa 0x1b9425386e70b0a 0x184c22d86c113f2 0x172c2ed874d0c42)) (q (w 0x1a0c3e085af0caa 0x1b140d281eb0c2a 0x5ec0fd8b0a8c2b 0xf540c185fb04de) (w 0x138452584930de2 0xde4376838f0722 0x11fc240830706fa 0x8840c2818708f6))))) (q (q (q (q (w 0x70c2658205043a 0x6419a84c90982 0x1b9436286c10b0a 0x172c2ed874d0c26) (w 0x26c200cc5af0cee 0x48428f8a0f0a4a 0x147a1bec58504b6 0x149408881c3051a)) (q (w 0x2ea42bd8add05a2 0x2eba146c58505d2 0x1d9412386b313da 0xa340c1853f015a) (w 0x16141be86d51212 0x176c3a685ab0dce 0x157c34187c10b96 0x14ac5a440ad89c2))) (q (q (w 0x2cf428f82bd02b2 0x22d2146c25b0242 0x102435985230eca 0x2e640ac81610222) (w 0x16ac36089f90b0a 0x1b5434187c10e9a 0xc844198bce86fb 0x181418783ff167e)) (q (w 0xdf407480eb0b42 0x1b94373833d051a 0x1da42d586c113f2 0x172c2d685e70e9a) (w 0x1a0c3e085af0cda 0xe4c4f983790abe 0x119437380ad0dda 0x1bbc36089f90dca)))) (q (q (q (w 0x23a056c74d0c26 0xb4c088815901d6 0x106442f8b3f05b6 0x1da431085ab0b0a) (w 0x96c36a85270e9a 0x1bc4293851f04a6 0x1f0400c845b015a 0x1b9436286e70d06)) (q (w 0x185437786c113f2 0x10f40d281eb005e 0x164c45486ec8033 0x1b9c0f580190f3a) (w 0x2b6450848c8033 0x1b545b8891f1585 0x1bb40e684cb0d26 0x27cc25a84af072a))) (q (q (w 0x191407b833b1476 0x11744fc85830c22 0x1b9c01786e50d82 0x10f437586e90032) (w 0x4ec0e08894834b 0x25fc2aa810d1632 0x69400c802f01ee 0x149c42b41eb88c2)) (q (w 0x2f4c26186f10996 0xa363a686130b0a 0x27e42e585db0d12 0x11840f586ef01ee) (w 0x69436080190dce 0x58435941a58dca 0x69621e81a483d7 0x1b9c2c986070dd9)))))) (q (q (q (q (q (w 0xbc00c81a50f3a 0xc3e0e68872834b 0x2b643dd843101bd 0x25fc18289250212) (w 0x37e480891301ee 0x4ea19ec41b0d65 0x16da06fc97f01be 0xdf6359813b82c2)) (q (w 0x69400c802f01bd 0xbb400b843481bf 0xc3c11986d515b2 0x16b434986ed043e) (w 0xe341ca83930bb6 0x1b943738a3b0b96 0xa840c286c113f2 0x6940178aab04a6))) (q (q (w 0x6407b80df0f3a 0xbe20d8824802f 0x88200bc0170dd5 0x176c2b187c10956) (w 0x1bbc2e585270d06 0x2aac1508253030a 0x1b9c4fc841901ee 0x1b0406f879d0032)) (q (w 0x10f437580170de2 0x148c1e483f4802f 0x70c146845b08ee 0xa8412981850442) (w 0x172c2ed80f71556 0x27e434187c10dde 0x69400c86c10dce 0x1b9400b80df0f3a)))) (q (q (q (w 0x6fc5ea4017887a 0x37e0c78a848033 0x5520d2c45d1541 0x2c1c34d428d8226) (w 0x59c34644318dba 0x163438c443582c2 0x1d4c371448d8b26 0x14fe03c86d68957)) (q (w 0x17ee3a989a70d61 0x1a9a303c15f0d6d 0x584351461582ca 0x100c37d467d82ca) (w 0x100c37046898d52 0x1a7c201868a8d53 0x111c2248689072a 0x24543a986d48d13))) (q (q (w 0x171435bc1550222 0x1b543b287468b8b 0xa840c287530442 0x55c0aa80e10222) (w 0x172c2c285db0e82 0x10f430a89f90abe 0x1b5e21f8213002e 0x185436b85c30d65)) (q (w 0x10fc109801713f2 0x100c38d46d7887a 0x10fc5c047478d5a 0x1a9635486a48eb3) (w 0x112c22384191511 0x1a2420c87468d53 0x2b6451646898d52 0x1ad608a86b48d53))))) (q (q (q (q (w 0x5960b381650d15 0x15a2345cbb10df9 0x17122b4c6fd1762 0x84c00b861513f2) (w 0x23622e2c43d087e 0x44c068829d0b7a 0x1acc211803704a6 0x185436a86f10b8a)) (q (w 0x10fc10980170dae 0x34621e86e4806f 0xe54376894d0d25 0x112451986eb071a) (w 0x16ec3c686251482 0x48420c8b630b7a 0x1bc436a843d0dca 0x10fc10980170c2a))) (q (q (w 0x171417b80368847 0xde36b84230306 0xbde35b89a70d65 0x100c211c5510ddd) (w 0xbdc2dd8625088e 0x287420c843d13f2 0x1b5c30a86a70de2 0xbde21f8213002e)) (q (w 0x10fc00b861516d9 0x29022e2c6d70426 0x44435bc1550c3a 0x2dc44a68b7f0dd6) (w 0xe341ca86ed0d26 0xdda3a3c4491466 0x168419b85ff071e 0x55405780e5023e)))) (q (q (q (w 0x18943a0867f02ae 0xff420087470c5e 0x10f437289f90b8a 0x185417b818316de) (w 0x10fc10980170d4e 0x1c9a01bc0370dae 0x126c15086ed01c2 0x100c37785550376)) (q (w 0x10f4372841916da 0x1b5c35386f10c2a 0xdc21f8213002e 0x39609086e2806f) (w 0x54c03581210d21 0x27ac37c41bb82ae 0x17161a4894285ef 0x18be18a83130e69))) (q (q (w 0x240a33fc17f152d 0x98c2aa84a10602 0x22041f188c48daf 0x16bc2a54735862a) (w 0x1d1e09088968a97 0x15022a5c4830a95 0x124c50347659546 0x208e07788228faf)) (q (w 0x29923eec4830fb9 0x16da395c72b151e 0x18aa2dbc6a30cfa 0x6fc23d462b8472) (w 0xf94085419d833a 0x1cee39d87dc8cfb 0x2f2344c6250d11 0x84c58140bd850a))))))) (q (q (q (q (q (q (w 0x215e09489329067 0x28d226bc58b09ad 0x164459f485f8b1e 0x1f762c787dc90e7) (w 0xa62450c181155d 0xc042dc42998192 0x1cd621e87348b73 0x18ba213c43b084d)) (q (w 0x1644427462f887a 0x159e2c68566909f 0x290a33dc58b0cf5 0xbcc09a48b5848a) (w 0xf0e18083c2826b 0x140628084cd0d35 0x1a0246cc2050305 0x58c3464909883a))) (q (q (w 0x1c1c3de86809227 0x57448949158e0a 0x83c27c483d907a 0x244e134800889f3) (w 0x982499c1a10949 0x289c36042618002 0x4de09b80309287 0x10d621a86070d2d)) (q (w 0x181e22b8a67021d 0x8a24a6ca9507a5 0xc1c44e497f96f6 0x27241118386913b) (w 0x26b60bf8b609317 0x269a3e4c7c90769 0x1ac6358869100d6 0x1e9a187c253061d)))) (q (q (q (w 0xfdc1508307030a 0x148c405846e9363 0xfcc1fb83c9060e 0x202e1348ad488df) (w 0x21aa4fbc1670ff9 0x11742374a1d860e 0x28d60ca8a6088df 0x5ca51dc07d1635)) (q (w 0x290e05380a300ae 0x1bc20d3c1b9034d 0x6e637486ed161a 0x1a9a533c38d1711) (w 0x6e60dc8a898806 0x3dc1f988f50539 0x3dc23748f58a4e 0x214c32e88f488df))) (q (q (w 0x1a0c33887a70e1e 0xa840c283f7060e 0x6e637681b901ee 0x156416a82ed1471) (w 0x23844ee8008951f 0x1e0a470c55905de 0x14a420b839b00ea 0x209c3f5868710aa)) (q (w 0xd407086c10e46 0x3e435384030012 0x1fc52147838dd2 0x1b941c68851034e) (w 0x152c5dc87eb055a 0x120c3158693087e 0x1b0435384030dd2 0xdf2156c7830012))))) (q (q (q (q (w 0x202c156437d8252 0x1cec34942ad8c2a 0x5a458b454b8d82 0x4ec1f286b305de) (w 0x28e21bec37d07a6 0x152a315ca8f03be 0x3dc1f9800906fa 0xdf637486c10f76)) (q (w 0x152e0b0895b0d65 0xab60dc837d0559 0xb4a09dc13b0d71 0xab4376437d9226) (w 0x1cee55c86d4855b 0x1eee156878381c2 0x111c2d0839b177d 0x277620180e30896))) (q (q (w 0x257a51cc007138d 0x23044dc495f80fe 0x6f605081bd005a 0x1eee15687bb1471) (w 0xe944608b550609 0x15c03f81bd0756 0xe9644e8378837b 0x27e437281590726)) (q (w 0x58409086b3037a 0x184c3ee86930c2a 0x16bc3a686550b56 0x56c36086e90daa) (w 0x6f615681b90f76 0x600085b501d9 0x1d4c03a807113ba 0x1d3443f86250b56)))) (q (q (q (w 0x3b60908ab90b5e 0x2ac36a86c10512 0x2edc0a145b58012 0xac01688c11372) (w 0x34c44ec1050f77 0x3bc0b086b31373 0x16d40ad861513da 0xab40dc843f0012)) (q (w 0x5a408241bd837a 0x34c3dd410581a6 0xe1449d86ea8b6b 0x2ee41c686e512be) (w 0x1a0c33884830fd6 0x13fc25484dc870b 0x120c208840d0882 0x271a254c3ff07f6))) (q (q (w 0x100c353893b81ee 0x19543ee8693070a 0x1c37486c10b5e 0x3b21c2c0510092) (w 0xa241c280090156 0x1852076c6d50d82 0xe1607680071276 0x4b4082802b0531)) (q (w 0x1f7434980c30c2a 0xe1400485af0caa 0x30e36086e901da 0x28e42881a70145) (w 0x1bb415680c30379 0x1b941c98b1c8187 0x78c35981831716 0xb5417782e905da)))))) (q (q (q (q (q (w 0x1dfa076c55903c6 0x1ec1cd84150b62 0x2ee43f588270ffa 0x28720d3c5af0c4a) (w 0xfcc1e483f70952 0x384006887f034e 0x1b5455c87530242 0x18842d585af0caa)) (q (w 0x1ba434186710e9a 0x1a920d3c0350abe 0x6f607080f70e3e 0x6e40768213034d) (w 0x3844d840ed8186 0x1ba434188550ce2 0x22076c0ed0222 0x3e44d841a79016))) (q (q (w 0xa6634186710012 0x1ba2156c169027d 0xb62076c0ed0532 0x2b5214cc1e504d2) (w 0xe1600480c98192 0x7aa254c8e103d5 0x9f413f815b162e 0x3dc14e85b184da)) (q (w 0x10fc4f686150952 0xbbc1be44a98012 0x1eec082437d8ab2 0x10fc4dc89ec8f77) (w 0x56c30a80ef03d6 0x3b406181b90952 0x12a62ab84c88187 0x1f763758a9f0dc9)))) (q (q (q (w 0xfe41c584a90792 0x11b4235830708b6 0x185407b82a1030a 0x1d3434186210ce2) (w 0x12402786e90906 0x30c1c2811100a2 0x2c92061c0ed0372 0x30c37640ed80ce)) (q (w 0x6e605984108187 0x1884254c8ad0819 0x1ff642a80e10e9a 0x51a061c0c30ddd) (w 0x27bc5c948ad87d2 0x7a43ef82d905aa 0x70c4d748e18ab6 0xbbc16a817f1406))) (q (q (w 0x1afa49dc5590c56 0x11bc2db49af8f02 0x1f044d788270806 0x1a0c09d8bb50ce2) (w 0x11bc35d413b8d82 0x100c08a86a30d72 0x1f0419e88270ffa 0x118447086830ce2)) (q (w 0x117449d433d8186 0x16de37486eb0de2 0x16da351c05312a9 0x238642986410c46) (w 0x100c2db88f50d4d 0x214c3e0864111c2 0x261a19ec33d0d06 0x11bc35345b780fa))))) (q (q (q (q (w 0xcf2237c6e90dd6 0x1ad442a433d919e 0xcf40d346b593d6 0x156c14c8008867b) (w 0x1ba439986ea8533 0x1c3c189c691c3 0x24ee0de89c691eb 0x1b8a47ac33d11e9)) (q (w 0x1d1e48d89c70e8e 0x1d1a4aaca0d07e5 0x16ac49d80070c46 0x23823a3c0070e9a) (w 0x21c0c28389060e 0xe343c189550542 0x11ba3c1c0070fd6 0x19c43e087830806))) (q (q (w 0xcf647a833d0d06 0x21c1c3850b0989 0x2db2237c1e70692 0x11bc4aa80f71512) (w 0x23d419e81e70fbe 0xcf600380c308c2 0xfca285c2411469 0x1e0e00480f910da)) (q (w 0xe0c17f83631011 0xcf43c148f58fd2 0x9040ca822a867b 0x24ee48d86ea8f07) (w 0x5a408449af8de2 0x26e643689c69363 0xe0a195c32b0215 0x49c3ac49dd8faa)))) (q (q (q (w 0x4a409d47598012 0xfca09dc33d034e 0x6f44dc4a0d837a 0x1d342d58b6d141a) (w 0xce433a413b8276 0x9bc2a382e30796 0x149c3e38845081e 0x1bc437581830d66)) (q (w 0x1df4312861b0dd2 0x111c314866f0c4e 0x4a42858a050d7e 0xcf40888007009e) (w 0xcf43ac80c30276 0xfcc07b86a68277 0x1ff209dc13b0806 0x32c00481290d7e))) (q (q (w 0x2a6c19e81110276 0x3dc2dd86888277 0x69a0dec955037a 0x118409d855b0fb2) (w 0x1d1c09d41a7867a 0x11bc0de42e3834e 0x13c5b682e30b6e 0x4ec230833d000e)) (q (w 0xcf41c281a70186 0x16020d3c7810277 0x227c0c185fd05e2 0xa844e38195136e) (w 0xf4c42183e3009e 0x225c1f9895514f6 0x4c4096813b0222 0x3240d380c3067a)))))))) (q (q (q (q (q (q (q (w 0x4ee09d891b067a 0x1bac37489db0da9 0x2b042d8829e834f 0x284051802b0306) (w 0xec4351807f1562 0x56c004895500ae 0x3dc0f5843f13da 0x2d0437840a38c2a)) (q (w 0x27b40ad8aff05b6 0x1eea0dec1eb087e 0x222c0de80d301ee 0x27b40f580a301a6) (w 0x56c061843f0c2a 0xec442140a38276 0x10fc4f6800912aa 0x3dc474861501ee))) (q (q (w 0x4ec06180a30c2a 0x6f60d286e48147 0x214c320829f8dd6 0x28ec0e180a50762) (w 0x56c2db805700fa 0x27b412186e903d6 0x11745e842e3887e 0x33c1e486eb0de2)) (q (w 0x1ba414c826906fa 0x185400480d301de 0x1064254429983d6 0x1e3436a81210de2) (w 0x56c44e433990a6 0x34c077843f13da 0xce40f586150012 0xa6430a800901de)))) (q (q (q (w 0x30c09d80a305c6 0x324549800881df 0x10fc07789ed0486 0x28e06180a30276) (w 0x61453040c98dde 0x4ee56583c481df 0xfba14cc3290635 0xc443ba42e387c6)) (q (w 0xce655b85508623 0x264219ec3071189 0xc9c1f7437d83c6 0x111e3fd86c4870b) (w 0x7e00f801b07ed 0x5960b28af10d55 0x1a9a237c2430d25 0x1fe20aec6b302ba))) (q (q (w 0x19dc2598a410566 0x1d342d786450c42 0x12a6266858b15ea 0x19ca285c18f0ef1) (w 0xd845a885b186ca 0x12a619d84a88c37 0x20d2313c58b0dd9 0x5bc22b46298676)) (q (w 0x1e5c37643bb8776 0x19ce0f586e68cdf 0x41a248c2430921 0x2562344c0d301e2) (w 0x1f400446ab85fe 0x1d1e2c986ec8d7f 0x1b123acc78f0de1 0x1de64fc86e90a16))))) (q (q (q (q (w 0x1f5a3c5c3950f15 0x68c4b4478f82fa 0x1eee1e488748f2f 0xc6618c81a308fd) (w 0x1e2a3e3c8570305 0x189c378416782ce 0x1e2e1f088628c4f 0x12362468ba10e0d)) (q (w 0x1a1635986850dd5 0x291a383c49b0a1d 0xae23ebc8630f16 0x3e400445e98bd2) (w 0xa8e1518a1b0ff7 0x29823f9c7f30aa1 0x6543fec555037e 0x6c11847f38fe6))) (q (q (w 0x211613482970012 0x1b0242bcacf0b9d 0x19c0378875845a 0x225e57986c280df) (w 0x6a244ec1630d25 0xd6c116401d803a 0x1c7c576435b8456 0x16c421b48e982a6)) (q (w 0xf4a21bc439147a 0x1b40ab45b190d2 0x25a62ac8a0092b3 0x17fa4dcc0570281) (w 0x15421fec3fd0802 0x99456a440194ba 0x1ece07c87b2938f 0x25de21e80fb12ed)))) (q (q (q (w 0x11224edc07906f1 0x1282500c38f082e 0x297443849d193a2 0xf6405b85f6940b) (w 0x28361078144816f 0x21c24d1c4ed1345 0x82c41b4a1d8a6a 0x13945144a359106)) (q (w 0x297603f8b569473 0x22544c0071525 0x1a9a547cb9b010e 0x1b43494a9382c6) (w 0x8ac5b58230952b 0x156c0f182971566 0x148c45b8410952f 0x2a7e29386f0916f))) (q (q (w 0x11fa4bcc55b12f1 0x15644d04aa38342 0x28d61d68a34955f 0x1caa01bc0370dcd) (w 0x143c24d8183047a 0x1cae29b85131106 0x8f436089e70ea9 0x235448e82330306)) (q (w 0x1d1c39585d31162 0x15ec29a85370dce 0x1b543ce82f90b0a 0x2b3e2c28b5a956f) (w 0x1a9c15282a90ca1 0x5c10d81a7054b 0x7cc11e86eb0d82 0xc140c1834f0c36)))))) (q (q (q (q (q (w 0x143c4f186e90936 0x1b1456785131106 0x1d1c2c9855f0a8a 0x14d429b857f0dce) (w 0x1e7417c85850af6 0xa7c37441a78daa 0x69c5ad872a853f 0x1e742bd86e70e8e)) (q (w 0xdda0d3c58505f2 0x2d44360833513ce 0x2adc0c186eb047a 0x184c46a86e5123a) (w 0x174c45887d50bb6 0x1cac3248647071a 0x14dc3738747034e 0xbe42c2857b0a6a))) (q (q (w 0x18041a541a78f3a 0x60c4768a0916a2 0xd943ea88d5123a 0x14d429b857f1162) (w 0x2252154c5850af6 0xaa4441870708c2 0xaa62c2857b0a6e 0x19843108a4101a1)) (q (w 0xb4408882530a3e 0x11740c1820116fa 0x220c28786e90936 0x15ec29b85250a26) (w 0x1bac2c2857f0826 0x1b9c3a381a70552 0x16145ad879d05f2 0x197a0d3c79d05f2)))) (q (q (q (w 0x1bac36a821b054a 0x186c48686c1002e 0xd3c0f98201047a 0x1ba424d83050306) (w 0x144c441850f13c6 0x14d40d386c5159e 0x15ec2bf85250a6e 0x157c3ce85450b0a)) (q (w 0x1b9c3a3859305f2 0x1d1c48e879c834f 0x44c3c3421b8dce 0x117428f86630b5a) (w 0x1f54397825b0dd6 0x1e7429285350ba6 0x1544373874705f2 0x1b54103820305b6))) (q (q (w 0x1d1c5c886e905da 0xbcc359879d0dce 0x1e72152c2f9034e 0x184c50c42a98aa2) (w 0x1bac22e846b0c72 0x1b94397818500de 0x174c3ea8a650d26 0xa9436282a90a6a)) (q (w 0x2e4428886e90902 0x1d1c101820705da 0x69c5ca838d0dce 0x60a152c79d05f2) (w 0x1e745ca82a50436 0x2e540c1421b834e 0x86c28789a30936 0x1e743738747034e))))) (q (q (q (q (w 0x2bf42a841a785f2 0x13b45e6879d0437 0xbe40d386e70e8e 0x2f2a0d3c4390f3a) (w 0x60a152c121022a 0xd2e2bf86591346 0x1c4a1a7c3971119 0x904360460188ba)) (q (w 0x187630e84108c73 0x15fc22689e30ee9 0x2f2426f444d8b0a 0x196608b86b28c93) (w 0xf9e1f385510eb1 0x1b0232fc8fd0855 0x69c2c34661843e 0x1cae53f81828cc7))) (q (q (w 0x1bc52889fd0ab9 0x279c360822f0b0e 0xefc34981a700ce 0x14341e883ad0dca) (w 0xbe440c83e30a9a 0x74a037c6270eb2 0x2d413a830b0312 0x11ac15a803d03f2)) (q (w 0x12bc28e852308d2 0x197433884111542 0x1834307878d0c82 0xdda13ac33b08ba) (w 0x129c19d827500de 0xf2437486e5071a 0x29141f1854d0902 0x189c40c83ad11fa)))) (q (q (q (w 0x2a52037c75905f2 0x189c1d686e5077e 0x97c19b42b585f2 0xcd44e481c3057a) (w 0x1e34184830b0822 0x4842de879b0bd6 0x156c36a82b50ea6 0x141c03786eb10fa)) (q (w 0x118452283c907c6 0xe343ac88fd0dd2 0x1b941df86930766 0x189c40c83d5075a) (w 0x1d64454815b05f2 0x22a43c5406f8c4e 0xeb440c806f11de 0x1d6417c88fd034e))) (q (q (w 0x1cdc004406f8c4e 0x23f422888a90fae 0x1d640d382f90c4e 0xf9c22842b580de) (w 0xf9e0d382f900de 0x150c142879f02e1 0xc415a80950aa2 0xc144908387012a)) (q (w 0x115c4c083e7086e 0x126c45487d70e6e 0x69c03784510aaa 0x189c3ac82f911fa) (w 0x9240c08902856b 0xe1c04a82b5010e 0xf9c18284371242 0x22a42aa87d70936))))))) (q (q (q (q (q (q (w 0x1bc22b84511302 0xbe4313875911fa 0x15b42c3406f834e 0x1bc004834506da) (w 0x1a4a15ac737034e 0x156436a89af0e9e 0x22c1c383610afe 0x69c4f682b5000e)) (q (w 0x1b0439b82330abe 0x82403789a3047a 0x142457e83050306 0x15443ea84990936) (w 0x69c03787910aaa 0x1fdc4a987748117 0x60a15ac06f0f3a 0x1baa17cc54d15fa))) (q (q (w 0xf9e4f686930e9e 0x2d0a045c08b0569 0x22c28a85130932 0x22e03782b50faa) (w 0x231221bc7470dcd 0x4bc2288311034e 0x69c037808b086e 0x19bc455806e8117)) (q (w 0x141c45582b48a0f 0x1532045c06f0116 0x8ac36042b58a6a 0x183657e854c8a0f) (w 0x22f21a5c34b00dd 0x1b02307c5bd0c82 0xebc21b46278462 0xe22397c08b0762)))) (q (q (q (w 0x1d1e28988d3012a 0x1dd42a683290fd1 0x10dc228856d0852 0x198c03785570cde) (w 0x1dd23a7c1a70e5e 0x15b41548b310e8e 0x198c037808b0ade 0xaa63a781a70e5e)) (q (w 0x144c122821b0305 0xaa4228879d1746 0x1d3c04581a70e5e 0x22c2b585508117) (w 0x1bc15484510f3a 0x22e0d3872f0cc6 0x1b9210dc6211481 0x97c45b42a98116))) (q (q (w 0x724324456b879e 0x48c2b5464983a2 0x8f4120854e8247 0x10dc3ce806f0a1a) (w 0xddc31a846a8a9f 0x8b41158067030a 0x11ac54583768ad7 0x190c32386710c26)) (q (w 0x18d619d845d1542 0x117431a81c30ad5 0x7e415d456b8676 0x10a44b3463583fe) (w 0x1d1e09086d48e5f 0x1dd23a7c9050dd5 0x1d665b483bb8776 0x1f0428e845d1275))))) (q (q (q (q (w 0x1bc0d3840d0c3e 0x21f4375461f822a 0x54c2de878d1482 0x187c1e483f301c2) (w 0x1534292856d0ae2 0x1ba4194811502b6 0x2314359846108ae 0x10a421688f10626)) (q (w 0x69c2098775084a 0x19bc21b808b00de 0x1a4c19e834e8853 0x10a422886ed076a) (w 0x22ac08a8437034e 0x1e6a1a7c66f00de 0x56c228838d067a 0x5b4349808b1042))) (q (q (w 0x10a4229834f0d66 0x15fa1dac437034e 0x1b542ac88f110ce 0x20841da8121054a) (w 0x10a4228834f0d66 0x22c037855f034e 0x1db45a742a5886e 0xed629a8a46869f)) (q (w 0x11a4208830b0249 0x14cc33886210cce 0x12bc3f786430c8e 0x9bc48586d508ba) (w 0x60c37483d507c2 0x126424d848f060a 0xa94037855f0902 0x1bac19d879d0a8a)))) (q (q (q (w 0xd84383834a824b 0x155c26088a306be 0x9be3ce808b00de 0x1a121a5c8190a1d) (w 0x104c3ba844f11ee 0x1e741a7815b0116 0x10a60d3806f054a 0xb8e37582e312a1)) (q (w 0xc1c30883770676 0x4544d3879b0b82 0x1b4037834f02b6 0x69c228838d147a) (w 0x1b4214879d054a 0x5bc0b586930d66 0x69c03782a5069e 0x1e421444378f3a))) (q (q (w 0x23141948a830d82 0x1094216877502e2 0x1bc152879d069e 0xb8a214c437034e) (w 0xddc1bc833b060e 0x56c3a985c10c22 0x1e0436a838d147a 0x1e742148451069e)) (q (w 0x1b40d3806f054a 0x10a422883bf0d26 0xb8e0d382a50f3a 0x1b434d894912a1) (w 0x11441d983b9077e 0x1bac240856a8767 0x28744a8854d0dd2 0x1bc1c685d30a6a)))))) (q (q (q (q (q (w 0x10a6152824305c6 0x13b427583c90249 0x144c5a38a5f0996 0x1bc0d388370a2a) (w 0x49617182a50116 0x174c2148a1d0f15 0x1a4c1218125077a 0x69c03c806d0d82)) (q (w 0xb8c152808b00de 0x15342b8834a824b 0xd2e21287750932 0x1a64240850d0ad5) (w 0x206429a8a1d0a9a 0xefc53486c100da 0xd2c22883b3071a 0xa9403781a7024a))) (q (q (w 0x1854373412585c6 0xb8c48e82a48697 0x1bc0d3834e8767 0x1442214c15b054a) (w 0x18340c184ed048a 0xb8c152806f086f 0x113e21489ed0766 0x13b440f85351169)) (q (w 0x113c24c892b0a67 0x1bc21489ed0ce6 0x10a61d982e3054a 0xcec3a984cb0c1d) (w 0xbc437586d50b02 0x60c57e87e11216 0x123c29986e9089f 0xb8c152806f0932)))) (q (q (q (w 0x10dc21483b3024a 0xecc17182a500de 0x153c1f386c0886f 0x143c28886d50466) (w 0x13b448c85310ab2 0xa94037860d0306 0xf9e21b83b305c6 0x13b440f83b514bd)) (q (w 0x1264045806f034e 0xb8c15283e7091e 0xf9c24786e9089e 0x49417182a500de) (w 0x19221f3c4290766 0x48c25784b506a6 0x1e8c22e86410616 0x1d4c09085bd0d6e))) (q (q (w 0x242c37586d50676 0x13ec037855f0fc2 0x123c3748429024a 0x268a091c2e3054a) (w 0x9d42c08377071a 0xcec43183c9076a 0x13b4230826f0dd6 0x123c37481230306)) (q (w 0x1bc0d384810932 0x49417182a50116 0x454359408b8766 0x69c19e87a28247) (w 0x10a409283e70246 0xcd419d874e8247 0x1bc2a685350246 0x22c17c808b05c6))))) (q (q (q (q (w 0xb8a045c3b305c6 0x15b433141238aa2 0x22e045806f0246 0xa94045879105c5) (w 0x1d4a037c1a700de 0xaa2045c1210c3a 0x13ac4a0406f80de 0x10c2091c5550932)) (q (w 0x16ac3bb86b10eaa 0x19c3a6858305ae 0x210a092c34500aa 0x9b409241a7887a) (w 0x15b44f681a705aa 0xd141b688c10eea 0x15440378535060a 0x1b0410482450466))) (q (q (w 0x80423087df047a 0x2f344d180090a26 0x4962aa84990246 0x144c4288aaf14c9) (w 0x117412d86ca8413 0x225c218851d0a42 0x304031810b107a 0x18e1f983c90196)) (q (w 0x2c1436d877b0d85 0x3844f681ba84df 0x149429a830500c6 0xc42c285510f22) (w 0x1a0c3e084990936 0x824360874d0b56 0x1554122823d024a 0x8044d184610fbe)))) (q (q (q (w 0x48c2898233179a 0xd84527406380de 0x15ec2bf8535060a 0x1ddc137806700c6) (w 0x8cc24c806f0b06 0x155409282090d82 0x268c23087df047a 0x48c2898bcd0402)) (q (w 0x804092820912d2 0x2f344d18513047a 0x18e49287370246 0x18a091c06f0d0d) (w 0x22c2031c9711152 0xd7c43e412589c2 0x80c2bf42098982 0x80e27687df0c36))) (q (q (w 0x1b92137c0630dc9 0xb447c42758876 0x1bc42d42a58eea 0xb5e03788528553) (w 0x162c37e42e38f1a 0xcf6037874c85f3 0x214a1b0c06f121d 0x11844cc436d8b4a)) (q (w 0xed61d885128767 0x29e0408027014d 0x1db41f3c42b08a5 0x59e19d81668853) (w 0x10de03083b70151 0x113e266858b0cf1 0x6fc033888708f9 0x12d60cc899f0462)))))))))) (q (q (q (q (w 0x76116801d0455 0x112a290c0cd04d5 0x1bc2d7444b8726 0x14d4152899c8a9b) (w 0xa960b789250aa2 0x2f1228dc51b0821 0x14dc1b4454f80ce 0xcec25943698302)) (q (w 0x10a2259c5830c8a 0x8941c4442982d6 0xf5c01d85f6844b 0x21fc4b988790166) (w 0x16ac0aa800d0c42 0xc8c08988550e9a 0x1ba21ebc72d104e 0x7243e5453790d6))) (q (q (w 0x55415d8039001a 0x17ac3a685ab10aa 0x1f5c444403990a6 0x245c3d242bb8872) (w 0x8c403e82508ad7 0x124422456d94c2 0x1b7a2b8c2970462 0x8f436045a58242)) (q (w 0x5f427687b48b7b 0x17de12d885a8b83 0x1322306c241133d 0x28da307c34903ce) (w 0x6dc3a1461b82d2 0x2ef20dbc1e5045a 0xeca30fc57d1076 0x8fc042807d133e)))) (q (q (w 0x4fa1d9c1b703ca 0x26ac3414643824e 0x198e14b87fc8c8f 0x27b4333c06f01d9) (w 0x2cac115466f80fa 0x2b3233cc2630f06 0x215c2a88a3114b2 0x78c33c82630306)) (w 0x21c3378663052e 0x66380fa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992356458997280227334),(11,123160269013145),(12,128105185681579),(14,8486322025807343861928),(15,14899339399),(20,7416311777694326096007),(23,1558304301452484637),(27,1008928924359458863),(28,2596413366571885129873384928395282),(49,139104932995279),(55,129),(65,114363102011527),(69,369335855334293518),(71,12765561273608269152262),(81,614087780911355058662230925409),(83,62870636662092568835793031),(86,297139463225581012236298698758),(91,28110587807869520008265734),(94,134700644655253),(97,614090803521227667738425557089),(100,74961887318280646809354337),(104,1826894),(107,64383048328715367900954771),(111,13208350699117684908079),(114,138550948364315),(118,83022725513248),(119,96768768434215),(121,100617059246215),(130,5792966772361025167496),(145,2147663886),(146,76473782548158866915918012),(150,12483526811),(151,123709286916303),(154,9335178533706839466141),(155,8892123369431062618246),(156,1139547611097440413),(157,9187559527530716823696),(174,10470228001),(178,123155504037921),(179,4722848421362262466577),(188,72846045714492562034884760),(189,222104838832168),(196,31131758528153741401669642),(197,13208413748962376736809),(203,792729753027223687),(205,842273747176317063),(206,1040455771018895529),(210,1630361895893065770),(211,114363102093451),(216,891425031574052344718489616454),(219,1058448728514699406),(220,1558286154745438227),(221,10552375358860546015254),(222,1630416321987272746),(233,17531121683048928624328710),(234,32038452888361113923944458),(237,8523206506205483950226),(245,10469777441),(257,76473782548158868056809645),(260,9224435015574619824334),(269,1932103070188691482),(274,67103057766500569101770919),(293,6936696433977169379421),(294,131953275027600),(295,15705358435),(304,17531416866987303042629638),(311,139104932995150),(314,15101321294),(326,1288061931168702478),(328,576491542320398358),(332,1049465170840576134),(335,1630431723405295658),(337,824256600089084042),(338,9335174021309776732305),(340,32438948806682),(342,56825306493165181198278796),(346,139104932921557),(349,1035951623313670344),(363,416),(366,14020088512500382261301),(369,347),(379,72543149811958446926594070),(380,1135020364452995150),(382,216059672625224),(391,1414228696466153519),(392,1139534415615615175),(393,15503966409),(396,127008761045127),(405,905332936777318548),(409,936859236700323945),(411,3099408829990284967942),(412,9298280541413661450440),(414,428),(416,32039633624114613744893962),(421,15033630753),(423,1139543211977195680),(425,1630361895557636173),(427,1504253408134668358),(429,8597218666330316988586),(432,7785431122),(436,76473782584190414391574709),(438,70376529477682),(446,69520134529876093897367686),(450,122059885256905),(462,12987070839973862440977),(466,12323424884341023629326),(473,1058448728514699409),(474,1085497266461343889),(477,9335065933273814474897),(481,1008923428546789520),(483,1080987070167130256),(491,4722803382614994714653),(493,112443752373287389384572978),(495,1013431976714731727),(499,1013431975372128413),(510,1837521980254421017),(512,136901480063142),(529,1998968),(531,1013431426086076573),(532,1085491220153868441),(533,123709890822301),(536,86446830016421184703684640),(538,123155772473377),(539,72845344589573134576918664),(547,136351656902713),(549,106390195001530327132397600),(550,76473745654671270326558908),(551,563013732679901244),(554,8302034753246746378385),(567,132503030849552),(572,1396148323836420134),(582,138554573062273),(584,1085494517279613073),(587,1121523315976298665),(594,9150666051479267508390),(596,4612194984015327518779),(597,10552672619530864033806),(600,1914089222441812010),(601,576520133112619050),(602,100953829121806994521063503),(603,8892389116999019921579),(605,130305752514731),(606,1130528314731618442),(619,13577366650333038387277),(621,33853944816845430664527933),(622,61147003124512628533347499552801423432),(627,4722848400468722704410),(631,9187564032779745624237),(632,1085494517749383337),(634,1080994218401956011),(636,623997346519062210572633743530),(640,7464506133608252709602844006023184),(643,96768433111086),(645,4722830383870988599310),(651,8892393620597372199057),(652,114852675792873177769017395),(653,1558299901862240282),(656,116010692018355),(664,9335178533709792256157),(665,76473745654651475627057297),(667,13208904651218371756102),(671,927843781712404495),(677,842258351462817825),(678,413),(679,238053864243226),(689,576529479565672540),(691,1711436585662947388),(692,7707939643711617773674649356976188),(693,8523413676186657964167),(694,72542006312016154497171595),(696,56524034381555443589931159),(698,16443482301),(700,9335178537559157080276),(705,3473536),(714,213856219643910),(715,8191291231259122057351),(716,216055242899462),(717,218254266155014),(718,213308745809960),(719,222652312666118),(720,224851335921670),(721,1842038771873669164),(722,131953878499355),(723,3449143),(724,3481969),(725,3514655),(726,3547451),(727,3383424),(728,16711835794),(730,626446022704158281875865084041),(731,1085463728873414795),(732,1121528813467541680),(733,3383583),(734,132503030833198),(735,157787704016946),(736,9335169526511208628397),(737,70370891898894),(738,8670969627573507727499),(739,75264524642109965081100456),(740,220455571390504),(741,3539072),(742,3187015),(743,8228094636420488282251),(744,17531343052985563827470346),(745,132505379938449),(747,4722848401019082498074),(748,1771099121151471960078),(749,3547439),(750,203421664428114),(751,69519950035413760782459014),(752,38689205310393581574504470),(753,14899888151),(754,1292563332980850710),(755,3547447),(756,37783396389387154447810586),(757,3416379),(758,1013430876665806993),(759,13208332681418425950255),(761,1139547607406141606),(762,14899888263),(763,576493191587774490),(764,218258695880776),(765,1288131758478589966),(766,130307833077937),(767,224306009833544),(768,1117021358502240355),(769,36573585112556085078188038),(771,557140119260236404453163532422),(772,32039412254177976394006534),(773,3023183),(774,1085494515534741673),(775,9224430507025914781835),(776,3481935),(777,3514703),(778,10201341985),(781,7416298266895443984529),(782,157785422118938),(783,626473225970367085581501382826),(784,3514715),(785,68725987016736),(787,93469629595694),(788,13356005721448725102671),(789,9334894775043940892811),(790,68725986951200),(791,1117024664487215311),(794,1414190210337841178),(795,3481959),(796,132503030800430),(798,544988887400448032),(799,1010267275345448851108805279782),(800,3416427),(801,56826413324833400558870668),(802,3481963),(803,576517933821083686),(804,2515296122368783587787465577086982),(807,200666509836360),(808,37480832969660159670714408),(809,623996742093032377856596467912),(811,623996742093032377856596476104),(812,10469466139),(813,13577312604388663763017),(814,3416435),(815,1121528813467705501),(816,1360182748199043086),(817,5111783770783819447767049402704011),(819,10134609952),(821,1414199006430904349),(824,3449191),(825,15033663521),(826,36573880323514957748928556),(828,72844680538322124993282214),(829,563012083009585200),(830,959382729375531144),(831,127006076756137),(832,68727597662268),(833,3440768),(834,8633778838620776693774),(835,70370891841550),(836,720662262310920328),(837,9298240005716868702286),(842,1080977169931051089),(849,999913480378474635),(850,9150422813660022513722),(852,5111783786802234149630074586194070),(853,123160135016604),(855,6973711533054597242934),(856,86445058993882116544389152),(858,7600761190282103619606),(863,788210208870621318),(875,623997044287575755326783643816),(910,95667176218673),(911,157234122457110),(912,8670969627573977489550),(913,544999334170386520),(914,194069976989770),(915,34155733486838173420224534),(916,576493741612089370),(917,8892389088408227872910),(918,576514084792041504),(919,9335178537559492665549),(920,576514084523606048),(921,576519583088295974),(922,16443564239),(923,13960339591),(924,1139548159443116093),(925,102263171579926),(926,576522881690370096),(927,116562259992721),(928,3547423),(929,1058448728514674830),(930,11142297321521979711530),(931,1523739),(932,100617059221639),(933,1080949679992873053),(934,3506304),(936,12282380311),(939,1288082823433101326),(940,1139534415682281617),(941,88521223381088),(942,1139543212648366288),(943,1044962122311065775),(944,8338468814851498491950),(945,9335178533710799323338),(946,1117027412661928086),(947,132506252337312),(948,3514721),(949,2744448),(951,3099395317540793450536),(952,139103322103968),(953,127008492880079),(954,139103322218696),(955,3481903),(956,8486430115493780512810),(957,4722830383871055749134),(958,3416445),(959,213310893555784),(960,16980361403),(961,1085468127255675049),(962,1058448728581857446),(963,1414163272303042586),(964,16779059407),(965,8486502194534000738504),(966,3416411),(967,9298244509318174343337),(969,999913480378720398),(970,13208332673172088709158),(971,1040428282691068039),(972,2744607),(976,67103057766500568564629638),(978,1040432130981970062),(979,13208413754460270542886),(980,1053965465020031072),(981,116560246309013),(982,123155772080155),(983,842269899086766219),(984,123708951306390),(985,122060086370451),(987,134702658117778),(988,1035913683047768091),(989,10067009607),(990,138553498763357),(991,72845455256526777952116878),(992,3449203),(993,8634076139426088599690),(994,6494024117452704669832),(995,8228090128972100378763),(996,8302034747196278227089),(997,1918659564040838266886),(998,32340684347767820887670790),(999,13651153631024446398519),(1000,1053944579265749130),(1001,1396148323836420118),(1003,1035949974918643912),(1004,1126029114626760843),(1005,1126029114626662539),(1006,1558374127755739162),(1007,1139543212648317098),(1008,1139543212648267957),(1009,999914579285975187),(1010,103915594293390),(1011,96218677321870),(1012,8634076139976448901318),(1013,544988887132012576),(1014,76171219020329538498928782),(1016,4722848401019082522671),(1017,75263860361141287963164811),(1018,13208990287230585815110),(1019,132506252443855),(1020,14020088508102268911676),(1021,100615448510598),(1023,14228807815),(1024,13577366650333239574576),(1025,127007486197902),(1026,85770296074299),(1027,1080963428250878096),(1028,9150670557827942711496),(1029,12550856851),(1030,102261762416683),(1031,1126029660623855691),(1032,121510196502728),(1033,14832787602),(1034,76171182131347189529133243),(1035,14228807835),(1036,132506252378321),(1037,123709957972128),(1038,136905573867689),(1039,9335151509361906786461),(1041,100617461899411),(1042,1558304301116940317),(1043,576514084792107040),(1044,70374918864922),(1045,576519582350196815),(1046,68725986967626),(1047,100615448576138),(1048,1135037413930541228),(1049,131951059410991),(1050,13356005721448725102666),(1051,1121528813870252208),(1052,9298244509318241820880),(1055,127007485812883),(1056,1558314197057093658),(1057,999913480378343563),(1059,576504186167099418),(1060,9335178530411660304589),(1061,13577312604388730871887),(1062,1085494518957400233),(1063,12987052816778052313120),(1065,3408000),(1066,70370891874326),(1068,5903647236803349586055),(1070,999913480378728583),(1071,13577348635934797389872),(1072,576490992228941846),(1073,1035949974180446408),(1074,130307229204685),(1076,16711852243),(1077,13208413754460270772294),(1078,14161469587),(1079,16711999657),(1080,136905574195431),(1081,12987052816778924777545),(1082,96768432914478),(1083,1080992019110232231),(1084,190221686227003),(1085,4462635249165255837419295248351370),(1086,9224435015574619799756),(1088,15503868111),(1089,1121528814205984976),(1090,1288072926284955665),(1092,15101296848),(1093,122060086124691),(1095,373842204814802950),(1096,4722929496602325114972),(1097,114860719424489438734409757),(1100,9335178535359059812509),(1101,2048225),(1102,9663946777),(1103,792729753094414482),(1104,9335178537559492362413),(1105,76473782548158868056817868),(1106,111610229284998),(1107,2039925),(1108,16712081639),(1109,16980582613),(1110,74054823978158554413744268),(1111,576493191654989846),(1113,1765467133854670854),(1114,1121528812594897041),(1116,9224435015574619922637),(1117,100957333674368742474727496),(1119,179771359182854),(1120,139103053611165),(1121,576529479901216860),(1122,14899904710),(1123,1085494518957547718),(1124,132506655146185),(1125,1842015679511912458),(1126,203424885801010),(1127,15772401851),(1128,136904701657289),(1129,132506990485703),(1130,132506990485680),(1131,122059079737497),(1132,130304208887976),(1133,9298276032309361516649),(1134,127008492404871),(1135,9224214310052061986962),(1136,1053968765232398374),(1137,1058449279075721355),(1138,84122774093958),(1139,10268893322),(1140,1288131758478589974),(1141,8892344075504718610592),(1143,15101296800),(1144,14899880137),(1145,14898847767),(1146,614091105900292574227858055366),(1148,7822230223157177032840),(1149,16711065705),(1150,16712081609),(1151,8892389116998885998797),(1152,16711999689),(1155,1049465721670000790),(1156,68727597400093),(1158,9224218816401273946282),(1159,70376529608786),(1160,911193692718559914615343013959),(1161,842273747645841542),(1162,9298276029012973977660),(1163,127008760782983),(1164,1139539913106366621),(1165,16980467934),(1166,16712081577),(1167,824251651280019601),(1169,9298280541413661376712),(1170,16980582581),(1171,139100905865373),(1172,15101231302),(1174,70376529608754),(1175,1288061932712230937),(1176,53199119357155448965939336),(1177,74962256293718160435437736),(1178,1085497818096500936),(1179,127558852821199),(1180,1612347497450889286),(1182,190221686292539),(1183,16711852213),(1184,139104932692168),(1185,127005875372078),(1186,932325396946477190),(1187,112443752373287389384835154),(1188,1139547611365736648),(1189,1085497266528428177),(1190,72543851211626049359200400),(1191,9224475521579966939290),(1192,1139544862318485724),(1193,1695945),(1194,8486502186283435180166),(1195,7261360160768925166130698052501575),(1196,1288072926284922897),(1197,102814874558598),(1198,1612398074985767010),(1199,8670969628123867521163),(1200,9298244509318241714379),(1201,76171514199766512648708300),(1202,2048207),(1203,9335178537559492624589),(1204,9334894774494990540970),(1205,111225898316026437949849648),(1206,134705007132872),(1207,576493741612023834),(1210,116009685147786),(1211,13893034119),(1212,1058448728716075162),(1213,1116992771535577142),(1214,224854087524358),(1215,53199193189172686738423830),(1216,1013431975909327005),(1217,13429788193594314203180),(1218,1126002723327918234),(1219,1085463728873414798),(1220,1058449279075868826),(1221,4787230567801684267853193982386351),(1222,1085463729074946190),(1223,8191286724913870004363),(1224,8486322025257252274310),(1225,1139540462862303419),(1226,1085463728604979342),(1227,1044962122311000233),(1228,8670987641421523443850),(1229,8117414157133615882380),(1231,1040428282691272873),(1232,1126003273486385299),(1234,544755278406032920444406988938),(1235,157232310493198),(1236,96218677100583),(1238,102266863739049),(1240,707149264204234897),(1241,134702389682331),(1242,122059079606410),(1243,9335169526511208620205),(1244,66496823744058005491163275),(1245,1135011021960126620),(1246,98416425255046),(1247,9224214310052397531275),(1248,127005875363990),(1249,127008761307302),(1250,8523413689381267292294),(1251,12282405011),(1252,1062978720112394410),(1253,576487143736950822),(1254,124808462950539),(1255,15503843478),(1256,8855486620552498839702),(1257,13060772240176380764199),(1258,1121528813870399654),(1259,1013431426220679325),(1260,1013431976177819808),(1261,1504246261309030447),(1262,8892330559207405863110),(1263,139103993340111),(1264,1666395640982986802),(1265,1121528814205796553),(1266,1126029114627170474),(1267,113259361722383),(1268,111225898279992691517685777),(1269,576504186167099414),(1270,15033565217),(1271,9224457533572756381866),(1272,131951865233435),(1273,12322934001327489499150),(1274,113257281757265),(1275,1585329197751664657),(1276,13824811023),(1277,56826413423925238221193362),(1278,842269349062525062),(1279,1058449279075877039),(1280,12987084341975443939360),(1281,9335169523759611076788),(1282,9187564043223428407462),(1283,9298244509318241452204),(1285,9224214306203972616334),(1286,71636972158769917806723212),(1287,576493741612130330),(1288,134704335896755),(1289,1008908581582118970),(1290,13872496542763753201720),(1291,1504261104783188038),(1293,100617260753031),(1295,56826413423925238221193367),(1296,1035927977034801206),(1297,1040455770549117063),(1298,96768768532615),(1299,127005875372207),(1300,1121528814205984944),(1301,9224457533572756398253),(1302,9298280541413661106343),(1303,10470252679),(1304,9298262516566905512115),(1305,12987016787981905813536),(1306,9187564043226247192749),(1308,9187564045425672847533),(1309,1058442681200550027),(1310,1085491220154384596),(1311,9335178535360469491900),(1312,1558304301116940314),(1313,554660008236408864685138469000),(1314,1035951623447888072),(1315,8486502189586064195784),(1316,13355929156955920621615),(1317,8892398125847945208020),(1318,1139548160517439581),(1319,114363102478478),(1321,1117024664621293736),(1322,70428415436174596618125454),(1323,1080981022584717456),(1325,1135035757279961163),(1326,62871780292669494613074056),(1327,1049465171914408142),(1328,96768768655499),(1329,16443400338),(1331,932356183070220359),(1333,1130507422601216166),(1334,128104850071694),(1335,1288061932712206361),(1336,75564800543955386132258950),(1337,8855364996965891448886),(1338,815239504021627016),(1339,927841582420713487),(1340,1139545409590984885),(1341,14832787611),(1342,13892763783),(1344,23575750664013640577925126),(1346,1612347497450889254),(1347,128106460790951),(1348,96768768565387),(1350,114912791191690),(1351,7637740269920173834383),(1352,13356577678601401155626),(1353,10200817681),(1355,581888342498510284646044065931),(1356,1612380483001057383),(1357,138554170392762),(1358,8265069165717538734161),(1359,16912425077),(1360,1630361895557521450),(1361,1040455772025577647),(1362,134702188298408),(1363,85772310077578),(1364,1058442681200779430),(1365,12282380441),(1366,9039710828422380069000),(1368,72845418363038630533013646),(1369,842273747646120104),(1370,138554908500148),(1372,70372703862806),(1373,1841985993033531402),(1374,106390195001530327400448017),(1375,75564763632450092364177562),(1376,6899906541816393212043),(1377,842273747176325270),(1378,1139544861982556347),(1379,1062978719843836074),(1380,12282093703),(1381,16711819465),(1382,9298262511619103187123),(1384,846779546565165203),(1385,76171551088751611135533226),(1386,12282380435),(1387,127005875388591),(1389,1135041811171410055),(1390,1139513522210095258),(1391,576504187979350030),(1392,100617059377302),(1393,70372703862798),(1394,576504186972405777),(1395,9224218816400804126867),(1396,102266863665299),(1397,1008919573410086987),(1399,12483526683),(1403,1504245711217672239),(1404,1819518574713471015),(1405,84122774159498),(1408,222654258888719),(1412,1824026575072108616),(1415,76171551088751611135475757),(1416,1837537373954220104),(1417,9224218816401206624403),(1418,66498483964537087903039633),(1423,213858702778378),(1424,932341891634380939),(1425,213858971246598),(1427,563012083009773610),(1428,1085497267669303441),(1430,132503232192687),(1431,1013431975841890449),(1432,123708950970513),(1433,1013431972687749265),(1434,1396207697397170198),(1435,576514083986341917),(1436,1288059732145324039),(1437,891425031574052344718489354278),(1445,70370489188366),(1446,1085495068646301872),(1449,11585037196439035723823),(1452,936862535235256395),(1454,4722911480553876881456),(1455,576519582752784426),(1457,1288072928097067040),(1458,190230343270459),(1459,102266863722662),(1462,138544975380512),(1465,103916399558813),(1466,12987084357369814777888),(1467,8228094636420488208523),(1468,75564763632450092364177547),(1473,96768164479022),(1474,6494001589552519897103),(1475,3288653839),(1477,932341341543014539),(1478,16711753897),(1479,648588718239907862),(1480,1121528813870096557),(1483,576504185160384529),(1484,927837189340135446),(1486,1049431081818857606),(1487,16711917757),(1489,1121528812259319953),(1490,842269349196734606),(1491,1288072927291637782),(1493,1139543210835968173),(1494,1135033556780458077),(1497,9335119933581074186256),(1500,4722875442959758254112),(1501,959354692097482902),(1504,1134986277444886544),(1505,134702188167317),(1507,1135035756072149085),(1510,136905372369068),(1514,98967926169768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2498006,get4 s2498006 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2498006 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2152337c45d1259 0x1bc4f546b780de 0x1d3e07d89128e0f 0xda3a9c7a90dfd) (w 0x22ac0974037891a 0x5742268606891b 0x1bc42a815b0ce6 0x4a405e8211048a)) (q (w 0x18ac2bd81110086 0x5f427682ed03be 0x98c5e685590006 0x19e2108c74f01c2) (w 0x156c4f7444d83c6 0x43c1df81368eab 0x56c0ae867308b2 0x1bc3fb86b4826f))) (q (q (w 0x1db600b85868d6b 0x27c34d89e10d31 0x1ac08882d5041a 0x1a1c42a865d00ce) (w 0xcc0b9806f05ae 0x38409b86b501ee 0x1d54360849b0932 0xce2a8852508c2)) (q (w 0x44421e89e71695 0x9144dd82d50b0e 0x2b341f48b790066 0x38412985511462) (w 0x60c0ef806f0006 0x22a436085550936 0x1d3c22682630422 0x19cc5c74033852e)))) (q (q (q (w 0x1bc122850d08a2 0x4544f086ba82e7 0x83408a86b8841b 0x1bc16b88550cba) (w 0x2f0c0b98137041b 0x94c2a885251462 0x77c3aa800301c2 0x11842aa849b0306)) (q (w 0x98c10888a90d82 0x161414b874f089a 0x22b456641378066 0x16c0b9c5511462) (w 0xcc1658a6b026e 0x8442aa849b0306 0xce14b874f04c6 0x1e0202dc0670245))) (q (q (w 0x1b043a782970b9e 0x8a40df86d6826f 0xa5c2aa86630f4a 0x8463a781e30066) (w 0x1552226c6c1026e 0x1d3c160862b037e 0x25fc3608211089a 0x38422682ef0ce6)) (q (w 0x1d3c0f1806f052e 0x832226c6c10422 0x114c43788cf02b6 0xbbc2ba862b0fe6) (w 0x38412982c105da 0x149436082110e9e 0x84409b844d0aa2 0x10e430341378d82))))) (q (q (q (q (w 0x5741528551017a 0x1d3c001862b0252 0x70447c40bd82b6 0x5742a885350aaa) (w 0xdac27a42a582b6 0x4a44c9814505aa 0x2f415288e3085a 0xcc3a782630ab2)) (q (w 0x4ec22c40bd82b6 0x10ac0a2805d00ae 0x2ab42a8405d8252 0x127c0e0805d02ba) (w 0x3dc0ae413b82b6 0x4ec36b849500ba 0xcc3a780bd0aaa 0x3dc1a5405d82b6))) (q (q (w 0x2e34460405d80ba 0xfb423f40bd828a 0x1b9407087068277 0x17602e813707db) (w 0x161a226c347098d 0x83224ac05d0586 0x15cc43784610986 0xd2c01b85250c56)) (q (w 0x94c2a88495002e 0xb0416182bf01c2 0xcc09b821300ba 0x1a1437240378e9e) (w 0x1c9c372420d93f2 0x1c1c37e86f30832 0xd2a17bc06f05ee 0xdc17782f70eda)))) (q (q (q (w 0x84c02e82c301c2 0x23ba01bc033026e 0xdc02e8b9f02b6 0x26e201bc13707da) (w 0x56c33989ed0252 0x7040df809e80bb 0x27b40948abf00ae 0x1c0a09bc15b0ce6)) (q (w 0x27b217bc695153a 0x2eb204fc15b013e 0x19c43738bc71272 0x114a1f6c3070d06) (w 0x125621d85511462 0x15540e081bf013e 0x114025815b006e 0x98c3a781df0306))) (q (q (w 0x15cc05e82a48ae7 0xb1c0ef80450306 0x2f60ad874f04c6 0xb5409487710ce5) (w 0xda16ac15b0ab2 0x15c0b94495892a 0x125433989ed0252 0xdc3a780bd05aa)) (q (w 0x1fc09b40bd82b6 0x1d3c2aa849513da 0xb0c15f815b006e 0xa943154137817a) (w 0x1d3c131813705de 0x200a05ec0bd0582 0x1e0209bc9c3139a 0x3b20b9c037087a)))))) (q (q (q (q (q (w 0x290a076c06f017a 0x112437342a588a2 0xa941c683af07da 0x155424080f707de) (w 0x16c4037833d0ed2 0x140434e42a58672 0x20cc343806b0d42 0x7042d78655054a)) (q (w 0x9a436b81bf093e 0x1bc05e874f01c2 0x233c36085550902 0xcc0b98211006e) (w 0xa5c076813701da 0xdc21e80370e9e 0x1aa401bc2a10067 0xcc1318183123a))) (q (q (w 0x3b60f28ac6817b 0x17620b3c41902cd 0x1334375417393ce 0x84603784ff0de2) (w 0x2cba152c39706f1 0x9d61b7816d04ea 0xb061c5835f0711 0xa6a16ac2f90df1)) (q (w 0x19bc3744037806e 0x25a217cc06f0dd6 0x126c28a435f8302 0x1acc0af869287db) (w 0x125618188fe82bf 0x2af224dc557147d 0x16345ba449f8b26 0x112e2c9844a8a03)))) (q (q (q (w 0x1e2a051c5910145 0x155c45145738602 0x32603780c88b23 0x15c22e7c43908ad) (w 0xb542b44571858e 0x15a62c5889085ab 0x2d722c5c4390f91 0x11cc262458f8b1e)) (q (w 0x263402689c90a22 0x8f40ee822b09ca 0x181e0f2822c8bb3 0x80a051c5450145) (w 0x1bc47042038aae 0x16262c488c28cc7 0x4922c9c5931771 0x156430f41258aae))) (q (q (w 0x19be0378b988c3f 0x1b02342c06f0ef1 0x4441254695931a 0x1b02125c4110816) (w 0x1d4c3234195832a 0x1bc39846478dfe 0x26643ed81b68d3b 0x144c54684c68d53)) (q (w 0x13940ee85d9047a 0x144c00c850e83bb 0x664f284e30412 0x4c409680430291) (w 0x265c0df899e8087 0x6fe5d286c0825b 0x4c2104c4750aa9 0x1c04644758092))))) (q (q (q (q (w 0x10642b4408d800a 0x5c07b8ae0898f 0x51433944e58872 0x642c8414582b6) (w 0x65e11f81968033 0x1b522ecc0f10209 0x1bc372869315ca 0x33e07880ce8d6b)) (q (w 0x8c2021c0430285 0x25b42284143951e 0xeb424a88711202 0x1bc224ac48f0876) (w 0x1b5e209841912a2 0x1c1e41180f30011 0xfb2393c9f50dd9 0x79c2b643ed8482))) (q (q (w 0x113e293844e8adb 0x15a2321c0d30c85 0x9c49845698a4a 0x2aac0b8474f8102) (w 0x143c2b788388eab 0x15be3be82d68a1f 0x1ad23b6c0f7120d 0xe8404e877982b6)) (q (w 0x161422884531326 0xe86103820b0afe 0x5f4196894914a5 0x16041f18880865b) (w 0x1144229809d14ae 0x81c105857f0b0a 0x17d41c089908efb 0x16041f1820107de)))) (q (q (q (w 0x1144229809d14ae 0x81c105857f0b0a 0x114c04e824d0efa 0x82c2bf858508a2) (w 0x15542a04201840e 0xcb40c082010efb 0x15fc2c284510742 0x806103820b0b02)) (q (w 0x1bba3bec1810ef9 0x1bc37686e912d6 0xad42c185a90f17 0x1bc126875f0efa) (w 0x8cc1d0832d0402 0xe342ab84630b02 0x16142288453013a 0x806103820b0afe))) (q (q (w 0x6143b280e102e5 0xad4360886308f6 0x8f41dc83ad07c6 0x8cc1008a3d0a1a) (w 0x155c23185810302 0x1144229809d02b6 0x81c105857f0b0a 0x1dd41948928813b)) (q (w 0x5ce2aa809d084a 0x1de411d820d0d81 0x254c501842d0826 0x56c2a0857b0aae) (w 0x10e43ba88f108ae 0x81c04e842502e6 0x21d204ec1810416 0xcf20b9c06700f2))))))) (q (q (q (q (q (q (w 0x1bc45742018b56 0x19c53686c0841b 0x1d342d58687174e 0xad6259869a849b) (w 0xcec2c18645095d 0x1e02196c06f0dd6 0x255c23443a18872 0x106c03783d6884b)) (q (w 0xd441ac84ae87af 0x6d40d7846a86a3 0x56c47589ec836b 0x11ee2c685628837) (w 0x163636e845d0db5 0x5a2d4ca210d99 0x7343a24687803a 0x1d9603785ca8dbb))) (q (q (w 0x16423bcc5d503ad 0x1df62ab84e11172 0x1e461d783ad1065 0x2e723cdc48301bd) (w 0x10a4549479d8382 0xd244c7479f8d26 0x496092875c8f47 0x57a3aec48112b9)) (q (w 0x16223d4c9ed0f3e 0x6c2cb47b58832 0xc043837c8b2f 0x76411e822a86fb) (w 0x162c22b419f833e 0x19cc21c815f02b6 0x1f260ae80f70b17 0xd1402c86a300a9)))) (q (q (q (w 0x1d6202ac07f1086 0x5fc40340598872 0x13e627c84c28eb3 0x24dc4e1850d0449) (w 0x70c15e4225862a 0xe161c288628a1b 0x1f0a305c60b13d1 0x1f564e18315044e)) (q (w 0x27fa3f7c16d1665 0x156c0f284f915a6 0x10541c885fe89f3 0x28041fe88270e62) (w 0x21521fec74d0ed2 0x1d34310811b0372 0x8400d87428373 0x1d362ad890c8e63))) (q (q (w 0x1fce1c580530f85 0x14541178a870711 0x201e284835a8ffb 0x20860d0867915ad) (w 0x147c29380370ddd 0x2b5c12988530cba 0x1bc2af84f908b6 0x208e0f288210342)) (q (w 0xe5c4ac87990969 0x1bc4177869302be 0x208c4c4807d152e 0x2b2407085710012) (w 0x9a40a186e51382 0x208437681a10e86 0x13120a1cad703ca 0x242b6804d0a12))))) (q (q (q (q (w 0xc645b3818304ca 0x26b456b81a10ebe 0x16fa026c7a50286 0x1bbc37881570a4e) (w 0x281424d869302c6 0x3dc2b6807d0d4e 0xa8456480e1137a 0x6840c1828104fa)) (q (w 0x2d9c0338ad704a6 0x6843d2804d08b6 0xa82026c143135a 0x79c5ea8265105e) (w 0x50c0d089ad009a 0x1363608a2715ae 0x50e36082231285 0x99636081a10801))) (q (q (w 0x1d04353816312b1 0x270c37285cb01ee 0x99425282430d26 0x8bc5ea82a101c2) (w 0x684037867f0286 0x50e360804d08c6 0xa84538819d1449 0xb2415f82c71566)) (q (w 0x118c0d0814303b2 0x1b0456b86c1009a 0x1f243cf81648287 0x1b9409d8b9701ee) (w 0x3843d2806f010e 0x4b425282430d26 0x50c115804d08c6 0x15ac3fd86c10342)))) (q (q (q (w 0x1b040a1804d08c6 0x1a4c30582a48277 0x24043807d0dca 0x4ec2a2876101f2) (w 0x1204232806f0512 0x15ac55183070ebe 0x1e94033804d08c6 0x6840a1822b0466)) (q (w 0x13636089c10d82 0x17e412c83cd0a45 0x1944325864d0b2a 0x7f40d984fd09be) (w 0x272c190803b0022 0x172c2ed8a850442 0x214c32e85830c6e 0x4ee22e8b5f06aa))) (q (q (w 0x1dca0a1c8d31189 0x285a0b1c439075a 0x10b422941fd8ed6 0x8ae22e86288443) (w 0x96603683a512b1 0x99620a84170efd 0xafe347806d0d8d 0xd3a163c1c31219)) (q (w 0x39c35343a58872 0x100650883f2879b 0x23d222dc3ad070d 0xea625183290752) (w 0x12bc4158561121d 0x1bc19d85830c8a 0x6dc50581828937 0x12d60f2855b130a)))))) (q (q (q (q (q (w 0x1f8a040c0810d7d 0x113c37644df87a2 0x146227ec6f10dd6 0x16bc39488290cee) (w 0x44c20e850980de 0x57c02c86f105c2 0xb86359867302ba 0x211a28ccba51585)) (q (w 0x8fc0c1456180de 0x1f4360423b8476 0xb8617086d48ad7 0x1d322b6c06f0e79) (w 0x14dc376457183c2 0x16be11e8aa88a6f 0x17dc12d821910c1 0x1bc2a345bf80de))) (q (q (w 0x152603785488a8f 0x13fa281c06f0a05 0x1bc2b244ff80de 0x112603784488acb) (w 0x1412222c06f0889 0x1bc413450580de 0xa4603782908b97 0x160a305c06f0d05)) (q (w 0x1bc449458380de 0x193603787328c97 0x1782328c06f0e59 0x1bc2b145e180de) (w 0x19fe03787288ac7 0x1fc2341c06f15bd 0x1bc59b46bf80de 0x1cb603789ca8e53)))) (q (q (q (w 0x25ba399c06f0ef5 0x1bc507473d80de 0x1d7e0378ae28e9b 0x2ae2061c06f0185) (w 0x1bc285476180de 0x1dae03788288a17 0x17da3b9c06f1401 0x1bc01c45f780de)) (q (w 0x170e03785c28073 0x12ca3bdc06f16bd 0x1bc5a544b380de 0x191e03786468f33) (w 0xad21b6c06f06d9 0x1bc0b342b580de 0x936037824c82cf 0x1cea273c06f09cd))) (q (q (w 0x1bc2eb473b80de 0xff603783fc8baf 0x4ea0dcc06f0371 0x1bc0fe413b80de) (w 0x7f638e866080df 0x154455580f70801 0x6f437444018b0a 0x107410d833c837b)) (q (w 0x15f42758a788437 0x12cc363441d8afe 0x160c22e84b089d7 0x15f637a86f70963) (w 0x19862c28a4710c5 0x1baa363c0d9028d 0x12cc372471d8972 0x1c7638e81c30996))))) (q (q (q (q (w 0x1ae2275c4eb0d99 0x170c35d479f934e 0x18dc3cf846908ba 0x1e7e3b285830e82) (w 0x51c06080bb07e5 0xdac418841b0f3e 0x19c18189dd060e 0xb3442e8009010a)) (q (w 0x281c24081f1058a 0x7bc1b183870446 0x161427b83a30d46 0x1f5410284b90e3a) (w 0xe8c35181ef08c6 0x81425c858509ee 0x12c40140bb8e3a 0x15640f8871d0976))) (q (q (w 0x198c25c82050176 0x17f41838a61030a 0x12ec02586a30716 0x2ec2ac81f103da) (w 0x1c7410284b90b0a 0x156435181f08177 0x2ec27a84f306ce 0x161425c82050e3a)) (q (w 0x2d4c13d836c8177 0x7b63b285ad04ae 0x2a120f7c5e502b1 0x96c17c43638906) (w 0x37c36243678d8a 0x139a1b5c6e90dd6 0x1dc0ac441b84b6 0x1da4439808e8973)))) (q (q (q (w 0xbd2279c33d0c42 0x3742f642f5840e 0x160a27ac02d0856 0x284c32844f78c22) (w 0xef428b45e58db2 0x145e12289ec877b 0x207c21a83b71295 0x13b40c08541060a)) (q (w 0x6041768a02876f 0xe941798672886b 0x56c1d245ed82b6 0x17c4cd8042874b) (w 0xfa439a83c30ce6 0x19ca1e1c15b0b02 0x17041db83c3085e 0x145c21a8bab11aa))) (q (q (w 0xede2f683a509da 0x13b429984990779 0xe941db867313da 0x16144788660874b) (w 0x8f42e343b786de 0x19821dec17d1452 0xdbc1de83b713c6 0x246429a846304de)) (q (w 0x13b414485810a62 0x231a09cc13905e6 0x118c46083b791a6 0x4e417988a10aae) (w 0x3843b043c389da 0x10d41d283f30daa 0x15041f188a10b0a 0xf0c2c081390302)))))))) (q (q (q (q (q (q (q (w 0x1ba21e1c4ed05e6 0x176c37586d50dba 0x170436082330eca 0x22842ab83c3136e) (w 0x4e417984ed086a 0xbce03587328273 0x1e742c2867d07e5 0x106a1e1c58511ba)) (q (w 0x1ac421885178242 0x4e41d287650e82 0x10c636085570ab2 0x2407080ef03dd) (w 0x1b9444583c300da 0x144451181631032 0x27421885c10a26 0x13b40b786930242))) (q (q (w 0x96c2ab84630b0a 0x8ba04ec5590daa 0x222c360898703b6 0x1b9404b85d30ac2) (w 0x9141da85c10a26 0x13b40c081750242 0xe942ac86d50b0a 0x106a04bc09d0272)) (q (w 0x1b0435986d5022e 0xc1c037409d847a 0x5c2077c18508fe 0x3bc23c85e51652) (w 0x179c144844708c6 0x5e2077c38d0eca 0x144c07786e5075a 0xe94276809d0b82)))) (q (q (q (w 0x25c2ab85590272 0x1b5204bc5570dd6 0x1ca4373409d8ab2 0xe942c286b3069e) (w 0x1b0204bc0970272 0x25a077c23d0a2e 0x2740778513071a 0x25e2ab86eb09da)) (q (w 0x1ee204ec5570dd5 0x160c2fb8645034a 0x5f400e81c304de 0x118c04b83bd0272) (w 0x13b404e82890aae 0x1ee433880de81df 0x3bc360841b0c16 0xef409c85110902))) (q (q (w 0x13b42ab8463012e 0x1cb2077c09d0512 0x106c0e687b9031e 0x3bc119823d0d82) (w 0x118c04b83bd0272 0x27414484ed0aae 0x7204bc5590daa 0x164204ec17d03b2)) (q (w 0x2a82077c20300c6 0x117413786eb058e 0x3bc36a86eb05da 0x118404b81810512) (w 0x1b520b1c5830c8a 0x9ba0bac4ed086a 0xbb44c98413104a 0x58c36d87090d72))))) (q (q (q (q (w 0xb5c3c6817501de 0x3be230813909da 0x1f7c2bd852506cd 0x17dc3a681c305b6) (w 0x25c2768289022e 0x4e435980ef08c2 0x149446683bc81df 0x45e276857b1142)) (q (w 0x45c16d86590f0d 0x25c09c828904b6 0x1f043b285ad01de 0xee435541178c16) (w 0x2e4423181250afe 0x13b41de848f1106 0x10d408b86d4824b 0x13b414480ef024a))) (q (q (w 0x29d204bc0970272 0x27b4460802d02b6 0x17c05440ef8696 0x127428a4117848a) (w 0x3bc08b8183048e 0xd2c46085d3005a 0x19cc217815b13da 0x45e00d800881df)) (q (w 0xd2a092c5bf0f31 0x10e41dd815d085a 0x8dc10f413982be 0x53c58f859d030e) (w 0xb940fd821c829f 0x147a0b1c2b304ee 0x1afc0e2845f15f2 0x18c42f88163056e)))) (q (q (q (w 0x4640c7818d0b3e 0xa4414a811d029a 0x179c2ed825b024a 0x182c3e087650b5a) (w 0x11e44e9851e8233 0x53c318827704f6 0x17dc0e281cb0b3e 0x3a40a584e70e9a)) (q (w 0x179c3e0811901d6 0x96c3b2860b0bb6 0x47609c86728233 0xa94233847d0dd1) (w 0x176c309848103fa 0x20cc3b2833d0ada 0x1a4c1cb86c109f6 0x52e18382a48273))) (q (q (w 0x220a6c1b90b29 0x29e05380a500ae 0x29b40c1414f8486 0x5d6181853c82c7) (w 0x5e637889090d65 0x1bc20c6c4fd0ddd 0x15bc3fc41c5900a 0x76e19d8af68397)) (q (w 0x30c07dc0fb0e91 0x7ee11c82f283df 0x27b20edc30703b5 0x1c9422441fd928a) (w 0x251421e838a8407 0x27b210ec977018e 0x48c21e815b13b2 0x8e6033821d01c2)))))) (q (q (q (q (q (w 0x57a144c0e10245 0x199c152c15b0282 0xf9410e80490082 0x31c004823907c2) (w 0x1ac091421d92ee 0x10f410e838a8473 0xb1e090861c843b 0x1a4a179c6910376)) (q (w 0x227435342398472 0x38407b8239069f 0xb1e163871e8473 0x51c0bb83e5025d) (w 0x102c57784130496 0xb3c17183c90822 0xd3c39d414785b6 0x2b043fb89148497))) (q (q (w 0x154c0c182510192 0x231453187e507c2 0x51c12582cf0c56 0xe245c58a55008e) (w 0x1e941168231052e 0x25dc004805300a2 0x3dc11c86c1018e 0x38421e821d066a)) (q (w 0x8744bb80c7114a 0x8e622b834a828f 0x154c2d284810421 0x1d4c06180331156) (w 0x1adc32a87c10a46 0xa6c129854d0c16 0x10f41e480e1026e 0x4de1f1838d12ee)))) (q (q (q (w 0x1c0c37f84830c8d 0x21dc2a980c90e0a 0x15443174211830a 0x10f409b82110497) (w 0xd2c23183e312ee 0xebc39f83b10756 0x1fc07b843d0712 0x2410e8349028e)) (q (w 0xa9209bc0c712ee 0x5020a3c0490082 0x1b62023c04700a2 0x5ac0234211858e) (w 0x4de1f58136843b 0x1e2a14bc1691371 0x19541d6838d0f22 0x71436a429b8a9a))) (q (q (w 0x1a5c5e08448838b 0xe3419a8202854b 0x6c01185970716 0x2bbc2f040238832) (w 0x5dc4d287bd0422 0xf2407087310262 0xcd407e800302ca 0x4c60638a6312a2)) (q (w 0x1ac04580230dc5 0xcd4070821105e6 0x5941f5801b0716 0x10f4063813701fa) (w 0x4c436088cf0792 0xe2c1c683c712a2 0x4dc07e801b0e6e 0xf9418180c714c6))))) (q (q (q (q (w 0x10f41f588c507c2 0x1b9c36b84488117 0x55c1c685bb0c4a 0x4c6109806b0f42) (w 0xa920b2c43d119d 0x16ec1c686250262 0x298c10981bb0f42 0x1b043d180088263)) (q (w 0x4c621e81650262 0x16e1e3805b0711 0x4c621e88c50262 0x27b4098895100b5) (w 0x298c070808b01ea 0xfac46283e1018e 0x31c57d405b887a 0x1adc01180e48117))) (q (q (w 0x233c070821101c2 0xfac00d838b066a 0x31c09b808b01fa 0x1a92011c3c9087a) (w 0x38434e82c70f02 0x6c21e838b066a 0x3943c0821081cb 0xe2c19a80231156)) (q (w 0x3f4041801b071a 0x4dc1e480e10116 0x10f41f588c5018e 0x22c1a5402380b6) (w 0x10f402d85c50046 0x1fcc590402387d6 0x10f44e28225010e 0xb1c36a405b88c6)))) (q (q (q (w 0x21c3f989908107 0x10f44da805b0356 0x22e57786b680b7 0xdf2072c9c50355) (w 0x39601080e50496 0xa5c07286730115 0xf1c03f838b00a2 0x8407e87e900b6)) (q (w 0x298c09b80e1136a 0xc0c0118463018e 0xfac46283e107ca 0x1fcc1184021887a) (w 0xa5c474405b810e 0x1041c5408b8376 0x284a020c141008e 0x2bbc0ac840d0b7e))) (q (q (w 0x22c0ad86c50082 0x124028838a8083 0xcf42d586210082 0xc07e805b0d82) (w 0xf9406383c901c2 0x10f41f588c507c2 0x10609b80230042 0xe2a023c0f50695)) (q (w 0xd34004843d0036 0x231418180c70082 0x6e011843d07d6 0x10609180670715) (w 0x2314181834d01c2 0x126011843d07d6 0x31c02480470011 0x18843de840a808f))))))) (q (q (q (q (q (q (w 0x156446f4049867a 0x44419a80530092 0x48c033838b0d6e 0x12414b86928093) (w 0x1adc091811100d6 0xdf407e86c100ba 0x270c00d80470006 0x118c1f283e10042)) (q (w 0x31c1e480e1118a 0x8c1f5843d026e 0x8606381168037 0x8e1f5843d0f86) (w 0x161a023c81308a1 0x10f41188049897e 0x2592028c43d0716 0xa6a029c9c3097a))) (q (q (w 0x14436080530aa2 0xe2c160812f07c6 0x25d401180210712 0x8600d83eb087a) (w 0x1b0423189c50535 0x8c1a480408047 0x4bc1f088ef02b6 0x3840238003087a)) (q (w 0x31c09b802107d6 0x31c2d8843d0036 0x57c10e838a8047 0xdf40414041828e) (w 0x118c02085510c5e 0xeb440883e507c6 0xcd41d383af025e 0x1e8c043898f0712)))) (q (q (q (w 0x8400180fd0046 0x4dc21e83eb0036 0x6e06383c901c2 0xda010c0e10f31) (w 0x6c4e740238336 0x12dc4cb401b9102 0x160a020c493133e 0x11415640478c6e)) (q (w 0x47c0aa4045809e 0x38c55d404f80e6 0x48c08d88ca80a3 0xff4027805102a6) (w 0x1b9c353834b00a3 0x2c4a029c7650e82 0x229c1b6405b85ce 0x22e2ad84628107))) (q (q (w 0x31e253824f0ef5 0x38e23487bb0a45 0x3963a181b70351 0xfca06bc3d101ad) (w 0x131a07ec43307c2 0x1bbc37886eb0a4e 0x11a418f8546822f 0x1df43f041318912)) (q (w 0x13c58f8264826f 0x1a742e585ab0722 0x1f644df4147867a 0x1ba0b2c5851332) (w 0x11041328177863e 0x16641c888b28337 0x184c075837706f6 0x46c0d5c33d0246))))) (q (q (q (q (w 0x4dc00c41bb823e 0x4de27b89da8033 0x80e069816b0211 0x232108c2eb0ae1) (w 0x1c420dbc1b70766 0x275c229421d88ba 0x5ae0b5824b88ae 0x1152101c0f10405)) (q (w 0x10e43f7429b8876 0x13c034839e854b 0x9942fc8b1f0c32 0x10e41f942ad882a) (w 0xb1e2ac88988583 0xf7a179c5570ec5 0x10f411243678876 0x8460c08210844b))) (q (q (w 0xf5a00cc5570031 0x804146416182c2 0x1b12100c6d50d66 0x57a1d2c6d50e9a) (w 0xe9e0ad86731662 0x155457484811531 0xee6552894e8767 0x2a8425781f903a5)) (q (w 0x68450243bb8676 0x11e0238a84877b 0x19ba1e1c2db0e99 0x9c00443c78426) (w 0x5a4084810d01a6 0x1a4039839e87af 0x99417e85950c2e 0x1baa17ec415082e)))) (q (q (q (w 0x90c376439f901a 0x18540ad80a687bf 0x10fc4f6808103d6 0x29e26684b28103) (w 0x177209dc13b0961 0x11cc3c241eb8812 0x118435443eb82ca 0x1072020c5850082)) (q (w 0x1421fec2f11182 0x146068833d0b56 0x23a205c24709e1 0x4544d3808f80ee) (w 0x23e0478154881b 0xdee03b830b06f5 0x28ec577850d0b19 0x26c0b48519045a))) (q (q (w 0x42408580310126 0xf4c004830107ca 0x3cc1e4886d0a46 0x243e3826c8127) (w 0xcac05f87ab04fe 0x24c1fa831b0602 0x10f455580f304a6 0x139407b8439002e)) (q (w 0x1d9430585ad0f82 0x5c07b89c08127 0x14435380930872 0x554156808e8127) (w 0x1654132408f8d6e 0xdd41bb8011063e 0x26e027811b080e 0x154453683b902c5)))))) (q (q (q (q (q (w 0x26c06840bf8aaa 0x184c2d5869d0ca2 0x161405f40f3867a 0x10e400b8067174a) (w 0x15b41ef8692817f 0x11b40c28b87045e 0xdd4202894708be 0x66c427831f064a)) (q (w 0x18cc334862d04ca 0x19c03985a10b2a 0x55444280eb01d2 0x1a9c00b80f30d6e) (w 0x189421c80d100a2 0xcf430985ab0a9a 0xf7430587c10ce2 0x13aa079c69d0ca2))) (q (q (w 0x15fc0e181e50996 0x104c2c286af0c3e 0x19fc39c836c845b 0x1b0c00080b1079e) (w 0x1adc0aa8077045a 0x18b4027809b0da6 0x1a9c00b858501e6 0x10f406880510126)) (q (w 0x184c2d5869d0872 0x63288413067a 0x296a079c0930d89 0x6ec09a87b503ba) (w 0x5542fd86e10dbe 0x1a1c0b984650ebe 0x814107820b121a 0x5c2c2818102fa)))) (q (q (q (w 0x4d6265833d0b56 0x60a0bec4f10305 0x5c376817d0482 0x414359417d871a) (w 0x14540e081970012 0x1a42082c38d0482 0x1d7c08282b50082 0x12c07081c30b86)) (q (w 0x58c126835b00ce 0xe541c682410a2a 0x5c0be86ed0306 0x1061c981350996) (w 0x3061e980c10215 0x239a082c30107ea 0xcc408280f50bbe 0x90c0bf84a30652))) (q (q (w 0x53a082c439002e 0x48c474806702d2 0x1a9c00b80e101e2 0x16ac000838d00a2) (w 0x53a085c439067a 0x53e0b4800900fa 0x1d7c25587b50dc1 0x292c1e883f482c7)) (q (w 0x5cc4ca81f1150e 0x53c003816300ce 0x132c2d5858507fa 0x145408287970922) (w 0xe4c09a8041071a 0x90c079833d0002 0x14404986a7002e 0x42c21c843d01a2))))) (q (q (q (q (w 0x70c2fb8a12826b 0x17ec1b88173081e 0xcf431085ab15de 0x5c1218135029f) (w 0x14435380f30002 0x1aea09ac43901a2 0x6ac088833b00b6 0x16ac02785c302aa)) (q (w 0x172a02dc0ab067a 0xbf43bf816387f6 0x16540e184b30e26 0x2ac02d807702e6) (w 0x4d41f587af0012 0x145408284650f2e 0xe3400b85850486 0x16ac027838f0722))) (q (q (w 0x1041c984cb067a 0x144353800101e6 0x10f421c80d10126 0xff4464869880b7) (w 0xbc257868d08ba 0x13845d984630676 0x16c34f87b50d42 0x18841ca83930b0a)) (q (w 0x132c2c18645067a 0x1a9c00080f30082 0x10e4068809300a2 0x41c986ed087a) (w 0x1d2c206402f81a2 0xfec3bf40418d7a 0x16ac0278b1f028e 0x58c2ff405b867a)))) (q (q (q (w 0x1dc08d85a105fa 0x1c5c02d81230d6e 0x13c1c783910726 0x144a055c33d0b56) (w 0x5c01780ab08de 0xe541c680510d4e 0x10e407980d10002 0xe542378016805f)) (q (w 0x34402886a70002 0x24d415a40ab8872 0x26c40a741058996 0x14e408282850216) (w 0x70c48e88d90aa2 0x1a9c00b8837100e 0x145424c80510126 0xe340558513005e))) (q (q (w 0x41ca843901e6 0x2f1c23d410581a2 0x149408281650e2a 0x236425989250aa2) (w 0x132c23088070386 0x2ac2898515106e 0x41c68017123a 0x14404986a7005e)) (q (w 0x2ae21e843901a2 0xe3c1c88393011d 0x23e19e86210b56 0x2fc09180e107ad) (w 0x23c08885a5137e 0xbc05582f70082 0x24c35380170b0a 0x41c8839300a2))))))))) (q (q (q (q (q (q (q (q (w 0xcf431085ab01a2 0x1b9c21c843d01e6 0x10e437340018872 0x99c2a582d2805f) (w 0x1a22002c0050b0a 0x60c33989ed0056 0x56c2c28ae7000a 0x10e400b802f0002)) (q (w 0x65c3a78182800b 0x19cc4f680090476 0x2162020c01702b6 0x19cc00480db01ea) (w 0x40ad804113da 0x19ca002c0050872 0x5c000800516ee 0x9c08640058872))) (q (q (w 0x10c4078b6480a3 0x1bc2022c007008a 0x203c4208879149a 0x1c1c36285f70386) (w 0x188428184cb008a 0x4842a6833d0caa 0x8ec37680db0726 0x56c2c282330486)) (q (w 0x27b4339843d0dca 0xbc21c80170daa 0x422002c001000a 0x239c33980db02b6) (w 0x1bba022c4390002 0x3c4084408f8d02 0x2ae0ad809381a6 0x19cc020c0450082)))) (q (q (q (w 0xc12022c4390002 0x5141b2802d01ba 0x2a24040809f027e 0x114003805700fa) (w 0x56c33989ed000a 0x10e400b802f0002 0x1bbc34086f0800b 0x27c01685511182)) (q (w 0x142ba841305b6 0x27b403e867300ae 0x11621c80170002 0xbc43788551011d) (w 0x19cc4f680450476 0x104c16d80170002 0x11621c80050aea 0x50401580db0305))) (q (q (w 0x1f40ad8a89013e 0x20633989ed00ae 0x1b14377825b0bd1 0x154436a81110832) (w 0xb9c14b86f11556 0x36c13e828305e2 0x1f43f280810476 0xbc000867313da)) (q (w 0x1416d8439002e 0x10e43398041008a 0x10e41a540058002 0x7c000c001000a) (w 0x115c478842a800b 0x1e6200bc00108a6 0xa2017c1250a7e 0x7c050402981ea))))) (q (q (q (q (w 0x7e0ad8001004e 0x7c020c45713d9 0x411c815b0002 0x411c401f82b6) (w 0x4f4014404582b6 0x27b2014c4590856 0x11407a802900a2 0x19ca00fc15b003e)) (q (w 0x56c000801f08ae 0x574152834e803f 0x57a022c34b0053 0x56c00089ed07ce) (w 0x57200fc01f065e 0x9c028c34b054a 0x3d4086401f803e 0x9e00f815b0052))) (q (q (w 0x41c06e87ff0be9 0x19cc1a5801f01ea 0x7e013815b0002 0xde428283070665) (w 0x28405480670466 0x20608883c2804f 0xb82047c15b0b9d 0x841f840a9854a)) (q (w 0x206c1e283d3064e 0x1a4c0368a570002 0x80c214815b0e8e 0x1b94000834f02be) (w 0x32c2da40218152 0x41fc406d8d12 0x2fe00088d68153 0xfca068c2290d81)))) (q (q (q (w 0xc141b281410196 0x4344861b0132 0xd2c06980f102b6 0x3ce01089ed0ce6) (w 0x179c0ea81af0529 0x7dc3b2806f04ee 0x96c01785f7041a 0x38407b86c5074a)) (q (w 0x1d1c00083d307e6 0xd2c1c68307005f 0x2401a86e50daa 0x231400f802101e6) (w 0x1f5c02140f38002 0x19cc0ad8001000e 0x3d426f800881eb 0xc6c05f83a505b6))) (q (q (w 0xc043a3801f0002 0x3d6339834b01ba 0xf3c1ff84b9066d 0x103c22286ef01c2) (w 0x3bc45480fd127a 0x1da42d580010826 0xfcc07b83a481fb 0xd2c000893d0792)) (q (w 0x91c04f41058daa 0x106437889270056 0x50416d8475020a 0x1b9c1a5815b0086) (w 0x7c00480570e8e 0xcf204fc9ed0ce6 0x1b9c36a809f01fa 0x3d444582e30e8e)))))) (q (q (q (q (q (w 0xf5418186e50002 0xf04339834b01ba 0x8407983010606 0xce40214021871a) (w 0x1bc420c850905b6 0x56c00088ab1116 0x19cc1a580dd0daa 0x272204fc7470dce)) (q (w 0x1bc408b8841066a 0x26434440f38dce 0x3cc46080430292 0x17dc16d84cb0386) (w 0x120c36283a509fe 0x188404f86ef0186 0x1bb42a6833d0caa 0x56c00086e70e8e))) (q (q (w 0xec436a838d003e 0x19cc39f80dd0756 0xd2c4f6801b0dd2 0x5ac0af40998042) (w 0x8404c83af069e 0x402040218002 0x84047404182b6 0x27e04286c08133)) (q (w 0x21440484bb130d 0x1a8c02487d081e7 0x2141c3822f0462 0x61401080010082) (w 0xc1c07986ed0f4e 0x19c404283870712 0x401080410c16 0x7f2024c6e90dde)))) (q (q (q (w 0x19cc00f815b0126 0x3dc187829c81e7 0x1bac11986dd0d8a 0x2402b895f014a) (w 0x12436080f30156 0xb5c3b285eb0bb6 0x10400f815b0002 0x1ba436a86730042)) (q (w 0x1a2400440498132 0x19cc024802d14ba 0x10400f815b0132 0x8402080510042) (w 0x1263da86e68083 0x440483010285 0x1b9c221802680a3 0xb4344800900ae))) (q (q (w 0x19cc010801f02b6 0x1f3c362402793da 0xc6c43180bf0792 0x1443768723004e) (w 0x114010801f0002 0x197419e86130caa 0x124265852705ae 0x10437286e90a9a)) (q (w 0x1bc404c86d50dde 0xfdc03e88e4804f 0x21ac0c283070462 0x1b0402886ed06c6) (w 0x12bc0e181cd0996 0x1bac22e833b034a 0x27b400f80010aae 0x19c416b86410dde))))) (q (q (q (q (w 0x12637286e90c16 0x147c29585290edd 0x2fc362825b0316 0x134443583070612) (w 0x182c338845d099e 0xc6c03683f080a3 0xd1c17f800911ce 0x56c00084c110fa)) (q (w 0x1b64f68673003e 0x117419d8051095d 0x132c42586e680a3 0x120c02886eb00da) (w 0x153432a86ef08c2 0x1ba416b865d0c82 0x1b5401380490dca 0x8402080450132))) (q (q (w 0xc0440440518dda 0xcec25784cb0af2 0x259c2c886eb08ba 0xb5c320846101de) (w 0x12402886e50dd2 0x8404c86d5004e 0x1bb2013c0450082 0x2ac437885510ad2)) (q (w 0xac01681831182 0x1fc4af8a5d0dd6 0x27b4339834b02b6 0x24fc4b1402d8826) (w 0x244af802d00aa 0x254c46083390126 0x27b4339801f0002 0xb60ad85cf0696)))) (q (q (q (w 0x15cc46282990aa9 0xb600f8001005a 0x42d88a5f0aa9 0xfcc30d8a468083) (w 0x10407880d31116 0xd2c4f686730002 0xc140658b148083 0x3c4069888b07e6)) (q (w 0xc1c3fa40498002 0x41f983f714c6 0xa0c49382f480a3 0x14408185510086) (w 0xac22e860b0ce2 0x257c52e80a50dd6 0x12400481fd00ae 0x7c000804112a6))) (q (q (w 0xd2c37489ed0ce6 0x9c0ad85cf005a 0x2ac2c540278042 0x16dc360402d81e2) (w 0xf242f181588083 0xcf43b580770b56 0x1b9c00086ef09e6 0x132c23884c480a3)) (q (w 0x103c27f83ef066a 0x188432a83c90dd6 0x15343b584a90386 0x1db436285f7067a) (w 0x1bb439385550902 0x1b9c3a380511152 0x104c18988c10de2 0x1b9436a86730002))))))) (q (q (q (q (q (q (w 0x146013801b0132 0xc1c0a480dd005d 0xf2408283ef05b6 0x419e876b0c42) (w 0xd437286d502b6 0x7c016800900ae 0x1d1c02889ed0ce6 0x6c04c86e70e4e)) (q (w 0x8ec360402f804e 0x11d406d8119014a 0xbc0a281490832 0x1b9c3a383a505b6) (w 0x4cc36a802102b6 0x7c016800900ae 0x26402889ed0ce6 0x2eec1e9402f8d8a))) (q (q (w 0x56c00080f707e6 0x15601680990ce6 0xbe02a802f0dd9 0x1efc28984751419) (w 0x204021406d848a 0x102c0c1407d8282 0xbc036807d01b6 0x15c36a802102b6)) (q (w 0x19cc00f802d0012 0x9c028809913da 0x1b02010c0550d8a 0x8402240278486) (w 0x36c173813e8043 0x3dc1e983f2805b 0x77c09f80dd13f6 0xbac32180090252)))) (q (q (q (w 0x56c000818100be 0x19cc1a58021003e 0x247c4fd402f93da 0x1160ad8021005a) (w 0x1592028c247086d 0x156c22684cb0ade 0x108c293844f0dd6 0xd2c01580510dda)) (q (w 0x19cc4f6802f0306 0xc0c2a1802102b6 0x37402e40518de2 0xbbc1a585750a86) (w 0x56c08740558ce6 0x1764f6834b0056 0x17e34084190dcd 0xc1402f881d0ddd))) (q (q (w 0x14402a805d01ba 0x11416d82ef0de2 0xb40c1800713da 0x841a586730252) (w 0x1ba2022c02f02b6 0x1b14396818f0626 0xd2c0ad8001123e 0x19ec378405193da)) (q (w 0xc141b2814505de 0x43c37680dd00a2 0x2841198247071a 0x12c3e286c10dd6) (w 0x1140e181e303d2 0x4a401681830056 0x19cc1a5802102b6 0x1762022c02f13da))))) (q (q (q (q (w 0x49c01681830056 0x7c0ad80450012 0x27b4339834b0042 0x99c06b402d805e) (w 0x186c01583050306 0x1a2409380f101a6 0xb402b80610012 0xd2c33989ed005e)) (q (w 0x7e010801f02b6 0xa600f80ff0051 0x7a015c2a5003d 0x233c375402d811e) (w 0xebc37281150436 0x1bc40108001005a 0x1a9c01580590d66 0x57a010c01f0052))) (q (q (w 0x56c00f8021002e 0x7e00083f6802f 0x435b88f30ed5 0x1d843b9805a8043) (w 0x25f2014c54d0c4a 0x46c35b402b80ee 0x3c008864c805b 0xf401f877a801f)) (q (w 0x1160ec86c0805f 0x1b02025c19f0d81 0xbc0aa4051896a 0x15e1f686c080ab) (w 0x27202ec0e11381 0x164c385405f847a 0xe6c34e40618dea 0x1a4c0a5813880db)))) (q (q (q (w 0x61419e86130dda 0x176c3608833043e 0x2d8c372407d8eca 0x17602e86b680ff) (w 0x1b343bf833b0299 0x20619e85ab009e 0x136a047c0011235 0x159c191835907f6)) (q (w 0x24e31686230f6a 0x1762b0805d0d81 0xa601483ff028d 0x1241e983e50085) (w 0x40b483f30626 0x12600085868087 0x266216816d0535 0x10a04ec0670ebd))) (q (q (w 0x16418981c50856 0xa416d86a70dce 0x38436283a5125e 0x1d8402e86b50e82) (w 0x1b543a386e50eca 0x1bbc00b801b0002 0x1d0430982588053 0xe540008765067a)) (q (w 0xd7448883568087 0x684574800880bb 0x48c01586b68143 0x3ac07485a08057) (w 0x5bc349402b8056 0x44c53788850d4e 0x5ac14d834e814b 0x1b02055c00102b6)))))) (q (q (q (q (q (w 0x3ec05140d38e92 0x12bc0dc864881af 0x1d843af800d0ef6 0x36e257887906ba) (w 0x255206bc00101ad 0x407d83f310da 0x3be2ab884881bb 0x1372078c00103dd)) (q (w 0x164c519884f07f6 0x6e454040f38726 0x1f0c1c58035066a 0x4033836f0426) (w 0x153433b8092806b 0xd4426784fe8127 0x3de000842881eb 0x155c2708b650afd))) (q (q (w 0x1cf207dc2f3066a 0x70c07d82db0e8e 0x188436a84610fbe 0x18d207dc029067a) (w 0xe207ec6d50e8e 0x1adc33f80b104ae 0x1adc47985228073 0x1b5425882b30562)) (q (w 0x93c30587c10dd2 0x193a07fc0010dd6 0xd44191898307f6 0x36a081c6510b96) (w 0x16042928361080a 0x132c0ff81030826 0x13ec36a82db01fe 0x190419e86210de2)))) (q (q (q (w 0x3fe375824f05ae 0x1adc05180e10e91 0x29243608747074a 0x93c16b86410daa) (w 0x1922082c0010dd6 0x19fc0aa800d04be 0xd4c3a386b70e7a 0x3fc08280fd0206)) (q (w 0x16ac27d86ef0daa 0x19043b285ad067a 0x1bac014824f05ae 0x1b9207ec6f101f6) (w 0x554033845b065a 0x12bc25883350566 0x190419e85ab0dd2 0x4375824f05ae))) (q (q (w 0x12b422d81bc81ff 0x55403380db066a 0x13ec36a80ff0e8e 0x190419e86210b56) (w 0x1bac014824f05ae 0x3f437386f101f6 0x26a402340db8002 0x1b040e180670916)) (q (w 0x175c39e81550072 0x3ec37580db0e8e 0x1bbc36a833d0b56 0xe637880290dd2) (w 0x276000809d0711 0x1fac27f835d0c05 0x5404e838d0c7a 0x120c29b846b060e))))) (q (q (q (q (w 0x195437486ef0dda 0x1b9c30586710a9a 0x146c15440db8dca 0x130c19a81c30e8e) (w 0xcf431086d50982 0x1e9c5c3815481f7 0xe3404e83070e8e 0x3ec265885f09fe)) (q (w 0x1b9c07986e501b6 0x1bb424186d508c2 0x195431286e90dde 0x19c419e85ab0a9a) (w 0x129c01480390c16 0x80206dc6f10aae 0xdcc2e7869302da 0xc1c04e86e5072e))) (q (q (w 0x36c01c86ed0daa 0x19c5c2409d871a 0x8cc19e85ab02aa 0x2743d38747030a) (w 0x1bb4241885f09fe 0x153432a86e90dde 0xa401c860b0ce2 0xd544478340813b)) (q (w 0x21e418e83cb0076 0x15fc20987750ed6 0x132c19e86210de2 0x1cf40e184c281f7) (w 0x55400680fb05b6 0x27426587470d6e 0x1184253855701b6 0xcf42d586f10daa)))) (q (q (q (w 0x35c362400d8052 0x27e4427805b0d82 0x16e2a686250dca 0x99454083ff13ed) (w 0x21e40e681d10b2a 0x153431280c70372 0xe2a04ec33d0c42 0xdbc04e80d7866a)) (q (w 0x1bac07a86d500b6 0x153432a82d70c82 0x93c2358015060e 0x182c33886e90906) (w 0x31a02dc00100ce 0x276000806701ae 0x19c4376805b0a6d 0x1d1c0aa86b70c16))) (q (q (w 0x16e19e85ab049e 0xf6406e83cd0101 0xc2452086c100b2 0x1b944fc86b50fba) (w 0xb5c32080f50c42 0x11ac00a854d0caa 0x182c33886e90906 0x38419e85ab02aa)) (q (w 0x93c37587470d6e 0x70c0e68626802b 0x19c1838015013a 0xcf42d5874702aa) (w 0x19c4241846b030a 0x1b54374824f0c16 0x14dc02d86e70dd6 0x182c338800d049e)))))))) (q (q (q (q (q (q (w 0x1bbc37880390dda 0xc1c05f400d8052 0x168c0d786c508da 0x2c2458886a702f6) (w 0x15242a383ff0806 0x108420f82df0cea 0x1b542c4856505ba 0x153433b866d0a4e)) (q (w 0x24a00ac60b0ce2 0x129c377800d0a4e 0x1ec44c0403989f6 0x1acc15286b5075a) (w 0x153433b86d50c96 0x3843b285ad0c42 0x1d1c000833d0d6e 0xe600680390dce))) (q (q (w 0x1b0459185610dc9 0x28c078800b12ee 0x1dfc2ff85a30d8a 0x135c1fd83ff09b2) (w 0x120c32a86d5002a 0x1c8c2a6866d142a 0x149c01486e90dda 0x5600086ef001a)) (q (w 0x43427a824b0d69 0x192c359875b0212 0x18842a686770daa 0xcf437387650b5a) (w 0x1a9c00086b701c2 0x543a386b70202 0xe43768723142a 0x1bbc00685270dd2)))) (q (q (q (w 0x56014854d0cda 0x54000855f1535 0x1e4c182400d801a 0x116a00ac0010e7e) (w 0xeb43f680010ca6 0x106401040398002 0x16612183b48043 0x437389770191)) (q (w 0x206127853680b7 0x2ce2006c0170019 0x2ec289409380ee 0x2fe000816a813b) (w 0x1f2a06bc59f0be1 0x38c059827b090e 0x19c415c85230a3e 0x1d942d6860b0f82))) (q (q (w 0x8438740db81c2 0x7dc0e880da81bb 0x1d3412d85f708ba 0x1ea06dc6b701d6) (w 0x16cc5888a33093e 0x109203dc59b0b42 0x443d340e387f6 0x19c407581930246)) (q (w 0x2ad42a840118c16 0x1b61ff806c81e3 0x41d880850ff9 0x3a445f830c810b) (w 0x9543e640fb81d6 0x48c14a807504ba 0x1de207ec60b0b4e 0x1ccc01e81f50b3e))))) (q (q (q (q (w 0x3a407581510a16 0x55401f89f2807b 0x102415e403f80e6 0x1d942d6825703da) (w 0x66c2e688ba80e7 0x40631686d281ff 0xe0a081c00107dd 0x41c441058002)) (q (w 0x42e00083f2820f 0x218a086c0011115 0x4462410f8002 0x4660008780822f) (w 0x2192090c00111e1 0x43f441258002 0x4a60008980824f 0x26d2099c001119d))) (q (q (w 0x452f41358002 0x4f60008ada8273 0x262a09fc0010e41 0x405141418002) (w 0x30e00080c28147 0x3220a1c00112a9 0x44e840c98002 0x51e00087c2828b)) (q (w 0x1eca0a4c001148d 0x41c2414b8002 0x53e00083a8829b 0x116a0acc0010fe5) (w 0x412c415d8002 0x596000894c82c7 0x8820b4c0010f51 0xf2408740018002)))) (q (q (q (w 0x5b605f86b282d7 0x1b020b9c1e70d81 0x224360417d83ca 0x6060d186c08113) (w 0x1b020cbc2130491 0x684360419b83c6 0x68611386c0833f 0x1b02043c0870d81)) (q (w 0x66436041a38446 0x6ae11f86c08333 0x1b020d7c7e50d81 0x264436041bb8fce) (w 0x7064df86c0837b 0x1b020e2c99f0d81 0x266436041cd913e 0x75651586c083a3))) (q (q (w 0x1b020ecca1b0d81 0x1e9436041dd930e 0x78e57386c083bf 0x1b020f2c9330d81) (w 0x1e0c36041418282 0x7a624b86c083cf 0x1b020f6c3190d81 0x1cac36041ef8546)) (q (w 0x7f61ad86c083e3 0x1b02100c9890d81 0x3b4360420392f2 0x81630786c081db) (w 0x1b0200ec01d0d81 0x181c360420b8c1a 0x88656b86c0841b 0x1b02111c6790d81)))))) (q (q (q (q (q (w 0x2cb436042278f5e 0x4b609686c08453 0x1b02116c37d0d81 0x16bc360422f89f2) (w 0x8e64fe86c08463 0x1b0202fc05f0d81 0x6dc36040e581ca 0x8ee1de86c0836f)) (q (w 0x1b0203ec21300f9 0x26b43604085810a 0xd601a86c08427 0x1b02050c0a10d81) (w 0x1574024405980b2 0x408e88ee847b 0x254c4a0400182b6 0x58e1cb8162823b))) (q (q (w 0xf2423688fb06d9 0x38400f810b060e 0x19c43b285e7052a 0xf24041423f8c16) (w 0x179c3e980e10216 0x20e12d800d0eca 0x96c3b0828b047d 0x1b5404186e9001a)) (q (w 0x1bc4393862c8107 0x5c04142418dce 0xa940b186928107 0x23bc565833882c7) (w 0xf8c49142438b9e 0x2aa123c2c10aa2 0x144a055c15b084e 0x138c1d183430282)))) (q (q (q (w 0x21601380848283 0x20a124c65f02e1 0x1dd4444424b8052 0x95e0478240849b) (w 0x20a12cc0e10215 0x5c12b82658036 0x95e12580831152 0x1d943a0803f0055)) (q (w 0xe9a136c33d0c26 0x58c35940ab8156 0x1d042d686130cd6 0x1b9412d8765067a) (w 0x23c36a86f10dda 0x20a12bc26504ae 0x5c12b824b1152 0x1d1c06d86ea8107))) (q (q (w 0x1b5404186e90dda 0x3cc38440db802e 0x1c0438887130dee 0x3ce2a686550c4a) (w 0x1baa10ec21d0e15 0x1bc437686e50456 0xa406d424b8dd2 0x5dc13685fe8053)) (q (w 0x112c51983dd00ba 0x1b9c00d86e50e4e 0x184c2a686550c4a 0x1aca02ec6ed067a) (w 0x1dd44778163014a 0x184c3b2874111a2 0x17400d86e5067a 0x36c23180290dda))))) (q (q (w 0x5c04186eb0daa 0x176183801e8053 0xfc01583251621 0x1b94425844b1466) (w 0x195431286e70036 0x184c3b287410a9a 0x1b92015c6ed067a 0x1acc015801b02c6)) (q (w 0x1bb437584cd0cd6 0x1d0401480db0de2 0xcf430987650b5a 0x5c04186d504b6) (w 0x53 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980385825),(2,1171591),(6,2031802),(7,58830784421895),(8,4464621029224144437255),(10,954876934147416206),(11,33),(12,1139543212648317134),(13,1892559),(14,8486322025807008301102),(15,1622166),(16,68725986557978),(17,1121499123834781831),(19,132503030603822),(20,16107651127),(22,2147663891),(23,58830448975883),(25,1121499123834839191),(26,579418507601840862077682573318),(27,136901748514982),(28,623996742093032377857737351310),(30,32040334510305875408936983),(31,100955857984391787460165643),(32,1085460978416574510),(33,53331615809553),(34,102815948431406),(35,58830852251686),(36,250),(37,8892172917275247042606),(38,15503646766),(39,157235464634379),(40,1058448727105191982),(41,15033630799),(42,10552019549200209526795),(43,1121528812326428718),(44,1085497266461089838),(45,1117019166459158711),(46,1228871),(47,8892366574258851520558),(48,72544035606949261717733408),(49,139104932995279),(54,544997683828957216),(55,58829241442374),(57,3947941034185047007274),(61,479138344104267963209567688571807458213894),(62,1080943080708104206),(63,1288142747085430816),(64,13208949749344904355910),(65,15772106807),(66,1085481321864765486),(67,113809051181102),(68,113809051148334),(69,16846184635),(70,113259563843727),(71,2072811),(73,1288072927828508679),(75,139104395567159),(76,1139534414675681425),(77,6775032938642011780032444294758427),(78,1130536011581227179),(79,113809185431598),(80,8523233532199079821358),(81,1035928528602734689),(83,563012083009577002),(84,14094483606),(85,15101190177),(86,297139463225581012236298698758),(91,28110587807869520008265734),(93,16846266539),(94,9298280512273448853676),(95,123708950945945),(96,954879129748160648),(97,9150666050926625734753),(99,126451018448938),(100,1117019163707097185),(103,7748434236364347834515),(104,792727004046802990),(105,100615381377070),(107,174273801043974),(110,9298194897145512067098),(111,13208350699117684908079),(113,59485407240459688791779573989647155272),(114,71032878246906565814698030),(118,1062978719843835950),(119,1139539913509298381),(120,138555176935604),(121,5030631863655118206320157563633696),(122,111234531356220838533414989),(123,132506251927705),(125,2878016373708214689802),(126,264935792871278699685022531606),(127,55497439294416916319307800022079848520),(128,9297978721613478543392),(129,1720518),(130,114363102478534),(131,114363102445710),(133,1720470),(134,14295441555),(135,126457931743432),(139,1736902),(140,2072763),(142,139104932716748),(144,1712329),(145,2147663886),(146,15906644173),(147,1053956675907190982),(148,123709018407069),(150,1040455770146414638),(151,123709286916303),(152,113652235457531251960594505),(153,1925307),(154,13288923274),(155,43985767284783),(156,128108541395150),(157,37480648475195075696345126),(158,138554908246151),(159,1058459725644046478),(160,8892389115898166353966),(161,1035941174060400774),(162,1080992019109970070),(163,1053956125546889354),(164,1035944476689416392),(165,14295687315),(166,126457931768014),(167,74962293200720958181728424),(172,1053956125547126926),(174,1085491219147604110),(175,10470162465),(176,6510043165),(178,8855450581309045489808),(179,563008783803605009),(180,16174415905),(181,126457663258707),(182,123708950913052),(185,129204093018158),(186,138555110105293),(188,138548935073852),(189,222104838832168),(190,129205167022126),(192,127004801294382),(196,31131758528153741401669642),(197,13208413748962376736809),(198,1135043461647253564),(202,100616656707630),(203,797231703320035375),(204,127004935774254),(205,102815813951534),(206,1040455771018895529),(207,127005875298350),(208,94019452526638),(209,97318255845422),(210,1630361895893065770),(211,114363102093451),(213,97318121644078),(215,103915459821614),(216,891425031574052344718489616454),(218,1612345298024603689),(219,8670897558982407381038),(220,4966318099),(221,93469830922286),(222,8486322022506594091054),(223,842268247806033966),(224,9224214310050988122158),(226,1040428282355720238),(229,563012083009683516),(230,792727003308638254),(232,8670987641421523140654),(233,17531121683048928624328710),(234,9224457533572756381742),(236,100617260425262),(237,1504311684130005039),(238,1085460978416599086),(239,1040432130646196270),(241,9224218816400669696046),(242,74962256293718160435380270),(243,1085468126920122414),(244,1121523315976249390),(245,1666430274995052571),(246,127008760717358),(247,824256599484874798),(248,8892389088407757897774),(253,508963386433069073),(254,8597218666330316947502),(256,1058449279075696686),(257,1058448728715903022),(258,9224430507025914486830),(260,136904701436071),(261,1085494515199189038),(262,1058448728581586990),(264,1058448728984494237),(265,102266863689774),(269,563008782595235866),(270,1080992568865325155),(272,127005875388462),(273,72844680538322124657705006),(274,8892371099300633428145),(275,842269897073451054),(276,132503232192558),(277,13356005721448725143631),(278,8486434621845811585070),(279,9298240006267967332398),(280,1085496714423746606),(284,842267148361449518),(285,9187564043223428407342),(286,16913350842),(287,1121452935755481126),(288,1135039062526771232),(289,9298280541413661483168),(291,76171514195260714870440086),(292,75264524615085617128341648),(293,13356577748428913426638),(294,139103322112200),(295,15705358435),(300,1720343),(304,17531416866987303042629638),(311,139104932995150),(314,123708950945937),(324,10133700622),(326,1288061931168702478),(328,30790016974870),(335,1630431723405295658),(338,15100780689),(349,1035951623313670344),(351,927841588460568591),(352,15101214870),(355,1139544860908806301),(362,940910601039015841510602686524),(363,416),(380,128658296438834),(392,1139534415615615175),(406,128650109009999),(412,9298280541413661450440),(414,428),(423,10201727009),(431,1139513522277163178),(433,13208413754460539248678),(435,123709823811791),(436,76473782584190414391574709),(437,13208922725544895512623),(445,1504258905692782599),(462,12987070839973862440977),(463,128655343083563),(464,16980385979),(473,108208048171828164363640935),(475,1085497268072366281),(477,7342497225311909192203862630547462),(483,113252852039702),(486,10200997911),(493,112443752373287389384572978),(512,1130540408151400601),(530,886396504000112935318688727112),(533,123709890822301),(547,136351656902713),(582,1139547610023600335),(586,9187564045425673248975),(589,563008783870738511),(591,12987016787981905428497),(594,9150666051479267508390),(600,59380809392170),(627,481917599077490714),(631,9187564032779745624237),(639,1657386792527921232),(640,1585335794821431328),(641,1657386792527724592),(643,96768433111086),(645,463901001343385614),(647,9261351021170822717648),(656,116010692018355),(667,13208949747138566045766),(678,413),(679,238053864243226),(688,43433863675930),(689,68727262249052),(690,1711436585663037500),(693,79724190720046),(702,8634112167667311427626),(705,424),(711,544997684231667760),(713,508960090113040416),(714,213856219643910),(719,222652312666118),(720,224851335921670),(723,3449143),(724,1053968768856514614),(725,3514655),(726,3547451),(728,16711835794),(732,1121528813467541680),(734,132503030833198),(737,2147721230),(740,220455571390504),(743,15101198496),(744,17531343052985563827470346),(747,481918149437284378),(749,3547439),(755,3547447),(759,13208332681418425950255),(761,1139547607406141606),(768,1117021358502240355),(772,32039412254177976394006534),(773,420),(777,3514703),(785,68725987016736),(787,93469629595694),(788,13356005721448725102671),(790,68725986951200),(791,1117024664487215311),(795,3481959),(796,132503030800430),(799,1010267275345448851108805279782),(800,3416427),(802,3481963),(805,14021083914122044071965),(806,58830784872486),(808,53332488618016),(811,623996742093032377856596476104),(813,13577312604388663763017),(816,1130529964535955656),(817,128658296061990),(824,3449191),(832,68727597662268),(833,43435675926542),(834,1035941176207073322),(837,9298240005716868702286),(842,1085462629361762350),(846,53332220182560),(858,113262181089312),(859,2147696662),(867,66497856869814173953056908),(913,544999334170386520),(915,131955220553809),(918,26391433527334),(919,9335178537559492665549),(921,463901001410535438),(928,3547423),(930,11142297321521979711530),(931,1523739),(936,12282380311),(937,1053968771675086944),(938,824256599149478032),(939,1288082823433101326),(940,131953543487632),(942,1612416773058781282),(943,3959685134),(946,432),(947,132506252337312),(951,3099395317540793450536),(952,139103322103968),(955,3481903),(957,58830449360938),(964,16779059407),(965,13577920662914648899632),(966,3416411),(967,9298244509318174343337),(970,13208332673172088709158),(973,108203325476540737525309487),(979,13208413754460270542886),(982,123155772080155),(986,68727597793377),(987,134702658117778),(990,138553498763357),(992,3449203),(997,1918659564040838266886),(998,32340684347767820887670790),(1001,1396148323836420118),(1004,1126029114626760843),(1005,1126029114626662539),(1019,132506252443855),(1024,13577366650333239574576),(1028,9150670557827942711496),(1029,12550856851),(1032,121510196502728),(1034,76171182131347189529133243),(1035,14228807835),(1046,68725986967626),(1049,131951059410991),(1050,13356005721448725102666),(1051,1121528813870252208),(1052,9298244509318241820880),(1055,127007485812883),(1062,1085494518957400233),(1071,13577348635934797389872),(1076,16711852243),(1077,13208413754460270772294),(1082,96768432914478),(1085,4462635249165255837419295248351370),(1090,1288072926284955665),(1092,15101296848),(1101,2048225),(1107,2039925),(1108,16712081639),(1109,16980582613),(1114,1121528812594897041),(1132,130304208887976),(1133,9298276032309361516649),(1135,9224214310052061986962),(1140,1288131758478589974),(1143,15101296800),(1150,16712081609),(1161,842273747645841542),(1163,127008760782983),(1169,9298280541413661376712),(1170,16980582581),(1183,16711852213),(1185,127005875372078),(1193,1695945),(1197,102814874558598),(1200,9298244509318241714379),(1211,13893034119),(1213,1116992771535577142),(1218,1126002723327918234),(1232,1126003273486385299),(1241,134702389682331),(1249,127008761307302),(1251,12282405011),(1258,1121528813870399654),(1263,139103993340111),(1270,15033565217),(1272,131951865233435),(1276,13824811023),(1277,56826413423925238221193362),(1283,9298244509318241452204),(1290,13872496542763753201720),(1295,56826413423925238221193367),(1302,9298280541413661106343),(1303,10470252679),(1305,12987016787981905813536),(1306,9187564043226247192749),(1308,9187564045425672847533),(1314,1035951623447888072),(1319,114363102478478),(1325,1135035757279961163),(1329,16443400338),(1331,932356183070220359),(1337,8855364996965891448886),(1339,927841582420713487),(1341,14832787611),(1342,13892763783),(1344,23575750664013640577925126),(1352,13356577678601401155626),(1359,16912425077),(1363,85772310077578),(1369,842273747646120104),(1378,1139544861982556347),(1384,846779546565165203),(1386,12282380435),(1390,1139513522210095258),(1397,1008919573410086987),(1408,222654258888719),(1415,76171551088751611135475757),(1416,1837537373954220104),(1423,213858702778378),(1427,563012083009773610),(1434,1396207697397170198),(1437,891425031574052344718489354278),(1446,1085495068646301872),(1452,936862535235256395),(1462,138544975380512),(1465,103916399558813),(1473,96768164479022),(1489,1121528812259319953),(1507,1135035756072149085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2498006 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x93c29183c90215 0x96c30587c10106 0x1d942f387d301c2 0x7fc15b402b8daa) (w 0x19942e481c90962 0x93c13c83db036a 0x16b437582f90dd2 0x182c3e086710eca)) (q (w 0x20c36a825b0056 0x22a400685450abe 0xbe2014c00d0052 0x152015c6ef153e) (w 0x1563b2874100d2 0x72034c5bd09dd 0x173a00ec057013a 0xa411e409d877e))) (q (q (w 0x20e36280298106 0x29637887470041 0x36e4a984a10aa9 0x58e041800d0426) (w 0x1bac378824f1069 0x1b9a0e4c6ed02ef 0x17cc00640a5814a 0x7fe0b18083033e)) (q (w 0x5ce0ef81730141 0x25dc0b980870141 0x7fc11e81630106 0x254c246824c8143) (w 0x23f449f830482c7 0x84c0a081f102e7 0xc120efc0830142 0x240f8c8fd0296)))) (q (q (q (w 0x5044bb81df010e 0x50604180a1001a 0x157400680630141 0x28e20a0c1410092) (w 0x27540c184630b7a 0x284006823b0426 0x2860418141033e 0x4720a0c15b0ee1)) (q (w 0x118400680a501de 0x340b181df8036 0x1a4c13a86b283ff 0x16b4035878d0c96) (w 0x1d943af82d70cee 0x1b5405086f10a9a 0x77e0ef81ff0477 0x1d406b41ff802e))) (q (q (w 0xcfc268825f05ca 0x139c03981610ebe 0x1d1c3bd84b10bae 0x1bac1cf86e7049e) (w 0x7fc36a86ed0dd2 0x6c052855f0142 0x35e006816300e7 0x5c06b823b00e5)) (q (w 0x294006806300e7 0x5864b08a4e81af 0x57204ac095032d 0x1d1c19a815500ce) (w 0x284375839f018e 0x1cc06b833d0b56 0x254477416383be 0x20e4231819d02ba))))) (q (q (q (q (w 0x125441b806312c2 0x20c0b1848f146a 0x35c1d6800d0142 0x293a039c01700e6) (w 0xc1c0834095868a 0x29604780a48143 0xf1c09b80e100b9 0x1eda02ec0730dca)) (q (w 0x3842a8829d0766 0x19c400687470d6e 0x1bac02686e90c16 0x20c373872700ba) (w 0x155202ec073014a 0x340418213028a 0x59409c8554814b 0x1cc02e88e9054a))) (q (q (w 0x1d0405280e101f2 0x29600680830eca 0x1b544fc828d0d65 0x1fc36a40d780e6) (w 0x1fe19e85ab00e6 0x13404140a5814a 0xa9403e404d814a 0x17437289f901ae)) (q (w 0x1cc026833d0b56 0x1004024404d802e 0xa82014c0290d8a 0xa4006405d8512) (w 0xa603986e500a6 0x1f603982a50d69 0x9c1df85b90575 0x1acc08988850d26)))) (q (q (q (w 0x1b54014804d00fa 0x1cc3b287410dca 0x132014c07f001a 0x5c00680291152) (w 0x1bba014c2af001b 0x1a72026c6ed10be 0x3d4082838d01c6 0x1b42418335060e)) (q (w 0x1ba412780c70a6e 0x1bac37786ed0dce 0x191431b854d0caa 0x1c6a039c36f0b06) (w 0x1f638b870d164e 0x3203fc2630019 0xba4006408384ce 0x31e173800c814b))) (q (q (w 0x3206bc55b0019 0x5f400640e383c2 0x3e6165800c81eb 0x32082c2cd0019) (w 0xb4c006411385a2 0x4e62ac800c826f 0x320a2c2d90019 0xa40eb415d859e)) (q (w 0x5f6162800c82c7 0x32022c0450019 0xb2400641978336 0x75e134800c8337) (w 0x320efc2c30019 0xbac00641e185da 0x46608c800c83ff 0x32099c1330019)))))) (q (q (q (q (q (w 0x205400642139342 0x7060e0800c8477 0x320e9c02903a5 0x27ec006423d943e) (w 0x7460e8800c849b 0x3212bcab30019 0xa42e8425b958a 0x98e56e800c84bf)) (q (w 0x32132cad10019 0x6fc00641e383c6 0x99e4ad800c837f 0x32134c80b0019) (w 0x80c00642018402 0x9b65b9800c8407 0x32076c0ed0019 0x83400640bd817a))) (q (q (w 0xde01b800c841b 0x32019c0330019 0x237c00642238446 0x9de1af800c84eb) (w 0x32113c2270019 0xb1c00642798742 0x8b6116800c84fb 0x32130c02904c1)) (q (w 0x12c006422f845e 0xa0e4c2800c8097 0x3211cc2390019 0x244c006405f80be) (w 0x8e011800c850b 0x32045c08b0019 0x14400640e581ca 0x846108800c80a3)))) (q (q (q (w 0xeea006c1b70019 0xa401e41b78052 0x7d439385028053 0xf62a6865509a2) (w 0x2c405985a90a45 0xf40e940b181d2 0x2ce2a78764807b 0xda074c195006d)) (q (w 0x25ec28e4195945a 0x1c320fac5a90da6 0x9409a428b8c02 0x1b4a002c0051706) (w 0x92a146c6cb164e 0x1ed214bc5830c8a 0x1cc0e486f1095a 0x160c37586ef0c8a))) (q (q (w 0x1b9c00b8461045e 0x1184117829680e7 0x293a039c11900e6 0x29cc0804299813e) (w 0xa6e08280488203 0xa8638581a50df1 0xa8e06b87d903a1 0x70615181c103a1)) (q (w 0xe4c2c9809b1465 0x153431287650e82 0x205a04dc33d0c26 0x248a154c10b1156) (w 0x4363568009021a 0x2c9c0e581f703a5 0x42c1e4882d0c12 0x43431684190732))))) (q (q (q (q (w 0x1d5c07080eb14fa 0x1d943a0836f0246 0x127a0e5c11f0236 0x3c3bd8a81080e) (w 0x1534312871508ba 0x20b43ca8294855b 0x293c03d83350326 0xab4316838d0736)) (q (w 0xc1c18b81bd0386 0x72c0338151028e 0x1d942f3822d06de 0x160c31b854d0c4a) (w 0x46c4a98461045e 0x229c2b1407b823e 0x1c2438784cd0832 0xe3414c868e82a3))) (q (q (w 0x20d4316839d066a 0x1ec36685a90da6 0x19142a6862502a2 0x1ee230822f0b06) (w 0x3ec0a8c63b0361 0xc1c0a84193963e 0x19c00781470b2a 0x188c19181930246)) (q (w 0x87438c87110c5a 0x47c03d870b0d9e 0x8b41b785450236 0x118411785830c6e) (w 0x29f4073810c80f7 0x54c01080e10da6 0x1d04116895300f6 0x1ce08c80730eca)))) (q (q (q (w 0x24c03dc1b9036d 0x1bf452d845d007e 0x8bc38c870f0e2a 0x184c3b2874108c2) (w 0x39e2c18645067a 0x1c42086c68b0af9 0x54608683930542 0x14b412f84870849)) (q (w 0x158c22e81f704f6 0x1bd434586f705aa 0x1184117809b0732 0x160c31b854d0cee) (w 0x54e08f84190c5a 0x1be43888093036d 0x46c08f8153043a 0x1d04230822f0042))) (q (q (w 0x5442c186450eca 0x39c280862d0646 0x160c08086250c8a 0x1cc230822f0a9a) (w 0x1ce37380170232 0x39e06b84610381 0xfec26a84d30edd 0x12c40c5825507fe)) (q (w 0x93c01586f116da 0x160c31b86e90dd6 0x15426a825e8203 0x4040c582550f6a) (w 0x93c01586f10d26 0x160c31b86e90dd6 0x281a080c6ef010a 0x1ca08dc05f03fa))))))) (q (q (q (q (q (q (w 0x1b1409981190202 0x51c3ae81608203 0x64c1c6812300ce 0x2db402a862d0646) (w 0x1bac12786f10d26 0x18dc1b784fb0dd2 0x1514042822d0b06 0x1cc09981190202)) (q (w 0x2144f686e70d8a 0x7e40e9405580e6 0x69402780930372 0x1bac127833b065a) (w 0x1d0436286e50dd2 0x1542c186450eca 0xf3c0db40558266 0x1bac02780930936))) (q (q (w 0x1d0437886e5049e 0x1ce2c186450eca 0x1c5452d845d00f5 0x13c2c186450e1e) (w 0x1b12049c7650e82 0x5c02a407380e6 0xa1456a800880ab 0x35c02a8977040a)) (q (w 0x1f6c028410188c2 0x118408081d10546 0x16c02a410181ae 0xfc0dc803c80b7) (w 0x1d04372833b034a 0x191419e86130eca 0x30c00586ed0b06 0x28cc1c980fe807b)))) (q (q (q (w 0xf437a80610676 0xcf4309862500da 0x1ea01ec54d0dda 0x1bec145833b007e) (w 0x184c3b28741007a 0x1bb42c18645067a 0x3cc005c0c30016 0x2f1c519403d8abe)) (q (w 0xf4005803f8dee 0x5c376854d0c4a 0x1431c82568017 0xe025800303b2) (w 0x15400586ef0146 0x1a0a002c05b0202 0x13c0db80770616 0x2bac37980170372))) (q (q (w 0x1437f87010ea6 0x1d942c187410c8a 0x1baa002c10100b6 0x3c01a400b8266) (w 0x3843268123060e 0x95c01b829d030a 0x3a4048809f037e 0x1bc41ce8692806b)) (q (w 0x46401a854d0c4a 0x1ba400581330dda 0x16405d88748017 0x60a01ac027013e) (w 0x3a44e3814b00d2 0x5cc1d18094807b 0x21c07486950306 0x5843ae81068097))))) (q (q (q (q (w 0x8e4025800880b3 0x25dc1d181f100b7 0x16622e805880c3 0x25dc030803d00b5) (w 0x15400280170016 0x384154400b8dce 0x8c11c405b8d6e 0x4440a24023808a)) (q (w 0xce07080330d6e 0x8c01980d30285 0x7840f140238272 0x249401181390306) (w 0x196c0a9402381d2 0x1bf4345810d0042 0x24a010c54d0caa 0xe4c314806f0616))) (q (q (w 0x160c322845d0042 0x862a68625007e 0x8437a809b01b9 0x4cc00586ed0046) (w 0x43a010c055000a 0x18b41c6803d0b62 0x8e08c88fd0dfa 0xe34113803d0011)) (q (w 0x2f1c34d8651004e 0xdec0db40278232 0x20b2019c33b08ba 0x6e4019870f02d6) (w 0x10c02780270676 0x184c3b287410046 0x4cc2c18645067a 0x84001811911fa)))) (q (q (q (w 0xe0058055000a 0x184c322804f0065 0xcf40dc85830b56 0x1bfc3808aeb0de6) (w 0x4cc00580170006 0x8a40fe8b4c8007 0x39c14189df045e 0x1623080d701ea)) (q (w 0x1cbc3fb8311024d 0x1e22005c139075a 0x293a010c0030272 0xf4409783671022) (w 0x56418380808047 0x1bac03e85830c6e 0x5b41e640278386 0x9c03381570b86))) (q (q (w 0xcf42d586eb051a 0x4640e180030dda 0x226a013c003000a 0xe40d185130176) (w 0xc0028027075a 0x70c14f40278232 0x1401385830c8a 0x94c01540278006)) (q (w 0x63416d815d0057 0xc002802704f2 0x53c41c87f6807b 0x46c31c8073075a) (w 0x14013803d0232 0x9e14d80058006 0xf60448317020d 0x94201fc0cb14c5)))))) (q (q (q (q (q (w 0x6ec1068a2f0132 0x94313404381ca 0x9611681bd028e 0x1408881330166) (w 0x9e40014055804e 0x154073829680c3 0x3dc517406980c2 0xafc31c83cd0352)) (q (w 0x19c0ee862710ea 0x44400186b702aa 0x154034833d0b56 0x9f2002c005004e) (w 0x44c09589b3085a 0x2c9c37840278426 0x70c37586ed0dd2 0x4cc0a0815b0ece))) (q (q (w 0xd3a02ac003000a 0x9404f815f017e 0x4cc001800500aa 0x56c04e816880ab) (w 0x4cc08c829680d3 0xc002806900aa 0xafc59a80d0800b 0x1d942f3812300ce)) (q (w 0xdfc2bb888880ab 0x146028820100db 0x144021806d004d 0x39c117834909d2) (w 0x35c07a84c901da 0x5c2013c4610006 0x8e406783af10f6 0x4f418183e31112)))) (q (q (q (w 0x248c19c853907d2 0x5f44a982430aa2 0x1e2411680450336 0x10e00180050042) (w 0x48c4a980e1048d 0x84021802500ce 0x8601380050006 0x21a409081490299)) (q (w 0xca408b4043829a 0x10c15d83010aaa 0x184320824a8087 0x8601382d70042) (w 0x84002811100b5 0x941c0810280a3 0xce4082803f1112 0x10c4a987890aa2))) (q (q (w 0xc013802100a2 0x8c0674021800a 0x60c11c819b01aa 0xf8406040238346) (w 0x9403382890216 0x8e09980030046 0x8c53d8aa70581 0x9240948031003a)) (q (w 0x22242e7803d1136 0x214116805f12a6 0x1400183ad00ae 0x21a4330401d8042) (w 0x8447e889b148a 0x1600e8003000a 0x92a00ec0030156 0x1a42c186450002))))) (q (q (q (q (w 0xc002801d01ce 0x1acc10d86f08003 0x632002c6eb0dca 0x9a411c401d85b6) (w 0xa010c00112ee 0x740ae40238f12 0x84015801d8272 0x8609980230272)) (q (w 0x401080e901b5 0x2c0d080388043 0x65c142800303de 0x1fda005c00112ee) (w 0x16f412b81450a1e 0x2c0f3814f0a2a 0x2e00183ad0002 0x11411c89c70305))) (q (q (w 0x8e00080e912ee 0x173c09482850ea9 0xeb44bb89530096 0xc0118049006a) (w 0x4cc010800b0002 0x2c03082968017 0x6e401940218266 0x1bac372833b009e)) (q (w 0xcf430985ab0dd2 0x4cc00585830c8a 0x2e001802100d2 0xe343c540218536) (w 0x7341198009034e 0xb6c132800112ee 0x1954030800b031a 0x8400081330a9a)))) (q (q (q (w 0x4443a886b68047 0x4013c00b004b 0x184011824a8057 0x8e09985830c8a) (w 0x40118069004d 0x8a40e640278006 0x8c013807f03ae 0x8600580010042)) (q (w 0x652011c0170055 0x84001802304f2 0x3e401240218002 0x2c01080690092) (w 0x18ba000c0010006 0x4101800388c6 0x118c31780008017 0x8e54886ea8043))) (q (q (w 0x80c16d81190319 0x1b9405386f0804b 0x4dc09c80278dd6 0x2c0e186ed004a) (w 0x740a2400b8406 0x122005c2030016 0x8200ec00b0336 0xa0c0c140218266)) (q (w 0x422012c13904ee 0xa5422380e102de 0x962015c6c5051e 0xac3ac805502ca) (w 0x94c135827f0482 0x12940c287650bce 0x42a015c4630002 0x9401580cd018a)))))))) (q (q (q (q (q (q (q (w 0x4cc010801d0016 0x189c0d5808c8057 0x5fc0cc81c504d6 0x2c00080210056) (w 0x562005c017003a 0x3d418a89c30342 0x7600080f508c6 0x192015c6390f1d)) (q (w 0x10ac363828702ea 0x33a018c0d9054a 0xcec029882d0792 0x1bac37886e70dca) (w 0x60c0cb80d90062 0x11400e81190056 0x2c05d83b702fa 0x40f682390092))) (q (q (w 0x12018c0f508c6 0xc4019c6b3022a 0x7607a801d0232 0x60c04181ed0471) (w 0x400584630056 0x3d408c801d008a 0x75423b80a8803b 0x33406281830462)) (q (w 0x35c101828304ea 0x74000800b0416 0xb6c13681788057 0x574000820b0dde) (w 0x4005820b004a 0x6c0004031803a 0x148411e810a806b 0x1b940b386e6807b)))) (q (q (q (w 0x10437586f10d26 0x111c1e68290807f 0x2401f80f70d8a 0x82c012803d0106) (w 0xd40f681df04a6 0xc4000801d0092 0xcc005802b08c6 0xac1058025006a)) (q (w 0x2e000800b003a 0x99c002401d8536 0x444000800583da 0x4cc01084630016) (w 0x20fc0e640218232 0x894005801d0002 0x4cc23180010042 0x7408c8004803b))) (q (q (w 0x444000813308c6 0x6744a140058016 0x22c024400b83ca 0x4002800b003b) (w 0x213412b82208017 0x2c07a804508c6 0x882010c001000a 0x2c0cf80210446)) (q (w 0x1bb2002c001000a 0x20c1318035004e 0x7a40c181c30472 0x400280f508c6) (w 0x7b4000400b808a 0xa6c00580f508c6 0x9d400681828017 0x572006c0d70422))))) (q (q (q (q (w 0x60c0ff8021807a 0x40068463025a 0x27c2006c0350016 0x19c0aa87ad0136) (w 0xb6c16a8183035e 0x153433b833d0b56 0x3401081190f7a 0x2c0008463025a)) (q (w 0x48a010c0350266 0x15ac033816504b2 0x46417d8009035e 0x141c10481348013) (w 0x240038183040e 0x140008463025a 0x8f429082c08013 0x2c010800902ba))) (q (q (w 0x26099800d006a 0x57414085510009 0x360058009018e 0xa0c06b81190065) (w 0x2c01a8009001a 0x4cc13380328013 0x2600480350232 0x604313801d122d)) (q (w 0x3400b8008801b 0x1445480010016 0x67c01b40098002 0x600080050012) (w 0x1c3c38a88db01bd 0xb43e540058da6 0x285418f82a701f6 0x1c43d382350e46)))) (q (q (q (w 0x63c3a285270022 0x1bbc36286f10a16 0x1ddc2a6866d0dd2 0xdbc37685830c6e) (w 0x6b400b80098d0a 0x70c00080e30306 0x1459386e88017 0x160c31b86eb0dda)) (q (w 0x4640e180010016 0x2e0148154800b 0x13fc183838d020d 0x120c0c7806708da) (w 0x1ba437786c50a16 0x160c31b854d0caa 0x130c006c4cb0dda 0x48a008c1390d0a))) (q (q (w 0x132c026400b8016 0x1b1400582150986 0xcf42d584a70dd2 0x4400ec54d0caa) (w 0x14000813908c2 0x1b143cd86ea8023 0x18dc010c6e90dde 0x400886ed0b06)) (q (w 0xaac0044011802e 0x149c06b8a15003a 0x1bbc36286f10042 0x153433684610dd2) (w 0x1400085830c6e 0x1600b86ed0022 0x19c4fc813f0239 0x16ac00284a70016)))))) (q (q (q (q (q (w 0x436286e9067a 0x3f4070801e8023 0x198c24383070276 0x1a4c00886eb06d6) (w 0x1ba436281fb031e 0x42c186370abe 0x95411f40118dda 0x1cb411b823502f6)) (q (w 0x2c3c0b1401d831e 0x2c042ea801d0386 0x4fc11d83350372 0x1a4c03389f900e2) (w 0x118437481fb0016 0xcf42d580d7094e 0x3ea010c6c5003b 0x121c0e780fd0456))) (q (q (w 0x63c593864d090a 0x1ba437886eb06d6 0x1b14012c5830c6e 0x1bb401082d70c82) (w 0x5c00280010022 0x95429582f8800b 0x3f405880eb0f9a 0x63c245864d0276)) (q (w 0x1bbc36286eb06d6 0x1f042c186370dd2 0x157c04780118c16 0x18c00c40218002) (w 0x2cec58f863a8033 0x4ec0d680fd039e 0x63c04b85ef0306 0x1ba436286eb049e)))) (q (q (q (w 0x160c31b855f09f6 0x401085450032 0x2a00cc00508c2 0xa3a005c33d0b56) (w 0x5ea010c255054e 0x71c22e859f0316 0x2c05880eb039e 0x160c31b81230a16)) (q (w 0x169c0c780210f82 0x168431f40218c16 0x2c407581b3039e 0x1f0409187330a16) (w 0x18dc0c7846b0c16 0xec405040278b06 0x27e434986630053 0x63c010806700d6))) (q (q (w 0x8600086e90dde 0x3c26a803b0f95 0x3e28584b10ef6 0x1a042b2835d016d) (w 0xae05c826104e6 0xac0c880130c99 0x16ac0918155005e 0x1f0428f8677067a)) (q (w 0x160c31b81310c16 0x1a02015c54d0cda 0x168436482731622 0x1c453b803904c2) (w 0x2e4015806700ea 0x25ec366851f0262 0x7d436985a90da2 0x18dc3e080210d96))))) (q (q (q (q (w 0x15342c1860b0cda 0x6400280010266 0x40c7823e8057 0x11ac190830c805b) (w 0x1552017c18f0bde 0x160c31b846d0902 0x1bd45d186988063 0x9a019c07900d6)) (q (w 0xc2013c00b08ba 0xbc22e869b0052 0xb412e85a10c0a 0x19c0c785830c6e) (w 0x1ac038807900ea 0x1f3400740298002 0xa5405a8271036a 0xc840c986b70526))) (q (q (w 0x1bf422e80df0c9a 0x1e403880290dee 0x13ec0c7802700ea 0x169c2c186370a8a) (w 0xa6000800f8c16 0x48c07080f10215 0x934003834c805f 0x144c181820f11b2)) (q (w 0xec412288b5149e 0xcc37a86990306 0xbc033807900d6 0x6409980010052) (w 0x2b2002c0050056 0x87c00983210366 0x162003c64d008e 0x1436240138762)))) (q (q (q (w 0x3412d4005802e 0x1a1407780150a76 0x2940008833042a 0x70c141400d80ce) (w 0x35c230800d0e5a 0x129c005818f000a 0x98a005c6e90002 0x2c374802d04a6)) (q (w 0x35c141400b800a 0x1cb411b86ec801b 0x240004015830e 0x26002800d0386) (w 0x54004801d0dd9 0x14005800d0386 0x3ea004c6c50002 0xda4008400b8642))) (q (q (w 0x362af8139014a 0x1bb42c186450049 0x2d643bd400d801a 0x163c10c8307071a) (w 0x160c31b836310d6 0x34362401580ce 0x1600280010012 0x27e437580130d25)) (q (w 0x82004c06b00ce 0x1ba40998005001e 0x1e4137400d8002 0x13ec0008545004e) (w 0x1ba4006855f0022 0x1b140008133000a 0x2c3264005802e 0x4ec326400b81be))))))) (q (q (q (q (w 0x18dc00586ea801b 0x1c4374818f0b06 0x44435b856102aa 0x1400087650e82) (w 0x7a002c6c50266 0xcf430986eb03b6 0x4cc09180e10002 0x2e00089f90dca)) (q (w 0x16002800f8036 0x3610a82170019 0x55407081eb0539 0x1f0419e85ab0246) (w 0x299c40040118c16 0x19c10c82150cc6 0x93c19a8b270022 0x1bb400d81c90dd2))) (q (q (w 0x19042a686550002 0x4e37586f105ae 0xbe40f9852f0311 0xa740038253017a) (w 0x55407080af023e 0xcf42d585450246 0x1bac37887650bb6 0x22a437480090dd2)) (q (w 0x4cc000801309f6 0x14005860b0ce2 0x4cc00140078232 0x52001c0070016) (w 0x6142af805d001a 0x1bb437586ef06c6 0x42004c60b0ce2 0x240bb80230432)))) (q (q (w 0x1ba4376824f06c6 0x182c33886ef0dd6 0x4cc00082d70c82 0x1400580070006) (w 0xe06486e68003 0x254c32b81251011 0x25dc08c8003075a 0x2c003800f0002)) (w 0xb8133000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h31 h32 h45 h55 h57 h59 h61 h79 h92 h95 h96 h97 h107 h108 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2498006 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1103 82),Z2241,Z3642⟩,⟨Z332,(R u82 Z1323 82),Z2647,Z3882⟩,⟨Z575,(R u98 Z1736 98),(R Z2881 u55 55),Z4136⟩,⟨(R u82 Z910 82),Z1991,(R Z3229 u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1155 u31 31) u55 55),Z2343,Z3739⟩,⟨Z401,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2696 u114 114),Z3917⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1802 34),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u45 (R u15 Z634 15) 45)⟩,⟨Z961,Z2039,Z3327,Z961⟩⟩,⟨⟨(R u65 Z221 65),Z1215,Z2446,Z3803⟩,⟨(R u65 Z441 65),Z1479,(R Z2747 u119 119),(R (R Z4019 u32 32) u96 96)⟩,⟨Z719,(R Z1875 u33 33),(R (R Z3015 u114 114) u121 121),Z719⟩,⟨(R u82 Z1012 82),Z2058,Z3464,(R u82 Z1012 82)⟩⟩,⟨⟨Z288,(R Z1256 u17 17),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3840⟩,⟨Z512,Z1510,Z2781,Z4063⟩,⟨(R u15 Z781 15),(R u98 Z1936 98),Z3194,(R u15 Z781 15)⟩,⟨Z1058,(R u98 Z2148 98),Z3575,Z1058⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1114 82),(R u45 Z2294 45),Z3670⟩,⟨Z345,Z1341,Z2655,Z3886⟩,⟨(R (R Z614 u92 92) u108 108),Z1752,Z2898,Z4153⟩,⟨Z924,(R Z2009 u119 119),(R u63 Z3265 63),Z924⟩⟩,⟨⟨Z176,(R Z1176 u95 95),Z2369,Z3760⟩,⟨Z405,Z1402,Z2706,Z3928⟩,⟨Z652,(R u98 Z1828 98),(R u57 Z2968 57),Z652⟩,⟨(R Z967 u81 81),Z2043,Z3335,(R Z967 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1229 u96 96),(R Z2459 u47 47),Z3809⟩,⟨(R u65 Z449 65),Z1491,(R Z2752 u119 119),Z4041⟩,⟨Z723,Z1894,(R Z3093 u59 59),Z723⟩,⟨Z1032,Z2064,Z3491,Z1032⟩⟩,⟨⟨(R u15 Z302 15),Z1273,(R (R Z2615 u55 55) u59 59),Z3849⟩,⟨(R u15 Z524 15),Z1533,Z2788,(R (R Z4073 u32 32) u96 96)⟩,⟨Z814,(R u98 Z1948 98),(R Z3201 u61 61),Z814⟩,⟨Z1069,(R u98 Z2163 98),Z3589,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1126,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3684⟩,⟨Z353,(R (R Z1364 u31 31) u59 59),Z2679,Z3902⟩,⟨Z618,(R u107 Z1777 107),(R (R Z2907 u119 119) u128 128),Z4158⟩,⟨Z936,Z2016,(R u63 Z3270 63),Z936⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1181 u95 95) u119 119),Z2375,Z3773⟩,⟨(R u1 Z420 1),Z1452,(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1841 98),Z2978,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z974 18),Z2047,Z3382,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1234 u96 96),(R (R Z2482 u108 108) u128 128),Z3817⟩,⟨Z459,(R Z1495 u95 95),Z2757,Z4048⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),(R (R (R (R Z3120 u92 92) u108 108) u123 123) u128 128),(R u15 Z735 15)⟩,⟨Z1043,(R u107 Z2094 107),Z3517,Z1043⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1290 18),Z2623,Z3861⟩,⟨(R u107 Z542 107),Z1545,Z2799,(R (R Z4078 u32 32) u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),Z1962,Z3220,(R (R Z824 u79 79) u96 96)⟩,⟨(R Z1074 u81 81),(R (R u107 Z2218 107) u108 108),Z3603,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1141,(R u45 Z2332 45),Z3691⟩,⟨Z392,(R (R Z1388 u92 92) u95 95),Z2690,Z3912⟩,⟨(R u15 Z630 15),(R u107 Z1792 107),(R u57 Z2922 57),Z4164⟩,⟨Z950,Z2025,Z3319,Z950⟩⟩,⟨⟨(R u1 Z206 1),Z1192,(R u127 (R u107 Z2414 107) 127),Z3791⟩,⟨(R u1 Z426 1),(R (R Z1470 u31 31) u61 61),Z2735,Z3955⟩,⟨Z701,(R u45 Z1860 45),Z3007,Z701⟩,⟨(R u82 Z999 82),Z2054,Z3456,(R u82 Z999 82)⟩⟩,⟨⟨Z277,(R u57 Z1245 57),(R (R Z2487 u108 108) u128 128),Z3830⟩,⟨Z491,(R Z1499 u95 95),Z2768,Z4056⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1917 34),(R u127 Z3154 127),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1051,(R u34 Z2122 34),Z3540,Z1051⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1303 18),(R (R Z2641 u119 119) u123 123),Z3874⟩,⟨(R u107 Z554 107),(R Z1550 u96 96),(R Z2805 u114 114),Z4110⟩,⟨(R Z829 u96 96),(R (R Z1983 u47 47) u55 55),(R Z3224 u128 128),(R Z829 u96 96)⟩,⟨(R u18 Z1083 18),(R (R u107 Z2222 107) u123 123),Z3633,(R u18 Z1083 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),Z2242,Z3644⟩,⟨Z333,(R u82 Z1332 82),Z2652,Z3883⟩,⟨Z593,(R u98 Z1739 98),(R Z2883 u55 55),Z4137⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2005 u119 119),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),Z1158,Z2345,Z3756⟩,⟨Z402,(R (R Z1393 u95 95) u123 123),(R Z2697 u114 114),Z3918⟩,⟨(R u45 Z637 45),(R u34 Z1810 34),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u45 Z637 45)⟩,⟨Z962,Z2040,Z3328,Z962⟩⟩,⟨⟨(R u65 Z225 65),Z1218,Z2453,Z3805⟩,⟨(R u65 Z443 65),Z1480,(R Z2748 u119 119),Z4034⟩,⟨Z720,Z1881,(R (R Z3016 u114 114) u121 121),Z720⟩,⟨Z1023,Z2059,Z3465,Z1023⟩⟩,⟨⟨Z293,Z1262,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3841⟩,⟨(R u15 Z513 15),Z1520,Z2782,Z4064⟩,⟨(R u15 Z782 15),(R u98 Z1937 98),(R Z3198 u61 61),(R u15 Z782 15)⟩,⟨Z1063,(R u98 Z2151 98),Z3577,Z1063⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1115 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3680⟩,⟨(R Z347 u79 79),Z1349,Z2656,Z3895⟩,⟨(R (R Z615 u92 92) u108 108),Z1765,Z2901,Z4154⟩,⟨Z926,(R Z2010 u119 119),(R u63 Z3266 63),Z926⟩⟩,⟨⟨Z184,(R (R Z1177 u95 95) u119 119),Z2370,Z3762⟩,⟨Z406,Z1403,Z2707,Z3931⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1829 98),(R u57 Z2969 57),(R (R Z666 u79 79) u109 109)⟩,⟨(R Z969 u81 81),Z2044,Z3337,(R Z969 u81 81)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1230 u96 96),(R Z2460 u47 47),Z3810⟩,⟨(R u65 Z450 65),Z1492,Z2753,Z4044⟩,⟨(R u15 Z725 15),(R (R Z1900 u97 97) u109 109),(R Z3096 u59 59),(R u15 Z725 15)⟩,⟨Z1037,(R u57 (R u45 Z2070 45) 57),Z3493,Z1037⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1285 u81 81) u121 121),(R (R Z2616 u55 55) u59 59),Z3854⟩,⟨(R u15 Z529 15),Z1534,Z2793,(R (R Z4074 u32 32) u96 96)⟩,⟨Z816,(R u98 Z1950 98),Z3208,Z816⟩,⟨(R Z1070 u81 81),(R u107 Z2211 107),Z3591,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1129,Z2329,Z3686⟩,⟨Z384,(R (R Z1366 u31 31) u59 59),Z2680,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u15 Z621 15),(R u107 Z1780 107),(R (R Z2909 u119 119) u128 128),Z4160⟩,⟨Z937,Z2019,(R u63 Z3272 63),Z937⟩⟩,⟨⟨(R Z191 u66 66),Z1182,(R Z2376 u109 109),Z3774⟩,⟨(R u1 Z421 1),Z1455,(R (R Z2724 u55 55) u61 61),(R (R Z3946 u32 32) u96 96)⟩,⟨Z671,(R Z1850 u108 108),(R Z2991 u50 50),Z671⟩,⟨(R u18 Z983 18),Z2051,Z3385,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1235,(R (R Z2484 u108 108) u128 128),Z3823⟩,⟨Z486,(R Z1496 u95 95),Z2761,Z4049⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u34 Z1910 34),(R (R (R Z3121 u92 92) u108 108) u123 123),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R Z1044 u17 17),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3521,(R Z1044 u17 17)⟩⟩,⟨⟨(R u15 Z315 15),(R u18 Z1293 18),Z2624,Z3866⟩,⟨Z546,Z1546,(R Z2801 u114 114),Z4105⟩,⟨(R (R Z826 u79 79) u96 96),Z1965,Z3221,(R (R Z826 u79 79) u96 96)⟩,⟨Z1076,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3613,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1151 u31 31) u55 55),(R u45 Z2333 45),Z3733⟩,⟨Z396,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2691,Z3913⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1795 u97 97),(R u57 Z2932 57),Z4167⟩,⟨Z951,Z2028,Z3321,Z951⟩⟩,⟨⟨(R u1 Z207 1),Z1211,(R u127 Z2416 127),Z3793⟩,⟨(R u65 Z434 65),(R (R Z1471 u31 31) u61 61),Z2736,Z3956⟩,⟨Z710,(R u45 Z1866 45),Z3010,Z710⟩,⟨(R u82 Z1000 82),Z2055,Z3460,(R u82 Z1000 82)⟩⟩,⟨⟨Z281,(R u57 Z1248 57),Z2488,Z3831⟩,⟨Z497,Z1500,(R Z2776 u50 50),Z4059⟩,⟨Z777,(R u34 Z1918 34),(R u127 Z3165 127),Z777⟩,⟨Z1052,(R u34 Z2125 34),Z3543,Z1052⟩⟩,⟨⟨Z323,(R u18 Z1306 18),(R (R Z2642 u119 119) u123 123),Z3875⟩,⟨(R u107 Z558 107),(R Z1552 u96 96),Z2859,Z4112⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1984 u47 47) u55 55),(R Z3225 u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1087 18),Z2235,Z3635,(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1109 82),(R u45 Z2281 45),Z3651⟩,⟨Z336,(R u82 Z1334 82),Z2653,Z3884⟩,⟨(R Z612 u92 92),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2884 u55 55),Z4139⟩,⟨Z917,(R Z2007 u119 119),(R u127 Z3255 127),Z917⟩⟩,⟨⟨(R u65 Z130 65),Z1161,Z2367,Z3758⟩,⟨Z403,Z1397,(R Z2699 u114 114),Z3924⟩,⟨(R u45 Z638 45),(R u34 Z1813 34),Z2965,(R u45 Z638 45)⟩,⟨(R Z964 u81 81),Z2041,Z3331,(R Z964 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),Z1224,(R Z2456 u47 47),Z3806⟩,⟨(R u65 Z446 65),Z1482,(R Z2749 u119 119),(R (R Z4035 u32 32) u96 96)⟩,⟨Z721,Z1882,Z3071,Z721⟩,⟨Z1025,Z2060,Z3467,Z1025⟩⟩,⟨⟨(R Z296 u66 66),Z1264,Z2594,Z3847⟩,⟨(R u15 Z517 15),(R Z1526 u32 32),Z2783,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u15 Z784 15),(R u98 Z1942 98),(R Z3199 u61 61),(R u15 Z784 15)⟩,⟨Z1064,(R u98 Z2152 98),Z3578,Z1064⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1119 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3682⟩,⟨(R Z348 u79 79),Z1355,(R Z2673 u50 50),Z3896⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z1768 u33 33) u43 43),Z2904,Z4156⟩,⟨Z934,Z2011,(R u63 Z3267 63),Z934⟩⟩,⟨⟨Z185,(R (R Z1179 u95 95) u119 119),Z2371,Z3763⟩,⟨(R u1 Z408 1),Z1404,Z2710,Z3939⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1837 98),(R u57 Z2971 57),(R (R Z667 u79 79) u109 109)⟩,⟨Z970,Z2045,Z3339,Z970⟩⟩,⟨⟨(R u65 Z233 65),(R Z1232 u96 96),Z2463,Z3813⟩,⟨(R u65 Z452 65),Z1493,Z2755,Z4045⟩,⟨(R u15 Z726 15),(R (R Z1903 u97 97) u109 109),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u15 Z726 15)⟩,⟨Z1038,(R u57 Z2074 57),Z3495,Z1038⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1286 u81 81) u121 121),(R (R Z2619 u55 55) u59 59),Z3858⟩,⟨(R Z536 u43 43),Z1535,Z2794,(R (R Z4075 u32 32) u96 96)⟩,⟨Z818,Z1955,Z3209,Z818⟩,⟨(R Z1071 u81 81),(R u107 Z2214 107),Z3595,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1132,(R u45 Z2330 45),Z3688⟩,⟨Z387,(R (R Z1367 u31 31) u59 59),Z2681,Z3906⟩,⟨(R u45 (R u15 Z622 15) 45),(R u107 Z1789 107),(R (R Z2910 u119 119) u128 128),Z4161⟩,⟨Z948,Z2020,Z3317,Z948⟩⟩,⟨⟨Z194,Z1186,(R Z2377 u109 109),Z3787⟩,⟨(R u1 Z423 1),Z1464,(R (R Z2726 u55 55) u61 61),Z3949⟩,⟨Z694,Z1852,Z3003,Z694⟩,⟨(R u18 Z985 18),Z2052,Z3427,(R u18 Z985 18)⟩⟩,⟨⟨Z244,(R u57 Z1239 57),(R Z2485 u128 128),Z3826⟩,⟨Z488,(R Z1497 u95 95),Z2762,(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u34 Z1911 34),(R (R (R (R Z3122 u92 92) u108 108) u123 123) u128 128),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R Z1046 u17 17),Z2117,Z3524,(R Z1046 u17 17)⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1297 18),Z2630,Z3868⟩,⟨(R u107 Z547 107),(R Z1548 u96 96),(R Z2802 u114 114),Z4108⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z1979 u47 47) u55 55),Z3222,(R (R Z827 u79 79) u96 96)⟩,⟨(R u18 Z1077 18),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3620,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1153 u31 31) u55 55),(R u45 Z2339 45),Z3735⟩,⟨Z399,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2692,Z3914⟩,⟨(R u15 Z632 15),Z1799,(R (R (R u57 Z2933 57) u59 59) u61 61),(R u15 Z632 15)⟩,⟨Z952,Z2031,Z3323,Z952⟩⟩,⟨⟨(R u1 Z211 1),Z1212,(R u127 (R u107 Z2425 107) 127),Z3799⟩,⟨(R u65 Z437 65),(R (R Z1473 u31 31) u61 61),Z2743,Z3957⟩,⟨Z715,(R u45 Z1867 45),(R (R Z3012 u114 114) u121 121),Z715⟩,⟨(R u82 Z1008 82),Z2056,Z3462,(R u82 Z1008 82)⟩⟩,⟨⟨Z282,(R u57 Z1251 57),(R u57 Z2499 57),Z3835⟩,⟨Z498,Z1507,(R Z2778 u50 50),Z4060⟩,⟨(R u15 Z778 15),(R u34 Z1922 34),(R (R Z3175 u109 109) u121 121),(R u15 Z778 15)⟩,⟨Z1053,(R u34 Z2128 34),Z3559,Z1053⟩⟩,⟨⟨Z329,(R u82 Z1319 82),(R (R Z2645 u119 119) u123 123),Z3880⟩,⟨(R Z559 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2872,Z4113⟩,⟨(R u82 Z906 82),Z1986,(R Z3226 u128 128),(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),Z2236,Z3639,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1113 82),(R u45 Z2285 45),Z3661⟩,⟨Z342,(R Z1337 u92 92),Z2654,Z3885⟩,⟨(R Z613 u108 108),Z1746,Z2897,Z4140⟩,⟨Z922,(R Z2008 u119 119),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z922⟩⟩,⟨⟨Z172,Z1167,Z2368,Z3759⟩,⟨Z404,Z1398,Z2700,(R (R Z3925 u32 32) u96 96)⟩,⟨Z650,(R u98 Z1826 98),(R u57 Z2966 57),Z650⟩,⟨(R Z966 u81 81),Z2042,Z3333,(R Z966 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R Z2458 u47 47),Z3808⟩,⟨(R u65 Z447 65),Z1490,(R Z2750 u119 119),Z4038⟩,⟨Z722,Z1888,(R Z3092 u59 59),Z722⟩,⟨Z1027,Z2063,Z3488,Z1027⟩⟩,⟨⟨Z300,Z1267,Z2604,Z3848⟩,⟨(R u15 Z518 15),Z1532,Z2787,(R (R Z4070 u32 32) u96 96)⟩,⟨(R u15 Z786 15),(R u98 Z1943 98),(R Z3200 u61 61),(R u15 Z786 15)⟩,⟨Z1065,(R u98 Z2160 98),Z3579,Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1120 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3683⟩,⟨(R Z352 u79 79),(R (R Z1363 u31 31) u59 59),Z2678,Z3901⟩,⟨(R (R Z617 u92 92) u108 108),(R (R Z1770 u33 33) u43 43),(R (R Z2906 u119 119) u128 128),Z4157⟩,⟨Z935,Z2013,(R u63 Z3269 63),Z935⟩⟩,⟨⟨Z187,(R (R Z1180 u95 95) u119 119),Z2374,Z3764⟩,⟨(R u1 Z417 1),Z1447,(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1838 98),(R u57 Z2972 57),(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z972 18),Z2046,Z3341,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1233 u96 96),Z2476,Z3816⟩,⟨Z455,(R Z1494 u95 95),Z2756,Z4046⟩,⟨(R u15 Z729 15),Z1905,(R (R (R Z3119 u92 92) u123 123) u128 128),(R u15 Z729 15)⟩,⟨Z1039,(R u57 (R u45 Z2083 45) 57),Z3496,Z1039⟩⟩,⟨⟨Z310,Z1288,(R (R Z2620 u55 55) u59 59),Z3860⟩,⟨Z541,Z1536,Z2795,(R (R Z4077 u32 32) u96 96)⟩,⟨Z821,Z1958,Z3211,Z821⟩,⟨(R Z1072 u81 81),(R (R (R u107 Z2217 107) u108 108) u123 123),Z3596,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1135,(R u45 Z2331 45),Z3690⟩,⟨Z388,Z1381,Z2682,Z3909⟩,⟨(R u45 Z628 45),(R u107 Z1790 107),(R Z2911 u128 128),Z4163⟩,⟨Z949,Z2021,Z3318,Z949⟩⟩,⟨⟨(R u1 Z195 1),Z1189,(R Z2380 u109 109),Z3789⟩,⟨(R u1 Z424 1),(R (R Z1469 u31 31) u61 61),Z2733,Z3952⟩,⟨Z695,(R u45 Z1854 45),Z3004,Z695⟩,⟨(R u82 Z997 82),Z2053,Z3452,(R u82 Z997 82)⟩⟩,⟨⟨Z275,(R u57 Z1242 57),(R (R Z2486 u108 108) u128 128),Z3829⟩,⟨Z489,Z1498,Z2767,Z4053⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u34 Z1916 34),(R u127 Z3152 127),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1048 u17 17),(R u34 Z2119 34),Z3536,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1299 18),Z2636,Z3873⟩,⟨(R u107 Z548 107),(R Z1549 u96 96),(R Z2804 u114 114),Z4109⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z1982 u47 47) u55 55),Z3223,(R (R Z828 u79 79) u96 96)⟩,⟨(R u18 Z1081 18),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3632,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1154 u31 31) u55 55),Z2341,Z3737⟩,⟨Z400,(R (R Z1391 u92 92) u123 123),Z2693,Z3916⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1801 34),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u45 (R u15 Z633 15) 45)⟩,⟨Z960,Z2034,Z3325,Z960⟩⟩,⟨⟨(R u1 Z212 1),Z1214,Z2435,Z3800⟩,⟨(R u65 Z440 65),Z1478,Z2746,Z3960⟩,⟨Z718,(R u45 Z1872 45),(R (R Z3013 u114 114) u121 121),Z718⟩,⟨(R u82 Z1009 82),Z2057,Z3463,(R u82 Z1009 82)⟩⟩,⟨⟨Z287,(R u57 Z1254 57),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3837⟩,⟨(R Z510 u66 66),Z1509,(R Z2779 u50 50),Z4061⟩,⟨(R u15 Z779 15),(R u98 Z1932 98),Z3177,(R u15 Z779 15)⟩,⟨Z1057,(R u34 Z2137 34),Z3574,Z1057⟩⟩,⟨⟨Z330,(R u82 Z1322 82),(R (R Z2646 u119 119) u123 123),Z3881⟩,⟨Z565,(R u98 Z1735 98),(R Z2880 u55 55),Z4135⟩,⟨(R u82 Z907 82),Z1988,(R Z3227 u128 128),(R u82 Z907 82)⟩,⟨(R u18 Z1094 18),Z2240,Z3641,(R u18 Z1094 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
