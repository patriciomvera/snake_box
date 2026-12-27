import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2518769 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (lf 1417261) (lf 1679437) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 15704809578) (lf 113811198697611) (lf 113811198697611)) (lf 3557187603) (lf 14295916691) (lf 16712130775)) (node (node (lf 1253401) (lf 131956831289446) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 136903761928345) (lf 3482023)) (node (lf 1368103) (lf 614467) (lf 9076870068535266394310) (lf 3162451))) (node (node (node (lf 9597689991) (lf 126453501706256) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1695823) (lf 16040714415)) (node (node (lf 88520417992841) (lf 136351119769646) (lf 88520417992841) (lf 88520417992841)) (lf 4094107701) (lf 16443482325) (lf 13872528070709319761976)) (node (lf 32437539397651) (lf 32439015923739) (lf 14832803997) (lf 3309863)) (node (lf 127005875364007) (lf 56630151012359) (lf 108807751488355205353373736) (lf 3424615))) (node (node (node (lf 900812294115631238) (lf 128653061865496) (lf 900812294115631238) (lf 900812294115631238)) (lf 1071953480082866342) (lf 1071971074416623758) (lf 132506789224625)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (lf 30239992635415) (lf 135804250415315) (lf 68726792364093)) (node (lf 1318945) (lf 33539064504349) (lf 14564335777) (lf 3424567)) (node (lf 11879653543) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3285391))) (node (node (node (lf 918828891648401546) (lf 136349911810076) (lf 918828891648401546) (lf 918828891648401546)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 8121131061)) (node (node (lf 47832446984199) (lf 128656685744206) (lf 47832446984199) (lf 47832446984199)) (lf 1107986675685179542) (lf 66526426767385) (lf 2023663)) (node (lf 352291) (lf 139100905971869) (lf 958565) (lf 3178821)) (node (lf 58827831861259) (lf 14564270217) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (lf 4094042157) (lf 6241787981) (lf 1080994218401956012)) (node (node (lf 13892968591) (lf 16644333688) (lf 13892968591) (lf 13892968591)) (lf 3959840787) (lf 5973385299) (lf 16577650871)) (node (node (lf 48932092846103) (lf 136355146301546) (lf 48932092846103) (lf 48932092846103)) (lf 136901614297257) (lf 14765670602) (lf 3457297)) (node (lf 30239724199943) (lf 696387) (lf 9076870068535266164902) (lf 3424599))) (node (node (node (lf 11208351879) (lf 138548129792016) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 12322848423588720623630) (lf 62129722695729)) (node (node (lf 7674638256168252850316) (lf 113261912113206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058227) (lf 52232775721043) (lf 136905641238745)) (node (lf 121508719763613) (lf 1414162721943142426) (lf 16980353237) (lf 3359023)) (node (lf 8486322024707362447522) (lf 118211393167559) (lf 136904835915977) (lf 3211625))) (node (node (node (lf 2885804043) (lf 10469269532) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 44535523155985) (lf 1085498367650955440)) (node (node (lf 46732801155093) (lf 138550948364346) (lf 46732801155093) (lf 46732801155093)) (lf 1396146124410372118) (lf 135804116164759) (lf 14020102025498287898684)) (node (lf 2214797329) (lf 4094074909) (lf 14765654176) (lf 3359035)) (node (lf 12416589993) (lf 5973286983) (lf 131407546245323) (lf 3457393))) (node (node (node (lf 43431850270727) (lf 12214255651) (lf 43431850270727) (lf 43431850270727)) (lf 132503030833297) (lf 16174948553) (lf 68727597867093)) (node (node (lf 10268893319) (lf 14362124374) (lf 10268893319) (lf 10268893319)) (lf 66524279136309) (lf 14564384969) (lf 1056893)) (node (lf 1400995) (lf 1135011022429847708) (lf 1612345848116297798) (lf 3342661)) (node (lf 102816082665643) (lf 58829174317131) (lf 68726792478797) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 10939924496) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 14027432139) (lf 16175194343)) (node (node (lf 44532435656719) (lf 102266258800686) (lf 44532435656719) (lf 44532435656719)) (lf 102816619585683) (lf 7852499029) (lf 66528306077785)) (node (node (lf 119307817394327) (lf 138555109113976) (lf 119307817394327) (lf 119307817394327)) (lf 833265998702641304) (lf 1810525) (lf 3178789)) (node (lf 88858040197222780681601030) (lf 1745097) (lf 62129454243913) (lf 3244383))) (node (node (node (lf 13356032135) (lf 95667712540696) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 131405666967755) (lf 13577380161132188794928)) (node (node (lf 3422740499) (lf 128655075131446) (lf 3422740499) (lf 3422740499)) (lf 16443187381) (lf 52232775720983) (lf 1121531563521933528)) (node (lf 990895282853224588) (lf 12617998514) (lf 16980353181) (lf 3506479)) (node (lf 1384489) (lf 118210990497927) (lf 1117024664621465768) (lf 3391851))) (node (node (node (lf 5033517067) (lf 102265050841116) (lf 5033517067) (lf 5033517067)) (lf 3288719377) (lf 14027448525) (lf 7852417075)) (node (node (lf 954862087519248530) (lf 15435874371) (lf 954862087519248530) (lf 954862087519248530)) (lf 100617327796375) (lf 1108004270019068054) (lf 139104127525053)) (node (lf 10805780625) (lf 8389107741) (lf 7181492323) (lf 3277117)) (node (lf 8560118009301034123400) (lf 7047159881) (lf 131407411765419) (lf 3391859))) (node (node (node (lf 9731956875) (lf 548899) (lf 9731956875) (lf 9731956875)) (lf 1080961229026328720) (lf 8855378520966094717072) (lf 139104933028021)) (node (node (lf 12282159251) (lf 136353804124246) (lf 12282159251) (lf 12282159251)) (lf 66524279136297) (lf 119311441666201) (lf 3162371)) (node (lf 10773348927599370633250) (lf 4094042145) (lf 135805324288227) (lf 3244363)) (node (lf 129204227498123) (lf 13893214411) (lf 110016382146554406048989228) (lf 3219847)))) (node (node (node (node (lf 2617368583) (lf 9664225296) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 15906513101) (lf 16040943823)) (node (node (lf 82209907429036952849072140) (lf 11677769774) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 837769598262853778) (lf 14295916693) (lf 66527500640313)) (node (lf 7969822190145161576596) (lf 1116994424494424216) (lf 1810637) (lf 3309861)) (node (lf 96218610196615) (lf 47834058006599) (lf 66528037642313) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 113259898847256) (lf 84122371432583) (lf 84122371432583)) (lf 96218744414351) (lf 131405532717199) (lf 132507192074449)) (node (node (lf 10134659219) (lf 12482797626) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 12617996333166656897046) (lf 1121531562716496056)) (node (lf 1310870) (lf 4094124085) (lf 192420910907470) (lf 3391797)) (node (lf 3825606697) (lf 127008023044231) (lf 1925227) (lf 3178861))) (node (node (node (lf 13624500363) (lf 10469810204) (lf 13624500363) (lf 13624500363)) (lf 7583703085) (lf 132505178595529) (lf 203416228479026)) (node (node (lf 30238247673863) (lf 16912449603) (lf 30238247673863) (lf 30238247673863)) (lf 828762948696850582) (lf 66526426882133) (lf 139104060407996)) (node (lf 10805813401) (lf 139100906021045) (lf 15705333922) (lf 3440961)) (node (lf 58827831877675) (lf 14564335817) (lf 8781713157805590528170) (lf 3539315))) (node (node (node (lf 11745239183) (lf 14362632278) (lf 11745239183) (lf 11745239183)) (lf 32439284441139) (lf 5839151123) (lf 138555110105268)) (node (node (lf 14429642887) (lf 16107044965) (lf 14429642887) (lf 14429642887)) (lf 66524279119897) (lf 136903762026649) (lf 3326211)) (node (lf 1417385) (lf 1441222253529727008) (lf 135805324288167) (lf 3440975)) (node (lf 129205167022219) (lf 15772278987) (lf 132507057873101) (lf 3441021))))) (node (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (lf 3288703019) (lf 5436448843) (lf 139104396091565)) (node (node (lf 11745222791) (lf 16107044899) (lf 11745222791) (lf 11745222791)) (lf 32439284424723) (lf 14430134419) (lf 16712130743)) (node (node (lf 13745439023113) (lf 136354877866086) (lf 13745439023113) (lf 13745439023113)) (lf 101717107974297) (lf 9150562459341049888920) (lf 3547567)) (node (lf 30239724216359) (lf 680003) (lf 9076870068535266394278) (lf 3342675))) (node (node (node (lf 10134560903) (lf 128652524994576) (lf 10134560903) (lf 10134560903)) (lf 26941189349415) (lf 43435743043599) (lf 8855513644349823500462)) (node (node (lf 114908697059465) (lf 138550143057966) (lf 114908697059465) (lf 114908697059465)) (lf 7852236853) (lf 14832803989) (lf 136905775554793)) (node (lf 32437539397643) (lf 1414163272303001642) (lf 16980353229) (lf 3162411)) (node (lf 127005338427527) (lf 56630687883271) (lf 136905372803303) (lf 3457383))) (node (node (node (lf 900812294652502150) (lf 131951596797976) (lf 900812294652502150) (lf 900812294652502150)) (lf 1071953480082866318) (lf 1071970524325265550) (lf 1085498367919587536)) (node (node (lf 14161436819) (lf 128655343566906) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828646) (lf 119311441748119) (lf 14020102025498824900700)) (node (lf 18143888220177) (lf 33539064438813) (lf 14765719760) (lf 3473719)) (node (lf 12416524455) (lf 1035945575865442438) (lf 1630362445917470762) (lf 3375473))) (node (node (node (lf 918828892453707914) (lf 138548935098396) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030849709) (lf 16174948557) (lf 8389566549)) (node (node (lf 10256777027746147745798) (lf 131955220676686) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1107986125593821334) (lf 14564384981) (lf 2015470)) (node (lf 417827) (lf 139100905906333) (lf 1892455) (lf 3195205)) (node (lf 90067113590792198824411146) (lf 15638012041) (lf 68727060930667) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 7315529805) (lf 1135037413930401964)) (node (node (lf 7600842263877932630150) (lf 16912449571) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 92484965266054652776169490) (lf 6241820755) (lf 1117028512710705334)) (node (node (lf 48932092846089) (lf 138554169589866) (lf 48932092846089) (lf 48932092846089)) (lf 136901614297241) (lf 1802450) (lf 3522833)) (node (lf 56628540203047) (lf 630857) (lf 9076870067985174806694) (lf 3473751))) (node (node (node (lf 13355835527) (lf 85772107743256) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 12322848423588720590862) (lf 62129454063665)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170901) (lf 48934106587207) (lf 136905641238713)) (node (lf 121508719730837) (lf 103916399648939) (lf 14832803997) (lf 3408175)) (node (lf 8486285992611741450374) (lf 127007486189767) (lf 136904835915945) (lf 3309929))) (node (node (node (lf 5033287691) (lf 10940022812) (lf 5033287691) (lf 5033287691)) (lf 3288719405) (lf 62127843434569) (lf 1085497268139327664)) (node (node (lf 117110136283283) (lf 13825065027) (lf 117110136283283) (lf 117110136283283)) (lf 101717107957911) (lf 135804116066455) (lf 139104664527069)) (node (lf 10805813401) (lf 8389107765) (lf 14497218720) (lf 3391803)) (node (lf 15637815465) (lf 7047028807) (lf 130307900334283) (lf 3482023))) (node (node (node (lf 43433863553039) (lf 12215148598) (lf 43433863553039) (lf 43433863553039)) (lf 132503030800529) (lf 14027399313) (lf 68727329169461)) (node (node (lf 12282175639) (lf 126458199326806) (lf 12282175639) (lf 12282175639)) (lf 3825655849) (lf 16711885015) (lf 8658034801)) (node (lf 1466531) (lf 1135011022027194524) (lf 1612345848116297766) (lf 3211591)) (node (lf 129204361732267) (lf 58829174300683) (lf 68726792478765) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 95667175669776) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 14832738507) (lf 16175194319)) (node (node (lf 44533509398543) (lf 11677491246) (lf 44533509398543) (lf 44533509398543)) (lf 837769598330101922) (lf 14564368595) (lf 66528306077753)) (node (lf 101715631349897) (lf 1116994424628740264) (lf 68725718556701) (lf 3195173)) (node (lf 88859811084653856798556166) (lf 1745101) (lf 62129454243881) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 100065759117336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 114912858300559) (lf 13577380161131920359472)) (node (node (lf 5570224147) (lf 131953610063926) (lf 5570224147) (lf 5570224147)) (lf 12685058197) (lf 52232641470487) (lf 1121531563521933496)) (node (lf 8117414157133615890572) (lf 12617998506) (lf 139103053717661) (lf 3522863)) (node (lf 3288670247) (lf 127008023109831) (lf 1080992019110232232) (lf 3441003))) (node (node (node (lf 9597722763) (lf 10469531676) (lf 9597722763) (lf 9597722763)) (lf 7583703087) (lf 132505178595533) (lf 203417436569682)) (node (node (lf 954862087519273109) (lf 15704342595) (lf 954862087519273109) (lf 954862087519273109)) (lf 135801968418983) (lf 1108004270018969750) (lf 139104597410012)) (node (lf 1319065) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3350935)) (node (lf 1400875) (lf 14027399367) (lf 129207851638955) (lf 3424627))) (node (node (node (lf 113809185431691) (lf 13825064995) (lf 113809185431691) (lf 113809185431691)) (lf 1080961229026295952) (lf 1728595) (lf 136905641074869)) (node (node (lf 14429642899) (lf 138552827412566) (lf 14429642899) (lf 14429642899)) (lf 66524279136281) (lf 136903762043033) (lf 3187075)) (node (lf 1384611) (lf 3825606689) (lf 128108608643239) (lf 3342667)) (node (lf 102816082649227) (lf 129206509478091) (lf 110016824868412175078228012) (lf 3375485)))) (node (node (node (node (lf 4764852231) (lf 113259361976336) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 14027432077) (lf 16040943791)) (node (node (lf 82209907429036952849072136) (lf 126455514972206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482805) (lf 14832836821) (lf 13872528070710125199448)) (node (lf 7969822186296669536392) (lf 1531963) (lf 2072797) (lf 3326245)) (node (lf 127005338443943) (lf 56630151028807) (lf 66528037642281) (lf 3342691))) (node (node (node (lf 110511187370119) (lf 117657945423896) (lf 110511187370119) (lf 110511187370119)) (lf 131403384971407) (lf 1071971074416656582) (lf 132507057856721)) (node (node (lf 12013707411) (lf 113262180548666) (lf 12013707411) (lf 12013707411)) (lf 31339772796967) (lf 12617996333166656798742) (lf 1121530463204868280)) (node (lf 1310862) (lf 4094124077) (lf 14832836817) (lf 3424565)) (node (lf 7046832169) (lf 1035945575865450695) (lf 59930565173291) (lf 3244397))) (node (node (node (lf 15944059559947) (lf 126454307012636) (lf 15944059559947) (lf 15944059559947)) (lf 3288670225) (lf 114912858284177) (lf 2007157)) (node (node (lf 47830433718279) (lf 117661569302606) (lf 47830433718279) (lf 47830433718279)) (lf 1107986675685277862) (lf 66526426882121) (lf 1139544861982818492)) (node (lf 10805813393) (lf 103916399599773) (lf 827491) (lf 3473729)) (node (lf 32438747488267) (lf 15638077641) (lf 1071986469458493610) (lf 3277173))) (node (node (node (lf 13892722831) (lf 15435874339) (lf 13892722831) (lf 13892722831)) (lf 3691421747) (lf 12470386349580669698066) (lf 136355885252788)) (node (node (lf 14429905047) (lf 16643981413) (lf 14429905047) (lf 14429905047)) (lf 3825541145) (lf 16711885001) (lf 3350935)) (node (lf 1482921) (lf 1441222253529661472) (lf 135805190037671) (lf 3457359)) (node (lf 6862972516324592599178) (lf 13893197963) (lf 132507057873069) (lf 3473789))))) (node (node (node (node (node (lf 548883) (lf 3441023) (lf 548883) (lf 548883)) (lf 4094009387) (lf 6241755211) (lf 132507057627309)) (node (node (lf 13892706439) (lf 16107462768) (lf 13892706439) (lf 13892706439)) (lf 3959873587) (lf 117661972979858) (lf 16577781975)) (node (node (lf 48930482233367) (lf 138553901154406) (lf 48930482233367) (lf 48930482233367)) (lf 136901614297269) (lf 14832787659) (lf 3383707)) (node (lf 56628003282983) (lf 811075) (lf 8781695141208057757862) (lf 3359063))) (node (node (node (lf 11208302727) (lf 131951059927056) (lf 11208302727) (lf 11208302727)) (lf 26941189349391) (lf 12322848423588720623686) (lf 1974385)) (node (node (lf 97317584773263) (lf 102266795671606) (lf 97317584773263) (lf 97317584773263)) (lf 93091568025198314593337364) (lf 16443416725) (lf 136905775554777)) (node (lf 1286173) (lf 1414163272303001626) (lf 14832738461) (lf 3244331)) (node (lf 127005875298439) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3506535))) (node (node (node (lf 900812294652559497) (lf 136349643374616) (lf 900812294652559497) (lf 900812294652559497)) (lf 1071953480082833550) (lf 1712209) (lf 1085498367919587504)) (node (node (lf 945853788350218387) (lf 131953878499386) (lf 945853788350218387) (lf 945853788350218387)) (lf 1396146674501828630) (lf 135804116164807) (lf 14020102025498824900668)) (node (lf 2214830105) (lf 68723570860077) (lf 120960776274080) (lf 3506487)) (node (lf 11342766217) (lf 1646665) (lf 1630362445917274154) (lf 3408241))) (node (node (node (lf 1171471) (lf 11677319203) (lf 1171471) (lf 1171471)) (lf 132503030849705) (lf 14027432081) (lf 8389566517)) (node (node (lf 10268893331) (lf 136353267253326) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 136903762043093) (lf 8658067577)) (node (lf 811043) (lf 851282596235411612) (lf 57731273482279) (lf 3227973)) (node (lf 90068884478223274941366282) (lf 8560262142083443769480) (lf 62129722712141) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 83572547584016) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 7315628109) (lf 1135039063399170220)) (node (node (lf 1187857) (lf 16912769148) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 7852433491) (lf 2039929)) (node (node (lf 119307280507029) (lf 136355548954736) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280857) (lf 1802442) (lf 3293463)) (node (lf 56628003266567) (lf 11953940565911115726914) (lf 1908841) (lf 3490135))) (node (node (node (lf 11208417415) (lf 10200834072) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 12322848423038629232654) (lf 13577380161132188991568)) (node (node (lf 1204243) (lf 12214640694) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 48934106587159) (lf 136905641107641)) (node (lf 990879889489035404) (lf 103366643826858) (lf 16980353229) (lf 3440943)) (node (lf 8486322021408760414342) (lf 113812943986823) (lf 136905372803273) (lf 3342697))) (node (node (node (lf 2885902347) (lf 95667980976156) (lf 2885902347) (lf 2885902347)) (lf 3288719401) (lf 44535523123217) (lf 7852548179)) (node (node (lf 954848893111279762) (lf 14362001475) (lf 954848893111279762) (lf 954848893111279762)) (lf 135802102669491) (lf 1108004270019068102) (lf 139104664527037)) (node (lf 10805813393) (lf 4094009373) (lf 120960776274080) (lf 3440955)) (node (lf 15637881001) (lf 5973352521) (lf 130307900334251) (lf 3539313))) (node (node (node (lf 43433863536651) (lf 12482723875) (lf 43433863536651) (lf 43433863536651)) (lf 797232803100295312) (lf 132505178546321) (lf 112434676557187076642734132)) (node (node (lf 14429659287) (lf 128657222615126) (lf 14429659287) (lf 14429659287)) (lf 3825655833) (lf 14564384921) (lf 1056889)) (node (lf 1859747) (lf 4094107697) (lf 1612345848116068390) (lf 3342663)) (node (lf 102815948431499) (lf 12175202411205714526218) (lf 68727060930637) (lf 3539321)))) (node (node (node (node (lf 89070240874630) (lf 100065222246416) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 15906480331) (lf 16175194287)) (node (node (lf 82208726765350394861289480) (lf 113261375242286) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 819754100241744018) (lf 14832804051) (lf 66528305946681)) (node (lf 6789122479188201341064) (lf 1116994424628740248) (lf 68725718491165) (lf 3227941)) (node (lf 88859811120682653817520134) (lf 14228750536) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 97318524510351) (lf 114912858267791) (lf 132507192107217)) (node (node (lf 5570256915) (lf 136351656640566) (lf 5570256915) (lf 5570256915)) (lf 16443220149) (lf 47834326425623) (lf 1121531563521802424)) (node (lf 10805764239) (lf 12550815914) (lf 139103053652125) (lf 3211569)) (node (lf 3825541159) (lf 118211393151111) (lf 1117020816129196200) (lf 3457387))) (node (node (node (lf 11476787339) (lf 113260167282716) (lf 11476787339) (lf 11476787339)) (lf 62125695688721) (lf 114912858316945) (lf 203417436569650)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (lf 135801968418967) (lf 1108003719927611542) (lf 139104597409980)) (node (lf 1319057) (lf 68723570745373) (lf 128658297348258) (lf 3375425)) (node (lf 32438747504683) (lf 14564270279) (lf 1071986469458690250) (lf 3473779))) (node (node (node (lf 9731956871) (lf 13825761358) (lf 9731956871) (lf 9731956871)) (lf 1080961228892078224) (lf 5839167571) (lf 139104664330421)) (node (node (lf 118209782145171) (lf 15435874405) (lf 118209782145171) (lf 118209782145171)) (lf 3825639449) (lf 16711885013) (lf 3227907)) (node (lf 1417379) (lf 1441184869865881632) (lf 131407277777095) (lf 3359055)) (node (lf 129205167055019) (lf 15772262603) (lf 110016824881924623227781164) (lf 3391869)))) (node (node (node (node (lf 2617434119) (lf 117657408552976) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 15906611405) (lf 16040911055)) (node (node (lf 82209907429036952849055752) (lf 128654538260526) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094074931) (lf 16443449557) (lf 13872528070710125199416)) (node (lf 7969822190145161576584) (lf 33539064487979) (lf 1810589) (lf 3162407)) (node (lf 127005875314855) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3359079))) (node (node (node (lf 92919001391241) (lf 10201374744) (lf 92919001391241) (lf 92919001391241)) (lf 131403384938639) (lf 936862535504150670) (lf 132507057856689)) (node (node (lf 14161191059) (lf 117660227125306) (lf 14161191059) (lf 14161191059)) (lf 31339772796951) (lf 12617996332616565440534) (lf 2072701)) (node (lf 10738647182) (lf 4094124061) (lf 14832836769) (lf 3359031)) (node (lf 7046897705) (lf 963883583378350214) (lf 59930564976683) (lf 3309933))) (node (node (node (lf 24740957921293) (lf 128653330300956) (lf 24740957921293) (lf 24740957921293)) (lf 7583703081) (lf 16174948559) (lf 8389599349)) (node (node (lf 47832447000599) (lf 13825253454) (lf 47832447000599) (lf 47832447000599)) (lf 1107986675685277846) (lf 66526426882073) (lf 1056863)) (node (lf 10805780625) (lf 139100906021037) (lf 860261) (lf 3522881)) (node (lf 58827831894059) (lf 14027399305) (lf 1062978719843958954) (lf 3309941))) (node (node (node (lf 11745222795) (lf 15436374118) (lf 11745222795) (lf 11745222795)) (lf 32439150206995) (lf 14430150867) (lf 138554908508340)) (node (node (lf 118209782145159) (lf 16912449637) (lf 118209782145159) (lf 118209782145159)) (lf 8120639529) (lf 14564270233) (lf 3416479)) (node (lf 1482925) (lf 1441222253261226016) (lf 127008828350631) (lf 3490127)) (node (lf 8633859947400709554314) (lf 15772246155) (lf 139104127639757) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473791) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7315234859) (lf 7315497035) (lf 139104127393965)) (node (node (lf 113811198697607) (lf 16643981347) (lf 113811198697607) (lf 113811198697607)) (lf 3691405331) (lf 1744981) (lf 16577781943)) (node (node (lf 48929945346057) (lf 131957099724906) (lf 48929945346057) (lf 48929945346057)) (lf 101717107875993) (lf 14765670602) (lf 3227913)) (node (lf 56628540153895) (lf 598083) (lf 9076843046387410583718) (lf 3408215))) (node (node (node (lf 10134610055) (lf 136349106503696) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 12322785372643846045710) (lf 62129722695761)) (node (node (lf 114910844690577) (lf 12214362166) (lf 114910844690577) (lf 114910844690577)) (lf 12416622771) (lf 1761367) (lf 136905775456473)) (node (lf 85837127663781805736230924) (lf 1414163272302936090) (lf 16980353181) (lf 3309867)) (node (lf 6715398561535624495238) (lf 98531217821732469624815622) (lf 132506789404841) (lf 3178857))) (node (node (node (lf 1812062219) (lf 138548666662936) (lf 1812062219) (lf 1812062219)) (lf 1071952929991475342) (lf 62127843434573) (lf 1085498367919390896)) (node (node (lf 29139004497941) (lf 136351925076026) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501730326) (lf 118211661586583) (lf 14020102025498824769596)) (node (lf 2214830097) (lf 68723570860061) (lf 14765719712) (lf 3522871)) (node (lf 15637749927) (lf 5436416071) (lf 1630361895557480490) (lf 3441009))) (node (node (node (lf 43431850270731) (lf 11678277678) (lf 43431850270731) (lf 43431850270731)) (lf 132503030849681) (lf 132505178579089) (lf 7852433461)) (node (node (lf 100615582834835) (lf 138552290541646) (lf 100615582834835) (lf 100615582834835)) (lf 3825655861) (lf 119311441764505) (lf 8658067569)) (node (lf 1368227) (lf 1135011022429913244) (lf 57731273252903) (lf 3293509)) (node (lf 90068884532266470469812234) (lf 1663051) (lf 62129722712109) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 85771570872336) (lf 1204363) (lf 1204363)) (lf 7315234829) (lf 7315496973) (lf 16175194347)) (node (node (lf 26940249612303) (lf 100067235512366) (lf 26940249612303) (lf 26940249612303)) (lf 102816485367955) (lf 6241853525) (lf 70926621122649)) (node (node (lf 101715631349911) (lf 138554572243056) (lf 101715631349911) (lf 101715631349911)) (lf 136901614182553) (lf 1720522) (lf 3391773)) (node (lf 56628540137479) (lf 1679561) (lf 66528037642343) (lf 3539287))) (node (node (node (lf 13355901063) (lf 10939990040) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 114912858300615) (lf 13577380161132188991536)) (node (node (lf 1812127763) (lf 126456051843126) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 52232775721031) (lf 136904835801273)) (node (lf 990895282853224596) (lf 103366643826858) (lf 14832738461) (lf 3457327)) (node (lf 8486322024707295297670) (lf 127008023060679) (lf 136905372803241) (lf 3359083))) (node (node (node (lf 5033385995) (lf 100066027552796) (lf 5033385995) (lf 5033385995)) (lf 62125695688745) (lf 62127843434513) (lf 7852548147)) (node (node (lf 954862087250813074) (lf 827459) (lf 954862087250813074) (lf 954862087250813074)) (lf 101717107859607) (lf 972895731106496662) (lf 139104664395965)) (node (lf 1319069) (lf 8389107757) (lf 1859683) (lf 3522875)) (node (lf 15637749897) (lf 7047094345) (lf 130307900137643) (lf 3359091))) (node (node (node (lf 43433863536647) (lf 12483584058) (lf 43433863536647) (lf 43433863536647)) (lf 1080961229026328744) (lf 16174948497) (lf 139104933028053)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 8120639543) (lf 136903762043081) (lf 1056881)) (node (lf 368681) (lf 4094107681) (lf 1612345298024710182) (lf 3162443)) (node (lf 129205167038635) (lf 12175328511995280900106) (lf 68727060930605) (lf 3187075)))) (node (node (node (node (lf 1543626759) (lf 102264245534736) (lf 1543626759) (lf 1543626759)) (lf 12685025453) (lf 14832771277) (lf 16040943847)) (node (node (lf 82209907356971112272592904) (lf 117659421818926) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 837768498751226002) (lf 16443416787) (lf 70926621024345)) (node (lf 7969714099905612644488) (lf 1116994424628641944) (lf 1810645) (lf 3260709)) (node (lf 100617059377319) (lf 1630279) (lf 66527500754985) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 10201096216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524477583) (lf 113813078204559) (lf 132507192107185)) (node (node (lf 5570453523) (lf 138550679928886) (lf 5570453523) (lf 5570453523)) (lf 9002857885867424759956) (lf 12617996333166656897094) (lf 9187586568371679461560)) (node (lf 10738647182) (lf 1548349) (lf 6376054863) (lf 3195187)) (node (lf 7046766631) (lf 127007486173319) (lf 1117024664621220008) (lf 3539307))) (node (node (node (lf 13624270987) (lf 117658213859356) (lf 13624270987) (lf 13624270987)) (lf 3288702993) (lf 14027448521) (lf 203417436438578)) (node (node (lf 30238247673875) (lf 16643981379) (lf 30238247673875) (lf 30238247673875)) (lf 135801968320663) (lf 1777753) (lf 139104597278908)) (node (lf 88521223381137) (lf 95509714816837451367415836) (lf 15436898466) (lf 3408193)) (node (lf 58827026571307) (lf 15638012103) (lf 1071986469458690218) (lf 3506547))) (node (node (node (lf 96216999387271) (lf 14362001443) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 5704933395) (lf 138555110105300)) (node (node (lf 12282159239) (lf 15704342629) (lf 12282159239) (lf 12282159239)) (lf 8120639541) (lf 14564368537) (lf 3293443)) (node (lf 1482915) (lf 1441222253529727024) (lf 135805324288199) (lf 3408207)) (node (lf 129204361715851) (lf 13758980235) (lf 139104396091627) (lf 3416479)))) (node (node (node (node (lf 4765048839) (lf 9664503824) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 14832738445) (lf 16040911023)) (node (node (lf 114908697059469) (lf 131953073193006) (lf 114908697059469) (lf 114908697059469)) (lf 7852171315) (lf 14564368533) (lf 13872528070710125068344)) (node (lf 7969822190145161560200) (lf 33539064422427) (lf 16980353237) (lf 3211559)) (node (lf 100617059360903) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3408231))) (node (node (node (lf 756688309946753158) (lf 126454038577176) (lf 756688309946753158) (lf 756688309946753158)) (lf 792729753094504590) (lf 1071971074416656526) (lf 132507057660081)) (node (node (lf 12013723795) (lf 12483076154) (lf 12013723795) (lf 12013723795)) (lf 31339772698647) (lf 119311441748167) (lf 68727329366077)) (node (lf 1228942) (lf 8389107771) (lf 14832771233) (lf 3408183)) (node (lf 7046766601) (lf 1035941177416278150) (lf 58830516477995) (lf 3342701))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 7583703057) (lf 14027448465) (lf 8121131093)) (node (node (lf 47832446984211) (lf 126457662455886) (lf 47832446984211) (lf 47832446984211)) (lf 9076626847213796245654) (lf 66526426865689) (lf 25636634718)) (node (lf 319523) (lf 139100906021021) (lf 893029) (lf 3547567)) (node (lf 58827026554891) (lf 15638143177) (lf 1071985919098699946) (lf 3342709))) (node (node (node (lf 13892706443) (lf 15704342563) (lf 13892706443) (lf 13892706443)) (lf 3959857203) (lf 118211795902611) (lf 16712130791)) (node (node (lf 7896026202252887867526) (lf 128658296356966) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 8120639513) (lf 16711884953) (lf 3449251)) (node (lf 98967590600866) (lf 581699) (lf 135805189808295) (lf 3539279)) (node (lf 8633913990596238000266) (lf 1053955576194228362) (lf 139104127639725) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204a489c55f0be5 0x15a248ac25f04a6 0xe5248bc37f070a 0xf4c21f491987b2) (w 0x2454319491b8886 0x1e76400879c923b 0x1fa4396491f8eaa 0x248e40087549243)) (q (w 0xdf43aec7030eb9 0x249e3f487e6924b 0xdf434e89298eb2 0x1f9c3f487c69257) (w 0x24b612f837c8fcf 0x1ca2278c4f10729 0x163c34d492f9002 0x1c143ff86de9263))) (q (q (w 0x24d640087e29267 0x1d2249bc8010ffd 0x1c043d147499002 0x1f8a49cc56f0f47) (w 0x24ee36f8937926e 0x1ca249ec7e30d39 0x24d439e47299246 0x24fe1fc8506926b)) (q (w 0x24624a0c1c70b6d 0x251622089438822 0x251e3ff88010f85 0xe524a4c6df0c66) (w 0x1eea22ac45508b6 0x116e2f987150fc2 0x8aa2f9c1f5048d 0x24bc3e1494b8316)))) (q (q (q (w 0x253e129837c929b 0x217a404c8090dbd 0x6041714951867a 0x25164a2844292a7) (w 0x8b248ec58f1239 0x1a64319495583ba 0x25660aa813c92af 0xb0a4adc0fb027d)) (q (w 0xcfc1bb495d85de 0x94c115872912bf 0x93c2cd862e92c3 0xf4c1ec84d2849f) (w 0xefc229839492c7 0x1d243aa496587a6 0x25a62fb864292cf 0x151c2a484931285))) (q (q (w 0x160a4b5c50d0a16 0x13cc35c496d8342 0x25c634486e292df 0x152a4b9c5f70ba9) (w 0x11742a5497589fa 0x25e634286e292ef 0x4f24bdc0ed0271 0x3b4455497d81da)) (q (w 0x236a4bfc13901d6 0x22409d49818112 0x261643c80149307 0x261e44780891151) (w 0x1dea4c4c7050fe5 0x11a42a5477b8f96 0x1df63ca877c9317 0x1bfc3a0498d8e62))))) (q (q (q (q (w 0x1fd43fb87568dff 0x1d2a4c8c37b131f 0x223400a49938fee 0x21be4378014911b) (w 0x1c6c1c686fb0ed1 0x265e22b8394932b 0x151c2a5852d0a52 0x266e1d9843a9333)) (q (w 0x1b7a4cec519132d 0x11442a44805900a 0x13f427b83950a5a 0x14a41ca499f9332) (w 0xfc428649a18a5a 0x13c24d2c5231347 0x146c4b544e789ce 0x269e380872e89e3))) (q (q (w 0x1fca4d4c75b045e 0x11441ca49ab925e 0x26be400873c935b 0x1d524d8c9290d3d) (w 0x26d616389b3935e 0x141a4dbc68905b9 0x26e628d85491286 0x1e123c4c7e90f11)) (q (w 0x26ee3f187859002 0x201a435c86b0029 0x1cbe36f872f0f96 0x1c0c39949bd845e) (w 0x23c24dfc22f0e67 0xb8a4e0c8ab05de 0xa1416449c38342 0x271e3fb87f4938b)))) (q (q (q (w 0xe524e4c089027d 0x1fc09d49cb8a2e 0x273e0448242939b 0xe3243cc87902fd) (w 0x1bec38d49d18ec2 0x1f4432b46fb82e2 0x304285471b8dfa 0x275603e813a93a7)) (q (w 0x13424ebc0e50271 0x5ac17149d98906 0x7d412049db82ce 0x277e03e813e93bb) (w 0x1b8a4f0c1f50bb5 0x116c0b849e38c42 0x27964c9873e88b7 0xdea4f3c2850649))) (q (q (w 0x3c409c49e99352 0x27b628d850a93d7 0x150a3bac8010ee9 0x16b44d0839508c6) (w 0x27be35a86b90cde 0x23aa4f8c6ed11e1 0x1e2a4f9c8ef0b46 0x26d41ba49f58f46)) (q (w 0x1d06490874093ef 0x1de2490c5a51341 0xcf443149f98fd2 0x248c3ff49fb867e) (w 0xd44491c6df06f6 0x230419e885a93fb 0x21341a888a293ff 0x280e2c7856c9403)))))) (q (q (q (q (q (w 0x52433c8670029 0x524edc68913b6 0x7cc121487590ea 0x1922503c081140b) (w 0x59c0d5496592ca 0x19141ed85b48357 0xab414b4a098c8e 0xf641ef86489417)) (q (w 0x283e38087c8941b 0x1f8c3d7c8010f5d 0x18b43f386a09423 0x28561db84409427) (w 0xc5618b817b0629 0x1b1218bc25106f9 0x26a41be45bb8b76 0x1f4a50bc6dd04a2))) (q (q (w 0x20043e74a198fd2 0x4e250ec7551437 0x5f41894a1f8296 0x104c1ff4a2182f2) (w 0x224511c50b0a1e 0x289e1488330944b 0x9b2514c65d0d8d 0x263c1bc4a2b8392)) (q (w 0x285a517c6c7145b 0x1ebc3f94a318316 0xe5251ac5c11467 0x1fdc39f4a3788fa) (w 0x26243e74a398fa2 0xa141a386550d8e 0x1f8c35049898dba 0x178c2c78a129477)))) (q (q (q (w 0xabc1984a138dba 0x271c3f24a3d854e 0x28fe0a0813a8fcb 0x4fa520c75506f1) (w 0x259c1924a4381aa 0x84c0fe4a4586f2 0x1fc523c331066a 0x292e3f786f09493)) (q (w 0x29360b880070e22 0x1a72527c1d703be 0x197c34f4a518b1a 0x22ec03d881694a7) (w 0x295e219864894ab 0x288a52cc7f70fa1 0x28e41624a5b8906 0x12c41624a398caa))) (q (q (w 0x1bf43f1873f0d3e 0x1b743e787d10e0a 0xb1449a869e8963 0x12c432b84b30952) (w 0x19fc47844b18dba 0x12ce47988eb0cba 0xc5a39fc1dd0461 0xa4452447cf8eaa)) (q (w 0x1f443fb879e926b 0x29261f080408fa3 0x2976481868511e1 0x297433f868111d5) (w 0x297e3aa837a94bb 0x2986116872906f5 0x298e36e8251067e 0x1bc40034a6583ba))))) (q (q (q (q (w 0xf4c1e046f18de6 0x110c21f86870de7 0x2400783fb01fe 0x271c3e24a678dc2) (w 0x299e533813e94d3 0x4fa535c02f0881 0x197432b49d393a6 0x29be142832294db)) (q (w 0x1bf639586fd0e96 0x1bce22186f3087d 0x7fa538c5510b8d 0x1fdc3954a738422) (w 0x9123a5c74b14eb 0xb1253bc24714e6 0x1c1439e8a79850a 0x1cf61bc87058eaa))) (q (q (w 0xbb436e8a7b867e 0x59c0b4824694fb 0x1b8453b4a7f8dc2 0xbbc4224a7794fe) (w 0x59c0d44a8185da 0x231c0ee88a08353 0x2a16177888e9507 0x171a543c0590a1d)) (q (w 0x11641ca4a339466 0x1c0e381874e9513 0x1d3e46d868111c9 0x15ba545c2ef11c9) (w 0x5b42ab4a8d8316 0x2a46128822e951f 0x2a4e0e985e10bad 0x2a5602a80570bbd)))) (q (q (q (w 0x12c6142865d0961 0x1a8254bc2ef06f9 0x17dc2eb4a998b1e 0x1c06380875a9537) (w 0x291254ec65b0da5 0x1f22522c6dd067a 0x1f261be87018e02 0x2a7e32d83370dad)) (q (w 0x1b4a522c2851489 0xa1432c4aa18bee 0x2a9607581389547 0x155a553c67f0aad) (w 0x1d541be4aa98d0e 0x2ab64d085069557 0x143a557c4c9027d 0x127433d4ab18906))) (q (q (w 0xde44d982c49567 0x2ade293850a956b 0x2a7255cc58d07c9 0xc8a54ec6530bc2) (w 0x1f2c3da49e593ca 0x1b6415a86d28f6b 0x84c10b82429577 0x2afe0e08242957b)) (q (w 0x91c0e0802d0359 0x19ea560c6e10486 0xad433d4ac3855a 0x1ec2562c6d90da6) (w 0x13242874ac78fee 0x125c2424ac9827e 0x2b3622c84409597 0x2972567c63f0c11))))))) (q (q (q (q (q (q (w 0x178436c4ad18aa2 0x1f4c3f487b295a7 0xc8a3e9c6530b82 0x16943214ad58e06) (w 0x25364a6822c95af 0x1ec256cc1810b09 0x178432147b194ea 0x2b6e25086d894eb)) (q (w 0x1d843c0c7ef0f01 0x2b7e1c6847b15bb 0x8b2570c58d0ad1 0x1fbc3b74ae384a2) (w 0x1dbe1c683ed0ec2 0x2672572c65d11cd 0x151c2a5899d8a2e 0x2ba622e854295cf))) (q (q (w 0xfe42874aeb8a36 0xcd40b48a4695db 0x2bbe1f080aa948f 0x2092496c6dd1259) (w 0x1a82578c89f04a2 0x94c5784af389ba 0x24545784af58442 0x2a6636e8a9895e3)) (q (w 0x4fa57bc5e30d91 0xe5257cc085005a 0x2bee27184e907e2 0x134457ec3d5077d) (w 0xea42694aff89aa 0x178c3184b0189d2 0x2c163f487a09607 0x2c1e30e83b30885)))) (q (q (q (w 0xe524cdc61d1335 0x14642834b098a32 0x2c3624d83949617 0x2c3e0448621087d) (w 0x9d2588c4130a15 0x72c2da4b1382fa 0xe5258ac6430c8e 0x13a41ca4b17893a)) (q (w 0x85c1b24b1989c6 0x2c7630986e29637 0x152258fc3b509a9 0xf4c1ca4b21829e) (w 0x2c8e2a184d30822 0xe523a0c7410455 0xf541ca4b2589f6 0x2ca658c84ce964f))) (q (q (w 0x2cae3648a690c5d 0x2ca2596c1790631 0x2a3a597c4130a0a 0x2c622eec5dd0c2e) (w 0xac433e4b318a32 0x2c22599c6b10d72 0x137434f4b358a2e 0x9c259cc65d166f)) (q (w 0x1702138c27302f2 0x26bc3e14273953a 0x163432d86b0953b 0xb942c686b89677) (w 0x1ad40e685b2967b 0xff42874b3f8d62 0x2d0e1fc843a9683 0x28d636e8a350d91))))) (q (q (q (q (w 0x26b25a2c5650c5d 0x26ac36449ad88ae 0x1b740ee85e3045a 0x188404484429357) (w 0x2d260e181aa968f 0x525a5c2e305ba 0x292c3b0482f905e 0x29323b0c38d000e)) (q (w 0x151a525c2790506 0x2d3e2688b4d892a 0xe520b9c1730029 0x1b845994b5188d2) (w 0x2d56038813a96a7 0x2d5e2a584170a8d 0x2d661c783930a06 0x2d6e43a85371309))) (q (q (w 0x192a4cac99502e1 0xf642a34b5d8492 0x2d8628d8b5f8a92 0x12125b1c49d0da5) (w 0x14dc4764b658926 0x14dc40d4b6791c2 0x14dc44b4b69903a 0x14dc4714b6b912a)) (q (w 0x1c141be4b6d91de 0x9445b54b6f8dba 0x2dc6578861316d2 0x184c40d82511129) (w 0xbb44184b7395e2 0x62c41f4b75911e 0xb141648b7505da 0x2de60aa813a96ef)))) (q (q (q (w 0xad41b54b7b80e2 0x30407f4b7d8d9e 0x2e061ea83bc96ff 0x148c5c1c3f50a19) (w 0x2e160a989d68a47 0x1b5a5c3c6191685 0x73435a4b898a36 0x26cc1be4b8b8d62)) (q (w 0x2c4428749b3858a 0x1b7c49b869e9623 0x155a5c6c65d126f 0x13ac26845578d0a) (w 0x2e4610e86d2971f 0x2e4e374835106f1 0x26c637689b106f1 0x150c2a3815b08e1))) (q (q (w 0x182a5cac3930722 0x178c2e04b97883a 0x2e6e2d186489733 0xe525cec67f0d65) (w 0x19225cfc4fd09ee 0xdf435082490b1a 0x13d45924ba185fe 0x2d462318b50964b)) (q (w 0x19243218219172d 0xab415a832e9747 0x2a40108042974b 0xecc26a40438156) (w 0x2afe55f82468153 0x17f42ea4ba78c42 0x4f25d5c3f31753 0xcdc1994bad82a2)))))) (q (q (q (q (q (w 0x2ec60e081aa975f 0x200a5d9c8030dbd 0x1b7c3fac7f50fee 0xe325dac6c31007) (w 0x87c09947698ed2 0x2ee63f986c4976f 0x1ac25ddc98f0d91 0x50409c4bbd8c76)) (q (w 0x1e363ca878c977f 0x1e5636f87f50d91 0x4ec09f815301fd 0x2f060a985468feb) (w 0xca45e1c7031015 0x1d7c3a34bc58dbe 0x1b7c162880b0e8f 0x2f2602b813a978f))) (q (q (w 0x2f2e06e82f3178d 0x18b25e6c3471099 0xbc2684bcf888a 0xac21d4bd1899a) (w 0x2f5622e8bd3887e 0x15225ebc1530271 0x13325ecc4450282 0xf025edcbd1077e)) (q (w 0x150a5eec43b17a6 0x24ec4984bdf89d6 0xb7401681aa9277 0x10642a14be185b6) (w 0x2f961ca8be3883a 0xe545928497167d 0x251e4a386de97cf 0x15a25f4c15d1061)))) (q (q (q (w 0x5744094beb8b1e 0x2fbe06082dc97db 0x16ac2c181c30d71 0x2fce0ce858297e3) (w 0xef23b2c7650719 0x2fd62c085830062 0x25062c089410b15 0x1ac25fbc5a30d61)) (q (w 0x28041bc4bf9892e 0x2c2e1fa8b0a97f7 0xe325fec1c70b65 0x5141bc47678ece) (w 0x6dc2d04bff85fe 0x2f6a600c5690ade 0x2b741c64c0389d6 0x2f0e5e186de95bb))) (q (q (w 0x301644d893b113d 0x2472603c60f1629 0x1b7c3ff88010f86 0xc923ffc89f1136) (w 0x2fb42a248019786 0x1e822a2c445089e 0x1b4c45147a193f2 0x152424d854a93f3)) (q (w 0x2fb62c6869a9787 0x190a604c3b30999 0xbfc4d84c0b8b46 0x303e1cb842a981b) (w 0x1552608c2ed06f9 0x5ac14b455582da 0x69e0b381a6852f 0x15620d7c167035d))))) (q (q (q (q (w 0x5ac14a455982da 0x7ee0b481fa852b 0x7f20ffc16903fd 0x59c0d641fd82d2) (w 0xa660b58298835b 0x282a149c16b0525 0x5b45534a0b82d6 0x29ce0b48a72954f)) (q (w 0x155a554c16d1551 0x19fc5fb455782da 0x2a634280a897ef 0x24c20f2c16103c9) (w 0x15742ce49318dd6 0xe9e1bf83a68b3b 0xfb21f7c38107dd 0x5840f343ed8702))) (q (q (w 0x167e2ae859e83cf 0x19b22d0c55d0b41 0x58c145466d8ac2 0x6460af81908517) (w 0x17c22fac55f0be9 0xe0c23d45f18abe 0x78e0b081e288f7 0x64a0cac15f0329)) (q (w 0xdfc1d2419382be 0x154e0b28552874b 0x93a503c621140d 0x29fc560424f8dd6) (w 0x299e03f8a6694ff 0x2e52560c67f17e1 0x1bbc4b04b958a56 0x293e0b08a4e92c3)))) (q (q (q (w 0x24d24fec6e913f9 0x1bdc00349358026 0x1be637c80068def 0x5c2003c6f5000d) (w 0x1c4c0b846f58e22 0x1c4e38a81708e23 0x5c238ac71702e1 0x1ce415241718e32)) (q (w 0xa9639d82a48e2f 0x14e21c6c7630719 0x202c36f45398f22 0x1b7e40386de8e33) (w 0x1c5a387c7f70e1d 0x1fa415247178fee 0x1c263e58708854b 0x1e5a385c75f0e15))) (q (q (w 0x1fbc38e47398fde 0x1c8e3f787228e3b 0x1c4239bc7f10e6d 0x1fc41c647118fe2) (w 0x1c1e3f08706871b 0x1c4a003c7e1000d 0x1f843b247138fc2 0x1c563e087148e77)) (q (w 0x1bda386c7930e19 0x1e4c3b346f78f26 0x1be63a986f88ebf 0x520b3c1670029) (w 0x5b400a417782ee 0x5a60b4801482db 0x520b5c16b0029 0x21f400a417582ea)))))))) (q (q (q (q (q (q (q (w 0x1d8e44280148ea7 0x523b2c84b0029 0x220400a47679112 0x5640880148f23) (w 0x5fa006c00d02fd 0x4c0bf40118022 0x156c1c285528027 0x154e24b8ac282ff)) (q (w 0x2f523c9c419159d 0x1ba44af47978c26 0x1f2e375891c8f83 0x15a23f0c0891269) (w 0x13643af47e993ea 0xe5c21d44d989b6 0x1fc60a988308fdf 0x8640bc85b50c91))) (q (q (w 0x1fde58a85b58c16 0x18bc362836d0d39 0x24cc50789c70fc6 0xb8a403c6df1766) (w 0x340b5480b8052 0xcf41bc48118022 0x21f620e86469097 0xdf2440c3cd1329)) (q (w 0x1f94498488585fe 0x16542cb89949113 0x247601380fe8b2b 0xb8a49acbcd0d8d) (w 0x3045a5495f9692 0x3c52349f58016 0x2b3e49987549587 0x18c25a4c75d06f5)))) (q (q (q (w 0x1c043184bcd928e 0x1a7c4dd84b897ab 0x150c0a985029377 0xfc45ee4bf18a92) (w 0x30563a382c49827 0x1b8a60bc6011629 0x18443714c198c3a 0x192410c860a9837)) (q (w 0x1ed436f4c1d8c86 0x307e44e889f1732 0x1b5c610c21d0c11 0x309648a86309847) (w 0x1bea613c44508be 0x28041bd4c29869e 0x14c0964c2b922a 0x1c041bd4c2d8276))) (q (q (w 0xbfc1bc4c2f867e 0x20c426e8ba09863 0x30d650786309867 0xdea61bcacf06f9) (w 0xacc0674c399776 0x4e409681310172 0x30ee0ad8548819f 0x7f261ec52f08ca)) (q (w 0x2f541bd4c3f80aa 0x204c48a8351089e 0x30da5eac14102aa 0x24a43504b7596ea) (w 0x344334c4186fa 0x4da621c0110026 0x7644ca4c4581aa 0x227c2f18794988f))))) (q (q (q (q (w 0x178c5e64795913a 0x31265788922979b 0x5040aa814f1402 0x3136239850a9897) (w 0x1a603483a10855 0x1b1a1d0c6170dc5 0x3744dd4c4f9006 0x314656783789377)) (q (w 0x1b8a629c347189d 0x125c36b4c558c32 0x316610a860c98af 0x2e3262dc5d50bbe) (w 0xbcc4dd4c5d85fe 0x1b5c19b8c509377 0x317e32d865298a3 0x228a630ca590ca5))) (q (q (w 0x1a1c3714c5198a2 0x1ef2632c61118c7 0x16723dec5f10ebe 0x25e2633c7110f52) (w 0x31746284c698c22 0xfe42864c5185fe 0x874636c60918d7 0x185c6314c6f8da6)) (q (w 0x31ce03a813c98e3 0x15444988a111731 0x124c2854a118cba 0x31de1f3850c98eb) (w 0x18642214c79884a 0x11f42854c7b87f2 0x31fe4e5850a98fb 0x54c41884dd18a1)))) (q (q (q (w 0x5041ca8c7f092e 0x225a628c9cb0a8e 0x272c1ca8c5118fa 0x11142a44c519142) (w 0xe5463a8c5098ff 0x54c4be4c519396 0x27e62f089f892fb 0x283c34f8c270cba)) (q (w 0x24b43ac875b124e 0x204c44f82ff09ba 0x54c0aa8ae91062 0x125c23e889716d6) (w 0x151c2a181410a16 0x320e07b813c9903 0xe546288c751901 0x1fc2628c8a11396))) (q (q (w 0x1d5419f837905fe 0x31123f8c1411266 0x19744514c8180ca 0x17bc2f68994990b) (w 0x17a42f58994990f 0x322e4e386c49913 0x323617f833f1361 0x18b2606c3511819)) (q (w 0x272c2a34c8f928e 0x32461ca8c5109ea 0x142c5fcc63917f1 0x13d42a184711927) (w 0x2f9c2834c958dc6 0x1b4a5f3c61d0862 0x325e3378c239846 0x21343168b9313f1)))))) (q (q (q (q (q (w 0x325431c815b113e 0x150c22281410dc6 0x163435a82e51396 0xe5462884f50d62) (w 0x125c49987550f86 0xe544e58c910a16 0x2ba45f3854293f3 0x1b4a5f3c39509ea)) (q (w 0x2f9c3714c918cde 0x31444e589f917cf 0x11cc1f3850693f3 0x1df425e8425192b) (w 0x37440288090f12 0x22541ce8bc11062 0x226c27a8543088a 0x225c341888f0cfe))) (q (q (w 0xfe462d4c998d02 0x22742f18c2698b7 0x1af449987c318b6 0x31bc36b4c27913e) (w 0x2ba461388a30cde 0x27e43708aa71932 0x314427a89cb0a86 0x168c5fa49f9872a)) (q (w 0x31be2fd8644984f 0x1b1c172865b0d69 0x326e19f89229933 0xdf464ec7010c65) (w 0xe5463e8b6a993f 0x327664e837a9943 0x31444fc8be71941 0xfe45234be79396)))) (q (q (q (w 0x26bc5bb850d04ee 0x24b45b787551122 0x20c448a82ed01ba 0x223c44b815314ce) (w 0x2f9c33f86830d02 0x2ba422f889f1026 0x151c2a181411942 0x272c62884f513f2)) (q (w 0x30c4fa49f9872a 0x2454442883093eb 0x1b62442c14102b2 0x56c4424b77856a) (w 0x4e4086812c97cf 0x4ec032842c9943 0xe9e00d83a69947 0xe52652c0ed09a1))) (q (q (w 0x1b64299c5330a6a 0x329e3ae877e8a6b 0x2d8a654c6fb0f7d 0x32ae5628b638936) (w 0x166c31981b90d39 0x32be2f186c2995b 0x29d22f8c7bb0be1 0xf4c3214a758b1a)) (q (w 0xf6c3224cb187ae 0x3b42694cb38c8e 0x10a41d38424996b 0x12ec00b842c874f) (w 0x3bc2694cb7873e 0x32ee20a83fe9973 0x2b1265ec065026d 0x32fe28586d3092e))))) (q (q (q (q (w 0x223c660c68705b9 0x35432b8277057a 0x301449b82bd85ca 0x2dc23d4cc38972) (w 0x1752662c6550ca6 0x25a2663c5f907ea 0x10142e049698c1e 0xaf425c4cc9881a)) (q (w 0x332e03386f8857b 0x1332666c6fb0f59 0x2b746624ccf875e 0x32be32e8cae95bb) (w 0x160a668c3fd0a19 0x7f2669c58b07ae 0xe8266ac33506ba 0xee42694cd78d0a))) (q (q (w 0xaa414a4cd98d0a 0xcd466ec33319b7 0x33861d8839499bf 0x338e1ec83df12d1) (w 0x2e0a672c1f90665 0xd143624b838a32 0x1e6c26c86fb0bda 0x195c0bf827f0f32)) (q (w 0x32b41ce84ab0ca6 0x13744188545084a 0x2194449889909ae 0x314c42643458cba) (w 0x228432e85110a3a 0x314e62e88308a8b 0x2d442a184d709fa 0x330a62ec3911142)))) (q (q (q (w 0x271c3be8a0f068a 0x1b7c3c48a19124e 0x227c4028bb31012 0x11cc28683e718ba) (w 0x2e0c62885450a16 0x2284451865d112e 0x2d442a443458b72 0x22841c987f10a8b)) (q (w 0x1fc462e8c508fe3 0x178c19f86c48fe3 0x228432e87f1113e 0x1fc644e8bb3138e) (w 0x1fc4288851d1269 0x2ecc4e388a10cba 0xd1644888a3068a 0x92436285e10c95))) (q (q (w 0x163442689fd06da 0x140c34d893702b2 0x15142a1814109ae 0x118c1c988a10cba) (w 0x271c402892713f2 0x1fc64fc85191766 0x144428e8a010d8d 0x228432e8c5d126b)) (q (w 0x2ecc4e388a30fe2 0x140c0ac8a008fe3 0x1432628c5490a86 0x1b146288c5d8822) (w 0x14645c1889d0bc6 0xe4c45088a30cba 0x227c5d989c713f2 0x313415e4c518fe2))))))) (q (q (q (q (q (q (w 0x150c26b8c05171a 0x19744028a190f12 0x19745d989c7126a 0x5045c949359146) (w 0x2b0e0618ac29987 0x185c673c50b090a 0x330c54286870dc6 0x2d7c3ff8885109a)) (q (w 0x30123ffc391113e 0x136423a8a53057a 0xd4c2f68171190e 0x1b1c361884d041a) (w 0x32b43ff85110a3a 0x226449a844508d6 0x227c44b88651126 0x28643c487190eba))) (q (q (w 0x2ecc4e38805124e 0x228c32e86df141e 0x1fc41a28c51078a 0x24544fe42bd9142) (w 0x28045ff4345909a 0x51c61547f1909a 0x2fa23ffc813109a 0x1fc65f387ff0fe2)) (q (w 0x1ffe2a284e30a8d 0x221626b84ed18a5 0x150c234846313f1 0x227c3f88546950b) (w 0x1c643ae8885150a 0xaf645088a3057a 0x144428e8a01189d 0x2284451865d057a)))) (q (q (q (w 0x18442d28c1c857b 0x11cc32b47f1871e 0x10641c98ac4910b 0x146c5af854913f2) (w 0x10542864be7857a 0xaf45ffcac517d3 0x3092615c9f90726 0x111423586df141e)) (q (w 0x17845428543113e 0x30ac1c882bd158a 0x313e1ff850c984b 0x31462858485001e) (w 0x314e32d83371711 0x1d7417f893706f2 0xaf44508cc38e32 0x135c27e88310282))) (q (q (w 0x146c6158be7184a 0x2e406842bd857a 0xde2068c11d023e 0x1b8a08fc937153e) (w 0x19fc1d04a9f8cfe 0x1494290839497cf 0x177c20e8c588a4b 0x19409d4c258baa)) (q (w 0x1c4c39281e49857 0x316630786e28e4b 0x134a674c0f919b1 0x28dc43383b101f2) (w 0xf5c5994ceb87fa 0x148c2418cea99db 0x33ae340850b0a1a 0x69a677c67f1835))))) (q (q (q (q (w 0x18043694cf18062 0x11cc1f3827299e7 0x2b1c139c50b0a1a 0x15444028bb31432) (w 0x160c678858099eb 0xb84153829699e3 0x33e60d28cf785c6 0x1946074cfb81ee)) (q (w 0xe52607c13f09a6 0x13941ca4cfd8b5a 0x16a42c04cff89de 0x336607e8cd89a03) (w 0x340e2c083d517e9 0x13e628084f90729 0x2fdc280c4a11665 0x2462682c5a30cfe))) (q (q (w 0x2cca48cc49b082e 0x190a683c3910b5a 0x16a45994d098bf2 0x343619f83789a17) (w 0xdea687c4830a15 0xb3c0d34d11867e 0x134c2c3802d0386 0xb7e13b82de9a27)) (q (w 0x345633883050d65 0x1b621fac3f51751 0x1b5a5d4c5ff06ba 0x227a68bc67106b2) (w 0x34662c685ad0c5a 0xd1268dcbe71135 0xd160a0814f02aa 0x34761c883db1665)))) (q (q (q (w 0x31e644b839d18f1 0x227c2a383451145 0x19fc6854a85950a 0x152c1a2889e9a3f) (w 0x34864518d1d1a0e 0x5040a9824916e9 0x16b45a8898b0c92 0xd141f38ca296eb)) (q (w 0xe745ba889f184a 0x27e428b88a3057a 0xd16404877d0a32 0x1a0c1a28681112d) (w 0x226c5478d210dc2 0x145c28c89f91a3e 0x78a1a2c2bd150a 0x170c0f1c6f50e46))) (q (q (w 0xd4c1a3835507d6 0x227c3ca8c1f0bc6 0x2d4c599868316ea 0x15a42b7858d036e) (w 0x228c4328899073a 0x2c1428e884d0a22 0x15445d98ac7100a 0x27e468f889b113a)) (q (w 0xaf454285170a32 0x227c2f18bd486a7 0x1a0468e8d070a96 0x21344518353112e) (w 0x2a1428c89f90a3a 0xd161a2889d057a 0x20243be8c791a35 0xd1428d8543088a)))))) (q (q (q (q (q (w 0x146c15e8ceb057a 0x31742a14353868a 0x194a1aac3450a36 0x1544542c8051432) (w 0x1ae432d8d131136 0x11cc62886810d62 0x142c1c883db07a6 0x22742ac835513f2)) (q (w 0xd1428d854306a6 0x2b821a2c2bd0842 0x226c325839d0aa2 0x312c4fe8cef0492) (w 0x2014582814f109a 0x15240a088a3113a 0x11cc5884353857a 0x250c20a835286ab))) (q (q (w 0x2e0c28c84f50a1a 0xd142758897164a 0x2d741bd4353857a 0xcdc0a081551892) (w 0x152436986d90d52 0xd4c2868943082a 0x13d428c89330eaa 0xaf615e8345164a)) (q (w 0x19f21a2c29105c5 0xd8c36c4353856a 0xc2435c4ae18bfe 0x1ae25aec67f0b56) (w 0x183c2d786450392 0x8441364b758bee 0xe441c989f897ab 0x10442098bde9893)))) (q (q (q (w 0x30be617863298f3 0x328e2d9817b0cf9 0xc3c41880dd111d 0x2d444b44ceb8612) (w 0x344e3d78b9899df 0x342268dc4450c91 0x2b046784d0996a2 0x348e1ec87f09a43)) (q (w 0x141e20e84150a0d 0x1b52692c4170729 0xf9c3f74d278c06 0x1ec0a6813a8fdf) (w 0x3096612850c9a53 0x1602695c5f90729 0x4ea696c61d0766 0x1443b74d2f80f6))) (q (q (w 0x1dbe36185c30cc6 0x34c621d83d517b9 0x7ea699c493127d 0x1c4439a4d35842a) (w 0x19bc59f426184c2 0x125c1ca47358722 0x16bc2d181aa9a6f 0x196414f866c9a73)) (q (w 0x96c37d4d3b8ca6 0x128424b893e9a7b 0x325e64b8394927f 0x1dba69fc9a10a15) (w 0x224c44c8c1f0bc6 0x2b1c49987f3057a 0x1dbe44f889d1766 0x22664d08c910729))))) (q (q (q (q (w 0x3092201c4031a31 0x280461c4c2587f2 0x3466292850c9923 0x35061ca85fd1589) (w 0x10ea699c49b1a65 0xe343b54d438756 0x96412e86fa8ed7 0x351e32882c49a8b)) (q (w 0x2c326a4c029034d 0x10543214d4b8826 0x353e1f9843a9a9b 0x3072544c4531511) (w 0x184c1ca84590b5a 0x338c5b183949aa3 0x10542da4d538bee 0x35366a68c1c8b6b))) (q (q (w 0x171a2dac5b51629 0x10dc2844d5583a6 0x12042854d5789aa 0x356e0f085c69ab3) (w 0x1a1426980c11811 0xf7c4a04d5d8766 0x180456249418b02 0xc3c35c4d5f8726)) (q (w 0x34026b0c67f0b56 0x69a680c61d0756 0x19fc60c4d638382 0x1b4c20c8c209acb) (w 0xe4c3044c218dae 0x32d62738cb49acf 0x26c2602c65d1809 0x26b45904d698cba)))) (q (q (q (w 0x147415e88951892 0x10ec25f85089ad7 0x26b458c851907e2 0x35b615e88951892) (w 0x2c9449ac9351141 0x225462489ad0a32 0x35b66b68897057a 0x26b46b68c4b0a91)) (q (w 0x312e15e88951892 0xf7c1ea8b431839 0x2d0e62489ad13f2 0x2d0c4d1c5191345) (w 0x2d0e15e88951896 0x110421d8135165d 0x225462489ad0752 0x312e28c89f9057a))) (q (q (w 0x22446b6c1d30665 0x154419b83470b86 0x309444e87950bc6 0x226c5478bb3158e) (w 0x227c2888d6b109a 0x225462489ad0a86 0x1e564518b43057a 0x225c3ca8d1f1269)) (q (w 0x14644fc854b1896 0x31244d68b430a86 0x32423cac2bd112a 0x190c32485e10492) (w 0x30ca448c8a30b5a 0x1fe40a9875d124e 0x32c42f086c30ffa 0x31244d683f90876))))))))) (q (q (q (q (q (q (q (q (w 0x1a6a49ac65d0282 0x249c2b486530956 0x15444028b051432 0x1fc45d1889b0b1a) (w 0x228432e8935113a 0x1e5462588971122 0x504288851913f2 0x26b45a1854b0a86)) (q (w 0x35ac15e88951892 0x146428644ab9146 0x2282448cb250f2b 0xf9c26b8891180a) (w 0x187444d8551183e 0x184c4518619113a 0x24d615e88950956 0xf145a984030edd))) (q (q (w 0x146465789f91142 0x283c49a85430a22 0x2ecc36f8c1f138e 0x226c62489ad0aa2) (w 0x186444e85e30c3a 0x22542558613113e 0x3502201c8a3057a 0x9dc16d44ab9342)) (q (w 0x1b6c19b89228edf 0x190c0a082490d52 0x268430085490c8e 0x31244d684fb164a) (w 0xaf444a86130806 0x87433d8b88926b 0x2d0e562860902fa 0x150c4d2851b164a)))) (q (q (q (w 0x26b4201851b18d6 0x2d4e15e88951892 0x22845cf8cc31061 0x135c5a98935134a) (w 0x146c2a481410a86 0x225462489ad0806 0x19c435a42bd857a 0x24d625083948807)) (q (w 0x152c2a484fb1341 0x2d4e6308786934b 0x190a602c703064d 0x1b8a60fc395083a) (w 0x31d41ca4c338d02 0x30c2424c498c02 0x53c1b2850b066a 0x227c325821703fa))) (q (q (w 0x1b4c33886a90dde 0x143420a83f70db2 0x2c9427584f51706 0x1ba4451851b0a92) (w 0x31246554c4b857a 0x1bb44504c498a36 0x312e15e8c4b18c3 0x227a648cc5d1649)) (q (w 0x32444508c490dd6 0x228c28d8c4b07b2 0x2c92624c2bd0dd2 0x1ba44514c4b88a2) (w 0x146c661c2bd1923 0x227a68fcc490a86 0x35ae15e8d418dde 0xa1c03386f70fb9))))) (q (q (q (q (w 0xb1421580691a76 0x1e1c3a3877b14b2 0x33ac25e878f0f16 0xb94157888f1886) (w 0x1a0c1ce855108e6 0x226c44e850b0d76 0x225c301863b177a 0x204c5fb8b891542)) (q (w 0x121c3378c7d1132 0x2d44231846f08d2 0x330c35e851b1ad6 0x312443288930d1a) (w 0x318468f8445112a 0x146c6484067857a 0x11746a0478f8a86 0xaf462480670f1e))) (q (q (w 0x1b4c354864280cf 0x127433e42bd8c02 0x1b8a3eec6b30f1f 0x3ac09e48658d06) (w 0x318634186b89893 0x324601680c102cd 0x1c8e37a872303cd 0x8b2661c1f30665)) (q (w 0x13b42694ceb83a6 0x35060a781389a3f 0x120c26a84370a1d 0x35be17f88b49ad7) (w 0x22ca6b8c1f50669 0xd4445b4d7384be 0x35de1a386c89aeb 0xed426984931289)))) (q (q (q (w 0x166c64343b5963e 0x7e419a4b1f8b32 0x35ee3808b029af3 0xde26bec65d1169) (w 0x1bd26bfc2f70696 0x17d26c0c24b049a 0xbd41bc4d838816 0x9340b84d858672)) (q (w 0xaa419a4d878496 0x297a6c5c3331b13 0x21aa52fc933067a 0x213a6c6c0130022) (w 0x35d6297852d1aea 0x1ff26c7c65d0ca5 0x8dc6b14925924a 0x95c69e4d638052))) (q (q (w 0x36360068d8c9a7b 0xcca6c8c35f0665 0x18fc1214d9383ea 0x9124f0c1f513c2) (w 0x39409f4d958c82 0x36562bc8d949b2f 0x36665d381ad048d 0x91a584c49b1611)) (q (w 0x2c92539c24514e6 0x9126cdc4f51a12 0x53c09d4d9d84ce 0x368624d8c749b3f) (w 0xffa6d1c0890881 0xcd4588850f03ea 0x247e48f856a9b4b 0x10fc2208413164d)))))) (q (q (q (q (q (w 0x163c6204b278dc2 0x15fc0d64c4184a6 0x73c1f180429b4f 0x132c07f41cf8156) (w 0x71c0d643e3805e 0x36a60cd82408997 0x1826d5c2170c8d 0x86e096812f0436)) (q (w 0x27726d6c3ab0729 0x125c33d49dd8dc2 0x305606a8c149b5f 0x1ac26d8c5590b15) (w 0xa1432a45018a02 0x2ccc6518b3e9b67 0x36d622c843a9947 0x1ada3e8c7d10ca5))) (q (q (w 0x178431846b78cb6 0x133464884d29b6f 0x2fc013816a9b73 0x36f624d850a9b77) (w 0x36fe0bc82631411 0x18bc2b582230b85 0x1b7450787a30f6a 0x370e399822c9b83)) (q (w 0x253658181dd1299 0xe526e2cdc10ff5 0x3cc09f4dc79b7a 0x1b741768ab49b93) (w 0x372e154836a956b 0xcf455a4dcd842e 0x374616883349b9f 0xdf24d9c2ed1365)))) (q (q (q (w 0x2fc0b54dd3936a 0x143424a8d249bab 0x375e1e98d258a1e 0x4e24dac9b506f1) (w 0x120c57f4dd981e6 0x37761028a4c9bb7 0x377e04180f9027d 0x26ca6f0c1f319bd)) (q (w 0x2c446e349b38dba 0x97c6bd8d109b8f 0x378e30a86e29af7 0x26ca6f2c1a105c1) (w 0x2a044da4de7850a 0x59c12349b58dba 0xbb46e94de982d2 0x162c0e381a69bd7))) (q (q (w 0xa141614ded8b02 0x257e4af89b69bdf 0xdea193c74b064d 0x24b23a5c33d028e) (w 0x2146414df18292 0x37ce1428ab49907 0x183250ac61d1429 0x34d42ea4df5883a)) (q (w 0x1ec42e24d358bbe 0x20ec079882e8f63 0x37e61d9858a9bef 0x10fa6fdca6d11e5) (w 0x37b26ebc4431bae 0x11cc32c4ded8766 0x70c14b82dc9bfb 0x37fe67b81ab02f6))))) (q (q (q (q (w 0x38060c681851499 0x26461a8899115ed 0x205a701c5510ca5 0x1b746e94e0584aa) (w 0x176654785d89ba7 0xe961bf876b0749 0x8aa3b5c58d0ad5 0x94c6084e078e66)) (q (w 0x1ca6394822a9823 0x38261c2855b1499 0x382e1ef83d709a5 0x38363aa89af0585) (w 0x217a707c60f1a69 0xabc1884e11868e 0xd4a709c6b51716 0xac57e46cf8d9e))) (q (q (w 0x183257ec4d509a2 0xa467b4e15843a 0x162a70ccdff1c2f 0x1a7270dc0290056) (w 0xebc6e34e1d8cba 0x344270fc4d509a2 0x29944874e2184a2 0x2314412889f120e)) (q (w 0x3896060813e9c47 0x2612713c5270a19 0x1212714c0f701e2 0x143c2868e2b892a) (w 0x38a4717c3fb1c5b 0x10e43714e3181e2 0x335666a83309c67 0x18c2719ce330a1d)))) (q (q (q (w 0x33ac19a4e35888a 0x26cc3aa8277125e 0x33ae12986dd1822 0x38de004800f01fd) (w 0x1dba71cce29027d 0x1c0c11583230302 0x3dc6ea476f8e66 0x1b1271dc2e105b6)) (q (w 0x3c71747e58fca 0x38fe1a88d689c7b 0x2b3630983ad1599 0x116460e83d70881) (w 0x315c69f4c1d8c26 0x160a62bc3910a3e 0x6041154e418b46 0x391622c83c09c87))) (q (q (w 0x52436e80dd1bd5 0x28560428a149c8f 0x2692724c4dd1ad1 0x28346954e4b9896) (w 0x1522726c6471a57 0x373a727c5471896 0x1b745794dcf850a 0x39461eb83c095e7)) (q (w 0x3922729c3d50781 0x24a454c4e4986a2 0x1b7417f84dd06fa 0x16c02e8a4c9cab) (w 0x1762a8865480b7 0x184c526c5ad0c85 0x175c20a85de9caf 0x396e1ce842a9cb3))))))) (q (q (q (q (q (q (w 0x175a72ec44f0c65 0x243a72fc60f0bf6 0xe742164e618dde 0xcca731c8e31202) (w 0x385672c85d71c2a 0xcfc56acad50e31 0x44006886e9ccb 0x39a6041813c9ccf)) (q (w 0x187c0d64e6b81d2 0x22ca736c243047e 0x11142278e6f8c8e 0x39ce0b583349ce3) (w 0xcb2733c0131ccd 0x7cc0b44e75852a 0x39e60f483329cef 0x1b6436a84a10cf5))) (q (q (w 0x36fe30a8dbe9cf7 0x182a73ec6150481 0x39fe32286490832 0x3a0604180e9027d) (w 0x3a0e03e808302ed 0xef2742c0c30a1d 0xabc1974e8799a6 0x7240e182409d13)) (q (w 0x3a360a88c729d17 0x19ea747c35d0665 0x7ac5394adb95b6 0x180c6df4e91848e) (w 0x7ac2ff85d69d27 0x20c09f4e958c36 0x7a455e83329d2f 0x161c30b85589d33)))) (q (q (q (w 0xa9c7444e9b8b12 0x7240e1823e9d13 0x19e656d86789d3b 0x282256dc1530279) (w 0x6840454e9f8bf6 0x192257ec68915fa 0x187c3714ea196a2 0x2a624180a89d47)) (q (w 0x2bfa752c19f19ed 0x1912753c6e10c3e 0xabc5c44ea98bee 0x39b674e8e6c9d57) (w 0x20c03c807d0029 0x3abe0618a229d5b 0x120c512ca251b91 0x7d40f98ddf02d2))) (q (q (w 0x3ace07d89da9d63 0x276a75ac4151631 0x3ade07d807100ea 0x195a75cc6170b11) (w 0x2e0c58c4ebb9436 0x3afe015813e9d7b 0x3754760c08b027d 0x3afe07c8ebe9d87)) (q (w 0x5a2762c5870c45 0x19744144ec780b2 0x4ec02a83329d93 0x183c30885549d97) (w 0x3b3614a83348aab 0x36ee09d8dbb0661 0x3b3e19680bf1ce9 0x36ea768c551115d))))) (q (q (q (q (w 0x10743044dbb9d96 0x3b4e0608a229d97 0xcd40fa8ed58272 0x17ce30d85f29daf) (w 0x177a76cc4d70a95 0x15642c24edb83ea 0x15642c2868a9dbb 0x3b5e0078ed69dbf)) (q (w 0x1b5a76ac00f1da9 0x912765c6d51d96 0x38341bb4ee18346 0x119423583949c1b) (w 0x9c01682449dc7 0x3b9e4d086d89dcb 0x2ff2774c1eb1cbd 0x3bae35986b507be))) (q (q (w 0x12741c88bfd0d71 0x22025feceeb0cfa 0x8240dc82a10812 0x18bc36286c30c5a) (w 0x138464348818dce 0x7fa17cc30105f2 0x18ba180c24500aa 0x3bbe1298eed8b1e)) (q (w 0x1fc61c88b510fe1 0x2dde2fb8b771541 0x191256bc61115ad 0x90a778c5a30c22) (w 0xd6436a4ef380ca 0x2d442a14ef58ce2 0x3be61848c609def 0x1b4a77dc5f70da9)))) (q (q (q (w 0x11b41ca4efd8c76 0x1e863d085689dff 0x323a3e8c7d10ad1 0x16da647c6e70bc6) (w 0x1abe35781cd07be 0x160a780c1dd0b85 0x13744dd4f038b56 0x3c161fc843e9377)) (q (w 0xda2783c6130c91 0x1b6a1b3c36702fa 0x1b7a1b4c53306c6 0x20d249cc5511272) (w 0x225a784c8c709ba 0x1a0c34488a109ba 0x20ea785c88f1062 0x20ca786c8330d12))) (q (q (w 0x11c2787c8b509ba 0x16da788c08900f2 0x13743b34f1387b6 0x67c0194f15905e) (w 0x24d278bc08301ee 0x152c5ab854707b6 0x3c6e2d68b349e33 0x11c278ec61b0dc5)) (q (w 0x150c78fc3910726 0x3142790c5011666 0x276c4c24f238822 0x14641fb85089e4b) (w 0x13341eb8bda9e4f 0x3cae02a82409e53 0xb8416d80bf052d 0x14a430486da9e5b)))))) (q (q (q (q (q (w 0x1f40b34f2f8726 0x3cae79582449e63 0x3cce1c78b9f1315 0x39fc359849d1a55) (w 0x71c1224d2b8d72 0xe3c60e4f358396 0x3cde2d78e7e983b 0xa4409f82390669)) (q (w 0x1f45024f3981e2 0xccc0f98dd4940b 0x2b4c3184f3b8662 0x3cfe28e896a9e7b) (w 0xe527a0cb190a95 0x2cc44554f438cea 0x3a44354f458a6e 0x5542a44f4781ca))) (q (q (w 0x1e4e10c87929e93 0x34b2367c4a10d9d 0x183c6634d2d8d0a 0x34563418d14998f) (w 0x302a680c67f1a01 0x3ec7144c0b8c22 0x369e0188da69c53 0x34427a3c0eb1e8d)) (q (w 0x18646a74d118dd2 0x2c0e3738b029a9f 0x395a408c0131021 0x1b94514445988b2) (w 0x2bde3738af69453 0x3a326d4c61f1b51 0x183c7544e5781d2 0x37e630e8df89d1b)))) (q (q (q (w 0x36526bfc6e51afd 0x256c71c4d958c2a 0x38260b28e089c73 0x300a754c6eb1ddd) (w 0x2c67d4c038d02 0x366e3078d9a99f7 0x36624f0c60f13c1 0x1a244af4d998c42)) (q (w 0x35ee3778d7a92bf 0x373a593c49b164d 0x18746f64dcf828a 0x3a7e0bc8e9e9bdb) (w 0x24ea777c1791e6d 0x1b945c6493b8dd6 0x32de29b8cb6971b 0x32b2609c38f1825))) (q (q (w 0x1ba45174cad8dd6 0x348633f8d20945f 0x30ba684c60f1a11 0x157c6434c2f8dce) (w 0x2c7e2ae8b1e990f 0x3802612c6191849 0x15742ca4e0182be 0x2bf60148afc8b2b)) (q (w 0x2e82403c6e5100d 0x1a146044ba18dda 0x37e63428df89813 0x316a753c6211d4d) (w 0x1bac6574c5b8c32 0x33ee3438cfa995f 0x2c9a710c6e91c41 0x3c6f04b279232))))) (q (q (q (q (w 0x30463778c109bc3 0x3a7a6f6c6851bd9 0x1ba464d4e9f8c1e 0x39963748e649937) (w 0x2532620c6ef1881 0x15ec547494d8dce 0x3d2e1a88a2e9e6f 0x146c2864f4d9192)) (q (w 0x3d465c18b249e9f 0x25e2521c0651485 0x15442b54f538c3e 0x3d5e1fc8dd69eab) (w 0x26562f385e51329 0x1647acc21503fd 0x11cc2844f5b8b9e 0x9047958f589ebb))) (q (q (w 0x3d7e1ce856c9eb3 0x39165878e45168d 0x3d8614b800b0355 0x3d8e473839d1209) (w 0x5ec1548cc10355 0x3d964e38af69983 0x3a8a7b3c0590de5 0x334c2db4f698d0e)) (q (w 0x144463f4f6b8b06 0x24142c7891098ff 0x3dbe078813e9edb 0xe4c24a84710a85) (w 0x3d46ed4f718722 0x3dce0ce8f2c9bb7 0x175c2ea805903f5 0x167e666859e83f7)))) (q (q (q (w 0x2b327bac9c7195d 0x6ac1704f77810a 0x3c407b8de89ef3 0x3df615a86b29ef7) (w 0x256214bc29705b1 0x21c535495980f2 0x1a1c6f24a6b8c42 0x175c72c860c9bcb)) (q (w 0x3e061b286d69eff 0x1d9a7c1c0131bd1 0x3e1600680110026 0x23ca743ce870b15) (w 0x7ac73e4f878cba 0x3e261ff8d2483d7 0x349a7c5c9a10dad 0x2c627c6c6030cf2))) (q (q (w 0x137c17c4f8f8a5e 0x3e4630c85d685f3 0x34008801302d9 0x3e5614688109f27) (w 0x19f27cbc01302cd 0x19744874f99892e 0x3e7610281e29f37 0x1d427cfc16100a2)) (q (w 0x163435d47518e2a 0x3c3e78788aa9f43 0x328a7d1c55117d5 0x163c34e4fa58942) (w 0x3a1674283309f4f 0x3ea63b486650df5 0x29a657b8a691605 0x176a7d5ca0f1605)))))))) (q (q (q (q (q (q (q (w 0x3eb61f385dd8bba 0x134426a83d51619 0x3ebe19b832e961b 0x19ea7d8c5030a85) (w 0x359e7658e7b1ace 0xb827d9cecb0562 0x1ae27dac029004e 0x14327dbc3db07b2)) (q (w 0xa3433e4fb980ae 0x3ef630a88649f77 0x175a7dfc2910669 0x26da7e0cf7f0432) (w 0x6747ca4fc381ea 0x3f1634382dd05c2 0x200e37288031451 0x2f727e3c0fd05c1))) (q (q (w 0x1e3c35c4fc987f2 0x2c7c26d869a9f97 0x1b1226dc6e5190e 0x1b9c32e858f1b8a) (w 0x19946434dc58bc6 0x1b3c29e86ba9f9b 0x3f461ac83309f9f 0x20cc32e8a810d3d)) (q (w 0x160442286e50d0e 0x184c5d14fd38c3a 0x3f4c41f858f1086 0x14dc41c8b870ab2) (w 0x2c2458c83d51076 0x1a3429d84d70a32 0x2caa7e9c58d0d7a 0x163c2f1835104a6)))) (q (q (q (w 0x184c31088431062 0x62c4df4b2b8dca 0x95431788330f9a 0x20342c785e313d6) (w 0x1ec4188843105e 0x2e8c1fd8065010a 0x2cac69884411b46 0x1b9435e8511107e)) (q (w 0x14dc41c8b871082 0x3f4c2a549bf9076 0x1b941a8837b0282 0x1b943178631088a) (w 0x283c49382531657 0x1ff43fd87f90eba 0x3f4e2f18511195e 0x17141f3899d161d))) (q (q (w 0x2cac124824303a6 0x1ebc50789270112 0x1fec3fc88310eba 0x32bc7e987fd0fe6) (w 0x1fee2f1861d0a22 0x1fec595c51d1055 0x359442247fb9082 0x2e1c3f888430ff6)) (q (w 0x146c1ca88470756 0x1fee4ce85170a32 0x9540c5835113d1 0x219442181411066) (w 0x211c36e8d510a96 0x2034044883100ca 0x74c5d74d6580f6 0x255411686c9106a))))) (q (q (q (q (w 0x1f343e28733138e 0x163c2f182550c5e 0x1f8434547c58dba 0x94453081dd106a) (w 0x262c0a086e306a2 0x359442287c51086 0x1ec418882f101a 0x1b740328089010a)) (q (w 0x21044238395107e 0xd4412f8c388f8b 0x554421880d0bc6 0x1f142a58c1d0282) (w 0x14441fc83fb1082 0x147441587fb0dba 0x211c28c8517072a 0x178c42047c58a36))) (q (q (w 0x178432185d91086 0x74c3ab89c70d92 0xd441288a6106f6 0x1ec406854b0282) (w 0x10fc41883d700ca 0x14443e28b0f0876 0x147441587fb0dba 0x211c28c8517072a)) (q (w 0x24544c845d98a36 0x210c420814102aa 0x184c31086190a96 0x20ac36e85110bb2) (w 0x176628d88470a3a 0xf541ef89bf1089 0x1fec2ec853d164a 0x145c1ca851d1056)))) (q (q (q (w 0x176628d88470a32 0x28a23e2c5191e81 0xcd419b81d31466 0x19744c488350662) (w 0x37547868681108a 0x2cbc1fd8027099a 0x10ec22083e70a0a 0x211c28e882b0a22)) (q (w 0x2c642a884a70a36 0x2e1c42087fb107e 0x145c1ca85d90752 0x4d421e47fb8a32) (w 0x26fe26689898a0a 0x1f143fd86e11602 0xe542ec8b190752 0x20aa2ecc5170a32))) (q (q (w 0x53c32e8a811e96 0x2114786854b0282 0xd4412f8c9c8f8b 0x17623fdc6dd028e) (w 0x2f2428745d9933a 0x20ec59480f91bee 0xd445408a2e9467 0x211432e81471653)) (q (w 0x132407d8f211066 0x20ac2888a330272 0xf6c28d88470a3a 0x3b8c406853f08d2) (w 0x2c6428b839507a6 0x20e429b883b0a32 0x263c5144a338bb2 0xd44128884506f6)))))) (q (q (q (q (q (w 0x50440688310a02 0x4fc09c807100fa 0x13141eb84c7105e 0x20ac36e85110762) (w 0x2c6428b83950a3a 0x120c28d88470a32 0x176441c85371076 0x20ec34087c4898b)) (q (w 0x152c0a08b288f8b 0x1fea594c8450cba 0x16344218b2f889e 0x20345948b331a0e) (w 0x3e44198df716f6 0x20ac26284d301f6 0x1f1428b83950a3a 0x2c6428d88471466))) (q (q (w 0x20e429b883b0a32 0x3d2a262c5110bb2 0x152c32d82e50282 0x20cc59486b10d72) (w 0x133426883d701f6 0x211c51987c5098a 0x20ec41583951632 0x147428b85190a36)) (q (w 0x14442ec88390a6e 0x129c07c8df6898b 0x44009882e8bb3 0x2e4436b47c5801a) (w 0x4400687909467 0x340b44b298026 0x3443a4b918026 0x22a261cc0130022)))) (q (q (q (w 0x255264ec8df0316 0x33c23d8c1dd0f62 0x13e435d4cf18b46 0x1ac429d86d29acb) (w 0x37dc3378b509bef 0x26842a34df78c96 0x2a6e3078a9a9fa7 0x22c27eac2851185)) (q (w 0x90a7ebc8a503ba 0x3f66004802903fe 0x44009800d0ea5 0x8b44c684289fb7) (w 0x3f761f385c4931b 0x381c38c4fdf8bc2 0x22d40c589029c0f 0x3f8e30885829fc3))) (q (q (w 0x37727f2c6e70dbd 0x3776117822b0092 0x1f2612987c91d51 0xdea7f3c0270271) (w 0xa0c1644fe984a6 0xc9402681e48507 0xf442ce41e58646 0x1ae27f5c69f0d3a)) (q (w 0x3c6627f86b51e32 0x28c0204fed82a6 0x62c47f404187ba 0x28e11789551162) (w 0x2eea7f7c7c11215 0x24325ddc7c10dd2 0x2e7a7f8c6ef0dda 0x3fce27688570a5e))))) (q (q (q (q (w 0x30e261bc2ef186d 0x25d27fac30d061e 0x5f4596497582a6 0x1b9c2278bcc965b) (w 0x3c1630c8f049fef 0x1b220ccc1990489 0x38a409c4ff98dd2 0x3ff632e86c49ff7)) (q (w 0x24c2614c34b1851 0x3ffe3ac89270cba 0xcca6ddcdbb0271 0x5f47bf5001843a) (w 0x8b400c8194a007 0x1e46cf41958456 0x7940b78192a00b 0x29e41428def003a))) (q (q (w 0x64a803c749135e 0x65c43c4193803a 0x402e0a78dbaa013 0x65637a871d0329) (w 0x40361ae835910f1 0x2b7a807cf871b65 0x1e409d4adf8916 0x404e3da85c2a023)) (q (w 0x3a1a040c0810485 0x322c3ab4e1b9c36 0x40561fd8c909917 0x171a56eca1b15b9) (w 0x10fa80bc7af18ee 0xfe43cb501987f6 0x40762d18b9ca037 0x3c0a80fc4ff0d69)))) (q (q (q (w 0x1c4c2f84f038336 0x178c8098fe48be3 0x30166028718a043 0x408e132826310f1) (w 0x1bdc3908727200d 0x117c2a55007809a 0x151c2958ee2a04b 0x30f45cf90278a96)) (q (w 0x135c2888ae8a053 0x1af47c38d69145e 0x40b606a89c8a057 0x152a817c9af14f2) (w 0x401a818c45d02a6 0xc9419180af003a 0x26bc3a48a791bde 0x401e14283790eaa))) (q (q (w 0x20ea819c25f1cb9 0x20744c2814913ae 0x50403c808300fa 0x40de2888542a06b) (w 0x2c942f0863f0d92 0x1af45c185d71f82 0x288c2a88dfc9f83 0x3f043454dfd91da)) (q (w 0x37f430d86e30482 0x6040e9813f00fa 0x29e46f7832301aa 0x1d2450d902f138e) (w 0xde43aa8757135e 0x22ac142833f0dd2 0x26127e0ca8f11d6 0x40e6041807d170a))))))) (q (q (q (q (q (q (w 0x40e481dc1530275 0xbb481fc83b207b 0x3f0645588bd1f82 0x40d60a090350275) (w 0x16ec8074fc19f82 0x1d2450d89c70646 0x401c1bc87550eae 0xcfc3748877119a)) (q (w 0xbbc35e84b3050a 0x884371903514ba 0x22ac7e085630c3e 0x114460944b3917a) (w 0x3f0681c813a8b77 0x3a32803c3d30c91 0x32cc2994e8d8b4e 0x151a299c6030db2))) (q (q (w 0x32cc4d05039973e 0x410e01484caa083 0x41160e981811cf9 0x150a823c419173d) (w 0x18045925049935a 0x1236246866ca097 0x23aa336c71d0de9 0x2b442a886e30c3e)) (q (w 0x22ac14288bca09b 0x221632d8884a09f 0x3a82828cb890a16 0x15c4c250538b5a) (w 0x389c4eb813b1cd6 0x12cc47990558296 0x29e406a8d40a0af 0xbb41bc8755135e)))) (q (q (q (w 0x22f445590571076 0x151427a8546a0af 0x23c4477814f20b3 0x415a82dc6ed0dde) (w 0x3f0282bd05b206a 0x2e4097505b8296 0x20c03e89850272 0x415c19b814f0276)) (q (w 0x4ce24f8132a0af 0x151c2a484f71dc5 0x10542fb83fea0bb 0x1b4c286827500fa) (w 0x29e406a8959027e 0xd940bd82b5205e 0x26bc25988f3042e 0x22ac17683750eaa))) (q (q (w 0xcf481e883b028a 0x92445e905710ae 0xad41429050856b 0x1d5450d84b311e6) (w 0x51445582ed06ea 0x215c19e903d1076 0xad612488bd20ae 0x4ec285802716fd)) (q (w 0x5ec0d64b7f8272 0x8747ac8fd906ca 0x186c6fe88eaa07b 0x4fc120807d0c3e) (w 0xc8c0c080d503a6 0xa146f7902f14f2 0x1d544d787491436 0x54c41d82ed06f2))))) (q (q (q (q (w 0x415c42b833d1156 0x2dfa6fec2b5117a 0x19125bfcdfd1f82 0x40f2351c6cd0d46) (w 0x19fc35186d31542 0x3bda351c6150dc6 0x1b5c371866f0d4a 0x23c447786150d46)) (q (w 0x12cc47986ed0dde 0x2dfa15ac2b520ae 0x200215ac2b5206a 0x54409d46a3850a) (w 0x2dfe0e98a6e9003 0xad4259851b11e5 0x12ce36586b0856b 0x326a1a1c3430de9))) (q (q (w 0x5742a54dfd84a6 0x15bc1e585a09f83 0xa14706502f8ad6 0x40d60c5833f0dd2) (w 0x11bc5e18e4d0a95 0x23bc40e860f02aa 0x3936124825304a2 0x2bc3cd81db0df1)) (q (w 0x279c0bf83230312 0x403c1428def14f2 0x1d2450d8877119a 0x1f0481a8755135e) (w 0x225c45585b91c9a 0x22f415a88f3067e 0x1f02807c9c111e2 0x10741ca503d8e52)))) (q (q (q (w 0x415e3238a0d20a3 0x192c055821f172d 0x152c58483df07c2 0x5542378bc30a8a) (w 0x924128881d0157 0x62c4b088ef207a 0x87e47681dd11e6 0x1f043aa874914dd)) (q (w 0x15124b0c1dd067e 0x11bc3238bc320a2 0x207430887f102aa 0x924129825111de) (w 0x23b410f88eb12c2 0x225c45589c1201e 0x87e45e82b511e6 0x2d4237ec6fd0455))) (q (q (w 0x151c2a5900f8a2e 0x400c068503d82a6 0x3edc1ee86e1154e 0x40f428e8517072a) (w 0x152c2a386fd03a6 0x20ec0a984ff16ae 0x62c81a82e505da 0x34672688f3067e)) (q (w 0x1ac42a7865b1b65 0x22ac2d18d9b1a42 0x29bc4554d218c2e 0x1f043aa8749067e) (w 0x5fc332865494df 0x1be437b879b02e2 0x29e40c48183015e 0x7544f382851bde)))))) (q (q (q (q (q (w 0x1d2450d8a6f03b6 0x23343e08755135e 0xcfc455887711d2 0x3fb441d4a6f8b72) (w 0x29bc6d9c2e505da 0x22ac72680d114ba 0x1bf2068c68d11e6 0x73c32546fd867e)) (q (w 0x2c9427f841d083e 0x554237854b0a92 0x94c12888ef103a 0x29746d941cf8492) (w 0x73c37e818b12c2 0x1a3406888ed03ba 0xad444b88ab043e 0xb0a068c8bd11e6))) (q (q (w 0x249c528421f93ca 0xbc40c182c2883f 0x1bf60ee88ec85e3 0x2fb24b0c6191ead) (w 0x1784574864309ae 0x1fcc51486c50a22 0xc8c3a68749124e 0x1464592474d88ba)) (q (w 0x29be0ee8ad493cb 0x262a56ac065045d 0x2c942a54bed964a 0x152c2978b249b67) (w 0x11bc2a5452f8a92 0x195424686589fdb 0x1ce43ef817f091b 0x2572801c6f50df6)))) (q (q (q (w 0x2a760c58ea9153a 0x2b4a3a0c74112b9 0x198432a50358a4e 0x41463cc817102fe) (w 0x191a82fc1d50455 0x11bc830c5f70c1e 0x94c12888ef103a 0x87c37e90638492)) (q (w 0x1bb4142821f9c1a 0x2a7447746fd8316 0x2a7636c85e10bee 0x41960aa846f0a91) (w 0x94c12888ef103a 0x23b40ee822b20cf 0x25743a189a7153a 0xcf442b8531050a))) (q (q (w 0x1bf60c586fd066e 0x76c0ea86f720a1 0xb141928323015e 0x1d544d787491436) (w 0x2334476906306ee 0x62437e887711d2 0x87e376821f0306 0x11bc32489210a91)) (q (w 0x504477881d0c22 0xde4124825304a2 0xc8c3a4875506ee 0x1bb4827821f03ba) (w 0x23c44e086fd11d6 0x22ac15a889701a2 0x2bc071421f917a 0xdf4194869f020a))))) (q (q (q (q (w 0x1d7438187e31472 0x5fc32a87d91436 0x5c437a870d0e72 0x23a43a081890306) (w 0x38e32d86ed10ee 0x1d543188bd906f9 0xca63a189af141e 0x35c41d814f2071)) (q (w 0xb140c481710dee 0x76c194895d05e2 0x17dc2fe88ef01c6 0x418c36c86d70bc2) (w 0x21dc47488cd11da 0x38e29886fd0dda 0x2074178c46f1875 0x1d04129825111de))) (q (q (w 0x1ecc4938fea8653 0x178428683e70b8a 0x14c45c486d90cb6 0x1d0629886d88e1b) (w 0x140c24f8bb70c11 0x2d7c2a38419173e 0x18943a0814f0a92 0x16e437e86ed0e1a)) (q (w 0x14c40ee83290306 0x1bec3d688ab11e2 0x38c0ee83290306 0xce442b8531209e) (w 0x87c19b833b067a 0x22f443b88e91382 0x34415a88971156 0x126c82b40e391e2)))) (q (q (q (w 0x151c8238caa843f 0x1922194c51b0a92 0x11bc40e46fd88ba 0x1c360a08149134a) (w 0x195432c866708f5 0x400c3cc878302fe 0x76c0ea86f70df2 0x279c19180af03ba)) (q (w 0x26bc3a48a1b14f2 0x1d540c581890306 0x199e14283771c1a 0x2c943a0c41b0261) (w 0x14c40a7852f0a8e 0x1e6619b833d10ae 0x13fc0a98f331fa5 0x297469088ec9243))) (q (q (w 0xc8c0c581dd11d6 0x26bc3a48a1b1bde 0x20ec38683750eaa 0x199c37788ef1242) (w 0x1af443b88e9119a 0xa1444b81cf0d1a 0x151a333c7991156 0x13fc386c1530a36)) (q (w 0x199c176883b1243 0x34415a88ab117a 0x250c28640d181c6 0xad60a0897e81c7) (w 0x21e2333ca951bad 0x21e251cc3050612 0x8642ed4a9d8b5e 0x181467e4bb78422)))))))))) (q (q (q (q (q (q (w 0x3bfa302c6470c92 0x1816302846788ce 0x21e25ecc1dd0645 0x375267ec26b04d2) (w 0x379416d8f2b1dca 0xae44bf4d218342 0x3bac1568bfc92ff 0x38362a8865897fb)) (q (w 0x3b9a775d0091e59 0x92468d4eff9966 0x3fae43280d09a37 0x19c42d983df0d69) (w 0x2fca68ac6831a2a 0x2b5a5f9c687039a 0x32a42fa500988da 0x40e620385f49953))) (q (q (w 0x11b62d2846d0c91 0x17d2823c2531245 0x171c37d84070f7e 0x1f7c246504f9e02) (w 0x12c70086fb0512 0x171c4aa822b036a 0x2b1c52c89a706fa 0x24cc5d986df0eaa)) (q (w 0x21dc47488cd0aa2 0x248c19d833903ba 0x94c34686bd11d6 0x2522144c8ed11de) (w 0x32f44aa49498b1e 0x14d68048534997b 0x171a65ec7331979 0x40262a88bb3158e)))) (q (q (q (w 0x20ec40e815712fd 0xdf44aa82ff00d6 0x3cb24bfc0d1117a 0x1eb48175069832e) (w 0x734322506b8df6 0x8e411a82d91412 0xc8c7148277027e 0xcfc2eb81d303ee)) (q (w 0x17840688a8f117a 0x1d5c3a489c70d8a 0x22f419f86e90eaa 0x2e0c5cf903ca0db) (w 0x41b41bc82ff1076 0x23c445e833f0dd2 0x151c0a9883aa0db 0x1a7428884d705f2))) (q (q (w 0x249c51486c51262 0x23343ab8759138e 0xbe62c7887711d2 0x207441d80eb12b1) (w 0x34441bc825f05fe 0x3e1c83688ef05f2 0x22f4479833f0dd2 0x41b647580d111e2)) (q (w 0x2b7c2b483c90d35 0x9fc66485eb0b2a 0x28a4362848b016e 0x271c4938e0300ba) (w 0x1d643ce87af1436 0x2de2a887550eae 0x2dc1bc82ff207d 0x21dc47488cd1f0e))))) (q (q (q (q (w 0x22f4479833f0dd2 0x41b447688eb11e2 0xf260688c63112e 0x11bc32385e11ff9) (w 0x94c12888ef103a 0x24cc64d87f30492 0x23c445e833f0dd2 0x3aa256fc3c911e6)) (q (w 0x94c2f18d110e02 0x30ee28e8c3a9ffb 0x7ec2eb82111d3d 0x1d747268d109d3f) (w 0x3a7c2f086c50ffa 0x88445e833f0dd2 0xbe46884e4d951e 0x23ac72688ef04a6))) (q (q (w 0x22f4479833f0dd2 0x318c4788f870792 0x415c2a542f981a2 0x574726c5491786) (w 0x207417f846f1076 0x38841bc88ef0492 0x154405b8dc51a22 0x1ba443b88e9119a)) (q (w 0x298c40e40b7867e 0xfec21f806500e6 0x20ec0d280e7130a 0xbfc13b82db05ba) (w 0x1174815874d05ca 0x1a1c45e833f0dd2 0x1ca4688407381a2 0x2dec0aa8ffa81cf)))) (q (q (q (w 0x6040738251103a 0x15640398cfb1d0e 0x2dc475868703ba 0x2b7c7c382f911da) (w 0x22f447988f10792 0x322c688407381a2 0x1cc47782530bc6 0xf247c382f911da)) (q (w 0x23cc19f86e911e2 0x1e45bc4073917a 0x3444328072816f 0x39e6fe88ee80e7) (w 0x11c217ccb3b0d89 0x2d7c81485f70bfa 0x56436c899f0a92 0xbfc42b883b0a62))) (q (q (w 0xdec1be8337067a 0x2dc40e43c98dda 0x2b7e477874d84be 0x1b642a3814f06c9) (w 0x17dc7498b771aa6 0x24cc3aa83c915be 0x1a1c554851b07ea 0x1cc47886ed0dc6)) (q (w 0x20ea56fc8bd01a2 0x23aa59dc85720b6 0x146c371868719ea 0x1cc0688adf11da) (w 0xf2256fc8f10dda 0x2b3a645d063159e 0xf22567c8f10dda 0x31dc8044cf5a0c6)))))) (q (q (w 0x344371868711d6 0x33d447688bd03ba 0x2b7c44b851b159e 0x1cc45e88f10dda) (w 0x2b7e19e8856959f 0x1b642f08fdd0a19 0x28e44f74cf58a36 0x1a0c3008603164a)) (q (w 0x2b3e7f58ace9b8b 0x28e60688a391dd5 0x32fa74fc1811e59 0x3bb265fc0730a36) (w 0x249c5d047018e02 0x17043db87b30eba 0x34c45cf83e71076 0x3bae22e8ae909ae)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14647012050793696149510),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(32,941344690694856838),(33,515043509127709532471063355532),(45,16616688715103144019930474951534026758),(46,1666395640982986802),(51,11677712430),(52,100949106390483070995275783),(57,9298230987521155317792),(64,8781582520977380950155),(81,747786514375139103323181146126),(84,1040449725315334291),(85,1135039612953428113),(91,1433745),(103,8117522243524672815244),(104,117660227911766),(113,120960843415761),(115,594275901000441318687746940960),(143,6490997537324055928356931486810144),(153,66498926925102680015872140),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,194620672491619),(200,10846928735012546469894),(201,10847144907794660253719),(202,411078048925814595148352666896638757109794),(204,8781442908838773768327),(211,819750800968704134),(212,1035927981531660455),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(231,1121513960731189295),(241,2028384577127457100133599765872650),(242,777516413555760094553181634604),(243,10994736881380184383498),(245,8892389086209204658342),(253,71939794188743396533059756),(254,1053937981860438154),(255,1053944578930204810),(269,66498447071048940081250442),(271,8892402621749917253808),(295,13577348635934796931113),(304,2271877479334687806636249575604240),(312,131953275027600),(313,13652221056713162055778),(321,11437247068317056942099),(324,2821383228733163609025708886006612868878164000),(325,11289668611578937106450),(329,102266796671155),(330,100067639189650),(331,56221839838157080735432850),(332,102266796662930),(338,127243722429311588778786836),(346,84118411329569),(350,626472924403076050965243756749),(367,9076626847212990808115),(376,132505916383377),(380,7707932217884106356745871052054588),(384,589330187723269991831885406374),(394,136351858475160),(395,11806492698715896414225),(403,1364623676401860634),(404,139104865222809),(417,960671695881713977011655163933),(418,9076640358011872919699),(425,138554908508349),(426,1679443),(435,138551150198940),(436,9335151509361906786461),(454,14499591248083033849922),(464,16510705895),(466,247614002861602096447494873094),(467,6775131975356348764950071230414920),(474,74357719524866509396623495),(484,6490997541860700591888068942102560),(497,9113587888804125139090),(502,1486230763086635018),(503,1486246156249423882),(506,1139541563380875469),(513,9335174032858675609781),(527,15533207919153485086776),(554,116562259992721),(556,1121528814205788361),(557,2515288693821595256373964144181282),(563,132505379938449),(566,8892402627246401388689),(573,1522263958689046546),(582,112443752373287389384572978),(597,1139547060938899656),(600,37783396402912796736946231),(601,76473745677189818688970968),(610,121506236194840),(613,1049465169229701254),(620,122408203798455938494070850),(621,4192710258614144095408718211193115768867061794),(627,119311441690777),(632,2072736),(636,136903761952921),(640,9298280544712330551512),(643,15906521293),(657,16980467917),(658,14832697501),(663,136903157612701),(665,76473450493228900523810973),(666,76473450484245341574242449),(668,217709678346318),(674,132505916833952),(681,136355885244595),(682,16175194339),(683,16577749207),(684,1917155),(714,2454431560583041301546289728946210),(718,13282160193960348811304),(719,2434149150677748454006948261855266),(720,13282196226605859799080),(730,5111781311226268831380321414504648),(733,1071983169514365133),(748,968357492902936600),(750,129758144315562),(760,2271899778577775211286597128749090),(761,1058448728514674830),(762,13429788193594314162220),(770,75264524673627465488638097),(819,8781708649256885764235),(822,10884029392041627942946),(828,1117027413601517748),(849,4722789854223926747162),(855,131957033476281),(859,9187586561773535690869),(871,16443482301),(879,28455207006),(888,14351864145614343323654),(889,71939572733228475556675718),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,1085498367650947248),(895,3449143),(896,97021019935554545482784816),(897,3547451),(898,1445687919737495574),(899,3252489),(900,3481873),(901,3547409),(902,16980312217),(903,3416349),(904,14499591230488700059682),(905,14647165183078376472610),(906,14794739135668052885538),(907,126034796609696959604080660),(908,28992077918),(909,229255959691314),(910,3186983),(913,2150183023526277184971203076702218),(914,2150183021712667094620374800023562),(916,1445681871819456550),(919,20335034462),(921,3547439),(922,76473745677191467822153941),(923,3219763),(924,3187043),(925,14647165200672710262850),(926,38687840102700146768478230),(927,11142315338119445266446),(928,8117508757466882769053),(931,3547447),(932,3383611),(933,11806492700365230940177),(934,963866535108722737),(935,1112502365711941710),(936,11695686131284848214050),(937,1035908187906162790),(942,3547457),(943,14942313105852063088706),(944,2028448957264014187361744988487686),(945,1080944184179867760),(946,702641815480746012),(947,1116972981198831736),(948,15052993570294320398402),(949,1612416766616289318),(951,8782892480497841181516746365198378),(954,3383631),(957,3481935),(958,3514703),(960,3187027),(962,3383639),(964,3449175),(966,3514711),(967,138554908549300),(968,1053922586415644778),(969,130307833077937),(970,1679562),(971,132505044336775),(972,9335174015257764405307),(974,3383655),(976,1508763056686776390),(977,3481959),(983,3383659),(984,32644945066125572801159182),(986,3481963),(990,2271899778577775247328590166507564),(992,1441220604195176496),(994,810742502202212376),(996,316949224232551298953432653856),(997,111227595520068409375907920),(999,15200693608278453911569),(1000,4280113056093288677446),(1001,4280131072690821414986),(1006,76171514222283411609288884),(1008,8634008574435555172495),(1010,13909421561056567590972),(1011,3088753),(1012,1544791853705740358),(1015,1071971074415616071),(1016,1135039612953878729),(1018,963870385614471302),(1019,5111781311226268831380321414512840),(1021,37783101295544413486030865),(1023,132505916858528),(1024,10268844174),(1025,563016480183779388),(1026,28186771550),(1027,37783396497502685851615326),(1028,28723642462),(1029,9076622340863510569095),(1032,98968060395688),(1047,684627416971264024),(1061,11806492700365767835677),(1074,16712057015),(1075,783706608773414958),(1077,819735405792378934),(1079,837749804301860922),(1082,927821796849270862),(1084,963869287847886934),(1086,8892402621749313249456),(1088,34714767393885933500583382057903757640672481845282),(1090,203426094538802),(1092,14056963983500848717912),(1094,1134987379708313724),(1096,16711885002),(1100,1139547610761756872),(1161,13429788191944845393964),(1162,95667176218673),(1163,196819561537603),(1164,14832836817),(1165,1071970524325290126),(1166,7896026202252887867535),(1167,1445712661903589414),(1168,16980582553),(1169,576512433376854048),(1170,1715941830530826272),(1171,3449209),(1172,3088705),(1173,38690090862208706440200224),(1174,11806425166162566578193),(1175,3383599),(1176,13872496542763753201752),(1177,27717009502),(1178,134705007132872),(1179,4722911482202540408888),(1180,4722848424660931493926),(1181,4464634545523806421080),(1182,15200693644017212915768),(1183,134705946730703),(1184,614092617278964055144870387910),(1185,119311240405195),(1186,8781627576767011668110),(1187,24764219486),(1188,38690090848697360352673840),(1189,11142297321521979711530),(1190,309519165923712734181814820878),(1191,11806492730052581908512),(1192,1080949679992578107),(1193,1107986125593690151),(1194,11142315338119512449038),(1195,911162559004888571988586995760),(1196,11745280145),(1197,14429905038),(1198,1396182408629731366),(1199,69521167552049472674644102),(1200,15772278926),(1201,1108003719860527254),(1202,596759038582145557614388707462),(1203,2629947),(1204,1139543212648366288),(1205,1802400),(1206,74357719601440902302064815),(1207,9187586561773468582041),(1208,15973671095),(1209,9335137999664885547210),(1210,13960290457),(1211,132505648357536),(1212,15973802199),(1213,14429716633),(1214,14429659278),(1215,29233400450455650308048649563801855608852052303904),(1216,963866537121988686),(1217,13892968608),(1218,963850593868234838),(1219,819733752497750062),(1220,66800936996569902568710295),(1221,132505648308384),(1222,232756908816962640674497576974),(1223,3121473),(1224,316950433158366403935129042973),(1225,3416379),(1226,18777556488058129388781529378379333666),(1227,116562259992780),(1228,139102718124192),(1229,1040449725382910154),(1230,14832771279),(1231,139102113759385),(1232,16980353224),(1233,1695949),(1234,139104932724896),(1235,3481903),(1236,1445681871819423758),(1237,20771479611372406942638275606601916430),(1238,14228791503),(1239,3383607),(1240,4464634531777025081376),(1241,28714017582901922745229334),(1242,614064202171845592480181649430),(1243,968375087236792470),(1244,1139530016965148832),(1245,316949224343168704206558650393),(1246,4722789847626051534862),(1247,4990019997285602358376735006007447),(1248,1117010367546572857),(1249,9076838516396282732694),(1250,1396148323769171990),(1251,3416445),(1252,13892968598),(1253,14832730312),(1254,13892845707),(1255,1071970522580246698),(1256,14315123807345938333762),(1257,14765154446),(1258,11745362059),(1259,10738671763),(1260,1108004270018576531),(1261,7932924192900087103622),(1262,9113750021141100355750),(1263,11745280139),(1264,72846451542859436610936974),(1265,16510476463),(1266,16711917785),(1267,1414163272303042586),(1268,38687840053155601924227086),(1269,12282232979),(1270,2072786),(1271,9335174032860353593528),(1272,136353804197974),(1273,9187528005075795230806),(1274,9076834028190153687187),(1275,18135953577280063425216534),(1276,918844286824349742),(1277,138548934582331),(1278,563001633689305117),(1279,1035930179346415677),(1280,1135002774078464046),(1281,13208413754460270542886),(1282,1071959527463968907),(1283,932347939015483531),(1284,74962293218737005958398120),(1285,134702658117778),(1286,1085498366644265136),(1287,3481969),(1288,37783396483988588098945098),(1289,2535600816102068336287974356025400),(1290,127007553347719),(1291,28714054462873773724016654),(1292,3449203),(1293,3383667),(1294,3039553),(1295,10537345174),(1296,136351858475181),(1297,128656954998922),(1298,8634044615876420984970),(1299,103366643867795),(1300,1711436585998450748),(1301,833263249520951440),(1302,1715941830799327264),(1303,4612208486565724749856),(1304,255044362147287244147764895758),(1305,139104597278893),(1306,309517654766519300482801418300),(1307,118211661627592),(1308,616568496398069908640179257430),(1309,15200693644016407478328),(1310,12550873269),(1311,1163297),(1312,1855553419247812640),(1313,188431),(1314,28714165183879958476595226),(1315,1053945129088696458),(1316,977373487780929670),(1317,16616688732438838669006218255830958086),(1318,9187564047075276095689),(1319,2170465435547780508135207559380998),(1320,13873000952519625441336),(1321,13872528070708245995576),(1322,837748151007264784),(1323,72846562326909420150587535),(1324,3416435),(1325,1053960524130312330),(1326,135797739929686),(1327,4722789853673432547357),(1328,38687840053155602192662542),(1329,309513723986488409139785637902),(1330,309517352092166872278704988174),(1331,1112506769597464715),(1332,37783101309053563100954672),(1333,936862533691826311),(1334,1666400589724663858),(1335,38689574254271261716135983),(1336,1630361895893024810),(1337,71939720181062681064751242),(1338,1085498366039531625),(1339,74659803275195596707840138),(1340,1396148323836420118),(1341,38690238179429729010188310),(1342,37782437010073783256686614),(1343,74659655683228608790454414),(1344,136349642858551),(1345,9150422825756194070571),(1346,576524530555273298),(1347,14094262411),(1348,132505379938511),(1349,1117005962520502327),(1350,13208332681418425950255),(1351,1884387),(1352,1360112928539418638),(1353,1071985919097937963),(1354,1071985919098216587),(1355,11806492734450561318944),(1356,113643491664804369251631160),(1357,1139543212648317098),(1358,75264524651110567131840598),(1359,16712057063),(1360,1139544862318485724),(1361,1666385743700254775),(1362,12282232985),(1363,16712130787),(1364,16577749175),(1365,1855553418979311648),(1366,139102315430088),(1367,135804116164750),(1368,14430060691),(1369,136355885293748),(1370,28714202072861757489225750),(1371,16980263069),(1372,7969930299079226622057),(1373,139104060407989),(1374,1071960626908471438),(1375,1071952929991499918),(1376,9187550532427432263849),(1377,1053958323832209555),(1378,1139547061006074068),(1379,3416427),(1380,135804116091022),(1381,134704537428114),(1382,1085481323139809415),(1383,8781614051666894176288),(1384,1112455085839638614),(1385,139102986403949),(1386,1360165705768886310),(1387,1085497268072218825),(1388,8781695141208057757735),(1389,10268885134),(1390,8376922398624015532873920360808514),(1391,963856087936114747),(1392,1139539913106366621),(1393,1360112928807854094),(1394,1135020363916157006),(1395,14497210528),(1396,132505916866767),(1397,139104395919567),(1398,15772303567),(1399,65591900464948588764602508),(1400,131953073455153),(1401,113643491624267574021652505),(1402,131951059410991),(1403,14020088508102268911676),(1404,13892903047),(1405,119311441715403),(1406,4361238061868040971532107659731082),(1407,74357424376962983069401222),(1408,1108003719726309526),(1409,13577366650333239574576),(1410,3449191),(1411,1040449725315760270),(1412,14832836808),(1413,15772303565),(1414,9076793497994342793366),(1415,114363102478511),(1416,1720525),(1417,1080963428250878096),(1418,74962293218737005958660296),(1419,134704738697416),(1420,14564384972),(1421,851282596235452572),(1422,16510755023),(1423,2535600816102142132265419658395682),(1424,14765654173),(1425,74357055446587857687896214),(1426,16711885004),(1427,1112510618559701134),(1428,1053941280395296874),(1429,121506235645976),(1430,136351858401432),(1431,37783101295544413418922001),(1432,14832836823),(1433,9298280544712330510548),(1434,1810632),(1435,113643749955257344492765209),(1436,113643749973274491781316633),(1437,963866533296308248),(1438,1121531561641844793),(1439,75264709168105197135397064),(1440,15772303499),(1441,76473708756678423432822988),(1442,911162558709718156508953706535),(1443,113813011087535),(1444,1950129011422527520),(1445,74357424232830200660017286),(1446,118761551716512),(1447,9076770979996406907030),(1448,16174973137),(1449,188574029594706),(1450,10738606219),(1451,14497194144),(1452,1117010369090683032),(1453,7896134285344537362527),(1454,1121523315305275561),(1455,14765596832),(1456,16980189344),(1457,139104060383445),(1458,119311374639250),(1459,1053959974374162527),(1460,963883579619401744),(1461,963883581632667694),(1462,1080981572138434655),(1463,28714165183879959550361622),(1464,8818507533220599029809),(1465,1076455978117480497),(1466,76473745677192017913512105),(1467,1139543212648267957),(1468,1187982),(1469,1187979),(1470,1103503417425625244),(1471,1414224295265525815),(1472,977398780709625990),(1473,1925325),(1474,1253523),(1475,129206576603334),(1476,16980541628),(1477,1121531563521802409),(1478,563016480183746616),(1479,1121531561575596182),(1480,810742502403670154),(1481,1441220603993653277),(1482,1080982672120594589),(1483,1135037413930541228),(1484,13356005721448725102666),(1485,9187564047074940551344),(1486,1121530463204991160),(1487,14564294809),(1488,7626978365444732941555844298047513),(1489,76171219038350535756062928),(1490,134702725243050),(1491,932341341543014542),(1492,1139539913106481325),(1493,9335124487216131858637),(1494,84122707042446),(1495,12550750269),(1496,1035925232752582790),(1497,27918336094),(1498,4722929496601989464156),(1499,1071985917487882413),(1500,15200693646216236204092),(1501,37782916774041237999517744),(1502,75264709168105747360973009),(1503,1228833),(1504,14765719705),(1505,14295892128),(1506,4722789853673566847002),(1507,4722789852024635015190),(1508,13624410251),(1509,38690090763120168722120729),(1510,38690238422652149052342320),(1511,13577744960948678787176),(1512,1108004270019068039),(1513,1071971074416656519),(1514,797232803033186448),(1515,1253526),(1516,11585037196439035723823),(1517,74357424381469331744735432),(1518,71939572733229025648525512),(1519,136903963369680),(1520,74357424237336549335089320),(1521,15906570445),(1522,130306625142984),(1523,16712032487),(1524,15906603213),(1525,13208413754460270772294),(1526,1121528812058255520),(1527,9076748444953826705555),(1528,9150575970139932065992),(1529,8781690634856899731625),(1530,609138438975003871660595593416),(1531,1121530463808970968),(1532,616568497394432799194505437393),(1533,792357793889448667138742403104),(1534,623997044508981743847139074215),(1535,1139547059932266701),(1536,7302553858654636807934968194465862),(1537,9187514494833246453960),(1538,4722789854223926640666),(1539,74962293209729256948105416),(1540,1040450275608510671),(1541,1121528814205984976),(1542,37783396497488936855379993),(1543,827018303150502119558951338063),(1544,11806425144171730042905),(1545,8781686124661746294989),(1546,1950141655537868850),(1547,626472622171621152804904214728),(1548,16510673103),(1549,16510755047),(1550,9298244509316563935374),(1551,72846562326917117336223944),(1552,9335151511563212128465),(1553,9335151511563212128460),(1554,1135039063265132751),(1555,5050929130655156665074382561460424),(1556,15089999657227509891106),(1557,1310735),(1558,990879889489035403),(1559,37783101295536165739692064),(1560,11806492734450896732185),(1561,16712057047),(1562,15680308985535077679152),(1563,4722911470105294929952),(1564,927840490828922958),(1565,13959930001),(1566,13758603409),(1567,1053937981860438159),(1568,36574175471422334782791712),(1569,810743601982406702),(1570,10738581527),(1571,145657470096019569166547312004427082432546),(1572,100616052613262),(1573,136903761993935),(1574,1802323),(1575,1053963272909848714),(1576,8634067136076064604364),(1577,16979501117),(1578,16510705871),(1579,16980287676),(1580,16510755051),(1581,9298240006267967496396),(1582,14765662413),(1583,203426093613138),(1584,1121523865061097655),(1585,15973802167),(1586,16175128759),(1587,2271889873848535090615370251567138),(1588,16175128791),(1589,15772385487),(1590,8855504629452443844780),(1591,8892402629447505019053),(1592,15772475575),(1593,87970997739655),(1594,14765727957),(1595,1802315),(1596,136903627743435),(1597,129206509420686),(1598,14765711573),(1599,10738180177),(1600,10737606671),(1601,113811735707783),(1602,1135002771730112558),(1603,2535581007851665260734022372622370),(1604,20771398481735503198137239968799850530),(1605,42041602262831849528038403161477996576),(1606,37783396497488938667343897),(1607,4612194984016132948048),(1608,116009685147786),(1609,616568497394432801393730035921),(1610,14764630091),(1611,76473745650166570851860680),(1612,7707932217884106356745869977944121),(1613,563001634427633696),(1614,8486430115490425069607),(1615,38689795660247137419395104),(1616,8117544761522809675916),(1617,623997044508981743849286828232),(1618,1108004270019068057),(1619,2744641),(1620,2515296122368525333366585419956258),(1621,1139547061006074073),(1622,113652604392412726822567977),(1623,14020088512500718198876),(1624,1085498367919333575),(1625,1085498367919333552),(1626,1108003719524958361),(1627,103375480398456633684475911),(1628,9076770979995400462489),(1629,1067481768373346442),(1630,130872123606985967155937327),(1631,74962182529253266864914464),(1632,467996952189899595032875417734),(1633,103366643802251),(1634,13652112894997371207764),(1635,132506923581645),(1636,1630361895557636173),(1637,1012658830855501803807421095942),(1638,13318999609771288756258),(1639,9076838534540707905737),(1640,15772385419),(1641,9076870067985174831270),(1642,9335106446426121814154),(1643,15772475607),(1644,1040450275608289415),(1645,103916064104594),(1646,842273197890289810),(1647,102816552403090),(1648,968390481809039495),(1649,1139543212648243401),(1650,129205234262155),(1651,8634067136076064448686),(1652,127008090284167),(1653,3793090399045758434602590492868622),(1654,76171514222274615180861639),(1655,1139543212648366292),(1656,5050929130655156665074380413714600),(1657,1139544862318362829),(1658,1630442165946376234),(1659,9076635854412245549202),(1660,74357461139831894129655943),(1661,127006076756103),(1662,8892294512816187121750),(1663,136903762043084),(1664,1121523315976560841),(1665,609138438975003871660796985550),(1666,9298280541963484373208),(1667,9298280544712934490313),(1668,1085496718383546573),(1669,76171514222282861786595529),(1670,11806492736649853075488),(1671,14765711507),(1672,1441220604195110944),(1673,15237573616967099367498),(1674,626472924366146514227314466984),(1675,1139547609687875765),(1676,13557629085),(1677,1085498367649914929),(1678,9298280544711256711369),(1679,1108003719121936534),(1680,74357719596911461265703087),(1681,9298244509318174679241),(1682,14027407560),(1683,1139544862318100653),(1684,13892821137),(1685,41875732796355505153162021675677909164),(1686,1044962122311327951),(1687,13892845713),(1688,71939572746743123132670154),(1689,129207180632271),(1690,71939757254709658328088714),(1691,134704336044232),(1692,9187564044322335940742),(1693,112443752373287389384835154),(1694,15089887040847741206545),(1695,16980263112),(1696,1286294),(1697,8781690624962771632329),(1698,15089945614031377539106),(1699,11437508292489815449622),(1700,819750800968704143),(1701,121510599155912),(1702,76171219038350535755956427),(1703,1058460275534569670),(1704,76171514199766512648708300),(1705,1139543212648243404),(1706,1630397080533745738),(1707,74357055442081508945477775),(1708,14765695123),(1709,13355924648406880313355),(1710,1040450275608486035),(1711,1139547061341618381),(1712,1121523315305160857),(1713,100067437764751),(1714,9187577554573475643545),(1715,76473708756678421285077164),(1716,4612231002364838346784),(1717,9076766471994505060495),(1718,12617998379),(1719,1116992766971658265),(1720,129205167079599),(1721,1080963969751326737),(1722,995408229805039670),(1723,114852675792881974466011165),(1724,129205167079563),(1725,37783101309046964621672465),(1726,1116992771535577142),(1727,1441220608355901472),(1728,14315123789751940145186),(1729,13429788193594314203180),(1730,11806492700365566509081),(1731,14905419600110645796898),(1732,103916399665322),(1733,12550840490),(1734,819754099772031030),(1735,1666400589724794962),(1736,139100771664029),(1737,129205234262191),(1738,74660061741312600339505294),(1739,10268860558),(1740,69520872399639044158505094),(1741,1121528814138884313),(1742,8892402596457726746766),(1743,1286286),(1744,1777877),(1745,1071971074416623791),(1746,7748560355297534009482),(1747,1112498521582665895),(1748,1040428282691272873),(1749,8892402629995650326701),(1750,1040448076048335047),(1751,136355885244596),(1752,9076870069634777792678),(1753,136903157973152),(1754,8892402614052329169094),(1755,13577871061738244931632),(1756,9076770979995400331402),(1757,12617998496),(1758,14564368594),(1759,9150670557827942441133),(1760,8620303888645783627377463232553007),(1761,1950085030084952078),(1762,76473745654671819343847510),(1763,14564344008),(1764,14429610126),(1765,1135011021960085660),(1766,1135011021960126620),(1767,3505147116621345792022),(1768,842273747042099351),(1769,28714054498908068703895574),(1770,98416425255046),(1771,130855776895118),(1772,14429716627),(1773,74357424376960782502617222),(1774,3367548648892260790728930442054176270729756678),(1775,14429839495),(1776,102816552444043),(1777,16510754991),(1778,1040432681274695830),(1779,28714165179372510558494742),(1780,8781438389294415822982),(1781,38687655585709916623675414),(1782,69823804979453883109982342),(1783,1396148323836420134),(1784,11806425166162566520849),(1785,28714202090878904777777174),(1786,1135039063399309484),(1787,76473745677192017980752048),(1788,1040455773166624934),(1789,111834936437203194757136434),(1790,4612194976866287083552),(1791,609136019426047986247255867526),(1792,2089335797133173826439968242941962),(1793,1666395640982986834),(1794,6862837375892594237487),(1795,4722789847626051567654),(1796,29922832695026112912244742),(1797,1108013615867830422),(1798,1666390692912054322),(1799,72846451619420630209118346),(1800,8855139785649448001595),(1801,75264709168092000244121752),(1802,76171182144862937689841834),(1803,74355800919336319177580679),(1804,609136019426047986247255867535),(1805,609138438938087858917432672399),(1806,13872528072909483999288),(1807,1108012516356276374),(1808,11806479189566281744401),(1809,41875550224941886253657236224845545486),(1810,14161174670),(1811,16980197533),(1812,100615448510550),(1813,121510397894802),(1814,14362951826),(1815,117661636903051),(1816,963884131992920150),(1817,135254024773775),(1818,13577744960948678787120),(1819,963870386017198219),(1820,100614844530774),(1821,1107986675685179530),(1822,14362992779),(1823,4612231002364569714717),(1824,75264709154593298808848550),(1825,1360178899908419626),(1826,72846267097939447437975686),(1827,28715198197040638696038417),(1828,37783396366866955475591193),(1829,1139547609486712992),(1830,1085498366040080544),(1831,136903963304096),(1832,1049465171377447046),(1833,1035947225669755014),(1834,299615645461923308780518637593),(1835,10268844167),(1836,1071985919098724522),(1837,100949106390486919353589774),(1838,111225898279992691517685777),(1839,1085496717980573866),(1840,138554572284028),(1841,6774919088359350094984720541106190),(1842,563001634427650090),(1843,837768498281513018),(1844,96218006077575),(1845,96218006102151),(1846,55919534564749182701256838),(1847,71939794067122016666648630),(1848,589330792038605794873507758097),(1849,842266598605668486),(1850,6936818044912748806290),(1851,842269349062525062),(1852,103366643802285),(1853,1139547061005811892),(1854,1085464278964977830),(1855,76171219038350535755694252),(1856,11745304711),(1857,99517547561103),(1858,111063292403859),(1859,609138438938087858917432672390),(1860,102816753819818),(1861,1071958427885191337),(1862,9335137998015349260457),(1863,139100771688618),(1864,71937949244090909535092874),(1865,9335169526511208620205),(1866,1139539913509036205),(1867,11745280135),(1868,1071959527396843662),(1869,1108013067185733798),(1870,833262149740863630),(1871,9076635854963142459431),(1872,1085498367650988208),(1873,16510673071),(1874,74355800919350063341387911),(1875,8818512056613516525702),(1876,13577348635934797389871),(1877,139104596992181),(1878,96217066496016),(1879,1053955574516048010),(1880,118210050777259),(1881,968374534997622918),(1882,130306692276427),(1883,968374534997680271),(1884,9076856557736384053414),(1885,227056936435762),(1886,15772360919),(1887,14430036103),(1888,7600842267176534622342),(1889,7600864798368811008134),(1890,40878629240497108991860218632435253414),(1891,111611907031174),(1892,1134986279055695888),(1893,9335151511563211866284),(1894,842273197957398674),(1895,6936818044912748806295),(1896,1035927977034801206),(1897,1053955572636999818),(1898,128656686186643),(1899,7600900829366933782675),(1900,13959954521),(1901,8781708649256550097071),(1902,8781704148957403857062),(1903,5030649196024741631244425034645670),(1904,8781690607368437612679),(1905,14228791441),(1906,1071953480082710663),(1907,139104060244156),(1908,1085496717980590253),(1909,22016522514071686027692541133475968688006999228448),(1910,111225898316026438285582384),(1911,76171514199768713148104873),(1912,1121528814205984944),(1913,1071953480082866191),(1914,1139547610761617589),(1915,132505916866772),(1916,1121523865061089449),(1917,1139544862318485692),(1918,9335151512112900833489),(1919,9335137999664952344752),(1920,13355929156955920621615),(1921,75264709141078651300077737),(1922,129206576603278),(1923,1085495067505451184),(1924,9150422813659485626426),(1925,9113475282316537806894),(1926,1112472676616028184),(1927,9150548930945954291766),(1928,8855378519866314449039),(1929,1117024664621293736),(1930,74959009283906837427200087),(1931,891813343278465159),(1932,1121531559494811801),(1933,136905372803293),(1934,16510705839),(1935,1080981022584717456),(1936,623997044508981744948798406800),(1937,70730277978735121440293067),(1938,6752183951195412414550),(1939,14094540939),(1940,74357535124984718876623054),(1941,1071953480082833547),(1942,9076635854963142459558),(1943,76473561182725833286451372),(1944,788221753809821830),(1945,132504641339545),(1946,1071984816164249742),(1947,16577749159),(1948,842273747377643667),(1949,846779546028138630),(1950,911200341589544647159532093488),(1951,1310877),(1952,118211460300960),(1953,1139545409590984885),(1954,8154438261760695328822),(1955,84122774093878),(1956,14765654161),(1957,4612208486565456117789),(1958,623977999130502726961712070685),(1959,2072778),(1960,16712032473),(1961,15503909039),(1962,1612347497450889254),(1963,130857655984270),(1964,71939831077705953421156518),(1965,130305752514731),(1966,14765604947),(1967,13208337187767973437478),(1968,69520097627382948394500263),(1969,9298194954321929101383),(1970,15385147569556775731260),(1971,589328979830607654717857292422),(1972,15503646895),(1973,614092617278964055144869986470),(1974,9298276032309361516649),(1975,12282126478),(1976,8855410050012246818960),(1977,74357461139832446100340905),(1978,15385147573955225018460),(1979,132505044328583),(1980,609136019352261009953625653382),(1981,8781474434034957402250),(1982,9187586561771723751605),(1983,76171182144862937689718954),(1984,76473561092627450245251228),(1985,589313866818858806467603021958),(1986,1116991675178483832),(1987,1135024761962668118),(1988,8634017592081580097674),(1989,139104597115068),(1990,9335169526508390088877),(1991,121510599254173),(1992,1062978719843999914),(1993,124806650757288),(1994,842273747646120104),(1995,6641602578041531351174),(1996,138554908500148),(1997,1135039055613829232),(1998,2028392006581302911773276692037642),(1999,247610677466957843638193053736),(2000,1121530462130864233),(2001,13208413754460539248710),(2002,5111783788617762958097788251603144),(2003,113643749955257346237980728),(2004,20771560723676335863078944001633878050),(2005,15680295474736128458800),(2006,129758144053323),(2007,102816283967549),(2008,74961518347386323484606616),(2009,76473708756678421285118124),(2010,1107986675684991111),(2011,1121531561172869304),(2012,14765121675),(2013,9298262511619103187123),(2014,136905372393647),(2015,102816619511955),(2016,118761215697041),(2017,968375087236792467),(2018,8523238036351483216022),(2019,9076766459352336089223),(2020,71939757272730655384002760),(2021,76171514222290559441502388),(2022,2535590912581827754641031220756514),(2023,9187523505329626611873),(2024,139100771754162),(2025,139102718066848),(2026,1053944574500069427),(2027,8633913996085943459883),(2028,589330187723269991831885373575),(2029,1035926881885814886),(2031,1630433370859986986),(2032,9150620988537844391975),(2033,9076883579334148505766),(2034,233104854622302),(2035,10738589831),(2036,11806492730052850343968),(2038,132505647972497),(2039,96723363782084074471358512),(2040,16644964481),(2041,995414824928854044),(2042,9187406391946964574286),(2043,37783101309054662545375249),(2044,1711436585126035516),(2045,100616052490326),(2046,309521583996834513704611864608),(2047,11843372711802991075416),(2048,130304678666410),(2049,503638508511075218679651362702857299361826),(2050,11745337489),(2051,8892402627796157391024),(2052,4722848424660931526698),(2053,12617998493),(2054,9335016375533689962582),(2055,16175046865),(2056,11745362065),(2057,1914089222441812010),(2058,950373334453117079),(2059,1860107599564521514),(2060,1071971074416165003),(2061,132506923425927),(2062,1121530463808970936),(2063,1121531563521540249),(2064,4612194984015730294826),(2065,8892294512816187367510),(2066,118761148645521),(2067,118757994504337),(2068,87971467567249),(2070,13892968471),(2071,891425031574052344718489354278),(2072,132505648357529),(2073,13577380161131920351249),(2074,139100838666349),(2075,14497218653),(2076,13429788193594314154028),(2077,1253518),(2078,16175005849),(2080,9335137999664952615088),(2081,1049465169229701263),(2082,1085464278963937319),(2083,4722875441308611502112),(2084,120960776306895),(2085,1139547611097571545),(2086,7895994659460357054550),(2087,33067857343278268256500813882572209388418291269666),(2088,67133518578305132504567109716080394274),(2089,9187564047073665425584),(2090,9335016367835095179350),(2092,136905372696736),(2094,120957017727121),(2095,11142099159290017587238),(2096,1139543212648169648),(2098,16175038609),(2099,990909571537444911),(2100,74355800923858063028773033),(2101,487304290122605574901487157182466651111458)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518769,get4 s2518769 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518769 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9416b8e83027d 0x151c31f814f1eb2 0x125c2498b890a86 0x3bac2858c510902) (w 0x180430188ed0aa2 0x32fc2f088f10bee 0x1b8c34388eb0a36 0x215a7acc0d100e6)) (q (w 0xbfc19e883b20aa 0x1f343ae837d06f6 0x3d64477874d1dda 0x22f4371868711d6) (w 0x23c456786dd01a2 0x3d660398cbf0bc2 0x3bae47585511dd5 0x1d7419b8c311075))) (q (q (w 0x124c3db8b89207a 0x142c6288f01092e 0x31944758eeb0aa2 0x22f42fb860111da) (w 0x23c456786dd01a2 0x1cc28d8cbf0bc2 0x2b7a618cf59112e 0x20ec1bd899f02b2)) (q (w 0x1f243e682ff0eba 0xca256fc2531d52 0xbfc41d8ea982a6 0x1b8c34388eb0f92) (w 0x3d6444b8c3111de 0x3444788cbf0bc2 0x1ce56786dd00e6 0x268c3378b252091)))) (q (q (q (w 0x2b3e28d86d30f93 0x1ce068886500e5 0x188430980e7112d 0x187c823889681cf) (w 0x30c645e833f0dd2 0x200c804851118ed 0x225c47588ed03ba 0x1ba430a86110c1e)) (q (w 0x32fe47888bd067e 0x2bdc647815d18fd 0x186c17f88ed1076 0x1fcc44b881d06f2) (w 0x24cc6fe825f0eaa 0x30c4475858f1936 0x1ba40398cbf11de 0x30c647888bd067e))) (q (q (w 0x4ec63fc1551039 0x1ba4530806500d6 0x2ac5b84cbf867e 0x23b40ee8cbf0492) (w 0x184c307889711b6 0x23b2055c8f30c2a 0x186444b88eb1ffa 0x3442775c6210c3a)) (q (w 0x178c3a686e90e02 0x187c30d88eb11da 0x3ffa380c8bd00e6 0x111440e81551db2) (w 0x23ac2c78c2f1cba 0x1d6c4768a0f0c2e 0x94c65f8d1103ba 0x3bac46d8701112e))))) (q (q (q (q (w 0x23c461880ab11de 0x23cc3748073117a 0x1d3659285468e03 0x73c65f4c2f88ca) (w 0x183c44b88ed03ba 0x39c46d87010c2a 0x39e45e807311e6 0x73e2a489e50a95)) (q (w 0x3b8c59285170a8d 0x27960aa81cf08ca 0x326c45e4c31903a 0x30bc2a44ed991e6) (w 0x3bae12f8c30985f 0x1c0407388ef1db2 0x113c63f81ce81cf 0x236c4768b03088a))) (q (q (w 0xa9263fc6210c36 0xbd433580c904fa 0x1c4c39d8007006e 0x109c1f787710e0e) (w 0x164c0c68567081e 0x26c04c86310b22 0x1ac2279033045e 0x24bc3ac833f0dd2)) (q (w 0x1c2450787550eea 0x7546188d110eb6 0x236c4758cbf03b6 0x233447686190c2e) (w 0x31fc44b887711d2 0x1e688875b141e 0x102465f873b0a71 0x1b143178491079e)))) (q (q (q (w 0x178c57b8b0303ba 0x283c63f8897000e 0x34443ab875b138e 0xcfc37488e9119a) (w 0x39c05588ef1dd6 0x1cc45e88f30e02 0xcdc81a8856800f 0x23ac56f892314be)) (q (w 0xde47886ed0c3a 0xa2204cc73312fd 0x3bb2055c8ef0dde 0x248c3e1833715a6) (w 0x187c47788eb1266 0x32647886ed0c2a 0x26638c87550131 0x23b452f893310ae))) (q (q (w 0x22f4309860f11b6 0x322a073c8f10dda 0x32444b88f10dda 0x1bb44998098831b) (w 0x236c823833d10ae 0x23bc0c688ed006e 0x22f4064889701ce 0x1bb4003851b00e6)) (q (w 0x57482e403791e2 0xde4629869c8133 0x1f8c04c883b05fe 0x163c499881d0eaa) (w 0x187c47788eb04be 0x23c4376851b0c2a 0x32483388968193 0x1c28d8073006e)))))) (q (q (q (q (q (w 0x1dbc3db85c6806f 0x3bdc28686ad07ce 0x77419b866f0aa2 0x23ac47686d90da6) (w 0x18443078dc5112e 0x1b8406888bd0c2a 0x1bbc49140c98a36 0x31443038a3881cf)) (q (w 0x2e2436c866f0ce2 0x188430d80e7066e 0x324477851b0dc2 0x5760398007006e) (w 0xcdc36c85c90a19 0x32447780e70a36 0x39e0398007006e 0x33d20c6c06b1861))) (q (q (w 0x29843958337158e 0x187446d818d12aa 0x39c47680ab03ba 0x23bc377815d112e) (w 0x1c03988bd0192 0x1aa42a140ab806e 0x37146fb86d30c72 0x3bac47740c98dc2)) (q (w 0xdc05582490192 0x1c03980d10a36 0x215c31a8b20806f 0x298419b833d0db2) (w 0x774832881d00d6 0x225c46d88ed0a36 0x1b7430a86130c1e 0x11147a4881c8157)))) (q (q (q (w 0x283c064c6332066 0x236c475875b0b1e 0x1b7430c86170792 0x39e28d80ab11de) (w 0xdec17f833d1675 0x3243e6875d06fa 0x188447588db0b1e 0x405a0aec6dd0c3e)) (q (w 0xdec13ec7550aa2 0x2b7c2f086d9066e 0x77436e861d11d6 0x23bc28d815d112e) (w 0xdc07388ed0156 0xa2645e8073000e 0x1ac40e815512d5 0x53c4b542a594c2))) (q (q (w 0x236c152833d10ae 0x57444b81dd0512 0x23bc36e80e711da 0x1cc01b851b0156) (w 0x8aa073c007117a 0x24bc80b8a0f168a 0x7741bd87550eb6 0xcdc3e48b8882bb)) (q (w 0x23ac47685e102ba 0x187430c8acf112e 0x9ca0aec51b0c42 0xa2630d88ed209a) (w 0x143422283e7084d 0x23ac59285670a86 0x8bc47686171706 0xa2444b818d12aa))))) (q (q (q (q (w 0x1ebc50d8a0f0192 0x1d543ad892f0eea 0x57446d879906f6 0x23bc28d80e711e2) (w 0x1c03988bd0156 0x4192055c0370dba 0x32630a8b710a36 0x97c40e815509e1)) (q (w 0xdc05580c911de 0x20ea003c073000e 0x2d4429740378292 0xc9c4aa40738a56) (w 0xdc40e40ab83ba 0x5042a38c2f09fe 0x207477189748193 0xe540a281471076))) (q (q (w 0x147428b851910ae 0x5767d5875a81cf 0x127c42b8c2d1ff5 0xad441d8503028a) (w 0xae45af85470192 0x1c06880e70282 0x3266958644800f 0x213a073c65d10c5)) (q (w 0x94454b418d85de 0xcd4109836a8513 0x21c12242a58662 0xc9e32e8a2e856b) (w 0xf266c685af1165 0xfbe1bf83830979 0x604113824500cd 0x3b82113c24900ca)))) (q (q (q (w 0x96c1be440f810e 0x1d441ab453985d6 0x159e1ce8a8c86af 0x172610e82171de1) (w 0x3eea303c087048d 0x24cc3e7466b8942 0x2054176880c8e03 0x2a046b788328e0f)) (q (w 0x1cae0088b908e27 0x29823a8c18b1379 0x20523b7c25100d6 0x9443b8c82705de) (w 0x32ea3ccc37b06f2 0xb6a3dbc0590b9e 0x5f414a47c982ce 0x217c1a8890e8f9f))) (q (q (w 0x26f637887b892ff 0xb8251cc1c10c89 0x8bc1be818105ca 0x2b7e2d186b8959f) (w 0x2cee1bc894f12fd 0x2d160088f951fa1 0x1f225c8c66f0d69 0x94440a47c982d6)) (q (w 0x2a0e5418908985f 0x203a397c72f0461 0x94c61b4c31867a 0x2c7c3194c538dda) (w 0x322e377904698ff 0x15ba65dc18b1ebd 0x178c4714cbf873a 0x24640964cf591c2))))))) (q (q (q (q (q (q (w 0x6360c688609a57 0x1d92545ca8b1151 0x35be008800d0026 0x36361b183611ccd) (w 0x4400680130ec5 0x37de3d785c69b8b 0x302a76cc4750ec1 0x8443954ee18c02)) (q (w 0x3d660c58f549dd7 0x23044628fa7118d 0x231c0ee89089ebf 0x23140ee89069f2b) (w 0x381670288c49f57 0x24027ddc3fd02e5 0x163c41f4fdd873a 0x100e18284029fd7))) (q (q (w 0x1b227fdccf511cd 0x1b1a7fec8e719ea 0x3ffe47988f11f0e 0x7ee30785f703f5) (w 0x2bfa815c6871831 0x135617084d50062 0xb3e16784c70b15 0x19f281ec94109a5)) (q (w 0x2e34487467d8942 0x40f61d9903ca07f 0x411e46481dd1215 0x3c4c60490151335) (w 0x3dac1d98d2d1282 0x33dc0188dfea02b 0x1a1c7b9403193ea 0x40fc4864f7382f6)))) (q (q (q (w 0x41361d984d2a093 0x3e5e008800d1f2d 0x163c51dc9331475 0xecc30e8944a0ab) (w 0x416e2d38e7ea0af 0x397263fcc7f0c61 0x3cb24a3c255128e 0x1727b0cbe11ec2)) (q (w 0x2ed202ec9071f36 0x69471d505d8bc6 0x3dc63950638f92 0x3adc07d813ca0cf) (w 0x41be02b808aa0db 0x41c6413806b11c9 0x102839c07f027d 0x3b42ec40418042))) (q (q (w 0x36361af8d8c8bb3 0x25ba4b6c61f12d9 0x14dc72d496f8d02 0x11b6308846c9cb7) (w 0x181a819c6ef2065 0x5345aa46078c42 0x41de05f8330a0eb 0x253a7e4c6191f91)) (q (w 0x187c690494f8dde 0x3bb63758eec9a43 0x167a660c2af1981 0x5f47c6459f8aba) (w 0x3dc62498f709f1b 0x3e720f1c16103c5 0x157c3de4f9d82c2 0x33c633f8cf08f7b))))) (q (q (q (q (w 0x414a2f8c55f0be1 0x55c81450538722 0x32a62af8ca882af 0x292a70fc6851c3d) (w 0x1a2426a4a4b82c6 0x31fe3728c7e89ab 0x25b26d1c6211b45 0x1a1c690496d8d0e)) (q (w 0x34761ec8d1c9a43 0x33c25ddc33f1775 0x1bb41444cf18c22 0x30de3768c368513) (w 0x18125e6c6e71799 0x1a1481e460584d2 0x14ce1b18532a053 0x38b280ac6852029))) (q (q (w 0x3c40b4503d80ae 0x174480507981ee 0xe4c627405d921a 0x313e5118485092a) (w 0x2cda831c68720c5 0x210c48688ef1f36 0x40f483c8e72a0f7 0x4ec09c89eb004e)) (q (w 0x1b5c6af8f42a0fb 0xe5c1f24f439342 0x25468d8096a0ff 0x25e28d8542812b) (w 0x19ec2a1893f1e3d 0x19ee28d8b891566 0x7747d582551045 0xb36166832e927f)))) (q (q (q (w 0x2f0e2a58bc30a05 0x22f268dcb5908e2 0x330416c4f099e12 0x15c2844cc18552) (w 0x2e347b650818276 0x4cc2a350839476 0x38c2a441338a56 0x151c27b854481c7)) (q (w 0x421e2278e5aa10b 0x209c481907111ca 0x2536227894ca113 0x10a845c3ef1199) (w 0x3dfa021c54b15de 0x13744204aef843a 0x146c2a4508d91da 0x3bb43f38930a11f))) (q (q (w 0x178c3f289308fcf 0x228c44d8f0b0cba 0x1f9644f88a1113a 0x1f9a44ec29102d5) (w 0x40fa3f3c5e30cba 0x187c7b54f0ba106 0x210a7b5c6870342 0x1974423503f89ba)) (q (w 0x230426e87e6a107 0x20d445e88c9118a 0x186c2eb47e79186 0x424628e8546917b) (w 0xe962b5801f0749 0x26c34e810b0d35 0x1f343e3870b124e 0x256a085c44f1cba)))))) (q (q (q (q (q (w 0x12447d4470b80fa 0xd1c6bb86c51992 0x35de0bd90688f8f 0x4052440cc871101) (w 0x34b46fc9029038e 0x9544a641c78c3a 0x3b8c58c8b4e929b 0x333c1ca4b4f88ca)) (q (w 0x34b63448b1c999f 0x90272ec1d30645 0x146c63543018602 0x40562f08ac49f53) (w 0x3f0a063c0c70e2d 0x5a47bf47178522 0x276607a89d8a053 0x20bc620c2ff1881))) (q (q (w 0x20ba834c7530ec6 0x94c115509385fe 0x425e0a089eaa12b 0xb6284cc3fb0a19) (w 0x3ce614880f11e72 0x426e1fe83fb0c45 0x257a84ec14d13d5 0x1d8a84fc29101ea)) (q (w 0x275a850cf3913be 0x7d470a50a382a2 0x234c64350a58c36 0x1e45d650a790fe) (w 0xb8c0618cf6975b 0xccc1ae8b44a153 0x42ac0f68b44a157 0x74c19b8a6083db)))) (q (q (q (w 0x5a25a2c3350662 0x42ae19983310522 0x34d2394c72906f5 0xb82856c3f90c32) (w 0x54442150af8dc2 0x42ce0fa8fbea163 0x45608c8a490229 0x1bca524c0f11391)) (q (w 0x372a85ac3f90c32 0x59432c50b79cbe 0x28f466050b982c6 0x42cc0fa8e729983) (w 0x42f61288954a177 0x203260bcc170729 0x3e3285ec841217a 0x42fe0fd8a9b0426))) (q (q (w 0x114e1c98453182d 0x47a6dfc5fb1b7d 0x7ea08fc9330eaa 0x38b2860ca9b0426) (w 0x431602c90c3801e 0x42aa863c3332156 0xff47164cc39986 0x1544ad50c9801e)) (q (w 0x1a244ec50cb8666 0x33560b58cd493b3 0x16d2820c6d12081 0x242a866c3910dc2) (w 0x29c6482904714e2 0x10ea5f7c0c317dd 0xabc1b250cf9512 0x432e86590c6a1a3))))) (q (q (q (q (w 0x419a76cc4791db1 0xbe46e050d382aa 0xdec3ab875b138e 0x94c36e83510bc6) (w 0x3b9a6e0c55105f3 0x3bdc1ca8ca317c6 0x435e0a7813ca1ab 0x2c07b8e17027d)) (q (w 0x2f6286cc6831c2f 0x1d54171874904ee 0x1b74394837b0302 0xfc4592472983ba) (w 0x14342188542a1b7 0xfe46928b86a1bb 0x1b1c3318fcca1bf 0x237c2a181850a22))) (q (q (w 0xf1468e88cb11ce 0x16342d9862f2066 0x2e0c5b68b251e42 0x2da434186dd18b2) (w 0x2462745b382be 0x31c42d94fcd8016 0xccc19b835d1f9a 0x271c507822d03a6)) (q (w 0x1d543ab875b125e 0x2da4006837d142e 0xc141848b6b16e2 0x3ed4041808505ca) (w 0x4e409f814100ca 0x1b8c36e80f721a6 0x1e522d9d0d90d06 0x11f41d8839518f2)))) (q (q (q (w 0x3f427584d109a6 0x12122d9c6830b66 0x3dc628587959ee2 0xdac62c90d98a36) (w 0x24bc11681d30666 0xc5c7e682510eaa 0xb9451e8b2d16d6 0x53c0328fb50106)) (q (w 0x4e409f814102a6 0x16cc00586dd1c2e 0x385e8698b6901ee 0x26c45b690bf15c9) (w 0xcf417f84dd1caa 0x237c42a883904a2 0x14dc5b588e51176 0x54c0a780070106))) (q (q (w 0x4e409f8fcd0282 0x434c5b480f70b66 0x438670b86871552 0x2cdc0e98a9b15c9) (w 0x1d644978927045a 0xbfc5b683170eaa 0x239446f88391caa 0x438e12886dd0a6e)) (q (w 0x3bb41b585f716d9 0xccc2eb85e1043a 0x24bc507822d03a6 0xbfc18b87550eb6) (w 0x438c4788f0d11d6 0x2dac1288b45051a 0x20c0a08153029e 0x4fc83e8fcd00ca)))))))) (q (q (q (q (q (q (q (w 0x1b84554868721c2 0xae436e8b691c2e 0x2aa686980f70b66 0x23fc4208e55120d) (w 0x39544234b459212 0x9f43a54e179222 0x9f636e882710c2 0x4fa33dc3650cf5)) (q (w 0x3dc55490e1810a 0x12a425787d09553 0x12be1ac8f428953 0x2f44269847d19c1) (w 0x2144ad4bd19632 0x20c4ad4ce19552 0x188c4b88aa89e87 0x33865548ce11e86))) (q (q (w 0x9f27a1cd2d1551 0x242454188a104a2 0x9f641388c71206 0x438e4518a011ad1) (w 0x3f40058e1912b5 0x2aa43448ce11bc6 0xffc20a864aa1cb 0x150418c850d039a)) (q (w 0x2cb45158a3d0a7a 0x3afc0a98fb509a6 0x434c8728139027e 0x246708f431bc6) (w 0x2aa407e86890b66 0x184435790ae839b 0xee42ac858b0b0e 0x1a240e681a519b2)))) (q (q (q (w 0x2f420d2caa901fa 0x1a2407e81a51706 0x27ec5ec40fd9552 0x7367a68850834b) (w 0xee631080891bd1 0x14322d9c1f30669 0x27ec51746af87ee 0xbfc64f4aa9839a)) (q (w 0x150a5e8c6dd0b1e 0x30c440b4cd99342 0x308a618c379125a 0x278c4fa4ce19596) (w 0x3d3628d90989e87 0x146c285847d1685 0x3ed601f83e49687 0x286c53645b18b62))) (q (q (w 0x434e2a88b98a15f 0x2aa2872c47d17b5 0x5247644aa985fe 0x1b7417f8bd10d3a) (w 0x97c76450e78b1e 0x1b7417f90e70d3a 0x283c5e750e78b1e 0x24c41f387eb1a62)) (q (w 0x178c36e84d71422 0xcfc40b47eb8b1e 0x8745598b889263 0x2f3e28d8cab02fa) (w 0x268c28d8cab18da 0x31b486e86e298db 0x1d743a550e98a36 0x1f344158835101a))))) (q (q (q (q (w 0x1b7448a87cb1caa 0x2244e98de88f97 0x43a43708a670f96 0x54c0a080fd000e) (w 0x11145738155029e 0x1f2e28d8c6d0a86 0x10cc7128de919a9 0x143486e850b07f6)) (q (w 0x1d4a875c51b0a86 0x43ac87487cb14ce 0x3564573815301fa 0x146c6368543135a) (w 0x150c22b83c121be 0x1f2e28d80fd18da 0x3d3471c8d6b13b5 0x3f4253868901f6))) (q (q (w 0x1d9c3e5876295cf 0x31b42a189ad1ab2 0x146c84c8ae701fa 0x2c9486e88648f97) (w 0x1f2e28d89a30f96 0x237c573ce551071 0x42ec12f80070a6e 0x5040aa808b16d2)) (q (w 0xff45ad89eb13a6 0x2f3c5f48b9f0c12 0x1f2c2868b6d1956 0x20e2304c0fd0a36) (w 0xbfc0038d6b8a6e 0x1d74045892d2176 0x18c45ad87cd13a6 0x2b1462885e107fa)))) (q (q (q (w 0x5545b48f1f04be 0x1114208814102a6 0x1b7430485430a8e 0x146c3e5850d16da) (w 0x14dc472460981fa 0x18247a6c8f11c73 0x15c4ed46098f96 0x2bfc09f850d0906)) (q (w 0x288a85dc68901f6 0x1b4c5ad86ad17de 0x2c945c1841507ee 0x1a0c07e851b0a1a) (w 0x2d6c0458f6ea1bb 0x31441fe8f1d21bf 0x151c39a841102aa 0x182434190dd0a86))) (q (q (w 0x146c3e590bb0a1a 0x2e7c18c460981fa 0x3f40bb81730f92 0x1f2c7a1850a8f97) (w 0x19743f547cba132 0x1d8c3b387910ea6 0x77453047eb911a 0x2d144fd87e514c3)) (q (w 0x2454003827d0fce 0x55403287e11c46 0x29240a08153029e 0x1b843f589eb13a6) (w 0x309407e82b90dba 0x1f2c84c8a8f0c12 0x3ac18c427d9346 0x59c0b587c905c6)))))) (q (q (q (q (q (w 0x284a18cc17702e6 0x1e443a990931e2a 0x22343b189850ece 0x143421989d28f97) (w 0x151c22281530f96 0x3f484c827d0a86 0x9f65478609184a 0x163c2a884a91111)) (q (w 0x1d4c32e85e30d86 0x1d8c4c287670f22 0x38ca254c6dd111a 0x27ec53047cb93ea) (w 0x137417f87e721c6 0xd444d547e58dba 0x24444508861118e 0x1c7118b450fca))) (q (q (w 0x1942628af10fc2 0x4fc0a0815302aa 0x309407889eb1492 0x14742888a8f0c12) (w 0x38bc25447e584fa 0x182461280fd0fca 0x9f613e8511151e 0x27d44ec853d1aad)) (q (w 0x272409f8f250272 0x129c34480fb20e6 0x3dc213ec0fd04fa 0x3f413e8b5b16f6) (w 0xe3c2088fb08953 0x237c57388e48fcb 0x3e1c08547e78a6e 0x23c446d883b0b1e)))) (q (q (q (w 0x2da412f87e711d6 0x5040a9815500ca 0x1b7407889eb027e 0x42e13e8b6d0c12) (w 0x5e4003836b218d 0x97c2d887e702f6 0x3ac0a0853d0a7e 0xf0c304813f0276)) (q (w 0x2dec5b4851d16da 0x12a428b8519072a 0x9f407e810b16b6 0x3f40858b5b207a) (w 0x2cb47bc410b84fa 0x257c8658dcb02f2 0x53c18c870b1bfe 0x2bfc09c848302a6))) (q (q (w 0x9f4085868901f6 0x35ba085c60901fa 0x219c0a0814f05f2 0x393c0ba817702e6) (w 0x15444d189e3164a 0x1d8c3a98c550f22 0x1a0c30480fd111a 0x38b213ed0990216)) (q (w 0x178c1a88a3507ce 0x1d942a88c550f22 0x22343b187910ea6 0xbe628e851118aa) (w 0x182407e827d1c5e 0x4fa13ec10b0d06 0x9f40788a490f96 0x3c9213ec10b0d06))))) (q (q (q (q (w 0x3ec275907313b2 0x42c07e827d094e 0x33d41a88a3484fb 0x237c47388550aa2) (w 0x215c3fd88f28953 0x2d9c2548537089e 0x144428e83e707fa 0x12a65b6850b1c5a)) (q (w 0x12a22d8cd1d08e1 0x3c9c5928f210b1a 0x2d6c5bd8b690f2a 0x288c1a290a88953) (w 0x22c432861b047a 0x3c44f5813f02aa 0x182407e84a9001e 0x8f613e810b0d06))) (q (q (w 0x134c23e8ced077d 0x8f407d84eb15fe 0x1824085868304fa 0x1b74618410b81fa) (w 0x138c2748c16847b 0x9f6309845d09d6 0x28345d88a2b05b1 0x368424280c30a06)) (q (w 0x11046d181350a16 0x15245cf8e53179e 0x146c4328ae920ca 0x184c2dd845d01fa) (w 0xf7c6a644a98216 0x184c69883f90b6a 0xcd432e8aa88c13 0x5ac3b3888d02d2)))) (q (q (q (w 0xc5c4988a708f97 0x1f8c3ae87af06f2 0x137457990e30fda 0x22823f5c6dd05fe) (w 0x209c4888a8314c6 0x1f8400387eb118e 0x368c03283e70f96 0x16347288c1d1b6a)) (q (w 0x16ec07e8ba30fee 0x25dc0aa814f0282 0x144481884c514ce 0x12a4432860915d2) (w 0x42c22e86130dc6 0x431c660836a8fc3 0x177c09a8e0f03de 0x184c1fc90b51c8a))) (q (q (w 0x53c53387e1151e 0x1b8c30489772062 0x184c22e80fd10ca 0x42c69684a90216) (w 0x142c2498c508953 0x12a4085860f0fc3 0xe3c1c985028fd7 0x12a486e47eb8fd6)) (q (w 0x357c6a987e08fef 0x12a4085851b0fee 0x15240a987ea8fc3 0x2d6c81e813a8fd7) (w 0x219e29e87f793d6 0x437a444c4a901fa 0x41943f58b250d5e 0x42c07e86151112))))))) (q (q (q (q (q (q (w 0x433462847eb8952 0x239471f88549113 0x1c172853711ce 0x283411b90b305b2) (w 0x142c1ca808b0186 0x2d6c0788d5913a6 0x1f8426b888907fa 0x143483286e310ca)) (q (w 0x53c0a080fd0fd6 0x1f86254810b0a92 0x54c3f083930fc9 0x1fac43285490a1a) (w 0x1f8625480fd10ce 0x30323f2c3511361 0x239441c88550cba 0x53c003853711ce))) (q (q (w 0x38e23f5c14102a6 0x1fae3f5800709ba 0x14dc4738a2911c9 0xdec3ab89c71ffe) (w 0x1b743f590c7066e 0x50428d851101fa 0x2dc42a18153098a 0x1f842a5861502aa)) (q (w 0xfa433c4a90216 0x22262d683e51df2 0x42cc48acb970c8d 0xcd404581e9046a) (w 0x2d6c0788291027e 0xe5444488670fd6 0xf0c0aa85190a2e 0x146c0a984c501fa)))) (q (q (q (w 0x42c3f0854b0a86 0xb5419a49318952 0x40f402c813f1357 0x24c40078e2d13eb) (w 0x222443387eb0dc6 0x54c0aa84c5072a 0x152c28d85190a2e 0xf0c08587e10a86)) (q (w 0x2d6a3f0c0fd0952 0x150424989eb2102 0x35aa433c51701fa 0x1fae0a980070fd6) (w 0x23c2444ce0d11bd 0x286c44485371bf6 0xcdc13b837b0eaa 0x1643f590c7066a))) (q (q (w 0x125c35886d30a1a 0x2d9c2858b5b08e6 0x2dc431c86351ab2 0x1b74370860f0c2a) (w 0x219c2a3814108de 0x3f43f08b510a2e 0x405a444c4a90216 0x22ec3aa855103ba)) (q (w 0x94429b837b11be 0x91c19a8b6b000e 0x315c16b82d5066e 0x15c02c8b67027e) (w 0x35642868b5b07fa 0x11bc5b486dd0dc6 0x145c43385470282 0x222407e87e116a2))))) (q (q (q (q (w 0x2d6a16bc4a90216 0x14343718d5913ea 0x3f43f08b510a2e 0x24c6254810b1112) (w 0x38840ee8df70ea9 0x24c443287ea93eb 0x219c2a3888905ae 0x42c3f08b510a2e)) (q (w 0x1a246ed42d78952 0x219e1eb83be8fc3 0x3734269821d0c96 0x42ec28d853d1b96) (w 0x38640a7833312be 0x4e4792805500fa 0x129c08587e112b6 0xb5c34480fd01f6))) (q (q (w 0x14ec85d48898952 0x11a41df80fb09a6 0x12a416b86891112 0x40ac085c0fd0216) (w 0x253c12989a885af 0x222634383188953 0xcf439480f11ee1 0x1c29b88551176)) (q (w 0x97c0a781410d0e 0x2dac5b6815516d2 0x42c30b8b670c3e 0x142c56187948e53) (w 0x42c30f86170e52 0x42c34386e302aa 0x2eea394c2d70a92 0x22ec47382ff19ea)))) (q (q (q (w 0x24c6003853711ca 0x1b747ff85371ff9 0x2d224afc51b0a22 0x257c83e87fd0282) (w 0x94c49890c7066e 0x1b7430f861716d6 0x14445b6810b01fa 0x42c34386e30a36)) (q (w 0x145c1ca8975098a 0xb5e39482d70a32 0xe5416b84fb1a15 0x1ca428d85190a2e) (w 0x392216bc10b0d0e 0x53c41c885505fe 0x14dc473814102a6 0x2d6c5e4850c8e53))) (q (q (w 0xb5a3fec0fd13d6 0x37e216bc10b18ca 0xecc6ae8db902da 0x110402b8afb1263) (w 0x3f430e899b0766 0x257e16b810b0d0e 0x26a630f906f0a19 0x3ec09c815518c6)) (q (w 0x42c4af82d712b6 0xebc1ca495f81fa 0x146428b853d09a6 0x1a1c07d813912be) (w 0x42a16bc2d70216 0x1064655495f98ca 0x151c509c4eb1632 0x298623e89ac946b)))))) (q (q (q (q (q (w 0x1a1c0e382cf0d69 0x3c92167cc090c3a 0x150429f89d91f72 0xb5c07e895b0272) (w 0x3142531c4a701f6 0x55478f86e30c2e 0x257c28687fd0822 0x298c16b810b0d0e)) (q (w 0x1ff429f87f68ffb 0x3f653182d701fa 0x3f216bcbf31ee5 0x1cf207ec10b2056) (w 0x6042c3410b8dba 0x1fde51686c48e7b 0x11cc75d47fd8dba 0x2c6434f8b0b0fc6))) (q (q (w 0x2d0a4afc6dd09ae 0x258a516cac517c6 0x29b41ca87d9182a 0x28b2531c28518ba) (w 0x62c6e94a2d96a2 0xb947d04a7185de 0x2bce34586e295cf 0x2c6257fc3f31631)) (q (w 0x2bfc4cd8b150bf2 0x17e630c8ae909d2 0x22bc4588dc1111d 0x22cc45b88b5109e) (w 0x3f844f44aff81fa 0x244443088a106a2 0x13124f4c0fd0dba 0x135c5cf869f05e6)))) (q (q (q (w 0xd4457b4b438dba 0x2e1c6918608968b 0x141421e460987aa 0x2dc67d28b3e9693) (w 0x2282532ca651149 0x29944474bb1a1c6 0x3f445b88b1102a 0x3032532c1550282)) (q (w 0x22d442788331afa 0x53c0a080fd116e 0x216c71f89049777 0x20a43f2880e9793) (w 0x5045e48a311d92 0x209a3f2c155029e 0x5043f289031462 0x2eec5408bb102aa))) (q (q (w 0x53c0a0813f00ca 0x18543088b110986 0x135c58c8d5f0dc6 0x1d4a3f2c54909da) (w 0x1d9c3c8888d1422 0x28461f383f70ec6 0x2054452844f1af5 0x22cc45b88a91162)) (q (w 0x3e6c4bf89b09763 0x25325e7c14f0282 0x2284463890d00d6 0x23944888909104e) (w 0x1d6419889270d42 0x5e41be836b052a 0x16342db8a8102f6 0x26a401485871776))))) (q (q (q (q (w 0x2c4409f8483097e 0x3f436e862315e2 0x53c0a084ed09ae 0x284225fc55902aa) (w 0x4fc28684830106 0x135c25f861f1622 0x16de2618dc6897f 0x1a8612f844f17a1)) (q (w 0x22d445788151066 0x50407e88b31152 0x2914462494d82aa 0x26a60a7814110be) (w 0x1b8c2db8bff097d 0x15243f284e31632 0x16de0c5895c897f 0x243c4bf81451ad1))) (q (q (w 0x36ec46447e59086 0x284619b89fb06a2 0x1d6c227825f1869 0x26c41bc8ae51d92) (w 0x51c4064bbb8dba 0x2fce07c8c7297c7 0x214225fcebd097d 0x218c073882b191a)) (q (w 0x1306260850a97ff 0x3d1445444bf897e 0x2cc425f4c0d81fa 0x30560a08e3e897f) (w 0x294c31886611329 0x283c2cd85990d3e 0x1d643ad8c9f124e 0x239c12f8df1089e)))) (q (q (q (w 0x222c46c88fd1052 0x1b745e78c151216 0x3312330c1550282 0x1ce43c085e302fe) (w 0x1a442c789d10ffa 0x1b7470e49958aba 0x2656469899494a7 0x97c6f8844f02b9)) (q (w 0x2154407882b10ba 0x150a612c85f10c6 0x40cc76444bf897e 0x2eec3fe869115ca) (w 0x12fa5ddc1550282 0x2cd45f844bf966a 0x97c72a44bf897e 0x30c629b88e697e3))) (q (q (w 0x2cd42a18c75097d 0x5140a4880e897f 0x54c3898b92986b 0x20aa62bc0fd0282) (w 0x5244214be397c6 0x3d2c4074c63904a 0x1f92639cec91052 0x2ffc5e490e31882)) (q (w 0x2ffe0ba90288fcb 0x1432620cb350a85 0x310425f8afb1612 0x2bee6be88b6897f) (w 0x15240a98c750a05 0x12fe59a8c41097e 0x227a584c4931a7d 0x323607e88b31462))))))))) (q (q (q (q (q (q (q (q (w 0x22d44508fe11ba5 0x97c5344ced81fa 0x25fc7cd86c69a17 0x40cc4734d23921e) (w 0x355e6e788c49a5b 0x29a6227835114d1 0xc9a6b5cc73104d 0x216c4828d6f86a2)) (q (w 0x2bea6dcc4a714ba 0x249c34e8c8514e2 0x50436e837d0eb2 0x29c607e81530e26) (w 0x228c5008c85145d 0x16453f8a7104a2 0x132409a87cb0a1e 0x36e406a80f301f2))) (q (q (w 0x3f40a9871318e6 0x29c60a0814f02aa 0x50403e80830f95 0x54c2628511029e) (w 0x32145188afa9b83 0x3f40a987130282 0x1d7418b8bfa95f7 0x370457d869d0fda)) (q (w 0x133c2418aaf00ca 0x55436e8c7314e2 0x1c4c2888db9098a 0x5040a780fd02a6) (w 0x1b240c38c888fdb 0x19943ce89c70ad6 0x28bc3aa87570cc6 0x2184568835118ae)))) (q (q (q (w 0x235c47d89111212 0x36e43f688b5110e 0x1b742c683d70dc6 0x50427484a7078a) (w 0x3f40a98713029e 0x1f2a3cec9790a22 0x132409a8a7f150e 0x50407e80f301f2)) (q (w 0x296c6e04a71829e 0x1444538813f00fa 0x3fea52dc153098a 0x348c776858f2066) (w 0x283c3ab89c718e6 0x29c636e837d0eb6 0x29c4450907113d1 0x1b8c6dc8a5b15e2))) (q (q (w 0x50404b879d1746 0x54c3898155029e 0x150c4bc851101fa 0x28c23cec4bf09d2) (w 0x2d043e54a5b80d6 0x50407980f90992 0xd4407347cb829e 0x39e36e86c90d86)) (q (w 0x16c04a8103024d 0xcf46f780d9030e 0xa3c19a405b9b9e 0x22dc431805b1192) (w 0x39c44588d911fa 0x26bc38789c70e12 0x1d543ab875b0536 0x924132837d0026))))) (q (q (q (q (w 0x32c44b285e10b9e 0x120c267850f07ae 0x37040328083015a 0xe4436e8ee9027e) (w 0x31cc4bc84c509d2 0x144407e81530e26 0x16e0a0814f02aa 0xec40108ab90fd9)) (q (w 0x55409f8a950116 0x1b8c3e5855712f2 0x14440a984c50f3a 0x12fc27480970a86) (w 0x40e12f8bd0812b 0x49e57286a11f35 0x2aa419b8eb10665 0x1a8448743b1945e))) (q (q (w 0x16c09383b111ce 0x155c0aa8c73012a 0x3f438989791b72 0x1b8c3e58141029e) (w 0x14440a984c50f3a 0x12fc27480970a86 0x109c227890c80b7 0x4fc1cb8cb100ca)) (q (w 0x17541f38505099e 0x1dd44e386c90bc2 0xd4462b87550eae 0x2394488882710c2) (w 0x1b8c2ab87cb00b6 0x150c28884c50f3a 0x12fc27480970dba 0x16e0aa8153029e)))) (q (q (q (w 0x152a04ac16d17fd 0x16e25f84e900b6 0x97c46d8a6911e5 0x53c5b68729184a) (w 0x2d9c0aa8b6902a6 0x5b43f8868a82db 0x1c4c7a684bf0dc6 0x54c288805b01fa)) (q (w 0xec661888f282db 0x1784124892501cd 0x1b742d28ad70c92 0x197452883e4884f) (w 0x1b7407f83e30046 0x1dbc572402381fa 0x7d419b8b6b145e 0x1b7419a833103a6))) (q (q (w 0x2fc01143e38762 0x35b4116402382a6 0x370414a8b6b0552 0x1a8603287eb01fa) (w 0xccc2bd8dcd13b9 0x2c76181f51c2a 0xf8c011813f0d42 0x1d543ac892f124e)) (q (w 0x109c5b6825f125a 0x1fac86486e30d16 0x12fc288853d02da 0x2da40a781411e9a) (w 0x3f40a9871302aa 0x2152011c05b0762 0x22a0b6c8570a6e 0x38941f1c0c31ae2)))))) (q (q (q (q (q (w 0xff428584850016 0xe3c28687eb18a2 0x16c0aa84bf0722 0x391c46d40238046) (w 0x18c422788a91072 0x97c496875b141e 0x172c2c28b6d0302 0x314434585e10bee)) (q (w 0x1b74371850d1956 0x2da40a08391071e 0x3f40a9871302aa 0x25c1ea83df0a36) (w 0x8e02d84bf0046 0x109e5b68f650ead 0x152c1c78b431819 0xd4451487f9124e))) (q (q (w 0x12fc288851d02da 0x16c7a6865d0046 0x16c1d880230a92 0x12c625888ba80b7) (w 0x12fc0118b6100b5 0x21545728f4a8047 0x216a02dc14f0282 0x28bc1a88a0114b6)) (q (w 0x53c0a08c730cba 0x35f47a546a182aa 0x53c0a080fd109e 0x185430886a08e1f) (w 0x3e6c50790328e53 0x1984517875b0d22 0x1ca4612835118ae 0x1c4c639805b0e1e)))) (q (q (q (w 0x5540a7814101fa 0x228c52d89048e1f 0x3f445b86150c22 0xb40e2803e8e53) (w 0xebc2c384d307ca 0x29c464f89050b1a 0x1ca4487825f089e 0x1b742ac870f11ce)) (q (w 0x1c4c63984c50dc2 0x53c0a0851101fa 0x13a404b854302aa 0x71625f802312ea) (w 0x40ca02dc6a100b5 0x348c02d88e71eda 0x1d5c3ad89c7141e 0x186c4a68af106fa))) (q (q (w 0x31cc0e286170c1e 0x50407e87130dba 0x150c2888155029e 0x8c4ba84e9012e) (w 0x41c4518405b897e 0x185430888a11206 0x209c07e88b50282 0x185c48141c582aa)) (q (w 0x40cc64389090b26 0x1b240e2890d15ee 0x198c33289c7141e 0x315c51787570eb6) (w 0x2444413886106a2 0x16c472888711ae 0x13a404b85430a22 0x25d438983c50dba))))) (q (q (q (q (w 0x50407e8023097e 0x40da02dc155029e 0x271c6b48a2909ae 0xec41a88c570eae) (w 0x3f425f89750e26 0x16c0b68f4d0282 0x1f9c47541c5829e 0x2a6432d8c230c2e)) (q (w 0x24b43ac89270d3e 0x1c4c36e8b6d04be 0x31421d7cf4d01fa 0x25c26b83af0c1e) (w 0x16c5b481c50a36 0xe441c7814102aa 0x8e01184bf12ea 0xec40a28a111ad1))) (q (q (w 0x14742628f4d02da 0x2d7c26b84e90a36 0x25d438980230a96 0x150a011c4bf01fa) (w 0x110409a84cf0a0a 0x8c1d484e90876 0x26242a1405b897e 0x16c3708b01099a)) (q (w 0x12fc01183a909d2 0x16e25f84e90a96 0x25fc42b8bf110b5 0x203c0a7814106a2) (w 0x7160aa814f06a2 0x2414487825f1c2d 0x178c846869e875f 0x39e36e80e70cba)))) (q (q (q (w 0x3746e78ceb1191 0x22dc47988631146 0x1a860a7814101fa 0x39c4308b451211) (w 0x271c493907b0d42 0x2bc41be87570eb2 0x368c22087f100ca 0x12fc36e83ab170e)) (q (w 0x53c0a0805b0046 0x144407e871302aa 0x2bcc0a984c50a36 0xc9a073c05b01fa) (w 0x54c3898141038a 0xebc47941c581fa 0x53c0a08c73038a 0x3f40a9871302aa))) (q (q (w 0x20c485e8834838b 0x374c3aa80dd125e 0x2bc40688a6506fa 0x142c5068ac318da) (w 0x16140c081671ac6 0x1c4c0aa81410dba 0x15641ef80fd02a6 0x251403f808500ca)) (q (w 0x368c579839107aa 0x39c2a183d5170e 0x3f402d8023097e 0x1544689875481cf) (w 0xebe06e89b2864f 0x22d442280dd19d9 0x1c3e07e871311e2 0x54c28881c50989))))))) (q (q (q (q (q (q (w 0x1ca654c8bc8838b 0x41ec0e2854309ae 0x1d644938613029e 0x1b7407e871306fa) (w 0x10840aa8b730e1e 0x8c073861d0c42 0x71602d814102a6 0x714387cc6d012d)) (q (w 0x39e01180e70c26 0x15144bb851b0c11 0x16c01184bf0722 0x52400a41c581ce) (w 0x16143948d228c13 0x1d640c089c7124e 0x438c1be8a170eae 0x156461a8af118e6))) (q (q (w 0x2e1c6d1806500f6 0x135c1ef83d5128a 0x8c25f83910dba 0x1444073854b038a) (w 0x33ac45047298a3a 0x231c09d80650112 0x218406e8dcf028a 0x1ca447888b5121a)) (q (w 0x16c01180fd0e26 0x131428e81c501ce 0x4ea394c0e70a92 0x1f944f4477581ce) (w 0x2dcc61a850f1586 0x1ec03f843905f2 0x1c4c3ba8065010a 0x2d7c26b851d098a)))) (q (q (q (w 0x187430c86210a96 0x12fc07e87290dc2 0x39c02d80230842 0x1c3c011405b838a) (w 0x25d402d4023838a 0x22a2011c4bf0046 0x16e07e88ab0a6e 0x39e41c85371075)) (q (w 0x2bdc7fe90331045 0x7160aa86dd06a2 0x283c0e28d2d1051 0x8f43ab875b138e) (w 0x50407e8bb11aae 0x53c0a98155184a 0xd4e1a98e12838b 0x3cec5d882ed0389))) (q (q (w 0x35407c86e30c46 0x2cd468385a91c16 0x131428881550282 0x145c1a985010b1a) (w 0x3f40a9853d0a36 0x341c2138378838b 0x2d9c59a835105da 0x7140b683b100b6)) (q (w 0x14440a781410dba 0x54c28d84c50a7a 0x22ec81988c4838b 0x40cc4594427902e) (w 0x109a25fc8a9102a 0x26cc5b782770662 0xdf43ad8a0f097e 0x109e57880fd0dba))))) (q (q (q (q (w 0x213c40a8b2f1165 0x109c17688b71152 0x382c37180d50c36 0x53c0a08b351a0e) (w 0x14042c684c502aa 0x14f428d851706a6 0x7160e280fd02a6 0x109e64381871c8d)) (q (w 0x232c43988df11b6 0x1fec4e3844f0d92 0x198c332875704be 0x16a4517837916da) (w 0xd4417683c51a0e 0x2da41d8805b166a 0x14042c681c502da 0x5540a781410dba))) (q (q (w 0x54c262853d0a22 0x16b45d141c58a36 0x2d9c57b8b6d0e1f 0x1ca61d885110046) (w 0x21cc3a7842711bd 0x2daa213c25f1196 0x14dc3b780d103ea 0x74c5268b6d084e)) (q (w 0x1b242f087290bae 0x198c3328757138e 0xbb41e28a2f06f2 0xec402d8b3506a2) (w 0x2a9c33f816d16d2 0x146c0e286e10d02 0x3f436e8511098a 0x53c0a080230d1a)))) (q (q (q (w 0x340a0e2c15502a6 0x373c45d44278b46 0x3f4068853701ba 0x178c2e2472980b6) (w 0x1d5436987af0762 0x191c1bc86a516da 0x8d419b81d30dc6 0x2b0c19883350476)) (q (w 0xf9c24280c31c4a 0x1ca4286850b17d2 0x2c941768b8316ce 0x5b402d80e709ea) (w 0x1b740e28bdf0a86 0x54c0a781410046 0x62c48f8316838b 0x217442d884d0aa2))) (q (q (w 0x26fa3bac6dd101e 0x71459a8b010752 0x178c46143a98a7a 0x37431786a116de) (w 0xbe474280d11c46 0x10f4032808500fe 0xf5c1d4858d06a6 0x1d6c50785011946)) (q (w 0x187457f82ed06fa 0x145c07e8c551aa2 0x1a3429e851b0a32 0x54c262814f0046) (w 0x10840aa8b730282 0x1b740e286e30c42 0x230486988c885f3 0x9dc1988d571186)))))) (q (q (q (q (q (w 0x4fc06a89b316de 0x1ebc17c83e70872 0xbb43ba837d0eaa 0x18743108b7315fe) (w 0xd4c2c68d510dc6 0x3f436e8c550a02 0x53c0a080230d1a 0x14f40e2842102aa)) (q (w 0x146428d8153098a 0x5e46d342f98a2e 0x3f3a1a9ca7703fe 0x3a641d4c36b055e) (w 0x272405f83530662 0xeb41eb8d991bd2 0x53c07e80891b46 0x54c3408a670a36))) (q (q (w 0xbe437080230cfe 0x2d1446143ad838a 0x1a8406e8b6f10a2 0x53c0328e2314ca) (w 0x2bc41be8757138e 0x34436e814102aa 0x2d14464443981fa 0x1a8642888c3118a)) (q (w 0x2054447855113e9 0x2dbc45b88b1115e 0xf9c09f80d50d42 0x53c07e8439087e) (w 0x1a040a984c50a22 0xdf43ab89c70cfe 0xbe43708d5115e2 0x71428d85190a2e)))) (q (q (q (w 0x1b740a081550046 0x143c5618e2c8873 0x23bc5a288f28d43 0xeba3bac85711da) (w 0x2d1445943af8282 0xebc45b88b1109e 0x10e452382770eea 0x1b741be8757138e)) (q (w 0x14440a7814101fa 0x54c3408a67098a 0x145c17c8d5115e2 0x8c0e2851b0a32) (w 0x2644459443982aa 0xbb445b88b1109e 0x3f436e8af10872 0x14440aa814f0282))) (q (q (w 0x145c6a88153098a 0x8c0e2851b0a32 0xf0401789c88873 0x71421c8da3075a) (w 0x8c17c867f0d02 0x28ac7e78e84875b 0xf5c829821502d2 0x1e5c2ef85d51a6a)) (q (w 0x2e1c62d8fc9161e 0x2a9c33f83ad07f2 0xbe4370868114ce 0x54c011851b0a32) (w 0x3bba17cc1c502aa 0x33c42d18fe30382 0x71486d850c875b 0x71601182f90a86))))) (q (q (q (q (w 0x73a17ccb350a91 0x40a011c023038a 0x4e2081c023088a 0x37c20e2c0230a7e) (w 0x8c222825f02ba 0x73e2768bc082bb 0x168c33983110d71 0xf063088bf71582)) (q (w 0x19bc7098bbd0db5 0x10e601180fd16a2 0x574484810311fd 0x1b7412f8c9f1eda) (w 0x4043898023088a 0x20aa080c14901fa 0x24b41bd82ed06a2 0x1b7458187cd0eba))) (q (q (w 0x1e5e12f8023088a 0x14fc3cecc7d16a1 0x36466547cb8046 0x6fc4da809b01ae) (w 0x1eac2ce81b704b6 0x1a7428a875f0ed2 0x3e6c69184e109be 0x271c49387090cc2)) (q (w 0x315c3ab87590eb6 0x23e442f897f1086 0x22cc486888311aa 0x111436e87cb11c6) (w 0x54c389814f0282 0x6fe011856301fa 0x5540df879d1049 0x2d420dfc0230a7e)))) (q (q (q (w 0x8c2a0846921ca 0x1d5428a8adc8f57 0x154427084df1e96 0x24043308f9b18ae) (w 0x235447c885f1086 0x129c0df87ab121a 0x54c389814f0282 0x1e7448341bf81fa)) (q (w 0x6fe011853f037e 0x8c2348b350ffd 0x20940a38f4a8f57 0x145c28e8ee310be) (w 0x25fa3e5c0230a22 0x318c6b483370262 0x138c58c8ee30836 0x1f2c2a384d709da))) (q (q (w 0x22cc48682ef1f36 0x6fc01180fd0f56 0x2d4459a8c7c8263 0x1f3648781bf88d2) (w 0x315a098c0230262 0x217c7cd8e03143a 0x2d4448689071202 0x53c285847308fa)) (q (w 0x4c434280230a7e 0x130626085468fcb 0x24341778f9b0f96 0x3f43f287ab1166) (w 0x4c601187cd0262 0x26523d5c3d30999 0x16642f685e30a26 0x294c60a8bbb1452)))))))) (q (q (q (q (q (w 0x53c61283510282 0x1f36312815502a6 0x1f344848797104d 0x1d5450d81411762) (w 0x1d644938757138e 0x309462b875b141e 0x54c0a780fd0e26 0x337a3e6c62502aa)) (q (w 0x104424183ff00b2 0x14fc3e6850d0a16 0x4c4253802301fa 0x57432e89088f9b) (w 0x30d46128d6b1e96 0xf4c65a84c50e26 0x145c28e8b351dc6 0x8c07e8511082e))) (q (q (w 0x1f344b581310c4a 0x26d439e81008fcb 0x284465a80d5098a 0xf4c4b18829028e) (w 0x2cd4771886307b6 0x14fc20b85170a3a 0x1cf607e88b70046 0x1bec13d8349018d)) (q (w 0x18c42f385e50ed2 0x327c507859b0d22 0x97c26f87570eb6 0x20a43308df109c2) (w 0x54c0aa8863108e 0x111436e8141029e 0x222c48586250046 0x22dc17788fd11b2)))) (q (q (q (w 0x1cf44b580c781fa 0x1f9448885590262 0x40461a8d6a8bcb 0x71407684c50e26) (w 0x144428b851d1dc6 0x406260802301fa 0x179434281310f9a 0x4c406381008983)) (q (w 0x130448885e50d0a 0x11f45098a2c818f 0x8c063851b0a16 0x4064ce8022818f) (w 0x11f4266842f0a11 0x115c22883951632 0xe52098c1010046 0x115c228810118fa))) (q (q (w 0x2cd2063c023018e 0x1a04011851b1a3a 0x11c41e083948203 0x3f4601850918f2) (w 0x73c34081310046 0x13ac080854702aa 0x203453e88168983 0x11f462e83948bcb)) (q (w 0x15640118d1d0982 0x130606386810202 0x3b122bac5750dc5 0x19c418881c31d3a) (w 0x11c461183db1f6e 0x143463c83ff00b2 0x3f409a84c70dc6 0x10e42a381550ab2))))) (q (q (q (q (w 0x8c260850b039e 0x40434084eb0262 0x2c8c2864661818e 0x10e478f86610e7b) (w 0x73c2a381550982 0x1a0427581310202 0x342a063c023018e 0x2db45b4813186a2)) (q (w 0x2d9c1d88b511dc6 0x1444063844502da 0x147428b851b0046 0x105c28b8997039f) (w 0x15c09f44398046 0x38b45ad80ff0983 0x3f40a98d591f9a 0x151a330c439018e))) (q (q (w 0x8c5a8866118ea 0x5745b446618872 0x54c0aa80e71502 0x2d9c21c896b00b6) (w 0x1f36063866116da 0x1d6c50790150c61 0x2da478f8df104be 0x54c0aa80e71502)) (q (w 0x2db402d84450dba 0x8c3e683b10cc2 0x38a330c439018e 0x142c33085470926) (w 0x13745e746618872 0x23bc0a988431502 0x3f4459890d018e 0x1f36330802308ba)))) (q (q (q (w 0x35643b180850275 0xe5421c87cd2132 0x1984228845708ba 0x125c69f47cd8046) (w 0x10e41ca87cd1846 0x198422b845d08a2 0x51c3cb47cd8046 0x2bc23f2c80d1056)) (q (w 0x3c4c64f81cb0332 0x8c22286dd0b1a 0x3fc64887131dbe 0x38940a081530dc6) (w 0x10c4217813b027e 0x4264285850d0866 0x117421c80c701fa 0x1f34011866108be))) (q (w 0x25fc06e8df28333 0x3f44598843118a 0x210221cc14f0282 0x3f541d746618fca) (w 0x3742f2825f0f2e 0x3f406380d10cc2 0x2f2c14f0282 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14362820694),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(17,1704031),(24,609136020348457254126055964822),(27,963853888912629777),(32,114910240563337),(33,62870636630567371377090700),(45,117661569376310),(46,916151800548483178192161341490),(51,11677712430),(52,100949106390483070995275783),(57,1121528813198770333),(64,8781582520977380950155),(74,76171182144862932320731270),(75,16980312272),(76,14765203601),(81,747786514375139103323181146126),(84,1040449725315334291),(85,32340979549718945017839630),(91,1433745),(99,15705235551),(100,5111783788617615375139096348721324),(103,8117522243524672815244),(104,117660227911766),(113,120960843415712),(115,963883580156272664),(126,1499231),(128,136904030478431),(129,36574175471426181462695953),(133,28714202090879456077152278),(138,455612715245090992391564951686),(143,626464155521392693811075285024),(147,41875550155597596905993721768717787153),(152,37783101309053563100700689),(153,959370085461631116),(171,10537345169),(174,37783101309055210757496849),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,963883580424708124),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,194620672491619),(198,1116992773615460380),(200,10846928735012546469894),(201,10847144907794660253719),(202,411078048925814595148352666896638757109794),(204,16644915295),(210,94909974701381909530165295),(211,819750800968704134),(212,1035927981531660455),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(223,16174997713),(226,14832287839),(227,9150666051479267893455),(230,623978000606350357941365178400),(231,128657693196383),(241,247605539200129040543652315146),(242,777516413555760094553181634604),(243,10994736881380184383498),(245,8892389086209204658342),(246,1139513522344231051),(253,76473450479738993033724076),(254,1053937981860438154),(255,1053944578930204810),(269,66498447071048940081250442),(271,8892402621749917253808),(275,1071908391649337359),(286,792337845949288187664567566368),(295,13577348635934796931113),(304,2271877479334687806636249575604240),(312,131953275027600),(313,13652221056713162055778),(318,9335137995265630986447),(321,11437247068317056942099),(324,11806461172968749006865),(325,11289668611578937106450),(329,102266796671155),(330,100067639189650),(331,56221839838157080735432850),(332,102266796662930),(338,1135009922515615900),(346,8781582520977380917383),(350,626472924403076050965243756749),(358,9113538351959217987754),(359,4949502224333669549936963355074711),(363,8781690634856966840489),(367,9076626847212990808115),(376,132505916383377),(380,13960282272),(384,71939720181063231424790694),(394,136351858475160),(395,11806492698715896414225),(396,9150693046683383709830),(403,11843372707404541911114),(404,139104865222809),(417,960671695881713977011655163933),(418,9076640358011872919699),(425,5010334588191270687058196178256010),(426,1679443),(427,2515266397298923014271456770277404),(435,138551150198940),(436,9335151509361906786461),(454,14499591248083033849922),(464,16510705895),(466,487301631484064890391735115939970007236679),(467,6775131975356348764950071230414920),(468,623997043992387318849557766300),(470,41875732796355505153148510329858605230),(471,48662769512706236603564057),(472,1135024767666978911),(474,74357719524866509396623495),(476,932341339932147846),(480,5050929130654898388133854865440920),(484,75264229273503114548084790),(497,4766888729821300434648901010669702),(502,1486230763086635018),(503,1540282755446235158),(506,1139541563380875469),(513,9335174032858675601589),(519,8781690624410935222407),(527,15533207919153485086776),(531,5050929130655156665074382762852558),(540,623994322211922494830001512535),(553,626472622171621152804837105864),(554,116562259992721),(556,1121528814205788361),(557,2515288693821595256373964144181282),(563,132505379938449),(566,1085494517279621265),(573,1522263958689046546),(582,112443752373287389384572978),(596,4169216388078565064718),(597,1139547060938899656),(599,9335169526509195452597),(600,4178636929830254671708194251145271),(601,76473745677189818688970968),(607,111230030769542853118722102),(608,13624328331),(610,121506236194840),(613,1049465169229701254),(618,69521167673662056447795350),(620,122408203798455938494070850),(621,4192710258614144095408718211193115768867061794),(627,119311441690777),(632,2072736),(636,136903761952921),(640,9298280544712330551512),(643,15906521293),(657,16980467917),(658,14832697501),(663,136903157612701),(665,9335137999660925690013),(666,76473450484245341574242449),(668,11806492698165737947153),(674,132505916833952),(681,136355885244595),(682,16175194339),(683,16577749207),(684,1917155),(691,108202661326189092844003375),(698,135255568474311),(714,2454431560583041301546289728946210),(718,13282160193960348811304),(719,297137347494716228791800496162),(720,13282196226605859799080),(728,623997044508981732303743582352),(729,102816284008587),(730,5111781311226268831380321414504648),(731,11437526317883374059567),(733,1071983169514365133),(740,1121528813870096557),(748,118207634554904),(750,129758144315562),(754,4746544409613977738940224662921271),(760,277331515939561726010775109666),(761,1058448728514674830),(762,13429788193594314162220),(764,74962293205217409976893647),(770,9187564047073665196177),(771,932341341542989959),(772,5387097863744825597977),(816,4746470130491242288510644521459736),(819,8781708649256885764235),(821,9298262516566905512115),(822,10884029392041627942946),(828,1117027413601517748),(829,5132063720527578150235896794022032),(830,138554908582068),(848,1053959974106390702),(849,4722789854223926747162),(855,14765629579),(859,9187586561773535690869),(871,16443482301),(879,28455207006),(888,14351864145614343323654),(889,71939572733228475556675718),(890,14315123789751604543522),(891,14942159955973048975366),(892,15089733908562725388294),(893,15089887040847405711394),(894,1085498367650947248),(895,3449143),(896,4722789852024097996817),(897,3547451),(898,1445687919737495574),(899,819738704729284624),(900,3481873),(901,118209782341771),(902,16980312217),(903,623997044324505298112295338185),(904,14499591230488700059682),(905,136351656902713),(906,14794739135668052885538),(907,968376736571383955),(908,28992077918),(909,229255959691314),(910,3186983),(913,2150183023526277184971203076702218),(914,2150183021712667094620374800023562),(916,7896134307331883376665),(917,98967590625448),(919,4722789847075960176654),(921,3547439),(922,76473745677191467822153941),(923,3219763),(924,3187043),(925,14647165200672710262850),(926,9076788994944806846614),(927,11142315338119445266446),(928,8117508757466882769053),(931,3547447),(932,3383611),(933,11806492700365230940177),(934,136903963279520),(935,1112502365711941710),(936,38689426680315922522431502),(937,1035908187906162790),(942,3547457),(943,14942313105852063088706),(944,2028448957264014187361744988487686),(945,1080944184179867760),(946,702641815480746012),(947,1116972981198831736),(948,15052993570294320398402),(949,1612416766616289318),(951,38688541083473598684069905),(952,1116992772810154000),(954,940910601039015845912944279638),(957,3481935),(958,3514703),(960,3187027),(962,3383639),(964,3449175),(966,3514711),(967,138554908549300),(968,1053922586415644778),(969,130307833077937),(970,8855401041713144414352),(971,3164432269724704650794551224827921),(972,792356585258722914493660520480),(974,132505916858577),(976,1508763056686776390),(977,3481959),(981,9076770979996205981897),(983,3383659),(984,32644945066125572801159182),(986,3481963),(987,130305953980587),(990,277331515939597768003812868140),(992,1441220604195176496),(994,810742502202212376),(995,2329664114369027565817053497378587411927668030907139506205),(996,9076626847211648532614),(997,72543703200772062716878904),(999,100067572031634),(1000,4280113056093288677446),(1001,4280131072690821414986),(1006,76171514222283411609288884),(1008,8486470661088258187398),(1012,1544791853705740358),(1015,1071971074415616071),(1016,1135039612953878729),(1018,963870385614471302),(1019,38690238436163495408369696),(1021,37783101295544413486030865),(1022,37783211994023252910866464),(1023,132505916858528),(1024,10268844174),(1025,563016480183779388),(1026,28186771550),(1027,37783396497502685851615326),(1028,28723642462),(1029,9076622340863510569095),(1032,98968060395688),(1047,684627416971264024),(1061,11806492700365767835677),(1074,16712057015),(1075,1049465170840576134),(1077,819735405792378934),(1079,837749804301860922),(1082,927821796849270862),(1084,963869287847886934),(1086,8892402621749313249456),(1088,2329668603827925542803029412029136331589442111276283396130),(1090,203426094538802),(1092,9150625492688973152390),(1094,1134987379708313724),(1096,16711885002),(1100,1139547610761756872),(1102,842273747645841542),(1118,1062978719843737770),(1161,13429788191944845393964),(1162,623994626362167582865480876204),(1163,196819561537603),(1164,14832836817),(1165,1071970524325290126),(1166,7896026202252887867535),(1168,16980582553),(1169,576512433376854048),(1171,3449209),(1172,3088705),(1173,38690090862208706440200224),(1175,3383599),(1176,74357461274957478961954950),(1177,27717009502),(1178,134705007132872),(1179,4722911482202540408888),(1180,4722848424660931493926),(1181,4464634545523806421080),(1182,15200693644017212915768),(1183,594281947880267333963476230187),(1184,614092617278964055144870387910),(1185,119311240405195),(1186,8781627576767011668110),(1187,38689795660254835544285201),(1188,38690090848697360352673840),(1189,11142297321521979711530),(1190,614090803521155598050967412790),(1191,1441214006924009504),(1192,1080949679992578107),(1193,1107986125593690151),(1194,11142315338119512449038),(1195,911162559004888571988586995760),(1196,11745280145),(1197,14429905038),(1198,1396182408629731366),(1199,581897410622487773863385432114),(1200,15772278926),(1201,1108003719860527254),(1203,2629947),(1204,1139543212648366288),(1205,1802400),(1206,1044962122311065775),(1207,1121523864993988761),(1208,15973671095),(1209,9335137999664885547210),(1210,13960290457),(1211,132505648357536),(1213,14429716633),(1214,14429659278),(1215,1135039057962598461),(1216,963866537121988686),(1217,13892968608),(1218,963850593868234838),(1219,819733752497750062),(1221,132505648308384),(1222,232756908816962640674497576974),(1223,3121473),(1225,3416379),(1228,139102718124192),(1229,1040449725382910154),(1230,14832771279),(1231,139102113759385),(1232,16980353224),(1233,1695949),(1234,139104932724896),(1235,3481903),(1236,594267439847950659331505446938),(1237,1112491924580024471),(1238,14228791503),(1239,3383607),(1240,4464634531777025081376),(1243,968375087236792470),(1244,1139530016965148832),(1245,316949224343168704206558650393),(1246,13466420430076284846086),(1248,1117010367546572857),(1249,9076838516396282732694),(1250,1396148323769171990),(1251,3416445),(1252,13892968598),(1253,14832730312),(1254,13892845707),(1255,1071970522580246698),(1256,14315123807345938333762),(1257,14765154446),(1258,11745362059),(1259,10738671763),(1260,118761685704851),(1261,7932924192900087103622),(1262,9113750021141100355750),(1263,11745280139),(1264,72846451542859436610936974),(1265,16510476463),(1266,2039953),(1267,1414163272303042586),(1268,41875712474311567711087859322535018510),(1269,12282232979),(1270,2072786),(1271,9335174032860353593528),(1272,136353804197974),(1273,9187528005075795230806),(1275,18135953577280063425216534),(1276,918844286824349742),(1277,138548934582331),(1278,563001633689305117),(1279,1035930179346415677),(1281,13208413754460270542886),(1282,1071959527463968907),(1283,932347939015483531),(1284,74962293218737005958398120),(1285,134702658117778),(1286,1085498366644265136),(1287,3481969),(1289,1139531666568175825),(1290,127007553347719),(1292,3449203),(1293,3383667),(1295,10537345174),(1296,136351858475181),(1297,128656954998922),(1298,8634044615876420984970),(1299,103366643867795),(1300,1711436585998450748),(1301,833263249520951440),(1305,139104597278893),(1306,1139531666433908896),(1307,118211661627592),(1308,8892402629997260775591),(1309,4722911475605470642232),(1310,12550873269),(1311,1163297),(1312,1855553419247812640),(1313,188431),(1314,28714165183879958476595226),(1315,1053945129088696458),(1316,113811735830675),(1317,2028404386284037923462673126735878),(1318,9187564047075276095689),(1319,2170465435547780508135207559380998),(1322,837748151007264784),(1323,72846562326909420150587535),(1324,3416435),(1326,135797739929686),(1327,4722789853673432547357),(1328,118211661668559),(1329,334874407181330547767217916655674499465271),(1333,936862533691826311),(1334,1666400589724663858),(1335,38689574254271261716135983),(1337,71939720181062681064751242),(1338,1085498366039531625),(1340,1396148323836420118),(1341,38690238179429729010188310),(1343,74659655683228608790454414),(1344,136349642858551),(1345,9150639005139001606187),(1346,576524530555273298),(1348,132505379938511),(1349,1117005969499996217),(1350,13208332681418425950255),(1351,1884387),(1352,1360112928539418638),(1353,1071985919097937963),(1354,1071985919098216587),(1355,11806492734450561318944),(1357,1139543212648317098),(1358,75264524651110567131840598),(1359,16712057063),(1360,1139544862318485724),(1361,1666385743700254775),(1362,12282232985),(1363,16712130787),(1365,1855553418979311648),(1366,139102315430088),(1368,14430060691),(1369,136355885293748),(1370,28714202072861757489225750),(1371,16980263069),(1373,139104060407989),(1374,1071960626908471438),(1375,1071952929991499918),(1376,9187550532427432263849),(1377,1053958323832209555),(1378,1139547061006074068),(1379,3416427),(1380,135804116091022),(1381,134704537428114),(1382,1085481323139809415),(1383,53175245728218750939874488272816439310),(1384,1112455085839638614),(1385,139102986403949),(1386,1360165705768886310),(1387,1085497268072218825),(1388,8781695141208057757735),(1389,10268885134),(1391,9187586566722344911032),(1392,1139539913106366621),(1393,1360112928807854094),(1394,1135020363916157006),(1395,1121530462130217017),(1396,132505916866767),(1397,139104395919567),(1398,15772303567),(1399,623994324130726197704858771626),(1400,131953073455153),(1401,1117023564908380342),(1402,131951059410991),(1403,14020088508102268911676),(1404,13892903047),(1406,4361238061868040971532107659731082),(1409,13577366650333239574576),(1410,3449191),(1411,1040449725315760270),(1412,139102785282248),(1413,15772303565),(1414,9076793497994342793366),(1415,114363102478511),(1416,1720525),(1417,1080963428250878096),(1418,74962293218737005958660296),(1419,134704738697416),(1420,14564384972),(1421,851282596235452572),(1422,16510755023),(1423,2535600816102142132265419658395682),(1424,14765654173),(1425,74357055446587857687896214),(1426,16711885004),(1427,1112510618559701134),(1428,1053941280395296874),(1429,121506235645976),(1430,136351858401432),(1432,14832836823),(1433,9298280544712330510548),(1434,1810632),(1435,113643749955257344492765209),(1436,113643749973274491781316633),(1437,792357796324418884868403224608),(1438,1121531561641844793),(1439,75264709168105197135397064),(1440,15772303499),(1442,14020088508102268911645),(1443,113813011087535),(1444,8154411254464099434638),(1445,74357424232830200660017286),(1446,118761551716512),(1447,9076766473094687801489),(1448,16174973137),(1449,188574029594706),(1450,10738606219),(1451,14497194144),(1452,1117010369090683032),(1454,1121523315305275561),(1455,14765596832),(1457,139104060383445),(1458,119311374639250),(1460,963883579619401744),(1461,963883581632667694),(1464,623997044508981743849622405320),(1465,1076455978117480497),(1466,76473745677192017913512105),(1467,1139543212648267957),(1468,1187982),(1469,1187979),(1470,1103503417425625244),(1471,1414224295265525815),(1472,977398780709625990),(1473,1925325),(1474,1253523),(1475,129206576603334),(1476,16980541628),(1477,1121531563521802409),(1478,563016480183746616),(1479,1121531561575596182),(1480,9335174032858675847352),(1481,1441220603993653277),(1482,1080982672120594589),(1483,1135037413930541228),(1484,13356005721448725102666),(1485,9187564047074940551344),(1486,1121530463204991160),(1487,14564294809),(1488,7626978365444732941555844298047513),(1489,76171219038350535756062928),(1490,134702725243050),(1491,932341341543014542),(1492,1139539913106481325),(1493,9335124487216131858637),(1494,96217536315537),(1495,12550750269),(1497,27918336094),(1498,4722929496601989464156),(1499,1071985917487882413),(1500,15200693646216236204092),(1501,500937518968063675896374375832750238695480),(1502,75264709168105747360973009),(1503,1228833),(1504,14765719705),(1505,9150548945242827260056),(1506,4722789853673566847002),(1507,4722789852024635015190),(1509,38690090763120168722120729),(1510,4612194984015461744688),(1511,76171181798023086568308792),(1513,1071971074416656519),(1514,797232803033186448),(1515,1253526),(1516,11585037196439035723823),(1517,74357424381469331744735432),(1518,71939572733229025648525512),(1519,136903963369680),(1520,74357424237336549335089320),(1521,702645114417455128),(1522,130306625142984),(1523,16712032487),(1524,15906603213),(1525,13208413754460270772294),(1526,1121528812058255520),(1527,1108001519159402643),(1529,118208238592135),(1530,609138438975003871660595593416),(1531,1121530463808970968),(1532,616568497394432799194505437393),(1534,623997044508981743847139074215),(1536,7302553858654636807934968194465862),(1537,9187514494833246453960),(1538,4722789854223926640666),(1539,74962293209729256948105416),(1540,1040450275608510671),(1541,1121528814205984976),(1543,827018303150502119558951338063),(1544,11806425144171730042905),(1545,8781686124661746294989),(1547,626472622171621152805172674760),(1548,16510673103),(1549,16510755047),(1550,9298244509316563935374),(1551,72846562326917117336223944),(1552,9335151511563212128465),(1553,9335151511563212128460),(1555,5050929130655156665074382561460424),(1556,15089999657227509891106),(1557,1310735),(1558,990879889489035403),(1559,819734300642910255),(1561,16712057047),(1562,85771570913305),(1563,544987235649716256),(1564,927840490828922958),(1565,13959930001),(1566,13758603409),(1567,1053937981860438159),(1568,14497218760),(1569,810743601982406702),(1570,10738581527),(1571,145657470096019569166547312004427082432546),(1572,100616052613262),(1573,136903761993935),(1574,1802323),(1575,1053959974374490250),(1576,8634067136076064604364),(1577,4464621024276342235168),(1578,16510705871),(1579,11807033188400776339485),(1580,16510755051),(1581,9298240006267967496396),(1582,14765662413),(1583,203426093613138),(1584,1121523865061097655),(1585,1080947483117223969),(1586,16175128759),(1587,2271889873848535090615370251567138),(1588,16175128791),(1589,15772385487),(1591,8892402629447505019053),(1592,15772475575),(1594,14765727957),(1595,1802315),(1597,129206509420686),(1599,61147023406922231373257586619848196130),(1600,10737606671),(1601,113811735707783),(1605,508958438966288416),(1606,4868209141863795620444559336677390),(1607,4612194984016132948048),(1608,116009685147786),(1609,616568497394432801393730035921),(1610,14764630091),(1611,76473745650166570851860680),(1612,7707932217884106356745869977944121),(1613,563001634427633696),(1614,8486430115490425069607),(1615,38689795660247137419395104),(1616,8117544761522809675916),(1618,1108004270019068057),(1619,2744641),(1620,307042983687456028022492430370),(1621,1139547061006074073),(1622,113652604392412726822567977),(1623,14020088512500718198876),(1624,1085498367919333575),(1625,1085498367919333552),(1627,103375480398456633684475911),(1628,9076770979995400462489),(1629,108202698242195238399959087),(1630,130872123606985967155937327),(1631,13208332681419566997542),(1632,57128644883333045166456966),(1633,846779546565206150),(1634,13652112894997371207764),(1635,132506923581645),(1636,1630361895557636173),(1638,13318999609771288756258),(1639,74357461274957479298089164),(1640,15772385419),(1641,9076870067985174831270),(1642,76473192009120588999245958),(1643,15772475607),(1644,139102718132424),(1645,103916064104594),(1646,842273197890289810),(1647,102816552403090),(1648,626470204061646432925436706962),(1649,1139543212648243401),(1650,129205234262155),(1651,8634067136076064448686),(1652,127008090284167),(1655,1139543212648366292),(1657,1139544862318362829),(1658,8855491110951476633678),(1659,9076635854412245549202),(1660,74357461139831894129655943),(1661,127006076756103),(1662,8892294512816187121750),(1663,136903762043084),(1664,1121523315976560841),(1665,609138438975003871660796985550),(1666,9298280541963484373208),(1667,9298280544712934490313),(1668,1085496718383546573),(1670,11806492736649853075488),(1671,14765711507),(1672,1441220604195110944),(1674,626472924366146514227314466984),(1675,1139547609687875765),(1676,13557629085),(1677,614090802930859809133275840656),(1678,1135044011805515977),(1679,1108003719121936534),(1680,1040432681274704047),(1681,940910601038664517860660740188),(1682,14027407560),(1683,1139544862318100653),(1684,13892821137),(1685,8006828268283533361292),(1687,13892845713),(1688,71939572746743123132670154),(1689,129207180632271),(1691,134704336044232),(1692,9187564044322335940742),(1693,112443752373287389384835154),(1694,15089887040847741206545),(1695,16980263112),(1696,1286294),(1697,8781690624962771632329),(1698,15089945614031377539106),(1699,11437508292489815449622),(1700,819750800968704143),(1701,121510599155912),(1702,76171219038350535755956427),(1703,1058460275534569670),(1704,76171514199766512648708300),(1705,1139543212648243404),(1706,1630397080533745738),(1707,594267438040093156922259349526),(1708,14765695123),(1709,13355924648406880313355),(1710,1040450275608486035),(1711,1139547061341618381),(1712,1121523315305160857),(1713,100067437764751),(1714,9187577554573475643545),(1715,76473708756678421285077164),(1716,4612231002364838346784),(1717,623996738956680485483005083664),(1719,4612231004563592970269),(1720,129205167079599),(1721,1080963969751326737),(1722,995408229805039670),(1723,9076635854963142418601),(1724,129205167079563),(1725,37783101309046964621672465),(1726,1116992771535577142),(1727,1441220608355901472),(1728,14315123789751940145186),(1729,13429788193594314203180),(1730,11806492700365566509081),(1731,14905419600110645796898),(1732,103916399665322),(1733,12550840490),(1734,1139514620849135674),(1735,1666400589724794962),(1736,139100771664029),(1737,129205234262191),(1738,74660061741312600339505294),(1739,10268860558),(1740,69520872399639044158505094),(1741,1121528814138884313),(1742,8892402596457726746766),(1743,1286286),(1744,1777877),(1745,114363102445743),(1746,7748560355297534009482),(1747,1112498521582665895),(1748,1040428282691272873),(1749,8892402629995650326701),(1750,1040448076048335047),(1751,136355885244596),(1752,9076870069634777792678),(1753,136903157973152),(1754,8892402614052329169094),(1755,13577871061738244931632),(1757,12617998496),(1758,14564368594),(1759,9150670557278186627245),(1761,1950085030084952078),(1762,1080962878159519856),(1764,14429610126),(1765,1135011021960085660),(1766,1135011021960126620),(1767,3505147116621345792022),(1768,842273747042099351),(1770,98416425255046),(1771,130855776895118),(1772,14429716627),(1774,3367548648892260790728930442054176270729756678),(1775,14429839495),(1776,102816552444043),(1777,16510754991),(1778,1040432681274695830),(1779,28714165179372510558494742),(1780,8781438389294415822982),(1781,38687655585709916623675414),(1782,69823804979453883109982342),(1783,1396148323836420134),(1784,11806425166162566520849),(1786,1135039063399309484),(1788,1040455773166624934),(1790,4612194976866287083552),(1792,2089335797133173826439968242941962),(1794,8855274904080005603375),(1795,4722789847626051567654),(1796,29922832695026112912244742),(1799,72846451619420630209118346),(1800,8855139785649448001595),(1801,75264709168092000244121752),(1802,76171182144862937689841834),(1805,609138438938087858917432672399),(1807,127008023134358),(1808,11806479189566281744401),(1810,14161174670),(1811,16980197533),(1812,100615448510550),(1813,121510397894802),(1814,14362951826),(1816,963884131992920150),(1818,13577744960948678787120),(1819,963870386017198219),(1821,1107986675685179530),(1822,14362992779),(1824,75264709154593298808848550),(1825,1360178899908419626),(1829,1139547609486712992),(1830,1085498366040080544),(1831,136903963304096),(1832,1049465171377447046),(1833,1035947225669755014),(1835,10268844167),(1836,1071985919098724522),(1837,12322888959833724805134),(1838,1414224295265525810),(1839,1085496717980573866),(1840,138554572284028),(1841,6774919088359350094984720541106190),(1842,563001634427650090),(1843,837768498281513018),(1844,96218006077575),(1845,96218006102151),(1846,55919534564749182701256838),(1847,71939794067122016666648630),(1848,589330792038605794873507758097),(1849,842266598605668486),(1850,6936818044912748806290),(1851,842269349062525062),(1852,103366643802285),(1853,1139547061005811892),(1854,1085464278964977830),(1855,76171219038350535755694252),(1856,11745304711),(1857,99517547561103),(1858,111063292403859),(1859,609138438938087858917432672390),(1860,102816753819818),(1861,1071958427885191337),(1862,9335137998015349260457),(1863,139100771688618),(1864,71937949244090909535092874),(1865,9335169526511208620205),(1866,1139539913509036205),(1867,11745280135),(1868,1071959527396843662),(1869,1108013067185733798),(1871,9076635854963142459431),(1872,1085498367650988208),(1873,16510673071),(1874,74355800919350063341387911),(1875,8818512056613516525702),(1876,16980574361),(1877,139104596992181),(1878,96217066496016),(1879,1053955574516048010),(1880,118210050777259),(1881,968374534997622918),(1882,130306692276427),(1883,968374534997680271),(1884,9076856557736384053414),(1886,15772360919),(1887,14430036103),(1888,7600842267176534622342),(1889,7600864798368811008134),(1890,40878629240497108991860218632435253414),(1891,111611907031174),(1893,9335151511563211866284),(1894,842273197957398674),(1895,6936818044912748806295),(1896,1035927977034801206),(1897,1053955572636999818),(1898,128656686186643),(1899,7600900829366933782675),(1900,2028456387020017684960776139390982),(1901,8781708649256550097071),(1902,8781704148957403857062),(1904,9335174030110903369933),(1905,14228791441),(1906,1071953480082710663),(1907,139104060244156),(1908,1085496717980590253),(1909,98967926169768),(1910,13577348635934797389872),(1911,76171514199768713148104873),(1912,1121528814205984944),(1913,1071953480082866191),(1914,1139547610761617589),(1915,132505916866772),(1916,1121523865061089449),(1917,1139544862318485692),(1918,9335151512112900833489),(1919,9335137999664952344752),(1920,13355929156955920621615),(1921,75264709141078651300077737),(1922,129206576603278),(1923,1085495067505451184),(1924,9150548933144977547322),(1925,5111781310923741751129993231663160),(1926,1112472676616028184),(1927,9150548930945954291766),(1928,8855378519866314449039),(1929,1117024664621293736),(1930,74959009283906837427200087),(1931,891813343278465159),(1932,1121531559494811801),(1933,136905372803293),(1934,16510705839),(1935,1080981022584717456),(1937,70730277978735121440293067),(1938,6752183951195412414550),(1939,14094540939),(1940,74357535124984718876623054),(1941,1071953480082833547),(1942,9076635854963142459558),(1943,76473561182725833286451372),(1944,788221753809821830),(1945,132504641339545),(1946,1071984816164249742),(1947,16577749159),(1948,842274297670394003),(1949,846779546028138630),(1950,911200341589544647159532093488),(1951,1310877),(1952,118211460300960),(1955,84122774093878),(1956,14765654161),(1958,1117010369157464159),(1959,2072778),(1960,16712032473),(1961,15503909039),(1962,1612347497450889254),(1963,130857655984270),(1964,13208350699117684908079),(1965,130305752514731),(1966,14765604947),(1967,7626800101776549144912080545464376),(1968,609136019426052494796699058344),(1969,9298194954321929101383),(1971,589328979830607654717857292422),(1972,15503646895),(1973,74962256293718160435437736),(1975,12282126478),(1977,1040433780853498025),(1978,15385147573955225018460),(1979,132505044328583),(1981,8781474434034957402250),(1982,9187586561771723751605),(1983,76171182144862937689718954),(1984,76473561092627450245251228),(1985,589313866818858806467603021958),(1986,1116991675178483832),(1987,1135024761962668118),(1988,8634017592081580097674),(1989,139104597115068),(1990,1139547061341356205),(1991,121510599254173),(1992,1062978719843999914),(1993,124806650757288),(1994,9150639005135377129515),(1995,98967590600871),(1996,138554908500148),(1997,1135039055613829232),(1998,247606446115881703097323814922),(1999,247610677466957843638193053736),(2001,13208413754460539248710),(2003,113643749955257346237980728),(2004,16980467919),(2005,8855491099955487432747),(2006,129758144053323),(2007,102816283967549),(2009,76473708756678421285118124),(2010,4706053881015717925517962442309766),(2011,1121531561172869304),(2013,1058457524204880006),(2014,136905372393647),(2015,102816619511955),(2016,118761215697041),(2017,968375087236792467),(2018,8523238036351483216022),(2019,9076766459352336089223),(2021,76171514222290559441502388),(2022,128657223434375),(2023,9187523505329626611873),(2024,139100771754162),(2025,139102718066848),(2027,8633913996085943459883),(2028,589330187723269991831885373575),(2029,1035926881885814886),(2030,8855473044873370263623),(2031,1630433370859986986),(2032,9150620988537844391975),(2034,233104854622302),(2035,10738589831),(2036,11806492730052850343968),(2037,8486186887577791701016),(2038,132505647972497),(2039,96723363782084074471358512),(2040,16644964481),(2041,995414824928854044),(2042,9187406391946964574286),(2043,37783101309054662545375249),(2044,1711436585126035516),(2048,130304678666410),(2049,503638508511075218679651362702857299361826),(2050,11745337489),(2051,8892402627796157391024),(2052,4722848424660931526698),(2053,12617998493),(2054,9335016375533689962582),(2055,16175046865),(2056,11745362065),(2057,1914089222441812010),(2058,1139547059932266605),(2060,1071971074416165003),(2061,132506923425927),(2062,1121530463808970936),(2063,1121531563521540249),(2064,4612194984015730294826),(2065,8892294512816187367510),(2066,118761148645521),(2067,118757994504337),(2069,15503843511),(2070,13892968471),(2071,891425031574052344718489354278),(2072,132505648357529),(2073,1657386792259280913),(2074,139100838666349),(2076,13429788193594314154028),(2077,1253518),(2078,117657543237771),(2079,8855121769051915493463),(2080,9335137999663945719984),(2081,1049465169229701263),(2082,1085464278963937319),(2083,9298212957725321977899),(2084,76171477301707687473119288),(2085,1139547611097571545),(2086,9076838534540707881110),(2087,33067857343278268256500813882572209388418291269666),(2088,67133518578305132504567109716080394274),(2089,1121528814339956912),(2090,38690090848697360352739384),(2091,8523373161384681005198),(2092,136905372696736),(2093,623994626362167588360891498665),(2094,38690238436166247341867100),(2095,11142099159290017587238),(2096,1139543212648169648),(2097,1040432681274458250),(2098,16175038609),(2099,100616052547719),(2100,39881505204134218898388170430679998496),(2101,487304290122605574901487157182466651111458),(2102,968374535937212561),(2104,9150512881256066572303),(2105,13892763787),(2106,10537279627),(2107,103366643605651),(2108,100616790794378),(2109,7626810007715084128178996790558776),(2111,8560262142083443261511),(2113,1134990677102207000),(2114,132505916407961),(2115,100949475365900790123339790),(2116,6774938895399978805198602399047727),(2117,1540348726613663766),(2119,16980246688),(2120,14496825501),(2122,1360149213027319846),(2123,12282126369),(2125,8855513642148988043403),(2126,100615851237521),(2127,69521167570066619963170950),(2128,594267742928275589939755794544),(2129,10268860561),(2130,9298240006267967332527),(2131,4746393366420488496021469271588904),(2133,846779546564903046),(2134,8670987641971212140682),(2135,1860055373701595186),(2136,1080952430986657816),(2139,623994626251451072032072351900),(2140,24830951459),(2142,747786511497275891038583717902),(2143,76473708761182573218447534),(2144,76473450479738993235148974),(2145,14362951819),(2146,14362697867),(2147,963873686901153926),(2148,15772336267),(2149,846779546564911238),(2151,8892402616801443791046),(2152,851282596570955932),(2154,616568496988518861179908063420),(2155,10537320590),(2156,9335133482869171830928),(2157,136903761977547),(2160,13892763783),(2163,7626809976278622038218592760758297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518769 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c440a8d7b1149 0x8c22280fd0bca 0x3746e745e58282 0x22dc42388c910c6) (w 0x3440a784390bca 0x117c22e80fd018e 0x17960a08f3e8873 0xcfc394810b10aa)) (q (w 0xec445d80dd05da 0x34429b805b01ce 0x393a3e6c0fd018e 0x10e401147e5933a) (w 0x1f940cc44398f9a 0x1f3421c87e58046 0x4e476a891c8873 0x1f3606380fd0276))) (q (q (w 0x10441ff8e370981 0x3f43e6853f0a1a 0x1a82260c0c70046 0x14fc09d84330112) (w 0x3552350c0c70046 0x9dc3aa83350f5e 0x2ad42a883790f9b 0x210c4bf890105da)) (q (w 0x3f436e88b3120e 0x5046cf83e708ba 0x1b8c33f813f01aa 0x1434219813b0862) (w 0x10e426080230d42 0xc9c5c947e78332 0xc9e3cb880f1042 0x9ec50790a70c61)))) (q (q (q (w 0x164c2c883af0eb6 0x23fc3fd825f1be2 0xc9c41188ed10ba 0x111436e866105da) (w 0x5046cf83e708be 0x1b8c24284870cfe 0x38940cc813b0862 0x142c011850d0866)) (q (w 0x31c21c84c10d42 0x2b9c0ae43278fce 0x2054419884f0ff6 0x111407e83271162) (w 0x2b2c2a08d9f08be 0x10cc71281990276 0x1a8428580230a1a 0x1f9c06384390982))) (q (q (w 0x15443e683ae82bb 0x2414176825f1be2 0x242c4798829108e 0x19fc3f3815d116e) (w 0x10cc218813b0dc6 0x117c350850d07ce 0x8c07e84390982 0x5b2063c199018e)) (q (w 0xc9e0a7815d8e52 0x114422e8457192d 0x130428d81990046 0x73c2a340c7818e) (w 0x31c0a9819909fe 0x31e06381530fca 0x24344878f9b0f95 0x666011851716a2))))) (q (q (q (q (w 0x6046f5822b111d 0x7c4395827103a2 0x74c0b482b713aa 0x3e42ee8299019a) (w 0x258c282848301aa 0x14fc07e86dd099a 0xf6c5a880c70a76 0x30d459a83dd07a6)) (q (w 0x147401185171dc6 0x3e476340cd898a 0x37640e285d70baa 0x14fc06686e10aae) (w 0x283c6db8023018e 0x1d543ad825f125e 0x66461a823d1ad6 0x8c22286dd1dc6))) (q (q (w 0xc5438984c50a22 0x19dc28e836701fa 0x131428e815d0a2e 0x14dc17984b0819b) (w 0x16c1d880d11e9a 0x4040ae419981fa 0x33626280cd0a3a 0x298a080ccd7018d)) (q (w 0x8c285847d08e6 0x37bc2b2865882bb 0x218448687fb050a 0x25340ae8903104e) (w 0x11cc23e8b510202 0x66406684450a16 0x26bc0118155029e 0xcfc1bc87551436)))) (q (q (q (w 0x3f438981410dba 0x138406c876082bb 0x2bc09185130a2a 0x348c5e7885f1aae) (w 0x220c46a88f91352 0xde43ab89c7029e 0x7160a086dd067e 0x2eec2f08b7f0bad)) (q (w 0x1d543a480c7038a 0xcfc1bc875b141e 0x155c37081410dba 0x18c45498322838b) (w 0x209c486825f050a 0x8c222894d038a 0x1d543a48155018e 0xcfc1bc875b141e))) (q (q (w 0x3f438981410dba 0x6642ab86850dc2 0x664066815d0f3a 0x41c04e415d8046) (w 0x1ef41638257041e 0x33140bf90e70aca 0x274434e87390f02 0x286c4938709081a)) (q (w 0x1ff426f84e1135e 0x1d543ac875b039a 0xd445c9865d1ad2 0x22fc45c881710a2) (w 0x1b740ae88c7114a 0x31c2dc8023088a 0x3f43898199094e 0x2760aa814f0282)))))) (q (q (q (q (q (w 0x19645a8812702fd 0x11cc23e879b0cae 0x1d5428586f91436 0xde406b80d90246) (w 0xcf4142810b148a 0x236441488631192 0x27448888b71116 0x1b740a0814f02aa)) (q (w 0x33406385b90046 0x25ac07e87130332 0x3134536409d819a 0x5041bc87551436) (w 0x1c4c19f895f0a8e 0x211432e80c70dba 0x20d407e8833050a 0x33404e80e7108e))) (q (q (w 0xd9c23e90d4813b 0x34740a7850b0202 0x8c27586810a8e 0x2c94193854681af) (w 0x39c06380d71706 0x276066809d01ae 0x5a2066ca950275 0x3f466d833503f2)) (q (w 0x7d404540d7818e 0x2fc19a8ee301b3 0x4ec01380d7001e 0x14fc28b8dbb0272) (w 0xcca080c0c70046 0x258c2e880f901ae 0x41e06380230dc6 0x204c44f81031135)))) (q (q (q (w 0x27a43aa892f045a 0x7d40328af106fa 0x132470a813f03a6 0x41c37086850aae) (w 0x8c36e8b51072a 0x120c23e80c71706 0x1fec3428fea8207 0x2114423882b101a)) (q (w 0xe540818843020e 0x53c0aa871316a2 0x8c22280fd0282 0x120c23e80c71706) (w 0x151c26181388207 0x40e286850b0206 0x74c0fa876f16d5 0x236c5368277066a))) (q (q (w 0x26c43aa84dd1436 0x5b45b4835118ae 0x1b740a0814f02aa 0x197402d82f3018e) (w 0x39c1d8896b1e9a 0x40428584730206 0x347451b4103813a 0x31642d8410b8d02)) (q (w 0xcca093c0c70046 0x5760638335216e 0x9443b78c9d0455 0x5740e981f513f2) (w 0x8c07e86dd08d2 0x274a0aec0c71706 0x1e5470a800b01b2 0x24bc09386e102ba))))) (q (q (q (q (w 0xbb41a88b930eaa 0x39c1d8816d16d2 0x53c0aa810b00b6 0x3344285896b0282) (w 0x2f9c54781011706 0x31c011809d0206 0x27607c90e080b7 0xfe406ccb350a19)) (q (w 0x8c02d8457018e 0x16c0768bd680b7 0x40e5a080c68203 0x21d4085c0e90271) (w 0x151c28b84850206 0x31c4eb8b83173e 0x34429b805b02a6 0x35a080c0fd0202))) (q (q (w 0x36ec5c2813901d2 0x16e02d81530202 0x16c1fc899d0a19 0x8a02dc0c70046) (w 0x21aa06bc05b146a 0xff42ec886f1bce 0x3f406a80f90a1a 0x31c28d80d70282)) (q (w 0x2c8c692410180b6 0x8c78f8a1312c6 0x16c28d80d702aa 0x143408383948207) (w 0x120c08181010a46 0x3c742858f1f15e2 0x35c0aa802318b2 0x40602d80c70a36)))) (q (q (q (w 0x16c28d84c90a15 0x19e474983648207 0x2a845bb85f7217e 0x31a083c0c700b6) (w 0x2402093c05b0cf6 0x283c3188825191a 0x3a0c578837d0eb6 0x120c09f8065024e)) (q (w 0xf4c2f085ff099e 0x41c78f8471158a 0x8c50984450dba 0x1a140aa814f0282) (w 0x1c4c370855707ea 0x40408180fd0d02 0x16c063851b01ae 0x2b142e78cde8047))) (q (q (w 0x1434285847d0906 0x3f408086810046 0x8e02d851b018e 0x1e5206bc0c30669) (w 0x31c07ecacb1542 0x274a080c05b0a36 0x142c080800b07c6 0x5540b6872919a2)) (q (w 0x16c28d80c7029e 0x146c01180e712d6 0x3d442a3402380b6 0x146c01181530652) (w 0x16c7d480c700b6 0x30d45f14023818e 0x20d40a2885080b7 0x39e0118932818f))))))) (q (q (q (q (q (q (w 0x40637586e5121d 0x40e015802709a5 0x41e37286e71219 0x256c2698103077d) (w 0x62c397412781f6 0x105c43e415d8046 0x105c20e8c0682db 0x104c5db816c8333)) (q (w 0x7162d78ef882db 0x3f020e6c58f2065 0x1bb447241cf88d6 0x7c6133846c83a3) (w 0x83e2fb860f1965 0xdda11ec2f70de9 0x13a44d0427184a6 0xc56389837c8533))) (q (q (w 0xc9e37486ed1221 0x51c4178b7b1019 0x2dec61a4329828a 0xca6194882b0eca) (w 0x3e409e807500b5 0x4c2194cdd90652 0xbb44594131889e 0xd447f48b931086)) (q (w 0xebe4c78fe886cf 0xec6410818b1029 0xf8e308817920b5 0x2bda206c61f1e05) (w 0x1ba473043af875e 0x10e65d783788863 0x11b6480818b1165 0x152a0b6c60f02d9)))) (q (q (q (w 0x3b9a258c46b02aa 0x2b9447244c18bee 0x12de01184b6898b 0x12f225dc0230975) (w 0x8c25c44bd8046 0x10a601184288973 0x1092215c0230855 0x8c21644258046)) (q (w 0x133601189fc885b 0x2f1a29bc0231719 0x8c5e545418046 0x159601189368aaf) (w 0x1c62330c023100d 0x8c40246778046 0x1a860118bb28cf7 0x1b7a36ec0231011))) (q (q (w 0x8c1d346df8046 0x1be601189ba874f 0x1a238cc0231789 0x8c60740698046) (w 0x19e01180668e53 0x326a397c0231cc5 0x8c73247618046 0x1e760118c8e8f2f)) (q (w 0x2a123dec0231271 0x8c52f47cb8046 0x1f96011893a8f9b 0x2ed23f3c0231319) (w 0x8c40147eb8046 0x1fe60118c368fdb 0x3f923fdc0231fed 0x8c81047fd8046))))) (q (q (q (q (w 0x20160118a6e9007 0x37f2403c0231799 0x8c49148098046 0x21f601190089027) (w 0x1d42447c0231c0d 0x8c11347518046 0x226e0118c04844f 0x314a1f7c02307dd)) (q (w 0x8c645489f8046 0x1a8e01186a29143 0x4152451c0231e15 0x8c824491f8046) (w 0x2496011905c9247 0x28ea496c023128d 0x8c845492f8046 0x1c0601187009267))) (q (q (w 0x47a49bc0231291 0x180c7e540238046 0x47e778901d0b46 0xb440b58027048d) (w 0x302c5ee49398522 0x90c033493b883a 0x192a4a3c06500d6 0x2d4477b8949a096)) (q (w 0x257e3c684ba929b 0x12da4b1c6e911e5 0x1fa67b189050fd2 0x184c22e90db1a61) (w 0x1ba445b496589d6 0x25fe374884692f3 0x12da4c4c6e91209 0x8b4396878906aa)))) (q (q (q (w 0x1ac414498da08e 0x10b24c7c6e911ce 0x239a3d0c39d0f42 0x1ba448549918dd2) (w 0xf0e1e18fb4932b 0x265e015802107c9 0x150a4d4cd071669 0x26c63708ef71926)) (q (w 0x1aea4d9c0290359 0x410c12149b59b36 0x8342cf49bb9cfa 0x266a4dfc6330c62) (w 0x40c49849d187e2 0x2b7c1588f989263 0xac418849e997ee 0x27e62318ee093eb))) (q (q (w 0xb941248d2100cd 0x2d745c0858693fb 0x16b469b45878b56 0x8fa2d5c6b90d6a) (w 0x8aa500c1f31ba2 0x18445cd4a11836a 0x28763018daa942f 0x285a516c66f17ed)) (q (w 0x4e210ccc0b0432 0x34444894a2f829a 0x6f42cf491383ba 0x284650881949463) (w 0x28d63ae8733159d 0x5c4173833906ed 0x6240ea81db0dee 0x1ccc117822d0306)))))) (q (q (q (q (q (w 0x271c3504a378eba 0x29163ae86769477 0xefa38cc1dd0e31 0x294665284cf0d0a) (w 0x2e1a529c3511fd1 0x2d2a52dc3d907aa 0x1a1c2c5480b9016 0x67c148816694bf)) (q (w 0x2a7a531c2e105ba 0xa541524a658c3e 0x3a6455f801094cf 0x15c8614a6983e6) (w 0x146c670850a94df 0x297a538c14f06d6 0x117410c4a778342 0x22f42fd8e1494fb))) (q (q (w 0x2a1e2228424950b 0x2fda549c26500cd 0xc9a54ac5a31b36 0x5ec3c74a99a1b6) (w 0x19fc515826d0d66 0x2c3c2d18a7d142e 0x14f48328a9917ba 0x2c9423184fb09d6)) (q (w 0x29f62188613064e 0x29f42a284131275 0x13d427d84eb0c26 0x10c41938b2508c6) (w 0x224644883269277 0x263c1288ce71319 0x185403390651052 0x13ec6a584f509ae)))) (q (q (q (w 0x224420a8c0b1ec6 0x258c2188b2508c6 0x263649d832709d6 0x81c02489bd0be9) (w 0x2b1c65b85c10b8e 0x1e943cf877d0f1a 0x1fa42b487a108f2 0x15444c686430b1a)) (q (w 0x100426b86251216 0xf9c4c888d91116 0x10546058f63120a 0x10c459284631122) (w 0x24ec19384eb12c6 0x1ba41938b251706 0x1e8671284848f3f 0x5ec0e4867d1369))) (q (q (w 0x29411a8bd48cfb 0x19f41fc8f050bbe 0x11744bb86fd1746 0x2ba46828a8f0c26) (w 0x3c6c19384310f3e 0x1e7c193843115d2 0x3740a9897e8fd3 0x24ee37488c89123)) (q (w 0x1e7c2a185170f41 0x369c1f247a18a1e 0x9b2012c1ad004a 0x25fe3cf854b02aa) (w 0x25fc12385cf0f41 0x1a0c2fd867d004a 0x341c2d68a4d20a6 0x1e7c2a18d05166a))))) (q (q (q (q (w 0x2e8a012c3270862 0x10c43cf85431e36 0x54c1e147a1864e 0x414c4cb867d014a) (w 0x1e840128b350b5a 0x10c42a585431a0a 0x963f4879f064e 0x3cc2052d00f0861)) (q (w 0x202c17180c51e2e 0x3e64252865704ee 0x1ac402083050cb6 0x25e434181c518c2) (w 0x1e2425e80d51122 0x396c3bb877914b2 0xc9c4c483bb073a 0x11143f4899112c6))) (q (q (w 0x151c2188b5108d2 0x1063cf8065014a 0x924131822f00cd 0x70c7c985fb0c8a) (w 0x10ac1cb8eb90302 0x1f643ea87330ef6 0x1ae45fa854f0ca6 0x2fdc33f865b0ce6)) (q (w 0x26443cf83270082 0x2d4423484450fd2 0x31340328431004a 0x25e2020c025014a) (w 0x11cc25e889110ca 0x1e7c59a85470a16 0x396c3bc878908d2 0xe74012844500ca)))) (q (q (q (w 0x10c402085a31312 0x258c3f48991064e 0x10c480780248083 0x109464a84bc814b) (w 0x1d0c3a2877b0f1a 0x1cac33989b48787 0x3ba412382650c82 0x6040c58067048a)) (q (w 0xf0c53c82c905ca 0x11143f48991050a 0x2624020802516a2 0x22442188be7151e) (w 0xc9c371868312f2 0x258c3cf80a50a8e 0xf9c4f08066894b 0x258c72d8425131e))) (q (q (w 0x11bc22287e91322 0x313425e46578862 0x195c3bc87890ce7 0x25e444884a51276) (w 0x2f9c37189890d06 0x1040128963064e 0x1063cf80a50a8e 0xe744c48be7064d)) (q (w 0x1fa44c889630082 0x440068f828083 0x10941f380d8814b 0x15442b487a50efa) (w 0x16342d18989073a 0x1fa44c88963064e 0x10c40128469088a 0x1092252c041132a)))))))) (q (q (q (q (q (q (q (w 0x12f43c5877b18ee 0x1ac434189791122 0x142c2a38473092e 0x258c3cf8327166a) (w 0x11a422287e91322 0x1294218802516a2 0x262433f8bf48caf 0x15642528657073a)) (q (w 0x10c401284690082 0x1fa44c88963064e 0x1e7c28089b0804b 0xc9c21880250dc2) (w 0x10431c8c408083 0x10c401286e11a0e 0x150a012c79f064e 0x2f6c59a8ef717f2))) (q (q (w 0x1b8c34086130c22 0x1e7c01286811a0e 0x25a012c431064e 0x25e0128041935a) (w 0xc44709817d1e5d 0x43c5c58559059e 0x41344cc866f0d6a 0x31547f880250e6a)) (q (w 0x13ac04bc097163a 0x8de11b8db0859f 0x5f450e8ab30db5 0x190c2d3823704da) (w 0x415c2fc86010c8e 0x305c4d083950766 0x117427184e90c26 0x9404b82cf1fe2)))) (q (q (q (w 0x3fc413e8aea812f 0x9404b86850d02 0x945758ff0812f 0x2e2c109872a846f) (w 0x3d9a13ec6b5055e 0xb3e0fe8c3f0012 0xc9e2d781c91e0d 0x2ba4218c6ef1b89)) (q (w 0x2e2c35a8a33055e 0x94337851f0dae 0x11642d684b2894b 0x129402046579342) (w 0x31ac64b4041804a 0x146c2a185bb08ae 0x10433f86e1004a 0x1aea020c237012e))) (q (q (w 0x10204bc5af064e 0x3fc2020c02515d6 0x2b0c7c0423789f6 0x9b40bd81731b5e) (w 0x28347bb80890a16 0x190c3018391128a 0x2e1c11b861307be 0x146c1ec84fb07aa)) (q (w 0x2422193c041004a 0x2c8419344a58dda 0x941ec83fb0a36 0x8dc30990cf0082) (w 0xc9e020839107aa 0xe521ecc24700cd 0x9419380411612 0x3d3c012404187e2))))) (q (q (q (q (w 0x1bbc46240418082 0x16ee377885e864f 0x23ba33ec6ef1085 0x3d2402047358dde) (w 0x10622f80408e87 0x104012851b0e85 0x1d0e6f180668083 0x109a3a2d0c503f9)) (q (w 0x14ec28544278cfe 0x22d23bbcb510926 0x1e7e376884501ba 0x1e8640a87f9104d) (w 0x2c643d2c51b18a1 0x357a3f4c041004a 0x1bb445a480b8a5a 0x202c6a987e89123))) (q (q (w 0x923f4cda1004a 0x13ac6d080410f4a 0x2c841b2493b8fd2 0x1aa44a6821719ce) (w 0x1ddc15e861519e6 0x18042968abb0db2 0x1fa4275893b004a 0x268455042bd9b42)) (q (w 0x9415e89690d52 0xaf63f484fb0eee 0x240a3bbc251104d 0x1bbc48047e98dda) (w 0x55477185489277 0x94296850c928b 0x3fc427a8237072a 0x32dc378494d857a)))) (q (q (q (w 0x360c3c4877d0f72 0x484091872d0e62 0x1ec44aa87e70402 0xc9c7d583650156) (w 0x1cd426b80250d7a 0x220c2dc8ff109d6 0xcdc15e85bb11aa 0x2c8455d86d919ce)) (q (w 0x25341f38411082a 0x13ac1108af500d6 0x14b44a288250b72 0x13d411b8395004a) (w 0x12da055c2bd1fe2 0x15441aa872d96a6 0x1b8c30f893b073a 0x1054369865b0d4a))) (q (q (w 0x2ac033873509ae 0x8dc1ca852d0dde 0x947f884eb09ea 0xe54296850d057a) (w 0xaf411b8ff109ea 0x1bbc47140ab804a 0x2e0c48343558082 0x3fc427a83950dde)) (q (w 0xaf41aa80ab046e 0x14c40ad85468157 0x5542588fd2846f 0x1b5c1ae8430857b) (w 0x1cc67f880251a2e 0x1cf23d8c6711d55 0xc4239ec0ab01f6 0x2ac2a3873d02a6)))))) (q (q (q (q (q (w 0xc460128ff10f62 0x1ac1ba8ca71cb5 0x2f9c0338af11276 0x16ec193833d1e3a) (w 0x10446288ae11752 0x10c418887350a1a 0x3fc402082e50f62 0x942a38141088a)) (q (w 0x2ac2a18ee3104a 0x317423843118dde 0x10418883279f6e 0x2ac2a18ee31fe2) (w 0x10418783268623 0xc3e7f880ab0a86 0x156402c8e6d1d89 0x3eec3b181c90386))) (q (q (w 0xf4c1ed8fb70dc6 0x3ec079813501f2 0x14342088b23072a 0x150c7f885470082) (w 0xc9e18886ef0156 0xb1c78e818b00cd 0x37449d839d0786 0xb940e188b31d72)) (q (w 0xf4c1ed8fb71df2 0x1434208839518a2 0xc3c33e83270e6a 0x3fc40208ee30622) (w 0x2ac2a184450dde 0x2e2c39890d0861f 0x19bc5c48a330d6a 0x104012830f172a)))) (q (q (q (w 0x19ca187cff10156 0x1e240a9867d01ba 0x14341f384250ef2 0x22cc49d8735073a) (w 0xc3c341867f0d02 0x2ac2a18547088a 0x9428d86ef1fe2 0x14c40a78546861f)) (q (w 0xc9e4c58fd28623 0x3b321e1c9ed0049 0xf0a218c00f00b2 0x18ec66c45bb88e6) (w 0x10c462746738b5a 0x1aec15783650a1a 0x19bc6ac847d1712 0x26c42858ef710ca))) (q (q (w 0x180c2fb86730a36 0x9405583110082 0x14a43694431861e 0x190a339cef70cde) (w 0x146c339467d96a2 0x10c418780ab004a 0x1cc65a88c0a8863 0x12f4163839715b1)) (q (w 0x1e2444887130f3e 0x89403347358dfe 0x1944a382430f42 0x1de42e2842903a6) (w 0x2fd434387350f66 0xaf42dd8041094e 0x10c419381530282 0x1cd601280ab061e))))) (q (q (q (q (w 0xe343d187a91801 0xf441c083e90faa 0x1f4c329855d0d2e 0x15441ce87d10e5a) (w 0x74c11483d8871b 0x15bc2e180650302 0x1dec3d187b51cb6 0x34f41ba43d9873a)) (q (w 0x209c69d81090fbe 0x1a3c0b1829f108a 0x1f5425e84b70cb2 0x15841ec875b0f16) (w 0x1af41ce8551071a 0x50415e85bb0c4a 0xc3c218832702a6 0x1cd20b1c0250156))) (q (q (w 0x18d40b187e918ee 0x15642f0863b0c7e 0x1b4c4f88337094a 0x125c23e8b891542) (w 0x3bdc2228469090e 0x10c428d83c30a86 0x58e01280ab061e 0x12ca187c67f184d)) (q (w 0xdd6324864b0dc2 0x18445608b750ab1 0x28b4398438d8cfe 0xabc77e86ba8787) (w 0xf6633885430dae 0x3c4007800b1d81 0x2ac339802487d3 0x58c1aa804103a2)))) (q (q (q (w 0x94464e89f68863 0x3cac7c444a59152 0x20e406e84a500ce 0xb947fa81c31152) (w 0x30e435d874f0d06 0x18ec31a863f177a 0x1b5c19b84310c06 0x19bc516881b1542)) (q (w 0xf64237846908c6 0x74437685431dee 0xd5402083270282 0x146c01280ab02c6) (w 0x180c1e14025804a 0x2fdc338838d1872 0x180468083948083 0x2a2410c8c0b1f26))) (q (q (w 0x28b41c686710082 0x39c555404197ee 0x1ac43658ae88157 0x17020b1c6130c86) (w 0x2c1456385690fde 0x3f6c2a8867b0d42 0x178430185f71652 0x16bc2c68613004a)) (q (w 0x5044cc41d182c6 0xf243e482e506fa 0x1d54582856b0316 0x9462180e70cf6) (w 0x3400880130b1a 0x2a6c3c88de30aa2 0x44006872b1fb6 0x16bc3128f930026))))))) (q (q (q (q (q (q (w 0x744323824902c6 0x1d4445240118c26 0x1b62051c0a31182 0x184c0088a1d0cae) (w 0xabc7c5401183a2 0x16b400886710d6a 0x269c051401182c6 0x1aec36f86cd0666)) (q (w 0x22403d80671456 0x28e124802500ca 0x4c4e986cb012d 0x21ac0c587bc82c7) (w 0x25a0e8c7530f22 0x2b3400683950cde 0x37a40e88066812f 0xe5c1fd8163012e))) (q (q (w 0x1a0c0128441087e 0x184c00886811826 0x9443a840978bee 0x943a9886b002a) (w 0x16bc0518f0682c7 0x19c16781630026 0x22403f808500f6 0x1a0c309809700ca)) (q (w 0x17dc02080110d02 0xe544d08d58812f 0x7460a080aa82c7 0x28f40ff80a30276) (w 0x3c1c35d824905ca 0x940bb81630b5a 0x443408c130d06 0x19c42fb80410c26)))) (q (q (q (w 0x1fc80c4097812e 0x58e017813e8147 0x28c04b80850882 0x116444c40978c26) (w 0x28c30180968147 0x10400886811826 0x39c52040118c26 0xcdc051c025012f)) (q (w 0xb3e22e80108433 0x100a1aac1490e01 0xcdc04b43c38d06 0x20e442a81451a4e) (w 0x16b4172830b06d2 0x180c34186b10d6a 0xda60e283c31872 0x181444a83551035))) (q (q (w 0x223a1e4c60f1dd2 0x101c654824d030a 0x2b1c0ee8f010b8e 0x30d442541858d42) (w 0x98c302853310aa 0x9fc0c288950c2a 0xf2447085510caa 0x39c33d87551432)) (q (w 0x80443986250d7a 0x9dc3558be087b3 0x9a4233865506ea 0xd5433d881b1432) (w 0x1a0c1e488e10aa2 0x39e444a86030db2 0x2a3c1ec88bb06ba 0x237c1b4865b0cde))))) (q (q (q (q (w 0x9a60e283c31872 0x2a6c0b682130db1 0x180c773416d8c06 0x16b40e283c31872) (w 0x10413482e518c2 0x22521bac2cf004a 0xd7445d81851bc6 0x5b4470855106ea)) (q (w 0xbd463085ad072a 0x189435e826905ca 0x80434188df10e6 0x941b48a8f0cde) (w 0xb3c0e283c31872 0x3a7c2b541858082 0x9a62a8867b160a 0x9dc32a8a190cf5))) (q (q (w 0x9a41ae8e7917c2 0xe540b688e10aa2 0xc2c630858d0b5a 0x1a0c46f81851072) (w 0x196c0e283c31872 0x1041b48a8f0cde 0x9ca0b6c2cf004a 0x2b1c33d8a190a36)) (q (w 0x237c2a880250d42 0x2a820c2c041059e 0xb3c0c288e10a36 0x30e42d78cee84d3) (w 0x19bc28d86d90426 0x17dc54d82690ce2 0x2a3c167818511c2 0x39c3e140418082)))) (q (q (q (w 0xf4c2c041858c66 0x97c318426997ea 0x2ac507895684e7 0x1e3425e43698dbe) (w 0xf0e01286dc86eb 0x1a821e4c2530155 0x9440943d98e36 0x10c63bd86de8807)) (q (w 0xe4459a44598852 0x1a1c33f89c0894b 0x15cc63788788967 0x7d481182411b52) (w 0x395c5bd89848a67 0x14dc47945bb970a 0x5142dd883a8c0b 0x135c1af86048b77))) (q (q (w 0x261483b88f10e26 0x409c03a8e29164a 0x367c5bd8a2f187a 0x215c003814102ae) (w 0x50408541578b76 0xde0ab881d006e 0x42e79985252109 0x42447f9810d1859)) (q (w 0x215c4eb8139130a 0xdc0a481471076 0xde0a08157103a 0x3282086c14b2121) (w 0x3fcc2a4841b0296 0x52c092810d173e 0x27e04f8d2a821b 0x4962d386110c91)))))) (q (q (q (q (q (w 0x20ea0abc2af1ef9 0x5f413745bb821a 0xac1de426f82f6 0x1ac44fa86b88057) (w 0x18163da86de877b 0x178c37380e71771 0x90c4d982408c77 0x19ce1a888a08caf)) (q (w 0x1a3e42b803711e6 0xd5234bc153133d 0x1a5c41d835585da 0x1ac6cf88db0d1e) (w 0x1a3e0128065103a 0x4f441d80d51bd5 0x1a3c01b81551002 0x62c032802504a6))) (q (q (w 0x1d42347c8971156 0x225c455802504a6 0x564297468f8d1e 0x1b2e608883a8d57) (w 0x14da38dc0250ea1 0x215a395c8f11382 0x1cac29784ff06ce 0x225c01b854b09ae)) (q (w 0x14da1b3c6770eba 0x151c63f84d705d2 0x23b462a84a514ba 0x20742438255100e) (w 0x233443b845f135a 0x74c7d642e9888a 0x8b421485e111da 0x9540358631100e)))) (q (q (q (w 0x1dec50786770e66 0x26441d472b8dbe 0x20747718c11094a 0x111417488db0e56) (w 0x1894455803706ce 0x1b7c50786770eba 0x1b2a174c8970d1e 0x19dc3ae82e902a6)) (q (w 0x9444b88ab006e 0x20ec1aa881c85d3 0x22821aac15302aa 0x3cf21b3c037066e) (w 0x2692252c549088a 0x23c452e89a11f6e 0xd9c129889f094a 0x23cc1aa86df141e))) (q (q (w 0x22ac01b802505d2 0x16ea174c68f112e 0x2ac1aac85705da 0x22ac01b8367899a) (w 0x11041f88dac894b 0xa521f8c455087e 0x13f40e744558186 0x16ee04c89a1039f)) (q (w 0xdc1e4c6ef0791 0xba617482e5112e 0x39a347c1f50871 0x2e9443c46cb804a) (w 0x2a3c5538d610d6a 0x12cc35c472b9efe 0x90432b85d70ae6 0x5e41998217043a))))) (q (q (q (q (w 0x18940fa861b0e56 0x270417280d105d2 0x12ce45582ed1076 0x1aec52e8ad10ed5) (w 0x111435545738d6a 0xdb41a8863110ae 0x2c142b9865b0d8a 0x12cc47685e30cf6)) (q (w 0xbbc4e082e5004a 0x1f0c45582ed1076 0x13fc47986cb0fe6 0x22ac176883b1382) (w 0x236c2c690328967 0x2b4a2b9c9e30d72 0x97c22786310a36 0x1b5c33789ac8d77))) (q (q (w 0x236c395c51b0a86 0x97c1bd83370d76 0x1d5401b85bb103a 0x1b2c25984ff0f86) (w 0x270445582ed1076 0x14c42a344b3804a 0x9dc19846bb82b2 0x19ec37f82c30e5b)) (q (w 0xdc3aa8379066e 0x34445580250966 0x3d72259c02501ce 0x144404c47318a22) (w 0x4342dd87358eea 0xbb412f883b103a 0xdc19b837906f6 0x1d542dc86251156)))) (q (q (q (w 0x1c5239ec0250fe6 0x196c3ed8ecb0402 0x80635e8655091a 0xbb45c9900510ad) (w 0xba445580371076 0x189408687348e9f 0x1fcc3aa85b90e9e 0x1aac42b410d91e6)) (q (w 0xbb41a884451076 0xdf41bd8b031382 0x23cc086881d04be 0x1d5401288ab006e) (w 0x2b44100410d8f86 0xaec41d84ff0ae6 0xb944e082ed05ce 0x97c29c837d0ff2))) (q (q (w 0x22ac01b887711d2 0x16e425982e90c4a 0x19ec50c87c30eaa 0x436086873d004a) (w 0x43440e80b705d1 0x100a086c02501ce 0x92401b8201866e 0x60406881f50482)) (q (w 0x434476861b0966 0x364c06844b385d2 0x12cc174810d11da 0x3c1c21a8584821b) (w 0x408c2d3819b048a 0x1fe2174c61510f2 0x2e9436a44b3806e 0x12cc455457386b2))))))))) (q (q (q (q (q (q (q (q (w 0x1aae0fa8a9a8967 0x434477861515e5 0x28f417447358d1a 0x34408688ef1442) (w 0x19d406582b68e7b 0x180c1748359051e 0x261478386451512 0x281c30a81a30af2)) (q (w 0x32c04482448197 0x1a3460c86150e7a 0x924068810d11de 0x169475040cb8966) (w 0x3bda15bc9a10a52 0x8c36b84d70cea 0x1d541bc8337056e 0x6ec633452981ce))) (q (q (w 0x92429488ee8af3 0xf4c0154529806e 0x66c09282450b0a 0x21e2015c6150b4e) (w 0x10e40f4802b0a52 0xdc06580e70eaa 0x34408688ef0c2a 0x270401284b30492)) (q (w 0x178477f402b8d1a 0x10e419b81d30b86 0x1b7c3aa87b506f2 0xac475855101ce) (w 0x9425982491382 0x23b430a80370d1a 0x34408688ef0d56 0x3bd454e86448057)))) (q (q (q (w 0x74c0f485c30bc2 0x359441d40cb8c2a 0xbb430086cd0967 0x26ec21c8e8b0c8a) (w 0xdc06583330cae 0x1d5406886151156 0x9436f87b501ce 0x12ca065c10d11de)) (q (w 0xb9417686010c7a 0x408c1be86711dea 0x39c3aa80cb0492 0xdc06888eb0aa2) (w 0x23bc01288ed1156 0xac4788a9f021a 0x23bc30a80d10d56 0x8cc196402b821a))) (q (q (w 0x5f40ab82a71cfe 0x10d412140cb8c2a 0x408c1748a1703d2 0x18542b18a5d0b02) (w 0x32c174c8f10b46 0x160c5ce8bf71a06 0x168c30a856314ba 0xba461340cb91e2)) (q (w 0x185435682b11a0e 0xba62b18a5d11e2 0x3246a68d63087d 0x1e3c24e817d1512) (w 0x32c1748adf1a06 0x29742c1802b01a2 0x23c42d186150ac6 0x4072065c10d11de))))) (q (q (q (q (w 0x7d443c8e89174a 0x297420680cb1dd2 0x34408688ef11e2 0xaa46b840cb8ac6) (w 0xba60fa82a98666 0x271c36283371b25 0x9244e0837d0eae 0x1784372868d006e)) (q (w 0x185406881f50bae 0x21e221ac10d11de 0x7d421a8da905d2 0x43447780d11dd2) (w 0x19148008e7e85d3 0x9243fc44358c2a 0x10e2259c8ab006e 0x16344e0869d1252))) (q (q (w 0x34401b84b3086a 0x1b94346810d11de 0x10d647982e911e6 0x24f2085c1590215) (w 0x56634689c101ce 0x12cc73f85298b1a 0x3e1c174843503d2 0x185406880cb0dca)) (q (w 0xac479810d11de 0x26d2174c7350197 0x175c7448ba50c7a 0x40ba21ad0230c2a) (w 0x19543d684b38576 0x1e8c50c82eb1852 0x1b7c33d80ab1026 0x21dc47488ed0aa2)))) (q (q (q (w 0x10d233ac8eb006e 0x23bc124867503ea 0x116446d467591e2 0x177c222843307ce) (w 0x90c777864900ca 0x23bc30a86571376 0xfac4c04459821a 0xa1c12281710dee)) (q (w 0x7c0c081870bd6 0xa6c2b585c30caa 0x1e8c3da8a190ad2 0x1b7c33d858d10f2) (w 0x39fc777855110fa 0x74c0fa81e911da 0x23a4012867508b2 0x34445588cd10ee))) (q (q (w 0x23cc08688ef0c2a 0x23c406588eb0056 0x117446d401f85d2 0x1bec3b4839b05d3) (w 0x17842f585e90c8e 0x15a42b585c3030e 0x1b7c2c687a30f6a 0x7a44768e7f0aa2)) (q (w 0x34422c81d303ea 0x22ac466887711d2 0x23ac08688ef0c2a 0x23c401286630cca) (w 0x170a0c3c8f30cba 0x1b7c40987b50d7e 0x74c0fa88ed0aa2 0x170a22cc8eb006e)))))) (q (q (q (q (q (w 0xbac35f85c11f3e 0x1b7c05588130f6a 0x116421a88ed0aa2 0x23c401281870492) (w 0x23ac00f865d0cca 0x23a401588f30196 0x34418d88ab006e 0x7e110810d11de)) (q (w 0x185454782a90a65 0x15640fa810d11de 0x11ea00fc0d1003e 0x195432982870912) (w 0xf442ce87a70f02 0x2a82015c69f0d3a 0x2704015865b201e 0xe3450d892711e2))) (q (q (w 0xdec6a987550eb2 0x25a412480250822 0x6c42d38e8d066e 0x15cc74788790666) (w 0x158c2a788ab006e 0x17dc06885dd151e 0xae08688ef0ab2 0x3b9c233826d041d)) (q (w 0x9242c6892a8197 0x32c0c3c6470c86 0x21e433888f11382 0x128432d8025006e) (w 0x23bc2fb86d50db2 0x24641c640cb821a 0x5ec2fb86d91cf6 0x156454785a712d2)))) (q (q (q (w 0xcdc3b782e88553 0x9ac4b4881d0552 0x2a3c2ac80370b4e 0xd64065426b804a) (w 0x3a32065c0d110f2 0x7c44b80cb04d6 0x2a3c08688ef0aaa 0x34401581ef03a6)) (q (w 0xbcc2b2402b8ab2 0xaa62b886e284d7 0xdc1778f870fed 0x196c54a42e991e6) (w 0x23c451d86c5086b 0x2a3c2ac85e105d2 0xba619b802511e6 0x116680e878f15bd))) (q (q (w 0x3bc42e48cfd1456 0x119e2b188f114ba 0xba423382ef012d 0x945478037066e) (w 0x11bc380881c85d3 0x225c08688ef006e 0x22ac1778025003e 0x12862e6833288cf)) (q (w 0xbbc7c38467030e 0x942ac8555006e 0x23bc00f802b05d2 0x14ce06888ab021a) (w 0x3bc22b8c33301a1 0x15c40f785cd1456 0x22ac00f82e90ab2 0x158c52e845901a2))))) (q (q (q (q (w 0x2a3c015853311e2 0x1faa174c10d11de 0x17842e587cb0e62 0x153c1748cfd1de2) (w 0x944798559151e 0x23c408688ef0056 0x14cc47884350a66 0x2a3c2ac810d11de)) (q (w 0x3bc40ab84a085d3 0x434477867f0b46 0x9b40688559151e 0x7c174817d02f6) (w 0x192420f875882af 0x27047c384670512 0x2074136815711e2 0x7c44b88ab006e))) (q (q (w 0xac08688ef0aaa 0xba40be817b004a 0xba6012852882af 0x107e32482490949) (w 0x23c47c3846705d2 0x23cc08688ef0aaa 0xd52174c0250056 0xdc1bd837d06a2)) (q (w 0x129447943559156 0x1922015c0250056 0x168c015824908de 0x1554547815705d2) (w 0x23ba015c10d11de 0x3620abc10d08de 0x1ac21483e708d2 0x1b743be8157103a)))) (q (q (q (w 0x225c08688ef11b6 0x23bc22e8445003e 0x72c06540d9821a 0x2a6c830896903de) (w 0xac08688ef01a2 0x3e1c0ac40cb803e 0x20ec01c803282b3 0xb0c16482ed01aa)) (q (w 0x38240568287130a 0x1ac126824b103a 0x15ac032806d00de 0xeec0d4829b0456) (w 0x16b443c818b02ba 0x23c42d789f30b46 0x23bc455858d02b2 0x19dc3a38733021a))) (q (q (w 0x225c46d86df0f46 0x7bc20f8039803e 0x23bc06881d303f2 0x36406588f3021a) (w 0x19241fe80388353 0x32c47984a50492 0x4344778e5f01b2 0xe601581a90bbe)) (q (w 0x1b24327836d0585 0x10a43af84090fd6 0x39c3f982251b0e 0x1b743be86770e8e) (w 0x15ac243839b094a 0x62c1ca829b0ada 0x16bc4f985ad10f2 0x23a42c6815911e2))))))) (q (q (q (q (q (q (w 0x23bc45588cd10ee 0x225c36f87a3021a 0xd9a14dc8f3003e 0xa6c174c6490492) (w 0x23cc45580370072 0x397c06c88db0196 0xf9c72c810d11de 0x6a42eb85e10bbe)) (q (w 0x18f46b240398056 0x345c3388ef5083a 0x23ac4f985828197 0x8bc3a88a5d0302) (w 0x32c67e881d00d6 0x23c417282ed1076 0xdc12487f90156 0x32e33b873311de))) (q (q (w 0x16940d4c4af10f1 0x3d6447589f3024a 0x1924323858d0c06 0x23bc45580d10196) (w 0x23b406c802b021a 0x236c01c86df0f46 0x23c2015c01f112e 0x16340ac8f5913e6)) (q (w 0x1e8c44b810d1156 0x23cc174801f0dbe 0xdc01c88ed0056 0x36408688ef1156) (w 0x43420f88ee8057 0x20ea01cc8f301b2 0x23c4176801109f2 0xe430087f90156)))) (q (q (q (w 0xac21088ab006e 0x23bc32482490c86 0x1b52008c0d9021a 0x61c32d8f87201a) (w 0x180c0d44039806e 0x3444e0803902b2 0x16942d3858d01b2 0x23bc00885a311e2)) (q (w 0x39c3f14039821a 0x3d64582867a8197 0xe5c5c3412591da 0xac36f87a30ada) (w 0x62c008858d024a 0x36401c88eb1156 0x2fa2008c01f112e 0x74c800860b172e))) (q (q (w 0x154406885e10b86 0x1ed430888eb11da 0x434477860f0dbe 0x9241aa402b8022) (w 0x1634479802b0c96 0x225c30888eb024a 0x183c07387551156 0x4400f810d11de)) (q (w 0x20742b98cfc8057 0x1d44115806b03a6 0x184c46d82490c6e 0xe630888eb0316) (w 0x17842e083e71e9d 0x34401580390c96 0x4942c688ed0aa2 0x22ac44b861111d6))))) (q (q (q (q (w 0x1b7c3da86770e66 0x7c08688ef0c1e 0x1ac548402b8022 0x1ccc0158157103a) (w 0x23ac46d818b0cee 0x22ac00886110c26 0x7c44b810d11de 0x1c4c0114011804a)) (q (w 0x152426b8b9f0282 0x22d428d8aeb0c02 0x2e7a00fc45d004a 0x1f8c5d088331346) (w 0x135c0a080e70eaa 0x9445a8ae90a92 0x1b22015c45d0dc2 0x213c1a880399476))) (q (q (w 0x22dc01585110a3a 0x7e01285e1003e 0xd444bb81411025 0x147459a884f07be) (w 0x190c01288b70056 0x117400f86470492 0x32ac575402b8dc2 0x7e00f802b0a36)) (q (w 0x3812015cb350a8d 0x3461178231127e 0x2e8206cc2991955 0x1da2086c7550fc6) (w 0x22ca092c44b088e 0x35343c388b71eea 0xeac2bb84bb1342 0x22d42888397085e)))) (q (q (q (w 0x22c434280110cfe 0x55c29f844082af 0x4ec06a8f471e1e 0x1b8c33f8685027e) (w 0x22ca0abc41307fe 0x1ccc4aa801f04aa 0x37545238677114a 0x214032867f004a)) (q (w 0x261c03d88150112 0x22c420983ff0842 0x22dc57a84cc82b3 0x53c28d801f109e) (w 0x261c0ac81390282 0xffc210815700f6 0x7e371867f0826 0x4ec0abc1531c6d))) (q (q (w 0x1a1400f8057027e 0xb46ea401f8dc6 0x22da0acc5f31ae2 0xcf46b481878a36) (w 0x22d40a78713109e 0x1a1409d8f0f0282 0x2b2471b41a98cfe 0x3784435422b80b2)) (q (w 0x354212ac0f901e6 0xa6e21082cf0a2e 0xa6c4598b45030d 0x4a43d7884f0fe6) (w 0xf9c2e38511164e 0x1bcc2a88b110a16 0x4ec37088af0d16 0x21ac060833503a6)))))) (q (q (q (q (q (w 0x22c412a8f3b1baa 0x27240448de102b2 0x1b8400f8dd6830f 0x3040c3850b04ab) (w 0x27246f0815910d6 0x3cd413a41878112 0x3b7214dc6e10c82 0x115c44c42cf8dc2)) (q (w 0x2c0c22e88b285d3 0x1ebc3e182e9116e 0x111434585510b8e 0x1e4c14d82cf115e) (w 0x9244e481591162 0x1b8422183e70822 0x29e044813b014e 0x74c0538c7b14e5))) (q (q (w 0x3b9453586070422 0x272457c80f9005e 0x29e00480890dc2 0x16143208f351e25) (w 0x91a14dc6e117ce 0x2243708d990afe 0xb3c02c8352859f 0x2243708441087e)) (q (w 0xf4c2178d2485d3 0xba6053818705d2 0x5e44e982550359 0x1640ff886b14e6) (w 0x22437082e90886 0x274a0c3c0a7030e 0xfec370886b003e 0xba422181871b32)))) (q (q (q (w 0x7e05380890dc2 0x7c04486e11ead 0x54c389884a803f 0x1092053c0250282) (w 0x1d8421882491ce2 0x22bc53f839d0b9e 0x56440a88a50352 0x288c1f38155116e)) (q (w 0x4fc51f851b0022 0x365c712850f0276 0x3c01289d31b92 0x61e00f88a90dc2) (w 0x4fc0a9822b14fd 0x2afc0d641a98276 0x6a443541ff848e 0x1a143fa41a9830e))) (q (q (w 0x3f320c3c1870352 0x22920acc00902b2 0x9412481590f9a 0x4fc0a080f91dca) (w 0x61c00f86e10276 0xcf42014159909e 0x1b720d4c147030f 0x1fb2115c39d12be)) (q (w 0x146c45b8255868e 0xba645a896b0a22 0x7c1748ed71149 0x21ac09c8dd5109e) (w 0xba60ac808300fa 0x1ff21a9c78d0785 0x22dc21588b30ef6 0x146c59a844508d2))))) (q (q (q (q (w 0x12ec26b85470a96 0x19fc457839d06a6 0x354079801105d2 0x19400f88a90272) (w 0x564041807d10d6 0x1a9c2438be485d3 0x113482986490ed2 0x1bec2228e710892)) (q (w 0x96c6c28e5b1166 0x1df4124825f04ae 0x1a2c36e81a90eaa 0x21a445388ad01ce) (w 0x50445780110dc2 0xd5601281531066 0x19fc053ca45014d 0x9403288a906aa))) (q (q (w 0xd5434080a686ab 0x3ac421c40a7804a 0x940a080e70eaa 0x1e440a80a7114a) (w 0x1a04389884f02b2 0xd5600f82e902a6 0x22dc30581311cdd 0x144429f851b0a32)) (q (w 0x150a098c8b10dc2 0x8d4098850d1e46 0x1204061833503d2 0x1f443588a91446) (w 0xba405388a50106 0x213c0ac8079102a 0x902098c355003e 0xdac6e68a851e6e)))) (q (q (q (w 0xa3c061850b0a36 0x4c40fa8d931ae2 0xba405388a50dc2 0x21ac4278079102a) (w 0x7c0ac807d0106 0x10a411a8e708263 0x31441f38335082a 0x288c6d0850d0186)) (q (w 0x19400f88a90dc2 0x1f44358079102a 0xd9e36e877d0106 0xd9c6b880c30a15) (w 0x22941aa81310a7a 0x20541748025014e 0x1f4041807910d6 0x7e00f884f02b2))) (q (q (w 0x3cfa053c25f0ec1 0x7e00f8131829e 0x86c2a4841b0259 0xe619f803882b3) (w 0x8f2174c65d0fd5 0xdec1bc825704b6 0x11041ea8d4a847b 0x2cd45ef4355887e)) (q (w 0x84089803e86cf 0x162422081c30142 0xeac2a586b907ca 0x187433f84fb0b52) (w 0xfe34389c28043 0x3712050c19f1985 0x65c050835906ba 0x371415790a08227)))))))) (q (q (q (q (q (w 0x1720cbc19f032e 0xb9416e827717fa 0x19dc50c875d06f2 0x209202ec3370cf6) (w 0x70e42f814712b2 0x70c02e82d30669 0xd6c0128a8f117a 0x6840cb821d0426)) (q (w 0x371202ec0a10226 0xabc1208e8b042e 0xb6416682e28143 0xa4474b87628227) (w 0x284089419793be 0x65c17186e105b2 0xd7c0e140a180ba 0x1f8c183837920f6))) (q (q (w 0xabc0738dc50eaa 0xb641728337004a 0x17417186890d06 0x44e0cb80a103d2) (w 0x70e18183071b89 0x210c26e8fb31245 0x7d40f481130386 0x1a2448688ef0142)) (q (w 0xb6417182e50d06 0x1d8a02ec05d032e 0x17407880f70b66 0x44e02e82cb0143) (w 0x85c86183f714e1 0x38ec03e89d5047e 0x3efc089861b01f6 0x174168828d05aa)))) (q (q (q (w 0x1f449c41138142 0x2841688113048e 0x41e2050c33300ba 0x176050805d03e6) (w 0x171a050c7dd18c1 0xbbc46341138c0a 0x70e01280aa832f 0x3372157c67f15bd)) (q (w 0x2822166cd7903f2 0x234a169c1790c06 0xb561c083850b82 0x288a183c3f90ccd) (w 0x46a1afc00f1586 0x72c4b4403b8076 0x186448d411ba0c2 0x1a14826439b87f2))) (q (q (w 0xf9612f8e3487a7 0x17ca1ffc14f16bd 0x7d430d82430382 0x1b8455385d68827) (w 0x10be1248e8c883f 0x10d627b84fd0955 0x28210fc919043d 0x98c40840a18d06)) (q (w 0x110e30d8eda8873 0x3e6424284930d69 0x119e1298b0288b3 0x149461e815b0e99) (w 0x129672589988943 0x3902257c0f71139 0x11646de45298c22 0xb2c14680fb0522))))) (q (q (q (q (w 0x94426645338d06 0x14cc79383948a7b 0x3ec2d6829108b2 0xb2c14680a1095e) (w 0x18e437145338d06 0x14cc35a866b0a86 0xb2c341828d0142 0x36445be850a8a67)) (q (w 0xcac86345558666 0x16bc3598acb0aaa 0x3ec29981ed02f2 0x2416582910d06) (w 0x257c1e14533895e 0x15ae2f381e28aab 0x16a42b8cb350a15 0x161c0f680a108b2))) (q (q (w 0xa4434186e32136 0x2416882cb051a 0x430c86485590a66 0xb2e25780fb1c7a) (w 0xb2c500821714e1 0x40f4861813b07ee 0xa4407d90c9218e 0x14cc2578009051a)) (q (w 0xb2e27a8b90851b 0x22f21fbc351101d 0x113c215445983ea 0x14ce1e78a30895f) (w 0x15ce18584ff18c1 0xf1e1e383cb0c59 0xb822bbc45d211d 0x11cc25b42e1851a)))) (q (q (w 0xe545068ef68aff 0x146c58c8ef68b0f 0x16763e781fc8b13 0x16461185530669) (w 0x146c285850d0d5e 0xe443378f8a8aa7 0x1a0c17082da8b4b 0xe4423e8d3e85c3)) (w 0x103633f840c8b67 0x4e22bfc39d0afd 0x3dc09f45c782a2 0x5c98106))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14362820694),(6,98967590600839),(8,14362787926),(9,98967590600851),(10,657604719695413264),(15,135801901277238),(16,1121523314768601289),(17,76472675234545006165819424),(18,129),(21,14497153184),(24,609136020348457254126055964822),(27,14362001441),(28,576529479028670523),(29,65289410679054060817121415),(31,1040432131183337622),(32,1139547611097399374),(33,62870636630567371377090700),(45,85772108693537),(46,1080966727188471920),(51,1425454),(52,12322888955985366491143),(57,1121528813198770333),(64,8781582520977380950155),(74,76171182144862932320731270),(75,70372771168288),(76,14765203601),(78,14430101639),(79,65591937173778705295745167),(80,9298280537012527620276),(81,4026990624),(82,8781460923237484789902),(83,563012079787966481),(84,1040449725315334291),(85,70372502667296),(91,1433745),(99,837755302798901281),(100,5111783788617615375139096348721324),(101,3088512),(102,1071985919098355851),(103,8117522243524672815244),(104,747788327911460538984306098190),(107,116011027480723),(108,1139547061006049495),(113,120960843415712),(115,3383424),(126,626468692387836057327733194896),(128,138554572284025),(129,1108004270018519175),(131,136355549028477),(133,16174522521),(134,1020135438933372122259253362713),(137,576519582752784426),(138,455612715245090992391564951686),(141,1139543212648169641),(143,616568497394396752803085549741),(146,123314603015258981840576578),(147,74357424381469331476250807),(152,157),(153,959370085461631116),(171,963870386621177995),(172,8117288054694178062474),(174,4722830383870988599310),(177,13355827335),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,9335174030109896532046),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,194620672491619),(194,576522881690370096),(195,32438814507037),(198,1116992773615460380),(200,10846928735012546469894),(201,10847144907794660253719),(202,411078048925814595148352666896638757109794),(203,1116994966062047287),(204,74962293205222907937661128),(210,94909974701381909530165295),(211,819750800968704134),(212,32438814482449),(213,1035923583082487942),(214,1035927981128999046),(215,1035927981531652230),(223,16174997713),(225,3758489632),(226,1121528812863414441),(227,9150666051479267893455),(230,13577348635934461648913),(231,13490135185),(232,88519276429360),(241,247605539200129040543652315146),(242,777516413555760094553181634604),(243,10994736881380184383498),(245,8892389086209204658342),(246,1139513522344231051),(248,1085494517279613073),(253,76473450479738993033724076),(254,1053937981860438154),(255,71939572589095693147291782),(256,12683968544),(263,1139543212648112304),(268,12684034080),(269,66498447071048940081250442),(271,1085498366912831664),(275,130845172359183),(277,4722830402015615115286),(283,139102717714577),(286,7870367246532081557994390608412689),(295,13577348635934796931113),(298,563016480049291293),(304,2271877479334687806636249575604240),(308,609138438975003871660595617998),(309,4722911482202137485337),(311,131953543487662),(312,11806492730052850417711),(313,13577380161132188794897),(318,9187586568370605498539),(321,11437247068317056942099),(324,11806461172968749006865),(325,11289668611578937106450),(326,1121499123834839191),(329,102266796671155),(330,100067639189650),(331,56221839838157080735432850),(332,139103053750487),(333,41044681308112745888739416997310546062),(338,1135009922515615900),(340,130857521963235),(343,1121528813870317752),(346,8781582520977380917383),(347,9335137999664617070768),(350,16980312209),(357,1139547611432919224),(358,1058448728984273035),(359,74658807209566260442775686),(361,76473708761184222754242733),(362,199027308986435),(363,8781690634856966840489),(367,9076626847212990808115),(368,1121499123901980838),(372,576529479901216860),(376,132505916383377),(380,13960282272),(384,71939720181063231424790694),(387,1071985919098740875),(391,616566986126441793166385987784),(392,16980312221),(394,96723215973969597569564704),(395,11806492698715896414225),(396,9150693046683383709830),(403,139104395919520),(404,968361891285106721),(417,960671695881713977011655163933),(418,9076640358011872919699),(425,343),(426,8781645593914367402126),(427,2515266397298923014271456770277404),(431,1053955575053140115),(435,136903627768008),(436,38690090848689662831493152),(442,1932092074401251350),(454,9335174030110903435433),(461,129206509445262),(464,16510705895),(466,487301631484064890391735115939970007236679),(467,827042477460455760500823244872),(468,623997043992387318849557766300),(470,41875732796355505153148510329858605230),(471,316950433158366403935934472224),(472,8486322008206566809616),(474,74357719524866509396623495),(476,932341339932147846),(478,75264709114048804245799064),(480,5050929130654898388133854865440920),(481,428),(483,13577380161132188737607),(484,62126165450784),(489,1040450275608486038),(492,70376529477682),(497,9298244509318174343337),(498,13577744960948678787089),(500,927842140230410384),(502,1486230763086635018),(503,188022327369750),(504,8781690627161794420878),(506,1139541563380875469),(507,702640715096104976),(511,14765596829),(513,4026925088),(518,1121523315976298665),(519,8781690624410935222407),(521,1058448728514699406),(527,1121532112740901034),(530,1504246261309063238),(531,616566986126441793166587379918),(532,1504246261309063182),(533,1504246261309030414),(534,1504245711217672206),(535,9335137998015349202993),(536,2744448),(538,1139547060938940569),(540,8892141389879100956840),(545,1058470170803527855),(553,626472622171621152804837105864),(554,116010692018355),(556,1062978719843836079),(557,2515288693821595256373964144181282),(563,13577366650333239574575),(566,8855473083357954695207),(573,1522263958689046546),(582,112443752373287389384572978),(592,136902620717201),(594,139104932716704),(596,4169216388078565064718),(597,1139547060938899656),(599,12322933991431280402446),(600,14497161361),(601,59822521210098784730594229708680224808),(603,1540279456911474758),(604,1540279456911474710),(605,1540279456911376406),(606,1540278906820018198),(607,111230030769542853118722102),(608,1139543212648104124),(610,1135043459364593742),(613,1049465169229701254),(614,68722698223645),(618,69521167673662056447795350),(620,122408203798455938494070850),(621,4192710258614144095408718211193115768867061794),(627,119311441690777),(632,2072736),(636,136903761952921),(640,9298280544712330551512),(643,15906521293),(657,16980467917),(658,14832697501),(660,9187586566722344992934),(663,136903157612701),(665,297137347494756763937762803746),(666,76473450484245341574242449),(667,68727597629496),(668,11806492698165737947153),(670,562975794092285969),(672,576491542320398358),(674,132505916833952),(681,9335169525961721340043),(682,48384350666774),(683,4722911466257004249113),(684,1917155),(690,576527280542253112),(691,108202661326189092844003375),(693,18777556488058128429460754557214982154),(696,1720520),(697,136904768413849),(698,135255568474311),(699,139104395845792),(700,2271889873848535090615370587144226),(703,12618523262569463603279),(707,8892402621199825862832),(708,1139543211306025164),(714,2454431560583041301546289728946210),(718,70728875868538639284846730),(719,297137347494716228791800496162),(720,13282196226605859799080),(722,139104932765884),(725,75264709154581202838585528),(728,623997044508981732303743582352),(729,16980304085),(730,5111781311226268831380321414504648),(731,11437526317883374059567),(733,16979796113),(739,10268885137),(740,12282355847),(748,118207634554904),(750,129758144315562),(754,1286177),(760,277331515939561726010775109666),(761,1058448728514674830),(762,13429788193594314162220),(764,74962293205217409976893647),(772,5387097863744825597977),(797,563013732679901244),(811,71939572589096243238879400),(816,4612231017761558331496),(822,10884029392041627942946),(825,563012078982660125),(827,3539072),(828,1117027413601517748),(829,3440768),(830,1085498367919587540),(839,96722736381154323641860128),(843,16980238489),(848,3408000),(849,576493741612130330),(855,14765629579),(859,9187586561773535690869),(861,139102717714585),(869,413),(871,16443482301),(878,3506304),(879,3473536),(888,14351864145614343323654),(890,14315123789751604543522),(891,14942159955973048975366),(892,38690090862199362336251929),(893,15089887040847405711394),(894,1085498367650947248),(895,3449143),(896,576491541783379985),(897,3547451),(898,1445687919737495574),(899,819738704729284624),(900,3481873),(901,118209782341771),(902,16980312217),(903,623997044324505298112295338185),(904,14499591230488700059682),(905,136351656902713),(906,14794739135668052885538),(907,968376736571383955),(908,4722848400468722704410),(909,463901001410535438),(910,3186983),(913,2150183023526277184971203076702218),(914,2150183021712667094620374800023562),(916,100954382708801528266358863),(917,1139547609419604156),(918,12617998387),(919,827016490278240978391219650574),(921,3547439),(923,3219763),(924,3187043),(925,14647165200672710262850),(927,11142315338119445266446),(928,8117508757466882769053),(929,16510754862),(930,1053959972227219627),(931,3547447),(932,3383611),(933,11806492700365230940177),(936,4722830383871055749134),(937,1035908187906162790),(942,3547457),(943,14942313105852063088706),(944,68723436552224),(945,1080944184179867760),(946,702641815480746012),(947,1116972981198831736),(948,15052993570294320398402),(951,38688541083473598684069905),(952,1116992772810154000),(955,1116971880478548015),(957,3481935),(958,3514703),(962,3383639),(964,3449175),(966,3514711),(968,1053922586415644778),(969,130307833077937),(970,8855401041713144414352),(971,68723436568618),(972,792356585258722914493660520480),(974,563012083009781840),(977,3481959),(978,9335106461271810752716),(981,9076770979996205981897),(986,3481963),(987,130305953980587),(990,576519583088295974),(992,1441220604195176496),(994,810742502202212376),(995,2329664114369027565817053497378587411927668030907139506205),(996,9076626847211648532614),(997,70376529608786),(998,576493191117930525),(1008,8486470661088258187398),(1010,544999334170386520),(1014,68727597662268),(1016,1135039612953878729),(1020,66524144861216),(1021,4612194984014454849553),(1022,28455182449),(1023,132505916858528),(1025,563012083009732650),(1026,4722848401019082522671),(1027,563012083009585200),(1028,563012079788089376),(1029,139104865886413),(1033,70372771102752),(1047,684627416971264024),(1061,11806492700365767835677),(1074,16712057015),(1075,1049465170840576134),(1077,819735405792378934),(1079,837749804301860922),(1082,927821796849270862),(1088,2329668603827925542803029412029136331589442111276283396130),(1090,203426094538802),(1092,9150625492688973152390),(1094,1134987379708313724),(1095,576487143736950822),(1100,1139547610761756872),(1101,576493741612023834),(1102,842273747645841542),(1103,544997681010171936),(1104,62126433886240),(1105,623996742056120819229735452728),(1161,60486364449180741083376461566812971040),(1162,623994626362167582865480876204),(1163,196819561537603),(1164,14832836817),(1166,7896026202252887867535),(1167,4722911480553876947000),(1168,16980582553),(1170,4722929496602325114972),(1171,3449209),(1174,4722875446807444709393),(1175,576527279736946744),(1176,74357461274957478961995914),(1177,188030850195478),(1178,134705007132872),(1179,4722911480553876881456),(1184,614092617278964055144870387910),(1185,119311240405195),(1186,14765686929),(1188,76473745654669070766309552),(1189,11142297321521979711530),(1191,1441214006924009504),(1192,1080949679992578107),(1193,1107986125593690151),(1194,11142315338119512449038),(1196,11745280145),(1197,14429905038),(1198,1396182408629731366),(1200,15772278926),(1202,1121528813803217103),(1203,2629947),(1204,1139543212648366288),(1205,1802400),(1206,1044962122311065775),(1207,1121523864993988761),(1208,15973671095),(1209,9335137999664885547210),(1210,13960290457),(1211,132505648357536),(1213,14429716633),(1214,14429659278),(1217,13892968608),(1221,132505648308384),(1225,3416379),(1229,1040449725382910154),(1230,14832771279),(1232,16980353224),(1234,139104932724896),(1235,3481903),(1236,9298280544712934531288),(1237,1112491924580024471),(1238,14228791503),(1239,3383607),(1240,1121528814407221464),(1243,968375087236792470),(1244,1139530016965148832),(1245,596759038619039029267589882026),(1247,4103511361042210280158765329497078970909524002),(1250,1396148323769171990),(1251,3416445),(1252,13892968598),(1253,14832730312),(1254,13892845707),(1255,1071970522580246698),(1256,1040449725382910157),(1257,14765154446),(1258,11745362059),(1259,10738671763),(1260,118761685704851),(1261,7932924192900087103622),(1262,9113750021141100355750),(1263,11745280139),(1265,16510476463),(1266,2039953),(1267,1414163272303042586),(1268,76171514222288360351400147),(1269,12282232979),(1270,2072786),(1271,9335174032860353593528),(1276,1139547611097522381),(1277,138548934582331),(1278,1040432123062132782),(1279,1035930179346415677),(1281,13208413754460270542886),(1282,1071959527463968907),(1285,134702658117778),(1287,3481969),(1288,411078048925822023393198867443441444667426),(1289,1139531666568175825),(1290,127007553347719),(1291,1121528813870252208),(1292,3449203),(1294,9335137999663073304749),(1295,10537345174),(1297,128656954998922),(1298,8634044615876420984970),(1299,103366643867795),(1300,1711436585998450748),(1305,139104597278893),(1306,8782892480194392547742951521124366),(1307,589390329183402363656569190938310137233422),(1308,8892402629997260775591),(1310,12550873269),(1311,1163297),(1313,188431),(1315,1053945129088696458),(1316,113811735830675),(1317,2028404386284037923462673126735878),(1318,9187564047075276095689),(1319,2170465435547780508135207559380998),(1320,534855084482648927517243785350),(1321,96718788498665282604367901),(1322,837748151007264784),(1323,72846562326909420150587535),(1324,3416435),(1325,129207180583113),(1326,135797739929686),(1327,8781690634857772146854),(1328,118211661668559),(1329,74355837817346210112127114),(1330,16711999663),(1331,9298001286347571298450),(1332,8781492451183856566411),(1333,936862533691826311),(1334,1666400589724663858),(1335,14362468491),(1337,71939720181062681064751242),(1338,1085498366039531625),(1339,8781690634857772146863),(1340,1396148323836420118),(1341,38690238179429729010188310),(1344,136349642858551),(1345,9150639005139001606187),(1346,623993719557086359960411283626),(1347,1504317179809054790),(1349,1117005969499996217),(1350,13208332681418425950255),(1351,1884387),(1353,132503030800430),(1354,1121530463809003751),(1355,11806492734450561318944),(1357,1139543212648317098),(1360,1139544862318485724),(1361,1666385743700254775),(1362,12282232985),(1363,16712130787),(1366,139102315430088),(1368,14430060691),(1371,16980263069),(1373,139104060407989),(1374,1071960626908471438),(1377,1053958323832209555),(1378,1139547061006074068),(1379,3416427),(1381,134704537428114),(1386,1360165705768886310),(1387,1085497268072218825),(1389,10268885134),(1393,1360112928807854094),(1397,139104395919567),(1398,15772303567),(1399,623994324130726197704858771626),(1400,131953073455153),(1401,1117023564908380342),(1402,131951059410991),(1406,4361238061868040971532107659731082),(1410,3449191),(1411,1040449725315760270),(1413,15772303565),(1414,9076793497994342793366),(1416,1720525),(1417,1080963428250878096),(1418,74962293218737005958660296),(1419,134704738697416),(1420,14564384972),(1421,851282596235452572),(1423,2535600816102142132265419658395682),(1424,14765654173),(1426,16711885004),(1429,121506235645976),(1430,136351858401432),(1432,14832836823),(1433,9298280544712330510548),(1434,1810632),(1435,113643749955257344492765209),(1436,113643749973274491781316633),(1437,792357796324418884868403224608),(1438,1121531561641844793),(1439,75264709168105197135397064),(1443,113813011087535),(1444,8154411254464099434638),(1446,118761551716512),(1447,9076766473094687801489),(1448,16174973137),(1450,10738606219),(1451,14497194144),(1452,1117010369090683032),(1455,14765596832),(1457,139104060383445),(1458,119311374639250),(1464,623997044508981743849622405320),(1465,1076455978117480497),(1467,1139543212648267957),(1468,1187982),(1469,1187979),(1473,1925325),(1474,1253523),(1475,129206576603334),(1476,16980541628),(1477,1121531563521802409),(1479,1121531561575596182),(1481,1441220603993653277),(1482,1080982672120594589),(1484,13356005721448725102666),(1487,14564294809),(1489,76171219038350535756062928),(1491,932341341543014542),(1493,9335124487216131858637),(1494,96217536315537),(1495,12550750269),(1503,1228833),(1504,14765719705),(1505,9150548945242827260056),(1513,1071971074416656519),(1515,1253526),(1516,11585037196439035723823),(1517,74357424381469331744735432),(1519,136903963369680),(1520,74357424237336549335089320),(1523,16712032487),(1524,15906603213),(1525,13208413754460270772294),(1526,1121528812058255520),(1527,1108001519159402643),(1529,118208238592135),(1531,1121530463808970968),(1536,7302553858654636807934968194465862),(1537,9187514494833246453960),(1540,1040450275608510671),(1541,1121528814205984976),(1544,11806425144171730042905),(1548,16510673103),(1549,16510755047),(1550,9298244509316563935374),(1551,72846562326917117336223944),(1552,9335151511563212128465),(1553,9335151511563212128460),(1556,15089999657227509891106),(1557,1310735),(1559,819734300642910255),(1561,16712057047),(1562,85771570913305),(1565,13959930001),(1566,13758603409),(1568,14497218760),(1570,10738581527),(1571,145657470096019569166547312004427082432546),(1572,100616052613262),(1573,136903761993935),(1574,1802323),(1575,1053959974374490250),(1576,8634067136076064604364),(1578,16510705871),(1580,16510755051),(1581,9298240006267967496396),(1583,203426093613138),(1584,1121523865061097655),(1585,1080947483117223969),(1586,16175128759),(1588,16175128791),(1589,15772385487),(1592,15772475575),(1594,14765727957),(1597,129206509420686),(1600,10737606671),(1601,113811735707783),(1608,116009685147786),(1611,76473745650166570851860680),(1612,7707932217884106356745869977944121),(1614,8486430115490425069607),(1615,38689795660247137419395104),(1618,1108004270019068057),(1620,307042983687456028022492430370),(1621,1139547061006074073),(1622,113652604392412726822567977),(1623,14020088512500718198876),(1624,1085498367919333575),(1628,9076770979995400462489),(1629,108202698242195238399959087),(1630,130872123606985967155937327),(1631,13208332681419566997542),(1632,57128644883333045166456966),(1635,132506923581645),(1636,1630361895557636173),(1638,13318999609771288756258),(1639,74357461274957479298089164),(1640,15772385419),(1641,9076870067985174831270),(1642,76473192009120588999245958),(1643,15772475607),(1645,103916064104594),(1647,102816552403090),(1649,1139543212648243401),(1650,129205234262155),(1652,127008090284167),(1658,8855491110951476633678),(1659,9076635854412245549202),(1660,74357461139831894129655943),(1661,127006076756103),(1663,136903762043084),(1666,9298280541963484373208),(1667,9298280544712934490313),(1668,1085496718383546573),(1670,11806492736649853075488),(1671,14765711507),(1672,1441220604195110944),(1674,626472924366146514227314466984),(1676,13557629085),(1677,614090802930859809133275840656),(1678,1135044011805515977),(1679,1108003719121936534),(1680,1040432681274704047),(1684,13892821137),(1687,13892845713),(1688,71939572746743123132670154),(1689,129207180632271),(1692,9187564044322335940742),(1693,112443752373287389384835154),(1695,16980263112),(1696,1286294),(1697,8781690624962771632329),(1698,15089945614031377539106),(1699,11437508292489815449622),(1700,819750800968704143),(1701,121510599155912),(1702,76171219038350535755956427),(1703,1058460275534569670),(1705,1139543212648243404),(1709,13355924648406880313355),(1710,1040450275608486035),(1712,1121523315305160857),(1715,76473708756678421285077164),(1716,4612231002364838346784),(1719,4612231004563592970269),(1720,129205167079599),(1721,1080963969751326737),(1722,995408229805039670),(1723,9076635854963142418601),(1724,129205167079563),(1726,1116992771535577142),(1727,1441220608355901472),(1728,14315123789751940145186),(1731,14905419600110645796898),(1732,103916399665322),(1733,12550840490),(1734,1139514620849135674),(1735,1666400589724794962),(1737,129205234262191),(1738,74660061741312600339505294),(1739,10268860558),(1741,1121528814138884313),(1742,8892402596457726746766),(1743,1286286),(1745,114363102445743),(1746,7748560355297534009482),(1748,1040428282691272873),(1753,136903157973152),(1754,8892402614052329169094),(1757,12617998496),(1759,9150670557278186627245),(1761,1950085030084952078),(1764,14429610126),(1765,1135011021960085660),(1770,98416425255046),(1771,130855776895118),(1772,14429716627),(1774,3367548648892260790728930442054176270729756678),(1775,14429839495),(1776,102816552444043),(1777,16510754991),(1778,1040432681274695830),(1780,8781438389294415822982),(1782,69823804979453883109982342),(1783,1396148323836420134),(1786,1135039063399309484),(1788,1040455773166624934),(1792,2089335797133173826439968242941962),(1794,8855274904080005603375),(1796,29922832695026112912244742),(1799,72846451619420630209118346),(1800,8855139785649448001595),(1805,609138438938087858917432672399),(1807,127008023134358),(1808,11806479189566281744401),(1810,14161174670),(1811,16980197533),(1813,121510397894802),(1814,14362951826),(1816,963884131992920150),(1819,963870386017198219),(1822,14362992779),(1825,1360178899908419626),(1830,1085498366040080544),(1832,1049465171377447046),(1833,1035947225669755014),(1837,12322888959833724805134),(1838,1414224295265525810),(1843,837768498281513018),(1844,96218006077575),(1845,96218006102151),(1849,842266598605668486),(1850,6936818044912748806290),(1851,842269349062525062),(1854,1085464278964977830),(1855,76171219038350535755694252),(1856,11745304711),(1858,111063292403859),(1859,609138438938087858917432672390),(1862,9335137998015349260457),(1863,139100771688618),(1864,71937949244090909535092874),(1865,9335169526511208620205),(1866,1139539913509036205),(1868,1071959527396843662),(1869,1108013067185733798),(1872,1085498367650988208),(1873,16510673071),(1874,74355800919350063341387911),(1875,8818512056613516525702),(1876,16980574361),(1878,96217066496016),(1879,1053955574516048010),(1880,118210050777259),(1881,968374534997622918),(1882,130306692276427),(1883,968374534997680271),(1886,15772360919),(1887,14430036103),(1888,7600842267176534622342),(1889,7600864798368811008134),(1893,9335151511563211866284),(1895,6936818044912748806295),(1896,1035927977034801206),(1897,1053955572636999818),(1898,128656686186643),(1900,2028456387020017684960776139390982),(1905,14228791441),(1908,1085496717980590253),(1909,98967926169768),(1910,13577348635934797389872),(1911,76171514199768713148104873),(1912,1121528814205984944),(1913,1071953480082866191),(1915,132505916866772),(1917,1139544862318485692),(1923,1085495067505451184),(1924,9150548933144977547322),(1926,1112472676616028184),(1927,9150548930945954291766),(1928,8855378519866314449039),(1929,1117024664621293736),(1930,74959009283906837427200087),(1931,891813343278465159),(1932,1121531559494811801),(1934,16510705839),(1935,1080981022584717456),(1938,6752183951195412414550),(1940,74357535124984718876623054),(1941,1071953480082833547),(1942,9076635854963142459558),(1943,76473561182725833286451372),(1945,132504641339545),(1947,16577749159),(1948,842274297670394003),(1949,846779546028138630),(1951,1310877),(1952,118211460300960),(1959,2072778),(1961,15503909039),(1962,1612347497450889254),(1964,13208350699117684908079),(1965,130305752514731),(1967,7626800101776549144912080545464376),(1968,609136019426052494796699058344),(1969,9298194954321929101383),(1972,15503646895),(1973,74962256293718160435437736),(1975,12282126478),(1977,1040433780853498025),(1979,132505044328583),(1981,8781474434034957402250),(1986,1116991675178483832),(1990,1139547061341356205),(1991,121510599254173),(1992,1062978719843999914),(1993,124806650757288),(1994,9150639005135377129515),(1995,98967590600871),(1996,138554908500148),(1998,247606446115881703097323814922),(2001,13208413754460539248710),(2003,113643749955257346237980728),(2004,16980467919),(2005,8855491099955487432747),(2007,102816283967549),(2011,1121531561172869304),(2014,136905372393647),(2017,968375087236792467),(2018,8523238036351483216022),(2019,9076766459352336089223),(2023,9187523505329626611873),(2024,139100771754162),(2027,8633913996085943459883),(2028,589330187723269991831885373575),(2030,8855473044873370263623),(2031,1630433370859986986),(2032,9150620988537844391975),(2035,10738589831),(2036,11806492730052850343968),(2038,132505647972497),(2039,96723363782084074471358512),(2044,1711436585126035516),(2049,503638508511075218679651362702857299361826),(2051,8892402627796157391024),(2053,12617998493),(2055,16175046865),(2056,11745362065),(2057,1914089222441812010),(2058,1139547059932266605),(2061,132506923425927),(2063,1121531563521540249),(2066,118761148645521),(2067,118757994504337),(2069,15503843511),(2070,13892968471),(2071,891425031574052344718489354278),(2072,132505648357529),(2073,1657386792259280913),(2074,139100838666349),(2076,13429788193594314154028),(2077,1253518),(2079,8855121769051915493463),(2080,9335137999663945719984),(2082,1085464278963937319),(2087,33067857343278268256500813882572209388418291269666),(2088,67133518578305132504567109716080394274),(2091,8523373161384681005198),(2092,136905372696736),(2095,11142099159290017587238),(2096,1139543212648169648),(2097,1040432681274458250),(2098,16175038609),(2099,100616052547719),(2100,39881505204134218898388170430679998496),(2101,487304290122605574901487157182466651111458),(2102,968374535937212561),(2104,9150512881256066572303),(2105,13892763787),(2106,10537279627),(2107,103366643605651),(2108,100616790794378),(2111,8560262142083443261511),(2113,1134990677102207000),(2114,132505916407961),(2115,100949475365900790123339790),(2116,6774938895399978805198602399047727),(2119,16980246688),(2120,14496825501),(2122,1360149213027319846),(2123,12282126369),(2126,100615851237521),(2127,69521167570066619963170950),(2129,10268860561),(2130,9298240006267967332527),(2133,846779546564903046),(2134,8670987641971212140682),(2135,1860055373701595186),(2136,1080952430986657816),(2140,24830951459),(2142,747786511497275891038583717902),(2143,76473708761182573218447534),(2144,76473450479738993235148974),(2148,15772336267),(2149,846779546564911238),(2152,851282596570955932),(2155,10537320590),(2156,9335133482869171830928),(2157,136903761977547),(2160,13892763783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518769 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38e2a3849d01c5 0x3eaa24ed077027d 0x2d543c845cb84a6 0x177e1c98d088b9b) (w 0x822f3c621139d 0x2c84f402188ae 0x17ae3098db48bd3 0x1f82300c5190d5d)) (q (w 0x1ba468646058016 0x182e3778fe88c0f 0x2c82316c6130df9 0x187420746378a62) (w 0x107620e8be8881f 0x294a31cc67f13d1 0x1b9459c46658dde 0x19ae0078ed28ccf))) (q (q (w 0x17e233ac6851261 0x50419445f988ba 0x6661c781988653 0x26ea1d7c6e7075d) (w 0x19fc08f46ab8c2a 0x1ab60b08724823f 0x15e215bc611056d 0x186418345798aba)) (q (w 0x1ace3748a7a860f 0x249221ac4ff0869 0x1bbc64f46cd8dce 0x1bce37589368dcf) (w 0xeb2229c61308a5 0x1a2409343ad8cfe 0x1bf60768a50824f 0x3b620a6c14d204d)))) (q (q (q (w 0x3c16647258706 0xf0633f83c0859b 0x2a12398c2071225 0x40445147358c36) (w 0x8e37680228203 0x90a376c02506f5 0x247a39ec1f50c36 0x5f408f474d8dd6)) (q (w 0xba637282e8823f 0x345201cc6e90071 0x18441d64305860a 0x1ba603e8a68875b) (w 0x1cd229dc53b1425 0x1a34080473583ea 0x15e612585788203 0x146c06c8eb50a19))) (q (q (w 0x162623e858881b3 0x20923a7cc750a89 0x10c4843476b80d6 0x1dd678e85588863) (w 0x231a040c6210101 0xf8a3bcc83505fe 0x160a0d3c1a70382 0xda21f1c5a71472)) (q (w 0x65c452436984be 0x22cc177890c832f 0x169e17786068b07 0x27ec42883511191) (w 0x10e613284388f03 0x150a3c3c39d096d 0x2a546cd8021126a 0x862d1845d0bbe))))) (q (q (q (q (w 0x1cf42f38f5b0c89 0xa6a2efc0890c42 0x175a119c5d30466 0x18fc11982470af6) (w 0x36545a386210bbe 0x238a119c0891b46 0x246460f429b9fba 0x37441f449b8936)) (q (w 0x174e3c384b9115e 0x22cc4578eed1169 0x1e2e57888128bbf 0xc8c02682030d59) (w 0x3ec16e4203864a 0x2cd23c7c68905ca 0x1e8604c879f839e 0x12823d3c65d0c75))) (q (q (w 0x2e52250c52f08d6 0x2c5a3d7cee308de 0x8de298823716be 0x3d0458c845f0f5d) (w 0x259462047af987a 0x184424d8d048f63 0xc2c80f449b8b46 0x2a5c48447b38d06)) (q (w 0xcf442e47cf9162 0x1f4e1ce8fa28fa3 0x12bc2c6803520fd 0x1c243bd90330136) (w 0xd612f844f141e 0x238204dc33d10a9 0x9440d444af83ba 0x43626e810c8e13)))) (q (q (q (w 0x3a322a6c4450a99 0x1f9442d47d584ca 0x9ca3eec85f10c2 0x8541994273889e) (w 0x18c210ac35d0db2 0x146c10a47e184a6 0xe961d28568842b 0x1f9e005800920c5)) (q (w 0x51c42285bb104d 0xe743de47e9828a 0x1e3c16c88f10302 0x1fae078802505ca) (w 0x1bd23f7c2ff1055 0xb9c1758d8120be 0xa0e06f82828feb 0x1e144d78d470971))) (q (q (w 0x20065cf870c8fef 0x10667788419142d 0x223c3aa82bb0f81 0xcfc0ee80e7100a) (w 0x230c2a888c09023 0x21e676888b090ef 0xe5243ec1dd1295 0x19da448cd3314b6)) (q (w 0x14945904895804a 0x418408d826c912f 0x117c22e8af48237 0x20fc3cf88209147) (w 0x24123cfc145028e 0xbac4df46738ce6 0x2ac4508a0f05ce 0x19cc4d083c50dbe)))))) (q (q (q (q (q (w 0x1a3412986ef10f6 0xf16457879f088a 0x19ce03584b11041 0x19cc01a81551041) (w 0x2a9c62a40358282 0x189401a88df18b6 0x1d6c47f8b250a96 0x152c0a08665075e)) (q (w 0x2c9442d890506a2 0xf6c3418b32806b 0x145c2888035078a 0x2c9428e885b0a36) (w 0x208201acb350a32 0x50448284b10a7a 0x2c9401a89011316 0x147428c8b3510b6))) (q (q (w 0x3f9c09d40358a36 0xf1607b90e0875f 0x2aa08bc493022d 0x1e5c48743db95e2) (w 0x14f63c684b88963 0x45a339c00b1d49 0x30457641178932 0x1d6e5a7854a8ddf)) (q (w 0x2c4a015c1cf0055 0x123c361479f82f6 0x30a43b486690aca 0x39c3f9875506ee) (w 0x39c3e1862f0b32 0x1d5425690ae891f 0x1a6444046698d66 0x4142359c2f705fa)))) (q (q (q (w 0x3e9c2cd8b1f053a 0x17bc32e86eb0d3a 0x28642f6875f0d66 0x1fb417487c30fe6) (w 0x212442c80e70cf6 0x197436686eb10a6 0x139c3428cce8b37 0x11cc23a88571616)) (q (w 0x121c3cd817f0f96 0xa842f78b1f0df6 0x212442c87ed05d2 0x1b3442e86eb10a6) (w 0x1a6c0de87ef0cba 0x19743f286eb0d3e 0x1bac31287dd0196 0x18ca065c8610cba))) (q (q (w 0x16641e6869d06da 0x7340bf43cd8dd6 0x32b442a86f50e72 0xac22289ad101e) (w 0x54c42488590a96 0x20ac1ec87cb053a 0x166c24384df0912 0x1f0c3f185ef079a)) (q (w 0x135c07387ed05d2 0x197437586cd0196 0xf9440740cb90c2 0x144436080990a92) (w 0x54c37580e70f86 0x151c5c18b9e879b 0x14441e6863b10ba 0x218432e80cb02a6))))) (q (q (q (q (w 0x10141d38854879b 0x203c3b6876908be 0xc541b48d7f1a8a 0x214c42488590572) (w 0x137c36e877d0eaa 0x39c3f18fa709c2 0x151c0a0865d0dd6 0x20ac26e8543088a)) (q (w 0x14dc26b80cb0a22 0xda643083cd0fde 0x31c4426855912d9 0x5041b4884f1676) (w 0x216c26b858d0a8e 0x1fbc7d385370d3a 0x39c3aa87e3079a 0x197435e86eb0c4a))) (q (q (w 0x32e065851110c2 0xda63f786671055 0x1d9a1d3caef0bad 0x208a1e6c0f901e6) (w 0x3e4c29443e584be 0xb41da44059f2e 0xed66fc8ded1a92 0x152a23ac4f31949)) (q (w 0x1eac5ed448989d6 0x1386044905689bf 0x139e44688090ec5 0x27aa2ccc61f14ed) (w 0x54c552459b829e 0x1ace34187668ccf 0x1e5a360c44514e9 0x1ed42f185c30c9e)))) (q (q (q (w 0x1b0e19f863b0ffa 0x102436183cf188d 0x1f04403862f05d6 0x19dc3ae87fd141e) (w 0xe419f863b0922 0x71c00343cf8bc6 0x193421284b711ca 0x71e3c6877d0b7e)) (q (w 0x1bdc21580170975 0x2e6405a83ed08f6 0x164448181c70cb2 0x221c3b483cb07a2) (w 0x1e343be88fb11ae 0x29643fe87b50dba 0x124431281070d42 0x178c01c833f0c76))) (q (q (w 0x1e0c3b988c703c2 0x33242a8859e838f 0x1ed431581c70716 0x178c6a280390ffa) (w 0x221c12c8171118e 0x23920e3c8fb04ba 0x71c3ce81250bce 0x74c14289e70ab2)) (q (w 0x94c3618d4500ce 0x235c44383cf0492 0x41c33b870311f6 0xcfc31d84910c4a) (w 0x231c48485e30072 0x71e06a8bbe8073 0xb9c13c8607058a 0x19dc3a3875d0072))))))) (q (q (q (q (q (q (w 0xe64638625020e 0x2bf43de839d000d 0x3c404b87eb0186 0x67c03e89030ece) (w 0x39f412181810342 0x209c12f890d0c2a 0xc7c4848025016e 0x9242f388e5118e)) (q (w 0x1c4a083ca8303a6 0xb0c16480d517ae 0x22d412482410302 0x209a0f0c6770e8e) (w 0x218213cca83016e 0xf460d4838b9b3e 0x2efc0a480e51089 0x20c03e87671026))) (q (q (w 0xfb612483d187a2 0x1f408390970ecd 0x39f412181e10052 0xf4412f890d0c2a) (w 0x74c012827907da 0x231c18f83211506 0x7860ad87ae820f 0x90e3ff900f1e81)) (q (w 0x8dc099805f1e5d 0x14c42a48c3d1dc6 0x3ccc59a908480bf 0x14645f68b34846f) (w 0xc1c8564279a0b2 0x93417d80aa863f 0x46c50e8f8c85f7 0xf46205845a8237)))) (q (q (q (w 0xb1a1f6c6151b39 0x15ec371442b85e6 0x152a22dc61f1dd2 0x83c260435586aa) (w 0x1246153803e88f7 0x110c01484cb14ad 0x353a265c9dd0e7a 0x354c193459f88a2)) (q (w 0x14922dfcbe71016 0x18ae10f85e79316 0x168c50b862d04d1 0x146c77b42698cfe) (w 0x18f631e86aa8c5b 0x193617f84dd0045 0x1552361c025125d 0x2bd44aa46cd89ba))) (q (q (w 0xa0423b86588edb 0x1ee43dd86f10e76 0x6ec31485f51952 0xf2c025801b0416) (w 0x1ccc7aa8231111e 0x296436f87a30cee 0x154408984070d42 0x12ac84187e48097)) (q (w 0xfcc4cd883f108a 0x138c58c84e909ae 0xf1a140c83909d6 0xe945f589a1202a) (w 0x197c3e187a3108e 0x1f9407386df0cba 0x129c41e86eb0b1e 0x2c6420084e909ae))))) (q (q (q (q (w 0xe96275884509c6 0x170c15082050b29 0x1fcc3da869b0d8a 0x39c36f848b0fc6) (w 0x1b9429b82e90f96 0x2c5442385e10cba 0x20dc416861308a6 0x20fc2a888450802)) (q (w 0xba41d2884285d3 0x13a426b883f0aa2 0x20e44d68b1909d6 0x26b44e8884109c6) (w 0xba658c883909c6 0x210a1d2c1990bf1 0xfcc4cd83a50502 0x13ac41c89ad05d2))) (q (q (w 0x362140c4e31632 0x1f9c38942e989d6 0x1abc417853705ca 0x13a426b8b3506be) (w 0x108427588451632 0xba44238ebd0502 0x184433e42819ea6 0x1b142c688430bc2)) (q (w 0x135c32e869b0c76 0x1f8c275884509c6 0x3af442080e70fe6 0xa061408835067e) (w 0xa0614082e9108d 0xa043758c1b1085 0xa0634284eb108a 0x1e3a1d2c61500cd)))) (q (q (q (w 0x28642a8865504ee 0x210441f867b0aca 0xf1e42288470dca 0x1b941e387130ac9) (w 0xa0426b8845108e 0x197427582e91d7a 0x13ac42282e9108e 0xba632e88448503)) (q (w 0x20321e3c47d09bd 0x11bc1bd83f384a2 0x14442a385430282 0x1ffa1bdc2810d8e) (w 0xd44415814f0bce 0x39c3aa87f306f6 0x2caa1bdc2811062 0x1b9428886c706a2))) (q (q (w 0x25c43894407908e 0x5040a7882b1726 0x1d743f984070a8e 0x1854140867701ce) (w 0x211437282e906f6 0xf1c77b42e9908e 0xba4340828117be 0xba434082811352)) (q (w 0x1ec43408d0686f7 0xa04174837b08ba 0x2cd466b87f085d3 0x6fc14082e90a86) (w 0x16cc140862d037f 0x172441741bf837e 0xba641980fb13be 0x9417481d11bb1)))))) (q (q (q (q (q (w 0x129c7868a6305ca 0x210c4ac880d04be 0x20cc07d89df037e 0x1c4c340872883a3) (w 0x9436e80ab0efa 0x50441c844f05d3 0x176414081391392 0x2dc406825f1bc2)) (q (w 0x74415c81bf1086 0x22c6ae85e883a3 0x129c34481031e4a 0x35743a8883e86f7) (w 0x94c012800b0116 0x1940df88431062 0x23409f837b1066 0xf1e14081d10bb2))) (q (q (w 0x1a040c58a810951 0x20bc6748103107e 0x1941bd8833078e 0x23409c813f0282) (w 0x20c40df88430502 0x20ba1e3c5d903a2 0x20340aa8bf31bb2 0x3ec66f43c7878e)) (q (w 0x3c09d813900aa 0x94c1744407878e 0xba641c844f0282 0x1a2451a877f0e51) (w 0x1fc41c844f05d2 0x94c0128065026a 0x19c442342e98282 0xcdc1a886b51cea)))) (q (q (q (w 0x94055881305ca 0x1a0441987f9108a 0x3c14087f9108a 0x6fc42182531066) (w 0x3d3c42340ab9056 0x114e0df88430ff6 0x2c1c41f818b111d 0x7e442084531072)) (q (w 0x20cc05581d300b2 0x5040a782e912b6 0xf1c5bd880d080e 0xa040e8883104a6) (w 0x2ae01281bf1086 0x2034415825f0f99 0x6fc42180b71b3e 0x7460558835004a))) (q (q (w 0xaf441581a91019 0x202412988470622 0x210c14081d11062 0x28fc0558835037e) (w 0x42f428e8cd083a3 0x1b7c0d489a71056 0x20c45788025101a 0x744032807100fa)) (q (w 0x7460558835037e 0x33a451b80ad105d 0x20b43a8883f0cee 0xba6012883d106e) (w 0x19d41e3c1550115 0x134c26880310272 0xba44198f0d0206 0x2ac41a8281094e))))) (q (q (q (q (w 0x88403281d10bb2 0x53c0d4882a8503 0x19c05b8139101a 0x176405588350502) (w 0x97c09f80ab83a2 0x7442ec81bf1086 0x4dc12980aa8503 0x20344ac81551062)) (q (w 0x17640df88430502 0x97c40640ab83a2 0x943898096837f 0xcfc64c860683a3) (w 0x1a0428d85b08503 0x2d8c28142e9882e 0x378a203c5f719c6 0x411419144178d0e))) (q (q (w 0xa143a387031bde 0x37bc111832288a7 0xdc41b98477850a 0xa1462683d88917) (w 0x210c06e88b28953 0x359c1568eca8957 0x3a1471644e98662 0xc9c14c87fe8a07)) (q (w 0xc9c28d874e8b2b 0x16ce3408b8e8b63 0x10fa2f4ca430591 0x400a21fc61308ba) (w 0x146c5bb45f59432 0x18b62378e4c8bf3 0x272231dc089174d 0x3c19a865f9baa)))) (q (q (q (w 0x21c0ba46758016 0x3e1410b8abd0102 0x18ec3108d8b0666 0x172466d40818cea) (w 0x1d9a043c3330016 0x18ee04080871d5e 0x144436886c91221 0x10b41ce88f11a1e)) (q (w 0x8747c2841300ca 0x110c22c83e70bc2 0x39c3be87f30c76 0x20448188e50dba) (w 0x21c3b3828f151e 0x2060128333066e 0x21e30d8d8b0dd1 0x367c10b855306d5))) (q (q (w 0x277c30a82d1047e 0xccc6f086e900fa 0xcd404080871b16 0xccc1ae8f848103) (w 0x179440940879b16 0x5e46d48dcb0492 0xccc19b83350102 0x3c72073c02503ea)) (q (w 0x3e1410b82411e6e 0x7d46c583330c36 0x3a647c240e781ce 0x7d46c5861b0826) (w 0x3e1407387348887 0x21e0fa8d8b010e 0x20c6ea8bbf1025 0x110c1998337066a)))))))) (q (q (q (q (q (q (q (w 0x21c0408da90492 0x110c03e802503ea 0x25c19b8a268103 0x3ce407882e5177e) (w 0x9403e80830ece 0x39e7578330810f 0x2efc04b8b850e25 0x22407383370cd6)) (q (w 0x1f404187670102 0x313a043c025010e 0x1e9c414409794de 0xaa073c25f07ca) (w 0x94138402b89fe 0x616012818484e3 0x82c2f8444384a6 0x154e0f783328417))) (q (q (w 0x6e414282e70405 0x7ae13181ea8373 0x17961d8806b1939 0xdf231dc76b11c5) (w 0x941bb437d804a 0x19ae012869e86ef 0x1a7233ac0250d35 0x943184677804a)) (q (w 0x18be012862e8c63 0x1b1a33ec0250d89 0x941bc469b804a 0x18ce012863286f3) (w 0x155a2a0c0250a81 0x942b24557804a 0x19ee012867a8acb 0x1b7a34ec0250d41)))) (q (q (q (w 0x9437c469f804a 0x1abe012874a8d43 0x1f2a362c0250f79 0x9459b46c7804a) (w 0x1b7601288048d93 0xc5a36fc025111d 0x9444d4317804a 0x14e601285388dcb)) (q (w 0x3d7a374c0250edd 0x9435146eb804a 0x1be601287c68d47 0x1c02394c0251259) (w 0x940ae4701804a 0xc56012831482bb 0x28da39dc0251469 0x94425474b804a))) (q (q (w 0x1d4601287988e9f 0x8aa11ec0250479 0x94089422b804a 0x1a3e012868e8227) (w 0x10c21ecc02507b1 0x9459d4431804a 0x1dbe012878a8ed7 0x1c62139c02504e5)) (q (w 0x941354719804a 0x1dce01287ce84d7 0xf6a17dc02505f5 0x941e743db804a) (w 0x1dfe01287e0879f 0x2042247c025091d 0x940254783804a 0xa0601282808097))))) (q (q (q (q (w 0x2312012c0250951 0xcf405144a992a2 0x1e3e37f867a8f17 0x1e663b380870939) (w 0x1e7615c8eb119bd 0xbbc04086811e39 0xcdc6ec81410146 0x11d2040c79d0666)) (q (w 0xbb448488410d02 0x115404080a305de 0xccc6c58335066e 0x1e746ec81410572) (w 0x14dc011890a8103 0x401a10fc4d7043e 0x87c26783bf10ce 0x1dcc17783e5120e))) (q (q (w 0x1b8c34086850f32 0xae46ef86cb0eaa 0x1e46ec81411392 0x3cc09f82350476) (w 0x2040fa879d0656 0x28c1778086843f 0xcc419b86e30d02 0x37640a0821f0657)) (q (w 0x1e74079813f0476 0x30c195421f8102 0x504040823b043e 0x1e74079813f1bb2) (w 0x87e1778d6e8103 0x3a9a195c2ed0145 0x35e371823b01ae 0x2042dc8a250f39)))) (q (q (q (w 0x21aa040c79d0906 0x377c06b43bf9d66 0x35e00f80f3027e 0xb9411c82190659) (w 0x1c5c3448291068a 0x376409f814101ae 0x377c04083bf01e6 0x2043858de08103)) (q (w 0x35e3c782c88103 0x2403e81f703fd 0x277c0b341f78c36 0x1c4c0e141ff9bbe) (w 0xd161428540865b 0xefe34f85512025 0x230223ac7331129 0xf62385c8c30d8a))) (q (q (w 0x1c0c13f8bd90546 0x14cc317427f912a 0x5ec18242a38c62 0x23047ac88a4860b) (w 0x1f6c24645339186 0x22cc17683448e2f 0xa1438c478f9086 0x1a3e34780668e33)) (q (w 0xa6445b83510fd9 0x213c28884eb116a 0x14dc27687128533 0x22da3ccc8b509ae) (w 0x51438987990046 0x213c26b84ed0156 0xa6627588b50532 0x193420e8b9f1065)))))) (q (q (q (q (q (w 0xa6400888b51956 0x35cc37647998a36 0x174c19b88151816 0x107445486d902aa) (w 0x1e6459284ff21b6 0x124c4a1896b0282 0x1d5428d850d09ae 0x441e1878d0d96)) (q (w 0x4425a850b0532 0x1e622e9c2990a36 0x2e7c419884f028a 0x1e6628d8cab083a) (w 0xcdc40a80930dd9 0x5040aa8425085a 0x10744dc88a90db2 0x1e6459284f521b6))) (q (q (w 0x1e342e984b708e6 0x1b2c1e187550efa 0x14341f3801109ae 0x8c2049c2990a36) (w 0x60403381df00da 0x12e474d87250c3e 0xe5c1cf83990b02 0x1554457878d0e66)) (q (w 0x1a9435483c3112a 0x1b4c45885590456 0x100420e85231152 0x24c3cc8b2521b6) (w 0x21a4456851b0a1a 0x24e14c801109ae 0x2c9428c8c4d0971 0x4426b83c30f1a)))) (q (q (q (w 0x64481743998532 0x1c743d488af10f2 0x1bd43888463142e 0x94412b82f51166) (w 0x2e4c124825f04b6 0x25140a28815099a 0x21a445685191706 0x2c143658755109e)) (q (w 0x20cc06d868d0cf6 0xe6459284f509fe 0xa640088093116e 0x151426d88b281b7) (w 0x28a433e85110a26 0x13dc0a9835105ee 0x213c45388690e26 0x1f8c33a81bd0fe6))) (q (q (w 0xa640088d7d0d96 0x22dc06d88b50a6e 0x1c4a049c4d70126 0x2f424240db82a6) (w 0x104420d8509025a 0x2e7c27b8525112e 0x24c0a784ed09fa 0xe5420d80ce817b)) (q (w 0x38dc04f821a825b 0x4b41c984e3093e 0xffc2a48d9f0272 0x2f404fc14f0a3a) (w 0x1b2c3aa40938126 0x20ca0dec377017b 0x51c40a81450f42 0x24c5e0421b909e))))) (q (q (q (q (w 0xa6428e821a8533 0xe663bd869e8533 0x86c0a681491029 0x86e04982991066) (w 0x424214cc65b0cd5 0x70a1cfc093029e 0x18441f1440185ca 0x1046083832287c7)) (q (w 0x3bda20dc06b0e35 0x146c51986a90cde 0x136c5a8864a89b7 0x1b6451982170cde) (w 0x16c226dc6030a36 0x65c05184f78282 0x2a0c2db88fe89fb 0x13f414283230dba))) (q (q (w 0x19c44a87470e06 0xae45478e93217e 0x136c7c6835d066e 0xbbc23b83768a13) (w 0x1d1c3ae80671506 0x144e14287030646 0x3e3419b821708a5 0x41a28cc89509b6)) (q (w 0x144c28c810785de 0x225435187030646 0x136c7c6835d066e 0xcdc15c84fd050a) (w 0xd7626d8f8d06ba 0x191410982a90bad 0xd7428486110c06 0xaa626d8f8d042e)))) (q (q (q (w 0x521aec7e910c1 0x12cc24644db828e 0x1c5437d87db0f5a 0x41aa259c2e705d6) (w 0x7a432b44fd849a 0xb0a0bcc1790c2a 0x293a0c9c2c50326 0x51c43042c58312)) (q (w 0x19743504509904e 0x146650c867a8a27 0x400a25dc0d50975 0x68c12345238676) (w 0xbfc38045818106 0x2fdc15884048b6f 0x174e1328263055e 0x3dca1c6c38d0779))) (q (q (w 0x19a0cec19d05c2 0x8e424e43bd9d46 0xd647cb45d78666 0x68c6f081670bae) (w 0x27b21accf690336 0x16047398d710186 0x3da46f0861f03ea 0x192e0418e768c07)) (q (w 0x1d74335c2ef06f1 0xcc40a08337112a 0x288c04b80c31daa 0x3da46f08089010e) (w 0x3da43fc801e8ceb 0x187c1ac82450492 0x19fc00f86030cea 0x3a043b346a19ed2))))))) (q (q (q (q (q (q (w 0x28fc350832d1b2e 0x19d412282491bc2 0xd6433f801f0c06 0x3c4a1acc61f1ed2) (w 0xedc2c286410396 0xd641de41cb942a 0x1fdc364435980ce 0x249c514884709ba)) (q (w 0x1d543ab8759138e 0x3544e9851106f2 0x4fc38983370282 0x2246cb849d1306) (w 0x68c0e543b7803e 0xedc1dc81cb881e 0x378433f861f0ab2 0x8cc85243b78d0e))) (q (q (w 0x17cc2c082cf0af6 0x1a1c044861f03ea 0xb3e19b81d08467 0x187c6f48f3b1b2e) (w 0x19fc09d8141027e 0x72c04486871bc2 0x187c33f82330ab2 0x8ce1ba83c28397)) (q (w 0x288a0e5c1cb1831 0x25c147837588aa 0x9040fa8f690662 0x1f41ac81cb0c3e) (w 0xa3c11a8332851f 0x72c3ba8e86851f 0x142a1dcc61f0106 0x115405f81390252)))) (q (q (q (w 0x362c19a8cdf06d6 0xa3c1ac83b90d0e 0x4a617781bc817f 0x16c631862b02b1) (w 0x50409c89d70172 0xbbc09480e70146 0x19fc00f80870c96 0x8d42ac8f691d0e)) (q (w 0xa3c19b80bf03ea 0x20c1ac81cb0c3e 0xcca043c07900fa 0x8e47cb8d890472) (w 0x288a043c0870336 0x1cf409f80b99922 0x2fe30f8245140a 0x2fc1248a3f0805))) (q (q (w 0x59a05fc1cb066e 0x17cc67285d70b02 0x59a073c61f03ea 0x2752094c1a30bae) (w 0x4a609489df02ae 0x7c0abc72d0a81 0x187c2aa83970b16 0x5640ab8f0e82b3)) (q (w 0x156481d80110e26 0x4a409f80d501ce 0x2fe1ac8087017e 0x72c74381630b15) (w 0x39e2ac867f0c3e 0x54408882af04e9 0x28144ea8e37061a 0x109c68341118c3e))))) (q (q (q (q (w 0x2e2094c67f061e 0x294073813f0222 0x72c30f8559081a 0x104c6c58f968173) (w 0x2fc05c81f50be6 0x19c7b4808706b2 0x2fe04080668173 0x9c2073c5e3077d)) (q (w 0x1474285411185ca 0x566833831882af 0x25620b1c3370379 0xf24462419b81aa) (w 0x72e5a485428347 0x291a11ccaf10dd9 0x72a13accdf0b3a 0x299a147c47d135a))) (q (q (w 0x29cc3c9879f0da6 0x38dc4b0802d056a 0x151c5e0814f01fe 0x124c24b845d08be) (w 0x22431089ad092a 0x2d3215ac0c114c2 0xcb2187c9ad0926 0x3fc2648ded167e)) (q (w 0x9d21dcc5590182 0x258406083b90012 0xc3c0a08153026a 0x228c24b845d08ae) (w 0xad403389ad0926 0xc3e09a896084eb 0xc3c61187810edd 0x117422f8141029e)))) (q (q (q (w 0x26b424a849708a2 0x12542a38275056a 0xbe213ac9ad0926 0x30407f815312ea) (w 0x152c09a828e856b 0xa3e13a84c3098e 0x2140178b650395 0x9d4060828f056a)) (q (w 0x3047158542805f 0x3045b2802f01f6 0x3c52042c02f01f6 0xf0c3c684b91c7a) (w 0x3ec71841cb88e6 0x1a0c20086b484eb 0x151c0a084970396 0x19c45184950926))) (q (q (w 0x38f46f441cb935a 0x4d413a81cb0c42 0x26b424984950a8e 0x3ac07b80fb010a) (w 0xbe06080d5005e 0xb9417f86b305b5 0x4d60a589d4810b 0x370a0e5c18b0d89)) (q (w 0x9d636f88950bca 0xe4c1c785250a89 0x1bc41a08342851f 0xa1409181210dba) (w 0x48e0c181890e32 0x363a15ac0dd0855 0x19ec50c8383070a 0x19c0ee811285b7)))))) (q (q (q (q (q (w 0xbe645c83850702 0xc3e604802f07a5 0x1df40e98ef30859 0xe041bf83c30226) (w 0x235a1a0c611070a 0x2442f087f91816 0x10b421282d5088a 0xf0c34e877d158e)) (q (w 0x20642dc838106fe 0x2461a0824904ce 0x1fe416381411889 0x178460588d705de) (w 0x1941128229088a 0x2b1c216842505aa 0x1a74089877d0e8e 0xe041bf83c3112a))) (q (q (w 0x24403385b9070a 0x1af41db40919196 0x89633f88d7119a 0x89446c82a906b1) (w 0x16e430886e31ea6 0xed2112c2210122 0x8a6308868507c6 0x37426b9031106d)) (q (w 0x8a44668933096e 0x1e3456382d50bc2 0x156411283c30d3a 0x16e415c838306fe) (w 0x40b41f742258122 0xa1432c87d70f1a 0xbe445c8383070a 0x368a114c091044a)))) (q (q (q (w 0x8a446683b308ba 0x246048822505f2 0xcfc30381b91a21 0x92419b847a844b) (w 0x8a6177837d0cd6 0x14641c183851545 0x20dc0a985be8683 0x1f8c14c434389ba)) (q (w 0x12dc28d87851542 0xe0c1bf82ef0686 0x335c4668be711ae 0x8da14cc09111a6) (w 0x144c41b823782a6 0x235c466829911b2 0x234c1c18be719ae 0x402c42940918122))) (q (q (w 0x70c0de8147066e 0x192412482671032 0x22e40fa84590c7a 0x2a3c30782b90682) (w 0xd0445c42998122 0x232c1cc84248683 0x11646f1863f0996 0x2a3c307838106fe)) (q (w 0xae414c8341088a 0x1e8c34f42998122 0x224c0c5856f0687 0x23441c2837f0532) (w 0x25bc49942998122 0x15bc2b482bf0b1a 0x235c41b867b160a 0xe141bf82ef05da))))) (q (q (q (q (w 0xd4c172809111a2 0x32c458a42998532 0x109436085c0857f 0x2c143bd87b50ad2) (w 0xe041bf867b0d3e 0x234c04888d1070a 0x190a1a9c6150532 0x2c142b4858d08ba)) (q (w 0x17042f0837f0cf6 0x234c1c2869f0f6a 0xe0404888d10532 0xd4e1a988cb0c2a) (w 0x234c1a981cb1125 0xdfc04888d10532 0xe141bf8a8c8123 0x1c5417581bc8397))) (q (q (w 0x34ec36a87db066e 0xe2443888cf0d1a 0x9ec363865b04a6 0x235433d8a190cb2) (w 0x23641c183850122 0xbbc7d781bc8533 0x9dc2f0829911ae 0x75c32c85c11732)) (q (w 0x44c50c87b503a6 0xe141c0867b0d3e 0x24446a82530706 0x286439686588533) (w 0x58c1c183850cf6 0x235412988d705de 0x2f9c46841638122 0x58c33d8b050396)))) (q (q (q (w 0x58e449829911a6 0x20da0e5c2050e45 0x58c1a04105820a 0xa661cd8aac82c7) (w 0x234c16a856b0225 0xb04499868118aa 0x196446b859304f6 0x1ed45f585690ade)) (q (w 0x1a7c3c48b051432 0xe041bf831b0cf6 0xe0c00188cf070a 0x24446a81630442) (w 0x24ca001c8d10682 0xb520cdc1630336 0x60403286270be6 0x15a42b7842d084a))) (q (q (w 0x1a7c582877b0f6a 0xe141c0837f0cf6 0x24446a88d102c6 0xe1a080031196) (w 0x24ca16ac5190cb1 0xf0c3c68163205a 0xc6c1d98c7a8637 0x167c58c43418006)) (q (w 0x58c044834086a7 0x250427284e08683 0xc3c1d983410ab2 0x187c048831b0d0a) (w 0x66a18dc1630006 0x109422788191ea6 0xe041bf831b1196 0x58c001809111aa))))))))) (q (q (q (q (q (q (q (q (w 0xe1e1878d0efa 0xe4428d8ce31ded 0x58e28f8c968123 0xb520cdc1410145) (w 0x235216ac383070a 0xc45383c918ca 0xe0c1bf82328637 0xd661cc842c8683)) (q (w 0x23321c0c38106fe 0x4f406a80fb0682 0x194035881902aa 0xe0600188a70702) (w 0x42446b87b3106d 0x196c25b831b0d2a 0xd041e186c70f1a 0x229c1c1838506fe))) (q (q (w 0xa7c2bc41098006 0x1b1c0e183c90d86 0x235c41b82ff05aa 0xc3c26b84eb09da) (w 0xe044658109119a 0xe1c1c18871070a 0x60456a41098ac6 0x3ec12982e3027a)) (q (w 0xc453859511aa 0x1114221431b8282 0x1ac42a588d50b1a 0xb6c46b84eb17ee) (w 0x196c399831b11b2 0xb54363889504ee 0x229c3438383070a 0xc6e08481410006)))) (q (q (q (w 0x3f1446a83370221 0x85463280d509d2 0x225417c83410eba 0xb6c46c83a111a6) (w 0xc45386870d1a 0x446449831b119a 0x196c25b87b30209 0xf0c36383410f1a)) (q (w 0xe141bf811111ae 0x42400188a70706 0x416449831b119a 0x2c142b780fb12a5) (w 0xdfc16a867b04ee 0x1a2408288d1070a 0x235a084c003114e 0x135c348858d0d62))) (q (q (w 0x196c58284b7122e 0xf0c363867b0f1a 0x23441c1838506fe 0x44608488cd020a) (w 0x2c1425b8691122d 0xf0c363867b0f1a 0x2334088868311ae 0xdfc08288d10212)) (q (w 0xc4538383070a 0xcec0cd8594820b 0x1cdc38888cd0516 0x1a4446a871f096e) (w 0x2fac0db81910d26 0x2c1446c856f122e 0x19ec16d878d053e 0xdfc1e182d50d8e))))) (q (q (q (q (w 0x443888cf070a 0x8840018383000a 0x646b88d1020a 0xc4538f690209) (w 0x24ca000c001000b 0xb8c35880d509d6 0x15bc48b81810b1a 0x1e3413b865b160a)) (q (w 0xf0c16a86c70cf6 0xe141bf800511a2 0x229c00086830706 0x1d409f40018006) (w 0x362c052400381f2 0x186c0fa84131d32 0x4163408b0c800b 0x2c6f680f50151))) (q (q (w 0x2c84e8ec08153 0x1d3a07ac0f1001e 0x169c4624109828a 0x44648788b3121a) (w 0x1d5430585830145 0x2a2c1e4419b8d96 0x35d41ca41b791c6 0x73e24381cf0132)) (q (w 0x1bcc2c78125097e 0x1fe445688af0df6 0x57c0da8fe1040a 0x269c507822f045a) (w 0x94c0cd82a10d3e 0x41e48713036e 0x112c0e7875e824b 0xbf43798171088e)))) (q (q (q (w 0x177c45a88af041a 0x1a7c5078869115a 0x438982a104a6 0x19946cf818c836b) (w 0x227c38985bb1222 0x1940358771036a 0x1b2c3aa83c9024a 0x1bc2092c1b70336)) (q (w 0x1b6000806f00da 0x74c18e8baf1189 0xa746c0806d0462 0xb1c16187f90162) (w 0x22cc236890d0b06 0x6dc09288f91106 0x1a7c4d3867b0dfe 0xc246bb406f8336))) (q (q (w 0x1edc56241258d06 0x59465f887a831b 0x99478341b582be 0x73e0a984aa836f) (w 0x8b2132c35b0aa5 0xa2e033863b15e2 0x291a14ec4a90145 0x2adc25442d580ba)) (q (w 0x2c0a9811485b7 0x3c6ea80bb175a 0xa4c153817b0016 0x3c6ea85c685f3) (w 0x1abc42f431b8016 0x209408a814b15ea 0x19c36587550636 0xa4c0bd82a705f2)))))) (q (q (q (q (q (w 0x3c6ea80bb0cce 0x1e3a05dc8c50016 0x2ec47788c50956 0x219412a890c8177) (w 0x14744f6885f121e 0x231430d850b0a22 0x2ec061800f1446 0x27ac0aa8ec2822b)) (q (w 0x3c00580bb022a 0x375470f86048177 0x456061800b001e 0xe5c21680651b91) (w 0x143c1f38b19099e 0xf0c3be88e31622 0x2c0078dd50176 0x272403340bb8186))) (q (q (w 0xb6c19f890e8527 0xa4c48388c50dba 0x2c0078dd504ee 0x2ee06180bb15da) (w 0xa9e005800f0cbd 0x8b411782e70589 0x209457a87010a72 0x23e409f806500f6)) (q (w 0x1a7c4d386cb0eaa 0xa9c0338bbf0002 0x37540568aed120e 0xa44459800b001e) (w 0x1a3a153c0c30176 0xbbc365806f0eaa 0x387c51188b3177e 0x2c44082890d001e)))) (q (q (q (w 0xa440058dd50a16 0x2ec061800f054e 0x87c5f3890c858b 0x243c459851110be) (w 0x99404342db951e 0x148528a8f05b6 0x4e2002cbbf0442 0x8e405182ed2162)) (q (w 0x1d544598333066e 0xa4428580050d96 0xa9c1628bbf1446 0x3c6ea80c30176) (w 0x55409c40058016 0x1a7c4d3828b0473 0x375400281d303ea 0x3c1538a230016))) (q (q (w 0x30c4f680bb0186 0x143c2bf88ee800b 0x174447184d71562 0xcd43718c5504fa) (w 0xf0c3c689010662 0x18ea05dc00517ce 0x574032896116f2 0x240405d86831166)) (q (w 0x74c6b88be700ce 0x12f205dc005066a 0xa6a132c6c50582 0x30432c82651392) (w 0x2ac428788ef08e6 0x44c3c68a5907ce 0x24042a883c30d3a 0xb5452388b314ca))))) (q (q (q (q (w 0x74c00780bb120e 0x2e205dc005066a 0x14110833503d2 0x10ec1d58b3484cb) (w 0x143c2868481135a 0xa9c523427d8c3a 0x3c13e83f904ca 0x9f64d68b8684cb)) (q (w 0x1c0c72e428b8756 0x243c3ec85db068e 0x268432c885f083a 0xa2c2a78d19072a) (w 0x11cc462800f215a 0xa2e30e85050902 0x149c2e286bf121d 0x48c704885f009e))) (q (q (w 0x196410481830312 0x1ed452c89550e7e 0x1a741ec827f134e 0x3eac38c86dd0d3e) (w 0x375c032828b120e 0x220c05684730a0a 0x2314142861d11f2 0x217a027c00100ce)) (q (w 0x231439f81230a3a 0x23e444188b304ca 0x1564054890700ce 0x194576869f134e) (w 0xa4416a40a98002 0x60439f88c504cb 0x19421b80a914be 0x143c033861d001e)))) (q (q (q (w 0x1a7c4d38559120e 0x3c13240a995da 0x694327869a84cb 0x147c290890f0f02) (w 0x390a13fc8c50a22 0xe541f88cd315e2 0x1fcc4d3899304fe 0x1b2c34f869d0226)) (q (w 0x2c4403380a91f56 0x241c28783e70a16 0x187457682650ab2 0x2924033427f8d0e) (w 0x24042a881131f56 0x29ca148caed120e 0x18742cc81a1086e 0x3c132829104fe))) (q (q (w 0x2bb42ac850f07ce 0x1494708890e84ff 0x26b422042919a7e 0x2a414883910756) (w 0x2a630e88c50a16 0x178435f86db121d 0x143432d83e70b8a 0x2a4239804f07b2)) (q (w 0x1b7434f83370f6a 0x231414289071f56 0xa2c576404f80ce 0x2314142804f18d6) (w 0x2a606089c8809f 0x30c19883370ede 0x30403d813e8517 0xa445df828a8523))))))) (q (q (q (q (q (q (w 0x1c6c480428b8182 0xa2c0548067009e 0xb060328e24809f 0xb16483847512a9) (w 0x15f413e42d580ce 0x2a3c459868705c6 0x2bd416a90ad009e 0x30c24080c1001e)) (q (w 0xa2c46280a900ce 0x9fc027c2910582 0x13c55b84b08153 0x48c2f4873e84fb) (w 0x22cc142827d10be 0x19ec4d386ff0152 0x220c0338fab0d3e 0x13c576890711f2))) (q (q (w 0x35a054c001118a 0x22406a8a730302 0x13c576800f1392 0x231414280a90c42) (w 0x2a413f88b28153 0x5044c140a9809e 0x2ec2c140d78146 0xcc419b86cf01ae)) (q (w 0x13c57682650a16 0x291a05dc2a70152 0x2ec054800f000a 0xcc2027c04f15da) (w 0x428c06940a9800a 0xacc251812b0116 0x3c00580c5027e 0xcac42140bb8a16)))) (q (q (q (w 0x2ec83c80e51166 0x2a419b800f066a 0x217a05dc221009e 0x275c421814502ae) (w 0x19a05dc0bb0282 0x13c00780bb1b4a 0xa6c0e782328177 0x22c110805d010e)) (q (w 0x23bc239800f0016 0x30409c804f0906 0xcd410980bb1c4a 0x30409c81550152) (w 0x241a002c0050176 0x3d414e405d8aa2 0x18147e1803f05ca 0x3c4002804f022a))) (q (q (w 0xf1a043c9eb0282 0x4fc027800f0016 0x143a054c9eb01e2 0x1cbc34183e717de) (w 0xbfc1248d21121a 0x217c14e86af05ca 0x23143658755009e 0x210c00283c30efa)) (q (w 0x1944f58141170a 0x209404388ef027e 0x53c07880a912b2 0x53c6ec404f93d6) (w 0x12ac08488ef10be 0x13c459878f05da 0x1b2c3aa8b851086 0x1d3a002c005118a))))) (q (q (q (q (w 0xbb4084404f8e0a 0x2a60c582b4810f 0x152c2a3852b1359 0x3d0429685488177) (w 0x34e0008a4e818b 0x1bda06bc00109b1 0x43b440f58002 0x48e00086f0822b)) (q (w 0x3772095c0011c01 0x452541578002 0x84e00086f8839f 0xf3a119c0010e95) (w 0x424742658002 0x6000804a84fb 0x1012025c67f0a51 0x19fc2e9427f8cfe))) (q (q (w 0xa46340875a8517 0x4162134c61104d1 0x3f64180407380e6 0xace74a8734854f) (w 0x7aa0d3c1a7035d 0x1b8467b41af88b6 0xad63438cf883d7 0xfec839802f0a1d)) (q (w 0xde412f87708583 0x22543ae82d58806 0x230c2d3890885b7 0x8b217cc90b1162) (w 0x3d5218dc25100d6 0x194429e43418686 0x37413585410786 0x604362426b85e6)))) (q (q (q (w 0x1de03b83ec85e7 0x2921a1c6071051 0xd1e12282970392 0x3a441a389590f3d) (w 0x91400585f30012 0xd6e0cf861b0106 0x2f0c1f083d50065 0xf7c321437f8a96)) (q (w 0x150c28685cf162a 0xcc11b80448703 0x91c1c084690776 0x1a0c15a807702f6) (w 0xd1c80d8cf70d12 0x2c30d80091d22 0xd6c0cf80830be6 0xb64155803a8067))) (q (q (w 0xee0cf8303173e 0xec1bf81410805 0x403c59a851d0f02 0x1a245c185f90066) (w 0xd1c1ad8cf70d06 0x242f98e910016 0x186c04182450492 0xbfc4884033833e)) (q (w 0x3dc019403b908e 0x1de1f58d5a8067 0x136191804d0649 0xc8a0cfc1230de9) (w 0x1bfc3818a7906de 0xaae142867b112a 0xd62000c001077d 0x33fc5fb42b5873a)))))) (q (q (q (q (q (w 0x47c06443038832 0x33fc15740c98b46 0xac4181411f8832 0x12446f2411f823e) (w 0x279c4b3866a8563 0x7540ed81ce868f 0x225438183250dca 0x20a40a18862839f)) (q (w 0x21840a18826864b 0x218c065885e8287 0x50407c81388197 0xd6e539806686b3) (w 0x91412381c91dd5 0x147404f85468393 0xc943f68142848f 0x90c4ce8ee305d2))) (q (q (w 0x2d5c2a585110a2e 0x50e05581410a8e 0x138c598894500b5 0x3ec12389ed0286) (w 0x1e040a0813901da 0x4e407680fb048e 0x4e20a1c14113da 0xd643b281450bb2)) (q (w 0x16a121c1411bb2 0x504121897b16aa 0xffc09688968487 0x11f4121897b0a3a) (w 0x15920a1c1410286 0x191c57a42438cb6 0x52440b42478492 0x41b40bb831285d3)))) (q (q (q (w 0x45c23f8119007a 0x11ac77186fd0932 0x504148835908be 0x13b42a580ed09da) (w 0xe4488403d8282 0x45e00287628073 0x466351836f0689 0x19a148c6891971)) (q (w 0x1bec08a423f847e 0x99e1338066822b 0x5d40a4897d0f89 0x54045817702e6) (w 0x5040a18dd90102 0x784194408186b2 0x16a040c081007a 0x2dec09c80ed1e7e))) (q (q (w 0x1762040c1410102 0x27346a08d290c12 0xd640a08dd90102 0x1d9401e84da81db) (w 0x2044e680ed0652 0xf60a08dd906b2 0x1fd40ea82bb0645 0xdbc119806d0dea)) (q (w 0x1ccc1b982eb05ce 0x224017813c8103 0x6400d86c481db 0x6e0f480668033) (w 0x19a0a1c2e50145 0xcfc19541739d32 0x8ce19f8d6883d3 0x6e215dc33b1421))))) (q (q (q (q (w 0xb5c7b541b986da 0xc4e29186ec85af 0x8920bcc26302f1 0x1a744c986cb0eaa) (w 0x3792131c809044b 0x19b40c941c98392 0x8c42e5822e864b 0x68415881c88653)) (q (w 0x42617f81088393 0x14d433c817b04d9 0x17dc7c6847b1df6 0x1bb42178f8484db) (w 0x9b419b836106c6 0x65c29b88c884db 0x3c7403342b1918e 0xc3c1d98352868b))) (q (q (w 0x72630f81c8861f 0xd4e2ae855f0c5d 0x213a1acc1dd1421 0x3d439343618f16) (w 0x23ec2dc822486c7 0xb5e16b806686ff 0xcec19c825d0649 0x28c04c87128703)) (q (w 0x213c459833d05b6 0x26746a14099873e 0xe043354383966a 0xe1630f80668703) (w 0x220a0ecc1d90645 0x239a1c3c15f212a 0x308484743899012 0x38e28d85b101c6)))) (q (q (q (w 0xdbc223824f04f9 0x94c3d384670bc6 0x231c46188c51192 0x1b2c3e188bf1176) (w 0x23143d388c88733 0xe21cdc8c71186 0x19a01cc58305de 0x2f411443ab8ce6)) (q (w 0x9632d80248767 0x23fc47a887b06b1 0xbbc44f838086b3 0x21ec45782850ff2) (w 0x1b2c3aa890111ea 0x1a1c0c67b0dfe 0xb644db8181197e 0x193c105867c85b3))) (q (q (w 0x40e4089420b8406 0x1f7c246831d0b86 0xce419d86fb0f7e 0xd021dac67b1432) (w 0x70c1da81bb0366 0x20fa0ddc5510146 0x5321a0c85b0216 0x96c361882909ae)) (q (w 0x162428543b78b2e 0x8aa1dcc80b0a36 0x15a40c88699003a 0xef62a8839d0d8a) (w 0x21642a881dd209d 0xefe42e885b1092 0x3bb4319820d07a1 0x163c17b82fd06da)))))))) (q (q (q (q (q (q (q (w 0x20f4416883f078f 0x1aea1e7c2ff1086 0xf4e42d83d1886a 0x12a44248859078d) (w 0xf3c1e983d107c3 0x56c02f43cf8b72 0x2c6c169836480bf 0x2442fc860f0982)) (q (w 0x29b40c082de85a7 0x13441cb84731406 0x1c07786890522 0x17b42f7817101ae) (w 0xb940cb877905fa 0x286433b86611afe 0x135c3aa87e3160a 0x1f94365867b0b1e))) (q (q (w 0x22fc43688c1118a 0xf1c1e440d78cba 0x16ec41040ef9142 0xf5c58a4291907e) (w 0x8a16fc5f712d2 0x135c3a6402389ae 0x184c2da843e86cb 0x211a1e3c45d183a)) (q (w 0x16ec46443d38216 0xe521f1c817106a 0x9741be43eb8cde 0x1a0c78e437d85d6) (w 0x33fc7cc84d087db 0x19a181c4190606 0x84423d43ef9ea6 0x7ee8608a9b03f6)))) (q (q (q (w 0x19a108c4ef1a0d 0x2cf42b443f194ca 0x23dc112890a87f7 0x10163cb89048803) (w 0x1ad45c58d8d21a1 0x226433785a50bfe 0x317a1fac3f5072a 0x2f6c59f840d88e6)) (q (w 0x141c369440f8d02 0x196432d84731846 0x200c44544138caa 0x5960b0816510fe) (w 0xf6220cc1dd10b9 0x9ac41a441d8cb6 0x15245af847084d7 0x3f5c40188b6884f))) (q (q (w 0x10ae43c88b11166 0x34a000c0e70001 0xa1c13d80010746 0x14cc164870b0b26) (w 0x230443688bf0316 0x2c1437f88c3114a 0xf7c5d140018cf6 0x3b404482988747)) (q (w 0x353421d40ed87f2 0x2304546858d072e 0xa6630988770a66 0x10b60fb8e6b0ecd) (w 0x2182217c9e300cd 0x163c65d436986d2 0x231446088c71176 0x275c7358094886f))))) (q (q (q (q (w 0x106a21dc9d50c36 0x106e45d88171c0a 0x110e3ff8f8f0bcd 0x25943d8870f0a85) (w 0x231a223c61308ba 0x9ae0038f0904d6 0x19a225c61b00cd 0x20c03341f583ea)) (q (w 0x22e110808a8107 0x19a120c24100cd 0x8840fe4245848a 0x7ce0f9806683fb) (w 0x19a0d0c1a100cd 0x1e4033407d80fa 0x8ee11d806680f3 0x19a044c08900cd))) (q (q (w 0x8843114235846a 0x1156310806688a3 0x19a0d5c2210355 0x8845b94457957a) (w 0x116e5d3806688b3 0x383a22fc2211585 0x37a403344698442 0x11ee6f0806688eb)) (q (w 0x19a23fc2211bd9 0x3a4c03344839cd6 0x123678b8066890f 0x19a247cead00cd) (w 0x3cec03344919e56 0x12667bd8066892b 0x19a251c2211a71 0x29ac03344ab9b46)))) (q (q (q (w 0x12de4ac80668963 0x2f82153c2a700cd 0x3c4403344b98442 0x130e1108f60897b) (w 0xc7a018c2210061 0x2754033431f8442 0x13261108cd4898f 0x33020fdc22103f5)) (q (w 0x36fc03344cb8442 0x136e4ef806689b3 0xeb226ecf3900cd 0x88452343ad8442) (w 0x7c60f8806689c3 0x19a271c6ab00cd 0x8843a244e5a022 0x296052806689d3))) (q (q (w 0x19a277cd9300cd 0x8841f445059ae2 0xace159806687d3 0x19a283c98300cd) (w 0xfc033401f803e 0x144e32b8066807f 0x9ba1afc22106bd 0x1724033426f8442)) (q (w 0x147e5d680668a33 0x69a290c2210edd 0x10e403341a78442 0x6be0d780668873) (w 0x46a1edc22107b5 0x3da4033411b8442 0x14a685280668a4f 0x19a05bc0b700cd)))))) (q (q (q (q (q (w 0x114c0334417882e 0xdee110837a88a7 0x19a295ce7700cd 0x7fc0334135826a) (w 0xa2e145806683ff 0x19a0bcc17900cd 0xc0403341f783ee 0x6de0db80668603)) (q (w 0x19a296ce6900cd 0x3b403340338066 0x14d63ea806681db 0x19a110c22104d9) (w 0x494033426d9f7a 0x10b62168066824b 0x19a0e4c1c900cd 0x10ec03343ed87da))) (q (q (w 0xde01e803680cf 0x1ad221dc68b0689 0x4ea1f5c5a907d6 0xf40a08139123a) (w 0x14f60a080e28a73 0x9122a7c4ff16ad 0x92412245538112 0x1d1c6f781c30302)) (q (w 0x1e4413455d912a 0x157e0e1855d04be 0x11022b2c3e71c4d 0x183c230807b05be) (w 0x11860a0850685bf 0x2022b5c0e101e9 0x2a3c18f40818506 0x15e606a82928adf)))) (q (q (q (w 0x5722bec08912c1 0x4de190813700ca 0x73a190c2ef0a6d 0x354070824d026e) (w 0x1d1c16381bd0586 0x113c3734137912a 0x14de15e8816839f 0x23143a6825f09ae)) (q (w 0x1b2c3fc87550452 0x15fe15c88c1032e 0x8e18885310045 0x203c15e836513fd) (w 0x1d3c011885f04be 0x15fc17787f90146 0x101a011c6cb0eaa 0xc440a784430216))) (q (q (w 0x1d54114802286cb 0x2a3c0fd40238d96 0x19e0a98066880f 0x15722bfc0b7102d) (w 0x15fc303882900f2 0x44417787f904be 0x1b2c3aa80230572 0x81c35645818896)) (q (w 0x2340308132840f 0x15fc030c62b0b0e 0x982046c14f051e 0x23f448283b700c2) (w 0x23430383391116 0x1e04104814f051e 0x1fe40518249066e 0x160431284d905de))))) (q (q (q (q (w 0x8c15c844b03ee 0x227c030c6cb0eaa 0x4ce3159064811b 0x20a2130c14f102e) (w 0x98430381338266 0x28c1248781029e 0x183c17787010ff2 0x1d54030808d0222)) (q (w 0x8e01182b90d96 0x224030c3550a91 0x664448408d88ba 0x66622e89770a92) (w 0x205c2c7825f039d 0x73e46088c51176 0xa3e0a381450521 0x8c01e82b90875))) (q (q (w 0x9ac34b84368523 0xb0c33d8b05050a 0x8c01b803d0316 0xa4417788950e8e) (w 0x1b5c26b824286ab 0x216c19b83110a62 0xd54480828f04e2 0x8c365875505de)) (q (w 0x90e14884070522 0xa3e464865d0dd5 0x62c2568a6d1209 0xa3c6f7828514f2) (w 0x1d1c36587e30202 0xbbc33d8a19112a 0x8c01b82430522 0x37bc11b88348203)))) (q (q (q (w 0x2a40c582ef0202 0xdc14888950e8e 0x11bc41043558046 0x6f412482511c9a) (w 0xd544608905067e 0x90c011814105de 0x8e080860f0522 0x2d5c08e83dd0979)) (q (w 0xf344be84ed018a 0x1a2c1728a8101b6 0x112c48682b90abe 0x4061a282b903ee) (w 0x11141158c811cb5 0xc4431b88e509ae 0x50401b835d01da 0x1df448188c70202))) (q (q (w 0xc52076c0230786 0x32aa037c06f0d2e 0x14c4222877f0bc2 0x1bc1ae83110c6e) (w 0x243415c80ed04a6 0x8c36587c30eaa 0x12dc072842c80df 0x181c16a81d101b6)) (q (w 0x1b2c3aa890d0572 0x2dc41340ed867e 0x275c216410184be 0x50408087c11502) (w 0x1d5448682b901da 0x3844e240ed8d96 0xdc3fa82830246 0x4254404827103b6))))))) (q (q (w 0x244419f80ed1fc2 0x1d54399874700de 0x231c15c86cb112a 0x8c48688fb110e) (w 0x1bc1b282d280df 0x396c047882681db 0x924726844508de 0x1422047c0370282)) (q (w 0x1f0454084e50216 0xf0c3aa877d011e 0x50404688e50d96 0x231c076891106fe) (w 0x1bc30780231206 0x11b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4746653355894327890007787840069654),(1,14429593735),(2,16107331696),(3,14362820694),(6,98967590600839),(8,14362787926),(9,98967590600851),(10,657604719695413264),(12,58830784421895),(13,102815948431406),(15,135801900285998),(16,1121528814138876111),(17,9150643532928690102327),(18,134704938836023),(21,136899936329873),(23,14161666199),(24,609136020348457254126055768111),(25,129204898291758),(26,1121522765884342319),(27,704545),(28,623996742056138865518175526967),(29,1135043455740772409),(30,1761313),(31,1040432131183132718),(32,1139547611097399374),(33,62870636630567371377090700),(37,1121528813870399654),(38,1414163272303001611),(39,2176968032515577323542),(45,85772108693537),(46,1080992560946405475),(47,9335133493863080239249),(48,1071971074416312462),(51,1135039063264534574),(52,12322888955985366491143),(54,14351922699557398528015),(55,9150666053678559346743),(57,136905372205213),(59,13355924648407215857675),(60,9731956782),(62,9597706286),(64,39555389699230481628396695913810458646689918238753),(65,9597673518),(66,453139857702398665503816491033),(67,1441184320042803225),(68,13892706350),(69,7600707155339020124207),(70,9150643532928689561646),(72,139104396075209),(73,14564114486),(74,76171182144862932320731270),(75,1053959974374490255),(76,74962256244154366956060704),(77,927827290380279867),(78,14430101639),(79,119309226713240),(80,9298280537012527620276),(81,4026990624),(82,8781460921587948699694),(83,563012079787966481),(84,93696215596118192817561625),(85,14429650968),(91,1187886),(92,1040449174217523246),(93,118761148645533),(94,321),(95,14429937710),(98,139102651023520),(99,837755302798901281),(100,623997044508986251847967113392),(101,1135043461646614556),(102,1071985919098355851),(103,8117522243524672815244),(104,747788327911460538984306098190),(105,264949393471234821048244518918),(107,614090803521065506265130024992),(108,139104865689815),(109,136351656976441),(113,16980459680),(115,563012083009773610),(119,61147003124512628533347503398608715808),(122,1823976541990764550),(126,626468692387836057327733194896),(128,1116958685869252654),(129,1108004270018519175),(130,9187473962436600103062),(131,74962034730034375365582875),(132,1441218405171699737),(133,16174522521),(134,1020135438933372122259186253849),(136,792357796619945124310748626976),(137,58830449360938),(138,247613398103517349159771635746),(139,131950657454192),(140,265742616799428630),(141,626472622171621155553682784303),(143,9187564043225575891120),(145,1751918947952836614),(146,1121498574078943278),(147,8486475169637231820983),(148,623997044324505296463363489998),(149,255045873156951779398740230154),(150,66498742439654141480640664),(152,157),(153,623994626361906340548565762064),(154,86321931575342),(155,26586649251501797787657512950042058790),(161,12415631392),(166,14496800913),(171,411077715827796721407849408258558233034758),(172,74962477438437976469282954),(174,463901001343385614),(177,76473745650166570382098632),(178,138554169499683),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,9335174030109896532046),(184,14905419600110310195234),(185,1071959527262371886),(186,95117554827398),(187,99515601338502),(188,8892366574258851520558),(191,194620672491619),(194,62129386946608),(195,32438814507037),(198,76473708666594335317909675),(200,10846928735012546469894),(201,767611684168065468537604784168),(202,411078048925814595148352666896638757109794),(203,1116994974383554617),(204,9150670557278186889376),(205,9150666024530091565088),(206,1121523313157791913),(207,247603725516224686323537100806),(208,127005875298350),(209,8855274856800871374880),(210,94909974701381909530165295),(211,76171219020307545581469743),(212,32438814482449),(213,1035920284480225327),(214,1035927981128999046),(215,1085496718316118062),(218,1612415116274950179),(219,8892375593004656042030),(220,777458384895053158769477689390),(221,492749472769620044640562970988798953144352),(222,4026990640),(223,684626315781218328),(225,3758489632),(226,1121528812863414441),(227,270359),(228,1040432129304018990),(229,2150183024433192946639856491315210),(230,13577348635934461648913),(231,4868347819561014724207487043960864),(236,11585037196439035723821),(240,14429692049),(241,247605539200129040543652315146),(242,777516413555760094553181634604),(243,10994736881380184383498),(244,562982392705581081),(245,8818381437380311826578),(246,1139513522344231051),(248,1085494517279367214),(249,102815813951534),(250,129205167022126),(251,1058472368484212782),(253,9335137998015013797935),(254,1053936882281431087),(255,968365739173101614),(256,12683968544),(257,52174349017582079009859655311515041832),(259,269902968788015714815325831178),(261,2329628196230612006980178947205825586741342056131315695650),(263,1139543212648112304),(264,9298280544712934482121),(265,34714700491649008559003906057915565040393494216733),(266,16980074669),(268,12684034080),(269,12214255649),(271,4612231004563525861405),(272,53174251895117464725960071300658880544),(274,37782843023093190155943968),(275,130845172359183),(276,96723400707168341942788128),(277,463919145969901590),(281,4612231002364771237920),(282,97318255845422),(283,1974425),(284,1228945),(285,131403116306478),(286,960738189015586722443776229393),(287,792727004046802990),(288,1071953479747289134),(290,1071953479478657070),(291,8781713142956679372847),(295,13577348635934796931113),(298,563016480049291293),(304,72846562119726791773339664),(305,37783101304554360110768160),(306,2535581007247792588184224021217314),(307,132503030603822),(308,9187564043226314358960),(309,9150548933144977293367),(310,136905372393518),(311,131953543487535),(312,1441214007192518703),(313,1657386792527716369),(314,69520835506133846121111594),(316,16712081568),(318,20771641885508445931559939152342745122),(319,9187564043223227007144),(320,7708108006277486446417067316305952),(321,11437373171306787553299),(324,11806461172968749006865),(325,9187564043225642967086),(326,1121499123834839191),(327,7626810007715084200255282055954488),(329,13892763694),(330,100067639189650),(331,56221839838157080735432850),(332,3992176435210577874689199666199442556251988015),(333,8855473096552094556231),(334,8855274910680699306016),(337,61146921975065661993044060364001869858),(338,1135009922515615900),(339,71939720181063231223160878),(340,139104395567159),(341,265742617403465750),(343,1121528813870317752),(344,9298276008123997814842),(345,1058470169796780078),(346,463918595677175822),(347,1139543212379840688),(349,3367551376800415157656411500290138221190660130),(350,16980312209),(351,74962293218737005958660295),(352,1695883),(354,72544182757539843632652302),(357,1139547611432919224),(358,129205167112331),(359,1116996623651766304),(361,76473708761182573486882972),(363,614090803816416128957414826030),(364,7261563207419252185562502124027983),(365,9150404794864540024864),(367,76473708761182573487054993),(368,1121499123901980838),(372,837748699420696601),(376,132505916383377),(377,91816402411590),(380,792357796619918102712984354848),(381,25841274978329),(384,71939720181063231223414830),(385,5111783788617615343604552839856278),(386,9335174029561080242357),(387,129207784562827),(391,129208120172751),(392,16980312221),(393,276896101591522422342230811179653151580425608327610400),(395,1441182670238515217),(396,9150693046683383709830),(397,1360130521329647633),(399,1058470171139063855),(400,68727597629495),(402,421967084667289578646179748031015021772834),(403,139104395919520),(404,91282754872004453815599118),(405,32989040082969),(406,1116992773346951200),(416,1085493960878817304),(417,96723363376734269283237904),(418,16510705710),(419,4464382314254637989914),(425,202317723639856),(427,2515266397298923014271456770277404),(428,411099983824577139094696388581190034382892),(429,71939720181057731651780654),(431,1053955575052918831),(432,6715317436811498143776),(433,1346594981489491974),(435,136903627768008),(436,113648177331480815502811164),(442,8634004068086947668106),(443,175925887434800),(444,175925887434784),(445,4381532845129687776024823055073327),(446,1441214006856851488),(448,72544035498873316356612128),(449,1071983719739941066),(450,16040910894),(451,1360219032015683619),(452,76169927203229649147912224),(453,136348972285980),(454,5132066198221267018540898227503256),(460,41875712499088504229061308863467503649),(461,76171477301774763856199738),(463,12215099446),(464,16510705895),(465,623994626362167582866085118153),(466,16175194158),(467,76171182144862937689858218),(468,623997043992387318849557766300),(469,9076635854411171684398),(470,623997044324487282064853745711),(471,1310855),(472,8486322008206566809616),(473,9335137998007966294048),(474,492749472769620044640452281518257154097186),(476,139104865886423),(478,487333201014065487681190789789440178241576),(479,4036753423447950028777249575226029833590210588),(480,616566985868164852638689968280),(481,428),(482,13893034119),(483,76171477306278366437564558),(484,62126165450784),(487,500937685811348322397530410663862910525468),(488,139103992783001),(489,1135039607785619480),(492,7785300018),(493,1080943079164600352),(496,500935524720409426746907271408860055150620),(497,837737704304345104),(498,1053921485226065969),(500,927842138418446383),(501,626472924587520979751449231544),(502,136904969740334),(503,15503908910),(504,16711999534),(505,684626311486234648),(506,42041886295827712832180273753154338874),(507,702640715096104976),(509,886440332837374205909935898681),(511,14765596829),(512,76170960189362133862301728),(513,4026925088),(514,9298194897142962077738),(515,9335137998015282233391),(518,203426094538850),(519,7505108120034717828284770453880930),(520,6369290704535133238451958136061979),(521,111834973447847063887560754),(523,132506654793774),(524,8633778820476687441948),(525,594273485399530055749113143343),(526,16442343474),(527,1121532112740901034),(530,1504246261309063238),(531,8855428060561995464848),(532,1504246261309063182),(533,623994323983120692976801988655),(535,16510476334),(536,4169428079254035374094),(538,139103993274521),(540,1085466478256726062),(543,132505044336782),(545,132505580863645),(547,9298280541963685773519),(549,16040943662),(552,8855513644349823500335),(553,1072128918295295261833173590062),(554,16040714286),(555,1071960626773999662),(556,1076439481013641263),(557,932338592696614958),(559,1053958323831988271),(560,13891911713),(563,13577366650333239574575),(564,72846451619420630208823343),(566,8855473083357954695207),(570,8781307782705930354734),(571,777520038636113978410867761199),(573,102816552149038),(575,69823804979453883109654575),(577,87971198984238),(579,9335169526511208603694),(580,136903627767968),(581,94912114086816708009779233),(582,891813340661211182),(583,80273945772048),(584,1071953479478632494),(586,846779544417386542),(588,8781474420840213856302),(589,9298280541963484373192),(590,103366643572878),(592,136899936362641),(593,9187564044321865908271),(594,139104932716704),(596,1080966175620202557),(597,114363102445614),(599,8634004010904221769771),(600,936862532081082414),(601,4126125166683064166212123992908129399002726434),(603,10067517486),(604,74357424237336549335040047),(605,1540314091594899526),(607,111230030769542853118722102),(608,1139543212648104124),(609,609136019426052494796699009071),(610,1135043459364593742),(611,10738556974),(612,76473192009105195299553327),(613,57128644883333043555713071),(614,68722698223645),(618,69521167673662056447795350),(621,10067468334),(622,842274297670164526),(623,74357424381469331744760014),(624,1053945129088401455),(625,72846377850447738092994606),(626,10738606126),(627,623994320736079376242646048800),(628,1053959972092993583),(631,129205234262062),(632,2072736),(635,16980516897),(636,136903761952921),(638,3991996744684384869592982791661288652735299618),(640,9298280544712330551512),(641,117661301702843),(642,129205167079470),(643,13892845614),(644,1116978479159509025),(649,71939572589096242903318574),(652,12282028078),(655,84122707042350),(656,1080943079433035808),(657,4125806661722728191423704295343737118507991074),(658,14832697501),(659,15503646766),(660,9298240006267967332398),(661,842267148361449518),(662,87970997657646),(663,136903157612701),(665,886435798775119776134115835951),(666,9335137998015349202990),(667,1139529465463259152),(668,100065759871009),(669,139102785298641),(670,16980459553),(672,30790016974870),(674,132505916833952),(678,120960775880785),(679,136902956286105),(681,1071970522580172846),(682,48384350666774),(683,544983387359035417),(684,1917155),(686,71936325408130537439477792),(690,16979828811),(691,108202661326189092844003375),(693,122406949217166702147682314),(695,1058472370162319407),(696,1720520),(697,136904768413849),(698,135255568474311),(699,139104395845792),(700,13891911703),(702,15772278830),(703,102258474074128),(717,12282208403),(720,13282196226605859799080),(723,11806479223651947700256),(725,75264709154581202838585528),(728,16980517024),(729,136903627784342),(731,544961395582771217),(733,16979796113),(742,8633796882710530146410),(750,129758144315562),(757,1085481323207401670),(760,277331515939561726010775109666),(762,573056111362946665226179782618938014498850),(764,139104396075189),(768,1679499),(770,1035946125621125267),(771,1441220604195176480),(773,1441214007192444960),(789,8892402621747165397149),(790,1085498363892465809),(791,1657386792527921200),(792,1657386792527724592),(793,1657386792259289136),(795,16980246685),(796,9298280541963484332243),(797,8855364976076176875535),(806,9335043359741346840601),(816,4612231017761558331496),(818,11806479219253095694365),(819,1499289),(820,53337808931678597175615915718378668064),(821,1441218405239021600),(822,10884029392041627942946),(829,420),(830,1711436585663037500),(843,16980238489),(845,1711436585662906428),(846,416),(847,424),(849,32989308706842),(859,9187586561773535690869),(866,58830784872486),(867,7785431122),(869,413),(870,544983388365463574),(878,481918149437308975),(879,26391433527334),(884,2914855805465093472273),(886,175925887369248),(887,129206509035667),(890,14315123789751604543522),(893,15089887040847405711394),(896,30789479956497),(897,3547451),(899,819738704729284624),(900,32438747373585),(901,8634112156669644849190),(902,16980312217),(905,136351656902713),(906,14794739135668052885538),(907,120906233110589793607516210),(908,481917599413035034),(909,463901001410535438),(910,3186983),(916,508963937799495697),(917,1139547609419604156),(920,7383589410300383433029353218596896),(921,3547439),(924,3187043),(925,1072130429711229515070120919054),(928,8117508757466882769053),(929,16510754862),(931,3547447),(932,3383611),(935,1441184320109936669),(936,96723215973965194959642656),(937,1035908187906162790),(942,3547457),(944,68723436552224),(945,1080944184179867760),(947,1116972981198831736),(949,96723363809133159824875552),(950,91282754466637057448337422),(953,96723216208173269390852128),(955,1116971880478548015),(956,1116994972370288697),(957,3481935),(958,3514703),(959,1657386792527724591),(960,138550948626493),(961,4612167936026800947247),(963,12618036865563303231567),(966,3514711),(968,1053922586415644778),(970,8855401041713144414352),(971,68723436568618),(975,131953543487632),(976,1253521),(977,3481959),(978,9335106461271810752716),(979,563016481458970684),(984,9187564042675350528200),(986,3481963),(992,1441220604195176496),(994,810742502202212376),(996,9076626847211648532614),(1000,1053928081825701947),(1001,108203325476540737525571663),(1014,68727597662268),(1015,702645112874147868),(1016,1135039612953878729),(1018,7870322672225898957079418149060642),(1020,66524144861216),(1024,16980213913),(1027,563012083009585200),(1028,563012079788089376),(1029,139104865886413),(1047,684627416971264024),(1074,16712057015),(1075,1049465170840576134),(1077,819735405792378934),(1079,837749804301860922),(1082,927821796849270862),(1083,1053968769124950074),(1084,1053968768856514614),(1086,91277847448039477437923375),(1090,203426094538802),(1092,9150625492688973152390),(1094,1134987379708313724),(1098,432),(1100,1139547610761756872),(1102,842273747645841542),(1103,544997681010171936),(1104,62126433886240),(1105,114912857038895),(1162,623994626362167582865480876204),(1168,16980582553),(1188,76473745654669070766309552),(1189,11142297321521979711530),(1191,1441214006924009504),(1194,11142315338119512449038),(1197,14429905038),(1198,1396182408629731366),(1202,1121528813803217103),(1209,9335137999664885547210),(1211,132505648357536),(1230,14832771279),(1232,16980353224),(1234,139104932724896),(1235,3481903),(1237,1112491924580024471),(1239,3383607),(1240,1121528814407221464),(1253,14832730312),(1254,13892845707),(1259,10738671763),(1260,118761685704851),(1261,7932924192900087103622),(1266,2039953),(1267,1414163272303042586),(1269,12282232979),(1270,2072786),(1271,9335174032860353593528),(1276,1139547611097522381),(1278,1040432123062132782),(1279,1035930179346415677),(1285,134702658117778),(1287,3481969),(1292,3449203),(1295,10537345174),(1297,128656954998922),(1299,103366643867795),(1300,1711436585998450748),(1310,12550873269),(1311,1163297),(1318,9187564047075276095689),(1322,837748151007264784),(1326,135797739929686),(1340,1396148323836420118),(1344,136349642858551),(1347,1504317179809054790),(1350,13208332681418425950255),(1351,1884387),(1353,132503030800430),(1357,1139543212648317098),(1362,12282232985),(1363,16712130787),(1373,139104060407989),(1379,3416427),(1381,134704537428114),(1387,1085497268072218825),(1389,10268885134),(1393,1360112928807854094),(1397,139104395919567),(1398,15772303567),(1401,1117023564908380342),(1402,131951059410991),(1410,3449191),(1416,1720525),(1418,74962293218737005958660296),(1420,14564384972),(1426,16711885004),(1430,136351858401432),(1432,14832836823),(1433,9298280544712330510548),(1434,1810632),(1448,16174973137),(1450,10738606219),(1452,1117010369090683032),(1464,623997044508981743849622405320),(1469,1187979),(1473,1925325),(1474,1253523),(1475,129206576603334),(1476,16980541628),(1484,13356005721448725102666),(1487,14564294809),(1493,9335124487216131858637),(1504,14765719705),(1505,9150548945242827260056),(1513,1071971074416656519),(1517,74357424381469331744735432),(1519,136903963369680),(1523,16712032487),(1536,7302553858654636807934968194465862),(1537,9187514494833246453960),(1544,11806425144171730042905),(1553,9335151511563212128460),(1557,1310735),(1559,819734300642910255),(1561,16712057047),(1562,85771570913305),(1565,13959930001),(1572,100616052613262),(1573,136903761993935),(1575,1053959974374490250),(1576,8634067136076064604364),(1578,16510705871),(1580,16510755051),(1584,1121523865061097655),(1585,1080947483117223969),(1586,16175128759),(1588,16175128791),(1589,15772385487),(1592,15772475575),(1601,113811735707783),(1621,1139547061006074073),(1623,14020088512500718198876),(1630,130872123606985967155937327),(1635,132506923581645),(1638,13318999609771288756258),(1640,15772385419),(1643,15772475607),(1647,102816552403090),(1658,8855491110951476633678),(1659,9076635854412245549202),(1661,127006076756103),(1667,9298280544712934490313),(1671,14765711507),(1677,614090802930859809133275840656),(1678,1135044011805515977),(1679,1108003719121936534),(1687,13892845713),(1688,71939572746743123132670154),(1695,16980263112),(1696,1286294),(1701,121510599155912),(1705,1139543212648243404),(1712,1121523315305160857),(1716,4612231002364838346784),(1724,129205167079563),(1726,1116992771535577142),(1731,14905419600110645796898),(1733,12550840490),(1743,1286286),(1753,136903157973152),(1757,12617998496),(1764,14429610126),(1765,1135011021960085660),(1770,98416425255046),(1772,14429716627),(1783,1396148323836420134),(1786,1135039063399309484),(1805,609138438938087858917432672399),(1808,11806479189566281744401),(1810,14161174670),(1814,14362951826),(1819,963870386017198219),(1830,1085498366040080544),(1832,1049465171377447046),(1833,1035947225669755014),(1837,12322888959833724805134),(1843,837768498281513018),(1855,76171219038350535755694252),(1862,9335137998015349260457),(1863,139100771688618),(1872,1085498367650988208),(1876,16980574361),(1881,968374534997622918),(1883,968374534997680271),(1886,15772360919),(1887,14430036103),(1895,6936818044912748806295),(1898,128656686186643),(1905,14228791441),(1909,98967926169768),(1911,76171514199768713148104873),(1915,132505916866772),(1917,1139544862318485692),(1924,9150548933144977547322),(1930,74959009283906837427200087),(1932,1121531559494811801),(1935,1080981022584717456),(1938,6752183951195412414550),(1940,74357535124984718876623054),(1942,9076635854963142459558),(1951,1310877),(1959,2072778),(1962,1612347497450889254),(1969,9298194954321929101383),(1975,12282126478),(1979,132505044328583),(1992,1062978719843999914),(1994,9150639005135377129515),(1998,247606446115881703097323814922),(2004,16980467919),(2011,1121531561172869304),(2019,9076766459352336089223),(2023,9187523505329626611873),(2024,139100771754162),(2027,8633913996085943459883),(2031,1630433370859986986),(2032,9150620988537844391975),(2038,132505647972497),(2039,96723363782084074471358512),(2044,1711436585126035516),(2049,503638508511075218679651362702857299361826),(2053,12617998493),(2066,118761148645521),(2069,15503843511),(2073,1657386792259280913),(2074,139100838666349),(2079,8855121769051915493463),(2080,9335137999663945719984),(2092,136905372696736),(2098,16175038609),(2099,100616052547719),(2100,39881505204134218898388170430679998496),(2101,487304290122605574901487157182466651111458),(2102,968374535937212561),(2104,9150512881256066572303),(2105,13892763787),(2106,10537279627),(2107,103366643605651),(2108,100616790794378),(2116,6774938895399978805198602399047727),(2122,1360149213027319846),(2133,846779546564903046),(2140,24830951459),(2142,747786511497275891038583717902),(2148,15772336267),(2149,846779546564911238),(2155,10537320590),(2156,9335133482869171830928),(2160,13892763783)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2518769 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4412480db0c59 0x23e19f87610c0e 0x4dc076c2371501 0xcfc0478141006e) (w 0x1b2c3aa84071222 0x231c15c808d1fc2 0x183c011890311f6 0x2214794402380de)) (q (w 0x1be34086b90d6a 0x8c046c6810689 0x37428f8834826f 0x205c0c082c701aa) (w 0x70c124825f048a 0x1d4a0e8c8950e8e 0x123c43a80650862 0x120c50f80e508ea))) (q (q (w 0x55a121c44b0296 0xb24141816101c2 0xc740abc18b1296 0x252c02481ca8523) (w 0x72e43688c10e36 0xcec0ab887b2005 0xf2415081cb050a 0x1d5412988a106fa)) (q (w 0x22543a387330d96 0x19520abc67b1432 0xd8a16ac5610ab6 0x58410281e70162) (w 0xb0c1638049002e 0x62c38d894b1bde 0xce40c190028093 0x21ec142833b1bde)))) (q (q (q (w 0x94c13880491182 0x94c02482708163 0x238c0408dee8093 0x2240e8408188da) (w 0xbb434b88348307 0x234008844b0306 0x154a0c1c2b90046 0x70c6f782490302)) (q (w 0x1caa0f3c8950e8e 0x79c0dc8403066e 0x2254381828505aa 0x79e592867b1432) (w 0x2eac0f381831189 0x2a3c22580230b72 0x97c03c88168307 0x20d20e8c1c303a2))) (q (q (w 0x23140e882ed1242 0x4dc00880230896 0x90c40741e78572 0x97c06e8079101a) (w 0x70c53c874f0aba 0x1d1c36587550896 0x90e15c81f7112a 0xc4429886a50dad)) (q (w 0xcdc19e89211056 0x90c17681b90806 0x225438185b9068a 0x19ec50c828505aa) (w 0x210c0a984828487 0x45c041855d05da 0x440f3824303ee 0x8c15c8183026e))))) (q (q (q (q (w 0x2c9429b41378896 0x17542f085fd04e6 0x22ec1ce842507ce 0x129401b88c1118a) (w 0x60e0a089a5088a 0x1d1c0f3c1c714f1 0xc8c10386308487 0xbac17381b9009a)) (q (w 0x11142dc824306de 0x4ea103c2850e06 0x7dc10381170106 0x28640c1828505aa) (w 0xf0c33d87c30efa 0x5044d286cb112a 0x8c15c8a8f026e 0xb9c0e541378896))) (q (q (w 0x68c12988a106fa 0x1b2c3aa88bf118a 0x1ba0e5c8950e66 0xb94008806f89d6) (w 0x1a3415c83c902ae 0x7de33d8a1905aa 0x4744d083dd1349 0x210c27f8bc102a6)) (q (w 0xb2417282ed01aa 0xa140fb846d1bde 0x16e415c856f0396 0x4dc44a87470d7a) (w 0xb94165411d8046 0x124370841b1dc6 0x23140c184a5134a 0x1f0c3aa85b91182)))) (q (q (q (w 0x22543a387330d96 0x8c09b83c30efa 0x60e08e8141151e 0xa0c16480170245) (w 0x400c37a818b0e36 0x134191816103aa 0x2c41b782eb05ce 0xa1416a803704a6)) (q (w 0x5c4418080802f 0x60c14282d5094a 0xae408e8141006e 0x1d5435e868d0b72) (w 0x1c0c3a387330d96 0x4dc33d8a19112a 0x163435b40818046 0xe5c239856d07b2))) (q (q (w 0xb2406a84d309a2 0x19ec58288950e8e 0x1e4414411d8d02 0x1e60e1855d04be) (w 0x4408ec4f30239 0x55c423818b026f 0x202460882e5120a 0x1d5434682b90792)) (q (w 0x19ec50c82d50d96 0x56c2504183850a 0x151c68e8b7082b7 0x7de27586810912) (w 0x54c3c0832b0155 0x20d20fbc1f7029e 0x440e882ed00ce 0x20401188c503ee)))))) (q (q (q (q (q (w 0x211a121c2b90896 0x243c03c82ed00ce 0x19ec50c82d5044a 0x2042dc8243050a) (w 0x3cfc06340798896 0x1e4040814100ce 0x145c7718c628487 0x36cc0338547040e)) (q (w 0xb540a08b83164a 0x225433d87c31432 0x1e412182850d96 0x14ba03cc0810046) (w 0x2ee0a780bb1896 0xa0c070804d0245 0x181c103c7f50592 0x220c2368011067e))) (q (q (w 0xae40c181f7121e 0x1d1c39986cb0eaa 0xa1416a88950e06 0x16e433d8a190396) (w 0x72e01180790102 0x17b433185910229 0x3fe434d86330bde 0x2f042a58511088a)) (q (w 0xbac173883509fe 0x12412982ed06de 0x22fc46088c9118a 0x1fcc3e1875510da) (w 0x22543a387330d96 0xd45e041158282 0xbb40c5883f09fe 0xa140e385410592)))) (q (q (q (w 0x22543a381cb022a 0x20401185b900f2 0x51c8128816806b 0x504063885109fe) (w 0x2a3c18f857c80f3 0xa8417582908103 0x1ccc20181c31296 0x3bea08ac8950e8e)) (q (w 0x2a4c77583370ce2 0x22640e9820f0646 0x72e66385f71536 0x22641f38a871499) (w 0x183c66385f712e6 0x5460a884e4841f 0x52c24189d70ea5 0xa0c03687f48487))) (q (q (w 0x24140c582b51bde 0xb22036c8e71116 0x88c6c382830ad6 0x1d84173816103b6) (w 0xb5403686070f2e 0x1ccc3658755050a 0x19ec50c88950e8e 0x23042b388ba80db)) (q (w 0x183c04883f48447 0x1e02138c4eb0d02 0x16ac1728379029e 0xd9c601905908c6) (w 0x13ac1388211166a 0xcaa138ca8f0d02 0x53c41a82918f02 0x83c18ac27902a6))))) (q (q (q (q (w 0x22ec1388011073a 0x20401a82b91182 0x1df43658755151e 0x211a107c0230786) (w 0x9c60a9814f0522 0xb540e5822504f2 0x1c0c50c820f050a 0x8c2dc88950cf6)) (q (w 0xd0a0e5c035151e 0xd9c172846f0e02 0x1d54340821100de 0x1be33d8a190d96) (w 0x1b41f390c908d1 0xae4142806f0022 0x83c547803503f6 0x1b601180810396))) (q (q (w 0x1b4037c14104f1 0xd12011c023006a 0x97c0e140358d0a 0xd601a802280db) (w 0x23143fc825f0afd 0x185c0e841cb918e 0x65c01a80110046 0xc9201ac8c50572)) (q (w 0xcec19c81b302be 0x1d1c05181c31bde 0x19ec50c82d5112a 0x221c18941b3850a) (w 0xbbc17582e70372 0x286416a82250366 0x225433d87550e06 0x16e401a82850d96)))) (q (q (q (w 0x150201ac0230ac6 0xa1417781fb838e 0x21440a3857e841f 0x1422112c0350262) (w 0xd4098820f016e 0x10d43864035844a 0x64c0b781e4841f 0x5be07a87210e4e)) (q (w 0x4d424189d71119 0x19a411941938296 0x74057816e83cb 0x37bc53c804d02be) (w 0xd1c3aa89af0e92 0x275c3b3401d8cd6 0x2be0a581350906 0xaa429a85f91ccd))) (q (q (w 0x3c220a5c0350046 0x144426b8bc107de 0x1e04464821f1ad2 0x65c09888510296) (w 0x52e01182b9118e 0x29e406e85f90f89 0x36c1148755135e 0x354c008832702a6)) (q (w 0xaa4405853519ae 0xbbc00e416f8572 0x158c2dc816f0f02 0x52c09882850046) (w 0x37452e401d806a 0x13c11b8743108a 0x7409888610ac6 0x3b401180350296))))))) (q (q (q (q (q (q (w 0x51c414401d806a 0x9241bb404f90c6 0x272a06ec75d08a6 0x16c5ac906503e2) (w 0x4c411b803d0282 0x7601a8023003a 0x74463889f1189 0xb9c19d85f4806b)) (q (w 0x2024450867b05d6 0x221c47d890d0792 0xc4429d86368297 0x1b2c14e87550222) (w 0xc441e8809e82df 0x227c17782b9053a 0x243c0f28110813f 0x227c0b78011013e))) (q (q (w 0xa1400e82b905de 0xd4142814b006a 0x7401185630b72 0x27e14281fa806b) (w 0x6f410781310f01 0xbbc01a803d04d6 0x52e00e88c504a6 0x1f020b7c3f91c59)) (q (w 0x1d743a3870308ee 0x27c0a541bd867e 0x19620a5c03505de 0x6240bf80f508f2) (w 0x5c437a82c90e72 0xc8c02681d5038e 0xb9c3a387031432 0x225433d836f05d6)))) (q (q (q (w 0x221c47d8285013e 0xd401b814b118e 0x7401185630b72 0x3d646383b3006b) (w 0x28c12482610f01 0x65c07a87f90e02 0x8c30b82b9118e 0x4ca07ac035003a)) (q (w 0xa24124878104e2 0x1fe4114866b0b4e 0x1d42099c0230c2e 0x21846a9833d057a) (w 0x23c48882211016 0x3d436587550266 0x7401186170572 0x55408d401d806a))) (q (q (w 0xb2207ac45d0aee 0x9aa08dc0e10312 0xf401a8133846e 0x3b404f414b803a) (w 0x760a5801d006a 0x19fc27c83eb0d71 0x3b6129862e806b 0x760118be70039)) (q (w 0x148a011c38911c5 0xf24450837d05ce 0x3584186827e8297 0x1e20b8c4f9055e) (w 0x1e8440b40798176 0x11c42a7883483ab 0x14bc2508d1d05d2 0xe440b141e58282))))) (q (q (q (q (w 0x6042bc82c882c7 0x22543a382c106b6 0x22422a8285003a 0x96419c819e83e3) (w 0x28c0af818f0166 0x1d1c6f78a790386 0x286414282d5112a 0x1b2c3aa837d0cf6)) (q (w 0x205c176806c8167 0x38c0a98155106a 0x3e720c7c8c5003a 0x9640f1419f8696) (w 0x67c051840305ce 0x23240738b9900a2 0x230c462837d031e 0x1d5445f88c110ee))) (q (q (w 0x7434e8ac70d96 0x17602e890080a3 0x21e420808710b9 0x15440d982ed107d) (w 0x104c0a9814f010e 0x1b2c3aa80e30a36 0xa1400e867b1432 0x7c4028408780a2)) (q (w 0x2414053882081cf 0x54c2638a22831f 0x1dc17680b2833f 0x1a7456388e7108e) (w 0x19ec50c85510cb2 0x6fc3b04077850a 0x11cc0cf807703d2 0x10040c785510cb2)))) (q (q (q (w 0x286414280e7016e 0x14400e80870cf6 0x210c3ca819e80ef 0x243c08881e903ee) (w 0x39c05b8077000a 0x1d5415c8051010e 0x2c62028c01d0d96 0x55415e80c508ca)) (q (w 0x19ac20886a280ef 0x225438186cb0eaa 0x38a043c285003a 0x144059c141003a) (w 0x231c0cb828e818b 0xac25080c681cf 0x1e445d8273102e 0x231446485e301ce))) (q (q (w 0x1f8c3e182b91186 0x1440a0801d0d96 0xe40f3402b818a 0x39e44a87470572) (w 0x238447f84311045 0x239c21888288223 0xb9c0888265120a 0x45c53c816506e6)) (q (w 0x4e4032808301aa 0x1d1c2638a3f016e 0xa1416a8141112a 0xac33d8a1908c2) (w 0x740288037018a 0x1c5414387168057 0x4254102801901a6 0x164c30582e70652)))))) (q (q (q (q (q (w 0x23140d1818b0b1e 0x230443b85331186 0x1d5415c886d117e 0x2c1444a87330d96) (w 0xac00e867b1432 0x62c17281368033 0x23fc058884102ae 0x1b2c3aa82b9120e)) (q (w 0x286414282d50e8e 0x1ccc33d802b0032 0x2424346801d112a 0x1d54483889f1822) (w 0x14600e802b0d96 0x62c43e836d1bdd 0xa8a058c2850dba 0x27fc12983c9206a))) (q (q (w 0xcec05889010702 0x1b741c383370672 0x64142805103ba 0x1ccc36587c30572) (w 0x1af401588950e8e 0x196414f86c68033 0x37c84a84b501a6 0x62c546859301c2)) (q (w 0x14cc46188c50002 0xae445f88c110ee 0x286458288950e66 0x6015801d0cf6) (w 0x23fc00b82ef0091 0x1ccc3658755120e 0x286444a87030e8e 0x1af4015801d0cf6)))) (q (q (q (w 0x5e00c80370002 0x1260ee81c70555 0x6401b8001002e 0x10f445d40018056) (w 0xf9c211844500ca 0x2e642338329072e 0x2314464818b151a 0x1f0c46088771186)) (q (w 0x2c1444a87330d96 0x7434e8ac70cf6 0xbe200bc0010056 0x1d5415c89070306) (w 0x4015801d0d96 0x2c42024019802e 0xda028c28503ba 0x6f419f818b040e))) (q (q (w 0x21fc48588ff0032 0x5c14282d500a2 0x1c0c50c802b0002 0x225433d87330e8e) (w 0x1dc40b4001803a 0x1fe40e8825f0022 0xe1415c88c7032e 0x200bc8c50002)) (q (w 0x218200bc01707e2 0x21c540833d015e 0x662b181b305de 0x400b802b87e2) (w 0x2be819880c802f 0x72a00bc0b3002d 0x4015800107e2 0x14442a688068057))))) (q (q (q (q (w 0xac4657837109ae 0x50415c88c70736 0x230c01586cb0fe6 0x5c46488c5003a) (w 0x9cc0ea80c6818b 0x19fc03c88bb03ca 0x231446485e3018a 0x1b2c3e180011186)) (q (w 0x31600b802b003a 0x31400e80e70055 0x71c1644017802e 0x5c33f8e1b0302) (w 0x3141428461147e 0x742ac88950e8e 0xac01e8001070a 0xae0b08386802f))) (q (q (w 0xb9401a81530a9d 0x1d54462894f032e 0xd3c15140358d96 0x20d401a88c90bc6) (w 0x228444f8c1105ce 0x230c4628253129e 0x42b182b910da 0x5c36587c30eaa)) (q (w 0x945c44035803a 0x94c3b940258a36 0x52c48340c5920e 0xa1416a86cb0eaa) (w 0x1ccc015867b1432 0x107436a40d3912a 0x11c2f08123016a 0x255437a82a30312)))) (q (q (q (w 0x94c1be894f212a 0xb5436587c30eaa 0x1ccc015867b1432 0xcdc38c81dd112a) (w 0xa1436e833b0672 0x2bd43fc4047913e 0x11c42f890d00be 0x66c0628337067a)) (q (w 0x11e36587550572 0x34c36e83370049 0x158c35e80470d1a 0xa1400e80170002) (w 0x98c4854047806a 0x286414282d5120e 0x13fc5e0405f8cf6 0x304401c88470a3a))) (q (q (w 0x6943cb890f129e 0xa14023805f03ba 0x1b2c3aa82b9006a 0x7400b88950e06) (w 0x11e00e853d006b 0x14bc06384ff0a95 0x102413e405f8282 0x231c0cb8caf049e)) (q (w 0x119c2f1844500be 0x230c46288c904a6 0x1fcc3e182b9117e 0xac02380350d96) (w 0x5c00e88950e66 0x19fc78c884080bf 0x3fbc172803905da 0x1b2c3aa80010572)))))))) (q (q (q (q (q (q (q (w 0x11c01a8141003a 0x17c01a804900be 0xd402f848b002e 0x5c44a87470e06) (w 0x113c2de84288003 0x5e18d827300d6 0xd648388091215 0x16c68d853107fd)) (q (w 0x211a01cc03d0282 0x13a023c8290292 0x118c5cf404f8326 0x17e0a983271c9a) (w 0x92402f83b904d5 0x41d280b30ff2 0x924180405f918e 0x25743fc806b8302))) (q (q (w 0x2d600083a5003a 0x240c2a884b30375 0xcec05a8909110e 0xaa435e8625010e) (w 0x2b1c58288950e8e 0x19ec50c82d50d3a 0x400e805f050a 0x427b805f0032)) (q (w 0x17e29882f08033 0x205c05480770021 0x1af415c88c107c6 0x41941d840778032) (w 0xae41df8def0a62 0x22543a386bd0c4a 0x1d3c19c869d158e 0xbbc051870100ee)))) (q (q (q (w 0x22543a386cb0eaa 0x743fc824d0496 0x419203bc0190002 0x1dc0128817056e) (w 0x1c040518249066e 0xbbc00080190ff2 0x151424f812e804b 0x2184298814f0622)) (q (w 0x40438337067a 0x20d2012c025118e 0x14c4085906505d2 0x5140a383e280ef) (w 0x1de35e807710a2 0xbbc0008025013e 0x2a402489088153 0x7400c802500ee))) (q (q (w 0x9ec1ab40198002 0x6b416181b1004b 0x82418082a70302 0xae405181c30492) (w 0x21b415486bd003a 0x1d1c00083a5117e 0x33342d04049912a 0x1c2c7aa81b10796)) (q (w 0xc041538181035a 0x70c1a683490492 0x1a3415486250146 0x230446188bf10da) (w 0xe9400e867b160a 0x1de15c80010032 0xb0c104824d0049 0x22543a380a30386))))) (q (q (q (q (w 0x75c125894a804b 0x941a484fc8153 0x21dc25980a30386 0x1a3435e80010c4a) (w 0x2c140c588bf10da 0x1ccc054867b1432 0x230c4608019112a 0x7642594025803a)) (q (w 0x37bc03581c2816b 0x22543a382a9003a 0x2d2035c001074a 0x22543818551076a) (w 0xb5434e8ac7160a 0xbac33d8a19050a 0x31609a8242816b 0x48c52e80e10591))) (q (q (w 0xc0437a86e30302 0x13412482570242 0x216c4ff818713ce 0x20fc0a88821018a) (w 0x1af4312801d016a 0x1c0c3a3868d0552 0xa1416a83a5112a 0x400c867b1432)) (q (w 0x1ac17582ed05ce 0x48c1b6804c818b 0x440708283022a 0x21fc42087f5023a) (w 0xae40c580b10592 0x225438187470e66 0x19ec50c828505aa 0x122058c2ed05ca)))) (q (q (q (w 0x2142012c02500ee 0x95c0858403069a 0xbb425983e3106a 0x22fc43b88c1004a) (w 0x4312801d10da 0x2864582868d0d7a 0x1ac012c0190cf6 0x208402f89fe8093)) (q (w 0x12418b818b0146 0x1b2c3aa80011bde 0x12601288950e8e 0x17e34084eb13dd) (w 0x2104201810b0fa1 0xb5444a87030372 0xbb433d8a19050a 0x1b1425a82c880d7))) (q (q (w 0x3140af90b910f6 0xae402f801100d6 0x286444a87470002 0xa1402482e50cf6) (w 0x17e00e8019004a 0x23fc1a0833d0db9 0x124176805f0162 0x400e8025050a)) (q (w 0x5c41c640258032 0x19fc2d189f9164a 0x415482b9004a 0x241200cc0b30032) (w 0x144a012c88b016a 0x1e5c12481d31dde 0x6ea012c0250ec2 0x1d5430381b31116)))))) (q (q (q (q (q (w 0xb5434e8ac70d96 0x9433d8a19050a 0x70c1a584fc804b 0x2c14365875506f2) (w 0xbac83540498cf6 0x62c054804905ce 0x230c43b88c11192 0x4312886d117e)) (q (w 0x19ec58288950e66 0x6f2024c01d0032 0x151a02fc8ff0162 0x1e04124814f0c56) (w 0xac433587f909ae 0x400c82b9118e 0x1ce0a7807280d7 0x1b2c3aa831500d5))) (q (q (w 0x1de00083a50032 0x42012c68d0049 0x9c41e984430aae 0x21c19f87811222) (w 0xa1400c80010572 0xa142008025010f 0x6431282b900ee 0x9600083a5003a)) (q (w 0x50400082790265 0xaaa03bc025007a 0x35408c8a79020e 0x7444a87470272) (w 0x1de03b80250282 0x2027c04f008d 0x1dc012814104f2 0x205c0a68780804b)))) (q (q (q (w 0xc84144866b09ae 0x1b2c3aa88c90092 0xbe2024c0250032 0x124028890b00be) (w 0x1ccc36587550572 0x7400c88950e8e 0x117414c4049804a 0x415c88770446)) (q (w 0x7400c867b160a 0x17e0248037004a 0x1fd402682830245 0x23fc0de833f0316) (w 0x46c028887f1216 0xdc02f828505aa 0x1c0c50c80250092 0x225433d87330e8e))) (q (q (w 0x2032012c01d0032 0x99c726404982aa 0x504027804d88de 0xe940264051874a) (w 0x94308806a809b 0x21c00086cb0eaa 0x51c085885080bf 0x1341748817106a)) (q (w 0xbbc06e406b8282 0x2254028806b067e 0x146000801900be 0x14240a4810b1089) (w 0x4028804d104e 0x2028c05f0282 0x27c02f803d0266 0x209a035c05f05de))))) (q (q (q (q (w 0x9241288e4d08de 0x231c48889090f06 0x17c0a0805100d6 0x94308801d0032) (w 0x43c18140518002 0x3a84275811f0782 0x19fc30882690192 0x1d84423405f8b46)) (q (w 0x70c27f82ed106a 0x416402f82490516 0xae42ac849b075a 0x6401287f100a2) (w 0x416202fc001003a 0x1fc402f81410936 0x9400c801d00a2 0x52442040018002))) (q (q (w 0x7c37140199046 0x960008455003b 0x14648583e50ec1 0x115416084990525) (w 0xe4c0b1405f8112 0x205c3bc806c80d7 0x156416b406d918a 0x36c3a7884e80ef)) (q (w 0x17042f082be810f 0x117421f844107ce 0x9602f8024813f 0x3ba02fc45d00c1) (w 0x2b409540619012 0x22dc34b87128153 0x86c45988090792 0x2c60128001114a)))) (q (q (q (w 0x230c483806111fd 0xac36587c311ee 0x1fba030c8950e66 0x1b457a83db030e) (w 0x4f486b8adb02aa 0x2ce78a906880db 0x1b407880eb0582 0x94058895b000e)) (q (w 0x94c0c3838a80db 0x9403688c7121a 0x2304054886e80db 0x8144aa81df117e) (w 0xf6c29080610542 0x34457a822d1f2a 0x1b4032807b00fe 0x9444a87330102))) (q (q (w 0x1db2030c0b1078a 0x62036c06500f6 0x4f462480f10b9a 0x27ac3c840a98282) (w 0x2a60a080a900fe 0x21ba05aca3f00c1 0x2d403f806d13d6 0x225439981410152)) (q (w 0x9404080b100c2 0x2c403081411906 0xe7c043805e80c3 0x1d5445280610c26) (w 0x4aa02fc0010d96 0x2b4116822f03b6 0x21ac12883390676 0x1ec03f88150ea2))))))) (q (q (q (q (q (q (w 0x1d54399805f00ca 0x22b445286cb112a 0x17e0128001115e 0x388419b84c1116d) (w 0x22da043c8150ea2 0x184c04382df011e 0x21e7bb86cb0eaa 0x184c5e98fdf1629)) (q (w 0x21c7eb88b108ba 0x1a7402f8ac71eee 0x1840128001114a 0x1c086882e80bf) (w 0x42c0a7844313d6 0x184c43b809e810f 0x1e02047c0611186 0x9443bc84030d2e))) (q (q (w 0x1fc52a80870e02 0x1084463845d011e 0x2b1c36580610c26 0x17c01280810d3a) (w 0x256c7298aea811f 0x184c22e83c70882 0x27e02f808100c2 0xbfc0848701101d)) (q (w 0x209a056c6cb0eaa 0x42f2058cf9515c6 0x2c404380ad046e 0x19403d807f08ba) (w 0x2254399808f013e 0x17c03086130d96 0x17a03fc0250102 0x18202fc07f078a)))) (q (q (q (w 0x1fe02f81410332 0x152469883a31a95 0x1fc22e89770aee 0x184c02f8141007a) (w 0x102c398405f80c2 0x195434980ed030a 0xc743cd87bf02fe 0x1ccc50c81950df6)) (q (w 0xcec17e87550f86 0x1b2c44a867b0672 0x18612988a10792 0xf2439983390575) (w 0x1fe12988951142 0x17a043c2fb1089 0x36c726408fa056 0x61c051845d0492))) (q (q (w 0x213c19e88a11166 0x9400088a5073e 0x23e047805f0c3a 0x94472681530091) (w 0x1b2c201810d0492 0x27ac4e688888093 0x23c10d81411906 0x228202fc00100be)) (q (w 0x23e1cf884f067a 0x24c2ac80410759 0x1ec40b68d068083 0x1174341842112ca) (w 0x44c2b2884e813f 0x3f5c4588253030e 0x445988790856 0x3dbc3c840ad804a))))) (q (q (q (q (w 0x425419481dd00ca 0xf241728f2d0302 0x1a0c1e282c1022e 0x225439980ad060a) (w 0x2c6040805f004a 0x4fc07882c109cd 0x2254399803500da 0x20405683c5004a)) (q (w 0x1cec0328f6e806b 0x31630e8864816b 0x94c07880b51129 0x405688a4816b) (w 0xb043e440818102 0x23140d182e5016a 0x20434183c5004a 0xd4058808180be))) (q (q (w 0x55461740358102 0x213c4bb833d0806 0x9400088a50126 0x27c01a805f00e6) (w 0x22ca01ac03500be 0x20600088a5011e 0x17c01a80c5004a 0xcf420c807e811f)) (q (w 0x44328040813f 0x1084010861d004a 0x86047805f006a 0x315201ac30b1e31) (w 0x1b409d40418d06 0x320c44a87330152 0x86c03c80410282 0x9402f80210002)))) (q (q (q (w 0x17c010814104f2 0x3ec30281fe8043 0x8407d8cf70342 0x8425788ba804b) (w 0x3adc57a873a8083 0x17e07d868900ca 0xfc041807d02d5 0x10403f403f8392)) (q (w 0x237443988bb0002 0xaf445b40418042 0x144419e84bf1452 0x213c2c787c30fe6) (w 0x22bc45a86cb0132 0x2294459839f0126 0x92036c0210002 0x8430280258d12))) (q (q (w 0x2324754877880f3 0x8446380d7039e 0x23943268838811f 0x163c32680ae8133) (w 0x2b60d488608153 0x262057c101104e 0x2c628d88010152 0x32c2018109037d)) (q (w 0x1b2c3aa80670f02 0x2c4326883e816b 0x2bc05a851b1002 0x1f0c0038b830262) (w 0x1b403c808f0d96 0x2a441f40af8042 0x97c0c340a98c9a 0x264054882710c2)))))) (q (q (q (q (q (w 0x146c0718153029e 0x1982054c6cb0f86 0x1f4c26288e719ea 0x2c634f87a30b1e) (w 0x2c441380a71221 0x2bc054818f00a2 0x1e40038021011e 0x205a053c0b700da)) (q (w 0x231c45d88c1039a 0xcc3b140a98042 0x1d8a057c0052192 0x1424882450106) (w 0x70c17282968163 0x7ac05882490f3e 0x8aa058c005096e 0x2c406a80eb207e))) (q (q (w 0x2bc48386c50302 0x1b403c80070536 0x2434480802111c6 0x1034611406d814e) (w 0xe3c2a18d1d09be 0x19ec50c84eb081e 0x146c14088b6814f 0x29c3aa87f30a22)) (q (w 0x23445288790d96 0x427580790d02 0x19b2046c06d0042 0x100c0c8820d05ea) (w 0x113c03482730386 0x2dc41a881704be 0x15a42c685930ae6 0xe741a2870b10ee)))) (q (q (q (w 0x22fc45288bb0d06 0x283c010800110da 0x1a634f87a30ef6 0xd143a7887907f5) (w 0x22a400f884f073a 0x84000839f0126 0x22543ae869f0f46 0x26c0a780e2814f)) (q (w 0x97c3b0840311ce 0x4b204dc0211036 0xffc2a486670726 0x2be0a7851d084e) (w 0x113c2468f6f0029 0x10941dd804500ca 0xf9c1c78601056a 0x2484035850d0f4a))) (q (q (w 0x49434f877b0a36 0x1c1ce8683068a 0x18a410940458042 0x207c40788290b22) (w 0x97412c825f0ad2 0x1e0402884030aa2 0x6d41ce80af008a 0x1a0c1a280b70136)) (q (w 0x1e8c0038069014e 0x1b2c3f9869f0f6a 0x116010806d011a 0x2bc12f89ff0805) (w 0x11445780b71042 0xeaa022c0210002 0x367c14e405181ee 0x155426b8c6105ca))))) (q (q (q (q (w 0x6042c680b101aa 0x241c02e86c50ad2 0x1d8c1f6829b00fa 0x1a7c02880070f46) (w 0x144808683004a 0x403680451166 0x3dc29640258042 0x166c2638319008b)) (q (w 0x2040124051829e 0x139c2dd80b280bb 0x419c3b3800710de 0x5544f58b5520da) (w 0x41c2034c02500ba 0xc468f90d70fde 0x1a2402f84d50e76 0x174010860501f6))) (q (q (w 0xc6172802515ea 0x239401183cf0135 0x1f0c57a81c30ec2 0x94290833d0d96) (w 0xf82011c08f0042 0x8405788610fa6 0x63c1e7835880bf 0x4011805f1206)) (q (w 0x1b2c3e1876100ba 0xa8434f87a3134e 0xcf401880070676 0x9457a81c30a42) (w 0x12a2011c08f112a 0x1a42908023015e 0x8e012805d0042 0x5544f58b5502b1)))) (q (q (q (w 0x143402b808a8063 0x53c28e813b075e 0x1d8c04283c880bf 0x419c417816702d6) (w 0x5543d089eb16aa 0x59c07d90c880d3 0x282c79682dd005a 0x2e24182886508a2)) (q (w 0x2bc17283370f02 0x1a41f483db0a42 0x9401080230d06 0xb2c771402380ba) (w 0xf243c082e5134a 0x1d02012c15b1142 0x3c7c7db83950a4a 0x1da016c14f0a5e))) (q (q (w 0x1763438385068a 0x213c19e80b705b5 0x445288b3073e 0x1a402e802280d3) (w 0x1741f8802280bb 0x400a034c08100bb 0xf241508061010e 0xcec404867b1432)) (q (w 0xd4c03f831d03ba 0x2284129869f141e 0x269c01586670ef2 0x158c00083c90d3e) (w 0x18602e80690046 0x217c62481091085 0x1ae0aa907500e2 0x2bd431d8c710589))))))))) (q (q (q (q (q (q (q (q (w 0x1b646280210046 0x554833806b0ec5 0x2314365875500da 0x174030890d000a) (w 0x554012406180d2 0xd4c04f88a0804b 0x1c634f8a0f04a6 0x5e40b80171185)) (q (w 0xb41d0804100e2 0xf2419b82e5004a 0x158c000802b1142 0x1df401180690d0e) (w 0x1a7c4d38a0f0786 0x8e010805d00c2 0x5548338b7b0ec5 0x1a4011800500da))) (q (q (w 0x5c45d402380ba 0x11143bf40178042 0x146c65585490bc2 0x252012c141057a) (w 0x50437080cd13d6 0xc400080230436 0x2a3c34f8a0f004a 0x8c10d814120ce)) (q (w 0x8a012c0b70002 0x199c10d402d8a7a 0x3fba020c0010046 0x176484884105fe) (w 0x10402e8c2b12a9 0x1d54015802d0732 0x8434f86cb134e 0x2dc12980230282)))) (q (q (q (w 0x83c01c4025804a 0x252016c0670057 0xb402d859b098e 0x11401280210056) (w 0x4011821b0282 0x131c3b3402d8896 0x6402d87a70b36 0x14f4027833f0cce)) (q (w 0x11434f8a0f0152 0x4011821b0282 0x1ca2016c025005a 0x20fc40688390b1e) (w 0x10402387c105fe 0x1dec3aa80a92112 0xac34f86cb141e 0x2bd40118021006e))) (q (q (w 0x442022c02d004a 0x3ac6248cbd00ca 0x11c19f87a6809f 0x422402780190072) (w 0x283c4d3877b002e 0xdc0a0869f112a 0x8c01080010436 0x94016804515ea)) (q (w 0x6434380308033 0x9600080230436 0x27ac02d80eb007d 0xb6343814100a2) (w 0xde011803d2191 0xdc00b81dd00b9 0xc6409d8065045a 0x1d5402d80390b36))))) (q (q (q (q (w 0x1b2c50789a70ef6 0x1a1c0a08cfb0d3e 0x640168af50042 0x9401180010436) (w 0x2f403540178082 0x23140a090670ec6 0x8c10d8005121a 0x2a9463140198002)) (q (w 0x8c10d81410032 0x279400bc0170002 0x9634180348033 0x410d8019015d) (w 0x9402d80210046 0x86c0a080170032 0x100a00bc0010046 0x5a00cc0a313fa))) (q (q (w 0x16b4280402384da 0x2d4477b83670a36 0x1a04275801708fa 0x400e40258b66) (w 0xb6200ec017074a 0x424420402d84ee 0x217201ac8c310ba 0x215201bc8230e12)) (q (w 0xb201cc81b0e12 0xcf43a7832305ca 0xc6c410880f0aa2 0x1d5401b81dd0072) (w 0x225438187330d96 0xb6010869f0f46 0xde41c85b71035 0x1e043b38049000d)))) (q (q (q (w 0x27ac5aa8b310dc2 0x419401885b11876 0x5c237854b009a 0x152c049815520ce) (w 0x5c000815508de 0xe7c38983608063 0x15a201cc001114a 0x15443c3874f0d32)) (q (w 0x20d441f882b073a 0xd4239864d0132 0x1a24169850b000e 0x843a1851b082e) (w 0x5c11b80390262 0x1a7c3d186cb0eaa 0x17c201fc3c30f1a 0x1c7433e8515077a))) (q (q (w 0x8f412b865d04aa 0x20e44068847000e 0x1e441e883f105a 0xbf417f87790fde) (w 0x28c201801905ee 0x1fcc3d1803f0f02 0x4365869f0eaa 0x4c401886250042)) (q (w 0xfe00b82370072 0x203419b81dd0dd1 0x125c3268b89106a 0xd41dc8c51000e) (w 0x146c63282d30a16 0xdc01c81311016 0xfc00b82370062 0xd636587550042)))))) (q (q (q (q (q (w 0x28c20182ff07e5 0x4c401880350f02 0xd600b8237007e 0x121c48482f30601) (w 0x240c00b83a505a6 0x82c2248e5a806f 0x3c409f82d900ca 0x4324101876704ee)) (q (w 0x5c31285b90066 0x84472888711f6 0x1c0c46386cb0fe6 0x1a7c3d1877b112a) (w 0x113472d4033800e 0x15443628c01044e 0xdc48880331212 0x1bec003839d0f5a))) (q (q (w 0xb9417a80791206 0x1e8c124825b04ae 0x6a405180190ef6 0x221c47d86250d3e) (w 0xc4413802111ca 0x218419e83a5108a 0x5c11b80390262 0x2b200cc035118e)) (q (w 0x209c00c813104a2 0x660188035118e 0x2232018c237002d 0x1e043f689eb16aa) (w 0x50483285110a36 0x16c00b80010436 0xc609880190062 0x5c833823700b5)))) (q (q (q (w 0xce000821b0282 0x21840a282371089 0x6409880330062 0x1cc00b4019802e) (w 0x8c00e40318032 0x5547f6401d8032 0xcf42018251102a 0x229410d8093109e)) (q (w 0x7401880170002 0x12e415684c28047 0x1a0c00b81c50d6a 0x6407d80248067) (w 0x121469f40258046 0x1b8c4d884f509f6 0x6400b86830a36 0xb426b84ba806b))) (q (q (w 0x206c40b8033073a 0x28c12882e51042 0x1c01a87810806 0x279462c83e9004a) (w 0x8c3418031002e 0x7400c83c30f1a 0x5c00c806f0042 0xcf40a182ae800f)) (q (w 0x44528093109e 0x31940034001802e 0xc40038001002e 0x5c00c806f0032) (w 0x142a003ccdf0003 0x1c19980c30da2 0x11ec1ba40178002 0x660008d8b066a))))) (q (q (q (q (w 0x200ec1ef0001 0x7d4000402183f2 0x9619780008047 0x2016c3330001) (w 0xcd400040318662 0x6e00d80008067 0x201ac1f30001 0x11ec000403788be)) (q (w 0xfe51380008073 0x2020cdbb0001 0x5cc00040459d9e 0x12651e8000808f) (w 0x2026c4950001 0x1324000404f9fa2 0x176265800080a3 0x2030d0ab0001))) (q (q (w 0x402c000406789ba 0x1ae152800080d3 0x2036c4e10001 0x35e4000406f89de) (w 0x1de282800080e3 0x203cc2b30001 0x7b4000407f9356 0x21e1af80008103)) (q (w 0x2046d0770001 0xb84000408f859a 0x25614680008127 0x204cc49d0001) (w 0x854000409b9d1e 0x29e2948000813f 0x2054cd8b0001 0x432c00040ad8a06)))) (q (q (q (w 0x2c61bd8000815f 0x2059c52b0001 0x2fc00040b582f2 0x2e605c8000817f) (w 0x292000c89d0001 0x194a052c45508b6 0x31643c88b71afa 0x143c2718433036d)) (q (w 0x30c21c8013014a 0x1c00c80a90066 0x105462840a5816a 0x16bc82086450a1a) (w 0x30cc02780131526 0x10ba009c031074a 0x1b8a027c0bf0d16 0x646278e250476))) (q (q (w 0xd1401c804f1446 0x1432027c0bf0d16 0x3bda054c51b031a 0x1bb2063cb51122a) (w 0xe7c42788b706a2 0x2baa05ec0bd0193 0x3892065c44712ca 0x645118c4f0476)) (q (w 0xe405f86e3085e 0x1d4c2188762819b 0x194041848f10ea 0x20e263813b1daa) (w 0x1bc09880171b95 0x2a9c20f807900ee 0x5e011804f068a 0x12c41eb83a90099))))))) (q (q (q (q (q (q (w 0x27b44ce8b350956 0xa4c01780470a16 0x2ec22a80890a0e 0x8dc0414023809e) (w 0x5c05f801102a6 0x1bb419581be805f 0x30c0028031066e 0x3345118c4f003e)) (q (w 0x22543ae80b70072 0x38dc26d4005817e 0xbc002401f817e 0x31a002c0170046) (w 0x4c11a8e7f0d4e 0x313c0618e250902 0xe9405a8743014a 0x7c511804f017e))) (q (q (w 0x4e0118017005e 0x4c0414005800a 0x50400b80bf0022 0x3f1a002c023000a) (w 0x86401f40118d12 0x3504033805b05ca 0x199c01a90790166 0x4e0028519016e)) (q (w 0xcdc01640178066 0x8fc0a082490806 0x136c03e84c705a2 0x146400980170002) (w 0x115c0224005800a 0x902009c0890526 0xb41a282170af6 0x2e404d8385014e)))) (q (q (q (w 0x6c0098019017e 0xe1405f80b902fa 0x6bc05c4017800a 0x5f40098019017e) (w 0x2fc05c801b070a 0x142938017000a 0x1a7c4d3822c800b 0x5e1d3802c8027)) (q (w 0x177200cc0650025 0x37d200dc3fd0042 0x8400d802d043a 0xc240ce401b99a2) (w 0x6ac0bd80a0803f 0x1b2011c0930946 0xbe00282c10002 0x22a01ac169000d))) (q (q (w 0xe609d8139004e 0x140458dd5027d 0x2640e98018807f 0x11e19b8019805a) (w 0x1c14a817d03f9 0x372401a404d80da 0x13e04780050116 0x20aa023c0470805)) (q (w 0xbb442388430cca 0x5ac01240678ed6 0x23c01a406f82d2 0x1de12883b0806b) (w 0x23203cc6110251 0xb0a03ec0e5059e 0x9441b682770762 0x1d4419b80190062))))) (q (q (q (q (w 0x205444a87470eba 0x343c5888251020a 0x13401b80f3008e 0x142ac847f0582) (w 0xc60fe802c8033 0x141608dd500d9 0x1bc128820080db 0x25a00ac005002a)) (q (w 0x154003406f810e 0x1d603a813a80ab 0xd202ac0550099 0x20e6878cd11d66) (w 0xd402781551bb1 0x316400d8f24809f 0x13c34480fb13b2 0x129c58c80830a36))) (q (q (w 0x8e4045401b9706 0x20e71280c1009f 0x5ec56b826f0085 0x1744031804395e6) (w 0xcc035801d0b9e 0x279477181391baa 0xe444f68b8302aa 0xd4041850f0ae2)) (q (w 0x226002801b2192 0x173c2e88247008d 0xfc01c80330a7e 0x20c287850b0112) (w 0x6c8648005006a 0x41e4027813e807f 0x432401f80010066 0xca00dc0050036)))) (q (q (q (w 0x2dec09c800120f2 0x5a4019403f82aa 0x22c09f404f8002 0x22c0ad807c8107) (w 0x367c0028035011e 0x1482044c01b1a82 0x13c010807f18b2 0xcdc04489eb007e)) (q (w 0x6c0a780691a82 0x554697401b800a 0x3d457a804680d3 0x18640028c550d02) (w 0x17ec6e5404780d2 0xcc0168f91002e 0x1dc11840178c32 0x11c00b81d30026))) (q (q (w 0x1a400288950e66 0x4fc032830f151e 0x39447e7401781e6 0x31543458b870092) (w 0xe0c4ce813900d6 0x31ac37780c3015a 0xd430c8aed07f2 0x6c01a80171f52)) (q (w 0x350405d807c802f 0x5e00d8035002e 0xb61838c71151d 0x3d4009caf50025) (w 0x74c032805d00d6 0xcc7b7859b01e2 0xb40008061009e 0x1864034801710ca)))))) (q (q (q (q (q (w 0x3d3a00bc0050036 0x5c028800700b2 0xdac022401b800a 0x4e40ba816902ee) (w 0x2f7a016c15516f6 0x1a042808b331e3e 0x1d74033404589d6 0x1457a8895017a)) (q (w 0x28c1fb8828808f 0x13e17280498e02 0xd9c5ed84630b56 0x11c0d3804b1a0e) (w 0x5c2ac868109d6 0x11e00d802d000a 0x31416387010761 0x16406a850f08e6))) (q (q (w 0x1340038c69027e 0x286444a874700aa 0x1d743b580050cf6 0xb40238713112a) (w 0x6e00d8005002e 0x1c041e481e11049 0x53c1cf844305da 0x6e00280ab0036)) (q (w 0xb657a80670191 0x6c07f806f027d 0x20a00dc005002e 0x3764079804782aa) (w 0x21c00d404b801e 0x3d3a00dc005002e 0x12c07d89db00ae 0x15d4433405192b6)))) (q (q (q (w 0x49a022c689008a 0x134c02286390422 0x1a2407d84eb0b66 0x1dda022c95b1d6e) (w 0x2254024873b05fe 0x19475b8051008a 0x1a244ad804b1a82 0x92022c0ab01f6)) (q (w 0x59c41780850432 0x600d800102d2 0x16bc0e08b511291 0x114404982cb13de) (w 0x1a0c432801f0612 0x18d4369401f800a 0x2b2c24985430dc6 0x146c3d2813f00fe))) (q (q (w 0x27c03784e913da 0x20742db883a8097 0x202c025405191e2 0x14040801f21b2) (w 0x254012401f96f6 0x1b7c03281d3027e 0xb940498181045e 0x14840e18733066e)) (q (w 0x8a012caf5112a 0x940398079009e 0x2ba011c0050ab2 0x12e5bd8521066e) (w 0x94440682ff104d 0x1f8c1b48049099a 0x3d8c366404f8d96 0x13c06a88471222))))) (q (q (q (q (w 0x144037805f027e 0x124027803a80b3 0x12c63280588077 0x45bd801f0046) (w 0x1400b801b008a 0x27ac07880468003 0x1400d8001001e 0x1a400b80188003)) (q (w 0x41cc00a400f8002 0x4034800f01fe 0x1401b89ec801f 0x32a007c00f002e) (w 0x1405d802d075a 0x3c00080690ab2 0x5600b88950eba 0x2bd445184591c99))) (q (q (w 0x124196814f0492 0x108400280150e26 0xbc007800100d2 0x40a000c0170002) (w 0x122007c68109d6 0x2c64267847d0152 0x3afc001809d1706 0x14004804d1a82)) (q (w 0x4fc007800b000e 0x4fc007871301f2 0x1d2001c00101f2 0x2bd413a401582aa) (w 0x17dc5c18898802f 0x94438340198122 0x5c00c82750092 0x240028039029e)))) (q (q (q (w 0x1c0e98be7002a 0x2c0b780010016 0x1402680030002 0x5e000800b0012) (w 0xcb200ccaf50659 0x2aec0068e8d0492 0x1b8c2fb851b0d16 0x5c00180190c1e)) (q (w 0x540058007003a 0x122003c0050002 0xe40a780070e26 0x5c00a8009000a) (w 0x4005816f0002 0x24002804d0006 0x92001c0010016 0x3c037868318b2))) (q (q (w 0x3dc09f90e1002a 0x1475e80b0800f 0x146c07e400d827e 0xec028400f93da) (w 0x2c004800d001e 0x3dc6a090e1002a 0x140008003000e 0x2cb46e580308017)) (q (w 0x2c400882e301b2 0x350400a80090d12 0x1bc07b813f0052 0x438409f80070016) (w 0x14000800301ee 0x3a401a80548003 0x54c09d8b850272 0x4001c0050cce)))))))) (q (q (q (q (w 0x20fc0a2885a8003 0x140ad8be702ba 0xfc10d800300ca 0x2dec6ea803303a6) (w 0x50409c813b004e 0x50427840078002 0x11ac02140098002 0x18c1b585d10b9e)) (q (w 0x2e0c098850f0ae2 0x74020803d000a 0x3045bd8dd50066 0x9c01f80070a72) (w 0x40a081390276 0x1ec03780090006 0x50409d803d000a 0xe4c06740038002))) (q (q (w 0xac02d8df50c1a 0x177404a8c59043a 0x14c02b8aa500fe 0x22c047802100e2) (w 0x4e409d8027000a 0x40a080410006 0x2ec61a883e800f 0x5a44eb800317ce)) (q (w 0x74c83c821b02ba 0x9c4e68dd50066 0x4ec0328139000e 0x2600280010282) (w 0xf7c2f585cf0c85 0x11744bb8bc307aa 0x5a44eb80090026 0x27346ea803303a6)))) (q (q (w 0xf400280070c32 0x4e409d802700ca 0xe00180010282 0x4ec01e806f0009) (w 0x1600180010282 0x4e409d802700d9 0xc0008141000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h31 h32 h55 h57 h59 h61 h77 h79 h95 h96 h97 h109 h111 h112 h114 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u48 := (R u112 Z2435 112)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2518769 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,Z1905,Z2793⟩,⟨⟨Z342,Z4008,Z342,Z342⟩,(R u57 Z1245 57),(R u109 Z2097 109),(R u127 Z3050 127)⟩,⟨⟨Z565,Z4154,Z565,Z565⟩,Z1414,Z2269,Z3335⟩,⟨Z917,(R u34 (R u1 Z1666 1) 34),Z2641,Z3697⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3912,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z1958,(R u127 Z2852 127)⟩,⟨⟨Z384,Z4032,Z384,Z384⟩,(R u18 Z1299 18),(R u98 Z2160 98),(R Z3096 u59 59)⟩,⟨Z624,Z1464,(R u109 Z2362 109),Z3505⟩,⟨Z961,Z1765,Z2673,Z3787⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3935,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1177 u95 95),(R Z2009 u111 111),Z2904⟩,⟨⟨(R u65 Z447 65),Z4059,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,Z2199,Z3197⟩,⟨Z777,Z1506,(R u112 Z2479 112),Z3575⟩,⟨(R u82 Z997 82),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3823⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3959,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1205,Z2047,(R u57 Z2969 57)⟩,⟨⟨Z532,Z4109,Z532,Z532⟩,(R Z1392 u95 95),Z2243,(R u127 Z3257 127)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1545,(R u34 (R u18 Z2561 18) 34),Z3632⟩,⟨Z1043,(R u98 Z1840 98),Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1087 18),(R u34 Z1916 34),(R Z2802 u114 114)⟩,⟨⟨(R u79 Z346 79),Z4014,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1254 57),(R u34 Z2119 34),(R u127 Z3063 127)⟩,⟨⟨Z575,Z4160,Z575,Z575⟩,Z1429,(R (R u109 (R Z2324 u77 77) 109) u111 111),Z3395⟩,⟨Z934,(R u34 Z1716 34),Z2645,Z3719⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3917,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,(R Z1982 u55 55),Z2872⟩,⟨⟨Z403,Z4038,Z403,Z403⟩,(R u82 Z1319 82),Z2171,Z3111⟩,⟨Z713,(R (R Z1473 u31 31) u61 61),(R u112 Z2367 112),Z3536⟩,⟨Z965,Z1777,Z2681,Z3794⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3941,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,Z2015,(R Z2910 u128 128)⟩,⟨⟨Z475,Z4064,Z475,Z475⟩,(R (R Z1367 u31 31) u59 59),Z2212,(R Z3201 u61 61)⟩,⟨(R u32 Z794 32),(R u32 Z1512 32),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3589⟩,⟨(R u82 Z1007 82),(R u34 Z1801 34),Z2729,Z3829⟩⟩,⟨⟨⟨Z307,Z3983,Z307,Z307⟩,Z1224,(R u112 Z2054 112),Z2977⟩,⟨⟨(R u79 Z543 79),Z4116,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1398,(R u112 Z2254 112),(R u63 (R u32 Z3268 32) 63)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1550 u96 96),(R (R Z2615 u55 55) u59 59),Z3641⟩,⟨Z1051,Z1855,Z2761,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3899,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),(R u98 Z1932 98),(R u127 Z2837 127)⟩,⟨⟨Z362,Z4018,Z362,Z362⟩,Z1273,(R u34 Z2134 34),Z3085⟩,⟨⟨Z598,Z4167,Z598,Z598⟩,(R Z1441 u96 96),Z2329,Z3488⟩,⟨Z938,(R u98 Z1736 98),Z2653,Z3753⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3922,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),Z1987,(R Z2883 u55 55)⟩,⟨⟨(R u1 Z420 1),Z4045,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1329 82),Z2177,(R Z3118 u128 128)⟩,⟨(R Z721 u77 77),(R (R (R Z1496 u77 77) u95 95) u125 125),(R u112 Z2371 112),Z3542⟩,⟨Z970,Z1781,(R Z2695 u114 114),Z3803⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3945,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u32 Z1190 32),(R u112 Z2039 112),(R u57 Z2922 57)⟩,⟨⟨(R Z510 u66 66),Z4091,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1381,(R Z2219 u111 111),Z3223⟩,⟨(R u79 Z808 79),(R u32 Z1516 32),(R u57 Z2499 57),Z3602⟩,⟨Z1021,(R u34 Z1813 34),Z2742,Z3835⟩⟩,⟨⟨⟨(R u79 Z328 79),Z3989,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1232 u96 96),Z2060,Z3004⟩,⟨⟨(R u79 Z550 79),Z4122,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1403,Z2258,Z3317⟩,⟨(R u18 (R Z900 u2 2) 18),(R u32 Z1620 32),Z2622,Z3665⟩,⟨Z1059,(R u109 Z1880 109),Z2776,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3904,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R u98 Z1943 98),(R u127 Z2846 127)⟩,⟨⟨Z377,Z4026,Z377,Z377⟩,(R Z1287 u121 121),(R u98 Z2152 98),Z3091⟩,⟨Z614,(R Z1446 u96 96),(R u112 (R u109 Z2357 109) 112),Z3495⟩,⟨Z949,Z1751,Z2664,Z3773⟩⟩,⟨⟨⟨Z172,Z3928,Z172,Z172⟩,Z1167,Z2000,Z2891⟩,⟨⟨(R u65 Z434 65),Z4051,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,(R Z2193 u59 59),(R Z3122 u128 128)⟩,⟨(R (R (R u79 (R Z773 u77 77) 79) u95 95) u111 111),(R u32 Z1501 32),(R (R (R Z2404 u15 15) u45 45) u48 48),Z3564⟩,⟨(R u18 Z981 18),Z1792,Z2700,Z3810⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3953,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u32 Z1197 32),Z2043,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z520,Z4101,Z520,Z520⟩,(R Z1388 u95 95),Z2226,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u112 Z816 112),Z1533,(R (R (R Z2539 u97 97) u114 114) u121 121),Z3616⟩,⟨Z1032,(R u98 Z1836 98),Z2749,Z3841⟩⟩,⟨⟨⟨(R u79 Z334 79),Z3996,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1236,(R u57 Z2080 57),(R (R Z3013 u114 114) u121 121)⟩,⟨⟨(R u79 Z556 79),Z4145,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1410,Z2265,Z3327⟩,⟨(R u82 Z906 82),(R u32 (R Z1629 u31 31) 32),Z2629,Z3683⟩,⟨Z1069,(R u109 Z1892 109),Z2782,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z2794⟩,⟨⟨(R u79 Z343 79),Z4009,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1247,(R u109 Z2103 109),(R u127 Z3051 127)⟩,⟨⟨Z567,Z4156,Z567,Z567⟩,Z1423,Z2273,Z3339⟩,⟨Z922,(R u34 (R u1 Z1668 1) 34),Z2642,Z3706⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3913,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1130,Z1971,Z2855⟩,⟨⟨Z386,Z4033,Z386,Z386⟩,(R u18 Z1306 18),(R u98 Z2161 98),Z3099⟩,⟨Z626,(R (R Z1469 u31 31) u61 61),(R u109 Z2363 109),Z3517⟩,⟨Z962,Z1766,Z2678,Z3789⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3936,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1179 u95 95),(R Z2010 u111 111),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z452 65),Z4060,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1363 u31 31) u59 59),Z2200,(R Z3198 u61 61)⟩,⟨Z788,Z1508,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3577⟩,⟨(R u82 Z998 82),(R Z1798 u97 97),(R (R Z2722 u55 55) u61 61),Z3826⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3960,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1212,(R u112 Z2051 112),(R u57 Z2971 57)⟩,⟨⟨(R Z534 u15 15),Z4110,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1393 u95 95),(R u112 Z2250 112),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127) u128 128)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1546,Z2594,Z3633⟩,⟨Z1044,(R u98 Z1841 98),Z2755,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),(R u34 Z1917 34),(R Z2804 u114 114)⟩,⟨⟨Z349,Z4015,Z349,Z349⟩,Z1256,(R u34 Z2122 34),(R Z3068 u121 121)⟩,⟨⟨Z585,Z4161,Z585,Z585⟩,Z1430,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3399⟩,⟨Z935,(R u34 Z1719 34),Z2646,Z3721⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3918,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z1983 u55 55),Z2878⟩,⟨⟨Z405,Z4039,Z405,Z405⟩,(R u82 Z1322 82),Z2172,Z3112⟩,⟨Z716,Z1478,(R u112 Z2368 112),Z3538⟩,⟨Z966,Z1778,Z2682,Z3799⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3942,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1184 32),Z2017,(R Z2911 u128 128)⟩,⟨⟨Z495,Z4079,Z495,Z495⟩,Z1370,Z2216,Z3220⟩,⟨(R u79 Z804 79),(R u32 Z1513 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3591⟩,⟨(R u82 Z1009 82),(R u34 Z1802 34),Z2732,Z3830⟩⟩,⟨⟨⟨Z310,Z3984,Z310,Z310⟩,Z1227,(R u112 Z2055 112),Z2984⟩,⟨⟨(R u79 Z544 79),Z4118,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u32 Z1399 32),(R u112 Z2255 112),(R u63 Z3269 63)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1552 u96 96),(R (R Z2616 u55 55) u59 59),Z3644⟩,⟨Z1053,Z1868,Z2762,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),(R u98 Z1936 98),(R u127 Z2840 127)⟩,⟨⟨Z363,Z4020,Z363,Z363⟩,(R Z1283 u121 121),(R u98 Z2145 98),Z3086⟩,⟨Z608,(R Z1442 u96 96),Z2348,Z3489⟩,⟨Z940,(R u98 Z1739 98),Z2654,Z3756⟩⟩,⟨⟨⟨Z139,Z3923,Z139,Z139⟩,Z1156,Z1988,(R Z2884 u55 55)⟩,⟨⟨(R u1 Z421 1),Z4046,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1331 82),Z2183,(R Z3119 u128 128)⟩,⟨Z723,(R (R (R Z1497 u77 77) u95 95) u125 125),Z2374,Z3543⟩,⟨(R u18 Z971 18),Z1789,(R Z2696 u114 114),Z3805⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3947,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1191 32),Z2040,(R (R (R u57 Z2933 57) u59 59) u61 61)⟩,⟨⟨(R Z511 u66 66),Z4093,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1382,(R Z2221 u111 111),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u112 (R u79 Z810 79) 112),Z1519,Z2511,Z3613⟩,⟨Z1023,(R u98 Z1826 98),Z2745,Z3837⟩⟩,⟨⟨⟨Z330,Z3993,Z330,Z330⟩,(R Z1233 u96 96),Z2064,Z3007⟩,⟨⟨(R u79 Z551 79),Z4123,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1404,Z2259,Z3318⟩,⟨(R u82 Z901 82),(R u32 Z1623 32),Z2624,Z3670⟩,⟨Z1063,Z1881,Z2778,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3906,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R u98 Z1944 98),(R u127 Z2847 127)⟩,⟨⟨Z378,Z4028,Z378,Z378⟩,Z1288,(R u98 Z2154 98),(R Z3092 u59 59)⟩,⟨Z615,Z1447,(R u112 (R u109 Z2358 109) 112),Z3496⟩,⟨Z950,Z1752,Z2665,Z3774⟩⟩,⟨⟨⟨Z176,Z3929,Z176,Z176⟩,Z1171,(R Z2005 u111 111),Z2897⟩,⟨⟨(R u65 Z440 65),Z4053,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1343,(R Z2195 u59 59),(R Z3123 u128 128)⟩,⟨(R (R (R u79 (R Z774 u77 77) 79) u95 95) u111 111),(R u32 Z1502 32),(R u112 Z2472 112),Z3566⟩,⟨(R u18 Z983 18),(R Z1793 u97 97),Z2707,Z3813⟩⟩,⟨⟨⟨Z249,Z3955,Z249,Z249⟩,(R u32 Z1199 32),Z2044,Z2965⟩,⟨⟨Z521,Z4103,Z521,Z521⟩,(R Z1389 u95 95),Z2231,(R Z3229 u128 128)⟩,⟨(R u112 Z818 112),Z1534,(R u34 (R u18 Z2551 18) 34),Z3617⟩,⟨Z1037,(R u98 Z1837 98),(R Z2750 u125 125),Z3847⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4005,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1239 57),(R Z2086 u45 45),(R (R Z3015 u114 114) u121 121)⟩,⟨⟨(R u79 Z557 79),Z4149,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u32 Z1411 32),(R u112 Z2266 112),Z3328⟩,⟨(R u82 Z907 82),(R u32 (R Z1630 u31 31) 32),Z2635,Z3684⟩,⟨Z1070,(R u109 Z1893 109),Z2783,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1081 18),(R u34 Z1910 34),Z2795⟩,⟨⟨(R u79 Z344 79),Z4010,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1248 57),(R (R Z2114 u97 97) u121 121),(R u127 Z3061 127)⟩,⟨⟨Z572,Z4157,Z572,Z572⟩,Z1424,(R u109 Z2307 109),Z3341⟩,⟨Z924,(R u34 (R u1 Z1669 1) 34),Z2643,Z3716⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3914,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1132,(R Z1979 u55 55),Z2859⟩,⟨⟨Z387,Z4034,Z387,Z387⟩,Z1311,(R u98 Z2163 98),Z3100⟩,⟨Z671,(R (R Z1470 u31 31) u61 61),(R u109 Z2364 109),Z3521⟩,⟨Z963,Z1768,Z2679,Z3791⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3938,(R Z193 u66 66),(R Z193 u66 66)⟩,(R Z1180 u95 95),Z2011,(R Z2907 u128 128)⟩,⟨⟨(R Z455 u77 77),Z4061,(R Z455 u77 77),(R Z455 u77 77)⟩,(R (R Z1364 u31 31) u59 59),Z2210,(R Z3199 u61 61)⟩,⟨(R u32 Z789 32),Z1509,(R u112 (R Z2483 u111 111) 112),Z3578⟩,⟨(R u82 Z999 82),Z1799,(R (R Z2724 u55 55) u61 61),Z3827⟩⟩,⟨⟨⟨Z300,Z3981,Z300,Z300⟩,Z1215,(R u112 Z2052 112),(R u57 Z2972 57)⟩,⟨⟨(R u79 Z539 79),Z4112,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1394,Z2252,(R u63 Z3265 63)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1547 u96 96),Z2598,Z3635⟩,⟨Z1046,Z1850,Z2756,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),(R u34 Z1922 34),(R Z2805 u114 114)⟩,⟨⟨Z353,Z4016,Z353,Z353⟩,Z1262,(R u34 Z2125 34),Z3071⟩,⟨⟨Z595,Z4163,Z595,Z595⟩,Z1436,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3428⟩,⟨Z936,(R u34 (R Z1729 u2 2) 34),Z2647,Z3722⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3920,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z1984 u55 55),(R Z2880 u55 55)⟩,⟨⟨Z406,Z4042,Z406,Z406⟩,(R u82 Z1323 82),Z2174,Z3113⟩,⟨(R Z719 u77 77),(R (R Z1494 u77 77) u95 95),(R u112 Z2369 112),Z3539⟩,⟨Z967,Z1779,Z2690,Z3800⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3943,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1187 32),Z2018,(R u57 Z2920 57)⟩,⟨⟨(R Z507 u66 66),Z4081,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1371,(R Z2217 u111 111),Z3221⟩,⟨(R u79 Z805 79),(R u32 Z1514 32),(R (R u112 Z2487 112) u128 128),Z3593⟩,⟨(R u82 Z1011 82),(R u34 Z1810 34),Z2733,Z3832⟩⟩,⟨⟨⟨Z316,Z3985,Z316,Z316⟩,(R Z1229 u96 96),Z2056,Z2991⟩,⟨⟨(R u79 Z545 79),Z4119,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1400 32),(R u112 Z2256 112),(R u63 (R u32 Z3271 32) 63)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u32 Z1617 32),(R (R Z2619 u55 55) u59 59),Z3651⟩,⟨Z1057,(R Z1874 u45 45),Z2767,Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3901,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),(R u98 Z1937 98),(R u127 Z2841 127)⟩,⟨⟨Z374,Z4022,Z374,Z374⟩,(R Z1285 u121 121),(R u98 Z2148 98),Z3087⟩,⟨Z612,(R Z1443 u96 96),Z2349,Z3491⟩,⟨Z941,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655,Z3763⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z1158,Z1991,Z2888⟩,⟨⟨(R u1 Z424 1),Z4048,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1332 82),Z2185,(R Z3120 u128 128)⟩,⟨(R u79 Z755 79),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2375,Z3546⟩,⟨(R u18 Z972 18),Z1790,(R Z2697 u114 114),Z3806⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3949,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1192,Z2041,(R (R (R u57 Z2934 57) u59 59) u61 61)⟩,⟨⟨Z512,Z4095,Z512,Z512⟩,Z1383,(R Z2222 u111 111),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u112 (R u79 Z812 79) 112),Z1520,(R (R Z2537 u97 97) u114 114),Z3614⟩,⟨Z1025,(R u98 Z1827 98),(R Z2747 u125 125),Z3839⟩⟩,⟨⟨⟨(R u79 Z331 79),Z3994,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1234 u96 96),(R u57 Z2067 57),Z3010⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,(R u32 Z1406 32),(R u112 Z2261 112),Z3321⟩,⟨(R u82 Z902 82),(R u32 (R Z1627 u31 31) 32),Z2626,Z3680⟩,⟨Z1064,(R u109 Z1886 109),Z2779,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3907,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u98 Z1948 98),(R u127 Z2849 127)⟩,⟨⟨Z379,Z4029,Z379,Z379⟩,(R u18 Z1293 18),(R u98 Z2157 98),(R Z3093 u59 59)⟩,⟨Z616,Z1452,(R u112 (R u109 Z2359 109) 112),Z3498⟩,⟨Z952,Z1763,Z2670,Z3784⟩⟩,⟨⟨⟨Z184,Z3932,Z184,Z184⟩,Z1174,(R Z2006 u111 111),Z2898⟩,⟨⟨(R u65 Z441 65),Z4054,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1344,(R Z2196 u59 59),Z3177⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u32 Z1503 32),(R u112 Z2474 112),Z3572⟩,⟨(R u18 Z985 18),(R Z1794 u97 97),Z2710,Z3816⟩⟩,⟨⟨⟨Z261,Z3956,Z261,Z261⟩,(R u32 Z1200 32),(R u112 Z2045 112),(R u57 Z2966 57)⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R Z1390 u95 95),Z2233,(R u63 Z3235 63)⟩,⟨(R u112 Z821 112),Z1535,(R u34 (R u18 Z2557 18) 34),Z3619⟩,⟨Z1038,(R u98 Z1838 98),(R Z2751 u125 125),Z3848⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4006,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1241,(R u109 Z2091 109),(R (R Z3016 u114 114) u121 121)⟩,⟨⟨Z558,Z4151,Z558,Z558⟩,(R u32 Z1412 32),(R u112 Z2267 112),Z3331⟩,⟨(R u82 Z910 82),(R u32 (R Z1631 u31 31) 32),Z2636,Z3686⟩,⟨Z1072,(R u109 Z1898 109),Z2787,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3884,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1083 18),(R u34 Z1911 34),Z2799⟩,⟨⟨Z345,Z4013,Z345,Z345⟩,(R u57 Z1251 57),Z2117,(R u127 Z3062 127)⟩,⟨⟨Z574,Z4158,Z574,Z574⟩,Z1428,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3353⟩,⟨Z926,(R u34 Z1714 34),Z2644,Z3718⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3916,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R Z1981 u55 55),Z2871⟩,⟨⟨Z399,Z4036,Z399,Z399⟩,(R u82 Z1316 82),Z2170,Z3105⟩,⟨Z697,(R (R Z1471 u31 31) u61 61),(R u109 Z2365 109),Z3524⟩,⟨Z964,Z1770,Z2680,Z3793⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3939,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1181 u95 95),Z2014,(R Z2909 u128 128)⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,(R (R Z1366 u31 31) u59 59),Z2211,(R Z3200 u61 61)⟩,⟨(R u32 Z791 32),Z1510,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3579⟩,⟨(R u82 Z1000 82),(R u34 Z1800 34),(R (R Z2726 u55 55) u61 61),Z3828⟩⟩,⟨⟨⟨Z304,Z3982,Z304,Z304⟩,Z1218,Z2053,(R u57 Z2975 57)⟩,⟨⟨Z541,Z4113,Z541,Z541⟩,(R u32 Z1395 32),Z2253,(R u63 Z3266 63)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1549 u96 96),Z2604,Z3639⟩,⟨Z1048,Z1852,Z2757,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3896,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1095 18),(R u34 Z1924 34),(R u127 Z2834 127)⟩,⟨⟨Z361,Z4017,Z361,Z361⟩,Z1267,(R u34 Z2128 34),Z3083⟩,⟨⟨Z597,Z4164,Z597,Z597⟩,Z1440,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3452⟩,⟨Z937,(R u98 Z1735 98),Z2652,Z3724⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3921,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),Z1985,(R Z2881 u55 55)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2175,Z3117⟩,⟨(R Z720 u77 77),(R (R Z1495 u95 95) u125 125),(R u112 Z2370 112),Z3540⟩,⟨Z969,Z1780,Z2691,Z3801⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3944,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1189,Z2021,(R u57 Z2921 57)⟩,⟨⟨(R Z509 u66 66),Z4087,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1375,(R Z2218 u111 111),Z3222⟩,⟨(R u112 (R u79 Z807 79) 112),(R u32 Z1515 32),Z2488,Z3596⟩,⟨(R u82 Z1012 82),(R u34 Z1811 34),Z2736,Z3833⟩⟩,⟨⟨⟨Z319,Z3986,Z319,Z319⟩,(R Z1230 u96 96),(R u112 Z2057 112),Z3003⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,(R u32 Z1401 32),Z2257,(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u18 Z890 18),(R u32 Z1618 32),(R (R Z2620 u55 55) u59 59),Z3661⟩,⟨Z1058,(R Z1877 u45 45),Z2768,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3902,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1113 82),(R u98 Z1942 98),(R u127 Z2843 127)⟩,⟨⟨Z375,Z4023,Z375,Z375⟩,(R Z1286 u121 121),(R u98 Z2151 98),Z3088⟩,⟨Z613,(R Z1445 u96 96),(R u112 (R u109 Z2356 109) 112),Z3493⟩,⟨Z948,Z1746,Z2656,Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3926,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1161,Z1997,Z2889⟩,⟨⟨(R u1 Z426 1),Z4049,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1337,(R Z2191 u59 59),Z3121⟩,⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z1500,(R u63 Z2399 63),Z3555⟩,⟨(R u18 Z974 18),Z1791,(R Z2699 u114 114),Z3809⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3950,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u32 Z1196 32),(R u112 Z2042 112),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨Z515,Z4099,Z515,Z515⟩,Z1387,Z2223,(R (R Z3226 u125 125) u128 128)⟩,⟨Z814,Z1525,(R (R (R Z2538 u97 97) u114 114) u121 121),Z3615⟩,⟨Z1027,(R u98 Z1828 98),(R Z2748 u125 125),Z3840⟩⟩,⟨⟨⟨Z332,Z3995,Z332,Z332⟩,Z1235,(R u57 Z2074 57),(R (R Z3012 u114 114) u121 121)⟩,⟨⟨(R u79 Z555 79),Z4143,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u32 Z1407 32),(R u112 Z2262 112),Z3325⟩,⟨(R u82 Z903 82),(R u32 (R Z1628 u31 31) 32),Z2628,Z3682⟩,⟨Z1065,(R u109 Z1887 109),Z2781,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3910,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),(R u98 Z1949 98),(R u127 Z2850 127)⟩,⟨⟨Z383,Z4030,Z383,Z383⟩,(R u18 Z1297 18),(R u98 Z2158 98),(R Z3094 u59 59)⟩,⟨Z617,Z1455,(R u109 Z2361 109),Z3500⟩,⟨Z960,Z1764,Z2671,Z3786⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3934,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1176 u95 95),(R Z2008 u111 111),Z2901⟩,⟨⟨(R u65 Z446 65),Z4057,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1349,Z2198,Z3195⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u32 Z1504 32),(R u112 Z2476 112),Z3574⟩,⟨(R u18 Z986 18),(R Z1795 u97 97),Z2719,Z3817⟩⟩,⟨⟨⟨Z287,Z3957,Z287,Z287⟩,(R u32 Z1202 32),(R u112 Z2046 112),(R u57 Z2968 57)⟩,⟨⟨Z528,Z4108,Z528,Z528⟩,Z1391,Z2239,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1536,(R u34 (R u18 Z2560 18) 34),Z3620⟩,⟨Z1039,(R u98 Z1839 98),(R Z2752 u125 125),Z3849⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4007,(R u79 Z341 79),(R u79 Z341 79)⟩,(R u57 Z1242 57),Z2094,(R u127 Z3049 127)⟩,⟨⟨Z562,Z4153,Z562,Z562⟩,(R u32 Z1413 32),(R u112 Z2268 112),Z3333⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u34 (R u1 Z1663 1) 34),Z2640,Z3688⟩,⟨Z1074,(R Z1901 u97 97),Z2788,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
