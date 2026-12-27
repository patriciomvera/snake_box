import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1548349) (lf 3211559) (lf 9518817198302440800262)) (node (lf 1237015) (lf 114363102445710) (lf 3441021) (lf 1237015)) (node (lf 319523) (lf 6241869909) (lf 933918) (lf 319523)) (node (lf 3288719377) (lf 13429734148748914294828) (lf 16644874360) (lf 3288719377))) (node (node (lf 11208417415) (lf 614467) (lf 3375425) (lf 11208417415)) (node (lf 10268876937) (lf 123709085573321) (lf 113259361976336) (lf 10268876937)) (node (lf 56628540203047) (lf 6375989279) (lf 131953073193006) (lf 56628540203047)) (node (lf 32439284424723) (lf 132506722107568) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 17043571204107) (lf 1646791) (lf 3391835) (lf 17043571204107)) (node (lf 121508719730843) (lf 7852499029) (lf 10201374744) (lf 121508719730843)) (node (lf 8560118009301034123400) (lf 958565) (lf 1876026) (lf 8560118009301034123400)) (node (lf 1499191) (lf 136905574121656) (lf 1499191) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 14027432139) (lf 3285391) (lf 7674566190327676371080)) (node (lf 2214846489) (lf 2039961) (lf 131951865233436) (lf 2214846489)) (node (lf 15906250925) (lf 66527500755017) (lf 15435874394) (lf 15906250925)) (node (lf 3825639449) (lf 3547567) (lf 3825639449) (lf 3825639449)))) (node (node (node (lf 1204363) (lf 499771) (lf 3522863) (lf 1204363)) (node (lf 30238650327059) (lf 53331750412361) (lf 3408255) (lf 30238650327059)) (node (lf 1368227) (lf 6510321741) (lf 1335354) (lf 1368227)) (node (lf 7583703081) (lf 1974385) (lf 136355548954736) (lf 7583703081))) (node (node (lf 2885804043) (lf 1679561) (lf 3522881) (lf 2885804043)) (node (lf 50029859676187) (lf 132505178595473) (lf 131951059927056) (lf 50029859676187)) (node (lf 100617059360903) (lf 12986944728738600452128) (lf 113261912113206) (lf 100617059360903)) (node (lf 92487031301390908245950482) (lf 1666395641519816754) (lf 92487031301390908245950482) (lf 92487031301390908245950482))) (node (node (lf 43432789794827) (lf 1908937) (lf 3408225) (lf 43432789794827)) (node (lf 8117414157133615939724) (lf 2007253) (lf 10201481240) (lf 8117414157133615939724)) (node (lf 11745452171) (lf 2007269) (lf 16643981370) (lf 11745452171)) (node (lf 1396146674501730326) (lf 208914457788476) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 3422724115) (lf 14027432077) (lf 3391859) (lf 3422724115)) (node (lf 18143888220177) (lf 16711950537) (lf 1335326) (lf 18143888220177)) (node (lf 1360113478899417126) (lf 108807456308923179341512744) (lf 15033213024) (lf 1360113478899417126)) (node (lf 94300641405253634983526424) (lf 3162395) (lf 94300641405253634983526424) (lf 94300641405253634983526424)))) (node (node (node (lf 1006706695) (lf 499741) (lf 3424567) (lf 1006706695)) (node (lf 10268893331) (lf 62127843434513) (lf 3539327) (lf 10268893331)) (node (lf 10773348927599370633250) (lf 123709890928797) (lf 15033720928) (lf 10773348927599370633250)) (node (lf 132503030849709) (lf 62129454063665) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10403045515) (lf 1876173) (lf 3293509) (lf 10403045515)) (node (lf 32437673615371) (lf 132506252353737) (lf 10200793112) (lf 32437673615371)) (node (lf 3288670217) (lf 15101206689) (lf 131953610063926) (lf 3288670217)) (node (lf 3557187605) (lf 134705476960436) (lf 3557187605) (lf 3557187605))) (node (node (lf 96216999387271) (lf 12175256454401242972170) (lf 3539297) (lf 96216999387271)) (node (lf 10551960966121102983182) (lf 1843413) (lf 100066027552796) (lf 10551960966121102983182)) (node (lf 4094009387) (lf 1612345848116068390) (lf 13825163342) (lf 4094009387)) (node (lf 101167352037526) (lf 3195139) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 10403111059) (lf 1695823) (lf 3424633) (lf 10403111059)) (node (lf 2214797329) (lf 51133398212635) (lf 548894) (lf 2214797329)) (node (lf 97318524510351) (lf 8855486620552901755048) (lf 15033319520) (lf 97318524510351)) (node (lf 136901614297257) (lf 3440927) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 4764917767) (lf 175925887434784) (lf 3391803) (lf 4764917767)) (node (lf 12282159251) (lf 101553901283135817486237712) (lf 10939924496) (lf 12282159251)) (node (lf 1876141) (lf 6510338127) (lf 16643981347) (lf 1876141)) (node (lf 1080961228892078224) (lf 1657386792259289136) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 95118293082253) (lf 15503843527) (lf 3359055) (lf 95118293082253)) (node (lf 10403070090) (lf 8265082710607389065360) (lf 10201022488) (lf 10403070090)) (node (lf 12416589993) (lf 126459139874978) (lf 13825065018) (lf 12416589993)) (node (lf 12416622771) (lf 1693419988130267192) (lf 12416622771) (lf 12416622771))) (node (node (lf 927820697673220230) (lf 1679437) (lf 3424615) (lf 927820697673220230)) (node (lf 18144022470681) (lf 2040033) (lf 10469720092) (lf 18144022470681)) (node (lf 7315365933) (lf 127558852591782) (lf 136353267253326) (lf 7315365933)) (node (lf 3825655849) (lf 3350935) (lf 3825655849) (lf 3825655849))) (node (node (lf 14161240211) (lf 12322848423588720590862) (lf 3219847) (lf 14161240211)) (node (lf 123705863938201) (lf 1810525) (lf 827422) (lf 123705863938201)) (node (lf 96218677297294) (lf 129757540335786) (lf 16108003440) (lf 96218677297294)) (node (lf 1414163272303001642) (lf 3195173) (lf 1414163272303001642) (lf 1414163272303001642))))) (node (node (node (node (lf 1138823) (lf 4094124085) (lf 3244331) (lf 1138823)) (node (lf 17044108140563) (lf 113813011087502) (lf 3539325) (lf 17044108140563)) (node (lf 352291) (lf 6241869853) (lf 16643981342) (lf 352291)) (node (lf 7583703087) (lf 16175177933) (lf 131956831289446) (lf 7583703087))) (node (node (lf 84122371432583) (lf 680003) (lf 3408193) (lf 84122371432583)) (node (lf 6789122479188201341064) (lf 132505178595529) (lf 9664413712) (lf 6789122479188201341064)) (node (lf 88859811120682653817520134) (lf 53332555735073) (lf 11677876270) (lf 88859811120682653817520134)) (node (lf 63225878470707) (lf 1085497268139327664) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 17043571204103) (lf 15638012103) (lf 3490139) (lf 17043571204103)) (node (lf 6936696433977169445004) (lf 1745107) (lf 15369175064) (lf 6936696433977169445004)) (node (lf 1400875) (lf 1876195) (lf 15435874362) (lf 1400875)) (node (lf 31339772796951) (lf 208914994790492) (lf 31339772796951) (lf 31339772796951))) (node (node (lf 7674638256168252850312) (lf 14832738507) (lf 3375473) (lf 7674638256168252850312)) (node (lf 53328528793625) (lf 16711950549) (lf 10469916700) (lf 53328528793625)) (node (lf 1433647) (lf 66527500754985) (lf 16107044954) (lf 1433647)) (node (lf 8120639541) (lf 3383707) (lf 8120639541) (lf 8120639541)))) (node (node (node (lf 1335435) (lf 4094124061) (lf 3211569) (lf 1335435)) (node (lf 30238650327047) (lf 62127843434569) (lf 3441023) (lf 30238650327047)) (node (lf 1400995) (lf 53332555702301) (lf 737315) (lf 1400995)) (node (lf 7583703057) (lf 62129722695761) (lf 16643981426) (lf 7583703057))) (node (node (lf 2885902347) (lf 1745097) (lf 3547567) (lf 2885902347)) (node (lf 50031738724379) (lf 132506252353741) (lf 9664610320) (lf 50031738724379)) (node (lf 127005875364007) (lf 1585320401457250336) (lf 12214550582) (lf 127005875364007)) (node (lf 100617462112403) (lf 8121131123) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 43432789794823) (lf 1663051) (lf 3473761) (lf 43432789794823)) (node (lf 8117414157133615890572) (lf 1728711) (lf 136349643374616) (lf 8117414157133615890572)) (node (lf 783720904639398026) (lf 1892455) (lf 737347) (lf 783720904639398026)) (node (lf 1396146124410372118) (lf 3129438) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1812127763) (lf 15906611405) (lf 3424627) (lf 1812127763)) (node (lf 2214830105) (lf 15101141145) (lf 11677319198) (lf 2214830105)) (node (lf 1360113478899417102) (lf 136905372803303) (lf 15369764960) (lf 1360113478899417102)) (node (lf 101717107974297) (lf 3522845) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 1543626759) (lf 12685050028) (lf 3522871) (lf 1543626759)) (node (lf 100615582834823) (lf 62128917192781) (lf 83572547584016) (lf 100615582834823)) (node (lf 1482921) (lf 123709890863261) (lf 15436374118) (lf 1482921)) (node (lf 97318524493969) (lf 1657386792527921232) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 11476787339) (lf 125358554317000) (lf 3342661) (lf 11476787339)) (node (lf 50029859659787) (lf 123709085524113) (lf 10200834072) (lf 50029859659787)) (node (lf 7046832169) (lf 123709823778976) (lf 12214747190) (lf 7046832169)) (node (lf 4094107701) (lf 2039929) (lf 4094107701) (lf 4094107701))) (node (node (lf 113811198713999) (lf 13893214411) (lf 3162467) (lf 113811198713999)) (node (lf 10551960966121102950414) (lf 2040021) (lf 10469457948) (lf 10551960966121102950414)) (node (lf 3020251149) (lf 128108608643239) (lf 123159127523406) (lf 3020251149)) (node (lf 100617260679318) (lf 3260675) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 12013723795) (lf 44535523139599) (lf 3449251) (lf 12013723795)) (node (lf 6509830169) (lf 12765570287955625000986) (lf 13825064990) (lf 6509830169)) (node (lf 96768768688294) (lf 9150634525732254580904) (lf 136354475212896) (lf 96768768688294)) (node (lf 33539064422427) (lf 3490079) (lf 33539064422427) (lf 33539064422427)))) (node (node (node (lf 13355786375) (lf 175925887369248) (lf 3506491) (lf 13355786375)) (node (lf 12282159239) (lf 123709085573325) (lf 95667175669776) (lf 12282159239)) (node (lf 1876149) (lf 6510338079) (lf 16644333688) (lf 1876149)) (node (lf 1466419) (lf 132506990739664) (lf 1466419) (lf 1466419))) (node (node (lf 112710479126669) (lf 13893165191) (lf 3490127) (lf 112710479126669)) (node (lf 1286173) (lf 63228026200147) (lf 10201096216) (lf 1286173)) (node (lf 15637815465) (lf 827491) (lf 737338) (lf 15637815465)) (node (lf 16443154611) (lf 206716307144760) (lf 16443154611) (lf 16443154611))) (node (node (lf 927837190414786698) (lf 6241755211) (lf 3211625) (lf 927837190414786698)) (node (lf 18144022470673) (lf 1843353) (lf 123155772080156) (lf 18144022470673)) (node (lf 11879686315) (lf 127008761233574) (lf 15033172058) (lf 11879686315)) (node (lf 3825655833) (lf 3449251) (lf 3825655833) (lf 3825655833))) (node (node (lf 14161436819) (lf 12322848423038629232654) (lf 3375485) (lf 14161436819)) (node (lf 123705863938193) (lf 53332555817045) (lf 1875998) (lf 123705863938193)) (node (lf 1450033) (lf 1941613) (lf 933989) (lf 1450033)) (node (lf 1414163272303001626) (lf 3227941) (lf 1414163272303001626) (lf 1414163272303001626))))) (node (node (node (node (lf 1204359) (lf 4094124077) (lf 3309867) (lf 1204359)) (node (lf 17044108140551) (lf 1712209) (lf 3359103) (lf 17044108140551)) (node (lf 417827) (lf 6510321749) (lf 12215148598) (lf 417827)) (node (lf 3288702993) (lf 16175177901) (lf 15435972710) (lf 3288702993))) (node (node (lf 92919001391241) (lf 811075) (lf 3440961) (lf 92919001391241)) (node (lf 1269787) (lf 132506252353743) (lf 123154966773776) (lf 1269787)) (node (lf 100617059377319) (lf 1585320401457348688) (lf 136351119769646) (lf 100617059377319)) (node (lf 63225878437907) (lf 64329148424243) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 25840603766799) (lf 13490512009) (lf 3318163) (lf 25840603766799)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 126454038577176) (lf 8117288054694580748428)) (node (lf 10994466657705893576714) (lf 1908965) (lf 16107044922) (lf 10994466657705893576714)) (node (lf 1396146674501828646) (lf 208914994790460) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 7674638256168252833928) (lf 14832771277) (lf 3457393) (lf 7674638256168252833928)) (node (lf 2214846481) (lf 15101239449) (lf 136349911810076) (lf 2214846481)) (node (lf 26941189349391) (lf 66528037642313) (lf 933978) (lf 26941189349391)) (node (lf 8120639529) (lf 3211543) (lf 8120639529) (lf 8120639529)))) (node (node (node (lf 1335443) (lf 499765) (lf 3162419) (lf 1335443)) (node (lf 10256632912558071889926) (lf 62128917192783) (lf 3473791) (lf 10256632912558071889926)) (node (lf 1466531) (lf 6241820701) (lf 1335386) (lf 1466531)) (node (lf 91882494582086001678942224) (lf 62129722695729) (lf 91882494582086001678942224) (lf 91882494582086001678942224))) (node (node (lf 10403029131) (lf 1876169) (lf 3178821) (lf 10403029131)) (node (lf 32437673615379) (lf 123709085556881) (lf 136349106503696) (lf 32437673615379)) (node (lf 3825541159) (lf 15101305041) (lf 123157516910646) (lf 3825541159)) (node (lf 98968060313746) (lf 66528306159701) (lf 98968060313746) (lf 98968060313746))) (node (node (lf 43433863667727) (lf 50033081294923) (lf 3490145) (lf 43433863667727)) (node (lf 17044242358287) (lf 1630359) (lf 10469228572) (lf 17044242358287)) (node (lf 1417261) (lf 1612345848116297798) (lf 16107044931) (lf 1417261)) (node (lf 101167352135846) (lf 3162371) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 10403094675) (lf 14832738445) (lf 3252619) (lf 10403094675)) (node (lf 2214830097) (lf 16711950489) (lf 12214255646) (lf 2214830097)) (node (lf 1360113478899384334) (lf 132506789404841) (lf 126458870415456) (lf 1360113478899384334)) (node (lf 136901614297269) (lf 3359007) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 4764852231) (lf 3825606689) (lf 3211577) (lf 4764852231)) (node (lf 10268893319) (lf 62128917192777) (lf 85771570872336) (lf 10268893319)) (node (lf 1876137) (lf 123160135106764) (lf 16107044899) (lf 1876137)) (node (lf 132503030849681) (lf 1657386792527921200) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624369291) (lf 1630279) (lf 3342663) (lf 13624369291)) (node (lf 50031738740763) (lf 132505178546321) (lf 95667712540696) (lf 50031738740763)) (node (lf 7046897705) (lf 1859683) (lf 136351656640566) (lf 7046897705)) (node (lf 7852204085) (lf 66528306077753) (lf 7852204085) (lf 7852204085))) (node (node (lf 113811198697611) (lf 113813212455051) (lf 3309923) (lf 113811198697611)) (node (lf 10551960965571011592206) (lf 1745049) (lf 10469531676) (lf 10551960965571011592206)) (node (lf 4094042157) (lf 127558852821190) (lf 15369617486) (lf 4094042157)) (node (lf 1515577) (lf 3293443) (lf 1515577) (lf 1515577))) (node (node (lf 14161207443) (lf 12322848423588720623686) (lf 3539321) (lf 14161207443)) (node (lf 6509830161) (lf 12765570287955624935450) (lf 737310) (lf 6509830161)) (node (lf 96768768688270) (lf 9150666052578913616040) (lf 15436914790) (lf 96768768688270)) (node (lf 32439015923739) (lf 3522847) (lf 32439015923739) (lf 32439015923739)))) (node (node (node (lf 10134610055) (lf 175925618933792) (lf 3522875) (lf 10134610055)) (node (lf 10330428900450345598996) (lf 132505178595533) (lf 100065222246416) (lf 10330428900450345598996)) (node (lf 1026919682631073954) (lf 6376087631) (lf 11677679662) (lf 1026919682631073954)) (node (lf 32439284441139) (lf 132506990739632) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 918828891648401546) (lf 15503777927) (lf 3244369) (lf 918828891648401546)) (node (lf 85837127663781805736280084) (lf 63228026183699) (lf 10201284632) (lf 85837127663781805736280084)) (node (lf 12416524425) (lf 860261) (lf 15033172026) (lf 12416524425)) (node (lf 12685090997) (lf 206716307046456) (lf 12685090997) (lf 12685090997))) (node (node (lf 927837190414786694) (lf 6241787981) (lf 3342697) (lf 927837190414786694)) (node (lf 2214846493) (lf 2040009) (lf 10469810204) (lf 2214846493)) (node (lf 12684992683) (lf 1908841) (lf 827482) (lf 12684992683)) (node (lf 8120639543) (lf 3482023) (lf 8120639543) (lf 8120639543))) (node (node (lf 86321931657363) (lf 114363102478534) (lf 3391869) (lf 86321931657363)) (node (lf 123705863905425) (lf 53332555817037) (lf 15435874334) (lf 123705863905425)) (node (lf 3288719405) (lf 7584194637) (lf 1876082) (lf 3288719405)) (node (lf 1414163272302936090) (lf 3309861) (lf 1414163272302936090) (lf 1414163272302936090))))) (node (node (node (node (lf 1335431) (lf 4094124061) (lf 3457327) (lf 1335431)) (node (lf 30238650343447) (lf 53331750412365) (lf 3383707) (lf 30238650343447)) (node (lf 811043) (lf 53332555767837) (lf 475171) (lf 811043)) (node (lf 7583703085) (lf 1080994217999302828) (lf 16107061360) (lf 7583703085))) (node (node (lf 900812294652502150) (lf 11953940565911115726914) (lf 3506497) (lf 900812294652502150)) (node (lf 32437673631771) (lf 123709085573265) (lf 15369109520) (lf 32437673631771)) (node (lf 127005875314855) (lf 1585320401457348640) (lf 12214288438) (lf 127005875314855)) (node (lf 92484965266054652776169490) (lf 1666395641519816786) (lf 92484965266054652776169490) (lf 92484965266054652776169490))) (node (node (lf 43433863553039) (lf 1712329) (lf 3375457) (lf 43433863553039)) (node (lf 8117414157133615939732) (lf 1810645) (lf 131951596797976) (lf 8117414157133615939732)) (node (lf 11745468587) (lf 1941733) (lf 933946) (lf 11745468587)) (node (lf 1396146674501828630) (lf 208914994659388) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 1812111379) (lf 15906513101) (lf 3482023) (lf 1812111379)) (node (lf 6509830175) (lf 16711852185) (lf 286750) (lf 6509830175)) (node (lf 26941189316623) (lf 66528037642281) (lf 16643981402) (lf 26941189316623)) (node (lf 8120639513) (lf 3490073) (lf 8120639513) (lf 8120639513)))) (node (node (node (lf 89070240874630) (lf 499757) (lf 3277107) (lf 89070240874630)) (node (lf 100615582834835) (lf 53331750412305) (lf 3506559) (lf 100615582834835)) (node (lf 1859747) (lf 6241755165) (lf 15033172003) (lf 1859747)) (node (lf 97318524526737) (lf 62129722499121) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 13624254603) (lf 1745101) (lf 3227973) (lf 13624254603)) (node (lf 50029859659795) (lf 132505178579089) (lf 85772107743256) (lf 50029859659795)) (node (lf 3825606697) (lf 15101304993) (lf 15369420854) (lf 3825606697)) (node (lf 3825639475) (lf 66528306159669) (lf 3825639475) (lf 3825639475))) (node (node (lf 96216999387275) (lf 50033081278475) (lf 3514795) (lf 96216999387275)) (node (lf 10551960966121102983190) (lf 14094483606) (lf 10469269532) (lf 10551960966121102983190)) (node (lf 3288703019) (lf 1612345848116297766) (lf 933955) (lf 3288703019)) (node (lf 101167352135830) (lf 3187075) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 12013707411) (lf 8707854109071898132620) (lf 3375481) (lf 12013707411)) (node (lf 6509830173) (lf 16711753881) (lf 475166) (lf 6509830173)) (node (lf 1360112928808026126) (lf 136904835915945) (lf 131956428636256) (lf 1360112928808026126)) (node (lf 101717107875993) (lf 3408159) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 2617434119) (lf 175925887434800) (lf 3359035) (lf 2617434119)) (node (lf 12282175639) (lf 62128917192721) (lf 9663922192) (lf 12282175639)) (node (lf 1482925) (lf 6510338139) (lf 933923) (lf 1482925)) (node (lf 132503030800529) (lf 1657386792527724592) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 86321394720907) (lf 12027736542807803314182) (lf 3293515) (lf 86321394720907)) (node (lf 85232590831888008332066826) (lf 132506252353681) (lf 100065759117336) (lf 85232590831888008332066826)) (node (lf 15637749927) (lf 13060754226330580041762) (lf 548922) (lf 15637749927)) (node (lf 4094074901) (lf 206716307144808) (lf 4094074901) (lf 4094074901))) (node (node (lf 113811198697607) (lf 13893197963) (lf 3359079) (lf 113811198697607)) (node (lf 1318945) (lf 1843401) (lf 113260167282716) (lf 1318945)) (node (lf 7315267629) (lf 127558852821158) (lf 131955220676686) (lf 7315267629)) (node (lf 3825655861) (lf 3326211) (lf 3825655861) (lf 3825655861))) (node (node (lf 12013756563) (lf 12322848423588720623630) (lf 3187075) (lf 12013756563)) (node (lf 88521223381137) (lf 12765570287405265141786) (lf 15033171998) (lf 88521223381137)) (node (lf 96768768655502) (lf 15235375275) (lf 16107044965) (lf 96768768655502)) (node (lf 11584825526706189451290) (lf 3178789) (lf 11584825526706189451290) (lf 11584825526706189451290)))) (node (node (node (lf 13355835527) (lf 581699) (lf 3350935) (lf 13355835527)) (node (lf 10330428900450345598984) (lf 114912858316945) (lf 9664151568) (lf 10330428900450345598984)) (node (lf 1368103) (lf 6376087583) (lf 123156980039726) (lf 1368103)) (node (lf 63225878454323) (lf 132506990543024) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 1171471) (lf 1035941177416278150) (lf 3359067) (lf 1171471)) (node (lf 85837127663781805736280076) (lf 14228807826) (lf 123155503644696) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 893029) (lf 827450) (lf 15637881001)) (node (lf 16443154581) (lf 16712016057) (lf 16443154581) (lf 16443154581))) (node (node (lf 6493974569610265067656) (lf 7315628109) (lf 3244397) (lf 6493974569610265067656)) (node (lf 18144022437905) (lf 1646745) (lf 126454307012636) (lf 18144022437905)) (node (lf 12685025453) (lf 66528037642343) (lf 1876058) (lf 12685025453)) (node (lf 66524279136281) (lf 3514795) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 99516339658901) (lf 114363102478478) (lf 3416479) (lf 99516339658901)) (node (lf 123156108083344) (lf 6510321755) (lf 16107044894) (lf 123156108083344)) (node (lf 3288719401) (lf 7584194605) (lf 16643981413) (lf 3288719401)) (node (lf 1414162721943142426) (lf 3326245) (lf 1414162721943142426) (lf 1414162721943142426))))))
set_option maxRecDepth 65536 in
private def p2387273 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126e0c581830935 0xd3610f82250699 0xd3e0808107069d 0x115a2c6c2470465) (w 0x121c1f64457890e 0x15ca2c7c42107db 0x10822c8c56d06be 0x2d40674593890e)) (q (w 0x14c14f827e8b2b 0x10a61f084288b2f 0x1094238c47308e1 0x16660c5821c884b) (w 0x8ca2cdc0b50a79 0xc6c195459d85be 0xd7c1db459f81ce 0x168e1f684468b43))) (q (q (w 0xf8e1f184850795 0x111c2d2c4870909 0x16a619585a78796 0x125a20bc487082d) (w 0xff22d5c4ff052e 0x89c0888431088a 0x16962d2846e8b5b 0x9842c645af8796)) (q (w 0xfd22d8c2810b1b 0x123c1e543f587c2 0xfcc2d9c3df091f 0x16de10384e08b6b) (w 0x16e610c820709b1 0xa0a2ddc0b501a1 0xc6c27a45b18b62 0xc7c27b431b862e)))) (q (q (q (w 0x129218dc31b0ab6 0xcaa252c0e701ca 0x11dc20645bd888e 0x6a608881a907ee) (w 0x85a12ac25504f9 0x105c210440d8412 0x1636161858c8b7f 0x34a2e0c12b06ad)) (q (w 0x11222e1c21b0b1e 0x1132224c47d08fe 0xca4213844d889e 0x10ee227843a8b8b) (w 0x10fa2e3c3db0821 0x11fc20c443f890e 0x1436286800e8833 0x3a288c511001d))) (q (q (w 0x8e413e45098a12 0x122e24583ca8b93 0xb542ce43db87b6 0x101e1ee84068b3b) (w 0xeea2e5c29b0465 0x171c1f845cd884a 0x1416282800e87e3 0x74a204c3e10811)) (q (w 0x11fc23e45cf8256 0xf7e1ef83f28ba3 0xfce29681dd0ae5 0x44420a847907f1) (w 0x174e2168226882b 0xf6608883d907fd 0xffe22384870871 0x8ca21cc47f0881))))) (q (q (q (q (w 0xa6c199827d04c6 0x121e09583588883 0x12122eac12b02f1 0x12161e5821b0b26) (w 0x164e27182070a8d 0x175e281831f0acd 0x7a21a8c35f06a1 0x34a0f4c57f082a)) (q (w 0xd241e044158b6a 0x9241d045d9868a 0xf7423245db848e 0xd1c133838687bb) (w 0x17760c0821c870f 0x862235c47308d5 0x16fc0fd45df8842 0x11dc1e645e18432))) (q (q (w 0x44400083f70bc7 0x179e1d585028bcb 0x2234c47f08d1 0x132a1e6c3cf079a) (w 0x8ca1e7c1db03ba 0xf8420e42a38546 0x43c1a1833887c3 0x10760d181fa8673)) (q (w 0x12a22f4c3e103f1 0x60c290c5210302 0x126c29045eb82c6 0x116623984588937) (w 0x8ca239c2390505 0x9941238521858e 0x45e08b819884cb 0xe6c1cf813b06e5)))) (q (q (q (w 0xb4416b82328277 0x8ee11d82ce8333 0x172a174c2e90465 0x178c21642a18542) (w 0x17921b9c2270002 0x8ca0cec19d0342 0x6ac0e741a18562 0xf2c2d283ba8563)) (q (w 0x169c193442d8756 0x172e21c84888b4b 0x936126824f06e5 0x9a127c5cd0431) (w 0x6e09e801b048a 0x8ca013c36b0741 0xe8209ec2eb05ca 0xef4122c17b06ba))) (q (q (w 0xba21b9c1e7043a 0xaac0d042e985c6 0xaae05380ce8343 0x36e24980db095d) (w 0x10421d0c239059d 0x33a1edc1c707b6 0xa341c944118b6a 0x1736144832a8727)) (q (w 0x16922f1c4890795 0x11fc24445ed85fe 0xf0c23ec3cb08fa 0x10ce21982268787) (w 0x104a23fc3e10921 0x16bc2d044138856 0x123624683ca8913 0xef2232c46508ce)))))) (q (q (q (q (q (w 0x1d40e744678b5e 0x16be093835680eb 0xdc2217c42f044d 0x10c41134137826e) (w 0x10c607384ea844f 0xf2a2f7c44f0885 0xca223fc1fb08fe 0x172c17945a78b4e)) (q (w 0xdac1cd45cb8796 0x110e2d984428be3 0x6b22d9c1e7049d 0xd241d841ad821a) (w 0x52e085814a8763 0xdd21b8c34506e1 0x40c0a24375868a 0xda619e8368828b))) (q (q (w 0x94210fc21f046d 0x4140d342378442 0x94619f8380834f 0xcda091c1010245) (w 0xc7c2ca4107820e 0x6a608281a8866f 0x9320f4c51903d1 0xc5c2f6424d8442)) (q (w 0x110611484408703 0x21eac3d50001 0xf4400043d787ae 0x61e9800087a3) (w 0x4421e9c3f70221 0xfec08843f787f2 0x4461fe811087f3 0xf9a1e5c4910795)))) (q (q (q (w 0x10ac1f543e7889e 0xfee23b845287d7 0xf421f4c47707d1 0x11e41fb43d188f2) (w 0xfe623683f887ef 0x21fec46d085d 0x111421b400188c2 0xf5622283d48857)) (q (w 0xf5a113c445044d 0x42400743d7883e 0x43e087800e8213 0x3a085c10b001d) (w 0x13a4007410d821a 0x10be289800e883f 0x3a21bc51b001d 0x1c08e400f8932))) (q (q (w 0x2e005811c800f 0x41a006c00d0239 0x1102083c33b044a 0xc7c275411d8462) (w 0x81c10c42258a3a 0xd841b185ac8883 0x11161f1842086c7 0xcca227c20f07b1)) (q (w 0x114e18982ad01f6 0x6a2230c4450439 0x10941de41a9825e 0xaf4126446d843a) (w 0xaf62228218849b 0xf1a23bc47d078d 0x79c2164479874a 0xfdc22d83688923))))) (q (q (q (q (w 0xdfc1be85ac88b7 0x79c104824e86fb 0x13a610484848933 0x12d2275c01f059d) (w 0x124629282db0922 0xd5a00ac015043d 0x117c128421f823e 0x117e19a83a884a3)) (q (w 0x5613b801504e9 0x117a218c4310b49 0x254167445f8336 0x144e10483c4896b) (w 0xd5a012c0250281 0x8720a0c35b0486 0x68419942438842 0xe9a292c2d10a37))) (q (q (w 0x62c1cc43a7820e 0x100c0a242918522 0xa342d4440387f2 0x7440dc81ac8b2b) (w 0xb4c11945ad83a6 0xb9c11945f385ba 0xe0c1cd42e785de 0x17d6104821885df)) (q (w 0x9322fbc2090435 0x3cc1c0424d8576 0xefc1a981d08bf3 0xbbe0d082ee86a7) (w 0x8ca1dfc4650731 0x8e41aa44658706 0x6341fb840a86ab 0xfde1c8821c831b)))) (q (q (q (w 0xf1a205c449078d 0x6241ec44498756 0x10c428f45fb830e 0x17f613185208863) (w 0xa8a2ffc25304f9 0x103c0d342a3853a 0x10c417f851c834f 0xb0c15f440f8a3e)) (q (w 0x1e403883a08587 0x10c623783b680e3 0x108419583f70779 0x122c1f1844d08e2) (w 0x114c0cc43f7891e 0x93e1d5824e8a3b 0x148c20782d90921 0x12461f081fc881f))) (q (q (w 0x147e119826b0735 0x14d21d8c2c90761 0x17142fb460183ce 0xd9c1be45c585fe) (w 0x83410c436786ca 0x6d41e3460383c6 0xf4a0dac20d0432 0x8ca302c17d02fe)) (q (w 0x862188c3130622 0x442303c20303c2 0x165a304c17d02fe 0x2c282459784a6) (w 0x1416003852f001a 0xba2205c3ab0815 0x1412171c2e305de 0xd7c23645058a5e))))))) (q (q (q (q (q (q (w 0x1b4065446d8306 0xb0c11d406d8192 0x182e039810c8477 0x8fa2c6c58d0501) (w 0x179211fc2cf0482 0x4ac0e8415182a2 0x42c08481788c1b 0xd6e11c835a8c1f)) (q (w 0x16020b4c18302d1 0xd542ba46118bb2 0xe82309c343068a 0xe8611c84730b1a) (w 0x93a1acc23906b1 0xdac1ab447383ce 0x11962ed84648b1b 0x11e023804d092d))) (q (q (w 0x11c27980450941 0x12860268414808f 0x151427f80a709c1 0x8242f483ca8c2b) (w 0x42c08481728bd3 0x185e006800b000e 0x13ec003800b083d 0xca230cc4fb001a)) (q (w 0x4a40e9461b85fe 0x144027841e8c3b 0xab4159823280a3 0x7401081768567) (w 0xce619c83788043 0xec41e08249026d 0x92611782b8826f 0x8ca15cc36b0739)))) (q (q (q (w 0xbfc27a42b5856a 0xa9c029827e86f3 0x18860dd81cc8c3f 0x6b2311c03302e5) (w 0x1ce0e881cd00e6 0x4f20d6c62302ed 0xb2423246238452 0x3d427b42c98782)) (q (w 0x14a207ac4a5092e 0x1872232c531051a 0xc7c2dd44a58136 0x476117811c8b77) (w 0x17121bec33f06f9 0xcf41b345c5862e 0xd8e19e836286cf 0x16e02d800300b9))) (q (q (w 0x16b202ec01d09d5 0xd1c1ce41298252 0x5041ba44eb868a 0x264085414186ae) (w 0x52e0ad814a86eb 0x73230ec36b0781 0x6ec0e746258356 0x25c25841bb8782)) (q (w 0x16141af858a8c4f 0x18ae006860e8c53 0x1c005800d086d 0x7402c462d8b02) (w 0x5ca00ec177035a 0x25c0e7462f828e 0x2c006810e8c63 0x422319c343000e))))) (q (q (q (q (w 0xeac2c34635801a 0x18e61af83b88c6f 0x148231dc099039d 0x732120c2cf0482) (w 0x11f422445218256 0x102e205832688fb 0x71a31ec3b10781 0x10ec13d463f8346)) (q (w 0xc7c2584641891e 0x1c0854643897a 0x29c26c410b801a 0x191e06885bb0c8b) (w 0xf2322c0b50c89 0xb606580c7005a 0xf605580b50999 0x31e18e831f09e5))) (q (q (w 0x10ba007c00b001d 0x15d4005800d000e 0x15d60c1821a885f 0x1182324c04d0aa5) (w 0xc14113446183ba 0x113e106844e8c97 0x193618483050865 0x192a327c44f0789)) (q (w 0xed41e2464b8612 0x5240ba43b5872a 0x194e05883cc8ca3 0xf2a128c3f904a1) (w 0x114c09e43f98922 0x186e14b861a8923 0x4f232ac08b0799 0xb9415946578536)))) (q (q (q (w 0x9ac11946598666 0x194a2edc39f0bb6 0x196e1e98653815a 0xf1a044c0890ca9) (w 0xebc1d4465585fe 0x41e22a8111020e 0xad222ac2c70bb5 0x8430542af855e)) (q (w 0x4ac30681cd035a 0x4fe09f85ae8043 0x16ea15ac18309d1 0x49403945af809a) (w 0x3f607e86588bb7 0x159a164c2c90739 0x5dc207465985fe 0x5ec01f811f02ce))) (q (q (w 0x19760eb83d282cf 0x11da02bc05702f1 0x63c0ba447785fe 0xf3c30084b6831f) (w 0x64c0928176879f 0x18060c18484824b 0x732085c00b0215 0x11142ee41cd8212)) (q (w 0xc2c1838432888b 0xc2e05a8410860f 0x16ea2eec12700e5 0x13a41fc83df02ca) (w 0x197e05a8209091e 0x19861a0833d076d 0x18c20f9c1f302d5 0x3400746318336)))))) (q (q (q (q (q (w 0x2d4293400f800e 0x73608681cc8cc7 0x1182046c3e50119 0x68c23f43e58306) (w 0xbd412682f28ccb 0x14140ee862c849b 0x56e0ad810a8a0b 0x18b629c804d09dd)) (q (w 0x12c22dac5b50c8d 0x1432079c0e701e6 0x157c006800b000e 0x3e253800e8c8f) (w 0x129e04c809b021d 0x1772333c42d0b0d 0x199c2c445dd8226 0x2c00386348ccf))) (q (q (w 0x18b405a85508c6b 0x19a606980cf009a 0x13d2335c35f08cd 0x2a429d466d8702) (w 0x23c15840a989a6 0x176409b80728563 0xefe1af83be826f 0xbba337c3ab0911)) (q (w 0x7b40dd42318462 0xbbe18c85cc8377 0x94218cc3170c35 0x4140ce4251867e) (w 0x128619084a0833b 0xb222e6c31d0c81 0x8b431142c989d6 0x11562758454845b)))) (q (q (q (w 0x93218bc31708ed 0x8ac124424d863a 0x176161805c8493 0xc0e29d830309a5) (w 0x12c206fc0df0929 0x36406f40db81b6 0xb9428d40d981b6 0x506095814081bf)) (q (w 0x18a2000c001034d 0x69e3338467085a 0x5c619c817104fd 0x176a172c3030891) (w 0x29c0fd43038226 0x3a424b431d8416 0x36606c80db099a 0x36e01e864509e9))) (q (q (w 0x15142a1866f0a8d 0x13e027865081d3 0xce413f8161070d 0x52412b805502ea) (w 0x13f4337850084af 0x39c27f438781ce 0x146e227843288ef 0x13a41d5838f0789)) (q (w 0x12122edc5850412 0x10cc08885fb040a 0xd3c24482c1044e 0x19842ed835f069a) (w 0x7940f18293052a 0x1694237847b08b2 0xf8c24581a70b52 0x1212149c0e9070e))))) (q (q (q (q (w 0xf141b1815708ee 0x78c1848305076e 0x69c23e846f08f6 0x160c2a6851507c6) (w 0xa4c10485870c6e 0x8242a340e981d2 0x39c26641a78432 0x39c279429381de)) (q (w 0xb0607384fc852b 0x159a1a6c0e7083d 0x140a1c3c0e90bda 0x3a41c3847781ce) (w 0xb0e161823e81d3 0xedc1e2815706c5 0xeac10484e90c06 0x11ec2378421060a))) (q (q (w 0x16a42d2825d07c6 0x15942b0850b0a96 0x1d212ec3810a76 0x3fc016407580f6) (w 0x179c1048316805b 0x39c27a850109de 0x39c27d407b84ba 0x159c07385ec81ff)) (q (w 0x154212ec07b0a06 0x31e06384f50642 0x134a190c1990635 0x13f21b1c2090422) (w 0x157a1c3c561063e 0x8ea2c1c4fb063e 0x1402e423b800a 0x26c11d80c680bb)))) (q (q (q (w 0x17b610481fa8bb7 0x107e20f831f0a19 0x17ee2b1831f09fd 0xb4416682a104f9) (w 0xb642eb461b8636 0x159418f85008c47 0x135e10584d68c53 0x9541678099083d)) (q (w 0x17fa12ac0c70bb6 0x127a165c0c70596 0x75412785990412 0x187c2368224883f) (w 0x74412981d5083e 0x8d41668351023e 0x10a422b82cb04aa 0xeac1db847508de))) (q (q (w 0x664150833301ae 0x160c063831b05a2 0x9561c3835f0c52 0xa860bd81750935) (w 0x107a12ac2550bf5 0x52c03240d981b2 0x74400d80d90c3e 0x115c0198351023e)) (q (w 0x11bc11a83390852 0x9b413f861b08ea 0xedc08e831304d6 0xcb419781990bfa) (w 0xeac1af831b05b6 0x160c2fd838704aa 0xc6c06382d70c52 0x4ea00dc31b0c46)))))))) (q (q (q (q (q (q (q (w 0xb5c019c1990706 0x6c18d82a505b2 0xd1c1cd401b8b06 0x6c06340d9868a) (w 0x8e42ff81988037 0xd2c18d8613023b 0x6620a5c0c70036 0xa6c00d834b0c26)) (q (w 0x6e18d814b018e 0x14aa09fc13f0bb9 0x6e00d84ed063e 0xca0a5c2530331) (w 0xce16b814b0b92 0x127a08ec11d0635 0x11d421484990b32 0xc6c19980d70b42))) (q (q (w 0xd4409082250b2e 0x77c11a84570332 0x1684321827d08de 0x160c18d82db0296) (w 0x13ba0e8c0c70036 0xe1a112c53b063e 0xcc2fd811d03a2 0xeac2c180c70636)) (q (w 0xc82019c6290bae 0x77400d41d18b06 0xcc14d81d084ab 0xc6c16c80c70636) (w 0x9ac2e4813a8067 0x18fc11241d184c6 0x7440cc426d8826 0xc6c0198583054a)))) (q (q (q (w 0xf427a41d1818e 0xf840e381ff010e 0x190c23a81df0826 0x6c18d82db0b42) (w 0xce411281430346 0x6c131826b0626 0xe1c18d80330756 0x9b423a41df8bf6)) (q (w 0x20400d82550772 0x77c11982c50482 0xeac08e838706be 0x17ec2eb80330b06) (w 0xc6c06382d703a2 0xcc18d832d0c52 0x130a00dc31b05b2 0x6c1f1403385b6))) (q (q (w 0x6c10482bc818f 0x74600d84e8823b 0x77e07280dd0929 0x7fe29780870985) (w 0x89600d80b505e5 0x13d2120c2950aa5 0x5ec0e8425581ce 0x9ae00d844284c7)) (q (w 0x9b627a80dd09b1 0x169213ec0e1095d 0x8ac18a427f8036 0x9542ad42298452) (w 0x10841f685ae8457 0xa5600d85a684ab 0x158a13ec0dd04f9 0x13da15ec551051a))))) (q (q (q (q (w 0xa4e14984db01ba 0x121201ec03d03f5 0x3ac26642c58036 0xb6c13ec27d0962) (w 0xbce00d85e28597 0x13ba18ac1e70979 0x129a18dc53d01ce 0x6c245431f8292)) (q (w 0xcb600d84608643 0x3b626680ed092d 0x13b2197c4770ae5 0x172a19cc52d01ce) (w 0x77c07643518036 0x74c252837481db 0x7540cd85e083bf 0x74e095860d03a6))) (q (q (w 0x34a067c01b019d 0x6c19540d38036 0xc9e00d83268657 0x352068c01b01a1) (w 0x6c17a40d58036 0xca600d832885eb 0xbda192c01b0649 0x6c2de42f78036)) (q (w 0x9de00d827686eb 0x9d213cc01b04f1 0x6c13d42758036 0xe1e00d85c284f7) (w 0x10b21f1c01b0829 0x6c15543ed8036 0xf6e00d83da8557 0x123a1e5c01b0795)))) (q (q (q (w 0x6c24644158036 0x5600d8014883f 0x103a208c01b0821 0x6c2d4440f8036) (w 0x110e00d85e8885b 0xf0a22bc01b0911 0x6c23e43c38036 0x11b600d847e88c3)) (q (w 0x59a15ac01b0569 0x6c1fc41678036 0x11d600d865e87f3 0x18021f2c01b07c9) (w 0x6c33244778036 0x11fe00d866a88fb 0x119a242c01b0b69 0x6c33444678036))) (q (q (w 0x102e00d840a8913 0x111203dc01b00f5 0x6c07444458036 0x122e00d859481d3) (w 0xefa1fbc01b07ed 0x6c18543bf8036 0x6e00d825c8617 0xca212ec49109c5)) (q (w 0xdc062448d8b46 0x1256010840e891f 0x15d410c81d502f6 0x6ac31d44998436) (w 0x126e0c584aa8357 0x1872252c0a701a1 0x542253c1ed0c42 0x1ac0158017025a)))))) (q (q (q (q (q (w 0x34c068816d02d6 0x4b60d983f50812 0x49c1b681ef0049 0x17c40b08026804b) (w 0x5461c282b8824f 0x10a410e812d0435 0x27403380ce825b 0x39c28040678106)) (q (w 0x5ae1fa83ca82c3 0x37412e40d581aa 0x5842b8857d0a02 0x9762e882f282c3) (w 0xec06280a100c9 0x12ac072850080cb 0x50c1fc416182c2 0x132407085008287))) (q (q (w 0xe042b2416182c2 0xcac1ff827886db 0x5541ec4279851a 0x15c02a810c870b) (w 0x2c003862a80af 0x90e06382428017 0x107a1ffc0c70bbd 0x51c0c744d987ba)) (q (w 0xaa6154839e831f 0x37e116831101bd 0x37a099c13308b5 0x9741e440df81f2) (w 0x1084237837284bb 0xf2622a833286e7 0x440aa81b70bc9 0x874033809d0262)))) (q (q (q (w 0x972008c0d3013e 0xeac1e140678412 0x138406e84fe813b 0x460088218813f) (w 0x16e206ec1dd0a91 0x1512098c53b04da 0x9420dbc563016a 0x196c068425d84be)) (q (w 0x22c0eb81d9040a 0xf8c12182c507ea 0x80c1e943c38796 0xfd6066808903f6) (w 0x10441ed86530cb9 0xf2c1f0819d07ea 0x9760ab825c833b 0x764024804b0339))) (q (q (w 0x86c10e83c3040a 0x16a1e1c0c70842 0x191a02dc2af0546 0x9ea0f7c1ef03d6) (w 0x66c236427b809a 0x38427b41cf839e 0xba2079c0f3097e 0xde427b42a388a6)) (q (w 0x3fe07f856a87eb 0xc82229c1830485 0x5ac252445588e2 0x5ac2dd445b807e) (w 0x73e04081ce89d3 0x98614182610501 0x1952140c0a50189 0x7ec112c225074a))))) (q (q (q (q (w 0xfbc20c84390ba2 0xa0e17f85bb016a 0x8c20e7c1cf0821 0x7ac158422f845e) (w 0x960cb80248463 0x100a06cc0d90275 0xcf4099413b8206 0x19607b80648267)) (q (w 0x103a03dc3b300f5 0x7742764197809a 0xe960ed83fe8563 0x100e25e80870a55) (w 0x15d625c81e70a91 0x160e27a85c509dd 0x13cc2a880b50a71 0xc601880b88b2b))) (q (q (w 0x26002800900b1 0xa4a02cc16b01a1 0x140a0b5c0d70192 0x37429342b18562) (w 0x14c40ee858881bb 0x13f431c85028b33 0x168e0ee85f48b43 0x125a2d2c1d507fd)) (q (w 0x160c2d3c4ff0316 0x16a632484f68b07 0x16be27f804d0aad 0x5e22dac2ff0aa1) (w 0x23c305814900ae 0x15e30685210256 0x147a047c2d701b1 0x1932163c2c704ca)))) (q (q (q (w 0xb5e193832b0512 0x7e4015814f0275 0x79c281413b83f6 0xb6c25843278962) (w 0xbe410884608657 0x13ec2818311099a 0x2a2108c2d90a02 0x198c29540a98c8a)) (q (w 0x12a4072812c8a3f 0x14542bb854d0bd6 0x1a40d881a88a9b 0x2f410c821b02a6) (w 0x1a61f58429017e 0x2f6055820707f1 0x9a05fc1e7095d 0x13fa0a9c2b904ce))) (q (q (w 0xbda0d4c4a901ca 0x13641cc41b1816a 0x604022812c84cf 0xae60f3847e808b) (w 0x164217bc5e70b41 0x60c13383bf0582 0x39c2b74267865e 0xf2a133c26709fe)) (q (w 0xad42b743bf808a 0x163c19b43eb8a7a 0x1409444a98bea 0x13f423a85608253) (w 0x8ee04d823a895f 0xa4a2b0c2e101e5 0xe3c03342cb8596 0x45a033c1d1052a))))))) (q (q (q (q (q (q (w 0x24c09441138226 0xc941c5809c822f 0x193a192c0c7088e 0x4d426784dd0716) (w 0xe5c0d983848717 0x6bc0834385878a 0xe141bf8367035f 0xd94326864b0716)) (q (w 0x137422b83b7026a 0xc141d584d5099e 0x31c23d846f08c6 0x1392182c32108d6) (w 0x136c272830507da 0x31c1928430860b 0x13941d584db060a 0x2fc1f6430585b6))) (q (q (w 0xcca05fc4e5060a 0x18cc2c643058cae 0x98411943258c6a 0xa52130c2390c26) (w 0x10c329438585fe 0x90a021c0d3019e 0x126a069c0e50316 0xdcc2c5438b81f6)) (q (w 0x181c32d438f85b2 0x79c16c858a872f 0x13242fc85648863 0x10a421882188937) (w 0x15c426481610796 0x14742c944318936 0x140402284ab0862 0x126c2b881610796)))) (q (q (q (w 0x15f42bd854f0a2e 0x15c2022c2db0a46 0x1140b085650702 0x76c17684c8808b) (w 0xbb616c857083b7 0x7540ee80210a65 0x1140e883ff02f6 0x5d2218c5470412)) (q (w 0x29c10580450286 0x1162a384e30a02 0x151c02280d704c5 0x138c06b850108b6) (w 0x6e42e740458a8e 0x5d60b081a68287 0x17dc2a341a783ba 0xdb20dcc0c70842))) (q (q (w 0x4ac03d426382c2 0x31c21081a686db 0xa6e14d85fe834f 0x58416c84310b15) (w 0x742218c2630ae2 0x1322022c0450716 0xb6c2b8438b85b6 0xe3c264445b84c6)) (q (w 0xe3e0b080c708b6 0x15c40b080450a8d 0x15c2022c58704c6 0x69c2c5826303b6) (w 0x5d6063842102ea 0x4f42c582b90991 0x98c2b8857d05d2 0x7ea0d3c4310b0a))))) (q (q (q (q (w 0x164c05580bd00d2 0xf840b0857b0a8e 0x1a627181750796 0xe2a055c26305d9) (w 0xccc022816106e6 0x2ac2c582630ae2 0xe3c2b84045818e 0x1a42b240ab84c6)) (q (w 0x2ac2c381a70626 0x98c2b8804505f2 0x12ac0c581b8808b 0x5842c381a7055a) (w 0x149402282630ae2 0x15f4022833104ca 0x115a022c2630ae2 0x11426580698756))) (q (q (w 0x23a055c2d9098a 0x2ac26381a10706 0xb44261819905b2 0xeac22a83b6811f) (w 0xd7416c84cb008a 0x2ae2618199045e 0xf4c15d83fb074d 0x2f61d5815906ce)) (q (w 0x2f404e83010a35 0x130425d84b30366 0xd9409a832108d6 0xd9c11381ae817b) (w 0xf1c1e2830106fe 0x130425d84b3017a 0x11ac063847b0756 0x12f41b281350642)))) (q (q (q (w 0xfb4063846f076e 0x66412c80450756 0x132c047834b0986 0x23e05584c705b2) (w 0x1482055c20b08c1 0x3940e840bd8336 0x75401041358316 0x9d419182f482b3)) (q (w 0xbec17e85d282c3 0x62e21684f682eb 0xb120d0c087011d 0x69e2a285b7013e) (w 0x11b41a8847b08f1 0x85423341af818e 0x118c1b2828b0732 0xdf41da41b3818e))) (q (q (w 0x6e610b81e303ca 0x3f6116821101f9 0x14e202cc04d00b1 0x76e02c855108ea) (w 0x124a105c15704a1 0x12c2108c49701c2 0x39610880f101ca 0x4ea108c0b50bd9)) (q (w 0x85e09781a303ae 0x86a113c1910c5d 0xf4c10281f7029e 0x10a40ec81d70386) (w 0x16dc2a241c387c2 0x7de10383fe83b3 0xdec116c3ab0a25 0x322117c0c708f6)))))) (q (q (q (q (q (w 0x14e2036c06d0172 0x2e62a2853d0916 0xf3a071c0e309d9 0x9661d983ed05b6) (w 0x96612c82d90a69 0x12da131c0a100c1 0x3bc29680eb05b6 0xb6c19c40ef89a2)) (q (w 0x84e0af821284eb 0x147209ec03b0279 0x1272077c0ef0a5e 0x9d425b80ef01e2) (w 0x3bc071852c81df 0x474071c275096e 0xb6416d83cf0a4e 0xee4212821881df))) (q (q (w 0xb8c11440f183ba 0xe042954229858e 0x9d612c852d01c6 0x3a10cc1dd0431) (w 0x5ec0c083a3056e 0xd1408c81150236 0x3e0c18579068e 0xb6c1de81e70985)) (q (w 0x11c416c858106be 0x45408c842f0642 0x5ec275428b8236 0x18640708032855b) (w 0xae608d8119022a 0xae410e81e70065 0x10a41458579055a 0xce16c85810796)))) (q (q (q (w 0xd0c026821f02d9 0xd542aa416d868a 0x3c20f840702da 0x186401985c1081e) (w 0x46c08a83450686 0xb6c0ff400f8232 0xc842e381c90067 0x45416c85050a5e)) (q (w 0x14120b6c1190236 0x45408d81d50bb2 0x3c0b641c98232 0xce007803282db) (w 0x2d4206816701a9 0x7242af80330a82 0x3c063842102da 0x7540e7400f89f6))) (q (q (w 0x3560ea86108067 0x5ec00780ff03a1 0x3fa0b3c54109d6 0x26c094416d801e) (w 0xd0c2e080e88137 0x59c007856b068a 0x17d420781d5026e 0x15040638421056a)) (q (w 0x3fc08d81670af2 0x86406a4129801e 0x4a4297816d0bea 0x150406384210412) (w 0x103c07f82b481ab 0x15040b38579001e 0x7541e08504801f 0xd241e58413038a))))) (q (q (q (q (w 0x47c08d8119022a 0x14bc1a1834506ae 0x3c2e0852f0346 0x3542a083450686) (w 0xd34288400f808a 0x3fe2d5858281ab 0xbe01780350189 0xa4a01ac0f7091d)) (q (w 0x16c2017c0d7005e 0x45600782cd05aa 0x17ca08cc00f0a39 0x3c119411b801e) (w 0x4a6007859c823f 0x66209bc00f04c9 0x3c2d84167801e 0x36007800c82db))) (q (q (w 0xb9a003c00f000d 0x3c1d04199801e 0x72600782b2838b 0x12420e7c00f0c2d) (w 0x3c08541ff801e 0x52e007814a8217 0xaba10ec00f0621 0x3c005421f801e)) (q (w 0x37e00780de8017 0xa8a0adc00f02b5 0x3c02d4233801e 0x996007832480b7) (w 0x3f2145c00f0609 0x3c09e40fd801e 0x3e0078228827b 0x17da114c5a70435)))) (q (q (q (w 0x85e10485f5042e 0x9ac11182210361 0x6c627885370a96 0x7120b3c29b02cd) (w 0x5b2110c081007e 0x17220b6c23905a2 0x2cc068414b8296 0xebc09942238092)) (q (w 0x392135c3bd0776 0x3cc13e829b8232 0x3ae075844084fb 0xeda151c0810389) (w 0xcc1ff42ad86c2 0xabe31280728067 0x33e0e383f1019d 0x6a407381ff0add))) (q (q (w 0x59425240e789fe 0x10540d383f907be 0x764270854509fe 0x38426341a7813e) (w 0xbac10e41a981ce 0x33a07cc0f90516 0x71e2a281b70346 0x10f411180410531)) (q (w 0xbec0ba83fd0112 0x6c41ea41758362 0x7fe0d883d683b3 0xf32145c1b10865) (w 0x6c41e842998362 0xae60d8864a8567 0x194a044c1b10111 0x6c418342bb8362))))))))) (q (q (q (q (q (q (q (q (w 0x4b60d8812c858f 0x420cec1b10339 0x6c41e140118362 0xb5e0d882d6859b) (w 0xe5a171c1b1077d 0x6c400042e78362 0x10e0d880428003 0x86a0d8c1b10371)) (q (w 0x102406881b983e6 0x10541e583df0852 0x29e05383f883e7 0x69a10dc12b094d) (w 0xac0fd41a78c2a 0x6a404f402b83f2 0xa8c0e3409f89fe 0xbfc24685ba8353))) (q (q (w 0x7e6306840e838f 0x18320fdc36b0591 0x16fc10c41438286 0x4cc1dc42a3883a) (w 0x9dc12d82948267 0x96e20a843b050e 0xf8c185804b0001 0x620a83df0446)) (q (w 0x5d4068804b0499 0x2320bac41101a2 0xa340ba408d8566 0x17bc1ef82870512) (w 0x4b41e54175882a 0x2fe05f84e0849b 0x17a08ac1150389 0xa6a02fc06304d2)))) (q (q (q (w 0x15b2031c2cb05b6 0x17403042778582 0x4a401d80d70046 0x9f416d80f50526) (w 0xa1e16d80f480bb 0xb440e4428981ca 0x174144802301e6 0x5e409c815a8047)) (q (w 0x99c20741c982ee 0x28c03f80070326 0x3d414980f301ae 0x6f409c80068147) (w 0x8f402f815f0146 0x8c14280d7003e 0x87c09482e1012a 0x18c07a80f305aa))) (q (q (w 0x12d4079400780ba 0xb5415f401f80c6 0x3cc003801f000a 0x4a4134806d00c6) (w 0x18c0798293026e 0xe06b800300ba 0xd4064807f0425 0x82423e4005806e)) (q (w 0x7e1048460800f 0x6c2011c0db08f9 0x11ec10a83010a1e 0x118418b842908c6) (w 0x6cc1e580c707da 0x11410483ab013e 0xb54170821f065e 0x8ac18d80f501e6))))) (q (q (q (q (w 0x4a201ac0630482 0xd407980f5053e 0x39407c80ec80bb 0xd601a805d054e) (w 0x39a02ec053081d 0xdec16f845701b2 0x9f401a83ab045a 0x11ec197831b0526)) (q (w 0x1140318277018e 0x17c16c856080bf 0xb8400f832e80bf 0xbe410e831b008a) (w 0x17bc0b085a880c7 0x1b620a85cd0876 0x103c2e7847d01c5 0x8bc137824b00da))) (q (q (w 0xb3c1208235008a 0x80418d822b065e 0x29403c807700e2 0x31406582db05c2) (w 0xb7c08f80630076 0xb54048803501ae 0xb2c143807d00be 0x17e0ca840e8077)) (q (w 0x5ac065803104c5 0x18e07a829301ae 0x18c17c801f0089 0xb84197831b006a) (w 0xc01d80d5006e 0x7e16d80f50526 0x192031c2f90891 0xbcc2e88063000a)))) (q (q (q (w 0x1607a829301ae 0x47c01a8031008a 0xb8419782d505be 0xb6c001803b01aa) (w 0x9ba018c01f0402 0x3d41498037005e 0xbc0608004805f 0x1840508045045e)) (q (w 0xdc00f82010062 0xc6c06a811f065e 0xb7c170829301ea 0x35c01d82db05aa) (w 0xe13e80350006 0x103a002c1830499 0x8241d2401f8322 0xc6104824e805f))) (q (q (w 0x50201ac59b0ab5 0x4d429d4037827e 0x85a01dc4f50946 0xbcc20c80c70842) (w 0x40c080816e80c3 0x1960e4860c80c7 0x192036c3f500cd 0xbd2032c12b0286)) (q (w 0x3aa038c29504e6 0xfc032407983ce 0xf7c20880d10102 0xe0401a407f882a) (w 0x56204ac07f0123 0x14ec0e885f502f6 0x2561e58429012a 0x90c177820f0265)))))) (q (q (q (q (q (w 0x152410c83ab0c06 0x2d428f850701ba 0x10a420a844d006a 0x27e063846f0796) (w 0xf7c06882ff00e1 0x168c2964071882a 0x27c038853d0ae6 0xbcc21c83890696)) (q (w 0x27e04a83cb0852 0xbbc10c815504d5 0x159c29582cd03ba 0x142c2ae855b0a76) (w 0xe241a58095013e 0xf2c2148415089a 0x25600180c708de 0x254207809100b1))) (q (q (w 0x3c409140918006 0x10041b483ad0406 0xacc22e828b0c0a 0x5fc00b81ff0532) (w 0x8dc00c827a802f 0x7d4083842b03b2 0x5fc0be801702de 0x12240dc80b1015a)) (q (w 0x159c177825b00b2 0x15742ad822b0a76 0x103c02680630122 0x11342148409012a) (w 0xf2c23483df0876 0xe241a582f3082a 0xfb200bc04504e2 0x18e2a480198aea)))) (q (q (q (w 0x18c06f836305c9 0x5c2a482f30ba2 0x14d4104841c80c7 0x3bc06f81a08123) (w 0x6940f3808c812b 0xf401183ff020a 0x124185809506c6 0xbcc20c84e90096)) (q (w 0x106420780650122 0xbcc02c8081007e 0x18c05a830b09d2 0x74a01ec003002e) (w 0xf402240638102 0x4c406f8402807b 0x14ac0d181dd07b6 0x2361e584290a76))) (q (q (w 0x2a406f83150be9 0xf2c214853b00fe 0xadc07d83c8812b 0x4b424284a302f6) (w 0x254207804d05c6 0xf2c29d855d0a16 0x38406f84bc812b 0x254046409f84da)) (q (w 0xf42b38045013e 0x242d64017802e 0x8440ea80bc8013 0xcdc1f784190952) (w 0x23610482a2807b 0x2d410480630079 0x159c23984bc807b 0xe1c01f817880c7))))) (q (q (q (q (w 0x4340bd80810292 0x1484010860d055e 0x25609581ef022e 0x82404a85b30979) (w 0x14ec09582270756 0x88419b40958ace 0xc2c11084e8813f 0x1fc0ed840e8143)) (q (w 0x14f2051c0170b2a 0x29605180a10702 0x294054c2a50295 0x168c29440a38146) (w 0xfb2052c5390ab2 0x294050854901ba 0x5c05183cb0852 0x29601e840e8147))) (q (q (w 0x106c1ef809f0b75 0xd6a048c0b50122 0x28c022409f8212 0xb5402d85fe8147) (w 0x8e403181150252 0x17dc21283b680b7 0xe7c1cd817b06ba 0x9141db40638756)) (q (w 0x120421484710bee 0x18c1bd83c50906 0x16a031c3ab0412 0x11404a853b0412) (w 0x5e05180170aa2 0x5c29581dd0239 0xc051853b0ace 0x16e03f840e802f)))) (q (q (q (w 0x256032831f0ba9 0x156a02cc05900b5 0x28e2a885630916 0x28c05280b503b5) (w 0xe12052c0170172 0x14e429e8545051a 0x10542f78070815b 0x2342944071816a)) (q (w 0x2b405a80710ab2 0x672038c017014a 0x13a419680490312 0xa8c06782050116) (w 0x15a42b9856f0346 0x154c29683f30a1e 0x5c05680b500e2 0x1c600b80a3014a))) (q (q (w 0x103c1d48335006d 0x2bc0e084a10002 0x117c2e7400180b2 0x334002840f006e) (w 0xeac30180010102 0xbcc214846900b2 0x14e42a485450796 0x600b853f0a0e)) (q (w 0x11a02cc0b500b1 0x135c03f840f0232 0xf2c27484290932 0x402c8557016a) (w 0x1042000c071002e 0x22400a809d05e2 0x10d41b28391071a 0x83422783b907a6))))))) (q (q (q (q (q (q (w 0x62423782230756 0xffc1ef843b030e 0x151420a832d018e 0x14e42a4852701ba) (w 0x96200ac53f0a0e 0x5405a820908fa 0xd2c00b80710002 0x5610484988003)) (q (w 0xf2c21485630a76 0x1642d1852a80b3 0x14ec2b383cb0852 0xdd2000c0170002) (w 0x15d40084059852e 0xf8c01f81150972 0xf7c1f385070a7e 0x461e58429082a))) (q (q (w 0x14207805300c9 0x2cc0088081019a 0x16424f85070a7e 0x8840684011818e) (w 0x10541ef80110822 0x1ca008c5450a7a 0x75409580210226 0x127c17180d3081e)) (q (w 0x1662a285070a7e 0xdc02983770ba9 0xb6c2ba40378c3e 0x16401b840f08a6) (w 0x5c29d80110a8a 0x28400040118002 0x10a400a40378022 0xdc2b180158796)))) (q (q (q (w 0x13a2008c0170022 0x15142cc81a9007e 0x4400080170a62 0x3741fb853c806f) (w 0x4400080a10a92 0x7741fb4059806e 0x159c2b1855b0a56 0x166008801700b2)) (q (w 0x59a038c0910a91 0x14c0b6407f8472 0x103c069849f00a7 0x1c429380dd07ca) (w 0x40088059006e 0x13a401f816c806f 0xde02c8001006e 0x128a038c0d30ac5))) (q (q (w 0xf94207807100a6 0x159c2b1852b03ba 0x40088059006e 0x60228003002e) (w 0x4619e833f0729 0x26095800900c9 0x5e0f083d905ad 0xde0a281d90809)) (q (w 0x672029c28f0859 0x61c0c480490096 0xe4a025c2cd07c6 0x73202cc33d067e) (w 0x4b2032c12b055e 0x1c6207804d0306 0x23608081690a29 0x12026c04d0009))))) (q (q (q (q (w 0x14fc28385450c5a 0x24610380a6800b 0xb0c03a81d508fd 0xf4a03ac09b047e) (w 0x27605a82bb0aba 0x972050c3810a75 0x180c1e383c503ca 0xeac10485f503a2)) (q (w 0x28e29e850f0ae6 0x159c32c80b5035d 0x942052c5490412 0x79418481570a16) (w 0x180c13f83c5062e 0xeac10481d10bea 0x284063847b0842 0x108423d80a3014a))) (q (q (w 0x842051c389018e 0x105c21f85d1044a 0x29610484210846 0x1a62a280690a85) (w 0x29e051800101d1 0x79c09d8631097d 0xf840c481d503c6 0xf2c0e883ff0a5a)) (q (w 0xeac1af820901e2 0x15cc2b6856f07d6 0x28c053853d0ad2 0x66c31d40a38002) (w 0x137c06f84c4814f 0x76402080d0815b 0x10c042808305ce 0x10608883d3031a)))) (q (q (q (w 0xa400981a5006d 0xc740818165029e 0xf7c04882ab094a 0xa61e583e1082a) (w 0x11d40fe814f0081 0xf8420a83df016a 0x74409782090796 0x31c21086070bea)) (q (w 0x139406f84cb0ace 0x14642a481d10052 0x82a01bc3890afe 0x11841e281e5061e) (w 0xd8c26983ff058a 0xe24283801901be 0xdc30183ab08f6 0x6606384210146))) (q (q (w 0xe74128835d069d 0xdec0ab825f015a 0x5ec097802903ce 0x7442fa8461078a) (w 0xeac30180190412 0x108423d8459006e 0xe2400080c70642 0x78402040198146)) (q (w 0x29c09d4037825e 0xf842a4857f03c2 0xffc0ea812f0796 0x26c0bd804f086e) (w 0xbe41404041881e 0x67c0da813d08da 0x10426581e900fa 0x3ec04d804f086e)))))) (q (q (q (q (q (w 0xa403080bf0a6a 0x12b415a840f0afe 0x31c23d8421026a 0x8241ff812f02f6) (w 0x16242a481d1030e 0xad4318813a8053 0x10428a82508083 0x4bc1e583e101de)) (q (w 0xffc0f181dd03aa 0x55c230825f067e 0x824063847b078a 0x23c0e880290756) (w 0x1a410483ff03ce 0x400c80a30052 0x6240c3819c8003 0x11200cc2cd0092))) (q (q (w 0x82401940018002 0x600180008053 0x5ec21681d10a79 0x91c124811f02a6) (w 0x6fc0164033850a 0x187400781990762 0xb140ea820106c6 0x17c40bd83830486)) (q (w 0xdac0198127004e 0xe0c08d400f8002 0x87a016c5f1004f 0x3c016800105a6) (w 0x15dc0ba400f8002 0xaf40db85570a2a 0x13a40098018805b 0x156c2b7852d0096)))) (q (q (q (w 0x14f428785690aa6 0x660a3810a8027 0xa0a019c4d900b1 0x1514104803d032e) (w 0x29424c4041851a 0x155c29c85b50412 0x10615e80410087 0xf424c8255081d)) (q (w 0x154c2ad856f0412 0x7b400c40598a7a 0xe640bd802102e6 0x66095835d06de) (w 0x8d404a803f04f1 0x1c400c85c1090e 0xca4228844b07ba 0x141c29d854505fe))) (q (q (w 0xf40cb40198a7e 0x167a010c563038e 0x82424c8427089a 0x154200cc0190042) (w 0x16402080190086 0x14e40d182108033 0xb41e5828d07c2 0x14c2010c465057a)) (q (w 0x1e0db8545000e 0x9d2016c3850a75 0x27201ec0b508fa 0x6240c3808b03ae) (w 0x11f4166804b07fe 0x82401e850b0a56 0xf2019c02d0066 0xb401985510412))))) (q (q (q (q (w 0x640098021000e 0x6aa007c00f0002 0xb8425e401383da 0xe240b180370033) (w 0x862ae850b0a76 0x53428681ab039d 0xc0c010809b009e 0x62010c1d502f6)) (q (w 0x84207817d002e 0x157428580530946 0x10541ef84470aa2 0x14ec2fa81d1025e) (w 0xe0400080c70842 0xe0415e842c802f 0x4940054017802e 0xa429e400b831e))) (q (q (w 0x6200bc017006a 0xe0429d852b005e 0x17d200cc0170002 0x108402480890386) (w 0x31c1e5830b09d2 0x154c2ad80350a5a 0x6429e850f0ad2 0x7540fd4017802e)) (q (w 0xc0a00cc5f502f6 0x640e8402183e2 0x27a00cc0c70842 0x16ec25c402d821e) (w 0x714170803f0806 0x982017c081010e 0xba019c34b05a6 0xbe20a83e307be)))) (q (q (q (w 0x14ec24f83190a89 0x13cc24584fe806f 0xce16e8032807b 0x103a020c149081d) (w 0x5cc2074043828e 0x12e0bb840e8093 0x103a027c12b081d 0x165c207405380aa)) (q (w 0x166307840e80ab 0x103a034c1ad081d 0x5c420740718baa 0x20612b840e80fb) (w 0x103a041c1df081d 0x144207405780ae 0x2161b6840e80a3 0x103a043c21b081d))) (q (q (w 0x24207408b8136 0x2e005840e8013 0x103a010c021081d 0x74207407580ea) (w 0x196032840e803b 0xac4104800307fd 0x23e00081c109de 0x2461a0833b0751)) (q (w 0x68c190846b00c2 0xad400384fe80c3 0x25615a84fe800f 0x158a036c06d09ed) (w 0x13ba04dc2b508ea 0x28429e4095812a 0x2dc1c084f6813b 0x1ac05d83e90112)))))))) (q (q (q (q (q (q (w 0xac08181cb07a6 0x5fc0eb847d0046 0x824221812102fa 0x18425781d10bea) (w 0x108404e81a30122 0xf2c1f08413018e 0x8e022832108d6 0xa74129807d073d)) (q (w 0xc011402b8706 0xae015811a8047 0x8e04782d90045 0x3c017803f0065) (w 0x3e04780230382 0x2e2017c11b011d 0x3fc27b403380c2 0x3d40178055001e))) (q (q (w 0xca017c02f00aa 0x13ba017c02f0006 0x704003400f801e 0x1e0178003001e) (w 0x23c01180190139 0x23c16c8003000e 0xf427b4007808a 0x6600085e6801f)) (q (w 0x232011c2090451 0x1b4277402f8206 0xbfc033403389fe 0x149c298852d0a56) (w 0x4019403d800e 0x7e4049805680ab 0x9d202bc1d5064e 0x4c0054061800e)))) (q (q (q (w 0x8ec01b850900ba 0x90a009c0c7088e 0x340ea80430542 0x2640dd863d0016) (w 0x158a006c23b00b2 0xfc02e84e90076 0xb741b8800c806f 0xcc00980370102)) (q (w 0xf402a80810042 0x13dc01a8028801b 0x3601e800d0a7a 0x1040ad81ed00c9) (w 0x13c01080710096 0xd6404c83528027 0x13c11d835b005a 0x18411d801300a6))) (q (q (w 0xc0228055001a 0x4e00380ee801b 0x8c41934029801a 0x8c17b80590016) (w 0x10a427f808b0102 0x13bc063846f0796 0x8a005c0290002 0xf2c214800b00ba)) (q (w 0x32005c00109de 0xc022800b05b2 0x2c03f800c8017 0x3603080448017) (w 0x18a014c07b0a05 0x13bc00d84f7054a 0x6e00580010a06 0x11400d802b0015))))) (q (q (q (q (w 0x13bc02b80308037 0x3400d80010a06 0x99400f81508057 0x2c01580870042) (w 0xc022800d0036 0x3600080948017 0x125a00dc0030016 0x37c19384450232)) (q (w 0x1e4195401f8002 0x140c005801f099a 0x4063842109de 0x7c01484f6803f) (w 0x13da00dc0010036 0xc00d401f80f6 0xde4104840a8037 0x140c27784f70a02))) (q (q (w 0x2a427f40218002 0x2c00d84ef056a 0x6e00180210002 0x274019809b0015) (w 0x8416c801a8043 0x9c15440218006 0x11d40bd81810946 0x6c010800b03a2)) (q (w 0x19b427b400b813a 0xc00d82d90016 0x2c00b800e8017 0x3c0038258801f) (w 0x13f428180750037 0x8600084ff0016 0x189c03c81190999 0x118c14884970042)))) (q (q (q (w 0x13fc063835f0842 0x13f428184ef09e6 0x6c000800b001e 0x47200dc00f05b2) (w 0x6c0224021864e 0x13ba006c00d0037 0x8a002c00b000a 0x17ac023800503e6)) (q (w 0x108400d800f0466 0x36005800d018e 0x135c103804d0999 0x140c184770022) (w 0x101c00681a7005e 0x6c005841f07ba 0x13fc00a84ee801b 0x34000800709da))) (q (q (w 0x4e009800e8023 0x56007823306c5 0x44c12181d500e5 0x2c004801d02f6) (w 0x540068013009e 0x4c06384210932 0x16a00ac00d0022 0x13fc009800d036e)) (q (w 0x744002400d802a 0x1532002c00d0306 0x13fc2d781a70466 0x44002800b0796) (w 0x16001800f001a 0x82422482b90c11 0x7a006c1d10c06 0x4281800501be)))))) (q (q (q (q (w 0x1dc03780c2801f 0x57404180510072 0x12c03481eb0216 0x21402f84950092) (w 0x427680250a06 0x32008c005000e 0x1134210847b05de 0x140c0088415018e)) (q (w 0x13cc27c84e709de 0x3c06f84f70016 0x428080050002 0x401084ee801b) (w 0x3dc010400d801a 0x3600084ef001a 0x13dc14780010315 0x2c279800501be))) (q (q (w 0x36000800d092e 0x108400683270be9 0x3600084ef018e 0x13b400580970011) (w 0x3f427b4009800e 0xab4145400f80f6 0x64055830f061a 0xf64190847109fa)) (q (w 0xc9c0078497030a 0x13e427381e3058a 0x13bc10383ff03ca 0x3e02280010a06) (w 0x1402f85a50929 0x81c00384ed0012 0x34266800f09de 0xc9c0fb40058002)))) (q (q (w 0x3426684ef000a 0xb1c13f40058002 0xf6407e84f705de 0x7940c0817d092e) (w 0xffc162844d03c6 0x13e42738503082a 0x427984ef040e 0x81c1ff83270016)) (q (w 0x14277800d099a 0x5a000c0030002 0xb6400040058016 0x1e3368005800a) (w 0x1400382d909ed 0x30002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2387273 : (runProg 5 (evenMask 217) (s2387273,get4 s2387273 0) p2387273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h107 h108 h111 h117 h119 h123 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1500,Z3500,(R (R u1 Z18 1) u2 2)⟩,⟨Z512,(R (R Z2009 u111 111) u119 119),Z3876,Z512⟩,⟨(R u18 (R u1 Z833 1) 18),(R u62 Z2335 62),(R (R Z3978 u79 79) u121 121),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u32 Z1190 32),(R Z2776 u53 53),Z4150,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1666 1) 34),Z3614,(R u65 Z128 65)⟩,⟨(R u108 Z606 108),Z2042,Z3906,(R u108 Z606 108)⟩,⟨Z935,(R u63 Z2402 63),Z4030,Z935⟩,⟨Z1247,(R (R Z2910 u119 119) u128 128),Z1247,Z1247⟩⟩,⟨⟨Z302,(R u108 (R u98 Z1827 98) 108),Z3735,Z302⟩,⟨Z707,(R u34 Z2134 34),Z3932,Z707⟩,⟨Z1021,(R u34 (R u18 Z2561 18) 34),(R Z4058 u93 93),Z1021⟩,⟨Z1341,(R (R Z3119 u123 123) u128 128),Z1341,Z1341⟩⟩,⟨⟨Z401,(R u98 Z1932 98),Z3823,Z401⟩,⟨(R u32 Z783 32),(R u108 (R u107 Z2259 107) 108),Z3957,(R u32 Z783 32)⟩,⟨(R u82 Z1115 82),Z2655,(R Z4127 u109 109),(R u82 Z1115 82)⟩,⟨(R u32 Z1406 32),Z3339,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u62 (R u32 Z1504 32) 62),Z3543,(R u65 Z28 65)⟩,⟨Z524,Z2016,Z3882,Z524⟩,⟨(R u82 (R u65 Z859 65) 82),(R u62 Z2343 62),(R Z3986 u93 93),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 Z1200 32),Z2859,Z4163,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1735 98),Z3619,(R u1 Z206 1)⟩,⟨Z622,Z2047,Z3914,Z622⟩,⟨Z960,(R Z2459 u64 64),Z4038,Z960⟩,⟨Z1259,(R (R Z2934 u59 59) u61 61),Z1259,Z1259⟩⟩,⟨⟨Z315,(R u108 (R u98 Z1839 98) 108),Z3759,Z315⟩,⟨Z721,(R u108 (R u98 Z2157 98) 108),(R Z3937 u121 121),Z721⟩,⟨(R u117 Z1065 117),(R u98 (R u82 Z2587 82) 98),(R Z4063 u93 93),(R u117 Z1065 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R u62 (R Z3201 u61 61) 62) u64 64),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1944 98),Z3835,(R u1 Z414 1)⟩,⟨Z788,(R u108 Z2266 108),(R Z3962 u79 79),Z788⟩,⟨(R (R Z1151 u31 31) u55 55),Z2670,Z4133,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1418,Z3441,Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u62 (R u32 Z1516 32) 62),Z3575,(R u1 Z89 1)⟩,⟨(R u107 Z542 107),Z2021,Z3886,(R u107 Z542 107)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2368,Z4000,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1212,Z2878,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1740 98),Z3639,(R u65 Z231 65)⟩,⟨Z632,Z2054,(R Z3919 u79 79),Z632⟩,⟨(R u18 Z982 18),(R u108 Z2479 108),Z4046,(R u18 Z982 18)⟩,⟨(R u18 Z1296 18),(R (R Z3016 u121 121) u126 126),(R u18 Z1296 18),(R u18 Z1296 18)⟩⟩,⟨⟨Z332,(R Z1877 u53 53),Z3764,Z332⟩,⟨(R Z748 u31 31),(R u108 (R u107 Z2250 107) 108),Z3944,(R Z748 u31 31)⟩,⟨(R u18 Z1081 18),(R (R Z2619 u55 55) u59 59),(R Z4104 u109 109),(R u18 Z1081 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3319,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z1958,Z3860,(R u65 Z443 65)⟩,⟨(R u32 Z794 32),Z2285,(R Z3967 u79 79),(R u32 Z794 32)⟩,⟨Z1158,Z2696,(R Z4138 u121 121),Z1158⟩,⟨Z1429,Z3463,Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3591,(R u1 Z103 1)⟩,⟨(R u107 Z554 107),Z2034,Z3899,(R u107 Z554 107)⟩,⟨(R u82 Z912 82),(R u63 Z2390 63),Z4013,(R u82 Z912 82)⟩,⟨(R Z1234 u96 96),(R (R Z2884 u55 55) u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z287,(R u107 Z1789 107),Z3680,Z287⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z2059,(R Z3924 u93 93),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨(R u82 Z1007 82),(R (R Z2538 u97 97) u121 121),(R Z4053 u93 93),(R u82 Z1007 82)⟩,⟨(R u82 Z1316 82),(R (R Z3093 u59 59) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z348 u79 79),Z1905,Z3787,(R Z348 u79 79)⟩,⟨Z778,(R u108 (R u107 Z2255 107) 108),(R Z3951 u109 109),Z778⟩,⟨(R u18 Z1094 18),(R (R Z2645 u119 119) u123 123),Z4112,(R u18 Z1094 18)⟩,⟨(R u32 Z1399 32),Z3328,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨(R u65 Z450 65),(R Z1983 u55 55),Z3868,(R u65 Z450 65)⟩,⟨Z816,Z2329,(R Z3973 u79 79),Z816⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u117 Z2749 117) u119 119),Z4146,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3489,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1501 32),Z3521,(R u65 Z24 65)⟩,⟨Z513,(R (R Z2010 u111 111) u119 119),Z3879,Z513⟩,⟨(R u18 (R u1 Z836 1) 18),(R u62 Z2339 62),(R Z3979 u79 79),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u32 Z1191 32),(R u117 Z2782 117),Z4154,(R u32 Z1191 32)⟩⟩,⟨⟨Z172,(R u34 (R u1 Z1668 1) 34),Z3615,Z172⟩,⟨Z612,Z2043,(R Z3908 u109 109),Z612⟩,⟨Z941,Z2450,(R Z4031 u121 121),Z941⟩,⟨Z1248,(R Z2911 u128 128),Z1248,Z1248⟩⟩,⟨⟨Z305,(R u98 Z1828 98),Z3739,Z305⟩,⟨Z718,(R u108 (R u98 Z2145 98) 108),Z3933,Z718⟩,⟨Z1023,(R u98 (R u82 Z2577 82) 98),(R Z4059 u93 93),Z1023⟩,⟨Z1344,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1344,Z1344⟩⟩,⟨⟨Z404,(R u98 Z1936 98),Z3826,Z404⟩,⟨Z784,(R u108 Z2261 108),(R Z3958 u121 121),Z784⟩,⟨Z1129,Z2656,(R Z4129 u109 109),Z1129⟩,⟨(R u32 Z1407 32),Z3341,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u62 Z1510 62),Z3546,(R u65 Z29 65)⟩,⟨Z529,Z2017,Z3883,Z529⟩,⟨(R u82 (R u65 Z862 65) 82),Z2344,(R Z3997 u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u32 Z1202 32),Z2871,(R Z4165 u121 121),(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1736 98),Z3620,(R u1 Z211 1)⟩,⟨Z628,Z2051,(R Z3915 u121 121),Z628⟩,⟨Z961,(R (R Z2460 u44 44) u64 64),(R Z4040 u109 109),Z961⟩,⟨Z1264,(R u62 Z2966 62),Z1264,Z1264⟩⟩,⟨⟨Z318,Z1852,Z3761,Z318⟩,⟨Z723,(R u108 (R u107 Z2198 107) 108),Z3938,Z723⟩,⟨(R Z1070 u93 93),Z2594,(R Z4083 u109 109),(R Z1070 u93 93)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z417 1),(R u98 Z1948 98),Z3837,(R u1 Z417 1)⟩,⟨(R u32 Z789 32),(R u108 Z2267 108),(R Z3963 u79 79),(R u32 Z789 32)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2678,Z4134,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1423,Z3458,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1548 u93 93) u96 96) u126 126),Z3579,(R u1 Z99 1)⟩,⟨Z546,Z2025,Z3895,Z546⟩,⟨(R u82 Z907 82),Z2370,Z4006,(R u82 Z907 82)⟩,⟨Z1214,(R (R Z2880 u55 55) u64 64),Z1214,Z1214⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3641,(R u65 Z232 65)⟩,⟨Z633,Z2055,Z3920,Z633⟩,⟨(R u18 Z983 18),(R (R Z2485 u111 111) u128 128),(R Z4047 u121 121),(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),Z3071,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z336,(R u117 Z1881 117),Z3765,Z336⟩,⟨(R Z749 u31 31),(R u108 (R u107 Z2252 107) 108),(R Z3945 u93 93),(R Z749 u31 31)⟩,⟨(R u18 Z1082 18),Z2624,Z4105,(R u18 Z1082 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3323,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z1962,Z3861,(R u65 Z446 65)⟩,⟨(R u32 Z796 32),(R Z2299 u61 61),(R Z3969 u79 79),(R u32 Z796 32)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2697,Z4139,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1455,Z3465,Z1455,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3595,(R u65 Z118 65)⟩,⟨(R u107 Z558 107),Z2039,Z3900,(R u107 Z558 107)⟩,⟨(R u82 Z914 82),(R u63 Z2392 63),Z4014,(R u82 Z914 82)⟩,⟨Z1235,(R (R Z2906 u119 119) u128 128),Z1235,Z1235⟩⟩,⟨⟨Z288,(R u107 Z1790 107),Z3686,Z288⟩,⟨Z671,Z2070,Z3926,Z671⟩,⟨(R u82 Z1009 82),(R u34 (R u18 Z2551 18) 34),(R (R Z4055 u93 93) u109 109),(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),(R (R (R Z3094 u44 44) u59 59) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z350 u79 79),(R u34 Z1910 34),Z3794,(R Z350 u79 79)⟩,⟨Z779,(R u108 (R u107 Z2256 107) 108),Z3952,Z779⟩,⟨(R u82 Z1103 82),(R (R Z2646 u119 119) u123 123),(R Z4124 u109 109),(R u82 Z1103 82)⟩,⟨(R u32 Z1400 32),Z3333,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1984 u55 55),Z3873,(R u65 Z452 65)⟩,⟨Z818,Z2330,(R Z3974 u79 79),Z818⟩,⟨Z1182,Z2753,(R Z4147 u121 121),Z1182⟩,⟨(R (R Z1470 u31 31) u61 61),Z3491,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1502 32),Z3524,(R u65 Z25 65)⟩,⟨Z517,Z2011,Z3880,Z517⟩,⟨(R u18 (R u1 Z838 1) 18),(R u62 Z2341 62),Z3984,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u32 Z1196 32),(R u117 Z2783 117),(R Z4155 u121 121),(R u32 Z1196 32)⟩⟩,⟨⟨Z184,(R u34 (R u1 Z1669 1) 34),Z3616,Z184⟩,⟨Z618,Z2045,Z3909,Z618⟩,⟨Z948,(R (R Z2456 u44 44) u64 64),Z4032,Z948⟩,⟨Z1254,Z2922,Z1254,Z1254⟩⟩,⟨⟨Z308,(R u98 Z1829 98),Z3756,Z308⟩,⟨Z719,(R u98 Z2148 98),Z3934,Z719⟩,⟨(R Z1046 u53 53),(R u98 (R u82 Z2583 82) 98),(R Z4061 u93 93),(R Z1046 u53 53)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z405,(R u98 Z1942 98),Z3829,Z405⟩,⟨(R u32 Z785 32),(R u108 Z2262 108),Z3959,(R u32 Z785 32)⟩,⟨Z1132,Z2664,(R (R Z4130 u109 109) u121 121),Z1132⟩,⟨(R u32 Z1412 32),Z3424,(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u62 (R u32 Z1513 32) 62),Z3553,(R u65 Z31 65)⟩,⟨(R Z536 u43 43),Z2019,Z3884,(R Z536 u43 43)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u62 Z2348 62),(R Z3998 u109 109),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1205,Z2872,Z1205,Z1205⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1737 98),Z3632,(R u65 Z225 65)⟩,⟨Z630,Z2052,Z3916,Z630⟩,⟨(R u18 Z972 18),(R u108 Z2472 108),Z4041,(R u18 Z972 18)⟩,⟨(R (R Z1286 u93 93) u121 121),Z2968,(R (R Z1286 u93 93) u121 121),(R (R Z1286 u93 93) u121 121)⟩⟩,⟨⟨Z320,Z1854,Z3762,Z320⟩,⟨Z735,(R u108 (R u107 Z2205 107) 108),(R Z3940 u79 79),Z735⟩,⟨Z1076,(R (R Z2615 u55 55) u59 59),Z4095,Z1076⟩,⟨(R (R Z1389 u95 95) u123 123),Z3317,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1949 98),Z3854,(R u65 Z437 65)⟩,⟨(R u32 Z791 32),(R u108 Z2268 108),(R Z3964 u79 79),(R u32 Z791 32)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2680,Z4135,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1424,Z3460,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1623 32),Z3582,(R u1 Z101 1)⟩,⟨(R u107 Z547 107),Z2028,Z3896,(R u107 Z547 107)⟩,⟨(R u82 Z909 82),(R (R Z2376 u109 109) u126 126),Z4009,(R u82 Z909 82)⟩,⟨Z1218,(R (R Z2881 u55 55) u64 64),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z238 65),Z1746,Z3651,(R u65 Z238 65)⟩,⟨Z634,Z2056,Z3922,Z634⟩,⟨(R u18 Z985 18),Z2488,Z4048,(R u18 Z985 18)⟩,⟨(R u18 Z1303 18),Z3086,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z342,Z1882,Z3773,Z342⟩,⟨(R Z750 u31 31),(R u108 (R u107 Z2253 107) 108),Z3947,(R Z750 u31 31)⟩,⟨(R u18 Z1087 18),(R (R Z2641 u119 119) u123 123),Z4107,(R u18 Z1087 18)⟩,⟨Z1394,Z3325,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z447 65),(R Z1979 u55 55),Z3864,(R u65 Z447 65)⟩,⟨(R u32 Z797 32),(R Z2300 u61 61),(R (R Z3971 u79 79) u109 109),(R u32 Z797 32)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2699,Z4142,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,Z3467,Z1464,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3596,(R u65 Z125 65)⟩,⟨(R Z588 u44 44),Z2040,Z3901,(R Z588 u44 44)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u63 Z2396 63),(R Z4024 u109 109),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1236,(R (R Z2907 u119 119) u128 128),Z1236,Z1236⟩⟩,⟨⟨(R Z296 u66 66),(R u107 Z1792 107),Z3691,(R Z296 u66 66)⟩,⟨Z694,Z2083,(R Z3930 u109 109),Z694⟩,⟨(R u82 Z1010 82),(R u34 (R u18 Z2557 18) 34),(R Z4056 u93 93),(R u82 Z1010 82)⟩,⟨(R u82 Z1325 82),(R (R (R Z3096 u44 44) u59 59) u64 64),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z351 u79 79),(R u34 Z1916 34),Z3800,(R Z351 u79 79)⟩,⟨(R u32 Z780 32),(R u108 (R u107 Z2257 107) 108),Z3953,(R u32 Z780 32)⟩,⟨(R u82 Z1107 82),Z2647,(R Z4125 u109 109),(R u82 Z1107 82)⟩,⟨(R u32 Z1401 32),Z3335,(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z486,(R (R Z2005 u111 111) u119 119),Z3874,Z486⟩,⟨Z821,Z2331,(R Z3975 u79 79),Z821⟩,⟨(R u32 Z1184 32),(R u62 Z2767 62),(R Z4148 u121 121),(R u32 Z1184 32)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3495,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1503 32),Z3540,(R u65 Z26 65)⟩,⟨Z518,Z2013,Z3881,Z518⟩,⟨(R u18 (R u1 Z840 1) 18),Z2342,(R Z3985 u93 93),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 Z1197 32),(R Z2805 u126 126),(R Z4162 u121 121),(R u32 Z1197 32)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R Z1729 u2 2) 34),Z3618,(R Z191 u66 66)⟩,⟨Z621,Z2046,Z3911,Z621⟩,⟨Z952,(R (R Z2458 u44 44) u64 64),(R Z4034 u93 93),Z952⟩,⟨Z1256,(R (R Z2933 u59 59) u61 61),Z1256,Z1256⟩⟩,⟨⟨Z310,(R u108 (R u98 Z1836 98) 108),Z3758,Z310⟩,⟨Z720,(R u108 (R u98 Z2154 98) 108),Z3936,Z720⟩,⟨(R u117 Z1053 117),(R u98 (R u82 Z2586 82) 98),(R (R Z4062 u93 93) u121 121),(R u117 Z1053 117)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z411 1),(R u98 Z1943 98),Z3830,(R u1 Z411 1)⟩,⟨(R u32 Z787 32),(R u108 Z2265 108),(R Z3961 u79 79),(R u32 Z787 32)⟩,⟨Z1135,Z2665,(R Z4131 u109 109),Z1135⟩,⟨(R u32 Z1413 32),Z3437,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u62 (R u32 Z1515 32) 62),Z3559,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z541,Z2020,Z3885,Z541⟩,⟨(R u82 (R u65 Z866 65) 82),(R u62 Z2349 62),Z3999,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1211,Z2875,Z1211,Z1211⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1739 98),Z3635,(R u65 Z227 65)⟩,⟨Z631,Z2053,Z3918,Z631⟩,⟨(R u18 Z981 18),(R u108 Z2474 108),Z4043,(R u18 Z981 18)⟩,⟨(R u18 Z1290 18),Z2969,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z329,Z1867,Z3763,Z329⟩,⟨(R Z747 u31 31),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3941,(R Z747 u31 31)⟩,⟨(R u18 Z1077 18),(R (R Z2616 u55 55) u59 59),(R Z4097 u121 121),(R u18 Z1077 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3318,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z440 65),Z1955,Z3858,(R u65 Z440 65)⟩,⟨(R u32 Z793 32),(R u108 Z2269 108),(R (R Z3965 u79 79) u93 93),(R u32 Z793 32)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2682,Z4137,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1428,Z3462,Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3589,(R u1 Z102 1)⟩,⟨(R u107 Z548 107),Z2031,(R Z3897 u79 79),(R u107 Z548 107)⟩,⟨(R u82 Z910 82),(R u63 Z2385 63),(R Z4011 u121 121),(R u82 Z910 82)⟩,⟨Z1227,(R (R Z2883 u55 55) u64 64),Z1227,Z1227⟩⟩,⟨⟨Z275,(R Z1770 u43 43),Z3668,Z275⟩,⟨Z640,Z2057,Z3923,Z640⟩,⟨(R u82 Z1000 82),(R Z2511 u53 53),(R Z4051 u93 93),(R u82 Z1000 82)⟩,⟨(R u18 Z1305 18),(R (R (R Z3092 u44 44) u59 59) u64 64),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z345,(R u117 Z1894 117),Z3784,Z345⟩,⟨Z777,(R u108 (R u107 Z2254 107) 108),Z3949,Z777⟩,⟨(R u18 Z1089 18),(R (R Z2642 u119 119) u123 123),Z4110,(R u18 Z1089 18)⟩,⟨(R u32 Z1395 32),Z3327,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨(R u65 Z449 65),(R Z1982 u55 55),Z3866,(R u65 Z449 65)⟩,⟨Z814,(R Z2302 u61 61),(R Z3972 u79 79),Z814⟩,⟨(R (R Z1180 u95 95) u119 119),(R u117 Z2745 117),Z4145,(R (R Z1180 u95 95) u119 119)⟩,⟨(R Z1468 u31 31),Z3488,(R Z1468 u31 31),(R Z1468 u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R u1 Z1663 1) 34),Z3613,(R u65 Z127 65)⟩,⟨(R Z590 u44 44),Z2041,(R Z3902 u93 93),(R Z590 u44 44)⟩,⟨Z917,(R u63 Z2398 63),Z4025,Z917⟩,⟨Z1242,(R (R Z2909 u119 119) u128 128),Z1242,Z1242⟩⟩,⟨⟨Z300,(R Z1795 u97 97),Z3733,Z300⟩,⟨Z695,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3931,Z695⟩,⟨(R u82 Z1011 82),(R u34 (R u18 Z2560 18) 34),(R Z4057 u93 93),(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),(R u108 Z3117 108),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z400,(R u34 Z1922 34),Z3813,Z400⟩,⟨Z782,(R u108 (R u107 Z2258 107) 108),Z3955,Z782⟩,⟨(R u82 Z1113 82),Z2652,(R Z4126 u109 109),(R u82 Z1113 82)⟩,⟨Z1404,Z3337,Z1404,Z1404⟩⟩,⟨⟨Z497,(R (R Z2008 u111 111) u119 119),Z3875,Z497⟩,⟨(R (R Z828 u79 79) u96 96),(R u62 Z2332 62),(R Z3977 u79 79),(R (R Z828 u79 79) u96 96)⟩,⟨(R u32 Z1187 32),(R u62 Z2768 62),Z4149,(R u32 Z1187 32)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3496,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2387273 ok2387273)
