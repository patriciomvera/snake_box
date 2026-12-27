import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s2577354 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885770304) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906218125) (lf 1712329) (lf 3195139)) (node (lf 79174434898054) (lf 12685090997) (lf 136903762043081) (lf 3440961)) (node (lf 7969822186296669536392) (lf 103366643826842) (lf 1876195) (lf 3424633)) (node (lf 10773348927599370633250) (lf 1876181) (lf 68727597867123) (lf 15369207836))) (node (node (node (lf 2617434119) (lf 16241942642) (lf 2617434119) (lf 2617434119)) (lf 532529) (lf 133605361344659) (lf 3522833)) (node (lf 82814444134824463330082835) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3359063)) (node (lf 120407060603019) (lf 68723839311901) (lf 66527500754985) (lf 3473791)) (node (lf 6912663591) (lf 14027399367) (lf 139104933028021) (lf 14362632278))) (node (node (node (lf 900803498022609030) (lf 14630600794) (lf 900803498022609030) (lf 900803498022609030)) (lf 63225610018867) (lf 16443482325) (lf 3227941)) (node (lf 1677910023) (lf 66524279119897) (lf 16980353243) (lf 3162467)) (node (lf 14832345243) (lf 7084401006900703232156) (lf 7315742797) (lf 9664512016)) (node (lf 15637749927) (lf 14698504331) (lf 136905641107641) (lf 102266795671606))) (node (node (node (lf 13624369291) (lf 16643981414) (lf 13624369291) (lf 13624369291)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3359031)) (node (lf 118209782145159) (lf 136902151184537) (lf 14832836817) (lf 3441009)) (node (lf 1581213) (lf 614467) (lf 1990771) (lf 15369175064)) (node (lf 102266125508770) (lf 15906611405) (lf 139104664395965) (lf 117660227125306)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 3288653839) (lf 63227757764691) (lf 3293443)) (node (lf 10035244958226898321416) (lf 1499191) (lf 14564368537) (lf 3547567)) (node (lf 3959660571) (lf 1548349) (lf 57731273482311) (lf 3187075)) (node (lf 1417385) (lf 12027664485213765386246) (lf 68727329415221) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 16913031292) (lf 10134610055) (lf 10134610055)) (lf 35737416572945) (lf 8929206034056095482002) (lf 3490073)) (node (lf 12013723795) (lf 100617260679318) (lf 120410684874907) (lf 3490135)) (node (lf 837755303000948874) (lf 95509714816837451367415836) (lf 136355080077512) (lf 85771570872336)) (node (lf 100066833784994) (lf 14564335817) (lf 9298276040562678857908) (lf 1335397))) (node (node (node (lf 1812062219) (lf 835685) (lf 1812062219) (lf 1812062219)) (lf 63225610002451) (lf 48934106587207) (lf 3162407)) (node (lf 3691175955) (lf 66524279021593) (lf 139103053766861) (lf 3408231)) (node (lf 6375563287) (lf 35738222010417) (lf 139104127393965) (lf 138548129792016)) (node (lf 15637881001) (lf 6241755211) (lf 1121530463204868280) (lf 117659958689846))) (node (node (node (lf 42333143965709) (lf 16912449642) (lf 42333143965709) (lf 42333143965709)) (lf 1482805) (lf 1777753) (lf 3506487)) (node (lf 963870386017198214) (lf 1531963) (lf 14765719760) (lf 3359091)) (node (lf 1581201) (lf 1663171) (lf 1666395641519816754) (lf 136349643374616)) (node (lf 3288703019) (lf 1712331) (lf 139104060407996) (lf 12483084346)))) (node (node (node (node (lf 1335443) (lf 1876035) (lf 1335443) (lf 1335443)) (lf 166029477330958) (lf 120410953392339) (lf 3449251)) (node (lf 1204243) (lf 30239992635415) (lf 16711884953) (lf 3293509)) (node (lf 6107127827) (lf 68723839311931) (lf 1612345848116297798) (lf 3416479)) (node (lf 1876141) (lf 14430036103) (lf 112434676543674628493180980) (lf 12482723875))) (node (node (node (lf 13355901063) (lf 14362132566) (lf 13355901063) (lf 13355901063)) (lf 106114751766673) (lf 5704933397) (lf 3359007)) (node (lf 14161436819) (lf 35737953558569) (lf 120960977551514) (lf 3440987)) (node (lf 8043618171440365453450) (lf 139101174472891) (lf 59930564976683) (lf 102264245534736)) (node (lf 3825541159) (lf 15638012041) (lf 66528305946681) (lf 868387))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 92487031319405306755432466) (lf 12617996333166656897046) (lf 3408175)) (node (lf 5838659591) (lf 106115288719529) (lf 16980353229) (lf 3342697)) (node (lf 1288081172219478030) (lf 1441222253865304120) (lf 8657936489) (lf 100065759117336)) (node (lf 3959791659) (lf 7315529805) (lf 68727329366077) (lf 12214648886))) (node (node (lf 918828892453707914) (lf 7852171315) (lf 66526426865689) (lf 3391803)) (node (lf 48929945346057) (lf 32439015923739) (lf 106994141352965631956762658) (lf 3506547)) (node (lf 352291) (lf 11953940565911115726914) (lf 134706483585203) (lf 100066027552796)) (node (lf 11879686315) (lf 1663119) (lf 8658067577) (lf 138550948364346)))) (node (node (node (node (lf 1006706695) (lf 1597542) (lf 1006706695) (lf 1006706695)) (lf 401453) (lf 120410819158163) (lf 3383707)) (node (lf 5570224147) (lf 1396146124410372118) (lf 50033349713947) (lf 3244363)) (node (lf 50031738707987) (lf 35738221977629) (lf 1908841) (lf 3359103)) (node (lf 3691323431) (lf 5973286983) (lf 136905641320629) (lf 1597475))) (node (node (node (lf 40133852274697) (lf 138552827412566) (lf 40133852274697) (lf 40133852274697)) (lf 105564995944592) (lf 14832804051) (lf 3490079)) (node (lf 954848893111279762) (lf 66524279136297) (lf 68725718556701) (lf 3244381)) (node (lf 51131384569883) (lf 139100906021021) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 7046897705) (lf 58829979607051) (lf 13872496542763149099064) (lf 16643981347))) (node (node (node (lf 10403045515) (lf 16912449637) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 119311441748119) (lf 3522863)) (node (lf 100615582834823) (lf 136901614297241) (lf 9298154428528259072156) (lf 3457387)) (node (lf 10537345169) (lf 12953526449) (lf 1657395038865129552) (lf 13087473688)) (node (lf 7181131819) (lf 15906480331) (lf 14020102025498824769596) (lf 138550679928886))) (node (node (lf 122891) (lf 7852236853) (lf 119311441764505) (lf 3277117)) (node (lf 10268893321) (lf 1414163272302936090) (lf 827491) (lf 3342709)) (node (lf 1400995) (lf 1679561) (lf 1099011914909499570) (lf 13087506460)) (node (lf 12685025453) (lf 5436416017) (lf 8658034753) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 133053792796736) (lf 1138823) (lf 1138823)) (lf 8707709976289488486540) (lf 14027399313) (lf 3227907)) (node (lf 1187857) (lf 16443187381) (lf 119311441666201) (lf 3473729)) (node (lf 1269787) (lf 103366643761306) (lf 1908965) (lf 3449251)) (node (lf 1384611) (lf 1026937276964864194) (lf 66528306159701) (lf 10469818396))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 401425) (lf 8043744303020015894674) (lf 3424531)) (node (lf 10403094675) (lf 101167352135846) (lf 121510733439179) (lf 3408215)) (node (lf 120409073885339) (lf 68723570810909) (lf 8121032745) (lf 3506559)) (node (lf 6912532487) (lf 14564270279) (lf 136905641074869) (lf 14630469667))) (node (node (node (lf 900812294115631238) (lf 133055537627226) (lf 900812294115631238) (lf 900812294115631238)) (lf 63225878454323) (lf 14832803989) (lf 3260709)) (node (lf 3691192343) (lf 35737953443865) (lf 14832853149) (lf 3309923)) (node (lf 14832607389) (lf 9298010295745849426076) (lf 7315742765) (lf 9664544784)) (node (lf 12416589993) (lf 981896882577490058) (lf 136905574121688) (lf 105565330604086))) (node (node (node (lf 13624500363) (lf 16912449638) (lf 13624500363) (lf 13624500363)) (lf 8929061901273753084066) (lf 118761685926038) (lf 3408183)) (node (lf 819738705199775878) (lf 7084382990303170461848) (lf 1810649) (lf 3457393)) (node (lf 12953264273) (lf 680003) (lf 64329148555315) (lf 10201382936)) (node (lf 94569476931722) (lf 14832738445) (lf 139104597410012) (lf 119859250413626)))) (node (node (node (node (lf 1204363) (lf 14362894422) (lf 1204363) (lf 1204363)) (lf 2886000655) (lf 63228026216531) (lf 3326211)) (node (lf 10035389090457605750792) (lf 31339772796967) (lf 136903762026649) (lf 3178821)) (node (lf 6107144219) (lf 35738222026805) (lf 57731273482279) (lf 3219847)) (node (lf 1482921) (lf 14430052551) (lf 68727597867093) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 4362477609) (lf 1744981) (lf 3522841)) (node (lf 14161207443) (lf 1515577) (lf 120960977617098) (lf 3539287)) (node (lf 981870491076804746) (lf 106115557187765) (lf 136355080077480) (lf 9663963152)) (node (lf 92370185240710) (lf 15638077641) (lf 2039929) (lf 1876131))) (node (node (node (lf 2885804043) (lf 1876070) (lf 2885804043) (lf 2885804043)) (lf 63225878437907) (lf 48934106587159) (lf 3162411)) (node (lf 5838659603) (lf 94298575369917379513745432) (lf 139103053766813) (lf 3424615)) (node (lf 6375563279) (lf 70922862567481) (lf 138554371768524) (lf 85772107743256)) (node (lf 15637749897) (lf 7315497035) (lf 136904768684216) (lf 119858981978166))) (node (node (node (lf 112711552835723) (lf 136355683172466) (lf 112711552835723) (lf 112711552835723)) (lf 3825639475) (lf 66526426882133) (lf 3522871)) (node (lf 963870385950048390) (lf 33539064487979) (lf 1859683) (lf 3391859)) (node (lf 105563586494608) (lf 1728707) (lf 1666395641519685682) (lf 138548666662936)) (node (lf 4094009387) (lf 1712327) (lf 1139544861982818492) (lf 12483117114)))) (node (node (node (node (lf 1597587) (lf 1597541) (lf 1597587) (lf 1597587)) (lf 166029074677774) (lf 133605092925651) (lf 3482023)) (node (lf 1812111379) (lf 1396146674501828646) (lf 136903761928345) (lf 3342661)) (node (lf 3959644171) (lf 68723570860085) (lf 1612345848116297766) (lf 3441021)) (node (lf 1876149) (lf 963880284776317062) (lf 112434676557187076642734132) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 14362165334) (lf 13356032135) (lf 13356032135)) (lf 106114751733905) (lf 7852466261) (lf 3408159)) (node (lf 15944596496403) (lf 35737953558553) (lf 120410617757850) (lf 3473755)) (node (lf 981886983751221386) (lf 139100906021045) (lf 58830516477995) (lf 105562780467216)) (node (lf 3825606697) (lf 8560262142083443769480) (lf 13872528070710125199448) (lf 1335402))) (node (node (node (lf 9597722763) (lf 16242221170) (lf 9597722763) (lf 9597722763)) (lf 102816619602099) (lf 12617996333166656798742) (lf 3440943)) (node (lf 5838921751) (lf 106115288719513) (lf 14832738461) (lf 3359083)) (node (lf 157236471218198) (lf 1441222253865304112) (lf 7315726417) (lf 102264782405656)) (node (lf 7181017131) (lf 7315628109) (lf 68727329235005) (lf 12214681654))) (node (node (lf 1171471) (lf 4094107701) (lf 66526426767385) (lf 3473723)) (node (lf 48932092846103) (lf 11584825526706189451290) (lf 125359560868002) (lf 3539315)) (node (lf 417827) (lf 1646787) (lf 134156727894226) (lf 102265050841116)) (node (lf 12684992683) (lf 114362766901390) (lf 1056893) (lf 12885450816)))) (node (node (node (node (lf 1543626759) (lf 868419) (lf 1543626759) (lf 1543626759)) (lf 4362477609) (lf 133605361377491) (lf 3375377)) (node (lf 3422773267) (lf 101717107957911) (lf 12765570287955625001034) (lf 3342667)) (node (lf 50031738707979) (lf 68723839311925) (lf 8121032807) (lf 3383707)) (node (lf 6912548903) (lf 7047028807) (lf 139104664576213) (lf 1335363))) (node (node (node (lf 84122371432583) (lf 14630559834) (lf 84122371432583) (lf 84122371432583)) (lf 105564995911824) (lf 16443416787) (lf 3522847)) (node (lf 954862087250813074) (lf 66524279136281) (lf 12839352759550854397980) (lf 3342685)) (node (lf 10478020865789331144716) (lf 139101174472885) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 11879653543) (lf 12175256454401242972170) (lf 13872528070709319761976) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 16913309820) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 119311441649815) (lf 3162419)) (node (lf 118207768879239) (lf 136902151184565) (lf 6376087639) (lf 3285391)) (node (lf 1286297) (lf 106115490054320) (lf 1657395038865129520) (lf 117657945423896)) (node (lf 7181000715) (lf 13758980237) (lf 14020102025498287898684) (lf 105565599039546))) (node (node (lf 122887) (lf 12416622771) (lf 14564384969) (lf 3350935)) (node (lf 12416393367) (lf 1414162721943142426) (lf 860261) (lf 3252619)) (node (lf 1466531) (lf 1745097) (lf 1099011914909499570) (lf 117658213859356)) (node (lf 15906250925) (lf 1513254010118275088) (lf 1056833) (lf 12885729344))))) (node (node (node (node (node (lf 1204359) (lf 136352327729216) (lf 1204359) (lf 1204359)) (lf 3288686631) (lf 1712273) (lf 3260675)) (node (lf 44531361898505) (lf 16443220149) (lf 136903762043033) (lf 3506497)) (node (lf 1946378259) (lf 846779546229620890) (lf 1941733) (lf 3473785)) (node (lf 1417379) (lf 1630279) (lf 66528306159669) (lf 10469851164))) (node (node (node (lf 10134560903) (lf 16644595832) (lf 10134560903) (lf 10134560903)) (lf 35737416605713) (lf 8929188018558074372242) (lf 3293461)) (node (lf 12013707411) (lf 101167352135830) (lf 121510733439131) (lf 3424599)) (node (lf 120409073868947) (lf 68723570745373) (lf 108807751456828358694338600) (lf 3539327)) (node (lf 88859811120682653817520134) (lf 15638012103) (lf 9150688575524852891828) (lf 14631067738))) (node (node (node (lf 900812294652502150) (lf 136354072559706) (lf 900812294652502150) (lf 900812294652502150)) (lf 32439284424723) (lf 16443416725) (lf 3309861)) (node (lf 5838675991) (lf 66524816023593) (lf 139103053766869) (lf 3342691)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 8389501005) (lf 133050571571216)) (node (lf 15637815465) (lf 1679437) (lf 136905574121656) (lf 12214362166))) (node (node (node (lf 15944059559947) (lf 16241279082) (lf 15944059559947) (lf 15944059559947)) (lf 8929043885775664726162) (lf 118761685827734) (lf 3424567)) (node (lf 963853893275631750) (lf 9150418326558640242840) (lf 1810641) (lf 3482023)) (node (lf 1253521) (lf 811075) (lf 64329148424243) (lf 10201415704)) (node (lf 102266058326154) (lf 8707854109071898132620) (lf 139104597409980) (lf 12483076154)))) (node (node (node (node (lf 1335435) (lf 14630469699) (lf 1335435) (lf 1335435)) (lf 166029477363750) (lf 63227757748243) (lf 3350935)) (node (lf 10035389090457605734408) (lf 31339772796951) (lf 16711885001) (lf 3195205)) (node (lf 50031738724379) (lf 35738222026797) (lf 57731273252903) (lf 3375485)) (node (lf 1876137) (lf 13490512007) (lf 68727597867061) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 3288670225) (lf 6241820755) (lf 3391773)) (node (lf 12013756563) (lf 35737953558581) (lf 990912328639266970) (lf 3359067)) (node (lf 981886983818403986) (lf 106115557187757) (lf 128108407095464) (lf 10939924496)) (node (lf 100066766635142) (lf 15638143177) (lf 66528306077785) (lf 835619))) (node (node (node (lf 5033287691) (lf 868453) (lf 5033287691) (lf 5033287691)) (lf 92484965266054652776169490) (lf 47834326425623) (lf 3309867)) (node (lf 47832446984211) (lf 106115288719541) (lf 16980353237) (lf 3457383)) (node (lf 6375530511) (lf 70922862534705) (lf 138554371768492) (lf 10200834072)) (node (lf 8560118009301034123400) (lf 5167996941) (lf 1121530463204868280) (lf 12214640694))) (node (node (node (lf 774704907479523466) (lf 138554706460786) (lf 774704907479523466) (lf 774704907479523466)) (lf 4094074931) (lf 66526426882121) (lf 3211577)) (node (lf 48929945346069) (lf 33539064487963) (lf 63229100089443) (lf 3424627)) (node (lf 1335331) (lf 1859779) (lf 1666395090623021106) (lf 10469269532)) (node (lf 4094042157) (lf 1712271) (lf 1056863) (lf 133053390143546)))) (node (node (node (node (lf 873787397950750854) (lf 1876163) (lf 873787397950750854) (lf 873787397950750854)) (lf 1450033) (lf 118211795902611) (lf 3514795)) (node (lf 1812127763) (lf 1396146674501828630) (lf 9150562459341049888920) (lf 3211591)) (node (lf 6107127819) (lf 68723570860077) (lf 1612345848116068390) (lf 3473789)) (node (lf 1026919682631073954) (lf 1646665) (lf 139104933028083) (lf 12885426211))) (node (node (node (lf 7305658333200028598407) (lf 133055269191766) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 105564995944616) (lf 7852499029) (lf 3440927)) (node (lf 46731190542357) (lf 66524816023607) (lf 1810525) (lf 3490139)) (node (lf 33537051025429) (lf 103916399599773) (lf 1630362445917470794) (lf 9664225296)) (node (lf 3288670217) (lf 1663051) (lf 13872528070710125199416) (lf 16241279011))) (node (node (node (lf 10403029131) (lf 16643981413) (lf 10403029131) (lf 10403029131)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3457327)) (node (lf 47832446984199) (lf 136902151184567) (lf 16980353181) (lf 3391851)) (node (lf 157236471218190) (lf 1441222253865271344) (lf 7315726385) (lf 105563317338136)) (node (lf 58827831877675) (lf 14027432139) (lf 14020102025498824900700) (lf 133053121708086))) (node (node (lf 1140973579) (lf 7852204085) (lf 14564384981) (lf 3506491)) (node (lf 10330573028832560988180) (lf 1414163272303001642) (lf 1089996469384528034) (lf 3277173)) (node (lf 811043) (lf 1679555) (lf 134156727894194) (lf 105563585773596)) (node (lf 11611234445) (lf 1712209) (lf 8658067521) (lf 13087801408)))) (node (node (node (node (lf 2617368583) (lf 1597546) (lf 2617368583) (lf 2617368583)) (lf 401449) (lf 120410953375891) (lf 3457297)) (node (lf 5570256915) (lf 101717107859607) (lf 12765570287955625000986) (lf 3244369)) (node (lf 120407060603027) (lf 35738221912093) (lf 7047274569) (lf 3408255)) (node (lf 56628540153895) (lf 5973352521) (lf 139104664576181) (lf 1597603))) (node (node (node (lf 110510650499207) (lf 15369715802) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 14832836821) (lf 3178789)) (node (lf 1237015) (lf 35737953542169) (lf 14832853205) (lf 3318163)) (node (lf 10478164998020038606868) (lf 139101174472877) (lf 1941613) (lf 9664503824)) (node (lf 12416524455) (lf 14698520779) (lf 136905641238745) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 868454) (lf 13624270987) (lf 13624270987)) (lf 133602945163411) (lf 118211661586583) (lf 3277107)) (node (lf 118209782161559) (lf 136901614280857) (lf 778331) (lf 3375473)) (node (lf 12953297041) (lf 1597507) (lf 1657395038864932912) (lf 119856968712216)) (node (lf 90068884532266470469812234) (lf 14832771277) (lf 139104664527069) (lf 12482797626))) (node (node (lf 9731956875) (lf 12685058227) (lf 16711885015) (lf 3375425)) (node (lf 14563877015) (lf 103916399648923) (lf 893029) (lf 3375481)) (node (lf 1859747) (lf 1876169) (lf 133605831098546) (lf 119857237147676)) (node (lf 12684992653) (lf 1712333) (lf 3162371) (lf 15369502784))))) (node (node (node (node (node (lf 1335431) (lf 138551351017536) (lf 1335431) (lf 1335431)) (lf 3288686607) (lf 1728595) (lf 3285391)) (node (lf 44533509398543) (lf 9002857885867424759956) (lf 16711885013) (lf 3522881)) (node (lf 1946378251) (lf 102816283967642) (lf 2007269) (lf 3539321)) (node (lf 1482915) (lf 56630687899719) (lf 68727329415253) (lf 133051376877596))) (node (node (node (lf 11208302727) (lf 16912449603) (lf 11208302727) (lf 11208302727)) (lf 4362477613) (lf 8929206032956583854226) (lf 3424537)) (node (lf 10403111059) (lf 101167352037526) (lf 121510733373595) (lf 3473751)) (node (lf 120409073868939) (lf 95509714830349899919687724) (lf 136904835670185) (lf 83572547584016)) (node (lf 100616656707719) (lf 13490512009) (lf 9298262528114529304756) (lf 1876003))) (node (node (node (lf 1138699) (lf 138553095848026) (lf 1138699) (lf 1138699)) (lf 63225878470707) (lf 1761367) (lf 3326245)) (node (lf 47832447000599) (lf 66524816023577) (lf 121510733455517) (lf 3359079)) (node (lf 1812127759) (lf 1581121) (lf 8389500973) (lf 136349106503696)) (node (lf 12416524425) (lf 5436448843) (lf 136905573990584) (lf 13087719478))) (node (node (node (lf 24740957921293) (lf 16643981418) (lf 24740957921293) (lf 24740957921293)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3473719)) (node (lf 963870386017198226) (lf 9150449853405299277976) (lf 1777873) (lf 3539313)) (node (lf 1581209) (lf 1630403) (lf 1666395641519816786) (lf 133051108442136)) (node (lf 1417261) (lf 14027415751) (lf 139104597278908) (lf 15369453626)))) (node (node (node (node (lf 1597579) (lf 14631329882) (lf 1597579) (lf 1597579)) (lf 166029477363726) (lf 63228026183699) (lf 3416479)) (node (lf 7674638247921714299016) (lf 31339772698647) (lf 14564270233) (lf 3227973)) (node (lf 3959644179) (lf 35738222026781) (lf 56631493189671) (lf 3391869)) (node (lf 1482925) (lf 118210990497927) (lf 112434528969722038816768052) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 15369683030) (lf 11208417415) (lf 11208417415)) (lf 4362477585) (lf 7852433491) (lf 3522845)) (node (lf 14161240211) (lf 31339772813337) (lf 120960977617050) (lf 3391835)) (node (lf 981886983818403978) (lf 106115557187741) (lf 59930565173291) (lf 100065222246416)) (node (lf 1384489) (lf 14564270217) (lf 66528306077753) (lf 1335398))) (node (node (node (lf 2885902347) (lf 1876074) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 12617996333166656897094) (lf 3359023)) (node (lf 3691175943) (lf 136901614297269) (lf 14832803997) (lf 3309929)) (node (lf 157231907782670) (lf 11806492703664571351088) (lf 130307430383788) (lf 10939990040)) (node (lf 1400875) (lf 6241787981) (lf 2072701) (lf 15369420854))) (node (node (node (lf 918820095555379338) (lf 138555109113976) (lf 918820095555379338) (lf 918820095555379338)) (lf 3557187605) (lf 66526426882073) (lf 3359035)) (node (lf 31337759301641) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3473779)) (node (lf 319523) (lf 630857) (lf 134706483716275) (lf 10940022812)) (node (lf 7315365933) (lf 1663175) (lf 25636634718) (lf 136351925076026)))) (node (node (node (node (lf 1105927) (lf 835651) (lf 1105927) (lf 1105927)) (lf 4362477613) (lf 133605361361107) (lf 3547567)) (node (lf 3422740499) (lf 1396146674501730326) (lf 1794139) (lf 3342663)) (node (lf 6107389979) (lf 68723570860061) (lf 1612345298024710182) (lf 3539325)) (node (lf 1368103) (lf 5436416071) (lf 136905641320661) (lf 12886237248))) (node (node (node (lf 13745036271623) (lf 136353804124246) (lf 13745036271623) (lf 13745036271623)) (lf 97318323159184) (lf 14564368595) (lf 3473695)) (node (lf 10182981059645553156114) (lf 31339772715033) (lf 68725718605853) (lf 3539291)) (node (lf 51129237069845) (lf 139100906021037) (lf 1630362445917470762) (lf 13087408144)) (node (lf 3825541129) (lf 58829979623499) (lf 13872528070710125068344) (lf 16241680498))) (node (node (node (lf 13624254603) (lf 16644874360) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 119311441748167) (lf 3506479)) (node (lf 100615582834835) (lf 136901614297257) (lf 139103053652125) (lf 3441003)) (node (lf 157236471185422) (lf 12953559225) (lf 8657936433) (lf 10201096216)) (node (lf 3959775243) (lf 14832738507) (lf 14020102025498824900668) (lf 136351656640566))) (node (node (lf 139279) (lf 4094074901) (lf 136903762043093) (lf 3522875)) (node (lf 10330573028832560988168) (lf 1414163272303001626) (lf 1876069) (lf 3309941)) (node (lf 1368227) (lf 1745091) (lf 134156727763122) (lf 10469531676)) (node (lf 15906218155) (lf 5436448785) (lf 1056889) (lf 117660629778496)))) (node (node (node (node (lf 4764852231) (lf 16241279043) (lf 4764852231) (lf 4764852231)) (lf 4362477585) (lf 133605092909203) (lf 3490065)) (node (lf 5570453523) (lf 100617327796375) (lf 12765570287955624935450) (lf 3342673)) (node (lf 102814874558603) (lf 68723839311917) (lf 7047274537) (lf 3441023)) (node (lf 3691307015) (lf 7047094345) (lf 139104933028053) (lf 14362001443))) (node (node (node (lf 756688309946753158) (lf 14630568026) (lf 756688309946753158) (lf 756688309946753158)) (lf 32439284441139) (lf 16443449557) (lf 3195173)) (node (lf 1677910035) (lf 66524816023605) (lf 14832853197) (lf 3514795)) (node (lf 12684861595) (lf 139101174472861) (lf 8389501035) (lf 15369109520)) (node (lf 11342766217) (lf 13758980235) (lf 136905641238713) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 16241279078) (lf 11476885643) (lf 11476885643)) (lf 133603213598867) (lf 118761685926086) (lf 3309875)) (node (lf 118209782145171) (lf 136902151184553) (lf 778327) (lf 3408241)) (node (lf 1286289) (lf 581699) (lf 1657395038596497456) (lf 10201374744)) (node (lf 102815948431499) (lf 15906513101) (lf 139104664527037) (lf 13087752250))) (node (node (lf 9731956871) (lf 16443154611) (lf 14564384921) (lf 3408193)) (node (lf 14564139161) (lf 103366643826858) (lf 958565) (lf 3408249)) (node (lf 368681) (lf 1745101) (lf 2007157) (lf 10469810204)) (node (lf 15906349229) (lf 14027432081) (lf 3187075) (lf 12885737536))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cca438c41b08bd 0x1442439c2230442 0xe0a43ac35f06ca 0xe1428848778752) (w 0x21ee1c2845e90f3 0x83a43ec8730abd 0x1c6c363487f80ee 0x18c638d86309103)) (q (w 0x1c0c32948838cfa 0x221e38d867c910b 0x202444c11702a5 0x29c180488b80b6) (w 0x223e30b8686911b 0x18e41aa86150d09 0x224638187008d0b 0x1c0c37048938d02))) (q (q (w 0x8bc1aa48958e02 0x16dc30b8706912f 0x120c1c148998c76 0x226e38d864e8907) (w 0x17ba44ec51b0b65 0x18e430a87238e46 0x17ba450c157113f 0x1bf4451c6190e32)) (q (w 0x229e38d86fc914b 0x1444454c8810df9 0x19ba455c51b113a 0x1af432248ad8e36) (w 0x22be1b881810d22 0x1b32458c8a50b6d 0x22d628b88b38c26 0x227245bc1bd0549)))) (q (q (q (w 0x221c32748b9914a 0x198245dc355110f 0x106c25548a7914e 0x22fe1ea8876917b) (w 0xe441c183bf0029 0x1c6c36e48c18716 0x17bc2af87191187 0x100c1c147198a36)) (q (w 0x185c31d48c587fe 0x187e35f861e8c77 0x1b72463c1a10419 0x96c17f48c99136) (w 0x233611083549197 0x233e32a86e50c6d 0x119245dc8bb0419 0x45c0aa40db81b6))) (q (q (w 0x14c11d820291a3 0x340ca805b00fa 0x21f628d887c91a7 0x5246ac1d9041d) (w 0x196a46bc17b04be 0x604127863d0e12 0x236615a82928cb7 0x16a246dc311069d)) (q (w 0xc4c2eb48dd8506 0x156a46fc5f10b1a 0x112291c21d0a46 0xea423248e1804e) (w 0x22542ad48e38742 0x14fc28d88e58b76 0x233c0aa48e78be2 0x23ae13d826091d3))))) (q (q (q (q (w 0x23b60f981f70bc9 0x842477c8ad0cf9 0x130440348f18ca6 0x195410848f38ff2) (w 0x55c31b88f58c26 0x22fe21b88be91ef 0x1ae4347c6fb0d1d 0x172a35cc4bb06e2)) (q (w 0x16542bb48f98922 0xd4c441815691f7 0x201c19787f091fb 0xcfc19c87da91ff) (w 0x1e8400a48ff91fe 0x186438649019016 0x241630886649207 0x241e38787110cfd))) (q (q (w 0x47608e81210029 0x19c2356c71b0d59 0x242e31989098e22 0x1e9640787a50029) (w 0x20a63df88290029 0x24363fa87970029 0x1e4e3ef87930029 0x243e25f84010705)) (q (w 0xe0a38fc71f0bdd 0x12c2488c4d1099a 0x120a489c4c9077a 0x184c32a447988f2) (w 0x245647a86828907 0x245e30c864f0421 0x4b248cc2ab052d 0x12aa096c12f0016)))) (q (q (q (w 0xff41c1412f80c2 0x20e248ec7fd1237 0x4c094491f89be 0x137c3fb4921801e) (w 0x1eae3d580149247 0x24961b4836b0955 0x19f4493c71b0cc1 0x14d2495c2971253)) (q (w 0x53a496c4f909fa 0x185433448999132 0x178a497c639052e 0x1a92498c5050a0e) (w 0x24ce31a86a58e06 0x1c6c350493588a6 0x24de48286348d43 0x1a1c2af86170dcd))) (q (q (w 0x24e6451867c8d0f 0x1e3c00a493b86a6 0x1b94390478f8f8e 0x84449ec5ef0caa) (w 0x196630b8658927f 0xad441b49418422 0xe0a4a1c7f70f92 0x1c4438749458992)) (q (w 0x185630a8638928f 0x65231cc4850b8d 0x7142e249498382 0x186433782f69297) (w 0x19724a6c3530cfa 0x181e32182510c0e 0x1e8641787a10329 0x253e28285070bc9)))))) (q (q (q (q (q (w 0x1efe42d87bf0329 0x18360c0860d0c8d 0x171a323c3c10961 0x254e24889518b2a) (w 0xcb41ad81f105fd 0x141c2cc894892ab 0x25260bb85c70b96 0xc024abc5070ae9)) (q (w 0x107423149598662 0x5dc0bd82a892b7 0xd9c1b5846692bb 0x2586484866292bf) (w 0x15d24b1c29905ee 0x8f418049658b2a 0x25a648a835292cf 0x1a8c4b5c7110d5d))) (q (q (w 0x25b649b814e8d47 0x20124b7c5950b85 0x1a9a4b8c5f70bf6 0x221433246a79166) (w 0x25ce23e85ca910b 0x20ba1c9c3670725 0x18dc0ab497589be 0x55a32ac6550c26)) (q (w 0x13744154977926a 0xf04255497989be 0x25f626f880a92f7 0x25fe42f840b107d) (w 0x2606188830f0f15 0x1e0a4c1c3211275 0x21a24c2c7e9061e 0x21124c3c7850642)))) (q (q (q (w 0x146c28a498989ba 0x263626f88369317 0x524c7c68502ad 0x15ca4aec95f12ba) (w 0x6aa4c8c5010a0e 0x94c17f41ab82ee 0x141c2e249938656 0x184c37149958a06)) (q (w 0x266638d86d2932f 0x76417c499b8dfa 0x63c172499d862e 0x23242ad499f8312) (w 0x1bb638186ec9193 0x1ba2369c8c30da5 0xe4401a471b8e36 0x1f2c0d0883e9187))) (q (q (w 0x268e38d86dc9343 0x26960e7823d05fd 0x1764374c9030dd1 0x9ec14083009207) (w 0x17544a386fe934f 0x19f41a849a98b6a 0x221644282129357 0xc0418381f303c5)) (q (w 0x26be38485fc935b 0x26c60c080010c7a 0x1baa4d9c1d303b6 0x1c6c37e49b58e22) (w 0x1bac38886c8936f 0x219c15a88008dd7 0x26ee1da85349373 0x24dec23d0541))))) (q (q (q (q (w 0x1b7a2fec5ff0bfa 0x16042b545ff928e 0xa5c45385ba8dbf 0x19c43888650914f) (w 0xacc15a8768937f 0x23be47782f89383 0x524e1c1d90fdd 0xbea4e2c029014e)) (q (w 0x68410949c7848e 0x185e30b86769393 0x1df233bc5810bb1 0x68428b49cb862e) (w 0x5f428084f4939b 0x273e456870c89eb 0x16ea4e8c2b506a9 0x184c34149d38a36))) (q (q (w 0x179a4eac3550dc6 0x25124ebc57f0612 0x27662558945898a 0xa524edc43f0b49) (w 0x25b615d80c312da 0x12ba4eec27f0bcd 0x258417a49df824a 0x278e37286d893c3)) (q (w 0xa142d249e58ce6 0xbda4f3c5e90bc6 0x279417c49e9848e 0x1b524f5c1d90a72) (w 0x15fc2f246d58e22 0xbe44f2853693db 0x27be21d842493cb 0xbd24f8c53d0bd1)))) (q (q (q (w 0x11042f449f38c2e 0xda41b584b293eb 0x243e25e890e93ef 0xc1c4d6c1791359) (w 0x27ee19885e693f3 0x176a4e9c5ed13a5 0xaec40249fd8a7e 0xe2c23a838293ff)) (q (w 0x1074500c46708c6 0x1fe41e083bd002a 0x1e5c3fe87f509ba 0x13741e087f89407) (w 0x248c50180df121a 0x28161c584649407 0xf9c2324a0788f6 0xe0c21b843909d2))) (q (q (w 0x1fe2504ca071402 0xe0c1de8a0b89ba 0x1194233843708f6 0x280c01789230066) (w 0x2472501c7fd0fea 0x280c3fa83f311c6 0x119423384370056 0x238e01789230066)) (q (w 0x1572506c41b0965 0x1c0c3654a0f8a7e 0x232646482108d97 0x247245bc8b70355) (w 0x12c2508c7f50802 0xe2c1c18a13897e 0x11ec1d94a158822 0x12fc0e081bf0706))))))) (q (q (q (q (q (q (w 0x104450a84b10356 0xfcc22b84e8942b 0x284450a84a500b2 0x1fd420e8411121a) (w 0xe2c1c14a158ffa 0x25ec02c84bf07e6 0x12fc1c14a178966 0x286e25e84aa9433)) (q (w 0x37c50084bf0955 0x285e50d8a17002a 0x374256811d02d5 0x10145088a01097a) (w 0x1fe450a8a1707fa 0x1fd450188e309ba 0x238e49187970ffa 0x6b2501c3170ee9))) (q (q (w 0x118250bc8e30f2e 0x11d450b802f0066 0x119a230c9231422 0xe0a50dc02f0066) (w 0xcc1f94a1d887a 0x118450b8a1f8056 0xbc019846488c3 0x248c3cb8475035a)) (q (w 0x285450541ad91c6 0x11844918a11143e 0x29c23141ad835a 0x28560198a1688c3) (w 0x12ba510c3a308c5 0x22fc2324a2387ae 0x248c3fe87f51436 0x285c0178a15035a)))) (q (q (q (w 0x144c297855a917f 0x1b1c3708a1b841a 0x1c0430c86110c9e 0x146c43989d30dfa) (w 0x1d54402808f0576 0x282423f847d07b6 0x6a440084690376 0x17b445f84650ffe)) (q (w 0x65c3cb87fd0fea 0x6b447187c31246 0x9c017802b142a 0xfa427441a9942e) (w 0x1fd45048922835b 0x119c3fb46c78ffa 0x1fe409884db015e 0x4c41de86c68263))) (q (q (w 0xe0a098c3ef00c2 0x1f0a363c47508f6 0x1c0615582bb054e 0x248c45fc39108cd) (w 0x1e5c3fa84a9023a 0x22fc486411d9416 0x18425481251246 0x47608e81311416)) (q (w 0x243423283af1185 0x104420e88c10706 0xf043cb87fd0fea 0x10f42574131877a) (w 0x119c23183a30706 0x6a43fe87f50262 0xe0a08ec3bd023a 0x4744914131891a))))) (q (q (q (q (w 0xb9a08ec3f11416 0x26dc2b543af8312 0xfca1f8c5810b6e 0x1f6a460c11d09ce) (w 0x48c10788c383b2 0x18640b588730c9e 0x274c48686fd00fe 0x12c4380880100b2)) (q (w 0x11a420e81a90ffe 0x230403988050eaa 0x474232847f08fa 0x282c491811d0956) (w 0x193e21c83828353 0x119436384bf1415 0x248c0d487fd0fea 0x172c14185a68353))) (q (q (w 0x281c49147018b86 0x1fd425e84bf0706 0x14da460c7f90ffa 0x1b642ad820d0a16) (w 0x183c30986dd0ca2 0x19bc33886730c32 0x17b418b853f05f2 0x115c491460f83b2)) (q (w 0x47446084e90956 0x286208ec7f90352 0x250438341a9897a 0x47626e811c8cdf) (w 0x8e611d81890471 0x28441fe84111401 0x1fd449184dd0ff2 0x23c208ec11d0ffa)))) (q (q (q (w 0x14640d085130d96 0x3e406e83b30f86 0x5403e816b10e6 0x1cc014880109da) (w 0x106c1f988030ffe 0xe2c22f80ab0946 0x130c08e87970802 0x12fc36384bd0706)) (q (w 0x200211dc7f50ffa 0x15aa460c7ff09da 0x17b412383171206 0x24741de83f291c7) (w 0x117c23d84750d8e 0x2714053890d0062 0x1e5e3cb87fd0fea 0x12ba1f3c3e708bd))) (q (q (w 0x1e5e11d811d0f2e 0x1e5c097823b095d 0x2844274412f8476 0x8ec09784590822) (w 0x249c36e411d823a 0x14642bf85c2825f 0x1c342ad85d50477 0x286a3cbc5ed0dba)) (q (w 0x184c36e86530d9a 0x199433386190c22 0xaec28d82970cc2 0xb8a308c1a10bda) (w 0x474505461384f6 0x171c0e4852c823b 0x88c30846198b86 0x47608e89228cc3)))))) (q (q (q (q (q (w 0x246a285c50b0ab5 0x19bc4e946658802 0x22dc154466f8342 0x1d643a780148d9b) (w 0x240e1f5845e8e9f 0xdc400089af0d15 0x2cc01c80370d17 0xde07a80f7016a)) (q (w 0x2d611f82451361 0x246e2f082850b51 0x27920c1c1830029 0x96c154491d83b2) (w 0x25064df89c69247 0xc0a4d7c25b060d 0x10fc2f149b7865a 0x271e21b84aa938b))) (q (q (w 0x13ca4f2c5270b85 0x106c23144f38a02 0x36e23c80da9413 0x12bc505c4410ae5) (w 0x13042f34a15882e 0x170c0e485c6942f 0x286651084668393 0x24a614a892906a9)) (q (w 0x60250dc0770e5d 0xf8c04746078c0e 0x288c25943e387ba 0x2b417e81289443) (w 0x137c06281529447 0x289e12d857c944b 0x22c2514c7110c65 0x25ac38e4a2b8b02)))) (q (q (q (w 0x28be48582f8945b 0x55a518c47d08c5 0xd42519c295126e 0x169251ac5f50642) (w 0x15b251bc27f0ae2 0x14d2178c53b05e2 0x28a43574a398a7e 0xdc4347869c8d5f)) (q (w 0x17ba34ec3fb0d1f 0x28a637287218e42 0x122624784890705 0x1aca098c4870261) (w 0x14ec24d86d90dca 0x1b6608481528d67 0x54a51dc25b0ae9 0xc24181489f913e))) (q (q (w 0x24de49b8294947b 0x28fe228893302ad 0x6aa49ac93502a5 0x59c0724a418376) (w 0x1c7638e85ee9487 0x1c3e3878a458e22 0x1752523c117113d 0x1a4c1b84a498e1e)) (q (w 0x292e1fa84e88d27 0x1c92354c6bf0d51 0x29362f782fb0c2e 0x293e44e88950ab1) (w 0x1c94335c6890cd5 0x202528c5ef052a 0xc42314a5382ca 0xc5c17b4a5588be))))) (q (q (q (q (w 0x2966234845e94af 0x296e0198031054d 0x1564371ca290dc5 0x297623e86189453) (w 0x13a252fc47d09d1 0xbc0d54a6188d2 0x299615182a514c7 0xa8c152818b14c5)) (q (w 0x299e069815294c7 0x29a61f083df09d1 0x1442452c8a50b75 0x2ac1524a6b8a36) (w 0x29be069829494db 0x19c22ffc5ff0ba9 0x291617c8671948a 0x14b2538c5950bc5))) (q (q (w 0x29d62e58a738382 0x16a2348c69106e1 0x29de2b9857d04fe 0x12ca35ac6bf0d69) (w 0x19c417b4a79824e 0x29ee26685e28ce3 0x28b62f78a2d0939 0xd5253ec9110bc5)) (q (w 0xbc1514a7f8566 0xb542e34a81854a 0x13d61b684f49507 0x13ca470c1bf11c1) (w 0x5ec13344f382fa 0x108e1b5842284cf 0x169a2d2c5070b49 0x5ec13245a78a0e)))) (q (q (q (w 0x109e1b5842684cb 0x78a0f0c17903c1 0xdac21241e382f2 0x10a61b58428884b) (w 0x982131c17b04c5 0x141c46e426182f6 0x16a628385a891bb 0xf0a0f2c17903c9)) (q (w 0x14142a743c386d2 0x14ae281852a8a9f 0x14b2294c5030a51 0x14142a5452d8a06) (w 0x1536282854c8a97 0x21ca475c17b11d5 0xdac4f74a85868e 0x276e28389da93df))) (q (q (w 0x246a51bc507146d 0x17dc44e491b8882 0x164627f8590913b 0x7721ddc3610775) (w 0x13ec29241dd82e2 0x164e27f85928a4b 0x9422c7c4ff0b1d 0x5cc127425182e6)) (q (w 0x9360b9824c849f 0xe220d2c16f0349 0x5d4278438986be 0x13be0ba84ee89e3) (w 0x148a444c4dd1111 0x17dc45545238bee 0x196e0b9865a9157 0x26ca500c95f1401)))))))) (q (q (q (q (q (q (q (w 0x17d44c149b382e2 0x182630480009307 0x2305c60b0001 0x180c00046018c02) (w 0x630280008c07 0x602050c6230141 0x18fc0c046058c7a 0x18f632081808c47)) (q (w 0x60231fc6430301 0x1a341b841818c8a 0x17be39285ee86e3 0x189a316c7110c59) (w 0x1c0c05046278e06 0x1876372861c8143 0x1882314c6bf0c51 0x1a2431546218d12))) (q (q (w 0x18be344862e8c57 0x1922320c7090d81 0x1c2432546438e12 0x180638586008c8b) (w 0xdc2311c70b0c45 0x1bec30143718e16 0x18f637d863c8c07 0x18fa000c6db0001)) (q (w 0x1af4312463f8db6 0x182635e86088c4b 0x182a324c6bd0d21 0x5dc00a460b8cf6) (w 0x61e0c3801482ef 0x520bec17d0029 0x5e400a416d82da 0x5ee0bd801482f3)))) (q (q (q (w 0x520c2c1850029 0x1ea400a464b8f36 0x1a263d780148cf7 0x52346c7b70029) (w 0x1eec00a46918ede 0x1afe3d980148d7b 0x65200ac72d0029 0x340ca4007800e)) (q (w 0x460088194801b 0x13c20cac79d0329 0xd9427744f186ca 0x13c627c84f089df) (w 0x1eaa277c4f909dd 0xdb427946c1902a 0x1b6e21d8a3689e7 0x5f2372c5071235))) (q (q (w 0x1e640b6417d86da 0xd761ae864a82db 0x652325c8130cf5 0x20643444195902a) (w 0x1a26410868c8cf7 0x1af2346c7790d21 0x207435f4691904a 0x5639b80148d7b)) (q (w 0x299a35fc5f511b5 0x17dc43e46fb89be 0x11b423586488e07 0x1c2e0868a568e13) (w 0x175c388c3490b69 0x265c4a386fd0ab6 0x1c96390871d1146 0x5ea396c0270355))))) (q (q (q (q (w 0xfca39bc00d000e 0xc3c1a8476f876a 0x108c05885748f37 0xe761ce88ae8f3b) (w 0x78a3d4c53f0ba9 0x2ac36647ab80be 0x17c09547af800a 0x2bc4fc47b38602)) (q (w 0xe141f947b78016 0x1b8e371855c8f77 0x289240ac6090cbd 0x236e391887d8c2a) (w 0x1bea48dc10905ed 0x10e45054a378216 0x15d421d857c9417 0x179c0ff854e94af))) (q (q (w 0x183253dca7b14cf 0x24e41aa4a87863e 0x2a2e05584229513 0x224e1aa88930b75) (w 0x22ba546c4070aed 0x42c5124a8f83aa 0x2a4e19885e89523 0x17a2371c53f0dc5)) (q (w 0x6ec1514a9587b2 0x2a660818a24952f 0x11440818407095d 0x96c4d689ae9537) (w 0x106c1ea84aa935b 0xd4254ec4bf14be 0x159424e4a9f9272 0x179a385c5d90e16)))) (q (q (q (w 0xc2449d4aa18876 0x11bc0628a3e9547 0x22744cd8a38954b 0x22824cdc58109da) (w 0x299c2f14aa7818a 0x12c2554c59f14cf 0x2ab61da8aab8206 0x2abe20383b50955)) (q (w 0x1c2a558c3111275 0xd52385c4b7021a 0x12dc24e46878d0e 0x2c43d74ab38216) (w 0x2ad614285a48f5f 0x119a358c6ed0d61 0x2ad42f44ab7805a 0x10f44e24ab58bc6))) (q (q (w 0x251c2ea49c5956a 0x117c05584269573 0x104c2b94abb88ca 0x3742324abd8b36) (w 0x16762ce8574957f 0x14d2560c28d0499 0x1b421e4c3d30792 0x16043d446d18c1a)) (q (w 0xc1c19b81e29587 0x2b1e1988302958b 0x298e2d488dd14c5 0xc1c181827d04c9) (w 0x2b2e1c783829593 0x1092566c67d06a9 0x1eda567c4b1015e 0x7c43d547b78162)))))) (q (q (q (q (q (w 0x96c1514ad18602 0x22c44eb835095a7 0x275e16a835a9163 0xaa4153827b04cd) (w 0x2b5e155835495ab 0x11de24084770705 0x122e249848b0705 0x21da249c4410e01)) (q (w 0x171a21ec43d07ba 0x2b3c25548778b4e 0x2b6617085ca959f 0x3c604580f102ad) (w 0xd4a56dc31106a1 0xb3c2e24add8622 0xccc2f34adf8b42 0x2b41324ae18b42))) (q (q (w 0x1c02571c2ff0606 0x1a6a572c37b0756 0x1bb42b34ae78c16 0x9641544ae98e3e) (w 0x2bb616785c695d7 0x172a577c2850b4d 0xf5c52f4af185ae 0x62c2d343d587aa)) (q (w 0x16645764af38a5a 0x2bd6210857c95db 0x54a57bc1ff0bcd 0xf642554af98186) (w 0xf741c14afb87c2 0x2bf612d830087bb 0x95e2cc82570aed 0x15ca57fc31b06a1)))) (q (q (q (w 0xcb41ad479d8f3a 0x2c0e12d8a649603 0x2b3a385c3170e15 0x167c30c4b05877a) (w 0x2aa41c14b0786f6 0x2c261bf8b049553 0x2c2e1bd838b1575 0x18321b8c3710d29)) (q (w 0x16d2586c2270456 0xcc417f4b0f8516 0x2c4e06981569623 0x163a58ac26b0cb5) (w 0x287258bc6490dee 0x37c2314b1987ae 0x165c2b94b1b883e 0x15e258fc413163b))) (q (q (w 0x9f41304b218536 0x193e1eb864e9647 0x15b2126c65d0499 0x10dc213465d847a) (w 0x2c9e35486f0964b 0x1142594c37f0a9d 0x102c2274b2b8816 0x2cbe28d855e965b)) (q (w 0x2cc61c5841f08bd 0x28fe062840b147d 0x117a582c4bf1609 0xfca599c41b0716) (w 0x8f41514b3580e6 0x2ce62d085c6966f 0xa5a59dc0c31465 0xd642e54b3d8cd6))))) (q (q (q (q (w 0x2d060588424967f 0x12ba5a1c3fd0261 0x7ec2f24b458252 0x2d2621f85a6968f) (w 0x2ac0bb4b4b8b8a 0xe442324b4d805e 0x181432281dc969f 0x2d4e23f846496a3)) (q (w 0x1f5a5aac30f1275 0xc5c2ed4b57858e 0x2bfe15f8afe96b3 0x2d6e10b821b0c09) (w 0x2d7618888ef15b9 0x133e26984cf0705 0x86c0c04b5f89d2 0x9f41834b61842e))) (q (q (w 0x343c74b638606 0x2d9600387cf0022 0x2d9e21f84370ae5 0x12aa5b4c4370845) (w 0x25da5b5c4b1015e 0x10dc5454977818a 0x2d963e78b649517 0x224e110851b1125)) (q (w 0x22a62dd88a90a29 0x2db60fc81fb0bd1 0x2dbe03f807d0f1d 0x1f1c3c788d715e9) (w 0xc0c05682fe8f1f 0x42c26e815496e3 0x247618b891c96e7 0xc5c4ce89cf13f9)))) (q (q (q (w 0xe4403f83f2939f 0x2dde4a284ae96eb 0x170a5bcc1970421 0x2bcc30c44938926) (w 0x268c2ac4af38e02 0x2dee2bf85c89347 0x9925bcc65916f1 0x18f434c4b7d84fe)) (q (w 0x117c5a684648c7b 0x1bae3758568969b 0x156c28982050a6d 0x17b44cb88b313c6) (w 0xd4a5c0c71516ff 0xacc49448ef91de 0x2e0e49583549253 0xf725c2c0a902f5))) (q (q (w 0xf7625984b10872 0x15f42b9827f04c1 0x2e2620d857c970f 0x106c2b9827f0af9) (w 0x2e360f589b09717 0x106c5c582610af9 0x24a62f68928971f 0xbe25c1c2b31705)) (q (w 0x10dc23249bf937e 0x83a5c8c391117e 0x99c15249419282 0x2b540d5818b037a) (w 0x68c0cd89b09727 0x2e5e2768566972b 0x215a5ccc2230e61 0x19143024b9b932a))))))) (q (q (q (q (q (q (w 0xd7c1b88388973b 0x2e7e4da856a86e3 0xa4a5d0c6590419 0x88453f4ba3848e) (w 0x221e443820c94ff 0x2e961b284f91361 0x1192573cae70775 0xb8a5d3c3ad074a)) (q (w 0x171c0e4828106ae 0x2eae2f08aee9753 0x2eb65c9802b15a9 0xc025d7c5950ae5) (w 0x6844184ac5958a 0x109421c84b09763 0x12d42584bb394f2 0x2ede0fd854e976b))) (q (q (w 0x2cda5dcc35b0bca 0x185c10682f5032e 0x10e42124b378cb2 0x2ef6163875a9777) (w 0xdec2628aa116ed 0xc4c17a4bbf93ee 0x249c14b4313847e 0x2f0e2a485e89783)) (q (w 0x325e2c3a50725 0x14fc2eb4bc78406 0x2f2e1d183929793 0x19603280671361) (w 0x84a033c4ed0ad1 0x24f410946558caa 0x24fe0d0893e979b 0x17ba53fc5fb14fd)))) (q (q (q (w 0x2f3e18889f393e6 0x214c00680070d11 0x34003879297a3 0x109a5e9c0110fce) (w 0x16925eac4a50872 0x2f5e2f485e50882 0x1c00680111219 0x295c46e4bd98ffa)) (q (w 0xa0417f48dd8aea 0x2f7619b8ae297b7 0x16925efc4390845 0x27d647681f713ea) (w 0x178a5f0c8ed03c5 0x9ec5ed4af795ee 0x183436284f097b7 0x2f8e0e482e28d8b))) (q (q (w 0xc0220ac4150705 0x21925f2c9a704ca 0x16043a24be78b02 0x16044214be98e92) (w 0x2fb62ca85e497d7 0x153a5f7c4ed0fa1 0x15fc5464bf187c2 0xde41bd84d8951b)) (q (w 0x17945f885e697e7 0x118c52a80e297e3 0x171c1d68a7297eb 0xdec53a4bf78b8a) (w 0x10fe5fb85a7087e 0x6cc13983cf0739 0x175c2ea855903da 0x156a1cec5f30ab6))))) (q (q (q (q (w 0x2fe61108a758a36 0x2b0227ac56f09e9 0xd6a2b7c26b012e 0x24442f44ac18662) (w 0x2ff6030812897f7 0x12ba5ffc2df1581 0x14fc5144c018246 0x11dc5b44a298be6)) (q (w 0x30160ec85369807 0x1c82603c2d51601 0x1d4a45ac4ed116a 0x1d42604c7ef08de) (w 0x172a605c7d708de 0x2c41334c0d85aa 0x15ca607c27f0ae2 0x23cc2744c1189e6))) (q (q (w 0x305613f82a29827 0x2a0c2318c0f0549 0x25744804c1785aa 0x306e279857c9833) (w 0xa9c15180a904cd 0x2cac593856c983b 0xe942e54b278816 0x15c0384c1f88be)) (q (w 0x3086084877080e3 0x2eaa545c4591515 0x2bc5ea4bab8882 0x29ce2818a7297ab) (w 0x193a58cc3691631 0x17d456e464f86d6 0x283e2f98a0e95bb 0x19da39bc0110e6d)))) (q (q (q (w 0x17cc4fe46778be2 0x2cae26d8b2a93fb 0x2342559c4dd1565 0x17c457f48d189ba) (w 0x2c4e26f8b1295ff 0x300a5d2c1751749 0x17dc5fc4c0386d6 0x307e2408c1e97f3)) (q (w 0x29da06dc00901b5 0xe045834a779322 0x2c5e27f8b16960f 0xf724e7c5f3139d) (w 0xe045df43dd93ee 0x2fde4ca8bf6977f 0x28aa45cc5f71171 0x137c5524a2b8be2))) (q (q (w 0x28fe26e8a3e954b 0x25da5cac16f1729 0x137c46d497789be 0x1c962f8872491b7) (w 0x39e073800501d1 0x2cb2074c1950e6d 0x1204585473789b6 0x2b0e2fb8ac28903)) (q (w 0x2ac2596c5f516b9 0x17d45e74ab18bea 0x224e2fd889296bb 0x2c025e7c1f70a9d) (w 0x129c1e14c23933e 0x1f9c5e94c2580c2 0x295c2d4857497a7 0x2ade0148ab6984f)))))) (q (q (q (q (q (w 0x30a600180050251 0x40c46d838b0fc1 0x1fc2615c1650ea6 0x30ac2fa84e90982) (w 0x5a43ed815f025a 0x144a1d0c3a30742 0x15044574c2b89da 0x30b64cf835a915f)) (q (w 0x2a0a617c2cd06b5 0x140d54a838262 0xa41534c3184ce 0x201c29f85369867) (w 0x188c33682ca986b 0x218c28d886e8597 0x19b636885248c47 0x21aa2ffc5ff0ab5))) (q (q (w 0x219a368c85f0a36 0x179a61bc85d0a36 0x443484c398682 0x30ee42b8007001a) (w 0x30f641a85811071 0x118a2bcc57f0af1 0x1641814c3f8876 0x1eae3d583009883)) (q (w 0x264e195818f1326 0xa92621c4c11525 0x96c46e4c4581ba 0x31262058566988f) (w 0x2c0e58181bb15a5 0x215c429858110b5 0x20a42c08bd09897 0x1c00680110d22)))) (q (q (q (w 0x1bc1014c4d9896 0x34008817c989f 0x3a2628c501000e 0x10ec2d34c5384a6) (w 0x13b4374856c98ab 0x12dc4224c5793fa 0x18fc33c4c598f12 0xef409884e898b7)) (q (w 0x317e2c087d698bb 0x1840954c618faa 0x2caa631cb710606 0x11045794c65818a) (w 0x31a628d85b498cf 0x15ca635c0af0af9 0x106c52a4c6d8836 0x41c082860a98df))) (q (q (w 0x31ce2bf8c6c98e3 0xc1c62983350605 0x8c41198c5298eb 0x31de05383068467) (w 0x96c569802f0549 0x69c62982a498f3 0x2f542f34c7b805e 0xe8c50e4c7d8db6)) (q (w 0xe8e231846712be 0x169250ec30905fd 0x2ca65f88bd71652 0x129c6314c7f8506) (w 0x30ce0158c32894f 0xeae1d583a90b95 0x392631c38d07e5 0x169a640c47d0922))))) (q (q (q (q (w 0x144a2d3c25b04a6 0x7ec5eb46eb8dd6 0xed42594c839652 0x1ba63748676990b) (w 0x1c3e2f8870f0ced 0x1c3424e8a8d0bb1 0x2a3639188a30d6a 0xa9a5a5cb4b1819)) (q (w 0x2d242e54c8781c2 0x2e042eb4c898b8a 0x14fc2f985810a36 0x11bc06388a69917) (w 0x91c14a48a78576 0x323e1998300991b 0x2e02648c4df0eb5 0x14fc2768ac30a36))) (q (q (w 0x1c6c2bf8b969703 0x2e043b487971506 0x1f4393816b0446 0xfcc014874f01c6) (w 0x101c05584a30a7e 0x1d9c3b28a0708be 0x3244363838b10e2 0x12fc26083830ed6)) (q (w 0x1d643b084c3097a 0x1d72438c763096a 0x13944388b8189ba 0x324e48a834e90e3) (w 0x1d8400680110e9d 0x1af264ac761000e 0x213c008800d000e 0x440038178992f)))) (q (q (q (w 0x326e084877c9933 0x1e1264ec15511a2 0xbd417b81d90212 0x16542e24c9f9212) (w 0x326e08b8c9a9943 0x313a651c3310bc9 0x30c3ad41e583ca 0x7643e94c4f81a6)) (q (w 0x42c3b94ca58f82 0x1d4c06287e0994f 0x1d4406287c89953 0x30c3b14cab989e) (w 0x233c4684cad8342 0x3400a4caf841e 0x44003867a9963 0x1d92659c84b001a))) (q (q (w 0x445e84cb582ce 0x1dc0d088f697a3 0x1d4c39887e90186 0x32e603b8742996f) (w 0x1dc6574cbb83b2 0x2e865d085ee995f 0x32f63eb81a110c1 0x12ba657c1d9195d)) (q (w 0x32fe20d8a210746 0xa5a660c5f30e41 0x12c5c64cc381a6 0x2fe2662c211041a) (w 0xd3a4eac22113aa 0xb1c4494887910e 0x33261108352998f 0xa62665c2b306a1))))))))) (q (q (q (q (q (q (q (q (w 0xb541514ccd848a 0x334603c8608999f 0x263e10f8077131d 0x140e28385030b85) (w 0x334e02d8053178d 0x301211ac1c30469 0xad45444cd58a7e 0xdac1bb8a769513)) (q (w 0x77c4654cd786da 0x96c2bb4cd9865a 0x3376054846299b7 0x5521d7c18f075d) (w 0x338608b8cdf80ee 0x1d6a543c31b150d 0x5943ad4ce382b6 0x84402581dc99cb))) (q (q (w 0x158460e4ce7841a 0x83c00e81a499d3 0x57c39c41a5841a 0x181432181a499d7) (w 0x190e4f18536834b 0x266417c8aad0a75 0x44c2fe4aad915a 0x33be24885c699db)) (q (w 0x424678c15b0ef5 0x33d6084877a99e7 0x33de29f86431981 0x526646814905ed) (w 0x52267cc22f0e71 0x26ac1238927115a 0x295c2114149953e 0x14c424f4cfb8afa)))) (q (q (q (w 0x5843bd45318bb6 0x33fe0b38caa99fb 0x42467e4d01852e 0x33f618b8cfc9a07) (w 0x171a582c37f1609 0x17f2682c59905b6 0x19942744d07819e 0x10be21785929a13)) (q (w 0x19f41a9816519f1 0x91c08482f7115a 0x1fdc18787c9106a 0x277613e89dc99f3) (w 0x250a685c4c112f1 0x179a4a9c2ab12a6 0x91c3384d0d8b2a 0xaec0b3875a9a1f))) (q (q (w 0x344e2fb8c689a23 0x2ac268ac33d0f41 0x7644194d178442 0x226c5d8820d1a33) (w 0x1f841108add0cfa 0x346e3fb88390f92 0xa624f0c9e10525 0x33b268ec213028e)) (q (w 0x6643028ced821e 0xc4c68e8315033e 0x19ac32c8a4d05ea 0x1ce268ec5ef0c2e) (w 0x27244184d1f82d2 0x348617c86730906 0x3484691c0771a3d 0x1f8468d8d030f92))))) (q (q (q (q (w 0x346c41c87e119fa 0x341e0648d0699fb 0x33f63f08d1919f9 0x75c0cf81990169) (w 0x7644f94d1b83a2 0x15a4217856c93e7 0x190437c84ef085f 0x1e72277c6050c1a)) (q (w 0xcec68a4d2189e6 0x349627989649a2b 0xdec1bf8a0b1551 0x34a64a285e69a4f) (w 0x982668c07b19a1 0x33443614d2b8162 0xe7c29246c389e2 0x7b40f7855d0ab6))) (q (q (w 0x1e7c4048cd08a4b 0x272444d89aa9a5b 0x7644438b611a5a 0x20b411f82451066) (w 0x221e0d085f90f3e 0x6844438d1913c1 0x26ae10f8cea910f 0x6842fc82eb1176)) (q (w 0x221e443830f0ef6 0x76417d814b1391 0x120c48485ef1066 0x236433386630cd6) (w 0x20c42fc81a1110e 0x1f2441b87f71286 0x340c17c46638fc2 0xa5a443c6511212)))) (q (q (q (w 0x242433582f9028e 0x340245dc71d0bde 0x258414b49438cd6 0x22ec0a5814d05f2) (w 0x221e0ec88870426 0x22ee39c8077029d 0x19d44b0c61502d2 0x221c1488d0305f2)) (q (w 0x17dc3e4883303b2 0x221e4a187c88523 0x166c2db866514c1 0x25e46858a170afe) (w 0x1c1c2f7880b105e 0xc245d88835110e 0x17dc3e482470522 0x1f243f08d11106e))) (q (q (w 0xa46331883719fa 0x1d6c39c807712d9 0x1f24681816702d2 0x1f843318291106e) (w 0x87c03b8c928523 0x32ac4958cca8cc7 0x198c39c81650eb6 0x13543bd46638f92)) (q (w 0x221e184830f1a1a 0x221c3e48bb10cc5 0x254c3ad46638bf6 0x198c3fb87c90566) (w 0x26ac49446638fee 0x56c3ad8cab14a2 0x91c0a4830f0ef6 0xc3c67841498f92)))))) (q (q (q (q (q (w 0x5262fd81489253 0x24ae0ad8cf90ef5 0x83466881d10301 0x54c0aa828f0192) (w 0x19cc33a84830c2a 0x17b41a5834d13d2 0xacc3ad8cf31256 0x20d40a482b1055a)) (q (w 0x1e7c41688090cc6 0xa4467e87c90fc2 0x133469041498fee 0xb7c68a8d0d142e) (w 0x1084130434b8b2a 0x13cc4b2879d0ae6 0x121c2688d0d0676 0x16541a589510262))) (q (q (w 0xa4467e880b105e 0x258433442618292 0x1f240b38cab191a 0x32ac45d434b9a06) (w 0x19d40b381690c2a 0xd3668187c913d2 0x74414c81a109dd 0x25044da890503b2)) (q (w 0x88c0a786330c6a 0xadc68f824700ee 0x9cc0b3875b1956 0x1e7c416834b069a) (w 0x340c3e485ab0b9e 0xa440a48261106a 0x83a0a4ccfd0fc2 0x76417a4261919e)))) (q (q (q (w 0xbd404d8b148523 0x13b467b434b85f2 0x2fdc13f843e869b 0xa0c14085e48cc7) (w 0x233e276856c9177 0x168429683ad0b8d 0x9f45f8492b95be 0x23324a0c18f0b42)) (q (w 0x9542ce49399272 0x254e03b87389287 0x24ea4b0ccf50fc1 0x1be421749ab8442) (w 0x1345ca860d0496 0x14ec46a820d0362 0x1b544da848306aa 0x228c38e87210cfa))) (q (q (w 0x20b4404883509da 0x1e724e4c1d90f3e 0x16546938d0d0996 0xc3c185877b1392) (w 0x20c4279893b061a 0x16ac2e7880b105e 0x2fc24e4c8330442 0x1b5429d49e18b42)) (q (w 0xa8a56fc4ed0e3a 0x13a258ac27d0502 0xe40454bb18912 0x22e11d85d68073) (w 0x8ee1638ce30ef5 0x29d257ac25d15e9 0x1c462fc851b0e22 0x223c3ad892906a5))))) (q (q (q (q (w 0x2fe44ea86e7058e 0x4c468449298442 0x178c646cb050b3e 0x1304405882f14e2) (w 0x332e5838d089927 0x1f843fb8d171071 0x23540a58b2c99c7 0x19f444d883303b2)) (q (w 0x20e4671822115ba 0x17a20a5c7f70fc2 0xc243bd853d09aa 0x20c4494893b16aa) (w 0x2722596c8370bf2 0x1f824e4c5fb1546 0x8843fb814b165a 0x27243f04aa38fee))) (q (q (w 0x884551814b0fee 0x66c1a549c98fee 0x224410684ed0b6a 0x1a0444d88ad155a) (w 0xc242bf83530cfa 0x14f42a185e90bc6 0x20b4418851b1252 0x7642f681490512)) (q (w 0x272441989790982 0x5263f087f70296 0x2ab44cb850b0419 0xd4c33e86831136) (w 0x323450b450b83b2 0x14f42858309110e 0x20bc64988311066 0x52441b84c11016)))) (q (q (q (w 0x52c3fb87e112f2 0x1fdc11089c90bda 0x7644df88d48293 0x1e1c2c0878a8297) (w 0x221e15a87708a17 0xd12128c81504a1 0x2056180830703e6 0x9460b9809b04a1)) (q (w 0xac4494c22906a9 0x34c49b86fa937f 0xca662d8328926f 0x172a47ec07711f9) (w 0x1dc45049c98a4e 0x23f610f88fc9547 0x10a556c0770e51 0x7c44db40438762))) (q (q (w 0x102c55943b19602 0x102c5cf8632965b 0x2eac2e34c5b96e6 0x228c33e8896991b) (w 0x27045ab8750912f 0x27044ff875496af 0x6540068c989383 0x324e2ca879c93ff)) (q (w 0x84264ccc710d25 0x78c5b84ce380ee 0xbfa675c2650016 0x214c5e847ab8f56) (w 0x1d1c15a872e97a3 0x33d60bb82a299e7 0x83a67cc0590255 0x2de415348e991d2))))))) (q (q (q (q (q (q (w 0x33f615585ca96f3 0x22842f780bd16f1 0x340e11e86709a03 0xa9a688c0771a01) (w 0x83a68ac1970556 0x34541aa4d1985de 0x34c3e54d158422 0x14095482b9056)) (q (w 0x314c6474d218006 0x446584c8f801a 0x140994cb1800e 0xc2410141338006) (w 0x34b608b87c09a4f 0x32ba697c59f0b8d 0x5ec67a4d31843e 0x34ce4e1886699eb))) (q (q (w 0x2a2258bc39f162d 0xa6269ac5f90442 0x17ec4d54885910a 0x169e2d385c69357) (w 0xb7616e85990b8d 0x30ea443c8870f11 0x1a325b2cb65056a 0x34de00680070022)) (q (w 0x1cb269cc4cb0bd1 0x2c4475472d837e 0x1822475c5730aea 0x1dd208cc1190236) (w 0x2bc180411b91fe 0xbfc11e829891ff 0x1026204868a9a77 0xee608a83b90941)))) (q (q (q (w 0x30aa345c1f113fd 0xcc45944d3d8342 0x126624c856c9a7f 0x33863f58ce10e85) (w 0x350642e8c6910cd 0x350e3f48c690fdd 0x35160c7833b17e1 0x351e0c5818f046d)) (q (w 0x88c39881090e51 0x338667088409a93 0x1ce26a5c0bd0db1 0x18840784d4d9546) (w 0x27fc58840f18c76 0x1cfe39f8cb08c43 0x1c9a658c0770e61 0x5546a7ca2500ee))) (q (q (w 0x337e66f87389aa3 0x2d2a076c0ed0279 0x62c0dd81c515a6 0x2c5460e4d5385a2) (w 0x355e5cd80e89aab 0x1c7c44f86a51535 0x356607489649537 0x26b26adc3ad0a59)) (q (w 0xa94072800b014e 0x28fa6aec25b18f2 0x28fe423874900ee 0x2d126afc0291245) (w 0x2efc5a04b4592f6 0x48c2658c010602 0x2efe5b38a769683 0x35863f88117108d))))) (q (q (q (q (w 0x1dc39d81170e61 0x311a6b1c15702a6 0x96c15282d509e6 0x219c4e1834c9acb) (w 0xa9433182a6869b 0x22743c149c3932a 0x7644344d678a16 0xd344304d698fe2)) (q (w 0x118a1a6c86f10d6 0x94c4c94d6b8f5e 0xdec1d688769327 0x29941298b4b0a5a) (w 0x13b4433487785aa 0x3a400386cc9adb 0x5042528d209adf 0x2d1e5a38bf09ae3))) (q (q (w 0x16544a88a8b0ae5 0x35d628d88a49ae7 0xa8c53281bb06b5 0x35e613f82669aef) (w 0x30fe4ed8c3f0b49 0x35c65498d7102f1 0x289c0fb836b0f5e 0xc0402f84f303c6)) (q (w 0x179a6bdc25b1196 0x314a61fcc3f0746 0x2b0415282a70376 0x35c26bec331129e) (w 0x289c18081f7015e 0xcc412d8cd91196 0x1dc111814a99b3 0x35fe0fd82369ae3)))) (q (q (q (w 0x1f8a6c0c96119bd 0x275a6c1c7730216 0x3072142cd47050a 0x6aa6c2c995087e) (w 0x30c460e4d878066 0x14fc53a4c3194ca 0x2f9a6c4c7490e86 0x16045e44be78a7e)) (q (w 0x362e431885f10ba 0x1df26c6ccd10cbd 0x29226c7c6d91112 0x1e0469b4d918a7e) (w 0x33662798cd89a6f 0x364e1b483c119e9 0x36565a582850b89 0xee2612c3d71849))) (q (q (w 0x2a444643b989ba 0x365e2fd88cc911b 0x29ea53ac5f714e9 0xdf45724a7b899a) (w 0x19b627d866c95cb 0x275268dc1731a35 0x5fc29249d58bf6 0x2d60b980b482ff)) (q (w 0x2d02292c2d51695 0x129c1814b418672 0x10fe4ca843e894f 0x198a5a5c4ed1915) (w 0x166c53d4663932a 0x2b961d48ae494f7 0x2a2226dc4db164d 0x17cc3714a898bf2)))))) (q (q (q (q (q (w 0x156c29f87428dc7 0x322e0fb89fe964f 0x19ea310c0e90c41 0x65c1504d9989da) (w 0xcec6a38c2e8543 0x20cc11188d48677 0x36760f881e29b37 0x160403b8aa70ed5)) (q (w 0x4e45614d9f97d2 0x359c42e8d8b1aa2 0x1dc5534d678c46 0x3686394874b154f) (w 0x14fc56181390bad 0x1d0c55387648273 0x16cc45c8d669b47 0x1bf4386863b1b3e))) (q (q (w 0x1d9a6b3c8a30bde 0x359e6b38745154e 0xb0416480650111 0x186c07780c1017e) (w 0x88c4518d4d1456 0x1dec41a873900ee 0x20e43cf882d1012 0x20da032cd670eb6)) (q (w 0x2263a38769154e 0xc1c604406580ca 0x73c0818109047a 0x112c1078d510ad6) (w 0x2284241863b0dda 0x88c39085ef0e3e 0x1dac393858100ee 0x3be237874b0ece)))) (q (q (q (w 0x3041fb8c9919bd 0x17bc6a680f10c76 0x11c423980770446 0x20b4404877b0e72) (w 0x194077875b0f3e 0x5840b481670112 0x96c372830080cb 0x1cec3988cdb1536)) (q (w 0x55c2288077080e 0x22639186a90c2a 0x96c18083570549 0x1c9a077c0bd1952) (w 0x1dc078c74708de 0x42407781570112 0x18546a881030216 0x5a40b387231b42))) (q (q (w 0x3602044c06502c2 0x228430a80bd1aca 0x22439c80770e46 0x1960b4816100ca) (w 0x34fa044c4c10f39 0xcc45eb8ac703ee 0xb061f484aa81df 0x276c4f7844b89d2)) (q (w 0xcc42608125142e 0x337a30dc99301de 0x40c39186151aa2 0x5a44c980ef1537) (w 0x1cc2553c06502ce 0x2a8e0848ca91546 0x18546c08d511b42 0x59c5538c098e46))))) (q (q (q (q (w 0x3542553c16102d2 0x1c8c6d086151546 0x4ac0098cd89547 0x78c0fb8a930982) (w 0x96c465830100be 0x9745fe4c998662 0x2ff62be84af0956 0x5a40b38c991811)) (q (w 0x1960328aa702c2 0x4c4553c4b51495 0x368c58289fd1452 0x1dc08587490e76) (w 0x1c34450889f1b42 0x2f407280091146 0x333c153830904b2 0x14646a981c113ae))) (q (q (w 0xb544ca8d9510ee 0x1940b3816902c2 0x2a0c1428d8499b3 0x58466c8aa2850b) (w 0x270a541c16702d2 0x1ce403b88a1017a 0x5a403282d51506 0x35f400180e49387)) (q (w 0xc041d881e304b2 0x5a454d8331158e 0x19416a89c302ce 0x5a40b381611812) (w 0x2a0e16a8d5c9387 0x2a0c0b481611811 0x19603281671386 0x1d0a4e1c36b0ae5)))) (q (q (q (w 0x2a6e0ec8a838446 0x1dca551c48311a9 0x188a604c7e3096e 0x2dca66cc8a51456) (w 0x211c3c58cdf80ee 0x337c3c34d3f8e92 0x333a6a6c7451086 0x1c006801102ee)) (q (w 0xcac6a981951aae 0x7e416a89950b56 0x62c0e285248023 0x237c27c86c482ef) (w 0x65629f8cd50a46 0x237c04d84f90cb5 0x27cc0ec82f919aa 0x43441f46c58a7e))) (q (q (w 0x22449848df8f06 0x2272044c5070702 0x5ea44aca75112a 0x41264d5184b2) (w 0x229466c86d08003 0x22960848a24849b 0x336643183171b15 0x142a1cec39d0b69)) (q (w 0x2fac2ed85d7096e 0x2a9c4fe4beb8bae 0xfe43244aa79452 0x14fc65c8d0087f3) (w 0x32e645186dd0ab6 0x1d02680cd110e8d 0x34446c44d539a22 0x228c36e8d011aa6)))))))) (q (q (q (q (q (q (q (w 0x8541ac8d5d82d2 0x2fa45e487429acf 0x35740b482230e92 0x1d1a5e4c8a30e1a) (w 0xc245e481690446 0x5525e4cd5d06b6 0x1d043c180770272 0x1b4428d85ad10ba)) (q (w 0x156c5f385b48273 0x1c3437e86dd0272 0x4e639186151146 0x3576289802306e1) (w 0x11c42af83f714d6 0x188c3a484ed08e6 0x216443488630ed6 0x228c36e813910da))) (q (q (w 0x31a209cc71f0d96 0x4e4111874117d2 0x5a4451824d0dfa 0x4e6155844702c2) (w 0x68c638869b0775 0x2dcc51c83f703b6 0x1b8c107821102aa 0x1dc36a84830c2a)) (q (w 0x1c7439087230446 0x5a427687890e8e 0x21bc430886702c2 0x4e443587b91046) (w 0x4e66b380651792 0x96c2798993184d 0x2dce11187408347 0x2faa09cc1a30271)))) (q (q (q (w 0x2ed629f89fd176a 0x96c5e4cd671791 0x19409c82d3188a 0x30740dd8c308273) (w 0x1fa466c878297d7 0x1a5e34b838899b3 0x142a6b3c4970775 0x1fb40b08aa7062e)) (q (w 0x11a4386858110ca 0x228c37e85b5049a 0x142c6a584649b03 0x13b45358161070a) (w 0x360443688690fe2 0x18ec032851b0b6a 0x1b2c45186fd0bde 0x4e412684690e3e))) (q (q (w 0x33625e4cbc90556 0x2f24451870d02c2 0xd3609c834d0272 0x176c2bf8c6d1811) (w 0x5745cc4bc98bae 0xd6c18486c51792 0x29d429182150432 0x1e2a0aec5610a7e)) (q (w 0xa9c0b080bd0db2 0x18ec32c820d032e 0x88c0b487488a47 0x148e3f88d690a46) (w 0x5a454181691971 0x13cc144852302ba 0x1b742f786170a36 0x1c7436a88a30e1a))))) (q (q (q (q (w 0x5761a6813900ca 0x7640ca8315166d 0x6563d68561042a 0x12dc18ac1610f05) (w 0x175c2bf8c6d107e 0x6541ad830913fa 0x228c4cb89e30e1a 0x2174660853f0bde)) (q (w 0x1940ae88630fd2 0x5761a6813909e6 0x12dc2eb8c73107d 0x2cda0cac31716b2) (w 0x2c84231452383b2 0x31b43f18ab3080e 0x1ab444885b50afe 0x29d423486dd0dc2))) (q (q (w 0x14fc28d82ab11ce 0x162c25c85d48d8b 0xfde1fb83f88973 0x1f8c08583b7093d) (w 0x174c2398c6d0d26 0x22442da85bb0afe 0x156436e86e10d5a 0xc8c0c0860d07ee)) (q (w 0x1e443ee87e50a7e 0x12e45e486c5045a 0x5a40b087310ee6 0x1d4c29f851b0556) (w 0xb345e981e705a6 0xd34279806505a2 0x6021dbc13902ba 0x5a4398822d07ee)))) (q (q (q (w 0x15642da858b0b1a 0x1c4c4cb88910ab6 0x2f4c0f383b70e2a 0x4e43f287dd0f22) (w 0x57416882cd0556 0x2342116c53f0a36 0xc5c3be8729010e 0x28a4553816902c2)) (q (w 0x16d42bf8c6d08d2 0x18ec37e870d0ab6 0x17bc4518d75132e 0x19429f822d1982) (w 0x574155834d09e6 0x12dc076422d8a36 0x1e1408b8d8f062e 0x15fc636884102c2))) (q (q (w 0x18ec31786fd0b6a 0x1d942f788a31aea 0x13cc032822d0fd6 0xb4c155834d0272) (w 0x34fa076c51b02ba 0x15fc636816902c2 0x228c31d86fd0b6a 0x19428d80ed0bde)) (q (w 0x574155834d09e6 0x1c340ca831481db 0x1fa442e853f1146 0x13cc03280ed10c6) (w 0x3162076c34d0272 0xc5c5ac85d718e6 0x228c38681610f12 0x219c29f87ef00ca)))))) (q (q (q (q (q (w 0x13cc1a680ed10de 0x2e6468840ed8272 0x351c5f541398e62 0x65618b891a82bb) (w 0x1f8c3b98cdf0e61 0xa6c63e8c3e845b 0x2c042a48c8b1622 0x2ca45eb8c830312)) (q (w 0xcc44a7899301de 0x20fc53a884481df 0x3b40778064859b 0xc5607683311af6) (w 0xc541ac816902b9 0x13f42a0837082bb 0x29ac23884730182 0x13b46ba86d9180a))) (q (q (w 0x30ec64a8bd11a6e 0x18545e98c971966 0x1b2c38e86d50e46 0xfac274434d8e3e) (w 0x10ec266837188be 0x24421dbc9db0b4a 0xfe65858abb06ce 0x285c2f384e3099a)) (q (w 0xd340c88473876e 0xaac16982d102c2 0x111c076835b185e 0x5760ae831500ca) (w 0x148c0ec8d491489 0x1d0c1118d10869b 0x17bc0b48139069a 0x5741848357067e)))) (q (q (q (w 0x2fea0aec31501da 0x117c29e83670716 0x22e44cb846914ea 0x141c3908d011aa6) (w 0xd6c10a8b470afe 0x2ff224fc0ed00ca 0x2a5c53244b98982 0x148c2b8849e8a47)) (q (w 0x5741ad8b4702d2 0x281c488449f81da 0x179c1b5829b0322 0x148e2b9857517e2) (w 0x281c0818b771935 0xa6c2b882fb12be 0x36322c5c507047a 0x25c136824f0e6a))) (q (q (w 0x291417d807702e6 0x2e2464d8c9d1b1e 0x350c6a081d90b16 0x1c7c30a86171122) (w 0x158414487230bde 0x5ce2bf82ab09e6 0xf9225cc41b0971 0x25741f7854900d6)) (q (w 0x119c50086651222 0x3a44af8a07117e 0x141c14d825d0ae2 0x5a40b9852280d7) (w 0x194279849f02c2 0x5ce076815d062a 0x17bc30a834d19c1 0x5a425c81390e46))))) (q (q (q (q (w 0xcfc1ab806509e6 0x57418a81730612 0x14f444a406581da 0x4e606f895a81db) (w 0x19ec4868cc70e9d 0x5ce0df81aa82bb 0x6fe12d88b71245 0x33ea18ac3f50f75)) (q (w 0x2baa1a6c12709e6 0x12c21abc259116e 0x18c51d8cfb0bc2 0xfbe180830709e6) (w 0x127e1818337191d 0x323a1f7c25b07dd 0xfba24fc49f03be 0x9640bc43ef8016))) (q (q (w 0x23a25cc3030602 0x15da0b9ca4102e6 0x132c257458b8826 0x169626587888b1b) (w 0x233a2e9c30b049d 0x22d4400462f8816 0x24a2356c7ff1006 0x1ebc2be46c5858a)) (q (w 0x19f445848b784ba 0x2c5d948b19146 0x27dc25c830300c6 0x233e0588a6c8973) (w 0x31aa48dc1e90cb5 0xef42564929815a 0xa8615582a0895b 0x287a204c40d0811)))) (q (q (q (w 0xaa452b84a90cca 0x256e27980090afa 0x30e24a6c5ed1299 0x141c4ad495d95ee) (w 0x5224adc4f30aea 0x30a40b08a6d89be 0xde1e280369507 0xc454bc66507e5)) (q (w 0x256c52b84a90052 0x25d4004825b144e 0x2dfa4adca8309e6 0x19fc34189470116) (w 0x17b4190853f06a6 0x342c665408b8442 0x13b4045467f92ea 0x1dec4198835154f))) (q (q (w 0xd6a575c4df1062 0x10fc0bb82a305fa 0x47416a899310ee 0x4c433f891f15d6) (w 0x48c4ba895b160a 0x2fea4adc0091506 0x2a0e1c18af314d2 0xaa2590c00515a9)) (q (w 0x140c5418b2105fa 0x11942088033071e 0x38423e846318de 0x25e44adc00912b6) (w 0x109c21d8a5c9507 0xcc1c781331246 0x11f423184650a06 0x144ad8a8301c2))))))) (q (q (q (q (q (q (w 0x2a0e26f883292b7 0x12c2590c3bd0261 0x273c3bd4b3798ba 0x258626f89610fc2) (w 0x12d426084c3123e 0x28543328b37139f 0xa125acc9750012 0x12c2142c2d502d2)) (q (w 0x2bac26181ad835a 0x19fc48f8285023a 0x2a0c5ac8b050262 0x25d44ad800909e6) (w 0x25d41428a6c96b3 0x149c43b811c96ef 0x130c249838315d6 0x19fc48f81ad097a))) (q (q (w 0x25d44d68b050262 0x256c004800316b2 0xe0c1ea8a12835b 0x11942818411071e) (w 0x6b4070847d08c6 0x6b64bc895b0012 0xe3e070847d169d 0x15fc07641ad835a)) (q (w 0x29d2076c5e70bd2 0x20e436e8d0b13e2 0x52c307889b0612 0x2a0c03b82231b36) (w 0x1f843bd8d1f0212 0x26340b084df1062 0xeca0a5ca6d035a 0x58464c467f89c6)))) (q (q (q (w 0x68e0a581ad0346 0x19c155823d1aed 0x2dfc38286ef0b6a 0x14fc28d84ed0612) (w 0x30f441888351696 0x68c30d84df123e 0x2a0c0d6898d0bda 0x3fc24a41a38296)) (q (w 0x12a43328c6309d2 0x289c4d68a57094a 0x240018c7904b6 0x3fe0a58975035a) (w 0x11a42448bbd1125 0x1dc06c8b788c37 0x1ce40b586e70556 0xfd420287030d0e))) (q (q (w 0x17b46858b4109d2 0x2c1430d82210a36 0x6b44c6811d0296 0x275230dc00912ea) (w 0x2d2c29f83210476 0x20c441a861b123e 0x6b44c680ff09be 0x13cc0d1811d1506)) (q (w 0x8ee6238c7881ff 0x186c4ea853f123d 0x6b44c684df1062 0xaac0d1811d1506) (w 0xac01489231866 0x22fa07fc0ff0296 0x52e07f80e10836 0x68e1de8bad07e5))))) (q (q (q (q (w 0xe445c886650706 0x3840048005140e 0x52c260893101fe 0x1c165bf87048c37) (w 0x146c44e84ed0a7e 0x213c429885b1896 0x11a436388571096 0x1f841fe81a28fc3)) (q (w 0x52c0d68009000a 0x3fc070839108ca 0x11942088aca8347 0x256e00486c714aa) (w 0x5aa0d1c61b0345 0x12c40918b7501de 0x29a41ef83d908fe 0x24c44ad837f156a))) (q (q (w 0x3fc07081ad0982 0x15b20d1c1a30296 0x2394107886d0a5e 0x196428d85ed11ce) (w 0x274c37e871b0e0e 0x1d145f480668c37 0x1bf438d861b0446 0x1b7c434461b93a6)) (q (w 0x1bf438d861b10ca 0xfc4431461b93a6 0xfc62f6861b10be 0x28e40ed80bf15cd) (w 0x18ec4f1820f029e 0x15b437986ef0cb2 0x21ac3b4822309da 0x1d1c430886f10ce)))) (q (q (q (w 0x8f41f887b91046 0x1cc61982a90556 0x2dd41f98a1f0206 0x12fc1fe83bd0962) (w 0x5c00487e1078a 0x68c0a58497035a 0x11a445f840716a6 0x3fc070839108ca)) (q (w 0x52e4c0894c81ff 0x2b2a0d1c0ff12f1 0x1b1c52a84650826 0xcf429143f18012) (w 0x88c64d860e8a47 0x1f8c3be88470e76 0x20fa307c4dd1082 0x5a4307461b89ba))) (q (q (w 0xb446b781610a46 0xaa415382550db6 0x3fc30d81ad09e6 0x148e0d180e1117e) (w 0x250c2f4833d1add 0x239626e88468db7 0x193c0b486db0c1d 0x69c50f816107b2)) (q (w 0x3fc30d84f30a46 0xfc41bc83fd117e 0x1d721f8c1a301c2 0xfc408e84dd198e) (w 0x3fc30d81ad1312 0xe44232846916a6 0xb9a1f8c1a301c2 0x2b140d38d2102c2)))))) (q (q (q (q (q (w 0x96c11d89230b3a 0x6b400183f118f2 0x109c1c88b5309e6 0x3fc5c88005117e) (w 0x20f20d1c1a301c2 0x3fc0d181ad89ba 0x2e4421388be81ff 0x59c53641a3800a)) (q (w 0xfc607f80e515a6 0x172c27484c1184d 0x70452b866501fa 0xfc40d5829f0316) (w 0x3fc45b80e501f6 0xfc6279897512fa 0x17b441487a90d79 0xfcc5e584e88a47))) (q (q (w 0x12c420b80590cca 0xf044ba897d12f6 0x1b340bd89cf0b3b 0x25f407f81bf116e) (w 0xfc61f884f31506 0x29dc4908c1f0705 0x130425f84bd0986 0xa6c6c98a0d0956)) (q (w 0x15f457a899101fe 0x25ea307c41b144e 0x257c500817b097e 0x2bd44c880ff0c1e) (w 0xfc4279841b0afa 0x183e26e87a487e3 0x35dc1ac82d1178d 0x23a36dc05700c6)))) (q (q (q (w 0xebc1738235038e 0x1b6c0b581730546 0x334a02ec05d00ae 0x5ac6bb835905a2) (w 0x177402e83f300fa 0x250c27486e509aa 0x37c30780dd12ca 0x141c07f83f112f2)) (q (w 0x333c5f98a7280bb 0x2bc20b9c161181a 0x80c00683598a4e 0x13640a1815f0472) (w 0x18c02b864f0a96 0xd6446943d587aa 0x134c0a18b5f0a96 0xf541f9807d02d6))) (q (q (w 0x298c52f8aed02e6 0x2a2c22e866500ba 0x15d42be8a570a0e 0x37c307800f01ba) (w 0x13cc07f83f112f2 0x3410a81cc80bb 0x10429e8549112a 0x15fc029807d07ca)) (q (w 0x14a41df857307e6 0x11ec22d86c71516 0x24c433284e908d2 0x1066b98abd001e) (w 0x5ce3638a8b1321 0x1f8c39d8c9b1ae1 0xc241acc4dd1082 0x1a3a1eac1691772))))) (q (q (q (q (w 0xf4444083fb10ea 0x1a1c238867d09fa 0x20c4498d9713aa 0x4740b582c70442) (w 0xe2c22f857107aa 0x21c44888173072a 0x146c02084d509a2 0xa7c14d8d731312)) (q (w 0x13cc02e894304b6 0x3c30d80dd0bda 0x6b407f80df0c1e 0x162a020c3f112f2) (w 0x2a2c53b41738b36 0x34221eac47d08ea 0x52a294c00f0826 0x88426e87e31936))) (q (q (w 0xf5429483708297 0x6b407f80df0c1e 0xdc602083f112f2 0x14a628d82c70d0d) (w 0x1f8a1b8c4f306e1 0x5a426e83591396 0x22243f5458b82c2 0x19f429f86311082)) (q (w 0x884163835513aa 0x171c4c4858b023a 0x17412d829b0ae2 0x2e0430d80bd0bda) (w 0x1041ea88e501ba 0x47202ec3f112f2 0xe2c5af858b0296 0x15f4513845f047a)))) (q (q (q (w 0xf54505866500ba 0x3fc06f860f001e 0x25e402088e5035a 0x106279837107e2) (w 0x297202ec5ed0a51 0x22ac4c443718b2e 0x11f42bf84eb070a 0x15dc2be846708d2)) (q (w 0xf5612e841f1636 0x584275ccc70239 0x24442f3830906b2 0x162c4724529835a) (w 0x1b342b8852909d6 0x2e041f9807d037e 0x11f423f84571312 0x104c1c183bf08d2))) (q (q (w 0x183c0d68a0712be 0x25e4020861b07aa 0x13a21eac0ff07e2 0x35942c544eb9222) (w 0x8f40a5457791ca 0x47407f81bf0d9a 0xf542758b5f0aee 0x1044af8a07035a)) (q (w 0x4720a5c3f112f2 0xaac035889305a2 0x11d412a85a9054e 0x1bf4440898b032e) (w 0xe142bf8469113a 0x118c23e898908ce 0x186c0a5857d0ae6 0x1ae1f889790082)))))))))) (q (q (q (q (q (w 0xff433284131401 0x52c279806a8297 0x25e4020895f035a 0xcb40f1404187e2) (w 0x20d2035c4b9060e 0xf5626f88311336 0x12bc1da84c1123e 0x263405380ab0966)) (q (w 0x11a4244813101ca 0x25e4582897512fa 0x12e626f890087e3 0x12d45c2806b12c1) (w 0x12bc260891f0986 0x25e425c80a70156 0x25f407f80411506 0x166e26f88308aef))) (q (q (w 0xb1c327c53f13a9 0x26342bb8687823a 0x247c06b88710b36 0x29c05584af0982) (w 0x3fc54189790972 0x2bac035811c81af 0x2e1458280d716ee 0x10454183f112fa)) (q (w 0x12bc260891f0986 0x3fc25c80a70156 0x273c257406b92f2 0x1b343d78357015a) (w 0x35e541897901fe 0xfc609282591589 0x224436e870d0739 0x28e423886d71332)))) (q (q (q (w 0x14fc28d85ed1336 0x1ac06b439d89da 0x2eca035c0ff0972 0x2e4a06bc00b024e) (w 0x2c07f81491486 0x25e403583c101ae 0x244a035c4df0082 0x179c2a7833f0252)) (q (w 0x61c58883b70bc6 0x24940bc818502f6 0x33d2238c0ff0982 0x60c0c380dd05ce) (w 0x1042388c1901fe 0x1304492806b088e 0x199452f418381fe 0x1ac0c1847d160e))) (q (q (w 0x60e2608931124a 0x10745b583bd1401 0x1304498818301be 0xcfc1ac418380d6) (w 0xedc1ab85e70612 0x10407f81690676 0x1ac06f8a071222 0x27520c3c1ad0026)) (q (w 0x27145c0853d058e 0x186c3d7846308fe 0x4c06f8a071222 0x28021acc989035a) (w 0x10565038013082a 0x1040c383590239 0x10541fe8a5f00d6 0x4c06f8a071222))))) (w 0x3fc0c181ad0c1e 0x18380d6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(6,1026919682631073931),(8,76171513983568989845381297),(10,657604719695413264),(27,3122383375952297372136621685297776514333548554),(28,82209907541635740163252238),(32,16308953183),(33,1049431081818857606),(46,36573806500507666130272281),(50,1116998822741934174),(51,13651113095330943262770),(53,14362796127),(56,918845935957803149),(68,1139544311757291734),(69,5050854819189117149955201610293277),(80,127242468005662085500534803),(90,2028404386284037923462673126735878),(107,8929210537655118815371),(109,8412683683694915035271),(115,117659959230615),(116,1026919683100868776),(118,76472675504760984814944304),(119,76473708765675175514955959),(120,9150269686874108518416),(127,12282028127),(140,122407096840672632358789126),(141,7084400972808057208860),(142,12885680192),(150,119859250954395),(151,3023159),(152,1121521666105114818),(153,119859250946183),(156,986407080079843475),(164,117660630597718),(165,8966144558749409886358),(174,58034047809302028981575768),(182,80273610948643),(185,1139544310817661106),(187,76171514204247570341306537),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,111234457636805684796825645),(192,14905419600110310195234),(193,139100502966367),(194,873793445264703622),(202,1414199006430904349),(209,1089990971020722311),(210,50180425894264476946820392258879422498),(212,1026942225773822146),(213,11275657350),(214,15369715807),(223,1094477526070378630),(228,136905573990569),(238,10994736881380184383498),(240,12483657899),(241,11544125578),(242,4787153802824199158615353953747082),(278,10552519497145681838138),(281,68915893003520062491336849),(282,105565532856492),(284,12886352016),(285,76171477315281164759916679),(294,623996742129448424512479232056),(295,11289920813158069854226),(296,282270278373146871828672757766),(299,1121529911972421813),(304,157783140155406),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(322,5111783787408209787035273278210231),(328,1414189110893436978),(336,824256598410469415),(352,120960977617105),(357,2028399433919380983149711151349784),(358,13577920650811833794608),(366,1121529912375025817),(376,7505387856700126030729720984199195),(393,11585118260682304167978),(394,111060204527687),(404,2515266397298923014271456770277404),(413,1139516820879220880),(421,52174511276858908223245567086349860904),(422,73450139590323267307716747),(427,842273745699758214),(430,80273610948675),(440,9187573048775563452616),(452,1468220762355195910),(455,136903627563143),(457,117661167575174),(462,1393961290849892361498300701257628800432488473),(464,7416487436222070923322),(465,8412710711340798935190),(469,136903225057464),(471,1116998273120706712),(472,869297544769151130),(475,9335169528711037509812),(476,1558304301049856011),(477,1486237360156401674),(481,119860459298954),(484,1630361895557636173),(490,599227661157704448524570787914),(494,8412701700842472407194),(497,8154384215269987958920),(499,972895731106586827),(503,76473524172118255018918027),(504,9335038892432046579850),(507,14942313105852398583825),(508,626470808303199817154495701204),(516,19109680895795185690677187267669344262),(522,1026938926231896211),(529,981902380739747986),(530,1089988771796639890),(531,1089990970819895442),(532,1089990970954113170),(535,921139219441970303187357696050),(542,1026942225639678146),(543,9298280542510085734567),(549,120960977666258),(560,972895731106144403),(569,76473708765682323816939700),(571,9187505488733838868674),(572,8412692696941886718105),(576,1121529362753708233),(577,3481903),(580,1026940025743884441),(581,9187505488733100589209),(585,76171514204269013838307544),(588,111829881506892948152139803),(591,76472970648196653763477643),(595,8154375214670621786268),(598,990912328639291546),(615,1026942224498704541),(621,34760233285634986286137366),(629,9335079440773289672898),(631,4125806661722910743014263376384913609589063714),(632,194621209362531),(633,227),(634,16443531443),(641,16711983320),(645,9298248970029465772060),(657,940910597570595570508171567196),(658,76171514204269011489185972),(660,2821376419429758510781252092367315311149121561),(661,16644907176),(662,15638003880),(664,517286689427102108695301729244003095109658),(677,16913375436),(678,16913375404),(679,15906472108),(695,1378133375638200343),(700,1094498968359288949),(709,981890834122121311),(710,1139531116342124698),(711,13724918087124272185396),(712,13724936101522781667380),(713,13724936103172250435636),(717,14362132575),(718,73450361095387130033651807),(722,9335169515515353694236),(723,623997043402050974995499638963),(724,1135043461982617780),(745,757653760826863226768471777298),(759,28992077918),(766,14351864145614343323654),(767,38690238436163498361454640),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,981864992377716831),(776,299613832073193869244570476566),(777,7084382990303103352984),(778,3514655),(779,3547451),(780,1121530462936432840),(781,14630568031),(782,3481873),(783,3514641),(784,76472970675220451356410024),(785,138555109113961),(786,3318037),(787,3449113),(788,3514649),(789,3547417),(790,3416349),(791,111829881547431942942285874),(792,3383583),(796,1121530462063755417),(797,3547423),(798,12212194965348715659298),(799,14794739135668052885538),(800,3187043),(801,1914089222441812010),(802,3186987),(803,120960977158283),(804,14942313105852063088706),(805,80273610948709),(807,4612231012813084565560),(810,423361457267326990),(812,3547439),(813,282280554095039643588122443794),(814,1666430276136091730),(816,299613832073193869243026948113),(817,9298280542510085726375),(818,125358554357954),(821,3547447),(822,297137347494716228791800496162),(823,299612622852194824788877115406),(824,4722789854223926706202),(827,14020088512500852293692),(829,80273610948710),(831,8560284660081580621960),(834,1292603466162044976),(835,58033051572515013470707737),(836,1089951383434608754),(837,1026919682966642856),(838,702641815480746012),(840,1116972981198831736),(841,15052993570294320398402),(843,1837515931799576582),(846,30226244908203468663570448),(848,3383639),(849,2842967),(850,3449175),(851,2941271),(852,3514711),(854,73147096212921803585617958),(855,2842911),(856,3039579),(857,264948790558054204299589271594),(858,3514715),(860,247616118703174372530829410332),(862,80273610948714),(863,11806479192865622130736),(864,125903880405126),(865,34458149440700617502900239),(866,11806492734451232350225),(867,1026940026482163906),(869,3449191),(870,100617260548230),(872,136355683123305),(873,3023211),(874,3416427),(876,1288081174434127894),(879,13651153631026661179442),(881,563008783602286640),(884,13688047119174080364604),(885,35063091988392191935791142),(886,3449203),(893,157236001693722),(896,76171514204269013838266580),(897,13577668408551643340880),(898,113945243477341062625509471),(900,122408203798455938494070850),(901,63145348290971402350547985950191345693),(903,4612231017210527318076),(904,931042135182645055383241498685),(908,4722911475055714762800),(909,3383667),(910,27918336094),(911,28186771550),(912,28455207006),(913,28723642462),(914,37783396497499936804028481),(918,1368201),(923,12618090910408166268998),(927,810742502202146832),(935,684627416971264024),(951,114362498007115),(967,601707171482019217629267410998),(969,837749804301860922),(971,1020137855972980806358955425840),(973,11806492703664504242205),(974,9003105606939157643476),(976,963869287847886934),(981,103366643826860),(985,65893393987040003142942866),(987,14161502355),(989,114362766442567),(991,1135006073687965820),(1008,623996742129849296563744555103),(1034,76169411027718040785748122),(1044,1134987379708313724),(1045,981902378725490711),(1080,121506236194840),(1081,12886081585),(1082,196819561537603),(1083,76171514204247570609791144),(1084,1612398074985767010),(1085,118761685925959),(1086,235851082842137),(1087,166029477363729),(1088,3383655),(1089,2629919),(1090,2029367051181713702926),(1091,9150404801458388541468),(1092,157236270161942),(1093,94017909022854),(1094,103366643605651),(1095,3547457),(1096,3449209),(1097,544992185666773048),(1098,4464634542775027302448),(1099,576512433712463889),(1100,316949224343141665562605830158),(1101,3383599),(1102,1693419988130259032),(1103,70375052623894),(1104,70375052591118),(1105,27717009502),(1106,1288077326143430681),(1107,38690090808156164995727385),(1108,316949223900487379383126261798),(1110,3383611),(1111,18112901908010467452966108524538298402),(1112,626464155521392693811075358776),(1113,3481959),(1114,38689869460746878073749542),(1115,133605830877331),(1116,544999333499224152),(1117,139104060121269),(1118,1094495670428688586),(1119,118211594076295),(1120,105560834596928),(1121,864793390217691179),(1122,1026937277300359313),(1123,1360143716006101034),(1124,4722852928807227408398),(1125,1094478076094898346),(1126,175930450911288),(1127,116010826260627),(1128,157236270161934),(1129,584376614398814023617080320139),(1130,1360145915297792014),(1131,8965991420966902775942),(1132,11437526296992653131814),(1133,70374582861849),(1134,9298276039463032791218),(1135,981870487519322139),(1136,109962371203209),(1137,2535588437305695620888026249879581),(1138,138553095848031),(1139,37783396456964790304571440),(1140,423364756070678542),(1141,9003105606937009922230),(1142,139104596893867),(1143,38688024574646132289126426),(1144,230900663369742),(1145,995401079087382592),(1146,233649442439182),(1147,423364755802210318),(1148,136904768422041),(1149,1139547611231568050),(1150,4722789856972772655121),(1151,950362888019001491),(1152,963850593868234838),(1153,118761685926097),(1154,3449143),(1155,3121473),(1156,3416379),(1157,2580767),(1158,864771402066083904),(1159,1026942225773895874),(1160,1139536064882999490),(1161,139102919434394),(1162,176474837794830),(1163,227052372672526),(1164,1396217593001721878),(1165,2312442299146564760276648040136722),(1166,37782916841616123130781722),(1167,138552827412575),(1168,107214867234971),(1169,1094477526070509718),(1170,14765744323),(1171,3383607),(1172,133605830647955),(1173,9335173998771600531624),(1174,199018786103370),(1175,1292563883072208918),(1176,16980418780),(1177,2810143),(1178,3468384250458057949206),(1179,391843957598208026),(1180,70375052943416),(1181,576512433712496688),(1182,20335034462),(1183,4722830405312002261006),(1184,139104932503731),(1186,9335079443522806939842),(1187,3416445),(1188,9187573042176412975271),(1189,1121530459983323305),(1191,16980418748),(1192,1139547611231617208),(1193,117657408552975),(1194,869297544769192109),(1195,133606032556210),(1196,1139516821147631770),(1198,76473561092630749182853276),(1199,14430003350),(1201,18136064257745605194104854),(1202,1139547611231699122),(1203,103366643630131),(1204,4722659249833994665998),(1205,3416411),(1206,4464359791306752598030),(1207,1139547611231748312),(1208,16644571265),(1209,136904768676024),(1210,15369683039),(1211,396364600662237198),(1212,14631485535),(1213,120960977617035),(1214,14362894431),(1215,1089990963436904531),(1216,1134992872366907451),(1217,563001634830286877),(1218,837755299443515453),(1219,1134992875118403645),(1220,136354072559711),(1221,1612355193964904486),(1222,136353804124255),(1223,4722789856972504219665),(1224,16309330130),(1225,106115422937269),(1226,16711983288),(1227,3481969),(1229,37783396492995787353686090),(1230,11585118287070851473434),(1231,1116994424628682904),(1232,119858981978151),(1233,1670905837747241040),(1234,103366642786347),(1235,102816753819802),(1236,316950433453554850310979813432),(1237,6308765756),(1238,1094477526070411402),(1239,1094477526070542490),(1240,2028404384168011861222355525255174),(1241,264949393987766173110248816646),(1242,3416435),(1243,869297544030929050),(1244,1116998267818156087),(1245,1630414672786972770),(1246,828762947891413043),(1247,11806492703664235683857),(1248,1116998270905163831),(1249,134156727894211),(1250,9335169527061367455961),(1251,990912329109119178),(1252,1121515067961442473),(1254,1612345298024710199),(1256,11806492734451232464944),(1257,13872496535615719538744),(1258,544994935452475448),(1259,1121502422705299632),(1260,76472970792326687528386754),(1261,1117027414004408500),(1262,139102986346675),(1263,990912328639144083),(1264,1139547607540342956),(1265,3481963),(1266,1121530462131003561),(1267,76473708765686722736128212),(1268,11585073225236054728730),(1269,3984978645767349035034),(1270,139104060145781),(1271,1103514963975757970),(1273,4722848419710847377458),(1274,76473708765660331235451051),(1275,14698438810),(1276,102816283836554),(1277,1139544860908855483),(1278,1711436585058926652),(1279,1026919682631098536),(1280,1026938926634991766),(1281,7084252354570109820987),(1282,118761685852310),(1283,14430052502),(1284,1094495120471548054),(1285,133605831188693),(1287,1657393389530382384),(1288,116562259869760),(1290,1094498968963555482),(1291,139104597270716),(1292,118211594494102),(1293,100065222246415),(1294,102816283967549),(1295,114362766647431),(1296,120410617782426),(1297,851278746333962378),(1298,157236001456153),(1299,1094498968359362743),(1300,563008784273490000),(1301,4612231017210527285304),(1302,4722789871818260496410),(1303,1292566082363932698),(1304,136903627784342),(1305,3468240117676453838862),(1306,1441220604597829661),(1307,1288079527045947421),(1308,1630371791766306890),(1309,1099011914909311159),(1310,102815746965565),(1311,623987671570221458649149792281),(1312,11879637126),(1314,4722789854223926640666),(1315,576512435457318934),(1316,4722929496601989464156),(1317,14765719633),(1318,4722789853673566847002),(1319,316949224343231763948600229968),(1320,4722789852024635015190),(1321,84122237223046),(1322,118761685926023),(1323,133605831123122),(1324,118211594469465),(1325,109413756493959),(1326,1121530462936424648),(1327,136903963369680),(1328,14765654105),(1330,101167352135848),(1331,139104597278924),(1332,15906570445),(1333,1612355193965133894),(1335,1396163716999209010),(1336,1139547611231781084),(1337,15638003879),(1338,1657391190574424112),(1339,9298276039463033012434),(1340,986403780672577675),(1341,139104530112716),(1342,9335151509363786055874),(1343,175926222970905),(1344,101167352135815),(1345,14362165343),(1346,9664208945),(1347,123617277192009961460531234),(1348,544987236320862256),(1350,4929066279031579845472555744329754),(1351,145657470096019569166547312004427082432546),(1352,1288079527045734425),(1353,1139540462862344379),(1354,1139531665762771132),(1355,8412670171796521631886),(1356,157240565358617),(1357,79168797024299),(1358,1121529912576630989),(1359,576512433712496696),(1360,1139531666299707580),(1361,1914088669464363022),(1362,544983389170769934),(1363,5050854819189412315877528251670557),(1364,76473745596115677668245698),(1365,120960977551387),(1366,85771570872335),(1367,120960976576587),(1368,563001634830377008),(1369,1558314196654506013),(1371,118211594018951),(1372,15385161086953331720284),(1373,8929206035155875692742),(1374,1139544311555875029),(1375,972895730301067417),(1376,1139516821147680944),(1377,14020088512500852416604),(1379,1139516821147566234),(1380,8929066404872709161106),(1382,1855553419583356976),(1383,8929215044004330766538),(1384,846779546229678251),(1386,8929061901822569136274),(1387,1441253594174595120),(1388,1121523865061171353),(1389,11806492736650255753272),(1390,1441220604597854256),(1391,38689869460746878073782314),(1392,1139547609687875765),(1393,8929070911221921120426),(1394,1135044011537080521),(1396,4722888963654916227154),(1397,616567287546163357897913524289),(1399,1135041812513849533),(1400,1121523865061089449),(1401,76171514204266814009671880),(1402,1094498968963309715),(1403,139104597278893),(1404,1288081174165667865),(1405,130306826453197),(1406,1094478076094898330),(1407,1441220608355999797),(1408,869297544769175725),(1409,1094477526137757873),(1410,133055605555405),(1411,139104932790485),(1412,1089992070801309901),(1413,1089990971088363721),(1414,15089887047994768236578),(1415,930969599633468175430514532391),(1416,1139516821147631786),(1417,157236001693710),(1418,103916131229862),(1419,2434178864865653283477311055216692),(1420,1026942225639629000),(1422,1121529913046376658),(1423,1121529913046393045),(1424,9187505489833484705986),(1425,851282596369686674),(1426,1089990971155439762),(1427,111226488643368591183708176),(1428,9335169527058145902764),(1429,12618090910408166268950),(1430,12765709912188457246749),(1431,13577380165529899761712),(1432,1094493471136882835),(1433,1094495120471548105),(1434,114362766901263),(1435,75264044977220606185980058),(1436,1139547609419415733),(1437,3468240117676453863438),(1438,1950089428668301334),(1439,1121523865061171377),(1441,1121521666105155778),(1442,8117553796211801292946),(1443,139104597016753),(1444,1135041812513890484),(1446,7969961822627082592394),(1447,118761685434503),(1448,2150183023526277184971203076702218),(1449,118210788794518),(1450,4722789856972705759261),(1451,1116992773347090489),(1453,14315123796898967068706),(1454,4612109392530448465962),(1456,14905419607257672720418),(1457,102816485294234),(1458,74960116241692341310070841),(1459,133605831155925),(1460,981904030141407378),(1461,120960977551507),(1462,139102986313901),(1463,819735406262214710),(1464,103366643761299),(1465,9664512049),(1466,968388282651123847),(1469,1121523865061097589),(1470,1103514961828012178),(1472,119856968753176),(1473,38688024552122086167093270),(1475,8966135548799832473746),(1476,1094498968963571890),(1477,1094498968963571893),(1478,16616688737389691836617105506075492358),(1479,73450582456316567458594962),(1481,8929061901821495361670),(1482,255045873673483131460744527882),(1483,13651113095330943262802),(1484,102264245534769),(1485,15369437304),(1486,11031603344631304355874),(1487,1878064824006098994),(1488,576512432571498534),(1489,11437499272096421175334),(1490,29922832695026112912244742),(1491,128107534688406),(1492,9187577545776375971992),(1493,134706416558269),(1495,1139547611231699154),(1496,8412706203892478132377),(1498,517271073310536988327690548119700826316860),(1499,15906472113),(1501,1089992620221554834),(1503,9298276039463033053394),(1504,1860017436120891414),(1505,1139531665762648237),(1506,128107467563142),(1509,119311374540934),(1510,576512432168812558),(1511,15906472107),(1512,1089970077414260850),(1514,133055739748507),(1515,9335169527061367193780),(1516,864790096045736000),(1517,102816753819818),(1518,76473487157030168680571050),(1519,995415378779332754),(1520,139104596877450),(1521,616567892008974101967443230872),(1522,73146948904731627220058258),(1523,1089939837421527149),(1524,9298248963432396005392),(1525,8929061902373466046641),(1526,1139547611231781052),(1527,819718361281486902),(1528,139104597016748),(1529,1135028616763613340),(1530,7969961829223346929810),(1531,136905573728423),(1532,1657391190574424129),(1535,9335174003719671251113),(1536,990912328639144093),(1537,75264044968212307621019794),(1538,1630362445917470779),(1539,9187347846252058771629),(1541,9150404799260976144438),(1542,1121523865061171383),(1543,134704335896755),(1544,16376553682),(1545,7969930294126457864256),(1546,1103483076057931942),(1547,75263602232830543892242582),(1548,6752183951195412414550),(1549,16309174450),(1550,8929061902373466046630),(1552,819740898048262171),(1553,74960522101592658407694488),(1554,14832722075),(1555,9298276039463032750258),(1556,102265051635847),(1557,13208386729564038815782),(1558,74960522106096258035064984),(1560,8929061902373466046632),(1561,101167351849095),(1562,109417084698887048829337642),(1563,16643866729),(1565,1116991675178483832),(1566,9298249001915302977622),(1568,846779545692528779),(1569,1139540462795235515),(1570,968375087236792473),(1571,76171477315281164759933111),(1572,13651113095330339184727),(1573,1135043461781430389),(1574,76171477310752275358351477),(1575,117657945169943),(1576,124806650757288),(1577,8412557571359201657000),(1578,1135041812513841332),(1579,309519770386726142432055361586),(1581,35063091929836597465554958),(1583,9150404784419448447030),(1584,9150675031733708955702),(1585,936859786657513607),(1586,12618090910408166268953),(1587,623997044472097261801946415304),(1588,13872528070710125191224),(1590,1099011914909573335),(1591,1094495120471548039),(1592,15089733908563463725062),(1594,68915671624569631903293594),(1595,842270998262898835),(1596,1094477526137757831),(1597,68915671629080378624761991),(1598,76473708765672976156090523),(1599,76473708779200817468481708),(1600,1121515614361501830),(1601,9335169527058145902769),(1602,120410617364555),(1603,968375087236694151),(1604,9298280542513306992820),(1605,1067478468093370536),(1606,9187568541327712297144),(1608,117657945497624),(1609,76473745663672971553325268),(1613,119857236893723),(1614,10552519480648845975566),(1615,1878086810547478578),(1616,1139547611231748280),(1617,1139544861982597307),(1618,102266795638827),(1619,837755298705260571),(1620,963872585039691799),(1621,117659959230487),(1622,83566575018007),(1623,481935191867523089),(1624,102264245534735),(1625,98967590600806),(1626,12952879128),(1627,56220659070848691608150064),(1629,79168796975119),(1630,136351656640551),(1631,8966144560948835467414),(1632,28455182430),(1633,1396163716999208998),(1634,411077715929231053555777610326019267510278),(1635,544992185666773017),(1636,175930450911292),(1638,11437247068317056942099),(1639,1121502422369714342),(1640,1823994135250616335),(1642,1630371791766306875),(1643,138555110088899),(1645,1099011913835569335),(1646,972895731106341011),(1647,157236269916177),(1648,10552519497144876220510),(1649,166029477330961),(1650,117657475661848),(1651,91284894117785883143143462),(1652,6863017558368784269427),(1653,73146948904729977818603692),(1654,14351864159359312551942),(1655,136905573728409),(1656,117658012532764),(1657,9150404794861318774800),(1658,7158165463545855164550),(1659,563008783870836778),(1660,981870491076804751),(1661,8966135553199758000274),(1662,136904768684089),(1663,117660697673751),(1665,6604510890821396422682),(1666,1121529912375124149),(1667,14351864157160289263626),(1668,1026941675816779970),(1670,1139547611231649980),(1671,38689869402176441069002778),(1673,1693419988130259000),(1674,792372905794208221733037932558),(1675,68725785501755),(1676,11142108172536653242382),(1677,30225580726326077035995175),(1678,21270183481375530474336865483927928866),(1680,119857237680263),(1681,117660696887311),(1682,139104933011634),(1683,8707655931444491026493),(1684,76473561128674390548431036),(1685,950361788171845811),(1686,837769592356388891),(1687,1139547609419653304),(1688,481935192270266385),(1689,136351925076011),(1690,66526762246199),(1692,1139540462795194525),(1693,93698687838172068329078806),(1694,13208386729564038815799),(1695,10552672637125198479484),(1698,139104597057717),(1699,12148154512),(1700,837755302261956635),(1702,10552627601128924774514),(1703,10552222236475899723791),(1704,7158178974346951868550),(1706,8929075414271926919334),(1707,6789212565475876470904),(1708,626472924476817994559859818664),(1709,15638143144),(1710,59485062437019639940397353019881619527),(1711,8965959893569615552647),(1712,1135026965348057115),(1713,10552519497144876122134),(1715,1486308278656393226),(1716,138550948364331),(1717,972895729294164115),(1718,1116958686003912803),(1721,76473745663672971553079447),(1722,4722911475055714828344),(1724,1103514962096447634),(1726,76471679376112044857458838),(1727,130304007536784),(1729,981886983817609243),(1730,76171514204243722117767348),(1731,13356040359),(1735,10552519480648845975574),(1736,4722929496601922355292),(1739,21475369016),(1740,5387070839946763657315),(1742,11879669898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577354,get4 s2577354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ac20884591a11 0x101c52c4187924a 0x29ac5cb85b3070a 0x1c4c440871b1122) (w 0x146c27685ed0e1a 0x1d3c1da839c86b3 0x5b436080dd030e 0x160407f835d0c96)) (q (w 0xd6429184b51832 0x1af441484470b02 0xf9c255435d81fe 0xf9e3328411073b) (w 0x11c623e892514be 0x5ec667808b0239 0x1a341d28373169a 0x12f4261849315e6))) (q (q (w 0xd74348847d08e2 0x1b0435e882909da 0x10407f86890cf6 0x215a045c18300d6) (w 0x214c427885b1336 0xed41de84151096 0x2dac25f87e086bb 0x4e4234847d06ba)) (q (w 0x104045801301be 0x210a045c18300d6 0x162c343413989ba 0x2e0430d80ff06ae) (w 0x10541fe84e908fe 0x1ac47281ad01be 0x124e26e884086bb 0x35ac24984e306b9)))) (q (q (q (w 0x3fc30780df0306 0x2bca1aec06b0116 0xdfc1ae898908fa 0x183c06f8a07082a) (w 0x3fc0c1808b035a 0x1cea045c06b0082 0x49c5c940df89ba 0x3fc1e081870962)) (q (w 0x10426089310016 0x24720c1c08b00d6 0x1f9c3c084ed0a7e 0x212c429884f10b6) (w 0x2e4c2588103030e 0x3fc25881270242 0x60c005806b0082 0x18da0c3c08b0782))) (q (q (w 0x4240a782231546 0xd763f8878b0e92 0x1056295803f0765 0x12e61a18beb06b5) (w 0x29ac0118c710d2d 0x18ec45988f1029e 0x88c37986ef0dda 0x21b43a484ed0ada)) (q (w 0x218c3de88270f16 0x1d141118a748047 0x1c6c4cb86df10be 0x14fc4fe870d0e2a) (w 0x315c43540238046 0x8e011886110de 0x219c43486e90dbd 0xc2411e802310ca))))) (q (q (q (q (w 0xb4425c8303060e 0x5ac20a818b0312 0x2f54039805b00fa 0xe2c22f83f3080e) (w 0x19941c186c7072a 0x3c223804101fe 0x37405e84b50116 0xd64561402380d6)) (q (w 0x216c6258857072b 0x10564258853109e 0x12d403580410046 0x5ac43b82848047) (w 0xe2c29383f300fa 0x140c33283830e02 0x3c020802308fa 0x12fc04583c10306))) (q (q (w 0x3740c384c3097a 0xd642ea402380d6 0x214c2f68c4b10ae 0x140a142c85b0a7e) (w 0x213c142835988fa 0x8c50383831096 0x61c25a84bf097a 0x22c007806b0082)) (q (w 0x101c5cb40238306 0x61e2c083948307 0x14a2142c5ed0bfd 0x5ac563833b13b6) (w 0x7845c084691312 0x5a40b080ef025a 0x2e042a48cc7023a 0x11fc23d86c7138a)))) (q (q (q (w 0x22c007804108d2 0x262403581ad0c36 0x153c2f140ef8046 0xcec23983b7067a) (w 0xc24550412d8082 0x223c06e83531402 0x1c0c02e86e71702 0x1994096811d10e6)) (q (w 0x13a41fa840507fa 0x22c00785ed01de 0x262403581ad0c36 0x11ec58540ef8046) (w 0x3c48880ee825b 0x8c09681ad0116 0xf92077c04100d6 0x16c02989b70a9a))) (q (q (w 0x88c06f41e180b2 0x239424988e701bf 0xbf44a38bb4872b 0x262c1ad86c90612) (w 0xaac15381971482 0xe1422d86cd072a 0x5842c581e107e6 0xefc663811d02d2)) (q (w 0x11d43638b810cca 0x3fc2f6846908fe 0x22c007806b0082 0x262424981ad0c36) (w 0x3fe01180ef11ca 0xfac2c0818308bd 0x60e20281611a9a 0xc840ad84dd0ef9)))))) (q (q (q (q (q (w 0x21cc02e83531702 0x18ec38d8183023a 0x156437386dd111e 0x17b427483f5080a) (w 0x1ac07f853f0a36 0x239430d89890082 0x176011849301de 0x17447284b5030d)) (q (w 0x186c035898901de 0x8c24980410272 0x2c1c33284ea80bb 0x10ec4818a5e81df) (w 0x29740778af30882 0x22c007805d08fa 0x8c035812d035a 0x14fc52740238082))) (q (q (w 0x17b4427885b1896 0xd9c22f40418a36 0x4c307405d86d6 0x1b4c2ac406b801e) (w 0x2e5a045c5ed0a6a 0x3fe2f6853f1346 0x63c0ff89db142d 0x153c0c1c4c1138a)) (q (w 0x78658284c1138a 0xe561bf83d9159d 0xede6cb82211229 0x365a1f5c3691641) (w 0xf7c4e24473858e 0x1ce21efc47d0d8e 0x13ae11184b989be 0x2c42291c1690239)))) (q (q (q (w 0xa5a294c33118fa 0x4722a6c1a10186 0xef4363457782ce 0x25b43b1458b86d2) (w 0x183e06187648bff 0x212a343c0c31131 0xef43f040418082 0x30c43986108d1b)) (q (w 0x1fbc3a9815f02c2 0x4a43e087e90fd6 0x88c44a468f8046 0x1f445b7872f0a7e) (w 0x1a1a360c7d318c2 0x217c3b185810576 0x183c0a746878bda 0x1bf431d871b172e))) (q (q (w 0x1a1c2c0889d0e0e 0x2dd433087448c1f 0x1d9c43286890186 0x8c36086870c1e) (w 0x88c47a460f80e6 0x2dd40a787470c6e 0x1da43488cbd0186 0x1d22343c0230fae)) (q (w 0x20a40618b750cc2 0x21a43ec88630ed6 0x1cc02c86870c1e 0x101c22b810307e6) (w 0x1a345b584ab0962 0x11fc23489250046 0x91c2ff460f94be 0x8c07687d110be))))) (q (q (q (q (w 0x58409f811d150a 0x40c174812902be 0x48c294816a81db 0x17fc5ba815c8bff) (w 0x1a1c076868f0a52 0xfcc039805903c6 0x12ac25884570206 0x24c40c1858b16d6)) (q (w 0x11fc2348a5f0c1e 0x137c3e440ed89d2 0x11a41ea415d8046 0x2c144928131131a) (w 0x3b4541891f12ea 0xf5222bc4ab076a 0x115c21b8acf076a 0x2494098898d08d2))) (q (q (w 0x2a0c48f8975160a 0x249409881e101da 0x13a40768975160a 0x1b1c020885681db) (w 0x22a020c46908fa 0xe72045c53f09da 0x24941fa83fd0082 0x146c07f41e181da)) (q (w 0x215c625884f1096 0x1044332885b10a6 0xfd449281e1080e 0x140c23841e181da) (w 0xfd41fe804103c2 0xf9a020c92501da 0x2494020893107be 0x137c61e404181da)))) (q (q (q (w 0x35e1e080d683c3 0x20d40458aaf01fd 0x3b41fa84df0a36 0x2a0c4c681e1123e) (w 0x22e020859b0082 0x3b207fcaeb0239 0x27bc30c43d58582 0x199420083d50832)) (q (w 0x25d449280ed1686 0xb02045c08b0082 0x19941fe8a670876 0x25d4492808b01da) (w 0x13743e540418082 0x1c1444e408b8046 0x13b428d853f0b02 0x262453081390c36))) (q (q (w 0x19a076c0410926 0x1c6c4488513161e 0x156436e86e11102 0x14fc30d851b09da) (w 0x17b424980ed07ea 0x4e44c485810116 0x3b602088e50082 0xaec15a85771701)) (q (w 0x10ec48143d58116 0x1743328ae50c32 0x297c0d6897908fa 0x3b6020897901da) (w 0x1bf444081a10a25 0x186c27689d30a36 0x4e4274846907aa 0x1044c484930116))))))) (q (q (q (q (q (q (w 0x1ae004806a87bf 0x1044bc8a5f07bd 0x220443d8a6a87bf 0x15fc21d85b50dfa) (w 0xf5433285ed14ce 0x1ac07683fd0d8e 0x4e424984ed035a 0x26244bc861b0a36)) (q (w 0x1b1c077804107be 0x25e41ef840107fa 0x10403580ed035a 0x26442c584e88083) (w 0x3b6020841b0956 0x12ac076858b0739 0x3b6020841b1322 0xad408e81671921))) (q (q (w 0x148a077c15d0576 0xf7e07784eb13aa 0x3bc2cd853f11ce 0x3b448f898d1506) (w 0x105c16043e788d2 0x10449284e90cca 0x3b607683e712ea 0x12ac2c5839d09d1)) (q (w 0x3b402089310836 0x13ac039866e8583 0x4741c2816907e6 0x146c0d088931152) (w 0x3bc0ae85ed0b36 0x684655829687cf 0x1c1c335859b0833 0x1224533857f0b6e)))) (q (q (q (w 0x8c2f683e7077a 0x11a40ae8931124a 0x263407680ef09d2 0x4fc51142c18582) (w 0xff453d866487cf 0x3b449882c108af 0x297a076c041124a 0xb0620d847d073a)) (q (w 0x3b416080030b39 0x78c17f439d8082 0x15c42eb89550612 0x145428c85c50afe) (w 0x194432989470d96 0x17b40b0812919c6 0x2a0c29f815d0342 0x28742eb44718556))) (q (q (w 0x14dc2bf8571039e 0x156c28c85090b8a 0x226c36a89470dba 0xfcc03982110ca2) (w 0x12e42758471070a 0x4740b081690252 0x6842f682ab0566 0x2a0c29f8c9102ba)) (q (w 0x157404282108253 0x4740b484b909d6 0x18a433e80f71b2e 0x19a449389970906) (w 0x14fc09482970cce 0x32440d08a830bda 0x216011815d1956 0x247c4b283e71a19))))) (q (q (q (q (w 0x166c279839d010a 0xfac2488b6b0956 0x24942748b3708d2 0x3b402082c112ea) (w 0x2d0c2cb8618810b 0x25d404284010cca 0x10449280ed0582 0x1c1c335854c810b)) (q (w 0xaec234861b13a6 0x297c4c4847f1702 0x13a4042808b12f2 0x16d411e857881db) (w 0x22441ea85ed052a 0x156437386e10cd6 0xdc429f89890a36 0x2f4472861b09e6))) (q (q (w 0x19940a5841314f6 0x3b41fa840107fa 0x22c0d685ed0926 0x104042897900d6) (w 0x4c071895e8083 0xaec3e786c70012 0x104011847f10e2 0x1f440c387d2810b)) (q (w 0x47415a87d90faa 0xfcc01480e302ce 0x281c22f841d0946 0x17420a83830716) (w 0x130425a8023010a 0x16ac02084bd097e 0x215c4128382810b 0x1f4a076c47d08f6)))) (q (q (q (w 0x1f5c3b887d1154e 0x4a601187d90faa 0x1e241908cbd12d1 0x52e01185ed10de) (w 0x21943c288e30fd5 0x21a2160c2850a7e 0x2bbc18182c106ba 0x4a40a585c70afe)) (q (w 0x4741d98a850a32 0x5940b380f91116 0xfcc039802901c6 0x101c20e84a3094a) (w 0xe2c503845f017a 0x8c5cd805d0706 0x3b426184c1096a 0x4a602084bf097a))) (q (q (w 0x102042c2ab010a 0x140c20a414b89c6 0x4245f387f08583 0x16d40a7850b0ab6) (w 0x18c44488997060e 0x19f4340868304ca 0x146429583550316 0x4a41d98a850b56)) (q (w 0x3ec07c888b023a 0xa4071816502ce 0x128c25283f300e6 0x281c22f80bd083a) (w 0x17416083830716 0x130425a80230bda 0x21426184bd097e 0xe0a042c0410296)))))) (q (q (q (q (q (w 0x106c4c886c71666 0x4a623e805c81f3 0x130404280f919ae 0x139402084bd097e) (w 0x137c3bd40858082 0x3e604280410986 0x2ae2077c08501dd 0x16d454186ff0a7e)) (q (w 0x12d42f6859b0a36 0x10426081e1123e 0x3fa077c0ef010a 0x2bbc142821506b6) (w 0x130c25a85c70afe 0x1c04541853f0a32 0x25d4077898d0262 0x247c4be84bd097e))) (q (q (w 0x3fe02084c1010a 0x13ac6558bc10f2d 0x68408e816902ce 0x14fc07f82ab15d6) (w 0x2634098859b1506 0x130c25a802301de 0x25d4260891f02ba 0x2144be8041097e)) (q (w 0x1b741ef8a7481df 0xe140d0898b1102 0x3fe042859b02ba 0x1cc1ef81a11191) (w 0x29dc25180ff07e6 0x14fc2cd84f30a36 0x57425e85ed1506 0x25d448784c1123e)))) (q (q (q (w 0x2634077897d0082 0x2b6420c40ff810a 0x223c3358a35023a 0xaac2bf85d50e2e) (w 0x8c2f685cb0b86 0x130448f815d096a 0x3fc098859b01f2 0x25f40208975097e)) (q (w 0x245c3cb40f9810a 0x53e11085228297 0xfca0f0c08509d6 0x1cc2b982c18946) (w 0x784142814b0afe 0x3e428c83a50342 0x12d4541853f09e6 0x166c260891f02ba))) (q (q (w 0xe0c07780ff0262 0x25d448784bd097e 0x216042897d0082 0x12d424981870c35) (w 0x244447281391312 0x6b40358979025a 0x2442077c0850082 0x17b44d440f98716)) (q (w 0x156c097829281ff 0x5a42ba80df047a 0x193c07f811d0afe 0x10425a85ed07aa) (w 0x6844c4851b01de 0x3be042853f0116 0x5a443880df0c21 0x19f46cb811d02ce))))) (q (q (q (q (w 0x2f41ea8297124e 0x3bc4728911140e 0x10430d84f30342 0x2624035808b035a) (w 0x3be042849312f2 0x37a07fcc670c31 0x22c0d08211029e 0x53414b40df810a)) (q (w 0x145428c85cb0556 0x37c03983f3070a 0xf5c32c866b1102 0x17541c187170e1a) (w 0x14fc2bf84410342 0x17b424986190c36 0x25e423e808b096a 0x1ac48888e501de))) (q (q (w 0x22e0428041035a 0x56c07d895117e5 0x4761e183f281bf 0x37c07180030052) (w 0xe2c5858b31140e 0x104011808b06f2 0x2144bc80ef08fa 0x199422086188047)) (q (w 0x3bc23e80230802 0x2144bc81ad00d6 0xc844fe40238082 0x72430985748083) (w 0xb8c4ca406b8b8e 0x1f02042c193031a 0x22e3e98771133a 0x3be2ca8ba91a19)))) (q (q (q (w 0x1192096c9c10f85 0x1d82016c02d0052 0x1272097c7cf0186 0x1abc09cc023022e) (w 0x8c391414b9112 0x53e04b865a829b 0x4340118d031519 0x61e0118ab082bb)) (q (w 0x6b601181a11799 0xa5a0aec31702b9 0x18620f0c2b9033a 0x57c3a442858a06) (w 0xb8e2fb886e8573 0x54a1aec0231145 0x18121bcc023125e 0x8841a7439d857e))) (q (q (w 0x15d414d806a87ab 0x24445d384f301be 0x16542e1850312a2 0xf7e48582fa80d7) (w 0x21121f3c5f710cd 0x17dc43044158bee 0x110606183788833 0x24ea238c47b1221)) (q (w 0x8c54f44938046 0x137601189aa8973 0x3322171c5f305c5 0x68439744df920e) (w 0x33745fa44eb8e82 0x148e011893c8a17 0x201a26fc4df13f9 0x24e2294c5f30bf6)))))))) (q (q (q (q (q (q (q (w 0x30c5c1454d8046 0x15e6011871e8aef 0x308a2c5c0231511 0x166e1988bf1168e) (w 0x167619887b31621 0x35622eac0231459 0x17c46545ed98a2 0x8c0a9405f95fa)) (q (w 0x55e011815682a7 0x552227c023089d 0x8c0a841558046 0x1276011849c82a3) (w 0x114a24dc0230935 0x8c22a44538046 0x1146011845088ab 0x2282250c0230941))) (q (q (w 0x8c47b45ff8046 0x184601189828c1f 0x28aa309c0231465 0x8c36c46198046) (w 0x193e0118a508c37 0x17ba330c0230e49 0x8c38e45ef8046 0x19a601187208ccf)) (q (w 0x227a337c0231499 0x8c38546818046 0x1a1e01186b28d07 0x28a2346c02316b9) (w 0x8c45a468f8046 0x1ace0118ae88d23 0x22e2360c02316a9 0x8c57c46c98046)))) (q (q (q (w 0x1b5e0118a488da7 0x32da36cc0231939 0x8c38746db8046 0x19c601186708dc3) (w 0x33da372c0231981 0x8c29846e78046 0x1ba601189f28a63 0x345a371c0230dc5)) (q (w 0x8c68e47018046 0x1c160118ade8e07 0x24fa385c0231741 0x8c522470f8046) (w 0x1c5601188fc8e27 0x34d238bc023131d 0x8c59d471b8046 0x1c7e0118d0e8e3b))) (q (q (w 0x23a2390c02319c1 0x8c12647238046 0x1c960118d74849b 0x19523a7c0231b21) (w 0x8c6c746558046 0x1e960118d628f2f 0x225a032c02300c9 0x8c35647a98046)) (q (w 0x1c6601187188d5b 0x291a3d7c0231269 0x8c45847b38046 0x1f860d0860e8047) (w 0xdb44e1482580ee 0x114e354845286db 0x72236dc6db0f81 0xc5c14848278b2e))))) (q (q (q (q (w 0x201c40087750fb6 0x21ee499845490e3 0x27da355cb3d0d55 0x6a427448819242) (w 0x225664684e89127 0x225e0a98889194d 0x20c224dc3b50935 0x1efa44cc7c90fc2)) (q (w 0x227e16f82db0be6 0x171a450c07702ad 0x1d12451c2cf182a 0xcc400848a982d2) (w 0x22ae0af87868023 0x27f2458c0e1169d 0x2e9c29648b5896a 0x232608481549173))) (q (q (w 0x55a471c12318e9 0x239603b826184c2 0x239e001800b01c9 0x2e32474c1b10419) (w 0x25402780210362 0x55c0aa8211041e 0x86139863b0cb2 0x692478c1b90cd9)) (q (w 0x841a941a591d2 0x54a010c88f06aa 0x24e05f80f50126 0x23d644786591a29) (w 0x19247bc63b0bdd 0x346c10848fd981a 0x24564a38666920f 0x164248bc1d90cdd)))) (q (q (q (w 0x17e401145918dee 0x24761908cc88047 0x136a43fc22310fd 0x2cac3fc44db847a) (w 0x248612c8c76923f 0x12c245ac3091169 0xfbc67d83450286 0x50e57e825b09e6)) (q (w 0x13941f7cc2507e5 0x175620585d4924f 0x1cca43dc87b02a1 0x42c08d492f82be) (w 0x56c3aa411b822e 0x128635784a09267 0x2aea49ac92f0ee9 0x199427484c100d6))) (q (q (w 0x14a402e89710a06 0x140c33284e901f2 0x1ae02e852912e2 0x24e64b88b070a51) (w 0x1ae4b8847d00d6 0x2aa249dc5fb1421 0x24ec1c08377099a 0x25c4294840107fa)) (q (w 0x24fe2fd8802927b 0x250e3fb840b11e5 0x253629485cf0bf6 0x1cc2a8887907e5) (w 0x22cc4f1820f0a6e 0x1bbe37986ef0cb2 0x2fc42e3828113fd 0x159c2bf89e511da)))))) (q (q (q (q (q (w 0x13b434383b50dde 0x20043ff88f31222 0x73c29485cf0fea 0x17ec28184e9096a) (w 0x24fa343c4e9129a 0x13cc43986871926 0x25c449e84e9099a 0x2b8a343c52900d6)) (q (w 0x2f141f946ef97b6 0x794001805300ae 0x22542e585dd0406 0x13a426a84d10b8e) (w 0x154037405392a2 0xc0c2e385dd0406 0x1ac11c8053066e 0x13a426a84d10d0e))) (q (q (w 0x2f62029c52912e2 0x2724488406f8bf6 0x1bc0c685fb0fea 0x13a4294897100a6) (w 0x14e29489711672 0x135402982d902d5 0x7964b8852909d2 0x101c4a188fb127d)) (q (w 0x24dc4b5823d093a 0x1f0c51b810b0c66 0x1fdc3fc877503ca 0x12d44b8806b0b9e) (w 0xaac29484e909aa 0x24ea029c5fb00a6 0x1ba029c0531272 0x7242e38af70502)))) (q (q (q (w 0x14a42cf84c50bce 0x13a4492866483cb 0x14a428181e50982 0x25c2029c97100a6) (w 0x131602981e5891a 0x25c426089310261 0x14a40298369077a 0x343409f816a8d0f)) (q (w 0x130424384b1159e 0x14c03589710922 0xe0a09fc6870a52 0x1a1e2fd87fd0fea) (w 0x68406386ab08a1 0xa0403782d70f86 0x1142037c9710556 0x68406385130d4e))) (q (q (w 0xa8c05e84da818f 0x146406387c3054e 0x15240378bf70b8a 0x13444b885e70bc6) (w 0x1be20587ff0a52 0x159c37886a918c9 0x102c276806f0afe 0x20042798c93127e)) (q (w 0x1a1c29484690ffe 0x1ac3fb84c5090e 0x17ec3aa813f0ff2 0x14e4b880530922) (w 0x1dd2037c5fb0fb5 0x17ec3fc40c78bf6 0x13162fd8754827f 0x40c0858913027d))))) (q (q (q (q (w 0x17ec3fb44db8a52 0x324c205893e8a93 0x17162a48529027e 0x101c2e283eb0955) (w 0x13cc31a86a508a2 0x152426d80c5144a 0x121c34380c7098a 0x5944b8847d091a)) (q (w 0x14c274846902be 0x2f8a26dc5291262 0x16544a8825719b6 0x1274203894d127e) (w 0x1524512863312d6 0x4fc4b884b50a52 0x16546084257898a 0x101c4a6893f0b8b))) (q (q (w 0x95c062806f0296 0x1314085806b0a92 0x31c09f81e502ca 0x134426a89710d0e) (w 0x136c25a84c1099a 0x14e49e80530a52 0x1d52035cb570259 0xbf42f4406f82ca)) (q (w 0x17602e880a818f 0x40c2b586b10939 0xbfc181812d847a 0x3c0098014827f) (w 0x95e1ae8acc83cb 0x1dc0aa44c58556 0x14a603985fe89b7 0x1a022a4c0530bfd)))) (q (q (q (w 0x1cc2a446878206 0x1e5c44b87e28a93 0x15a437685788d4f 0x1ac64cb86688d57) (w 0x1bce23780c508a1 0x11520aec4b702b9 0x24542eb47978d52 0x225e19b8bc290f3)) (q (w 0x1aca49bc0530299 0x2e7c33349398afe 0x24f60b083429277 0x24fe0b881750a75) (w 0x124a4a1c10b0da5 0x254c0aa494d80a6 0x220e441815292b7 0x54a4b0c32f0605))) (q (q (w 0x278c334496d8206 0x209e5b3882692e3 0x21e629f85f310f1 0x254c67282210aed) (w 0x68469180530fee 0x41c68345778f92 0x20243cf889902aa 0x1dec18e86050f92)) (q (w 0x195c3ad861502b2 0x25a415982b1055a 0x1fdc11083b70422 0x6843cf882d00a6) (w 0x1dee2bb81690f92 0xc740c082ad076d 0x14c3fb8969137e 0x226c33e879f105a))))))) (q (q (q (q (q (q (w 0x18240b382230422 0x254404879f020e 0x84432b861512b6 0x22640678cab0342) (w 0x1dec39c82230aee 0x22646558cf10f92 0x15dc3bd87390446 0x9fc6a240959062)) (q (w 0x15de0588264876f 0xaac3bdc5fb0a99 0x1bbe4fa86ee8f93 0xd7244cc26d0c0d) (w 0x167c332489b80a6 0x328a4b4c4e90bce 0x63c4f049758a7a 0x15fc29e871092f3))) (q (q (w 0x25f645d8bd68e23 0x1c8a4c1c16100a5 0x24542ed49898212 0x84c54d8b988bb7) (w 0xf1c1dd49158422 0x6c0ea89b0931b 0x1a040aa82f90096 0x199c484814d0c2a)) (q (w 0x139433f891083ab 0xd1c187894c89cb 0x114e229814c8cff 0x26c24a6c22f030d) (w 0x6d400c81ed04ee 0x3dc1aa809301ea 0xc442ed401982ae 0x894114839c8127)))) (q (q (q (w 0x320a07bc35306a2 0xc9430241b59606 0x31443d41ed8646 0x102c27686b2844b) (w 0x6600c83508453 0x199a13bc0530d01 0x25c429d432380a6 0x1fbc15a87da864b)) (q (w 0x14ee0858784873b 0x6522edc2210419 0x17cc0a6487b9216 0x175c21a858e92e3) (w 0xd7438683110126 0x263e18581808b1f 0x1d12468c8f711a1 0x301c132499182ca))) (q (q (w 0xc0c1808d9d03c6 0x266e03b87229333 0x183a4cec0ad19f1 0x8f433849a380ee) (w 0x33bc07249a9854a 0xfb452f49ab88fa 0x3fc014816701ca 0x96c0e285271582)) (q (w 0x303414d899504b2 0x8cc620808087db 0x3a4580832d03e2 0xa412983ed065b) (w 0xcb21f6c29b132a 0xa6c4ca802904a6 0x20402c8ac6865b 0x2065ff82331116))))) (q (q (q (q (w 0x204119cb491355 0xcb414d899504a6 0x96c12c802907da 0x1cc05e85fe8103) (w 0x169a040c08100a6 0x3224296837b075a 0x1aaa196c25304b6 0x366435e43ed89da)) (q (w 0x1a2411e857f0ad2 0x171a2d3c25904b6 0xa6c2d386899356 0x4a407245a784b2) (w 0x26d42d3412982ce 0x9640bd81290646 0x169e34383028253 0x315421284370b8d))) (q (q (w 0x1a1e1108a0e886f 0x17a425583d9176d 0x3534595873a8957 0x18ec35280771a46) (w 0x1aae2f785790bfe 0x21b441c8a3f0ed5 0x5a423486ab0be6 0x21e429d86808d57)) (q (w 0x21e4420453b8be6 0x1dc62d453b8a76 0x211c3a4878b1117 0x15fc29d886d1072) (w 0xcbc18486ab0b8e 0x6a4257432f82d2 0x10dc17e8527065e 0x2b041ad8d570a4a)))) (q (q (q (w 0x2f411e85ab180e 0x244ca80d901c2 0x4a412c82530536 0x5dc196432f84b6) (w 0x5de197829b04b6 0x285c26089ef0955 0x38412d825902ee 0x5de19780110252)) (q (w 0x5840bb812b1331 0x96412d832f0022 0x7e42d3401184a6 0x2f40e280070d16) (w 0x4a40088053132a 0x94c14d825b1912 0x15ac04e860882ef 0xb0c4da80490302))) (q (q (w 0x1a042ff831b0ba2 0x1d9424982570646 0x21943d8881b1002 0x14c27e853f0a8e) (w 0xc6e02986b0813b 0x276029809d0ab5 0x81c400876f0a71 0xc8c36a85ff0442)) (q (w 0x14c2ac83f500a6 0x14fc1108800865f 0x27618d809d065e 0x78a038c3db00e1) (w 0xc0c0fac08f03ea 0x157c184874907ea 0x40c11084dd00ee 0x27440386810bfe)))))) (q (q (q (q (q (w 0x5c05e823d0636 0xc401280d91866 0x1464094801100a6 0x94c14d825b1912) (w 0x2d0c583409d82ee 0x13441e141778cca 0x247c3fb431b8982 0x854249832f9006)) (q (w 0xcdc2de80e9039a 0x17a42f186a50612 0x4c41f583d90af2 0xfcc18d84e908d2) (w 0x736029899502ee 0x27221bc4d1112d 0x2f4129825b039a 0x3846198009053e))) (q (q (w 0x4414d8031004a 0x122c07240118252 0xc8438a409d88ee 0x1ffc43187830e82) (w 0x19c420412980a6 0x19e2b5840b1086 0x124a0e6c4dd1005 0x10ec21344ab950a)) (q (w 0x1496110880689a3 0x14ee59284d10b8d 0x3922d3c4871a5d 0x59c44a8c551206) (w 0x4400186891902 0x94c14d825b04b2 0xd6c0e2832c8b7b 0xa6c12d8c890b7a)))) (q (q (q (w 0x130424045bd84a6 0x59c4b480e51222 0x96c2de83311902 0x44007800304b2) (w 0x249a2dec29b132a 0x149c1d2849f11a6 0x225427485dd1222 0x32042d385cb0cca)) (q (w 0x265400780030d12 0xe941f7849e8b4f 0x17464ca83ab0a4e 0x169a345c8e50e81) (w 0x96c129829b0b7a 0x3fa2d3c2590022 0x8ca04ec3e3013a 0x101427440ff8006))) (q (q (w 0x3c001809d01fe 0x2c9c3a4409d932a 0x27443985ff00ee 0x149c0e5835d0dba) (w 0x2f412c832d038a 0x322428c80530022 0x96c2de82530536 0x95a008c0810b4e)) (q (w 0xc84394408190e6 0x3fe05e8152813b 0x8ce3f888c90f15 0x208212cc0bd1351) (w 0x2a443fb432d8baa 0x23c21f1c7550eea 0x269c4ff4527873e 0xed451c45a7837a))))) (q (q (q (q (w 0x1aae16c88f88b7b 0x1ac61cb839b0ab1 0x249a38aca1f054d 0x29046c38a931866) (w 0x2c040c489b710ee 0x18543d2483985aa 0x2ac257814d10ef 0x5a42718c81014e)) (q (w 0xb5453281c111fa 0xa7c01780bd00ca 0xa7e2ca8b46805f 0x186a44ac1d911c9) (w 0x22543c2487b90f6 0x17fa43dc87b0e52 0x21ee43d873100ee 0x22566b488e50e91))) (q (q (w 0x58411e80bd10f5 0x307414f887b912a 0xb544eb82151a8e 0x5a40328ccf017a) (w 0xf7c0a94897805e 0x21ec5cc8d491536 0xf7e0b0823d017a 0x138c1f58c290961)) (q (w 0x16544a88d730d12 0x26540b084f307be 0x3554054806505aa 0x19466782d5112e) (w 0x2452017c02f02d2 0x19421efc20d1976 0x305a344c3df193e 0x268a43dc06508fa)))) (q (q (q (w 0x1a2244bc7311952 0x84a469c7390446 0x19d424186151a9e 0x2a6c6a482f30ce6) (w 0xf7a179c8d30d12 0xc244eb82150a46 0xa9411e819705e6 0xbc153887b02ce)) (q (w 0x148e032816105aa 0x148c339cb99112d 0xb54153819702d2 0xbc43d806502ce) (w 0x148e13f8bf6805f 0x19ca33ac5f71875 0x65c0b3847d05e6 0xcfc15382a5047a))) (q (q (w 0x7041ad8af10612 0xb440b482a70376 0x1a2643b865685e7 0x88c2ab89eb0e85) (w 0xed434483df1a92 0x1b409884af07ca 0x19cc00980a70156 0x11f42738c8111ce)) (q (w 0x3f405e818d0312 0xc2419f85e10bbe 0x7041ad8bf715e2 0x5a40cb81a70376) (w 0x1b6179802f05a2 0xe0c6408c291225 0x6342798d73104e 0x25441d6859506da))))))))) (q (q (q (q (q (q (q (q (w 0x32840e2835b067e 0x1b46678c1d0152 0x1b6168818b05e6 0x62c0dd893d06b5) (w 0x225207ec2d10312 0xd0c4eb82150be6 0x2f40c5818902c2 0x1b401780fd054e)) (q (w 0x21fa036c2d102d2 0x88c4cd40fd9a66 0x5843c481091a66 0x1b42fb87ef0e8e) (w 0x1e22036c169005e 0x195c30a88c91306 0x1fbc3a380fd00ee 0x3f60b4802f0bee))) (q (q (w 0x30c46508d5b12a1 0x1b40b482d50676 0x16846a2406d81fa 0x1dc6b4872281fb) (w 0x88c0b0878b0212 0x17cc03687f10e92 0x254a017c02f02d2 0x266a036c07701e2)) (q (w 0x32bc43240f18212 0x70612c86808377 0x22dc12cc4c10255 0x7dc4be85e915fa) (w 0x102c11242f383be 0x1da4435883700ee 0x249c1c285f70e8e 0x222c41b42258206)))) (q (q (q (w 0x17dc3a3878910d6 0x267411289fb0afe 0x8f40b082e3082a 0x13040c1844a844b) (w 0xa6c63e8a01044a 0xbcc58888cb158e 0xb4c198894f02c2 0xb4433a84f3086e)) (q (w 0x19417181690676 0x60c0da8ac08307 0xb8c0b483310676 0xa9a032c02f00ca) (w 0xb5466781838022 0x89616a8662836b 0x2b040fd81f11071 0xb5400882251afa))) (q (q (w 0x8960178065036a 0x264c3d58331087d 0x6d416a822512aa 0x27e2112c02f00ca) (w 0x11f464088e7014e 0x31e44aa82a51292 0x59c0da822504b6 0xbe017806505aa)) (q (w 0x19601980311245 0x95a015c02b1abd 0x7cc44640a780a6 0x31444ab41b59242) (w 0x96c4d781f30b4e 0x289a0f9c281037a 0x8960bc817d06d6 0x2c49081b503c5))))) (q (q (q (q (w 0xaa40f98afc85a3 0x6fa0f9c25b054a 0x2a5a168c00505a2 0xb5667d82d38952) (w 0xcdc11d85c108ca 0xdac52b81f305a2 0x1c0158065144e 0x6f42ba82830a0e)) (q (w 0x8ee12d82a9054a 0x289c1b58a5705a9 0x19412d85750a0e 0x135c69042d58056) (w 0xb9c61380db0bd2 0xb54458841b0b82 0x19411d88cb1916 0xaa40de81f305a2))) (q (q (w 0x15d41418507144e 0xbc0df825b054a 0xb4c69040db89e6 0x96c52b80650056) (w 0x6f62798a2706d6 0x1640dfc45d152d 0x6f40c280e500c2 0x295c623836b05b2)) (q (w 0xb442798a65144e 0xcd440a81910312 0xbc0c7833704b6 0x62c0d58b14830b) (w 0xdac07d8cf4837b 0xb44072817d144e 0x96c06d82d1069a 0x8ee4418cc883e7)))) (q (q (q (w 0x15d422e8507152d 0xd140b984f3144e 0x3c08f806100b2 0x96c0de8185005e) (w 0x243208fc0db03e6 0x14c081811f0476 0x36c05e82d1005e 0x6fc072411f8612)) (q (w 0x5cc06e814282e7 0x289c2ba8a570a0e 0x16c031800f09e6 0xbc08f89af044a) (w 0x6f406d818505a2 0x236c3fb405b84b6 0x141c169411f8eaa 0x289c2ba8a5719f6))) (q (q (w 0xb4412d84f3135a 0xac03280090006 0xae06d805b01c2 0x40c05e802f04ed) (w 0xae06d802b15fa 0x47a02dc6851449 0xb6408180530a9a 0xbc1808a650556)) (q (w 0x18bc3fc40658312 0x20043ff87f71006 0x47e029854c81b7 0x12cc0e783b50e09) (w 0x15b42038a990606 0x15e431d86ed01b6 0x1fdc40184ed0bde 0x47c40087ff0eaa)))))) (q (q (q (q (q (w 0xbc02982ab05b2 0x200a0a1c02b047a 0x14c40087ff07da 0x616098896882e7) (w 0x132458441bd8982 0x7ce0c78bdc837f 0x34a2112cbcf0a9e 0xa8a11dc37b0b3e)) (q (w 0x2c1f841838306 0x69c16b818284b7 0xb4e2828c8a84ef 0x29ea076c47501d9) (w 0x17d456d42d586fe 0xcd62fd8cc885e7 0x8ea19dc89f00a5 0x1404044423b8702))) (q (q (w 0xd0e1f083948113 0x24721a6c00506ad 0x17e436243578bf6 0xdc61bd8370872b) (w 0x152a1d6c5f309bd 0x17cc3a74225844a 0xf962fb871887bf 0x102206fc49101bd)) (q (w 0xcdc37743ed86c6 0x9362fb824c87e3 0x10261a3805306a5 0x8ea19dc33b05c5) (w 0x17dc392423b86ee 0x105602986ac86ef 0x24a1b8c38106e1 0xb3c49540938bea)))) (q (q (q (w 0xfc60c783f0859f 0x1152126c5ab0499 0x146c453444b870a 0x115e22b84e88953) (w 0x28ba264c99f12a9 0x1fba26bc8c90212 0x137e2fb87890212 0x55a2abc5f70e8d)) (q (w 0x253c31045a7817a 0x17dc3c445df8662 0x17d62fb87ee8bc3 0x1e2a2fcc1970305) (w 0x19c4bf45fb8be6 0x18864ee80e880cf 0x19ce24e86af02a9 0x19d63a982c70fdd))) (q (q (w 0x1a1636c8d8302a9 0x107e20f825f0af9 0x942344c0c30bfd 0xa6414b86ad84d6) (w 0x1b1606181568d5f 0x23321cec39d0f81 0x7fc53846d9911e 0xad417941ff9a1a)) (q (w 0x1fc238cc8450ddf 0x1c964c087730642 0x117a3a7c99d07dd 0x3e6223805d01f2) (w 0x20562588bbb0965 0x252413c0d30fa1 0x1f5a0a4c149005e 0x33ba41cc7d114ea))))) (q (q (q (q (w 0x3cc22a487785b2 0x155a079c40b0e6e 0x2744433487b80ee 0x2012441c8010fa6) (w 0x222e02987ff165e 0x1ee441188af10cd 0x13ec28d851f0a3a 0x14b244ac55f0aba)) (q (w 0x27b4359437386e6 0x52c36d48978816 0x59c0b48cab03e6 0x85444b8053005e) (w 0x111c0f881f903f6 0x764345414b8816 0x59c0b488270db6 0x102c029802f027e))) (q (q (w 0x237c18187e8827f 0x15fc09f85d50206 0x8540a584ed0bca 0x12d40f881f903f6) (w 0x2fb45b684c109aa 0x1faa09fc1f903f6 0x52e081810d0606 0x5a431d81f30e41)) (q (w 0x1274029802f0d6e 0x4fc3c2814b0baa 0x2fb426a81f10816 0x12d426081f903f6) (w 0x209439d413f96da 0xbc11887cb1056 0x1fe20a5c21500a6 0x22943ae81670d82)))) (q (q (q (w 0x16fc0c1468b8efa 0x1a2c3f185e515c6 0x18ec4598513032e 0x8540a585ef0cd2) (w 0x111c28c81f1031e 0x13540fc81fb17da 0x4fc420883f09da 0x21f209fcb6d0982)) (q (w 0x59449b87670216 0x32bc36d414b8462 0x1d14017816703e6 0x7c410a814b0472) (w 0x13543c384c11086 0x7ec5f6886516da 0x20d209fc13f03f2 0x65c37542399576))) (q (q (w 0x16fc17f8183047a 0x2542f284ed0afe 0x14640a488311066 0xe9409f82391576) (w 0x6440c483731222 0x7ec5f684cd03e2 0x4fe5b684c103f2 0x8540a581bb0e89)) (q (w 0x13543c384c11086 0x7e40fd8bed16da 0x14c26285ca8297 0xbc0f941bb9006) (w 0x8540a587ed0376 0x7e40fd8bed03e2 0x1a8c22a414b827e 0x8e609f8b3e8377))))))) (q (q (q (q (q (q (w 0x135410a82570ee9 0x172c155805316da 0x4342ea4373827e 0x95c3fc4455896a) (w 0x172c155837308aa 0x4fc10a823900a6 0x8e65b684c10296 0x40c3fc805300b5)) (q (w 0x8543f1875d0606 0x7e45b684c103e2 0x172c155802f0d56 0x42c2ea405b827e) (w 0x14c5b684b500b6 0x102c096405b805e 0x1dcc3be830305fe 0x135425a81f100b6))) (q (q (w 0x2db42f2857f0982 0x1dca02dc1f903f6 0x7c40f9412d83e6 0xdce0fc81fb17da) (w 0x8c42f7863b0459 0x130410a82570fb6 0x16c5b684d506e6 0x42c03b8672845b)) (q (w 0x8b402982310e62 0x4b42058373096a 0x2db426a81fb17da 0x33f402d81f903e2) (w 0x7cc3f1412d827e 0x52c11c805b025a 0x7e40fd8bed03e2 0x1fda02dcb6d0982)))) (q (q (q (w 0xaac04a802f014e 0x4fc10a805b0b96 0x7ec0c88bed07f2 0x2db426084cd03f2) (w 0x1fd43fe891080b7 0x1e043bc8910814f 0x224429412d89aa 0x4fe64d8d828113)) (q (w 0x1a9a0a5c5950391 0x76438941c98c2a 0x8b669687ca83f3 0x202c41080671275) (w 0x14c19189b5030a 0x1344518802f047a 0x2bdc2bf84370322 0x7dc17f801116e2))) (q (q (w 0x6f2033c3370bd2 0x10dc0c88067124a 0x2a142ae4067866e 0xfd40298173080a) (w 0xbc0298669132e 0xbfc11e853d0afe 0x13a419b85e903ee 0x63c57b806713b6)) (q (w 0x256c2ea82cc80cf 0xe9c2e1808f0da2 0x3c1f789111796 0x1464690812b133a) (w 0x265c06d82210ab6 0x15e433486150dda 0xbc0298191029a 0x8040fd85dd096a))))) (q (q (q (q (w 0xc0c17f823d0206 0x14f40fb833716e2 0x61603384d50982 0xe8c07c845b0e9d) (w 0x109c21b8191030a 0x2dc418182ff099a 0x135426081f7066e 0xcb4405418580ce)) (q (w 0x138433280f9101e 0xc0c2138103030a 0x14c0c881f716e2 0x133425a8337005e) (w 0x20620c2c0670982 0x17440e88210452 0x6f62708665101e 0x14b41d285d10239))) (q (q (w 0x23d415580730b96 0x130401780531b2e 0x60a08ec221111e 0x4c42e080090356) (w 0x5ca0fdc1910312 0x1942f7823d023a 0x6241a684d101f2 0x1334260857f037a)) (q (w 0x644017805300ce 0x6145eb85e503f6 0x47621b8337031e 0x4426880f900c9) (w 0x17940fd811d036a 0x6440c7818517ae 0x19c2608337086e 0x17a426a82588023)))) (q (q (q (w 0x17c57e82d103ee 0x19619b80111196 0x624033c52b09c9 0xa9c39680330322) (w 0xbc5f683af0012 0xc4012806681f3 0x2fb40c8818901f2 0x1dc30940678012)) (q (w 0x3e63b882bb0186 0x164208ec1691559 0x16e431285f10aca 0x9bc28680b70b76) (w 0x241407a82970862 0x18d404f88910c4e 0x3e408e8157154a 0x11bc06181690e52))) (q (q (w 0x1e0c01787710576 0x27c03b8976813f 0x27e0b4872908de 0x1dd205bcd5d0a21) (w 0xaec1638771005e 0x33466640f98e96 0xf1c1e88534819b 0x6e40d88512823b)) (q (w 0x140c14085ec830b 0x6d668689510296 0x1fa20dcc8eb0b8d 0x1f4a0dec7eb09da) (w 0x76446341fb97de 0x2bdc1ec854e8403 0x19340ee42298bc6 0x8e620d8ab68463)))))) (q (q (q (q (q (w 0x21ca0dac1ff0369 0x146c69e41ff880a 0x10e0e5804284b3 0xfd42a989bb07e5) (w 0x76c2a083ec8397 0x314382853508a2 0x1aac1f98755076a 0x5c3ca87fb080a)) (q (w 0xe6c0a686a90fee 0x146428d88050d22 0xcc45981971856 0x13b4029866913c6) (w 0x1fc01788011006 0x112449c85c28067 0x146c402803308d2 0x65c61586910a32))) (q (q (w 0x200c40084ed0fee 0xbc02986691166 0x941d988928067 0xaa43fc84050062) (w 0x5cc2b3823d0816 0x1fd43fe85c30afe 0x200c3ff880109da 0x164a137c469005e)) (q (w 0xed43068a390df2 0x100c5ec83f303ce 0x9c4219828513ca 0x1124359856d0afe) (w 0x30ac288819b070a 0x16ac451826f0a32 0x13b403f87950ff6 0x22cc40187ff1002)))) (q (q (q (w 0x199c4da866913c6 0x66e234802f00a6 0x66c402846f00dd 0x23cc533419b805e) (w 0x2f4595832f037e 0x15fc2c082a7100e 0x1ffc1bb889d0556 0x1fdc401835d0dfa)) (q (w 0x2052137c02f00a6 0x36c17e88070b7a 0x314c11e814300ca 0xa9c56a82a905ae) (w 0x1ffc40084ed0ffa 0x304a0a1c02f1006 0xfcc1da83eb1472 0x2f40188b2b065e))) (q (q (w 0x9bc40284050286 0x278c4da80330336 0x53433486670d52 0x200c40087ff09da) (w 0x243403f87fd00a6 0x1dd2019c02f0fee 0x1d54452814382be 0x53430a87db01b2)) (q (w 0x50a0cdc02f00a6 0xaa411e89170212 0x1f6c02988010336 0xbc3fb802b005e) (w 0x201c03385e88287 0x57c0b2807103fa 0x14e4047853d0a7e 0x19a438589e3042a))))) (q (q (q (q (w 0x287c1da880103b2 0x10140a18197004e 0xac3ed807f00a6 0xbc4868033005e) (w 0x76443f87328067 0xbc02986690906 0x19e01788010fb6 0x1c6399810309b5)) (q (w 0x1a445ca858911e5 0x1fcc3fd85ff089a 0x125c017840d00a6 0x74c0ed84af00ee) (w 0x15b40b98705080e 0x27e440a823d076a 0x24dc30a873300e2 0x13b40298667136a))) (q (q (w 0x19c01588030ffe 0xbc40087f70066 0x26c065815080e3 0x9c403b83b90002) (w 0x36c3fc840b0d66 0x26d43ff84ed00e2 0x24dc33386150d6a 0x14c144802b1006)) (q (w 0x243400b87950fe6 0xcc03382e90e66 0xce01788010fee 0x14e4382853f10c5) (w 0x7bc31e83ba80cf 0x1e0a038c4fd0796 0x13e427681a5063a 0x5bc0d880710a6e)))) (q (q (q (w 0x1964107870b009a 0x9cc33489e30bde 0x1d041e6808c80e3 0x6140db898d0776) (w 0x103430589b30d36 0x8f42b4856d09fe 0x73c29981db05fe 0x19a4459807102e2)) (q (w 0x95c1398667136a 0x1c61b084930612 0x1d14046c0770041 0x1c442887b501b7) (w 0x36a038c5ef06c2 0x103432e40db903e 0x6140e789b305fe 0x19a445984ed0e0a))) (q (q (w 0x1d040a1c667136a 0x17bc06d84db0e6a 0xc2412b827312b6 0x19a44f1893f0926) (w 0x48c4ad8071125a 0x19a44f184970206 0x6940a180da80e3 0x79c4a984fd06ca)) (q (w 0x78c1078539064a 0x9cc1848303039e 0x196414482570926 0x19a44f1893f0bde) (w 0x20541da802f00a6 0x5c029828900e2 0xcc49b86150c3e 0xcc110802b005e)))))))) (q (q (q (q (q (q (w 0x23610f808c80e3 0x206c42687b10e86 0xbc02985ef00e2 0x11142e440718066) (w 0x36401d82d90202 0x17bc15586d88287 0xf44708025054e 0x9601780530076)) (q (w 0x225429a85530a21 0x28943b1403d89da 0x74c01e419b9062 0x22cc1ae86dd00ce) (w 0x1d9201ec66913c6 0x1d9a033c833144a 0xf40d8c835144a 0x1254215819b00ce))) (q (q (w 0xc0c253810309d2 0xbc029814d0c2a 0x7d201ec221076a 0x72c61541b79b3a) (w 0x65c63d81e7112a 0xe141c0842b006a 0xd7436e803d092a 0x88433489e31166)) (q (w 0x13b438a84a709d2 0x40c0cd80670362 0x14c0a686150606 0x4c201ec02b005e) (w 0x13b451c803d10b6 0x19c25384e90362 0x9cc18181030336 0x185400484dd0612)))) (q (q (q (w 0x14c33489e3029a 0x1c541da802b005e 0x2334012807f0556 0xbc02985ef111e) (w 0xc244b68302807b 0x53430a80bd09ba 0x188a0e5c02f00a6 0x6c42768c2b1472)) (q (w 0xc0c081819b00ce 0xa9433184dd0612 0xed41c68035032e 0x6dc0e58715007a) (w 0x940b288cd0556 0x223c0a6861500fe 0x19a44f188b30bde 0x57c015802f00a6))) (q (q (w 0x1c4202802b160a 0x28f426e40258066 0xc843c14035836e 0xc438a403d90c6) (w 0x276c274406787e6 0xa8c129831b0452 0x24c4310419b8006 0x2994015831b0022)) (q (w 0xc0cd81a70023 0x66e03f80670056 0x19c0cd82770021 0x1c403f84050556) (w 0x140128003000a 0xbc08f40118006 0xc0198011004b 0x21240464011800a))))) (q (q (q (q (w 0x1c63a088170f5a 0x20ec4288c491059 0x20208fc4ff09f2 0x14019802f00a6) (w 0x232040c2ab0006 0xcc39c88090f3e 0x47c2f78003000a 0xbc0298667136a)) (q (w 0x1c520cdc02b0022 0x1d0a033c0670052 0x820d8c7410c5e 0x18bc03b881b0f62) (w 0x1cea038c0710362 0x1c43d1880d011a 0xcc542819b00a6 0x47c2f78003000a))) (q (q (w 0xbc0298667136a 0x36a038c02b0022 0xcc54280710f6a 0x47c2f78003000a) (w 0xbc0298667136a 0x2a02038c0110056 0x1c60408071047a 0x20643084730ec5)) (q (w 0x14c2f7888f198e 0xc0028033005e 0x211463287688337 0x1a720d8c83710d6) (w 0x22741c383d10b06 0x1cdc11083e517f2 0x1d743ad87570ece 0x1aa404181b10336)))) (q (q (q (w 0xd7437e86dd126e 0x1c433389b5023e 0x442f7888f0102 0x14019802f00a6) (w 0xf4434e419b8006 0x11ac11083e517f2 0x11cc3ad875708da 0x4287856c8363)) (q (w 0x3cc0248111198a 0x289401082730586 0x102c11084dd1b2e 0x21ac42287b90ed2) (w 0x66c0d888371046 0xcc00b82890102 0x20c1748003000a 0x223c49b86a90c2a))) (q (q (w 0xd7436e85ef0cb2 0x14c33389b5023e 0xac0388011005e 0x50a00bc07102ca) (w 0xffc462852d0916 0x1fc4ca81b70806 0x24001803b04ee 0x564095403b85b2)) (q (w 0x1c33183370606 0xa94129803b132a 0x36416c8c790306 0x1c40088003000a) (w 0x2a52003c01704ee 0xfcc01a83c307de 0x2fdc19b859f118a 0x1401980090cc6)))))) (q (q (q (q (w 0x296c038807f0006 0x31ec0138c790022 0x5c13b8a650306 0x140128032804f) (w 0x9e01382ab0006 0x1aa4281846918c9 0x1d8451d8bd1126e 0x141c0c8882f107a)) (q (w 0xbc01381930a02 0x1c00b82770022 0x211c08b866e800f 0x17ba008c1871ad2) (w 0x32a43404027811a 0xee1558024806b 0x1c616c80d90549 0x13a40ad83d709b1))) (q (q (w 0x2ebc58e86650e2a 0x1c427a8c0f1af2 0xb646778491132a 0x1c6004800501b2) (w 0x1fe27483d70785 0x20600486650006 0x57c0a283090955 0xd2041c02f00a6)) (q (w 0x20c392813f0ce2 0x12340988b1907b6 0xbc029823d0102 0x2ec00180330266) (w 0x1994033800500e2 0x165460d80090a0e 0x142cb84230b32 0xc00280330076)))) (q (w 0x142118c11006b 0xdec24382848103 0x1e9201ac0350102 0x20630a813f02be) (w 0x20e02989370d02 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,117660295028871),(6,1026919682631073931),(8,623987673119765947749524455472),(10,657604719695413264),(11,1117010367882911879),(12,29233222134318968871025431756740292259702395551754),(16,1072094763337013074250898358286),(17,9335043359741414219832),(18,12281454648),(19,4722816879120628334609),(21,16308986039),(22,118761685377159),(23,1581239),(25,963870935370252352),(26,75264598370532867962232967),(27,3122383375952297372136621685297776514333548554),(28,82209907541635740163252238),(29,12416639041),(30,1134992874849968189),(32,14020088504802727174173),(33,128102769434758),(41,1572993),(45,1139547609419358381),(46,14497112150),(47,1094478076094898315),(50,139100771770541),(51,936859785516998791),(53,1116998272919207993),(54,9150548914452743004175),(55,105562847576088),(56,9187460435692987031687),(63,981903479982874762),(64,1932164099391840278),(65,119859653853206),(66,1121522214183026840),(68,139103590596722),(69,94907539848284712645083162),(70,130870942790162728790278161),(73,563009333223759931),(74,14362787926),(78,5756032738067560767504),(79,7121145840520048902169),(80,127242468005662085500534803),(83,1139532215182950464),(90,2028404386284037923462673126735878),(91,7261360160768999016161786257309768),(99,9335115471767922434203),(102,11437373171306787553299),(107,1089991520709730443),(109,8782882564886239803697068381700130),(111,75264598384045866873987223),(115,117659959230615),(116,1026919683100868776),(118,119311441690744),(119,76473745663669672883962008),(120,265738769112735761),(123,7870367246532081557997141132328977),(124,702645112874147868),(126,139104932602037),(127,19194372122),(140,122407096840672632358789126),(141,7084400972809869197339),(142,1630361895557537869),(143,1666464917665529957),(148,9298023790049640628246),(150,139103053611036),(151,125906296438807),(152,1121521666105114818),(156,1558296054712647739),(159,119859250954267),(164,14362820694),(165,1139547611231617193),(166,3506304),(167,282280554095039643588122443799),(168,157231907782670),(169,19193348118),(170,19193348110),(171,19193315342),(174,8965694149300729634845),(182,80273610948643),(185,1089976670725079090),(187,1139547610224926914),(188,873792345753075846),(189,873796743799586950),(190,124804368777350),(191,111234457636805684796825645),(192,14905419600110310195234),(193,1121499123901980838),(194,1612345298024603689),(195,68723839295536),(202,1414199006430904349),(209,1089990971020722311),(210,50180425894265383714990096123265630242),(212,1026942225773822146),(213,11275657350),(214,576517380843585550),(218,1139547611231650008),(220,75264635376617605148655798),(221,1562796904956870678),(222,102262299713594),(223,1139543761330290893),(224,6789226048229694988314),(228,1932164099392897046),(230,133053792796732),(234,174242352316368503129464844244816872292370),(238,10994736881380184383498),(240,11437526317883373985814),(241,11544125578),(242,107212048482320),(246,117270416639030957860732957),(249,9335142475223409205418),(252,576519580202524698),(253,100063276458038),(255,14027325489),(256,11142315362309506523184),(274,1090001415643291830),(278,981886985562406939),(280,14905446625006609326090),(281,10552672619533012271118),(282,105565532856492),(284,1094495120403849351),(285,1139547609620979900),(294,1135040155125219384),(295,11289920813158069854226),(296,282270278373146871828672757766),(299,70373106712624),(300,13208413755560050876471),(301,1139531114798833811),(304,26391097819150),(305,1089973376620331187),(306,1089971177462849682),(307,1089973376486105234),(322,136905573990600),(328,1414189110893436978),(335,1139547611231387825),(336,824256598410469415),(348,138549002207248),(352,8154447284910452949134),(357,2028399433919380983149711151349784),(359,1139547607204798632),(361,130304208887976),(362,16980533461),(366,1121529912375025817),(369,16913465473),(376,7505387856700126030729720984199195),(377,1441220604597854264),(393,11585118260682304167978),(394,111060204527687),(397,139103053635722),(401,3408064),(402,576519582752784426),(404,2515266397298923014271456770277404),(410,21475369020),(413,138550881648769),(417,1090001416650145997),(421,52174511276858908223245567086349860904),(422,102816619348115),(427,175930249584669),(428,16711983319),(430,3383424),(438,16376553667),(440,136905506873557),(443,66527366414392),(444,252231818252861462),(452,1468220762355195910),(455,136903627563143),(457,117661167575174),(458,1441218405574451217),(462,9150449853955188408377),(464,7416487436222070923322),(465,8412710711340798935190),(469,136903225057464),(470,563008783467946044),(471,1116998273120706712),(472,869297544769151130),(475,139101174407347),(477,1486237360156401674),(481,119860459298954),(484,1630361895557636173),(490,1441222253865304120),(494,8412701700842472407194),(495,68727262240860),(497,86446092173686434242977856),(498,66527366348848),(499,16644055146),(501,1121521666239439051),(503,995409880146993294),(504,76473708765659781815255213),(507,14942313105852398583825),(516,175926223011888),(522,1089976667638071334),(524,16644055142),(527,1094498968694907027),(529,981902380739747986),(530,1089988771796639890),(531,1089990970819895442),(532,1089990970954113170),(535,921139219441970303187357696050),(539,139101979762861),(542,1026942225639678146),(543,9298280542510085734567),(544,252231818252861465),(549,1540340479806816278),(551,1540279456911474758),(552,1540279456911474710),(553,576509136654090262),(555,9335147001365575434434),(560,972895731106144403),(568,9335079443522672844994),(571,9187505488733838868674),(572,8412692696941886718105),(576,1121529362753708233),(577,3481903),(580,1026940025743884441),(581,9187505488733100589209),(585,70373106745392),(588,111829881506892948152139803),(589,1558357077675171922),(590,1558296054712647706),(591,76472970648196653763477643),(592,1292583126337929242),(596,38690090803652565368356889),(598,990912328639291546),(604,70373106745400),(612,74960522101592658541912216),(615,1026942224498704541),(616,1103514964244193426),(619,270248416054059022),(621,19193348113),(622,532540),(623,1116994972639305755),(626,76473118406817720896602248),(629,100065222123536),(631,4125806661722910743014263376384913609589063714),(632,194621209362531),(633,227),(641,16711983320),(645,7969961829223347151000),(657,1121497474433179815),(658,138551351017521),(659,297137347494756763937762803746),(660,9597616150),(662,15638003880),(664,63145347830456800377835441619514777626),(669,9187568539678109270162),(676,12886073366),(677,16913375436),(678,8590467128),(679,15906472108),(683,136349106577424),(695,1378133375638200343),(699,1089987120515678387),(700,3440768),(709,66524816007216),(710,1139531116342124698),(711,7545373322991838050063339166851124),(713,13724936103172250435636),(717,76473708774670279739097240),(718,76472601740338977031028882),(722,9335169515515353694236),(723,19194372110),(724,1135043461982617780),(738,139104933011666),(745,757653760826863226768471777298),(749,166030618214438),(751,9334921798841533825192),(752,136349911883804),(759,3539072),(762,136351925149754),(764,1121499123901980711),(765,138548935139356),(766,14351864145614343323654),(767,8590114830),(768,14499438098204019736582),(769,14647012050793696149510),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(772,14942159955973048975366),(773,15089733908562725388294),(774,15089887040847405711394),(775,26390829383694),(776,68723839205405),(777,252231819058135054),(778,3514655),(779,3547451),(780,563016481593032760),(781,157234122432534),(782,3481873),(785,138555109113961),(787,3449113),(788,3514649),(789,3547417),(790,3416349),(792,3383583),(796,1121530462063755417),(797,3547423),(799,14794739135668052885538),(800,3187043),(801,1914089222441812010),(802,3186987),(803,120960977158283),(804,14942313105852063088706),(805,80273610948709),(807,576491542320398358),(810,23092294500366),(812,3547439),(813,282280554095039643588122443794),(816,4612231017761222754369),(818,125358554357954),(819,3408000),(820,3473536),(821,3547447),(822,297137347494716228791800496162),(823,576493191252230170),(824,576493741612089370),(826,9150422813657874776121),(827,14020088512500852293692),(829,80273610948710),(831,35738087718941),(832,8590147606),(833,7708172398800220013494626989596701),(834,1288149352678916110),(835,1657393389530382401),(836,70372435369998),(838,562985691509047338),(839,68726658236496),(840,4722884455657577693222),(841,15052993570294320398402),(843,1837515931799576582),(848,3383639),(850,3449175),(851,1288149352678916118),(852,3514711),(853,136904768413849),(854,282270278373169389826809610246),(855,51509897194785923004818461721001803782),(856,1657395038864875591),(857,576524531696156754),(858,3514715),(860,247616118703174372530829410332),(862,80273610948714),(863,11806479192865622130736),(865,34458149440700617502900239),(866,157233853964302),(867,1026940026482163906),(868,66528238952536),(869,3449191),(870,100617260548230),(873,157233853972505),(874,3416427),(875,576529479565672540),(877,6863008534124682494000),(879,13651153631026661179442),(880,563016481593065532),(881,68726658039856),(882,3473533),(883,68726658187306),(884,576519580202524722),(886,3449203),(887,11806479223652350386231),(889,1540297598853333017),(893,157236001693722),(896,8389140539),(897,2596457944502815885660049914544162),(900,122408203798455938494070850),(901,70371965747238),(903,576517380843634702),(904,931042139757982528364947710013),(905,576493741612023834),(907,576496490189602833),(908,792356586586802898517442912311),(909,8120705079),(910,252231819058159630),(911,4722884429816101527578),(912,1288149352678817898),(913,26391097851918),(914,1135009371148263485),(923,12618090910408166268998),(927,810742502202146832),(951,114362498007115),(957,532536),(967,601707171482019217629267410998),(969,837749804301860922),(971,1932092074401251350),(973,11806492703664504242205),(974,9003105606939157643476),(976,963869287847886934),(978,1288149352678817814),(980,70373106712593),(981,103366643826860),(983,396364600662245398),(985,70374851567638),(987,14161502355),(989,114362766442567),(991,1135006073687965820),(996,1515585),(1008,463901001410330638),(1044,1134987379708313724),(1045,981902378725490711),(1052,13577920631020624199728),(1080,94909974863554933334474802),(1081,12886081585),(1082,196819561537603),(1083,136905573720217),(1084,68727262240828),(1085,136349106577423),(1087,20267221009),(1088,120409610993820),(1089,96723216019022086518161456),(1090,2029367051181713702926),(1091,9150404801458388541468),(1092,157236270161942),(1093,13577920636516303372336),(1094,103366643605651),(1095,3547457),(1096,3449209),(1100,2312442301262406305528384630046738),(1101,3383488),(1104,19193315345),(1105,1121515066753458342),(1106,1288077326143430681),(1107,38690090808156164995727385),(1108,133053859905552),(1109,133050638680092),(1110,3383611),(1112,118761685704839),(1113,3481959),(1114,1711489367120257131),(1116,128107534418070),(1117,139104060121269),(1118,1094495670428688586),(1119,118211594076295),(1120,105560834596928),(1121,864793390217691179),(1122,1026937277300359313),(1123,1360143716006101034),(1124,157234122432526),(1127,116010826260627),(1128,70374851567630),(1130,1360145915297792014),(1131,8965991420966902775942),(1132,11437526296992653131814),(1134,9298276039463032791218),(1137,68916852234211894783967389),(1138,26391097819153),(1139,117657945956491),(1140,1360118426768850985),(1142,139104596893867),(1143,38688024574646132289126426),(1145,995401079087382592),(1146,130872972157224903070056462),(1147,2351232),(1149,1139547611231568050),(1151,950362888019001491),(1152,963850593868234838),(1154,3449143),(1155,6125535308260114531255149096427534),(1156,3416379),(1157,2580767),(1158,864771402066083904),(1159,1026942225773895874),(1160,1139536064882999490),(1161,139102919434394),(1163,576519580135342106),(1164,1396217593001721878),(1165,2312442299146564760276648040136722),(1170,14765744323),(1172,133605830647955),(1175,105563652882448),(1176,16980418780),(1177,105563652882456),(1178,105557411463184),(1179,3506368),(1181,576524531696025650),(1184,139104932503731),(1185,1288079524898250777),(1186,9335079443522806939842),(1187,3416445),(1189,1121530459983323305),(1190,68723839295505),(1191,16980418748),(1192,1139547611231617208),(1196,1139516821147631770),(1198,76473561092630749182853276),(1199,14430003350),(1200,869297543829495962),(1201,18136064257745605194104854),(1202,1139547611231699122),(1203,103366643630131),(1205,3416411),(1207,1139547611231748312),(1208,3506301),(1209,136904768676024),(1210,1139544859096866925),(1212,139104932561077),(1213,120960977617035),(1218,837755299443515453),(1219,1134992875118403645),(1220,265738769112735758),(1221,1612355193964904486),(1223,1000285777286429109445917474850),(1224,133051175550992),(1226,16711983288),(1227,3481969),(1231,1116994424628682904),(1232,119858981978151),(1234,103366642786347),(1241,264949393987766173110248816646),(1242,3416435),(1243,869297544030929050),(1244,1116998267818156087),(1246,828762947891413043),(1250,9335169527061367455961),(1251,990912329109119178),(1254,1612345298024710199),(1260,76472970792326687528386754),(1261,1117027414004408500),(1263,990912328639144083),(1265,3481963),(1267,76473708765686722736128212),(1268,11585073225236054728730),(1276,102816283836554),(1277,1139544860908855483),(1278,1711436585058926652),(1281,7084252354570109820987),(1282,118761685852310),(1283,14430052502),(1284,1094495120471548054),(1285,133605831188693),(1287,1657393389530382384),(1290,1094498968963555482),(1291,139104597270716),(1292,118211594494102),(1293,100065222246415),(1296,120410617782426),(1298,157236001456153),(1304,136903627784342),(1308,1630371791766306890),(1309,1099011914909311159),(1317,14765719633),(1321,84122237223046),(1322,118761685926023),(1326,1121530462936424648),(1330,101167352135848),(1331,139104597278924),(1332,15906570445),(1333,1612355193965133894),(1335,1396163716999209010),(1337,15638003879),(1338,1657391190574424112),(1339,9298276039463033012434),(1340,986403780672577675),(1342,9335151509363786055874),(1343,175926222970905),(1346,9664208945),(1347,123617277192009961460531234),(1351,145657470096019569166547312004427082432546),(1353,1139540462862344379),(1357,79168797024299),(1358,1121529912576630989),(1365,120960977551387),(1366,85771570872335),(1369,1558314196654506013),(1373,8929206035155875692742),(1374,1139544311555875029),(1375,972895730301067417),(1376,1139516821147680944),(1379,1139516821147566234),(1380,8929066404872709161106),(1383,8929215044004330766538),(1384,846779546229678251),(1387,1441253594174595120),(1390,1441220604597854256),(1392,1139547609687875765),(1393,8929070911221921120426),(1402,1094498968963309715),(1405,130306826453197),(1407,1441220608355999797),(1411,139104932790485),(1413,1089990971088363721),(1414,15089887047994768236578),(1416,1139516821147631786),(1417,157236001693710),(1419,2434178864865653283477311055216692),(1422,1121529913046376658),(1423,1121529913046393045),(1425,851282596369686674),(1428,9335169527058145902764),(1429,12618090910408166268950),(1430,12765709912188457246749),(1432,1094493471136882835),(1433,1094495120471548105),(1434,114362766901263),(1442,8117553796211801292946),(1443,139104597016753),(1448,2150183023526277184971203076702218),(1449,118210788794518),(1453,14315123796898967068706),(1456,14905419607257672720418),(1457,102816485294234),(1458,74960116241692341310070841),(1459,133605831155925),(1460,981904030141407378),(1464,103366643761299),(1465,9664512049),(1466,968388282651123847),(1469,1121523865061097589),(1470,1103514961828012178),(1475,8966135548799832473746),(1476,1094498968963571890),(1477,1094498968963571893),(1479,73450582456316567458594962),(1481,8929061901821495361670),(1482,255045873673483131460744527882),(1484,102264245534769),(1486,11031603344631304355874),(1489,11437499272096421175334),(1490,29922832695026112912244742),(1493,134706416558269),(1495,1139547611231699154),(1496,8412706203892478132377),(1503,9298276039463033053394),(1514,133055739748507),(1515,9335169527061367193780),(1516,864790096045736000),(1519,995415378779332754),(1520,139104596877450),(1522,73146948904731627220058258),(1524,9298248963432396005392),(1526,1139547611231781052),(1528,139104597016748),(1530,7969961829223346929810),(1531,136905573728423),(1532,1657391190574424129),(1535,9335174003719671251113),(1536,990912328639144093),(1537,75264044968212307621019794),(1538,1630362445917470779),(1541,9150404799260976144438),(1543,134704335896755),(1550,8929061902373466046630),(1552,819740898048262171),(1555,9298276039463032750258),(1557,13208386729564038815782),(1558,74960522106096258035064984),(1560,8929061902373466046632),(1562,109417084698887048829337642),(1563,16643866729),(1569,1139540462795235515),(1570,968375087236792473),(1574,76171477310752275358351477),(1575,117657945169943),(1583,9150404784419448447030),(1585,936859786657513607),(1588,13872528070710125191224),(1590,1099011914909573335),(1591,1094495120471548039),(1597,68915671629080378624761991),(1598,76473708765672976156090523),(1599,76473708779200817468481708),(1602,120410617364555),(1603,968375087236694151),(1617,1139544861982597307),(1618,102266795638827),(1620,963872585039691799),(1621,117659959230487),(1622,83566575018007),(1624,102264245534735),(1625,98967590600806),(1626,12952879128),(1630,136351656640551),(1631,8966144560948835467414),(1633,1396163716999208998),(1634,411077715929231053555777610326019267510278),(1635,544992185666773017),(1640,1823994135250616335),(1642,1630371791766306875),(1643,138555110088899),(1647,157236269916177),(1651,91284894117785883143143462),(1652,6863017558368784269427),(1653,73146948904729977818603692),(1654,14351864159359312551942),(1655,136905573728409),(1657,9150404794861318774800),(1658,7158165463545855164550),(1663,117660697673751),(1666,1121529912375124149),(1667,14351864157160289263626),(1668,1026941675816779970),(1670,1139547611231649980),(1673,1693419988130259000),(1676,11142108172536653242382),(1677,30225580726326077035995175),(1680,119857237680263),(1682,139104933011634),(1683,8707655931444491026493),(1685,950361788171845811),(1688,481935192270266385),(1689,136351925076011),(1692,1139540462795194525),(1693,93698687838172068329078806),(1694,13208386729564038815799),(1695,10552672637125198479484),(1699,12148154512),(1704,7158178974346951868550),(1712,1135026965348057115),(1715,1486308278656393226),(1716,138550948364331),(1718,1116958686003912803),(1727,130304007536784),(1730,76171514204243722117767348),(1739,21475369016),(1742,11879669898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577354 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c167823d0021 0xaac60e82a30442 0xcc0178053004a 0x30c2008c003000a) (w 0x69c1558a650a46 0x140198011004a 0x20a008c0350006 0x1c401780111952)) (q (w 0xfac0334011871e 0x13a412b82ab132a 0xcc003801100a6 0xbc0018005071e) (w 0x95c1558d84804b 0x5dc14285970b46 0xbc02981310706 0x265201ac3fd0802))) (q (q (w 0x1c941a9407195ae 0xd401284c10986 0xcc2f7888f00e2 0x440048003000a) (w 0xe3c003802f00a6 0x15fc2ec8524804b 0x1c3425c82ab0b8e 0x94017805306ba)) (q (w 0xcc2608725096a 0x442618003000a 0x1e0201ac38f000e 0x4c43b087e7114a) (w 0x12fc26180350922 0x240a686150292 0x1c008802f00a6 0x44c00c4035871e)))) (q (q (q (w 0x1d8415580c5144a 0x1e9c40887e7132a 0xec033401989ee 0x11a4248801907d6) (w 0x18a40a4803509d2 0x17bc447814d0c2a 0x4400180050066 0xe3c003802f00a6)) (q (w 0x442028a848023 0x141c78033004a 0x85469340118006 0x17ba00cc35506a2) (w 0x22fa012c02f00a6 0x17c392403581c2 0x2efc52a403b8612 0x1ca4046877480bf))) (q (q (w 0x1db43bf816502ce 0x1e242fb85ef0eee 0x3e4634878280cf 0x17dc1ae86fd00ce) (w 0x1b0a033c7890b02 0x1c60ec88d5118e 0x190466881ad09e1 0x86410e86050302)) (q (w 0x1c60ec8cd500e2 0x20e19888ff0b39 0x27e0b3809f0e95 0x2ee41487011219) (w 0x163a021c0430b99 0x2c342b180f38df2 0x14fc18985370d1a 0x17bc30b86e513c6))))) (q (q (q (q (w 0x3ca099c31110f2 0xab417940f3961a 0x5162f7888f0287 0x27a40ca81170975) (w 0x2c3407986bb048e 0xf3c18885ef0c2e 0x156a0a2c1450126 0x1a340998563162e)) (q (w 0x278c4cb83130a6e 0x10d42f786170dca 0x24c1e7831110f2 0xe7c54741338a7e) (w 0x156c15883cf0266 0x1b944cb86bf0dc6 0x21e421a85ef111e 0x4ce29f80930622))) (q (q (w 0x208c349851d10c1 0xc4443c843510aa 0x6563f7853f0126 0xdbc1e484ed0cd9) (w 0x24c37289e3032a 0x17cc29f80f3161a 0x8ac3dc82270fde 0x51434740f390aa)) (q (w 0x208c3dc813301e6 0x21e421a85f310aa 0x219c29f80930622 0x17bc44781430fde) (w 0x217a049c7ef0be6 0x18d448282990342 0x22a2079c02f0faa 0x3cc0ab813380ee)))) (q (q (q (w 0xbc11e87d50186 0x50e0b3876681e7 0x23dc26d40f381e6 0xbc34487d4828b) (w 0x23920cac1670ece 0x1d14061819b8446 0x21b458881cf02d2 0xbc3ea81950be6)) (q (w 0x4cc0b3876701e6 0x120c48380f081e7 0x21fa099c8c90c6e 0x18dc241886503b2) (w 0x1f54061807702ae 0x22a407987ed005e 0x17e410640f38286 0x200c18681eb0fda))) (q (q (w 0x200c10b849301e6 0x3cc02986690906 0x86c16182568287 0x69e07981cc832b) (w 0x2fc34081051155 0x1e403d86050bfa 0x1f5443580210286 0xacc16382bd0692)) (q (w 0x2343a281950556 0x17bc3da881f10a2 0x3cc401876700a6 0x200c029854d034e) (w 0x87c4c8414381e6 0x69e0a180f31006 0x21443da816501b5 0x50c079880300a6)))))) (q (q (q (q (q (w 0x3cc02985ef034e 0x21e413a84b881b7 0x193a079cb0d150e 0x14c34084b905da) (w 0x11bc0114143868e 0xed417841a7858e 0x12c445a83028363 0x28e429b83b5039e)) (q (w 0x155438541b78a7e 0x72e33488b31856 0x3d409a81370ced 0x251c04f82bb0da6) (w 0x1c1c37f863b0c56 0x27e23482bb0b6e 0x17f425a81ed0ced 0x41400f8407095e))) (q (q (w 0x55c3798103020e 0x18ec35482c902a6 0x53422986190e1a 0x1f2c3b8835d0bde) (w 0x27c3c687c50f9a 0x166a04fc02f08d2 0x1d543a980f5805e 0x8f42ad82210522)) (q (w 0x179c2ba853d0612 0x15fc36e861714fa 0x11a4364835d0bde 0x11ec488876509e6) (w 0x1d643b0851b0bee 0x41e3b1847d0ed2 0x88c3aa81690e4d 0x146c29f855b0442)))) (q (q (q (w 0x1dac2f8835d0dba 0x1da43b18765020e 0x14f44f3410788fa 0x2dc53589110d62) (w 0x160c36e88b30ed6 0x1b241ae86690b02 0x111c3af85f70a36 0x1b1c1e2847b08d2)) (q (w 0x1da423a87610eb2 0x36c27680db08fa 0x2de3b28763020e 0x21e2083c15f0e4d) (w 0x15fc36441358b02 0x7363878762826f 0x79e0af81090e95 0xd4c11787270382))) (q (q (w 0x292a0f6c75500a6 0xd243a5855f09aa 0x1d5402980b7061e 0x1c9c0f3871e83df) (w 0xd4c0f6822f0ea2 0xaac2e5851903de 0x1b7433e8755016e 0x41a0f3c05306ba)) (q (w 0x1e6c12b874b045e 0x1d8a083c75500a6 0x1ac0f681ef0a36 0x41c15581e70ed2) (w 0x14c1ae86dd0cfa 0x7b43a8410781b6 0x1e6c08482ab0e3e 0x2534393815f0e96))))) (q (q (q (q (w 0x1dac188835d0cfa 0x36c3aa8053020e 0x2f450441078ea6 0x146c3b441e78eba) (w 0x1dac155895103de 0x1b7456e833506aa 0x14c110889b0cfa 0x2dc08387530eaa)) (q (w 0x13743aa41078ec6 0x1ad424d8c6283db 0x38c2038971005a 0x2cc4503802b08be) (w 0x133c3ae838b0802 0x2dc3ac87610986 0x1d2c3b584b5020e 0x1dac3aa81ed0642))) (q (q (w 0x1d2c26184cf1616 0x1d843b581ed0642 0xb63aa80b70eb2 0x1d6448880b71615) (w 0x7b601684c10ec2 0x5ac001831b16e9 0x2cc4503802b01c6 0x135448881ed0802)) (q (w 0x2dc3ac8761005a 0x1d34013402d820e 0x1c9a083c75f0eae 0x1d540298107080a) (w 0xb601680b709d2 0x41e03b82230399 0x1da401787510bee 0x5a401641cd805a)))) (q (q (q (w 0x7b40e6872683db 0x3bc5348224839b 0xc0a077c02f1526 0x38c6908d0505a6) (w 0x2fb40a58b31140e 0x7b62608331005e 0x3bc48884c11616 0x2dc3ac876102c2)) (q (w 0x1c9a077c1cd005a 0xbc3a88169020e 0x3bc3b585f3005a 0x17cc18b867081df) (w 0x24442608b0a820f 0x36c12381070ed6 0x424274802f0ea2 0x1d640b0874b016e))) (q (q (w 0x3bc3a9802d0ec2 0x165427981b8839b 0x79c34041b9805e 0x1dac2f9810902ba) (w 0x5843a581cd0372 0x3bc3a9802d016e 0x36c1238106816f 0x1d440bb83710ed6)) (q (w 0x1d2c0848665005e 0x1d843ac80b702c2 0x2de0778753005a 0x2dc3b485f70289) (w 0x1d2c08481690e4e 0x3bc3a9802d02c2 0x41e0ec8702816f 0x91c11f824500e1))))))) (q (q (q (q (q (q (w 0x19a4083865913c6 0x2e2406d40718bde 0x51663f8bf0820f 0x12720aec19b0e75) (w 0xfc27283850376 0x40c0958d210026 0x112a0cdc4c1096a 0xfc37884e50d52)) (q (w 0x8f400280130ad6 0x102c0cd895917ca 0x5a42608cab02ba 0xd6c2df82e102c2) (w 0x7c42bf8a9317ae 0x73c0ef88ed03ee 0xbc04a80db03e6 0x6240c78331129e))) (q (q (w 0x7c42ca8c2c807f 0x66e198802f11da 0x1dc10885f71979 0x1a0431b85570906) (w 0x1774101821502a6 0x166a0ddccab0b2a 0xbc0b481bb0b8a 0x15416a84230206)) (q (w 0xcc45b881610256 0x4ae01f819b136e 0x2a4c6868d7f1859 0x66e0c48331005e) (w 0x130401f81690256 0x59c01f81690336 0x4ae50d8154807f 0xfc198859517e1)))) (q (q (q (w 0x78c00582648337 0xbc2d08ae30f56 0x6ee0cd803f0662 0x177c5ff81c31295) (w 0x35fa0e6c03f0376 0x62c13d8ac102d2 0x7360dd8ca3039a 0x28e22180a30171)) (q (w 0x173205cc2db050d 0x2ffc0e181c509c6 0x50405180b90bbe 0xcc40dd81cd0602) (w 0xcc43d540a3807e 0x78a0a0c03f0173 0x2b8c0a08b7d0016 0x66c05189fb15c2))) (q (q (w 0xfe01f8331005e 0x28e13089a50c25 0x155c27584a90e81 0x50603b87270e8e) (w 0x32f40d082bb0ec5 0x28e0a0860f0146 0x68448282ab1985 0x8545b9863506b6)) (q (w 0xbc0a080a302ae 0x156c2bf89748147 0x18dc44889970b66 0x146c2fb82230c6a) (w 0x1f5c39787d102ae 0x32ac0518c0b1436 0xbc01f8331012a 0x73c4828d3a807f))))) (q (q (q (q (w 0x6840ab86550c6a 0xfe0b4803e8147 0x1eac594827f17e1 0xfe0b3803e8283) (w 0x1f4c3e081d901e1 0x32c20cdc7710e5e 0x2ab434085ff0212 0x76442e41bb8bfe)) (q (w 0x74405a82990342 0x76440d884d03ae 0x32d205ac635120a 0x2d40cc8cc3056e) (w 0x2d60ec8635120a 0x1dc0e1c1690e85 0x25442388d0c839b 0x13bc05a80db012a))) (q (q (w 0x16ac427881d1ad2 0xbdc18489b50342 0x82c0a886331212 0x7440cc860519da) (w 0x213468d819f02e2 0xba465281d91036 0x2d62f98053005e 0x2b8c0da81ed1221)) (q (w 0x5840b3897908fa 0x5460178331007e 0x1c7415582af0169 0x73406181330c1e) (w 0x1d943c287431536 0x1f4c0b3816102d2 0x1fac40d884d005e 0xf9c2f9886902a2)))) (q (q (q (w 0x14c0e7881d109e 0x4ce2f98748816b 0x67c12482411365 0x73614b82950332) (w 0x14c01785f30fb1 0x11f402e815083a3 0xcc401f894f088e 0x30c07741d780a6)) (q (w 0x88c3f040ef9956 0x4cc2f9807710c6 0x59c0b481d101de 0x14c01781cf03ae) (w 0xcc4051841883af 0x28e03b805305c6 0x14c01785f70fad 0x77c07780a283bf))) (q (q (w 0x59c0b481d70aae 0x1922051c053005e 0x1a421683f70072 0x284193813b027a) (w 0x26cc33c80b3020a 0x1c7415781810c7e 0x7640b88053068e 0x66431a85f303a6)) (q (w 0x18cc316860f033e 0x30c0ab86370c3a 0xdc098403980ee 0x73406d81b908d2) (w 0x189c48280390516 0x1dc0ab860f0c6a 0x1cc45cc8d690186 0x5a42f987530ee6)))))) (q (q (q (q (q (w 0x1f742fa816702c2 0x32943f287df0fce 0x5c4029802f0146 0xde05a81db03b2) (w 0x25401cc0c3016d 0x194c4828a6f052a 0x14c0178077041e 0x30c077875280d3)) (q (w 0x17ec09988e501e2 0x7440b3816102d2 0x85401b8053005e 0x28e0b48d468143) (w 0x14c017829f04c6 0x178407885568167 0x17d4029816102d2 0x28410a80370166))) (q (q (w 0x3bc47285568167 0xbc0ef816702d2 0x142a05ac21500a6 0xa7c0b3847d0aee) (w 0xfc5a3827f016a 0xdc029802f0166 0xfc467540a18142 0x9ec029802f04c6)) (q (w 0xfc4468a308167 0x98c13285770166 0x2ce13d8053005e 0x138c16981510371) (w 0x16546868bed06da 0x88c03440b585be 0x2d40ef855700d3 0x5a40b382ab006e)))) (q (q (q (w 0x9ec059894f00a6 0x28411e805306b6 0x74403481328167 0xaac029816702d2) (w 0x8f401b805306b6 0x4ca034c0b30142 0x286029807702d2 0x2ce06180b71955)) (q (w 0x4ca05ac5f310c5 0x4f6442813b80ee 0x28c404a80d302d2 0x5a4077813c82a3) (w 0x744029802f02ce 0x2a40588150827b 0x2d40d0813d1646 0x14c01782e303a2))) (q (q (w 0x4f6034823d006e 0x1ca4398810912c5 0xbc32a80771436 0x242c26d415180a6) (w 0x17d426f855705ea 0x8f401b81690b8a 0x9f4131833f0612 0x1a41988b230162)) (q (w 0x1a609e8053005e 0xbc03b8cab04c1 0x42c1bc40b180a6 0x6e626084ae827b) (w 0x1d4a0e6c07709ad 0x15f406d41d78186 0x79e2b08bd683bf 0xbc1ad816705c9))))) (q (q (q (q (w 0x130449241ed80a6 0x155c11180f083df 0x17d40b081690bc2 0xdc0c482df0f56) (w 0x3c6029835b00d2 0x25642ce808308c1 0x40c4ac4083807e 0x1cbc11187230336)) (q (w 0x1a401b8053005e 0x310c2e080828337 0x1eac0fb88ed133e 0x14c0b0802f1622) (w 0x4fc5b987228107 0x170468441f1806e 0x220414181ed0476 0xd6c4a784c1142e))) (q (q (w 0x7c20f6c05302c2 0x18dc24182130342 0x58401b819b0d0a 0x59c04181ed02d2) (w 0x3c4034805306b6 0x66e5688b1081e3 0x1dc40b386c50e95 0x75a0f8c053005e)) (q (w 0x14c01787c102ce 0xdc10a898883af 0x18540f8815703ae 0xdc10a820f0cae) (w 0x58403480f10336 0x25cc05840f180a6 0x5a411b8133038a 0xb8c0b380370676)))) (q (q (q (w 0x8ca058c21500a6 0x185402981610be6 0x84c32a865701de 0x74401b8053005e) (w 0x3bc0d080b481df 0x3c405ac1d102ce 0x2d402940ef80a6 0xbd41238c20816b)) (q (w 0x36c029802f05f2 0x83c11184ea81e3 0xdc029802f0426 0x14dc2a88d3c8267) (w 0x1fac3e081bd0fd2 0x242436a86cb01e2 0x5a409986510ca6 0xbc279896501b6))) (q (q (w 0xcc41848069006e 0x14c07780b5067e 0x5a40e6855681e3 0x17d42f0803700a6) (w 0x2d4198833f01e2 0x2d602980ef0612 0x2d4029816910f5 0xe1408b87ae81df)) (q (w 0xf640df83f302ba 0x25465585e90a9e 0x11f427384e30db6 0x71469285cb08d2) (w 0xd6c0b482150162 0xdc01781670f56 0xb7c05a807300d2 0x542058c0ef00a6)))))))) (q (q (q (q (q (q (q (w 0x1cbc39880c3048e 0x36c03b84eb0e4e 0x58409d8d250662 0x2c4184816702d2) (w 0x1a401b8053005e 0x1cfa01bc0ef016a 0x5a409d80fd00ee 0xdc07780b500a6)) (q (w 0x1c9c2758440806f 0xbc50d8077027e 0xaac04181ed00a6 0x59c0b0818906b6) (w 0x1a40298169067a 0x1a605a80370142 0x35fc02d84e30bd1 0x28419e816900d2))) (q (q (w 0x2d402980370312 0x23ec06d403781de 0xe601c8c4e80a7 0x36a02dcc2701b5) (w 0xdc47b40698aea 0x28601b85288107 0x19ac058c0370bdd 0x3be0af8788816b)) (q (w 0x2002078c0370bfd 0xf5207ec807026a 0x16043594133806e 0x36a09dc0370816) (w 0x158413341518836 0x66e12a80da82bb 0x36a0dfc57301b5 0x235c06d41c58af6)))) (q (q (q (w 0x74601b8354839b 0x9920ebc037069d 0x158421341ed8ac2 0x7ce2ca80da83e3) (w 0x16ca0fac0370b75 0xdc2da41fd806e 0x86620980da8407 0x109210ec41701b5)) (q (w 0x158421442258ac2 0x8a621080da844f 0x1572119c57101b5 0xdc2ac4237806e) (w 0x8fe01b855a8477 0x1762122c0370bad 0x97c06d4255806e 0x97612e80da84bf))) (q (q (w 0x276a130c0370abd 0x285406d42638ac2 0x99e53b80da84cb 0x36a137c0370c9d) (w 0x2a7406d427185aa 0x9ee2b08aba84ef 0xd7213ecabd01b5 0xdc2bc427f806e)) (q (w 0xa1e01b86668503 0x19a20a6c0370299 0xdc337428b806e 0xa7e50580da8523) (w 0x1a0a154c0370d01 0x2c7c06d42af806e 0xb0e2b08ace856f 0x2c2a166c79d01b5))))) (q (q (q (q (w 0x15844e242d18ac2 0xb565b380da85a7 0x120216ccb3301b5 0x2e3c06d42e18ac2) (w 0xb962b08b9285c7 0x36a179cb8b01b5 0x15845d542f58f1e 0xc6e2b08bd48627)) (q (w 0x10fa18ec0370d21 0xdc35943278ac2 0xcbe46e80da865b 0x2fa219dc96501b5) (w 0x31bc06d433d8ac2 0xd1e63680da867f 0x36a1a7c5611899 0x2fb406d43519476))) (q (q (w 0xd5666b80da86a7 0x2ca21aec037114d 0x158463e436f8ac2 0xdce01b86d686e3) (w 0x19c21bccb8701b5 0x32fc06d4387806e 0xe3e01b8530871b 0x124a1cfc0370dd1)) (q (w 0x343406d43b3806e 0xf164a880da8773 0x1c2a0bfc03702fd 0xdc38743c7806e) (w 0xf3e01b8712879b 0x2b8a1e8c0370e2d 0xdc38f43d58ac2 0x9362b0824c87af)))) (q (q (q (w 0x1ea21ecc5611861 0x158420a43db806e 0xfb657a80da87cf 0xd0a1f8c0370f65) (w 0x15840d143438ac2 0x35e2b080d68347 0x36a06fc0df01b5 0xdc0d643f79252)) (q (w 0xfe645e80da835b 0x95a010c0370041 0xdc47a4257806e 0x100e5d780da87ff) (w 0x36a1b6c36d01b5 0xdc0ea440d92de 0x3de01b80f683ab 0x36a192c0370649))) (q (q (w 0x115c06d402b8056 0x10562b0853a8827 0x5ca0e0c0370381 0xdc35841738ac2) (w 0x10662b08ac8882f 0x134220dc0371275 0x2c7406d44218ac2 0x109e01b84b8884b)) (q (w 0x2342214c037122d 0x52c06d442b806e 0x107e20f80da8297 0x36a216c0371105) (w 0xdc0ca403b8076 0x9e01b8026832b 0x47a0fcc03703f1 0x6d406d411f8ac2)))))) (q (q (q (q (q (w 0x10c650480da836b 0x62046c0370119 0x15842bb4019806e 0x17e02f80da887f) (w 0x23ba11cc23901b5 0xdc0794441806e 0x72e01b81ca81e7 0x1c204fc037013d)) (q (w 0x15840a24071806e 0x5062b08140828b 0x36a01bc0370375 0x33cc39940db85ba) (w 0x7260e4814c8377 0x80a16ec27f0e19 0xe3c17c44438b02 0x43608684b7062e))) (q (q (w 0xc5e14584ed0c85 0x30aa01cc1670071 0x149c11f438f8a36 0x62c1674445846e) (w 0x1fa469e87c0859f 0x34f43e144498fd6 0x113637a842e8897 0x112e3ff844b1001)) (q (w 0x331a229c2470851 0x1f4423e87d708d2 0x50222ac47f016e 0x1b220a0c4370662) (w 0x1f0c0a087d918be 0x1f1c3e786c708aa 0x1f4423e87d708d2 0x8e03580228283)))) (q (q (q (w 0x1dc43e0830f09b9 0x286c46444378282 0x1dc40a6861502d2 0x10dc3e181410f82) (w 0xb0e4e382c28283 0x20e221bc3090765 0x1cbc169853d045e 0x124424781651222)) (q (w 0x9fc36e87c70f9e 0x5343548b2b1956 0x5043e5809508d2 0x115467f87c288ab) (w 0x1f2c0a686a91656 0x11560a0809508d2 0x69c1a184890ea1 0x1f1c3e787d705a6))) (q (q (w 0x11542608141012a 0xb4e2488caa834f 0x50467f87c3034e 0xfc30d87c08687) (w 0x5340d386150f86 0xfac1a181410ee2 0x1f3c22a84c10586 0x40c15441a78282)) (q (w 0x114420384af0587 0x1f3c3e38131097e 0x5343548b2b0f96 0x5041a1c09508d2) (w 0x912169c14105a6 0xfae19086110aaa 0xfae1f581670f85 0x7f438687711956))))) (q (q (q (q (w 0x50462f827f0dfa 0x69c3ec82d30fae 0x27c035445588d2 0x1f5c30c8c5f0ea2) (w 0x1aa422a8b2b05a6 0x11a40d387d9029a 0x7f41f58141012a 0x1c3416987d718be)) (q (w 0x69c3ec827f0dfa 0x56c04fc4690ee2 0x5040b0806a8283 0x27c23485ab0c32) (w 0x289408184ac8283 0x2cac22887cb080e 0x1d440a686150d52 0x124404a8cab09a6))) (q (q (w 0x5043eb847d0262 0x27c23487c70f9e 0x32ac23e83428263 0x8c3e1414188fa) (w 0x1f5c26a846902c2 0x27c09887d90282 0xa02011c09f02b6 0x36a04fcb2b0d4a)) (q (w 0x101c0df40db8922 0x1e343e680268263 0x57c0a0c72f0f8a 0x19f20d3c1610f86) (w 0x22cc14541fd84fe 0xd0e15a813285a7 0xf32096c12d0bd5 0x2a41c643eb80ee)))) (q (q (q (w 0xb8e171810707ee 0x28843e787c70d8d 0x28841c182d902a2 0x13cc0a887c704ca) (w 0x31c51042d98f9e 0x1b1c13384bf15f6 0xb54083815108fa 0x1f1c09382f5067e)) (q (w 0x13cc16c87cf05c6 0xb560b2872e818f 0x532131c5c104c5 0x4d43df42d98f2e) (w 0x3f607e880485eb 0xcfe3928a03100d 0x2f6216ec2dd13f9 0x27c41e43f7884e))) (q (q (w 0x115e260893088ab 0x116e559815b0f01 0xfda230c53f062d 0xfde0c88193031a) (w 0xc44187812d10b5 0x1414283837d0612 0x24c426a8340825b 0x64428381930bca)) (q (w 0xd443f343418a0a 0x18c435088891656 0xd421bec5070a02 0x4cc09687e708aa) (w 0x1e84062837d0cfa 0xd643b084690556 0x140443b8503132a 0x63441e8bd90a0e))))))) (q (q (q (q (q (q (w 0x7d21bec1930322 0xa9c2b682ab0a12 0x1cdc36681ab047a 0x215c00b809f017a) (w 0x140428383510816 0x1bb435288910f42 0x6340c88cb30502 0xc240eb40178326)) (q (w 0xcb442d85b10bca 0x5c42784ed0276 0x102c13f867d0442 0x1414283850106a2) (w 0xdf442b883d17b2 0x64c0c887a11966 0xaac1ec4017831a 0x9fc33e822103ae))) (q (q (w 0x6345ec87e7025a 0x116a04fc1910326 0x7143df8761080e 0x185411e8089144a) (w 0x5341c3809f12d6 0x1f9c0968117050e 0x141c28087a1002e 0x6340c8883d17b2)) (q (w 0x8f403440178326 0x45c2838501070e 0xd0417a884e8113 0x6345ec87e7025a) (w 0x215c04481910326 0x64c0c68bd9025a 0xdf441e87e70322 0x7d416387608113)))) (q (q (q (w 0xe1413d846908fe 0x146c42784ed14d6 0xdf442b8bd90702 0xa043658891002e) (w 0x1404283808906a2 0x64c0c681911966 0x2f45a9812e802f 0x2f641ac8b65052e)) (q (w 0x1f3c0c88193031a 0xaac4ca8b648113 0x27e0c8818d0326 0x21604284910a05) (w 0xa04365898b1095 0x330c4178089070a 0x6345ec809f016a 0x21442b81910326))) (q (q (w 0x32ca042c0170f9e 0x6440c681930342 0x5e04280170f9e 0x109a042cd131095) (w 0x572044c7e7025a 0x1d842578c45083a 0x1b8415582c7096a 0xd1c1ac8857084e)) (q (w 0x1f9c09685010a0e 0x5c22b87bf17b2 0x2d60c98191031a 0x40c097c2ab0381) (w 0x1f9c09680b5084e 0x6440c9818d17b2 0x64c26e8bd8816b 0x106a09dc191031a))))) (q (q (q (q (w 0x30041808407047a 0xc843c084c30246 0x1efc1a7813b0612 0x6345ec80b508ae) (w 0xd1c1ac81910326 0x2d628080170a0e 0x215c14088910109 0xd641a78bd9013e)) (q (w 0x141c1a380b508ae 0x6340c98501002e 0x27c04440858322 0x64c0c68bd90512) (w 0x259c13740898322 0xc843c0812301a6 0x115c3df83f70612 0x2f64144809f0112))) (q (q (w 0x64404287a1002e 0x2f62044c18d0326 0x6440c681930ef6 0xe044678224813f) (w 0x48e2618c00816b 0x1efc5ec82210c21 0x64c0c8818d08ae 0xaac05a81230f02)) (q (w 0x14042838351013e 0x5c04280890f9e 0x1f9c09684dc802f 0x64c0c68bd9002e) (w 0x3840d140178322 0x22611183ea810b 0x32cc04481690e7d 0x63400b802f0f9e)))) (q (q (q (w 0x89a00bc1930322 0xfca04fc02b01ae 0xfca05ac07d118a 0x48e05e80a1080a) (w 0x4b603980bd01e1 0x5467a82ab07a1 0x3c200ac02f121a 0x60c607413b80ee)) (q (w 0xeac2e58a730546 0x1c9c16387470b8e 0x2f412b82ab0276 0xbc43980dd08b2) (w 0x63609d873282bb 0x48c09683f302ba 0x632091c02f017a 0x45c250412d805e))) (q (q (w 0x1cec39887a502bb 0x63421b8302831b 0x18c030812d0276 0xdac43980150782) (w 0x561da802f080e 0x2222096c2c7084d 0x2f400a415d82ba 0x48c22c88b10156)) (q (w 0x2ac3bd890c802b 0xaac22c88b1005e 0x18c40af86a6831b 0xcec2a580190cfa) (w 0xb4421082848033 0x228c16b800d0032 0x5c27983070556 0x22ec168832e801b)))))) (q (q (q (q (q (w 0x23c0e382e7008a 0x661d7854f046a 0x343fc815d0fb5 0x64183802f080e) (w 0x22c401783e909e6 0xf041df807d076a 0x1f6a006c06100ae 0x2f400640198ef6)) (q (w 0xa7406e84590156 0x48c0c680150536 0x36091818d00c6 0x11613d843909d1) (w 0x114015815f0391 0x116405e83c107d2 0x3467a80150246 0x2ac1b584591162))) (q (q (w 0x3643e48cf4801b 0x13a200ac0ab06d6 0x1b420280458582 0xa04352845108d2) (w 0x1c014814901e2 0x2f400a80e50022 0x340558033080e 0x53404082a8802b)) (q (w 0x2ac11380bd0056 0x1e9200ac00d002a 0x27c0e481590106 0x3400a88e7017a) (w 0x5c05a40578156 0x1b61e0803700c7 0x1b409084c30961 0x27c1b580bd043a)))) (q (q (q (w 0x15c1e0800d0156 0x2aac154406d802a 0x2f403682250872 0x2ac00a80570782) (w 0x101c16c400d801a 0x2f404f8149070a 0x56006845d0156 0xe1420382d91201)) (q (w 0x3422e8031002a 0x95a006c0bd0156 0x7fc03b888b0376 0x9fc36e840507ea) (w 0x100416183dc802b 0x2ec202bc01707d2 0x15c1f984a3077a 0xc4073836b017a))) (q (q (w 0x3405580eb0052 0x34f43a14057802e 0x1d0a036c72f0e82 0x1b8c3a440819142) (w 0x1f6a041c15700ee 0x10b204fc33f0e4a 0x7fc33e86150106 0xfd413f814d02ce)) (q (w 0xa141e18a6707e6 0x39c05e837f06f6 0x3ac01480310006 0x10ec5ef8b69001a) (w 0x59405580570846 0x1d1a018c00d01ce 0xe3c28c832d16f6 0x2243a1806d09da))))) (q (q (q (q (w 0x24640d082810d96 0x15e058866b0342 0x1ec39a84eb0d5d 0xba40238a1b00ee) (w 0x2c415480f10cd6 0x2d66b4887e80db 0xdac20886650089 0x1fc1f94045802e)) (q (w 0x2dcc02b8a1a80ff 0x1854040808301e2 0x10ec21c8a67029a 0x101433283fd0432) (w 0xdac022807f07ea 0x38a02bc017080e 0x2f402b802914a6 0x117422c800d0156))) (q (q (w 0x5407840298062 0x7c40368036802b 0x15c2a4804480af 0x13a40b2815b0872) (w 0x59c22e80bd002a 0x34014800301c6 0x5601884590156 0x117405e80a10089)) (q (w 0x1eaa022c03108b2 0xaa40c4813f068a 0x36c1e282330a5a 0x172c02281f101be) (w 0x56c07d84390c72 0x38c0b380bd09d2 0x2ac00680290006 0x11600a803108b2)))) (q (q (q (w 0x104410c80fb0829 0xdac00a80450cca 0xa400180e30062 0x5600b80ab001a) (w 0x2442014c0170705 0x5c23c4031802e 0x15e00b8944808b 0x2972036c0170cc9)) (q (w 0x5c23b407f802e 0x28600b843c8107 0x3a2055c0170915 0x5c4ec40d9802e) (w 0x37e00b890e81b7 0x31ea071c0171805 0x5c1d140e5802e 0x3a600b838c81cf))) (q (q (w 0x6a2075c017093d 0x5c47140fb802e 0x56600b88c48247 0x5da0aec0170825) (w 0x5c6844177802e 0x5e00b82e2831b 0xc920c8c28f04ad 0x1f741b2836103b2)) (q (w 0x68416985168327 0x2d420d1c36506be 0x68c40b41a983d6 0x68c01587c48347) (w 0x68c0c9881a8347 0x208c23e85c28327 0x1b2c43a851914d6 0xd7c19682810afe))))))))) (q (q (q (q (q (q (q (q (w 0x205c0c9836306ca 0x14642e188228347 0x113c43a84690b5a 0xa04354857f0d96) (w 0xd941af814d065a 0x202440b819306c6 0x230419241938346 0x7060b287488347)) (q (w 0xa6466180490d59 0x18ec33586fb1626 0xac40e841c58326 0x8240e241c78456) (w 0x3c4058825700f6 0x4bc21341c981a6 0x2b42798106825f 0x4cc0d9834a815b))) (q (q (w 0x74644786170812 0x26ca013c193004d 0x64c38441d78326 0x7fe0c9860283eb) (w 0x182a10cc1930c11 0x64c34942238326 0x89e0c985fc844b 0x1ae211ac1930c01)) (q (w 0x64c5ca427b8326 0xa6e0c98cc4850b 0x341a14ec19319a1 0x64c67642a38326) (w 0x9460c982508583 0x8208cc1930231 0x64c0ea40218326 0x2360c9808c83ab)))) (q (q (q (w 0x1c2000c1930001 0xa0c13140718326 0x98e0178cfe8327 0x1372141c02f0991) (w 0x257443882c3813e 0x1b3411e8c0f0336 0xac00182871212 0xbc09084a5001a)) (q (w 0x66e68c8408801b 0x1854447865902aa 0x2002168c9370162 0x1304479809f05ba) (w 0x12c425a84970986 0xb5e017802b0782 0xb5c261803b09b9 0xee1e084b10982))) (q (q (w 0x1aac1c383a102d5 0xfbc133809f074a 0xbc007806d0982 0x2c0908b450206) (w 0x77c11e837b0056 0xec006805909e6 0x1fc41d687ea82d7 0xcd440342d78fb6)) (q (w 0x22b433e870d04aa 0x15fc11e82d705ee 0x40c27981bf03be 0x27c0058b45096a) (w 0x341e0816b01b6 0x484015802f001e 0xbc161400d8076 0xbc0fc88008077))))) (q (q (q (q (w 0xbc04f803b0fb6 0x4241e7403b8206 0x12cc00a82e482d7 0x341e0800b0006) (w 0x6fa01dc03b037f 0x3ea01dc03b0242 0x77e00a80fb940e 0x49c1e084b114f2)) (q (w 0x3c006803b01ae 0x49c26084b08077 0x6fc01dc03b0782 0xfbc1d4845e81af) (w 0x15e18d80570716 0x534172861501fd 0x2c00180d70206 0x12c2006c03b001a))) (q (q (w 0x1f6201dc3c1097a 0x1f4c3e187710082 0x9fc16c870d01a6 0x130426180fb012a) (w 0x12c42038015096a 0x1b41f983850966 0x3c00683c10076 0x1060a087c28077)) (q (w 0x20043f586ef10cd 0xb62036c8690fa6 0x59c04a83851956 0x5406f80fb07e6) (w 0xf0425984b1080e 0xee01d800f001a 0x3c413180d30081 0x1f4039800d012a)))) (q (q (q (w 0x77c259403b8076 0xf0400786470076 0x1d0c22987308077 0x18540aa84db1436) (w 0x34c0954041829a 0x2540a680370c2a 0x40c0068041002e 0x13cc01d81270242)) (q (w 0x85433f87c28083 0x23c0b187710f82 0xe4c1d38cab01a6 0x8740ac80630552) (w 0xc00b809506f2 0x40c1e0800b001e 0x10402a80590242 0x3401d812709e6))) (q (q (w 0x1a6c2a083ba8007 0x1f041118c05064a 0x1e340fd87d3194a 0xa1c36a80d30196) (w 0xc2402b85e880ab 0x301417c87d90a7a 0x1f4c652808b0f82 0x484081800f03f6)) (q (w 0x1b54058861700b2 0x3401d8127050e 0x147434b831c80af 0x1e4422481a10446) (w 0x200202cc4530fd2 0x1d941eb830f02c6 0x30c02c87eb0f0a 0x15404a80570192)))))) (q (q (q (q (q (w 0x185436581550036 0xc0a682810552 0x40c02384970082 0x3401d81270242) (w 0x360a884ae8007 0x30aa01dc41f002d 0x84058404185a6 0xc7c1628604808f)) (q (w 0x19f457f83b304ae 0x15fc098405584fe 0x166151860480af 0x18e1c3828d0551) (w 0x1f6206814b1171 0xc5a045c8c31001 0x132c440408f8396 0x9e409940d7924a))) (q (q (w 0x86206fc593057a 0x45c3ed40fb817e 0x12dc03340ff8ff2 0x172090c5ab0dc2) (w 0x1761ba844701da 0x1a52076c29d0301 0x19c3c54127846a 0x5f40bd805a80cf)) (q (w 0x4ae279826680b7 0x7c2049c09310dd 0x5422f40af815e 0x52e0f683048263) (w 0xf1c0cd80490509 0x2c432c827f0cfa 0x11e110804682b3 0xc720dfc1110551)))) (q (q (q (w 0x23a200ec01d003e 0x874212401f8366 0x1f2c59687708397 0x56c09f41df834e) (w 0x5c40b7821283e3 0x8560d387708427 0x8420e8c21703a1 0x27c213421d8442)) (q (w 0x8d60b287308447 0x1d4a131c15b0ee9 0x9e601386f3046a 0x3dc1ca830d131d) (w 0x197a07bc2270432 0x1d1a127c24f053a 0x27a077c30f01de 0x1ec4076428d8572))) (q (q (w 0x8fa076c65b0852 0x69215cc4fb09fa 0x86432641a583b2 0xb4e01387308587) (w 0xd520b7c16f0bb5 0xb045ad42d781ae 0x66e0aa819b0426 0x24a160c15f0f09)) (q (w 0x16942584093856a 0x6c2171c1030212 0x1eb40d241b1880e 0x1f420d2c85d1092) (w 0x6e442242e58e36 0x90c0ea8103022e 0xcb42b484070496 0xa0437687b910aa))))) (q (q (q (q (w 0x6c026821885cf 0xbac1548155064a 0x1be4217824b05da 0xc2c186860d0302) (w 0xa04376814d0c2a 0xed4171884485db 0x10d40ea82f10272 0x10bc06f824b0aca)) (q (w 0x2c340b286f90ed2 0xb9c11782750e8e 0x21540c282ed0766 0x9fc33e886f0f72) (w 0x1bb4365814d0d6a 0xbb206fc4ed0502 0x37c21382570456 0xc8c36a886709da))) (q (q (w 0x21543dc88610fde 0x19d4117823481bf 0xb4a09cc4270766 0x1f9433a822b82ca) (w 0x4da117c0190f22 0x14f42a085eb03ea 0x29d40a4818109aa 0x1d7c3a6876301f2)) (q (w 0x1ca2016c765005a 0x1db43bf8165004e 0xb141a4802d01f3 0x9fc36e8309058e) (w 0xb141a4802d02b6 0xc2413f86dd058e 0x1dec186830b061e 0xb606f822f09ba)))) (q (q (q (w 0x15041cb80b507f5 0x183453a82610d3e 0x9fc36e82c50692 0x1ef442c80b10cb2) (w 0x1fc4186830b10d2 0x4742a0823a816b 0x10cc1cc8224823b 0x95c1268d13161a)) (q (w 0x9fc37e830b016a 0x29ac3de88590fe2 0x1b2c431886909da 0x13b408e84dd0502) (w 0xb4431862310d2 0x9fc19186dd0daa 0x105c288402d81be 0xf242c382250a3a))) (q (q (w 0x13b416e887901e6 0x278c0d988670a7e 0x61c21389971166 0x21843f783110dca) (w 0x26f205ac8550f72 0x101c4c586df032e 0x37455f8463070a 0x151c0c081f50292)) (q (w 0xe7433a82c50a8a 0x80c3308aff0556 0x19f437e86cb0dda 0x9fc140851b08d2) (w 0x1f943c887e90d92 0xb405a87010b02 0xaa402c82ca805b 0xc5c02882ef03d6))))))) (q (q (q (q (q (q (w 0xa0436581850a6a 0x12c407f405984e6 0x30407d40b58206 0xbbc0f582a90302) (w 0x14d418b805900a2 0x9cc14086cb030a 0x16340d880b480a3 0x3fc08487750996)) (q (w 0xa0437687db0206 0xa1202cc3230daa 0xa44026824b0486 0x7643ff87fb0346) (w 0x1640aa8c050a86 0x146c289814d0c2a 0x1b5446082810d96 0x20043ed87ff0646))) (q (q (w 0x1360168805100e 0x3f4689853f00a1 0x1bf436a88c11002 0x1fec3ca827f0646) (w 0x16042e787ff0fb6 0xb60168805009a 0xc242f487110bcd 0x1bf426a8139009b)) (q (w 0x1fbc3f4827f0dba 0x2362028cd61027e 0x9c39d40b5833a 0x45c3d1883b02be) (w 0x285a028c13f00a2 0x4e418485e90e22 0x9fc36e86fd0982 0x3063f787f10fd2)))) (q (q (q (w 0x884185830d02b1 0x43c42a8d3309ba 0x3e43a540df90c2 0x1dc4069814281e7) (w 0x1bcc0a440f9910e 0x1dac257800d080e 0x3ca07dc15b0986 0x1d3401340f38212)) (q (w 0x57c0ad87270ebe 0x5440a486f301e6 0x40c0dc8407005a 0x30406f814d0d52) (w 0x3ec3c540f380a2 0x37c0a686a901e6 0xb402880c10212 0xc402640518206))) (q (q (w 0x1fa43ef8139140e 0x9fc37e86dd0fe2 0x3063f782a9017a 0x1f94060822b1951) (w 0x30602882a90f22 0x34cc69880ef0881 0x144422822110ce 0x5943a040df8182)) (q (w 0x1d407b40ef8ec6 0x3ce162814e80eb 0xc2c186804d0349 0xc426e877b0442) (w 0x1b74144895f140e 0x2c432c827f0dfa 0x13f45fc404d817a 0xc3416281a501da))))) (q (q (q (q (w 0x13743bd82210616 0x1340a480cb01db 0x1b7430a865902aa 0x9fc0a680b10552) (w 0x30406f802d0512 0x3cc148404d80a2 0x1dec3e6830b061a 0xb438d84dd194a)) (q (w 0x13415480c101be 0x57c04f404d80a2 0x9c14684dc81bf 0x13602687bd10b2) (w 0x1e4a079c0750381 0xc0a880ad006a 0xd40bd810681ef 0x3ee1f6800302a2))) (q (q (w 0x10a40fc865f0ba5 0x3f63dc8867053a 0x18401a817d01f5 0x3a450c80ad01b6) (w 0x18615480bd02a2 0x32c076828901f9 0x19640aa80610292 0x2c415486dd0c2a)) (q (w 0xb5c144827f029a 0xd4056882880c3 0x2b6001815101d2 0x31406580f30ed5) (w 0x55400d80ad0292 0xaa433e8615017a 0x21643de827f029a 0xb4060806110de)))) (q (q (q (w 0xdda030c04d00a2 0x34c0a4843108d2 0x1fbc3f487c1073a 0x5a056c0bd005a) (w 0x34c0a480c189e6 0x1d416a40db8fae 0x1bec06587cd0f1a 0x36c06081491956)) (q (w 0x19f4016804d015a 0x18540aa801b04fe 0x14403082a9029a 0x1f5c0318426809b) (w 0xb1c0f8875c80a3 0xc4408b8845084e 0x1341178311025e 0x78444c829480c3))) (q (q (w 0x94405a860480eb 0x44403a80cf0546 0x56c3a94075822a 0xc7c03a82a90186) (w 0xe7457f8343013e 0x1fbc3f487e30f82 0xa0448287e50f22 0x1342e7827f0cfa)) (q (w 0x1c6203ac02d00c2 0xc440fc822d022e 0x9fc33e806d00ea 0x186030804d0b9e) (w 0x37433a84c30445 0x9e203ac00d01d2 0x13cc1328267080e 0x173c08180750292)))))) (q (q (q (q (q (w 0x1f940168061009a 0x53435487ef0f22 0x2b607b80e880eb 0xa741138b6100a9) (w 0x9fc33e8aff00f2 0x2b40a480cb00ab 0xaa40aa80bd0036 0x1340a6861500ea)) (q (w 0x1e443f28061005a 0x131c09540758fde 0x4b405b40ad8f12 0x3a400680dd015a) (w 0x742006c10302a2 0x2c40c382891a66 0x912056c8550622 0x9ea05ac4ff09fa))) (q (q (w 0x16c4122825507a6 0xb64228839908d6 0x13cc1328267080e 0x53435484970b9e) (w 0x36e13f870d016a 0x36c0a380d10335 0x196405682bf016a 0x109c33e870d0c2a)) (q (w 0x52413f814d0162 0x173c0818109001a 0x1d41888061005a 0x13cc07d400d809a) (w 0x2d432d40ad85ae 0x1c34065826b03d2 0xaa41c383cf0366 0x5240c3827f084e)))) (q (q (q (w 0x1d4188800d015a 0x184026802d0512 0x173c04987d6801b 0x341178311084e) (w 0x1bbc0d34075809a 0x19f408480f900ea 0x8bc060814904fe 0xb40268061001a)) (q (w 0xafc04b891a80c3 0x18c1c383cf0552 0x1c3405a806100a2 0x61c13f84270366) (w 0x134006822f0622 0x2814014400d805a 0xc240ea404d808a 0x9d416480bf0bce))) (q (q (w 0x1b241bb87550afe 0x29c0ae846908fe 0x1fec3ca87f5140e 0x1cca028c0bd1002) (w 0x3143aa816500ee 0x1463ed80510292 0x1dd453a8087125d 0x201c086853f0d1e)) (q (w 0x1ad430b851b00a2 0x53405886dd0e1a 0x20041f8842b04fe 0x1f6c01687f901fe) (w 0x14600687ff100a 0xca00bc0fb002d 0x1dd2030c7c307da 0x40c08484af0986))))) (q (q (q (q (w 0x101c379893280c7 0x18e08480630eea 0x52403186fb00c1 0x18543548003002e) (w 0x201402884f3029a 0xb400687f50fb6 0x19641098020801b 0x44c0878284802f)) (q (w 0x1463468862805b 0x5d43d886e70f79 0x93c0aa406182e2 0xaa430a809704da) (w 0x18e0a6842903f2 0x33c06481270711 0x9040eb407581a6 0x3c414c807b0492))) (q (q (w 0x942043c281120a 0x1ec14c829704d6 0x8c2024c0490342 0xf3402781e90432) (w 0x3240678147035a 0x114098804c809f 0x55a014c0290716 0x18ec33581530092)) (q (w 0x329443f872e808b 0x5840b480370072 0xde01780b10cb2 0x12619d8d2b0805) (w 0x15b42038c850649 0xd72026c2810dda 0x2f423340938a36 0x3601b800c814f)))) (q (q (q (w 0x3340b880d50535 0x2b60d088c70532 0xf34463804b0351 0x13ba05ac7910fd2) (w 0x91c18680ad0f5a 0x71c3bd8273016a 0x9fc33e822109ba 0x1bb4058866b0cb2)) (q (w 0x13e42b440ad8502 0x25c16140b589fe 0x6c0b881eb03ba 0x2e8c14982970096) (w 0x12e0d083cd118e 0x2e8c185819909dd 0x1fa43d68247061a 0x12e11081330096))) (q (q (w 0x145420d851916f5 0x11942318385080e 0x2c43358299017a 0x25424282810d96) (w 0x2b43b581a1017f 0x1c0453f82ab10c6 0x19f42d582890ef6 0xa0437680b504fe)) (q (w 0x68414c40c1848e 0x32e110823e818b 0x1132018c03109d1 0x740eb863f0492) (w 0xab410e85db03d6 0x68428d851f066a 0x11243f587db0032 0x1e443f287e9037a)))))))) (q (q (q (q (q (q (w 0x9fc33e8289006e 0x1bb436580b10cb2 0x1554602401d8502 0x2004460844b0402) (w 0x2fa066c2890ffe 0x1d9405681a10556 0x19f4144885d0096 0x91c05a866b04fe)) (q (w 0x1b5400e80cd0dda 0x196414086cb050e 0x219c2d580370162 0x9fc33e871b14fe) (w 0xa1c36a801d019a 0x2c432c82810d96 0xd245d1404b806e 0x91c1cf81a10402))) (q (q (w 0x46469c89a0815b 0x11140c0819f0a7a 0x8843bd81c70bb6 0xc3405682e5130a) (w 0xe7c0b783090616 0x33402581d908a6 0xdc00e8247016a 0x9fc36e867d0512)) (q (w 0x1b2c058866b0cb2 0xa1c36a82810dda 0x3343ed401d8b9e 0x1b2c0588659006e) (w 0x12e14386d50502 0xe141da83f51669 0x28e4343821d016b 0x1fac3f881a1139a)))) (q (q (q (w 0x9fc36e87e9037a 0xa0436580b10cb2 0x7402582870daa 0xdc060806c817f) (w 0x12c13f867d0512 0x142036c0bf003a 0x1b412381d9015a 0x19ac025801d017e)) (q (w 0x5ba00ec0b10cb2 0xc7c222404b82e2 0x88421640518a7e 0xcec4a0804880db) (w 0x13cc00e82890093 0x32414d40ad801a 0xab4158865900f6 0x2c402381a1008a))) (q (q (w 0x1e443f4877b09ba 0xdc3ed82210fca 0xc7c36e8444817f 0x1dec26e827f055a) (w 0x2fa060c71b0442 0x1e54038401d803a 0x201c400801d0ff6 0x218a038c037015a)) (q (w 0x88438088690402 0x2b400e80b10cb2 0x1c04434401d80e2 0x74c10b88c680e3) (w 0x201c4608a38815b 0x5403e40bf9002 0xb840bb8030819b 0xc62d5805d08fa))))) (q (q (q (q (w 0x176a02ec0370115 0x7a045c77b0542 0x13743bd82ed0cb2 0x1f343c681fb0162) (w 0x16ac27980490fa6 0x1f0401b87c3001a 0x1c0400e87d9194a 0x7401b87c10f86)) (q (w 0x34606f87308093 0x884012808d0766 0xdc3c887e50fb6 0xabc49a40d58092) (w 0x1c3430b807712d6 0x9fc012842b0646 0x12401b88070ff2 0x34426e402581aa))) (q (q (w 0x1f943c88037004e 0x8f405e86cc81a3 0x242402c82fb0552 0x23042308323100e) (w 0x1f6c3ff880100ba 0x1240068011006e 0x437b842e80b3 0x603d8079053a)) (q (w 0x137402389b504e6 0x643c980910646 0xdc3c887e5037a 0x3400885ab003a) (w 0x15a206dc0030092 0xf1c2bf8ba505d6 0x2440cb8bf7035e 0x1e467a8ce907b2)))) (q (q (q (w 0xc2c18682ab00f6 0x13743bd82d1136a 0x4411080370646 0x3402482cf0006) (w 0x36e02c85cf01b6 0x1184048807b03ad 0x1fc43c98047030a 0x1f943f587e9037a)) (q (w 0x137413982810d96 0xa141e340dd8ef6 0x24403c88591ad2 0xb441868701034a) (w 0x9cc02580dd0176 0x2c426e877b0cb2 0x36c110801d006e 0x124006801100b2))) (q (q (w 0x35c05d40dd8006 0xc06e80130fbe 0x340248011006e 0x103c04b856c8177) (w 0x26d41398001037e 0x1f8c19184dd008e 0x1e443f281bd0032 0x342d5801d006e)) (q (w 0xc2c186802c8033 0x13740ec8063078e 0x19ec0b6864b0442 0xfb435e890d0f26) (w 0x4400e80370006 0x1c2016c4f3001a 0x142031cd6100c6 0x2f7c0da405184e6)))))) (q (q (q (q (w 0x8a402940d796d2 0x5ec034405384ba 0x44001805302fa 0x36a029c1f306da) (w 0xb04390406983de 0x13b400f82ec81b7 0x7e058865903b2 0x47c02581a501b6)) (q (w 0x1964187830b061a 0x13743bd89b50c2a 0x64191814d0162 0x7401b80690062) (w 0x8842e7800d0b56 0x216400f401980b2 0x1dec030807110c6 0x2ec012870109ba))) (q (q (w 0x6400685ab01aa 0x27c0b587748033 0x17443f873302be 0x2c432c80370fb6) (w 0x54503807e803f 0x9c42798403059a 0xde029802583e6 0xb600c802d0091)) (q (w 0x12400c8037003d 0x1c04031401f801a 0x2c432c804b01a2 0x12400c8037003a) (w 0x3600f802d001a 0x100a00cc4910369 0xba4006401d81ae 0x2184230886e803f)))) (w 0x30dc4dc8442805b 0x1bf43e9886710d2 0x3784fe 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,503638508511097500389883162439282801655823),(1,1794187),(3,117660295028871),(6,186),(8,16711606407),(10,1728663),(11,1950113618595282958),(12,1139547609687597170),(14,76473745587107379572523122),(15,59),(16,15975330763532558155790),(17,119309226369078),(18,139104932806770),(19,54979943743505),(20,968390481808998553),(21,12550856818),(22,9298275971835617959978),(23,1581239),(24,1139547609553887347),(25,963870935370252352),(26,118211594346631),(27,9298276011422532919402),(28,12952461335),(29,8338914727844826472562),(30,1134992874849968189),(31,139102583791803),(32,517972787999858726),(33,75264635254997320633229446),(34,15975393834818733531158),(35,54979943743502),(37,20267409443),(38,66194370739048437453832234),(39,32040334510305874536521751),(40,61147023404444538569972634036977664034),(42,309521583517029978667911077894),(43,124252666609747),(45,623996740358795194363834056818),(47,76171477238713925323776114),(50,139100771770541),(51,1135043456009134108),(53,1116998272919207993),(54,11807033205447031865409),(55,105562847576088),(58,2656650932426570391562),(62,9335174016365933805682),(64,157239827316758),(65,1121515618656944322),(66,981902928548782195),(67,284758551490908690920822325270),(68,6912663569),(69,11142657677118979711018),(70,1950113618595168273),(71,517972787932250150),(73,4464575984431777759257),(74,14362787926),(78,5756032738067560767504),(80,121510599205058),(81,12953493681),(83,118211594469399),(85,1121515617918664857),(86,11142315362309909176365),(87,981901281160552563),(88,432),(89,100065759125527),(90,44535254671375),(91,14429650968),(92,1139516821147631788),(95,13356577722032647127104),(96,4612172463266599460898),(98,1396172513025081366),(99,986406528108871734),(101,202317388120129),(102,9335174016365934305394),(107,76473745551076383328977010),(108,98968060395688),(113,9187460452737296728210),(114,6899911046515666509959),(115,995413729243398294),(117,9334894775043940892811),(119,6845300752),(120,180238),(122,9335169528157993132184),(131,1017933926738837618),(141,7084400972809869197339),(144,5755947167478973161532),(145,8080516178031825715357),(148,9298023790049640628246),(153,175926223011896),(154,563016481593188412),(157,180241),(158,3357559653233391280150),(160,100065222336566),(162,9335169497371130560627),(165,465521978768795551508016021619),(166,428),(168,120410953375858),(170,19193348110),(183,166030618214435),(185,864754907847589938),(188,873792345753075846),(191,13578425000093626638381),(192,14905419600110310195234),(193,1121499123901980838),(198,120960776306882),(200,292764215570391063),(201,134704738541683),(202,4362412057),(211,12215099446),(213,11275657350),(214,56628540162062),(219,940943845724080294949532033122),(221,9150449851753615007760),(223,6107086867),(225,12952879120),(226,1072090531616993042837090254854),(227,175926222970921),(228,4206249497711379677239),(229,1121520566727778418),(230,7158178972145177116786),(235,32342455257716895141478406),(238,10994736881380184383498),(239,104580126996805420352987190),(241,11544125578),(242,107212048482320),(243,9335169523759611019379),(246,819754100241612915),(249,139104933027954),(253,100063276458038),(254,321),(255,1787947744971800582),(266,12214255644),(268,1823976541990764550),(281,134704335839346),(283,202317387923504),(284,986406525491798130),(298,1711436585662906428),(300,13208413755560050876471),(301,1139531114798833811),(303,102816350888050),(305,105563384447004),(311,30790016974870),(315,1121516718168580210),(318,1139534964968824946),(319,413),(320,420),(321,9150454358104304099480),(322,31133529438102815655477258),(323,416),(325,424),(333,50180385232885341968700090921890496518),(334,222653386473487),(335,124259646742642),(340,213014),(347,1121520566459342962),(348,24696889392),(362,100065826226192),(377,1017933926738862194),(393,134705007009907),(394,111060204527687),(395,517973337956999210),(398,517972787932479526),(401,3408064),(402,58830449360938),(403,9298280510623979987059),(404,2515266397298923014271456770277404),(410,21475369020),(413,1139547610090455154),(414,9297807598024261525520),(419,1099002568590942322),(422,102816619348115),(425,1139547610761625714),(427,175930249584669),(439,9335169497370795016307),(440,76473708626048742719709299),(441,68727262249052),(443,66527366414392),(455,13208413755560050876454),(472,869297544769151130),(475,139101174407347),(476,1139547609687883890),(483,3221569574),(486,56628540211214),(490,6936818044912748806259),(493,4362534929),(495,68727262240860),(497,86446092173686434242977856),(498,66527366348848),(499,864754355071877158),(508,990912328974811250),(511,15975704609032015052814),(513,1139547610090717298),(516,175926223011888),(524,6899902032168378056819),(525,63779392602162),(527,1017931725836279922),(531,4362567736),(535,921139219441970303187357696050),(543,950359589014364275),(549,13208733547967770591296),(560,563013182521401386),(577,3481903),(588,111829881506892948152139803),(621,19193348113),(622,532540),(629,100065222123536),(633,227),(695,1378133375638200343),(709,66524816007216),(723,19194372110),(724,1135043461982617780),(749,166030618214438),(770,14315123789751604543522),(771,2312442300355490579888528234397714),(778,3514655),(785,138555109113961),(797,3547423),(802,3186987),(812,3547439),(821,3547447),(835,1657393389530382401),(858,3514715),(868,66528238952536),(869,3449191),(870,100617260548230),(874,3416427),(880,563016481593065532),(886,3449203),(909,8120705079),(951,114362498007115),(957,532536),(981,103366643826860),(987,14161502355),(989,114362766442567),(1045,981902378725490711),(1081,12886081585),(1087,20267221009),(1094,103366643605651),(1095,3547457),(1104,19193315345),(1112,118761685704839),(1113,3481959),(1120,105560834596928),(1123,1360143716006101034),(1132,11437526296992653131814),(1154,3449143),(1158,864771402066083904),(1161,139102919434394),(1179,3506368),(1185,1288079524898250777),(1187,3416445),(1196,1139516821147631770),(1200,869297543829495962),(1205,3416411),(1212,139104932561077),(1213,120960977617035),(1219,1134992875118403645),(1242,3416435),(1243,869297544030929050),(1263,990912328639144083),(1265,3481963),(1276,102816283836554),(1278,1711436585058926652),(1287,1657393389530382384),(1293,100065222246415),(1296,120410617782426),(1304,136903627784342),(1308,1630371791766306890),(1331,139104597278924),(1333,1612355193965133894),(1335,1396163716999209010),(1343,175926222970905),(1369,1558314196654506013),(1376,1139516821147680944),(1379,1139516821147566234),(1411,139104932790485),(1417,157236001693710),(1457,102816485294234),(1465,9664512049),(1486,11031603344631304355874),(1520,139104596877450),(1528,139104597016748),(1530,7969961829223346929810),(1531,136905573728423),(1562,109417084698887048829337642),(1603,968375087236694151),(1621,117659959230487),(1622,83566575018007),(1647,157236269916177),(1651,91284894117785883143143462),(1655,136905573728409),(1694,13208386729564038815799),(1695,10552672637125198479484),(1704,7158178974346951868550),(1715,1486308278656393226),(1718,1116958686003912803),(1739,21475369016),(1742,11879669898)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577354 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x32024c2530019 0xccc00640538656 0x1760e6800c80b3 0x32030c1250019) (w 0xbfc006406385fa 0x1c6181800c80d3 0x3203fc3390019 0x7c0ee409f860e)) (q (w 0x346198800c8177 0x3206ac25f0019 0x1edc00640db866e 0x37e4ef800c81bb) (w 0x32074cac70019 0x26dc00640ed9582 0x3de00f856e81e7 0x32072c0e50019))) (q (q (w 0x7c67340f9911a 0x3f600f832881f7 0x3207fc3b10019 0xd3400640eb81d6) (w 0x3d607a800c8213 0x32086c9f90019 0x48c006410f87aa 0x44e4b0800c8223)) (q (w 0x3208ac7ab0019 0xa0c006402b8056 0x4660c1800c822f 0x181a08ec4190019) (w 0x96c006411f803e 0x196032800c8247 0x32092c41f0019 0x1c006412792b2)))) (q (q (q (w 0xfe01f800c800f 0x32095c1b70019 0x2e4006412d96c6 0x4be6a8800c8173) (w 0x722098c01f0389 0x52c0064137803e 0x13e00f804e801b 0x2022c01f0089)) (q (w 0x7ec2b64001803e 0x7e06480970132 0xec179805f00b5 0x12941dc403b82a2) (w 0xa7c4bd405b80c6 0xd1c0a8803b0b52 0x35b4430403b85e6 0x1f4423087d880bf))) (q (q (w 0x4e6184807080c7 0x2be2318b07015d 0x1022021c0430201 0x69c3b887d90642) (w 0x42c10a41018f86 0x3c40aa8b131056 0x42e0a68615012a 0x1d02031c0630fa5)) (q (w 0x1f6209fc74308c2 0x50e3eb87d3026a 0x100a080c1fd0201 0x1c202dc33b00b6) (w 0x6c1544147839e 0x6e0a6861502aa 0xd6a0a4cc351001 0x21fc275414b85b6))))) (q (q (q (q (w 0x2f840c980ec829f 0x2a400584631b3a 0x49c01f81ed087e 0x288407380948017) (w 0x2a41558a6f01be 0x3fc11e81ed087e 0x3b600181e3021a 0x83a07fc077027d)) (q (w 0x34fc07f81ad16e6 0x18c076816902c2 0x53430a800b039e 0xa04482828b0906) (w 0x4d409088408017 0x2184044874681db 0x21a43118d3c8243 0x12d406f412790c6))) (q (q (w 0x48409380ed0dc2 0xc2406e814302d2 0x3a4089810f023a 0x3b614588b30016) (w 0x312093c1270fb1 0x39c3ec88631956 0x31606f8a2113fa 0x202021c0ab0085)) (q (w 0x39c02180c51956 0x37c51084b50626 0x9fc386814d0c2a 0x141848281120a) (w 0xa6410580fe800b 0x32ac04a81df0216 0x53435a81671462 0x1469f8281120a)))) (q (q (q (w 0x29405482df02d2 0x27c06c80dd047a 0x44c079810f023a 0x3b40a6861501d2) (w 0x32b413740058016 0x2e14089050526 0x1fe43ba894300dd 0xc2403f84dd0f86)) (q (w 0x78a021c9370c2a 0xdba037c0db0006 0x1bc03fc1e703ee 0x1bc021807e80df) (w 0x120c0a74043800a 0x10c439828b078e 0x1ffa021c1cf000a 0x18c093871b08c2))) (q (q (w 0xa2c4598037005a 0xb602181cf000a 0xde078804f02a9 0x20143e182591001) (w 0x4e426e40438ffe 0x1414588b30086 0x1214232402d805a 0x30c0698755012a)) (q (w 0xe140478087017a 0x200422583e70a3e 0x1ffc3e187fb0342 0xa2c459802d000a) (w 0x7ac5ce80fa8087 0x73c46380ee809f 0xa2c241804b004e 0x29fc36e82210572)))))) (q (q (q (q (q (w 0x5fa037c27f0cfa 0xa6c36781810342 0x1bc00680910432 0x19f401685ab038e) (w 0x13743bd82730612 0x2c4010807900f6 0xae414584830096 0x10c13f86dd0442)) (q (w 0x73c04d804c80df 0x6fc00682a90f96 0x1f4c0008091003e 0x16ac010806f03f6) (w 0x26d405885cf005a 0x120c02580050646 0x1dec13983090516 0x10c11082b909ba))) (q (q (w 0x2ea000c27f0dba 0x1d404340438c8a 0x147428f81db009b 0x112c0d08461063a) (w 0x1e543fd88071002 0x1be14588b30ffe 0x14642e805110c5 0xa6c0e780910019)) (q (w 0x1ec02881a1118e 0xae40108309055a 0x13743bd804b038e 0x19f4058806f0442) (w 0xa2c241827f0dba 0x82c05a831c801b 0x1f4c02386871472 0x1f643e181fb00c6)))) (q (q (q (w 0x343c687cd0fa2 0x9fc36e83230daa 0xab4149400d8b56 0x400640818482) (w 0x5ca000c02d000a 0x33c0eb82410b0a 0x14840478087003e 0x1fec400844b0342)) (q (w 0x22cc3ff88050f86 0x1614086ed0516 0x86c02084fb03ad 0xf3401b801f019e) (w 0x1bb40a6861501e2 0x5c414089050102 0x82c1028016801b 0xde0e7812c805b))) (q (q (w 0x176a020c0430c09 0x13746cb82b1009e 0xedc05c40438442 0x11840e1404f831e) (w 0x22cc0938089006e 0x1d02048c04f0516 0x120c43f809b82d2 0xde04880370516)) (q (w 0x14c01b80a30295 0x76c1cd8074806f 0xae40438d3d063a 0xac403685db0692) (w 0x1426e8d970096 0x1b7433e805912f2 0xa2c459848304fe 0x147c02640058342))))) (q (q (q (q (w 0xe6c27d81db02e2 0xc7414588b31a7a 0x1e4020404d8342 0x3415c81eb009a) (w 0x365c02582b10bb6 0x19f4037822109ba 0xa2c241827f0dba 0x9a4002800d8342)) (q (w 0x1444bc8860800b 0x13746cb82b50612 0x143d687ff0442 0x9fc36e867d006e) (w 0x13c0a38062800b 0x1dbc192403780a6 0xf94105838507ea 0xa2c459838f14d6))) (q (q (w 0x1eec18e404180e6 0x28e401683f5076a 0x25e43ec80630d0e 0xc2403980410fae) (w 0x1f0c26e80470442 0x1f440fd87d3006e 0x278c002878d0f9a 0x9fc14580b10dba)) (q (w 0x1543a340018002 0x1603b872b0e7a 0x71c156828f0535 0x1ffc6cb83350442) (w 0x1d2016c7ad1092 0xde69e831d0a3a 0x12e0d087430e56 0x408180390551)))) (q (q (q (w 0x9fc33e802c8073 0xaa400d828b0906 0x204006404d8206 0xe402681a100de) (w 0x408182a9003e 0x3614086ed120a 0x1d043b181630059 0x73c0478764805b)) (q (w 0x13c025810f02c6 0x30c14588b301a2 0x1e5201cc1a100f2 0xda025c17102de) (w 0x20402140378342 0x12c01b884d1002 0x1e401681a10072 0x6c0aa801f0186))) (q (q (w 0x19f408182a909b6 0x19ac31d865904fe 0xa0437686cb0162 0x10ba006c001001a) (w 0x88407b82730082 0x9fc33e8d9709ba 0x7ec3e182810dda 0x1bdc32f87d30fa2)) (q (w 0x1bb4154801f053a 0x408181550502 0x343c680b10c76 0xf2c6b3402d8b9e) (w 0x1fc1928317015e 0x344027810f039e 0x8c0fd802d007e 0x1a6405e87d30fa2))))))) (q (q (q (q (q (q (w 0x1bb4154801f03fe 0x18ec0aa80790502 0x3400d878d0162 0x145a00dc0010206) (w 0x81c11b83b5062a 0x18c29f8a390416 0xa04365827f0dba 0x1f440fd82870daa)) (q (w 0x6c3ec80730fa6 0x2c431d800d02aa 0x842000c0010206 0x394153400d8322) (w 0xafc18c81328037 0x454024836e803f 0x18ec2d383fe8047 0x25c04c841a805b))) (q (q (w 0x81c104808e806f 0x15fc08d8bf08073 0x3ac0b987f90312 0x1b34486823d0006) (w 0x55405e81030212 0x1854008802f01e2 0x2432021c5cf029a 0x12601780030246)) (q (w 0xc40b2815f07c5 0x1dc39980490ff2 0x1854008802f0086 0xb2018c001029a) (w 0xaa2016c0b10442 0xa6c07e8105006e 0x176c2bf81af03d6 0x4640cb8bf70356)))) (q (q (q (w 0x137411082ab04e6 0x2c432c804b0ef6 0x13f40654043805e 0x1ec021804989f6) (w 0x442e78031005a 0xb6000827f0dba 0x243409780610219 0x1fe2018c02f0006)) (q (w 0x1b34095823d0932 0x3c40aa80bd0206 0x1c340a68615005e 0x1b5414086ed04fe) (w 0xc545074043850e 0x1cc105820707ce 0x23041da84610086 0x1b7400880bf0ffe))) (q (q (w 0x201c14386d504fe 0xb4000802f1002 0x6ac0c58326809b 0x443bd82ab0232) (w 0x46000802d009a 0x73c0bc80f90115 0x4bc26e830900d2 0xa9a016c0030062)) (q (w 0x55405e811b028a 0x53430a802f01e2 0xe402040318b9e 0xe3c0cb80650062) (w 0x1b2c0178801100a 0x82c02140318502 0xc440380bf0292 0x1ffc3fc88c1071e))))) (q (q (q (q (w 0x1b2c01788051002 0xc614386d50502 0xf2011c0650045 0x10201cc74102be) (w 0xf6437886909da 0x1cec19e8037037d 0x19c0af80050e8e 0x8c01c803d06ae)) (q (w 0x1374110807b0612 0x124013888f008e 0x12c018827f0dba 0x2c432c802d005e) (w 0x321a002c0010022 0xe3c1bb81970556 0xbc40288010ffe 0xdc429789868047))) (q (q (w 0x16bc03881110196 0x15b42b581cf00be 0x6240cb823d041a 0xc2400d8c87054a) (w 0x1dec26e82210556 0x1bb436e80b10cb2 0x101c07080850502 0x8c13f8007006a)) (q (w 0x1400388b108d2 0x4400082810d96 0x109c04e87488003 0x4015400587b6) (w 0x4602280b0800f 0xacc3bd401b8186 0x20140d080928047 0x1dec3aa87c30ffe)))) (q (q (q (w 0x6c3ff402d80d6 0x401587550f86 0x7cc1a380248037 0x6a012c00109e6) (w 0x94018c06b0ef6 0x299a012c0010056 0x35c02d89130982 0x7cc19d840301aa)) (q (w 0xb4012800109e6 0x40158025012a 0x1b740248016804b 0x4da00bc27f0162) (w 0x302016c0010566 0x1d343b587650a7e 0x2841fc402d805a 0xe4411c83bd07e6))) (q (q (w 0x41c5fa805d0106 0x40158151024a 0x4401640038006 0x884080402d8002) (w 0x254655801b005a 0x401584f30006 0x443b1402d804a 0xa6a011c0010046)) (q (w 0x1e415e831f050a 0x13740df865900f6 0x2c407881950ef6 0x1d443e887cb0fb2) (w 0x884011878d0f9a 0x324158829a8047 0x12c0808273195a 0x1b7432c807b0092)))))) (q (q (q (q (q (w 0x2c43bd84dd002e 0x4015802304fe 0xb4012801b0442 0x5e000802b0062) (w 0xf8400a80e300f9 0xee41a980030806 0xfc279812501a2 0x2e2001c001002e)) (q (w 0x48200ac017022e 0x2c05b81690576 0xc00a823d007e 0x1b243eb400b802e) (w 0x2fd4234800b0fa2 0x3d42bf80150466 0xfc27981250006 0xe00b802f0002))) (q (q (w 0x3c402280770135 0x5c058802f0166 0x5a450d400b8002 0x4200accab01e2) (w 0x15c1ef40118002 0x31c3e584b71566 0x13cc3e98015005e 0xa1c4b581a70ee2)) (q (w 0x4001800b0fb2 0x1cba001c017005e 0x34c008400b811a 0x4a200ac7c30ffe) (w 0x5e001816502b6 0x13ac0dd813d0e51 0x594001401b8e76 0x7424280cc8047)))) (q (q (q (w 0x419d840301aa 0x56c001401d8006 0xc23f818c804b 0xc00080188057) (w 0x1ccc069813a8033 0x72016c0950f86 0x6ea00cc0190982 0x406981371142)) (q (w 0x2a00ec9370c2a 0x74005c78d0f9a 0x760588095005a 0x1fe2015c4c10055) (w 0xb6399877519be 0x32446c821b023d 0x1ca42c5801f015a 0x13ac395873d0e86))) (q (q (w 0x43a387410036 0xa04482827f0cfa 0x1854016828b0906 0x34450401b926e) (w 0x120c00d8077043e 0x24dc30a802d0516 0xac016800b001b 0x2c430a801d04fa)) (q (w 0x42798019126e 0x2e012800302ca 0x1cca00cc0230039 0x8c3e187ff0112) (w 0xc13b80288037 0x5a00ec0010396 0x2540a080d30022 0x8c279800b003a))))) (q (q (q (q (w 0x1dc01040178036 0xc841a487290eda 0x15fc1b9825509fa 0x34fc25a82ab19de) (w 0x12440ad818d000a 0x251c30a80b10006 0x8c0058323126e 0x415b80170036)) (q (w 0x34c098400589e6 0x1dc50d807b09d6 0x2c400280950216 0x160008023002e) (w 0x2c000803b0031 0x98a000c00509e6 0x11fc23184071566 0x1fe40088095017a))) (q (q (w 0x1f0c3ff8807002a 0x59400640118006 0x14000800302b6 0x1f3401382d4800b) (w 0x4400180050f1a 0x2c191896b0002 0x60018167000e 0xdac00040038012)) (q (w 0x1e1b38000800b 0x2004c00f0001 0xda4000400b8026 0x3e3cc8000801b) (w 0x3c2008c8130001 0x1c002880b014e 0xcc3e340058002 0x18542238b13008e)))) (q (w 0x240058005029a 0x1600780110002 0xfcc03b840503c9 0xc000800500e6) (w 0xd000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h31 h39 h55 h56 h59 h61 h79 h80 h95 h103 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have good : Claims4 f s2577354 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4074 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1121 82),(R u112 (R u103 Z2042 103) 112),Z3319⟩,⟨(R (R Z347 u79 79) u87 87),(R u82 Z1325 82),Z2257,Z3616⟩,⟨Z615,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1742 98),Z2966,Z3954⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4098,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 (R u23 Z1191 23) 56),Z2109,Z3399⟩,⟨Z429,(R Z1388 u95 95),(R Z2302 u61 61),Z3716⟩,⟨Z653,Z1516,Z2656,Z3884⟩,⟨(R u23 Z935 23),(R u98 Z1826 98),Z3004,Z3996⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4128 u117 117),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1239,(R u98 Z2160 98),Z3491⟩,⟨(R u15 Z517 15),Z1410,(R u112 Z2358 112),Z3765⟩,⟨(R u80 Z701 80),Z1547,(R u56 Z2756 56),(R Z3912 u115 115)⟩,⟨(R u82 Z1000 82),(R u103 Z1893 103),Z3113,Z4034⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4156 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1282,(R Z2218 u111 111),Z3572⟩,⟨Z558,Z1439,(R u112 Z2472 112),Z3828⟩,⟨(R u112 (R u80 Z819 80) 112),(R u34 (R u1 Z1666 1) 34),Z2912,Z3933⟩,⟨(R (R Z1071 u87 87) u117 117),(R u98 Z1948 98),Z3222,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u23 Z1135 23),Z2067,Z3325⟩,⟨(R Z374 u16 16),Z1341,(R u112 Z2262 112),Z3620⟩,⟨(R u15 Z621 15),Z1500,Z2597,Z3866⟩,⟨(R u82 Z906 82),(R Z1768 u39 39),Z2972,Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4102,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1199,Z2116,Z3437⟩,⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),Z2320,Z3722⟩,⟨(R Z665 u79 79),Z1525,(R (R Z2694 u115 115) u120 120),Z3896⟩,⟨(R (R Z965 u87 87) u115 115),(R u98 Z1836 98),Z3017,Z4003⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4141 u115 115),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1251,Z2172,Z3498⟩,⟨(R u15 Z524 15),Z1414,Z2363,Z3786⟩,⟨(R u15 Z737 15),Z1617,Z2799,Z3917⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R Z3121 u123 123),Z4039⟩⟩,⟨⟨⟨Z262,(R Z4161 u117 117),Z262,Z262⟩,Z1288,Z2223,Z3578⟩,⟨(R Z563 u79 79),Z1447,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3833⟩,⟨(R u112 (R u80 Z823 80) 112),(R u98 (R u65 Z1692 65) 98),(R (R Z2934 u59 59) u61 61),Z3938⟩,⟨(R u18 Z1077 18),(R u119 (R u103 Z1987 103) 119),(R (R Z3227 u125 125) u128 128),(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4088,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),Z2091,Z3333⟩,⟨Z406,Z1355,(R u112 Z2268 112),Z3639⟩,⟨(R u15 Z631 15),Z1504,(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u82 Z912 82),(R u103 Z1790 103),Z2990,Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4118 u115 115),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1222,(R u34 Z2126 34),Z3460⟩,⟨(R u65 Z452 65),Z1399,(R (R Z2326 u111 111) u125 125),Z3737⟩,⟨Z669,Z1530,Z2710,Z3902⟩,⟨(R u18 Z972 18),(R u98 Z1841 98),Z3087,(R Z4007 u117 117)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1260,(R Z2193 u59 59),Z3538⟩,⟨(R u15 Z530 15),Z1425,(R u112 Z2369 112),Z3800⟩,⟨(R (R u15 Z746 15) u16 16),(R (R Z1629 u16 16) u31 31),(R u56 Z2870 56),Z3923⟩,⟨(R u23 Z1025 23),(R u34 Z1917 34),Z3195,(R Z4044 u115 115)⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1297 18),Z2239,Z3591⟩,⟨Z574,Z1464,Z2512,Z3840⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),Z2948,Z3944⟩,⟨(R u82 Z1103 82),(R u119 (R u103 Z2000 103) 119),(R u63 Z3265 63),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4092 u115 115),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 (R u23 Z1186 23) 56),Z2097,Z3341⟩,⟨(R u1 Z421 1),(R (R Z1367 u31 31) u59 59),Z2294,Z3665⟩,⟨Z637,Z1512,Z2647,Z3880⟩,⟨(R u23 Z922 23),(R u34 Z1801 34),Z2995,Z3990⟩⟩,⟨⟨⟨Z159,Z4123,Z159,Z159⟩,(R (R Z1232 u87 87) u120 120),(R u98 Z2148 98),Z3465⟩,⟨(R Z507 u66 66),Z1403,Z2348,Z3745⟩,⟨Z681,Z1536,(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨(R u18 Z985 18),Z1872,(R Z3095 u59 59),Z4013⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4151,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,Z2200,Z3543⟩,⟨Z546,Z1430,Z2380,Z3806⟩,⟨(R u80 Z814 80),(R u80 Z1649 80),(R u56 (R Z2880 u55 55) 56),Z3927⟩,⟨(R u23 Z1038 23),(R u98 Z1937 98),(R Z3200 u61 61),Z4049⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u18 Z1306 18),Z2253,Z3602⟩,⟨(R u80 Z596 80),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1735 98),(R Z2962 u123 123),Z3948⟩,⟨(R u82 Z1113 82),(R u56 Z2030 56),(R u63 Z3271 63),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4076,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1126,(R u103 Z2044 103),Z3321⟩,⟨Z353,(R u82 Z1329 82),Z2258,Z3617⟩,⟨Z618,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R u82 Z901 82),(R u98 (R Z1745 u66 66) 98),Z2968,(R Z3955 u115 115)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u23 Z1192 23) 56),Z2112,Z3405⟩,⟨(R u65 Z437 65),(R (R Z1389 u95 95) u123 123),Z2307,Z3718⟩,⟨Z654,Z1519,(R u56 Z2665 56),Z3885⟩,⟨(R u23 Z936 23),(R u98 Z1827 98),Z3007,Z3997⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4130,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1242,(R u98 Z2161 98),Z3493⟩,⟨(R u15 Z518 15),Z1411,(R u112 Z2359 112),Z3773⟩,⟨(R u80 Z713 80),Z1551,(R u56 Z2757 56),(R Z3913 u117 117)⟩,⟨(R u82 Z1007 82),(R Z1903 u117 117),(R (R Z3118 u123 123) u128 128),Z4035⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4157 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1283,(R (R Z2219 u111 111) u123 123),Z3574⟩,⟨(R Z559 u79 79),Z1441,(R u112 (R u80 Z2474 80) 112),Z3829⟩,⟨(R u80 Z820 80),(R u34 (R u1 Z1668 1) 34),Z2921,(R Z3934 u115 115)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4082,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1141 23),Z2076,Z3327⟩,⟨(R Z378 u16 16),Z1343,Z2265,Z3632⟩,⟨(R u15 Z622 15),Z1501,Z2598,Z3868⟩,⟨(R u82 Z907 82),(R u103 Z1777 103),Z2977,Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1200 56),Z2117,Z3439⟩,⟨(R u65 Z447 65),Z1394,(R (R Z2323 u111 111) u125 125),Z3724⟩,⟨(R Z666 u79 79),Z1527,(R (R Z2695 u115 115) u120 120),Z3898⟩,⟨(R (R Z966 u87 87) u115 115),(R u98 Z1837 98),Z3071,Z4004⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4142 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1254,Z2174,Z3517⟩,⟨(R u15 Z525 15),Z1415,Z2365,Z3787⟩,⟨(R u15 Z739 15),Z1619,(R (R Z2800 u117 117) u120 120),Z3918⟩,⟨(R u82 Z1012 82),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),Z4040⟩⟩,⟨⟨⟨Z283,Z4165,Z283,Z283⟩,(R u18 Z1290 18),Z2226,Z3579⟩,⟨(R Z564 u79 79),Z1452,Z2488,Z3835⟩,⟨(R u80 (R Z824 u79 79) 80),(R u98 (R u65 Z1694 65) 98),(R (R Z2935 u59 59) u61 61),Z3939⟩,⟨(R u18 Z1081 18),(R u119 (R u103 Z1990 103) 119),(R Z3228 u125 125),(R Z4060 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4089,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),Z2093,Z3335⟩,⟨(R u1 Z411 1),(R (R Z1363 u31 31) u59 59),Z2269,Z3641⟩,⟨(R u15 Z632 15),Z1507,(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨(R u82 Z914 82),(R Z1796 u115 115),Z2991,Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4119 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1225,(R u34 Z2131 34),Z3462⟩,⟨Z460,Z1400,(R (R Z2328 u111 111) u125 125),Z3738⟩,⟨(R Z670 u79 79),Z1533,Z2719,Z3903⟩,⟨(R u18 Z981 18),Z1850,(R Z3092 u59 59),(R Z4008 u117 117)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4148,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1262,(R Z2195 u59 59),Z3539⟩,⟨(R u15 Z531 15),Z1426,(R u112 Z2370 112),Z3801⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),(R (R Z1630 u16 16) u31 31),(R u56 Z2871 56),Z3924⟩,⟨(R u23 Z1027 23),(R u34 Z1922 34),Z3196,(R Z4045 u117 117)⟩⟩,⟨⟨Z300,(R u18 Z1299 18),Z2243,Z3594⟩,⟨Z575,(R Z1468 u31 31),(R (R Z2537 u115 115) u117 117),Z3841⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1730 98),(R (R Z2959 u123 123) u125 125),Z3945⟩,⟨(R u82 Z1107 82),(R (R u103 Z2006 103) u111 111),(R u63 (R u56 Z3266 56) 63),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4093 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u23 Z1187 23),Z2102,Z3392⟩,⟨(R u1 Z423 1),Z1370,(R Z2297 u61 61),Z3670⟩,⟨Z638,Z1513,(R u56 Z2652 56),Z3881⟩,⟨(R u23 Z924 23),(R u34 Z1802 34),Z2997,Z3991⟩⟩,⟨⟨⟨Z172,Z4125,Z172,Z172⟩,(R (R Z1233 u87 87) u120 120),(R u98 Z2151 98),Z3467⟩,⟨(R Z509 u66 66),Z1404,(R Z2351 u48 48),Z3749⟩,⟨(R Z692 u16 16),Z1539,(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨(R u82 Z997 82),(R Z1874 u39 39),(R Z3096 u59 59),Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4152,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,Z2205,Z3553⟩,⟨Z547,Z1433,(R u63 Z2394 63),Z3823⟩,⟨(R u112 (R u80 Z816 80) 112),(R (R Z1654 u95 95) u128 128),(R u56 (R Z2881 u55 55) 56),Z3929⟩,⟨(R u23 Z1039 23),(R u98 Z1938 98),(R Z3201 u61 61),Z4050⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u82 Z1316 82),(R u112 Z2254 112),Z3613⟩,⟨(R u80 Z597 80),(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1736 98),(R Z2963 u125 125),Z3950⟩,⟨(R u82 Z1115 82),(R (R Z2033 u39 39) u48 48),(R u63 (R u56 Z3273 56) 63),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4077,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1130 23),(R u112 (R u103 Z2046 103) 112),Z3323⟩,⟨Z360,(R u82 Z1332 82),Z2259,Z3618⟩,⟨(R u15 Z619 15),(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3862⟩,⟨(R u82 Z902 82),Z1746,Z2969,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1196,Z2114,Z3418⟩,⟨(R u65 Z440 65),(R (R Z1390 u95 95) u123 123),Z2309,Z3719⟩,⟨Z663,Z1520,Z2671,Z3886⟩,⟨Z941,(R u98 Z1828 98),Z3015,Z3998⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4131,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1247,(R u98 Z2163 98),Z3495⟩,⟨(R u15 Z519 15),Z1412,Z2361,Z3774⟩,⟨Z722,Z1552,(R u56 Z2767 56),Z3915⟩,⟨(R u82 Z1009 82),Z1905,(R (R Z3119 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨Z249,(R Z4159 u117 117),Z249,Z249⟩,Z1285,(R (R Z2221 u111 111) u123 123),Z3575⟩,⟨(R Z560 u79 79),Z1444,(R u112 (R u80 Z2476 80) 112),Z3830⟩,⟨(R u112 (R u80 Z821 80) 112),(R u34 (R u1 Z1669 1) 34),Z2922,(R Z3935 u117 117)⟩,⟨(R (R Z1075 u87 87) u117 117),Z1955,(R (R Z3225 u125 125) u128 128),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4083,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),Z2080,Z3328⟩,⟨(R Z379 u16 16),Z1344,(R u112 Z2266 112),Z3633⟩,⟨Z628,Z1502,Z2604,Z3873⟩,⟨(R u82 Z909 82),(R u103 Z1779 103),Z2978,Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u56 Z1201 56),(R u34 Z2122 34),Z3452⟩,⟨(R u65 Z449 65),Z1395,(R Z2324 u111 111),Z3733⟩,⟨(R Z667 u79 79),Z1528,(R (R Z2696 u115 115) u120 120),Z3899⟩,⟨(R (R Z969 u87 87) u115 115),(R u98 Z1839 98),Z3085,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4143 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1256,Z2185,Z3524⟩,⟨Z528,Z1421,(R u112 Z2367 112),Z3789⟩,⟨(R u15 Z742 15),Z1624,(R (R Z2801 u117 117) u120 120),Z3920⟩,⟨Z1021,(R u34 Z1912 34),(R Z3123 u128 128),Z4042⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4166,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u18 Z1293 18),Z2231,Z3582⟩,⟨Z569,Z1453,Z2499,Z3837⟩,⟨Z830,(R u98 (R u65 Z1695 65) 98),(R (R Z2938 u59 59) u61 61),Z3941⟩,⟨(R u18 Z1087 18),(R u119 (R u103 Z1994 103) 119),(R u63 Z3235 63),Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4090,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1182,Z2094,Z3337⟩,⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),Z2273,Z3644⟩,⟨(R u15 Z633 15),Z1509,(R (R Z2619 u55 55) u59 59),Z3877⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,Z2992,Z3987⟩⟩,⟨⟨⟨Z139,Z4121,Z139,Z139⟩,(R (R Z1230 u87 87) u120 120),(R u34 Z2134 34),Z3463⟩,⟨Z472,Z1401,Z2329,Z3739⟩,⟨Z677,Z1534,(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨(R u18 Z982 18),Z1852,(R Z3093 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4149,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1265,(R Z2196 u59 59),Z3540⟩,⟨Z532,Z1427,(R u112 Z2371 112),Z3803⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R (R Z1631 u16 16) u31 31),(R u56 Z2872 56),Z3925⟩,⟨Z1032,(R u98 Z1932 98),(R Z3198 u61 61),Z4047⟩⟩,⟨⟨(R u15 Z302 15),(R u18 Z1303 18),(R u112 Z2250 112),Z3595⟩,⟨(R Z588 u16 16),(R (R Z1469 u31 31) u61 61),(R Z2538 u115 115),Z3847⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1731 98),(R (R Z2960 u123 123) u125 125),Z3946⟩,⟨(R u82 Z1108 82),Z2011,(R u63 Z3268 63),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4094 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u56 (R u23 Z1189 23) 56),Z2103,Z3395⟩,⟨(R u1 Z424 1),Z1375,(R Z2299 u61 61),Z3691⟩,⟨Z651,Z1514,(R u56 Z2653 56),Z3882⟩,⟨Z926,(R u34 Z1810 34),Z2998,Z3992⟩⟩,⟨⟨⟨Z174,Z4126,Z174,Z174⟩,Z1235,(R u98 Z2154 98),Z3488⟩,⟨Z512,Z1406,(R u112 Z2356 112),Z3756⟩,⟨(R Z694 u16 16),Z1541,Z2753,Z3910⟩,⟨(R u82 Z998 82),(R u103 Z1880 103),Z3111,Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4153 u115 115) u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1277,Z2211,Z3559⟩,⟨Z548,Z1436,(R u63 (R u15 Z2398 15) 63),Z3826⟩,⟨(R u80 Z817 80),Z1659,(R u56 (R Z2883 u55 55) 56),Z3930⟩,⟨Z1048,(R u98 Z1942 98),Z3220,Z4051⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1319 82),(R u112 Z2255 112),Z3614⟩,⟨(R u80 Z598 80),Z1479,(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z3951⟩,⟨(R u82 Z1119 82),(R u112 (R u103 Z2039 103) 112),Z3317,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4078,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1132 23),Z2064,Z3324⟩,⟨Z363,Z1337,(R u112 Z2261 112),Z3619⟩,⟨(R u15 Z620 15),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R u82 Z903 82),Z1754,Z2971,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1197 56),Z2115,Z3434⟩,⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2311,Z3721⟩,⟨Z664,Z1522,Z2693,Z3895⟩,⟨Z951,(R u98 Z1829 98),Z3016,Z4002⟩⟩,⟨⟨⟨Z194,Z4132,Z194,Z194⟩,Z1248,Z2170,Z3496⟩,⟨Z522,Z1413,Z2362,Z3784⟩,⟨(R u15 Z735 15),Z1606,(R u56 Z2768 56),Z3916⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),(R (R Z3120 u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨Z261,(R Z4160 u117 117),Z261,Z261⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨(R Z561 u79 79),Z1446,(R u112 (R u80 Z2479 80) 112),Z3832⟩,⟨(R u112 (R u80 Z822 80) 112),(R u98 (R u65 Z1689 65) 98),(R (R Z2933 u59 59) u61 61),Z3937⟩,⟨Z1076,(R u103 Z1985 103),(R (R Z3226 u125 125) u128 128),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4084,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2083,Z3331⟩,⟨Z402,Z1349,(R u112 Z2267 112),Z3635⟩,⟨(R u15 Z630 15),Z1503,Z2610,Z3874⟩,⟨(R u82 Z910 82),Z1781,Z2989,Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 Z1202 56),(R u34 Z2125 34),Z3458⟩,⟨(R u65 Z450 65),Z1397,(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨(R Z668 u79 79),Z1529,Z2707,Z3901⟩,⟨Z970,(R u98 Z1840 98),Z3086,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4144 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,(R Z2191 u59 59),Z3536⟩,⟨(R u15 Z529 15),Z1424,(R u112 Z2368 112),Z3799⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R Z1628 u31 31),(R (R Z2802 u117 117) u120 120),Z3921⟩,⟨Z1023,(R u34 Z1916 34),Z3177,Z4043⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4167,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u18 Z1296 18),Z2233,Z3589⟩,⟨Z573,Z1455,Z2511,Z3839⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),Z2947,Z3942⟩,⟨(R u18 Z1094 18),(R u119 (R u103 Z1996 103) 119),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4091 u115 115),Z88,Z88⟩,(R u23 Z1184 23),Z2096,Z3339⟩,⟨(R u1 Z420 1),(R (R Z1366 u31 31) u59 59),Z2276,Z3651⟩,⟨(R u15 Z634 15),Z1510,(R (R Z2620 u55 55) u59 59),Z3879⟩,⟨Z917,(R u34 Z1800 34),Z2994,Z3988⟩⟩,⟨⟨⟨Z146,Z4122,Z146,Z146⟩,(R (R Z1231 u87 87) u120 120),(R u98 Z2145 98),Z3464⟩,⟨(R Z484 u2 2),Z1402,Z2339,Z3741⟩,⟨Z678,Z1535,(R (R Z2722 u55 55) u61 61),Z3905⟩,⟨(R u18 Z984 18),Z1860,(R Z3094 u59 59),Z4012⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,Z2198,Z3542⟩,⟨Z541,Z1429,Z2375,Z3805⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R u80 Z1644 80),(R u56 Z2874 56),Z3926⟩,⟨(R u23 Z1037 23),(R u98 Z1936 98),(R Z3199 u61 61),Z4048⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u18 Z1305 18),Z2252,Z3596⟩,⟨(R Z590 u16 16),(R (R Z1470 u31 31) u61 61),Z2541,Z3848⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1732 98),(R (R Z2961 u123 123) u125 125),Z3947⟩,⟨(R u82 Z1109 82),(R u56 Z2027 56),(R u63 (R u56 Z3269 56) 63),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4097,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u23 Z1190 23),Z2106,Z3397⟩,⟨(R u1 Z426 1),Z1381,(R Z2300 u61 61),Z3696⟩,⟨Z652,Z1515,(R u56 Z2654 56),Z3883⟩,⟨(R u23 Z934 23),(R u34 Z1811 34),Z3003,Z3995⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4127 u115 115),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1236,(R u98 Z2157 98),Z3489⟩,⟨(R u15 Z513 15),Z1407,(R u112 Z2357 112),Z3763⟩,⟨(R u80 Z700 80),Z1542,(R u56 Z2755 56),Z3911⟩,⟨(R u82 Z999 82),(R u103 Z1882 103),Z3112,Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4155 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1280,(R (R Z2217 u111 111) u123 123),Z3560⟩,⟨Z554,Z1438,(R u63 (R u15 Z2401 15) 63),Z3827⟩,⟨(R u112 (R u80 Z818 80) 112),(R u34 (R u1 Z1663 1) 34),(R u56 (R Z2884 u55 55) 56),Z3932⟩,⟨Z1057,(R u98 Z1943 98),Z3221,Z4052⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1323 82),(R u112 Z2256 112),Z3615⟩,⟨(R u80 Z610 80),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R u18 Z890 18),(R u98 Z1739 98),Z2965,Z3953⟩,⟨(R u82 Z1120 82),(R u103 Z2041 103),Z3318,(R Z4073 u115 115)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
