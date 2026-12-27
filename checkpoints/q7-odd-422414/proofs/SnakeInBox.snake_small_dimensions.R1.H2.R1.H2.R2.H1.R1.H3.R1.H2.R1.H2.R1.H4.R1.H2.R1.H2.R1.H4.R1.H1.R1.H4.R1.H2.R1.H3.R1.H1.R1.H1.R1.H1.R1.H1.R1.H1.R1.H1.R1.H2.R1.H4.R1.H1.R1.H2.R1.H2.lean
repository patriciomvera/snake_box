import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 9298023808193998979228) (lf 16577781943) (lf 9518817198302440800262)) (node (lf 117108525703317) (lf 936862535504150670) (lf 3350935) (lf 117108525703317)) (node (lf 15637749927) (lf 1827023) (lf 16107372656) (lf 15637749927)) (node (lf 1396146124410372118) (lf 68726792478765) (lf 16644874360) (lf 1396146124410372118))) (node (node (lf 13356032135) (lf 125358554317000) (lf 68727329366109) (lf 13356032135)) (node (lf 102814874558603) (lf 132505178546321) (lf 3211625) (lf 102814874558603)) (node (lf 1417261) (lf 1941733) (lf 16644276344) (lf 1417261)) (node (lf 136901614297269) (lf 8855504637150434525356) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 86321394720907) (lf 15638077641) (lf 8658067569) (lf 86321394720907)) (node (lf 811043) (lf 16443482325) (lf 3252619) (lf 811043)) (node (lf 96218677297294) (lf 1908841) (lf 1573038) (lf 96218677297294)) (node (lf 32439015923739) (lf 135806129692883) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 114358941237388) (lf 7315497035) (lf 3522847) (lf 114358941237388)) (node (lf 10847144904496058220550) (lf 14966939803) (lf 1278096) (lf 10847144904496058220550)) (node (lf 8929061900174174208146) (lf 9150634525732254580904) (lf 15436611686) (lf 8929061900174174208146)) (node (lf 106115557187741) (lf 112434676543674628493180980) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1204363) (lf 1581244) (lf 1693423836756607032) (lf 1204363)) (node (lf 100615582834823) (lf 1712209) (lf 3342661) (lf 100615582834823)) (node (lf 58827831877675) (lf 63229100089443) (lf 1277987) (lf 58827831877675)) (node (lf 135801968418983) (lf 110016824868412175078228012) (lf 136354877866086) (lf 135801968418983))) (node (node (lf 110511187435657) (lf 6912860231) (lf 14020102025498287898684) (lf 110511187435657)) (node (lf 12550627467) (lf 16309199059) (lf 3457387) (lf 12550627467)) (node (lf 7315365933) (lf 1612345848116297798) (lf 1572899) (lf 7315365933)) (node (lf 101717107875993) (lf 13577380161132188991536) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5301723147) (lf 12175328511995280900106) (lf 1056881) (lf 5301723147)) (node (lf 1859747) (lf 22951903254) (lf 3219847) (lf 1859747)) (node (lf 102816619602099) (lf 108807456308923179341512744) (lf 15369420854) (lf 102816619602099)) (node (lf 103916399648939) (lf 135805995212979) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 10134659219) (lf 14832738507) (lf 3309861) (lf 10134659219)) (node (lf 100616656707719) (lf 120960373571738) (lf 16107307120) (lf 100616656707719)) (node (lf 12416622771) (lf 1630362445917470762) (lf 16644571256) (lf 12416622771)) (node (lf 103916399599773) (lf 136905641320629) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 1543626759) (lf 680003) (lf 136905641238713) (lf 1543626759)) (node (lf 972861642219094152) (lf 7583965261) (lf 3424599) (lf 972861642219094152)) (node (lf 129204361732267) (lf 1089999767986790562) (lf 12483526714) (lf 129204361732267)) (node (lf 1107986675685179542) (lf 132507057873069) (lf 136355548954736) (lf 1107986675685179542))) (node (node (lf 13624254603) (lf 113263121064070) (lf 139104597409980) (lf 13624254603)) (node (lf 990895282651873420) (lf 7852433491) (lf 3285391) (lf 990895282651873420)) (node (lf 15906349229) (lf 128108608643239) (lf 1876131) (lf 15906349229)) (node (lf 136902151184565) (lf 16175169768) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 96216999387271) (lf 13758980235) (lf 3326211) (lf 96216999387271)) (node (lf 1417385) (lf 136903761928345) (lf 3359103) (lf 1417385)) (node (lf 133603213615283) (lf 132506789404873) (lf 136351656640566) (lf 133603213615283)) (node (lf 103366643826842) (lf 1108019665060905138) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 12013723795) (lf 15906611405) (lf 3359031) (lf 12013723795)) (node (lf 127005338427527) (lf 8389369933) (lf 1425560) (lf 127005338427527)) (node (lf 12685090997) (lf 129758144512202) (lf 131955220676686) (lf 12685090997)) (node (lf 139101174472885) (lf 139104933028021) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 11208351879) (lf 1876169) (lf 1121531563521802424) (lf 11208351879)) (node (lf 1269787) (lf 132505178595529) (lf 3514795) (lf 1269787)) (node (lf 129204361715851) (lf 893029) (lf 15436316774) (lf 129204361715851)) (node (lf 66524279136297) (lf 139104396091597) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 11476885643) (lf 14027399367) (lf 3129472) (lf 11476885643)) (node (lf 188431) (lf 14295916693) (lf 3391859) (lf 188431)) (node (lf 11745444006) (lf 1108013067185963206) (lf 16107462768) (lf 11745444006)) (node (lf 136902151184537) (lf 63228563054643) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 113811198697607) (lf 15772246155) (lf 3514795) (lf 113811198697607)) (node (lf 1876141) (lf 14967087307) (lf 3473791) (lf 1876141)) (node (lf 133602945163411) (lf 136905372803273) (lf 131953878499386) (lf 133602945163411)) (node (lf 68723570860085) (lf 68727597867123) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 14161436819) (lf 1504245711217672206) (lf 3211577) (lf 14161436819)) (node (lf 7046766631) (lf 14832738461) (lf 13825671246) (lf 7046766631)) (node (lf 9002857885867424759956) (lf 129207784521898) (lf 16107044965) (lf 9002857885867424759956)) (node (lf 139100905971869) (lf 16712130791) (lf 139100905971869) (lf 139100905971869))))) (node (node (node (node (lf 1138823) (lf 12953551032) (lf 1117028513516142774) (lf 1138823)) (node (lf 1237015) (lf 999913480378728590) (lf 3547567) (lf 1237015)) (node (lf 15637881001) (lf 761937) (lf 16241590386) (lf 15637881001)) (node (lf 101717107957927) (lf 68727060930637) (lf 16913309820) (lf 101717107957927))) (node (node (lf 84122371432583) (lf 1630279) (lf 14020102025498824900700) (lf 84122371432583)) (node (lf 10537361547) (lf 941365585509941392) (lf 3309929) (lf 10537361547)) (node (lf 4094009387) (lf 2007269) (lf 16912711804) (lf 4094009387)) (node (lf 106115288719529) (lf 9298226494919463764140) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 95118293082253) (lf 15638143177) (lf 1056893) (lf 95118293082253)) (node (lf 1368227) (lf 16443416725) (lf 3375481) (lf 1368227)) (node (lf 1466419) (lf 66528037642343) (lf 1876142) (lf 1466419)) (node (lf 1414163272303001642) (lf 135806129692851) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 114358941237384) (lf 6241787981) (lf 3178789) (lf 114358941237384)) (node (lf 100617059377319) (lf 122060556353738) (lf 1335440) (lf 100617059377319)) (node (lf 1482805) (lf 9150666052578913616040) (lf 15705047146) (lf 1482805)) (node (lf 139101174472891) (lf 112434676557187076642734132) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1335435) (lf 1581240) (lf 1693423836756508728) (lf 1335435)) (node (lf 100065692762246) (lf 5436465229) (lf 3342667) (lf 100065692762246)) (node (lf 58827831861259) (lf 133606435250403) (lf 1335452) (lf 58827831861259)) (node (lf 828762948696850582) (lf 110016824881924623227781164) (lf 138553901154406) (lf 828762948696850582))) (node (node (lf 900812294652502150) (lf 5302181895) (lf 139104664395965) (lf 900812294652502150)) (node (lf 846763051944411276) (lf 14295916691) (lf 3178861) (lf 846763051944411276)) (node (lf 12684992683) (lf 1612345848116297766) (lf 1573027) (lf 12684992683)) (node (lf 136901614297257) (lf 13577380161132188794928) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5301723143) (lf 13893214411) (lf 3162371) (lf 5301723143)) (node (lf 10773348927599370633250) (lf 22951804950) (lf 3375485) (lf 10773348927599370633250)) (node (lf 100617462112403) (lf 108807751456828358694338600) (lf 126456051843126) (lf 100617462112403)) (node (lf 103916399583387) (lf 133605898215603) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 10403094675) (lf 15906480331) (lf 3326245) (lf 10403094675)) (node (lf 127005875314855) (lf 122059885199514) (lf 16644178040) (lf 127005875314855)) (node (lf 12685058227) (lf 1630362445917274154) (lf 16913006716) (lf 12685058227)) (node (lf 139100906021037) (lf 139104664576181) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 11208302727) (lf 811075) (lf 136904835801273) (lf 11208302727)) (node (lf 972878684850667668) (lf 7583965257) (lf 3490135) (lf 972878684850667668)) (node (lf 129205167038635) (lf 1876069) (lf 1573020) (lf 129205167038635)) (node (lf 1107986125593821334) (lf 139104127639757) (lf 138554572243056) (lf 1107986125593821334))) (node (node (lf 10403045515) (lf 126457260597382) (lf 139104597278908) (lf 10403045515)) (node (lf 8117414155484147122316) (lf 14564368595) (lf 3375473) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 135805324288167) (lf 15436374118) (lf 15906218125)) (node (lf 136901614280857) (lf 16175169744) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 113809185431687) (lf 15772278987) (lf 3350935) (lf 113809185431687)) (node (lf 1482921) (lf 136354006204616) (lf 3383707) (lf 1482921)) (node (lf 133602810945683) (lf 132506789404841) (lf 138550679928886) (lf 133602810945683)) (node (lf 103366643761306) (lf 1099011914909499570) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161207443) (lf 15906480269) (lf 3424567) (lf 14161207443)) (node (lf 6715398561535624495238) (lf 16980353237) (lf 12215058486) (lf 6715398561535624495238)) (node (lf 16443187381) (lf 129758144512170) (lf 136353267253326) (lf 16443187381)) (node (lf 106115557073053) (lf 9150688575524852891828) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 13355835527) (lf 1745101) (lf 1121531562716496056) (lf 13355835527)) (node (lf 3959644171) (lf 114912858284177) (lf 3424615) (lf 3959644171)) (node (lf 6862972516324592599178) (lf 958565) (lf 15704752234) (lf 6862972516324592599178)) (node (lf 1405189058262892584) (lf 139104396091565) (lf 1405189058262892584) (lf 1405189058262892584))) (node (node (lf 13624369291) (lf 14564270279) (lf 2023647) (lf 13624369291)) (node (lf 157231907782670) (lf 14832836821) (lf 3424627) (lf 157231907782670)) (node (lf 96218677297294) (lf 1108013067185963174) (lf 16241680498) (lf 96218677297294)) (node (lf 136901614182553) (lf 1666395641519816754) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 927820697673220230) (lf 1053955576194228362) (lf 3547567) (lf 927820697673220230)) (node (lf 1876149) (lf 14832787659) (lf 3506559) (lf 1876149)) (node (lf 133603213598867) (lf 136905372803241) (lf 13825998926) (lf 133603213598867)) (node (lf 68723570860077) (lf 68727329415221) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 7748434236364146507923) (lf 114912858267791) (lf 3277113) (lf 7748434236364146507923)) (node (lf 7046832169) (lf 16980353181) (lf 1876120) (lf 7046832169)) (node (lf 1499191) (lf 1941613) (lf 16108003440) (lf 1499191)) (node (lf 139100905906333) (lf 16712130743) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1204359) (lf 12953551032) (lf 2039929) (lf 1204359)) (node (lf 450583) (lf 999913480378695822) (lf 3227973) (lf 450583)) (node (lf 1044936279962468488) (lf 193522637176912) (lf 16644243576) (lf 1044936279962468488)) (node (lf 101717107957911) (lf 68727060930605) (lf 131956831289446) (lf 101717107957911))) (node (node (lf 92919001325703) (lf 5302198343) (lf 14020102025498824900668) (lf 92919001325703)) (node (lf 12550643867) (lf 1728595) (lf 3342697) (lf 12550643867)) (node (lf 4094042157) (lf 1892455) (lf 1425571) (lf 4094042157)) (node (lf 106115288719513) (lf 9298240007367613317292) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 918828892453707914) (lf 14564270217) (lf 8658034801) (lf 918828892453707914)) (node (lf 1400995) (lf 9003002018649834406036) (lf 3424633) (lf 1400995)) (node (lf 32439284441139) (lf 66528037642313) (lf 12886392886) (lf 32439284441139)) (node (lf 1414163272303001626) (lf 134706483716275) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 114358941221000) (lf 7315628109) (lf 3195173) (lf 114358941221000)) (node (lf 96218610196615) (lf 122060556353690) (lf 1573008) (lf 96218610196615)) (node (lf 4094107701) (lf 1925227) (lf 16107700336) (lf 4094107701)) (node (lf 103916399665309) (lf 139104933028083) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 1335443) (lf 581699) (lf 136905775456473) (lf 1335443)) (node (lf 119309428007063) (lf 5436465225) (lf 3457359) (lf 119309428007063)) (node (lf 102816082665643) (lf 1053968771944571042) (lf 1425564) (lf 102816082665643)) (node (lf 1107986675685277862) (lf 139104396091627) (lf 131957099724906) (lf 1107986675685277862))) (node (node (lf 5033287691) (lf 127007486189767) (lf 139104127525053) (lf 5033287691)) (node (lf 990878240020267148) (lf 16309182611) (lf 3195245) (lf 990878240020267148)) (node (lf 11611234445) (lf 1612345848116068390) (lf 13825761358) (lf 11611234445)) (node (lf 136901614297241) (lf 13577380161131920359472) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 96216999387275) (lf 129206509478091) (lf 3187075) (lf 96216999387275)) (node (lf 1417379) (lf 188021991850006) (lf 3391869) (lf 1417379)) (node (lf 133602945179827) (lf 108807751488355205353373736) (lf 128655075131446) (lf 133602945179827)) (node (lf 102816351084699) (lf 1108019665061036242) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12013707411) (lf 14832771277) (lf 3211559) (lf 12013707411)) (node (lf 100617059360903) (lf 1810525) (lf 1278104) (lf 100617059360903)) (node (lf 12148170901) (lf 1630361895557480490) (lf 1876035) (lf 12148170901)) (node (lf 139100906021021) (lf 134706483601589) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13355786375) (lf 11953940565911115726914) (lf 1121531563521933528) (lf 13355786375)) (node (lf 972878684850667656) (lf 132505178595533) (lf 3318163) (lf 972878684850667656)) (node (lf 102816082649227) (lf 827491) (lf 1278053) (lf 102816082649227)) (node (lf 1515577) (lf 139104127639725) (lf 136355683172466) (lf 1515577))) (node (node (lf 11476787339) (lf 5436416071) (lf 139104060407996) (lf 11476787339)) (node (lf 990895282651824268) (lf 14832804051) (lf 3457393) (lf 990895282651824268)) (node (lf 1062952877763674252) (lf 128108608413863) (lf 15704809578) (lf 1062952877763674252)) (node (lf 106115288604825) (lf 16175136976) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 113811198713999) (lf 13893197963) (lf 3449251) (lf 113811198713999)) (node (lf 1876137) (lf 119311240331416) (lf 3408255) (lf 1876137)) (node (lf 102816619585683) (lf 136904835915977) (lf 12886425658) (lf 102816619585683)) (node (lf 102816283967642) (lf 1108019114164240562) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013756563) (lf 1504246261309063238) (lf 3506487) (lf 12013756563)) (node (lf 8486322021408760414342) (lf 14832803997) (lf 12483493946) (lf 8486322021408760414342)) (node (lf 12685058197) (lf 129758144315562) (lf 15436914790) (lf 12685058197)) (node (lf 139101174472877) (lf 9298276040562678857908) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 11208417415) (lf 1876173) (lf 1121530463204868280) (lf 11208417415)) (node (lf 102814874558611) (lf 132505178595473) (lf 3457383) (lf 102814874558611)) (node (lf 8633913991695816810658) (lf 1876195) (lf 16107405424) (lf 8633913991695816810658)) (node (lf 106115288719541) (lf 132507057627309) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 13624500363) (lf 15638012103) (lf 2015454) (lf 13624500363)) (node (lf 319523) (lf 16443449557) (lf 3277173) (lf 319523)) (node (lf 11745443982) (lf 1044962122311188646) (lf 16644333688) (lf 11745443982)) (node (lf 7084382990303170461848) (lf 1666395641519685682) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 79724123619464) (lf 1679437) (lf 3383707) (lf 79724123619464)) (node (lf 1026919682631073954) (lf 14967005387) (lf 3539327) (lf 1026919682631073954)) (node (lf 6863008549520194945170) (lf 136904835670185) (lf 1572965) (lf 6863008549520194945170)) (node (lf 106115557187765) (lf 68727597867093) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 86321931657363) (lf 122609439694991) (lf 3391803) (lf 86321931657363)) (node (lf 7046897705) (lf 139103053717661) (lf 15436284006) (lf 7046897705)) (node (lf 1396146674501828630) (lf 68727060930667) (lf 16242221170) (lf 1396146674501828630)) (node (lf 7084401006900703232156) (lf 16577880295) (lf 7084401006900703232156) (lf 7084401006900703232156))))) (node (node (node (node (lf 1335431) (lf 12953551032) (lf 1693423836756607080) (lf 1335431)) (node (lf 100615582834835) (lf 999912930287337614) (lf 3293509) (lf 100615582834835)) (node (lf 1400875) (lf 1859683) (lf 16912679036) (lf 1400875)) (node (lf 100617327796375) (lf 110016382146554406048989228) (lf 133056342933606) (lf 100617327796375))) (node (node (lf 92919001391241) (lf 6912811079) (lf 14020102025498824769596) (lf 92919001391241)) (node (lf 12550627475) (lf 7718199315) (lf 3391851) (lf 12550627475)) (node (lf 7315267629) (lf 57731273482311) (lf 12215148598) (lf 7315267629)) (node (lf 136902151184567) (lf 13577380161132188991568) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1171471) (lf 1663051) (lf 1056889) (lf 1171471)) (node (lf 1466531) (lf 22951903302) (lf 3449251) (lf 1466531)) (node (lf 63225878470707) (lf 66528037642281) (lf 113261912113206) (lf 63225878470707)) (node (lf 1414162721943142426) (lf 134706483585203) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 1204243) (lf 14027432139) (lf 3260709) (lf 1204243)) (node (lf 127005338443943) (lf 122060556288154) (lf 1876112) (lf 127005338443943)) (node (lf 7852204085) (lf 1630362445917470794) (lf 16241918066) (lf 7852204085)) (node (lf 139100906021045) (lf 136905641320661) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 89070240874630) (lf 614467) (lf 136905641238745) (lf 89070240874630)) (node (lf 828746454143238280) (lf 7583965263) (lf 3490127) (lf 828746454143238280)) (node (lf 96218878664843) (lf 1089997568963535010) (lf 12215091254) (lf 96218878664843)) (node (lf 1107986675685277846) (lf 132507057873101) (lf 133057014022256) (lf 1107986675685277846))) (node (node (lf 11476770955) (lf 127007486173319) (lf 139104597410012) (lf 11476770955)) (node (lf 990895282651873428) (lf 133055135768722) (lf 3244397) (lf 990895282651873428)) (node (lf 15906218155) (lf 1612345298024710182) (lf 1876003) (lf 15906218155)) (node (lf 106115288703129) (lf 132506990739664) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 113809185431691) (lf 15772262603) (lf 3195139) (lf 113809185431691)) (node (lf 1482915) (lf 136903762026649) (lf 3416479) (lf 1482915)) (node (lf 102816485367955) (lf 136905372803303) (lf 131953610063926) (lf 102816485367955)) (node (lf 103366643826858) (lf 1108019665061036210) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10403111059) (lf 15906513101) (lf 3260711) (lf 10403111059)) (node (lf 127005875364007) (lf 8389369941) (lf 1335448) (lf 127005875364007)) (node (lf 16443154611) (lf 129207851638955) (lf 15369617486) (lf 16443154611)) (node (lf 106115557138589) (lf 139104933028053) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 10134610055) (lf 1679561) (lf 1121531563521933496) (lf 10134610055)) (node (lf 972878684850651272) (lf 114912858316945) (lf 3375457) (lf 972878684850651272)) (node (lf 129205167055019) (lf 860261) (lf 1876124) (lf 129205167055019)) (node (lf 66524279136309) (lf 130307900154029) (lf 138555109113976) (lf 66524279136309))) (node (node (lf 13624270987) (lf 7047028807) (lf 1139544861982818492) (lf 13624270987)) (node (lf 221207) (lf 16443416787) (lf 3482023) (lf 221207)) (node (lf 96218677297294) (lf 135805189808295) (lf 16107044899) (lf 96218677297294)) (node (lf 136902151184553) (lf 1990771) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 113811198697611) (lf 129206509461643) (lf 3482023) (lf 113811198697611)) (node (lf 1482925) (lf 14967087315) (lf 3441023) (lf 1482925)) (node (lf 133603213631667) (lf 136904835915945) (lf 15369453626) (lf 133603213631667)) (node (lf 1548349) (lf 2007157) (lf 1548349) (lf 1548349))) (node (node (lf 14161240211) (lf 1504246261309030414) (lf 3522871) (lf 14161240211)) (node (lf 3825541159) (lf 16980353229) (lf 1573016) (lf 3825541159)) (node (lf 16443220149) (lf 1062978719843958954) (lf 15705350250) (lf 16443220149)) (node (lf 139101174472861) (lf 16712130803) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 13355901063) (lf 1876181) (lf 2072701) (lf 13355901063)) (node (lf 10537361555) (lf 132505178579089) (lf 3506535) (lf 10537361555)) (node (lf 8633913990596238000266) (lf 1908965) (lf 16241623154) (lf 8633913990596238000266)) (node (lf 101717107974297) (lf 139104127393965) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 7453250302387237781643) (lf 14564335817) (lf 8658067577) (lf 7453250302387237781643)) (node (lf 352291) (lf 14564368533) (lf 3309941) (lf 352291)) (node (lf 11745411214) (lf 1108012517094375590) (lf 16912769148) (lf 11745411214)) (node (lf 9150449853405299277976) (lf 1666395090623021106) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 936828446616682632) (lf 6241755211) (lf 3490079) (lf 936828446616682632)) (node (lf 1368103) (lf 14967005339) (lf 1245328) (lf 1368103)) (node (lf 8929043885775664726162) (lf 8855486620552901755048) (lf 1876160) (lf 8929043885775664726162)) (node (lf 106115557187757) (lf 68727597867061) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 99516339658901) (lf 999913480378728646) (lf 3522875) (lf 99516339658901)) (node (lf 12416524455) (lf 139103053652125) (lf 15704719466) (lf 12416524455)) (node (lf 1396146674501730326) (lf 62129722712141) (lf 16643981413) (lf 1396146674501730326)) (node (lf 9298010295745849426076) (lf 16577880247) (lf 9298010295745849426076) (lf 9298010295745849426076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xca22ccc28f04e9 0xcaa109c20d0426 0x8822cdc0bd0182 0xa5c141459d847e) (w 0x131626384c48b3f 0x101a2d0c30b0671 0x134421c45a38686 0x134c261445d88ba)) (q (w 0x134626984d08b4b 0x11a22d3c439092e 0x8540658487092a 0x115e22b849c8b53) (w 0x1344261449d865e 0x16ae2d1843909a3 0xb8a2d2c5a508e1 0xa6c11045ad84a6))) (q (q (w 0x13042574297852e 0xe2610a8389090a 0x121604480ed0321 0x1372257c4db0871) (w 0x1184260c43908b6 0x31c0ad800e88c3 0x5ce0b983f48b5f 0x10fc1ef81d90849)) (q (w 0x16ce0b4815c8b63 0xec22dac38d075d 0x3bc19d45b7869e 0x16ee0d780dc8b73) (w 0x23a2dec1ed03a1 0x12dc24645bf8352 0x7060e081808b83 0x11ca247c499091d)))) (q (q (q (w 0x133c23e445588aa 0x11f629f800e88e7 0x10e2295c52b001d 0x130423b45c389ae) (w 0x17160fa82088983 0xb9a2ddc1b50b75 0x4e22e3c2f70496 0x14c400745c981de)) (q (w 0x11c626984708a63 0x134e1908323085d 0x3a248c4c70921 0x43c09e45278a4e) (w 0x173607781928b97 0x13322e7c2f70441 0x116422f45d1899e 0x11e4264846488b3))) (q (q (w 0xc8c218445f8196 0x14fc06e44658642 0x114c23544798b06 0xffc21e44538196) (w 0x14fe1f2841888d7 0xc742e9c323079d 0x175e08b81388bab 0xf3a2ecc4910595)) (q (w 0xf9420a45db87ca 0x111c2b445dd87ee 0x1786292800e8bbf 0xf32296c52d001d) (w 0x4f22f1c31d0646 0x179e02b85e5822a 0xecc1d8824106c1 0x17ae071813e8bd3))))) (q (q (q (q (w 0x164226dc49909b5 0x105a2f6c449088e 0xb4a2f7c31f0646 0x63a2f8c219043e) (w 0xed22f9c08702aa 0xa122fac23f0486 0x131c25d45f7845e 0xbc01a805c8977)) (q (w 0xec413783a2805f 0x17e606a8103076a 0xb94175826904b5 0xe8e19083a28bf7) (w 0x17f60b4817103a1 0x225cc4cf0971 0x8ca225c44d0896 0xf641de444d8472))) (q (q (w 0xa1c2268282877b 0x17fe01e82ea889b 0x11fa14cc2990441 0xf64213445b88b6) (w 0x32418e830e88ff 0xd401b8378861f 0x180e08381408c03 0x173a302c1170279)) (q (w 0x29c17242f385e6 0x12a625b84a88b9f 0x181e21a8177085d 0x502304c12f0279) (w 0x133c253460b8072 0x18361be8428894f 0x6fa24dc4c70935 0xc242b144c781a2)))) (q (q (q (w 0x13bc007460f8ac2 0x82c0b8820889df 0x10ac0bb83f48c23 0x184e0ab81d48857) (w 0xc3230ac2bd085d 0x110c2b5430d863a 0x186611d82308c2f 0x106229fc3f70a7d)) (q (w 0xf5230dc4150206 0x52c0c7461d82ae 0x10e426884088c3f 0x96a311c3d90c43) (w 0xee17282e30076 0xed2312c37d06cd 0x136421c4627869e 0x105a25bc4b709b3))) (q (q (w 0xd041da462987f2 0x18b612c83788c57 0x1232317c4c102f9 0x10e2246c279096e) (w 0x133426784d589aa 0x124a267c425099b 0x8a4165843909b6 0x135c04285d889b7)) (q (w 0x176611484d78872 0x82a266c4cd0845 0x78410341a5834a 0x122624482148c63) (w 0x12d2319c3f70879 0x12de1d384b5896e 0x1372249c4990925 0x10e40e3849988b6)))))) (q (q (q (q (q (w 0x16ee2dd820a838f 0x9fa23bc48308ed 0xc12241c2830036 0x65410545a78b4e) (w 0x9fc24182328c6b 0x18de180843c8907 0xca231cc2090a81 0x16ec278463b8686)) (q (w 0x13c62a185250a82 0xd5c19d80ff0835 0x3ae075833a8a4b 0x16ee1f4814d079d) (w 0x8c231ec08502f9 0x18fe19c833b0042 0x1052320c22f067d 0x2141644643869e))) (q (q (w 0x191e1f2842e8c8b 0x102a10ac4870429 0xfd2243c43909a2 0x13461e683d502de) (w 0xd32093c1270711 0x3e6194832f01f2 0xb121a6c4990871 0xd340e243898102)) (q (w 0xd3606885e8838b 0x166224cc1e103a1 0xff421e46498452 0x63c00e818c8c97) (w 0xc36064830c8c9b 0x3ca0b0c0c702c1 0xc8c1f940f38186 0xc46064831087e7)))) (q (q (q (w 0x46a0afc0c702bd 0x31408e411b818a 0x47e062811e823b 0x57207ac0c301e9) (w 0xc8c0b9415d818e 0xfd619183f482e7 0xd7a1d0c3210741 0xc7c1b1435f863e)) (q (w 0xe9619083a486c7 0x171a1b0c31f06c1 0x31c2d945c78602 0x18761ff861c8b67) (w 0x190a215c2c10855 0x11142d1464387f2 0xd2618b83488b47 0x9221f0c31b07c1))) (q (q (w 0xc5c1a5420f841e 0xd2e18d83e28493 0xe1a1c5c3190715 0x2f407043878632) (w 0xf8e18085ac81c3 0x2292c3f90a49 0x113c000445188a2 0x113e23180ca8003)) (q (w 0x32a231c4670195 0x137421c40cb88d2 0x119e26484ac8873 0x11ba000c4c90001) (w 0x12c423144698962 0x85624a821488c7 0x3a228c48108a1 0x33c00740c38186))))) (q (q (q (q (w 0x326064800e819f 0x3a062c0c5001d 0x33400740c7818e 0x11be299800e819b) (w 0x3a240c53b001d 0x142c00744958a72 0x12c629e800e895b 0x3a264c535001d)) (q (w 0x1c06e400f89c6 0x2e00580dc800f 0xc42006c00d01b9 0xc8c21540dd863a) (w 0x2c00380c68623 0x12d625a83aa8857 0xade1e782b707a9 0x137621981310741))) (q (q (w 0x822271c3e70c85 0x1c2f0450b83e6 0x12d2299c00b001a 0xfe421e44b586fa) (w 0x6c40db85328a6b 0x8cc14245398a86 0x82201bc0370006 0x4bc1d2423383c2)) (q (w 0xdc429ec3790a77 0x178600c80c28b5b 0x128a327c4930591 0x100421e4651842a) (w 0xe141c185a88ca7 0x16a60ef8208870b 0x10ba32ac37d074d 0x94c2d644dd89ba)))) (q (q (q (w 0x10d40bb83f28b5b 0x150c29943f3885e 0x150e14785a68a67 0xbf617e82ff0441) (w 0xeca30ac2bb0c29 0xdf421146578512 0xe1e09483868847 0xec232cc1f70411)) (q (w 0x134232dc3b30482 0x9e2268c3fd0616 0x4611582cb0022 0xf8213cc30b06e1) (w 0xf86203840b02ce 0x9d232ec3eb079d 0xed232fc26304be 0x494212466186a2))) (q (q (w 0xa941e643ab8756 0x93c1b846638592 0xb41074665871e 0x49a107c27704ea) (w 0xd0c1d383ad04ca 0x99412f8366824f 0x99622984a484bf 0xcea1d6c3d90845)) (q (w 0x74a11ec33f047a 0x2940e8442383c6 0x19a60b5815e8ccf 0x16d2335c1d503a6) (w 0x74a336c23f0486 0x1f403d466f8142 0xb9c03b82ae8ce3 0x19d611482c68ce7))))))) (q (q (q (q (q (q (w 0xe922d0c3fd0b41 0x19de1bc83710226 0xb8a1c1c383074d 0xe641f946738ce6) (w 0x19e612d82e687e7 0xbe617c82f50441 0xdc41bc82710a75 0x194632882488a77)) (q (w 0xed233dc399085d 0xd64110467d86b2 0x1a0617783048cff 0x18fe19c823b0c7d) (w 0x1a0e16882cf0441 0x1672342c1b90415 0xb2a2cec2bb04da 0x17d411046878452))) (q (q (w 0x1a2e04f82e48d13 0x79e1f881e70865 0x73c0e9807502bd 0x1a3e0d084188d1b) (w 0x1a460f2814903a1 0xe54349c1fb0869 0x1a5e1ad83b08d2b 0x1a3a34cc0270129)) (q (w 0xf52347c3f707d2 0x9ac171469b855a 0x9b4110469d84e2 0x1a7e0ab81d084db) (w 0x18e232ac28f0ca9 0x1434278854103e6 0x1436021805c89e3 0x19ca31cc39b0861)))) (q (q (q (w 0x1a862d6853b0436 0x19ca351c38f0441 0x4bc08d46a58496 0x1a9610d86a48d4f) (w 0xb9a350c2530d41 0x78c0e746a985f2 0x1ab61f383cc8d57 0x1abe15680a705d5)) (q (w 0xa62126c24d0b3d 0x18541104295852a 0xb4a14cc38d0cda 0x5dc103459f8486) (w 0xf420b9c3f502e6 0x56c0ea466d87ae 0x12fe10a84be8d63 0xfca345c2ad0d15))) (q (q (w 0x16bc0e843f38436 0xebc207842e8d67 0xacc01d46b58732 0x103421e46b78442) (w 0x1ae61fd843c881b 0xf7e1ef83dd0709 0x75235dc3fb0835 0xc2c1bc46bd822e)) (q (w 0xd141a383848d7f 0x74c0b581d4868f 0x340058526870b 0x2940e945278a92) (w 0xa0613582808d83 0x4e2293c0070a4d 0xacc1e643338666 0x14409f46c3857a))))) (q (q (q (q (w 0x1b1e18586c28d8b 0xa1a304c6090761 0xff436346c980ae 0xb9c03b82e28d8f) (w 0x1b3608f81388d97 0xcea367c1f90865 0x5440e746d181ce 0xf8625f83e08da7)) (q (w 0x82a25fc5490a4d 0x6bc1034527836a 0x74236bc1ef0dab 0x7bc103415b82b6) (w 0x1b6e02a813e8db3 0x14f236ec10101e9 0xf3a29ec2790616 0x4e236fc15107d2))) (q (q (w 0x1d40e746e181ce 0x8b411046e383a6 0x99e13382a28dcb 0x31a100c16b0401) (w 0xad413646e780e2 0x1092136c2eb05ce 0x45433546e98702 0x1bb607781908dd7)) (q (w 0x1bbe06280c30281 0xce419f810101e5 0xde4353837081e7 0xa0c11c826c8d4f) (w 0x6c19f426d850e 0xd3c19d42878032 0x18ae144862a8de3 0x5160a281d90385)))) (q (q (q (w 0x1a8a0ecc39f0869 0xd641d746a38bea 0xddc0e4815c8de7 0x10bc218826902d6) (w 0x7241bb42698726 0xb6e217843105b6 0x10ca1c9c2dd0879 0xde40e4843d05ae)) (q (w 0x90c20b85b30726 0xf3403c82690442 0xfdc36183e5079e 0xc8416d815c84d3) (w 0xf3403c826901b6 0x9a61f283f7079e 0x10ac1ca81eb0861 0x10542d98169063e))) (q (q (w 0x1e413484190c36 0xfdc1f283cf079a 0xdcc135837884d3 0xb6e08b84f084d7) (w 0x90c1af80d302ba 0xfdc1e783cd00f2 0xc7c121822104d6 0xdda37ac3f70d86)) (q (w 0x6ec21583970226 0x85c10e824f05aa 0xe4c33b437782d2 0x16cc361826906ee) (w 0xf3403c86f5082e 0x3ca1bbc3f7079e 0x3ce08d80030c32 0xcfc00f8015011d)))))) (q (q (q (q (q (w 0x3cc08c80c701e2 0xb54215815102da 0xe5c10b841306ae 0x14f41bc863f0642) (w 0x192c16e830104f2 0xf3c1e6807904d2 0x3ce1bb83f70d86 0xb741b883210d11)) (q (w 0x1b0c079843d0cca 0xdca079c3f7079a 0xe4c1e6411b8722 0x10ac2d9811306f2) (w 0xc7c30d841902d2 0xf3403c80f3082a 0x1202079c3f7079e 0x9a62be800b000e))) (q (q (w 0x2c00380c50271 0x9e600580070186 0x4f409c80330bc1 0xe4e08a80c486ef) (w 0x9e21cbc6e306ed 0xe5c0e94279801a 0x104e006852a872f 0x157c0868115000e)) (q (w 0x1c00584128903 0x2240c944138abe 0x9bc1d1453d81da 0x17861d883b50b67) (w 0x18660ea812b03a1 0xcfa332c07905d5 0x8f411846778802 0x1b0e11485608d13)))) (q (q (q (w 0x4e237ac171039d 0x7ac34646f781fe 0x1bee1cd834c8df3 0x1bf6088839506e5) (w 0xec237ac1690de9 0xf9421846ff871a 0x151e11485468e03 0xde2381c2710741)) (q (w 0x37419e4705822e 0x1bdc13c470787fa 0x82a384c1df03ba 0x1c0c219470b836e) (w 0x3c409f47038862 0x394362470d850e 0x4de02881368e1f 0x7409f471181ca))) (q (q (w 0x1c563738713802e 0x1c5e21d8191031a 0x46a38cc2f30869 0xd408f411b8222) (w 0x3fc06886f7027e 0x1c6e01480908def 0xed238ec1ed0d81 0x6ac35d471f86b6)) (q (w 0x1c8615082208d77 0x12de220837d096d 0x1686121823b0b41 0x1c8e22184470b2d) (w 0x1c9617e81fb086d 0x1276184849d09b1 0x82a120c24106c5 0x12cc1d347278346))))) (q (q (q (q (w 0xd601a81388e53 0x6440c6807102c1 0x4e407785e880e3 0x1cae068812b0262) (w 0x1a8a01ac035027d 0x106c2f08417057a 0x406080813e857b 0x1782351c3f707a9)) (q (w 0xb5420a472d86b6 0x864191821f063e 0x74c08a86e6882b 0x894328472f83a2) (w 0x176a328c317041a 0x3421545db87ee 0x11fe21f847e8857 0x1bea306c4410c19))) (q (q (w 0x112432a46fb81b2 0x1c9606c87248cab 0x1942396c0d10e59 0x11142d546518452) (w 0x10fe21f86228b57 0xd1a2a1c4490a85 0xc641ef4347862e 0x9b6180826c8633)) (q (w 0x1a021efc3f70dbd 0x11141d646238886 0xd3606c834c875b 0x1a82340c0090dd5) (w 0x111409346a18602 0xe8609783a0824f 0xade15b83f5079d 0x1b7236fc25304d9)))) (q (q (q (w 0x812010c021066a 0x47a19ac19d03e2 0x1bae09c8035025e 0xec210bc2170745) (w 0xc841d847318dd6 0x85c1b04733863e 0x104c08780cc842f 0x11321b0c14d02b2)) (q (w 0xe41bb403d807a 0xcec11e83628e6b 0x162c1a1859686c7 0x165e18082848b17) (w 0x105a124c2650491 0x1004376426582ee 0xdcc13583a48ddb 0x161c1a1859484d7))) (q (q (w 0x161e00686ee874b 0x1c005800d0961 0x1a2419f45958b02 0xc12b844c8d13) (w 0x1cde08b83968ddf 0x11239cc1110271 0x15402f404584e6 0x1cee04e81d084e7)) (q (w 0x1cf60ef81dd04f1 0x16042be83d90b05 0x11f41ec82688b07 0x1c005800d0962) (w 0x45c1b9447d8b06 0x2c00680c88e7f 0xd8a3a0c31d000e 0x10aa3a1c40101de)))))))) (q (q (q (q (q (q (q (w 0x3406141498292 0x29c33281d08e8b 0x1d1e18082ea8ccb 0xf423a4c0a505cd) (w 0x7a40a4474b87fe 0x17823a6c1d503a6 0x91c1754217842e 0x1004077818c8e9f)) (q (w 0x1d4e1a1832a8ea3 0x5f23aac0a706ed 0x6ac3a0417d828e 0x3427741a18342) (w 0x13ec00384fb0016 0x1c3621d870c89df 0x3400580070991 0x38c0c844c98aee))) (q (q (w 0x1b8a3abc43b0352 0x1c06246e3821a 0x1c2964759801a 0x14b62b7800d0016) (w 0x14ca3adc0e50271 0x7d406180c50272 0x1ccc003475d83e2 0x1d7e10281f503e2)) (q (w 0x7c43ae87330015 0x1d763af820503ea 0x7d43ae87330019 0x8823aec20503e2) (w 0x1c2c3ae475f853e 0x31409c85388ebb 0x2c00680070186 0x6dc0d883210736)))) (q (q (q (w 0x1ccc13c45398eba 0x6dc0d885330ec3 0x104431c45338eba 0x14cc0fa875d0762) (w 0x47c09e45338a72 0x13ca29cc0030032 0x2c0074639810a 0x34003846e801f)) (q (w 0x9a2237c5750016 0xa741da4269801a 0x1d7622084d88aeb 0x177a0bfc08502fd) (w 0x1d2a3b1c61707e2 0x8a413b474b82ae 0x131e06b84c68ecb 0x4fa3b3c38d0765))) (q (q (w 0xbbc10a476981ca 0x1db608b871c8ed7 0x12221c1c2910705 0x1daa244c2f105de) (w 0xedc038476b85e2 0x190607886408edf 0xd8a3b8c14f03a1 0x114a3b9c33b0202)) (q (w 0xda2229c199032e 0x10405546038c06 0x1dde02985f68eeb 0x17923bcc1190279) (w 0x12a41b445e5809a 0x1df612986ca8ef7 0x4fa3bfc2870d11 0xa0a3c0c05901da))))) (q (q (q (q (w 0x18a2027c04f04aa 0x1dec3ae4629869e 0x93c1ba475d86fa 0x37c0c0438f871e) (w 0x1e1608c83788f07 0xbca3c3c07d0115 0x6436e47898cb6 0xd2e158834a8dbb)) (q (w 0x10ca0bcc07f02f1 0x10ca3c5c16b02de 0x1bfc37b478d87ca 0x9c411046ff8206) (w 0x81a138c3b30bea 0xd2c1df478f8362 0x1e40ae434b8776 0x9c615d82708f23))) (q (q (w 0xde4300803904d9 0x16ee1fd85ba8073 0xecc1da839d0cfd 0x19fe14f8720873b) (w 0x10c030439d873a 0x63401a87148e43 0x1c5a376c0ef0dda 0x1c5e0718715806a)) (q (w 0x38c366c0350d99 0x1c6632d87188f27 0x1c0a3cac0df0dd5 0x1e5e06b83f102d6) (w 0x3ae200810301d5 0x19761ff814d0cb9 0xa861a882a10769 0xd4626a84a706d9)))) (q (q (q (w 0x5c40c647998612 0x38c038479b82d6 0xaf615e83b08f3b 0x19ba3cfc0ed0e29) (w 0x10ec242466f822a 0x2c0618192890b 0x10ec0a4800d000e 0x4c409781d28f43)) (q (w 0x1e9615286448f47 0x75215ec35b0579 0x80608b81d30402 0x16da09bc117026d) (w 0x90c16a47a78262 0xaee20c84170576 0x4f23d4c29d0e3d 0x13409e47ab821a))) (q (q (w 0x193621d864c8f5b 0x1e823acc00b0eb1 0x10ec0c781a9033e 0x178e2f1857c8f43) (w 0x632134c57d04d1 0x1c005857d8186 0x12ae22584aa8f5f 0x101a3d0c1490f41)) (q (w 0x99a3d8c31b062e 0xe341ba87670cb6 0xdd602180b084cf 0x3e003800d001d) (w 0xdd23b3c16f0855 0xd6c20d437583f6 0xbd404080ac8f67 0x1ed603f808e8103)))))) (q (q (q (q (q (w 0x7660fd82ff03b1 0xbfe21d842b0f5d 0x1a622bec0c70af9 0x7ec38046998352) (w 0x55439d4701872a 0x1ebe0a381c48e77 0x1eca3bfc43b0efd 0x10623d9c43b0376)) (q (w 0x7423dbc1b307d2 0x3425647b982a2 0xaf2256c00b000e 0x125215ec43b0bde) (w 0x12560058007001a 0x1eee1d881310bc1 0x10ec1e68791079d 0x1efe09883728f7b))) (q (q (w 0x14aa22fc45f0335 0x5dc1e740a18142 0x164a1e7c43b02d6 0x1b523e0c4490886) (w 0x3417f46d583e2 0x193404380c285ff 0x193621d818f031a 0x1f0e06b83eb0e05)) (q (w 0x161224ac57b0929 0x1d6435547c58452 0x1f1e21f82688d57 0x1bba3e4c42b0bb5) (w 0xf2c29d46ef8c02 0x16521e5c2e705d6 0x163a3e3c4790f8e 0x163e2c88593087e)))) (q (q (q (w 0x1d1600580070e89 0x1ca23e5c343090d 0x16ac2a1845d0842 0x1782394c28f0686) (w 0x3a2f0c0d106a6 0x3e27084e70dae 0x1a9a273c0870c3d 0xdf4266461f84a6)) (q (w 0x1f3606283788d4f 0x16aa256c5170959 0x4cc02247cf87b2 0xe0e2208382808b) (w 0x9222f4c7330bd1 0x34415e4249862e 0xc5e06c839c857b 0xf321cec7b107c1))) (q (q (w 0x16e21f0c30b07fa 0x100437645b98802 0x12d622084b48ddb 0x19e2138c73304e1) (w 0x17ec15782b50436 0xad606381d4855f 0x1aaa097c12f0eb1 0xe6c1d946798856)) (q (w 0x11f431085948d57 0x121c21f858a8fa3 0x6540d187d08b17 0x77c0ee85948fa3) (w 0x1b060f086c08fa7 0xe923eac155018d 0x17a21d2c4870b16 0x68c3e34217842e))))) (q (q (q (q (w 0x82410581df032a 0xe94290458b8c22 0x65409585c90b1e 0x1844104820b03fe) (w 0x82c0f987d083ff 0x162c0ff86110412 0x18443b041ff89e2 0x13c21d2c72709e2)) (q (w 0xe9406c82090e56 0x1e720ffc46b03fe 0x67436c458b81a6 0x11bc31a87ca8b1f) (w 0x171439384950b2a 0xe9219ac1ff066a 0x194c0ff83350df6 0xcd6037872e83ff))) (q (q (w 0x159a329c04d0ef1 0x15842b2856b0f9e 0xb2a36cc46b03fe 0x1cec29546fb8106) (w 0x282395c1ed0cde 0x23a050c513013a 0x7e4006408f80fa 0xbf41ba80af0e77)) (q (w 0x18b608c862c8ec3 0x1de608b815503a9 0x144a395c72b0a25 0x5840b5816d0eea) (w 0x158c184856682c3 0x5b4377855a82db 0x37c196832b0452 0xb92377c30f0316)))) (q (q (q (w 0xb24152877585f6 0x13940b086ef0106 0x97c09341618a26 0xf341488307060a) (w 0x89c15282b1073a 0xd0c04186fb0592 0xffc1db83d70f62 0xdd412a852c824f)) (q (w 0xc1c32e82fb05ce 0x38c196832b0452 0xffc093819101be 0x144c272841f02c2) (w 0x117426184b3092e 0x135425384af0926 0xd0c2e1849b0426 0x1cac2d587cb032a))) (q (q (w 0x1d82093c52b0ac2 0x24c01380290be2 0x1f43e58195011e 0x13dc043851309ca) (w 0x7fc093856103fe 0x144a093c4f10db2 0xe5439d41618146 0xcac30a843302da)) (q (w 0x37c2f882d305fa 0x24c013802907fe 0xf5c047818f0316 0x126c3e585ab032a) (w 0x139427b83430b86 0x1bc03585610a26 0x49c0b0852b00ea 0x7fc2b286d903fe))))))) (q (q (q (q (q (q (w 0xffc0ac869a80d7 0x7fc0358568824f 0x1de408b82b480d7 0x5b61c8834c82c3) (w 0x1ccc109c42d0f11 0xad6361855a84bf 0x1d603a807707a9 0x14aa03bc7750ad5)) (q (w 0xd3605182d3813e 0x20403080290ebd 0x1eb4020804d005e 0x9c0b6842a805f) (w 0x654184808f0ac6 0x50c1ec843f0776 0x21c03d814b00ee 0xa74142406180fa))) (q (q (w 0xb1c11182b500aa 0x124425d8061054a 0x7fc2b381ff0b86 0x15842af802f0a56) (w 0x13c427b84e50a26 0x1ea030c1ff00d6 0x1f403082ad02b2 0x1ac017852b010e)) (q (w 0x144c27284f709e2 0x144c1a681ff0abe 0xa74027406183fe 0x94405482e6809f) (w 0xc7c0de841c80d7 0x1de06d80d50646 0x1aea03dc1ef0f1d 0x58c1fa408186b6)))) (q (q (q (w 0x149c36b84788297 0x142c293874082c7 0x134295416d8dae 0xdd62248564869b) (w 0x12b21cac4470b29 0x10b636a85c50a4e 0x17160a8810d0855 0x74230ac66f0d65)) (q (w 0x1b122e2c1d30b8a 0x3140e7465d81e2 0x19bc30a85af013a 0x18563a087c8839f) (w 0x11c337c13d09e1 0x1ace09c84f08d37 0x4e409e801901e9 0x9e207ac4f10033))) (q (q (w 0x4f235dc1b70362 0x4d2362c1390dba 0x4d60f48043021a 0x2ca36ac2ed0c19) (w 0x2943a640b38266 0x169e22385a68db3 0x82c0da81af04d1 0x9a62b3851f0a16)) (q (w 0x147e048859d00c9 0x2ea134c2690a05 0x2439a446188c2 0xae122802a8a07) (w 0x1eaa0dfc5fd037d 0x1cc2fd4245809a 0x75c36a46dd814e 0x1bbe03085688dab))))) (q (q (q (q (w 0x63a33bc0ef0ced 0x1c6237dc43b033e 0x1c6630b83750abe 0x5c4303859d0831) (w 0x177a395c43b02ee 0x13c234bc3750d2e 0x4ac0bd86c58d8a 0x177c1ba87a70762)) (q (w 0xbcc21747358e32 0x185c1ba865b0abe 0x127c24787648e77 0x1a6c2b183090656) (w 0x1c42ad826701be 0x104433f82950ace 0x151439d83ef07ca 0xec42b083410e6a))) (q (q (w 0x10ec09581eb0f4e 0x1c64395828906ea 0x1c62ef86170abe 0x1cac03886970825) (w 0x1c642af86170bbe 0x104c179860680e3 0xebc37986ab06b6 0x177c2af837500e2)) (q (w 0xbcc21940718c2e 0x177c0d984f683d7 0x106434184f684cf 0x177c21d876304ce) (w 0x1c41ba83990642 0x1a0c3d942678c2e 0xe64133841309ee 0x1c419083750736)))) (q (q (q (w 0xe2a038c5df0c2e 0x181427842678956 0x2c00385868717 0x17c01880448017) (w 0x36420940318506 0xf202fc0db01aa 0x47408f800300ae 0x6ec0d98758807b)) (q (w 0xebe37a868c823b 0x185c35581710825 0x181c355841287df 0xfdc1e844118c2e) (w 0x1d54278449f87ca 0x177c38f83ee8957 0x5060a084f087df 0xf322c3c05709e1))) (q (q (w 0x9cc278460787ee 0x4ea022c04f008a 0x13c4015801300aa 0x1c4341803d008a) (w 0x7e40f3839909a6 0x10cc1f78629071a 0x10441cd84130ec6 0x13941ba87a90c2e)) (q (w 0x5414240138bbe 0xaac06780530062 0x88424182c5006e 0x18a4009841d06b2) (w 0x10cc1f781f902ea 0xe6c1cc84130ec6 0x177c1ba87a90822 0x185c26984e500e2)))))) (q (q (q (q (q (w 0x139414e83748027 0x185c33e82f2802b 0xdd402f85df002a 0x99a009c0150026) (w 0x1ada00ac10b0212 0x1c42fa82f30d6a 0xdd42ef80130c2e 0x10342da402b80be)) (q (w 0x177c30b80710056 0xa6401d402b86ea 0x1c4009859d053e 0xdd4015867f0566) (w 0x19ea018c61700be 0xa8c13783b1081e 0xac2ce823f0062 0x185c2ef837500be))) (q (q (w 0xbec28940138026 0xe6c349402b8c2e 0x25400e87868063 0x6ec0138105012e) (w 0x1b3a00ec35b0102 0x13dc00e84130ec6 0x4c27285130062 0xac30b85df06ea)) (q (w 0xeec25d85c28027 0xae0d58716803b 0x13c201bc0e709e1 0x4443ac403b81c6) (w 0x1163bf813e807b 0x13c2027c4930599 0x60c20d4053821a 0x17e21d8355047a)))) (q (q (q (w 0x10ec0bb816b07a1 0x20608887be80e3 0x82a09dc29d0765 0x5ae08b83970e12) (w 0x18a0bac2530e8d 0x1cf2031c0510046 0x2242df41778a4e 0x18c2784025804a)) (q (w 0x60e1a983b480c7 0x79e0eb82ed015d 0x74a11fc07d0159 0x5c4132426783c2) (w 0x4340ef839684cb 0x6e00d823083bf 0x8c61be8441099d 0xf3c0e882df07a9))) (q (q (w 0x4c439b426f82a2 0xa66341853e84e7 0xa0c142824b0dc9 0xc04352424b852e) (w 0xcf411c801a8507 0xd4c0738183027e 0x147411985648037 0x8e620085cc8307)) (q (w 0x13520c4c18903a9 0x1af4278429f8026 0x74418882e48547 0xfdc21d83c30782) (w 0x71e0a381c6858b 0xe212bc2570f09 0x1674138403984a6 0x76184801c84e3))))) (q (q (q (q (w 0x1f52166c28f0969 0x1ae427881850f3e 0x13c408a8138830b 0x13920c2c187030a) (w 0x179c278405d80ba 0x17bc0d68414830f 0x2a40ea435387f6 0xb5c1e640a9822a)) (q (w 0x68c38a42d78876 0x150c2bd40e381c6 0x9e426982ed0e66 0xc042b781f503e2) (w 0x7d40f880e304f2 0xf5c31040e38412 0x1c9c28585948347 0x13b21acc5210b1e))) (q (q (w 0x53437d41a5834a 0x69628581a4829b 0xbfa0cec19d0415 0x6740d281a706a6) (w 0xc04394852c834f 0xd643a1847908de 0x11243a081a701c6 0x67439383a5092a)) (q (w 0x6f2071c4f1034a 0xf9c2718629059e 0x67606880d7062e 0x69607f85fd0eb1) (w 0x3bc3448287027d 0x8d411b83a6834f 0x8d63c98278837b 0x64211bc0550509)))) (q (q (q (w 0x1c4c2784185830a 0xd6e07684f085ff 0x4ac0d287410ba5 0x3fc0ab83ff0c26) (w 0x63c0c9869f02e2 0x159a07fc15707fe 0x4c2b18561003a 0x5c617b8282803b)) (q (w 0x8f20c7c0d70df1 0x6140c641a581e2 0x144278418587f6 0xa0e02c84f0847b) (w 0x80a097c321025d 0x7b43334375836a 0xe5e1f28606871b 0xfca1ccc19f09cd))) (q (q (w 0x111c03043a585ee 0xf0600486dc80c3 0x1cfa137c43b04dd 0x1ccc138427384e6) (w 0xf0e00986ee84e3 0x1a9a0d3c401034d 0x2fc00a43ef8882 0x1862028060802b)) (q (w 0xba1f9c4450f95 0x91c2cc402f8146 0x189c0ce85b287ff 0xb141e9419d8b6e) (w 0x1643b442c587aa 0x76e0ed86e880b3 0xd64071844703fd 0x78c232867883ff))))))))) (q (q (q (q (q (q (q (q (w 0x38c35c81fe86b3 0x158429384fc81c7 0x10360f681ce83ff 0x16a207c1110031) (w 0x1eaa02dc0050012 0x28427284f100a2 0x191a050c6190b52 0x1b3a098c78d0262)) (q (w 0x1c14278441187d6 0xdc409783788837 0xe64242857c86e3 0x15c21ccc43b033e) (w 0x2142a544418f8a 0x1594147855a888b 0xc2c2928370888f 0x120e29384e488cb))) (q (q (w 0x133e1f485bb01e5 0x1112271c3f70f6d 0xb2416386450a8e 0x158426d855a8593) (w 0x120c26f44458026 0x144011850c8907 0x8a4184863a89bf 0x14361f2861a89cf)) (q (w 0x13c2296c6e109e1 0x143430a41018202 0x14fe3ab87a08a1b 0xcae07e80f70655) (w 0x1be0ac806f0471 0x133203ac30b00e9 0x1b0c24645478886 0x8f4272454b8026)))) (q (q (q (w 0xce01982d28acf 0x5d42ad80470a95 0x159c01982eb048e 0x12bc249867485a7) (w 0x14ac2c380130ab6 0x159c16982a5055a 0x1c6a169c513064a 0x111c222808304e2)) (q (w 0x123c174876505f2 0x4c2a584af048e 0x1f4192855b0abe 0x13c4026852b055a) (w 0x144c01984e509ee 0x159c02382d30602 0x37c26081808067 0x15143448143010a))) (q (q (w 0x1d4093817507aa 0xc2c300852b055a 0x4c019856107fa 0x7743dc40338ace) (w 0x5d60ee86d280eb 0xf941fb82990575 0x1b1c2d0822083bb 0xa6638785ae84e3)) (q (w 0x14ac15dc78109e1 0xacc04842d381c6 0x64c08181488123 0x1ed20a4c31f0322) (w 0xae40484193833e 0x67e36484f08123 0x150a159c05509e1 0x3c43b942b985de))))) (q (q (q (q (w 0x40c1b14287850e 0xeac22942eb8676 0x150c15c8489068e 0x132c2598197051e) (w 0x11742618407068a 0x6541058512851f 0xae421f85208573 0x45c139826a8573)) (q (w 0x1d143a086f084d7 0x7bc0f9800c86c7 0x5de0bb82088757 0x18442d4810304f1) (w 0xda2081c7330416 0x126205fc0bf0182 0xe430f40c1814a 0x111617d87488073))) (q (q (w 0xde224cc6e70d79 0x2ca260c13d04fa 0x3bc03042c38586 0x84142454b81da) (w 0xdca142c3b5027e 0x13da198c3b10662 0x172408c852b010e 0x4fa2b3c0e30472)) (q (w 0x3bc11c8567002e 0x5a40d4803c802f 0x157c27b86ed0272 0x38c2a0801701de) (w 0x19dc13d83b2802f 0x100437680ef05d6 0x170432b8276807b 0xbac01e855b09b2)))) (q (q (q (w 0x19dc11180ef0026 0x5c06e8401008e 0xf607185410dda 0xf413dc1ad09ed) (w 0x1bac07185410dda 0x38c2a0801701de 0x38c2a080ef027e 0x524389872e807b)) (q (w 0xf408681c9039a 0x3742dc80ef0802 0xf60718541002e 0x1204067879b0669) (w 0x131a0a4c0e3022a 0x38c08f80cd010e 0x3ac0a48035023f 0xf411c8751003e))) (q (q (w 0x3bc00b80dd0cee 0x7e07184010a82 0x150401e827b0ea1 0x3bc09c801f01c6) (w 0x139200fc0e30a82 0x6fc08f403d81c6 0x2ac28940eb81c6 0x3ac0d0812b025a)) (q (w 0x21c00b806f0dda 0x564344823900d2 0x4e401a801f0a56 0x1974077813f00aa) (w 0x10040718541007a 0x15a40d1874a80d3 0x1cc03481ab0dee 0x65429581590472)))))) (q (q (q (q (q (w 0xf437680350cba 0x15040778017003e 0x74a00bc0e30026 0x91c08382e70daa) (w 0xd61be862506d2 0x13ba01ec3d90461 0x1ec27740698e16 0x822037c70b0a16)) (q (w 0x169431e407b83c6 0x3ae22184788157 0x1d9a077c64b04d1 0xf54134411f8646) (w 0x526224851c825b 0xee40d0c6a304d1 0x12520d1c2a5060e 0xa9432741bf8892))) (q (q (w 0x6fe0d881be839b 0x3aa11cc49f04d1 0x3ae00981b70362 0x6fe00981b7037d) (w 0x4a0cdc47b0335 0x84c2f6427b8412 0x3541ca421384f6 0x9ec0f881f50426)) (q (w 0x14cc0df42138026 0x4c105827b03ea 0x1bfc10541bf8426 0x134c13c81e30bda) (w 0x7c427881f5037e 0x5220dfc01304f6 0x9ec0fb81bf0a66 0x40c3dd41498026)))) (q (q (q (w 0x52439141038412 0x7c63198268837f 0x1c2c07587a70031 0x524071820b0412) (w 0x1f042788013037e 0x5243e040eb8292 0x82409586ba8293 0x1ccc07581bf0416)) (q (w 0x4e0a484f10026 0x3ae09e805509d5 0x1f4a0a4c5e509d5 0x16bc0e985690eb6) (w 0x4e20a4c1d50292 0x140a4866901da 0x17642b941bf83a6 0x12c40aa85510b12))) (q (q (w 0x6fe00980eb037e 0x6fc34080e30ad1 0x14820a4c1d50292 0x9a20dfc5690466) (w 0xf42b241f78d62 0x13c2109c56b0ac6 0x179414c42018402 0x54434284e50826)) (q (w 0x9ec03484f684f7 0x142c276406982a2 0x137c2d7415189ee 0x77c2728513048a) (w 0x1a6278806902a2 0x23c11880730cd9 0x73c2b2852b03ae 0x9c38782bd0bca))))) (q (q (q (q (w 0x158c2b584130376 0x1a427285130142 0x7940bc408f8876 0x23c0d983e90a26) (w 0x13b2034c68500d2 0x13c403484f70466 0x1be03784ec80d3 0xb7401f408f89ee)) (q (w 0x1934087804d0a06 0x1eb4295403f87aa 0xfc071815906c2 0x10ec11a802b0086) (w 0x144c0d6848506a6 0x5c18685bb01c6 0x139404784f100d2 0x142c007403f81c6))) (q (q (w 0x23c27284e10906 0xf9c18b8412801f 0x170c248866307d2 0x10ec0ce872d061a) (w 0x10ec33140a18026 0x37c0e080ba821f 0x41c09e8139008e 0xc9c0de82488177)) (q (w 0x12d425b84d701f6 0xf5c0ed83ef0606 0x5143ae8307021e 0x174425984550176) (w 0x170c22c849308e6 0x12bc1be829f08ba 0x155404280a10aca 0x158c2a285290ad6)))) (q (q (q (w 0x1a1401f8069080a 0x4c278808f001e 0x170c22a817e801f 0x3c4278403f8026) (w 0x23e00984ae80d3 0x1332050c65d09e1 0x122c107865f04c2 0x9dc016804b08a2)) (q (w 0x4c257848f04ea 0x12e0f28740805b 0x2ee26883ed07c1 0x133a087c1a90e2d) (w 0xfdc13441458616 0x54e0a9826882f3 0x9a20bfc3e904d1 0xf34134419d87d6))) (q (q (w 0x7061e88268837b 0x9a20efc3d304d1 0x16bc134420f8616 0x3761db80dc8493) (w 0x57a130c3c504d1 0xf94134415f876e 0x9de009840884eb 0x101a13dc0130815)) (q (w 0xaa413442998026 0xaa61568268853f 0x9a2156c3c904d1 0x4c1d342bd878e) (w 0xc2e009842885d7 0x1092193c0130751 0x4c18243358026 0xd4e0098426860b))))))) (q (q (q (q (q (q (w 0x100a1b0c3fd04d1 0x55c1344395876e 0xe9e1f3826882af 0xc3a0acc15904d1) (w 0x1874134430f876e 0xee623582688753 0x135a1e2c0130c5d 0x4c22e43c78026)) (q (w 0xf3600986208793 0x170a1e8c0130871 0x4c26a43d38026 0xf9600984d887ab) (w 0x9a21f3c3b70ce5 0x1abc13443e98d1e 0xfb61db86a087d7 0x9a21f7c68b04d1))) (q (q (w 0xf7c13440f381e6 0xfde1db868087bf 0x12721cec0130739 0x56c13443fd8026) (w 0x100e2ed826882b7 0x160a15bc2b704d1 0xedc23e4407876e 0x71600981c48813)) (q (w 0x9a2205c0130919 0x1afc13444258b76 0x10a60098798884f 0x1a3221cc0130f61) (w 0x1ef41344443876e 0xf3e1e782688893 0x9a2228c0130f5d 0xf8413444598f86)))) (q (q (q (w 0xf2e1e5826887c3 0x162a22ec013090d 0x49c134446b876e 0xe961db83a4824f) (w 0x9a20e7c1cf04d1 0x1c0413444738b8a 0x11f6309826888f7 0xeba157c3b7055d)) (q (w 0xe5c13443af876e 0x12062ee8268872f 0x71a137c26f04d1 0x4c26d41c78026) (w 0xd460098350890f 0x1182038c07104d1 0xb5c13444618026 0x761db801c85af))) (q (q (w 0x5c207fc0ff04d1 0xedc3354171876e 0xb1616282688917 0x76a246c5d504d1) (w 0xedc0c741db8026 0x12763568268831f 0x9a2098c13104d1 0x1434134440d881a)) (q (w 0x11962328268893f 0x9a2208c41104d1 0x1d413441dd83ba 0x5d60ba826880eb) (w 0x9a2138c27104d1 0x4c14740338066 0x7e1db801e8027 0x9a2147c4e304d1))))) (q (q (q (q (w 0x3c134414d829a 0x2ee05d8268801f 0xcea0a2c14504d1 0x10ec2158741063e) (w 0xcee06885f884d3 0x1dea1dbc3c90995 0x1c92257c3e50612 0x51c1e2439f873e)) (q (w 0x75c1bd83348963 0xf4a1bdc2050762 0x65421f43b18922 0x142c29384be896b) (w 0x12de2a2850f0dae 0xb5a25fc1430381 0xa940de44c7841e 0x12de25b84f2899b))) (q (q (w 0xa1c07883070c05 0xa041d1428780a2 0xa742ba813b0042 0x196a010c055027e) (w 0x4ee06c82f30736 0x10d40fa80310a25 0x62018c39b0276 0x6627880d1021a)) (q (w 0x19209dc2910609 0x196428b40658086 0xa061aa848083eb 0xa46276865909ed) (w 0xa46148842d0a25 0x1dfa179c3d7097d 0x4e409f811701ba 0x13e027808e822f)))) (q (q (q (w 0x13ea09fc3b70c19 0xc8c18f841d0372 0x654103855e86ab 0x7d417d81fc8737) (w 0xc8c21880d901b6 0x104a0fac4d30642 0x36c06a81f506b2 0xdf425741f581b2)) (q (w 0xd1c1bd857a83fb 0x75c23f833505de 0x65c1cd82990abe 0xf3426285d1032a) (w 0x10242a483d307aa 0x14bc18f83610802 0x3540fa84790ada 0xbbe2c080db01b2))) (q (q (w 0x1b9c049819508b9 0x14c4154807d03be 0x1e92049c323063a 0x5741e981df0922) (w 0x1524191831d01b6 0x99c15685fe83bf 0x2405181df0182 0x9ea133c0e30876)) (q (w 0x3040ca81430156 0x24c00281df0c62 0x13ec071854904ce 0xd0c07183950be2) (w 0xbbc23787330af6 0x160406d80d501b2 0x1a14049c55f0a2e 0xd5403b40ab8abe)))))) (q (q (q (q (q (w 0x24c1fd80ab05aa 0x18203bc21f0432 0x1e442f140938f02 0x2ae03b80db091a) (w 0x157c03b81b90bdd 0x157c119851683bf 0x87e0ca863c8433 0x1de03b81df0829)) (q (w 0xa6422983450911 0x101c21f83ad03b6 0x14bc18980770b02 0x36423c85490ada) (w 0x130c06a81f501b6 0x15ec2ab83c90996 0x157c07182190156 0x87418e85ac83b7))) (q (q (w 0x76e0fa81db0aee 0x14bc1898013087d 0x36423c85490ada 0x101c2c080d501b6) (w 0x86405581f500ee 0x76c2b7855f01c6 0xb4a009c7330af6 0x9540cf407780e6)) (q (w 0x13a03bc0770602 0x88c04180ab854a 0xbfc045407780ee 0x902039c07700e6) (w 0x4c11040778202 0x36009800c81ab 0xbe2003c013000d 0x4c34140d98026)))) (q (q (q (w 0x40600982fc81b7 0x10aa0cfc01304d9 0x4c14a41db8026 0x7d6009827883bf) (w 0x1aa210cc0130eb1 0x4c017421d8026 0x8860098472805f 0x19fa08ec0130239)) (q (w 0x4c0f542338026 0x99e009851e83d7 0x1b62005c0130015 0x4c0b5426d8026) (w 0x9e6009829682d7 0x1d1211ac0130469 0x4c29f427b8026 0xa5e009849e852b))) (q (q (w 0x1b7a125c0130495 0x4c0ee42ad8026 0x9c6009827083bb 0xd8a0bbc01302ed) (w 0x4c1d542d38026 0xe6009803885ab 0x40a009c0130175 0x85a05dc20903c6)) (q (w 0xbdc0ee41038676 0xfbc03880ae83bb 0xb1a038c09f0552 0x2be108820d0762) (w 0x18b40b080a70185 0x88c1e340ed81da 0x7960f2877082c3 0x79420981e90dc5))))) (q (q (q (q (w 0x12e0258220841b 0x103a108c2330765 0x83c29242c781a2 0x4c0ce83e085df) (w 0xdcc05985128027 0x334088808100da 0x3540d081a5023e 0xb6416e82e1074e)) (q (w 0x1194079862d049e 0x110a036c43b041e 0x1472059c1e90226 0x142c24a40f3813e) (w 0x25c089c1af036a 0x99a04bc02900fa 0x6d404684950086 0xa404b820b035e))) (q (q (w 0x36428084e900fa 0x147415480f305ca 0x38c2b240298aca 0x25e12482a2811b) (w 0x163208fc1cf09e1 0xba4123836f06da 0x132c254835305da 0x41c18383c907ca)) (q (w 0x7dc11c85930343 0x3cc0ad81d7058a 0x2412481c107ae 0xaa4014843b000a) (w 0xdbc1a8858c834b 0x69418882e9048e 0x56c0e08307020e 0x1412482c503ee)))) (q (q (q (w 0x10ec15480f30012 0xbec28e415b8052 0x3a0d2c2c107ea 0x99e15480290472) (w 0x112c20f814b089d 0x9740858109002a 0xdb41b380110436 0x19c004824704b6)) (q (w 0x12a40478493091e 0x1592008c0af07ca 0xb040d2819d02e6 0xf3407e801105d2) (w 0x163413385910532 0x15c407985790a6e 0xf5c183815b0ab2 0x4b41e484c30382))) (q (q (w 0xa418082a90876 0x6540c5854e8023 0x1a1c1e683c70106 0x5604784930b22) (w 0x1dac2a3838706a5 0x3e425084a308ce 0x164c016828b051a 0x37c00a84050472)) (q (w 0x83c2c28441065e 0x132c22b801106ca 0xc1c1eb83c907ca 0x14dc033812d0382) (w 0x15c421d82a90af2 0x4605780290602 0x37c34484870b09 0x15c41e984550302)))))))) (q (q (q (q (q (q (q (w 0xc0421d8261010a 0x153c00281430052 0x3a00ac01102b2 0xd5c134825b073e) (w 0x3642c282e9041e 0x147406f8243090e 0x6540c08419082e 0x6f41e983c508aa)) (q (w 0xaa40798009002a 0x50c18085710876 0x5642a7808502a6 0x1472004c0290022) (w 0x56280856502da 0x8940cc84a50691 0xb2c13b829908a6 0x125424984c30242))) (q (q (w 0x604073847508e2 0x1a241eb80df09e2 0x121c2c280150892 0x153c04280090b22) (w 0x440a1815902a6 0x10ec2bc8537000a 0x56c01483010ae2 0x81c29382d4800b)) (q (w 0x5f40ca851d0aca 0x1154046854f010a 0x60c2ac850107a6 0x2bc10a4005800a) (w 0x605780008013 0xe72008c0af0631 0x2bc3b54015815e 0xb61c984f08053)))) (q (q (q (w 0x19e1e682f30789 0xb4a057c1790939 0x5e414b40f387f2 0x2ce06b80b281f3) (w 0x151207ec5390d99 0x67a085c55508a2 0x113436483370c16 0xc0412a800300ae)) (q (w 0x1f32001c4f10c6e 0x32400183010efa 0x15e18086cb0006 0x58a0a5c085090d) (w 0x148c283856b0a16 0x45608a84f082a7 0x168c33a83d70999 0x58e028834c82b7))) (q (q (w 0x2d602181fb0169 0x102a0b9c74106e1 0x1fc10c41798452 0x17409e80ad004e) (w 0x1394020804d0a06 0xae429140418a26 0x1f405a800c80bb 0x11dc3c18138815b)) (q (w 0x7141e884f1016e 0x38c25b8511028e 0x2de128821c816b 0xada014c0290195) (w 0xc2a063c0c9018e 0xc9c0658303024a 0xe0c008800905d6 0x1084175400987ba))))) (q (q (q (q (w 0xa6400482930b4e 0x12cc2618199032e 0xf541e4845d0ba2 0x7bc29384c88013) (w 0x80c008c56303e6 0x142c26440cb8ac6 0x441ba80cb035e 0x4628d84ff0ac6)) (q (w 0x13c2065c1470301 0x50c0d141258442 0x1161078044827b 0x10ec04781cd00cd) (w 0x12c0f4822080cf 0x60e32c84ec8097 0x60c28384b50415 0x19a0c1c4f70a0a))) (q (q (w 0x60c27985050c6a 0x19e27b80e30c72 0x2ba02fc05f01a9 0x18fc1774183853e) (w 0x65e21d8357041e 0x67e382827d0c09 0x2bc096805f00d9 0xdc412782dd04e2)) (q (w 0xc0421d8197041e 0x4f43c1833e80bf 0xb1a036c43b060e 0x1bc033413d81c6) (w 0x26c230406789ee 0x38423680010092 0x51c0be81810332 0x30a000c3d108ee)))) (q (q (q (w 0x45c07380f1041a 0x1262aa80a507ee 0x191411582a70002 0x5c2a28085078e) (w 0x144c19284f10a52 0x15a42ad808f0926 0x11a40b3819a80df 0x8ac03680e10776)) (q (w 0x3dc1e386450446 0xc940a3817d0302 0xf5425c808f0926 0x21420283d108ee) (w 0x1bc2ad84f10092 0x1262898017096e 0x122036c7a30269 0x2740f240498602))) (q (q (w 0xe6408781f480df 0x32a04dc62d00ce 0x4dc24c409d810a 0x1c14076829505c2) (w 0x30e316806704e6 0x11aa04dc11b0135 0x32e033843b0352 0x2a070c1110981)) (q (w 0x67c065837104fa 0x3c612b80670732 0x8a43b2862b0659 0x11c1a08608822f) (w 0x45e1148117065a 0x63420b816f0edd 0xffc1b8411b835a 0xe6411485650196)))))) (q (q (q (q (q (w 0x156c316809b0186 0x19c278856109ca 0x3c204dc049061e 0xc3c278809b01c2) (w 0x46c2b4409b8092 0x10ec398856509ce 0xff406f806709e2 0x158c02485610452)) (q (w 0x104c0d487148187 0x30c052869100da 0xca41fe834101be 0x13942ad83090452) (w 0x19c27885610a26 0xc0404d85630092 0x23c1e9848f0936 0x1b41e384b680db))) (q (q (w 0x1242b0855b0452 0x9ec34440498602 0x5b42938007800e 0x19c21d86d70a16) (w 0x1e21d800680db 0x7d4036812b0169 0x75c0bb86110602 0x12403382090a4e)) (q (w 0x149c0fa409b89e2 0x3d409581f4816b 0x149c10486110187 0x32e03384f101c6) (w 0x18a2024c09b0092 0x12403381b302fe 0x38608780668137 0x7e40ce84c708b1)))) (q (q (q (w 0xa02078c0490822 0x4c40ec810101b6 0x2207ac04900ce 0x14a42ae81018686) (w 0xb5c219410f8aca 0x46e02483cf033a 0x124069804b04dd 0x109c38680c48097)) (q (w 0x4c31682dd0552 0x4e2788049041e 0x33a003c741000d 0xa8406c80fd00e2) (w 0x1fc06b84e5005e 0x12403384f10a26 0x104038852a819f 0x150c1be82ed050e))) (q (q (w 0x13942ad85630aca 0x3c40a983d5094e 0x12421d8013019e 0x1fc27880d70602) (w 0x3a009c51300ce 0x4c0a2809b01e2 0xfd2009c0490a26 0xdcc17082d90586)) (q (w 0x69c22480810dfa 0x12410783710222 0x106180800709e2 0x19c05683770161) (w 0x4cc2728435025e 0x13c417d81fb086a 0x36404f823e80e3 0x10c01782a10a56))))) (q (q (q (q (w 0x19c27884e509be 0x16c401440438a26 0x10e407d8345017e 0x150c32a82cd06fa) (w 0x15a42ad85630aca 0x130c26584a70aaa 0x10c1e483d50966 0x1c090807102a6)) (q (w 0x144c00980410602 0x13c402f800e8053 0x1c289804901ea 0x4e01483010026) (w 0x39c18080490089 0x39c06886cd09e2 0x4b2009c01309e2 0x1d040ed817305ba))) (q (q (w 0x1a54014c0490876 0x12428982fb0822 0xe62020c4f101c2 0x10e03384f10ca6) (w 0x564043809f0ce1 0x194c26f80c70552 0x144c27280430052 0x124020806709e2)) (q (w 0x10627880e10876 0x10e2ad814b0ac1 0x4c1808045896e 0xd7a020c04100bf) (w 0x36c08c8417071e 0xfa41cc817f05a2 0x13c4024843b01a6 0x1932038c067035a)))) (q (q (q (w 0x12432980cd02b2 0xa203fc067090a 0x13c4038807f0056 0x4c2728067035a) (w 0x45a014c05f0082 0x53411a85e90f2a 0x17ac0ad80830aca 0x13c421d81630d0e)) (q (w 0x124186812700ce 0x15842ad856909ca 0x130c0478493091e 0xa41e9849b0792) (w 0xc0402280130602 0x172c005402b8026 0x12142be804d0bd6 0x10ec0d68425024e))) (q (q (w 0x2e03384f10092 0x12413a811b0891 0xac272800b001e 0x1240098029061a) (w 0xea416f847c8017 0x3e02480c9018a 0x3c04380a701fd 0x10ec0ab80a90a7a)) (q (w 0x3e03384f10092 0x1443aa82490c31 0x12408682450f56 0x8c40d0401389e2) (w 0x54c2f081d707ae 0x73c2b182a90382 0x14ac3448249081a 0x1c3c2f285d70dc2))))))) (q (q (q (q (q (q (w 0xc0421d800701ce 0x29402584e50026 0x13c400580490a26 0xc04243855a800f) (w 0x2c00784b7010a 0xfa003c0070ac2 0x654095813901be 0x1b41058611095a)) (q (w 0x32c25b85270412 0x13c4180800701c6 0x10e42bf400780ce 0x3e00383b88017) (w 0x10f2009c00701dd 0x1c840104029800e 0x12c2010c29d00aa 0xa6c13f402b810a))) (q (q (w 0x24201fc007045a 0x15c1f380730046 0x94c01f80d907c6 0x8ac1538000807f) (w 0x12dc04283c70c8a 0x156c0478493003e 0x15a42aa8529064a 0x13dc289803f0003)) (q (w 0xfe009800709ca 0xaac0ef866101a9 0xe94003809f0eea 0x10401084f08083) (w 0xa743bb852b003e 0x4001851309ca 0x1372001c007007e 0x15ac1eb817105f6)))) (q (q (q (w 0xcf41a080090532 0x58404e851301be 0x11dc261801f0a8a 0xc2b283d10792) (w 0x14a42ae85550ad2 0x3bc01f80dd0002 0x1541254001800e 0x1c0494003800e)) (q (w 0x13c40038236803f 0x4241c083688043 0x7e00f84f08083 0x26415680550071) (w 0xdfc13182ea8073 0x1c15d83c2808b 0xafc2cf81048093 0x940d480e90d32))) (q (q (w 0x8c03281930826 0x12dc3b283c30512 0xf1c24780830172 0x13dc2b0808f090e) (w 0x1c15a855b09ca 0x9600080238a26 0x37c025c6db09e1 0x15142728555013a)) (q (w 0x82026c0010092 0x1142b14021853a 0xbec00a83e30276 0xd0c2d5856b0562) (w 0x1340108565021e 0x88c1138645054a 0x12cc261849308aa 0x23c1e983c7092e))))) (q (q (q (q (w 0x13942b085130792 0x9402485450ad2 0x1c29a40158002 0x9600386b88043) (w 0x11600380a3016d 0xa9426e869d085d 0x1261dd83bf07ae 0xf12026c00703e1)) (q (w 0x12dc04281470c6a 0xbec148405181c6 0x142c36b80b480af 0x144427a84f100bf) (w 0x14600380ef00a2 0xe5c20182a902b9 0x142c293846e80cb 0x19e27e85190dae))) (q (q (w 0x6dc0d8815109dd 0x1482036c20b0372 0xfcc036850500be 0x140202fc20b032a) (w 0x17c105851d0226 0x17e02884f100ce 0x1c14e80550509 0x184437b80c280ab)) (q (w 0x144071820b0412 0x121c27c406789e2 0x7fc24181b500aa 0x82c09e861103ea) (w 0x13c407184b7010a 0x14602f805100ce 0xd42024c0070091 0x12ec1df82a50e9e)))) (q (q (q (w 0xb9a02fc00707a6 0x1c1714067800e 0x1ce00382e480e3 0x1a7203fc00707d5) (w 0x1c2e74081800e 0x21e00385f68107 0x1992048c0070bf5 0x1c1264093800e)) (q (w 0x26e003821c8133 0x18204fc0070795 0x1c3ba4061800e 0x1ae003806a8147) (w 0xf02053c007055d 0x1c01a40a9800e 0x2b6003854a806b 0x13c2003c0070889))) (q (q (w 0xccc27840b181ca 0x2de38884f0816b 0x13c205cc76d09e1 0x5ac278402f805e) (w 0x6e00d84f0817f 0x13c2061c6d109e1 0x9ac278405980b2 0x32e0a484f0818f)) (q (w 0x13c2066c0eb09e1 0x2b427840cf8e72 0x34632084f0815b 0x13c205dc0bb09e1) (w 0x15427840d581da 0xe00184f080ab 0x3e200ac0510029 0x117a06bc47b051e)))))) (q (q (q (q (q (w 0x42c0e3812302ca 0x5f404e803901ee 0x26406d80d7061e 0x1554202817b0566) (w 0x11dc028855d0a52 0xe6042801507a2 0x91c152805700e1 0x156c15a8649009e)) (q (w 0x13dc28980850072 0x1594047848f09ca 0xeea01cc0510ac2 0x1c204cc31b062a) (w 0x91c027853b054a 0x123c2b28599010a 0xfb42ad8229011e 0xc3c01c80510ac2))) (q (q (w 0x139201cc015009a 0xe40bd805100aa 0xe402880428073 0xfe028803f0073) (w 0xe601f80210071 0x117a01fc0510aa9 0x27431e80bd01ee 0x51c04c83d108ee)) (q (w 0x10e1ed83d30976 0xf5425383d90082 0xf4c25d83090776 0x15c024404f828e) (w 0xc240a3804f0ad6 0x1442b18561007e 0x12601c83d30976 0x8402480510001)))) (q (q (q (w 0x1e5c03240018092 0x401c817b0806 0x124009830c8093 0x1260008039002a) (w 0xacc2cb80af04f1 0x1442728039061a 0x191411182a5056a 0x124c00a8001078e)) (q (w 0xe22027c051011e 0xe9c17a82cf053e 0x144c00a80010006 0x14427284f7009e) (w 0xc1417886508003 0x195431180fb078e 0x42ad8447059a 0x158c2b28015080a))) (q (q (w 0xf2425984970ad6 0x602880390092 0x994321823b03d5 0xce406180f307e2) (w 0xfe4018803901ba 0xe0008015069e 0x42425781290385 0xd2c19584bd08c6)) (q (w 0x742b0860f02ce 0xf4422d85290ac6 0xf4c25d80990936 0x74015803e803b) (w 0x107c028803f028e 0x7601c8015080a 0x1940b481dd0f15 0x5ec186801d0806))))) (q (q (q (q (w 0xc00ec0150072 0x10a001c01d0026 0xc2402083bb07b2 0x44028856b0ac2) (w 0xf5425383d30976 0xfc0a380390006 0x114154852a803b 0x19f403183a30102)) (q (w 0x60c1198211062e 0xc3427284f70a26 0xc00e800100a2 0x5401080150072) (w 0x12dc01280148003 0xd6c0c840018002 0x12ac21140038112 0xde412980c70ab6))) (q (q (w 0x5e200ac00105b6 0xde4123838b008e 0x5400082db061e 0xebc1024015861e) (w 0x31c00a856103c6 0x5600082db061e 0xa4200ec07b0001 0xae00082db0e3a)) (q (w 0x25c1518259013d 0x1d0435984ab0162 0x31c16d85a902ea 0x1d4c2b040318002) (w 0x15a4019814101be 0x31c18380310aca 0xb6c1f284570056 0x1aca015c001002a)))) (q (q (q (w 0x38c2b48031815a 0xae00082db0056 0x1fc20d82830191 0xb6c0c382530cde) (w 0x94c20d830f0002 0x5402640338002 0x5601580250056 0x2015c3950051)) (q (w 0x1b401540398d82 0xfe0a780008057 0x2020c2db0001 0x29400040438492) (w 0x11e0f08000808b 0x2024c1d30001 0x7b4000404d83a2 0x1460ea8000809f))) (q (q (w 0x202bc1570001 0x454000405380a6 0x1960aa800080c7 0x2038c1c90001) (w 0x72c000407b83d2 0x2262f980008103 0x203fc07f0001 0x7dc00040838106)) (q (w 0x2661ef8000811f 0x204ec71d0001 0x2e400040938126 0x2962558000813f) (w 0x2035c06b0001 0x49400040ad823e 0x2e623e8000815f 0x205ec2a30001)))))))))) (q (q (q (q (q (w 0x9b400040a98152 0x2fe05f80008187 0x2064c5a90001 0xe3400040d78312) (w 0x37e0c2800081b3 0x2070c48b0001 0x63c00040e5858a 0x1d603a800081cf)) (q (w 0x204bc0970001 0x30400040c7818e 0x3a610080008183 0x201ac0350001) (w 0xe1400040cb8196 0x3b60df800081d7 0x2016c02d0001 0x2ec00040198032))) (q (q (w 0x35606a80008177 0x2037c06f0001 0xe2c0004007800e 0x2ce059800081df) (w 0x15aa000c5bd0001 0x10a40fe8247000e 0x159400885130ac2 0x1e0158015020e)) (q (w 0xd2078c09d0a25 0x15842b580450612 0x3c42b280110a26 0x132c254802b000e) (w 0x1e00a83c907ca 0x28c1d082bd086d 0x13c06c82fb0b8e 0x164057402b808a)))) (q (q (q (w 0xd60228047015a 0xb402182a901c9 0x14c03a821900b2 0x1c4381404f80c6) (w 0xb2202cc2750806 0xac04e4075854a 0x822015c01d0a26 0x13e02780818102)) (q (w 0xd0c2cd800b0011 0x15a42b085650ad6 0xac25b830d009e 0x115c1e484c3000e) (w 0x1382004c01507ca 0xd601a866f0566 0x15ac1a1859b0201 0x2c01a85610aca))) (q (q (w 0x334003802b096e 0x115c1e484c30012 0x242004c01507ca 0xec4040806300ea) (w 0x2aa005c009002a 0x1141148091010a 0x2c28985610ab6 0x2400a84b700c6)) (q (w 0x142428a81008017 0x147429185210a32 0x2c011801d0072 0x412004c4b70012) (w 0x26c062835d0162 0x12a41b5824700fe 0x474013837d07ca 0x13dc2728565008a))))) (q (q (q (w 0x164385856b0a26 0x41c02980630432 0x252005c0990022 0x10c045806b01b6) (w 0x6ec01380b705da 0x75c03d81db027e 0x15ac0248051011e 0x13942b28045013a)) (q (w 0x2c036851309ee 0x1c00880090132 0x29a003c015061a 0x7c066400980c6) (w 0x6ac01d80de8017 0x75c01e800e803f 0x23406c804d0ad6 0x38c2b48513008a))) (w 0x47 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139100167577754),(1,1107986675685073031),(2,16107331696),(3,16108011702),(4,8634004062037888614515),(5,1117019165318111402),(6,98967590600851),(7,1499250),(8,1917034),(9,1892466),(10,16108052710),(11,1892535),(12,15436529837),(13,1085494518957588649),(14,2072769),(15,16711606441),(16,2040039),(17,1117024661265596523),(18,2039991),(20,246),(22,11476811910),(23,1085453832127914123),(24,12282314873),(25,15772467407),(27,15503532199),(29,12282306727),(30,4612231017211802509372),(31,12148170899),(32,1925291),(34,1286299),(35,12953559197),(36,12617859226),(37,13892894865),(38,12617924762),(40,11946770586),(41,1417387),(42,132505044172945),(43,12282388594),(45,113259563843727),(46,138555109376115),(47,5682115147490138669098),(48,126456119214201),(49,1400971),(50,12282388627),(51,14765605018),(52,15503515783),(55,12147990675),(56,12685041835),(57,14765670554),(59,1117024664621293710),(64,12953411739),(65,14765670547),(67,1040445877024571527),(68,1107986675685073043),(70,16107626608),(72,1053957775351300234),(73,13557530771),(75,1058430584089526386),(79,16980467869),(80,15503335559),(82,1392795),(83,8634004052691502841971),(84,128656686112915),(85,14160543766),(89,1058445979601313907),(90,135805324288170),(92,100616723710066),(93,16175153345),(94,15772041370),(95,1925313),(96,12953469085),(97,100616723824797),(99,138554573152482),(100,1581229),(101,1117019162834845816),(103,15772000422),(104,1108012517094449287),(106,129207784366247),(107,1112489724684329114),(108,16980000925),(110,15705333875),(112,819748601005752435),(113,1581239),(115,1139510772894089331),(116,9298217464626706350234),(117,12148097178),(118,2031736),(119,1925262),(129,76171477306278366437384364),(175,819754100241612915),(237,98968060395688),(243,707149813825380413),(265,76171182126824892633342012),(267,76171477306278366437277864),(268,98967590625448),(271,170436717895730),(281,132505379938449),(286,9731956871),(288,1117024664621293736),(303,139104395960509),(321,13892706439),(349,13893034119),(391,15436898419),(408,8892393622248183120039),(466,1139547061341495411),(470,114852565094406983399596124),(478,13651153631026661179442),(484,413),(488,432),(489,420),(498,424),(555,3481959),(571,3547447),(603,1490998),(605,3449203),(627,108203325485551235583762511),(662,15503540393),(715,114363102445710),(823,1392782),(857,1392806),(866,128108541165738),(899,9113745542284175786150),(928,124806650757288),(989,1135039612953886909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x17c2ad81070015 0x50c02b830909ce 0x4404685690046 0xf9422b8513008a) (w 0x5400380e30ac2 0x224001802c8017 0xfec00f81ad0186 0x38c27b85130016)) (q (w 0x97c0334003800e 0x18c02083a504b6 0xbd405f80e8800f 0x1e404183b50466) (w 0x25c07780e100b6 0x19bc11e80bd0d8a 0x1394022809f005e 0xcc05f84f70a26))) (q (q (w 0x2e00180190082 0x156c04882290155 0x114017808500aa 0x13dc28984e50ac2) (w 0xc25b800b0176 0x1acc18780d48017 0x10405280410172 0x9403080ec802b)) (q (w 0x29a00cc00b0576 0x18c003825b0126 0x35c3594007874a 0x540128029000e) (w 0x40c01d818a800f 0x29c03280a9042e 0x9400a805300c6 0xc40654007800e)))) (q (q (q (w 0x640078025000e 0x144a001c00b0006 0x2c00180e3008a 0x74060805c8007) (w 0x36401e856a800f 0x4400385130ad2 0x2f4002804d03ae 0x1740238208800b)) (q (w 0x1dc19e4007803a 0x1a411782830b2e 0xc06e8005005a 0x240018013017a) (w 0x79c1d64005817a 0x42b58565007a 0x13dc289856900fa 0x1400380bd0022))) (q (q (w 0xc00983c90996 0x87c102400180a2 0x11dc00080710286 0x904383400587a2) (w 0x8bc141808701a6 0xc016815f00d2 0xa9403940078082 0x154c1d683bd05da)) (q (w 0x12ec2a8854f0a9a 0xf241e980050996 0x10400e80010286 0xb400380d0800b) (w 0x1e02080dd0006 0x1600180050025 0x1392005c0790121 0xfc10c80370096))))) (q (q (q (w 0x1e0298003000e 0x1c00580410011 0x1400080630082 0x32002c0030026) (w 0x14b407580e10192 0x76a003c0050006 0x144a004c0e701d6 0x31c07587410166)) (q (w 0x84c076400b8012 0x24005804903ae 0x14b400380050002 0xc00980050006) (w 0xb403782188003 0x139402a80a10036 0x14c06e80bb0a26 0x1600080030082))) (q (q (w 0xcc2003c00900a1 0x3ac0ed80cf0722 0xc000852d017a 0x2d43dd4009800a) (w 0x14b400380490052 0x2400280030002 0x144a000c0030026 0x1600080450102)) (w 0x5c00280a50001 0x180210006 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h23 h31 h43 h44 h48 h55 h59 h61 h79 h88 h95 h97 h107 h109 h112 h119 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u14 := (R u48 (R u16 (R u15 Z781 15) 16) 48)
  have u12 := (R u48 (R u16 (R u15 Z784 15) 16) 48)
  have u8 := (R u48 (R u16 (R u15 Z786 15) 16) 48)
  have u32 := (R u48 (R u16 (R u15 Z787 15) 16) 48)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u43 Z2388 43) 48) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1552,(R u127 Z3062 127),(R (R u1 Z18 1) u2 2)⟩,⟨Z498,(R Z2007 u119 119),Z3613,Z498⟩,⟨(R u82 Z1000 82),(R u127 (R u109 Z2422 109) 127),(R Z3936 u12 12),(R u82 Z1000 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2762,Z4150,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3194,(R u65 Z130 65)⟩,⟨Z652,Z2056,Z3794,Z652⟩,⟨Z1076,(R u98 (R u82 Z2586 82) 98),(R Z3959 u14 14),Z1076⟩,⟨Z1424,Z2802,Z1424,Z1424⟩⟩,⟨⟨Z275,(R u98 Z1837 98),(R u63 Z3266 63),Z275⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2160 98),Z3854,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2647,(R (R Z4019 u23 23) u32 32),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1464,Z2941,Z1464,Z1464⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R u34 Z1911 34),Z3467,(R (R Z403 u80 80) u88 88)⟩,⟨(R Z940 u23 23),(R u109 Z2317 109),(R (R Z3896 u8 8) u14 14),(R Z940 u23 23)⟩,⟨Z1286,Z2697,(R Z4073 u32 32),Z1286⟩,⟨Z1529,Z2990,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1656 u80 80) u88 88) u95 95) u128 128),(R (R Z3094 u44 44) u59 59),(R u65 Z28 65)⟩,⟨Z546,Z2011,Z3641,Z546⟩,⟨Z1032,Z2499,(R Z3941 u14 14),Z1032⟩,⟨Z1382,Z2778,Z4156,Z1382⟩⟩,⟨⟨Z185,(R u43 Z1763 43),(R Z3201 u61 61),Z185⟩,⟨(R u109 Z664 109),(R u109 Z2096 109),Z3806,(R u109 Z664 109)⟩,⟨(R u18 Z1094 18),(R (R Z2615 u55 55) u59 59),(R Z3987 u32 32),(R u18 Z1094 18)⟩,⟨Z1428,(R Z2881 u55 55),Z1428,Z1428⟩⟩,⟨⟨(R u15 Z315 15),(R Z1877 u45 45),(R u63 (R u48 Z3272 48) 63),(R u15 Z315 15)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3868,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1262,Z2670,Z4043,Z1262⟩,⟨Z1478,Z2954,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1936 98),Z3495,(R u65 Z434 65)⟩,⟨Z951,(R (R u109 Z2327 109) u125 125),(R Z3914 u8 8),Z951⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),(R Z4077 u32 32),(R u82 Z1316 82)⟩,⟨Z1534,Z2995,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 (R u1 Z1668 1) 34),Z3112,(R u1 Z99 1)⟩,⟨(R Z613 u80 80),(R u48 Z2025 48),Z3719,(R Z613 u80 80)⟩,⟨Z1053,(R Z2539 u97 97),(R Z3945 u14 14),Z1053⟩,⟨(R Z1392 u95 95),Z2783,Z4163,(R Z1392 u95 95)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1794 u97 97) u107 107),(R (R Z3225 u125 125) u128 128),(R u65 Z227 65)⟩,⟨(R Z721 u80 80),(R u34 Z2125 34),Z3823,(R Z721 u80 80)⟩,⟨(R u82 Z1120 82),Z2624,Z4004,(R u82 Z1120 82)⟩,⟨Z1433,(R (R (R Z2907 u88 88) u119 119) u128 128),Z1433,Z1433⟩⟩,⟨⟨Z332,(R u109 Z1887 109),Z3327,Z332⟩,⟨(R u82 Z906 82),Z2269,Z3880,(R u82 Z906 82)⟩,⟨Z1268,Z2679,Z4048,Z1268⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z2961 u125 125),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1948 98),Z3572,(R u65 Z446 65)⟩,⟨Z962,(R u48 Z2343 48),(R (R Z3922 u12 12) u23 23),Z962⟩,⟨(R u82 Z1325 82),(R (R Z2747 u119 119) u125 125),Z4110,(R u82 Z1325 82)⟩,⟨Z1539,Z3004,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1737 98),(R Z3120 u128 128),(R u65 Z126 65)⟩,⟨Z618,Z2043,Z3763,Z618⟩,⟨Z1065,(R u34 (R u18 Z2560 18) 34),(R Z3955 u14 14),Z1065⟩,⟨Z1403,Z2793,Z1403,Z1403⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1826 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u65 Z237 65)⟩,⟨(R u16 (R u15 Z729 15) 16),(R u98 Z2152 98),Z3835,(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z2641 u119 119),Z4010,(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z1439,Z2932,Z1439,Z1439⟩⟩,⟨⟨Z345,(R u109 Z1898 109),Z3337,Z345⟩,⟨(R u82 Z912 82),(R u109 Z2304 109),Z3884,(R u82 Z912 82)⟩,⟨Z1277,Z2690,Z4061,Z1277⟩,⟨Z1507,Z2966,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1984 u47 47) u55 55),Z3582,(R u65 Z452 65)⟩,⟨(R u18 Z974 18),(R u109 Z2364 109),(R Z3928 u12 12),(R u18 Z974 18)⟩,⟨Z1337,(R (R Z2752 u119 119) u125 125),Z4145,Z1337⟩,⟨Z1545,(R u127 Z3049 127),Z1545,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1653 u80 80) u88 88) u95 95),(R Z3068 u107 107),(R u65 Z24 65)⟩,⟨Z512,(R Z2008 u119 119),Z3620,Z512⟩,⟨(R u82 Z1011 82),(R u48 (R u16 Z2450 16) 48),(R Z3937 u12 12),(R u82 Z1011 82)⟩,⟨Z1369,Z2767,Z4152,Z1369⟩⟩,⟨⟨Z172,Z1746,(R Z3198 u61 61),Z172⟩,⟨(R u109 Z653 109),(R Z2059 u112 112),Z3799,(R u109 Z653 109)⟩,⟨(R u18 Z1081 18),(R u98 (R u82 Z2587 82) 98),(R Z3960 u14 14),(R u18 Z1081 18)⟩,⟨Z1425,Z2804,Z1425,Z1425⟩⟩,⟨⟨Z287,(R u98 Z1839 98),(R u63 (R u48 Z3267 48) 63),Z287⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2163 98),Z3858,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,Z2652,(R Z4027 u23 23),Z1235⟩,⟨(R (R Z1469 u31 31) u61 61),Z2942,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R u34 Z1916 34),Z3488,(R (R Z404 u80 80) u88 88)⟩,⟨Z948,(R (R u109 Z2323 109) u125 125),(R Z3899 u8 8),Z948⟩,⟨Z1288,Z2699,(R Z4074 u32 32),Z1288⟩,⟨Z1530,Z2991,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z1657 u80 80) u88 88) u95 95) u128 128),(R (R Z3096 u44 44) u59 59),(R u65 Z29 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u48 Z2013 48),Z3670,(R (R Z564 u79 79) u107 107)⟩,⟨Z1043,Z2525,(R Z3942 u14 14),Z1043⟩,⟨(R Z1388 u95 95),Z2779,Z4157,(R Z1388 u95 95)⟩⟩,⟨⟨(R Z191 u66 66),(R u43 Z1764 43),Z3222,(R Z191 u66 66)⟩,⟨(R Z718 u80 80),(R u109 Z2097 109),Z3810,(R Z718 u80 80)⟩,⟨(R u82 Z1107 82),(R (R Z2616 u55 55) u59 59),(R Z3988 u32 32),(R u82 Z1107 82)⟩,⟨Z1429,(R Z2883 u55 55),Z1429,Z1429⟩⟩,⟨⟨(R u15 Z318 15),(R u109 Z1880 109),Z3317,(R u15 Z318 15)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3873,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1264,Z2671,Z4044,Z1264⟩,⟨Z1481,Z2958,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1937 98),Z3496,(R u65 Z437 65)⟩,⟨Z952,(R (R u109 Z2328 109) u125 125),(R Z3916 u8 8),Z952⟩,⟨(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),(R Z4078 u32 32),(R u82 Z1319 82)⟩,⟨Z1535,Z2998,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 (R u1 Z1669 1) 34),Z3117,(R u65 Z117 65)⟩,⟨(R Z614 u80 80),(R u48 Z2028 48),Z3722,(R Z614 u80 80)⟩,⟨Z1058,Z2541,(R (R Z3946 u14 14) u32 32),Z1058⟩,⟨(R Z1393 u95 95),Z2787,Z4164,(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1796 u97 97) u107 107),(R (R Z3226 u125 125) u128 128),(R u65 Z231 65)⟩,⟨Z722,(R u98 Z2145 98),Z3826,Z722⟩,⟨(R u82 Z1121 82),Z2629,Z4006,(R u82 Z1121 82)⟩,⟨Z1436,(R (R (R Z2909 u88 88) u119 119) u128 128),Z1436,Z1436⟩⟩,⟨⟨Z333,(R u109 Z1892 109),Z3328,Z333⟩,⟨(R u82 Z907 82),(R (R Z2270 u107 107) u112 112),Z3881,(R u82 Z907 82)⟩,⟨Z1271,Z2680,Z4049,Z1271⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z2963 u125 125),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1950 98),Z3575,(R u65 Z447 65)⟩,⟨Z964,(R u109 Z2361 109),(R Z3923 u12 12),Z964⟩,⟨(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),Z4112,(R u82 Z1329 82)⟩,⟨Z1540,Z3015,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1739 98),(R Z3122 u128 128),(R u65 Z127 65)⟩,⟨(R u15 Z632 15),Z2044,Z3787,(R u15 Z632 15)⟩,⟨Z1070,(R u34 (R u18 Z2561 18) 34),(R Z3956 u14 14),Z1070⟩,⟨(R (R Z1420 u12 12) u32 32),Z2794,(R (R Z1420 u12 12) u32 32),(R (R Z1420 u12 12) u32 32)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1827 98),(R u127 Z3258 127),(R u65 Z238 65)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z2154 98),Z3837,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R (R Z1178 u88 88) u119 119),(R Z2642 u119 119),Z4012,(R (R Z1178 u88 88) u119 119)⟩,⟨Z1440,(R (R Z2934 u59 59) u61 61),Z1440,Z1440⟩⟩,⟨⟨(R Z348 u79 79),(R Z1901 u97 97),Z3339,(R Z348 u79 79)⟩,⟨(R u82 Z914 82),(R u109 Z2307 109),Z3885,(R u82 Z914 82)⟩,⟨Z1280,Z2691,(R Z4067 u32 32),Z1280⟩,⟨Z1509,Z2972,Z1509,Z1509⟩⟩,⟨⟨Z455,Z1991,Z3585,Z455⟩,⟨(R u18 Z983 18),(R u109 Z2365 109),(R Z3933 u12 12),(R u18 Z983 18)⟩,⟨Z1341,Z2753,Z4146,Z1341⟩,⟨Z1546,(R u127 Z3051 127),Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1654 u88 88) u95 95) u128 128),Z3071,(R u65 Z25 65)⟩,⟨(R u43 (R u15 Z531 15) 43),(R Z2009 u119 119),Z3635,(R u43 (R u15 Z531 15) 43)⟩,⟨(R Z1021 u88 88),(R u48 (R (R Z2456 u44 44) u47 47) 48),(R Z3938 u12 12),(R Z1021 u88 88)⟩,⟨Z1370,Z2768,Z4154,Z1370⟩⟩,⟨⟨Z175,(R u43 Z1751 43),(R Z3199 u61 61),Z175⟩,⟨(R u109 Z654 109),Z2064,Z3800,(R u109 Z654 109)⟩,⟨(R u18 Z1087 18),Z2594,(R Z3982 u23 23),(R u18 Z1087 18)⟩,⟨Z1426,Z2805,Z1426,Z1426⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1840 98),(R u63 Z3269 63),(R Z298 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2166,Z3860,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1236,Z2664,(R Z4035 u32 32),Z1236⟩,⟨(R (R Z1470 u31 31) u61 61),Z2947,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R u34 Z1922 34),Z3489,(R (R Z405 u80 80) u88 88)⟩,⟨Z949,(R (R u109 Z2325 109) u125 125),(R (R Z3903 u8 8) u32 32),Z949⟩,⟨(R u18 Z1299 18),Z2700,(R Z4075 u32 32),(R u18 Z1299 18)⟩,⟨Z1532,Z2992,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1663 1) 34),Z3105,(R u65 Z31 65)⟩,⟨Z601,(R u48 Z2016 48),Z3684,Z601⟩,⟨Z1051,(R Z2537 u97 97),(R (R Z3943 u14 14) u23 23),Z1051⟩,⟨(R Z1389 u95 95),Z2781,Z4158,(R Z1389 u95 95)⟩⟩,⟨⟨(R u1 Z207 1),Z1778,Z3223,(R u1 Z207 1)⟩,⟨(R Z719 u80 80),(R u109 Z2109 109),Z3811,(R Z719 u80 80)⟩,⟨(R u82 Z1108 82),(R (R Z2619 u55 55) u59 59),Z3994,(R u82 Z1108 82)⟩,⟨Z1430,(R Z2884 u55 55),Z1430,Z1430⟩⟩,⟨⟨Z329,Z1881,Z3318,Z329⟩,⟨(R u82 Z902 82),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3874,(R u82 Z902 82)⟩,⟨Z1265,Z2673,Z4045,Z1265⟩,⟨Z1490,(R Z2959 u125 125),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1942 98),Z3500,(R u65 Z440 65)⟩,⟨Z960,Z2329,(R (R Z3918 u12 12) u14 14),Z960⟩,⟨(R u82 Z1322 82),(R (R Z2726 u55 55) u61 61),Z4088,(R u82 Z1322 82)⟩,⟨Z1536,Z3001,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u34 (R Z1729 u2 2) 34),(R Z3118 u128 128),(R u65 Z118 65)⟩,⟨(R Z616 u80 80),Z2040,Z3756,(R Z616 u80 80)⟩,⟨Z1063,(R u34 (R u18 Z2551 18) 34),(R Z3953 u14 14),Z1063⟩,⟨Z1394,Z2788,Z4165,Z1394⟩⟩,⟨⟨(R u65 Z232 65),(R u34 Z1800 34),(R (R Z3227 u125 125) u128 128),(R u65 Z232 65)⟩,⟨(R Z723 u80 80),(R u98 Z2148 98),Z3829,(R Z723 u80 80)⟩,⟨(R Z1126 u88 88),Z2630,Z4008,(R Z1126 u88 88)⟩,⟨Z1437,(R (R (R Z2910 u88 88) u119 119) u128 128),Z1437,Z1437⟩⟩,⟨⟨Z336,(R u109 Z1893 109),Z3333,Z336⟩,⟨(R u82 Z909 82),(R (R Z2271 u107 107) u112 112),Z3882,(R u82 Z909 82)⟩,⟨Z1273,Z2681,(R Z4050 u32 32),Z1273⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z2964 u125 125),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1979 u47 47) u55 55),Z3578,(R u65 Z449 65)⟩,⟨Z967,(R u109 Z2362 109),(R Z3924 u12 12),Z967⟩,⟨(R u82 Z1331 82),(R (R Z2750 u119 119) u125 125),Z4142,(R u82 Z1331 82)⟩,⟨Z1541,Z3017,Z1541,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1740 98),(R Z3123 u128 128),(R u65 Z128 65)⟩,⟨Z650,Z2047,Z3789,Z650⟩,⟨Z1071,(R u98 (R u82 Z2577 82) 98),(R Z3957 u14 14),Z1071⟩,⟨Z1421,Z2795,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3847,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),(R Z2643 u119 119),Z4014,(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨Z1441,(R (R Z2935 u59 59) u61 61),Z1441,Z1441⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z1905,Z3341,(R (R Z400 u80 80) u88 88)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z2313 109),Z3886,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1282,Z2693,(R Z4071 u32 32),Z1282⟩,⟨Z1527,Z2977,Z1527,Z1527⟩⟩,⟨⟨Z486,Z1999,Z3591,Z486⟩,⟨(R u18 Z985 18),Z2374,(R Z3934 u12 12),(R u18 Z985 18)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2755,Z4148,(R (R Z1364 u31 31) u59 59)⟩,⟨Z1547,(R u127 Z3055 127),Z1547,Z1547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z3092 u44 44) u59 59),(R u65 Z26 65)⟩,⟨Z541,(R Z2010 u119 119),Z3639,Z541⟩,⟨Z1023,Z2488,(R Z3939 u12 12),Z1023⟩,⟨Z1381,Z2776,Z4155,Z1381⟩⟩,⟨⟨Z184,(R u43 Z1754 43),(R Z3200 u61 61),Z184⟩,⟨(R u109 Z663 109),(R u43 Z2080 43),Z3803,(R u109 Z663 109)⟩,⟨(R u18 Z1089 18),Z2597,Z3984,(R u18 Z1089 18)⟩,⟨Z1427,(R Z2880 u55 55),Z1427,Z1427⟩⟩,⟨⟨Z300,Z1852,(R u63 (R u48 Z3270 48) 63),Z300⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3861,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1248,Z2665,Z4038,Z1248⟩,⟨(R (R Z1473 u31 31) u61 61),Z2948,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z406,(R u98 Z1932 98),Z3493,Z406⟩,⟨Z950,(R (R u109 Z2326 109) u125 125),(R Z3911 u8 8),Z950⟩,⟨(R u18 Z1303 18),(R (R Z2721 u55 55) u61 61),(R Z4076 u32 32),(R u18 Z1303 18)⟩,⟨Z1533,Z2994,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 (R u1 Z1666 1) 34),Z3111,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z612 u80 80),(R u48 Z2019 48),Z3686,(R Z612 u80 80)⟩,⟨Z1052,(R Z2538 u97 97),(R Z3944 u14 14),Z1052⟩,⟨(R Z1390 u95 95),Z2782,Z4162,(R Z1390 u95 95)⟩⟩,⟨⟨(R u65 Z226 65),Z1791,(R (R Z3224 u125 125) u128 128),(R u65 Z226 65)⟩,⟨(R Z720 u80 80),(R (R Z2114 u97 97) u107 107),Z3813,(R Z720 u80 80)⟩,⟨(R u82 Z1109 82),(R (R Z2620 u55 55) u59 59),Z4002,(R u82 Z1109 82)⟩,⟨Z1432,(R (R Z2906 u119 119) u128 128),Z1432,Z1432⟩⟩,⟨⟨Z330,(R u109 Z1886 109),Z3319,Z330⟩,⟨(R u82 Z903 82),Z2265,Z3875,(R u82 Z903 82)⟩,⟨Z1267,Z2678,Z4046,Z1267⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z2960 u125 125),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1943 98),Z3503,(R u65 Z443 65)⟩,⟨Z961,(R u48 Z2341 48),(R Z3921 u12 12),Z961⟩,⟨(R u82 Z1323 82),Z2745,Z4107,(R u82 Z1323 82)⟩,⟨Z1538,Z3003,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1735 98),(R Z3119 u128 128),(R u65 Z125 65)⟩,⟨(R Z617 u80 80),Z2041,Z3758,(R Z617 u80 80)⟩,⟨Z1064,(R u34 (R u18 Z2557 18) 34),(R Z3954 u14 14),Z1064⟩,⟨Z1398,Z2789,Z4167,Z1398⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1802 34),(R Z3229 u128 128),(R u65 Z233 65)⟩,⟨(R u16 (R u15 Z725 15) 16),(R u98 Z2151 98),Z3830,(R u16 (R u15 Z725 15) 16)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2640,Z4009,(R (R Z1176 u88 88) u95 95)⟩,⟨Z1438,Z2912,Z1438,Z1438⟩⟩,⟨⟨Z342,Z1894,Z3335,Z342⟩,⟨(R u82 Z910 82),(R u109 Z2303 109),Z3883,(R u82 Z910 82)⟩,⟨Z1274,Z2682,Z4058,Z1274⟩,⟨Z1500,Z2965,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1983 u47 47) u55 55),Z3579,(R u65 Z450 65)⟩,⟨(R u18 Z972 18),(R u109 Z2363 109),(R (R Z3925 u12 12) u32 32),(R u18 Z972 18)⟩,⟨(R u82 Z1332 82),(R Z2751 u125 125),Z4144,(R u82 Z1332 82)⟩,⟨Z1542,(R u127 Z3045 127),Z1542,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1742 98),Z3177,(R u65 Z129 65)⟩,⟨(R u109 Z651 109),Z2053,Z3791,(R u109 Z651 109)⟩,⟨Z1074,(R u98 (R u82 Z2583 82) 98),(R Z3958 u14 14),Z1074⟩,⟨Z1423,Z2799,Z1423,Z1423⟩⟩,⟨⟨Z244,(R u98 Z1836 98),(R u63 Z3265 63),Z244⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2158 98),Z3848,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),(R Z2646 u119 119),Z4016,(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨Z1446,(R (R Z2938 u59 59) u61 61),Z1446,Z1446⟩⟩,⟨⟨(R Z402 u88 88),(R u34 Z1910 34),Z3465,(R Z402 u88 88)⟩,⟨Z917,(R u109 Z2315 109),(R (R Z3895 u8 8) u12 12),Z917⟩,⟨Z1285,Z2696,(R Z4072 u32 32),Z1285⟩,⟨Z1528,Z2978,Z1528,Z1528⟩⟩,⟨⟨Z497,(R Z2005 u119 119),Z3596,Z497⟩,⟨(R u82 Z998 82),Z2375,(R Z3935 u12 12),(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2756,Z4149,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1551,(R u127 Z3057 127),Z1551,Z1551⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
