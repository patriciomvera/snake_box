import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2082629 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 16913399932) (lf 286731) (lf 286731)) (lf 63225878470707) (lf 14698504347) (lf 3473755)) (node (lf 6493974569610265067656) (lf 106115288719541) (lf 136905372803273) (lf 1179715)) (node (lf 6107144219) (lf 1026937276964864194) (lf 139104933028021) (lf 827427)) (node (lf 100617059360903) (lf 5973385299) (lf 3260709) (lf 128655746220096))) (node (node (lf 4764852231) (lf 8929043885775664726162) (lf 139103053717661) (lf 3539303)) (node (lf 10403111059) (lf 172627285327898) (lf 1062978719843958954) (lf 100065759117336)) (node (lf 981870491076804746) (lf 15638012041) (lf 136905573990584) (lf 102266258800686)) (node (lf 32438747488267) (lf 1761367) (lf 3211569) (lf 1966147))) (node (node (lf 1138699) (lf 1499191) (lf 8634112179769926238370) (lf 3424627)) (node (lf 5838675991) (lf 105565599989916) (lf 16175169712) (lf 10940022812)) (node (lf 106113677861009) (lf 15906480331) (lf 8658067521) (lf 12214362166)) (node (lf 7315234859) (lf 1777753) (lf 3506491) (lf 138552827412566))) (node (node (lf 112710479126669) (lf 101167352037526) (lf 1612345848116068390) (lf 3539325)) (node (lf 963870385950048390) (lf 680003) (lf 2007157) (lf 138548935098396)) (node (lf 827445) (lf 63227757748243) (lf 3383707) (lf 119859250413626)) (node (lf 96218677297294) (lf 1117012018962530504) (lf 3342663) (lf 16242221170)))) (node (node (node (lf 1204359) (lf 92487031301390908245950482) (lf 8389369947) (lf 3318163)) (node (lf 792721505079361672) (lf 136902151184567) (lf 1925227) (lf 1179749)) (node (lf 3959644171) (lf 6912794631) (lf 9298276040562678857908) (lf 15436374118)) (node (lf 819750800901554310) (lf 7852466261) (lf 3326247) (lf 138551351017536))) (node (node (lf 11208302727) (lf 7852171315) (lf 1135028616763703452) (lf 3342697)) (node (lf 14161436819) (lf 102816351084699) (lf 1639370194860933164) (lf 13087473688)) (node (lf 14832345243) (lf 6107521035) (lf 14020102025498824900700) (lf 117659421818926)) (node (lf 90067113590792198824411146) (lf 1540279456911474758) (lf 3359031) (lf 16643981379))) (node (node (lf 5033287691) (lf 11437233557518980268054) (lf 827491) (lf 3252619)) (node (lf 3691175943) (lf 138551351476380) (lf 64329148555347) (lf 105563585773596)) (node (lf 352291) (lf 1062970472097464460) (lf 3162371) (lf 12214640694)) (node (lf 26941189316623) (lf 66526426882073) (lf 3408193) (lf 128657491050586))) (node (node (lf 3154239499) (lf 66524279136309) (lf 127008828350631) (lf 3441023)) (node (lf 119307817394327) (lf 1728707) (lf 68727329415221) (lf 12215148598)) (node (lf 15302295714) (lf 102158438020455122562727954) (lf 3326235) (lf 128655343566906)) (node (lf 1369121227842879528) (lf 1117012018828214424) (lf 3490127) (lf 16913309820)))) (node (node (node (lf 1335435) (lf 133602945179827) (lf 6241820701) (lf 3490145)) (node (lf 1812127763) (lf 136901614280857) (lf 1630362445917470762) (lf 1966224)) (node (lf 50031738707979) (lf 963880284776317062) (lf 66528305946681) (lf 1966243)) (node (lf 7046766631) (lf 14832804051) (lf 3326251) (lf 14631329882))) (node (node (lf 13355835527) (lf 12148170901) (lf 761945) (lf 3539307)) (node (lf 99516339658901) (lf 16980123835) (lf 139104127639757) (lf 15369175064)) (node (lf 157231907782670) (lf 129207314784459) (lf 139104664527069) (lf 126455514972206)) (node (lf 129205167055019) (lf 14564384979) (lf 3506487) (lf 119861129461846))) (node (node (lf 10403045515) (lf 1396146124410372118) (lf 1876195) (lf 3449251)) (node (lf 100615582834835) (lf 1441222253865271344) (lf 1666395090623021106) (lf 119857237147676)) (node (lf 1400995) (lf 5033746447) (lf 3260675) (lf 16107618358)) (node (lf 1360112928808026126) (lf 12691900403601495457816) (lf 3547567) (lf 138553095848026))) (node (node (lf 385039) (lf 66524279136297) (lf 127008761233574) (lf 10201727000)) (node (lf 7969822190145161576596) (lf 1679555) (lf 112434676557187076642734132) (lf 12886237248)) (node (lf 56628540153895) (lf 120410819158163) (lf 3408159) (lf 138550948364346)) (node (lf 132504104607889) (lf 1558296054712647754) (lf 3359063) (lf 136354877866086)))) (node (node (node (lf 873787397950750854) (lf 133603213631667) (lf 121510733455517) (lf 3342691)) (node (lf 5570256915) (lf 1531963) (lf 130307900334251) (lf 85772107743256)) (node (lf 120407060603019) (lf 15638012103) (lf 13872528070709319761976) (lf 16644333688)) (node (lf 1400875) (lf 14564368533) (lf 3457327) (lf 15435874371))) (node (node (lf 84122371432583) (lf 16443187381) (lf 63229100089443) (lf 3285391)) (node (lf 1237015) (lf 12953493661) (lf 1135039063399366860) (lf 133051108442136)) (node (lf 157231907782670) (lf 981896882577490058) (lf 139104597410012) (lf 136351119769646)) (node (lf 1053937981793255562) (lf 14430134471) (lf 3359035) (lf 128657222615126))) (node (node (lf 13624369291) (lf 100617327796375) (lf 1892455) (lf 3375485)) (node (lf 118209782161559) (lf 106115221553312) (lf 134156727894226) (lf 128653330300956)) (node (lf 434217) (lf 63227757764691) (lf 3449251) (lf 105565599039546)) (node (lf 96768768688294) (lf 119311441666201) (lf 3260741) (lf 15705350250))) (node (node (lf 79724190736521) (lf 35737953443865) (lf 1621361843598295080) (lf 11678122030)) (node (lf 1269787) (lf 1876169) (lf 139104664576213) (lf 14362001443)) (node (lf 56628540137479) (lf 8043744303020015894674) (lf 3522847) (lf 119859653066816)) (node (lf 1466419) (lf 14832853203) (lf 3539287) (lf 136355146301546))))) (node (node (node (node (node (lf 286739) (lf 136355683172466) (lf 286739) (lf 286739)) (lf 63225610002451) (lf 990912328639266970) (lf 3490139)) (node (lf 792713258540826760) (lf 101717107974297) (lf 1117024664621465828) (lf 1597584)) (node (lf 50031738724379) (lf 1630279) (lf 136905641074869) (lf 1876003)) (node (lf 127005875364007) (lf 6241820755) (lf 3309861) (lf 16107700288))) (node (node (lf 2617434119) (lf 8929061900174174208146) (lf 139103053652125) (lf 3178857)) (node (lf 12013723795) (lf 1414162721943142426) (lf 129207784521898) (lf 102264782405656)) (node (lf 1286173) (lf 1044953874296258696) (lf 136904768684216) (lf 105564793733166)) (node (lf 58827831894059) (lf 48934106587159) (lf 3277107) (lf 1966275))) (node (node (lf 1006739467) (lf 31339772796967) (lf 8929260084949279064226) (lf 3178869)) (node (lf 47832447000599) (lf 138551351525556) (lf 16175136944) (lf 95667980976156)) (node (lf 105563922071696) (lf 15906611405) (lf 1056889) (lf 13087719478)) (node (lf 7315267629) (lf 5973401685) (lf 3522875) (lf 14630559834))) (node (node (lf 1171471) (lf 100617260679318) (lf 1612345298024710182) (lf 3359103)) (node (lf 1253401) (lf 811075) (lf 68727597867123) (lf 11677319203)) (node (lf 10773348927599370633250) (lf 63228026183699) (lf 3178773) (lf 12483076154)) (node (lf 1450033) (lf 977398781112287384) (lf 3162443) (lf 16643981413)))) (node (node (node (lf 1335431) (lf 92487031319405306755432466) (lf 6241869853) (lf 3375457)) (node (lf 1204243) (lf 136901614297241) (lf 59930565173291) (lf 1876112)) (node (lf 6107127819) (lf 12027736550504384708614) (lf 2039929) (lf 15704342563)) (node (lf 1035927981531652258) (lf 7852499029) (lf 3162411) (lf 14362001475))) (node (node (lf 13355786375) (lf 7852204085) (lf 1135028616763637916) (lf 3359083)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 1639378441399468076) (lf 117657945423896)) (node (lf 14832378013) (lf 7181262859) (lf 1711438235534524524) (lf 119858445107246)) (node (lf 90068884478223274941366282) (lf 1540279456911474710) (lf 3408183) (lf 16644595832))) (node (node (lf 2885902347) (lf 1396146674501828646) (lf 860261) (lf 3375481)) (node (lf 5838659591) (lf 1581121) (lf 64329148555315) (lf 10469531676)) (node (lf 417827) (lf 614471) (lf 3187075) (lf 15369420854)) (node (lf 1360113478899417126) (lf 8120901717) (lf 3440961) (lf 16107913306))) (node (node (lf 3154239495) (lf 35737953558569) (lf 127558852821190) (lf 3473791)) (node (lf 119307280490633) (lf 1859779) (lf 68727597867061) (lf 12482723875)) (node (lf 1368103) (lf 133605092925651) (lf 3375389) (lf 16107651130)) (node (lf 106114751783057) (lf 1794139) (lf 3162451) (lf 128658296356966)))) (node (node (node (lf 1597579) (lf 133603213615283) (lf 8389369885) (lf 3514795)) (node (lf 3422740499) (lf 136902151184537) (lf 1630362445917274154) (lf 16241524850)) (node (lf 85232590957988797898440714) (lf 1035937878814244998) (lf 13872528070710125199448) (lf 16241279011)) (node (lf 3825606697) (lf 16443416787) (lf 3359023) (lf 1876035))) (node (node (lf 11208417415) (lf 16443154611) (lf 1056857) (lf 3178861)) (node (lf 117108525703317) (lf 12550840477) (lf 139104396091597) (lf 126454038577176)) (node (lf 19193348118) (lf 120410282221707) (lf 16980549869) (lf 128654538260526)) (node (lf 129204361715851) (lf 119311441748167) (lf 3522871) (lf 14362124374))) (node (node (lf 11476787339) (lf 101717107957927) (lf 1908965) (lf 3539321)) (node (lf 118207768879251) (lf 12953526449) (lf 134706483716307) (lf 10469810204)) (node (lf 1466531) (lf 183623408467982) (lf 3293443) (lf 133053121708086)) (node (lf 97318524510375) (lf 136903762043093) (lf 3178821) (lf 15435874405))) (node (node (lf 96216999387275) (lf 66524279136281) (lf 1908841) (lf 10470162460)) (node (lf 7969822186296669536392) (lf 1745091) (lf 139104933028083) (lf 1597475)) (node (lf 30239724199943) (lf 133605361377491) (lf 3440927) (lf 12885450816)) (node (lf 105564995960976) (lf 1558296054712647706) (lf 3424599) (lf 138553901154406)))) (node (node (node (lf 1105927) (lf 133602945163411) (lf 139103053766861) (lf 3424615)) (node (lf 5570453523) (lf 32439015923739) (lf 129758144512202) (lf 10200834072)) (node (lf 120409073885339) (lf 13490512009) (lf 136905641238745) (lf 16912449571)) (node (lf 32438747504683) (lf 16443482325) (lf 3506479) (lf 15436636262))) (node (node (lf 110511187435657) (lf 1482901) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 1677910035) (lf 16980123829) (lf 132507057856689) (lf 136349643374616)) (node (lf 88521223381137) (lf 1053954476615417994) (lf 3129472) (lf 138550143057966)) (node (lf 1053944578863022218) (lf 14430134423) (lf 3391803) (lf 16107880534))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 57731273482279) (lf 3391869)) (node (lf 118209782145171) (lf 1597507) (lf 134156727894194) (lf 16107405340)) (node (lf 827433) (lf 63228026200147) (lf 3482023) (lf 12482797626)) (node (lf 792729753094504590) (lf 136903762043033) (lf 3293509) (lf 1966181))) (node (node (lf 88520417992841) (lf 66524816023593) (lf 136905372803303) (lf 12214992950)) (node (lf 1946378259) (lf 1745101) (lf 139104664576181) (lf 14362632278)) (node (lf 88858040197222780681601030) (lf 8929188018558074372242) (lf 3178789) (lf 12885729344)) (node (lf 32439284441139) (lf 121510733439179) (lf 3211609) (lf 138554169589866))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138554706460786) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878437907) (lf 1810525) (lf 3539291)) (node (lf 792721505079378060) (lf 136901614297269) (lf 1080992019110461640) (lf 14362476630)) (node (lf 3959644179) (lf 6912925767) (lf 9150688575524852891828) (lf 1335397)) (node (lf 127005338427527) (lf 7852433491) (lf 3326245) (lf 133053792796736))) (node (node (lf 4764917767) (lf 1482805) (lf 1135028616763703500) (lf 3211625)) (node (lf 14161207443) (lf 12550824107) (lf 1941613) (lf 105563317338136)) (node (lf 1279072873654468628) (lf 1663051) (lf 2072701) (lf 11677491246)) (node (lf 58827026554891) (lf 48934106488855) (lf 3309875) (lf 16241279043))) (node (node (lf 1812062219) (lf 31339772796951) (lf 8929278099347788546210) (lf 3309941)) (node (lf 3691175955) (lf 138551351525532) (lf 132506990739632) (lf 100066027552796)) (node (lf 1335331) (lf 14832738445) (lf 8658034753) (lf 117659958689846)) (node (lf 7315234829) (lf 8120901719) (lf 3350935) (lf 15369715802))) (node (node (lf 3154239499) (lf 1515577) (lf 128108608643239) (lf 3383707)) (node (lf 48932092846103) (lf 1630403) (lf 66528306159701) (lf 11678277678)) (node (lf 1482915) (lf 102157552558725185994768402) (lf 3211543) (lf 15369453626)) (node (lf 35737416622125) (lf 1117012018962530456) (lf 3342667) (lf 16644874360)))) (node (node (node (lf 1597575) (lf 102816619602099) (lf 68725718605853) (lf 3408225)) (node (lf 1543675923) (lf 106115288703129) (lf 58830516477995) (lf 15436218470)) (node (lf 6107389979) (lf 127008023060679) (lf 66528306077785) (lf 15704809578)) (node (lf 1035923583015338118) (lf 7852433429) (lf 3244331) (lf 14362894422))) (node (node (lf 10134610055) (lf 12416622771) (lf 1794263) (lf 3391851)) (node (lf 10182981059645284720658) (lf 12953542837) (lf 139104396091627) (lf 119856968712216)) (node (lf 8117288054694580748428) (lf 58829979607051) (lf 1711438235534524508) (lf 11677769774)) (node (lf 90068884532266470469812234) (lf 1540279456911376406) (lf 3424567) (lf 16912449603))) (node (node (lf 5033385995) (lf 1396146674501828630) (lf 893029) (lf 3408249)) (node (lf 5838921751) (lf 175930450911288) (lf 1666395641519816786) (lf 13087506460)) (node (lf 811043) (lf 614415) (lf 3195139) (lf 126456051843126)) (node (lf 1360113478899417102) (lf 5973385241) (lf 3506497) (lf 133055537627226))) (node (node (lf 122887) (lf 35737953558553) (lf 127558852821158) (lf 3506559)) (node (lf 6789122479188201341064) (lf 178127595274306) (lf 112434528969722038816768052) (lf 12483584058)) (node (lf 30239724216359) (lf 118211795902611) (lf 3490077) (lf 133053390143546)) (node (lf 132504104607919) (lf 51133398278171) (lf 3277139) (lf 16108011622)))) (node (node (node (lf 1335443) (lf 133602810945683) (lf 12839492372788973043740) (lf 3539297)) (node (lf 5570224147) (lf 864792845495992472) (lf 1630361895557480490) (lf 16644178040)) (node (lf 120407060603027) (lf 1035945575395639430) (lf 13872528070710125199416) (lf 16241680498)) (node (lf 7046832169) (lf 14832836821) (lf 3408175) (lf 1597541))) (node (node (lf 13356032135) (lf 1515701) (lf 193522637176920) (lf 3244397)) (node (lf 117110136316053) (lf 16980074677) (lf 1135039063399416036) (lf 128653061865496)) (node (lf 19193348110) (lf 129206375243915) (lf 16980549853) (lf 16107552814)) (node (lf 129205167022219) (lf 119311441748119) (lf 3211577) (lf 15369683030))) (node (node (lf 13624270987) (lf 101717107957911) (lf 1941733) (lf 3187075)) (node (lf 100615582834823) (lf 12953460897) (lf 134706483585203) (lf 15369207836)) (node (lf 1859747) (lf 1728595) (lf 3326211) (lf 136351656640566)) (node (lf 97318524510351) (lf 119311441764505) (lf 3195205) (lf 15436914790))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 66527500754985) (lf 1179683)) (node (lf 7969822190145161576584) (lf 1679561) (lf 136905641320661) (lf 1335363)) (node (lf 56628540203047) (lf 133605092909203) (lf 3473695) (lf 13087801408)) (node (lf 131953275027600) (lf 1558296054712582170) (lf 3473751) (lf 16108044394)))) (node (node (node (lf 1543626759) (lf 133603213598867) (lf 121510733389981) (lf 3457383)) (node (lf 12013707411) (lf 172627285393450) (lf 129758144512170) (lf 10939990040)) (node (lf 120409073868947) (lf 15638143177) (lf 136905574121688) (lf 16912769148)) (node (lf 58827026571307) (lf 16443416725) (lf 3522863) (lf 15704342595))) (node (node (lf 109960827576454) (lf 2007221) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 1677910023) (lf 16980123805) (lf 16175169768) (lf 138548666662936)) (node (lf 106113677893785) (lf 1053962173196812426) (lf 8658067577) (lf 102266795671606)) (node (lf 8633913991695749628042) (lf 14430036119) (lf 3440955) (lf 133055269191766))) (node (node (lf 7453250302387237781643) (lf 101167352135846) (lf 1612345848116297798) (lf 3416479)) (node (lf 118209782145159) (lf 581699) (lf 134156727763122) (lf 133051376877596)) (node (lf 434221) (lf 63228026216531) (lf 3514795) (lf 13087752250)) (node (lf 96768768688270) (lf 136903762026649) (lf 3342661) (lf 1966309))) (node (node (lf 97316510998665) (lf 66524816023577) (lf 132506789404873) (lf 12483428410)) (node (lf 1946378251) (lf 1876173) (lf 134706483601589) (lf 14630469667)) (node (lf 88859811084653856798556166) (lf 8929206032956583854226) (lf 3195173) (lf 15369502784)) (node (lf 63225610018867) (lf 14698569931) (lf 3359067) (lf 16242311282))))) (node (node (node (node (node (lf 1138823) (lf 138555109113976) (lf 1138823) (lf 1138823)) (lf 92484965266054652776169490) (lf 6241869909) (lf 3244381)) (node (lf 792721505079378056) (lf 106115288719513) (lf 1117020816129425608) (lf 14630912090)) (node (lf 6107127827) (lf 5839052807) (lf 9298262528114529304756) (lf 15435874339)) (node (lf 127005875298439) (lf 5704933397) (lf 3309863) (lf 136352327729216))) (node (node (lf 9597689991) (lf 3825639475) (lf 995415378645057692) (lf 3309929)) (node (lf 12013756563) (lf 12550758555) (lf 68726792478765) (lf 10201096216)) (node (lf 1279072873654468620) (lf 7181393995) (lf 68727329366109) (lf 13087653934)) (node (lf 58827831861259) (lf 47834326425623) (lf 3326259) (lf 16241942642))) (node (node (lf 2885804043) (lf 31339772698647) (lf 1876069) (lf 3342709)) (node (lf 5838659603) (lf 138550948823196) (lf 1990771) (lf 102265050841116)) (node (lf 319523) (lf 15906480269) (lf 1056833) (lf 119858981978166)) (node (lf 1433647) (lf 5973401625) (lf 3375425) (lf 126458467762266))) (node (node (lf 122891) (lf 35737953558581) (lf 128108608413863) (lf 3408255)) (node (lf 101715631349911) (lf 1663171) (lf 68727329415253) (lf 12214255651)) (node (lf 1876149) (lf 102158438002440724053245970) (lf 3244315) (lf 126456320278586)) (node (lf 35737416622121) (lf 1117012018962432152) (lf 3457359) (lf 16912449637)))) (node (node (node (lf 1204363) (lf 100617462112403) (lf 8389369941) (lf 3440993)) (node (lf 5570207763) (lf 136902151184565) (lf 1630362445917470794) (lf 15704653930)) (node (lf 50031738707987) (lf 1035945575462789314) (lf 66528306077753) (lf 1966115)) (node (lf 1035927981061849222) (lf 14564368595) (lf 3309867) (lf 14630469699))) (node (node (lf 11208351879) (lf 1482931) (lf 1786070) (lf 3457387)) (node (lf 86321931657363) (lf 12953542813) (lf 132507057873101) (lf 10201374744)) (node (lf 1812127759) (lf 12175328519691862294538) (lf 1711438235534458972) (lf 15369355310)) (node (lf 102816082649227) (lf 1540278906820018198) (lf 3473719) (lf 16913031292))) (node (node (lf 11476770955) (lf 1396146674501730326) (lf 958565) (lf 3424633)) (node (lf 84023517546404981246148614) (lf 175930450911280) (lf 1666395641519816754) (lf 117658213859356)) (node (lf 1368227) (lf 581647) (lf 3227907) (lf 128655075131446)) (node (lf 1360113478899384334) (lf 8120901657) (lf 3522881) (lf 136354072559706))) (node (node (lf 3154239495) (lf 66524816023607) (lf 127558852591782) (lf 3539327)) (node (lf 7969714099905612644488) (lf 1646787) (lf 112434676543674628493180980) (lf 12885426211)) (node (lf 56628003282983) (lf 133605361361107) (lf 3359007) (lf 136351925076026)) (node (lf 132503030849681) (lf 50033349713947) (lf 3342675) (lf 133056342933606)))) (node (node (node (lf 1597587) (lf 102816619585683) (lf 139103053766869) (lf 3309923)) (node (lf 3422773267) (lf 1116998273120764056) (lf 130307900334283) (lf 16912613500)) (node (lf 102814874558603) (lf 14564270279) (lf 13872528070710125068344) (lf 16643981347)) (node (lf 7046897705) (lf 16443449557) (lf 3440943) (lf 1876163))) (node (node (lf 7305658333200028598407) (lf 12416622741) (lf 1859683) (lf 3309933)) (node (lf 954862087519248530) (lf 16980074653) (lf 1135037413930598604) (lf 16107372568)) (node (lf 19193315342) (lf 129207314768011) (lf 16980484317) (lf 133052584837166)) (node (lf 837765199679471754) (lf 14564384919) (lf 3326265) (lf 126458199326806))) (node (node (lf 11476885643) (lf 101717107859607) (lf 2007269) (lf 3219847)) (node (lf 118207768879239) (lf 106115288670369) (lf 133605898215603) (lf 126454307012636)) (node (lf 368681) (lf 50033618231379) (lf 3350935) (lf 138550679928886)) (node (lf 96218744414351) (lf 136903762043081) (lf 3227973) (lf 15704342629))) (node (node (lf 79174434898054) (lf 66524816023605) (lf 1621353597059760168) (lf 1335440)) (node (lf 7969822190145161560200) (lf 1745097) (lf 136905641320629) (lf 1597603)) (node (lf 56628003266567) (lf 133605361344659) (lf 3490079) (lf 117660629778496)) (node (lf 131954281685136) (lf 1558295504352788506) (lf 3490135) (lf 133056611369066)))) (node (node (node (lf 2617368583) (lf 6863008549520194945170) (lf 139103053766813) (lf 3506535)) (node (lf 14161191059) (lf 172627285393434) (lf 129758144315562) (lf 95667712540696)) (node (lf 120409073868939) (lf 14564270217) (lf 136905574121656) (lf 100067235512366)) (node (lf 58827831877675) (lf 9003002018649834406036) (lf 3178801) (lf 15705071722))) (node (node (lf 109961364447366) (lf 16443154581) (lf 133606435250403) (lf 3391859)) (node (lf 3691192343) (lf 16980025501) (lf 132506990739632) (lf 10469269532)) (node (lf 106113677893777) (lf 14832738507) (lf 1056893) (lf 105565330604086)) (node (lf 3288703019) (lf 972895731106496662) (lf 3473723) (lf 136353804124246))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 1612345848116297766) (lf 3441021)) (node (lf 963853893275631750) (lf 614467) (lf 133605831098546) (lf 136349911810076)) (node (lf 827437) (lf 50033618214931) (lf 3547567) (lf 117660227125306)) (node (lf 96768768655502) (lf 136903761928345) (lf 3211591) (lf 16241279077))) (node (node (lf 97317584773257) (lf 94300641405253634983526424) (lf 136904835915977) (lf 12886081600)) (node (lf 3959660571) (lf 1876181) (lf 139104933028053) (lf 14631067738)) (node (lf 88859811120682653817520134) (lf 1744981) (lf 3227941) (lf 126456722931776)) (node (lf 32439284424723) (lf 14698569883) (lf 3391835) (lf 16644964472))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c2b7c6650add 0x202e33285c69013 0x173a406c10d0265 0x15742e645cf8abe) (w 0x193a407c57705a2 0x204e2e588118ca2 0xc0240ac43f08d5 0x19942c9481787b2)) (q (w 0x206e328860e9033 0x15bc305481d8c9e 0x1584331853a903f 0x208e332864a9043) (w 0x182c412c6650cc5 0x19942dc48278a76 0x176c30485828b73 0x1872414c2ed02c6))) (q (q (w 0x20b6231882b8ab6 0x14ec412c8250c95 0x164e4058592905f 0x15e2411c8230b51) (w 0x6c40f045798abe 0x3540c082609063 0x1f2c20586da9067 0x20de336853a906b)) (q (w 0xea241cc5770aba 0x5ac131483b8606 0x43409a483d88c6 0x21060d181cc907f) (w 0x210e0a9821d0031 0x1422422c26f0495 0xa401f48478472 0x212e05f81369093)))) (q (q (q (w 0x12f2426c22d043d 0xf6c291484f895a 0x214e27984dc90a3 0x4da42ac4ad0935) (w 0x1dc242bc2cf1012 0x5a242cc789055e 0xadc3ac485b851a 0x183242cc859057a)) (q (w 0x147242ec65b0cba 0x1bec00c485f8902 0x158432c48618f1a 0x184630986108ac3) (w 0x18ec2f348638b9a 0x17a2433c66b10cb 0x15642d645e98c26 0x196c32e85c88b5b))) (q (q (w 0x45408c801890d3 0x21b633285fc90d7 0x15742e0486f8c16 0x21ce32e85ba90e3) (w 0x21c430148758ae2 0x21de2a3875890e3 0x1bfe3c886ff0031 0x21e638e87af0031)) (q (w 0x1bc63ba86f10031 0x1bb63ae86ed0031 0x205a43dc6690a75 0x60c0ec481787aa) (w 0x21fe2ad859890fb 0x93a2d4c6650b51 0x204c28b48819046 0x220e2d485c69027))))) (q (q (q (q (w 0x7e414f4885849e 0x115422b8538910f 0x222e32885f29113 0x223e1d6888d8ae6) (w 0x15ca2f8c6650be1 0x1ba400c48918b5a 0x18ec33548938e86 0x225e29d8599112b)) (q (w 0x157c2ce4899839e 0x1d1413787be8b3b 0x60c131489b8eee 0x227e20d8300913b) (w 0x22863a283c50ea9 0x15da451c65d0cb5 0xf6c290455d8aba 0x16d432b857c914b))) (q (q (w 0xa2c12f45b582c6 0x1fa438e885a914f 0x1ba442d48a98562 0x1bec0b446e98e96) (w 0x174c17646fb8f6a 0x1fa438e816890b7 0x58c2ab85848e3b 0x161627985208aaf)) (q (w 0x148422b84f702d1 0x115c26d48ab829e 0x22be43182ce915b 0x12f2458c1b103b1) (w 0x6c424f48b38966 0x22de43985aa916b 0x127245cc4f309b5 0x19742ff48bb887e)))) (q (q (q (w 0x150429e8786917b 0x1fcc23d8800917f 0x230e43285749183 0x23163dd847b0f6d) (w 0x1e1a463c4b30981 0x1d52464c5470a86 0x15d409b48cb8a86 0x4da2adc5990ab6)) (q (w 0x60c2374599911e 0x233e0c181e0919b 0x14ec167880b0cc5 0xb9417584708cc7) (w 0x203e407813691a3 0x16d63f185b504fd 0x4b205bc231016d 0x150c3f848d3883a))) (q (q (w 0x114422b84d891ab 0x23660d781dc91af 0x63246dc55b039d 0x184c336418d829e) (w 0x4da2bbc5770cdb 0x150c3ff48dd9072 0x114c22b851e91bf 0x34410b825e91c3)) (q (w 0x239618e84c291c7 0x239e39483c50e71 0x1464474c4730985 0x23b60d182a091d7) (w 0x202320c6510c81 0x1302027c04f00a6 0x129425f4081894a 0xb34405862a91df)))))) (q (q (q (q (q (w 0x14b443482cc8c57 0x15862b0863c9017 0x197a31ec235058d 0x1566327852d0ab2) (w 0x12da327c4c10ff9 0x228c326465f88aa 0x23c62e382cc8c9b 0x15ec479c6550a91)) (q (w 0x69447ac163000a 0x139428b48f7833a 0x18fe32e863e89cb 0x12f247cc1a303a1) (w 0xc7c01e48fb894a 0x7342c982ce863f 0x152c2a480048b27 0x152e0f684c28a93))) (q (q (w 0x94247ec4e10a55 0x22de100829d116e 0x208e12788230a31 0x16ec2cac65d0b29) (w 0x9b413786ba8b77 0x62e0a7818a91ff 0x24063b781a30e71 0x240e38f826f0e45)) (q (w 0x170a482c17503a1 0x1294297455f8abe 0x241e271852c8b87 0x110a484c17508c5) (w 0x14a2221c15508a2 0x164251490b8826 0x129424e405980ae 0x243e2958199121b)))) (q (q (q (w 0x1272488c4a50a55 0x12b429c4913895a 0x1dd413787aa922b 0x246610084d0922f) (w 0x18ba44fc417113d 0x8f429c491b8c76 0x247e100829e923b 0x18b2490c1a30925)) (q (w 0x24962d589238cba 0x12f2493c55f0539 0x1654316492988fa 0x18b60ba824a8b2b) (w 0x174c2f5c6550bd5 0x24b6239845c9257 0x1e1a2f1c6550bc5 0x194430d492f84e6))) (q (q (w 0x220644085148c37 0x1e1a498c3950601 0x24ce27084e30a3a 0x141a49ac4870979) (w 0x24de28e85230472 0x147249cc3c90a2d 0x246c249493b890a 0x24fe0c68262927b)) (q (w 0x1a76354869d0031 0x174a4a0c23505b1 0x174e176800511e6 0x23ce0fd81ff11e9) (w 0x250e28e8457126d 0x14e24a2c2190555 0x40c3674947872e 0x114422049498f62))))) (q (q (q (q (w 0x14fc2a387888883 0x22be45784349297 0x10a621482fb0855 0x86412f823502d1) (w 0x25361cd84d88857 0x240c126888305a1 0x253e38f87230e72 0x254606d80dd0031)) (q (w 0x9ec1c681c51051 0x49c296852f04ee 0x15ac32c82cd024a 0x207c21a41c58b8e) (w 0x254e06081328ad7 0x97a4aac21909bd 0x19742b84957841e 0x256e43a813492b3))) (q (q (w 0x209629d88250a2d 0x209c21a495d89c6 0x258645e866692bf 0x10244b1c53b07e2) (w 0xca42e949658a7e 0x151408081c48653 0x259e21f84d8838b 0xb324b4c8750541)) (q (w 0x204c166496b8a82 0xd0c25b48138a8a 0x125414d84d0896f 0x25be23d84c292db) (w 0x23a24acc9590bfd 0x9f4168851903c6 0xc9c08083f492e3 0x25d625b84bc92e7)))) (q (q (q (w 0x1806317863b0c01 0x18be193849507e2 0x223a4bbc0ff0265 0x25e64a980c1078e) (w 0x2240428027007d 0x25ee20483f4807f 0x10d24bec2650a2d 0x4d2437c3f310de)) (q (w 0x1c42bbc53b0aee 0x2606258849a92ff 0x5a24c1c21909b5 0xde426c84df0466) (w 0x261621f831105ee 0x5a24c3c4fd02d1 0x261c26d89898422 0x11f439a498b8602))) (q (q (w 0x11ac23881891316 0x10fc393872f0dca 0x1c8c48182cc9317 0x1c84361842b055e) (w 0x17f44bd810d0202 0x196432e86650b92 0x150c20485290cb6 0x13d427c87390e76)) (q (w 0xef426c830109c2 0x262c4c283b9061a 0xcdc19a84a50e56 0x1b94251849d064a) (w 0x3c21f87270e5e 0x6d427e821e8bfb 0x10fc2fe84d909be 0x1a7a2fec00f0dca))))))) (q (q (q (q (q (q (w 0x2e405f83bf07aa 0x253c0fc84dc8ccb 0x5a40f181f109fa 0x1cbc37287350986) (w 0x1cbc33c84870a16 0x17f418986650a16 0x13f6217871f0e4e 0x9324a7c8390265)) (q (w 0x12b439d48919122 0x262e0f88722930b 0x2636290822d02d1 0x11cc28f82650499) (w 0x184c2d8861f08ba 0x1c7c4c7c3ad0bee 0x30c34f499183f2 0x1ca4182899107ba))) (q (q (w 0x10dc4c683c107a6 0x1b9427a84d909ba 0x2646398871f0e5e 0x14f44c2c9850e69) (w 0x17cc40d84349327 0xc1447380cd075a 0x10b42018729080a 0x264439c899309fa)) (q (w 0x13f638f85fd0e62 0x137240dc53f1309 0x264627a83d3131a 0x263a4cac665129d) (w 0xf041ee869f0186 0x13d426e81f9131a 0x1c7c398872f0dca 0x223e4478132931f)))) (q (q (q (w 0x239c07c8997819a 0x1ca4182898f0e52 0x10dc07c871f132a 0xc4c27e80570946) (w 0x26562fe87310e4e 0x26443948305131d 0x10dc4ca89930e72 0x1cc427e80570946)) (q (w 0x13f639786e50bfa 0x1b0c2fec05f00b9 0x4d4205867900c6 0x43441c849912be) (w 0x10ac1cb872109b2 0x1cac39786e5077e 0x6d44a2442b885a 0xefc1e0842a931f))) (q (q (w 0x1c8408681330172 0x10b4395898f1072 0x10ae27e87270626 0x10fc4c7c98709b1) (w 0x266639786e5132b 0x174a2eec5dd05d9 0xf5434f80bd0176 0x1b8c39280b9077e)) (q (w 0x3e44a7837f0e5a 0x10439383130856 0x10244c2442b9332 0x100c217498592be) (w 0x13d426e898d072a 0x266e215872f0dca 0x257a4cec3eb085d 0x1cac201899f880a))))) (q (q (q (q (w 0x266c473899d1343 0x25e434f499b8856 0x13d426e898d07ba 0xc1407c872f0dca) (w 0x5ea4d1c9990e62 0x187c231845d0322 0xda41d485f70c26 0x18242e285870bde)) (q (w 0x31c00285530aaa 0x223c37187250196 0x3e4020842f07d6 0x131c4738729060a) (w 0x128c21b824106fe 0x268c4cc873100ae 0x13f421587291336 0x199c29d442b9036))) (q (q (w 0x223e32d865d09fb 0x1cec4c989998a56 0x138427a84f90e72 0x1294215849709b2) (w 0x266e03188dc8857 0x19b629d866d0bed 0x269618289a3875a 0xf041ee869f0186)) (q (w 0x1ca421f898d0e62 0x13d44c884d909ba 0xaaa4d3c6e50e5e 0x3e442184df0932) (w 0x20e440681330e42 0x10b4189872b0cca 0x2032332c7270856 0x26144d049a99072)))) (q (q (q (w 0x183421a49a191ce 0x257a4d5c65b0cba 0x21ac36189ad8826 0x1b94473899d0e56) (w 0x137427c873b0e4e 0x6433289a1014e 0x269c37287270856 0x128c42181b6814f)) (q (w 0xc4c1df466589be 0x17dc1d6484392a2 0x20dc34f86130792 0x86c05580b901a2) (w 0x2ae37287270032 0xc1405580a1127d 0xe7439c88430e52 0x86c26e839709ea))) (q (q (w 0x1cc440d80a70e3e 0x10ac00c8665087e 0x263a053c6e50e4e 0x1cbc37280a7092e) (w 0x2ae15b86c2814f 0x10ae204840b0e76 0x1cac20180f912f1 0x1a7c3948305133a)) (q (w 0x13744c683dd072a 0x1cbc37284f51322 0x2e407846658e62 0x223c29448438d3e) (w 0x1cec49fc40910d7 0x1caa4c6c4e109f2 0x2624131498f930a 0x263c1e083bf006a)))))) (q (q (q (q (q (w 0x1c9c39786e512a2 0x254621680a7000e 0x196e32d865d0ccd 0x1cbc372821302d1) (w 0x213405a80f29313 0x263426e8989043e 0x1a7c06b83bf0056 0x25444c283c1079e)) (q (w 0x1294372842d0e56 0x1a7a053c0a70012 0x1b944c340b581e2 0x1b940b449518e5e) (w 0x8444c3c72f130b 0x262638f895109ba 0x26244c6c0cd1345 0x29c394830511ce))) (q (q (w 0x29e39886650e72 0x29c24b895109b1 0x125e01a846c814f 0x1b944ca881b014d) (w 0x10dc25140a78e5e 0x14ec44a861c8ccb 0x36434f461d88ba 0x21a6434852e9037)) (q (w 0x14ba2fbc6130bed 0x19ba32dc53b0cb6 0x14ec15188958abe 0x18542e7896a92a3) (w 0x16ce2e885b29313 0x174629d824d0cde 0x14824c7c9710e45 0x8b429049918516)))) (q (q (q (w 0x267613282d8932b 0x29c18084af0e69 0x632053c72f0e4e 0x268612e825f0066) (w 0x1a7a4d3c66b0a75 0x33409949af8516 0x26ce33683a89363 0xca41a9812f07ed)) (q (w 0x179c1d780cb018e 0x194431d85ff0be6 0x199c334866b0cba 0x1b8c39283050a76) (w 0x1cac1bf83550e5a 0xc041b5872906de 0x1cbc3938735095e 0x5a22f3c731014e))) (q (q (w 0x1ce43918521051e 0xe4c2f389930a82 0x12bc39d8301071e 0x1cbc3728735095a) (w 0x97a2f3c0a70e4e 0x6dc25145f3814a 0x13dc10884da8bff 0x19464d7871e8c77)) (q (w 0x9322ebc5d705d9 0xd4188465d819a 0x1472333c46b08da 0xce42ff466988f6) (w 0xc440c484708bff 0x84410985ff000e 0xe4c26d843f02d2 0x12bc180836f06d6))))) (q (q (q (q (w 0x1c9c39786e50e6a 0x29e2f3843f014e 0x127a2f3c4f30a71 0xa8a2ffc199064a) (w 0xc0c1df466b821a 0x264e270852c8e3f 0x26be27b821109b9 0x1a7a4dac43708b9)) (q (w 0x4341fa49b78182 0x176e2ed82ec9373 0x14224ddc43709b1 0x26f626c84df0466) (w 0x1174231819108f1 0x27061178168937f 0x257a4e1c4f309ba 0x1cec4e2c4090a7e))) (q (q (w 0x271e372872f1386 0x261c27b899509b9 0x1c824cac9c70782 0x2ae08681010156) (w 0x1cbc05389951269 0x11cc30e49958e6a 0x1ca4182853f097a 0x1b944e1873b085a)) (q (w 0xcc424d84370e5e 0x24ae49582ec8c3b 0x2654395861d1269 0x1c9c39783010e6a) (w 0x1c8a30ec731014e 0x11cc25e4995859e 0x180a4e3c45d1387 0x225429d46038c26)))) (q (q (q (w 0x27261e0895e912b 0x137439786e51381 0x187630e84f51383 0x29c39789350e69) (w 0x105c29c461d8c3a 0x26264c48434882f 0x127424d805b0671 0x273644a829e9397)) (q (w 0x1c8c481827d1035 0x240e29c873a9037 0xefa4e7c4050812 0x25841f949d18172) (w 0xa940db49618a76 0x1b9445d84df00b6 0x1874053843f0936 0x1b9623d84bc8c3b))) (q (q (w 0x972433c8670a75 0x14824e9c25f0066 0xbac22149d58512 0x27604e80b68887) (w 0x88a05bc1550881 0x53c0c4422382a6 0xde617483788313 0x141a220c4570a09)) (q (w 0x554222450588ae 0xc561728314888b 0xc42187c2e5061d 0x54c110431185ca) (w 0xdf6174837c8443 0x6ea0dbc151036d 0x5440dc41bb82a2 0xce617383388373)))))))) (q (q (q (q (q (q (q (w 0x63a1bdc2e906f5 0xb94189418f829e 0x87e0a9821e8627 0x1422283c457108d) (w 0x5440de450988ae 0xcee173833a837b 0x120a19ec2e70679 0x114c242448388a6)) (q (w 0x12e622a84b8908f 0x121a25ac4550969 0x54c426448788a6 0x6ae0a481aa909b) (w 0x13ba23bc44b08ed 0xb7418544ef889e 0xcbe16f832e8617 0x11e20d6c1490359))) (q (q (w 0x113c27844798896 0x13b622784ec89e3 0x822105c14b0415 0x52c10342098296) (w 0x5ee0a3817a840f 0x12a2255c44d0955 0xb841b444a9889a 0xd96170836486d3)) (q (w 0x6a21b3c2e106cd 0x51c0bf41a98292 0x5f60a3817c82ff 0x10f221dc14d0875) (w 0xa1c374443d829a 0x16d638b85b48dd3 0x23da4ebc15102d1 0xb7c19448f78292)))) (q (q (q (w 0x22be2a388ae8653 0x124ecc5410cc5 0x155400245538aa6 0x15362a680048aab) (w 0x122a7c54f0009 0x15ec0b140058aa2 0x15ee2be81628aa3 0x58a2bec57f02c5)) (q (w 0x160c0b1457f8b02 0x16062ea82ec82c7 0x14ea176c5d905d9 0x184c2b6453b8cde) (w 0x160e32a858a8adb 0x15ea2a6c6570a99 0x195c2c0457b8cae 0x153e324854e8b03))) (q (q (w 0x175a2bec6490af9 0x18e4002458b8c92 0x15fe31c857e800b 0x154a176c63905d9) (w 0x18242ed45538c12 0x15a62e285688bab 0x16422c4c5c50b11 0x17142d345918b8a)) (q (w 0x16de2e285b68b4f 0x622aac5c50aa9 0x59400c414f829e 0x5560aa801882cb) (w 0x620a2c1450031 0x54c00c415182a2 0x171637a801882a7 0x622ebc7050031))))) (q (q (q (q (w 0x1c5400c45d98e12 0x182638880188bb7 0x62309c6c10031 0x1c3400c46398e32) (w 0x6633b80188c93 0x5a2005c00b02d1 0x540b440118022 0x5a637b8168802b)) (q (w 0x10f221dc2e30875 0x112421d443d85c6 0x10f6224843c8877 0x111232ac2eb016d) (w 0xbac0aa444588a2 0x516379814482ab 0x175a2e2c2db0b89 0x1e5c0b445d78f2a))) (q (q (w 0x17663cd85d882d3 0x18222edc7a70bb5 0x1b3430946098f46 0x18e63d586388c27) (w 0x62324c79f0c91 0x4bc1a940198d06 0x222c43283f7075e 0x13f443d89a7117a)) (q (w 0x19be439829e8caf 0xa7a33bc4870985 0x2c0a946c18206 0xc9c1fb46cd8022) (w 0x22f427e46f5821a 0x1c1619389628def 0x136a384c3430981 0x20a2386c3790152)))) (q (q (q (w 0x223c296471188ea 0x1c660dc82aa8e2b 0x1bd23cbc8210b8d 0x1bd61aa84fd117a) (w 0x16924edc9590269 0xc141d445a58aa6 0x277e33683aa93bb 0x2532337c66f0ae1)) (q (w 0xe4c26f494d8722 0x197c25e49e189b6 0x32c063855493c7 0xc1c2e949e5826e) (w 0x27a637b897293cf 0x123a4f5c40d12e5 0x21a416749ed886e 0x27be20689e890d3))) (q (q (w 0xb424f8c0a506f1 0xd5441d49f38f2e 0x27d62aa85ee9077 0x7e44fbc35509b9) (w 0x27ee37b83f493f3 0x27f628f846504b9 0x21a24bac47b12e9 0x12f426184a503c6)) (q (w 0x12f439a486988f6 0x28061b1832893ff 0x14a2501c3f307ea 0x2fc4a74a05894a) (w 0x28262e782cc940f 0x2612505c79712d5 0xb324c2c72f051e 0x2042974a0d8f2e)))))) (q (q (q (q (q (w 0x206c13e80b4941f 0x53a05ac72304ca 0x156428b481b805e 0x28462ea86268ab3) (w 0x18da314c5550c51 0x11da254c4a90baa 0x25c231bc57b0c4a 0x15cc2b788110b8e)) (q (w 0x7d60fa82d89427 0x194250ac0f90265 0x138429046519362 0x40420683f2942f) (w 0x138427189029433 0x14e411e84409207 0x177e2ef830a8883 0xd2427d80110679))) (q (q (w 0x126a19ec0610a72 0xcf433c4a1b867e 0x1cbc202840b0d86 0xcf64af84b30e56) (w 0x1c8c0cf82771051 0x129439082bd0926 0x102c4e7842b0d86 0x20a637187250e5a)) (q (w 0x189405b845908ed 0xfc41aa858109b2 0xc041bf84f91052 0x248c2898197067a) (w 0x13f44128811117a 0x1c9c399832710f6 0x1cac392872d0e5e 0x6dc24e433d8e6e)))) (q (q (q (w 0x20a64e784d30856 0x24d24b1c32512c5 0x29c3978a1d887e 0xcd44148962943f) (w 0xd5450f89cb0936 0x1c9c19e80a70c3a 0xcd639b872b0e72 0xa7c1d4810f13cd)) (q (w 0x278426c81f906aa 0x123c18081a7086e 0x129425987210926 0x1c9c1c589cf0856) (w 0x1b8c392872d0e5e 0x12aa19ec32709c2 0x1254414c48f0382 0x162c21b863512c7))) (q (q (w 0xfc41aa835709b2 0x222c45e8923067a 0x14ec43d84fd0abe 0x1cec392872d064e) (w 0x286c4e5433d89c2 0x1ccc0538a1f122a 0x1ca419a84e1067a 0x1cdc39d872b0e4e)) (q (w 0x136425289ec866b 0xc0427c836b139e 0xcf639787271166 0xc0421b84f909b1) (w 0x12f425284b3091e 0x11cc19e83f106aa 0x204445e89230a26 0x1cbc393887b09fa))))) (q (q (q (q (w 0x13ec4c3433d864e 0x12cc50fc9cf13cf 0x18c413e8a089443 0x2cc24787230d3e) (w 0xe7c25282bd086e 0x13e41b589cf09b2 0x102c3618a210602 0x28263978727080a)) (q (w 0x261c15d88af0e45 0x288e25984c103c6 0x264512c92b06cd 0x1cda514c3f5144f) (w 0x279c48a433d867a 0xc0450e849b067e 0x1ccc053861d06d6 0x1ce43978727067a))) (q (q (w 0xc9c504433d8e6e 0x288c20289150e66 0xdac4e049e78e72 0xcf427089e70602) (w 0x1cbc3938735066a 0xcf639b873b0e56 0xfdc02580910aa9 0x17744e0c3270926)) (q (w 0x248c1d483ab060e 0x21ec27e888b117a 0x12b4180873306fe 0x1cbc39384a50966) (w 0x279e37187250e5a 0x99413e88430755 0x1c8c43d88251116 0x240c361839d057a)))) (q (q (q (w 0x101420589cf0882 0x1ce41ae89e7098e 0xea41a583f09087 0x21ec27e888b117a) (w 0x1ca41ae87351086 0x209415e80b49087 0x273c2208903073a 0x240e03685d2816b)) (q (w 0x11ac1818353008e 0xd8c264851308e6 0x10e439880ab07ee 0x1cb4252848f0926) (w 0x111419386e30e4a 0x132639384c70912 0x101439c84c70169 0x1cca05ac40b0d86))) (q (q (w 0x2d4264c4ad0992 0x204445e89230bd2 0x1ce443d84fd106e 0x2d64218735080e) (w 0x210e289819708ed 0x2d44af49e7904a 0x10e424740b58e76 0x12942568733064e)) (q (w 0x1cac05a833c9413 0xcf61668722816b 0x108621084230601 0x1ccc19380ab07e9) (w 0x7c44ca40ab895a 0x130433c8a1d83c6 0x28b61aa87049457 0x173c39a80ab1455))))))) (q (q (q (q (q (q (w 0x10c427e88bd0a76 0xc941f840ab8e56 0x2ac39d4a2f8936 0xe544a340ab816a) (w 0x248c4dd848e816b 0x2aa4a3c32709fa 0x248c26449bb9392 0x13f42f486031022)) (q (w 0x1102264c83710f6 0x1ce426384c9016a 0x18ac24744c98782 0x136434f843704fa) (w 0xcd43978727102e 0x13e41c782bd0e46 0x12cc3998301064e 0x1cbc39384a5014e))) (q (q (w 0x1cdc1e0872b0e72 0x132439b8a1f0e76 0x1014203840b0d86 0x1cac05587351376) (w 0x25b41fb40ab8e76 0x13262568a2a866b 0x1cd426489070e75 0x13f4451853b0b9e)) (q (w 0x280a264c7330e72 0x4044a78135003a 0x1cb433c813b0d86 0x11f4235462b8dc6) (w 0x258a4ddc30d12db 0x2ac4dd87310872 0x111427e89230e6a 0x258e39384c70912)))) (q (q (q (w 0x258a501c06d0aa9 0x13f445183eb120e 0x162c31a8739064e 0xf3c34f862b0992) (w 0x1c9439688e70796 0x1ce441b86030aba 0x18ae23988fa8993 0x10c4264c4c912bd)) (q (w 0x4fc4c7869e8c6b 0x26ec05586790276 0x12b450484450e62 0x1cec26383eb0e4e) (w 0xbdc22049638e72 0x19e409d80ab131f 0x25c44c54a098e76 0x1a7c33c898b8982))) (q (q (w 0x131c1f589631412 0x270439949638e72 0x1b8c39284a5095a 0x4ec4c5869e9383) (w 0x27044c780ab0cf2 0xeac1d483070bba 0x248c4b1872906ba 0x17dc30185cf1022)) (q (w 0x20dc29d887b09fa 0x131c1f587250e5a 0x1b0c20384050e72 0x1324204873b0816) (w 0x28a2055c6350e6a 0xc9c38284fd117a 0x26ea264c7250e5a 0x2641b34635887e))))) (q (q (q (q (w 0x11741a5896512f6 0x17542f68617087a 0x228c294850d05da 0x21ec27e861b117a) (w 0x1cec25287250e5a 0x29c31a8731095a 0xf141e584c90e66 0xc6425e43678e6e)) (q (w 0x14ec2e78a2a8993 0x239c39a83670a1b 0x1c8a055c7390156 0xd9e0f181f105a2) (w 0x1cea31ac1f10985 0xe1418085290966 0x1294397872706fe 0x2ae055895e92c7))) (q (q (w 0xd4a4c5c43f1379 0x263e18383ad003a 0x13ba4e0c43f0935 0x1362504c5190456) (w 0xafc4c34a1f86d6 0x1cec361c40b0d86 0x287a055c0ab0812 0x28242894a1f89f2)) (q (w 0x28a627d84da9413 0x1554195806706a5 0x12b439980cb0bba 0x28ae37187250e5a) (w 0x28c6392872d05d9 0x17b41b484e30a55 0x1294515873b1462 0x20dc2f484fd1146)))) (q (q (q (w 0xea41d680950706 0x28ae182887b1116 0x13844e1c9c30a25 0x270a519c7390a72) (w 0xda4519873b09c6 0x2545158a310bda 0x20441d483ad0706 0x1ce4182887b1116)) (q (w 0x239c39484050156 0x65c27788249387 0x1914504847702b2 0x20442c085d50c4a) (w 0x27b4235415990f6 0xea423e83030696 0x5641bf83830602 0x1c94396872f0e4e))) (q (q (w 0x248c43d888b0e62 0x132c248415989fa 0x9ec0f481bf053a 0xaec3908723059e) (w 0x144c28c8987056a 0x168450e84c308e6 0x19e4392872d0b02 0x11f4181846a8997)) (q (w 0xdfc1c183010752 0x56426384450996 0x149425684b30e66 0x173c398872f0e4e) (w 0x2044445853b0abe 0x129427e892310f6 0x262c41d881482b3 0xbd417b847d13c6)))))) (q (q (q (q (q (w 0xeb404a83688997 0x123c1a584ef8752 0x10ec26580a70e66 0x1294398872f0e6e) (w 0x138c421895c8997 0x189430b85eb0996 0x103c2c085d510b6 0x1c9439681590e76)) (q (w 0x239c39480ab0e72 0x21ec408888b1386 0x20520acc4fd1246 0x1cca265c0a708fa) (w 0xc0c1a584cb091e 0x185c2f5843b09de 0x1c9439685d510b6 0x132e39b84a50e62))) (q (q (w 0x13ba0acc1590a19 0xdbc30e450d9256 0x189639787270602 0x10562c586070829) (w 0x1cd22c5c35509b1 0x26c1b2415982b2 0x126a303c4cf099a 0x4239cc4af0662)) (q (w 0x7c416c483b8572 0x24ae216872a9087 0x4ca0acc1590156 0x5644af498b8172) (w 0x270e23e884e82b3 0x10d24d5c9ab0a59 0x228c483486390c6 0x10b447349ed89fa)))) (q (q (q (w 0x2ae0ac80ab0e56 0x11b20acc0670aa9 0xeb2473c4710632 0x141c4d04a09869e) (w 0x28ae2098434943b 0x272a518c0670ba5 0x28ce21f89c1067e 0x886155822f0441)) (q (w 0x213a51ac84f0e69 0xd541d44a37863a 0x28ee288852c9473 0x12f20e2c40d0389) (w 0x12e424d4a05940a 0xbd423e89e2947b 0x29062598440947f 0x23ba521c21904b9))) (q (q (w 0x106418048ef83c6 0x16340d54a45883a 0x12b43724a478afa 0x292e05587351493) (w 0x213e39a8481109d 0x1302293c527091d 0xd40c44a4d83e2 0x29462598538949f)) (q (w 0x293e2368a4f08d5 0x98c130822d0445 0x1cbc4ba873494a7 0xf042904a558156) (w 0xb344af826514af 0x9941b384c494b3 0x120428e85230a62 0x257c1e087350cf2))))) (q (q (q (q (w 0x14ec2e780ab080a 0xb44132851e86cf 0xd8406383ae94b7 0xd4c1ac8a3094bb) (w 0xc144c78a5d0752 0xf5c1e98300931f 0x11ac18b86669463 0xf7c1ee830094bf)) (q (w 0x7c42e7899494c3 0x25bc33c853b03c6 0xb624cac7350156 0x19c4814a638526) (w 0x29744c783530786 0x17941974903860a 0xd3409a804d13ca 0x1b8c392872d1206))) (q (q (w 0x1cac21687290912 0x20dc44588650aba 0x2654398887b134e 0x120449b45e58e6e) (w 0x8d44c3493785ee 0x26561498522931f 0x11ec49b842d0ccd 0x2ac39787270e6a)) (q (w 0x11ec2168a5e94cb 0x1c9c2228a650156 0x244425e4a658e6a 0x299e39d851d09c2) (w 0xc14534c42d0e51 0x2ac533847308ba 0x186c41086590872 0x1cdc532873110f6)))) (q (q (q (w 0x149c3034a678e66 0x149e4df83050696 0x175442d86270bd6 0x186c21c895f081e) (w 0x13f4491887b0c82 0x1cc439a8a670782 0x1c94396873b14ca 0x1cac39b80ab0a16)) (q (w 0x261a303c5e50e66 0x299e3348a658a02 0x240e2fb85e91205 0x100c07c89530ca1) (w 0x13341aa8903064a 0x11cc291851d09c2 0x1c94396830508ba 0x2ac534855d0dc6))) (q (q (w 0x21ec320861b106e 0x2ac53387310872 0x179439987370e6a 0x28c2328c72b0c0e) (w 0x22ce23d8a5f1166 0x299e28082850a3d 0x1cbc39388b30e69 0x154c2c348b38156)) (q (w 0xcac0c8802302f6 0x118c52e898d075a 0x1cb4182890308ba 0x17dc21c86e30e4a) (w 0x21ec30d8a6902f7 0xf044598731106e 0x1cac39b86070ca2 0x17943998727088a))))))))) (q (q (q (q (q (q (q (q (w 0x175431389be8c0f 0x1cb4182817b0786 0x186c53484390e4a 0x2954398883710f6) (w 0x1ccc39b80ab0a16 0x5ec1b3889e82f7 0x1cbc39385e50c0e 0xcc44c0417b8e56)) (q (w 0x21ec32084cc86cf 0x19a42708a04899b 0x1024447873b08f6 0x1796055817b0e76) (w 0x9841c98467077d 0xa2c06c85230a42 0x194614285208c0f 0x1412447c355077d))) (q (q (w 0x179439a48b3847a 0xbec2e189ca8bcb 0x208432c83eb0e4e 0x285c29645c382f6) (w 0x1c8c168890384ca 0x12bc26081e303e2 0x1cbc39385c30602 0x208432c85c70812)) (q (w 0x5ec05586790e6a 0x17942218735126e 0x170e39d80ab0e5e 0x299448a45e59496) (w 0x12b424d89cb067e 0x179422187350e4e 0x5ec1f580ab0b86 0x179602585d28b87)))) (q (q (q (w 0x10e422e84950612 0x25ec39a847b0e62 0xd8c301861b1246 0x20dc43d84fd06b6) (w 0x1b8c392872d0e0a 0x1ccc19387370156 0x24de239817b0812 0x27fa4c0c47b0e69)) (q (w 0x14742708529094a 0x102405588210cb2 0x170c39d893702f6 0x272e4c080aa926f) (w 0xcd40d383630aa9 0x101c21585dd0e42 0x125437187250e5a 0x163c08681a8866b))) (q (q (w 0xfd41b1804b0aa6 0xc240e083350e0a 0x10e422e8495091e 0x190449189cb0e62) (w 0x21ec27e86030c36 0x1cdc3718725106e 0x5ec2e18733064e 0x299428e41a988e6)) (q (w 0x6a60d480ab126e 0x27120e0c35b1401 0x5ec0d4842b8782 0x170c525873a8b87) (w 0x27fe51a873a926f 0x1cec0558a67130d 0x111452789cb0b86 0x24de4e58727126e))))) (q (q (q (q (w 0x28c425889cf0869 0x182c1e0872f0e4e 0x1cec28d817b1042 0x273e05581a90b86) (w 0x10d2500c35d13b9 0x10e422e8309066a 0x11cc4e78733064e 0x186c30188210c16)) (q (w 0x13f4491887b0c82 0x20dc2fb8a010e52 0x5ec1e089370e62 0x27fa4e7c1a90e6e) (w 0x6a22e1c9cf0b86 0xc2419a41a99392 0xcd24e7c439064e 0x273c1a98463003e))) (q (q (w 0x1ccc19384390352 0x186c32089230b86 0x21ec27e85e90c06 0x5ec49b8731106e) (w 0x19b4500417b8e6e 0x297c1d9861c8353 0x1c9c40a843f062e 0xcd627b8650862f)) (q (w 0x179a1d9c37709bd 0x1c9c23f80a71466 0x19b644f85e68b87 0x24de3978727014e) (w 0x4ca4e7ca210e69 0x10ac49549ff817e 0x117421b849a9403 0xc141d485f51056)))) (q (q (q (w 0xd5419889c10e62 0x1cac30e80a70c4a 0xc1451c84d8942f 0x11ec510c731016e) (w 0x285c41b85f70e6a 0x1c9c239831d0a36 0x5ec21583c10156 0x26da50bca010e52)) (q (w 0xeb41aa861d07be 0x13724dbc3c10752 0x296a51cc4f70426 0x18d4391898709ee) (w 0x173c261867903c6 0xc1439a89b70bf2 0x5ec05583170e62 0xc5e50b8a010e52))) (q (q (w 0x103c1a589630751 0x12f425284cb091e 0x1cc451f8a5f086e 0x1ca41e084c70e4e) (w 0x14324b1c7330e76 0x258c182895f081e 0x19642fb89230e6a 0xc5c410883709fa)) (q (w 0x10ac5008729142e 0x131c392872d0e76 0x179a18bc3c102f6 0x1c9c51884b1133e) (w 0xc5c05583c10e5e 0x20ac22e442b82f6 0xea426d85f5086e 0xe3c1bc83050152)))))) (q (q (q (q (q (w 0x170c30e873106aa 0x13cc1e08473063a 0xc5c0558a350e52 0xde61f5842b02f6) (w 0xde4395884f126d 0xde60bd83170156 0xc5c1e08a230e69 0x28c40bd8317139e)) (q (w 0x10ae055872f0e4e 0xd5439a88fb128d 0xc5c05584f30e0a 0x272c1bc873302f6) (w 0x1ca451083170d86 0x1c9c41b85f70856 0xc5c05584f30782 0x147a215c37902f6))) (q (q (w 0xc5c2798981131e 0x26ca2e1c0ab02f6 0x2dc18284d906aa 0x10b439485c30e62) (w 0x13cc1bc842b0e56 0x5ec39383c1062e 0x196450243178156 0x19a427088210812)) (q (w 0xc5c055873508f6 0x25ec1c08a2686f3 0x162e2c587048857 0x11722e1c733016e) (w 0xc9424d84370696 0x1874053835507e2 0x1c9c39a84810b86 0x180c20480ab02f6)))) (q (q (q (w 0x1cc443d861b106e 0x29e239873b06f2 0x18741aa84d3145d 0xc9c215870486f3) (w 0x1cd424083790e66 0x29c2708529094a 0x5ec26387250e5a 0x208432c84090156)) (q (w 0x1cec4e288370c06 0x10ae27b8986814f 0x1472269c17b0156 0x5ec053842b8856) (w 0x1752053c3170156 0x185c1aa83a90786 0x131c244843d09b2 0x7c2e945c3886e))) (q (q (w 0xd4c1ab835f008a 0x1024193870512f6 0xc1441b86030bd2 0x1cd4240837886af) (w 0x170c2708529094a 0x117423083570e66 0x17dc301861b060a 0x20dc43d87310cb2)) (q (w 0x1cb423989cb1042 0x2ac0bd86e30e4a 0x147405543578812 0x29c1ab84d3062e) (w 0xd5e49580a78e76 0x189418289b50e71 0x11cc23d84810e62 0x29c39580ab0e6a))))) (q (q (q (q (w 0x1ca443d861b02f6 0xa4c19e437986ae 0xd541d483c70d3e 0x2ac29084d904ca) (w 0x264c182817b062e 0x1cd423d8731016e 0x1cec055872706f2 0x17dc41086590b8e)) (q (w 0x10ac1ab8729106e 0x2de18b80ab02f6 0x1cc418284310a19 0x1c94396873508f6) (w 0x103c41b85f7098e 0x2dc21687290e76 0x5ec053872b0156 0xc1426584bc867b))) (q (q (w 0x10c417685ed09de 0x10b4394833d0e6a 0x2dc2fb8923081e 0x1c94396883709fa) (w 0x29c395873b098e 0xadc21340a782f6 0x12cc2f340b78bce 0xcf61b7889f0602)) (q (w 0x29c279898f0a41 0x29e055817b062e 0x2682055c70d09b1 0x138428f417b8432) (w 0xd5e07c8134862f 0x16821bcc5030a41 0x632215c1e90af6 0x13fc18044cb88f6)))) (q (q (q (w 0x148c1458a4e89a7 0x4d407e89e48a1b 0x168640e84348af7 0x109a2e1c2bb130d) (w 0x5c422f45e785ee 0x33409b417188ea 0x175432284ec8c3b 0x1a7e19f89308c4b)) (q (w 0x1362361c4f509b1 0x2d418046e386de 0xf8205ac4ad146e 0x87a1f0c2f505f6) (w 0x874155470d845e 0x85610a84dc843b 0x1432103c5a3040d 0xe3c1be450d88f6))) (q (q (w 0x1cb617d8a408e4f 0xea2397c35d0755 0x18ac247473186ba 0x138c409462b88ba) (w 0x1cd643882a08e67 0x147a40ec1f904b9 0x213e4c289870a02 0x14fc39185c30e75)) (q (w 0x276c4b945c38a8e 0x170c053473b8202 0x12f428d8538814f 0x154c32245c38966) (w 0x24ae1cb85048c8b 0x26aa498c23d0a3d 0x40c1f949378826 0xcc052814e928f))))))) (q (q (q (q (q (q (w 0x258e2098988814b 0x1d524c0c413115d 0x6c4155498584fa 0x263e1e789c49313) (w 0x7724d5c43f0945 0xf3c3aa49b38332 0x2b62b180ac936b 0x15522b1c2b30021)) (q (w 0xb324dbc1050212 0x8ac29649cb84ee 0x79c2a8422b859a 0x42c2a949cf83ca) (w 0x79c0b14a01820e 0x8bc1554a0583ca 0x540088892942f 0x7b40ec4a218e96))) (q (q (w 0x28860058a209447 0x289e1cb838f09b1 0x289a517c07503bd 0x6ec0f04a35887e) (w 0x16660608598947f 0xce24f8c38f13e1 0x2906251849d0682 0xf961f282f707cd)) (q (w 0x20da1f3c74b1441 0xae41f34a218a8e 0x224190803e9497 0x295618e8300807f) (w 0x28d621f8a3514be 0x296e10984f709b5 0x24d2532c2ad07cd 0x40c4764a698686)))) (q (q (q (w 0x29ae080813491db 0x1302536c09711ed 0x5ac0e74a6f83da 0x29ce30d845e94e3) (w 0x29c253ac201099d 0x5ac4114a778b3a 0x29e6235847108e6 0x54a442c88505a1)) (q (w 0x8cc10f4a7b8146 0x88253ec4df09b2 0x11ec2a54a7f835e 0x2a060c182608a97) (w 0x2a0e0a8814f03c1 0x11c2442c26d1109 0x16ec15041898312 0x2a160db84a28b77))) (q (q (w 0x23d2543c1750bb1 0x1f920b7c17702de 0x11cc22f4a8991c2 0x2a36100824a9517) (w 0x2a3e171844911e9 0xc6017803108e1 0x14aa40ec16b1039 0x11ec236464d8c9a)) (q (w 0x138c1e785589523 0x2a4e0fd829c8ab3 0x147254ac4670319 0x13cc4c1492d925a) (w 0x2a6624084bc952f 0x21340b38a550a3d 0xa9410f4a55843e 0x14e419f822f0942))))) (q (q (q (q (w 0xa942504a9b8962 0x128a1fdc53907f6 0x147c42683fd054a 0xc04518831d0156) (w 0x13640548a9b05d2 0x128651384f309b6 0x115410f83fb016d 0x2a6c51384a102ce)) (q (w 0x13cc26d84d90152 0x8b422986cc816f 0x2dc1fdc5210a3a 0x136c26c82e90152) (w 0xd0425140b789e6 0x156c0e844a1893a 0x225e44b81d08ab7 0x237254dc31d108d))) (q (q (w 0x5d444c4a9d80e2 0x2a7e06683aa9133 0x2a8611682fd0d99 0x2dc55083fd1479) (w 0x2a454d851f05d2 0x2aa05bc4db09b2 0x289c26c80b70762 0x1dac07f86da816f)) (q (w 0x115411786cc9537 0xec405583fd1382 0x136c26c80a905d2 0x1b3205bc0b7144e) (w 0x295424d8a5b08aa 0xec4055873907fa 0x2a41748a27016e 0x2a41fd84db09b2)))) (q (q (q (w 0x2de26d84d905d2 0x12721fdc5790269 0x14ea4e0c4a10972 0x2c2ed4927924e) (w 0x1bb2513c7e10022 0x29563b280110016 0x2c0a8814f03b1 0x206a550c1690022)) (q (w 0x1460ee81d900a2 0x2a8240dc01514a9 0x193428a4a55802a 0x4400a86f08c9b) (w 0x141a550c77d0016 0x145a283c4db13c2 0x239c18845178b42 0x1dfc18287768b43))) (q (q (w 0x102420586e091cf 0x1b7c1e786989547 0x1f3c1e786ac954b 0x2aa61168262954f) (w 0x12fa555c40b0d8d 0x6041314aad895a 0x2ac6147800a955f 0x2a8c36884130fa1)) (q (w 0x2ad621c874c9567 0x128a55bc1b11481 0x13844fb4ab98362 0xb401981de93ef) (w 0x98412e8abb94f6 0x148418e8484957b 0x12142914abf8a3e 0x2afc282839705ee)))))) (q (q (q (q (q (w 0x77c02981ba890b 0x245611e89149583 0x257a561c47b097d 0x8d428f4ac58a8e) (w 0xc9c1fa4ac78a02 0x2b2e0d184909593 0x2b36257847d0601 0x2b3e29f8543100d)) (q (w 0x269a568c28904b9 0x27ea416c439105a 0xa2429149fb8206 0x2b561e28a8895a7) (w 0x2b5e1e283c70d75 0x88a56cc3cf0d55 0x135611984d50152 0x2b5e56b8ad90f7d))) (q (q (w 0x14aa56cc23304b9 0xf1c35c45618ac2 0x2b7602981d895b7 0x98412e80a30445) (w 0x2b7656e81de95bf 0x2ac400880150c91 0xc02558c28f0fb2 0x2e407a4ae18a06)) (q (w 0x2b9641c8a6a95c7 0x1552573c0b101ed 0x2b9a574c5dd00ca 0x1112573ca610522) (w 0xba4052444585d6 0xed61da89f0814b 0x1a7a25bc455096d 0x13e420b469f85ce)))) (q (q (q (w 0x27c62a082ce882f 0x241a575c0150d99 0x3745574aed8a7a 0x272e29e89ca955f) (w 0x2b32547c14d151d 0x151c1664acd88aa 0x26f646b89bc95df 0x1892512c2e11449)) (q (w 0xba419e4625889e 0x2afe4708abe867b 0x2572573c16715cd 0xf4c303495d8a7a) (w 0x181e2a0880a87a7 0x24da115c5410455 0x51c0b7480b8a7e 0x1c46225871082df))) (q (q (w 0x25c249bc5451425 0x16c19c49718a8a 0x2baa19cc49b093a 0x3c53f4a1382d2) (w 0x213e0f6884e94ff 0x1562575c541124d 0x151c43445598a7a 0x206e3b2881a90d3)) (q (w 0x14264f0850909b5 0x294a390c97f0e41 0x7bc2614af18302 0x10fc24b831095e7) (w 0x10e422f4497902a 0xd4233818e95eb 0x114c52a8986806b 0x2b040ec4af78986))))) (q (q (q (q (w 0x2be618284609583 0x2bee031816b03bd 0x97a57ec6190879 0x115419c4aff845e) (w 0x1144581c2fd1603 0x2c1e1408986960b 0x88e11180090319 0x2c262298455097d)) (q (w 0x982585c3050fe5 0x60c55f4b0d805a 0x2c461088aa0961f 0x6da589cb0f04c1) (w 0x127458ac49b00b6 0x147c119825e962f 0x4400a8a829633 0x2c760b48b1b8016))) (q (q (w 0x2c00880150c71 0x16842384b1f8fca 0x1ef427187c08b43 0x2c8e19384949643) (w 0x2c960e382ad15ed 0x1bb2593c2ad14a9 0x36412f4b29802e 0x2cb610c85069657)) (q (w 0x1fa2300c6010929 0x2cbe3f287e109c6 0x18e443c84e3144d 0x2cbc0058011002a) (w 0x4400a8154965f 0x284a598c4510016 0x540a74b33841a 0x200427187fc966b)))) (q (q (q (w 0x1b7c20687ce966f 0x2cee27187549673 0xbac17382f11479 0xdce1b984d8947b) (w 0x2cf607e80fb0aa9 0xeba59fc0bd0aa9 0x7bc0ee4b418bee 0x2d1659982aa9687)) (q (w 0xaaa5a3c07503c1 0x2ccc12f4b498142 0x3ca5a6c0331697 0xbc5864b4f81aa) (w 0x8641068504961b 0x2d460c081e08a0b 0x9725a9c0db04bd 0x14f44f64b558306))) (q (q (w 0xfcc4fb852c93db 0x10d442e8aec93ef 0x244632c891090bb 0x208a028c11d00a1) (w 0x208e13983c90186 0x2cc25abc2010499 0x148c334846b0472 0xef623d83b7077a)) (q (w 0x2cc22b0c561099d 0x8042b04b59850a 0x10b418845618a82 0x20dc2f483528623) (w 0xa5614a852096b7 0x1ac400880150d39 0x1922358c6b10016 0x1f6400a80110016)))))))) (q (q (q (q (q (q (q (w 0x54005815096bb 0x2d7e12f823502d2 0xc025b0cb310a11 0x140427f8169118e) (w 0x2d8e107825c918f 0x20fc5b2c0ff0da1 0x16540e74b67826a 0x11ec5274595891e)) (q (w 0x133c239831696d3 0x5d4415864108be 0x17642df85bd0872 0x71c0d18b69053a) (w 0x261a18bc2010482 0x244c5ae83171446 0x289c0a882b11036 0x53c5988a131172))) (q (q (w 0x2a2400a80110016 0xc5e15d81690a16 0x53c18b825d07cd 0x4450980150016) (w 0xaec0b4850b1512 0x114c22a84bc862f 0x2dae279851e9447 0x2d925b6c4390f8d)) (q (w 0x24941254b65821a 0x804492c1751596 0x994158881b15ee 0x12ec14483e7094a) (w 0x176c23d85d90872 0x22e400880150016 0x2d7459884551426 0x2bde18b828f095a)))) (q (q (q (w 0x53c4c3884f03b1 0x5a4008800b02a2 0xc5c1478455002a 0x10e4492484f95ee) (w 0xac440d49258402 0x71c52785d9124a 0x22e42ed8af7109e 0x284c00a800b16ba)) (q (w 0x12b41f38b310022 0xa3c1328455094a 0x2842427c3170512 0x133c0ca8479070a) (w 0x68c0e5845f09a2 0x16bc415887f0872 0x80412585ab0c7e 0x244c55845ab82ea))) (q (q (w 0xac440d89258b56 0x17142ec88b9144e 0x142c0a981510bae 0x2cc414483e704ca) (w 0x284618b828f02d2 0x6dc45c8925144d 0x9942858299109a 0xa3c598828907ce)) (q (w 0x1d92492c1c7062e 0x1e4c3ea89250562 0xa3c508800b088e 0xb4c5564925862e) (w 0x22e451385ab1562 0x1f54158881b109a 0x4422384530f26 0xf9c132850b124a))))) (q (q (q (q (w 0xc5c1478b310512 0x109c1b987e0924b 0x2ab45ae85390b56 0x99428582bd05a6) (w 0xbf4598828907ce 0xf8c3ea8793088e 0xbe4229851d05fe 0x115c158881b0526)) (q (w 0xa3c4278925002a 0xa240e38b69062e 0xdce18b828f1662 0x7b4427cb0914a9) (w 0xc5c1478373130e 0xdce0c78adc862f 0x1aaa492cadd0dd9 0x257a4c3c0cd017e))) (q (q (w 0x2ac62a18a11879e 0x6ec0ee4af78d72 0x1b1a5b7c007005e 0x3043a24b718202) (w 0x1aca4c3c9870d42 0x625b9c175017e 0x2c2ec4b758022 0x1f563ea8011002a)) (q (w 0x289a5bbc1751519 0x7e44d04b79802a 0x1d540ba87f096f7 0x2dfe038835296fb) (w 0x3341274b81860a 0x2e1607f89fe9707 0x72a5c3c2131451 0x15e430e4b898332)))) (q (q (q (w 0x2e3613682cc9717 0x24604881ff04a1 0xa7414f804b0355 0x34c06b81508357) (w 0x252c28088c8971f 0x236e03888da9723 0x1c409b4b9383c6 0x28664ac8a18972b)) (q (w 0x4d25cbc8391361 0x8045754b9980e2 0x2e7603285529737 0x82427685a70c8d) (w 0x138452b42298452 0x1964323c52d086a 0x20dc41084130c22 0x115c229851c94af))) (q (q (w 0x1d3c0ba87ea973f 0x27ca5d0c1cf1082 0xbcc4de4ba384de 0x13725d2c2eb05d2) (w 0x1cd41fa4ba78432 0x20be41785149753 0x17525d5c5cf15dd 0x9f45774bad881e)) (q (w 0x2c365868860975f 0x128a5d8c40f0bb9 0x84437d4bb3866e 0x61c06a8260976b) (w 0x2ede2638ade830f 0x8c0d5815702f9 0x16a45ab8201151a 0x9a42ab41578b72)))))) (q (q (q (q (q (w 0x2c8453a417d84e2 0x3540784a758f7a 0x2eee0d981dc9773 0x124246cc07311b1) (w 0xc42d04bbd9236 0x2f0620986ce977f 0x257a5e1c1ef0d09 0x28ee41086591476)) (q (w 0x272c16685571762 0x208451d88f0978b 0x20842e38bc49477 0x2f1e44a82a0978b) (w 0xb3425f82431515 0x2bac2e3882b03c6 0x1edc41089a713b2 0x136c21b8499087e))) (q (q (w 0x1d143dd81990a82 0x1522121c7770f72 0x78c4ec44bf8212 0x2f2623d851e9517) (w 0x1ddc5e5c89b1419 0x2f34462851e979b 0x150426d865508b2 0x1d7c12187770912)) (q (w 0x1494161823d046a 0x2f3e25784c08487 0x1ddc3a28b9b0f79 0x90e0cc875f0486) (w 0x23725cdc5411419 0x3fc3674bd18172 0x1ddc2a08bcc97a7 0x246c0408490979b)))) (q (q (q (w 0x14ac04087ba97ab 0x20844ec865903c6 0x4344bd4bd78a82 0x127c19887b097b3) (w 0xf0453084af138a 0x1bea5edc78d0f6a 0x1aac5ed852109ee 0x1eec5cd826504da)) (q (w 0x13844cc4bdb8f72 0x1d145ed8bcc9333 0xbc0c74bcd8eee 0x2a32017c1d903ba) (w 0x163c0ab4bdb8b66 0x31402585530b0e 0x2d5c14e829f0046 0x8042d485b90496))) (q (q (w 0x12bc198849e82af 0x116c5ed86608b0f 0x2c84326852b0ac2 0x150429287bf1136) (w 0x116e3a287bd0eee 0x1aac53089990a41 0x116c5cd826504da 0x110c250849d094a)) (q (w 0x1d143c687b50f6e 0x23c222dc7770a82 0x150437c878b02ae 0x55e3a287bd0eee) (w 0x6fc2be858d0355 0x14ec575855f13b2 0x99c2a086f90f66 0x116c22c815704d6))))) (q (q (q (q (w 0x1ef410087b90eee 0x55e0e38bcd0e8a 0x195426d84e117ad 0x130a22dc4890eee) (w 0x226c3dd847b1786 0x55c3bb845b1736 0x139c2f6836488b7 0x43426784d10afe)) (q (w 0x273431f819f020a 0xd962a084fd15d6 0x23722b0cb9b0eed 0x2a3c0648251003e) (w 0x16cc0d3819f020a 0x14ec57589cd06ca 0x8042a086f90f66 0x1ef42b0826b04ce))) (q (q (w 0x1d14121815708b6 0x253a0abc75f0eee 0x1a120d3c9cd048a 0x22f44fb424383d6) (w 0x18c4d943659146 0x1bea22dc1350542 0x18c0ef45618572 0x4fc4a086fa8afb)) (q (w 0x3fc36782430d0a 0x116a2bfc1570ebe 0x90c2c6c839112a 0x1d7c0ab853f0afe) (w 0x15fe43a813882af 0xa3c290463f8542 0x10343d8464d89ee 0x21d64db85dc8cc3)))) (q (q (q (w 0x152244ac47d0985 0x99c21549998192 0x2bac50681bf04d6 0x1d1437c87b313b2) (w 0x7e43bb8541038e 0x174a215c75f02ae 0x10c1c6808d003a 0x49409a81330a5a)) (q (w 0x15b42ae8659024e 0x104c14f85c10b72 0x1b3a021c53f01fe 0x1be4021808d8ac2) (w 0x7e4215878b0f66 0x1bea093c75f02ae 0xc842614157857e 0x49c0ab87c0871b))) (q (q (w 0x14de29b84c08857 0x2e8a2b0c3cb0bb9 0xa418f49b38a8a 0x8d411d80f101da) (w 0x27de2a38662863f 0x27da4acc95912e5 0x2f363bb8ba383c6 0x1d7c36780ff0b19)) (q (w 0x10ac5e687770a8e 0x2f5e2b78134979b 0x251a5edc5471419 0xe142784bdd8816) (w 0x2f7e03181dc89e3 0x174a5f0ca610a45 0x26e25f1c0490702 0x19bc5c24be590e2))))))) (q (q (q (q (q (q (w 0x78c331466f81fe 0x2f9e10089cc970b 0x2f325f4c1e313e5 0x16343af42438486) (w 0x1d7c07f87bf0a86 0x90e121842b0d9e 0x90c215c3170f75 0x49e09387c1179a)) (q (w 0x152403580c9026d 0x273c2ae81050212 0x28343318a21034e 0x1eec46284c2834f) (w 0x69c1338a0c8487 0x1be43d9878b034f 0x1ddc2a087290e8a 0x129447e4bcd8f82))) (q (q (w 0x1d7a47ec8bb016e 0x29625e6c127179a 0x117a52cc53b0b9e 0x2444e64beb88f2) (w 0x24629d85b303fe 0x154430b843d02e1 0xc025f6c5490aa6 0x2fbe26088e50686)) (q (w 0xa7a47ec43f11f9 0x9c447a4bf1821a 0x136c11e850897e7 0x7e40ba87b7087e) (w 0x2fb25fac29d03a2 0x7ec14d81390192 0x3241348bf283f7 0x2440fd82510496)))) (q (q (q (w 0x16cc41b855d02ea 0x68443d861b0a76 0x6c4db41fb8336 0xc0c5d88189026a) (w 0xc9425283530a5e 0x1edc21f89ab1176 0x1c45fa819903f6 0x1d1437c87b30f16)) (q (w 0x17a42ae87bf0e52 0x14ec2af859d106e 0x1f0429f88210cb2 0x92a00dc489098e) (w 0x6a0fdc27102da 0x267200dc75f024e 0x4bc342824f027e 0x5d40e581d103c6))) (q (q (w 0x70c56542718f6e 0x152430c85510876 0x7440b9816d136e 0x9c422c80711082) (w 0x41407f81090d9e 0x1be43d9878b0542 0x1ee40d18a93098e 0x49c39487450036)) (q (w 0x157c2d9859d179a 0x14fc27e89230a76 0x94200dc75f0f82 0x22ee0e88271825e) (w 0x208432c890d0a55 0x8044938199086e 0x24340d187b8921b 0x2c8453a8201124e))))) (q (q (q (q (w 0x21ec320801b0f7a 0x49c39487450f7e 0x6e3e0853f0ebe 0x7440f181750485) (w 0x49c3948071039a 0x1d1429f853b0b3a 0x41425f490d8f82 0x15fe2bf82a2897f)) (q (w 0x2faa14dc29b0269 0x154c3118617087a 0x92c06481930a92 0x1e2c0e7829b04a2) (w 0x6840d1850b0df2 0x16cc2ce88370aba 0x24443d861b0a76 0x1edc038853f02ea))) (q (q (w 0x664263874511fa 0x208432c81a30f72 0x1d7c48687c10a7e 0x23214dc1270e52) (w 0x14ec2af891f01fe 0x6c14d87bd0a7e 0x2f343af87c10e8a 0x23606289988037)) (q (w 0x5c214dc1a3124d 0x7fc479855515fa 0x7fe2a381a682e3 0x7fa47ec4ad0981) (w 0x1ddc37c87b30f16 0x7e414d41ff8e8a 0x249e55687ba921b 0xf7c53084b10cd9)))) (q (q (q (w 0x1ca40ff875e9333 0x13c426841ff824e 0xaf45e944f1899e 0x249a53ac2a1133b) (w 0x73c23081e308e6 0x2ab2493c01d004a 0x843dd81cf03c6 0x10f422f846308e6)) (q (w 0x249c127817d0c32 0x29d40d0819b02e2 0x1be43d9878b0f72 0x68c53a402182ea) (w 0x9a449388f482e3 0x92c12881a10336 0x1ecc3c5829d03f6 0x820bec1750df2))) (q (q (w 0x5c43dc817d0402 0x21cc2ce85b30c36 0x13f429d887b0122 0xaec37d402182ea) (w 0x7e451486fa8123 0x21cc0b887b9087e 0x150c01087b709fa 0x844ce89cc8043)) (q (w 0x267448f40218a86 0x13f443980210f7a 0x49c39487450ebe 0x1efc2a181ff0036) (w 0x49e0f181ce8043 0x7fa0b8c141010d 0x86010801b0856 0x87a0bec06b1739)))))) (q (q (q (q (q (w 0x1c40e841fb8152 0x10ae1ca8bee83ff 0xd96204810d06c9 0x4cc09b806d136d) (w 0x4142d38208887b 0x6fc22d8aeb1762 0x2f142bc855f03c6 0x151c51d853b13b2)) (q (w 0x90437c87b30f16 0x1efc13b827b0ebe 0x2f12104c021098e 0x1e2c2a389d903ca) (w 0x1ca413d86f90f66 0x1f045ed87bf0412 0x70c2ab8bb08413 0x20844ec86590a56))) (q (q (w 0x1ecc3c5854713da 0x2c843de87bf0df2 0x2f6c13d82770412 0xd92104c7c10f7e) (w 0x26e21b2c10d110e 0x7bc260445b864e 0x1294443c6850b4f 0x1724451852f0f76)) (q (w 0x249e14286fa91eb 0x14ac37d82250c49 0x142c3c584c1094a 0x228c2638bc3081e) (w 0x23d63dd88f50b92 0x8243e08547059a 0x1bec1b789ae933b 0x130c25784810602)))) (q (q (q (w 0x27b63c687b50982 0x23d44f881e30042 0x29d610487c10a8e 0x22ac28d8bb509b5) (w 0x195401084c31582 0x994121845914ea 0x82447a89f103c6 0x146e4ce87c10a8e)) (q (w 0xf462c085fb07a1 0x146e217851b0f75 0x8a22c0ca8b0f81 0xfcc29683850136) (w 0x21cc45e88a3053e 0x1024086883f0ae2 0x8a64ec87c08137 0x1ec411481e313d9))) (q (q (w 0x146c39480710136 0x1f04104850b098e 0x1d7c01082410a8e 0x195431d86fa8137) (w 0x982114c24308b2 0x171c05c881914e2 0x8a228dc2cf10ae 0x160401082090136)) (q (w 0x228c507409b8f76 0x17ee10889a08453 0x2962455c5470f2d 0x264e2a388f59326) (w 0x9fc0fc815d0355 0x26dc05c80bd04be 0x17742c885b7087a 0x15e42af8993081e))))) (q (q (q (w 0x208429d858d0cb2 0xb344f882650326 0x1e2c24485811156 0x151c12086f90f66) (w 0x824285875f0f82 0x189a0aec0210e52 0x6ae21c8beb175a 0x2b7c56e8b631619)) (q (w 0x264c0d5816b03be 0x208443d86590c36 0x27c413281930486 0x1ee42c088ab059a) (w 0x151c3d9878b02ba 0x1ef4104850b0f82 0x57601087290136 0x151c0d5c2651419))) (q (q (w 0x97456e8aba84ff 0x1dda21ec1831502 0x13a448745818b02 0x17740fc8557053a) (w 0x1c409b80b904be 0x8437c87b30f16 0x103c3af88210cb2 0x15e42af81e51326)) (q (w 0x14ec4ec86590326 0x11642218821141a 0x151c2c0827f0486 0x26c3de82090f82) (w 0x4dc77702ba 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,15302295687),(8,15302295691),(10,15302295699),(12,80274013634694),(13,1135024766325276758),(16,117660227911766),(23,1035927981665935530),(24,127008760782983),(26,128106460790951),(31,8596975459854200217740),(33,37782621509041917975085085),(39,6494024117452704669832),(40,66195846802871445708161179),(44,129207784136843),(64,16174678125),(70,14351864157160289263626),(72,139102583791702),(77,9298217476722676678742),(78,116560246309013),(82,116009685147786),(83,1425454),(85,9003105606939157643476),(86,14315051732156224282642),(90,76473450479740094625972418),(91,9187577560622870315190),(147,1360184397399375886),(162,80273610948643),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,139102583496790),(172,15089733908562725429254),(174,9298122885730224578606),(177,14905419600110310195234),(178,873797843311214726),(180,1597620),(183,2089335797133173826439968242941962),(184,7121235930108675604616),(189,8966153550553824026798),(190,14942159963120948363279),(191,10847144912192706764806),(195,1040432681274515591),(196,8523413684433464967302),(197,126456052433063),(198,126455515504774),(199,126456052375686),(211,316942875637810700248267743266),(212,4722884453457749278807),(213,12416188481),(214,10994736881380184383498),(219,102266259726474),(220,128654538793098),(221,128655344099466),(222,1053944579064422538),(224,34760307072608531539836934),(226,8356662278288005361756121092866077),(250,8855306451275415290000),(253,950361788171845811),(255,166029410254886),(259,14757656497436332810258),(260,9298276023517429022785),(261,11289920815357093109778),(266,1099011913835520147),(270,1094477525197996179),(271,837769598330101906),(272,8929066404872709161106),(273,73148498426727470214791335),(276,15385670021749576540252),(277,14020966716625669070901),(289,1121513966771421270),(312,11437229051169768431631),(319,1515585),(330,75264635255001721230229656),(333,576519580135342127),(374,220458792943682),(389,1468229559387742214),(391,126458200129735),(392,120409946644614),(393,126457260597382),(394,126458200121478),(395,139104932995265),(399,6678473543791827665040),(404,30226503176130747173060614),(407,1486246157188947978),(410,1121529912375042229),(412,1062978719844090060),(413,128656552321162),(414,626472924476876542457144828104),(427,19194404878),(434,126042102344548467646095419),(435,1139539913509396685),(436,12470512453668838203410),(441,8486322025807343607942),(444,1121515068766748853),(445,1089988771796639890),(446,1089990970819895442),(454,132504641470601),(473,1094498968963268755),(474,119861331779735),(478,1121528813870309527),(488,36271464338121268625162264),(489,9187518998433074962585),(496,136354006221005),(498,136354006220952),(499,12215287862),(509,29058351118),(522,37480390175752495332605980),(523,1139544312226996437),(528,9335079443521531822237),(532,138553297944732),(533,8892357585753643434160),(541,194621209362531),(542,8523269561548874842287),(544,9335169527061367455956),(545,16242229475),(546,16242262243),(557,1558304301117038651),(571,197919140266024),(572,197920146923560),(577,136355549880550),(578,623997044361407791260415492276),(579,136355080093896),(587,8966176093294126874824),(592,129207784546474),(596,4021867644610402598956),(597,200119438647340),(602,138554573168874),(603,138554371817693),(604,138554573168844),(607,14351864159359312551942),(612,132506990485703),(613,9187564044322335940742),(614,576524531696156754),(617,76473745672681269380055234),(618,134704335896755),(626,113643749955256794804297784),(630,13724918087124272185396),(631,846853145309220565352855535686),(632,921139219441970303187357696050),(638,3408000),(642,9298262511619103187123),(643,9298276039463032791218),(644,9298276039463032750258),(646,75264524642109967362801817),(651,4722911482202406191160),(653,55617339787100409385312270),(659,2268364313928764102659209483786189091001734963285124137044),(667,139104395960496),(669,3539072),(676,14351864145614343323654),(677,1121528813870129327),(678,14499438098204019736582),(679,14647012050793696149510),(680,14315123789751604543522),(681,14942159955973048975366),(682,15089733908562725388294),(683,15089887040847405711394),(684,4612231017210392805401),(685,211692274780913678),(686,3514655),(687,3547451),(688,1837535175132258370),(689,125356876210315),(692,3350811),(693,157788509274200),(694,3514653),(695,3383583),(699,8590147598),(700,3547423),(701,123623216985055448724119566),(702,96768768655375),(703,2176941003770584809486),(705,3186987),(706,1139547611231617208),(707,1085496717511073962),(708,3350823),(709,73753441131996094210474075),(713,4722659243236857823246),(714,267427390867211961919565250574),(716,396364600662237198),(718,3547439),(720,1040455773099180166),(722,11326598117525976858630),(723,132506990272657),(724,3383607),(725,19940752678828459972228400124432670767),(726,3449143),(729,3547447),(730,614054529363309102598229131288),(732,3383611),(733,166579971375130),(737,9335174030110165246157),(738,80273610948675),(743,3547457),(744,576491542320398358),(745,30226244840626380884492294),(746,222657816199234),(747,80273610948709),(748,1035908187906162790),(749,1089951383434608754),(750,224307083640898),(751,1765467134794194950),(753,3187019),(754,247613397734451853399641178118),(755,995415378108162204),(756,3514703),(757,3187027),(760,3383639),(761,950360688727310483),(763,3514711),(765,8966153548904489459886),(766,61057026490673648194666635),(767,129758143275051),(768,1562807901146923050),(769,3514715),(771,563013731270271032),(772,131951194357894),(776,3514721),(777,702641815480746012),(781,3449191),(782,157236001693710),(786,4427745561524495204404),(788,13318846477486608433158),(789,896376796195283413657660768326),(790,11437445227251558137903),(791,3948044635120968810538),(794,132506721984657),(795,31738066351063605577056290),(796,1116972981198831736),(797,1121529913046130869),(798,138550948864156),(799,265735469504053262),(800,3449203),(802,13761568335255637671942),(803,114860940492715133997391964),(804,1053922586415644778),(806,1121529912375124149),(807,133056746094706),(808,1121530462130856117),(810,15705358563),(811,4722776358269995270214),(813,70377133670492),(814,1396163716999209010),(815,138554371817676),(816,8043744255183340355613),(817,8590467120),(818,129206173646947),(819,8560329705974331408578),(820,1121530463808970968),(821,1414180314733232170),(822,626472924476854024459007885506),(823,265742617940303897),(827,1117025214175707312),(846,684627416971264024),(847,1026942225639629000),(856,12080840728),(864,1414180314733232157),(865,1121529913046376658),(870,1026927379749429394),(881,1099011914909573333),(882,136905372827879),(884,106115288473654),(886,837749804301860922),(888,864771402066083904),(890,950329897300746299),(891,2842752),(893,14362771542),(895,981864992377716826),(898,576519582350270546),(900,132505983885488),(902,102266796662930),(904,299613227610234528381664591906),(906,70377133736028),(908,8633918497494601515146),(910,16912908412),(911,972895731106103367),(912,837765196792938522),(915,1089990971155439762),(918,9335169527061703000269),(919,12618090910408166268950),(920,12618090910408166268998),(921,4612231017210124443704),(922,190769227186202),(924,1085496717980950733),(925,481935743770664974),(971,2629760),(1002,15436513382),(1028,2629919),(1029,68727262085149),(1030,157236270161942),(1031,4722659247634971279374),(1032,3449209),(1033,544999332492353592),(1034,1094503917638443206),(1035,8412692696941886718105),(1036,3383599),(1037,12483723322),(1038,101167351095335),(1039,2892063),(1040,3383424),(1041,38690090808156164995727385),(1042,576527280542253112),(1043,2891904),(1044,110025605586145804856934443),(1045,3481959),(1046,4722884455657577693222),(1047,576527280542384184),(1048,1058448728514674830),(1049,828762948495417479),(1050,131956026343517),(1051,3506304),(1052,2351232),(1053,125357278863499),(1054,108205613165563492789141574),(1055,157236270161934),(1056,11142315338119512449038),(1057,1085473625417711761),(1058,11437526296992653131814),(1059,131957033582792),(1060,109962371203209),(1061,157233853964302),(1062,837771247731761298),(1063,132503232184495),(1064,1121523864993988761),(1065,1139547611231568050),(1066,1139543212648317130),(1067,576496489652731918),(1068,86319984803898),(1069,213311967363138),(1070,4722929499351238279256),(1071,1121530463808848073),(1072,963850593868234838),(1073,176480206946392),(1074,3481935),(1075,2744448),(1076,9187564043219535364161),(1077,576529479565672540),(1078,3383643),(1079,4722780864069048614938),(1080,2842939),(1081,3416379),(1082,30226244840640125853720582),(1083,105565599572026),(1084,1134987379708313724),(1085,3440768),(1086,1040432131049119914),(1087,3481903),(1088,316949224343213723158590046230),(1089,2629943),(1090,38688024552122086167093270),(1091,1085497266931097686),(1092,16980418780),(1093,3449175),(1094,2810143),(1095,972895730300797011),(1096,1292563883072307222),(1097,819735405792378934),(1098,132506654941360),(1099,576486593645559822),(1100,4722830383871055749134),(1101,9150548936445525671993),(1102,1040432131183337622),(1103,9335079443522806939842),(1104,1117010367546597430),(1105,3416445),(1106,1121530462063755417),(1107,1121496924475826326),(1108,869297544836096124),(1110,133606032556210),(1111,50583440990256),(1112,1058448728581857446),(1113,138554908754132),(1114,1062978718233223343),(1115,4243016879570600378390),(1116,1139547611231699122),(1117,767614100285683728870908674075),(1118,3416411),(1119,136352327803005),(1120,1135044010932404326),(1121,2744607),(1122,1121524414682021974),(1123,76473745672688417816248496),(1124,16644571265),(1125,136351656714294),(1126,1044962120432017583),(1127,1040432130981970062),(1128,15503745190),(1129,66196252509633430609363084),(1130,136354877939814),(1131,16309330130),(1132,842269899086766219),(1133,26391433494550),(1134,8590114830),(1135,16644964481),(1136,16711983288),(1137,842274297670213779),(1138,132505715417264),(1139,1035945574924869696),(1140,16174678121),(1141,113647919167122581708537912),(1142,11585037213481465929757),(1143,132506721296433),(1144,226507985788984),(1145,16616688732438838669006218255830958086),(1146,14020646962703608021057),(1147,2170465435547780508135207559380998),(1148,11142315338119445266446),(1149,16175136877),(1150,139104396075184),(1151,1116976274834137143),(1152,9150422825756194070571),(1153,114857140314786375599358009),(1154,11142297321521912561678),(1155,14020102025499160502364),(1156,13208332681418425950255),(1157,14020102025498824900637),(1158,806214709224628271),(1160,1855613347195494516),(1161,1139543212648317098),(1162,1139543212648267957),(1163,1116999922856960055),(1164,13651108582383788974135),(1165,3481963),(1166,139104060407989),(1167,1414193508872806426),(1168,13355929156954310008879),(1169,3416427),(1170,56221544654215406439940154),(1171,1121513967376064598),(1172,132506990731465),(1173,1135041812513890484),(1174,108208048433055081740124230),(1175,9150449786876590481433),(1176,136904768422069),(1177,70125667395848190443806784),(1178,9150670557827942875336),(1179,10589516532345838510105),(1180,113643749955257344492765209),(1181,75264635363109006095352008),(1182,1914089222441615402),(1183,576529479565672539),(1184,106115020226720),(1185,9298280542513307254996),(1186,1094477526070542490),(1187,12765561280206010277917),(1188,8043744272225300602907),(1189,16913006721),(1190,133605831188693),(1191,8590147606),(1192,576493191252230170),(1193,157236001456153),(1194,1094498968359362743),(1195,828762948898046099),(1196,1292591923102179357),(1197,21139505166),(1198,563016481593032760),(1199,8590688344),(1200,576511335945879578),(1201,4722929481205940682781),(1202,68725584314442),(1203,1099011915513651410),(1204,157783878352922),(1205,175930249584696),(1206,1085494518957547718),(1207,136905372786864),(1208,113650834045416353091297305),(1209,1558304301117038621),(1210,76171514199766513923948765),(1211,157234122432534),(1212,47833453641753),(1213,1558314196654440474),(1214,13872784779737511657560),(1215,8590319642),(1216,562998336295403549),(1217,1099011914909311159),(1218,9150404751430072582169),(1219,117659959230487),(1220,1058448728716075162),(1221,19194372122),(1222,576509136654090295),(1223,68727597654041),(1224,1121530462130856089),(1225,1711504755987808321),(1226,1121523865061171353),(1227,396364600662482970),(1228,5132066197314351274880046319812761),(1229,9597616150),(1231,14832107608),(1232,1035929081647349934),(1233,576509136654090262),(1234,576517383058546710),(1235,3473536),(1236,70374851567638),(1237,1094503917571096746),(1238,70377133506589),(1239,1121529911972389045),(1240,157236001693722),(1241,66524816007216),(1242,1116992769119141913),(1243,15089733922307694616582),(1244,1558296054712582203),(1245,1085494518957662409),(1246,9298276039463033012434),(1247,108816532174561988607492166),(1248,1135039063265132714),(1249,1139543212648358089),(1250,8389353560),(1251,13208954254035520340038),(1252,14563672156),(1253,1441220608355999797),(1254,70372704010266),(1255,117269494144196338226946082),(1256,972895731106496535),(1257,101167352135815),(1258,1121530462130938039),(1259,15302295723),(1260,8389140528),(1261,23286988814),(1262,1540287703315832914),(1263,576509136654188566),(1264,133605831123122),(1265,1135039612953886924),(1266,123623216985055448723996682),(1267,113652309276035493841911896),(1268,576519582350270493),(1269,1558314197728321565),(1271,576529478961553437),(1272,175930249584688),(1273,70373106712624),(1274,12507189738243388162054),(1275,532528),(1276,134156726722611),(1277,4722780864068108902429),(1278,75264635322574957228515506),(1279,157233853972505),(1280,14942272563556993163270),(1281,15089733908562725429258),(1282,122105197422654854925770786),(1283,70372435378201),(1284,1540279456910983183),(1285,70377133318200),(1286,8590467128),(1288,70376865103897),(1289,15302295731),(1290,19194404886),(1291,102816485294234),(1292,1292601818639646749),(1293,1062978719844114637),(1294,623996742240588306150480822446),(1295,1139544311555875029),(1296,3506241),(1297,1974501),(1298,4206308056053152636946),(1299,133052987752562),(1300,1139544311555596466),(1301,1585337445967921181),(1302,950329897300754523),(1303,792729752825897095),(1304,9187505488733838868674),(1305,73450951463264434129682626),(1306,601709892008019875145216262338),(1307,1139543212648243401),(1308,1121529911972421813),(1309,576529479901085761),(1310,138554573152451),(1311,8633913992245169733770),(1312,1058470171877130378),(1313,1094477526137757862),(1314,8412710713539151020189),(1315,2150183021712667094620374800023562),(1316,1139547611097555175),(1317,106115087179830),(1318,132506990420113),(1319,1044962122311057582),(1320,1139544862318362829),(1321,8929061901822569136274),(1322,125356406603951),(1323,1121497470875967517),(1324,1121530456224530497),(1325,1121529913046163637),(1326,1540294300318351379),(1327,8560329705974532849858),(1328,9187505488733100589209),(1329,1121502421899804825),(1330,106115422928950),(1331,1139547610493149365),(1332,74962293182703810289180872),(1333,157236269916174),(1334,17780452848007418070235588965379039238),(1335,132506990420143),(1337,1896072624640639014),(1339,1950150451093954574),(1340,4685796227187843842207020426387478),(1341,873796744135131270),(1342,8966135548799832473746),(1343,8929066404873044705419),(1344,1040432681274695830),(1345,7158124910807975280774),(1346,8670987639222433071242),(1347,69518621698681120282239015),(1348,15369437304),(1349,11879292993),(1350,11437499272096421175334),(1351,29922832695026112912244742),(1352,1121528813870399654),(1353,1414162722278776874),(1354,1049448126262599814),(1355,9335174031210079281335),(1356,136905372827849),(1357,131953878859803),(1358,8590319638),(1359,1540279456911474743),(1360,12886376512),(1361,138548934844507),(1362,1116978479696125980),(1363,1117012564556595289),(1364,833266548525547670),(1365,837755298839748666),(1366,1139543212648366256),(1367,968374537145409671),(1368,8120926233),(1369,138553096110173),(1370,8486321992267675230262),(1371,8670987648018593210506),(1372,1058470170803527855),(1374,58639691477384140665700490),(1375,1121530463741853880),(1376,1053944579198673062),(1377,1121528814205984944),(1378,6174736449),(1379,139104932921525),(1380,1558304301117038618),(1382,72846525446946367144100034),(1383,16913465473),(1384,1121502422369714342),(1385,1121523865061171383),(1386,125906430140503),(1387,136353804386393),(1388,1103483076057931942),(1389,1089954680358510679),(1390,96768768655499),(1391,8929061902373466046630),(1392,75264672202539662455619765),(1393,7969822190145161461783),(1394,70374851321870),(1395,616555801939071663091001532552),(1396,247613397734469867797546655750),(1398,1711436585998639196),(1399,21475369016),(1400,73146875099735434166681735),(1401,132506721837201),(1402,13208386729564038815782),(1403,1089954680828477532),(1404,1612345848116207654),(1405,96768767614991),(1407,101167352160406),(1408,1058471821681836236),(1409,129207986045146),(1410,15772459226),(1411,869296445190422574),(1412,16175112368),(1413,1135033558256771143),(1415,75264635363083714307678375),(1416,1094480274849685568),(1417,75264635363083714307678358),(1418,8707921672960638042283),(1419,1062978719843827886),(1420,9187523484988258820246),(1421,1026927379749396622),(1422,125356406595726),(1423,16644472952),(1424,9298249001915302977622),(1425,1630361895557619754),(1426,1085473625619169455),(1427,1026926830463353007),(1428,878304191180750906),(1429,968375087236792473),(1430,76171477315281164759933111),(1431,1135043461781028981),(1432,1859764),(1433,125356876423347),(1434,8412589094906520223878),(1435,1135040163111444597),(1436,9150566931049000927325),(1437,9150404784419448447030),(1438,15089733908563463725062),(1439,123615100178949695544115210),(1440,1932092074401251350),(1441,1085463728873414798),(1442,1026923531659985050),(1443,788223404419457159),(1444,842270998262898835),(1445,1026923531727200406),(1446,8412557571909225865351),(1447,65288783485251954930679943),(1448,824254950485901447),(1449,968375087236792467),(1450,1040432681274720431),(1451,11437499272096421175318),(1452,136904432885943),(1453,70373710807054),(1454,15704948842),(1455,8412539554211376054410),(1456,1135043461848137906),(1458,119857236893723),(1459,1288149350664855566),(1460,9187564043226314096814),(1461,1139547611231748280),(1462,8486484121854260568154),(1463,8633913992795529732231),(1464,837755298705260571),(1465,8486186851289478258711),(1466,1026919680886046854),(1467,93695994235173915207327791),(1468,133056209256562),(1469,1035929081647317043),(1470,9150620988537844391975),(1471,183623408468015),(1472,1504258906229653551),(1473,1396163716999208998),(1474,11879317569),(1475,1139544311555645621),(1476,1360181098931675174),(1477,238050106335246),(1478,1441222253865263129),(1479,7932973744041330139274),(1480,134703060787329),(1481,97309933486102),(1482,19193520150),(1483,70374583099418),(1484,19193520154),(1485,8389140536),(1487,16711983320),(1488,747786514375139103323181146126),(1489,1450049),(1490,138555110088899),(1491,1099011913835569335),(1492,3394610777814538207258),(1493,29058670648),(1494,1824026575273435202),(1495,175929981149209),(1496,1837537374155546690),(1497,1058470171944239243),(1499,6863017558368784269427),(1500,65288783485255803557019783),(1501,1058442681200525451),(1502,1914089222441812010),(1503,1040455773099180175),(1504,963856090553622614),(1506,2596457950850930848764559878324258),(1507,70372703944730),(1508,1121530463808970936),(1509,74961296887361749123776577),(1511,132506923409584),(1512,10134487054),(1513,963856087936098331),(1514,15680817926927519858730),(1515,27716173838),(1516,1558314196654440507),(1517,532536),(1518,1558295504352665629),(1519,96768768688143),(1520,75264192587193745604542617),(1521,2028461338780137905954537292816390),(1522,1418684466264096827),(1523,576523978181894170),(1524,97315369525304),(1528,172629432950834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082629,get4 s2082629 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082629 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c22c8b7b0535 0x151c13f89d903c6 0x71c01082090f82 0x26c0ae875f0f72) (w 0x19644c9409b8eee 0x8262a3815d9042 0x90e55f82330909 0x1efc3558ad712e1)) (q (w 0x151c410864b0b8e 0x13a614186fa890b 0x221a242c021090a 0x2d5432a4581895a) (w 0x2af22c6c2111452 0x163437d459195ba 0x4d401284be8b1b 0x11d40318551026e))) (q (q (w 0x67c416845f03ba 0x2b04248816b0332 0x15e411284c1094a 0x186c27e89230a76) (w 0x1edc37d843910f6 0x16343de8b85087a 0x1e2c24285810f72 0x1d7c3c686f90f66)) (q (w 0x1eec3df80210a8e 0x820cfc09b0eee 0xf044574485924e 0x140448a8521080a) (w 0x121447e81e30df6 0x117c0b58ac08b03 0x1ef421c887b0c36 0x1954533863b08e6)))) (q (q (q (w 0x1e34010843d0f6e 0x16045d186fb0f72 0x67c3dd84850a8e 0x21820cfc09b0eee) (w 0x67c394448581a2 0x9942a38be8833f 0x16063dd84ad0982 0x244a2c6c5fb0041)) (q (w 0x71c2c68443162a 0x26c25687770b02 0x28a22c0c6fb033e 0x17fc1fa458d8422) (w 0x171c2dc886d0542 0x10843d88949059e 0x10143c687b5113e 0x12b43bb81e31252))) (q (q (w 0x151c3af891511fa 0x160437d809b0eee 0x16de0b584608b03 0x1d7a2c0c5810f75) (w 0x55c15085b997a6 0x151c29d855f0ebe 0x16043af87b90346 0x26e0cf809b0eee)) (q (w 0xa2c23f83df0a45 0x13f4491849482af 0x237401184be833f 0x157403881d1026a) (w 0x16064d3887f106e 0x17ee117823504b9 0x24822ffc071107d 0x16ec4204887864e))))) (q (q (q (q (w 0x2c416145bb8346 0x8bc18f825a9083 0xc7e13782cc84b7 0x1b12455c7890eae) (w 0x27143a3490f84de 0x16962d2820a9243 0x23c2493c02901e5 0x267630e89498ade)) (q (w 0x16424f6c5cf059d 0x2d12507c00d0302 0x98208bc1af022e 0x16a44784a7197a2) (w 0x187457d8b828b53 0x204c275820a94eb 0x25c00285a30e66 0x2e0c1268045003e))) (q (q (w 0x16a4066861d1362 0xa6433d826f1292 0x1a5c33a86811296 0x6200fc3c50cfe) (w 0x1a2c5078117822e 0x2d342b180188417 0x19e4038868b14e2 0x20cc08b40198416)) (q (w 0x640f988e30d16 0x7c00cc8e30286 0x1a5208bc94b0d2a 0x53c131401f803e) (w 0x5a400a800b0022 0xa0c345820b9666 0x7e08b80e7003e 0x9bc08bc9ad0d89)))) (q (q (q (w 0x2e1453a44eb878a 0xf142d48949022e 0x200208bc94b09d6 0xb4423981e30986) (w 0x15bc40885c70a32 0x1872275c1330ae6 0x171c2b785f11412 0x45c3ab80cd1156)) (q (w 0x201a08bc94b078a 0x2cf42ee4563935a 0x18744d885a380da 0x19e638b87e30f52) (w 0x228c29780810ffd 0x1b7c20986790ae2 0x1ffa33cc8070276 0x19e43aa473383de))) (q (q (w 0x45c36f85630786 0x1ccc4a5801f0276 0x45e00f813b022e 0x1e1c36483c51359) (w 0x3f42a945638f12 0x4dc09a80cb018e 0x183411487508cf3 0x104c4c0843503c6)) (q (w 0x44a114c3c50d8a 0x27142a7c54f0ace 0x1afc0b98065012e 0x93409b81330d96) (w 0x25242d489631706 0xf14114826f019a 0x2814038880e8453 0x5cc2a982c9044a)))))) (q (q (q (q (q (w 0x13ac5c180fd01f6 0x1b8413780cd0b52 0x1eb43f387570e36 0x5ce14c83c50452) (w 0x18744d880fb02f9 0x99c30a8a050af2 0x104c4c08963086a 0x8a6038861c82fb)) (q (w 0x99c126c5d51409 0x15bc2e382cf12d6 0x1d540be83c30452 0x1f8c38b88070dbe) (w 0x45c05381730f52 0x7c09d894b0ac6 0x271408f86d0822f 0x184c0d78b330556))) (q (q (w 0x2b742ed417d8daa 0x260c2ed44eb9486 0x6c40d7823d0caa 0x159e164820d0556) (w 0x18c12f82a903b9 0x3e409981350172 0x2bb427581830ace 0x185430685791146)) (q (w 0x104c4c0843503c6 0x20cc471894b02fa 0x47c55988ae82fb 0x7740f18b330556) (w 0x1fa443c81af00e6 0x20cc47183c502fa 0x15bc05c8a1482fb 0x2ccc2e3825f0556)))) (q (q (q (w 0x1cc0ee81e3059e 0x5f43f28639035e 0x5f6471894b1066 0x5ac05c81990ab5) (w 0xaa612e825f0556 0x1b5405380711666 0x13ac07c897e89d7 0x26b40be80a71296)) (q (w 0x257a275c3c51296 0x20e42bd45679296 0x159c20880710bba 0xf140be80a71296) (w 0x1b8438d87e70f5a 0x228c11544eb89d6 0x185430685b50b9e 0x258c21a81e703ca))) (q (q (w 0x104c05382411302 0x16d22b3c8070dbe 0x19640f381e50456 0x20844ec8a0d0b8e) (w 0x29c120894b01c6 0x201c36f841302fa 0x45c2b1813b09d6 0x45e00f813b1296)) (q (w 0xb220bec2830591 0xa0c1054563846a 0x4ec2b181168b53 0x1c4154401f803e) (w 0xaa61328a0a822f 0xda408985690bdd 0x17dc51045638132 0x26c40228563153e))))) (q (q (q (q (w 0x44a306c67b0c3a 0x58c2b480038006 0xebc16e8bad0bba 0x1142b188370bee) (w 0x334133861d1362 0x14ac22681c30cf6 0x18341e0852109c2 0x64c47a840f0812)) (q (w 0x20842e38659059e 0x15c445186468227 0xa2b1c56f0c16 0x17740b185690002) (w 0x6204840f175a 0xe16e82e1075d 0x44c2b4c55d1441 0x18741a7898c8227))) (q (q (w 0xb84266460d8cf6 0x99c4d8800105c6 0x64c33d844d0386 0x171c32c82cf0a56) (w 0xf0429084e11042 0x15a4089815d0c1a 0x77c0534001941a 0x78c031816b0392)) (q (w 0x52c04b85a48227 0x48c14c8000812f 0xdee1bd84028003 0x252c00f813b0001) (w 0x113606688dc8003 0x26c22d2ca9d014d 0x2306c0cd1122 0x1a5a000c94b0356)))) (q (q (q (w 0x62000c0010276 0x6609d828b1296 0xa2c0d5c8e11665 0x400c801e8c8f) (w 0x6618289088003 0x572399c2670aa1 0x153a407cab31296 0x2962448c06700da)) (q (w 0xf044ef48f5847a 0x13dc51c852106aa 0x1b5a484c0cd0592 0xc1421b816b08e2) (w 0x297426882510606 0x190444880990406 0x21ec46e85ad1116 0xa6448486dd129e))) (q (q (w 0x1afc36583eb019a 0x25260d88b469213 0x203c0ae84131211 0x203e00f80011296) (w 0x228c2e7822b1409 0x242627e853b0cc6 0x1b144c0c41302b9 0x7c4a5880f1417)) (q (w 0xaa64a582a90002 0x148c27083c11015 0x2984290480b8a3e 0x252c47a82c8901f) (w 0x253c2d188dc91eb 0x252c47a8411019a 0x1b8438d87e70f5a 0x7c00082a90eae))))))) (q (q (q (q (q (q (w 0x60c5a182428553 0xe45a7424391c2 0x1414179839d02a6 0x168e14588e30a42) (w 0x97c11e80e90a41 0x78247ac28b0592 0x90e03981af0486 0x283e0b5804b03a1)) (q (w 0x2856290823d0591 0x4154864711e9 0x4ec33f4001803e 0x191e1e185d28553) (w 0x257c07e80fb00da 0x1bbc3bd894f11ba 0x1e2436484130ee6 0x27242904a71819a))) (q (q (w 0x1cfc1548a7094eb 0x19fa154c0011296 0x27242d14a718002 0x32c06386468b47) (w 0x10412185a512be 0x1bbc3bd82190b46 0x1b24209828b0ee6 0x4ec47a87890276)) (q (w 0x252c00082a914e2 0x33454e4001803e 0x90e24584ce803f 0x2374154c0cd0cf5) (w 0x168e053848b80e2 0x1a5a47ac0630c39 0xf1434a4a718a7e 0x104c34b4a9f886a)))) (q (q (q (w 0x209c54fca9f0ce6 0x2a2416a8b269577 0x1d4255ec2930a16 0x168a55fc74d08f6) (w 0x5045388141157a 0x2af6190803c8b47 0x168c565cacf1575 0x422d1c141027a)) (q (w 0xab40b44aeb847a 0x3544ea8aeb029e 0x2bae12f825d01d2 0x238c57582870355) (w 0x42d1828711c2 0x40a0813d1596 0x168e11e892a8003 0x118c19281990cc9))) (q (q (w 0x5d41828b8103a2 0x2bae03880a68ccb 0x147c1ca831d07c5 0x102438a4aed8a42) (w 0x16bc43f81fe8e2b 0x1c40e645af84a2 0x23fc4c286a095fb 0x23fc49786a4930b)) (q (w 0x24be37e854e91ff 0x7340e881e702fd 0x1624026804b1702 0x103c09a85dd0a9e) (w 0x257c2ae85e90b3a 0x32c06388370a76 0x2e520bfca9d00e2 0x20dc2ae85898182))))) (q (q (q (q (w 0x14041488520961b 0x2d1e1c18414962b 0x2d365cf8b151425 0xe8e30183a307e5) (w 0x48600a80110241 0x216a5a7c88d0e5d 0x29ac1c08065011a 0x257c45e857907e6)) (q (w 0x102c4a784fd0a76 0x1ac57440658202 0xfcc53583630702 0x14ec4af88bd0af2) (w 0x1ae080840b09fa 0x2ba6067854d0ac9 0x2d8e34884ad0d1d 0x1f5c3ce870b00d5))) (q (q (w 0x1b7a5bdc7f70db2 0xe8c4a74b9d80ca 0x97a1d1c95f106e 0xadc0a145a98b52) (w 0x2f0e182882c976b 0x1f845bc4bcd82ea 0x2f4600f83e696f3 0x2f4e59889d70939)) (q (w 0x405382b517a1 0x151c15a8aa097d3 0x19ea5f4c00117d2 0x8a25f5c69504de) (w 0x9bc16685c70ade 0x29c00f875497db 0x10442bd85dc97df 0x2fce29d895f0af2)))) (q (q (q (w 0x1b9c3a086c500e2 0x2fbc1e28bed0e92 0x218a5f6c2b7014e 0x4d2431c2cd080a) (w 0x3e40388bef8ad2 0x2fde19b849e97eb 0x445fcc14f04b9 0x2ccc0b48bfb8016)) (q (w 0xa2c47188e1056a 0x22225fec00117d2 0x2ffe17e82ff084e 0x2fca600c0b91539) (w 0x1c0c3c986d515aa 0x2b561058071088e 0x176c2ec8bc30c91 0x300415a8ad49787))) (q (q (w 0xadc053800115ab 0x2fa45fe88c90002 0x22241e288629803 0xa0c1058b1f1542) (w 0x2324600826501ce 0x39e0008be917fa 0x82e34b84090d0d 0x23c2431c39d0139)) (q (w 0x1cfa478c0f917ae 0x1dcc3bc86c900ca 0x1f2a5ebc77b0dde 0xaaa5f4c6db0202) (w 0x30065098bfd93ae 0x15a409a80f90566 0xf6c0538071173e 0x1a12601c42f0cfe)))))) (q (q (q (q (q (w 0x50c0738c03085a 0x301618983be9807 0xb2250ac3db1429 0x28562178a150522) (w 0x1bea52bca570f81 0x10b43678a570522 0x4ec50ac94b142a 0x283252bc0e71806)) (q (w 0x19ec34a8c0784de 0x174a604c94b0cfe 0x4dc07d80fd0192 0x171c1e5856f026a) (w 0x1c44b1c96b12c6 0x1f043df889b0d9e 0x1ecc37c87770e8a 0x9bc4b14c0b8f16))) (q (q (w 0x1f0c37e878f0da2 0x1c5c5ce49638f9e 0x258c51d87a90fc6 0x28ec3aa496380e2) (w 0x171c455496392c6 0x1f443708a6b0ade 0x2f5c0388963100e 0x252c605842d1566)) (q (w 0x39c52b8c090276 0x258e5da88ab814e 0x256252bc2b50df5 0x1fd403881350816) (w 0x256636d8be90f96 0xaaa39dc40b0e75 0x2d34090c9d70242 0x10b41ed8bff162a)))) (q (q (q (w 0x17725a6c13b14ae 0x158421a4b9d8822 0x4d40648b3d173a 0x17342b78611026e) (w 0x1b3c03882cd0b8e 0x1ddc3a287bf1136 0x29c3c587b30df2 0x1c143ce45619192)) (q (w 0xf9a5dac2e10f1e 0xad45eb8b1f180e 0x2f5e053842d1192 0x258c09d8b4d0ac2) (w 0x632455c0e71156 0xf6c1e980b3124e 0x249e14580d904c2 0x1f024b1c5470eed))) (q (q (w 0x4ec36787771302 0x300c073896314ae 0x119c1be83be92c7 0xe40c683d308cf) (w 0x1484130886301e6 0xf6c06c88510432 0x4ec4b1842d1656 0x22ac14588e31806)) (q (w 0x218e53b826087a7 0x28ea4b1c0e70d09 0x295c3df87c10826 0x1ddc4b1813b0d9e) (w 0x39e1e988c901ce 0x10b41058a3b0d2d 0xf4c46482b70d2a 0x258e33f80e70286))))) (q (q (q (q (w 0x1b7a4c0c57914d5 0x2caa53bc7cf15ca 0x1f425a6c21902fa 0x1ac4024be99476) (w 0x1eb43f3871b0dc2 0x29dc5a68be91476 0x10b455988c900e2 0x2d3659985a894ef)) (q (w 0x2fa621680d917fe 0x39c1e980a714ee 0x300e4b1813b1156 0x1ac3c282190b51) (w 0x1bbc3b986c90ef2 0x4ec601877d0ef6 0x39c21680d912c6 0x22ac05383d31192))) (q (q (w 0x39e03286c680d7 0xf4e4a5848b0135 0x29c04d85470915 0xf0c2ee48ab80d6) (w 0x155c5ce843512c7 0xb340f281e704ce 0x15bc2e3860b10ae 0x1b1c03880cd0c3a)) (q (w 0x1cf4375875b0ec6 0x1c407f8bee9807 0x29c601801f0d8a 0x22ac2a3813b1807) (w 0x23ca455c06b0136 0x22ac33f41a18342 0x302e06685a49813 0x64c0d04c0d8e7e)))) (q (q (q (w 0x2e0c12881d1037e 0x11ec237816b11b6 0x265c181830711ce 0x23243c180710866) (w 0x15d42d6887f181a 0x3fc06689b10ae6 0x1d64604813b0d92 0x1dec37787730e7e)) (q (w 0x1ac04d80a71156 0x14ec05c88628343 0x1ac33e457391ba 0x27944b18bf290c7) (w 0x1c8441b80fd0aba 0x1c43b1875b0dd6 0x2e7421a48ab814e 0x2fce2ae86110af6))) (q (q (w 0x218c09d88ab0d8d 0x231a431c06b0136 0x238429185210902 0x7e44e648c78516) (w 0x32c43a81349813 0x57446e855d081e 0x1a2434b8875906e 0x303603886810cea)) (q (w 0x1b4c35f88750dc1 0x157409a80ff0d96 0x4ec607c071106e 0x15ca606c0a7181a) (w 0xafc5094c1180e2 0x1a4446380e904be 0x23840a18c1103c6 0x218c60680a70516)))))))) (q (q (q (q (q (q (q (w 0x231e035809b0342 0x2fba608c28b1821 0x23e436c4c139536 0x98447e80ff02d6) (w 0x15742ce80b9026a 0x304c41b853b11ba 0x78c038828b014e 0x231c09d88f99822)) (q (w 0x1ac04d80a7181a 0x15da431c8630342 0x15e433c48c781fe 0x155c5ce84350c2a) (w 0x79c1668277140a 0x2fcc2e682cf03ca 0x1c433e813b0d8e 0x1bac3ad8763078a))) (q (q (w 0x273a33cc09b0ede 0x15e413b8135097e 0x2a7429d8a0d0196 0x19d43448695181b) (w 0x26c03886630d02 0x1ac05388630cf2 0x16d4113829e9823 0x21cc2e38c13859a)) (q (w 0x3fc09a85710ade 0x1afc6064c158dbe 0x4d407f86cb0da6 0x144a60bc53b0af2) (w 0x305260cc44f0896 0x7940f38071182e 0x19e4608813b0cc6 0x1ac04d80a701c6)))) (q (q (q (w 0x19e643181a10482 0x274c07484cb0a45 0x218e145825f04ba 0x161233cc5470cf1) (w 0x231c36449999332 0x29c038867f0276 0x231e03586790eb2 0x2a8458b82110885)) (q (w 0x1952608c4ad0dca 0x19e433f4c159792 0x68c6088780982f 0x4d42b888730546) (w 0x305c09d86c901fe 0x1ac3ac80a700e2 0x1e0c43181f91296 0x68446388c90cf2))) (q (q (w 0x1a1c2b485fe8343 0x9941304679885a 0x231e0e782d102d6 0x1ac05386790cf9) (w 0x151c16746798342 0x23f44c987709823 0x15c44518c1103c6 0x264e535856f0b8e)) (q (w 0x1dc447e81e3059d 0x1dac4c9876f038a 0x22f42e389730ed2 0x2aac53585710ade) (w 0x1d8c3b086c700e2 0x7162a386eb0eb6 0x10b4038856916cd 0x10b403580a7038a))))) (q (q (q (q (w 0x71633c813b0342 0x15bc43f85c7118d 0x302459545698aea 0x2c54550467984ca) (w 0x252c46488c787b6 0x1de441f855d106e 0x10b40e2875900e2 0x1ae03580a70342)) (q (w 0x1d1a0d0c47b0a45 0x146a0e2c7b1019a 0xb94235451b8a8e 0x12b45e9499385d6) (w 0xf7c24b892a982f 0x24ae23d8bc90a46 0x2725f7c0f917dd 0x27607a80ed0732))) (q (q (w 0x3002090ca130241 0x153a1ccc8e10236 0x171c2b781350096 0x215c16780cb018e) (w 0xe622a7c5470b26 0xacc37d43998566 0x151c4ce83e68b27 0x99411a86fb00e2)) (q (w 0x5fa1ccc0a70732 0x1b9c3a087571142 0x151c00f417f8e92 0xa642a3817f133b) (w 0xadc09183eb014e 0x151c5e5842f0732 0x45a0bfc42f0732 0x29c08d828b0356)))) (q (q (q (w 0x146e038851a8733 0x2c7a5e5c3c512b9 0x2c243ee4c1b8566 0x45c28d81e31666) (w 0x307e159871c983b 0xf145968b2f1025 0x30741328b1f1662 0xadc08d82b3014e)) (q (w 0x5fc15983990df6 0x187433d417f885e 0x2c00a8b748733 0x2dd65fa80a69027) (w 0x151c00f85471415 0x2fd615a8c009417 0x2fd42a3844d0ead 0x1c44708b751416))) (q (q (w 0x23c2226c17f014e 0x149416448f18a8e 0x1d2c5fa87569417 0xb342e3856f0c3a) (w 0xa444788a0b0a8e 0x29c038844d04ca 0x295c50a444d82fe 0x284a226c17f089a)) (q (w 0x267405348f18466 0x1d545f681729417 0x5fc05385471416 0x5fc2268561089a) (w 0x984014809c82e7 0xb2204ec0d513a6 0x1c45f78117041a 0x23845f78bf50516)))))) (q (q (q (q (q (w 0x5fc05380710516 0x151c55d444d82e6 0xf0c2ea89088ac3 0x1b7c40385670826) (w 0x13ac3d487e30e2e 0x29c2a380e30ac2 0x5f40bf8173089a 0x2b520bec17f02e6)) (q (w 0x1732275c0a70a8e 0x1b541e2856197e6 0xb3422387030f26 0x9941418bf5163e) (w 0x11345ba817d09d6 0x5fc05380710a8e 0x83437d417d82e6 0x3545a64117822e))) (q (q (w 0x1ed408f811d10c2 0x5cc0be84e9022e 0x176208bc0a7085e 0x54598801116d2) (w 0x2b8429041738016 0x5f65738a610076 0x298418084810a45 0x151c00f874a82ff)) (q (w 0x1c3c3d08874888f 0x151c400876b0fb6 0x224c5438bc2889b 0xb9c5428a7d0312) (w 0xba41728013002e 0x13a605382eb001a 0x1132275c8410259 0x5f4161444d82fe)))) (q (q (q (w 0xb0e275806102fb 0xb0c20e84190899 0xa445e842c380e2 0xf4c2238b750586) (w 0x13a421780a700d6 0xb0e2a381170136 0xb0c15f854717a1 0xb0e08b809b014e)) (q (w 0xbdc059803d01ed 0xf4e4708a6102fe 0x5fc1e980b31771 0x2ce14588e114c2) (w 0x26820f9c1f30981 0xa2c47081571426 0xa2c470817c87a7 0x106605880ec82fb))) (q (q (w 0xc844d0825901e9 0x148427f830102ae 0xa2c4708a610a46 0x14841e984d2888f) (w 0xa2c4708a61162a 0x11365098bfa87a7 0x134e00a828b11c2 0x21e2059c0b30d21)) (q (w 0x1bcc3ca86ed10ea 0x34009801705b6 0xb6e05380710a8e 0x98400580290831) (w 0xb6c059441981aa 0x13a60a98bf88167 0x1a4227fc119022a 0x1074275834703e6))))) (q (q (q (q (w 0x238420c84ff0166 0x13aa059c28b05b6 0x2cc0be8061083a 0x238416d841909fe) (w 0x238426940b38516 0x100a0bec2bf0516 0x5f417482e717de 0x1c421780b3083e)) (q (w 0x26c053806b0586 0x151c60140b3822e 0x7ce05981170136 0x206c4d0823314b1) (w 0x1dac0f184c308f6 0x1dc436384130a36 0x303c14580a70a8e 0xb02161c547014e))) (q (q (w 0x106c2598539047a 0x4c59442db87a6 0x10bc47c876b05b6 0x7cc145809d0586) (w 0x151c053806b0166 0x1cf2059c1170136 0x30320f9c547003e 0x1d544fb80710a8e)) (q (w 0x26743a486e70e82 0x7ce04d80a703e6 0xb3a161c9010ff1 0x1c41e2854f0ac2) (w 0x1bac3ad87630a8e 0x9845078552868f 0x4dc05c80cb018e 0x10662ce8579026a)))) (q (q (q (w 0x1754239838b0a25 0x185432984350986 0x99413b8a050832 0x78c2a38071078a) (w 0x172c40888ea8833 0x78c3b58419059a 0x1d8c3b783c5068e 0xfac2a386eb0eb6)) (q (w 0x97c1128a12868f 0x283405c82650b6a 0x9042a380e3153a 0x29c0f381e50fca) (w 0xb7c1a9441993ee 0xa740a48c0d05ba 0x99412f8c1903f2 0x2e42f4855f0c96))) (q (q (w 0x288429d8821141a 0x1c41e28547153a 0x10bc1a3841913ee 0x45c04d80b303e6) (w 0x12c49740b3814e 0x91412384131176 0x32409a8a0d02ba 0x15742ce85b3018a)) (q (w 0x151c510853b11ba 0x10b43c780710532 0x4d407c8bf4822f 0x288408b855d0fa2) (w 0xf6c5cf842d0e8e 0x45e05380710166 0x1c720aec4090411 0x994290823d17ea))))))) (q (q (q (q (q (q (w 0x157409a80f9141a 0xf6c5cf85471442 0x45c0ae80a700e2 0x119c0c641178166) (w 0x3c40148219073a 0x238c428852101ea 0x364145826104be 0x10b403583db022e)) (q (w 0x306c36f41178166 0x576510855d14d6 0x1f3a011c02315d1 0x2cc038842d02ba) (w 0x301a08bc117014e 0x10b43a3815d8a8e 0x7ce0598117031b 0x17840d689050615))) (q (q (w 0x42c50085550b1e 0x8a104c2dd020e 0x4d40e7810b020e 0x215c2e3856f1032) (w 0x102451d4023859e 0xadc5eb42458a8e 0x57428582450eae 0x7ce059811703e6)) (q (w 0x1f44185c2b717d1 0x27dc0f281e7178a 0x1e3c37e87c30a8e 0x45c0f980a7085a) (w 0x307c53b43478166 0x7cc122850b0616 0xd1c0598117014e 0x151c0d380a6822f)))) (q (q (q (w 0x1e3c37e87c30ec2 0x69e2168747085a 0x13540148a95077d 0x2cac290826101ea) (w 0x3640f9c28b10a2 0x10b43e783db034e 0x99c04689ce834f 0x1d6c3b1873d0216)) (q (w 0x15742ff81350dd6 0x288454e8663141a 0x69c122c0710a8e 0x29c03580b3022e) (w 0x3641ed81f28617 0xa0c1088b2a83e7 0x7940f38c12868f 0x15bc2b488730b8e))) (q (q (w 0x4342ff80710ae2 0x90406c81f30ede 0x1ac07181a70616 0x45c0598547014e) (w 0x29c122818c834f 0x941978352831b 0x160425f81090346 0x17a44e781350bc6)) (q (w 0x288433182770aba 0x1c42a38a0d153a 0x1d843e186fd0f1e 0xc9c0d64245885a) (w 0x160c01281d106a6 0x9844e7854902d6 0x17a42ce810b020e 0x14ec390826504ee))))) (q (q (q (q (w 0x151c5068a9d1442 0x1c43b1875b0dd6 0x1c401180a703ca 0x151c07186eb0eb6) (w 0x91406c82410742 0x2832011c0a7031a 0x8c08685470cf2 0x69c0c680a7048a)) (q (w 0x2682011c0b3022e 0x45e10680b38506 0xa6c0c6c81d03a1 0x69e29d859d0346) (w 0x198a0c6c18d0539 0x141459541ad9296 0xf6c14589270a42 0x98401484ca848b))) (q (q (w 0x274265430b81ea 0xa2c428824504c2 0x157441f424581b2 0xe7652f850c865f) (w 0x7061fa81c107e5 0x5d418288e908c1 0xa4427b85208833 0x11860ba8af8883b)) (q (w 0x151c13783c50a31 0x132e182846288cf 0x154a20cc1e30831 0x243c36f4047808e) (w 0x2c00a861289a7 0x68c59144d58022 0x2c00a860889d7 0x10243e445058022)))) (q (q (q (w 0x12c4407451b8ff6 0x21322a7c8e10a66 0x158626c84db0152 0x7ee26c81fb09b5) (w 0xbac00982e71509 0x15a627b8bc88acf 0xe72088c1110aa5 0x43c088439d88f6)) (q (w 0x2dac1488aa0821f 0x154e1ce87828223 0x1e0a2c0c8590d91 0x68c0ff45839492) (w 0x14ec2ce858f82ea 0x6424681d08b6b 0x17a40ba80711702 0x20ac29d859d106e))) (q (q (w 0x2e1c550448d934e 0x129424784390f0a 0x22640f187830982 0x10b40388779064e) (w 0x269c48d848d0eee 0x1e022dac5b50eb2 0x1c52246c723091a 0x2642a4885b070a)) (q (w 0x25944bd8309034a 0x1de4193835303a2 0x12343bb842d00e2 0x180c2ce85b50f12) (w 0x1dec41b853b0bd2 0x1c8c0ba87730dde 0x2d042d843858f02 0x7e426c825106aa)))))) (q (q (q (q (q (w 0xe12246c8b909e6 0x19921c2c77f0caa 0x20dc2f485b180e2 0x269c415853b0b3a) (w 0x1e0a2dac77f0e7e 0x2ab43c145cb9226 0x10dc22f84730bc3 0x8222f1c77f0b96)) (q (w 0x25ec1a989b90612 0xd2c23142098812 0x82419284a3086e 0x6640df85e30f12) (w 0x1de444c81d103c6 0x16d43bb842d00e2 0x17a4301859d1056 0x1bbc41b853b134e))) (q (q (w 0x122439f877f02ea 0x219441585b08413 0x16c62fc85f50b3a 0x1cfc39182090709) (w 0x231c21742098046 0x645c58620870b 0x33424687850872 0xe14216877711ce)) (q (w 0x252c3bf817500e2 0x1cfc32a87811192 0x16d61f58384891b 0x3342d884330759) (w 0x1de4216877711ce 0x252c39f877f0b6a 0x1c8c104848d1192 0x14343c142098046)))) (q (q (q (w 0x10b460587768867 0x21a2d8c779091b 0xc4014816b024e 0x4da018c18908e2) (w 0x6942558633011a 0x10dc24a848f033a 0xd4c181867f0062 0x15742f4859d1236)) (q (w 0xc9c41b853b134e 0x1e0439f87730dde 0xc2093c5250e46 0x123439f419d8606) (w 0xc0c018867e891b 0x49c24687788957 0x1c8c038820900d6 0xf6c21941278046))) (q (q (w 0x154a219c3eb085e 0x10ce2198779085a 0x123601182090eea 0x12ae39184ab06a5) (w 0x1ddc1e2834b1319 0x12ac1938779085a 0x20dc29d85e90b3a 0x1cfc035848d0f0e)) (q (w 0x8c39180710412 0xaac1098aa08697 0x125407c87590332 0x180c48d897b1372) (w 0xc9c2048837134e 0xd2c22285b1086e 0x1e0439f81270f12 0x13dc28f41278046))))) (q (q (q (q (w 0x1e1449987148697 0x11ec3c1455387b6 0x10bc2c187890aa6 0x824246843f07d6) (w 0x100a246c023024e 0x18743bb455386aa 0x12342c1c779085a 0x1c8c03888370aba)) (q (w 0x1de2246c0230e7e 0x138c20487850dc6 0x1e24295852f09c2 0x11b43c184ad159a) (w 0x66425281d102d6 0x12ac19284a30936 0x20dc2f487750e46 0x208432c853b0b3a))) (q (q (w 0x16c60868be68957 0x16c442c80650d91 0x1e143b986ef0ef6 0x20dc2ae85830a4a) (w 0x1c52032c72300e2 0x1943c4858309c6 0x1574255843f0f0a 0x1c8c038873f106e)) (q (w 0x8c035848d0f0e 0x1432032c1270412 0x442093c39d07b6 0x2924222411188f6) (w 0x23243c1811116d2 0x8c10480651296 0x644314847880cb 0x20b422e832b02ee)))) (q (q (q (w 0x10e41828b8114ba 0x222c4d3882b10ca 0xe14122411190f6 0x4443bb842d03e6) (w 0x142c3b986ef00d6 0x646011872300ca 0x8263bb842d0ef1 0x64601181910f05)) (q (w 0x1d62122c0710e45 0x1c8c3c081a702f6 0xa2c0c88785048a 0x8c3c0877f00ca) (w 0xe161ac85d28323 0x20b41d4832b02ee 0xc141e28b8114ba 0x21ec44589a710ca))) (q (q (w 0x68c5a6875882ef 0x3643bc8327092a 0x246c0bb8777085a 0x1dec3be8439134e) (w 0xe7639187730dde 0x1d64270897d034d 0xea41aa895509b2 0x208443d864b1116)) (q (w 0x1e1412283c5060a 0x1e1c0328655073a 0x1dfc39187810322 0xd1c55042458046) (w 0x1e14122877708f3 0x1e040c88787073a 0x64601180650efe 0x29840bf83791541))))))))) (q (q (q (q (q (q (q (q (w 0xc9424d8783095e 0x219c3ba877d1702 0x8c03287230516 0x45c471844c82ff) (w 0xa2c0bf877703e6 0x1943ba877d00d6 0x110c01181910efe 0x2d340208a84822f)) (q (w 0x32c1ac85dd0aaa 0xeb41d483250172 0x21944458b8114ba 0x1dec3be89a710f6) (w 0xc1439187730dde 0x110c3c2877f078a 0x138c49f417f8f0e 0x172c24e8789094a))) (q (q (w 0x9841418a12848b 0x6640e8816b04c6 0x1de429d859d048a 0x1ddc21680d900e2) (w 0x110c08b878702fe 0x1c8c032877d0f0a 0x2ca08bc0230322 0x172a059caa10422)) (q (w 0x5fe43f81d10332 0x8c03280b3022d 0x45e20385dc8167 0x1dd414c817d05b5) (w 0xccc08f837a82fb 0xf4c37882fb0836 0x1d6447182b7013a 0x1dd4035842f02fa)))) (q (q (q (w 0x194464828b1296 0x27601180b30f06 0xf7426c833d0155 0x2742c284f307be) (w 0x2324145894b0efa 0x8c059878300ca 0x23244a588c70caa 0xf4a04ec0230166)) (q (w 0xa2c4cc844306ce 0x36418588508157 0x10ba0bec28b07b6 0x1dd43be809d0156) (w 0x8c3c1817d1296 0x1ac03280b31192 0x2ae0d1866a813b 0xa2c06c8b4b03e5))) (q (q (w 0x1df4035842f0167 0x10ca0bec0650046 0x2a820c8c775088a 0xa2c04e8bc909ee) (w 0x6443c1802300ca 0x1b220c8c023013a 0x111c2d041f38816 0xb6e145818706ce)) (q (w 0xa2c12e822f1541 0x11945338aa08617 0x1dd405982db0616 0x8f449542db8efa) (w 0xb6c3c1828b1792 0x1df4059819102fa 0x19404e806b0046 0x1bc408f8bf48167))))) (q (q (q (q (w 0x7440d1875911c6 0x10bc038853b0b3a 0x1df422285a102d6 0x2cc39187811192) (w 0x19404e81870046 0x646588825e82fb 0x64416dc0b90b49 0x2324032817d0323)) (q (w 0x11b20bec0230166 0x146426d847304a6 0x2084412864b09c2 0xa0c550425384ca) (w 0x8c032817d0617 0x2ac5a5875882fb 0x1c8c3be853b0abe 0x232459581f90ef2))) (q (q (w 0x10b403280d90166 0x102c4b943338046 0x5f41858332867b 0x5f6011878100ca) (w 0xc0c18d8ae30759 0x11cc52f866708d6 0x1e1422284e30a26 0x1ac0c887770eea)) (q (w 0x192c1e2809d00ca 0x1ddc43d888b1042 0x1e2405988c90f0e 0x194185802302fa) (w 0x90c0e841918046 0x21ec2ce886b0c82 0x1e1c3c2853b09c6 0x1d645f280aa8487)))) (q (q (q (w 0x7e40b582430432 0x1de406c8b2b04c2 0x18044dc4243885a 0xc2c12143338346) (w 0x1c43bc83270812 0x23240328191085a 0x5f43c487230166 0x17820bec0230f02)) (q (w 0x5fc0e7846503c6 0x5f416d826102d6 0x19404e872300e2 0x232429d859d134e) (w 0x17920bfc0b30046 0x7441b08359060e 0x5ac1d583ad0272 0x222c12f825d0172))) (q (q (w 0x14ec2bc859d10f6 0x96418d80f48273 0x1684235866714be 0x4e40fc84cf086e) (w 0x1e24271851308e6 0x21ec325864102fe 0x1bbc3bd806b1042 0x1e1446487750ee6)) (q (w 0x2cc3c38777078a 0x61c011872300e2 0x1941858065013a 0x1a7c24f406b8046) (w 0xf541ec84b10882 0x138c1df8789102e 0x11a426884cf06aa 0x7440cc8245086e)))))) (q (q (q (q (q (w 0x2cac13081f902d6 0x167406c87750efa 0x21ec32087870a76 0xc2c3c2842d0ef2) (w 0x194391806b00e2 0x5f405988c9013a 0x86c0a9406b8046 0x26ac1fe833709be)) (q (w 0x10bc03881d10332 0x1dd4391853b0b3a 0x5ac01180b31192 0x10fc03281870b42) (w 0x94c04e817d00d6 0x23240328777078a 0x10fc01180b30f0e 0x11e40be809d00d6))) (q (q (w 0x8e011806500d6 0x206c5ae88ed09a9 0x1ae0a0869080cb 0x2d7404ec2010155) (w 0x2ce15d881b07ce 0x1d4c3f7858f0fed 0xcf436341398eda 0xb6409e85ff0ed2)) (q (w 0x21cc059813882fb 0xac429d859d09fa 0x2e82059c0a70046 0xaec0f1881b00e2) (w 0x5d457a417f85b2 0x14ec2ce817e8323 0x10b45b387608487 0x504038848b0042)))) (q (q (q (w 0x14ec2bc8243027a 0x2cc05380230562 0x18c42af80aa8167 0x90e21c8327092a) (w 0x1d44122c2010346 0x96606685ae84a7 0x1f2c16dc42d0042 0x1dac0d1820104a6)) (q (w 0x1fd4158875102ea 0x94e18b87fd0fda 0x90e46582010485 0x80412182db0f9d) (w 0x150c465876f1202 0x2df43fc88030562 0x8c2a1825311aa 0x1faa059c0b3014e))) (q (q (w 0x90e3b4874f16ee 0x11d419388f70929 0x7f43b1876f004a 0x93c22f82dd0406) (w 0x5d4416824b151a 0x248c43d861b0b5a 0x1cf20fec43909fa 0x248c21c81fd09d6)) (q (w 0x2743a641fd89fa 0x4e412181fd0ece 0x13f4439887b0b5a 0x820fec53b0b3a) (w 0x1d84129c0cd085a 0xb6e0ba8a8d049e 0x1d5421681770041 0x1d1c3a486e70e82))))) (q (q (q (q (w 0x94c5ab417785b6 0x5dc3b3874d0f8e 0x16740fe81390486 0x5de43d853b0b5a) (w 0x1fe440185ab0edd 0x23542a187a90fc6 0xa4c15881771196 0x29c01180b304ca)) (q (w 0x7f603888988167 0x13f445e817d03c6 0x6a0bec53b0af2 0x8042168251019a) (w 0x6a121c7690f92 0x117c23988510032 0x5d40be82430872 0x6643d861b0b5a))) (q (q (w 0x1d1c21681110035 0x68c21c8495064e 0x1cf437387410e9e 0x142c27e89230032) (w 0x6629d859d0272 0x1fbc088c2010535 0x5f63b3874d0fd6 0x1fec27187150485)) (q (w 0x90e43d85ad0ff2 0x254424a83ef09a1 0x21ec32081a30402 0x133a129c4fd1246) (w 0x10240e0849514da 0xc2419382690a1e 0x94c375876f0ee2 0x13f449188bd0c82)))) (q (q (q (w 0x65c225882d05ba 0x21ec30d843908be 0x9c44a8425382ea 0x16b40d1820103a2) (w 0x9a629d859d10f6 0x1d845e6842d0035 0x5d4121825304d2 0x8140b781fe8487)) (q (w 0x133c253832b044e 0x10e42718491092a 0x1d3c3aa87570346 0x90c39e87490e82) (w 0x13f4491887b0c82 0x5dc09c853b0b3a 0x14ec2ce817d0032 0x10b400f87b88033))) (q (q (w 0x22ca09ccb7b0f92 0x5be4ca851f07ba 0x186c0ba8af50271 0x27ac3a3417d90f6) (w 0x11741828745085a 0x1d3c3ab86c50872 0x22f443d861b02fa 0x7c3db417d89fa)) (q (w 0x1b5c4f587c7085a 0x5f43a687eb0fe6 0x1f320bec4fd117a 0x11843de842d13d6) (w 0x21ec27e861b117a 0x1fbc3fb88050dba 0x5bc239817d0ea6 0x1d3a0ffc0a7055e))))))) (q (q (q (q (q (q (w 0x6942e941398272 0x125404c835b0292 0xc24193870507ea 0x10e427e8923117a) (w 0x20b41578aa305ba 0x23bc44c41a582ea 0x1f04038890b0f76 0x11cc3df86cf1642)) (q (w 0x1f4455989068487 0x2f34121842d0f9e 0xabc0d288210cb2 0x104c29641a58896) (w 0x1d5c362824389c6 0x5f40ff81a50eaa 0xabc09c88210cb2 0x29c01180b30032))) (q (q (w 0x1fcc12186d68273 0x208432c81390fe2 0x2cc00c82af03fe 0x1b7209cc023014e) (w 0x13f445e82af13d6 0xf14182898c82fb 0x5f43e6842d0f7a 0x200c3f787f7100a)) (q (w 0x640ff81390ea6 0x6605980a70046 0x186c0ba81a508bd 0x5dc5ae843910f6) (w 0x641328293051a 0x1ba401180a70166 0x1fb209cc0230032 0x1f1c204886b11f6)))) (q (q (q (w 0xf1423987b7085a 0x1fcc271895d0a2a 0x208432581390fe2 0x6413282930166) (w 0x3343de41398046 0x3e456487cd085a 0xabc36e841317fa 0x22f4125824f03f2)) (q (w 0x5d443d84fd0b5a 0x1fbc3f087f7100a 0xa340bb81390ea6 0x8c00c82650526) (w 0x1dc200cc0b3014e 0x6a09cc757048a 0x4e43e8842d04b2 0x5d43b881a30402))) (q (q (w 0x8a43e041398eae 0x180c19e87d1085a 0x117c310861f0af2 0xabc0b786e108e6) (w 0x1fec0ba84390272 0x14fc3ab87f3100a 0x2cc00c8acf0526 0x1da200cc0a70046)) (q (w 0x2ce29d85790bfe 0x4e6216801f0041 0x5be3a780b30f92 0xaf419e809d0d8d) (w 0x22f443980a70046 0x5de053816f09fa 0x5dc15e833d0d89 0x29c0b784fd117a))))) (q (q (q (q (w 0x22ac01041778046 0x5f63638761085a 0x5f20d2c0ff09a9 0x8c0b782bd0222) (w 0x4d20b7c0a702ee 0xaf4362817781fe 0x8c0b7873d00e2 0x5be053853b0af2)) (q (w 0x19f204ec09d014d 0x1b1c181813d0062 0xc9c03889eb06a6 0x8c04e8771014e) (w 0x167427e88bd10e6 0xc64d388650a76 0x1cf43ab832717b1 0x13f445e80b30062))) (q (q (w 0x5bc00c8445014e 0x10b400f801a8063 0x29a04ec74f0f92 0x187400d40b38222) (w 0x2cc3b08071085a 0x27429d8579014e 0x6e053816f0062 0x2efc01581710cf5)) (q (w 0x78c0b584710b42 0x1c421681cd03a2 0x6c39e87470346 0x8c29d859d013a) (w 0x5bc00c8445014e 0xcf4339401b8062 0xae27e88bd16f6 0xc600d82b10045)))) (q (q (q (w 0x19ca04ec2ad16b9 0x1c419e8353033a 0xc9c0538023055e 0x4f40a0802a8167) (w 0x167427e88bd0166 0x2744d388650a76 0x29c22280190036 0x114c005402b8046)) (q (w 0x73c0b5846d0b42 0x2f2c58f409d83c6 0x298c13288a90df6 0x2ce156809d05b2) (w 0x2cc21687c50241 0xabc05382ad00e2 0x10b434340b38046 0x2cc0a080010d0a))) (q (q (w 0xac29d859d0046 0x64222801b0062 0xaf419e86dc8037 0x13f43fb88bd0046) (w 0x5b403781d08057 0x25ec2538557021e 0x186401588051526 0x221c24a843b0c2e)) (q (w 0x1f7c3a98459064e 0x1db40d187130f4a 0x22f443980a70fee 0x14ec2ce84fd1246) (w 0xac09c87cc8057 0x29c00d87530032 0x13f445e833c8057 0xabc36e87f70063)))))) (q (q (q (q (q (w 0x10b400f87bc8167 0x1d4c05380b30f9a 0x6e011801b0056 0x1fec3fa83170ff1) (w 0x2ce18b89588057 0x804302855f0545 0x1b7c480810d067a 0xaf405987550ede)) (q (w 0x150c29f802b014e 0x2ce00d83eb0046 0x2b3c460829310a1 0x11641f5842f0166) (w 0x8c00d853f0032 0xaf454d857e8167 0x68c1008021019a 0x1f2c3b5842d00e2))) (q (q (w 0x18fa087c3170ea2 0x33415e86df01fe 0x2404038842d0042 0x43c3aa876f0f9e) (w 0x150c29f802b014e 0x2ce011801b0166 0x1ebc56781271001 0xc5c401410f8a7e)) (q (w 0x150c08780b30ffa 0x6c00c84450046 0x6c158810e8167 0x8c22280190166) (w 0x2dac1ef88468033 0x6e14983170b0a 0x2092032c2bb00c9 0x1c439d40b3878a)))) (q (q (q (w 0x1c439d8672821f 0x2ffc03241118d1e 0x13f443982bd00cb 0x1c40bb412787d6) (w 0x2d9a09cc7690db2 0x2e0c3aa416d80e2 0x21ec2d680b316fa 0x5b60b6876082df)) (q (w 0x13840b78021085a 0x15e40bf82650ac2 0xaf432a853b0b3a 0xe64010416f8036) (w 0x14ec2bc816d085a 0x5bc0a0817180e2 0x1b6a093c127057a 0x5be27e88bd067a))) (q (q (w 0x8c05381270031 0xaf40bb86de824f 0x1c40e8859b0aba 0x5d43b787f91202) (w 0x49c46a85431196 0x6405380230036 0x49e15d81fa8037 0x2720bfc2bb1661)) (q (w 0xb6415d809d80e2 0x2ce0598b1e833b 0x994146856109c2 0xc5c0538021033a) (w 0x67629d859d0046 0x674216806502d9 0x13f429d88730af2 0x6400d82bd014e))))) (q (q (q (q (w 0x4440b840658046 0x1940cec1410223 0x19601180a7057a 0x1920cec13d0339) (w 0x2ca032c02302fe 0x8404e82d904ca 0x4e40b7816d085a 0x8c29d859d0af2)) (q (w 0x640fd84e1014e 0xaf415d81fb09e6 0x19400d80190046 0x8c032806b02fe) (w 0x19615d8b1e8037 0x13cc093409d862e 0x150c0bf809d11be 0xac400c80230036))) (q (q (w 0x8bc26d401b8046 0x7f40b9409d89ee 0x78c053809d07ce 0x19542b48b30813b) (w 0xa4c4708a63013a 0x1424486881a813b 0x8bc11e84da8167 0x49c0598b5c824f)) (q (w 0x14220b9c6550167 0x293c09384531426 0xeec1d880f0839b 0xae408880a683a3) (w 0x7c40b981cd1662 0x27400d80a705b2 0x284a088c0230032 0x2cc4283856108ae)))) (q (q (q (w 0x274088828d02e7 0x27600d80190046 0x44634b89ad0ce5 0x29c011819d0139) (w 0x13dc60a8126813b 0x14fc56782930e3a 0x6c00c8023013a 0xa4c4708504813b)) (q (w 0x676011809d0572 0x277a0e6c07d0691 0xfe40e680ed0172 0xd54530842f07fa) (w 0x137417580210782 0x49c0fa88a50a42 0xb1c27b822f0476 0x12d44708019033a))) (q (q (w 0x274011829314c6 0x14fc400419d8036 0x2ce59880b2839b 0x5ce15c817305b1) (w 0x7d601182b90165 0x5f40d18a9b178d 0x29c29d85790272 0x7d421783eb039a)) (q (w 0x7340ce8019014e 0x2ca0bec01b013a 0x1fd2059c2b9039a 0x5b20fac76b0346) (w 0x14ec2bc813902de 0x6740be842d0166 0x73400c80a70046 0x1dc2059c01b013a)))))))) (q (q (q (q (q (w 0x1ac0594139907e 0x278a035c023013a 0x204a04ec2fd08a6 0x238453181f1055a) (w 0x2d82059c0230526 0x274509416f9426 0xab40598b310a12 0x10b437d40b38046)) (q (w 0x4f4584817d8242 0x2cc15682d50002 0x1ac00d80190046 0x6763ee816e8167) (w 0x284c26f83ff0555 0xab42178b3113ae 0x4820fec29311c2 0x238415781fd085a))) (q (q (w 0x6720fec2ad0526 0x1ac05981fd055a 0x6601180190036 0x16ea00dc3c1077d) (w 0x3fc36a406b81fe 0x7e412f80d1089a 0x2ce0b482a1053a 0x2cc2df887f15f9)) (q (w 0xaf45ae881b0346 0xa1c16c81e30576 0x5a400a844c8167 0x1b1c455875e833b) (w 0x6720d3c0a7034e 0xa1c58481fd8576 0x29a0ffc0190046 0x1ac36f42298ae6)))) (q (q (q (w 0x78c11485430ede 0xaf418b868f03fe 0x2cc0a08071050e 0x1a4401180a70032) (w 0x29c00c80b30282 0x504421406b8046 0x2cac11782c68167 0x4f4035868f034e)) (q (w 0xa1c05982d900e2 0x69e05380230032 0x3fc0fc895b0539 0x1dc437088630346) (w 0x150c29f8acf0056 0xb6409e8071034e 0x64143806b014e 0x2e446d41a78046))) (q (q (w 0x17ec12d816b03ff 0x6740f180a705aa 0x69c03580b3013a 0x69e0118019050e) (w 0xae4114c7dd0339 0x7fc57f4243850e 0x90c16385fb02d6 0x29c0a082d903c6)) (q (w 0x1ac0118019050e 0x68c0c6406b834e 0x15d443f857110e6 0x69c0358690831b) (w 0x274156819c80d7 0x8c00c82b1050e 0xab4114409d80d6 0x64035809d050e))))) (q (q (q (q (w 0x115458b40198046 0x12b40bf8b1680d7 0x4452785d8813b 0x12ec44c800b002a) (w 0x2c5c29f81a788aa 0xae45258b310e3a 0x19ca0ffc1e3014e 0x1c429d81711302)) (q (w 0x2cc03881ff02e3 0x6404e82d9014e 0x2740598a710046 0x176a0ffc0230032) (w 0x237c0fd80ff17ce 0x2c26a80150022 0x2c5c22a854f0a66 0xf9c0b4817f1036))) (q (q (w 0x6401182bb057a 0x11544eb422983fe 0x2cc458b89c10487 0x1d4454d8b96848b) (w 0x91401082b9039a 0x8a40ff80230032 0x1d5c5f3880484a7 0xc9424f84a50a5e)) (q (w 0x4345e383f50332 0x208432c88370c06 0x1d6c3b180e684b3 0x5b412c873d0dd6) (w 0x74426e88370aba 0x8f4117823b1566 0x91421681cd0572 0x8c053801904a6)))) (q (q (q (w 0x23f2073c22903fe 0x4f40b841ff85aa 0x8c07380a70282 0x50400c81ff14e2) (w 0x289a0ffc02301ce 0x1154299801503f6 0x8a615d817f162e 0x39c0a081ff0d21)) (q (w 0x208448840e78046 0x5cc38e8bd3165e 0x5ce31e828d0526 0x7fe0a081f11612) (w 0x2c241498acf02e5 0xa4c567817082e7 0x2b3c0ff8173027a 0x39c04e80a70526))) (q (q (w 0x2c5a0b8c0230032 0x78c1f38b31034e 0xa34053807102e2 0x39c149809d159e) (w 0x6920b8c0230032 0xf9c58b8be708aa 0xaf40bf82291036 0x237c1468019048a)) (q (w 0x8c073829302e2 0x128c2008bfc81cf 0xabc4eb8a130242 0x7c41568b091662) (w 0x2e3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1135009921240342615),(1,188022327369750),(2,14794586003383372562438),(5,15302295687),(8,15302295691),(10,15302295699),(12,15704899737),(13,968389381894357081),(15,70374583099439),(16,117660227911766),(17,12886327449),(21,1053948423999258730),(23,1035927981665935530),(24,70375925571613),(26,128106460790951),(31,8596975459854200217740),(33,37782621509041917975085085),(35,122406174399872410482499590),(39,6494024117452704669832),(40,66195846802871445708161179),(44,129207784136843),(50,139104865493112),(53,1058471821681574062),(64,16174678125),(70,14351864157160289263626),(72,139102583791702),(75,282270278373146871828672757766),(77,117660630597718),(78,9335137998012799205550),(82,116009685147786),(83,1425454),(85,11585037213481465954351),(86,14315051732156224282642),(89,1085473625417654417),(90,76473450479740094625972418),(91,9187577560622870315190),(115,102266796621977),(135,58829979377693),(136,1134992877669056600),(137,3288653839),(139,1837523629790421058),(144,1026940574358732956),(147,16309305525),(156,10552672619530864517134),(162,80273610948643),(167,873790146729820294),(168,873792345753075846),(169,873796743799586950),(170,124804368777350),(171,1121523314298642585),(172,15089733908562725429254),(174,8120705079),(177,14905419600110310195234),(178,873797843311214726),(180,1597620),(182,10552519497145681395759),(183,1135043461848531124),(184,1085496715766096017),(187,157234122432526),(189,8966153550553824026798),(190,1026923531458543702),(191,16980402369),(195,1040432681274515591),(196,8523413684433464967302),(197,126456052433063),(198,86747216783386328040857614),(199,126456052375686),(200,108203104088588605979025455),(206,125356675096756),(207,576519582752784426),(208,1121528813870317752),(212,4722884453457749278807),(213,1121499123901980851),(214,138551350534192),(219,102266259726474),(220,128654538793098),(221,128655344099466),(222,1053944579064422538),(224,856689267492560266756656152582),(226,981902378725490711),(230,16913399937),(232,7933050312382290796692),(249,864776896603971648),(250,1080992565912002603),(253,9003105606937009897652),(254,1139536063003820215),(259,14757656497436332810258),(260,105559156768832),(261,138553096011869),(266,1099011913835520147),(270,1094477525197996179),(271,837769598330101906),(272,8929066404872709161106),(273,73148498426727470214791335),(277,14020966716625669070901),(289,15906275499),(290,9298240006265282920622),(294,247613397734550942488524611618),(319,1515585),(330,75264635255001721230229656),(340,100065222516759),(353,9150639005139001606187),(374,220458792943682),(391,126458200129735),(392,120409946644614),(393,126457260597382),(394,126458200121478),(395,139104932995265),(399,1441222257623441463),(404,30226503176130747173060614),(407,235851351547918),(409,32342381650910975959195695),(410,1121529912375042229),(412,1062978719844090060),(413,128656552321162),(414,190222692999197),(419,1094492919233421465),(421,1121529913448792245),(427,19194404878),(434,126042102344548467646095419),(436,12470512453668838203410),(441,8486322025807343607942),(446,1089990970819895442),(450,2332724718724998208199602370330630),(454,132504641470601),(465,576511335945920538),(473,1094498968963268755),(474,119861331779735),(478,1121528813870309527),(488,36271464338121268625162264),(496,136354006221005),(498,136354006220952),(499,12215287862),(509,29058351118),(522,37480390175752495332605980),(523,1139544312226996437),(524,108207752650071433206439983),(526,1121529912375025817),(528,9335079443521531822237),(532,138553297944732),(533,8892357585753643434160),(542,8523269561548874842287),(545,16242229475),(546,16242262243),(557,1558304301117038651),(563,13872496536164938293303),(571,197919140266024),(577,136355549880550),(578,64684283546847403920375894),(579,136355080093896),(587,8966176093294126874824),(592,129207784546474),(596,4021867644610402598956),(603,138554371817693),(604,138554573168844),(607,14351864159359312551942),(612,132506990485703),(613,1612345298024849446),(614,576524531696156754),(617,9150404801458388541468),(618,125356406439964),(626,113643749955256794804297784),(628,7158165463545855164550),(630,13724918087124272185396),(631,846853145309220565352855535686),(632,921139219441970303187357696050),(638,3408000),(639,66195846789364493908664454),(642,16107995316),(651,4722911482202406191160),(653,1135035763588415581),(659,2268364313928764102659209483786189091001734963285124137044),(667,139104395960496),(669,3539072),(676,14351864145614343323654),(677,1121528813870129327),(678,14499438098204019736582),(680,14315123789751604543522),(681,990912328102002771),(682,15089733908562725388294),(683,15089887040847405711394),(684,4612231017210392805401),(685,211692274780913678),(686,3514655),(687,3547451),(689,10589552595780158595164),(691,129205704016046),(693,157788509274200),(694,3514653),(695,3383583),(699,8590147598),(700,3547423),(701,123623216985055448724119566),(702,96768768655375),(704,864759302471499804),(706,1139547611231617208),(707,1085496717511073962),(708,157236001628185),(709,73753441131996094210474075),(710,1139544311555612853),(712,7158165463547868733606),(713,117660294815830),(714,267427390867211961919565250574),(716,396364600662237198),(718,3547439),(720,1040455773099180166),(721,138554908754137),(723,132506990272657),(724,8412557571359134392470),(726,3449143),(729,3547447),(731,1612380482799722566),(732,963872585308356635),(737,9335174030110165246157),(738,80273610948675),(743,3547457),(744,576491542320398358),(746,222657816199234),(747,80273610948709),(748,1035908187906162790),(749,1089951383434608754),(750,224307083640898),(751,1765467134794194950),(755,995415378108162204),(756,3514703),(757,3187027),(760,3383639),(761,950360688727310483),(763,3514711),(765,12282405030),(766,61057026490673648194666635),(767,157236270161967),(769,3514715),(771,563013731270271032),(772,131951194357894),(774,391843957598208026),(776,3514721),(777,702641815480746012),(781,3449191),(782,157236001693710),(786,4427745561524495204404),(789,896376796195283413657660768326),(790,11437445227251558137903),(791,3948044635120968810538),(794,132506721984657),(795,31738066351063605577056290),(796,1116972981198831736),(797,1121529913046130869),(798,138550948864156),(800,3449203),(802,13761568335255637671942),(803,247614909666593205572736204806),(804,1053922586415644778),(806,1121529912375124149),(807,133056746094706),(808,1121530462130856117),(810,15705358563),(811,4722776358269995270214),(813,70377133670492),(814,1396163716999209010),(815,138554371817676),(816,8043744255183340355613),(817,8590467120),(819,8560329705974331408578),(820,1121530463808970968),(822,626472924476854024459007885506),(823,265742617940303897),(827,1117025214175707312),(846,684627416971264024),(847,1026942225639629000),(856,12080840728),(864,1414180314733232157),(865,1121529913046376658),(870,1026927379749429394),(882,136905372827879),(884,106115288473654),(886,837749804301860922),(888,864771402066083904),(890,950329897300746299),(891,2842752),(893,14362771542),(895,981864992377716826),(898,576519582350270546),(900,132505983885488),(902,102266796662930),(904,299613227610234528381664591906),(906,70377133736027),(908,8633918497494601515146),(910,16912908412),(911,972895731106103367),(915,1089990971155439762),(918,9335169527061703000269),(919,12618090910408166268950),(920,12618090910408166268998),(921,960671696029278924051612762146),(922,190769227186202),(924,1085496717980950733),(925,58829979230222),(971,2629760),(1002,15436513382),(1028,2629919),(1029,1121523862913130525),(1030,157236270161942),(1032,3449209),(1033,15302295696),(1034,1094503917638443206),(1035,8412692696941886718105),(1037,12483723322),(1039,2892063),(1040,3383424),(1041,38690090808156164995727385),(1042,576527280542253112),(1043,2891904),(1044,110025605586145804856934443),(1045,3481959),(1046,4722884455657577693222),(1047,576527280542384184),(1048,1058448728514674830),(1049,828762948495417479),(1050,131956026343517),(1051,3506304),(1052,2351232),(1053,125357278863499),(1054,108205613165563492789141574),(1055,157236270161934),(1058,11437526296992653131814),(1059,131957033582792),(1060,109962371203209),(1061,157233853964302),(1062,837771247731761298),(1063,132503232184495),(1064,1121523864993988761),(1065,1139547611231568050),(1066,1139543212648317130),(1069,213311967363138),(1070,4722929499351238279256),(1071,1121530463808848073),(1072,963850593868234838),(1073,75264524425910794151272601),(1074,3481935),(1076,9187564043219535364161),(1077,576529479565672540),(1078,3383643),(1079,4722780864069048614938),(1080,2842939),(1081,3416379),(1083,105565599572026),(1084,1134987379708313724),(1085,3440768),(1086,1040432131049119914),(1088,316949224343213723158590046230),(1089,2629943),(1090,38688024552122086167093270),(1092,16980418780),(1093,3449175),(1094,2810143),(1095,972895730300797011),(1096,222849156487367541195838472207),(1097,819735405792378934),(1098,132506654941360),(1099,576486593645559822),(1100,4722830383871055749134),(1101,9150548936445525671993),(1102,1040432131183337622),(1103,9335079443522806939842),(1104,1117010367546597430),(1105,3416445),(1106,1121530462063755417),(1107,1121496924475826326),(1108,869297544836096124),(1110,133606032556210),(1111,50583440990256),(1112,1058448728581857446),(1114,1062978718233223343),(1115,4243016879570600378390),(1116,1139547611231699122),(1118,3416411),(1119,136352327803005),(1120,1135044010932404326),(1121,2744607),(1122,1121524414682021974),(1124,16644571265),(1126,1044962120432017583),(1127,1040432130981970062),(1128,15503745190),(1129,66196252509633430609363084),(1131,16309330130),(1132,842269899086766219),(1133,26391433494550),(1134,8590114830),(1135,16644964481),(1136,16711983288),(1137,842274297670213779),(1138,132505715417264),(1139,1035945574924869696),(1144,16443539635),(1145,16616688732438838669006218255830958086),(1146,157239760052279),(1150,139104396075184),(1151,1116998270905163831),(1153,114857140314786375599358009),(1161,1139543212648317098),(1162,1139543212648267957),(1163,1116999922856960055),(1164,13651108582383788974135),(1165,3481963),(1166,139104060407989),(1167,1414193508872806426),(1168,981884782714224694),(1169,3416427),(1170,56221544654215406439940154),(1172,132506990731465),(1174,108208048433055081740124230),(1176,136904768422069),(1178,9150670557827942875336),(1179,10589516532345838510105),(1180,113643749955257344492765209),(1181,75264635363109006095352008),(1182,1914089222441615402),(1184,106115020226720),(1185,9298280542513307254996),(1186,1094477526070542490),(1187,12765561280206010277917),(1188,8670811983992216232071),(1189,16913006721),(1190,133605831188693),(1191,8590147606),(1192,576493191252230170),(1193,157236001456153),(1194,1094498968359362743),(1195,828762948898046099),(1198,563016481593032760),(1199,8590688344),(1200,576511335945879578),(1201,1837523629521952834),(1202,68725584314442),(1203,1099011915513651410),(1204,157783878352922),(1205,175930249584696),(1206,1085494518957547718),(1207,136905372786864),(1208,113650834045416353091297305),(1209,1558304301117038621),(1210,76171514199766513923948765),(1211,157234122432534),(1212,47833453641753),(1213,1558314196654440474),(1215,8590319642),(1217,1099011914909311159),(1218,1116992773347090489),(1219,117659959230487),(1220,1058448728716075162),(1221,19194372122),(1222,576509136654090295),(1223,68727597654041),(1224,1121530462130856089),(1225,15571148995),(1226,1121523865061171353),(1227,396364600662482970),(1229,9597616150),(1231,14832107608),(1232,1035929081647349934),(1233,576509136654090262),(1234,576517383058546710),(1235,3473536),(1236,70374851567638),(1238,70377133506589),(1239,1121529911972389045),(1240,157236001693722),(1241,66524816007216),(1242,1116992769119141913),(1243,15089733922307694616582),(1244,1558296054712582203),(1245,1085494518957662409),(1246,9298276039463033012434),(1247,108816532174561988607492166),(1248,1135039063265132714),(1249,1139543212648358089),(1250,8389353560),(1251,13208954254035520340038),(1252,14563672156),(1253,1441220608355999797),(1254,70372704010266),(1256,972895731106496535),(1257,101167352135815),(1258,1121530462130938039),(1259,15302295723),(1260,8389140528),(1261,23286988814),(1262,1540287703315832914),(1264,133605831123122),(1266,123623216985055448723996682),(1267,113652309276035493841911896),(1268,576519582350270493),(1270,238052857880624),(1271,576529478961553437),(1272,175930249584688),(1273,70373106712624),(1274,12507189738243388162054),(1275,532528),(1276,134156726722611),(1277,4722780864068108902429),(1278,75264635322574957228515506),(1279,157233853972505),(1281,15089733908562725429258),(1282,122105197422654854925770786),(1283,70372435378201),(1284,1540279456910983183),(1286,8590467128),(1288,70376865103897),(1289,15302295731),(1291,102816485294234),(1292,1292601818639646749),(1293,1062978719844114637),(1294,623996742240588306150480822446),(1295,1139544311555875029),(1296,3506241),(1297,1974501),(1298,4206308056053152636946),(1300,1139544311555596466),(1301,1585337445967921181),(1302,950329897300754523),(1303,792729752825897095),(1304,9187505488733838868674),(1305,73450951463264434129682626),(1306,601709892008019875145216262338),(1307,1139543212648243401),(1308,1121529911972421813),(1309,576529479901085761),(1310,138554573152451),(1311,8633913992245169733770),(1312,1058470171877130378),(1313,1094477526137757862),(1314,8412710713539151020189),(1315,2150183021712667094620374800023562),(1318,132506990420113),(1320,1139544862318362829),(1321,8929061901822569136274),(1322,125356406603951),(1323,139102583742550),(1325,1121529913046163637),(1326,1540294300318351379),(1328,9187505488733100589209),(1329,1121502421899804825),(1330,106115422928950),(1332,74962293182703810289180872),(1333,157236269916174),(1335,132506990420143),(1336,16912613505),(1337,1896072624640639014),(1338,1121530459982921820),(1340,4685796227187843842207020426387478),(1341,873796744135131270),(1342,8966135548799832473746),(1343,8929066404873044705419),(1344,1040432681274695830),(1345,7158124910807975280774),(1346,8670987639222433071242),(1348,15369437304),(1349,11879292993),(1350,11437499272096421175334),(1351,29922832695026112912244742),(1352,1121528813870399654),(1355,9335174031210079281335),(1356,136905372827849),(1357,131953878859803),(1358,8590319638),(1359,106394770402078996147732567),(1360,12886376512),(1361,138548934844507),(1362,1116978479696125980),(1363,1117012564556595289),(1364,833266548525547670),(1365,837755298839748666),(1367,968374537145409671),(1368,8120926233),(1369,138553096110173),(1370,8486321992267675230262),(1371,8670987648018593210506),(1372,1058470170803527855),(1374,128102769434758),(1375,1121524412534538294),(1376,1053944579198673062),(1377,1121528814205984944),(1378,6174736449),(1379,139104932921525),(1380,1558304301117038618),(1381,1135043456009371735),(1382,72846525446946367144100034),(1383,16913465473),(1384,1121502422369714342),(1385,1121523865061171383),(1387,136353804386393),(1388,1103483076057931942),(1389,1089954680358510679),(1390,96768768655499),(1391,8929061902373466046630),(1394,70374851321870),(1397,1425423),(1398,9187577548526832779416),(1399,21475369016),(1400,73146875099735434166681735),(1401,132506721837201),(1403,1089954680828477532),(1405,96768767614991),(1406,166029477404714),(1407,101167352160406),(1408,1058471821681836236),(1409,129207986045146),(1410,15772459226),(1411,869296445190422574),(1412,16175112368),(1413,1135033558256771143),(1414,70374583033881),(1415,75264635363083714307678375),(1417,75264635363083714307678358),(1418,1139547609419391129),(1419,1062978719843827886),(1420,9187523484988258820246),(1421,1026927379749396622),(1422,125356406595726),(1423,16644472952),(1424,9298249001915302977622),(1425,1630361895557619754),(1426,1085473625619169455),(1427,1026926830463353007),(1429,968375087236792473),(1430,76171477315281164759933111),(1432,1859764),(1433,125356876423347),(1434,8412589094906520223878),(1435,1135040163111444597),(1436,9150566931049000927325),(1437,9150404784419448447030),(1438,15089733908563463725062),(1439,123615100178949695544115210),(1440,1932092074401251350),(1441,1085463728873414798),(1442,1026923531659985050),(1443,37480390175752495265497116),(1444,842270998262898835),(1446,1026923531659845782),(1447,10588949062300115591190),(1448,824254950485901447),(1449,968375087236792467),(1450,1040432681274720431),(1452,136904432885943),(1453,70373710807054),(1454,15704948842),(1455,8412539554211376054410),(1457,139104126894186),(1458,119857236893723),(1459,1288149350664855566),(1460,9187564043226314096814),(1462,8486484121854260568154),(1463,8633913992795529732231),(1464,837755298705260571),(1465,8486186851289478258711),(1468,16241819762),(1471,183623408468015),(1473,1396163716999208998),(1474,11879317569),(1476,1360181098931675174),(1478,1441222253865263129),(1479,7932973744041330139274),(1480,134703060787329),(1481,97309933486102),(1482,19193520150),(1484,19193520154),(1485,8389140536),(1486,1837523629790216221),(1487,16711983320),(1489,1450049),(1490,138555110088899),(1491,1099011913835569335),(1492,3394610777814538207258),(1493,29058670648),(1494,1824026575273435202),(1495,175929981149209),(1496,1837537374155546690),(1497,1058470171944239243),(1498,1053962168162811971),(1499,6863017558368784269427),(1501,1058442681200525451),(1502,1914089222441812010),(1503,1040455773099180175),(1504,963856090553622614),(1507,70372703944730),(1508,1121530463808970936),(1511,132506923409584),(1513,129758144528564),(1514,15680817926927519858730),(1517,532536),(1518,1558295504352665629),(1519,96768768688143),(1520,75264192587193745604542617),(1521,2028461338780137905954537292816390),(1525,1116992772810219577),(1528,172629432950834),(1530,139103523266714),(1531,1062978719373934731),(1535,139103590629532),(1536,125356876398746),(1538,69521204589670402100478086),(1540,98414881103898),(1544,21475369008),(1547,1139543212648333492),(1548,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082629 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x415782ad02f9 0x647e8b0905b2 0x2b3c374801f02f9 0x23f40008293051a) (w 0x202a000cb09055e 0x2f4c26a871d0976 0xc5c47082af055a 0xac4073401f8002)) (q (w 0x2c0c09041738046 0x207c54f41219662 0x48421686fb0c3a 0x5cc56782ad14ca) (w 0x5c403882af003e 0x8c053801901ce 0x290458189d6803f 0xb4c00f41719662))) (q (q (w 0x8c05380190002 0x1f744eb400181ce 0xac41568b311382 0x407380230032) (w 0x2cc40358a128003 0x2372035c22f003f 0x1c416c8863159e 0x97c05c809d014e)) (q (w 0x64000828700d6 0x2e40b58b930046 0xa1c035825f04ba 0x8c00c8001014e) (w 0x2c5c22a819c80d7 0x29a04ec2bb02fe 0x97c05c81e311b6 0x9142fd822f02d6)))) (q (q (q (w 0x640008287013a 0x53a073c06b0046 0x97c12e89d301a2 0x504035869082e7) (w 0x414380e705b2 0xa944d0406b8046 0x11542168667093a 0x5a409082f908a6)) (q (w 0xabc156819d1662 0x4143801900d6 0x2c37f40018046 0x141200cc0150022) (w 0x16e45cc40238fba 0x2d740c6858880d7 0x27440d86b100e2 0x415882bb0122))) (q (q (w 0x2c34358409d838e 0xa040e380010122 0x1cec37f4091813a 0x2c03881710c92) (w 0xa0426a80150022 0x7f4048842d17fe 0x246048842d17fe 0x1dba00cc7c50031)) (q (w 0xf3c338409d879e 0x242073c4350d2a 0x20fc3ac4091857a 0x1ddc21682b30ef2) (w 0x1a9441c81218b12 0x404881a580e2 0x69e0488aa1038e 0x20e42c48a6b0411))))) (q (q (q (q (w 0x1a9403881a70d92 0x24604881c70002 0x201a0d3c68b1025 0x1a8a0fec6bd079e) (w 0x12a4297409d813a 0xc9c22783890336 0x1c545e3865905be 0x274086882113f6)) (q (w 0x71c0008aa503fa 0x1af20cdc3eb1566 0x10b455341ff8b12 0x10b4035420995ae) (w 0x2f043e0406b82da 0x1aa114cab3085a 0x8a421a86150af2 0x104c2c4869880d7))) (q (q (w 0x20e40e3800103fe 0x10fc4d041ff886a 0x1f02122c63b0422 0x4ca129c6bd078e) (w 0x1bea12cc6050af2 0x64358842d0b12 0x100c58b833a84b7 0xe3c00780a10972)) (q (w 0x10bc06f8aed05f6 0x2f2423f83b707c6 0x274c4ea851f08ca 0x8f42fd825f1342) (w 0x4470819d045e 0x7fc03540a1838e 0x1ae0e380010412 0x1ac551819b0869)))) (q (q (q (w 0x96a035c2b9104e 0x2c5c5ae818d107e 0x2cc440d845500e2 0x28403581c7033a) (w 0x1f82035c1c70002 0x260c20983cf10ba 0x2cc422b86d51512 0xabc0ce871d0d62)) (q (w 0x71c000806b055a 0x28641c825a80d7 0x284204856b0bfd 0x1ac440d8b1f079e) (w 0x37e0e380010e3a 0x2de42ac84090141 0x1ac45988b1f165a 0xa0414480df0e3a))) (q (q (w 0x71c000806b04ca 0x28609f82d880d7 0x4048806b0349 0x1ac55082c5038e) (w 0xacc36440df8122 0x15ac2c4419b8826 0x1a942168777078e 0x1b220d2c1c70002)) (q (w 0x1e1a090c12114d6 0x10d41e083cf0ca2 0x1c4090856f0c16 0x8f40cd81a50ef2) (w 0x24403586a50f12 0x1ac55081c70002 0x284a035c0df0122 0xae400c40919512)))))) (q (q (q (q (q (w 0x48650988b881bf 0x39a0cdc4ad162d 0x4e43e841a58416 0x1dc408687d083ff) (w 0x96e17d83e88417 0x1b7a134c05f0109 0x1c5c3f188070086 0x2bfa138c76f0f52)) (q (w 0x68c3fd429b8502 0xb2c03542a38ee2 0xb5615e8426858b 0x440b4800b1669) (w 0xc1e555876085b7 0xc2e00a814f15a1 0x1b1c18dc1010ec1 0xcae0688956864b))) (q (q (w 0x1eea19dc47b15a5 0x7a1acc7ff078a 0x2b7a00fc9a10422 0x1b42111c9a10446) (w 0x1a521adc977101a 0xf044cf43678282 0xdee36a84d486f3 0xe6635183c70ebd)) (q (w 0xe7634c83c70d9d 0x23ca1e9c2851631 0x14fc38a43d58296 0xfbe29f856287b3) (w 0xd921fccb090855 0x2cdc49c43658a7e 0x10ae35b87ff0f76 0x25da219c0710b31)))) (q (q (q (w 0xba426c443b8182 0x111e1568b788883 0x24400580110615 0x238428582ad02d2) (w 0xc3c540918512 0x540a785a08617 0x11360b4800b0022 0x81a230c3c50ebd)) (q (w 0xab40114005800a 0x60c468843c840f 0xf61c6803c88eb 0x213a1c6c1eb0d21) (w 0x11e605381ed1282 0x2b02245c3c50f81 0xb14053448d8306 0x129e15c8ab2892b))) (q (q (w 0x2aa254c28705b1 0xaec01140ab83f2 0x1bec1e28b1e8957 0x12e6230876e896b) (w 0x37406d82571249 0x95e4bb86d681bb 0x2eea26ac21716a5 0x9f434e44eb80e6)) (q (w 0x1cc13445058de2 0x121606c848484d3 0x3b2283c27d17b5 0x2eca284c0af0276) (w 0xdac26e450d8366 0x6c410b82aa86d7 0x7ce0f987788a1f 0x11a049c0931399))))) (q (q (q (q (w 0x6fc09a8163003a 0x2f1c2ae827704f6 0x20dc4a789f717b6 0x58e10d83b2808f) (w 0x2d0a13bc2b71009 0xb9c0a9427b80e6 0x143c0d882ab0946 0x144450282d082a7)) (q (w 0x10244e5852d0baa 0xf2c41086590b8e 0x143e09d80f08767 0x2d1a054c0a90be5) (w 0x10e4591451185c2 0x153e4a684248a67 0xe12134c1ef04d1 0x21cc1b2436186c2))) (q (q (w 0xe160168a3e86cb 0xdaa2acc1af0555 0xc64189436b89f2 0xcfc1a1849a8627) (w 0x1f743d183008ac3 0xba400b8a7c8ac7 0x12b419c456985d6 0x15ce47f873e8ad7)) (q (w 0x2b222bac53d1001 0x14f4081857f8dee 0x1de436487810f12 0x1ffa2c1c7870eb2) (w 0x4341f9458f8a7a 0x1e1c4c786a48b37 0x39e41380e68b4b 0x1dba2bfc10d0afd)))) (q (q (q (w 0x40c5d445ab92ea 0x16c605f89a88b5f 0x2c0222dc45b0f95 0xbdc21245b588a2) (w 0x13dc33445bb85ea 0x174e0ba88968b97 0x98c03a821b02a1 0x178e0f780808bc3)) (q (w 0x28cc21f83430a9d 0xe2411586248a9f 0xf644e285cf1146 0x26e21c4c53b09fa) (w 0x22f441f83d9869a 0x179629d84fd0af2 0x18064a585f3880a 0x13f45ed88a31205))) (q (q (w 0x1de451d87cf0c2f 0x18064a584050c02 0x186608687350b35 0x11e22f9c53f0be5) (w 0x4ae21482c50256 0x187e00480a31809 0x8bc30f812b043d 0x298c01f412b89ba)) (q (w 0xd0c0f8813f098a 0x1294526403f868a 0x13f4451852f0d0e 0x101430085f30a7e) (w 0x22f41ec81fe868b 0xa6429d84fd0af2 0x10144a584c58fa2 0x187c4264601868a))))))) (q (q (q (q (q (q (w 0x101456784c48c43 0xfc34b4629868a 0x253431fc4250c63 0x1fa421489750caa) (w 0x275431085208ca3 0x18861c8839b09ba 0x18a4328854f0c7e 0x10a42dd83450c02)) (q (w 0xdd410f43458532 0x18a65cf893a8c03 0x15c231fc5410f05 0x2ac26d465186ca) (w 0xccc30284370abe 0x2ae08683271592 0x136426d828f0c01 0x1f2a199c9d50a42))) (q (q (w 0x201a2f9c3450be6 0xd1440045758aea 0x14fc1bc43458be6 0xae45984379868a) (w 0x116e22d87f48be7 0x1fec32a8a2d1379 0x153c49a88008c03 0x101456287888ccb)) (q (w 0x19ae1a283790782 0x19943e8857f0ff5 0x16ec3f48405159e 0xe54212834306f2) (w 0x18c40e6457f868a 0x1094335857f098a 0xd141ca83790852 0x180c5ee4345880a)))) (q (q (q (w 0xde615083550b82 0x2b12262caa712bd 0x2d9a2bfc779154e 0x22f42ae83f5069a) (w 0x18c608684fd106e 0x19ae4648665880a 0x26a233cc1ef03bd 0xc34345c3bf0172)) (q (w 0x116c1aa8a230842 0xd1427e88bd0b36 0x1b5620288c90cd6 0x1a2a371c1ef1129) (w 0x136421085310992 0x166c22d83551446 0x1b5432a84fd117a 0x19ac4648345080a))) (q (q (w 0x235c1dc846a88b7 0x3ba1dcc45108a6 0x253a235c0af01a6 0x1e3c5b280470126) (w 0x11e3e786fd0f86 0x2245b7805f0dfd 0x7bc09d846b1582 0x1f2c34380010076)) (q (w 0x108414c895f154e 0x116c3e28779008e 0x11e1a284051192 0x10fc1a18a1f084d) (w 0xbd42f340939466 0x11ae256893488b7 0x180c05c888f0b35 0x1792298c8371352))))) (q (q (q (q (w 0x23f22f2c4051192 0x1a1c3e585e783de 0x10142f2857f0002 0x1e0a023c047068a) (w 0x8d4160457f8a8e 0x19ae14c85e58b0a 0x195426d822d1425 0x2e7c335842108fe)) (q (w 0x11c279851d0b0a 0x8d45e9447f868a 0x116c0498629095a 0x19ae2798b9f0b0a) (w 0xc642bf85310f95 0x11fc33584210902 0x11c2798b9f0a3a 0x20e2023c345080a))) (q (q (w 0xa643e7816d0a86 0x2ac015416d8c62 0x2ae2a187cf0a86 0x2d7223fc543163d) (w 0x1c41bd80190e76 0x14c64ed83f286f7 0x2b02161c5430585 0x87c05183bf08d2)) (q (w 0x109c4a6836b045e 0xdea051c1ed0e12 0x2ac0b6421f89f6 0x101405180a7043e) (w 0x137a051c2990a4a 0x28c32a8a7d0c3e 0x2aa051c45b0532 0x29c00080e7043e)))) (q (q (q (w 0x109c38481f103da 0x149420280a30722 0x11aa051c345008e 0x2ffc05180e78126) (w 0x1992051c45b068a 0x19943e5416d91be 0xd1415e80a311be 0x123432a40a3808e)) (q (w 0x7b43848427129a 0x87c05582c486f7 0xa64202837b014e 0xb12055c3450a4a) (w 0x39c055421f8a86 0x2ae22d834517fe 0xa1c1a38a1304bd 0x2ac0b640e781b2))) (q (q (w 0x2ac3e580470146 0x11c15e80a3008e 0x5fc19940a3868a 0xa6402380a309e6) (w 0x23244e44047868a 0x29a2051c405008e 0x2d2055c45b0126 0x2614168416d8b6a)) (q (w 0x2d421180aa8667 0x40f683f8868f 0xe5422d83e90146 0x237c4af437b808e) (w 0x11c1e0840506f6 0xd1415e80a286f7 0x15fc21a40a386f6 0x2fc44fc83f286f7)))))) (q (q (q (q (q (w 0x21b430a855f021a 0x1b941bd44698c16 0xec426c84690caa 0xe5421383430782) (w 0xd1402380a309e6 0x284c429437b880a 0xbf41bd82bb0762 0x28c1a28395084e)) (q (w 0x78c1fc437b808e 0x11c20283c1115e 0xfe61bd87cb0ef2 0xdec1fc83170f95) (w 0x18121bdc3450146 0xaf41f8877d1756 0x1f641aa8265064e 0x10843e288d711c2))) (q (q (w 0xf5c1a2840506f6 0x13721bdc0470146 0x126c598822f0762 0x109c1a1833f09e6) (w 0x28c1a2837b072a 0x5b42b143f1808e 0xf5c1bd83f10846 0xd1402383950146)) (q (w 0xbc41798424808f 0xba426c85350147 0x1e22023c04705d6 0x5b645f88070a8a) (w 0x27fa1a2c58f0ae9 0x1b7c3aa837b8202 0x9641f943d78d76 0x1f442a0877884b3)))) (q (q (q (w 0xfce03885d287e3 0xfa421282fd12e9 0x25d21f4c5bb072a 0x41c56443f9973e) (w 0x1c141e58603144a 0x1782234c9c51442 0x7640ef8add01ba 0x3760f78183087a)) (q (w 0x10141d084690b55 0x1d8c3b2894b098e 0x11c3b487590ee2 0x1a543448468891b) (w 0x10141d0867f0d1e 0x11a634b894b098e 0x11a62348a2312e9 0x28ba29aca3b0711))) (q (q (w 0x28ec5504563830a 0x252c202871d163e 0x12dc56185758566 0x10a4246846903de) (w 0x1de4434857488d3 0x101423487d10ec2 0x1c7a234c429008e 0xc9c382835306aa)) (q (w 0x12de1e58a24891b 0x1c2c3eb83b30ff1 0xf0443280b9091a 0x257c4d38a9d176a) (w 0x11a44a580a700e2 0x42d2448d880a 0x2892246c469091a 0x257c54e8381012a))))) (q (q (q (q (w 0x12343f387fb0e0a 0x252c26384050742 0xfa2234c469014e 0x11a41f4c3f907b6) (w 0x25d451d87ce87f3 0x1f143e8877907e2 0x29a21fcc40507f2 0x25342dd842505fa)) (q (w 0x1da2234c3f90caa 0x7bc33e448d8e0a 0x253402384250e12 0x2a0a2bac3f90caa) (w 0x2c00a801100ee 0x109417e870903de 0x19544a6857514b6 0xe222bac46907f2))) (q (q (w 0x10143b885410eb6 0x142c02384c70eb2 0x78c0d6438988d2 0x1dfc44c873e835b) (w 0x13040f181ad00e2 0x253421283431296 0x15d405383f90caa 0x4a40088718835b)) (q (w 0x109417e81ad0432 0x11a42ba838914b6 0xfe432a894d0852 0x1f442028a3a835b) (w 0xe263e783f10ef2 0x1d841c48a5b0031 0x11c1fc8655035a 0x10941bf8a24835b)))) (q (q (q (w 0x19f404c81f10e12 0x259427e88bd1592 0x1d8c26384050742 0x14f43b48327035a) (w 0x11c3b780470ee2 0xe2621481ad055e 0x109401fc03f0cf9 0xfe6461884a87e3)) (q (w 0x19544a682af07e1 0x10a4023838907d2 0xabc3b04389835a 0x10a40d680470712) (w 0xee4159816e835b 0x11c21481ad0ed6 0xe2651c8b3082df 0xee63b582b31661))) (q (q (w 0x109417e81291801 0x1dac1dc894d14b6 0x10a40b781ad008e 0x5be05f8b948253) (w 0xee61a284050919 0x1e0c3008bb50a69 0x6b41a284c7080a 0xabc0948655129a)) (q (w 0x6b421480470772 0x19544a689bd06aa 0x4a60d687cb0252 0x1e0a1a2c63f1001) (w 0xd1440089c90c2e 0xabc20281ad0252 0x6b421480470ed6 0x101451d87588253)))))))) (q (q (q (q (q (q (q (w 0x11c3b8876f0a7a 0xe6c1ca812a835b 0x10942dd854f0722 0x14f40d681ed0e12) (w 0x4a402387710ede 0x257a095c0470ed6 0x1d6c3b186eb0766 0x29c3b8853d0eb2)) (q (w 0x4ac023876f080a 0xd1642586a2835b 0x1cf405380710002 0x6b416288370aba) (w 0x1dbc29e812b014e 0x22d2095c0470ee2 0x1d420d6c343067e 0x171c3ff8783063e))) (q (q (w 0x284a0b6c16d1042 0xe441cd84dd0426 0x6b421285b5063f 0x92a1d9c12b0252) (w 0x21ec2d685d116e6 0x1a844da8ac48773 0x18b21dcc9850772 0xee43bf873f0ae6)) (q (w 0x13740fc887b0b5a 0x29a421283910736 0xecc20280a70002 0x4a42a78acf0b76) (w 0xee60958429055e 0x171c3c189850599 0xecc0008acf1042 0x10a409582af0772)))) (q (q (q (w 0xbf417f84248773 0xe441cd8ba685fb 0xeec0da8b5e85ff 0xcfc1a182fd093e) (w 0xbfc50e8ba7084a 0xfa610c81290a9e 0x4ac1d982fd0772 0x127c0f18b888257)) (q (w 0xece19f83430e12 0xee63f683f30ea1 0x1d6c3b885350eb1 0xe244a643f19296) (w 0xe260d684250722 0xe441cd8a390529 0x14ec2ce8afc852b 0x127c0cc870903c6))) (q (q (w 0xa542128343067e 0x275c24f43f39296 0x28c41d883431472 0x405383f30d3e) (w 0xfc417e85bb0712 0x131c02381290256 0xe6c31443f3880a 0xbf42dd84251462)) (q (w 0x6644a583b88737 0xcfc0d6849f014e 0xfc41f9839b0686 0x4ac02384c7080a) (w 0x18821cdc1290a9e 0x16ec09584251462 0xe6c17e81290a9e 0xee401f876a8773))))) (q (q (q (q (w 0xe6c0958429008e 0xfe214839b055e 0x11c1cdc3351035 0x26bc598849a8773) (w 0x1a7c51883b10686 0x4a42dd812b0772 0x5ea17ec03f05fa 0xcfc1a1849b16b2)) (q (w 0xbfc212817b835a 0x4a42a7812b05fa 0xc7c212403f807e 0x153c2dd87c514d2) (w 0x11c3b081290f96 0x11cc539412b807e 0x126c25e8597086e 0x1f2c19f83430766))) (q (q (w 0x1d840d6872b02ea 0xa541c4800085fb 0x1f1c17e84251462 0x1d843e281290a9e) (w 0x4ac01f8747008e 0xfc3b08429055e 0x5ec1f4412b808e 0xbfc21281ad0a9e)) (q (w 0x4a402387610256 0x12dc21a403f807e 0x182c3018ac90132 0x1dbc3828821106e) (w 0x1da43b184050742 0x19542c5412990ee 0x9b45d5412b8ed2 0xf6c21a86a30c2a)))) (q (q (q (w 0x1daa0bdc4050782 0x1d6439e817b0cd2 0x13cc09584f310ee 0x131c20288770252) (w 0x4a60238761007e 0x1da43b080310d8d 0xaf4023876f0a86 0x1daa095c03f0252)) (q (w 0x11c01f81ad862e 0x1daa094c1290256 0x11c01f87650156 0xe5430f870c8157) (w 0x2ac213839106d6 0x4a401f845b0126 0x4ae2f380008157 0x184421a809d0cfa))) (q (q (w 0x23f40f182d10b9a 0x1dac14ac76f0a86 0xfc202875904de 0x11c3b7873d0252) (w 0x4a415e80aa8253 0x5ec2f240ab807e 0x1daa094c8770eb2 0x1084518851d0902)) (q (w 0x1d94094817b8846 0x2ac0d684f30e7a 0x27a2055c03f008e 0x3142aa41298a8a) (w 0x3162ee806700da 0xbf605f81e31109 0xbfe50f8561084d 0x2ffc1d082b502f9)))))) (q (q (q (q (q (w 0xcfe01f80ab063f 0xcfa1a1c3b110a5 0x2ae01f80ab056e 0x1b1c3b481290edd) (w 0x11c3b084050eb2 0x78c03885948253 0x10dc05384a502d6 0x374494846f112a)) (q (w 0x37618689bb08fa 0x37432a858d1035 0xc9c3b587690cfa 0x1d8409484210ed2) (w 0x2ac01f80470eca 0x4a618f803e81bb 0xfc06e82b701ba 0x1dac3b2846a81bb))) (q (q (w 0x37401f845b0126 0x135c1df430d808e 0x9f435180d91656 0xd1c264833904ca) (w 0xfc20284ad052a 0x11c3b787650156 0xc3421184210ed6 0xfc02387650eb2)) (q (w 0xadc09440dd81ba 0x1b1a06ec03f01ba 0x182c436833d057a 0x150c073809d086a) (w 0x39e3b78765080a 0x29c3b584ad14dd 0xb2c3b7854300d6 0xfc3b080e70ed2)))) (q (q (q (w 0xac402380ab01ba 0x275a06ec03f01ba 0x1dac1e08b43066a 0x21b4031860b086a) (w 0x43c4b9873b014e 0x1b1a073c67d0eca 0x1da443b80e702f6 0x37427980ab080a)) (q (w 0x11c3b08765007e 0x108c518839a81cf 0x179c01f410f8eca 0x4a45ac801e8253) (w 0x374087809305fe 0x7e023803f0156 0x18a41d889af0581 0x116c049867d003e))) (q (q (w 0x2ac02380e7021e 0x7e01f80dd09e6 0x2d642c283b504bd 0x13cc54b8219174e) (w 0x24c0d6801e8127 0x11c01f80ab01ba 0x209405c801a803f 0x1dd448b85450ba2)) (q (w 0x5c4aa889305ca 0x137c0fc800d0026 0xbac17484d909c2 0x136427982d50f56) (w 0xbcc178875d0146 0x11c00f82eb05d2 0x2abc06d81508037 0x8d412f401f84c6))))) (q (q (q (q (w 0xb60168b50807f 0x2012023c54113dd 0x24e29f87fd062e 0x1102051c1dd014d) (w 0x10342d740ab85d6 0x376585843281b7 0xeba073c06d012d 0x8cc111410f911a)) (q (w 0xa2419d89d51342 0x5ee1478a548253 0x2dc20d6c3fb0bf1 0x1772111c133101a) (w 0x2b642904295879a 0x83c5a942c1850a 0xb5605d8554841f 0x2de217fc11b1689))) (q (q (w 0x222186c2d9051a 0x226030812d01d6 0x200a075c5451419 0xeaa049c5430126) (w 0x85c5a4431f8be2 0xcee0c184708673 0x10ba19fc28304bd 0x2f244644347823a)) (q (w 0xcb432243898afe 0xfd4278817906c6 0x180c320845f17ba 0x16fc2e085bd1056) (w 0x1e14100891f0872 0x142c3c08655024e 0x1dcc37785251192 0x1b2408182250efe)))) (q (q (q (w 0x1372196c94b057e 0x127c221819906f2 0x1de4081832d0936 0x1b24202889f0d3e) (w 0xafc117891d0a42 0x11cc550823d046a 0x232437284bd1532 0x15fc3ba877d1296)) (q (w 0x97c1db842e8207 0x148444f81030e7e 0x8d4117891d0eb2 0x2a6455082b5047a) (w 0x23243be87750afe 0x1482081c5471296 0x3fc306432d846a 0x3fc4bc43798402))) (q (q (w 0xafc3ac86c911ce 0x29843bb86a5056a 0x8d429083891462 0x12cc22a88c91722) (w 0x252c081857f0eea 0x40e2a38aa10a8e 0xe2608681010b01 0xcb21c8c35d07ed)) (q (w 0x295c04d43958a02 0x3045a789528737 0xed611a89d68767 0x1daa1dcc29113ad) (w 0x11ec4c943e98402 0x19fc4d9869487e3 0xfee4c2857287e7 0x199a206c20104a1))))))) (q (q (q (q (q (q (w 0xdc41cf44219326 0x1d821b8c23b02ca 0x20da1adc35b0446 0x8bc26e439f8206) (w 0xd441d74423847a 0x108a098c3f70262 0xe4043435186aa 0x24f44d3408780ea)) (q (w 0x10962048434875f 0xd2a213c2351261 0xab437d434b851e 0x10ce0d889128853) (w 0x82220c1950c6d 0xbf43bb445b94ae 0x5ac14784c30206 0x147c37d82910d56))) (q (q (w 0xbf63df847b08da 0x682234c2390df5 0x1d1417e84690b46 0xbf63dd87bf08b6) (w 0x78c0f689b30eed 0x20ba234c7bb0e8a 0x10a4235c50b1136 0x2c8423484c308e6)) (q (w 0x1eec01082fd0a7a 0x11aa17ec45b0f82 0x10a4010448d88e6 0x10e45ea89a68937) (w 0xbc0cc81b10f72 0x40c3db87bb0042 0x40c3bb8b850936 0xbf63de82fd0936)))) (q (q (q (w 0x1982234c4690f7d 0x1b3c4c4860700a2 0x164c11787771136 0x1f0459084690852) (w 0x8f45e487bf0f1a 0x1eec22186fb046a 0x8417e84450362 0x14601086fb056a)) (q (w 0x130a17ec1030919 0x2c8417e84699516 0x116c3e087bb0f7e 0x109a17ec49b0eee) (w 0x110c17e842788f6 0x11aa17ec6fb0f76 0xe401b446b9642 0x94413680b90d56))) (q (q (w 0x22c10188610496 0x79c0f28685151e 0x117c031806900de 0xc3c0c582250396) (w 0x120437d81750ba6 0x11ac3df88c508f6 0x1ef43dd874508e6 0x20ac29d85b30b3a)) (q (w 0x1ddc0288729134e 0x6d4214877708d2 0x1f043dd80210332 0x9344ec403788b6) (w 0x1bec180822506fe 0x11cc23587bf0902 0x1e2c3c686f90f66 0x14439487bb0f6a))))) (q (q (q (q (w 0x27b2034c7770f82 0x1a4037c4c303c6 0x1eec29d845b0eee 0x10a417e80370942) (w 0x23143df40378042 0x1d14239846b0322 0x269c41587290f7a 0x1ddc22d806f00a2)) (q (w 0xdc3dc853b0936 0x150c3df40378f76 0x1eec29f87c1062e 0xeba01bc0370206) (w 0x40c5064051864e 0x1ddc5cd87c080d3 0x9b400086aa80df 0x116c3a2877700de))) (q (q (w 0x1be0108429038e 0xbc152865509b5 0x99444d81e31792 0x12243cb82cd059e) (w 0x116c3e0853f006e 0x8403780a70f76 0xba0c5c49b0eee 0x116c3e0853f170a)) (q (w 0x1ee40d8849b0eee 0x8403780a70316 0x10fc09382c880df 0x116c01b859300de) (w 0x62c3dc849b0042 0x8411e86fa8043 0xde1598a548043 0x1be08182cd0ef1)))) (q (q (q (w 0x251c4dc809517c5 0x157409a801d0c06 0x257c07f894f106e 0x171c3258970803b) (w 0x646271886a8317 0x1f74599803f0045 0x83410b86cc836b 0x8a0e5c7a30fba)) (q (w 0x40c4a7424b846a 0x2e415580f9040e 0x8343664207836a 0xce43ee87a3040e) (w 0x192c2154207836a 0x9f441084d517ea 0x5cc4e986b70c12 0xa943ff824b0fba))) (q (q (w 0x6bc3c18103054e 0x2552126c7a3040e 0x290c0c180a50caa 0x2c6a052c1af0362) (w 0x1f743d1824d055a 0x81c0da824b014a 0x75c0ea8590814b 0x81c12587a3014a)) (q (w 0x2c3c11e8022814b 0x75608184fc836b 0x75e12581cb04b9 0x75c052824b0369) (w 0x1cc40e283ac836b 0x1dbc137875883af 0x1f2c086876a840f 0x93602485488497)))))) (q (q (q (q (q (w 0xdea164c20112a1 0x80433742fd9432 0xb8c247879c861f 0xe2c276433985be) (w 0x208432c865b0a56 0xebe097829e8717 0x253c2e884bf0e65 0x14ec2af83d5075e)) (q (w 0x1b72165c2cb0206 0x35424243af81fe 0x3cc03d80f087ab 0x334087861c80f7) (w 0x43e12a81aa81e3 0x1af20d5c2b10399 0x37612987c101ba 0x1c9c290839306f9))) (q (q (w 0x2e544618b7e84ab 0x8345118a128727 0x1ae081806a8853 0x1eec2c480010d6d) (w 0x72e21481ca8857 0x29c1588acf0589 0x116e0f68b248853 0x29424a44298852)) (q (w 0x2961588acf0852 0x8a214c1b10939 0x7b4584445f83da 0x87c58344698fba) (w 0x29210fc281163e 0x10b400d40918122 0x11ae2a18516814b 0x11a452a82d30339)))) (q (q (q (w 0x207c51542d38576 0x1efc35d82090876 0x12a2242c7cf085a 0x1a540f584850282) (w 0x123e15c8b1e891b 0x72246c48d0dbe 0x1c5c3d487e3159e 0x1dbc36f88070812)) (q (w 0x201c246848f0122 0xb4c56780910ede 0x11e623c8022891b 0x672247ca110d61) (w 0x1024247828708d2 0x7436742878e3a 0x123e3c586f90f66 0x126e140822f1655))) (q (q (w 0x1b7224ec22f067d 0x127e0fc82110d82 0x157c24f898b04bd 0x21bc30a835d0af2) (w 0xa0424783c5086a 0x84419f448f821a 0xae424d848e893f 0x123e169848d159e)) (q (w 0x250409f801d0d31 0x1a6c357867103d6 0x2b3c4af83cf0d4e 0xa1c24782d3091a) (w 0x29c1698acf091a 0x123414383eb094e 0x4fe05382d3159e 0x123456782b9050d))))) (q (q (q (q (w 0xd6a247c0a705a6 0x244108825f0172 0x21743b644a78502 0xa1c1f5848f094e) (w 0x102421a86150af2 0x1234567813f0ee2 0x123e04880a705a6 0x123c04e849b0971)) (q (w 0x12345678287027e 0x27604880a705a6 0x1a4209fc32f106d 0x28aa143c1eb03da) (w 0xfbc305848d078a 0x1edc29f84130ade 0x1d9c3f986d704ae 0xf144d242578122))) (q (q (w 0xcbe2dc894e85a7 0x2442468acf05a6 0x2e415d82b904ae 0xcba169c2810536) (w 0x3fc3b8432f934a 0x1f0458586bd12f2 0x3a4197853f0dc2 0x95c16989d50782)) (q (w 0xaec14d80b90122 0x3a6140823d0572 0x1f443e6820910b9 0x2754246809d159e) (w 0xedc06c82290846 0x3a41d0842d0776 0x71c15d82b9047a 0xa1c21e409d8536)))) (q (q (q (w 0xa0404e818311a2 0x27414382d8813b 0x71c23c409d8502 0x2a240ce40e9813a) (w 0x2952114c50b0512 0x274234819d05ae 0x302412f409d81d2 0x87c0ce40e98172)) (q (w 0x29c16285430fca 0x7fa10fc229013a 0xac3b88071031a 0x29c16285430a7e) (w 0x87c140809d0122 0x87a015c21f0576 0x110c58b418d8576 0x28c41e984af08f6))) (q (q (w 0x159c0b38129076e 0xf041d987c08453 0x91409488050452 0x2b3c35e87d10416) (w 0x405382c50a7e 0xac0c6821f0502 0x87a015c091013a 0x27424a4091847a)) (q (w 0x2f2429f80dc8253 0xa040538091159e 0x410f802b085a 0x87c15d8129013a) (w 0x87c15d81cc8057 0xfc43d1402b8056 0x4a60b588da8123 0x253a0c6c2bb08fd))))))))) (q (q (q (q (q (q (q (q (w 0x43c13040e981d2 0xed459888ac821f 0x97c11a8219128a 0xf1421a42198432) (w 0xd3c1b083a8843f 0x2e742bd806700da 0x43e087825c8453 0x91627c836f09b9)) (q (w 0x40a049c0930205 0x13cc26c402b8056 0x976141832a84af 0x1092140c41b0e59) (w 0x52452342878a7e 0xa6e22584408513 0xdc2162c53f1359 0x4ec04442d3847a))) (q (q (w 0x75e1d081d68113 0x9a216bc2e106c1 0x151c51d42698276 0xcbe0d881dc8657) (w 0xb4a0c8c53d0321 0xf0418f42d385e6 0xf1423542f38b8e 0xd8608f8558863f)) (q (w 0x14e21b8c1e30af9 0x115c22a87e10036 0x5c458280108037 0xc6e5b2831a82e3) (w 0x12521d9c34f1345 0x284a015c09d0056 0x2c1421f84db045e 0xd942e4409d885a)))) (q (q (q (w 0x194441f43ef93e2 0x106e4eb84a08827 0x1d1a212c42d02e1 0x1b8221ec6ad017e) (w 0x1c6c3f38771003a 0xcac220c7d10f5a 0xc9409a432b8b06 0x3c03b445596ce)) (q (w 0x284c26f44698012 0xc9c4b2835511ae 0x10945ae871d0032 0x89c04b4479885a) (w 0x29f42a186f4844f 0x5400c881b163e 0x10b4263801b16ba 0x7ee23c81fb09e6))) (q (q (w 0x67223fc5050f55 0x98a246c02b052e 0x284c008848d07aa 0x11e400d83a105b6) (w 0x4840fd842d098e 0x10b426384790036 0x7ee103873c8243 0x482103c41b0ad5)) (q (w 0xadc0be4121884a 0xe8423c801b0242 0x237200dc42d098e 0x1f4421e80710a7e) (w 0x15741a2873c8243 0x1f3a0bec837027e 0x11c36d426382ba 0x482023c7f50f06))))) (q (q (q (q (w 0x486081807102fa 0x6a1a2c07102f9 0x1264017401b9662 0xd94351441b8982) (w 0x8bc1a18394884b 0x42c07343438036 0x16c44a785d111ba 0xec421140e7817e)) (q (w 0x123600d84798c9a 0x1234032c065100d 0x39a247c5430a7e 0x1f4411284c704e6) (w 0x7ac4a040e78f5a 0x1af400086970282 0x19415d875701ce 0x123c00d842d091a))) (q (q (w 0x39e11e801a80cb 0xae41ad86510edd 0x1d5435d80bf055a 0x2acc262448d8f9e) (w 0x14941e789c50572 0x13f41568424892b 0x11e424684950d5a 0x194247801b085a)) (q (w 0x1f2c0598686884b 0x11e6216801b051a 0x1154097834d12f5 0x20dc301855d06b6) (w 0xae41568479091b 0x194247842d0036 0x8ec0e84065884a 0x8bc0e8c4dd046a)))) (q (q (q (w 0x12343e544258036 0x13ec55984798882 0x40c00d842d084a 0x109600081ef00ca) (w 0x109410980e703a1 0xeec07940e78036 0x108c00d41d18762 0x109411d81d0884b)) (q (w 0x1fc00d82350036 0xedc07b407f81ce 0xeec07a40e781da 0x8fc11884dd0762) (w 0x19fa073c01b01ce 0x1fc0f1806513ee 0xf601e869080ff 0xf4014802703bd))) (q (q (w 0x1fc00080e7007b 0x3ba073c0650286 0x13741d883bb007a 0x39c11c822d046e) (w 0x50c03f80010036 0x18bc3b4403d80ca 0x2f1a073c7cb0c32 0x2944073830716ca)) (q (w 0xc040b281990366 0x1ec01d803903ba 0xec41dd837503a2 0x8d411d843706aa) (w 0x28a41b584dd056a 0x59c052842d045e 0x403281030036 0x296055803d00fe)))))) (q (q (q (q (q (w 0x6bc22080470f95 0x1cc23281dd0986 0x19542b1816515ba 0x11e2023cab30206) (w 0xbc0d884990982 0x40328103013a 0x10b40528ab300fe 0x6c1ba8214813b)) (q (w 0x10b404e804681cf 0x1fc00080650036 0x39c05280ab007a 0x594275832a808f) (w 0x8b413881d10072 0x13640fc82130462 0x40c00d804709b6 0xf403f800100ca))) (q (q (w 0x10b40528ab30156 0xa44452403981ce 0x6c11e801b0072 0xf5c1e786a48073) (w 0x171c2ae81fd12d6 0x40c410883712be 0x19408184c507f6 0xf62168ab30072)) (q (w 0x13145ed838912c1 0x7ca023c3fb0206 0x13741aa804717b6 0xf429284fb045e) (w 0x19400d842d07f6 0xec419640398072 0xe400d84f709ba 0xf41168a74807b)))) (q (q (q (w 0x6c27b80650206 0x10b401c83431566 0x71c00081208073 0xe415f821300ca) (w 0x25aa01ec42d0036 0x1f4413682491106 0x1d1c3bc86ad087a 0x11c4528262808f)) (q (w 0x11e21687470ef2 0x1fe3ab83650e79 0xf6409f409d908a 0x1e243ac8409014b) (w 0xd943b740e78206 0x16b4073809d100e 0x40c0ea887b117a 0x82c50386bc813b))) (q (q (w 0x14841e089c50eae 0x10b4023809d114a 0xe415f80650206 0x8b4109823303f2) (w 0x22f407340478036 0x44c199409d83aa 0x39e41085c702fa 0x3b64d983ef0edd)) (q (w 0x104c5c7807b0cf9 0x44c0ec8add03be 0x148407380ed03c6 0x8c408189c50782) (w 0x29c11980ab045a 0x274023816b007a 0x6c01c82bf0426 0x44c4fb403d80ca))))) (q (q (q (q (w 0x274023803d03fe 0x6c01c82bf0426 0x40c41b855d085a 0x84c0ea807f00ca) (w 0x19400d8039057e 0x11e1318746807b 0x2294356826d17b5 0xf43a38779008e)) (q (w 0x8b41198065085a 0xacc01c403d8036 0x3144a7407f8036 0x1c6c3f3820b03fe) (w 0x102420387570f5a 0x40c41b855d00fe 0x6c01c82bf00ca 0x2294356409d885a))) (q (q (w 0x11c5c6826509ee 0x1d1c3bc87d112d6 0x19401c82bf0206 0x106a023c42d0036) (w 0x92c33e843f03de 0x166c4b087050ed2 0x31626d84dd06aa 0x14540e187110535)) (q (w 0x1dbc29480ed0796 0x1cf43ad877103f6 0x29408187590dd6 0x192c11284e109ee) (w 0x296081895f1042 0x3140008345014d 0x171c023809d014a 0x75441088bd1146)))) (q (q (q (w 0xe415f803d0206 0x1fc216801b00ca 0x8441dd803e8073 0x6c21180390036) (w 0x97441984e88037 0x3343a640398506 0xfe5308994807b 0x11e04d802b0041)) (q (w 0x19627b863b016d 0xf203fc4730b6d 0x26e1d583a9060a 0x154204ecbb10869) (w 0x64c297822b0386 0xa22052c2cf059a 0xa7c14e804b037e 0x2de5b283248097))) (q (q (w 0x28a062c26501d1 0x253a051c06300e2 0xf240c540e78552 0x15c4439891e81db) (w 0x1ab4136877881df 0x1a3c028868681eb 0x1b7c1b3848481ef 0xae44038acf0ede)) (q (w 0xfac4a082bb055a 0x4843f28a548243 0x108c48f88028243 0x14c42b8835510e6) (w 0x50e0158755107e 0x3fc0ee8063058e 0x1dbc0908b390f9e 0x2b20b3c8070dbe))))))) (q (q (q (q (q (q (w 0x27fc0478387011a 0x1574024812506b6 0x170411281430ada 0xa8430c80db058e) (w 0x1f3c59c81670332 0x1d5438b87a90242 0x1dbc07f88070056 0xd44401408f8dbe)) (q (w 0x435d830f05fa 0x1b7c15d8807011e 0x2c7c01587550ede 0x2b624e8b1c811f) (w 0x1e1c08180c517b5 0x1b7c3b780ff0056 0x40c0f5808e818b 0x1f3c2058695003a))) (q (q (w 0x1d544d88047085a 0x1f8c38b87a9018a 0x2bac36f876f01fe 0x7636f876f02ee) (w 0x1d3a047c53f10d5 0xbc00040c5956a 0x1cfc05c821881b7 0x15aa090c61d026e)) (q (w 0x18aa092c4ad1436 0xf141d441439236 0x5f6204819082cf 0xdca004c00915e1) (w 0x7b401781bb000e 0x2606a80088317 0x6fe16d8b311521 0x5240a68b230e15)))) (q (q (q (w 0x1f3404980308293 0x155c13a8a0c8063 0x6c44e041d18e26 0x1b7415c8b7883ab) (w 0x1c441b855d02ee 0x1cdc223876d0126 0x10b458687bc83e7 0x7f60f981030e6e)) (q (w 0x1ae2034c0690f09 0x45c4af41fd83fa 0x7943314117852a 0x7cc08187850e6e) (w 0x1f7c0e8811683cb 0x1f3408181e50f4a 0x7cc3c286b903fa 0x79c13c89f283a3))) (q (q (w 0x1ae4081873703a2 0xfda0e8c1f30f0a 0x180c083894f012a 0x40e84095906e) (w 0xc141e283ac83a3 0x79e53d898883cb 0x1a4c0318b430ff9 0x7f60f787fc83e7)) (q (w 0x2f1a0ffc29117c1 0x31c098420b8126 0x82c3b6413186be 0x1b7420482768417) (w 0x10b43e680311592 0x1ae45a687528063 0xc43de80c1019a 0x13f44a788bd0172))))) (q (q (q (q (w 0x66410581b10fee 0xc604981d10fc2 0x20dc2ae81f30269 0xc6018809303a2) (w 0x1e41e0899f0259 0x24c05c850900f6 0x2bc09d803101f2 0x74403a80730bb6)) (q (w 0x77403188dd00f3 0x266a057c09303a2 0x23f40dd41dd8126 0x1ff41c58269100a) (w 0x12fc16586430386 0x1c4c3b6866300da 0x1e140e887df0f4a 0x114049813b061a))) (q (q (w 0x9ac13780370062 0x5ac3f0824f04ce 0x16b446e81d103be 0x1e1405781dd10f6) (w 0x70e049813b061a 0x4b401d8a450f99 0x1db402f804f021a 0x2de405882b30072)) (q (w 0x1e9c3f081c30ea6 0x4ec01880f903a2 0x1f84056403b815e 0x1294327404f83a2) (w 0x1db40d887f700a2 0x1ef421687cd027e 0x1e40278753019a 0x66401d80b9025e)))) (q (q (q (w 0xc404981d1015e 0x4ec18680688077 0xee349803b04ca 0x77c0b5809704a1) (w 0x23742d6806300da 0xe43a980cd10f6 0x23643de8b79044a 0x3f43e6876d085a)) (q (w 0xec36e810101fe 0x7443d387a50d26 0x1a4a01dc0310126 0xee01d81d103fa) (w 0x2bdc29683cd0c49 0x196435c87a512be 0x2372027c0931042 0x1ef456d80c10766))) (q (q (w 0x13c20487cd085a 0xec40286b90126 0xebc3b6403b844a 0xc401d82b5057e) (w 0xb5414a403196f2 0x13e25d802e8077 0x1a65aa82111425 0x2a8403cc1830bf5)) (q (w 0x25aa049c02b0e46 0x1ce451a40979206 0x101c42d40ad887e 0x1aec18b86b6815f) (w 0x3f629f86bd0a86 0x4b617582e71571 0x29c161831703e9 0x70c29f82a28387)))))) (q (q (q (q (q (w 0x1c720e1c1c70206 0xc5c15681d18a7e 0xac456741dd8206 0x70c0d5810303ba) (w 0x14fc3f941ab8206 0xb7416f8b7e8387 0x7ce158810283bb 0x40a0fac23d03a1)) (q (w 0x7cc0fec1d1055a 0x3f607e810283e7 0x40c015853f0ead 0x84e22b88f08417) (w 0x111210ac53f0ee1 0xac23d8b690696 0x8ae29f86e0844b 0xac5b482251661))) (q (q (w 0x1c42ad42258206 0x2b3c11281c302ea 0x3f405f81c70356 0x7c453841ab8416) (w 0x8c60598a70844b 0x40c56781ab0526 0x8ce26f80308357 0x40a077c0ef0265)) (q (w 0x40c0d58317031a 0x40c15d8023031b 0x73a0c6c18d039a 0x17d42ce882b0832) (w 0xc141d681750bf2 0x14fc3d741ab80e2 0x40c14781d0839f 0x40c18b81f4846f)))) (q (q (q (w 0xc5c11284c28477 0x6ac10542258206 0x8ec11b8bc90386 0x6ae1e08103062e) (w 0x6340e381fd162d 0x8dc5e484c70886 0x12bc11d8103062e 0x6c01841c3831a)) (q (w 0x8451881c303fb 0xc5c0e7802b0356 0x6ae11284530206 0x120417d823107c5) (w 0x40c18b8237044a 0x229405f80fc8387 0x8ec11b820b0386 0x70e0d58103062e))) (q (q (w 0x298401080c301f9 0xac0d581c31462 0x40c18b81cf0416 0x8dc290822508a6) (w 0x30e11d8103062e 0x3f60e684ab0205 0xac40cd40c38186 0x237c0c681c70206)) (q (w 0x2b3a0c6c0c3159e 0x63408180c302fe 0x5fe29b88de8187 0xaec0bf83170045) (w 0x222452a417f8206 0x29c08182bb02fe 0x30c053845f0186 0x2b3c0bfc1030576))))) (q (q (q (q (w 0x7b4015802e831b 0x25bc08180c3014e 0x30c05381ed031a 0x66e0bf81cd0206) (w 0x2c240c6817b05b1 0x30c053810303da 0x8dc0fa852082f7 0x22da0d5c18d02fe)) (q (w 0x17042ae861d15f6 0x66c0cc8201053a 0x30c053810303da 0x70e0bf820b019a) (w 0x7420fac2430981 0x23941f1838f0846 0x25da0e8c1ab02fe 0x7cc10a80ff12d2))) (q (q (w 0x82c09e80cd0456 0x5fc07e817b03a2 0xac010819b0332 0x7b40e640fd8206) (w 0x40c06180a7027b 0x3f600d80fd02fe 0x28c44b78bcf0315 0x73c58481ab0056)) (q (w 0x40c06180a703e6 0x820bdc18d02fe 0x7cc10a817b0386 0xc40bf81030056) (w 0x4f40bf81cd01fa 0x40c06180a702fe 0x26c407ec8390187 0x285c50982aa8207)))) (q (q (q (w 0x5ee0d8813d8fca 0x5ec07c80c30aed 0x85c2d4417b80c6 0x33406087550d76) (w 0x1efc46e87e50172 0x5fe0618063085a 0x62e03a80730c71 0xc20bfc17f0d2a)) (q (w 0xe044af418d843a 0x1524057885b0e0a 0xd4c09a80250216 0x20dc46e88650aba) (w 0x1f8c3d48063134e 0x5fc3e783270e2e 0x62c045817b0ff2 0x23720bdc0c30d2a))) (q (q (w 0x4041d1417f8186 0x4d20c5c0c30816 0x258c06580c702b2 0x20dc4af894f0aba) (w 0x1dec3b986ef0186 0x4840368b3c82b3 0x20dc4af855d12c6 0x56407c80ff0eb2)) (q (w 0x30c3bd87730dde 0x1b459e8b9c8243 0x258c47384ee82b3 0x1cfc2aa80930bde) (w 0x5644a789b1018e 0x1bbc038806700da 0x10443bb877b0ee6 0x20dc2ae887b1116)))))))) (q (q (q (q (q (q (q (w 0x86439f419b8186 0x187405c80f90eb2 0x66c46e813502ee 0x1ddc26388370aba) (w 0x1b240c581210186 0x25fa00dc01b0eee 0x7bc4b741218186 0x66e0f58a628317)) (q (w 0x12a098c1070261 0x12e0c9820104ce 0x1920c9c0730bf9 0x8440184065887e) (w 0x70e27b80308357 0xc20e6c4fb0061 0x10fc01841cf89ba 0x7ce263844483a3))) (q (q (w 0xdf2105c0c305a1 0x13cc0184211898e 0x85e0618518842b 0xc210cc0c30a25) (w 0xddc018421d86de 0x8ae061852e844b 0xc2118c4f50061 0x131c221421b8436)) (q (w 0x8ee06184e4846f 0x257a124c4c71285 0x26f401842638186 0x9ae06185d084cf) (w 0x2632138c0c310dd 0x205401842758186 0x9e6061865684ef 0x279a144c0c31041)))) (q (q (q (w 0x30c29d428f8186 0xa56061887a8527 0x20da14dc0c309f9 0x30c4d3429d8186) (w 0xa860618704853f 0xc2151c0c312a1 0x105c01842ab93c2 0xb0e061894e8577)) (q (w 0x6a2163c3350061 0x131c39641a98186 0xb362638a528597 0x29fa167ca5b0061) (w 0x30c53c42d1898e 0xbf6061882c85ab 0xc2186c0c30999 0x2e94018430f892e))) (q (q (w 0xc960618822862f 0x2d6a195c66d0061 0x1614018432d8186 0xcd62c680308667) (w 0x30621a1c63b0061 0x30c54e43458186 0xd460618bc68697 0xc21afc0c3153d)) (q (w 0x259c0184127824e 0x69606181a486cb 0x26a20b1c1630061 0x131c14043678186) (w 0xdae2e580308503 0xc21b7c0c312c1 0x30c4f943758ad2 0x95e12b803086ef))))) (q (q (q (q (w 0xb22055c0ab0061 0x30c4d242c98186 0xe1e0618ae486fb 0x67a1c4c0c31101) (w 0x30c028419f8186 0xe2e211803080a3 0x268a10fc0c3043d 0x131c12a438f8186)) (q (w 0x3a606180e884ab 0x442110c4c70441 0x91401841118186 0xe8e3618030848b) (w 0x39a07bc0c301ed 0x30c09f40e78186 0x276061809c827f 0x45a052c0c30149))) (q (q (w 0x131c00441178186 0x25606180948013 0x25a034c0690061 0x2b401840978186) (w 0x30e20e8030815b 0xc21d5c49f0061 0x194018401b8036 0x1965f5867e8063)) (q (w 0x284c598845308d9 0xebe09d88d2875b 0xec614f84391779 0x246c0288b6d0921) (w 0x9bc54643b3853e 0xf2616587508777 0xb2a1ebc3c104c5 0x96a1ecc751080a)))) (q (q (q (w 0x10b43a3425b85ea 0x1b141e082630816 0x1b9c3a4822887df 0xa742bc85f70e82) (w 0x1b141f780210526 0x261c1be42298782 0x8a41eb43ef8e9a 0xf5e44582948453)) (q (w 0x1241c843fb8e5e 0x2bc2a4810b026a 0xfec06380cb04c6 0x12614e86030aba) (w 0x1d0437387490042 0x1d5a208c7470782 0xf6c4e2826307b2 0x1d0c3a58411102e))) (q (q (w 0xa7a1ecc7470782 0x13244b644139056 0x106655e80f2882f 0xf9a20dc1010241) (w 0x6b4277436b86d6 0x26dc2aa85eb00ce 0x31c06585dd10b6 0xc044e18756835b)) (q (w 0x87c0d6837f081e 0x1d0c3a086e70e92 0x7f401083eb0e96 0xc0220ec1d10e72) (w 0x1ce425682bb082e 0xbdc18742bb83a2 0xaec10c826708e6 0xea41aa836509c2)))))) (q (q (q (q (q (w 0x182c30785f11022 0xdac3aa88a1083a 0x1d2c3a181d1015a 0x6b2056c1fd0042) (w 0x1d0437387491142 0x6b60fe802107d6 0xe8c11884371259 0xdfc10e81ad07ba)) (q (w 0xa5430d81fd130e 0x12bc21b89c68463 0xe0c4ee42678e72 0x1d5445081ad043e) (w 0x18442fb81fd0042 0x9944b541ad853a 0x298401f85230e7e 0x6b424087430e96))) (q (q (w 0x186c11882670602 0x1d5c14982950b9e 0x1d344c3874b0e86 0x1cf40fe8751015a) (w 0x85451b885e807f 0xfc0d684ad0656 0x1d0c3a880ad0e9a 0xd9201fc73d0e96)) (q (w 0xc0410e82ab0426 0x9dc3a8873908fa 0xc0c182874d03a2 0x843a58743007e) (w 0x189c147403f83fa 0x103c40880ad8baa 0x1d5459d8263052a 0x1d043a4845916d2)))) (q (q (q (w 0x6b60f987510782 0x8761e083ef0041 0x99410fc3770e7d 0x25bc5e481e303e2) (w 0x28c41808397043a 0x1d443a1874b14c2 0x304439f41f18cf6 0x171c4b7863503c6)) (q (w 0x7c418e83ef0512 0x841e087510cf6 0x1d0c3a58a611462 0x103c59d80ac83e3) (w 0x87a056c7410e92 0x19ec0ca81970c6a 0x11cc22c875108ee 0x65e2e18280832b))) (q (q (w 0x25bc3aa8b3b0431 0x6b431381ef032a 0x1d240cb8757175a 0x204413184050e82) (w 0xf043a8867b052a 0x2b60568754832b 0x26ec371800107c9 0x2b420a837f0602)) (q (w 0x11640f9819503e2 0x1d2c3a187410e92 0x204411481230e8e 0x19ec3a88263052a) (w 0x2b43ab41958782 0x7c40ca8811016a 0xf041f58263052a 0x2d63a5874308b2))))) (q (q (q (q (w 0x27143ab82bd0451 0x1a820cac3c10e8e 0x1240108817175e 0x171c3aa81950e7e) (w 0xf043a3828903e2 0x1d0c3a086e70e92 0x65621680498e96 0x2d40f788e50ced)) (q (w 0x12400087510cf6 0x1260f8819507ca 0x2d6024800104b5 0x8a40cac2bf07cd) (w 0x6b406241978eae 0x1d1c02484370e72 0x1d441e08197138a 0x6b4293874c83e3))) (q (q (w 0x186c05a850b0e9e 0xa6c49182950c82 0x17b45d6862703e2 0x103c3a489c505da) (w 0x1d040cb83c104c6 0xcc42578348816b 0x1d4433d8061016a 0x27141318747080a)) (q (w 0x65c02482290782 0x248415b8756816b 0x65e11483c1085a 0x6b63a8818b0cf5) (w 0x10b41ec41f1816a 0x86602483e104b6 0xd043a885a70cf5 0x26c08d83550806)))) (q (q (q (w 0x222c0cb80210822 0x7c41318295080a 0x12411483c10432 0x464449411b816a) (w 0x4ec0448087022a 0x10143a8867b03de 0x2d411483c104c6 0xbec17a83e30113)) (q (w 0x9341c841158092 0x43401280c710b6 0x75c1fd813f080e 0x222c45e81150e8e) (w 0x8413182950536 0x1d0437387490782 0x4fa012c11b0e7a 0x155408b411580ce))) (q (q (w 0xd9c05e80bb022a 0x1cf43a086e70e92 0x941ed86a10236 0x76c4248082822b) (w 0x1d439c81ef0376 0x1c33d875100c2 0x63c560407585ea 0x19ec3a8873903de)) (q (w 0x1d1c0d6823700ea 0x8a401283db022a 0x1d608d80b50092 0x1d4024808904b5) (w 0x27141e487568107 0x98c20280830e8e 0x12602483c100ea 0x21c042805f029d))))))) (q (q (w 0x108202fc1ef0cf2 0xa5203ac2f908a6 0x2bcc40040838c82 0x7ca044c6971182) (w 0x234454185a10366 0x1d62288074816b 0x2efa035c06b0125 0x7640ef81b103e6)) (w 0x19a411c81be8127 0x2d6422641158342 0x3ac075050a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(1,188022327369750),(2,1338782651207984607975840436797446),(4,6863013050369298194547),(5,15302295687),(8,15302295691),(10,15302295699),(12,14631207002),(13,105563586183232),(14,1288165845353332856),(15,532372856547274895651708911754),(16,14362787926),(17,1966260),(18,977398779098325046),(21,1581239),(22,824254950485975175),(23,1035927981665935530),(24,1121525515335147634),(26,128106460790951),(27,1026923531190263965),(28,7158160958848662446218),(29,247614908891685834341392400390),(30,1035927976699158551),(31,71032472414033342697488407),(33,37782621509041917975085085),(35,14362820694),(36,119309226369078),(37,52174531574135881825906638357912756270),(39,72846525437937515333279914),(40,59380809293866),(44,129207784136843),(47,4888541088111703573110825805815950),(50,1116998272919142457),(52,8523422683936205430898),(53,127006479409216),(55,1441271740411625528),(58,1121523315171074231),(60,127005875413167),(61,65288783350142316842197135),(63,1612416770911297606),(64,16174678125),(65,371),(67,6494042131851751071879),(68,1135044007040090214),(70,14351864157160289263626),(71,68727262249052),(72,16711999683),(73,69823362131478281614311539),(74,6107512851),(75,114859759901112008570536001),(77,12618608874393092939858),(78,15054128499942016876610),(80,869295894964707473),(81,11812552719),(82,960756330244797695202607767586),(83,1425454),(84,116010826260627),(85,16376160370),(86,7626800084243250624474609768661046),(87,1747451637243011138),(89,1085473625417654417),(90,4685766509677164152980518955171955),(91,119859250954267),(97,1121515066619011186),(98,8634112154473641828406),(109,1035927981665894553),(110,9298194958721854963759),(111,119859720724570),(115,100065222516762),(116,101167351160858),(117,8120705080),(118,15201202550773159305241),(119,517946396431826966),(120,391858252256043022),(122,8043645190834743615543),(123,1053962169236684842),(126,287),(129,5838921754),(135,1121499123901980838),(136,138548935262296),(137,3288653839),(138,1121528813870416088),(139,1837523629655998489),(144,385050),(146,9335137998015014084826),(147,15168086130),(148,91812442529814),(149,1139543212647719057),(150,129205704024239),(152,12766687287315840819219),(156,10552672619530864517134),(158,1116995523334848632),(159,6107389966),(161,1052357241145241328294950420550),(162,80273610948643),(164,199027308847139),(167,873790146729820294),(168,873792345753075846),(169,581900129672843494267743715462),(170,124804368777350),(171,1121523314298642585),(172,30226576882019708394758159),(174,8120705079),(177,1017933924591100018),(178,873797843311214726),(179,1540297598853333062),(180,1597620),(182,1135043461646909622),(183,157233854144537),(184,15772369076),(185,7158165463548002771082),(187,157234122432526),(189,1116995523670302840),(190,563016481593196635),(191,180238),(195,1040432681274515591),(196,8523413684433464967302),(197,1121528813869981841),(198,842266599142613106),(199,126456052375686),(200,563016481593196636),(201,61057211016662830317445259),(202,139100436013110),(205,9187347839653445312657),(206,125356675096756),(207,58830449360938),(210,12987642871351694524560),(211,1474704),(212,517970588104065111),(213,100617462112370),(218,131953946189999),(219,102266259726474),(220,128654538793098),(221,128655344099466),(222,1053944579064422538),(223,1121528813870416052),(224,856689267492560266756656152582),(225,136905640812658),(226,981902378725490711),(229,12550856883),(230,139104664068210),(231,134154512908402),(232,129208120270962),(234,9298240006267967332527),(238,22414909487),(242,1540297599927115798),(243,581890458266250536892253683846),(249,15705333875),(250,132503232184491),(253,9150449853955188408377),(254,1761394),(255,75264192587193745604518041),(259,76473450479740095230066868),(260,136349643128921),(261,175926222979120),(263,968375087236817043),(264,981901281160478835),(265,2007219),(266,139104933027954),(267,1693419987324829752),(269,100617327632498),(272,6899902032168378056819),(273,1288131758479073302),(274,120410684416114),(275,282270278373169389826809610246),(277,208915598770268),(281,124258908258418),(283,15436898419),(285,13872496542212319518776),(289,15906275499),(290,1139531116543623282),(292,9298280537014675341427),(293,131956026589211),(297,1135024764043100249),(298,9187460449436949430387),(299,1139547610090717298),(300,414381199000289302),(302,100617461899411),(305,753752),(308,8892118859784725340299),(309,30790016974870),(312,414381199403401242),(314,48384350666807),(316,409875400350056518),(317,1085463728873414795),(319,1515585),(323,193522435842136),(324,413),(329,432),(330,420),(333,416),(334,428),(335,424),(336,58830046847058),(337,32438948806682),(340,100065222516759),(352,1121515066753458342),(353,213014),(354,8389328925),(355,1121515066753458290),(356,517946396431958042),(357,9335169526510537777267),(358,6863013045421294633075),(359,1121520564580032626),(360,6899902034917157068915),(361,66499000725603519040667782),(362,571996609764109550677930729494),(363,34760307054594130278694918),(365,15302295719),(377,1445774783236685846),(382,517972787932479526),(383,8412701688746569187485),(387,981886983817895994),(389,188030850195478),(390,63779392733266),(392,120409946644614),(393,128108541304966),(394,126458200121478),(395,138555109695602),(397,981886983817371675),(399,544999332760969272),(402,4464580488031405129753),(404,30226503176130747173060614),(405,626472924218563573680977756274),(406,4966629390),(407,1058448728581857422),(409,1139547609419415666),(410,1139534962821079154),(412,199027308986435),(413,1040455772025577647),(414,190222692999197),(415,824258249557745814),(417,1121520564311597170),(418,206716307021912),(419,117660294799507),(421,385046),(424,3959767066),(427,19194404878),(428,136355549724761),(429,1288149352678916118),(431,12987642871347533709399),(432,986391134678147211),(435,6107389974),(436,12470512453668838203410),(439,50583642456090),(440,96218407903247),(441,8486322025807343607942),(442,107214867447922),(443,4362534960),(444,4243142982560129671197),(445,1288079524898250777),(446,56630755123222),(450,70729023424472431063023751),(451,6107144206),(452,36574286156372784414244886),(453,14094344306),(454,131954348794031),(455,48384350666774),(457,40686628233238),(458,139104932790453),(460,963872585039945786),(461,139102583783510),(462,963856092365529116),(463,3506368),(469,824258247879999602),(470,127005674070182),(471,542279700448223087761007190156),(472,517973337956999210),(473,8486484121854327742506),(474,15302336683),(476,1121521663957360793),(477,93696215650149293986603046),(478,1121528813870309527),(488,36271464338121268625162264),(489,1121523862846480534),(490,824242854582894678),(491,343),(499,12215287862),(500,1080966172868272179),(504,136905372786883),(505,1116998270368276528),(508,184171888844814),(518,11437499272096353927190),(521,359),(522,37480390175752495332605980),(524,576945347090337350419834077318),(525,6107291677),(531,136905372786869),(532,1062978719843836079),(533,1288161449186017327),(537,9335137998015013806255),(541,1288077326143430681),(542,981884784526180375),(554,1288149352678916110),(557,132504104689839),(560,963872582959571002),(563,13872496536164938293303),(564,9866182799),(565,544999332760977464),(570,1040432681274704047),(575,614077201703489181243671625785),(577,136355549880550),(579,136355080093896),(581,1135024762164027481),(590,100617461899414),(602,136353804615769),(604,1117010367815032890),(613,1612345298024849446),(617,9150404801458388541468),(628,7158165463545855164550),(629,1058442681200550027),(631,846853145309220565352855535686),(639,66195846789364493908664454),(643,8120705049),(646,1058470171944280203),(647,65288783368158364753363089),(648,4575242941376037019676),(653,1135035763588415581),(665,13355960682153648021546),(676,14351864145614343323654),(677,1121528813870129327),(678,14499438098204019736582),(681,990912328102002771),(682,15089733908562725388294),(686,3514655),(689,1040428282691068039),(700,3547423),(701,123623216985055448724119566),(707,1085496717511073962),(708,157236001628185),(716,396364600662237198),(720,1040455773099180166),(726,3449143),(729,3547447),(737,9335174030110165246157),(738,80273610948675),(743,3547457),(747,80273610948709),(748,1035908187906162790),(750,224307083640898),(751,1765467134794194950),(753,132502896386157),(755,1139543212647899281),(756,3514703),(757,3187027),(760,3383639),(761,15235293341),(763,3514711),(767,157236270161967),(769,3514715),(776,3514721),(777,702641815480746012),(781,3449191),(782,157236001693710),(796,1116972981198831736),(798,138550948864156),(800,3449203),(803,247614909666593205572736204806),(804,1053922586415644778),(810,15705358563),(814,1396163716999209010),(815,138554371817676),(828,1085463728604979342),(846,684627416971264024),(856,12080840728),(881,1085494517279613073),(882,136905372827879),(886,837749804301860922),(888,864771402066083904),(893,14362771542),(895,981864992377716826),(910,16912908412),(924,1085496717980950733),(1002,15436513382),(1028,2629919),(1035,8412692696941886718105),(1037,12483723322),(1044,110025605586145804856934443),(1045,3481959),(1048,1058448728514674830),(1049,828762948495417479),(1050,131956026343517),(1053,125357278863499),(1054,108205613165563492789141574),(1055,157236270161934),(1059,131957033582792),(1061,157233853964302),(1063,132503232184495),(1064,1121523864993988761),(1066,1139543212648317130),(1069,213311967363138),(1072,963850593868234838),(1074,3481935),(1080,2842939),(1081,3416379),(1084,1134987379708313724),(1086,1040432131049119914),(1093,3449175),(1094,2810143),(1096,222849156487367541195838472207),(1097,819735405792378934),(1102,1040432131183337622),(1103,9335079443522806939842),(1104,1117010367546597430),(1106,1121530462063755417),(1107,1121496924475826326),(1108,869297544836096124),(1112,1058448728581857446),(1120,1135044010932404326),(1126,1044962120432017583),(1127,1040432130981970062),(1128,15503745190),(1132,842269899086766219),(1137,842274297670213779),(1138,132505715417264),(1146,157239760052279),(1150,139104396075184),(1162,1139543212648267957),(1163,1116999922856960055),(1164,13651108582383788974135),(1165,3481963),(1167,1414193508872806426),(1169,3416427),(1179,10589516532345838510105),(1184,106115020226720),(1188,8670811983992216232071),(1193,157236001456153),(1198,563016481593032760),(1201,1837523629521952834),(1207,136905372786864),(1211,157234122432534),(1219,117659959230487),(1220,1058448728716075162),(1224,1121530462130856089),(1225,15571148995),(1227,396364600662482970),(1240,157236001693722),(1241,66524816007216),(1243,15089733922307694616582),(1247,108816532174561988607492166),(1250,8389353560),(1256,972895731106496535),(1259,15302295723),(1260,8389140528),(1262,1540287703315832914),(1266,123623216985055448723996682),(1274,12507189738243388162054),(1275,532528),(1278,75264635322574957228515506),(1281,15089733908562725429258),(1284,1540279456910983183),(1289,15302295731),(1291,102816485294234),(1297,1974501),(1310,138554573152451),(1311,8633913992245169733770),(1322,125356406603951),(1326,1540294300318351379),(1328,9187505488733100589209),(1333,157236269916174),(1344,1040432681274695830),(1346,8670987639222433071242),(1357,131953878859803),(1364,833266548525547670),(1365,837755298839748666),(1367,968374537145409671),(1368,8120926233),(1369,138553096110173),(1371,8670987648018593210506),(1372,1058470170803527855),(1375,1121524412534538294),(1376,1053944579198673062),(1379,139104932921525),(1381,1135043456009371735),(1382,72846525446946367144100034),(1387,136353804386393),(1390,96768768655499),(1399,21475369016),(1401,132506721837201),(1405,96768767614991),(1413,1135033558256771143),(1417,75264635363083714307678358),(1418,1139547609419391129),(1421,1026927379749396622),(1422,125356406595726),(1423,16644472952),(1425,1630361895557619754),(1426,1085473625619169455),(1427,1026926830463353007),(1429,968375087236792473),(1432,1859764),(1438,15089733908563463725062),(1439,123615100178949695544115210),(1440,1932092074401251350),(1441,1085463728873414798),(1446,1026923531659845782),(1457,139104126894186),(1458,119857236893723),(1463,8633913992795529732231),(1471,183623408468015),(1473,1396163716999208998),(1479,7932973744041330139274),(1482,19193520150),(1489,1450049),(1496,1837537374155546690),(1499,6863017558368784269427),(1508,1121530463808970936),(1517,532536),(1519,96768768688143),(1531,1062978719373934731),(1544,21475369008),(1547,1139543212648333492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082629 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7208dc26f15dd 0x219414f41979682 0x3a613280e88343 0x201a0d6ca230fb9) (w 0x21c41fb41d78916 0x20ea0ecc10d123e 0x6b452a41db835a 0x8660d6830083e3)) (q (w 0x227a10ec1ad102d 0x6b400a421f835a 0x460d68010802b 0x2982005c1ad0015) (w 0x6b45094229835a 0x8e60d68b268463 0x2d32126c1ad0655 0x6b460b425b835a))) (q (q (w 0x9de0d689d684cf 0x2c6a0cec1ad0339 0x6b41dc4281835a 0xaae0d68b1c851f) (w 0xda15bc1ad05fd 0x6b416d4037835a 0xaf60d683b48577 0x6fa103c1ad040d)) (q (w 0x6b40ff41bf835a 0x1a60d6806883ff 0x5fa08ac1ad0229 0x27d41b441ad817e) (w 0xdf40cb83810132 0xb0c022806d060a 0x8941c5409982fe 0xa742f481dc85b7)))) (q (q (q (w 0x77422d872483bb 0x29c0d1819e85db 0x68e3ad82e305be 0xa6c49180810671) (w 0xbb40d181ed0912 0x6645ef83528103 0xb7414e819f0bd2 0x1ea20d1c2e305be)) (q (w 0xce425289b30dca 0x1dcc244829b1246 0x68e0d181e30102 0xb741cf85e916fd) (w 0x2040d180a705be 0x7b415c81f08103 0xbb615981708347 0x7f417681d90eb5))) (q (q (w 0xb8416f83eb085e 0x1ea20ecc0810f3a 0x173c0f7811b12de 0x33400185f90d02) (w 0x7643c7842d0f16 0x1d6a0ecc1a30ee6 0x15e40f78977065e 0xc03185f90d02)) (q (w 0xb8416e80cd01e2 0x102c080836e8007 0xc3c5842d0f1e 0x1e7417081d90d96) (w 0xfe435340038102 0x1c94000807116fe 0xe16f82dd0006 0x20c17082e31231))))) (q (q (q (q (w 0x11cc57986808103 0xc2c2fa882b08ba 0x1e2c17182dd019a 0x3c60fe80030f32) (w 0xddc3b940818102 0x13c26181e303da 0x2043ad81b10852 0xc07882370482)) (q (w 0x5d420984628103 0xb7404080f18e4a 0x206001879905c6 0x91c23988510615) (w 0xa5430d846308ba 0x9bc13687a90d4e 0xc3cc82e305ba 0x2bec1a9417584ca))) (q (q (w 0xa7c30d886508c6 0xb8c16f82dd052a 0xf5c0ba877303da 0x3c404080030f32) (w 0xc3cc82e305ba 0xa7c30d81428103 0xb8c16f82dd052a 0x1e74001879901e3)) (q (w 0xb7413c40038102 0x59a040c2e105be 0x13420a1c2e105ba 0xc3d040838106) (w 0x9dc59884a28007 0x1a9c060839282cf 0xb7c16e87250002 0x1e641eb89dc82eb)))) (q (q (q (w 0xb8416380310782 0x7f43c580030e82 0x20cc10d85c48063 0x2e4353828b114e) (w 0xf5c1d4830b078e 0xb740188167066e 0xc3a0817505c2 0x1a2018c1fd0f16)) (q (w 0x5d4078879900ea 0x1e2c3d080030e82 0xc6018879d03fa 0x7f43c583d70285) (w 0x1a401887a880d3 0x1e3c040878a8063 0x25a018c1fd0062 0xb8c04140698782))) (q (q (w 0x229a018c03105c2 0x186c41e40818426 0xc6018829503f2 0x1d0401589f70ee5) (w 0x77c39240838006 0x5ac04181e30392 0x5fc30d806308c6 0x1e6417182dd052a)) (q (w 0xb743cc80310172 0xc6001874105c6 0x15e41058371026d 0x19e434040838b9e) (w 0xb741a980630f42 0x1d040c181a105be 0xc40ee87250006 0x54c08e814e8007)))))) (q (q (q (q (q (w 0xc60c0850d025a 0x3c6033810b0269 0x47600180bb167d 0x4cc0bf81071405) (w 0x1a9408b80f1023a 0xa4c2bc86ef0ef6 0x285c15541438006 0x10ba0bac06302a7)) (q (w 0x202457741a183fa 0x6d43b541c98266 0x776281821883b3 0x89a0a9c1b102a5) (w 0x18741288b83008a 0xc2bc85b31362 0x2e413089868437 0x222c504817e844f))) (q (q (w 0xd2c0534247852a 0x496092891485bb 0x51c0a684cb0e0d 0x33404c87d4828f) (w 0xa5430d81470186 0x7f401083e70006 0xeb216fc3c10186 0x60c540889d0506)) (q (w 0xb0c05c80cd0cf6 0xb8621680470002 0x19fc074c0e917b5 0xc144cb867b0056) (w 0x19f407f82e10d1a 0x11c34a83c50ce6 0x2c540d342e1885a 0x2e4453867a85c7)))) (q (q (q (w 0x3fc4bb81f91362 0x19f433a86890086 0x11c00186730d2e 0xa4c2bc82e1085a) (w 0x8a410f85c28087 0x1a44171868307be 0x10ea021c2e10086 0x19c433e867301fa)) (q (w 0x3f621680470086 0x87e23d8ac7037d 0x3a20cdc1410335 0x28c0bb42e181fe) (w 0xd442ae81e30332 0x3fe07f829d13ee 0x5de078808d015d 0xc14e82630aba))) (q (q (w 0x2adc02c82d085db 0xa841c0885a80b3 0x1574078808d0862 0x1643f5829d05da) (w 0x7f400087c7046e 0x1d3401e8021085a 0x7f600187d30e0e 0x3241a9854d0bbd)) (q (w 0xc14e817f0bd2 0x49609282068193 0x81e000828b1625 0x10aa150c34f071d) (w 0x71c14e855d085a 0x224459e896285eb 0x3344d8806d0542 0x1d4421687bb0c3a))))) (q (q (q (q (w 0x157417a80a7036a 0x1f6c387808b053a 0x6d6001829907d6 0x42403686470541) (w 0xa8600182c302fe 0xbd619388291645 0x15520bbc00302ed 0xc4f242f98006)) (q (w 0xbfe001841485f7 0x1772180c00310b5 0xc2a4430b8006 0xc76001854c861f) (w 0x2cf2195c003136d 0xc5d8432f8006 0x236001808c8663 0xf4219cc0030af5))) (q (q (w 0xc4b143418006 0x276001809c8693 0x1208bc003022d 0xc05740058006) (w 0xee001803a815f 0x2620acc00302b1 0xa6402340038006 0xc6e091831a8133)) (q (w 0x2b02035c02b00d5 0x3fc370436596de 0x27721b4c02b0f12 0xa54131888b0a22) (w 0xfac24583690246 0xa6421680470fce 0x5cc01c82308247 0x1a5c400826902e7)))) (q (q (q (w 0xda614580010f5e 0x1af412980c106f9 0x1e2407f86e106d2 0xa6421680470056) (w 0x4dc2f88a0886d3 0x304403893701da 0xdf404482dc81db 0xac3c4880101da)) (q (w 0x11c35e80c104a6 0xda43f942dd8532 0x53c0e5836086d3 0xa2c419810f11c6) (w 0x2304466436b8002 0xda422c81570622 0xa2c419836b0ee2 0xa820abc0010f5e))) (q (q (w 0x78c0944369820a 0x2004460896f08de 0x166406e8303060a 0x403886bd04a6) (w 0x1f043ab80cd014e 0x22622c80888253 0x224181c37d0fe5 0xdbe3e080cd04a6)) (q (w 0xba1b8c0cd06f9 0xdde0ea81b103de 0x65c033806d05ad 0x2c2c1b882df02fe) (w 0x33438d87e70fe6 0x4a41b780890eae 0x10b43e083eb0eae 0x60c03a810e8113))))))) (q (q (q (q (q (q (w 0x4a63e080c10606 0x1d438e823d1791 0x4a4053880101ba 0x1af412982dd0ee2) (w 0x226216808902ae 0x435e80ed1001 0x76206ec1d70f82 0x1f0435e82dd01da)) (q (w 0x1dc2076c02b0f12 0x994091825f0396 0x4a604487f3100e 0x1dc406888d909d1) (w 0x99409181291066 0x7bc2618473042e 0x201c3d7864b0d2e 0xac3c480dd01da))) (q (q (w 0x1fcc400808903ae 0x1a5a091c289085a 0x35443c8add03de 0x9fc540412981a2) (w 0x200409181830252 0xac3c480dd01da 0x376216808903ae 0x119c23280830ca5)) (q (w 0x130c188847305aa 0x1a5c0f786e30ac6 0x10b43e080cd03ae 0x201c06e875704de) (w 0x22a431e40ed8112 0x48e0d186970166 0x5ac2bc88f50cf1 0x11cc10b83250ca6)))) (q (q (q (w 0x1af413986970986 0x3b43c481ed0246 0x2240eb88070f82 0x3b606e8757085a) (w 0x403881ad0d79 0x3b44004123814e 0x3b606e87570246 0x7bc33c807f0985)) (q (w 0x2e5430e80a700c6 0x1a5c2bc882b1002 0x2c2c0f285f90bea 0x1d5c06680ed0fe6) (w 0x1f04044880701ba 0xf041234089885a 0x6cc0c981f681bb 0x2bc033830e81db))) (q (q (w 0x48e1ba8150815f 0x11c216810d0dfd 0xa542d68251019a 0x1bb410081990592) (w 0x544172847102d6 0x2a140de412982aa 0x55409487430676 0x4a60a882e705ca)) (q (w 0x4a4091833b036d 0x48e0a882e502aa 0x29c2c480010d51 0x15740aa82e50676) (w 0x11fc0e44129853a 0x2cac51e80b907e2 0x40415e82b504be 0x1bc4430842d0dfe))))) (q (q (q (q (w 0x5a409181cb0056 0x554172833b0372 0x544094861302a2 0x48c0a881690566) (w 0x55e15a81228253 0x5a617282bb08e1 0x55e0a8815502ae 0x2e0c0488239122d)) (q (w 0x5ac0e982950b5a 0x10b40c4847110c2 0x48c0a882e502aa 0x21820c9c1291126) (w 0xc7c1c483c113a2 0x1eac48b84e308d6 0x8e404882e505d2 0x74c2048155024e))) (q (q (w 0x264c238847302d6 0xb940aa81690312 0x4a4449812302a2 0x55c43c81930dfe) (w 0xba415282328123 0x1662091c15102aa 0x472094c305078e 0xd2c09081170216)) (q (w 0x4a4430842d0dfe 0x175c0a280010d3a 0x1c404885d9014e 0xf0c1944071814e) (w 0x6a41ae813104f2 0x180c2fb855d060a 0x45c067410b853a 0xc7417c85650216)))) (q (q (q (w 0xd9c16482a3040a 0x1e7c0d886ed021a 0x66414f891b0a66 0x1c40a885d7028a) (w 0x33e37f80910bb2 0x48c376810d06a1 0x19c06786ff0332 0xa9c20140cf80da)) (q (w 0x124a085c2e705d2 0x246c1a687a30bc6 0x4b43248199053e 0x48e0a880710d06) (w 0xc0fc812f0545 0xcfc13b41298466 0x1d0c05c81f90d52 0x26c416182a312a6))) (q (q (w 0x157437681510332 0xd241be4131853a 0x297417c8131025e 0x5542eb81450252) (w 0x19c03683eb05d2 0x1bb40cc8151019e 0xc1414e85f70246 0xbf2091c0910bb2)) (q (w 0x10b4430412982d6 0x6ea067c0cf0246 0xb9c0aa87a310aa 0x1964115412382a2) (w 0xd5c20141318512 0x13042528131080a 0xba43d1868303de 0x21e414e855d05ce)))))) (q (q (q (q (q (w 0x54403880cf0246 0x13040f786828247 0x4b4178865f0f46 0x218419c83488263) (w 0x98c05c83c1077e 0x101420f861302fe 0x175c0a281310216 0x157406782e505d2)) (q (w 0x5440388123053a 0x48e182832c8217 0x6640cf84390341 0x192404885d9064e) (w 0x1bfc0388151025a 0x33c41f40718216 0x1c4376829d0aba 0x2fda038c10b0dfe))) (q (q (w 0xfa43a840918366 0x2abc00b8070819f 0x22c200fc22d003e 0x1ea098c05908ca) (w 0xacc008407b971e 0x54617c8116828b 0x2f405d86e70e92 0x1574078834b02de)) (q (w 0x41c17c40bb853a 0x4740bf82c300da 0x3c43738749022e 0x5420abc29d0aba) (w 0x2820b4c6890cea 0x50c083816903d6 0x212c13682c300da 0x2ec0538157017e)))) (q (q (q (w 0xa742ae80e301e2 0x37c07a40a184ca 0x28607180a10e8e 0x1a1c06fc1eb0471) (w 0xd2c1ad80f5014e 0x1574071843d0e8e 0x41c0a840f5853a 0xb0c03686d30d7e)) (q (w 0x55c05f884b06f6 0x157405080f501e2 0x7ac0a140a1853a 0x80c0ef808302d2) (w 0x9ac031806d02d6 0x29c05f884b049e 0x38c07880bb02ae 0xa4c2d9829d0aba))) (q (q (w 0x20c0f587788177 0x18c343816b03be 0xd2c0bf824f014e 0x28405d843d0e8e) (w 0x28614985b301c6 0x292037c02b00dd 0x1b4415f87d10662 0xc3c3e186590b8e)) (q (w 0x10b437e806705f2 0x6bc0ba40bb80da 0x83c0a780bb0636 0x99407c8791033a) (w 0x171c161817f00de 0x60401587790512 0x684050834b014e 0x5143b040bb885a))))) (q (q (q (q (w 0x3ec082814f0da2 0x1e440c080bb0116 0x2841a580a70586 0xb0205dc42d0342) (w 0x98405fcbb7076e 0x9f43e780bb021e 0xa242e3806f04ca 0x684050802b0ef2)) (q (w 0x2aa4130406f885a 0xac13f87788177 0x257411d82fe81eb 0x1f3c104827d1562) (w 0x1f0c144864b01c6 0xf0404e87d081f7 0xcac07d8521057e 0x84c3b080b70636))) (q (q (w 0x182c07a825f041a 0x1de437e87c30512 0x10b40d080a10056 0x6403780bd0172) (w 0xec43e34019885a 0x66425280f58f92 0x2d0c26088fd0306 0x1f2c3e8867903de)) (q (w 0x47401d87c3013a 0x1a1c0318067014e 0x2f400c81350242 0x182c3e186fd00de) (w 0x28414e855d0512 0xc3a00cc42d0342 0x5fc161806d020e 0xa742ae80f1023a)))) (q (q (q (w 0x148414281708077 0x1c5c0a484cf09c2 0xc0401d814b029a 0x246c14a8641022e) (w 0xf341e783c1053e 0xd9c036800480df 0xa742ae80f102fe 0x167c2ff81e8813b)) (q (w 0x39418780050416 0xc341b1809d017a 0x56c0b08701099e 0x1bc227844902be) (w 0xa5432082890b8e 0xa742ae80f10482 0x4d41a7845c800b 0x1f8c10f83ed0fa6))) (q (q (w 0xd143f387db061a 0x192c227844b0892 0x186c14e855d0512 0x2454133406f852a) (w 0xec0a4871b0e1e 0x101c03781170602 0x144e28263080a 0x28401580190286)) (q (w 0x10b40d0829f1236 0xf4c0df400581c6 0x70200cc47b077a 0x404535803b80da) (w 0xee01d813480df 0x60c540810f017d 0x4145842d0342 0x27400c86b6813b)))))))) (q (q (q (q (q (q (q (w 0x1a44e24019800a 0x1a601586a50812 0xc3c036830906a5 0x10e417a80950c66) (w 0x1adc09286b5064e 0xa7c48d85e90d36 0x1ab414e855d01e2 0x1964034809d8d7a)) (q (w 0x1ab435982890b8e 0x2a412a4069846e 0x21441ed8313077e 0x406c828b1066) (w 0x10b40d0801900d2 0x2f6c0354019800a 0xb32034ca8104ca 0x127412d80150576))) (q (q (w 0x5621681a101b2 0x8dc35689c50139 0x178c0d240a18d66 0x27429284090322) (w 0x1aec14e86110d6e 0x2a635982370d5a 0x21f456e801f052d 0x1adc33881ef08ea)) (q (w 0x10b40d080a90306 0x1400c80150056 0x7e15986b08033 0x106c2ff86990d46) (w 0xa742ae8019014e 0x1421680150d5a 0x10c4273808e802b 0x284252809d0682)))) (q (q (q (w 0x25bc26082370d66 0x2e8c35d86b70d5e 0x1a6415786a502ba 0x1a8408681010d46) (w 0x5dc01d40198d5a 0x1abc00c803b8586 0xa74301855d0d36 0x94200cc6ad0d42)) (q (w 0x16cc10089f70226 0x1024047409d8526 0x2c54452875709c2 0x1243a383e70522) (w 0x1304252842d0342 0x65436240a18ea2 0x1d5c47e874f067a 0x1d5414e860302fa))) (q (q (w 0x130425287470142 0x1400c800103de 0x19ec1d0842d0342 0x69a050c0150ea2) (w 0x1e0a053c84f03de 0x29c01140a98236 0x8d407940bd8002 0x6841df8211013e)) (q (w 0x2e3a04fc2f7085a 0xc8404f80d706e6 0x121c17788e50632 0x27e00081ef005e) (w 0x18c3ae813b00bd 0x34c0bf83670446 0x5400c80010172 0xa742ae83a1000a))))) (q (q (q (q (w 0x17a05fc42d0342 0x17e09d816500e6 0x4fc09c817d0edd 0x8741b683be81a7) (w 0x6ec01a8061159a 0x18c0518679010a 0xafc02f800f01a6 0x158c252855d0276)) (q (w 0xa7405e84c3013e 0x5400c800103de 0xe8421681a1000a 0xb241834035817e) (w 0xd3405183f50332 0x180c2ae80b708aa 0x5ac1dd405f853a 0x23443ba875d0f56))) (q (q (w 0x16cc02f81a3006a 0x7bc261809f0526 0x6405080bd0002 0xe8421681a1000a) (w 0x2540644035802a 0x1e7c03883270146 0xa742ae80f1002e 0x1c614f891b0292)) (q (w 0x32419382b30db1 0xa742ae80f1070e 0x22c14f891b0292 0x2561e58262810b) (w 0x1fe43eb80af0602 0x28c187819900a2 0x594045808500da 0x4c446c814900e2)))) (q (q (q (w 0x27c22c8563006a 0x246c00081ef0986 0xa742ae80f1053e 0x6405080bd094a) (w 0x68400a83a1000a 0xafc3394035885a 0x5f434b8b63067a 0xa7430180350d2a)) (q (w 0x1400c80bd094a 0x10b40d080150742 0x1b6c41a806e806b 0xc02028c70f0fb6) (w 0x1be04682ed0796 0x1ffc02882b90151 0x5400c80bd006a 0xa242e383a1000a))) (q (q (w 0x28414e855d0c06 0x1ba01ac42d0342 0x1be14e855d01e2 0xbe405780950615) (w 0x5fc161806d020e 0x1ffc3ed870f00de 0x1be14e855d01e2 0x78c0f781ed07e5)) (q (w 0x401a806f0982 0xe8400280150032 0xd621681a10142 0xb8c33f89d90d2d) (w 0x40f181ef03da 0x5400c803507b6 0xe8421681a1000a 0x3dc257821880df)))))) (q (q (q (q (q (w 0x17a038c4a50d06 0x1c411f80bf0a1e 0x90c14888a50a06 0x25bc027819907b6) (w 0x1400a80190002 0xd426184810742 0x684050806f0982 0x146c047405f885a)) (q (w 0x138402f80590ff6 0xecc1488b15114a 0x8dc02781990486 0x1304261896f094a) (w 0xd41ed800100de 0x68400280150032 0x8a01ac3a1085a 0x157401d40238566))) (q (q (w 0x92a01dc29d0c06 0x1c3c028803b0046 0x180c2ae80350fb6 0x10b40d080a1053a) (w 0x1640cc80f48047 0xd62528237009e 0x8d40ae80b30ef1 0x7bc4b787cf014e)) (q (w 0x130426180350d0e 0xd63e5868703de 0x4d416481990145 0x1ea01dc29d0aba) (w 0xa3c0ef8add0162 0x25bc027818f0486 0x46c04387cf07b6 0x2d940d1813b0ef2)))) (q (q (q (w 0x130c01a87610076 0x1f2c34381ef0982 0xa242e380230f22 0x5400c80010142) (w 0x10b40d083a1000a 0x56036832a800b 0x6628e85030491 0x2b5c12983950d61)) (q (w 0x10ba011c3c1000a 0x5417d4035800a 0x25c07483310212 0x1a6c357802b0d4a) (w 0x19642e3829d0aba 0x5600286ab0512 0x1a844c383691361 0x157434d86af002a))) (q (q (w 0x5600286ab053a 0xa1401dc23d0a41 0x1456b86b1009f 0xcbc18540518782) (w 0x1874036801f073a 0xe6402886a11362 0xf0414e855d002a 0xf0c34d86af15ae)) (q (w 0x5601180050d56 0x1bec002804f0041 0x1456b83c1078e 0x8d401d4015802a) (w 0x1efc2838776803f 0x91a011c02b000a 0x54011803b8182 0x13e4c382468047))))) (q (q (q (q (w 0x1400a80230042 0x14600187f08047 0x8402cc015048d 0x164355405f930e) (w 0x1ac202cc023000a 0x261c05c825f045e 0x3aa037c023000a 0x1a9435d806f04ca)) (q (w 0x13a02cc0590046 0x8c00286ab0056 0xe6a011c059002a 0x541434059800a) (w 0xa7430880050f82 0xadc159827680df 0x1bc3d882c50d9e 0x8402380590f82))) (q (q (w 0x5401d8015000a 0xd0c0d589fc8077 0x1403a819d0386 0x1be03f83d280b3) (w 0xdf430d80b9044e 0xa1400a8005052a 0x1c61be89870046 0x103c27785eb0601)) (q (w 0x1d614a82631116 0xec002802b00bd 0x2e41e989868077 0x11ec1238023000a) (w 0x1aac01180150d6e 0x1ac202fc03b000a 0x48a02fc05f0076 0xb5c0338135009a)))) (q (q (q (w 0x32c2bc888b13ba 0x1361be8293052a 0x1abc00a805f0d66 0xec00286ab0d36) (w 0x5402c804e80bf 0xec00286ab0046 0x1acc18280708047 0x1435580150046)) (q (w 0x17c01d86b10076 0x60c5d18092802b 0x1401080470eee 0x2a0406880b48047) (w 0x18c13288cf030e 0x5400281370106 0x2e4034403b8306 0x54000806b0076))) (q (q (w 0x56405288068077 0x22c36f830f056a 0xaac0c2814f006e 0x1b4022867903de) (w 0x1a5438b87e30f56 0x12e4168835900c6 0x171c1e28787013a 0x187406682890cb2)) (q (w 0xec45089b101f2 0x8c14e855d0526 0xde00a8001000a 0xa742ae803b0525) (w 0xc3c02082d28077 0x8641bf83e70602 0x7bc37182cb0ac6 0x1d0c056867b0112))))))) (q (q (q (q (q (q (w 0x1d4402486e70e92 0x33406380cb080a 0x54000824704c6 0x10bc144864b08b2) (w 0x8c01b80050076 0x5d2011c0150002 0x6c4099813701f2 0x18c00f82aa806f)) (q (w 0x4543a8404182fe 0x8402080cd008b 0xec00083c1000a 0x82027c0150046) (w 0x13c002803b048e 0x3340248044809f 0xec0108023009e 0xf5412d4023800a))) (q (q (w 0x8400a8005008e 0x1dc418403b800a 0x6c4018825b005a 0x143400a80391036) (w 0x54c2348220805b 0x1160d88ab90802 0x1d72024c2370cfa 0x8dc024802d025a)) (q (w 0x5401c8280805b 0xb9c08584a28093 0x1dc0248017802e 0x12628680150012) (w 0x13e45087490099 0x15740bf861d007a 0xa5430d8147053a 0x17e1e2824680b3)))) (q (q (q (w 0x16409780698d2a 0xa64024806b81ce 0x10bc286803b005a 0x40118237000a) (w 0x1bac026402d802a 0x1c63b784610ec6 0x143401d807b8ece 0x411b8005085e)) (q (w 0xc40174083802a 0x2160f781b11162 0x21e00a803903e1 0x143400a8009002e) (w 0x236066840c8117 0x5ac046804f0e99 0x16cc30d8679028e 0x164149829500c6))) (q (q (w 0x8c00280150002 0x20c286803b009f 0xb40f780850116 0x8c11b8005085e) (w 0x11a02cc0150002 0x25240f3407b80f6 0x2ae4018825b0802 0xc62868015025a)) (q (w 0x8dc00a800100f6 0x88203dc005085e 0x6c455c8401036a 0x8dc00a80010ed6) (w 0xb402c807b085e 0x132016c0050046 0x51c1ac87ed0fb6 0xb404c82950c36))))) (q (q (q (q (w 0xb6002802300b2 0xc60f780310115 0x7fc290848103b9 0x8a440d829100b3) (w 0x11203dc0150eba 0x4b4219836b06ee 0x122022c237002a 0x1a2415040318062)) (q (w 0x186c0a3867b019a 0x1260738295020a 0x27430e407b80f6 0x15743bf874d007a) (w 0xa3c02c4083853a 0x411480db03e2 0x3400b4059802a 0x1640f7807a801b))) (q (q (w 0x1ce401d80450062 0x4286800d005a 0x8dc002842f002a 0xa2c0b940178046) (w 0x12c4fb4031802a 0x1f6c06787510cba 0x5400081c70f06 0x16cc14d8873008e)) (q (w 0x12243b580050526 0xb400680170062 0x8dc002842f0a1a 0xb600a80010046) (w 0x100415a82311311 0x5c0168ab903aa 0x540008005085e 0x2c7a00bc023046e)))) (q (q (q (w 0xb600a87ab0072 0xc636b82690d19 0x1d9c3ea82e10072 0x54000879b0efe) (w 0x12e0388046808b 0xb400e82690d29 0x4a405d401d802a 0xf141a2804c805b)) (q (w 0x192c0238147003a 0x186c14e855d0512 0x40228005052a 0xc200ec023002a) (w 0x1dfc3b385d905c2 0x1fc1604031802a 0x11600a828b0a46 0x91c05c806f0175))) (q (q (w 0xa5430d80450782 0xc402cc305008b 0x74145819d04ba 0x540008009008e) (w 0x10ba004c023000a 0x1401d81cb06c2 0x4f200ec0150002 0xee31c81af023e)) (q (w 0xa2c4c8823d0339 0x10bc1e083c50076 0x2e406880d5048e 0x1400a800104b6) (w 0x26004801d803a 0x1401080830ecd 0x12c02780488077 0x2401d80050042)))))) (q (q (q (q (q (w 0x8fc20c403b8046 0x63c29085230cf2 0xf0401d828f0022 0x38401180150002) (w 0x140038009001e 0x10142a9404b80a6 0x16c02582630136 0x17dc004802100ae)) (q (w 0xd40028023053a 0x2c420c85228097 0xf0401d80110522 0x1c004800f01c2) (w 0x12c13d80fd000a 0x3e01a80150002 0x100c02a818f03c1 0x98c04d840506aa))) (q (q (w 0x9ec07e8119001e 0x5400080070096 0xa742fb80090042 0x1e01a80050046) (w 0x3e0c78077147d 0x782008c0330709 0x9e07980270052 0x2c14880b10022)) (q (w 0xbc0f780fd001e 0x5400083c10076 0x6ec01a80090046 0x3a008c017000e) (w 0x82014c02f03de 0x334012403380d6 0xa4401380050042 0x2c07e80b10066)))) (q (q (q (w 0x2e4017802903de 0x1c0dd8011048e 0x8400a8001006a 0x5c00280230012) (w 0x4604e817e800f 0x1ac17e816b0cf1 0x1fc40bd87f9060a 0x1401080150002)) (q (w 0x7e00f87d4804b 0x11741ca84730031 0xe9406680c507ce 0xa5430d80210082) (w 0x9400f83c1000a 0x5400083c1078a 0x13200cc0050042 0x3343a480cd0dce))) (q (q (w 0x6412381fd003f 0x8400b8023002a 0x1e00280070012 0xd62004c0050f75) (w 0x5fc03182ab00b2 0x6600280150002 0x143fc802d0969 0xa2c022819c804b)) (q (w 0x6405c83a5004a 0x1c00483c50fda 0x6600a8023002e 0xa5430d81470099) (w 0x1fb4144864b068a 0x1ffc0408206804b 0x6412380b9004a 0x5401180070012))))) (q (q (q (q (w 0x1d4406680108013 0x1401087830ed6 0x1fc2008c009000e 0x6600a81fd0082) (w 0x5e4033830f0c45 0x10e417e861d137e 0x29743fa87db0ea2 0xf041e28019060a)) (q (w 0x17dc2ae80150002 0x186c0a38011053a 0x8400b8007052a 0x4601180050012) (w 0x5e123801f0fd9 0x8401180070022 0x102003c0050012 0xa340f84009819a))) (q (q (w 0x7b400a80118166 0x23f455982708033 0xac010835d1142 0x96200fc005000e) (w 0x7c06680ef1556 0x1c015802106ba 0x1d8200fc0b7000a 0x7c3a381c501de)) (q (w 0x6411c8043016e 0x140d1854b03da 0x66003802b002a 0x1b6c3a883790ed5) (w 0x7ac0a082d904ca 0xac01080150086 0x168200fc005000e 0x17cc011c00b0576)))) (q (q (q (w 0x8e2012c0050572 0xd4012801f071a 0x10a00cc0070032 0x7b401280150022) (w 0x1c0f68b25000e 0x9e15680068023 0x9c011c0050045 0xd40128011003e)) (q (w 0x400c800703e6 0x7d406d4011802a 0x5400081ed0056 0x40f681411282) (w 0x3f401a4019802a 0x4400381a30032 0x12200cc0150002 0xae40f8881b03d6))) (q (q (w 0xac0108035003e 0x40088005000e 0x200cc019002a 0x1c00c801508b6) (w 0xf9c00484b4803f 0xac01080170782 0x7c00a8001004e 0x1c0088019000a)) (q (w 0x7ec07f84d2800f 0x1e4003801b17b6 0x40a008c0150002 0xa4428f8abf1536) (w 0x1e400881c3084e 0x116400280470002 0x8a008c007002a 0x4600880179662))))))))) (q (q (q (q (q (q (w 0x6600381d1024d 0x11c33d80cd00d1 0x540008079000a 0xd9416d8164803f) (w 0xd400f826903de 0x403c83750022 0x5b200fc007002a 0x1e400c801f057e)) (q (w 0x6600880150002 0x1841d783ff0715 0x30c21382290d22 0x4405880350032) (w 0x54000807906ea 0x3042008c017000e 0x86403e832305e6 0xffc25881e300ba))) (q (q (w 0x1cc27581b306aa 0x73c18a83370122 0x55405c824505d6 0x6ac19a81cd1066) (w 0x14141825d0756 0xd400a8001000e 0x59c1fe8232802f 0x660038b310462)) (q (w 0x6c2f38483002e 0x5400080070086 0x440028047006a 0x5c15f8018802f) (w 0x13ac0434017806a 0x2e8c275401f83de 0x400383170072 0x10c00d8019002a)))) (q (q (q (w 0x1c00b8035002a 0x1403480468037 0x1c00a83ab0172 0x13aa011c0350032) (w 0x20cc27f833701da 0x5400082830072 0x8c00f8019006a 0xd400a80010036)) (q (w 0x5e0038017062e 0x5200dc0cd007d 0x1c5c028401f8256 0xfac003802380be) (w 0xd40028047004f 0x11c003801b0053 0xd400b8011000a 0x8a4258824c802f))) (q (q (w 0x85419980ab07be 0x211a016c007002a 0x8a40d9851f0b0e 0xb1c01c81c307be) (w 0xa2c01a8001000e 0xbe01a8019002a 0x3617580130019 0x3400b8011005d)) (q (w 0xa4400c400d806a 0x4e01a8015005a 0x54016c2df048d 0x6c008801707d6) (w 0xd40028047001a 0xeac0d3400d800e 0x5400380690172 0x1f5200bc005008e))))) (q (q (q (q (w 0x7bc0f8401b8022 0xeac0028359005f 0x5c01480b9000e 0xce00a80010022) (w 0xe0c03a82e105fd 0x27741a287830ed6 0xbc01987ff04c6 0x17dc02383eb060a)) (q (w 0xd4144864b053a 0x1c1d5801b000a 0x400880290172 0x144200bc017002a) (w 0x3fc131809b00ea 0x1d2439e88a1060a 0x17dc066803d0e7e 0xfac003829d0046))) (q (q (w 0x440028035008e 0xc43f64017802e 0x44006865502c6 0xa2c4198035000e) (w 0x6e00a8001002e 0xc05c8231114d 0x11c1f581470036 0x19541a18015000a)) (q (w 0x3414a861b000e 0xe00b8011006a 0x9d400dc74900e9 0x95c0448247074e) (w 0x5416f809b06aa 0x195402383eb000e 0x14001829d0bee 0x5c0088035001a)))) (q (q (q (w 0x5ac33c87fe8007 0x22841e286950436 0x5fc123806300da 0xa6400a8001000e) (w 0x7400280210526 0xe2c13b400d8006 0x224c1128347031a 0x1940f788d90ac6)) (q (w 0x33439f875117b6 0x540008007001a 0x740028021006a 0x24000400d8006) (w 0x1400e8021002a 0x30c1f3401181ba 0x91c1e08007002a 0x44002801d0042))) (q (q (w 0xc002801d0042 0x62c3a84011801a 0x400880cd0552 0x1400e8021002a) (w 0xda006c00d0006 0x5400081e5111a 0x46002801d0042 0x1d4154801f0111)) (q (w 0xd41f580070ea2 0x1445087490042 0x1d543a683050022 0x4600e80050042) (w 0x4432a812707cd 0x34001801d000e 0x3401380348023 0x740108011019a)))))) (q (q (q (q (w 0x222008c0050006 0xfac00380130036 0x740028021006a 0x195416783e68027) (w 0x1d3418282df0026 0xd41f58007002a 0x74002800d0042 0xb2009c0110006)) (q (w 0x1c00a8013019a 0x34010803507d6 0x44001801d000a 0x5044a081f08007) (w 0x54000804303d6 0x2003c003006a 0x36001801501be 0x9400382b11596))) (q (q (w 0xc01580050042 0x66c2a586908023 0xc00a80010022 0xf9c25a83708023) (w 0x4401082b90faa 0x1c001802b000a 0x2c00c800e800f 0x66c07e82b903b6)) (q (w 0xd400a8001000e 0x1e00880030056 0xa7430882af06bd 0xac4006802b0042) (w 0x2e0028003000e 0x4441e080090cf5 0xac4006800b055e 0x8400a8001000e)))) (q (w 0x280030056 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h40 h48 h55 h59 h61 h79 h84 h86 h94 h95 h103 h112 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u38 := (R u48 (R u40 (R u39 Z2013 39) 40) 48)
  have u36 := (R u48 (R u40 (R u39 Z2016 39) 40) 48)
  have u56 := (R u48 (R u40 (R u39 Z2019 39) 40) 48)
  have u8 := (R u48 (R u40 (R u39 Z2020 39) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2082629 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4164 u56 56),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1248,(R u111 Z2317 111),Z3738⟩,⟨Z400,Z1421,Z2690,(R Z3904 u8 8)⟩,⟨(R u15 Z622 15),(R u98 (R Z1745 u66 66) 98),Z3004,Z4001⟩,⟨Z960,(R u34 Z2119 34),Z3493,Z4074⟩⟩,⟨⟨(R u1 Z101 1),Z1285,Z2374,Z3792⟩,⟨(R u65 Z443 65),(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z2751 u125 125),Z3923⟩,⟨(R Z666 u79 79),(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),Z4018⟩,⟨Z1037,Z2170,Z3546,(R Z4095 u56 56)⟩⟩,⟨⟨Z194,Z1341,Z2537,Z3837⟩,⟨(R u15 Z519 15),(R u94 (R Z1547 u86 86) 94),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3942⟩,⟨Z820,(R u98 Z1937 98),(R u63 Z3268 63),Z4036⟩,⟨(R u18 Z1083 18),Z2223,Z3595,Z4123⟩⟩,⟨⟨Z288,(R (R Z1392 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3879⟩,⟨(R Z564 u79 79),(R u34 (R u1 Z1668 1) 34),Z2965,Z3960⟩,⟨(R u18 Z898 18),Z2080,Z3341,Z4055⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2270 u112 112),Z3651,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1259,(R u48 Z2332 48),Z3756⟩,⟨(R Z405 u104 104),Z1427,Z2700,(R Z3910 u8 8)⟩,⟨(R u15 Z632 15),(R u39 Z1765 39),Z3017,Z4006⟩,⟨(R Z964 u84 84),(R u34 Z2131 34),Z3506,Z4078⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1297 18),(R Z2378 u112 112),Z3800⟩,⟨(R u65 Z452 65),Z1490,(R (R Z2776 u38 38) u56 56),Z3927⟩,⟨(R u94 Z707 94),(R u39 Z1867 39),(R Z3198 u61 61),Z4023⟩,⟨Z1044,(R (R Z2191 u47 47) u59 59),Z3572,Z4099⟩⟩,⟨⟨(R u1 Z207 1),(R Z1362 u31 31),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u15 Z529 15),(R u94 (R Z1552 u86 86) 94),Z2920,Z3946⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1955 u104 104),Z3317,Z4042⟩,⟨Z1135,Z2233,Z3615,Z4128⟩⟩,⟨⟨(R u39 Z316 39),Z1398,Z2636,Z3883⟩,⟨Z598,(R u98 (R u65 Z1694 65) 98),Z2972,Z3984⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2089,Z3449,Z4060⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z2275 u112 112),Z3686,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1265,(R u48 Z2342 48),Z3762⟩,⟨(R u1 Z417 1),Z1436,(R (R Z2722 u55 55) u61 61),(R (R Z3914 u8 8) u56 56)⟩,⟨Z638,(R Z1794 u103 103),Z3087,(R Z4010 u56 56)⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z3525,Z4084⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1322 82),(R u48 (R u40 Z2446 40) 48),Z3809⟩,⟨Z497,(R u94 Z1530 94),Z2787,Z3933⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1886,Z3220,Z4028⟩,⟨Z1064,(R u111 Z2197 111),Z3578,Z4114⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨Z541,(R (R Z1631 u16 16) u31 31),(R (R Z2938 u59 59) u61 61),Z3951⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1971 39),Z3323,(R Z4046 u56 56)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2247 u36 36),Z3620,Z4132⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1403,(R (R Z2646 u119 119) u123 123),(R Z3895 u8 8)⟩,⟨Z614,(R u98 Z1731 98),Z2991,Z3988⟩,⟨Z926,Z2097,Z3462,Z4064⟩,⟨Z1228,(R (R Z2297 u47 47) u61 61),Z3716,Z4156⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1274,Z2362,Z3774⟩,⟨(R u1 Z424 1),Z1447,Z2733,Z3918⟩,⟨Z653,(R u98 Z1828 98),(R Z3096 u59 59),Z4014⟩,⟨Z1023,(R u98 Z2158 98),Z3540,Z4091⟩⟩,⟨⟨Z172,(R u82 Z1329 82),Z2499,Z3823⟩,⟨Z512,(R u94 Z1538 94),(R Z2805 u86 86),Z3937⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1900 u103 103),(R (R Z3224 u125 125) u128 128),Z4032⟩,⟨(R Z1072 u86 86),(R u111 Z2207 111),Z3589,Z4119⟩⟩,⟨⟨(R u65 Z238 65),Z1381,Z2594,Z3873⟩,⟨Z548,(R (R Z1657 u95 95) u128 128),(R (R Z2959 u123 123) u125 125),Z3956⟩,⟨(R u18 Z891 18),Z2067,Z3333,Z4050⟩,⟨(R (R Z1177 u95 95) u119 119),Z2258,Z3637,Z4144⟩⟩,⟨⟨Z380,Z1411,(R (R Z2673 u36 36) u56 56),(R Z3900 u8 8)⟩,⟨Z618,(R u98 Z1737 98),Z2997,Z3995⟩,⟨Z937,Z2112,Z3467,Z4069⟩,⟨Z1235,(R u111 Z2303 111),Z3724,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4165,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1251,(R Z2327 u125 125),Z3739⟩,⟨(R Z402 u104 104),Z1423,(R Z2695 u84 84),(R Z3905 u8 8)⟩,⟨Z628,Z1746,Z3007,Z4002⟩,⟨Z961,(R u34 Z2122 34),Z3495,(R Z4075 u56 56)⟩⟩,⟨⟨(R u1 Z102 1),Z1286,Z2375,Z3793⟩,⟨(R u65 Z446 65),(R (R Z1473 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3924⟩,⟨Z671,(R Z1850 u104 104),(R (R Z3122 u123 123) u128 128),Z4019⟩,⟨Z1038,Z2174,Z3559,(R Z4096 u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z1343,Z2538,Z3842⟩,⟨Z522,(R u94 (R Z1548 u86 86) 94),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3943⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 Z1948 98),(R u63 (R u48 Z3270 48) 63),Z4037⟩,⟨(R u18 Z1089 18),(R u48 Z2224 48),Z3596,Z4125⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),Z2966,Z3981⟩,⟨(R u18 (R Z900 u2 2) 18),Z2083,Z3412,Z4057⟩,⟨Z1182,(R Z2271 u112 112),Z3661,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1260,(R u48 Z2333 48),Z3758⟩,⟨Z406,Z1430,Z2707,(R Z3911 u8 8)⟩,⟨(R u15 Z633 15),(R Z1770 u36 36),Z3071,Z4007⟩,⟨(R Z965 u84 84),(R u34 Z2134 34),Z3517,Z4081⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1303 18),(R Z2379 u112 112),Z3801⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),(R (R Z2779 u38 38) u56 56),Z3929⟩,⟨(R u94 Z713 94),(R u39 Z1868 39),(R (R Z3199 u30 30) u61 61),Z4024⟩,⟨Z1046,(R (R Z2193 u47 47) u59 59),Z3574,Z4100⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u15 Z530 15),Z1606,Z2921,Z3947⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 (R u39 Z1959 39) 40),Z3318,Z4043⟩,⟨(R (R Z1151 u31 31) u55 55),(R u48 Z2235 48),Z3616,(R Z4129 u56 56)⟩⟩,⟨⟨(R u15 Z317 15),Z1399,(R (R Z2641 u119 119) u123 123),Z3884⟩,⟨Z606,(R u98 (R u65 Z1695 65) 98),Z2978,Z3985⟩,⟨Z917,Z2093,Z3451,(R Z4061 u56 56)⟩,⟨Z1216,Z2276,Z3697,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1268,(R u48 Z2345 48),Z3763⟩,⟨(R u1 Z420 1),Z1439,(R (R Z2724 u55 55) u61 61),(R Z3915 u8 8)⟩,⟨Z643,(R Z1795 u103 103),(R Z3092 u59 59),Z4011⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z3536,Z4088⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1323 82),(R u48 (R u40 Z2452 40) 48),Z3810⟩,⟨Z498,(R u94 Z1532 94),Z2793,Z3934⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1887,(R u94 Z3221 94),Z4029⟩,⟨Z1065,Z2198,Z3579,Z4116⟩⟩,⟨⟨(R u65 Z232 65),Z1369,(R u98 (R u82 Z2583 82) 98),Z3864⟩,⟨Z542,(R u94 Z1643 94),Z2946,Z3953⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3325,Z4047⟩,⟨Z1156,Z2252,Z3632,Z4141⟩⟩,⟨⟨Z329,Z1404,Z2647,(R Z3896 u8 8)⟩,⟨Z615,(R u98 Z1732 98),Z2992,Z3990⟩,⟨Z934,Z2102,Z3463,Z4065⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R Z2299 u47 47) u61 61),Z3719,Z4157⟩⟩⟩,⟨⟨⟨Z88,Z1277,Z2363,Z3787⟩,⟨(R u1 Z426 1),Z1464,(R (R Z2747 u119 119) u125 125),Z3920⟩,⟨Z654,(R u98 Z1829 98),Z3111,Z4015⟩,⟨Z1025,(R u98 Z2160 98),Z3542,Z4092⟩⟩,⟨⟨Z185,(R u94 (R u82 Z1331 82) 94),Z2512,Z3830⟩,⟨(R u15 Z513 15),(R u94 Z1539 94),Z2898,Z3938⟩,⟨Z814,(R Z1901 u103 103),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4033⟩,⟨(R Z1074 u86 86),(R u111 Z2209 111),Z3591,(R Z4120 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1388 u95 95),Z2598,Z3874⟩,⟨Z554,Z1659,(R (R Z2960 u123 123) u125 125),(R Z3957 u56 56)⟩,⟨(R u18 Z893 18),Z2070,Z3335,Z4051⟩,⟨(R Z1178 u119 119),Z2259,Z3639,(R Z4145 u56 56)⟩⟩,⟨⟨Z384,Z1412,Z2678,(R Z3901 u8 8)⟩,⟨(R u15 Z619 15),(R u98 Z1739 98),Z2998,Z3996⟩,⟨Z938,Z2114,Z3488,Z4071⟩,⟨Z1236,Z2307,Z3726,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4166,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1254,Z2329,Z3741⟩,⟨(R Z403 u104 104),Z1424,(R Z2696 u84 84),(R Z3907 u8 8)⟩,⟨(R u15 Z630 15),(R u39 Z1763 39),Z3015,Z4003⟩,⟨Z962,(R u34 Z2125 34),Z3496,Z4076⟩⟩,⟨⟨(R u1 Z103 1),Z1288,(R Z2376 u112 112),Z3794⟩,⟨(R u65 Z447 65),(R u94 Z1478 94),Z2753,Z3925⟩,⟨(R (R Z694 u16 16) u30 30),Z1852,Z3177,Z4020⟩,⟨Z1039,Z2179,Z3560,Z4097⟩⟩,⟨⟨(R u1 Z205 1),Z1344,Z2539,Z3848⟩,⟨(R u15 Z524 15),(R u94 (R Z1550 u86 86) 94),(R (R Z2911 u104 104) u128 128),Z3944⟩,⟨Z830,(R u98 Z1949 98),(R u63 Z3271 63),Z4039⟩,⟨(R u18 Z1095 18),(R u48 Z2229 48),Z3613,Z4126⟩⟩,⟨⟨(R u15 Z314 15),Z1394,Z2624,Z3881⟩,⟨Z575,(R u98 (R u65 Z1689 65) 98),Z2968,Z3982⟩,⟨(R u82 Z903 82),Z2086,Z3424,Z4058⟩,⟨Z1184,(R Z2272 u112 112),Z3670,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1262,Z2339,Z3759⟩,⟨(R u1 Z408 1),Z1432,Z2719,(R Z3912 u8 8)⟩,⟨(R u15 Z634 15),Z1780,Z3085,Z4008⟩,⟨(R Z966 u84 84),(R u34 Z2137 34),Z3521,Z4082⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1316 82),(R u127 (R u111 Z2420 111) 127),Z3803⟩,⟨(R Z483 u2 2),(R u94 Z1527 94),Z2781,Z3930⟩,⟨Z719,Z1872,(R (R Z3200 u30 30) u61 61),Z4026⟩,⟨Z1048,(R (R Z2195 u47 47) u59 59),Z3575,Z4101⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u15 Z531 15),(R (R (R Z1629 u16 16) u30 30) u31 31),(R (R Z2933 u59 59) u61 61),Z3948⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 (R u39 Z1962 39) 40),Z3319,Z4044⟩,⟨(R (R Z1153 u31 31) u55 55),(R u48 Z2236 48),Z3618,Z4130⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1400,(R (R Z2642 u119 119) u123 123),Z3885⟩,⟨Z612,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),Z2989,Z3986⟩,⟨Z922,Z2094,Z3456,Z4062⟩,⟨Z1217,Z2283,Z3703,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1271,(R Z2354 u38 38),Z3764⟩,⟨(R u1 Z421 1),(R Z1441 u84 84),(R (R Z2726 u55 55) u61 61),(R Z3916 u8 8)⟩,⟨Z651,(R Z1798 u103 103),(R Z3093 u59 59),Z4012⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z3538,Z4089⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u82 Z1325 82) 94),(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3813⟩,⟨Z501,(R u94 Z1533 94),(R Z2801 u86 86),Z3935⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1888,(R u94 Z3222 94),(R Z4030 u56 56)⟩,⟨Z1069,Z2200,Z3582,Z4117⟩⟩,⟨⟨(R u65 Z233 65),Z1370,(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z546,(R u94 Z1646 94),Z2948,Z3954⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,Z3327,Z4048⟩,⟨Z1158,Z2253,Z3633,Z4142⟩⟩,⟨⟨Z332,Z1406,Z2656,(R Z3898 u8 8)⟩,⟨Z616,(R u98 Z1735 98),Z2994,Z3991⟩,⟨Z935,Z2106,Z3464,Z4066⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2300 u47 47) u61 61),Z3721,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1280,Z2364,Z3789⟩,⟨(R u65 Z440 65),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2748 u119 119) u125 125),Z3921⟩,⟨Z663,(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),Z4016⟩,⟨Z1027,(R u98 Z2163 98),Z3543,Z4093⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u94 (R u82 Z1332 82) 94),Z2513,Z3833⟩,⟨(R u15 Z517 15),(R u94 Z1542 94),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3939⟩,⟨Z815,(R Z1904 u103 103),(R u63 Z3265 63),Z4034⟩,⟨Z1075,(R u111 Z2214 111),Z3593,Z4121⟩⟩,⟨⟨Z244,(R (R Z1389 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z558,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z3958⟩,⟨(R u18 Z894 18),Z2076,Z3337,Z4052⟩,⟨(R (R Z1179 u95 95) u119 119),Z2265,Z3641,(R Z4146 u56 56)⟩⟩,⟨⟨Z391,Z1413,Z2679,(R Z3902 u8 8)⟩,⟨(R u15 Z620 15),(R u98 Z1740 98),Z3001,Z3997⟩,⟨Z940,Z2115,Z3489,Z4072⟩,⟨Z1239,(R u111 Z2313 111),Z3733,(R Z4162 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4167,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1256,(R u48 Z2330 48),Z3745⟩,⟨(R Z404 u104 104),Z1426,(R Z2697 u84 84),(R Z3908 u8 8)⟩,⟨(R u15 Z631 15),(R u39 Z1764 39),Z3016,Z4005⟩,⟨Z963,(R u34 Z2126 34),Z3505,Z4077⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1290 18),(R Z2377 u112 112),Z3799⟩,⟨(R u65 Z449 65),(R u94 Z1481 94),Z2762,Z3926⟩,⟨(R (R Z695 u16 16) u30 30),(R u39 Z1866 39),Z3194,Z4021⟩,⟨Z1043,Z2185,Z3561,Z4098⟩⟩,⟨⟨(R u1 Z206 1),Z1349,Z2541,Z3849⟩,⟨(R u15 Z525 15),(R u94 (R Z1551 u86 86) 94),Z2912,Z3945⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1950 98),(R u63 (R u48 Z3274 48) 63),Z4040⟩,⟨Z1129,(R u48 Z2230 48),Z3614,Z4127⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1395,Z2630,Z3882⟩,⟨Z597,(R u98 (R u65 Z1692 65) 98),Z2971,Z3983⟩,⟨(R u82 Z914 82),Z2088,Z3445,Z4059⟩,⟨Z1187,(R Z2274 u112 112),Z3684,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1264,(R u48 Z2341 48),Z3760⟩,⟨(R u1 Z415 1),Z1433,(R (R Z2721 u55 55) u61 61),(R Z3913 u8 8)⟩,⟨Z637,(R Z1793 u103 103),Z3086,(R Z4009 u56 56)⟩,⟨(R Z967 u84 84),(R u98 Z2145 98),Z3524,Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u94 (R u82 Z1319 82) 94),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3806⟩,⟨Z486,(R u94 Z1529 94),Z2782,Z3932⟩,⟨(R u15 Z735 15),(R Z1877 u38 38),(R (R Z3201 u30 30) u61 61),Z4027⟩,⟨Z1063,(R (R Z2196 u47 47) u59 59),Z3577,Z4102⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨Z536,(R (R (R Z1630 u16 16) u30 30) u31 31),(R (R Z2934 u59 59) u61 61),Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u39 Z1965 39) 40),Z3321,Z4045⟩,⟨(R (R Z1154 u31 31) u55 55),(R u48 Z2242 48),Z3619,Z4131⟩⟩,⟨⟨(R u39 Z319 39),Z1401,(R (R Z2645 u119 119) u123 123),Z3886⟩,⟨Z613,(R u98 Z1730 98),Z2990,Z3987⟩,⟨Z924,Z2096,Z3460,Z4063⟩,⟨Z1218,Z2294,Z3706,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1273,Z2361,Z3773⟩,⟨(R u1 Z423 1),(R Z1446 u84 84),Z2732,(R Z3917 u8 8)⟩,⟨Z652,(R u98 Z1827 98),(R Z3094 u59 59),Z4013⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3539,Z4090⟩⟩,⟨⟨Z139,(R u82 Z1328 82),Z2488,Z3816⟩,⟨(R Z510 u66 66),(R u94 Z1536 94),(R Z2804 u86 86),(R Z3936 u56 56)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1898,(R u94 Z3223 94),Z4031⟩,⟨(R Z1070 u86 86),(R u111 Z2203 111),Z3587,Z4118⟩⟩,⟨⟨(R u65 Z237 65),Z1375,(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z547,Z1649,Z2958,Z3955⟩,⟨(R u18 Z890 18),Z2065,Z3328,Z4049⟩,⟨Z1167,Z2257,Z3635,Z4143⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1407,(R (R Z2670 u36 36) u56 56),(R Z3899 u8 8)⟩,⟨Z617,(R u98 Z1736 98),Z2995,Z3992⟩,⟨Z936,Z2109,Z3465,Z4068⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2302 u47 47) u61 61),Z3722,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1282,Z2365,Z3791⟩,⟨(R u65 Z441 65),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3922⟩,⟨Z664,(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),Z4017⟩,⟨Z1032,Z2166,Z3545,Z4094⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u82 Z1334 82),Z2525,Z3835⟩,⟨(R u15 Z518 15),(R u94 Z1545 94),(R (R Z2907 u119 119) u128 128),Z3941⟩,⟨Z817,(R u98 Z1936 98),(R u63 (R u48 Z3267 48) 63),Z4035⟩,⟨(R u18 Z1077 18),(R Z2220 u123 123),Z3594,Z4122⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3876⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z3959⟩,⟨(R u18 Z896 18),Z2077,Z3339,Z4054⟩,⟨(R (R Z1180 u95 95) u119 119),Z2269,Z3644,Z4147⟩⟩,⟨⟨Z396,Z1418,Z2681,(R Z3903 u8 8)⟩,⟨(R u15 Z621 15),(R u98 Z1742 98),Z3003,Z3998⟩,⟨Z941,Z2117,Z3491,Z4073⟩,⟨Z1247,(R u111 Z2315 111),Z3735,(R Z4163 u56 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
