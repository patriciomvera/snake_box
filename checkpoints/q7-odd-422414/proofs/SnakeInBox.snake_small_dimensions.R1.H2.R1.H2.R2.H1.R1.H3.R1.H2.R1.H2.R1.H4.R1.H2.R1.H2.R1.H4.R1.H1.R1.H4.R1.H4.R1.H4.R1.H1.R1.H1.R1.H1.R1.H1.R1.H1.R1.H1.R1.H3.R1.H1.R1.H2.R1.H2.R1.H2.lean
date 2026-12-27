import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2575812 : Store4 := (node (node (node (node (node (lf 90119) (lf 106114751766673) (lf 14832787611) (lf 3178869)) (node (lf 1543675923) (lf 66524279021593) (lf 1892455) (lf 1597603)) (node (lf 990879889489084556) (lf 1876173) (lf 7248609360) (lf 1876163)) (node (lf 11879653543) (lf 663569) (lf 139104597410012) (lf 11879653543))) (node (node (lf 4764852231) (lf 102816485367955) (lf 12839492372788570325020) (lf 15369109520)) (node (lf 14161436819) (lf 12550815898) (lf 1908841) (lf 102266258800686)) (node (lf 123708011454617) (lf 7047094345) (lf 2007157) (lf 138553498501216)) (node (lf 102816082665643) (lf 1744981) (lf 3260709) (lf 102816082665643))) (node (node (lf 1138699) (lf 7852236853) (lf 9298167940976408625308) (lf 10201374744)) (node (lf 12282175639) (lf 68723839311917) (lf 59930565173291) (lf 123157516910646)) (node (lf 1417385) (lf 13758980235) (lf 139104664576181) (lf 136355146301546)) (node (lf 11611234445) (lf 16443416725) (lf 3211577) (lf 11611234445))) (node (node (lf 1171471) (lf 12282380438) (lf 63229100089443) (lf 10469810204)) (node (lf 3959644179) (lf 581699) (lf 8389501005) (lf 136351925076026)) (node (lf 96218610196615) (lf 14027432077) (lf 16712106216) (lf 96218610196615)) (node (lf 26941189365777) (lf 15101272277) (lf 3162451) (lf 26941189365777)))) (node (node (node (lf 1335431) (lf 63225610018867) (lf 14765670554) (lf 3252619)) (node (lf 5570224147) (lf 33539064487979) (lf 56631493189671) (lf 1335397)) (node (lf 213014) (lf 6912811079) (lf 1990771) (lf 15705071722)) (node (lf 15637749897) (lf 123709085556881) (lf 3227907) (lf 15637749897))) (node (node (lf 10134560903) (lf 133602945163411) (lf 15101304989) (lf 136349106503696)) (node (lf 954862087250813074) (lf 35738222026805) (lf 66527500755017) (lf 123156980039726)) (node (lf 1008911880453062808) (lf 15638012103) (lf 68727329415253) (lf 15705350250)) (node (lf 129205167055019) (lf 6241853525) (lf 3211559) (lf 129205167055019))) (node (node (lf 2885902347) (lf 16443154581) (lf 6510313560) (lf 133051108442136)) (node (lf 48932092846103) (lf 95507501207548606221221916) (lf 59380809154602) (lf 128655075131446)) (node (lf 1876141) (lf 5436448843) (lf 9298262528114529304756) (lf 138555109113976)) (node (lf 26941189349391) (lf 118761350283414) (lf 3178821) (lf 26941189349391))) (node (node (lf 3154255887) (lf 66524279136309) (lf 8634112179769926238370) (lf 133051376877596)) (node (lf 102814874558603) (lf 1630403) (lf 139104127639725) (lf 123158187999296)) (node (lf 127005875364007) (lf 5033746447) (lf 2072701) (lf 127005875364007)) (node (lf 35737416622097) (lf 16711950553) (lf 3211609) (lf 35737416622097)))) (node (node (node (lf 1597579) (lf 63225878470707) (lf 68725987057749) (lf 85771570872336)) (node (lf 10403094675) (lf 270248416591036442) (lf 56631426072614) (lf 15704809578)) (node (lf 88521223381137) (lf 13490512007) (lf 63779392602162) (lf 16644595832)) (node (lf 58827026571307) (lf 1522262859110170642) (lf 3326211) (lf 58827026571307))) (node (node (lf 11208417415) (lf 8929061900174174208146) (lf 14832738461) (lf 10939990040)) (node (lf 1677910023) (lf 33539064504349) (lf 108807751456828358694338600) (lf 128654538260526)) (node (lf 417827) (lf 14027399305) (lf 66528305913909) (lf 16644874360)) (node (lf 3288703019) (lf 14564368595) (lf 3195179) (lf 3288703019))) (node (node (lf 10403045515) (lf 30239992635415) (lf 123709890961569) (lf 10940022812)) (node (lf 720660063086346376) (lf 4362567736) (lf 15772442827) (lf 105565599039546)) (node (lf 30239724216359) (lf 7315529805) (lf 66528306077753) (lf 30239724216359)) (node (lf 26391433494542) (lf 66526963769429) (lf 3342661) (lf 26391433494542))) (node (node (lf 122887) (lf 66524279136297) (lf 827491) (lf 11678277678)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 1925351) (lf 128655746220096)) (node (lf 1384489) (lf 4966629390) (lf 68727262249020) (lf 1384489)) (node (lf 4362477609) (lf 16711884953) (lf 3162467) (lf 4362477609)))) (node (node (node (lf 1105927) (lf 92487031319405306755432466) (lf 68725987057693) (lf 102264245534736)) (node (lf 12013723795) (lf 32438948806682) (lf 15638257831) (lf 16644333688)) (node (lf 123705863938193) (lf 5436416071) (lf 134156727894226) (lf 126458870415456)) (node (lf 58827831861259) (lf 1990867) (lf 3244315) (lf 58827831861259))) (node (node (lf 110510650499207) (lf 7852171315) (lf 139103322218701) (lf 105563317338136)) (node (lf 10256632912558071889926) (lf 68723570860061) (lf 1049465172316979368) (lf 102266795671606)) (node (lf 1466531) (lf 7181279307) (lf 139104933028083) (lf 133056342933606)) (node (lf 4094042157) (lf 16443449557) (lf 3244337) (lf 4094042157))) (node (node (lf 86321394720907) (lf 30239925518358) (lf 123709823778976) (lf 105563585773596)) (node (lf 1269787) (lf 1581232) (lf 8389501035) (lf 15369453626)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 66528238960696) (lf 88858040197222780681601030)) (node (lf 11879702695) (lf 53332287234073) (lf 3162443) (lf 11879702695))) (node (node (lf 6493974569610265067656) (lf 66524279119897) (lf 1876195) (lf 12483584058)) (node (lf 270231922305826828) (lf 1679561) (lf 7315726417) (lf 15033172035)) (node (lf 3825606697) (lf 6510223433) (lf 16980541676) (lf 3825606697)) (node (lf 97318524526737) (lf 123709622395033) (lf 3342697) (lf 97318524526737))))) (node (node (node (node (lf 9518817198302440800262) (lf 797232803100295312) (lf 14832722075) (lf 3277173)) (node (lf 1812111379) (lf 94298575369917379513745432) (lf 57731273482311) (lf 15033172003)) (node (lf 990878240020267148) (lf 1876181) (lf 7248609328) (lf 15435874371)) (node (lf 11342766217) (lf 6510223437) (lf 3162371) (lf 11342766217))) (node (node (lf 2617434119) (lf 133603213615283) (lf 15101305045) (lf 126453501706256)) (node (lf 46732801122323) (lf 12550750362) (lf 8121032807) (lf 105564793733166)) (node (lf 123708011454609) (lf 7047159881) (lf 68727597867123) (lf 15435874405)) (node (lf 102815948431499) (lf 5973385299) (lf 3309861) (lf 102815948431499))) (node (node (lf 1812062219) (lf 4279914871868140961812) (lf 1843297) (lf 15369175064)) (node (lf 12282159251) (lf 68723839311901) (lf 58830516477995) (lf 12214640694)) (node (lf 1482921) (lf 15772246155) (lf 139104933028053) (lf 138554169589866)) (node (lf 15906218155) (lf 14497235142) (lf 3277117) (lf 15906218155))) (node (node (lf 1140973579) (lf 12282282134) (lf 106993846205060452603936802) (lf 15369207836)) (node (lf 3959644171) (lf 614467) (lf 8389500973) (lf 138550948364346)) (node (lf 100616656707719) (lf 15906611405) (lf 16712106200) (lf 100616656707719)) (node (lf 3288719405) (lf 16711885013) (lf 3277139) (lf 3288719405)))) (node (node (node (lf 1597575) (lf 32439150206995) (lf 14765605018) (lf 3187075)) (node (lf 3422773267) (lf 33539064487963) (lf 57181517660230) (lf 15435874339)) (node (lf 213006) (lf 6912794631) (lf 64329148424243) (lf 16241279043)) (node (lf 1044931881915957384) (lf 123709085524113) (lf 3260675) (lf 1044931881915957384))) (node (node (lf 11208302727) (lf 133603213598867) (lf 16980353237) (lf 138548129792016)) (node (lf 954862087519248530) (lf 35738222026797) (lf 66527500754985) (lf 11677769774)) (node (lf 1335331) (lf 13490512009) (lf 68727329415221) (lf 16241279077)) (node (lf 129205167022219) (lf 7852466261) (lf 3309863) (lf 129205167022219))) (node (node (lf 5033385995) (lf 1499191) (lf 6510313552) (lf 136349643374616)) (node (lf 396347555212083220) (lf 95509714816837451367415836) (lf 58830449360938) (lf 133053121708086)) (node (lf 1876149) (lf 6241755211) (lf 9298276040562678857908) (lf 1876149)) (node (lf 26941189316623) (lf 14497136790) (lf 3195205) (lf 26941189316623))) (node (node (lf 3154239499) (lf 35737953558569) (lf 8929260084949279064226) (lf 136349911810076)) (node (lf 10537361547) (lf 1663171) (lf 139104127393965) (lf 12885729344)) (node (lf 127005875298439) (lf 5369315398) (lf 68727329366109) (lf 127005875298439)) (node (lf 4362477615) (lf 15101272217) (lf 3244381) (lf 4362477615)))) (node (node (node (lf 1335443) (lf 63225610002451) (lf 53332555767837) (lf 10939924496)) (node (lf 12013707411) (lf 32989308665898) (lf 15638257891) (lf 16241279011)) (node (lf 106113677893785) (lf 15503777927) (lf 63228495937586) (lf 16913031292)) (node (lf 58827831877675) (lf 1745107) (lf 3350935) (lf 58827831877675))) (node (node (lf 13355901063) (lf 1482805) (lf 16980353181) (lf 95667712540696)) (node (lf 3691192343) (lf 68723570860085) (lf 136904835915977) (lf 133052584837166)) (node (lf 811043) (lf 15638143177) (lf 112434528969722038816768052) (lf 16912449637)) (node (lf 4094009387) (lf 14832804051) (lf 3244331) (lf 4094009387))) (node (node (lf 11476885643) (lf 30790016974886) (lf 123709622460577) (lf 95667980976156)) (node (lf 972861642219094152) (lf 4362567728) (lf 15772246187) (lf 13087752250)) (node (lf 56628540153895) (lf 7315628109) (lf 66528305946681) (lf 56628540153895)) (node (lf 25841342136334) (lf 53332287332377) (lf 3211591) (lf 25841342136334))) (node (node (lf 385039) (lf 66524279136281) (lf 860261) (lf 12214255651)) (node (lf 837755303000948874) (lf 1646787) (lf 1925295) (lf 133053792796736)) (node (lf 3288670247) (lf 1712209) (lf 68727262117948) (lf 3288670247)) (node (lf 4362477585) (lf 136904298930389) (lf 3309923) (lf 4362477585)))) (node (node (node (lf 1006706695) (lf 102816619602099) (lf 68725718556701) (lf 105562780467216)) (node (lf 14161207443) (lf 102816351084699) (lf 128108608413863) (lf 16912449571)) (node (lf 123708011454621) (lf 5973286983) (lf 134156727894194) (lf 128657893703776)) (node (lf 90067113590792198824411146) (lf 1728659) (lf 3178789) (lf 90067113590792198824411146))) (node (node (lf 92919001391241) (lf 4094107701) (lf 123709890863261) (lf 10201096216)) (node (lf 10268893331) (lf 35738221977629) (lf 1117020815994978472) (lf 105565330604086)) (node (lf 1859747) (lf 7181262859) (lf 136905641320661) (lf 136354877866086)) (node (lf 7315267629) (lf 14564368533) (lf 3277107) (lf 7315267629))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 123709555343520) (lf 10469531676)) (node (lf 1946378259) (lf 1581216) (lf 7315742797) (lf 126456320278586)) (node (lf 88859811084653856798556166) (lf 13758980237) (lf 66528238829624) (lf 88859811084653856798556166)) (node (lf 11745452199) (lf 66526963769369) (lf 3195211) (lf 11745452199))) (node (node (lf 7674638247921714299016) (lf 35737953443865) (lf 1908965) (lf 12885426211)) (node (lf 414364153013288980) (lf 1745097) (lf 7315726385) (lf 15033983072)) (node (lf 3288670217) (lf 663625) (lf 16980541660) (lf 3288670217)) (node (lf 106114751783081) (lf 136904298930329) (lf 3178861) (lf 106114751783081))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 14765670602) (lf 3309941)) (node (lf 1812127763) (lf 94300641405253634983526424) (lf 57731273482279) (lf 15033720928)) (node (lf 990879889489035404) (lf 1026937276964864194) (lf 7248412720) (lf 15436636262)) (node (lf 15637749927) (lf 6510223433) (lf 3187075) (lf 15637749927))) (node (node (lf 4764917767) (lf 102816619585683) (lf 15101305037) (lf 128652524994576)) (node (lf 10182981059645284720658) (lf 102816283967642) (lf 7047274569) (lf 11677491246)) (node (lf 864779649611399312) (lf 14027399367) (lf 66528306159701) (lf 15436914790)) (node (lf 129205167038635) (lf 6241820755) (lf 3326245) (lf 129205167038635))) (node (node (lf 2885804043) (lf 12148170901) (lf 53332555800657) (lf 126454038577176)) (node (lf 12282159239) (lf 68723570810909) (lf 59380809351242) (lf 15369420854)) (node (lf 1876137) (lf 1053954476615417994) (lf 139104933028021) (lf 136355683172466)) (node (lf 15906250925) (lf 118761350283414) (lf 3326269) (lf 15906250925))) (node (node (lf 3154255887) (lf 100617260679318) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 10404224881745549475850) (lf 680003) (lf 110016824868412175078228012) (lf 12885450816)) (node (lf 127005875314855) (lf 5436432399) (lf 136905574121688) (lf 127005875314855)) (node (lf 35737416622121) (lf 14564368537) (lf 3293523) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 63225878454323) (lf 14094516378) (lf 3219847)) (node (lf 5570256915) (lf 33539064422427) (lf 57181517660198) (lf 15436374118)) (node (lf 180238) (lf 12027736542807803314182) (lf 63779392733266) (lf 16241942642)) (node (lf 1400875) (lf 114912656949392) (lf 3285391) (lf 1400875))) (node (node (lf 13355786375) (lf 6863008549520194945170) (lf 14832803997) (lf 85772107743256)) (node (lf 1237015) (lf 35738222026781) (lf 8121032777) (lf 15369355310)) (node (lf 319523) (lf 14564335817) (lf 68727597867093) (lf 16242221170)) (node (lf 8633859947400709554314) (lf 7852499029) (lf 3326247) (lf 8633859947400709554314))) (node (node (lf 5033517067) (lf 31339772796951) (lf 6510280784) (lf 138548666662936)) (node (lf 396347555212083208) (lf 1581121) (lf 130307900334283) (lf 136351656640566)) (node (lf 1026919682631073954) (lf 7315497035) (lf 2039929) (lf 1026919682631073954)) (node (lf 26391433527334) (lf 14094483606) (lf 3227973) (lf 26391433527334))) (node (node (lf 122891) (lf 35737953558553) (lf 8929278099347788546210) (lf 138548935098396)) (node (lf 12550643867) (lf 1728707) (lf 1067481769849749676) (lf 15369502784)) (node (lf 6715398561535624495238) (lf 5369315342) (lf 68726792364093) (lf 6715398561535624495238)) (node (lf 3288719377) (lf 16711885001) (lf 3342685) (lf 3288719377)))) (node (node (node (lf 1597587) (lf 63225878437907) (lf 68725987057741) (lf 95667175669776)) (node (lf 14161191059) (lf 32989308665882) (lf 128108608643271) (lf 16241680498)) (node (lf 123705863938201) (lf 1035937878814244998) (lf 134706483716275) (lf 15033213024)) (node (lf 58827831894059) (lf 16309199059) (lf 3178773) (lf 58827831894059))) (node (node (lf 13356032135) (lf 3825639475) (lf 139103322218709) (lf 100065759117336)) (node (lf 3691175955) (lf 33539064438813) (lf 136904835915945) (lf 136351119769646)) (node (lf 1368227) (lf 15638012041) (lf 112434676543674628493180980) (lf 16913309820)) (node (lf 3020251149) (lf 16443416787) (lf 3309867) (lf 3020251149))) (node (node (lf 13624369291) (lf 30790016974870) (lf 123709823844560) (lf 100066027552796)) (node (lf 972865490711134344) (lf 4362534960) (lf 1062978719843958954) (lf 123157785346106)) (node (lf 30239724199943) (lf 14027432139) (lf 66527500640313) (lf 30239724199943)) (node (lf 97318524510375) (lf 66526426865689) (lf 3293511) (lf 97318524510375))) (node (node (lf 96216999387271) (lf 35737953542169) (lf 893029) (lf 12215148598)) (node (lf 1286173) (lf 1679555) (lf 1892527) (lf 136352327729216)) (node (lf 3825541159) (lf 6510223437) (lf 68726725247036) (lf 3825541159)) (node (lf 91880723694654925561987088) (lf 123709622493337) (lf 3342691) (lf 91880723694654925561987088)))) (node (node (node (lf 1543626759) (lf 100617462112403) (lf 68725718491165) (lf 13087408144)) (node (lf 12013756563) (lf 102816283967642) (lf 15504007367) (lf 16912769148)) (node (lf 106113677861009) (lf 7047028807) (lf 134156727763122) (lf 133055940280416)) (node (lf 90068884478223274941366282) (lf 16309182611) (lf 3195173) (lf 90068884478223274941366282))) (node (node (lf 900812294115631238) (lf 7852204085) (lf 139103322218653) (lf 13087473688)) (node (lf 100615582834823) (lf 68723839311925) (lf 1925227) (lf 12214362166)) (node (lf 10773348927599370633250) (lf 12175328511995280900106) (lf 136905641320629) (lf 138553901154406)) (node (lf 7315365933) (lf 16443482325) (lf 3309875) (lf 7315365933))) (node (node (lf 95118293082253) (lf 100617260679318) (lf 1013430876934635680) (lf 13087506460)) (node (lf 1946378251) (lf 12953452704) (lf 7315742765) (lf 128655343566906)) (node (lf 88859811120682653817520134) (lf 14832771277) (lf 66527433523256) (lf 88859811120682653817520134)) (node (lf 792729753094504590) (lf 66526426767385) (lf 3244363) (lf 792729753094504590))) (node (node (lf 7674638256168252850316) (lf 66524816023593) (lf 1941733) (lf 12886237248)) (node (lf 414364153013288972) (lf 1876169) (lf 7315529777) (lf 1876035)) (node (lf 7046832169) (lf 794705) (lf 16980476124) (lf 7046832169)) (node (lf 97318524493969) (lf 9150593986187708924056) (lf 3244397) (lf 97318524493969))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 120960373571738) (lf 3342709)) (node (lf 3422740499) (lf 1531963) (lf 57731273252903) (lf 1876003)) (node (lf 1812127759) (lf 1630279) (lf 6979977264) (lf 15704342595)) (node (lf 15637815465) (lf 6510223377) (lf 3195139) (lf 15637815465))) (node (node (lf 4765048839) (lf 133603213631667) (lf 16980386013) (lf 133050571571216)) (node (lf 99516339658901) (lf 102816283967642) (lf 7047274537) (lf 13087653934)) (node (lf 1008894837687255184) (lf 14564270279) (lf 66528306159669) (lf 15704342629)) (node (lf 102816082649227) (lf 7852433491) (lf 3162407) (lf 102816082649227))) (node (node (lf 5033287691) (lf 16443154611) (lf 53332488683600) (lf 128653061865496)) (node (lf 819738705199775878) (lf 68723570745373) (lf 59380809351210) (lf 126456051843126)) (node (lf 1482925) (lf 1679437) (lf 9150688575524852891828) (lf 138554706460786)) (node (lf 1433647) (lf 14497235094) (lf 3350935) (lf 1433647))) (node (node (lf 139279) (lf 35737953558581) (lf 133606435250403) (lf 128653330300956)) (node (lf 10537361555) (lf 811075) (lf 139104127639757) (lf 13087801408)) (node (lf 100617059360903) (lf 5436399631) (lf 16712007896) (lf 100617059360903)) (node (lf 3288719401) (lf 15101272265) (lf 3342675) (lf 3288719401)))) (node (node (node (lf 1335435) (lf 32439284424723) (lf 1810525) (lf 83572547584016)) (node (lf 5570453523) (lf 32439015923739) (lf 57181517430822) (lf 15704342563)) (node (lf 1745010702) (lf 15503794375) (lf 63779392733234) (lf 16643981379)) (node (lf 32438747504683) (lf 1728595) (lf 3293443) (lf 32438747504683))) (node (node (lf 10134610055) (lf 8929043885775664726162) (lf 16980353229) (lf 10200834072)) (node (lf 1677910035) (lf 68723839311931) (lf 8121032745) (lf 126455514972206)) (node (lf 352291) (lf 15638077641) (lf 68727597867061) (lf 16643981413)) (node (lf 8633913991695749628042) (lf 6241820693) (lf 3162411) (lf 8633913991695749628042))) (node (node (lf 13624254603) (lf 31339772698647) (lf 123709890961617) (lf 10469269532)) (node (lf 84122774184073) (lf 35738222010417) (lf 130307900137643) (lf 138550679928886)) (node (lf 1368103) (lf 6241787981) (lf 66528306077785) (lf 1368103)) (node (lf 26391433527310) (lf 1777753) (lf 3293509) (lf 26391433527310))) (node (node (lf 3154239495) (lf 66524816023607) (lf 1876069) (lf 11677319203)) (node (lf 12550627475) (lf 1859779) (lf 1135037413527748780) (lf 126456722931776)) (node (lf 8486285992611741450374) (lf 5369282574) (lf 68727262249052) (lf 8486285992611741450374)) (node (lf 4362477613) (lf 14564270233) (lf 3318163) (lf 4362477613)))) (node (node (node (lf 873787397950750854) (lf 92484965266054652776169490) (lf 53332555702301) (lf 100065222246416)) (node (lf 10403111059) (lf 32989308600346) (lf 15638257863) (lf 16643981347)) (node (lf 106113677893777) (lf 1646665) (lf 134706483585203) (lf 15369764960)) (node (lf 58827026554891) (lf 16309199059) (lf 3211543) (lf 58827026554891))) (node (node (lf 92918464454791) (lf 4094074931) (lf 123709890928797) (lf 102264782405656)) (node (lf 3691175943) (lf 68723570860077) (lf 136904835670185) (lf 138550143057966)) (node (lf 1400995) (lf 1663051) (lf 112434676557187076642734132) (lf 128658296356966)) (node (lf 7315234859) (lf 14832836821) (lf 3326251) (lf 7315234859))) (node (node (lf 13624500363) (lf 30790016876566) (lf 123709823844512) (lf 102265050841116)) (node (lf 972865490711117960) (lf 12953452704) (lf 1941613) (lf 12483076154)) (node (lf 56628540203047) (lf 14832738507) (lf 66528238960728) (lf 56628540203047)) (node (lf 11879702699) (lf 66526963769417) (lf 3342663) (lf 11879702699))) (node (node (lf 95667109314694) (lf 66524816023605) (lf 958565) (lf 12482723875)) (node (lf 51131384569883) (lf 1745091) (lf 15705358510) (lf 138551351017536)) (node (lf 7046766631) (lf 663629) (lf 139104597410012) (lf 7046766631)) (node (lf 106114751783085) (lf 136904298930377) (lf 3309929) (lf 106114751783085)))) (node (node (node (lf 2617368583) (lf 133602945179827) (lf 12839366271999003951132) (lf 123154966773776)) (node (lf 14161240211) (lf 12550815914) (lf 1044962122311188646) (lf 100067235512366)) (node (lf 123705863905425) (lf 5973352521) (lf 133605831098546) (lf 136354475212896)) (node (lf 90068884532266470469812234) (lf 16309182611) (lf 3227941) (lf 90068884532266470469812234))) (node (node (lf 900812294652502150) (lf 4094074901) (lf 139103053717661) (lf 123155503644696)) (node (lf 10268893319) (lf 35738221912093) (lf 59930565173323) (lf 13087719478)) (node (lf 1417379) (lf 15772262603) (lf 139104664576213) (lf 133056611369066)) (node (lf 11879686315) (lf 14832803989) (lf 3326259) (lf 11879686315))) (node (node (lf 918828892453707914) (lf 12282380454) (lf 1859683) (lf 123155772080156)) (node (lf 3959660571) (lf 12953452704) (lf 68726792478765) (lf 133053390143546)) (node (lf 100617059377319) (lf 15906513101) (lf 136905574121688) (lf 100617059377319)) (node (lf 1450033) (lf 12691900403601361141784) (lf 3342667) (lf 1450033))) (node (node (lf 7674638256168252850312) (lf 66524816023577) (lf 2007269) (lf 1597475)) (node (lf 720662262378037388) (lf 1745101) (lf 7047094321) (lf 1597541)) (node (lf 7046897705) (lf 6510223377) (lf 139104597410012) (lf 7046897705)) (node (lf 106114751783057) (lf 14832787659) (lf 3285391) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aa23a5c3990785 0x13923a6c61f03da 0x7cc351474f88ea 0x7ac30d475183da) (w 0xdaa3a8c7510c2a 0x6ec272475386fa 0x1d5623a85010a0e 0x1d5e17082e70915)) (q (w 0x1d6609681330919 0x141a3adc32d0609 0x128c38f475d8ea2 0xf6c322475f8e32) (w 0x1c623b1c4a30ec3 0xb523b0c73b0ec2 0xfbc182476583e6 0x1d9e251855687df))) (q (q (w 0x1d6a3b4c3870c45 0x18242fe475b86aa 0x1db6272859f0ed7 0xbc4272876b0b99) (w 0x1dae0ab81cc89cb 0x98a3b7c18d0545 0x89c14f477182ce 0x1dd60f582d48ee7)) (q (w 0xf2a3bbc0ad04c1 0x128c3ae4779817e 0x1dee0ca81ce8ebb 0xb5422685550a0d) (w 0x4e411580168efb 0x1e0613782528eff 0x14be29782b30ae1 0x1e0e192832d0795)))) (q (q (q (w 0x4323c2c4a30ab9 0x70c2bc47878166 0x1e2e15782d08f13 0x1e3608981150dd1) (w 0x1e3e37484270ded 0x115c22c83b10eb5 0x159a3adc40b0812 0x3ac00b479187e2)) (q (w 0x3b4369867901ce 0x1a74389801681cf 0x1b9c33e80168f27 0x1a1437d80168cfb) (w 0x1b4c33c80168d0b 0xbc42c985d08cf3 0x10d418247958b4a 0x71416e47978872))) (q (q (w 0xf961f283ee8f33 0xfbe23e847f0af1 0x1e6e008801501e5 0x1e7617582ed0809) (w 0x15da3cfc2050529 0x5a3d0c47d08fe 0xc1233ac6bf0cea 0xfc42b147a3885e)) (q (w 0x1ba4137871e8f4b 0x7dc0a647a78d82 0x1ea639a869d0d6e 0x168410c858d0b75) (w 0x1ea40fd86b68b1b 0x1ea62e482f08b77 0x1a7639a869d0299 0x164e09e85930b49))))) (q (q (q (q (w 0xa7a2d2c5390ac5 0x146a3d5c2d9037e 0x9923d6c47908fe 0xf323d7c1350272) (w 0x4f23d8c2e905da 0x14e428d476d8eda 0x1ed629c855e8f67 0x19b23dbc12105b5)) (q (w 0xb4a3dcc2af055a 0xab433247bb8586 0xab436f47bd8db6 0xb0c35b47bf8cd2) (w 0x128c24747c18ca6 0x19c435380168f87 0x1ec43d780168ce3 0x1f16230871a8f5f))) (q (q (w 0x1f1e23c847f0a31 0x19920b7c13502dd 0xa7a3e4c6db01be 0x11fc2b047cb8436) (w 0xd7c27747cd88f6 0x65414b44ef88fa 0xba417683c48f9f 0x1f463058582878b)) (q (w 0x1f4e09e80030b36 0x156a0c8c191032e 0x6540e947d58a4a 0x1d0413786f08faf) (w 0x1f6e102825c8fb3 0x160e2c285830005 0x14422c2c5210ae1 0x9bc32547dd8a46)))) (q (q (q (w 0x65435a47df84da 0x55c0e947e18dc2 0x1f960ab84908fc7 0x11ae09d847908d5) (w 0xb523f3c4190add 0x14842bb47e984de 0x1fb6290857a8fd7 0x1014215c42b0f45)) (q (w 0x3bc1cd840c8f47 0x1fc61dc85468fdf 0x1fce13980b304a9 0x1faa3fac2470af5) (w 0x10223f5c50d09ae 0x84414a47f781de 0x1fee26b857c8ff3 0x1ff617582ed0819))) (q (q (w 0x17622f0c60b0bc1 0x150c2bd45d98c16 0x20060ef85048fff 0x1bd2401c4d90ae9) (w 0xe64206480584e6 0x202626c8504900f 0x1962405c4250609 0x128c2ac480d8572)) (q (w 0x20461db8304901f 0xc12409c327078d 0xf9c18248158772 0xfdc182481787c2) (w 0x206e0ca86d09033 0x1bc240ec4231015 0x131240fc6ef08c2 0x14842af47eb8fd6)))))) (q (q (q (q (q (w 0x12842b348218942 0x13be3cc84ee9047 0x18c631e8631002d 0x17223ccc1df05bd) (w 0x172617880030fa2 0x1f4627a84f308d1 0x2096103820f0fa5 0xd7622d835d08ad)) (q (w 0x4f2413c227054d 0xcb422b47958f2a 0x11e4234482988b2 0x20ae1cc83c688d3) (w 0x1462416c3e50ef1 0xe5c204882f877a 0x20ce213857a9063 0x4f2409c8130799))) (q (q (w 0x364084458d8b1a 0x10341ab8408906b 0x48c1c48458906f 0x20ee291855a9073) (w 0x102420280550689 0x20fe16182d0907b 0x210612385170a8d 0x115422b81190719)) (q (w 0x144a421c2ff05f6 0x1312422c4cb051e 0x44c16d484789b2 0xfe41fa83049093) (w 0x20661f988189097 0x42a426c247053d 0x37c084484f80ce 0xbac1c9830490a3)))) (q (q (q (w 0x2156039810a90a7 0x215e25283850a01 0x112a42cc37d0a09 0xdf4280485b86fa) (w 0x217e033810c90bb 0x1132413c1ab104d 0xdf4226486186f2 0x219620c844890c7)) (q (w 0xbc2433c07b0c29 0x128c24545d18ba2 0x21ae030810c90d3 0xf0a436c11f08b5) (w 0xae42ba486f862a 0xf0c01983c690e3 0x21ce1e785668067 0x111a437c03310dd))) (q (q (w 0xfa42b14875879e 0x21e61f4845490ef 0x97c130803102dd 0x21f6250850090f7) (w 0x21fe1b183590809 0x22061b1835f08a9 0x9fc441c11f0c65 0x1a8c281855d0ea2)) (q (w 0x221e1b98500910b 0xbc2444c33706d5 0x14e42bb45cd8b9a 0x21d61be88749117) (w 0x21d2446c3070791 0x103c42d4875881e 0xc1419f8405111f 0x1012448c6ad0d4e))))) (q (q (q (q (w 0x1aa4449c33f084a 0x1ab435383051122 0x22561be84469123 0x159c0c2c1850971) (w 0x173e2e782f0912f 0x18ca44cc33f0809 0x91c2a5489b84fe 0xb4244ec5190a3e)) (q (w 0x6ec272489f84fe 0x228629c857889cb 0xdfc451c06706d9 0x3c420648a5866e) (w 0x22a63b386ae914f 0xee4455c6a710dd 0x1f0416848ad9122 0x138428048af84fe))) (q (q (w 0x146426884049163 0x22ac4568891076e 0x22ae1be88b09123 0x15da456c40f0895) (w 0x13c444845778f2e 0xf2c183836e9123 0xb52459c10d015a 0x19c45948b584da)) (q (w 0x22de1cc88909167 0x11a2235c2ef08d5 0x4e411844698276 0x5b609a816c8463) (w 0x15222a3c47f0a8d 0x4ec236454988fe 0x8be09c822e88db 0xc520d6c1370359)))) (q (q (q (w 0x4e4116431585d2 0x152e23f854a845b 0x13b20d7c137035d 0xbac1a244ed88fa) (w 0x12e623d84b8868b 0x1d4225dc47b0975 0x11fc3f848b9859a 0x1f4609d87d08fe3)) (q (w 0x672420c47f1081 0x11dc29a419d825e 0xc36170830c8a6b 0x67a19ec2e30679) (w 0x11cc258419f825e 0x14de23b85368963 0x862299c4770a65 0x4c410b42198262))) (q (q (w 0x5660968158842f 0x66a1c8c2e50721 0x4b40ae419b825e 0x56e096815a82bb) (w 0x118a232c13308c9 0x10dc42144638266 0x64609781909087 0xa2c7c58f0005)) (q (w 0x161c00145918b22 0x16262c480028b0f 0x4f2001c58b0005 0x167409e458b8b36) (w 0x16762cf813c8b37 0x4f22cfc5a10279 0x172c178413d8b46 0x168630585f085e3))))))) (q (q (q (q (q (q (w 0x16ba2d1c60b0b4d 0x18342d845a78c16 0x16c630685da8b5f 0x166a2c3c60d0b0d) (w 0x1834178459b8c1a 0x1626304858885e3 0x17322cec6090b39 0x17fc00145cb8c12)) (q (w 0x167e2ff859e8007 0x17922e6c5ef0ba9 0x17bc2c745d58bde 0x173e2f785ce8b1f) (w 0x16da2d6c5c70b59 0x171c2df45b78b8e 0x17162e385c48b7f 0x5a2c8c5c70b21))) (q (q (w 0x4ec00b4135826a 0x4ae09580168277 0x5a09bc137002d 0x4fc00b41398272) (w 0x171e3448016827f 0x5a2edc68d002d 0x194400b45e58d2a 0x17c634c80168bdf)) (q (w 0x5a2ffc691002d 0x240a640178c26 0x3e007814c8013 0x532009c0130299) (w 0xb9c232414d8d02 0x118e173846288cb 0x118a232c47108c9 0xbbc234446388e2)))) (q (q (q (w 0x11b623c846c88d3 0x2102304c4790fa1 0xbbc09d460b876a 0x4ae33f812a8277) (w 0x5322e3c6ff0b8d 0xd7c276414d8e02 0x176e38285da8c1b 0x17ba2f2c70d0bc9)) (q (w 0x1c442f845ef8cba 0x17fe38485fe8be3 0x156200bc61d002d 0x140c2b88613859e) (w 0xae015816e8ca3 0x1a0600780090271 0xb42344c40f08b1 0xc7c3ca468d855a))) (q (q (w 0x1a5613f82d48d23 0x1a6625484ab0f29 0xa82380c0530359 0x114416d47d1813e) (w 0x16f62c785bc9083 0x147a417c3b3105d 0x20f245dc51b076a 0x1a9c35683050846)) (q (w 0x211c35848bd916e 0xf0c183836a917f 0xc141cb88bc9183 0x164a45ec6a70d5a) (w 0xe0428248c38582 0x231e08c8458918b 0x15ea464c43b0712 0x13ac38048cb8a72))))) (q (q (q (q (w 0x23362be82a1053e 0x15f2467c2730ab5 0x81413048d186be 0x23560ef82d891a7) (w 0x1a8c3e088b905a5 0x227422f88be9173 0xd642be86ad0d6e 0x22dc1cc8405066e)) (q (w 0x22de45e842505fe 0x97a46bc0ed0d41 0xe3c20448d98302 0xe641aa840491b7) (w 0x22dc46ec42510f2 0x1f042b948b7917a 0x1ab421183048f83 0x2cc08448bd8d4e))) (q (q (w 0x238626c856e91bf 0x2002471c4d90a01 0xed42bd48e589ae 0x23a6102877691cf) (w 0x17da475c5210a19 0x25c33845f78b9e 0x154476c3c70066 0xe4c477c4050812)) (q (w 0x1a9c356830511e3 0x13642b848f3917a 0x148c27888a891eb 0x22a441986b69153) (w 0xee41e786a7107a 0x1ab418288f30762 0x1acc35a88bd0d4e 0x37c42748f3916e)))) (q (q (q (w 0x138c270879491ef 0xb7c0ef850691f3 0x15462ab855d0aa2 0x22f447983f311e1) (w 0x22f635386ad060a 0x23ce19b80d90815 0x158a47dc38f078d 0x1ac247ec5730a42)) (q (w 0x1a5431948ff89b2 0x46c08a86a30ea2 0x81415046958232 0x15ea481c0d91203) (w 0x174c1864905881e 0x2426207857c920f 0x174c485c0210619 0x1114178836d06d6))) (q (q (w 0x148c2b7490d87ae 0x141c0bc8558921f 0x5cc09e4911895e 0xdb4485836a9227) (w 0x1de618987789217 0x155c2ae823d0a69 0x24563f6855a8a6b 0x146a48bc0c10795)) (q (w 0xd2c1b545418a82 0x742c84919869e 0x246e1b7836b008e 0xb7248ec3590689) (w 0x17ac210491f822e 0x23c1c845eb8b96 0x23b2490c50f0a1a 0x10241a1833f07ca)))))) (q (q (q (q (q (w 0x23b635686a7080a 0x102c1cd80eb0ce1 0x11c19e4923880a 0x20b2492c36f06d6) (w 0xd0c1828671061e 0x249e35686a7067e 0x243419b87791245 0xf4435286ab0d5e)) (q (w 0x103c1e783db0c66 0x20b41cd86709253 0xcfc35686a711da 0x2fc491492b8686) (w 0x249418383cb1256 0x111449484610d62 0x1a9435585cb0bba 0xf6c31983d707a2))) (q (q (w 0x194c20a840f079e 0x1ea42f089210832 0x1a9435584150a46 0xc32494c3d107ae) (w 0x177419e89250002 0xbc42e5890d0ba6 0x622283d107ae 0x194c183882d1245)) (q (w 0x41a384171232 0x12f4476839b124e 0x1a9435586ad0d4e 0x1abc47883db0c66) (w 0x422000c40f079e 0x130c14c430d815a 0x42448d82150a26 0xc4c33880f10d42)))) (q (q (q (w 0x36418683cb060e 0x1014205838f0736 0x1aac2e8890d066e 0xf3c207866f0d4a) (w 0x1abc22283d107ae 0x4f4106819a8987 0x1140d885110b5e 0x153c25785d30b9a)) (q (w 0xdb448584c9071e 0xd2c41e85010a0a 0x1ac4261834706a6 0x19bc35586a70002) (w 0x1ad4431844507ae 0xd4c2724001881e 0x128c261c5010a0e 0x1a9435584bd09cb))) (q (q (w 0xc1c1e545af8d6a 0x13122e9c48b0b9b 0x244a353c3530696 0x1234280850709ba) (w 0x178449085270a9e 0x118435385cf0f52 0x24a400085af0d62 0xf5c33786a50d56)) (q (w 0x1ad4431844507a2 0x16be1cc88ee8003 0xf3c2d780010d65 0x17e2000c40f10c6) (w 0xc3c1e145f98b26 0x23b629188e08d5b 0x216a477c0eb100d 0xcdc1b640018002))))) (q (q (q (q (w 0x243607682a091e3 0xa8a489c3130795 0x246e0d580e981d2 0x1e7a400c80105b9) (w 0x1e7e204851d01b2 0x15ca491c2af05a5 0x2843e849278aa6 0x226e44d883a8fa3)) (q (w 0x220a400c4d91001 0x220e35188b9115e 0x1abc28284f111fd 0xdcc1c5875d0ea2) (w 0x7bc09e475d916e 0x1a5634a8882915f 0x226a441c3771161 0x115a44dc3cf07d6))) (q (q (w 0x4354889b0d2a 0x1ad435b86b30d46 0x103c21487c09137 0x1a8c00086a91136) (w 0x1ad435b86b30a46 0x1ad43ae845a8f83 0x1aa43e088b707ce 0x23ea3aec6b70002)) (q (w 0x1a543ae47c1815a 0x1a5600086a90d6a 0x10243aec38f0a21 0x22c6102875c9137) (w 0xdb245cc3370815 0xe04033884f11e6 0x1a5441c88f38c2a 0x109400086a9117a)))) (q (q (q (w 0x23ee00086a9117a 0x1a54414812311e5 0x23ce47d80010d52 0xf541c0891111f1) (w 0x48c31986151152 0x194c16282db0242 0x19bc35286ab0852 0x1aa447d83170d2a)) (q (w 0x23b4358856f0002 0x148c479840f0ae6 0x22a635b86b30d6a 0xf9c22d83250e95) (w 0x1aa445488b711e7 0x2b408648fb8002 0x19c1cc83c711ff 0xf9c47d81230c2a))) (q (q (w 0x1aa434a88a9116e 0x234445e46958002 0x1a54213882908b2 0x22ba454c0010d52) (w 0x156c16a85cf0a4e 0x9fc25784ad0faa 0x1a9435586a3110a 0x213c30a47d58cde)) (q (w 0xfac31987d50246 0x102c22a80d9079e 0x15f426b835906be 0x1acc00086a90d2a) (w 0x22f41a388a90d6a 0x20ca1a3c0010d52 0xdcc45947d58a42 0x11541c58615110b)))))))) (q (q (q (q (q (q (q (w 0x4354834707ce 0x43548695084e 0x22a6113825e868f 0x22dc1f385af068d) (w 0x109c00086a9068e 0x634a80010d52 0x112a1a3c5930c0d 0x10b418245af8832)) (q (w 0x16cc0ce46958862 0xc441e545b38b3a 0x10542fb84b0915f 0x11340be83230822) (w 0x17de28085050896 0x102c1c783370fd5 0xfb41e547eb8812 0xf3c2b148d1861e))) (q (q (w 0xfb41f1830491f7 0x144410985829253 0xf4c2b5869f0f52 0x19c4226844b018a) (w 0xf2c319838f0736 0xc24036892b0786 0x11322b5c3070616 0x314489469f879e)) (q (w 0x24b61e788629227 0xd0c1b6856b06d5 0x19bc35286ab066e 0x194c14b88d68ad7) (w 0x112c06c84190ada 0x15ac20584d5031a 0x1284280888309ae 0xdf435986b70ace)))) (q (q (q (w 0x1aa41be869f0002 0x15ae27886af08d6 0x159a34fc4150895 0xffc46048838966) (w 0x216c35443ff866e 0x15ae2b5840f1183 0x157a274c4e90af9 0x130c250848311d6)) (q (w 0xe3c226844b07a6 0xc2449583c30c66 0x1aac19b836b060e 0x130e1be84bd0d4a) (w 0x17ec191875510ad 0x24942ee85d90b96 0xea41e583071232 0x1134084844b015a))) (q (q (w 0x130c20580d906fa 0x15a425e86a50d56 0x13c4357892d0002 0x223c2b586a90d66) (w 0x13642fb44c38d52 0x1a94355848106fa 0x1adc35880010a9a 0x14ac106850e8ad7)) (q (w 0x1aac2db85930336 0x14a42b7452b8cde 0x129c29585d10822 0x131c28085050362) (w 0x136419d833910ae 0x1a9435588bf06fa 0x15ac35786b108c2 0x130c35486b30d6e))))) (q (q (q (q (w 0x14ae3fd85008987 0x15f22b5c37d0942 0x15ac2b344eb89d6 0x130e26186a90002) (w 0x130a2b5c5450ac1 0x1aa444786a9125a 0x172e2a2857a8987 0x8ba2ecc4e70af9)) (q (w 0x177614f82a3013a 0x184033805f10cd 0x77c08681a50356 0x135c28380ad09aa) (w 0xcd4197887d0796 0x11aa0d2c4a10652 0xcbc2b345f789e2 0x18541c488bc8bf7))) (q (q (w 0x11541b988b30bf6 0x15d2337c4c30002 0x1a8c16187bb09fa 0x1aae1c086150246) (w 0x2b40d288510d41 0xca435583cb07fe 0x1adc2fd856708b6 0x11ac2148653081e)) (q (w 0x19bc21288bd1106 0x66a0d2c0010986 0x21f21ffc58b0b4e 0x159c22d86ab09b2) (w 0x103c35b86b10bf6 0x109445e84290ca6 0x69400084c30cde 0xe244598614834b)))) (q (q (q (w 0x694213845506e6 0x17ec45e46158986 0x69421384550c2a 0x41f484c30002) (w 0xe3c1e441a58986 0x130e10d82a08793 0x152230ac5d90609 0x238a337c4b90286)) (q (w 0x128435886a186fa 0xf3c43186a88d57 0x224419483c28d5f 0x1d5629e85628d63) (w 0x147a358c3990d61 0x10bc4454867873e 0xe6443f892890fb 0x1aae35586b69107))) (q (q (w 0x1ade494888310f9 0x1abc2b386b10d55 0x1aae00081a50d52 0x2302357c2bd05a1) (w 0x6943558539120a 0xfdc3a546ab8002 0x69435588b70652 0x89c43d46b18002)) (q (w 0xfdc358856690fb 0x40d286ab116e 0x6962fd84548003 0x31a1fbc42708a9) (w 0x61c25c45fb800a 0x1ac62a185628d57 0x143428982390a6d 0x1ffe3ff83048473)))))) (q (q (q (q (q (w 0x102a441c32f0abd 0x182c2bf488b8d2a 0x49e09382de9123 0x164a45bc5230ae5) (w 0x123245ec1ef03e2 0x42a0a9c4ab02a6 0x181429948bf81b2 0xd5c40848c18b9e)) (q (w 0x235e1a3853286af 0x230612083ab1181 0x24161ce80c3078d 0xe54495c53b0a31) (w 0x15d4460856e872b 0x18162e786049183 0x13b2497c2770b25 0x13fc16a493185fe))) (q (q (w 0x141a499c44d0aba 0x1e5c30a49358946 0x24de2a285628c2b 0x152249cc5450af1) (w 0x24f62b0893b8772 0x156249fc37d0a0d 0x169c0cf49418f4e 0x69c15149438b16)) (q (w 0x251e1f583ca928b 0xa9a4a4c27f0d99 0x12bc47c42a78352 0x38c2c8494b895a) (w 0x9dc357494d81c2 0xb4411e85728d5f 0x10dc182494f857a 0x9d416849518876)))) (q (q (q (w 0x3c33a49538552 0xa8a4aac6c50026 0x244aa495781da 0xee41d8851892ab) (w 0x202e1db880a8763 0x255229ac6050a69 0x80416e46058d8a 0x256611582a092ab)) (q (w 0x1afc33a877f10cd 0x88c29e851a92b7 0xa8c04e829e8447 0x257e0f681ce92bb) (w 0x9b43d383f10c7d 0x258621584088f4f 0x158a4b1c14f03a1 0x8ba337c5670cde))) (q (q (w 0x211c3904965848e 0x25a604c813892cf 0x147c28c82470459 0x25b626f857092d7) (w 0xf341e383270629 0x147a4b8c39b12df 0x91c28f49738732 0x1f4a4bac3990a32)) (q (w 0xe644b549778366 0x25ee1a2840692f3 0xb4a4bec16904c5 0x1e9c360497f855a) (w 0x260618783048f4f 0x140a4c1c7670e3d 0x1cc24c2c5670942 0x84412949878f9a))))) (q (q (q (q (w 0x22d60f588b49313 0x262e17384710fa5 0x263619983290795 0x13524c7c06903a1) (w 0xf3c2e6499186c6 0x264e29185588b9b 0x7324cac1570e31 0xacc1494997829e)) (q (w 0x53c3ed4999840e 0x266e230850e8fb7 0x267636087870c7d 0x4324cfc3810a0d) (w 0x268e05989a180e6 0x1b024d2c15703a1 0xe0430f4995932a 0x26a60f582d2934f))) (q (q (w 0x218c36049ab8586 0x26be42a8000935b 0xa4a4d8c37d06d9 0x163c2da49b3855e) (w 0x7fc37949b58336 0x242f249b78c4e 0x224dcc72d001e 0x1a024ddc1fb03ee)) (q (w 0x20224dec1fb03ee 0xef42a349bf8702 0x19f24e0c57d0af2 0x1bb4004800f0026) (w 0x103441b83448ddb 0x15e41b184ec9387 0x1e263c489c58af6 0x15ea4e3c1c309d9)))) (q (q (q (w 0x146a4e4c60b0802 0xf6c31649cb8c12 0xe744b749cd8cd6 0x9960b38264939f) (w 0x1b1a4e8c5230e7d 0xd8402f49d388c2 0x53203fc07900fe 0xcc063436183f6)) (q (w 0x1d40ee49d5878e 0xc120b0c1fd02c2 0x6124ebc3890716 0x27662b085630666) (w 0x15241dc82fb112d 0xd3c348489793b2 0x14040dc81790476 0x15be28185710ade))) (q (q (w 0x11aa348c4a30a05 0x10ac2be446b8a2a 0x276e02a80f28a2b 0x10224eec195098d) (w 0x118424849df81da 0x278e0fd82de93c3 0x145c4f2c0a10461 0xbfc1c649e7848e)) (q (w 0x91c12f49e985f6 0xf1c4f3826093d7 0xca443749ed8ac6 0x7dc16c49ef8786) (w 0x97c04c823093e3 0x13b42c049f384c6 0x141217fc2ff086a 0xca42b349f583e6))))))) (q (q (q (q (q (q (w 0x69c4b449f78786 0x43a4fcc2a10546 0x10a43ad49fb80e6 0x27f640b845a8eb7) (w 0x202a06bc0a701ad 0xbbc236480b87ce 0x1826177860888db 0x612306c1c50c19)) (q (w 0xbac1ab418588f6 0x1a06009868086af 0x1e9a132c0c504c9 0x4cc4c547a7859a) (w 0x27de1f689f69317 0x20f2416c00b1059 0x1f1c44e49ff8f3a 0x26d609789b4913b))) (q (q (w 0x23e24ecc7cd13b1 0x11cc4a548f988ea 0x1a6623986989297 0x1762340c14d0d01) (w 0x152c28d45d9885e 0x1c079451b9176 0x118424648bb800a 0x280e1bf86109403)) (q (w 0x2816118800702dd 0x147a503c16913b1 0xdf41b74a09813e 0x166c2e082829417) (w 0x1cf425187488507 0x283e2d48158941b 0x186a258c5f90961 0x91c13045f98702)))) (q (q (q (w 0xae445b4a118ac2 0x1ce425187449427 0x1cdc2518740942b 0x3c00985da942f) (w 0x28660fd81f71376 0x2400780130be1 0x25c1504a1b8e62 0x1c0638082a0943b)) (q (w 0x1e5250fc1470f96 0x109c2be42818502 0x288606082608f2b 0x4f2511c4a3133d) (w 0x60445442c7858e 0x148c39a487d90fa 0x26e2512c7310e5a 0x4c2f887930a46))) (q (q (w 0x289e5128009001e 0x189a514c21b0d01 0x75416c4a2b8702 0x6cc1ff4a2d8f96) (w 0x170e2cf85c2945f 0x1b32518c3550689 0x7ec16c4a338a46 0xef61de866e946b)) (q (w 0xca51bc3990a31 0x36c2c84a398732 0x2c42c84a3b81ba 0x28fe076840a947b) (w 0x1352453c343114d 0x290619b85f78bee 0xc40b18a2904c1 0x290e45e85d08063))))) (q (q (q (q (w 0xf343d883271021 0x24c42a34811878e 0x159a498c9c51382 0x1522196c32f065a) (w 0x2702522c2270436 0x283a523c931038a 0xcdc2064a498b36 0x98c0b28a289497)) (q (w 0x24f42b34a4d84c2 0xb7e09082de927b 0xca527c21104a9 0xed649d8549076a) (w 0x15260298057100d 0x4c00780090bfd 0x2409b4a518e52 0x87412f4a538026))) (q (q (w 0x295629c8560843b 0x295e35c81950d91 0x3c00980090d09 0x296e007801694b3) (w 0x176a52cc71714b1 0x1c9400780130012 0x297e0ca876a94bb 0x13224dcc0131371)) (q (w 0x1022530c4d7066e 0x298e1cc88371022 0x299619483330e95 0x20bc3a5849513dd) (w 0x201c532830506ae 0xe6420488370ffa 0x299e039837086af 0x7440e6804512ed)))) (q (q (q (w 0x29ae06f88de94d3 0xb42536c07303a1 0x8f409e4a6f84da 0x4da538c47702ea) (w 0x2682539c0bb017e 0x2cc31f4a75815a 0x29e6035858e94ef 0x157a53dc0df0529)) (q (w 0x277253ec47f08f6 0x7fc16e4a7f89b2 0x2272541c1231503 0x2a1617782ed05ee) (w 0x173a543c0650215 0xaf44614a898822 0x2a2e45e86069187 0x1742546c37d1011))) (q (q (w 0x14ca547c4150822 0x2182545c23d1516 0x1054544486187ae 0x2a4628489f29513) (w 0x572549c9010a21 0x2a560e681cf003e 0x1df254bc02302b5 0x9a42c94a9986fa)) (q (w 0x69c14f4a9b84e2 0x162c2d18a94953b 0x2a7e13e88f8952b 0x2a862c585a302b5) (w 0x2a8e1e883d711f1 0x249e16889270891 0x131a552c0e30b05 0x10dc4eb4aa789b2)))))) (q (q (q (q (q (w 0x212c554c45b08ae 0x9340844aab9192 0x7cc4cf4aad852a 0x2ac6544813c955f) (w 0x1d6a559c11b05b5 0x2dc2c14ab581b2 0x38c0388582956f 0xae453d4ab981c2)) (q (w 0x247e0ff891e9577 0x95255ec3831485 0x212a55fc1090516 0xe9c29b4ac186be) (w 0x168e2d1858a8a6f 0x113244dc0d91135 0x292439c4a110e6 0x14843ae40a5875e))) (q (q (w 0x4161dd8104875f 0x275a1ddc3870a09 0x2b0e22b845907ea 0x248a562c0b70219) (w 0x37c14b4ac783d6 0x9c40a882529593 0x74c08382589597 0x2a960708aa4959b)) (q (w 0x5540a88acf8b16 0xa4c4cc8acd056e 0x2d455b41558532 0x2ade09182dc9333) (w 0x2062568c1950525 0x10ee22c845b0876 0x144a569c1eb0399 0x118c29bc50f0a6e)))) (q (q (q (w 0x162c2c985a10c0e 0x2b5e044839095ab 0x143a56cc4330ff5 0x17cc09e84630a4e) (w 0x2b76215857a95b7 0x8b253cc06f14f1 0x29e42f94adf8142 0x2b042be4ae188ca)) (q (w 0x2b06213845908ae 0x11b6278846d093d 0x2b8e17885e907bd 0x21ce26c88730a01) (w 0xcf4184837906d5 0x2a9a572c5df0ba2 0xccc3554ae788c2 0x158a355c5a514aa))) (q (q (w 0x15ac2a284b90666 0x1502574c1430ad7 0xe942244541843e 0x231e21488c695d7) (w 0x1a42576c073039d 0x27ca309c4a30c26 0x103c45c4aef82be 0x2bce42189d695e3)) (q (w 0x2bd6464843b1032 0x206257bc0ad04c5 0x47c5614af98712 0x2bee13786549587) (w 0x3a210cc5bd0431 0x28a415040e9834e 0x16242cc80e48b7b 0x162606c885481cb))))) (q (q (q (q (w 0x866098808b0431 0x22ccc4d913e9 0x170c1654afd9342 0x170e0f580008597) (w 0x39257fc2670b15 0x159a580c06d00e2 0x2b441a4b03896e 0xf619a803c960b)) (q (w 0x2bb219ac18105b1 0x252431a4b0783be 0x201431c49498fbe 0x3c52947df8fbe) (w 0xec0694805829a 0x2c263f6851094a7 0xa7a585c7c70e59 0x1cb44dc47018e02))) (q (q (w 0x2c3603486269373 0x2a62587c26f05a1 0x242442d4a9983d6 0x15c267891c9213) (w 0x135c0f5885880af 0x247609a825e899f 0xdba588c009001e 0xf040554b1380e6)) (q (w 0x106442d40918122 0x1a04402829e8783 0x105c20985d0962b 0x4bc09681d2962f) (w 0x2c6e4b182629633 0x42a58ec14f03a5 0x2b458d4b1f81be 0x1ddc4284b1b821a)))) (q (q (q (w 0x1cc58d4777840a 0x27ca590c1eb1637 0xa340e74b2382ca 0xb4c039810b164b) (w 0x11dc2398556964f 0x2cae58f86589653 0x296a596c8c3151d 0x1a02004c0090026)) (q (w 0x7ac2834a5b848e 0x2c463408b10965f 0x1d0248ec1391239 0x253454747e18fc2) (w 0x170c59380009663 0x2e62cb80b88b87 0x1c822cbc1eb0fd1 0x29142b14b27958e))) (q (q (w 0xee01d80d0948b 0x286a068cafb0cd5 0x15f2302c60504de 0x60c0154a1b8866) (w 0x60e29e85608057 0x159c2b08a111275 0x24ee07882a28a7b 0x20121e4c3cf0791)) (q (w 0x55c5004afb837e 0x77c03989a49667 0x2cde291880e966b 0x2ce60c688d5039d) (w 0x2cee36d880f0dc1 0x271259ec14f14d9 0x4c5884b3f828e 0x51c1014013829a))))))))) (q (q (q (q (q (q (q (q (w 0x47416d414d8286 0x44c47b865e9623 0x186406f86109683 0x2d1605688509687) (w 0x2c6a5a3c3db0dc1 0x2258dc2d903be 0xf6c3a440098c42 0x2d1c31b4b498c9a)) (q (w 0x1d2420c866a968f 0x14d61d685349697 0x98c1e6803512dd 0x2d361d8889c806b) (w 0xb625a7c88f0811 0x21444e642018402 0x20d441b4b51968e 0x1d2455d866a96a7))) (q (q (w 0x1d9c3324b558dc2 0x2c8e0a18b2296af 0xff250fc21b143d 0xff61e383cd064e) (w 0xcd612f833510f5 0x14d25acc2470461 0x11243b38383070a 0x80a29ac4a3089a)) (q (w 0x265c12f4b5b838a 0x1f3444b89f2932f 0x1dde3bb8aba912f 0x281643d8a0513e5) (w 0x18945aec4d90d21 0x13644e84b5f8c56 0x2d8629188f493a3 0x2d8e39e87390e6e)))) (q (q (q (w 0x216a5b2c4610fd5 0x20d41514b4b9696 0xeee1dd862896cf 0x1d9a4afc06912bd) (w 0xcc401f4b698a46 0x24201fc07900fa 0x71c3a840798492 0x92623d83568123)) (q (w 0x28621abc12d14e1 0x26450e4a198e4a 0x10d621a857a943b 0xffa258c4730961) (w 0x4bc51743ff825e 0x29c60888aaa945f 0x2092445c7fd1115 0x14fc21a48258262))) (q (q (w 0x14fe0908b40886b 0x140c1c384d90c49 0x71c27b4aab8a0e 0x6fe0df81ac9683) (w 0xd613089e50069 0x141a4f2c4d90e35 0x1e525b5c9a70ebe 0x8a44ed4b6d8386)) (q (w 0x2dbe28f8409080a 0x2dc62ae883b1419 0x41621b810508ad 0x116a5b9c8510cd9) (w 0x61c49e4b759096 0x109c22c41878286 0x2de621387a096ef 0x2dee16c81fb0001))))) (q (q (q (q (w 0x4e25bec4f50001 0x2dc450a4b7f844a 0xae45b14b718aba 0x213c3114b638e7a) (w 0x25c1c7c91703 0x2e1e58d8b8589e6 0x18b25c4c56f0ab1 0x25c5c60f11ee)) (q (w 0x45c3324b8d9636 0x1c6422688650ed2 0x218c38f4b8f8e7a 0x28344cf862a9723) (w 0x28645ae8a509727 0xa7250cc1fb03be 0x97c05681d5106a 0x286410d81d584c2))) (q (q (w 0x21ac0ee4a5193e2 0x294652882d890d7 0x31409c81a710d5 0x89410d89bd015a) (w 0x12340a7825f04c6 0x1d0c39e8a0d08c2 0x21ae3a387350e26 0x28a41308b050539)) (q (w 0x63416c873103f6 0x1d0423084d9098e 0x21ac52887450e76 0x2862435cb8d13e2) (w 0x1f2c28d4a1983ee 0x21ac11388a903b6 0x1f2e5c684f308d2 0x16ea435c4a31401)))) (q (q (q (w 0x2e3a2ddc1c71432 0x2aac4f24a198ec2 0x286650c84a30d22 0x294636d8b630cc9) (w 0x136436e88510ccd 0x286408d8a510d22 0x2d7a555c0ad1726 0x46c511ca511446)) (q (w 0x28345004a199432 0x28643a387430e7a 0x77c5558263029e 0x28665c687cb03fe) (w 0xb6a528c4610e85 0x26fc3144a199432 0x7fc50c87490e82 0x288a50ccb8d03be))) (q (q (w 0x28640ff81df1092 0x288e3e582d9171a 0x814511884916a9 0x1f2c16c8a191442) (w 0x288e5a283ca9433 0x15c4555c521146d 0x11a44ba85ba968b 0x286458d800105b2)) (q (w 0x2d1615c8b448b77 0x18aa4e6c9cd0cbd 0x2d143354b5580ce 0x1c7c46a83ba968b) (w 0x136416d811b022e 0x1d0426c86e1168a 0x11a450c85bb0e92 0x21ba1ddcb870f96)))))) (q (q (q (q (q (w 0x16ee1cc8893102e 0x15ba3e5c14315dd 0xe3c54948d591f2 0x2a4e0f689be9433) (w 0xeec577c4f51719 0x2d161cc84048777 0x972356c6ad0609 0x291c1508a2d160a)) (q (w 0x2e340fd81f71452 0x13cc16c83bb07de 0x76c12f41fb971a 0x2e340fd82270ee6) (w 0x291e2138b6e83f7 0x291a43dc8d910f5 0x7fc16c48d98732 0x2c163ea8766948f))) (q (q (w 0x7fc0ef886316d5 0x144a5afcb8d05b2 0x28841e38205071e 0x18dc5b1c4610182) (w 0x2dae36f86db0dba 0x214423080ad0ba5 0xf3c4e686490c8e 0xc1c0a787c2939b)) (q (w 0x3045b7c3cb04c6 0x2e3e056885e970f 0x122c30783070796 0x191c4e68461022e) (w 0xf3c2518b870c92 0x182c4e249cd87b6 0x30451083c713e2 0xf6c5b589cd0ec2)))) (q (q (q (w 0x2e342798b5f079e 0x1faa4e6c1fb0776 0x197c3f5c0d90866 0xf2c05688510212) (w 0x1c74230848b060e 0x1b5438c871b0ebe 0x13cc5af83cf139a 0x27360fd83bb171a)) (q (w 0xc1c28987db0921 0x12461e383cb071e 0x30408487eb16a1 0x1c7c2308491015a) (w 0x273439d87450e82 0xeec5c684f303f6 0x1a023f5cb5f079e 0x299419589bd0316))) (q (q (w 0x96c18a82e913e2 0x28e43a587c7078e 0x24142a0839912e6 0x2e3427984690fd6) (w 0xb6c5af83cf0776 0xcae0a78a008317 0x46c5c18b050775 0x15060fd818b0246)) (q (w 0x1b8433588f70c51 0x48c08d81fb0a82 0xdcc29545418316 0x62c251842708aa) (w 0x14ae1dd8541079e 0x37c08480ad0921 0x1d04370866b08c2 0x7ec5c1852b0e8a))))) (q (q (q (q (w 0x48c08d8b8d09e6 0x23642a083cf0316 0x13cc23481fb0236 0xb6c0c583bb171a) (w 0x15f41af88168317 0x62e577818a83f7 0x7521ddc09713f1 0x2cdc32441d59452)) (q (w 0x2dc41ed87611692 0x14741dc83fc8923 0xe7448282290186 0x18c413f877487fb) (w 0x2da4379452b8cfa 0x19222a0c6ef0dee 0x9fc326864516d2 0x76c42645418a82))) (q (q (w 0x18244e5851b1152 0x146a0edca85044e 0x89c41384690986 0x110c2a084908987) (w 0x194411d8a9e8a83 0x18e429189a90922 0x1d8c317863b0c92 0xf6c1e883d71692)) (q (w 0x110c0c580010a82 0x191c26c856e8f8f 0x2d243ab87590c82 0x154c1ed83d10ec2) (w 0x110c24885410aaa 0x124427987c68923 0x20d426144918316 0x98405680010a56)))) (q (q (q (w 0x124411381db07fa 0x22f20edc18b0886 0x22ac2e889230d5e 0x1904317863b0c72) (w 0xf5c5a38b490ec6 0x76c43183db07a2 0x22c413041db8316 0x1bcc29180c1078e)) (q (w 0x1c1c47c43fd8dee 0x2a641fe44918d1e 0x1eba1fec001079e 0x62c1fe44c38182) (w 0x2e221fec86303b6 0x1bc4251852309b2 0x19ec37786f70de6 0x1a42295c6e50dd6))) (q (q (w 0x1a4c38587391486 0x153c29189d11156 0x15061eb83d108ee 0x285439f84d90ca1) (w 0x15be1028a208aa7 0xf1c1c785530a22 0xf3c35785410182 0x1d1c5b187428a83)) (q (w 0x13cc29585410e7a 0xff41e883cf0316 0xb4a1fec1db10c6 0x12fc245452b8556) (w 0xf3c060882a8a83 0x76e0ed83fd10c6 0xff631c83db10c5 0x68e15181a30b79))))))) (q (q (q (q (q (q (w 0x154e183837d1625 0x89409b45bd8796 0xff2372c2a30542 0x304000818b1532) (w 0x218c1e785bc87fb 0xf1a1fec00107fa 0x1d8e1cd85bd879e 0x164c16981bd0d21)) (q (w 0x9dc1d685d1117a 0x1d643c2876704fa 0x1d5e59484a30eae 0x1ebe05680c116a1) (w 0x191c32484611089 0xcdc1a1838f0732 0x10cc084840b0812 0x2b406087af168e))) (q (q (w 0x1ebe1ed83cf16de 0xc1c42d8af10ea5 0x1ebc3b080c10796 0x25142218863079e) (w 0x1d5a0edc3fd03b6 0x11342248383070a 0x218c1e78b6e87fb 0x1d5e3778109015a)) (q (w 0xff41e7830d16dd 0x2c5c49782d08f5f 0x7c40f786650f7a 0x1a2c225877d01d6) (w 0x1d5c3d787230e06 0x11341eb818b01b2 0x76e0ed80f106fa 0xf3c3abc0c316dd)))) (q (q (q (w 0x18c23d7c67d10c6 0xf3c1ed87570986 0x1d8a1fec7af07fa 0x176c43187610182) (w 0x76c221818b07fa 0xff6219840883b7 0x19ac48d8a8d0e81 0x130e0f587490f76)) (q (w 0x131c29b84dd068d 0x6ac3a2874108c2 0x8ec1028227031a 0x26a43ba82a10546) (w 0x68c0b8872f0d2e 0x1cec39884c30ad2 0x6344cb41718d6a 0x5c42f88225053a))) (q (q (w 0x1d220b8c6b503d6 0x12240e641a3958e 0x1d043f087530996 0x10cc20583370686) (w 0x1ad40f5897f0cd6 0x68c370818b0dea 0x5c437086b50e76 0x68e0ed818b0dea)) (q (w 0x1d24219839b0811 0x7ac4bf8ac70cd6 0x1b840c586f50d6a 0x1bd40b881a30be2) (w 0x5c64a2818b03b6 0x76c0b887110dc9 0xdac1838a2282e3 0x1b84335840b066e))))) (q (q (q (q (w 0x17aa0d1c40f06fa 0x14142838353094a 0xf64598429d9246 0x434084864b00e2) (w 0x1c3c34b80ad0182 0x91408143478e5e 0xd1c5318261006a 0x91620786e10e62)) (q (w 0xe643a08b650e89 0x1d2420584090686 0x7cc3148059048a 0xea40d180f5053a) (w 0x218c42d83cf081e 0x1bd4397870f06fa 0x5c4370873b0316 0x4a401f417183b6))) (q (q (w 0x916219866a8347 0x25c2114c22910cd 0x5c42f8829d8186 0xd1e078817183b6) (w 0x122608488e90529 0x1bd4370866b055a 0x76c1a380eb0316 0x25ba1a3c17101b2)) (q (w 0xd1c2f88097013e 0x144a04fc17103b6 0x1b920b8c1310266 0x27450441db928a) (w 0xede1db886e868f 0x15da261c0c314c5 0x29f22bbc2f909ce 0xd04202463187d2)))) (q (q (q (w 0xbb417483c28683 0x1b961cd87f68d6b 0x25ea1a0c34113fd 0xc12387c00d012e) (w 0xfa41f387310e22 0xef61de85628eaf 0x1852248c4d90921 0x23123b0c3e10f42)) (q (w 0xb0c401476383e6 0x1d2c35a89808f5f 0x1f1e55786168f77 0xf0a3f0c7af0dc5) (w 0x544b54325864a 0x2a2177c2ef05da 0x236c3ee4095812a 0x1f7e3ef86ba8787))) (q (q (w 0x190a092c0c10249 0x217a3f5c6c50166 0x18dc30c87f78166 0x238a413c1150232) (w 0xdf444a88e10a9e 0x219e1c5845a8a9f 0x21b2454c9a90001 0xc44416486d8716)) (q (w 0x1f7c12a86ba905b 0x22be06288ae9163 0x8b2433c12310cd 0x237c31f40d781ae) (w 0x1e5a46cc6c1118b 0x252416a48db87ce 0xe040f6850491d3 0x246e03987e2920b)))))) (q (q (q (q (q (w 0x6b2446c38f1119 0x1c82497c05900ba 0x244576497193ca 0x26060d3813692f7) (w 0x1b521d9c3b3076d 0x7ac57643b790b6 0x272e27a8afc932f 0x1b6a4e6cb0705b1)) (q (w 0x1ff24e8c6650572 0x51c2ee49e58f36 0xf4c1ec85d093f3 0x2826213887887a7) (w 0x158a511c9a916f9 0xd4c28249eb93d6 0x19a21a9c3830896 0x12e2521c7470586))) (q (q (w 0x7cc3134a65931a 0x2bb60578590953f 0xdb4547804b0b21 0x2342e44af18896) (w 0x5d40e6408d874a 0x8c0ba89768b93 0x7440e780850092 0x25de11d810d0216)) (q (w 0x1d1a582c17f0961 0x172454a4b078afa 0xb544bb82d28b93 0x32c041810892ef) (w 0xec4dc4083815e 0x2a562f6841e8077 0x164a594c1950531 0x281c0ee4b318372)))) (q (q (q (w 0x59c1128134940f 0x2c4a09ac26304c2 0x11843a04b37860e 0x2d460e88000968f) (w 0x2e123efc9490fbd 0x46422b4b5f80e6 0x23c42024b63887a 0x4400a801696cb)) (q (w 0x5e3e08510802b 0x27c451a81d505b1 0x1cc4bb41d58296 0x2dae09182da8f83) (w 0x8ba5b7c5211389 0xfe44364b838142 0x2e1e561879710db 0x95c11b80870b19))) (q (q (w 0x7c40f782d104a6 0x474540458d85aa 0x51c2a289c49713 0x2e561c1844a9727) (w 0x184e29084d70c25 0x28ea034c06912ed 0x2e5e085810d016e 0x19523e3c7c70d75)) (q (w 0x48c08d861711ee 0x2e6640e845691ef 0x1f4a5cdc8690ddd 0xa5c022801d0326) (w 0x174214bc1090216 0x1f4a1bbc37b06ee 0x5ec00d81b9047e 0x33416a80830196))))) (q (q (q (q (w 0xabc2ba401b821a 0x32e1f387608107 0x15ec204860b0541 0x276c20440cd884e) (w 0x1440ee417b880a 0x8fe07881da80a3 0x6e021801b05a1 0x2d9a1bdc0ad16cd)) (q (w 0x9bc3684761834e 0x84414c47d38dc2 0xb9c262870693b7 0xccc25c470785c6) (w 0x2e761d6853296cf 0x9ac1558acf0215 0xb5416980b704ce 0xaa42c54acf821a))) (q (q (w 0x2e7e0838999052a 0x42412a8aa515fd 0x1c4412c825173e 0x2b3c155826b00da) (w 0x270a567c2d305aa 0x1f4600680ef0fa2 0x185257fc1151051 0x29121fcc3f507f2)) (q (w 0x24f425c82fb0666 0x1a1225cc21b044e 0x1ad41e7875710c6 0x4e417a82f70a9a) (w 0x1f1438c4225844a 0x100e20185f68eaf 0x13aa2fbc1eb1011 0x31411244eb8872)))) (q (q (q (w 0x1f162798afc844b 0x8940088005047d 0x269a11fca750002 0x16c01f493d86fa) (w 0x8fc131403f800a 0x77c5368000948b 0x7540af801294db 0x19c658d867083ab)) (q (w 0x4a53ac461098d 0x1aac4f940138f9a 0xe041b74b9f8302 0xc861908b049743) (w 0x211a5d1c0670c2d 0x2ae40844ba5866e 0xc742804ab9821a 0x57c51443198632))) (q (q (w 0xc76131826113e2 0x27b60c583e913d9 0x60c12f83330309 0x21ea0c1c21f0eaa) (w 0xb6410d8a1f09e2 0x21f40c384b88437 0x97a0c3c2d9066a 0x27c418e823f03aa)) (q (w 0x126c0c241d58f9a 0xc76522825e843f 0x1bc4377899b0de5 0xe601c807a8667) (w 0xcd64e389f909d9 0x126e17d854315b9 0x2dda0b1c1630639 0x20f225cc45703f6)))))))) (q (q (q (q (q (q (q (w 0x14e428c45438726 0xa76003829c8a33 0x15da181c3030935 0xbe4416449b8602) (w 0xfe0a0803e8aef 0x27ba3aac6b510dd 0xfbc28a482d8d6a 0x26e04d870e8a2b)) (q (w 0x16ca1d9c2fb0765 0xb9404645b3825e 0xb962158b64811b 0x27a181c2f70605) (w 0xbd424d470f8a9a 0x15de17e85768937 0x7ea1d9c2f70765 0x15345b841fb889e))) (q (q (w 0x21be1f88a38889f 0x21ee021801f0431 0x97a43ec2b712d9 0x19c004496392c6) (w 0x266e1f78b1492db 0x271e0a18b9f0315 0x62c25a8a551645 0x4e009818a896b)) (q (w 0x87a25ac4b5138d 0x2d6c450421f8652 0x27c410089f305b2 0x62c18e81470282) (w 0x50c27a856a8403 0x23fc4f643298316 0x1ddc31549c780ce 0x48c08d89c70c22)))) (q (q (q (w 0x271c30c477785b6 0x1dde16d81230eee 0xc740b48b3d0001 0xb640ef818b0eee) (w 0x62c0ea8186938f 0x28120c3c9c70eee 0x12d42b5801313e2 0x1e520eac18b0d56)) (q (w 0x6042a28013038a 0xb640ea831d13b2 0x159a0eac18b030e 0x2d6c2be84510932) (w 0xb6c0c081690246 0x7540c3818b063a 0x7560a78a6c82d3 0x7541008b6b0405))) (q (q (w 0x7560c38169096a 0x8064f883290025 0x61c0b484b503aa 0x12d4100416985b2) (w 0x24ea0c3cb8d05b2 0x261c0ec821b15f6 0xb6418e81810a9a 0x5ac33881870316)) (q (w 0x76410d8afb12ba 0xc740c0854d130e 0x5ae0c382d90316 0x15f40b5840309ed) (w 0x4c1518773038a 0x6040ec821b15f6 0x261c16c8187063a 0x15820b5c18b0a9a))))) (q (q (q (q (w 0x1f2c12389eb16ce 0x2e3427a816b112e 0x6060c5831d04be 0x15344c389bb05b1) (w 0x2e3427a81810306 0x7dc1b041878316 0x60c0c3891d05b2 0x97c13180990302)) (q (w 0x6065c684f50316 0x6045c681d905b1 0x24a423589908303 0xd0c5a289630a92) (w 0x267c25085610ace 0x261c27980010e9a 0x604008818b0a9a 0x61e0b4861f00ce))) (q (q (w 0x4340568a651421 0x5ac0c588970286 0x213c06c82488287 0x96c4de8050838b) (w 0x15244b9896f106e 0x7142b389290732 0x11a438d8a930d52 0x19c0a18183030e)) (q (w 0x15344c387210c3e 0x140b581690316 0x1460c0800d0022 0x3041828431024d) (w 0x25bc4fb8341137a 0x60c1cc8973072a 0x5a40c5854d130e 0x6040068011000a)))) (q (q (q (w 0x2c6c000814308d2 0x2c6c00084f300ce 0x1894439818a8023 0x5ac315805106fa) (w 0x4458d800109e6 0x57c51680128023 0x4418e8b8d13e2 0x2bbc5c68a470316)) (q (w 0x4e151896a8023 0x1b0431f87f30e3d 0x18dc13f86e080a3 0xe74115851e824f) (w 0x1c7c3af89408287 0x5ae3e986b882d3 0x6062be88e505b1 0x60e30f89a71145))) (q (q (w 0x29ba0c3c26f0f15 0xb0c371418b855e 0xb1a0e2c7b90cae 0x9e414041d58476) (w 0x4fa0ecc3d507ba 0xd0c477413f915e 0x80640c856683ef 0x25a404b813b0a3d)) (q (w 0xcc1a183c70812 0x2a3a101cb450732 0x86e224844d06f2 0x15d44a781bb0b15) (w 0x96e16982d102f2 0x16ca140c323151d 0xa5414980490362 0xb1e1e78a388527)))))) (q (q (q (q (q (w 0x23244fe881715e5 0x2d8c41488148653 0x6345204361887a 0x1b243f48740872b) (w 0x24d437a439d8de2 0x19743cb44038dde 0x1e5a235c43d0cc6 0x214432a44998966)) (q (w 0x151604881d0896b 0x15863798aaf0c4d 0x4fa2b5cb570cd5 0x1e7407887ff1032) (w 0xa8c4ae84eb0292 0x20f209fc57d0386 0xa7c30584e909d6 0x151c17b857d0386))) (q (q (w 0x4fe0a3857b027e 0x4fa274c1eb0a09 0x2db43b9413f884e 0x4432c413f827e) (w 0x151e139827f0caa 0x19c630d8091137d 0x18b2354c007139d 0xd4426245478a8e)) (q (w 0x5d424643498692 0x118436d46ab82fe 0x274c364474d8dba 0x1dde3fb86268ee7) (w 0xa9a3dcc5b5033d 0x21b440e42a78efe 0xf60c4803c8fa7 0x1e12034c1e900d1)))) (q (q (q (w 0x260c38c418984fe 0x1d5c4b341e9889a 0xb0c33247f38e36 0x2d7439f47ff8e7a) (w 0x205639c87450e8e 0x2e62414cb270da9 0x1d4000483d90da 0x112c27e808280eb)) (q (w 0xf4444a48739246 0x2d3401948958822 0x9f42aa88d4912f 0x13e448748af84ee) (w 0x2c4432c4447888e 0x280c27c85711186 0x23560bf864f0cc2 0x15c4282823b1661))) (q (q (w 0x252c11a8ada91cb 0x235447284d909c6 0x5fc2568a8f1512 0x193c33087670aae) (w 0x151c20885230cb6 0x4454d865491ab 0x239432c84e311df 0x111454788af1222)) (q (w 0x193c33088d507ae 0x235620885230cb6 0x71415b88ef0cb1 0x15a432786610cae) (w 0x23be41d866a91cb 0x19543ee8ad704a9 0x19642c98011046e 0x23d440488c30372))))) (q (q (q (q (w 0x203c257892108c6 0x1ea42f985e10ab2 0xf5c2228a8f1512 0x104420a88d511de) (w 0x148c32d864f0cc2 0x2b6a222c65f0cd6 0x203c257894b046e 0x178627185230ab2)) (q (w 0x8ec47282870591 0x173c2e285e1115e 0x243c27184e10ba2 0x196c3278661116e) (w 0xf5c164c52311c2 0x111432f866b07a2 0x171422385568b8b 0x19ac291865f088a))) (q (q (w 0x224c1f286ac888b 0x17d4231850d071e 0x138c4a585930742 0x198c45b890f0476) (w 0x196c32786610cba 0x151c29188e10cce 0x1d9c2ad855702fe 0x148c222856b0a46)) (q (w 0xb7c32c44478cd6 0x156428381df059e 0xf74256831f0c5a 0x77c16b865885bf) (w 0x118c2518507155e 0x1844488858b0b42 0x198c22d883d06e6 0xb5e32786610cba)))) (q (q (q (w 0x196403484f30ca5 0xb5c08f81210c22 0x18b4288850d046e 0xb7c16483d50746) (w 0xf3c45b890f09c6 0x19844708667088e 0x19ac291865b0c9e 0x15b43b14237888a)) (q (w 0x184432c81f305a6 0x115a164c11f0242 0xb2420782d787d6 0x1842164c445046e) (w 0x242a16fc1230fee 0x22f42eb85d10696 0xb7c32c88e90d5e 0x196c32786610496))) (q (q (w 0x148c40783dd07aa 0x18b422a837308ae 0x20ec1e78237081e 0x111433582c90a8e) (w 0x1dd427a8652846f 0x8dc32a80110cb2 0xb242a3880f0cca 0x2b8211bc66b0a46)) (q (w 0xb260ca877b0ed6 0x168453c87e308c9 0x78c0f3858b027a 0xb260ca8a7f0592) (w 0x1bc2009c3990025 0x116a16fc62503e6 0xc943aa431f87d2 0xca608c8328864b))))))) (q (q (q (q (q (q (w 0xf5627e8aa30899 0xbfa1eecb0d039d 0x275c1b0810500ba 0x17621e84591192) (w 0x10ec31383730b31 0x416386872d15ea 0x46c08c8a9f0de5 0xd864d1864885ff)) (q (w 0x10ee00886cb0242 0x10ec38e88a50819 0x189c050809d0d66 0x255401d409d85b6) (w 0x2684359403b823a 0x1b2c32480a18166 0x24c04e803b0022 0x1b2a01dc0990442))) (q (q (w 0x162a049c0110142 0x74c0e7815103c2 0x3741518999031a 0x1c2c34989a10216) (w 0x19a400886cb0e56 0x474089862700ca 0x1acc049864905b6 0x4401d822f0466)) (q (w 0xec2c486b28077 0x2c44313403b8542 0xea032c6b3150e 0x1b2a01dc06501b2) (w 0xec32480110f0e 0x1ea201dc6b300e6 0x2c4c1d4834b0636 0xdf443189b110b6)))) (q (q (q (w 0x2dc0858aa500e6 0x1c2c3498073021a 0x1b7c00886cb0e56 0xb5a01dc6b30076) (w 0xe541b640658242 0x13bc0f6873f07ba 0x189c5868a2b1526 0x212c436874708b6)) (q (w 0x194212881d084e 0xd84396870d0242 0x44365803b0e3a 0x10cc51f403b8d66) (w 0x16602c810280cb 0x24e20788b91361 0x1c2c34981eb0f81 0xec37986b30e56))) (q (q (w 0x22fc478840c8077 0x286279803a813b 0x15f206ec3510ed9 0x2cc55f410380ae) (w 0x2b43b0803a82a3 0x1c341dd85e483c3 0x13220f0c1e10076 0x103c20583370ff6)) (q (w 0x2b408480d910b6 0x8861bd818d0e7e 0x1d1c19b84d90991 0x36420782210816) (w 0x1cfc056810910b6 0x1ea110c37b031a 0x1ee1a2835b06aa 0x88601d84f30441))))) (q (q (q (q (w 0x1c2c086887b0211 0x247c4aa807e85af 0xec31389b70246 0xa40178b8f059a) (w 0x88438e81e1000a 0x91c1128930805f 0xa8c0d0878912ca 0x1c002803b0542)) (q (w 0x784056810901b2 0x2f432440078142 0x2f6137827f0d96 0x238a082c1150209) (w 0x13241b283e91046 0x1dbc39f874709b2 0x2b408480d9021a 0x1c05082210e3a))) (q (q (w 0x22f41d583768443 0x2f422788e30ca2 0x1d1440a8a150d5e 0x1d1c27a84d90442) (w 0x78401786f3000e 0x1c2c34980a10e7e 0xea003c03b0e56 0x6a4426402f89ea)) (q (w 0x1cb417f805c817b 0x4fc4fc41e18e1a 0x57c18e42218342 0xa7c4268a291262) (w 0x1c3409a415f938a 0x1cb40af81a70076 0xb5c12a415f8076 0x57c365858d0166)))) (q (q (q (w 0xab415d80070442 0x78432486690f7e 0xb540f98627170e 0x1cb439586930142) (w 0x7720afc03b0e1a 0x2bb41e941e1831a 0xc8c2a08856844b 0x1c4084822515c6)) (q (w 0xcdc19d840b01b2 0xc1c3a9836f1232 0x103c395870b0d26 0x1534226844b0752) (w 0x120c42e42d78e72 0xd6e26d89190d4e 0x1a4c18d8ab90f51 0x2b41d4872b0e16))) (q (q (w 0x102a1b0c0070dbe 0xd843a98337106a 0xf3c16b83cb015a 0x1ce41ad840f089a) (w 0x112c39f803b09ea 0xda447f83ca85af 0xd8625f848b060e 0x2b40038ab90dbd)) (q (w 0xd843a983070796 0x28541ad885d0f52 0x1cac38586930e72 0xf5c22583a9079e) (w 0xec27a844d0e8a 0xb4216bc2d70e7e 0x22f446188f5047a 0xb5e05082d686b7)))))) (q (q (q (q (q (w 0x159c49b84b71371 0xb5e1be82d686c3 0x1cb43cb89511485 0xd9616b871d0e1a) (w 0x45433482c3160d 0x19241fd836508ae 0x1d1416982d504da 0xdee16b871d0fd2)) (q (w 0x183440485150e8d 0xdcc39f870d03be 0x48c3bb8648872b 0xb5c38e83bb8242) (w 0x235a16ec39505ba 0xe8426f826f04d6 0x253c2b9857505a2 0xd742078365060a))) (q (q (w 0x1cb4395869308ae 0x1cfc16b871d0e1a 0x2be431343658de6 0x202447181f3142a) (w 0xb5c38e870d0e5a 0xd941cac373005e 0xd9616e86f30e7e 0x1d1450a87df0ab9)) (q (w 0xb5c38e83f307ea 0xdea1eec3cf005e 0xd7c1bdc62703e6 0x115c1ee830513ae) (w 0x1cb41b287470f2e 0x92c16b871d0e1a 0xdea1afc2dd0de6 0x1cb418289d71102)))) (q (q (q (w 0x27a416b871d0e1a 0xb5c38e835f08a6 0x1b7a1b2c2dd0de6 0x9b453582551206) (w 0x19a432480b311be 0xb5c38e8119023e 0xb74379835f06ca 0x1d141fd864885bb)) (q (w 0x1c7416a87e904da 0x207422a435f85ae 0xb5c38e870d0e5a 0x28ac400436585ba) (w 0x19a43d786f31502 0x1e5c22889510e8e 0xec386872d081e 0xd9439f82d70e3a))) (q (q (w 0xdec1dd845886f7 0xeee16b871d05ba 0x237c086826d0035 0x189c08f86490166) (w 0xeec379835f03e6 0xd941e7837b08b2 0x1c74395870b0d26 0x19a200dc2dd05ae)) (q (w 0x57c3a3883f0652 0x21b4324826d05a2 0xb5c38e870d0e5a 0x41433442dd8036) (w 0x41616b871d0586 0xd821b2c43d15fd 0x1d1c1b287bf0442 0x9b43a28649020a))))) (q (q (q (q (w 0xb4c16a87e906be 0xec16e862703e6 0x6c39f82d70e3a 0xb764338776820b) (w 0x1c741398785079e 0x6c017873905ae 0x2dd21afc1050de6 0xb7432443618242)) (q (w 0xbe408286f306c2 0x1c3416b871d0036 0xd7c3a242dd8e5a 0x41437983610c92) (w 0xb5c38e801b05f2 0xb72082c72d0e1a 0x6c17c81051032 0x1cb438682d70e3a))) (q (q (w 0x238c1968a14820b 0xbc3a3810506e6 0x1e0a082c01b0e7e 0x6c1c58627171e) (w 0x1c7216ec2d70e3a 0x115217cc2d7084e 0x1c7400d82dd07ce 0x28408282f905ae)) (q (w 0x1d140c486488037 0x1c3439688191096 0xbc39c82d70e3a 0x6c36580110de6) (w 0xcb428a4105879e 0xdcc386850509ae 0x275c1f986b08313 0x1cb40c481f30c4e)))) (q (q (q (w 0x1bcc16b871d0e1a 0x62600d86cb0022 0x9fc0afc15f05a1 0x28542b08b870c92) (w 0x1c3439681890e8a 0x4416b871d0de6 0x626017801b0d96 0x1bcc16b815f0e39)) (q (w 0x57e00d86cb0022 0x9fc2b08b870c91 0x1c74386872d0946 0x1bcc017873905ae) (w 0xb7600d86cb0022 0xfdc16b83e90e39 0x1c740af82dd0e8a 0x19220afc18905ae))) (q (q (w 0x7cc13f86271586 0x1cb43a28815089e 0x1bcc16b871d0e1a 0x4401783cf02be) (w 0x23d20c4c01b0d96 0xb3c3038803173a 0x1bcc395869306b6 0x1b2c008815f0e8e)) (q (w 0x1c29e42dd8036 0x248c28186df0942 0x1bcc13a827b05ba 0x136400d86cb0022) (w 0x1e2a6815f0e8e 0xb5441f82ff0cd1 0x6241fd8649000e 0xb5c38e80a10e7e)))))))))) (q (q (q (q (w 0x6c36580110de6 0x1c7422c815f0e8e 0x1094082400785ae 0x1e16b871d000e) (w 0xec1ca84f30e7d 0x6c36580110de6 0x1e003815f0e8e 0x1cfc40a84d91309)) (q (w 0x57c3a3803b09e6 0x19a2050c02f000e 0x116c20781190f5e 0x1d1c16b871d08aa) (w 0x7cc313800702be 0x1b2c00886f30142 0xec279873f0036 0x174420e87ae820b))) (q (q (w 0xe8442184a50cd2 0x4141b989d711c6 0x13cc313873f06b6 0x1c05081f303e2) (w 0x44379815f0e8e 0xbc39c801b0d96 0x1c3401d82d70e3a 0x1a4c385872b0e5a)) (q (w 0x4427a86a2800f 0xbe1838ba08037 0x4406280c30cf9 0x102c19b88448077) (w 0x2861fe8433071e 0x41650084fb0399 0x57e0ab81ed131d 0x190c31e83e70b75)))) (q (q (q (w 0x18545b4864c8313 0x192c31e8643000e 0xf841f383cf0312 0x62627883e90c8a) (w 0x207441c8a930c1d 0x183a0e6c63d0c86 0x15f441c84d7120a 0x190c0e6864d0f2e)) (q (w 0x73631986470c7a 0x190431d862f0f81 0x734319863903d6 0x18f440b818909ea) (w 0x1e7a0e6c3e70c86 0x1d9a13dc0070732 0x62423483cf1556 0x73432283e90c96))) (q (q (w 0x193427589c485af 0xf3c3b385210a46 0x192c321863d102e 0x191416b800707d2) (w 0xb920c4c189039a 0x12643da41cd8726 0x10f422b42d79196 0xb963ef82d085bb)) (q (w 0x191a17cc2af11f9 0x440182ff89e6 0x193420786391352 0xb0c214862c86bf) (w 0x109c31c864d06be 0x6bf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(3,1982578),(4,810742502202146832),(7,1026919682631073931),(8,1581239),(9,8966135533405595713682),(10,107212048482320),(11,972841298904367127),(13,127005874454574),(21,126455515504777),(23,13354803214),(24,8412557571358731853959),(25,14497235079),(26,8929260061856581976214),(28,62871559003791606865297543),(29,100615448510528),(30,128102769434758),(31,53199119357152700186869899),(40,9150593966942228054066),(43,15906463915),(44,8117274542246028517515),(46,626468390451578589096757665937),(50,139101778436253),(52,3689646088054599073809),(58,79724190687278),(60,134700644655253),(61,70729650618262991339077768),(63,435806883542358030672054009992),(65,563009333223759931),(70,2028471242300489109506482273075206),(72,105562780344367),(73,84668905660430),(74,954879131560116373),(77,1053963272775196819),(78,14093516814),(79,1117019163707097185),(80,626445115898937440784202817563),(82,10183021592041931055122),(92,14462490561363849658374),(94,1103511113872875695),(101,9335110970919289036994),(102,1139547060267606170),(104,9150404801458388541468),(107,4381461043096104420541146531512456),(110,2515288693821595278891962281033762),(114,163425615864559321056148537350),(115,86322065752122),(116,102816082534539),(129,139102986526891),(130,34760639186070445586989094),(146,7084373971557432877200),(147,9150422813657874776121),(149,80273610948643),(154,7158178974346683531402),(155,873792345753075846),(156,873796743799586950),(157,124804368777350),(158,14905419600110310195234),(159,1139534413333717165),(161,133605830910099),(166,99517682008208),(168,274752016621166617),(169,544992186337779753),(170,2535548808413768866215935795871778),(172,10846928735012546469894),(173,10847144907794660253702),(174,10847144912192706764806),(175,56628540203025),(176,788223404620783751),(177,1121499123834757255),(180,74961887327292797087547488),(181,9150449853955188408377),(182,819750800968704134),(183,1035923583082487942),(184,7718191139),(189,990907379225952402),(192,139102986444880),(193,123154966773834),(194,128108541313191),(195,563016478237351991),(196,123709621993496),(197,562985691509088281),(200,2170465435547780508135207559380998),(205,10994520702001000833034),(206,10994736874783114616842),(207,10994736881380184383498),(209,37222278540427220030974444614789988486),(210,1121520017039098057),(214,1053937981860438154),(215,1053944579064422538),(223,1053939631262097546),(226,1135009371148263485),(230,76472970765299591668170766),(234,1000293334364073784938147889181),(236,2454419176951112886146214660423705),(237,7158178974346683564166),(240,792729752825872427),(244,9150621011627320475728),(251,133606434644107),(253,9335079445721696051394),(256,9187523509180333392066),(257,1094503916833013954),(267,11289668611578937106450),(268,282270278373146871828672757766),(269,15053106169082507100226),(270,100617462005907),(271,15637995687),(272,9335142496114465693869),(273,1121529913046163637),(274,16617317561419301641822431885672923142),(276,133605830877331),(278,837769598330101906),(279,1089971177462849682),(280,1089973376486105234),(283,1116978477884399644),(284,112434676557185976996888658),(287,1121499123834839191),(290,1139547059998621724),(292,16309362842),(301,117270416639048001968898082),(306,100617260753031),(317,1098999263008358459),(320,1010196854862999930253693624386),(321,2028399433919380983149711151349784),(329,2150183024130998385228195511517224),(331,17780452848009836217045239751548026898),(334,15436538003),(339,601709890642776143012215996550),(355,16308559961),(356,170160127129874602330914981552477884923922),(357,2515266397298923014271456770277404),(363,626472924476831506461273817282),(366,1139534415279685789),(367,1053947875585507377),(370,9150449851754151944252),(375,133603750527158),(376,14499591248083033849922),(380,9187451394952520015931),(383,96217468846104),(385,16980582613),(390,1237018),(394,126457260597382),(396,7248355399),(398,136901748514982),(399,136904298856608),(400,297137347494756763937762803746),(402,126458334429393),(404,1026944423119003793),(405,752164366870970471),(406,16711819465),(409,73148646198845036336513074),(410,8929291613443661979830),(414,1486246156249423882),(416,128657626120331),(418,128656552321162),(419,133605830647955),(420,58830449418317),(425,6510190640),(427,1819518574713471015),(429,1012672735015357649503190843426),(430,123709555318944),(431,1013431425079377944),(443,1837523629186359362),(456,185823102918674),(462,9150639008438073245744),(471,134704335314994),(472,133605831155925),(473,15436849365),(474,1135041812513587335),(475,123157785313338),(478,76171514204267913856876744),(480,8389402653),(481,8117261015502415618098),(482,14497112214),(484,108861718208595),(489,123314123386405014953541657),(490,2535600814892773415135042660007970),(498,1026940025743884441),(503,2072805),(508,76473229087284363452235929),(510,139102315061402),(511,247605539200129040543652315146),(513,9150620994032718315568),(533,1139536064882999490),(538,139104530211029),(551,9298249010711395762232),(561,194620672491619),(562,194621209362531),(564,15705358563),(565,1139534415615557660),(566,1089998668676251814),(580,100609340956698),(584,70726772624412777812230184),(589,1139544861915750605),(600,297137347494716228791800496162),(602,819740898048262166),(604,9335079445721897255072),(605,136355079848104),(609,1094500066058780819),(615,130298637983791),(626,20605488368702659740253697723727413314),(628,59378997141551),(630,130307833036972),(652,1139547611231699154),(653,9298276039463032750258),(661,35738087718957),(663,563016481123033141),(665,13724918087124272185396),(666,307045703955139225257006268482),(667,112434676557185976996626482),(671,7121168376110976032785),(673,1053963273379610818),(674,864770296446763022),(675,702645112874147868),(676,16308854923),(677,1135043461982617780),(679,563016481056235612),(680,7121163854919699726416),(681,13355458607),(695,12282175539),(699,13490135175),(705,14351864145614343323654),(706,134698563895356),(707,14499438098204019736582),(708,1269807),(709,14315123789751604543522),(711,14942159955973048975366),(712,15089733908562725388294),(713,15089887040847405711394),(715,66524816007215),(717,14499591230488700059682),(718,14647165183078376472610),(719,14794739135668052885538),(721,10884029392041627942946),(722,139104933011672),(723,3186987),(726,3350823),(727,68725986951197),(728,3219787),(729,262473513392659557448776220682),(731,3350827),(733,73450914547256639574573250),(734,14094090329),(735,3350835),(737,11677474875),(739,80273610948709),(740,16949685328359529442341665865445228578),(741,139104932823221),(742,10067058759),(743,14942313105852063088706),(744,15052993570294320398402),(745,972859989864276066),(746,3318099),(748,16980467917),(749,1035908187906162790),(750,1089973926376145066),(757,307039356319737415769300418588),(759,702641815480746012),(760,1116972981198831736),(763,563008782662639663),(764,105562780606528),(765,819738705199775883),(767,1053922586415644778),(770,74960116241692341310070841),(772,1859759),(773,136355885244595),(777,9039972015756733325373),(778,76473229087284363116740802),(792,16711983329),(808,4612231017761222754369),(823,76171514204267913521299656),(824,7084198311377467080751),(826,819735405792378934),(828,837749804301860922),(830,864771402066083904),(832,1026919683100868776),(834,1008886590141939808),(836,123709018079325),(838,35738087784477),(840,66527702081584),(842,1026942224498704541),(844,2454431560583041301546289728946210),(846,1135006073687965820),(847,68725986951245),(848,68726658236513),(851,58830449516621),(852,133606099042451),(853,56631425966121),(855,68727597441077),(856,139104932790485),(858,1769667),(859,9335174031210213744834),(882,14765482131),(886,864790096045736000),(896,1053945129088696492),(899,15704358979),(903,1035928528602734689),(933,16309223622),(934,8634112156672665083962),(935,13429788191944845393964),(936,105564794388529),(937,6510166086),(938,126458334429384),(939,8634112177563386011744),(940,6980165667),(941,8412728714191080497306),(942,116006262300722),(943,1117019166458323040),(945,7248289809),(946,4362534929),(947,66528238952536),(948,1035907085978312785),(949,463901001410535466),(951,12550619179),(952,100617059221639),(953,8634112154473641828406),(954,4362534959),(956,127008089776263),(957,481917598943272974),(958,544988886595018800),(959,8965991420966902775942),(960,544971292731129894),(961,14027399318),(962,66527366414392),(963,3691192334),(964,139104597393579),(965,68723839295544),(966,725165861937872960),(967,995401079087431744),(968,16712007833),(969,1134987379708313724),(970,16980476129),(971,9335079445721964413122),(972,12953321521),(973,107214867234971),(974,1802435),(976,16980418780),(977,9335079437474352136386),(978,16712106137),(979,8265118726203019632697),(980,14315123807345938333762),(981,106115422896301),(982,16309330098),(983,563008783467946013),(984,1597590),(985,1139547611231699122),(986,1139547611231748312),(987,15101075609),(988,14905446625006609326090),(989,8966158076695587487948),(990,8486340029205837258813),(993,66527366266918),(994,1925142),(995,864791193677791286),(996,1035930179346415643),(997,1089973376687399081),(998,2040037),(999,481918149437284378),(1000,15705006227),(1001,8412728729036769140881),(1002,16980385909),(1003,481917598876090382),(1004,9150639008432972570679),(1005,100615380688935),(1006,563016481592983602),(1007,1116998272919207993),(1008,76169189306452799985762333),(1009,463901001343385614),(1010,463924642386993199),(1011,563013732344274973),(1012,66524816007216),(1013,125906296438807),(1014,16980344949),(1015,13557522579),(1016,1117027414004408500),(1017,76170960747899201392476234),(1018,139102986346675),(1019,3691192337),(1020,517946946456313882),(1021,16980344941),(1022,1597594),(1023,9298194926832661831741),(1025,68726658138172),(1026,1026919682631098536),(1027,16309108890),(1028,68726658039856),(1029,1026944424931434690),(1030,7084252354570109820987),(1031,66528238952504),(1032,1026942225169875094),(1033,14094508182),(1035,1026944424662892738),(1036,9187505493132019597506),(1037,7084387452663326171179),(1038,1026944424931295426),(1039,8634112159971199967296),(1040,136903694131305),(1041,16711876713),(1042,136123914217843328727649065152279419633670),(1043,8301872591221211742263),(1044,9298167921727169372207),(1045,16309223574),(1046,128108541444306),(1047,133605831188693),(1048,133605831123098),(1049,16980541665),(1050,1269782),(1051,14094540954),(1052,1013430876196315281),(1053,563016481593032760),(1056,123709890961601),(1058,34760565358550211042435099),(1059,68726658187338),(1060,12953297049),(1062,134702725243050),(1063,213009),(1064,3959660566),(1065,1026936727209074888),(1066,385050),(1067,59380540907593),(1068,7248551984),(1069,794716),(1070,7248609377),(1071,180241),(1072,8120967241),(1073,794712),(1074,68725987016733),(1075,1013428676904624273),(1076,66527366496326),(1077,544998784011919398),(1079,136905506365575),(1080,563009333223710749),(1081,563003285909807163),(1082,14832836705),(1083,16712106209),(1084,136904298954960),(1086,563013732276854829),(1087,15906521293),(1088,130307229155533),(1089,1121530462131069129),(1090,14497226769),(1091,14026637416),(1092,13623754822),(1093,1026931779137937562),(1094,118757322809415),(1095,1810529),(1096,9335169523761758757043),(1097,129207717478605),(1098,68727597703253),(1099,9298276039463032995975),(1100,129207381934285),(1101,990855697413849115),(1102,9298276039463033012434),(1103,66524816048153),(1104,139104933011692),(1105,5369315345),(1107,129206710657163),(1108,11677474876),(1109,68726456852557),(1110,14831853648),(1111,170161290386912607517414682755875578781730),(1112,74960485185570012660121622),(1113,14496170001),(1114,35737819275289),(1115,563016481593065532),(1116,14765211723),(1117,102265051635847),(1118,15089887047994768236578),(1119,1269774),(1120,20771621605574722358532351492748804162),(1121,123617277192009961460531234),(1122,1008889885857603610),(1123,123709018054801),(1125,139104933011676),(1126,76473192157756421884493998),(1127,544999332492271641),(1128,136904701452438),(1129,12282150963),(1132,1008906382290452506),(1133,9335079445721964552386),(1134,136905506955469),(1135,3691200537),(1136,68727262240860),(1137,68726658236496),(1139,139102986608851),(1140,1116992773347090480),(1141,134697892724818),(1142,563016481593188444),(1145,133605763915936),(1146,68727262240828),(1147,8301904127963743871030),(1148,309517956149306867213540851746),(1149,16712106073),(1152,12550619187),(1155,1765467133854670854),(1156,16980476001),(1158,12550815901),(1159,563016481593196636),(1160,66528238764073),(1161,127008090022023),(1162,1139531660124684344),(1163,118760544854169),(1165,56628540203050),(1166,873798942822842502),(1167,106114617417873),(1168,1522280453443960916),(1169,68723839295536),(1170,1486246156517867590),(1171,4612231007314788229180),(1172,1121521666105114818),(1173,1121529913046376658),(1174,1777761),(1175,8633859946850014077069),(1176,9335169527061232910508),(1177,544988887131889720),(1179,139104932790453),(1180,139104932954293),(1181,12550750347),(1182,15033565265),(1183,6980116528),(1185,2150183023526277184971203076702218),(1186,102816082509963),(1187,123708346933398),(1188,1116992773347090489),(1189,309521583849251543470790049826),(1190,15089733922307694616582),(1193,35738087759897),(1195,12550750365),(1196,133603213394067),(1197,73450582312183234219262006),(1198,12550750355),(1199,3154460689),(1200,9335079437474217869466),(1202,1103514961828012178),(1206,810742502202146831),(1207,126457931284614),(1208,1135035763991093344),(1209,16309305522),(1210,16309305525),(1211,30225580753343826241011726),(1212,1094498966748709010),(1213,105562780327978),(1214,127005875363990),(1215,35738087718941),(1216,7158178969948368552070),(1219,1876088),(1220,517946396499173414),(1221,29922832695026112912244742),(1222,15638012054),(1225,563016481593163832),(1226,8486511180284925698087),(1227,4362461226),(1228,14351864157160289263626),(1229,1139513522142937256),(1230,1008906382290452494),(1232,385046),(1233,3691372569),(1234,463901001410535438),(1236,4362567727),(1237,68723839197213),(1238,123157516845110),(1239,1425434),(1240,6510166030),(1241,562985691509047338),(1242,163425616307353245215308726278),(1248,1139547061408858292),(1249,128656954572938),(1250,139104597393580),(1252,1139547059328016539),(1253,1892374),(1254,12952395818),(1256,8486340029207381065789),(1258,972892980448002194),(1259,8412728724089973784721),(1261,517946396431958042),(1262,486447590205251631),(1263,120960373448861),(1264,517972787932479526),(1265,106114617516192),(1266,13087752348),(1267,134704335896755),(1268,14295900304),(1274,59378997141521),(1276,1089973926376087722),(1277,3154329622),(1278,8412728721890614984864),(1279,128657626120396),(1280,517972787999858726),(1283,75264635106374136964137102),(1284,139104932864208),(1285,6510133262),(1286,1135043460975263849),(1287,14462490573459618586630),(1289,4612231017210392829981),(1291,1117021365884239977),(1292,950362336048087155),(1293,16980476061),(1294,12550594707),(1296,12282380441),(1297,15502680124),(1298,1135043461781430389),(1299,76171477310752275358351477),(1300,8412557571359201657000),(1303,247606446115881703097323814922),(1304,128656887865482),(1305,9150404784419448447030),(1306,12953444521),(1307,16376553698),(1308,16309223559),(1309,15089733908563463725062),(1310,123615100178949695544115210),(1311,120959836577949),(1315,12953444497),(1316,2028374673607142817089751238328326),(1317,14094123083),(1318,8523422685585472848022),(1319,517946396499173398),(1320,9298212923639857995875),(1321,7969754632302258978961),(1322,139104933011688),(1323,8633913996085943459883),(1324,1008905284121591904),(1325,1103507265045233832),(1326,1035926881885814886),(1327,3948067134974747607087),(1328,130305751867434),(1329,133605964857494),(1330,128108541051030),(1331,4966629423),(1332,136123914136696357036982884273683326713862),(1333,32439284244505),(1335,35738154885145),(1336,8412728714190879137937),(1337,873792346222944394),(1338,517973337956999210),(1339,1008889885857603607),(1341,32989308665885),(1342,16711983320),(1344,106114617442449),(1345,123708011569297),(1346,138555110088899),(1347,3154329617),(1348,122408351372412926619615298),(1349,2434178864865468816027776591470626),(1350,68726658179120),(1351,123315045737123898500644930),(1352,837770148085809267),(1353,68726657769489),(1354,15052975560844150145052),(1355,10847144907794660253719),(1356,66526963572783),(1357,123617129618052973334986786),(1358,102816284008587),(1360,2069053383298060412922936460328966),(1362,14351864159359312551942),(1363,68726658187306),(1364,68917073725751215135105169),(1366,270248417060904986),(1368,20771215915288153484462606280588328994),(1369,15101075613),(1370,8412728714191080497179),(1371,123708011577489),(1373,68723436568605),(1374,16617317549041412627748213487919570978),(1376,9335079445720152146073),(1377,8412728728487013326993),(1378,3691102215),(1379,68723839295535),(1380,32989308600349),(1381,544965794837422121),(1382,2029367053930761338907),(1383,30225580753349874091950114),(1384,481918149437308975),(1385,35737282363430),(1386,168799994745461830155495944966730982686754),(1388,16979828845),(1391,950361788171845811),(1393,297135835857880420980431011864),(1394,8275485592711739674375548742156298),(1395,563013182521401386),(1396,139104932905141),(1397,53332220223571),(1400,170157800778008366903696169689291595825158),(1402,75264044999724857205956753),(1403,12282282007),(1406,1425430),(1408,19949415999091713996111887),(1409,136903694819497),(1410,297137347494716231541116469282),(1412,1139531659721982002),(1413,15369650290),(1415,66524816048183),(1417,5369282607),(1419,123314123386407213708361757),(1420,3154403342),(1422,91812375379982),(1423,3959660558),(1424,12281454639),(1426,2250768515762013560846),(1428,481917599077490714),(1429,864776894657552398),(1430,20771215915288153484462613428554760226),(1431,57179973885999),(1433,4243233079294842822703),(1434,97313691721775),(1435,13355319343),(1436,106114348081166),(1437,9150620990736599302200),(1439,139104597393589),(1440,15705358383),(1441,837755302261776400),(1442,16309256394),(1443,9150638968851158327395),(1444,9298275989428407902297),(1445,1135043456009175137),(1447,14094123105),(1448,95660733153294),(1449,14094540822),(1450,138548129792015),(1452,1103514962096447634),(1455,1925135),(1456,563016481593188412),(1463,139103925796981),(1465,1134992876326314006),(1468,16980418785),(1469,12953395246),(1470,1892398),(1471,7158178974346951868550),(1472,126453501706266),(1473,1089987120515678387),(1474,1925166),(1475,9335079445720152088721),(1476,106114617385105),(1477,702645114417668120),(1479,1237009),(1480,136354475212888),(1481,139104932937909),(1482,6510313549),(1483,15089733920108671377422),(1484,8412728726288393060512),(1485,8486367031561879601216),(1488,4697759758),(1489,100065222246415),(1490,111608819703906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575812,get4 s2575812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73631e86430399 0x427a88e70649 0x275c1c581cd00e6 0x11541b9863d0c86) (w 0x27d20e6c18906be 0x115430783730ff6 0x6241af8639039a 0x202417f8000839b)) (q (w 0x18ec31781f300d2 0x13cc2a142ff8c82 0xe2431689ab0002 0xbfc307832913ae) (w 0x193431c863d0c86 0x62422a8373039a 0x13c432241cd86be 0x202428386470946))) (q (q (w 0x19140af863285ff 0x4431a84f109e6 0x364066435f839a 0x191c404864d150e) (w 0xd861af838103da 0x13b44ea89c90f55 0x33421386e51102 0xe04471864d0f2a)) (q (w 0x427a86450946 0x734008818906c2 0x336325835f0c8e 0xdcc326879905fd) (w 0x219c22b845b0f2e 0x62431e86430246 0x33430742ff839a 0x2632066c64b05fe)))) (q (q (q (w 0x190c2b3881d171e 0x183c0c480cd0c7a 0x73416d81cd0246 0x183c4428454819b) (w 0x62406684570246 0x48c5c540cd839a 0x27a40918b9885ff 0x62431e864305f6)) (q (w 0x22cc30742fb839a 0x18f432182fb13ae 0xbfa17dc3730312 0x18dc17d845b0236) (w 0x6260c481cd019a 0x55217dc08b0a25 0x83c1644155832a 0x81e0aa8211040e))) (q (q (w 0x276a107c973000d 0x642164c2111136 0x33217fc2130412 0xb8c53340cd8166) (w 0x11fc52d435f85c2 0xd96059818886c3 0x1c021bdc4270811 0x147c0034395838e)) (q (w 0xeee213879c8743 0xbb417983e90ea9 0xac4106829487bb 0xf8649489368563) (w 0xf9e0cc833b0995 0x1a1f9c51b000d 0x2d8437843f58d52 0xdcc48843f78dee))))) (q (q (q (q (w 0x111659b80008877 0xa4a223c8690db5 0x11460bc821104ce 0x2e4c49c84e707c1) (w 0xe6400343e18296 0x8c628482308733 0x1a229c51d000d 0x1dfc003446788ce)) (q (w 0x8be284822e8933 0x1a25fc539000d 0xe7c0034397872e 0x137e28b8006873f) (w 0x1a113c227000d 0x8ac00344eb8a76 0x13b640380068457 0x1a277c5090fe1))) (q (q (w 0x227400345159062 0x10d621a80068a2f 0x1a28dc8dd000d 0x1d2c003451d905e) (w 0x14e635b80068a3f 0x1a1d8c3b1000d 0x25d4003453b92f2 0x1506284866e8a7b)) (q (w 0x1a111c223000d 0x2564003454392b6 0x15763d980068ab7 0x1a2b0ca39000d) (w 0x1424512456b946e 0x15d62848a268ae7 0x1a2c6c8a1000d 0x14241da4599950a)))) (q (q (q (w 0x168628489c0876b 0x1a2e2c5091261 0x152400345d794aa 0x92612480068a93) (w 0x1a2f0ca63000d 0x169400345e59196 0x113e284844e8b4b 0x1a01ac5090069)) (q (w 0x23cc00345bb8b76 0x183628487ca8be7 0x1a114c229000d 0xd1c00344c38986) (w 0x189e5a28006868f 0x1a316c7bb000d 0x14241de42ef85de 0x11b6284846c877b))) (q (q (w 0x1a2eec5090bb9 0x1ed400345198a32 0x18ee28489648c67 0xcca19ac5090669) (w 0x21bc00343338a12 0x19263d680068c7b 0x1a325c50913f1 0x80c00346539256)) (q (w 0xb1e16380068407 0x1a0fbc1f7000d 0xa9c00341438286 0x196e4158006854f) (w 0x2e0a334c50916b1 0x225c003466f8a12 0x4e00980068d27 0x1a110c5090441)))))) (q (q (q (q (q (w 0x1d445a8400785ae 0x14263e98ac285af 0xaac14881b105a5 0x9ac133824d0b16) (w 0x1aa641486e88523 0xa8a356cb490e41 0x270a2adc55b1302 0x7e400746b38732)) (q (w 0x4841b241f983fa 0x1414190850283fb 0x1b6c59986b88643 0xe1455e46b78dba) (w 0x1aec10883328d97 0x1bce59986ba8dbf 0x14da380c8630da9 0x1bcc37846038c06))) (q (q (w 0x84459446f38dde 0x1c3622486c08e17 0x2194367471d87d2 0xf3c207871c8e57) (w 0x236c43a86c08e3b 0x1b02396c6bf0d8a 0xb0c35d88651082 0x1b3439686cf116e)) (q (w 0x19541e7840f0e3a 0x29d427a86c68e3b 0x213405e818d0d92 0x15ec2be84ef09ae) (w 0x106c2e781d4817b 0x23845b084ad083a 0x19cc36186c902fe 0x155c27986cf0d7a)))) (q (q (q (w 0x2f43678a331076 0x1b3438e8655079e 0x25241f586c0817b 0x19541e7883b10ca) (w 0x24b436041d58d9a 0x2f605e83e9083b 0x172c372822f1199 0x1b1435f89290bb2)) (q (w 0x1b0439580bd0e3a 0x13be32a83cf07d2 0x215406c876f12bd 0x176641c86170002) (w 0x1f7c0ea89150d9d 0x205c1f585d90d76 0x1afc362892d0d82 0x1b3405e871d079e))) (q (q (w 0x1f7c48a40bd89de 0x9dc20986ca83ab 0xb444bf8449089a 0x1af433986c30d9a) (w 0x195435c82ad079e 0x113413a86ca89df 0x19cc36182d112fe 0x104c15683cf0d7a)) (q (w 0xfc431a86550d72 0xf3c22480bd09de 0xfa41f582e48827 0xab416684130d82) (w 0xb9605e86b90caa 0x155c20d82791295 0x28cc509883b0ae2 0xf3c35e86730572))))) (q (q (q (q (w 0x9e635c86cd0caa 0x116413c81fb0d9d 0x2f41f483eb0312 0x23dc35f86c50e3a) (w 0xb9435d80bd0d72 0x2acc3ef40bd883a 0xf3c2a6883b07d6 0xfa43664279817a)) (q (w 0x46c0ea427984f2 0x10f41e781fb08b2 0x1b1435f83e90d9a 0x75605e82790d9e) (w 0x1b3c0ea81151581 0x2f435f86c504f2 0x2aa20fdc41d03ab 0x1afc19442798232))) (q (q (w 0x1e2c36742b98d8a 0xcfc31342e58d72 0x10a40ea84548827 0xae445986168837) (w 0x106e20d837303aa 0x1afc3628ab5109d 0x115a20ec2b90c2e 0x45447444ef8852)) (q (w 0x107408d86bb03e6 0x1f1a2ecc2b90c2e 0x46c2ec83e91046 0x2cb215cc2b9083a) (w 0x11ac2c0417f82fe 0x11ae16886d0883b 0x94a2ecc26f0ab1 0x1bba31ac255152e)))) (q (q (q (w 0xb5c5d0848708da 0x1a8c04885070942 0x178216bc61b0702 0x14ec10783470132) (w 0x109c10085168133 0x20dc207885b0d82 0x1afc12485150812 0x92636284690732)) (q (w 0x145c212887f0af9 0xec41cc83e9102e 0x19d44538248868f 0x20dc49485610c5a) (w 0x83c11583990d7e 0x1c32124c6c50132 0x150c2b083cf068e 0x1b1404c86bf01e2))) (q (q (w 0x21d42b043b1881e 0x92428b84270d82 0x4a124c3990a3a 0x8ac12486750a92) (w 0xec43628099041e 0xf3c1a389ac8027 0x102407885430ac2 0x1b1435f80990026)) (q (w 0x16ec4d640138732 0xf34188831308d2 0x4c1cc86c50d7e 0x3641868561079e) (w 0xc52115c3990812 0xf3432d8327093a 0x1541158675012e 0x4c1cc86270812))))))) (q (q (q (q (q (q (w 0x15440589ac80ab 0x1561e786bf0d8a 0x229c0fb84b50d71 0x134427680970cea) (w 0x196c056849d08d2 0x4c02a85610a3e 0xfdc37a40138732 0x71440686f680ab)) (q (w 0xab420e87348457 0x11f423f82fd055e 0xc4e5b087288493 0x5140a587cd0c09) (w 0x92416843158292 0x18c4398826f0db2 0x5240a581450dda 0x28841cd8230864f))) (q (q (w 0x9fc20786430812 0x18c439882d1116e 0x92423c847f0ad6 0x2de434e86ed0db2) (w 0xd1e0a58149028a 0x9241a380d90911 0x52c0a286ed0db2 0x13cc18942498292)) (q (w 0x1bb416981eb0002 0x2de434e86310e62 0x52c23c847f0ad6 0x277a189c149028a) (w 0x198c21480ed1432 0x1a742ba83130586 0x514376824916f2 0x15ac31881490296)))) (q (q (q (w 0x28fa124c47908fe 0x13cc0748429068a 0x7ac16180010cc6 0x1cc418087e905a2) (w 0x18c434e86ed062a 0x924362832716f2 0x3a60a481450296 0x2c2a124c42913bd)) (q (w 0xc4e0a5864915be 0x27c18ac0c50ee1 0xd16365844a864f 0x3a438b888f0f41) (w 0x13cc5638000868f 0x7c41ad82808763 0x2a34431885b0d42 0x1bb437e868708de))) (q (q (w 0x1c5c0a4814b028a 0x216c38b428181d2 0xa0434e441d81d2 0x5142798729068e) (w 0x5fa140c1490296 0x15b42748503070a 0x1c5c37e868708de 0x1dd44d481eb01d2)) (q (w 0x5240a581450dda 0x3a620e82810002 0x103c07485810e69 0x3a623e847f083a) (w 0x9cc4c3417f9092 0x5fc32187eb04aa 0x1064331890d040a 0x3a400886c510b6))))) (q (q (q (q (w 0x5240a283ef0d3a 0x21f4558417f8296 0x15cc2a7852f095a 0x1bf4343846f0e62) (w 0x1b6442e8a8d02fa 0x3a4008817f0626 0x5141f7869d09b2 0x9ce3e6814b0292)) (q (w 0x2172140c92d14f9 0x1a1c134855511f2 0x1a7444a86c50dfa 0x24440a2814b0292) (w 0x5fc18983ef0ae6 0xf5c1be80e90022 0x9a6140873110c6 0x9a440784f10e49))) (q (q (w 0x1ca414087310ae6 0x440bf831304e6 0x15aa0bfc3ef01d2 0x55c23f84791402) (w 0x9a607480110d8a 0x48c3988689121d 0x13f400486310ad6 0xcdc1b6815f06e6)) (q (w 0x11f423f847909aa 0x29743f1818d134a 0x5240a2807309e2 0x5fc38b80010296) (w 0x9ce07480110d8a 0x55c24784ff1625 0x403986c5134a 0x1a72140c0e90022)))) (q (q (q (w 0x5140a58b7904e6 0x9ce0bf87170292 0x120c2ba82ff0a1d 0x52c134856b0956) (w 0x52423f814508f2 0x4436286fd08de 0x18c4398830b01d2 0x1b644cd817f0e2e)) (q (w 0x55c3f182810fae 0x5240a280730d8a 0x3a400880010296 0x22134c2730e52) (w 0x7440ef81ed156e 0x52c0a48073029e 0x3a40bf87170002 0x23b42b541ed828a))) (q (q (w 0x2de422c869d081e 0x2e841b980090246 0x7b424f83071626 0x1ca41348725130e) (w 0x11ec23f847904e6 0x52c0a4814500e6 0x3a40bf87170002 0x15420f6c4f50013)) (q (w 0xe341c0845b079e 0x3a418082fd0c42 0x5fc38b86310e62 0x3a400484a31506) (w 0x5fc38b86310e62 0x5140a481ed14ba 0xd9408640098296 0x4436280090242)))))) (q (q (q (q (q (w 0x4860bf871701d2 0x484004812312d9 0x3a40a481450296 0x1e72004c17f0e2e) (w 0x2e1a074c79b0852 0x1b42090c0090776 0x51c11741458eea 0x52615182a1035a)) (q (w 0x52e11581c50da1 0x29c2a580d708a5 0x40407f83bf019e 0x1442480c6814f) (w 0x2419440cf8022 0x3fe004830481af 0x10aa0bfc00907c9 0x2440b41c58012))) (q (q (w 0x8ae004885283db 0x3a134c0091031 0x24494400f8012 0xa06004853884e7) (w 0x185217ec0090d29 0x2434042ff8012 0xc1600487a28603 0x275a185c00912c1)) (q (w 0x2451443138012 0xc600480308653 0x29321a3c0091021 0x242f043bf8012) (w 0xfbe0048ac087cb 0x201220ec00914e1 0x242dd442b8012 0x11b6004888a88a7)))) (q (q (q (w 0x18b2237c0090985 0x2440e44798012 0x11f600489fc88f7 0x1d6a23fc009170d) (w 0x2425c44838012 0xfe600483f8890f 0x2bd2100c0090401 0x2402e449d8012)) (q (w 0x1e004800680bb 0x7e2256c0090a11 0x2413c41f98012 0x266004809884f3) (w 0x2362004c0091015 0x45c08e865f01be 0x14fc53b44b58022 0x1b5425a861f10be))) (q (q (w 0x267225cc0110d82 0x130e30f80670022 0x17440f485250e3d 0xce418483cf07e2) (w 0x60c5d088b307ca 0x2b405b80d91476 0x1e3432f885f109e 0x187c49e80670986)) (q (w 0xb3438a86f90d06 0x1c6438d82db0d82 0x144a0c1c01109ea 0x1d5c4e1838f1202) (w 0x13d416d84b9128a 0xf942fd86b283d3 0x236406c81e90286 0x47400884b90c12))))) (q (q (q (q (w 0x2a2a0c1c2db0306 0x200c16882d3075a 0xc418e41e991ea 0xb52166c1470063) (w 0x1144491424f849e 0x1a921d6c2af0f16 0x6cc4a1435f86be 0x13e427987068973)) (q (w 0xb8c170848b06d6 0x13d4381835f05ce 0xab453d42e186be 0xcfc115840885c7) (w 0xb340b1842a8457 0xb9e22089fe82c7 0xd7e17080af1479 0xdae25e881f0995))) (q (q (w 0xee61dc843f0afd 0x10fe245888d0a25 0xece1c983b30811 0x8ba261c3930625) (w 0xb841a244d18fea 0x80c44981ec868b 0x1b0c4bb44d58732 0x1cc0e8812d049e)) (q (w 0x13a60f582e11342 0x12a4245831b0aad 0x161c1bc89068953 0x43405b836d06e2) (w 0x874548437185c2 0x25e04b83f4843b 0x11621bcc15114dd 0x64221cc47d0872)))) (q (q (q (w 0xb84001419185c2 0x11f6170858e8007 0x139227cc2e10b21 0xb842f544e585c2) (w 0x142617085ce89fb 0x174228ac2e10f51 0xb84178453985c2 0x14ee170858285e3)) (q (w 0x230229fc2e10b0d 0xb844a5454385c2 0x1546170894c8a9f 0x1a622aac2e11369) (w 0xb8451d456d85c2 0x15d61708a888ae7 0x2a3a2bfc2e114d1 0xb84572458385c2))) (q (q (w 0x163e17089988b0f 0x2c5a2c8c2e11549 0xb8407245bb85c2 0x866170821881cb) (w 0x14d22e7c2e11601 0xb844bb453585c2 0xf4e17083d28ba3 0xa5a2f0c2e115e1)) (q (w 0xb84412429785c2 0x17ee1708b968bd7 0x2b8a302c2e1159d 0xb841bb461585c2) (w 0x76617081d886ef 0x1a210dc2e10435 0xb84457406985c2 0xf5617083d48c43)))))))) (q (q (q (q (q (q (q (w 0x2cb2103c2e1040d 0xb84112462d85c2 0x5561708154844b 0x33a170c55b0001) (w 0xeec1f7400d801a 0x32e00480ca819f 0x13e21f7c01111ed 0x2cac368455b80de)) (q (w 0x42c59282d28c63 0x1b740c387408c87 0x19263a186c90de2 0x159c10e84a10655) (w 0xcae0f785ea843b 0x262331c3990811 0x17341b741438286 0x6de0db85548d03))) (q (q (w 0x1a1e0f580730ba1 0xabc51146898002 0x28c10582428d2b 0x166c15482770a62) (w 0x5642d4853f05e2 0x82e2c7858a8147 0x162a121c81b0de1 0x13c40d745318a76)) (q (w 0xc7425d41af89ea 0x2c7417482f3093e 0x6bc0c6814100e6 0x4ec09b84f50002) (w 0xbcc27881ac85e7 0xdf404e42f389ea 0x434cc0730977 0xbb41dd868509ea)))) (q (q (q (w 0x47c03e469d826e 0x27ec173861d019a 0x39c1b9838100ee 0xbb40a488e301b2) (w 0x19d414382f505ee 0x1de3c985ff0002 0x1dc1d0829b1385 0x7040b6849f0942)) (q (w 0x13d40d681bf0282 0x6bc179869d09e2 0x4dc17482ed0276 0x1f60828a7480ef) (w 0x1dc2ed818d1235 0x265c33e40778002 0x403b86bf0022 0x14ea03bc18d026e))) (q (q (w 0x3ec12d81090102 0x1e7416180d9081e 0x9243c985ef1386 0xbb42e3812b0776) (w 0x336447879c8103 0x1dc27980810d0a 0x19f409b807100da 0x1dc033861d148e)) (q (w 0x33409b4077826e 0x39e07487fc8103 0x4dc03b80810df6 0x1e7421989e480ef) (w 0x1dc45f87fc8103 0xc8c5824077826e 0xb4c16a88630476 0xdb41a5844a81d3))))) (q (q (q (q (w 0x6f407440fb86ea 0x11f2082c5070a0a 0x7ac2e840af815e 0x2e629f80b8826f) (w 0x9620a0c1890c7d 0x8dc3364149932a 0x6b616288b682db 0x3fa0d7c3f1126d)) (q (w 0xb401e41bf861e 0x104a01ec0d50796 0x4e41f941c185fa 0x11a428b413b8276) (w 0x1ec440980fe84b7 0xb160ee800081ff 0x98a173c5930a71 0x30448b8567043e))) (q (q (w 0xf3c43187a6843f 0x5440a242e98ace 0x24fa0a8c26d14de 0x159c25082d903be) (w 0x342ff42f387e2 0x361e380330176 0x162c2da8acb0339 0x11415a858f08fa)) (q (w 0x2d44ed87f90562 0x214458f80df016e 0x212433342b58422 0x1c9c34786dd056a) (w 0xbcc3a080110d92 0xbd61388558856b 0xf5c1e884910a9e 0x1a3c29188650fce)))) (q (q (q (w 0xf2c01680d285ef 0x1e2453985ff00f2 0xa7c150805301de 0x81410482f70e86) (w 0x1d0400886c90e12 0x212433382b505e6 0x14843ae83c6805b 0x14c3c48a7300f3)) (q (w 0xf1a029c29f0542 0x34e305863b143a 0x15e42bd83630669 0x14e008805301a6) (w 0x1d0c20c81ad05ed 0x2124333802d00a6 0x443648709056a 0xb649682f30e82))) (q (q (w 0xd0400680bb01e5 0x103c1cc865b0cc6 0x218c01683cf10b6 0x17fc2a4893a801b) (w 0xb400680bf0176 0x34496865a801b 0x2e24000400d805a 0x14014807a805b)) (q (w 0x1d4c18383cb018e 0x102c20483370736 0x18431280d903fe 0x2cc3c387f70212) (w 0x1b241be844b081e 0x3432383cf0022 0x14e03885508053 0x1a4a014c02910c5)))))) (q (q (q (q (q (w 0x268c364407b8732 0x400686470022 0x15ec3a1400d8052 0xa620785210a46) (w 0x24844c4848508c5 0x17542fa85bb0596 0x952069c13d0b26 0x18b40698209002e)) (q (w 0x1a3c014855902fa 0xf441eb83cf0e4e 0x5e0dc800d0de2 0xd12014c4ff0ab1) (w 0x5c22580290a4e 0xf44378839d05a2 0x92c393868f001a 0x844f040178a9a))) (q (q (w 0x12c2654021803e 0x68400040298092 0x18cc25981c481a7 0xaac2e440f38bca) (w 0x686219865e82fb 0x29ba0d6c3970ca5 0x3438d41b98c5a 0x7fe056897c801b)) (q (w 0x56c15ac47d0b55 0xbce16784508597 0x14fc03680e3021d 0x964138815b0b52) (w 0xb5a087c211149e 0x53c2e8861b005e 0xbe000809103a2 0x7a2048cac70759)))) (q (q (q (w 0x1c8438d815b855e 0x195216bc6830e2a 0x168c31a42f78782 0xd8e0f581d0868b) (w 0x4221cec14b05a1 0xf3c45941ff83fe 0x104e23f861887e7 0x1b840b5883b0dc5)) (q (w 0x21540ff80008833 0x7cc1c3877c83ff 0xdf40748506870f 0x11cc23a850281d3) (w 0xbbc189845888a3 0x1a7a21ac435087a 0xf4c10d437586ea 0x9d61ba82750b26))) (q (q (w 0x6760ce847d0b69 0x1b821f9c3f30899 0x8ac23644858fd2 0xaa40f883448457) (w 0x1c42f5446d8556 0x4340f781f100da 0x14ac07444918c0a 0x16cc0368b1e81d3)) (q (w 0x1e3c0a588b6893f 0x110c2078429084e 0x8c15a815c89ff 0xdfc1f9402382e6) (w 0x1c7c0f580e882bb 0xad600086970dc2 0x190a1bfca990da9 0x1a1a1f9c07303d6))))) (q (q (q (q (w 0xdfa295c6830e2a 0x13d400082b507e6 0xaec45e42b58902 0x11d442e437f8b76) (w 0x11b4587453f88e6 0x1dec01187d688db 0x1cc4d080e301c2 0x1204125801b03fe)) (q (w 0xf4410d40238cf6 0x7fe1ba88610a72 0x15644c481770c69 0x5540ff85ad1536) (w 0x5de108852310fa 0x2c7c428806d0b1d 0x2df210dc4fd0a2a 0xf4410d80fb00e6))) (q (q (w 0x1aec0bb886310b6 0x19ec24088610046 0x1bc437a86d10dd6 0x5de27882b50dd2) (w 0x1a3215ac1550001 0x152606f82ad155a 0x13d400083990d31 0x14ac5be454f82ee)) (q (w 0x2b4a2a7c54f0b47 0x2042cc45ab825a 0xdf41cc809c8b33 0x6c03986e902ee) (w 0x14c084409d8a9e 0x2d427c4053821a 0x86a2d6c053016e 0x218c42d83d10d4e)))) (q (q (q (w 0x117c1f385ad03fe 0x1b44375867b0132 0x5dc43086bb0de2 0x27437484f10dea) (w 0x1a5c343409d8a9e 0x19dc34341778e5e 0x41f9845f8dae 0x8c37843f389ea)) (q (w 0x8e27883f30da2 0x108c212800908f1 0x109c1dd84868a9f 0x16ce5b086ce890f) (w 0x22c22dac3eb0cb5 0x47c30d45c986ca 0x37c535884f0c72 0x17262e486ba8bab))) (q (q (w 0x17562ea81150cb1 0x14141a588a303e9 0x17b41bb85b9083e 0x7d61388a9b0b3a) (w 0x293c41d80ad0b79 0xadc1d2838f03ea 0x23b455d87dd0566 0x1bdc02a820709b2)) (q (w 0x8442e485d5090e 0x1bac33d809d0886 0x1aec37886f50da2 0x7d61f9802309e2) (w 0x213c31c81210c35 0x10d2090c0df14d6 0x364331434b8232 0x19641a5861b109e))))))) (q (q (q (q (q (q (w 0x1aec36884270242 0x103c290827a8243 0x19640a5887111ea 0x9ee37b84d90da2) (w 0xa3c2fa8465154d 0xd942e4810900a6 0x2e921a5c6bb0cf6 0x3642fa840b08ca)) (q (w 0x16d220fc10900a6 0x10a41a5841f015a 0x7d409086f704f6 0xfcc33d86d10de2) (w 0x8c04e84f10902 0x27642886588047 0x2b22090c3150e1d 0x16ec5ca41f5855a))) (q (q (w 0xaec09e85930a12 0xd2e1c78b088577 0x102a1f9c1e10001 0x91606c80df048a) (w 0x36406f80a10cbd 0x1644036810a886b 0xb44154858b0b1e 0xbcc0f781f1016e)) (q (w 0xc9c36686050922 0x1a5c39781770002 0x12f438f82f38dc2 0xf441eb84e488cb) (w 0x1b5c1db886309cb 0x119425e856906fa 0x2a82284c0230db6 0x7bc0f880b70552)))) (q (q (q (w 0x1fa42488b0f0f02 0x1c8c34586c70422 0x218c272885a8b6b 0x16d4272c53f06fa) (w 0x15a454c80010242 0x8c2848465097a 0xa7418a868488cb 0x135c1bb85008a13)) (q (w 0x11942958b848b73 0x16f6193800088cb 0x484000417782ee 0x8c0bb8a990b93) (w 0x7bc15d84fc82ef 0x1fa4587815307a2 0x1ae438088610d4e 0x1b7436d874d076e))) (q (q (w 0xaee36b86770dc2 0x1a9c21085ad0bd9 0x216c1d4854907ce 0x1d045c886cd08c2) (w 0x28a1dbc6970e76 0x1a9c0f781f1004e 0x216c283886907ce 0x1dcc435886106fa)) (q (w 0x128c3ac86c90d86 0x5c230843e8147 0x95449980ad079e 0x128c051821104de) (w 0x13a415d83b70b6a 0x8c232856902ee 0x9bc2cb846c802f 0x1a2c36382110fd2))))) (q (q (q (q (w 0x77c0f040a38e46 0xda400085070996 0x5de030852b06ce 0x21ac3af810b029e) (w 0x1c7c38c843510d2 0x5c3ab871b0daa 0x156200bc02308ca 0x1d9c1e883d70c42)) (q (w 0x1b8c36d84a30a46 0x78636b86770dc2 0x12f439e84e50e91 0xbcc56385c88577) (w 0x12f401181e10576 0xf5c31043b7802e 0x9bc3b386c30ce6 0x249c16880a30822))) (q (q (w 0xbcc1db8523055e 0x5c01181e10576 0x15bc31f41e1897a 0x7c413b827f0526) (w 0x176449182d10d82 0x20a429184a3055e 0x1c5438f87190e42 0x8c25e81e10daa)) (q (w 0x16fc0ff41e1802e 0x15b41a4844a8577 0x1564160862d07a2 0x9bc58781530832) (w 0x23c15d82170496 0x143435784a90a1e 0x1b8c36d874d0a46 0x1b5c33b86e10dba)))) (q (q (q (w 0xf3c48b86ac811f 0x2b41e4415390c6 0x9bc12a85131266 0xc1c0a986cf0422) (w 0x1d243a1846110d2 0x215c2c141538e7a 0x200c1ad84d9042f 0x1cbc34b873b0e82)) (q (w 0x2d8434783d48577 0xaec29186af0ae2 0xabc491878b02f2 0x5c011808f02a6) (w 0xe94173408f83c2 0x12a443e81790d4e 0x143416888b70d5e 0x1c8429182af1246))) (q (q (w 0x1a0c38a871f0e32 0x23c3ab871b0daa 0x5e011801703c2 0x83414b80d906f5) (w 0x1434287838f042a 0x131a047c6970e5e 0x11520a9c1930376 0x139c282837303da)) (q (w 0x19ac21e857d09ae 0x1b8438882ad059e 0x7844d48b8483c3 0x18a406b866a83c3) (w 0x1c440f087650d1a 0x11c23e41e18dc2 0x42408584cb003a 0x14dc10a828b0512)))))) (q (q (q (q (q (w 0xaac2c9813d0c0e 0xcdc12241ed8552 0x8542858297108a 0x8f445e86070a6e) (w 0x1aac0f682d3011e 0x11843a486970e5e 0xb540f881ec811f 0x1d04230808f05a2)) (q (w 0x1cec370874903c2 0x5c011872f0d2e 0x18ac1e78278811f 0x7b61b28a4e83c3) (w 0x372122c47f0c21 0xb3c3488507037a 0x376251827704fa 0x14942c985b90af1))) (q (q (w 0x7bc0f885210a4e 0x1b5c06e82d51676 0x1b6c04784a30cee 0x104a15dc4bd0046) (w 0xb44169812703e6 0x1a452442e78da6 0x11fc348861909ba 0x9bc13b827d059e)) (q (w 0x19dc36b86d3024e 0x1f5459d42f385ce 0x21ac223802705e6 0xb9c15d86dd0e9a) (w 0x8c04780170db6 0x18bc06e86448577 0xb72179c27f0c82 0x1c1433283f9022a)))) (q (q (q (w 0x193c33080dc85bb 0x15ec309857c876f 0xbcc16e83b7087a 0x1dd45c242dd897a) (w 0x19743b2824485e7 0xab416e82f2876f 0xbce24f81f485bb 0x11641e4c4d7110d)) (q (w 0x151c21e81190afa 0x7ac0f7860f05e6 0x190432284a303e6 0xf5613e827f04ee) (w 0x91632e81f30489 0x11400e82150339 0xb8c09781c90362 0x6760fa8851163e))) (q (q (w 0x914067c115019d 0xb4416983d5033a 0x8c04784bd05ba 0x5620e4c2bb002e) (w 0x9c30885a900d2 0x21ac23f859b10d2 0x1974327866108c2 0x73413787bd0cce)) (q (w 0x734067827f04fa 0xaac15482ad04fe 0xf560138a0e85bb 0x21ac230859b0916) (w 0x1984251877503e2 0xfe63de86670c9e 0x1c14311811900b9 0x11541e4858080bb))))) (q (q (q (q (w 0x1e1440783cf0a42 0x10f43b2805d0946 0xaa415681ed07f2 0x17616e82d50556) (w 0xb7402e80cf076d 0xf54434405d855a 0x21ac0a981eb0b36 0x1904317864508c2)) (q (w 0x21ac39141538c8e 0x40ee8297029e 0x4bc0c68061042a 0x2c7c171819d0f9e) (w 0x9dc12280df03ea 0xb4c0ef82d104fa 0x9fc13e8153019e 0xb441698b0f04ee))) (q (q (w 0x5c15d81c900ba 0x78202ec023011e 0x52c06e844f0eca 0x1c4c34d87330e7a) (w 0x10740b640cf897a 0x7cc0ce864d0c56 0x33c16882d304fe 0x8c0478017097a)) (q (w 0x33e02e87130dc6 0x16a42c8885502b1 0x9bc13e859b0b16 0xaa4013869b0e66) (w 0x140206ec6e30556 0x14e20a9c34909b6 0x203c45e83ab0636 0xaa406e82d5089e)))) (q (q (q (w 0x21ac34d87330dc6 0x1cf43a1846110d2 0x9f40f78a4881bb 0xb4c58789a904ee) (w 0x9c0a980dd05a2 0x1d0c230886b10d2 0x1ccc34d8a0d019e 0x23c011805d0e7a)) (q (w 0x23e1d886e080bb 0x14e425283190915 0x23d41ad86a70a52 0x1d0426c84611006) (w 0x248c1688179011e 0x1a5c39d86e1055e 0x1f6c3ee408f8e5e 0xf1c183838f0f86))) (q (q (w 0x5ac09380c1122e 0x1d9c25183cf0ab2 0xa4a067c5230db6 0x11d41578ac70ade) (w 0x15a40ce816d0572 0xb4413b826f02f2 0x23c29182af0ae2 0x15c40e684d91246)) (q (w 0xabc29182d104fe 0x8c00b808f019e 0x82c141401780ba 0x13414681b30212) (w 0x8ec35584c514ea 0x4f405880ae80bb 0x13414681b30212 0x1aac2628a7500ba))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c2be405d8476 0x21c1068296811f 0x1bda057c109052a 0x1394374408f811e) (w 0x12f401186ef0dea 0x46431840b1802e 0xe041b384390c36 0x2c400b86f70dce)) (q (w 0x72c5c240cf86e6 0x231c2fc40dd8216 0x1f0c06e80df0cb2 0x1a442808373019e) (w 0x1bbc37a84a30da2 0x33e00b80b10046 0x33c26b8443011d 0x1962058c0170162))) (q (q (w 0x1b4406c80df0142 0xf4410d86ba8143 0x216c43080010242 0x1bac33d807310c6) (w 0x1bbc25181530da2 0x207c37880a10216 0x77c1f940cf8dee 0x37634889dd14ea)) (q (w 0x33c06e84d7011d 0x53c050810b00c2 0x2c440f86f1091a 0x1bd436886f70946) (w 0x23e01180170dde 0x15c4207828b0785 0x2c606c8523121e 0x1aec2478307122d)))) (q (q (q (w 0x18e409e8a9b02ea 0xf5c1ed85750b06 0x15b42ac8557079e 0x14bc20a8411056e) (w 0x1bac33d890f0ae2 0x2152067c5230da2 0xc9c00c80010b22 0x14e454d86bb0e1e)) (q (w 0xf441eb84e30a2a 0x1bac33d80cf1156 0x1d9c40784a30da2 0x23c29180230dde) (w 0x1172067c0170dea 0x8343c682830876 0x7643ee86390422 0x102427084e3071e))) (q (q (w 0x37c27f86590162 0x1b44375867b01b2 0x37637483cf0a46 0x374090cb5f0215) (w 0x1bbc3b3880f019e 0x5c37a808f0a46 0x136402e40cf8046 0x207c3788055101e)) (q (w 0x1b44375867b019e 0x148c2b480230dde 0x5e00b86f5011e 0x20ca02ec88f0cc5) (w 0x109c173857d0c26 0x1b8c36d805d0daa 0x23e00b80230dc2 0x19ac067c4330cc5))))) (q (q (q (q (w 0x37606f80d90e92 0x54e1bd83fd0cbd 0x1720acc4270341 0x67600b805d81b2) (w 0x37c0a980170731 0x364047819d01b2 0x44402780a682a7 0x13b405d809f0f26)) (q (w 0xb1c315839907ca 0x14d41c383cf0d5a 0x13e399873d0886 0x13c39084290cc5) (w 0x37c06e81530cda 0x36400b8023011e 0xf94062870e809f 0x29e05683e4811f))) (q (q (w 0x181403681f10655 0x18c2c7829081bb 0x188a031c1090eca 0x18c38c864508fe) (w 0x1c8c34586c70166 0x26ba031c10b0212 0x2b41cc896f062a 0xd0409c41118212)) (q (w 0x8c08841398742 0x1e120a9c04f002e 0xee407f419d879e 0xc140bd833f099a) (w 0x204c04b8469038a 0xe6404c83e50cb6 0x42405680170102 0x25e027802302a6)))) (q (q (q (w 0x204c23481c102fd 0x19341cc80990cb6 0x1b3c2a480b30cda 0x2b404b86e30e26) (w 0x5c01181530212 0x103c101404f809e 0x25e431885b079e 0x1c3c0ff801909f1)) (q (w 0x49c214839c8033 0xf9404780c10daa 0x15a406c86e10cc6 0x3fe0118017009e) (w 0x238c29688bd06ed 0x136425186510d22 0x1abc07f81210dba 0x1b8433b86d7009e))) (q (q (w 0x96a07fc0230db6 0x19ac2f8842d0686 0x23c44f8140824f 0x198c06080c5024e) (w 0xe6423783e509da 0x11d42b8408f81b2 0x10a420f40c188ee 0x8c06f808e818b)) (q (w 0x3fc15780170ad2 0x299c000408f809e 0xc1c3138315066e 0x204c1e688bb05fa) (w 0x42405683e512de 0x8c04783990b32 0x22c2e7408f802e 0x3d4045c255021a)))))) (q (q (q (q (q (w 0x1ae433b85690882 0x52c58740f5815a 0x20dc1d980f50852 0x8c1cc83e50cc6) (w 0x1b8400b804f0ad2 0x364047816b0d72 0x10c432b40f58212 0x1b5419f88650c4e)) (q (w 0x18dc1e783eb02fe 0x3d405680b30cb6 0x5c011809908d2 0x23c35c86d3009e) (w 0x2fc05d85f081eb 0x34406c81f707ca 0x15240c38aad08d2 0xabc16880130132))) (q (q (w 0x3d415782d10fbe 0x8c00b804f011e 0x642d686ba809f 0x12ea00cc6f703fe) (w 0x1ba400b839916be 0x10a426a408f809e 0x1b4437380df0cb2 0xe6440984528177)) (q (w 0x5c05d8120817f 0x62047c04f011e 0x38c0708659019e 0x1bac33d80d901be) (w 0xf3c29a40198da2 0x33e2b486eb0cb6 0x16b435d807b013d 0x1b406786f703fe)))) (q (q (q (w 0x64084810b015a 0x1bd436886eb0cf6 0x23c23480170dde 0x196200cc023009e) (w 0x36406f84090852 0x1b441cc80990222 0x23c23480190dd2 0x5e0118017009e)) (q (w 0x6626d834f0a01 0x186431b847f0dc5 0x6429c404f8da6 0x1ee58c85d08033) (w 0x23e2f680fb0841 0x249204fc1f105a9 0xbc418d832311c6 0x9ac04f40cf8b62))) (q (q (w 0x3460388ac4813f 0x23d2061c0c307e9 0x3d615788e31042 0x1a2207fc53f01b9) (w 0x44633b86d709ea 0x159a090c40f080d 0x11cc03d412787da 0x1cc1be81eb165e)) (q (w 0xa04079407b8002 0x1ea040c08101e7 0xf8c3aa407b89ea 0xbec27c41538726) (w 0x4340848071011a 0x1d3435383d306be 0x10427983d90dba 0xc5410f86790c6e))))) (q (q (q (q (w 0x112c33b86d7053a 0x41be844d079e 0x162020c01708be 0x236094805981d6) (w 0x1cdc45e84b10031 0x1914279895307b2 0x7c40f78001043e 0x1a1c42d83cf0752)) (q (w 0x1c8c345886301d2 0x2b401a40198a9a 0x25402c4035821a 0x7e4046803e80b3) (w 0x148428684610c4a 0x3c1a0857b071e 0x1ac4054891d09e6 0x1844478863079e))) (q (q (w 0x2ba41188a21006a 0x10400c815d053a 0x5c306831500f6 0xdf43408862801f) (w 0x160a01ac10d015a 0x254c1ec8923117a 0xfe34786470e86 0x1934112805307a5)) (q (w 0x118407a86a70d36 0x14fc1e7821f007e 0x13cc42d837d10c6 0x3c01a807100da) (w 0x5c03d80410032 0x3e03d80410b86 0x25bc1c788d30a25 0x3a00cc10d015a)))) (q (q (q (w 0x158409c400f819a 0x25c1e7840f08d2 0xd61cc886310b6 0x334007807b0186) (w 0xfe416855e801f 0x1061cc84bf0502 0x162038c00f0b45 0x68c4b7830302b2)) (q (w 0x16c51080ad055a 0x8c40fc81090912 0xa74574843514b2 0x187c030871b0c1a) (w 0x13cc3ab801900ce 0x1a1c00083150a12 0x1c436a86830e2a 0x281a02cc00f002e))) (q (q (w 0x15c40ef818d0a42 0x25c4157892315ce 0x6403080590e42 0xc54279871b0eae) (w 0x1c5434186870002 0x3c03887190daa 0x1bec0794019802e 0x16434a872080b3)) (q (w 0x16142b540598daa 0xabc279846912e2 0x1b5437d80410e42 0x10439082af1152) (w 0x6402c86fb0daa 0x422007c017001e 0xeb43a140198116 0x26cc39e40598e4e))))))) (q (q (q (q (q (q (w 0x1c608282d280b7 0x34406e85510215 0x13d4274800080f7 0x1bc15585ea8117) (w 0x1c2c09b89a901c6 0x3c045408d813e 0x158c1c788ea8117 0xd7c02940958eaa)) (q (w 0xc5c29c80538c2a 0x1dcc35383e7012a 0x41d484f30d92 0x7ec4d6868710b6) (w 0x153436186b90ce6 0x18542b988de8153 0x25418b853909fa 0x13cc36e874d0d4e))) (q (q (w 0xf3c42d80010752 0x19dc380845f01a2 0x2a42b4854d0dae 0x30e00b800f0116) (w 0x262424684a105d1 0x33609681330d16 0x1ec047c3a9011d 0x14fc431885b01ba)) (q (w 0x15a406ec0d10a92 0x3ae3f6850e81d3 0x2a406180cd01d1 0x22e00b808b001e) (w 0x22c35c86950d9d 0x1a6c06e40a9801e 0x24625e853f0122 0x1a1c06e80f500b1)))) (q (q (q (w 0x1a6a061c53f06fa 0x4bc099868f154e 0x3741e780c281bb 0x444048c09110c6) (w 0x2a600b808b0152 0xc5c14a80d90455 0x1b2414283df041a 0x7bc2e085e904ea)) (q (w 0x5e407a8655081e 0x248c1ba8411019e 0xdf415783c110e6 0x7ec36789ad05ca) (w 0x153436186b90ce6 0xea40dc86148187 0xc5c0a98540819f 0xf3c04f885b019e))) (q (q (w 0x19dc371870106ea 0x244061854d0dae 0x22c05480918186 0x11e2054c00f002e) (w 0x12542b284eb16a6 0xe6432d851f015a 0x2cc41a40c38132 0xfc41398637106e)) (q (w 0x4c1cc82ef0186 0x12ec06e80fe8187 0x119c040839901a2 0x3c00980990186) (w 0x11ea040c0170152 0xd944a38457061e 0x30e35a80ad03fa 0x3a60ba812d0595))))) (q (q (q (q (w 0x272a061c0c31395 0x30e06183eb06ca 0x3ce22b886708f5 0x195458f83ef1746) (w 0x75435f86b901eb 0x30e00880c30836 0xe642a785890811 0x30c27a800101ce)) (q (w 0x3fe08d84828187 0x2079c12301e5 0x60c00041059502 0x13d422283ca8223) (w 0x4e648f80008237 0x22640c182b50e35 0xf1c40982fd02fe 0x1f7455d838f0cbe))) (q (q (w 0x84438a86830df6 0x5641a583fc82a7 0x215458f80d90cbe 0x1c8427a800100e6) (w 0x1b5410880ad02a6 0x2684070810e82a7 0x14406881530212 0x1c7c36a86830422)) (q (w 0x14606184810022 0x218c42d83a90841 0xdc419e853f040e 0x154407185df0bda) (w 0x2c6442a80fb163e 0x43e2408b7d00e6 0x17820a9c0b7016a 0x218433b86d706fa)))) (q (q (q (w 0x299c0e288b882d7 0x1c020bac307061e 0x1b8c0ba83cb079e 0x1cc42a80d902d6) (w 0x2d406184f50002 0x1b8405687b1016e 0x6fa028c05102a6 0x54e1e383cb0726)) (q (w 0x26ba028c0511395 0x1441f280d909ea 0x1e92028c9cb015a 0x18fc10883f100f2) (w 0x34408740798daa 0xf2c2a98000821f 0x18dc30c83f11712 0x2cc03c815d021e))) (q (q (w 0x14406180ad016a 0x384074825880f3 0x272a074c211149e 0x282c31f407980f2) (w 0x196c1e683f1060e 0x30c05680b30732 0x14427a800100e6 0x4039810d00f2)) (q (w 0xdf408d405189ea 0x30c36081fb015a 0x4c4e580510022 0x54a028c01100a2) (w 0x2a9c367407982fe 0x30e3b986c914ae 0x55c39181550e79 0x8443858acd025a)))))) (q (q (q (q (q (w 0x1952061c1950186 0x29d458f84d71436 0x65400886c700e6 0x216c039808e821f) (w 0x4b44ca85ad10c6 0x1c2c56680df01c6 0x15a40ca810f0422 0x44028800d0186)) (q (w 0x15741cf822c811f 0x298420540c38a32 0x262087c4331436 0x442348001011e) (w 0xe3c090408f80a2 0xa3419b85131006 0x1dcc5738847051e 0x3404c80d90d8e))) (q (q (w 0x44367805108d2 0x2e8c48f82f68237 0x42c008808f0306 0x46e00886cf0236) (w 0x14844f38511041d 0x43c2bd838f051e 0x37c32a843307fa 0x1122087c01101b2)) (q (w 0x15f405c840f044a 0x135c1a68087008e 0x1b0c53a82990996 0x42c00e80110ce6) (w 0x129c29840478212 0x143c21f80890482 0x48605682950a26 0xa2414b84a70ba5)))) (q (q (q (w 0x64c0908087041a 0x1dcc0fd80470332 0x19cc36180510d8e 0x42c00e80ad0022) (w 0x46c08780990212 0x23c0c1800d08d2 0x1e42023c01100a2 0x1cec5c483f1007a)) (q (w 0x191426c81130162 0xf6028873d0f92 0x144c28783a70721 0x179c01e84610163) (w 0x2b405b80b30aa2 0xf606e821101c2 0xd5c26e819314e9 0x11f407484610a1e))) (q (q (w 0x4345278259003e 0x38c0e380dd007a 0x4404c821101c2 0x11c047800d08d2) (w 0x160c42d401f80a2 0x1cec5328790807b 0x148c25782f481d3 0x44c2c589e301d2)) (q (w 0x1cf44e886450566 0x178c05884610e46 0x4bc0cc853b0006 0x1fe410889db0366) (w 0xf2087c0110132 0x2cc087403d89f2 0x42405680b5016e 0x23c0068469003e))))) (q (q (q (q (w 0x60200fc051008e 0x1f24219891f0ed2 0xe3c5a7410f80a2 0x26410884610a26) (w 0x11a408780d90022 0x28d4074410f80a2 0x26240b9850281d3 0xac42c58271095e)) (q (w 0x191407488490cca 0x2c423884610982 0x66429d80030bc6 0x8444ed81b3025e) (w 0x3a600880990ff2 0x66400185e30161 0x8444ed8461025e 0xe08480b7016a))) (q (q (w 0x2d405b80b301d1 0x7c0878109015a 0x340288469008e 0x13cc00fc08f0306) (w 0x177c19e89b0808f 0x2dc58c80fb0aa2 0x268425e80e3020e 0x21540238001003e)) (q (w 0x269200fc0470002 0x29c4d0408f8f32 0x23a053c85501b2 0x57c30f84b5020e) (w 0x410881490e32 0x7c42a80510022 0x405380470002 0x24c42d401f808e)))) (q (q (q (w 0x215400080d900e6 0x7c02386c10002 0xe8c575401f8022 0x4f411e85110722) (w 0x26944c4818f02f2 0x11c423181570fc6 0x11f42fa85e70162 0x2dc0838b190aa2)) (q (w 0x2bf407080e30422 0x16ea023c001097a 0x216c072836f0636 0x1b5436b837d0e02) (w 0x2d405b84f9020e 0x1b743a680290d72 0x84c0db408f8cee 0xcdc28984cb098a))) (q (q (w 0x103c204840b071e 0x1d3436a86b910b6 0x1b74008810d0042 0x23c028801f0db6) (w 0x4436e874d0052 0x3640e3801f00a2 0x17600f86d500ba 0x23e4278b890c31)) (q (w 0x17408480b30c6e 0x17600f80110d72 0x1bc10982090321 0x18da049c10d04b2) (w 0x1f404980b30f22 0x21ac25084a70dc2 0x55c36e86d70d6e 0x14436d80110d72)))))))) (q (q (q (q (q (q (w 0x144234809881c3 0x17400080e10022 0x8d410c405d803e 0x55c037825904ae) (w 0x11f43dc40e18086 0x1f8c4d280490362 0x12605a80b7020e 0x12f436d867710aa)) (q (w 0x4435c805100ba 0x13e42c340e3803e 0x26c407d83a90096 0x1b5c083870110b6) (w 0x12f436a86db0cee 0x2d405b805100ba 0x23c008801f0d72 0x4435c80b30c6e))) (q (q (w 0x7e0718001003e 0x1b4085804b1361 0x17400f87c48097 0x424070810c803f) (w 0x1ae43db836480bb 0x1862036c01f0022 0x268442f80011506 0x352036c01f00da)) (q (w 0x116c1ae838d0662 0xd940fe84ad07d6 0x3d2047c0ad003e 0x39c04781d50836) (w 0x1b6036801f0022 0x2fe05680e7017d 0x1f14028801f00da 0x42406c80fe80db)))) (q (q (q (w 0x4400f82b9011e 0x2c7c5418ba281c3 0x2a0c5a140e38caa 0x7c084810d00ce) (w 0x384028806d09ee 0x23c07186b880cf 0x4400f80e100ce 0x146028806d09ee)) (q (w 0x19e084885f1685 0x101a036c3eb06c9 0x36406f865d0852 0xf12047c2eb05da) (w 0x23c08480ad00da 0x7c02886bf0da6 0x292c265401f8022 0x114a028c513071e))) (q (q (w 0x6a4000408f8be6 0x38e0b3800081c3 0x2074c1a70001 0x71c0b740f583ae) (w 0x3fe304800081f7 0x2083c9450001 0x994000410f82c2 0x46e0e3814c8227)) (q (w 0xaa090c1db0001 0x71c497402b838e 0x4d609a8000827b 0x20a4ca9d0001) (w 0x884000414d854e 0x57e4c0800082ab 0x11a017c1c7005d 0x18340004047838e))))) (q (q (q (q (w 0x58600f80168003 0x159c2b183af1059 0x1dac02284b882cf 0x5ae33b86db134a) (w 0x84443183cf02cd 0x5be00f86d10dd2 0x5d623b84710a1d 0x5ac2fe80cd0b39)) (q (w 0x11d40de83510e9e 0xba425085070a06 0x8ec0f585690496 0x5bc4d4809f0eea) (w 0x3341778040819b 0x5845c284bd0496 0x18641898a08819b 0x5ee1c088b282df))) (q (q (w 0x13a0b7c3e902de 0x1b5c368815100d2 0x59a0a8c01f0cee 0x8440b0816787d2) (w 0x2e14066856902a2 0x27c133816a82a3 0x1b440a281eb1352 0x16920b5c01f0dae)) (q (w 0x12fc177849b04d2 0x58412580cd02a2 0x123c4108510819b 0xf2c1e38307071e) (w 0x1b520a8c259015a 0x5fe00f86d10152 0x12c20885ad0b0d 0x1ba437b837510b6)))) (q (q (q (w 0x7c33d81818dde 0x8440ba80cd097a 0x2a4390418382fe 0x7c0ba8183075a) (w 0x5fc10880cd097a 0x1aa402388548307 0x60c0b580cd003e 0xfc40a84047897a)) (q (w 0x1cf4326815182ae 0x60e1088ac7116a 0xfa406b817b0c35 0x46424e417b8dce) (w 0x2aec0bd8658830f 0x1bdc3688211008e 0x63e0b0801f019a 0xc7c22b832d0779))) (q (q (w 0x47c30c419387d2 0x29bc169863703e6 0x66600f88270296 0x58402380cd0326) (w 0x9e43154193831e 0x1814336806d03e6 0xeb434d85490922 0x64c10880e702ea)) (q (w 0x63c02380cd097a 0x1b413c8658831f 0x26840ab8abb0a8a 0x1b9c37786f700e6) (w 0x11c0668183003e 0x5840c7816b0422 0x25c36a4047897a 0x5ae023824b05de)))))) (q (q (q (q (q (w 0x7c33d86eb0301 0x1c820c0c0cd097a 0x3042484097812e 0xa4c1268131055e) (w 0x1e2c491817904ce 0x25c098c2af0182 0x92c17780cd097a 0x29c0b58181008e)) (q (w 0x6640474097808e 0x11c12582ef019a 0x23e04b801f0da2 0x124205dc01f0175) (w 0x2ec098869b0e66 0x33425e80bf0212 0x23e0478097008e 0x2684056806d0cb5))) (q (q (w 0x11c04b808f00db 0x19341368378808f 0x11e2788046811f 0xaa40b9812d0689) (w 0xb4416a89890556 0x140a04bc21102ea 0xc6c49240bb83d6 0x16b205fc5df0a72)) (q (w 0x28400140cd8096 0x7c37786f1103e 0x1d5c0754003808e 0xc054854902b2) (w 0x11c0bf8211003e 0x33410b885a8007 0x1ba437b86f109b2 0x2a52096c67b0dde)))) (q (q (q (w 0x1ec2898339074a 0x1c843ab87f30106 0x2442a4868312e2 0x11c10881750496) (w 0x5d4001812d02c2 0x7c023817f0422 0x5d4001812d00b2 0x11c00f817f0422)) (q (w 0x1d0427287368007 0x28c39d407b8e36 0xfa4358816e8107 0xc369801f002e) (w 0x4b615e8a2e8123 0xb4c13381ef07fd 0x211c026812d08d6 0x27c04886e315ce))) (q (q (w 0x1b6c3a686dd0da2 0x136023801f0dae 0x199c16f841d06c9 0x2462a486050922) (w 0x1f2413681150c89 0x244230809700c6 0x8440ba84430496 0x11c00f881f0266)) (q (w 0x121c1dd842701d6 0x18e02682110006 0x246047818b0399 0x14e41bb84a511c5) (w 0xf9c29483390b5a 0x1bc440f86df108e 0x92c33d86ef0dee 0x20a04bc21102ea))))) (q (q (w 0x844125846102ce 0x2441fd803e8107 0x143c2908513071e 0x84404b80590106) (w 0xc023801f02c2 0x180a001c063009a 0x840c8859f0426 0x99c1b18ad30366)) (q (w 0x55c25184a71352 0x1adc36e86d1028a 0x19dc36b86db0e9a 0xc023824b003e) (w 0x43 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,837770147347193902),(1,1035930176594567214),(3,76473745609629226134683762),(4,123709890961602),(6,128657894416490),(7,1008911882131005505),(8,1581239),(9,12214747190),(10,107212048482320),(11,16644571322),(12,2140074544368292429846),(13,127005874454574),(15,1581242),(16,8486340011614523572279),(17,136354945564858),(20,58830448975883),(21,126455045496879),(22,106113140924462),(23,58033752521764364620152846),(24,1121499123834781831),(25,14497235079),(26,1035934576721936481),(28,62871559003791606865297543),(29,100615448510528),(30,309515236545828062619878113286),(32,1139547610359021682),(35,15772106807),(36,262474420308425731350481559575),(37,794635),(39,8301872570873602572304),(40,5682115147490138669098),(41,67959215421271171758615807647212126218),(42,76171477274730071583096892),(43,15906463915),(45,76170812597398444479758378),(46,4206321551456925507606),(50,139101778436253),(51,102265051545622),(52,450395700019347473),(54,123702708985903),(56,36271538161123060672233506),(58,79724190687278),(59,94018043199622),(60,1040443677128990870),(61,9150639029331612893290),(62,4243233078741328805926),(63,435806883542358030672054009992),(64,8523404673935943147585),(69,76472823096763707934122049),(70,284758551490953735714195759138),(71,9297843628467057811511),(73,2332742053813524014039424399884310),(74,9187514495382330433634),(76,124257297678450),(77,1053963272775196819),(78,864776894657552406),(79,4362526761),(80,626455695180450689506892840987),(81,69519949787682791498457147),(82,10183021592041931055122),(83,933935),(84,8265006138412633956417),(87,284758551490931217715052167194),(88,1522279902546903058),(92,16321753051493542756696070),(93,59380607754287),(94,977381185167450166),(95,123314344760844698887258188),(96,8389435452),(97,76473745587089785239273586),(98,4563930911777099657341656533057558),(101,1139539913442271426),(102,1842025577868353570),(103,1393959927061603568135196145977351724960383010),(104,450567),(105,102815948431406),(107,123708078530705),(110,16913350691),(112,129205167022126),(113,100616522227758),(114,17530678889124769464139782),(115,15101092026),(116,102815813951534),(117,1139531659722113074),(121,1013428676434862225),(122,11879669806),(125,1035920284480225327),(127,1859630),(129,139102986526891),(130,106113610686510),(131,102814673100846),(135,765704855117422638),(136,1053965471059804206),(137,100617260425262),(141,99517681762351),(144,7158178974345274114094),(146,7084373971557432877200),(147,16712007881),(149,80273610948643),(154,7158178974345005711406),(155,450395700019347470),(156,106113409359918),(157,623996740358795194363834056818),(158,8633846428353745231919),(159,1139534413333717165),(160,10201333784),(161,124257028956274),(164,102816283713582),(165,1135012671697158205),(166,581890458266155952502844833838),(168,75261277492667806936088623),(169,1040450274870182038),(170,9335065914029139451950),(173,309521281802273096545872601122),(174,794641),(175,7158178967747667476526),(176,2031802),(177,9187320822454533054599),(180,74961887327292797087547488),(182,1135043456009134108),(184,7718191139),(186,7718346802),(187,4543670779653619960079657613139983),(189,1121520015159566400),(190,1137474128873044994436125022074286727720419362),(191,123157785501754),(193,623997043918122892816913195055),(194,128108541313191),(195,1121520015293784209),(196,15100739608),(197,562985691509088281),(200,264949393471234821048244518918),(204,76170628508312853044215863),(205,10994520702001000833034),(206,119305132630072),(207,10994736881380184383498),(210,1121520017039098057),(214,136904366006386),(215,139104932503705),(230,123707944271896),(244,309521281802273096545872609314),(250,35738087669789),(253,119309226369078),(256,1121523865665241282),(259,37782879916581337575055394),(261,247604632505755320172889169930),(263,15168061554),(270,616559428421391601848783036519),(273,1121520564580032626),(275,102816619585650),(276,124257096065138),(279,819754100241612915),(283,1116978477884399644),(284,112434676557185976996888658),(287,1121499123834839191),(289,8633941019883402027051),(292,123709152518301),(295,292764215570391063),(317,76169411023201242723475520),(334,15436538003),(348,123707273224246),(354,792727004046802990),(356,8117089873214856159274),(358,1121499123834855559),(363,623992510224960954011648270395),(368,7158178958401013170222),(377,2150183025642155659744282621050909),(380,9187451394952520015931),(383,9335110970918752026818),(384,98968060395688),(389,1139526167869014170),(390,1237018),(393,1013426478418247825),(398,136901748514982),(399,136904298856608),(400,297138254189013385769539436578),(402,126458334429393),(404,842273747646120104),(406,16711819465),(409,70730646814484620961644594),(410,8744810645413869043827),(416,128657626120331),(419,121510129402006),(425,6510190640),(432,134702188298408),(433,35737282330638),(434,123705259122711),(437,69520318695538267999698986),(442,8389402701),(443,224307083640913),(445,139103322128538),(447,2028481148842970336122312218394653),(458,1053945129088679983),(459,14295916658),(460,1728626),(464,124258908258418),(474,1135041808352469107),(477,16980385987),(479,1040434330542112918),(480,8389402653),(489,15052993577442018426905),(494,136904634540227),(496,139104932610229),(507,76170960576705790703304764),(510,139102315061402),(511,247605539200129040543652315146),(513,9150620994032718315568),(533,98967590625448),(552,827440),(559,102258943934511),(564,15705358563),(573,123709890822338),(578,9150422765828649181232),(588,7158178972145177116786),(598,123708078497937),(609,1013425928662433937),(615,130298637983791),(616,9335043393282626437235),(623,134704335839346),(628,12214345775),(631,123709554950301),(636,1841990940500246534),(651,9298276030116244635762),(653,136904298831986),(654,124259646742642),(661,123151745294383),(665,13724918087124272185396),(668,1837523629186318408),(669,1751918947952836614),(670,15168086130),(672,76171514150217021142925427),(673,2535598340524258100406781188079688),(676,35738087776285),(677,1135043461982617780),(682,17531121683048928624328710),(685,15089648340169805389834),(688,14496620658),(693,16376414322),(699,13490135175),(703,16616587303057544092882480982233595910),(705,15053106169082507141192),(708,1269807),(709,14315123789751604543522),(710,139104932954226),(711,1751930493898776586),(713,15089887040847405711394),(715,66524816007215),(720,1139547061005746291),(723,3186987),(725,35737282363427),(727,68725986951197),(729,76169041795563252294844470),(731,3350827),(733,15052993577442286829597),(734,1117019163706794030),(738,9335169522659562455155),(739,80273610948709),(741,139104932823221),(742,10067058759),(747,139104932921458),(749,1035908187906162790),(750,842273197957398643),(763,563008782662639663),(765,1842002486446235662),(787,14765604978),(790,2535548817784198423395765091368994),(797,1103481976277581939),(798,136899466420338),(804,76171477274730076348792938),(805,842273197487636595),(817,14765211762),(820,1103484175300837491),(823,950359589014364275),(824,7084198311377467080751),(826,819735405792378934),(830,864771402066083904),(834,1008886590141939808),(835,54979943850018),(838,35738087784477),(841,9298276030116109803634),(848,68726658236513),(851,58830449516621),(852,9298167925031744307247),(853,56631425966121),(857,128653196345458),(882,14765482131),(889,579425458704555252495883436079),(901,4243233054552609906714),(934,8634112156672665083962),(939,8634112177563386011744),(943,1117019166458323040),(945,7248289809),(947,66528238952536),(953,8634112154473641828406),(954,4362534959),(956,127008089776263),(961,14027399318),(963,3691192334),(966,725165861937872960),(970,16980476129),(974,1802435),(983,563008783467946013),(990,8486340029205837258813),(996,1035930179346415643),(1000,15705006227),(1004,9150639008432972570679),(1006,563016481592983602),(1008,76169189306452799985762333),(1010,463924642386993199),(1012,66524816007216),(1015,13557522579),(1018,139102986346675),(1023,9298194926832661831741),(1025,68726658138172),(1028,68726658039856),(1031,66528238952504),(1039,8634112159971199967296),(1046,128108541444306),(1051,14094540954),(1059,68726658187338),(1063,213009),(1066,385050),(1067,59380540907593),(1068,7248551984),(1069,794716),(1071,180241),(1072,8120967241),(1073,794712),(1074,68725987016733),(1076,66527366496326),(1077,544998784011919398),(1083,16712106209),(1084,136904298954960),(1087,15906521293),(1088,130307229155533),(1089,1121530462131069129),(1092,13623754822),(1096,9335169523761758757043),(1107,129206710657163),(1110,14831853648),(1114,35737819275289),(1121,123617277192009961460531234),(1122,1008889885857603610),(1127,544999332492271641),(1128,136904701452438),(1135,3691200537),(1136,68727262240860),(1137,68726658236496),(1142,563016481593188444),(1149,16712106073),(1156,16980476001),(1158,12550815901),(1159,563016481593196636),(1161,127008090022023),(1180,139104932954293),(1182,15033565265),(1183,6980116528),(1195,12550750365),(1198,12550750355),(1199,3154460689),(1208,1135035763991093344),(1213,105562780327978),(1220,517946396499173414),(1221,29922832695026112912244742),(1225,563016481593163832),(1227,4362461226),(1229,1139513522142937256),(1232,385046),(1234,463901001410535438),(1236,4362567727),(1249,128656954572938),(1250,139104597393580),(1254,12952395818),(1262,486447590205251631),(1264,517972787932479526),(1279,128657626120396),(1280,517972787999858726),(1291,1117021365884239977),(1304,128656887865482),(1305,9150404784419448447030),(1311,120959836577949),(1320,9298212923639857995875),(1321,7969754632302258978961),(1326,1035926881885814886),(1327,3948067134974747607087),(1330,128108541051030),(1337,873792346222944394),(1338,517973337956999210),(1353,68726657769489),(1379,68723839295535),(1384,481918149437308975),(1385,35737282363430),(1386,168799994745461830155495944966730982686754),(1388,16979828845),(1395,563013182521401386),(1396,139104932905141),(1403,12282282007),(1409,136903694819497),(1410,297137347494716231541116469282),(1415,66524816048183),(1417,5369282607),(1420,3154403342),(1424,12281454639),(1429,864776894657552398),(1433,4243233079294842822703),(1434,97313691721775),(1436,106114348081166),(1439,139104597393589),(1440,15705358383),(1443,9150638968851158327395),(1445,1135043456009175137),(1450,138548129792015),(1456,563016481593188412),(1463,139103925796981),(1465,1134992876326314006),(1469,12953395246),(1470,1892398),(1471,7158178974346951868550),(1472,126453501706266),(1474,1925166),(1481,139104932937909),(1485,8486367031561879601216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575812 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1bcc52f84fb13b9 0x92c37786f1103e 0x1cdc0a88646807f 0x11c00180210422) (w 0xfc2cb88b50e82 0x7c02380030042 0x297c1678988809b 0x1661088ad102ae)) (q (w 0x7ac3ba8ad90641 0xaac02c80a30f7a 0x65456885ab0552 0x84108803f009a) (w 0xc023824b003e 0xfc36840218ad2 0xfe0018047003e 0x1f94423836906c5))) (q (q (w 0x1d3436e86e302ae 0xfc00180470db6 0x60c324404d8042 0xc023824b003e) (w 0x18e0268021007e 0x8440ca805900b5 0xfc010804d00c6 0x865be80038006)) (q (w 0x103c21b814b1005 0xc7c22b86190626 0x1b4c1f481990ec6 0x1b7437184d90da2) (w 0xfe00f8017008e 0x10cc2bd85210591 0x1c2c06f86f70cb2 0x1bac3788207032a)))) (q (q (q (w 0x8400f86d10cf6 0x7c011404d808e 0x7c045852a8047 0x2c1202cc021009a) (w 0x2ec13382c1070a 0x13643ba89a90bee 0x120433b86dd0dc6 0xc011854d009a)) (q (w 0x8402c86a9008e 0x2343a1405b803e 0x8440ba80dd158e 0x8402c805b00c7) (w 0x13a02cc04d008e 0x19dc36b8069116a 0x13e02c804d0042 0x2b5202cc12f0b55))) (q (q (w 0x26a413382ab011a 0x15a42a6809f0eea 0x15a4027821102ea 0x16400180230902) (w 0x82001c021009a 0xc031804d08be 0xe0238021009a 0x1364010c2c10641)) (q (w 0x92c5c980c28047 0x11a2026c003008e 0x11c0b0804d16fa 0x11a41f48006809f) (w 0xeac2994007809a 0x238a02dc8e10892 0x18b41c2844d0646 0xaf4461860700b6))))) (q (q (q (q (w 0x1b540b0854d03d2 0x7c36886d70cee 0xc125809880b7 0x16a031c04708d2) (w 0x27c36e8003007e 0x1b8c00f86d1008e 0x7ac242403f809e 0x16e00f86d1007e)) (q (w 0xc02d84cf0b19 0x1b5401f801f0da2 0x1bc05a857e80b7 0x55c02e826704d6) (w 0x1b6c3ba89a9026e 0x1b440f586d70cee 0x99c010405d803e 0x165c0f587751352))) (q (q (w 0x18b42a184488043 0x26a41c2838304d6 0x165c0f588090eea 0x1b5402d86e309b2) (w 0x1b7436b86770006 0xfc00f86d1008e 0x165c00386e080b7 0x1b4402386d30006)) (q (w 0x1e02d803f003e 0x136402e84810041 0xc01f80070dc6 0x1b4402386dd0cee) (w 0x7c0404007803e 0xc24985d68043 0x11c0b0804d08d2 0x10441918538807f)))) (q (q (q (w 0x216c3508375019a 0x1bac33d800710c6 0xfc37486f70de2 0x18a026c01f008e) (w 0xc16b804d0042 0x1534023803f000e 0x9ea010c04d02c2 0x7c02386f10006)) (q (w 0xfc3c684ee807f 0x584027844307f6 0xd94062404d8042 0x1bc433d8007007e) (w 0x11c01080030dee 0x18c240804d003e 0x454277403f809e 0x193c0ad404d87f6))) (q (q (w 0x13433686670cc2 0x8400380030a92 0x13c0b0854d007e 0x18bc0ad404d808e) (w 0xabc0c580c10c8e 0x5842a6804d011e 0xc003803f009e 0xc0364007808e)) (q (w 0x2ba001c021000e 0x8d417940078d56 0xa5416881b103e2 0x37c15681f505a6) (w 0xfe00f82428043 0x26a43ba82a902f9 0x8a023c19503d6 0x2a436040238476)))))) (q (q (q (q (q (w 0x136001801f0d76 0x1732027c0030025 0x26844318b13015a 0x176374837d00b7) (w 0x18e0078b85003e 0x13a034c04d003e 0x18e00f806900c6 0x158c130821d0cd1)) (q (w 0x5c0508109015a 0x7c00d86ef079e 0x215c029858280d3 0x12c03486f709b2) (w 0x113422586a70752 0x19ec00d86ef103e 0x15341be86f10dd6 0x49a00bc01f002e))) (q (q (w 0x16c00b40538966 0x13400f86e906fa 0x134007806302fe 0x8a401a4017803e) (w 0x3c23486e90dce 0x5c027801f00c6 0x13c00f800f0036 0x3c02e401b802e)) (q (w 0x6c00b804f003e 0xab42308006801f 0x195401080df0d1a 0x19cc36182b90d8e) (w 0xc00f86bb0d72 0xfa45328566800f 0x1b440bd809c802f 0x109c3f0401b803e)))) (q (q (q (w 0x195c1c58879081e 0x1b743a680d7012a 0xf7442f8b850c32 0x5c056801b07d2) (w 0x3c0b080070002 0x1c9c0108666809b 0x109c17c8b728043 0x2541c58879081e)) (q (w 0xfa406b802108c2 0x217c312402187ba 0xfa40d28094809f 0x16c214806680b7) (w 0x134010804f08c2 0x400b80ad0036 0x5840078007170a 0x1f2406b86228037))) (q (q (w 0x3c1ee810910be 0x400b80ad0036 0x60078161000e 0xe6428d882d0401) (w 0x4073816107d2 0x1cc5954001801e 0x1a1a003c01f0da2 0x6e02c81eb08a2)) (q (w 0x3c00f817b000d 0x40b0801b0002 0xe6419288788003 0x2df4000402187d2) (w 0x25ec278803e809b 0x40078007030e 0x6c0268161003e 0xe2443c4007809a))))) (q (q (q (q (w 0x3e468815308f6 0x31c43c83890135 0x3e256800f08f6 0x2df427880470e11) (w 0x19fc37f86e70da6 0x7c0008481000e 0xe14380018006 0x2712003c0f505b1)) (q (w 0xa7c4ae801b8c76 0x7e00080070c96 0x243421987f50b89 0x17ec2dd403f8002) (w 0x2184023c85b06d2 0x207c1b586591736 0x1aec33d86eb0dd2 0x135c484404d8dea))) (q (q (w 0xdfc42d404f94ea 0x19943f48b0f10c2 0x13c363873b0e46 0x16e4e1838f02e2) (w 0x82a027c18d009d 0x27c084804b03de 0x1cec34587230fd2 0x1714119804f0d8e)) (q (w 0x63401f805b01b2 0x16e5b78168809f 0x63401f804d009e 0x224201fc56900f6) (w 0x243421983fd00ae 0x13e00080ed00ca 0x34c5c2801f007d 0x66a01fc00101d2)))) (q (q (q (w 0x14042dd81bb0b6e 0x2184251885b0806 0xdf402686590096 0x1bd437586e90dde) (w 0x134414f404d8006 0xa8c077885b081e 0x4325805b0002 0x7e5c2801f007e)) (q (w 0x13242078337147d 0x1cec39e84d9121e 0x2434102805108c2 0x1d2201fc00101da) (w 0x264a02bc73b15ce 0x1d043a18a170fb2 0x1a6c023405b8d92 0x132c43484750d9e))) (q (q (w 0x21842308a7515ce 0x18e1e0873c808f 0x5b402b8065808e 0x6340068111007e) (w 0x641288050807f 0x1cf4137846110d6 0x6600186cf0dee 0x1bbc391809f0c59)) (q (w 0x2b9c4768b610d8e 0xe3c0b888610032 0x1940b680ed1386 0x66000805b00ae) (w 0x19e38c897114e9 0x3a401f805b0032 0x200cc001031a 0xa42aa403f92ae))))))) (q (q (q (q (q (q (w 0x184085810d010a 0x9c0ef81b1058a 0x21ac434893f029e 0x18c00184610946) (w 0xfc0b68b4b00ca 0x7c00c800d0222 0x2c3c3674063970a 0xffa032cb6107ee)) (q (w 0x1c84023809f0096 0xafc16187ff0d9e 0x8cc0b6804d02ea 0xa7c2ee80ed040a) (w 0x16c00c80650546 0x5b2023c0010006 0x1c7c3a480ed0782 0x400c80470546))) (q (q (w 0x665c2801f00c6 0x41f08b7b1335 0xd8447d844c803f 0x243409c8b7b127a) (w 0x11e00080d30222 0xb6c5aa811d0c99 0x102c06c810b11be 0x118420784cb066e)) (q (w 0x634367873d10b6 0x2b9c1e08664809b 0x11c0c6804d00c7 0x44400680d3003e) (w 0x11e0008019170a 0x7e000864b003d 0x42411c858f0c01 0x102c20280d9071e)))) (q (q (q (w 0x103c1d484cb066e 0x218c42d804b08c2 0x136367869b0e7a 0xa8c000406380c6) (w 0x2d54016864c80cb 0xf2016c6cf0166 0x7432a8661016a 0x16bc332403d8782)) (q (w 0x136401e8857070a 0xb4031812f008a 0x19406c810b0212 0x444023803f003e) (w 0x642a68b85001a 0x7e230873c801b 0x2016c0670e35 0x384000403d8356))) (q (q (w 0x19e24c8000808f 0x2034c0f10001 0x3b4000406d81de 0x1ee14d800080df) (w 0x2040c29f0001 0xa840004083854a 0x236001819e8117 0x2047c2270001)) (q (w 0x3a4000409181a6 0x2664ae8000812f 0x204dc2230001 0xc2aa409d820e) (w 0x28e19480008143 0x2054c8a70001 0xc07240af877e 0x30609080008177))))) (q (q (q (q (w 0x2061ca3f0001 0x177400040c5826a 0x3361ca8000818f 0x2069c7d10001) (w 0x1b9400040d7866a 0x37e0a4800081bb 0x2070c90d0001 0x8fc00040e5863a)) (q (w 0x3a6325800081cf 0x2076c13f0001 0x55400040ef829a 0x41e0af800081e3) (w 0x208ac2e10001 0xb3400041218492 0x4b65bf8000824f 0x2098c1630001))) (q (q (w 0x1fbc00040318062 0xe00180488003 0x1fc0948a7314a5 0x38407a80370156) (w 0x2442e584d10856 0x1dc019839300ea 0x222201bc09701ba 0x199c06780c30612)) (q (w 0xdc3a185af06ea 0xf3c207815d0c4a 0x27c431885b06fa 0x1c6c34787370e4e) (w 0x15345c286f10d92 0xd1a024c00d0032 0x15f4056842f0802 0x8bc04580d90212)))) (q (q (q (w 0x135c19b89390002 0x118403aca750996 0xdc3114077831a 0xf3c207807103e6) (w 0x1a2c431885b06fa 0x342a680770dde 0x1d2006c0190092 0x2e1400687190eae)) (q (w 0x36024818d0032 0x216c19b840f0185 0x18c02684d90992 0x124006802d006f) (w 0x63400c854d170a 0x2d427c80be801b 0x12c08483a9082e 0x218c42d837d01a2))) (q (q (w 0x1c9c333806501b2 0xfc364871b0d1e 0x278412880ea805b 0x132c42d8369081e) (w 0x364084810b08c2 0x6bc52e404980ca 0x176c5c08645021e 0x1a407480b30092)) (q (w 0x19406c810900da 0xf2c18880948093 0x12405e87730cea 0x2b40368069007e) (w 0x12603280d90212 0x13626e81b110b1 0x21c04487730a25 0x1340504063816a)))))) (q (q (q (q (q (w 0xb4024804d808a 0x424031810b003a 0x252016c06501b2 0x1a1446283f10aee) (w 0xb4024c6c10eae 0x194036806901b2 0x1d0c1e08666805b 0x1c4026803680e3)) (q (w 0x1bc016854d0092 0x42c00e806d00d2 0x19406c810900c6 0x365c28019001a) (w 0x25c107807b0d65 0x665c28469001a 0x50c29e86930275 0x4440b4402d8732))) (q (q (w 0x15ac0208521006a 0x345c284690286 0x152c28e8340806b 0x14f42b58399005a) (w 0xf3c43188c4805b 0x1a403385610c7a 0x83c016806501b2 0x345c284690026)) (q (w 0x972006c0350032 0x9fc0ce4013861a 0xa405680b90796 0x5dc085810d010a) (w 0x21a40a78027060e 0x1d7c374875710d6 0x1c7c38c86830e36 0x66008824b0b7a)))) (q (q (q (w 0x11a400c808f041d 0x30200ccb85001a 0x244098810700da 0xa60068019004f) (w 0x1a406240358102 0xd4073802900ca 0x1cea006c00d0032 0x294439e4019968e)) (q (w 0x1b3a014c0190a46 0x20201ac6c715ce 0x270a00dc0990036 0xde02381070736) (w 0x10621381030815 0x81402887dd003d 0x1c02d80570116 0x11c4e1838f0082))) (q (q (w 0x3404e8065031a 0x108c1cb8408800f 0x11a405480ee803f 0xdec00480330a2e) (w 0x3400f83990cc6 0x102c51884548013 0x1e0038008803f 0x1b22019c22f0115)) (q (w 0x233c00c4035806a 0x7ec1f5850d0312 0x21fc440838f079e 0x27142be852101ae) (w 0x2b9c3114019884e 0x12b4024cb550c4a 0x42c084884f06ca 0x6600c804d806a))))) (q (q (q (q (w 0x2440c680d9001a 0x202023c047000e 0x1b4006842709a2 0x1b2202bc007008e) (w 0x29202dc6cd0b66 0x16c07e80f911be 0x2842ca81b3036a 0x6409780450a76)) (q (w 0x7406381470466 0x34085810900c6 0x5b40238b8501b2 0x1e003806f00ae) (w 0x41200cc0f10035 0xd644ff401b8246 0xb4213857d0c4e 0x1c5c284690732))) (q (q (w 0xfa42b04007801a 0x11ec2bb8036803b 0x19404e83fb003e 0xe2016c00d170a) (w 0x124189803701ea 0xd94086885f00c2 0xd4211847b005a 0x10a402f818d084e)) (q (w 0x7c21280650122 0x1c5c2809d07d2 0xfa4440402d801a 0x1e54026403981ae) (w 0x2e1406c818d0072 0xe60068007005a 0xe40068b850031 0x21e419685408033)))) (q (q (q (w 0x2b41e384010726 0x6406c810907d2 0x660168007001a 0x37c1c684df1105) (w 0x1024205801f06aa 0x1408a401f970a 0xcbc2af84df1386 0xc4c00f847b0116)) (q (w 0x1607f81ad170a 0x1940488b030855 0x26c002845508f6 0x34003801901fe) (w 0x16006800707d2 0x10041d0801d00cd 0x1403480ff0042 0x1600680070032))) (q (q (w 0x81428980290a21 0x1044e18113071e 0x240068097006e 0x1e5c28065000a) (w 0x1c03280270009 0x41c0718012800f 0x1c03d80d900da 0x422004c081000a)) (q (w 0x4b2006c0e315ee 0x1c06c800d00d2 0x165be80050012 0x2d0426980010065) (w 0x1712000c0c7000a 0x42a003c5a10386 0x1cc001c10d0006 0x26377867b097a)))))))) (q (q (q (q (q (q (w 0x232006c6870d75 0x179c05840138b4e 0x2dc0c884f90412 0x129c0cb809300c6) (w 0x1bcc40f815715ce 0x19ec37586f70de2 0x8c39e40198dde 0x99c129401d8e6e)) (q (w 0x149c199401f8412 0x18c05b81910412 0x55c255807d0126 0x1aec37586f10de6) (w 0x642010c6ef0dea 0x2dc0f28a0108e6 0x4344d2800300c6 0x12001c12f003e))) (q (q (w 0x6344e6401f80e6 0x9e002802380ca 0x1940c689970011 0x162a004c027000a) (w 0x8c00640138026 0x1400486730d86 0x3341238b3e8013 0x2cd416c400d828e)) (q (w 0x36c2ad83d28047 0x21941a987870086 0x191438c866511be 0x8c34587230e7a) (w 0x46c08e8123022e 0x3416d82d903be 0x2e4c27480208047 0x4bc34380188043)))) (q (q (q (w 0x4a013cb3308e6 0x11440d9802700d6 0x1641358ad30006 0x640f589a90eea) (w 0xe119802102ae 0x9bc00e8b930e75 0x1bbc0f589a90eea 0xe01180030d16)) (q (w 0x91c28785631465 0xd40c68083040a 0x1dcc0fd800d0d9e 0x400280090006) (w 0x36442a80048003 0x16ac33d40018002 0x14c1854003825e 0x19404580070cde))) (q (q (w 0x1408580d9001a 0x2612781d0800f 0x13c4000801f000d 0x13c400040078002) (w 0x159c24b83ca801b 0x1ba2009c64d07e2 0xc1c589837d001e 0x19c41f887790796)) (q (w 0x234400286f10c72 0x260f58008801f 0x240078b3900c9 0x2cc009810b01b2) (w 0x1c006810d015a 0x1403980050002 0xddc19d836c8013 0x149c29285931316))))) (q (q (q (q (w 0x78c12880510a22 0xe3c0e781d303ce 0x1e40328837031a 0x193405680051632) (w 0x2d43a187330e92 0x192007c0b70166 0x2ea009c101027a 0x18a200cc3c10096)) (q (w 0x9443ee871f095a 0x6341c781d312be 0x1403c8065106e 0x640598141015a) (w 0x43405b80b51632 0x3c002810b01b2 0x1cc08580d9021a 0x1400380010012))) (q (q (w 0x945894009801a 0x268408580850032 0x36002867306fa 0x1aec0798a930c2d) (w 0x1b0c3398005026e 0x1b240fd800d0d82 0x1403984f10d9e 0x600380090002)) (q (w 0x192003c04f007d 0x392004c069007a 0x2c8402e400d82ca 0x3e00080050022) (w 0x159c07284b70309 0x3ec180825e8033 0x6457480ed0062 0x5a00ec00507d2)))) (q (q (q (w 0x5e1f480190076 0x6609383b510ed 0x642e3812b0d0d 0xa7400e8009002e) (w 0x4943c14009800a 0xc941c982ff0626 0x32c213845508ae 0x3c0048011000e)) (q (w 0x352003c4f10002 0x98c0e6802b023e 0x1d9c40783cf0192 0x2684291802f015a) (w 0x1bdc03986eb0dea 0xe00880030dde 0x1c0018b210009 0x4278800f0012))) (q (q (w 0x28c0664003800a 0x130c1a0400781da 0x34c23d867d10f2 0xfa402989130ce2) (w 0x1400680070dee 0xc00780110de2 0x140008b210002 0x1e00180051682)) (q (w 0x2b400780ed015d 0x2600280011342 0x3dc11b81190025 0x1bdc02a88ed081e) (w 0x215401780d90012 0x19ec37586f10dea 0xc002801100e6 0x2c840008007001e)))))) (q (q (w 0x145a080050002 0x600280a70006 0xbb400040038016 0x1e1758000800b) (w 0x1c00285890819 0x1bec456879c8013 0x437d837d0002 0x5400d86e68017)) (q (w 0x1c4c207884f0f5e 0xeec3ce80d90cba 0x2e14384840d0242 0x1c00280030002) (w 0x90016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h94 h95 h107 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575812 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1222,(R u109 Z2309 109),Z3842⟩,⟨(R u1 Z408 1),Z1414,Z2594,Z3992⟩,⟨(R Z721 u94 94),(R u98 Z1740 98),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4090⟩,⟨(R u82 Z997 82),(R u56 (R u39 Z2021 39) 56),(R (R Z3229 u94 94) u128 128),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z101 1),Z1267,(R Z2354 u45 45),Z3911⟩,⟨(R u65 Z452 65),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2647,Z4018⟩,⟨Z822,(R u34 Z1811 34),Z2965,Z4140⟩,⟨Z1051,Z2117,Z3493,Z1051⟩⟩,⟨⟨Z194,(R u18 Z1306 18),Z2381,Z3932⟩,⟨(R u107 Z548 107),Z1515,Z2707,Z4041⟩,⟨(R u82 Z906 82),(R u109 Z1887 109),Z2998,Z4160⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3582,(R u82 Z1108 82)⟩⟩,⟨⟨Z300,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2499,Z3953⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1663 1) 34),(R u56 Z2767 56),Z4063⟩,⟨Z949,(R u98 Z1944 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z949⟩,⟨Z1185,(R u107 Z2250 107),Z3697,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1239,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3854⟩,⟨(R u1 Z421 1),Z1452,Z2610,Z4003⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1752 39),Z2912,Z4094⟩,⟨(R u82 Z1012 82),Z2052,Z3321,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z116 65),Z1277,(R u109 Z2359 109),Z3916⟩,⟨(R Z509 u66 66),Z1501,Z2655,Z4025⟩,⟨(R Z826 u79 79),(R u98 Z1828 98),Z2971,Z4144⟩,⟨Z1064,(R u34 Z2128 34),Z3500,Z1064⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1334 82),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3937⟩,⟨Z575,Z1521,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4045⟩,⟨(R u82 Z912 82),(R u34 Z1906 34),Z3016,Z4167⟩,⟨Z1132,(R (R u107 Z2220 107) u123 123),Z3632,Z1132⟩⟩,⟨⟨(R u39 Z310 39),Z1398,Z2537,Z3958⟩,⟨Z652,(R u98 (R u65 Z1689 65) 98),Z2788,Z4070⟩,⟨Z961,(R u39 Z1971 39),Z3177,Z961⟩,⟨Z1190,(R u107 Z2255 107),Z3726,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1248,Z2341,Z3896⟩,⟨(R u65 Z437 65),(R (R Z1468 u31 31) u157 157),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4008⟩,⟨Z814,(R u107 Z1781 107),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4100⟩,⟨Z1027,(R (R Z2086 u43 43) u45 45),Z3327,Z1027⟩⟩,⟨⟨(R u65 Z128 65),Z1286,(R u109 Z2364 109),Z3921⟩,⟨(R u15 Z517 15),Z1506,Z2671,Z4029⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1838 98),Z2981,Z4150⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3519,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1355,Z2474,Z3942⟩,⟨(R Z612 u92 92),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u119 Z2738 119),Z4050⟩,⟨Z922,(R u34 Z1917 34),Z3086,Z922⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2235,Z3641,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1403,(R u34 (R u18 Z2551 18) 34),Z3982⟩,⟨(R u109 Z664 109),(R u34 (R Z1729 u2 2) 34),(R u127 (R u119 Z2843 119) 127),Z4074⟩,⟨Z970,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R (R Z3199 u61 61) u64 64) u190 190),Z970⟩,⟨(R u56 Z1200 56),(R u107 Z2259 107),Z3765,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨Z88,Z1260,Z2345,Z3902⟩,⟨(R u65 Z446 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R u119 Z2627 119),Z4014⟩,⟨Z818,(R u34 Z1800 34),(R (R Z2959 u123 123) u125 125),Z4135⟩,⟨Z1043,(R u109 (R u107 Z2102 107) 109),Z3445,Z1043⟩⟩,⟨⟨Z174,(R u18 Z1297 18),Z2369,Z3925⟩,⟨(R Z536 u43 43),Z1510,(R Z2696 u120 120),Z4034⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1855 39),Z2992,Z4155⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3547,(R u18 Z1087 18)⟩⟩,⟨⟨Z275,(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2485 u111 111) u128 128),Z3946⟩,⟨Z618,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R u56 Z2755 56),Z4058⟩,⟨Z938,(R u98 Z1937 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z938⟩,⟨(R u119 Z1162 119),Z2241,Z3661,(R u119 Z1162 119)⟩⟩,⟨⟨Z400,Z1410,(R u98 (R u82 Z2577 82) 98),Z3986⟩,⟨(R (R Z692 u16 16) u142 142),(R u98 Z1735 98),(R u56 Z2871 56),Z4085⟩,⟨(R u18 Z981 18),(R u39 Z2016 39),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u18 Z981 18)⟩,⟨Z1211,Z2267,Z3800,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1231 u120 120),(R u109 Z2311 109),Z3847⟩,⟨(R u1 Z411 1),Z1415,Z2597,Z3999⟩,⟨(R Z722 u94 94),(R u98 Z1742 98),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4091⟩,⟨(R u82 Z999 82),(R u56 Z2025 56),Z3317,(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z102 1),Z1268,(R u109 Z2356 109),Z3912⟩,⟨Z469,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u56 Z2652 56),Z4019⟩,⟨Z823,(R u34 Z1813 34),Z2966,Z4141⟩,⟨Z1057,(R u34 Z2119 34),Z3495,Z1057⟩⟩,⟨⟨(R u1 Z205 1),(R Z1311 u154 154),Z2435,Z3933⟩,⟨(R u107 Z554 107),Z1516,Z2719,Z4042⟩,⟨(R u82 Z907 82),(R u109 Z1898 109),Z3003,Z4161⟩,⟨(R u82 Z1109 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3602,(R u82 Z1109 82)⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2511,Z3954⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1666 1) 34),(R u56 Z2768 56),Z4064⟩,⟨Z951,(R u98 Z1948 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z951⟩,⟨(R u56 Z1186 56),(R u107 Z2252 107),Z3703,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1241,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3866⟩,⟨(R u1 Z423 1),Z1453,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4005⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1765 39),Z2922,Z4097⟩,⟨(R Z1021 u92 92),Z2055,Z3323,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1280,(R u109 Z2361 109),Z3917⟩,⟨(R Z510 u66 66),Z1502,Z2656,Z4026⟩,⟨Z830,(R u98 Z1829 98),Z2972,Z4147⟩,⟨Z1069,(R u34 Z2131 34),Z3505,Z1069⟩⟩,⟨⟨(R u1 Z212 1),Z1341,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3938⟩,⟨(R (R Z588 u16 16) u140 140),Z1525,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4047⟩,⟨(R u82 Z914 82),(R u34 Z1910 34),Z3017,(R u82 Z914 82)⟩,⟨Z1135,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3633,Z1135⟩⟩,⟨⟨(R u15 Z314 15),Z1399,Z2538,Z3959⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1692 65) 98),Z2799,Z4071⟩,⟨Z963,(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3194,Z963⟩,⟨(R u56 Z1191 56),(R u107 Z2256 107),Z3745,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1251,Z2342,Z3899⟩,⟨(R u65 Z440 65),(R (R (R Z1469 u31 31) u61 61) u157 157),(R u119 Z2621 119),Z4011⟩,⟨Z815,(R u107 Z1792 107),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4102⟩,⟨Z1032,(R u109 (R u107 Z2091 107) 109),Z3328,Z1032⟩⟩,⟨⟨(R u65 Z129 65),Z1288,(R u109 Z2365 109),Z3922⟩,⟨(R u15 Z518 15),Z1507,Z2681,Z4031⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),Z2989,Z4151⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3521,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2479,Z3943⟩,⟨(R Z615 u92 92),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u119 Z2742 119),Z4052⟩,⟨Z926,(R u34 Z1922 34),Z3087,Z926⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2236,Z3644,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1404,(R u34 (R u18 Z2557 18) 34),Z3983⟩,⟨(R Z665 u79 79),(R u98 Z1730 98),(R u127 (R u119 Z2847 119) 127),Z4076⟩,⟨(R u18 Z971 18),Z2011,(R (R (R Z3200 u61 61) u64 64) u190 190),(R u18 Z971 18)⟩,⟨(R u56 Z1202 56),Z2261,Z3773,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1262,Z2348,Z3903⟩,⟨(R u65 Z447 65),Z1490,Z2630,Z4015⟩,⟨Z819,(R u34 Z1801 34),(R (R Z2960 u123 123) u125 125),Z4136⟩,⟨Z1044,(R u109 (R u107 Z2103 107) 109),Z3488,Z1044⟩⟩,⟨⟨Z184,(R u18 Z1299 18),Z2370,Z3926⟩,⟨(R u107 Z542 107),Z1512,(R Z2699 u120 120),Z4035⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1868 39),Z2994,Z4156⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3559,(R u18 Z1089 18)⟩⟩,⟨⟨Z276,Z1381,(R (R Z2486 u111 111) u128 128),Z3947⟩,⟨(R u15 Z619 15),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u56 Z2756 56),Z4059⟩,⟨Z940,(R u98 Z1938 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z940⟩,⟨(R u119 Z1168 119),Z2242,Z3663,(R u119 Z1168 119)⟩⟩,⟨⟨Z402,Z1411,(R u98 (R u82 Z2583 82) 98),Z3987⟩,⟨(R (R Z694 u16 16) u142 142),(R u98 Z1736 98),(R u56 Z2872 56),Z4086⟩,⟨(R u18 Z982 18),(R u56 (R u39 Z2017 39) 56),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u18 Z982 18)⟩,⟨Z1213,Z2268,Z3810,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3848⟩,⟨(R u1 Z417 1),Z1418,Z2598,Z4000⟩,⟨(R Z723 u94 94),(R u98 (R Z1745 u66 66) 98),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4092⟩,⟨(R u82 Z1000 82),(R u56 Z2028 56),Z3318,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z103 1),Z1273,(R u109 Z2357 109),Z3913⟩,⟨(R Z483 u2 2),(R (R Z1498 u94 94) u125 125),(R u56 Z2653 56),Z4020⟩,⟨(R Z824 u79 79),(R u98 Z1826 98),Z2968,Z4142⟩,⟨Z1058,(R u34 Z2122 34),Z3496,Z1058⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1322 82),Z2446,Z3934⟩,⟨(R u107 Z558 107),Z1519,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4043⟩,⟨(R u82 Z909 82),(R Z1901 u103 103),Z3004,Z4165⟩,⟨(R u82 Z1115 82),(R (R u107 Z2218 107) u111 111),Z3604,(R u82 Z1115 82)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1393 u95 95) u123 123),Z2512,Z3955⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1668 1) 34),Z2778,Z4065⟩,⟨Z952,(R u39 Z1962 39),(R (R Z3121 u92 92) u123 123),Z952⟩,⟨Z1187,(R u107 Z2253 107),Z3704,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1242,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3868⟩,⟨(R u1 Z424 1),Z1455,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4006⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R Z1770 u43 43),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4098⟩,⟨Z1023,(R (R Z2060 u103 103) u120 120),Z3324,Z1023⟩⟩,⟨⟨(R u65 Z118 65),Z1282,(R u109 Z2362 109),Z3918⟩,⟨Z512,Z1503,(R u56 Z2664 56),Z4027⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1836 98),Z2977,Z4148⟩,⟨Z1072,(R u34 Z2134 34),Z3506,Z1072⟩⟩,⟨⟨(R u1 Z213 1),Z1344,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3939⟩,⟨(R (R Z590 u16 16) u140 140),Z1606,Z2732,Z4048⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1911 34),Z3071,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3635,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1400,Z2539,Z3960⟩,⟨(R u109 Z654 109),(R u98 (R u65 Z1694 65) 98),(R Z2802 u120 120),Z4072⟩,⟨Z964,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3197,Z964⟩,⟨(R u56 Z1192 56),(R u107 Z2257 107),Z3749,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1254,Z2343,Z3900⟩,⟨(R u65 Z441 65),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2623,Z4012⟩,⟨Z816,(R Z1795 u103 103),Z2947,Z4133⟩,⟨Z1038,(R u107 Z2093 107),Z3412,Z1038⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1290 18),Z2367,Z3923⟩,⟨(R u15 Z524 15),Z1508,Z2682,Z4032⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2990,Z4152⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3524,(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2482 u111 111) u128 128),Z3944⟩,⟨(R Z616 u92 92),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),(R Z2751 u125 125),Z4056⟩,⟨Z934,(R u98 Z1932 98),Z3091,Z934⟩,⟨Z1156,Z2239,Z3649,Z1156⟩⟩,⟨⟨Z332,Z1406,(R u34 (R u18 Z2560 18) 34),Z3984⟩,⟨Z671,(R u98 Z1731 98),(R u127 (R u119 Z2850 119) 127),Z4077⟩,⟨(R u18 Z972 18),(R u39 Z2013 39),(R (R (R Z3201 u61 61) u64 64) u190 190),(R u18 Z972 18)⟩,⟨Z1203,Z2262,Z3774,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1264,Z2349,Z3905⟩,⟨(R u65 Z449 65),(R (R Z1494 u94 94) u95 95),(R u119 Z2632 119),Z4016⟩,⟨Z820,(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z4138⟩,⟨Z1046,(R u107 Z2106 107),Z3489,Z1046⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1303 18),Z2371,Z3927⟩,⟨Z546,Z1513,Z2700,Z4036⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1877 u45 45),Z2995,Z4157⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3560,(R u18 Z1094 18)⟩⟩,⟨⟨Z287,(R (R Z1388 u92 92) u95 95),(R Z2487 u128 128),Z3948⟩,⟨(R u15 Z620 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u56 Z2757 56),Z4060⟩,⟨Z941,(R u98 Z1942 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z941⟩,⟨(R Z1176 u95 95),Z2243,Z3665,(R Z1176 u95 95)⟩⟩,⟨⟨Z403,Z1412,(R u98 (R u82 Z2586 82) 98),Z3988⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1737 98),(R u56 Z2875 56),Z4088⟩,⟨(R u18 Z983 18),(R u56 (R u39 Z2019 39) 56),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u18 Z983 18)⟩,⟨Z1214,Z2275,Z3813,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R (R u109 Z2324 109) u111 111),Z3849⟩,⟨(R u1 Z420 1),Z1447,Z2604,Z4002⟩,⟨(R u15 Z735 15),Z1746,(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4093⟩,⟨(R u82 Z1009 82),(R u56 Z2031 56),Z3319,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z104 1),Z1274,(R u109 Z2358 109),Z3915⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),(R u56 Z2654 56),Z4021⟩,⟨(R Z825 u79 79),(R u98 Z1827 98),Z2969,Z4143⟩,⟨Z1063,(R u34 Z2125 34),Z3498,Z1063⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1323 82),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3935⟩,⟨(R Z559 u79 79),Z1520,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4044⟩,⟨(R u82 Z910 82),Z1905,Z3015,Z4166⟩,⟨Z1129,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3613,Z1129⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1395,Z2525,Z3956⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1669 1) 34),Z2787,Z4066⟩,⟨Z960,(R u39 Z1965 39),(R (R (R Z3122 u92 92) u123 123) u128 128),Z960⟩,⟨(R u56 Z1189 56),(R u107 Z2254 107),Z3706,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1247,Z2329,Z3895⟩,⟨(R u1 Z426 1),Z1464,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4007⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u107 Z1780 107),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4099⟩,⟨Z1025,Z2064,Z3325,Z1025⟩⟩,⟨⟨(R u65 Z125 65),Z1285,(R u109 Z2363 109),Z3920⟩,⟨(R u15 Z513 15),Z1504,(R u56 Z2665 56),Z4028⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),Z2978,Z4149⟩,⟨Z1075,(R u34 Z2135 34),Z3517,Z1075⟩⟩,⟨⟨(R u65 Z227 65),Z1349,Z2472,Z3941⟩,⟨Z593,Z1617,Z2736,Z4049⟩,⟨Z917,(R u34 Z1916 34),Z3085,Z917⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2223,Z3639,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u15 Z317 15),Z1401,Z2541,Z3981⟩,⟨(R u109 Z663 109),(R u98 (R u65 Z1695 65) 98),(R Z2805 u120 120),Z4073⟩,⟨Z966,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z3198 u61 61) u64 64) u190 190),Z966⟩,⟨(R u56 Z1197 56),(R u107 Z2258 107),Z3756,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1256,Z2344,Z3901⟩,⟨(R u65 Z443 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R u119 Z2626 119),Z4013⟩,⟨Z817,Z1799,Z2948,Z4134⟩,⟨Z1039,(R u109 Z2096 109),Z3424,Z1039⟩⟩,⟨⟨Z173,(R u18 Z1293 18),Z2368,Z3924⟩,⟨(R u15 Z529 15),Z1509,Z2693,Z4033⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2991,Z4153⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3525,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2484 u111 111) u128 128),Z3945⟩,⟨(R Z617 u92 92),(R (R (R Z1653 u92 92) u94 94) u95 95),Z2753,Z4057⟩,⟨Z935,(R u98 Z1936 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z935⟩,⟨(R u119 Z1159 119),Z2240,Z3651,(R u119 Z1159 119)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1407,(R u34 (R u18 Z2561 18) 34),Z3985⟩,⟨Z681,(R u98 Z1732 98),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4078⟩,⟨(R u18 Z974 18),(R u56 (R u39 Z2014 39) 56),(R (R Z3224 u125 125) u128 128),(R u18 Z974 18)⟩,⟨Z1210,Z2266,Z3799,Z1210⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1265,(R Z2351 u45 45),Z3909⟩,⟨(R u65 Z450 65),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2644 u123 123),Z4017⟩,⟨Z821,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z4139⟩,⟨Z1048,(R u109 Z2109 109),Z3491,Z1048⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1305 18),Z2374,Z3931⟩,⟨(R u107 Z547 107),Z1514,Z2706,Z4037⟩,⟨(R u82 Z902 82),(R u109 Z1886 109),Z2997,Z4159⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3561,(R u82 Z1103 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2488,Z3952⟩,⟨(R u15 Z621 15),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2762,Z4062⟩,⟨Z948,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z948⟩,⟨Z1182,(R Z2247 u43 43),Z3670,Z1182⟩⟩,⟨⟨Z404,Z1413,(R u98 (R u82 Z2587 82) 98),Z3990⟩,⟨(R Z718 u94 94),(R u98 Z1739 98),(R u56 Z2878 56),Z4089⟩,⟨(R u18 Z985 18),(R u39 Z2020 39),(R (R Z3228 u94 94) u125 125),(R u18 Z985 18)⟩,⟨Z1216,(R u109 Z2307 109),Z3823,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
