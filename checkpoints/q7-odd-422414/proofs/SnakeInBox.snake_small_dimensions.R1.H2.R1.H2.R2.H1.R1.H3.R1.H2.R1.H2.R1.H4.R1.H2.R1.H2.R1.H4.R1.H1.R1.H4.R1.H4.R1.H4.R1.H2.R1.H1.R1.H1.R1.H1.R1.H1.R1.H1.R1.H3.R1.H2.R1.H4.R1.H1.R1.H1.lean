import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s2576540 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1597603) (lf 90119) (lf 90119)) (lf 12416589993) (lf 925713) (lf 1135043461982863540)) (node (node (lf 3154255887) (lf 16241279043) (lf 3154255887) (lf 3154255887)) (lf 11879653521) (lf 66526426865689) (lf 3391763)) (node (lf 963853893275631750) (lf 66524279136281) (lf 133606435250403) (lf 3277139)) (node (lf 1812127759) (lf 1745101) (lf 68727060930605) (lf 3383707))) (node (node (node (lf 2617368583) (lf 16912769148) (lf 2617368583) (lf 2617368583)) (lf 102816082665643) (lf 120410819158163) (lf 136905641238713)) (node (node (lf 720655664502898824) (lf 128657491050586) (lf 720655664502898824) (lf 720655664502898824)) (lf 102816619602099) (lf 16711884953) (lf 3195173)) (node (lf 101715631349911) (lf 16711622809) (lf 15638257863) (lf 3539291)) (node (lf 1319057) (lf 1035945575395639430) (lf 1925295) (lf 117657408552976))) (node (node (node (lf 92918464454791) (lf 13087719478) (lf 92918464454791) (lf 92918464454791)) (lf 11611234445) (lf 6241820693) (lf 14020102025498287898684)) (node (node (lf 12013723795) (lf 131957099724906) (lf 12013723795) (lf 12013723795)) (lf 3557187605) (lf 51133398294557) (lf 3277107)) (node (lf 50031738724379) (lf 12550750362) (lf 136904835915977) (lf 3342697)) (node (lf 1482925) (lf 6107537483) (lf 63228563054643) (lf 117657945423896))) (node (node (node (lf 10403045515) (lf 128655343566906) (lf 10403045515) (lf 10403045515)) (lf 11745452175) (lf 1540279456911474710) (lf 3260675)) (node (lf 1677910023) (lf 1396146674501730326) (lf 14832803997) (lf 3350935)) (node (lf 981886983818403986) (lf 1441952) (lf 1630361895557480490) (lf 3424627)) (node (lf 100617059360903) (lf 7315497035) (lf 68727597867123) (lf 117658213859356)))) (node (node (node (node (lf 1138823) (lf 14631067738) (lf 1138823) (lf 1138823)) (lf 15637881001) (lf 50033618231379) (lf 2039929)) (node (node (lf 122891) (lf 16912449603) (lf 122891) (lf 122891)) (lf 8855234388183685070992) (lf 136903762043093) (lf 3408153)) (node (lf 1253401) (lf 11511308765289616048152) (lf 860261) (lf 3359063)) (node (lf 19193348110) (lf 6912811079) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 79187223900077411688054791) (lf 13087653934) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 129205167055019) (lf 133605361344659) (lf 136905574121656)) (node (node (lf 1204243) (lf 138553095848026) (lf 1204243) (lf 1204243)) (lf 133603213615283) (lf 1558296054712647706) (lf 3211559)) (node (lf 7969822190145161576596) (lf 33539064487979) (lf 1044962122311188646) (lf 3309923)) (node (lf 811043) (lf 7047028807) (lf 7584194665) (lf 131951059927056))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218125) (lf 16443416787) (lf 16980541676)) (node (node (lf 14161436819) (lf 133057014022256) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 68725718556701) (lf 3424567)) (node (lf 6107127819) (lf 33539064438813) (lf 136904835670185) (lf 3539307)) (node (lf 56628003282983) (lf 7181262859) (lf 1666395090623021106) (lf 128653061865496))) (node (node (node (lf 7453250302387237781643) (lf 138550948364346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 26941189333009) (lf 118211661586583) (lf 3449251)) (node (lf 47832447000599) (lf 100617327796375) (lf 9298154428528259072156) (lf 3227973)) (node (lf 51131384569877) (lf 680003) (lf 130307900334251) (lf 3375481)) (node (lf 8486285992611741450374) (lf 7315628109) (lf 68727329415221) (lf 128653330300956)))) (node (node (node (node (lf 1204363) (lf 15704809578) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 50033618214931) (lf 70926621024313)) (node (node (lf 96216999387271) (lf 126458199326806) (lf 96216999387271) (lf 96216999387271)) (lf 63225878454323) (lf 14564384921) (lf 3522845)) (node (lf 48929945346057) (lf 12416639129) (lf 57731273482311) (lf 3490135)) (node (lf 10805813401) (lf 6912794631) (lf 132507057627309) (lf 3342721))) (node (node (node (lf 13355835527) (lf 126455514972206) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 8929206032956583854226) (lf 2072701)) (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 133603213598867) (lf 121510733373595) (lf 3244331)) (node (lf 1946378259) (lf 1414163272303001642) (lf 62129454243881) (lf 3424615)) (node (lf 1859747) (lf 14564270279) (lf 13577380161132188991536) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 1360113478899417126) (lf 14564368533) (lf 8658067577)) (node (node (lf 46731190542357) (lf 138554706460786) (lf 46731190542357) (lf 46731190542357)) (lf 16443154581) (lf 16980353243) (lf 3211577)) (node (lf 120407060603027) (lf 68723570745373) (lf 1117024664621220008) (lf 3285391)) (node (lf 56628003266567) (lf 120410282221707) (lf 133605898215603) (lf 138548666662936))) (node (node (node (lf 112710479126669) (lf 14631329882) (lf 112710479126669) (lf 112710479126669)) (lf 11879702701) (lf 972895731106496662) (lf 3383707)) (node (lf 5838659591) (lf 828762948696850582) (lf 1802400) (lf 3211591)) (node (lf 10478164998020038606860) (lf 1728707) (lf 15772246187) (lf 3219847)) (node (lf 7046766631) (lf 614471) (lf 139104933028083) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 16241680498) (lf 1597587) (lf 1597587)) (lf 58827026554891) (lf 102158438002440724053245970) (lf 13872528070710125068344)) (node (node (lf 3288473615) (lf 136353804124246) (lf 3288473615) (lf 3288473615)) (lf 63225878437907) (lf 16711885013) (lf 3473695)) (node (lf 10330573011789929414664) (lf 16711622837) (lf 1612345848116297766) (lf 3391835)) (node (lf 1319069) (lf 118210990497927) (lf 1974507) (lf 95667175669776))) (node (node (node (lf 7305658333200028598407) (lf 136351119769646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234859) (lf 6241820755) (lf 70926889361469)) (node (node (lf 82814444134824463330082835) (lf 131956831289446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8929061900174174208146) (lf 120960977551514) (lf 3457327)) (node (lf 32437539397651) (lf 102816351084699) (lf 66528037642281) (lf 3178857)) (node (lf 1417379) (lf 14564270217) (lf 132506990739632) (lf 100065759117336))) (node (node (node (lf 5033517067) (lf 117660227125306) (lf 5033517067) (lf 5033517067)) (lf 97318524510375) (lf 48934106587207) (lf 3162371)) (node (lf 954862087250813074) (lf 31339772698647) (lf 139103053766861) (lf 3506491)) (node (lf 120409073868947) (lf 12416589985) (lf 58830516477995) (lf 3457393)) (node (lf 88859811120682653817520134) (lf 1053954476615417994) (lf 1099011914909499570) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 15704342595) (lf 1171471) (lf 1171471)) (lf 16174686383) (lf 66526426882133) (lf 3457291)) (node (lf 118209782161559) (lf 31339772813337) (lf 63229100089443) (lf 3457359)) (node (lf 990879889489084564) (lf 1679555) (lf 62129722712109) (lf 3441021)) (node (lf 89464347826477860678582280) (lf 925773) (lf 139104664576181) (lf 12215148598))))) (node (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 11879653513) (lf 7583932433) (lf 1117027414004367540)) (node (node (lf 139279) (lf 16241942642) (lf 139279) (lf 139279)) (lf 16174686377) (lf 66526426767385) (lf 3424531)) (node (lf 963870386017198226) (lf 66524279119897) (lf 1053968771877191842) (lf 3293523)) (node (lf 157231907782670) (lf 116561924391106) (lf 110016824881924623227781164) (lf 3408255))) (node (node (node (lf 4764852231) (lf 100067235512366) (lf 4764852231) (lf 4764852231)) (lf 102815948431499) (lf 133605361377491) (lf 136905641107641)) (node (node (lf 792713258540826760) (lf 131956025983066) (lf 792713258540826760) (lf 792713258540826760)) (lf 100617462112403) (lf 9150562459341049888920) (lf 3260709)) (node (lf 119307817394325) (lf 136901614182553) (lf 15638257831) (lf 3318163)) (node (lf 319523) (lf 1646665) (lf 1892527) (lf 119856431841296))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 15906218155) (lf 102762974726248130400632852) (lf 14020088509751603462204)) (node (node (lf 14161207443) (lf 133056611369066) (lf 14161207443) (lf 14161207443)) (lf 7852171315) (lf 68725718605901) (lf 3309875)) (node (lf 3959644179) (lf 102816283967642) (lf 136904835915945) (lf 3359083)) (node (lf 98967590600866) (lf 58829040082955) (lf 1666395641519816786) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 792729753094504590) (lf 1540279456911376406) (lf 3293443)) (node (lf 3691192343) (lf 1396146124410372118) (lf 16980353229) (lf 3547567)) (node (lf 981886983818403978) (lf 12349472928) (lf 15906726115) (lf 3506547)) (node (lf 127005875364007) (lf 5167996941) (lf 66528306159701) (lf 119857237147676)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 15637749897) (lf 63227757764691) (lf 70926621122665)) (node (node (lf 3154239495) (lf 16913031292) (lf 3154239495) (lf 3154239495)) (lf 1466419) (lf 119311441764505) (lf 3424537)) (node (lf 31337759301653) (lf 12416639157) (lf 893029) (lf 3408215)) (node (lf 19193315342) (lf 56630687899719) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 10134560903) (lf 117659421818926) (lf 10134560903) (lf 10134560903)) (lf 129205167022219) (lf 8929206034056162730178) (lf 136905573990584)) (node (node (lf 3422724115) (lf 15435874405) (lf 3422724115) (lf 3422724115)) (lf 102816619585683) (lf 1558296054712582170) (lf 3326247)) (node (lf 7969822186296669536392) (lf 33539064487963) (lf 1908841) (lf 3342691)) (node (lf 1368227) (lf 729161) (lf 62129722695729) (lf 133050571571216))) (node (node (node (lf 900812294652502150) (lf 128655075131446) (lf 900812294652502150) (lf 900812294652502150)) (lf 1062946280693907596) (lf 14295916693) (lf 16980541660)) (node (node (lf 7748434236364146507923) (lf 136355548954736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 68725718491165) (lf 3473719)) (node (lf 6107389979) (lf 68723570860077) (lf 1117024664621465768) (lf 3244397)) (node (lf 56628540153895) (lf 58829979607051) (lf 134706483716307) (lf 131951596797976))) (node (node (node (lf 15944059559947) (lf 14362001475) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688745) (lf 118761685926086) (lf 3482023)) (node (lf 3691175955) (lf 828762948696850582) (lf 14832836769) (lf 3260741)) (node (lf 10478020865789331144716) (lf 811075) (lf 130307900137643) (lf 3424633)) (node (lf 1384489) (lf 14832738507) (lf 68727597867093) (lf 131951865233436)))) (node (node (node (node (lf 1335435) (lf 16107044899) (lf 1335435) (lf 1335435)) (lf 58827026571307) (lf 63227757748243) (lf 70926620893241)) (node (node (lf 79174434898054) (lf 128657222615126) (lf 79174434898054) (lf 79174434898054)) (lf 32439284424723) (lf 136903762043081) (lf 3359007)) (node (lf 48929945329673) (lf 16711622839) (lf 57731273482279) (lf 3539287)) (node (lf 10805813401) (lf 56630687883271) (lf 139104127393965) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 128654538260526) (lf 11208417415) (lf 11208417415)) (lf 3288703019) (lf 8929206034056095482002) (lf 70926889558125)) (node (node (lf 5570224147) (lf 16643981413) (lf 5570224147) (lf 5570224147)) (lf 6863008549520194945170) (lf 120960977617098) (lf 3309867)) (node (lf 1946378251) (lf 1414163272303001626) (lf 66527500755017) (lf 3457383)) (node (lf 368681) (lf 15638012103) (lf 16175177961) (lf 10200834072))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 1360113478899417102) (lf 16443482325) (lf 8658067569)) (node (node (lf 10182981059645284720658) (lf 138555109113976) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 1098979476296319124) (lf 14832853149) (lf 3391803)) (node (lf 102814874558603) (lf 11658617006051033448476) (lf 1925227) (lf 3375473)) (node (lf 56628540137479) (lf 129207314768011) (lf 134156727894226) (lf 10469269532))) (node (node (node (lf 918820095555379338) (lf 1597541) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524526737) (lf 118761685827734) (lf 3424519)) (node (lf 5838921751) (lf 101167352037526) (lf 1769632) (lf 3244363)) (node (lf 10478164998020038557708) (lf 1859779) (lf 1062978719843958954) (lf 3375485)) (node (lf 3825606697) (lf 614415) (lf 136905641320661) (lf 11677319203)))) (node (node (node (node (lf 873787397950750854) (lf 16643981347) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827831861259) (lf 102158438020455122562727954) (lf 13872496542763149099064)) (node (node (lf 1140957193) (lf 138552827412566) (lf 1140957193) (lf 1140957193)) (lf 92484965266054652776169490) (lf 14564368537) (lf 3490079)) (node (lf 10330573028832560988180) (lf 136901614280857) (lf 1612345848116068390) (lf 3440987)) (node (lf 10805780625) (lf 127008023044231) (lf 1974503) (lf 100065222246416))) (node (node (node (lf 13745036271623) (lf 138550143057966) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 7852433491) (lf 14020102025498824900700)) (node (node (lf 10403094675) (lf 133056342933606) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 120410617757850) (lf 3506479)) (node (lf 50029725442067) (lf 102816283967642) (lf 108807456308923179341512744) (lf 3211625)) (node (lf 1482915) (lf 15638012041) (lf 1990771) (lf 102264782405656))) (node (node (node (lf 80396297311661228071944203) (lf 119859250413626) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11879702699) (lf 48934106587159) (lf 3187075)) (node (lf 954862087519248530) (lf 30239992635415) (lf 121510733389981) (lf 3522875)) (node (lf 120409073868939) (lf 12349472928) (lf 1630362445917470794) (lf 3482023)) (node (lf 100617059377319) (lf 1679437) (lf 1099011914909499570) (lf 102265050841116))) (node (node (node (lf 1140973579) (lf 15705071722) (lf 1140973579) (lf 1140973579)) (lf 11879686289) (lf 48934106603545) (lf 3375377)) (node (lf 118209782145171) (lf 66524279136309) (lf 106993846205060452603936802) (lf 3490127)) (node (lf 990879889489084556) (lf 1745091) (lf 68726792478797) (lf 3473789)) (node (lf 11879653543) (lf 630801) (lf 139104933028053) (lf 12482723875))))) (node (node (node (node (node (lf 155659) (lf 14362632278) (lf 155659) (lf 155659)) (lf 15637815465) (lf 7583899665) (lf 1135041812513849524)) (node (node (lf 3154255887) (lf 16643981379) (lf 3154255887) (lf 3154255887)) (lf 132503030800529) (lf 12691900403601495457864) (lf 3178773)) (node (lf 963870386017198214) (lf 66524279021593) (lf 1089997568896155810) (lf 3342675)) (node (lf 157231907782670) (lf 1630279) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 4764917767) (lf 102266258800686) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 120410953375891) (lf 136904835801273)) (node (node (lf 792721505079378060) (lf 133055537627226) (lf 792721505079378060) (lf 792721505079378060)) (lf 133602945179827) (lf 1794139) (lf 3309861)) (node (lf 6789122479188201341064) (lf 9150418326558640242840) (lf 15504007367) (lf 3514795)) (node (lf 352291) (lf 598087) (lf 131957100691630) (lf 126453501706256))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 14564368595) (lf 139104664527069)) (node (node (lf 12013756563) (lf 136355146301546) (lf 12013756563) (lf 12013756563)) (lf 4094107701) (lf 51133398229021) (lf 3359031)) (node (lf 6107127827) (lf 33539064504349) (lf 136905372803273) (lf 3391851)) (node (lf 1368103) (lf 7181393995) (lf 1666395641519816754) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 133053390143546) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 1540278906820018198) (lf 3326211)) (node (lf 5838675991) (lf 101717107957927) (lf 14832738461) (lf 3178821)) (node (lf 1286173) (lf 581699) (lf 15906726091) (lf 3342709)) (node (lf 127005875298439) (lf 761933) (lf 66528306159669) (lf 10469810204)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 63228026200147) (lf 66528306077785)) (node (node (lf 122887) (lf 119861129461846) (lf 122887) (lf 122887)) (lf 32439284441139) (lf 14564384969) (lf 3375389)) (node (lf 48929945346069) (lf 136901614297269) (lf 958565) (lf 3424599)) (node (lf 157231907782670) (lf 6912925767) (lf 139104396091597) (lf 3277185))) (node (node (node (lf 13355786375) (lf 119858445107246) (lf 13355786375) (lf 13355786375)) (lf 8633859947400709554314) (lf 8043744303020015894674) (lf 136904768684216)) (node (node (lf 5570207763) (lf 15704342629) (lf 5570207763) (lf 5570207763)) (lf 133603213631667) (lf 1558295504352788506) (lf 3522857)) (node (lf 7969822190145161576584) (lf 33539064422427) (lf 66528037642343) (lf 3359079)) (node (lf 1400995) (lf 860233) (lf 70926084186161) (lf 136349106503696))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 1433647) (lf 14832836821) (lf 16980476124)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 12416622741) (lf 14832853205) (lf 3506487)) (node (lf 50031738707979) (lf 68723570860061) (lf 1080992019110232232) (lf 3309933)) (node (lf 30239724199943) (lf 99740291233316286277107722) (lf 134706483716275) (lf 133051108442136))) (node (node (node (lf 24740957921293) (lf 14362894422) (lf 24740957921293) (lf 24740957921293)) (lf 62125695688721) (lf 972895731106496662) (lf 3514795)) (node (lf 5838659603) (lf 101167352135846) (lf 1802456) (lf 3293509)) (node (lf 10478164980977407000588) (lf 1630403) (lf 15772442827) (lf 3449251)) (node (lf 3288670247) (lf 15906480331) (lf 68727597867061) (lf 133051376877596)))) (node (node (node (node (lf 1597579) (lf 16107462768) (lf 1597579) (lf 1597579)) (lf 32438747488267) (lf 63228026183699) (lf 13872528070710125199448)) (node (node (lf 95667109314694) (lf 131955757547606) (lf 95667109314694) (lf 95667109314694)) (lf 63225878470707) (lf 119311441666201) (lf 3408159)) (node (lf 48932092846101) (lf 136901614297257) (lf 56631493189671) (lf 3277145)) (node (lf 10805813393) (lf 98531217821732469624815622) (lf 1080994218401956012) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 131953073193006) (lf 13355901063) (lf 13355901063)) (lf 4094009387) (lf 1744981) (lf 70926889558077)) (node (node (lf 5570256915) (lf 16912449637) (lf 5570256915) (lf 5570256915)) (lf 8929061901273753084066) (lf 990912328639266970) (lf 3408175)) (node (lf 3959660571) (lf 1414163272302936090) (lf 66527500754985) (lf 3506535)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 16175177905) (lf 10939990040))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 1360113478899384334) (lf 14832803989) (lf 8658034801)) (node (lf 86321931657363) (lf 1499191) (lf 139103053766869) (lf 3440955)) (node (lf 120407060603019) (lf 11658900734477227950124) (lf 59930565173291) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 1053962173263995074) (lf 134156727894194) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879702697) (lf 118211594469526) (lf 3522823)) (node (lf 118207768879251) (lf 100617260679318) (lf 14765719712) (lf 3293515)) (node (lf 121506840682651) (lf 11953940565911115726914) (lf 1941613) (lf 3391869)) (node (lf 7046832169) (lf 5033746447) (lf 136905641320629) (lf 11678277678)))) (node (node (node (node (lf 1105927) (lf 16644333688) (lf 1105927) (lf 1105927)) (lf 90067113590792198824411146) (lf 133605092925651) (lf 13872528070709319761976)) (node (node (lf 3288473609) (lf 14630559834) (lf 3288473609) (lf 3288473609)) (lf 92487031301390908245950482) (lf 16711885001) (lf 3522847)) (node (lf 10330573028832560988168) (lf 12416524441) (lf 1612345298024710182) (lf 3473755)) (node (lf 10805780625) (lf 1035945575462789314) (lf 1974447) (lf 102264245534736))) (node (node (node (lf 22541666230281) (lf 102266795671606) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 6241853525) (lf 14020102025498824900668)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 3825639475) (lf 1810525) (lf 3522863)) (node (lf 32437539397643) (lf 12550815914) (lf 108807751488355205353373736) (lf 3228009)) (node (lf 1417385) (lf 1044953874296258696) (lf 64329148555347) (lf 10201096216))) (node (node (node (lf 10403029131) (lf 12483076154) (lf 10403029131) (lf 10403029131)) (lf 11879702695) (lf 48934106488855) (lf 3195139)) (node (lf 1237015) (lf 1396146674501828646) (lf 139103053766813) (lf 3277117)) (node (lf 837755303000948874) (lf 1507504) (lf 1630362445917470762) (lf 3539313)) (node (lf 100616656707719) (lf 630859) (lf 133605831098546) (lf 10469531676))) (node (node (node (lf 25839664226311) (lf 16107044931) (lf 25839664226311) (lf 25839664226311)) (lf 16174686381) (lf 66526426882121) (lf 3457297)) (node (lf 118209782145159) (lf 31339772715033) (lf 106994141352965631956762658) (lf 3539279)) (node (lf 990878240020267148) (lf 1679561) (lf 68726792478765) (lf 3539325)) (node (lf 12416524455) (lf 925769) (lf 139104933028021) (lf 12483584058))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469667) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416524425) (lf 1728595) (lf 1135043461982617780)) (node (node (lf 3154239499) (lf 16644595832) (lf 3154239499) (lf 3154239499)) (lf 16174686353) (lf 14564384981) (lf 3375385)) (node (lf 963870385950048390) (lf 11511025036863824265240) (lf 827491) (lf 3539285)) (node (lf 19193348118) (lf 5839069255) (lf 132507057873101) (lf 3473791))) (node (node (node (lf 4765048839) (lf 11677491246) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 133605092909203) (lf 136905574121688)) (node (node (lf 792721505079378056) (lf 136354072559706) (lf 792721505079378056) (lf 792721505079378056)) (lf 102816485367955) (lf 1558296054712647754) (lf 3326245)) (node (lf 7969714099905612644488) (lf 1531963) (lf 15504007335) (lf 3162467)) (node (lf 417827) (lf 5973286983) (lf 1974385) (lf 128652524994576))) (node (node (node (lf 756688309946753158) (lf 12214640694) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906250925) (lf 14832804051) (lf 139104597410012)) (node (node (lf 14161240211) (lf 138554169589866) (lf 14161240211) (lf 14161240211)) (lf 12416622771) (lf 68725718605853) (lf 3408183)) (node (lf 3959644171) (lf 68723570860085) (lf 136905372803241) (lf 3457387)) (node (lf 30239724216359) (lf 6107521035) (lf 1666395641519685682) (lf 126454038577176))) (node (node (node (lf 13624500363) (lf 136351925076026) (lf 13624500363) (lf 13624500363)) (lf 26941189365777) (lf 119311441748119) (lf 3350935)) (node (lf 47830433718279) (lf 101717107957911) (lf 16980353181) (lf 3195205)) (node (lf 51131384569883) (lf 614467) (lf 15906726059) (lf 3252619)) (node (lf 6715398561535624495238) (lf 893005) (lf 68727329415253) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 15704342563) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 63228026216531) (lf 70926621024345)) (node (node (lf 385039) (lf 14362124374) (lf 385039) (lf 385039)) (lf 63225610018867) (lf 16711885015) (lf 3391773)) (node (lf 31337759301641) (lf 12416639145) (lf 1892455) (lf 3473751)) (node (lf 88521223381137) (lf 5839052807) (lf 139104396091565) (lf 3309953))) (node (node (node (lf 10134610055) (lf 11677769774) (lf 10134610055) (lf 10134610055)) (lf 8633913991695749628042) (lf 8929188018558074372242) (lf 1121530463204868280)) (node (node (lf 1812127763) (lf 16107044965) (lf 1812127763) (lf 1812127763)) (lf 133602945163411) (lf 121510733439131) (lf 3162411)) (node (lf 1269787) (lf 32439015923739) (lf 62129454243913) (lf 3408231)) (node (lf 1466531) (lf 7047159881) (lf 8657969257) (lf 138548129792016))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 25841409253391) (lf 16443449557) (lf 3129472)) (node (node (lf 29139004497941) (lf 136355683172466) (lf 29139004497941) (lf 29139004497941)) (lf 16443187381) (lf 14832853197) (lf 3522871)) (node (lf 102814874558611) (lf 68723570810909) (lf 1117020816129196200) (lf 3342701)) (node (lf 56628540203047) (lf 129207314784459) (lf 134706483585203) (lf 136349643374616))) (node (node (node (lf 42333143965709) (lf 14630469699) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 118761685926038) (lf 3547567)) (node (lf 3691175943) (lf 101167352135830) (lf 14765719712) (lf 3342661)) (node (lf 10478164998020038606868) (lf 1663171) (lf 15772442795) (lf 3187075)) (node (lf 3825541159) (lf 15906611405) (lf 112434676557187076642734132) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 16241279011) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 102157552558725185994768402) (lf 13872528070710125199416)) (node (node (lf 1187857) (lf 133055269191766) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 136903762043033) (lf 3440927)) (node (lf 10330428896601853558792) (lf 12416622745) (lf 1612345848116297798) (lf 3359067)) (node (lf 10805813393) (lf 127008023060679) (lf 1135037413930401964) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 133052584837166) (lf 13356032135) (lf 13356032135)) (lf 3020251149) (lf 5973385299) (lf 70926889492573)) (node (node (lf 5570453523) (lf 128658296356966) (lf 5570453523) (lf 5570453523)) (lf 8929043885775664726162) (lf 120960977617050) (lf 3440943)) (node (lf 6107144219) (lf 1414162721943142426) (lf 66528037642313) (lf 3539303)) (node (lf 1384611) (lf 15638143177) (lf 16175145137) (lf 95667712540696))) (node (node (node (lf 5033385995) (lf 13087752250) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 1761367) (lf 1729453183732744304)) (node (lf 954848893111279762) (lf 31339772796967) (lf 121510733455517) (lf 3473723)) (node (lf 120409073885339) (lf 11658900734476825231388) (lf 59930564976683) (lf 3441009)) (node (lf 88859811084653856798556166) (lf 981896882577490058) (lf 134156727763122) (lf 95667980976156))) (node (node (node (lf 918828892453707914) (lf 15436636262) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702673) (lf 1777753) (lf 3391755)) (node (lf 100615582834823) (lf 1515577) (lf 1859683) (lf 3440975)) (node (lf 720662262378037388) (lf 1646787) (lf 68727060930667) (lf 3416479)) (node (lf 7046897705) (lf 183623408467982) (lf 139104664576213) (lf 12214255651)))) (node (node (node (node (lf 1543626759) (lf 16912449571) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 133605361361107) (lf 136905641238745)) (node (node (lf 10035244958226898321416) (lf 126458467762266) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 92487031319405306755432466) (lf 14564270233) (lf 3178789)) (node (lf 10330573028832560971784) (lf 16711622825) (lf 128108608643271) (lf 3490139)) (node (lf 1319065) (lf 1035937878814244998) (lf 1925351) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 12214362166) (lf 40133852274697) (lf 40133852274697)) (lf 11879686315) (lf 7852499029) (lf 14020102025498824769596)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 68725718605909) (lf 3162419)) (node (lf 50029725442059) (lf 12550815898) (lf 136905372803303) (lf 3309929)) (node (lf 1482921) (lf 1663051) (lf 64329148424243) (lf 13087473688))) (node (node (node (lf 11476770955) (lf 126456320278586) (lf 11476770955) (lf 11476770955)) (lf 11745452199) (lf 1540279456911474758) (lf 3227907)) (node (lf 1677910035) (lf 1396146674501828630) (lf 16980353237) (lf 3326269)) (node (lf 981870491076804746) (lf 1507488) (lf 1630362445917274154) (lf 3391859)) (node (lf 127005875314855) (lf 6241755211) (lf 2007157) (lf 13087506460))) (node (node (node (lf 1140973575) (lf 16107724912) (lf 1140973575) (lf 1140973575)) (lf 132503030833297) (lf 66526426882073) (lf 3490065)) (node (lf 819738705199775878) (lf 66524279136297) (lf 106994141370980030466244642) (lf 3162451)) (node (lf 990879889489035404) (lf 1745097) (lf 68727060930637) (lf 3359103)) (node (lf 15637749927) (lf 598033) (lf 139104664330421) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a46ac42308d5 0x146246bc36506d6 0x94a46cc1a30352 0x1e0439648db8102) (w 0x1a4e3c086928e5b 0x61a46ec76d0d6d 0x1db434b48df8296 0x4bc19f48e18e62)) (q (w 0x23963b6876a91c7 0x1dae3b5876d0ead 0x1da224ac4950705 0x1852473c18b0d26) (w 0x52c42f48e98a5a 0x1dfc32748eb913e 0x1e043b448ed8ce2 0x23c63c0877e91df))) (q (q (w 0x6d437687230d49 0x19ac39948f386ea 0x1da247bc51d11eb 0x23e632788f191e2) (w 0x23bc36248fb91d2 0x23f63c0875291df 0x19fa34ec66f0d39 0x73c128467f8e4a)) (q (w 0x2406156833c91ff 0x19b4481c7890c9d 0x1d6c34c49058d36 0x71417a49078d72) (w 0x242e0a581889213 0x6a486c21704a5 0x1afa487c1af0562 0x6d414e869f0ede)))) (q (q (q (w 0x244616786068d7f 0x19442f683470c79 0x9ac29c85b09227 0x18743b585b084d7) (w 0x245632885770a5a 0x62a48bc9070311 0xb1c159491981c6 0x247612186489237)) (q (w 0x70a48fc4970c59 0x127c2794921862e 0x1be63ad86f89247 0x1bea492c28306c5) (w 0x19a436446fb8e4a 0x1c5a493c2e10cd3 0x19b436c47178f02 0x24ae3bb86d29253))) (q (q (w 0x24a438f492d8d2a 0x21c4404801a9253 0x24be38b87729013 0x24c6410888b0035) (w 0x1ff642b87fd0035 0x193a499c6670ddd 0x138c27849358f0a 0x127c24d8383126f)) (q (w 0x137c1c1493989e6 0x91c1b0493b89c6 0xc74490493d8c9a 0x122e24584949243) (w 0x1ae224ac4d109e1 0x250612a893f8cd6 0x5860b1801102c1 0x58e00a801902b9))))) (q (q (q (q (w 0x250e1b783710965 0x1b32362c7810d89 0x1a6c17089458cda 0x25263b6870c928f) (w 0x2536231894b8d2e 0x1a5a384c7810e11 0x2514171494f8cd2 0x1c4a4a2c2950d36)) (q (w 0x1fe400d49518cde 0x1d6c3c347f99082 0x255632786b912a7 0x19bc35e495784aa) (w 0x256638982550d7b 0xd8237bc9490ded 0x13641c1495b84e2 0x257e3bb877492bb))) (q (q (w 0x1a82336c66d0d35 0x25860da86d10ee2 0x208441d82710385 0x25964a6818492c7) (w 0x258e4b182751075 0xdd2402c8050385 0x6bc19e49678dca 0x70a490c921035a)) (q (w 0x199c35348219042 0x17c43154667836a 0xd7411f833c8d4f 0xcfc031833c92d3) (w 0xdb41b8847492d7 0x25be13c835c92db 0xccc4b8c92b0d8d 0x17c42ea497385c6)))) (q (q (q (w 0x25de3bb871892eb 0x25ee25489798e16 0x13b24bec94f0305 0x9e4466497f9276) (w 0x17c431349819076 0x261637c86989307 0x261e44a853f1121 0x2546367895108c5)) (q (w 0xd82364c8dd0d91 0x194c3e548dd84fa 0x123c31649898fa2 0x26360cf835e9317) (w 0x1a640c5498f8622 0x62a35cc6b90cd6 0x264e4158991929a 0x265645d840f113d))) (q (q (w 0x6a4cbc52d0a35 0x36a4ccc7f51052 0x1ae412a40db8592 0x26760d581e89337) (w 0x267e42f81350fcd 0x1a6c4d0c7250f11 0x268e482818a8d37 0x1d624d2c2a10679)) (q (w 0x1e043a1466b8cd6 0xd3410b83348eb3 0x6f40e08324934f 0x1d863b687609353) (w 0x23f43a149ab8daa 0xdc423648fd8aba 0x73c44f49ad86da 0x1ddc36349af908a)))))) (q (q (q (q (q (w 0xa2c19e49b18ebe 0x18724dac20f1367 0xb1c19f49b78ed2 0x26ee3b786589373) (w 0x26f60da80070d3e 0x1d7a4dfc2130432 0x26c416f475f8eee 0x27061dc80489363)) (q (w 0x196632d8659000d 0x196e33887430ab9 0x1872338c301124d 0x1ad23a1c2e111de) (w 0x1b4e36988ef8eee 0x20e2493c28306b9 0x1b6a4e1c867042e 0x178431f466f8cde))) (q (q (w 0x27160e7851c8db7 0x26da282c1b10a09 0x14b430e49b78a5a 0x27262ef864a938f) (w 0x180a26ac4d512b9 0x25f416f495d889e 0xd024bec30101c6 0x56425b49cb895e)) (q (w 0x273e3ad8746939b 0x157a4e8c2950665 0x1ddc3a249d3842e 0x19224ebc6c713ab) (w 0x10ba4ecc5750bbe 0xc3c1ae49db8892 0x277e2ba864c93bb 0xb723a2c8ef0e89)))) (q (q (q (w 0x114c32648ef839e 0xdbc1b884ba93c3 0x1bfe3b786fe93c7 0x134427649e58dca) (w 0x27a62bb864093cf 0x13b24f5c44509d9 0xe0c4f6c445088e 0x27c621184ba93df)) (q (w 0x1cc24f9c4eb08dd 0x133c27649f58eda 0x27e6267838293ef 0xe0a4fdc4cf0965) (w 0x2fc23749fd889a 0x27ce4f984b693ff 0x2806243848d0705 0xe0a364c6c904a1))) (q (q (w 0xa2c17a4a03893a 0x281e50084ec940b 0x1812504c4470705 0x282e313862d059e) (w 0x1862506c4cd13f1 0xa2c1a14a0f88fe 0x18ac104854c9423 0x273c2af4a138c4e)) (q (w 0x285e28985b0942b 0x286617781fd1339 0x1ed400d4a1b85ea 0x26ec37247b58f7e) (w 0xec372c375000e 0x47406880cd007e 0x246c1af49bb8236 0x168c2d08502943b))))) (q (q (q (q (w 0xa3414989bc943f 0x6de0db801a9443 0xd841af82010649 0x1e8c20088a29447) (w 0x289e15682f4944b 0xdf41c084a309e5 0x28ae187835e9453 0x1f82516c2050511)) (q (w 0x189a517c88d0282 0x108c2374a318a92 0x28d622985d29467 0x192a51bc41f096e) (w 0x8243154a3989a2 0xec42374a3b8c4e 0x2043cd4a3d88ea 0xfac25b4a3f9046))) (q (q (w 0x3940c34a418976 0x291615685dc9487 0x13c2523c7770d29 0x23c430c4a498342) (w 0x292e2f088f18c9e 0x129c526c9770f05 0xc1408e4a4f8c9e 0xf1c3724a51807a)) (q (w 0x24b419a4a538782 0x295e247846e94ab 0x12dc259806507b1 0xb7c4a7818a94b3) (w 0xb2c2e7860294b7 0x297e1f7859694bb 0x12a530c5770ab5 0xd7a025c02d076a)))) (q (q (q (w 0x291c38c4a638322 0x52c25588df148f 0x299e20486e494cb 0x29a6231845f01da) (w 0xe0a533c41114cd 0x280a535c49f0936 0x4dc2554a038932 0xd643164a6d878a)) (q (w 0x1d6c38e4a6f8b6e 0x158425387478e8e 0xb2c19e4a71878a 0x29d609a818694e7) (w 0x1a6e327869b0311 0x1c943b14a77811e 0x175253cc71f0b86 0xcfc4124a7b855a))) (q (q (w 0x29fe482818694fb 0x61c4a7c94f05bd 0x2a0e04189a29503 0x2a16230894b0315) (w 0x26724a6c94d030d 0x1e0c3274a8783f6 0x2a2e3ba87771513 0x1e44d14a8d8c7a)) (q (w 0x193c4d08710951f 0x237a548c4631343 0x2a2c31d4a93920a 0x1dd43bb8782952b) (w 0x1bbe37783748eeb 0x2a5e053820706c5 0x1cca54cc0f31521 0x145c4a9c64f12a6))))))) (q (q (q (q (q (q (w 0x2a7641a852d1537 0x1c4254fc5630ba5 0x1dd432047118e4a 0x114c27647758c9e) (w 0x6742794aa1889e 0x2a96337878a9547 0x1b3a553c64f066e 0xb7c3c586cf8dc6)) (q (w 0x3a41808aa98c9e 0x2ab61a687d69557 0x1dd2557c1370fad 0xd42374ab1869a) (w 0x113c2764ab388d6 0x2ade2b185dc956b 0xcca55ccaa1153d 0x1d6c3874abb869a))) (q (q (w 0x8241b14abd88c6 0x2b061418360957f 0x2092561c93b0c95 0x13b2562c34d067a) (w 0xe7c2354ac788ee 0x123c5094ac99566 0x2b3624784ec9597 0x1db438680e508c5)) (q (w 0xe343db864f0f0a 0x13b441584770942 0x194c1658607159a 0x11bc4154acf9076) (w 0x20d45678a9e95a3 0x16242c383ef1062 0x2a7e55c88290706 0xbb417780331339)))) (q (q (q (w 0x2a7e54f8ab69573 0x1cca3c3c7870c9d 0x167c54f4733957a 0x2ade0798186953f) (w 0x193a55ec3ef09d9 0x18723c4c7890ca6 0x2b4e1808acf91f2 0x2b562008a490f31)) (q (w 0x2b5256bc4010f31 0x27ba56cc83507de 0x2b6654f8ad91052 0x20a456c858713dd) (w 0x14b428b4587953e 0x2a7e4a4846093df 0x117a56cc30f05d9 0x1ba41ba4adb9342))) (q (q (w 0x2b7607982de8dd3 0x1eda56fc53f0c4d 0x208c1808ae1833e 0x2b962f8864695c7) (w 0x20a4573c48f1591 0x2bae0a5833695d3 0x194c41d893b15c9 0x6842794aed9052)) (q (w 0x2a64578c47715df 0x10043cc8831071a 0xf3c4fd4a99906a 0x2b92579c82d13f7) (w 0x153257ac83b09c6 0x5242554af783fe 0x10240788a6914a6 0x1c6422f84630822))))) (q (q (q (q (w 0x1db438687830eee 0xff43cc8af10f0a 0x20bc3f988270802 0x20c41c6883507b6) (w 0x161c41a8aed0c9e 0x29a60cb87988e1b 0x1f5c578c40109e2 0x20d438684bd098e)) (q (w 0x2ba441588290706 0x2bd4414838315e6 0x1c362c388290706 0x13d2574c14b0955) (w 0x1f5c534c40114d2 0xdd2579c4bd098e 0x13dc2e946ed8dda 0x1cc447485170bbe))) (q (q (w 0x1e143c0876d0ed2 0x2bd629686550efe 0x174c2ee82cb0c0d 0x2bd657a864e95f3) (w 0x20d457dc8390caa 0x24cc3554afd9062 0xc140ea893386ea 0x23a430e85190bd6)) (q (w 0x1e043b687690e62 0x2b4c327877f0f0a 0x195441787f3104e 0x2be427b88390a5a) (w 0x2bf41c483910c62 0x12443db8831106a 0xe0c1ed8ac908ee 0x2a6a1c4c70d1052)))) (q (q (q (w 0x20e42968655071a 0x2be427b8831106a 0xe24415870d0c62 0x11dc47c86148713) (w 0x24ec32385df1592 0x14b432a88290b0e 0x20c441a870d1072 0x2bea398c3891076)) (q (w 0x20ac49d838d158e 0x20c41c4883b0e62 0xe2641a870d1052 0x145c28e81f10a79) (w 0xe262cc838883e3 0x106c386c9e506e9 0x1c7e392871e8e63 0x20a450185991425))) (q (q (w 0x1c961c485f30702 0x193a3bfc15b0975 0x23ec41a4781954a 0x279654e88308f0b) (w 0xe223c2c7851061 0x121c1c44a9b9542 0x20d41c68af4954b 0x20ac23b88310b32)) (q (w 0x2a963928839154a 0x20c4415838d1539 0x16642e984f71072 0x2a6c39288291592) (w 0x121c5644a9b954a 0x2a963c08332953b 0x2bd641889ef1069 0x17dc57dc4df0c8d)))))) (q (q (q (q (q (w 0x279257ec6511076 0x2a6a4f2c831071a 0xe24392883915fa 0x11dc27943898b0e) (w 0x193c52684a88e4b 0x13ca54dc141149b 0xd7257ec4f1089a 0x24ec3234aff8412)) (q (w 0xe262cf83889603 0x4dc2544b0393da 0x193c3c187770e32 0x1e0e23b87848e33) (w 0xbbc17a81fd03d1 0x208c2cc8a9883d3 0x2c06180c903d2 0x20a43fa8b03085a))) (q (q (w 0x1c620f4c82b0712 0x1e1627287d7097a 0x62404181a10f31 0x12f420387188feb) (w 0x10741c184e50fae 0xe2441681e91052 0x2a66041818883d3 0x2b5441a4b03826e)) (q (w 0x7a62cc81e915ab 0xe344fb847715b5 0x107c415838315b7 0x101c41481e90846) (w 0x20e20f4c8310712 0x7a4576caed0caa 0x7a62c38599106a 0x14122c3c3130c55)))) (q (q (q (w 0x2f406d450586e6 0x140e0d8850281b7 0x79a15cc1af0571 0xdc421641e78356) (w 0xe861b683a0885b 0xada1cec36d0739 0xdc421842b7835e 0x8b60d6822c8863)) (q (w 0x10aa1ebc36f07ad 0xdc4217442b86e2 0x10ce1b88432885f 0xad21cfc36d073d) (w 0x6bc15942b5835e 0x8be0d6822e8567 0xf521ecc36f07b1 0x6bc48d43d586de))) (q (q (w 0x276e1b889da9237 0x23a250fc1b1143d 0x142429d48e98caa 0xe561b283948a77) (w 0x87a1e6c3670799 0x142429e421f834a 0x17be28685ee8a7b 0xa7214fc1a7053d)) (q (w 0x69c14d429d834e 0x7560d181d48537 0x106a2c1c50b0b05 0xda420b441b86d2) (w 0x10661b48418882f 0x76210ec1a50439 0x68c0eb41d98346 0x13f60d484fc83af))))) (q (q (q (q (w 0x13fa27dc1a909f5 0x195413544ff8352 0x28760d78a1c84d7 0x26fa35fc1a70d7d) (w 0xd9c52949bf834a 0x299e1b48a6694a7 0x1a331c663000d 0x197400346658cca)) (q (w 0x197e32f80068cbb 0xa2003c661000d 0x19d401446618ce6 0x19ce33c805a8053) (w 0x2e202dc67700b5 0x1a0c05c46758d02 0x19de34f81b48173 0x6d233cc6a10369))) (q (q (w 0x1a940da46818d46 0x7e635681f8836b 0xdd2341c6e706e9 0x1c1c22143758dd6) (w 0x193e3c5864e8887 0x195a34fc78d0cad 0x1e4432b46a18f1e 0x1a3e3bb868e8caf)) (q (w 0x19d202dc77700b5 0x1db434546758eee 0x19863b686608d17 0x19f205cc76d0171) (w 0x1d6c339467d8eb6 0x1a4637186908ce7 0x7e2014c6e30051 0x1dbc39341f98dc6)))) (q (q (q (w 0x1a963b786ae8d47 0x19e232ec7710cb9 0x1dc434146798ee2 0x1ab63b3873c8d07) (w 0x1ba232fc7670cbd 0x1d4400346af8ece 0x1a063a88680800f 0x1bd21bac75106e9)) (q (w 0x1c8c38146e38e46 0x198e39186628dcf 0x1aaa374c7230dd9 0x1b8436f46ab8dc2) (w 0x199637086648dbf 0x6a0d5c1ab0035 0x6c400d41bb8376 0x6b60d6801a8363))) (q (q (w 0x6a0d7c1af0035 0x203400d41b98372 0x1bae40c801a8dc3 0x6a376c8150035) (w 0x207400d46f58faa 0x1c1e408801a8e07 0x70a00dc7970035 0x4c0e1400d801a)) (q (w 0x5e00b81c28027 0x13f20e1c8010385 0xdac27d44fd86d6 0x13fe1b584fe89f7) (w 0x13ea27ec50709f9 0x141c27f44fb8a0e 0x1c8e1b9850289ff 0x6c2393c44914b9)))))))) (q (q (q (q (q (q (q (w 0x21dc37041b186e6 0x1bae44186ea8dc3 0x1bd2376c87f0dd9 0x221c38146f58fbe) (w 0x1c1e43d87068e07 0x1ba200dc79f0035 0x208a39ec47d08f2 0x6041fb42f185e2)) (q (w 0x252437c84ad08ca 0x2a2449a878712ee 0x7a62cf81e88ea3 0x2aea3adc92b0665) (w 0x140c2e947678282 0x2a843b6c1e91052 0xe0c4f688290706 0x2ad42e9476f9052))) (q (q (w 0x4c00681ae8ee3 0x1e2e0a58a428eef 0x139427881930f6e 0x19b449587670fae) (w 0x13c23c6c9031512 0x1d9c3eb878f89ca 0x13c23c8ca891256 0x38c5544797897a)) (q (w 0xab441183010fab 0x24dc41d48018516 0x1edc40088250f22 0xa2c41684f30922) (w 0x1e461c080c9085a 0x1e16203878509d9 0x1f564118ae30fa9 0x52c400c3c50959)))) (q (q (q (w 0x1f541568825101b 0x1edc14589030e3e 0x10b43c887850922 0x20a428185d50192) (w 0x1dbc1c081e91066 0x1e163b68407105a 0x139425481410fad 0x1e1441c4791897a)) (q (w 0x1f564bb8a888f0b 0x12f4408c3c5149d 0x7a4419840709da 0x3a450d8822902b) (w 0x324481871108c2 0x10b43db800b0186 0x11dc24784a11056 0x1e143b68407102a))) (q (q (w 0x1db6416876f0702 0x20ec41a858d1601 0x1e1641486510caa 0x208c071808314b5) (w 0x67c18987990f6e 0xbdc279828b0342 0x17543c288390c56 0x1db40f488290a06)) (q (w 0x3242ea48158ede 0x20542478819885a 0x1db42e987851072 0x1dbc1c088290a06) (w 0x138c276476d83d2 0x20a4281838115f2 0x19323c2c1e90ede 0x138c3c188158b1a))))) (q (q (q (q (w 0xe04414850315f2 0x20e42ef81e90ede 0x23ca3c1c76d0f0a 0xd723c2c5330a6a) (w 0x29bc2dc881d8c42 0x2a2c31d8577106a 0x177c41984bd07de 0x1db43c185f11076)) (q (w 0x13b43b784f303d2 0xf2c2be855a949f 0xe2c3748a67036a 0x7bc17c81d30a2a) (w 0x2aa417184630812 0xab441180e908c2 0x20944ea87110d9e 0x1e3454489030c9e))) (q (q (w 0x123c250882b0f6e 0x17741458a4f08ee 0x140c3f98827105e 0x1dbc1ed88311052) (w 0x20ec0f48833105a 0x1e0e3b687830be2 0x1f5c1a68a8b0c7d 0x293e25e84e50f1b)) (q (w 0x12f42728aad0c7d 0x29be031822c94bb 0x181c19f833d0382 0x30c50d4aa19276) (w 0x57c19f4aad8016 0x2c06063833e9577 0x2092550c8291541 0x24ec41d8aa1149e)))) (q (q (q (w 0x177c0f483811052 0x1db43c184ed0b9e 0x238c2544a4f8ede 0x101c4168a8912ee) (w 0x1c5c3c84b05897a 0x2c144128a5d0ee6 0x297641d8407105a 0x13b2582c32d0abd)) (q (w 0x1dbc52785f114ba 0x1db43c185cf0bbe 0xe040f48aa0949f 0xbbc5714a5d8b9e) (w 0x23b43b4861905ee 0x11dc580842d08ce 0x173c1c08a5d09e2 0x177c52788390f06))) (q (q (w 0x203252ec76f0eda 0x20942038a8912ee 0x7a4419882d14ba 0x2ab4411480d8f06) (w 0x240c388846101d2 0x1284415842d0f6e 0x293c23b880d091e 0xe043c184070b9e)) (q (w 0x20523c1c76d0ede 0x20ec41a880d89c6 0x293e41c86510caa 0x291c5214a5d8ede) (w 0x67c3db813714da 0x13943eb84bd09e6 0x2c1e275835e9543 0x2a865508b098c46)))))) (q (q (q (q (q (w 0x1edc07180831325 0x13b40cf879908ee 0xe3455084f11492 0x29144118ae71056) (w 0x20a428188311066 0x2b42550c76f03d2 0x2b4653a8a4301ba 0xcd425585570c85)) (q (w 0x2c2e495897712be 0x13cc0cf8ad10f6d 0xd3458586951612 0x12f427287d70282) (w 0x209441d85df1066 0xd34585869495a3 0x1f5c0a58a43098e 0x20ac0cf81990f6e))) (q (q (w 0x20945688acd09e2 0x29742f8883b1542 0x177c3b781e91066 0x2b4652381889543) (w 0x1f5c3cc81370106 0x12f427281a1094e 0x123c56683c509e6 0x20b41c08b01085a)) (q (w 0x1b0a586c4071066 0x38c070829d0cc6 0x1edc53280ab0582 0x209c279819f02de) (w 0x155c58481410fe6 0x1d9c19a86430436 0xd34348866f0ee6 0x1f5c39087170282)))) (q (q (q (w 0x20b425e84e50f22 0x20ec20385df1066 0x2c2c38584608157 0x52c07284c7069a) (w 0x66423b87b70fae 0x13c4276882b033e 0x2c3441280ab159a 0x173c52785f11076)) (q (w 0x177c3c18aa1080e 0x7a441985bb0eda 0x2be2055c82d0ede 0x19b4521429d8c9a) (w 0x20ac3db82c19206 0x13b414e8acd0942 0x2904259812f07da 0x133c1c088290a06))) (q (q (w 0x1db609a8332853b 0x2b6a3c1c38d08bd 0x20c4211882b080e 0x7a43b780ab053a) (w 0x1e460728460853b 0x297414e4a4f9342 0x9f4141800c94bb 0x6bc57688350b72)) (q (w 0x17d430f83d107da 0x174c2ee84b3018a 0x62a550c8291482 0x1e640728adb8106) (w 0x1c4c34e8a491613 0x1edc55084070f22 0x2b3423b84a11056 0x140c14e8a5d09da))))) (q (q (q (q (w 0x2ac26781e91052 0x1d6c34a40ab8ede 0x1bde37b83f6853b 0x17723adc4471469) (w 0x20e23b7c5d50892 0x17dc2f9883b0ca2 0xfdc4c28188946b 0x1f5c041813714bb)) (q (w 0x2a860d081990f32 0x2984585c59b1069 0xf143c389cf161b 0x20cc41684f71076) (w 0x2c3e26684df0eb6 0x15d457d8b0d1075 0x13dc3c389cf0ab6 0x29644168ab5078a))) (q (q (w 0x20a41c18b0f1066 0x1e1a55ac1e90156 0x20cc41a8a61139e 0x2c3c55a877095f7) (w 0x7a405588290706 0x20a41c18b0f13d6 0x2b7a3b8c1e90156 0xe1c3724ab58be6)) (q (w 0x1f545364b0d871e 0x2c462638a6c961f 0x2c3a589c1a115ad 0x30c2164b15898e) (w 0x1e640728a82962f 0x1f5c2728af09633 0x2bc64198835162a 0x13f458ac6650e55)))) (q (q (q (w 0x13940cb84f09637 0x2c7e17b835e963b 0xab441180e91552 0x2bc43b84b218516) (w 0x344cc41e983d2 0x175a4ccc013002e 0x166c0f44af1880e 0xc0447841e98156)) (q (w 0x1e642008b0a9647 0x2ac2718b259492 0x7a63b881e91076 0x1edc3eb81371485) (w 0x192a593c19f0332 0x15dc3ba4b298be2 0x2a7a3bac833106a 0xd7254fc69708fe))) (q (q (w 0x2c940554b2b85ee 0x101c2304b25899e 0x7a4592882c965b 0xfc42ad41e98ee2) (w 0x4bc20384b68ee3 0x1c440728a4308c2 0xcfa592c9030cda 0x11dc5924b2f855a)) (q (w 0x12843db84cf09da 0x2cc62678acc964b 0x20e2599c39b08e9 0x194c3288835156a) (w 0x2cd622684df1076 0x20d441c84991569 0x192a59bc6530ca2 0x2cdc41d8a35166a))))))) (q (q (q (q (q (q (w 0x2ac0f488290706 0xfbc5768b0a946b 0x28d60f48a350156 0x20ea576c6551615) (w 0x2bb441c86531652 0x2c2c0f48a350156 0x9941b040ab8156 0x28d620a8a5283d3)) (q (w 0x12a2576cac91055 0x25e4230492f925e 0x103c23f80e50952 0x67c3db813715da) (w 0x13cc0558837088e 0x133441684e10fae 0xe0c2268839097a 0x2c4c2794aed9052))) (q (q (w 0x1134589c8351617 0x1c6259ac8290706 0x166c59a4719881e 0x11345094aed95da) (w 0x2bb4414838308a6 0x1edc09b82c0966b 0x2ce63eb8b37833e 0x2ce4415852108d5)) (q (w 0x113459a862709e6 0x20b42708453088e 0x2bb44148383099a 0x129c38f87348a43) (w 0x1cd61e2838d0a2e 0x20dc38c8ae71055 0x20b422384bd0156 0x2b7c27087d7099a)))) (q (q (q (w 0xe0c229844d0a42 0x2662290caed1052 0x18fa576c319063e 0x24be1a68141125e) (w 0x12a259ac6f907ed 0x2ce631f87670b7e 0x117a59dc52109d9 0x3c41fa8a5308fa)) (q (w 0x19b453f818901da 0x25dc25689030e22 0x252c0c24b3d9512 0x2a0614a8a80967f) (w 0x12b25a0c52109e9 0x3742394b4392ee 0x2c9c0728a9e968b 0x2a7e0cf87b7081e))) (q (q (w 0x1edc527c477149d 0x11fc0728a84968f 0x20ac2078a4e9693 0x2a22527c0ab106e) (w 0x293c3db4b439686 0xe0c5a084870936 0x20c34d4a4f9052 0x6643eb81371683)) (q (w 0x156c4e7870e9697 0xf141c684f908be 0x2a7c4154b4d881e 0xe0c5278b3b090e) (w 0x2ac41b88391052 0xe340418964949f 0x2a7e2cd883092cb 0x1edc23f80e512ca))))) (q (q (q (q (w 0x20c5a44b4f833e 0x2d4e0cf8b518f6e 0x2d5625b812f0581 0x13c40d08b4f0f31) (w 0x1eda5a7c4b7025e 0x111424d882b16aa 0x293c4168b3b090e 0x126e29088290706)) (q (w 0x1f5c290c1351531 0x293e0d081990f32 0x24ba5aac64f0d3a 0x15fc479492f898e) (w 0x126459d4b578b02 0x126e24d88290706 0x11ba59dc0e51345 0x50459c4b59880e))) (q (q (w 0x131c2544b39898e 0x3245564b5b826e 0x2c0e5818798955b 0x2d7632781a10d3a) (w 0x2a24419897714d9 0x13945ae87d696bf 0x1e625aec82d0936 0x2d460cb819316a2)) (q (w 0x2cf44bb84c10951 0x13b259ec1371512 0xcfa5aec4f316ba 0x1d8438d4b618516) (w 0x29e653c84a696c7 0x11d25b2c31114c5 0x2c7c5254b678062 0x20e4055883708ee)))) (q (q (q (w 0x20ec49b849a96d3 0xd7a49bcb5d16d2 0x1e41fb4b698622 0x1c36386841896d7) (w 0x1d3a5b6c4071021 0x50453e4b6f8cce 0xe145b54a7d825e 0x2dc62bb863a96d7)) (q (w 0x11cc23580c30861 0x2dd6143836096e7 0xe3c231801f07ed 0x2de62fc85d496ef) (w 0x117c23180b30835 0x2df61f683d896f7 0x1c041c483a306e9 0x20bc22f8b7b080e))) (q (q (w 0xd825bdc837104e 0xa1c1b14b7f832a 0x4bc1f981889703 0x2cce07e8b329707) (w 0xf7e1f483df0ab5 0x11aa356c6ad0e95 0x17845b8474b872e 0x192c2e7833e970b)) (q (w 0x8ac0a98340970f 0x12e4063842e9713 0x20ac5a78ad49717 0x134c3c64ad59072) (w 0x1e3641c85e1097a 0x13c40d08b530f31 0x2b54203882b1072 0x1e3641d88370f1a)))))) (q (q (q (q (q (w 0x20b42078b5109e1 0x24bc3eb88391056 0x20b4207883b0bc2 0x18fa497c8391056) (w 0x257c2e384a90656 0x24d4544876112ee 0x20b4207892f097a 0x20dc2f0882b0f1a)) (q (w 0x13c23c6c8391076 0x10bc259492f96aa 0x2d3e0cc84f095ab 0x185a3c6c78d1049) (w 0x293c2784b518b56 0xa2c2aa833096ab 0xe3429a85d50a2e 0x199c2cd88310a06))) (q (q (w 0x177c2f685eb0dde 0x190431f857d0af6 0x2a2433789f512be 0x1664419864f126a) (w 0x1fcc413882f1052 0x2ac1d1882b1072 0x134c3eb834d097a 0x209441d878d125e)) (q (w 0x13fc2cf89e48aab 0x17ac3748729171b 0x257c320863f0afe 0x20d43ba85531512) (w 0x134c3eb834d0aaa 0x209c417892f097a 0x2094415883b1072 0x1e3405583a30b76)))) (q (q (q (w 0x166c2818af88aab 0x2d5425e8811080e 0x20a42aa882d104a 0x1a743c680ab06fe) (w 0x24be2cc88330c9e 0x1cf25aac40715f1 0x101c22f84a70782 0x13dc27f872915f2)) (q (w 0x167c41889e5071a 0x20e4413882f0aa6 0x2ac1bf85bb1056 0x25242aa882d0f1a) (w 0x24bc5448977126a 0x15dc58284aa8e7b 0x1cf44198775078a 0x155441688251076))) (q (q (w 0x20d454489d512ee 0x154c5c6473d925e 0x24bc2dd882b1072 0x20bc25f86e90e52) (w 0x20ec39e84c3104e 0x2ac1d18555105a 0x13dc5aa473d8f1a 0x52c1e28a61095a)) (q (w 0x25dc4ea873d1066 0x20b449788351512 0x1e34055837f0aaa 0x23c22aac83b104a) (w 0x13cc1af847705ee 0x68458487b68e7b 0x1784415873d033e 0x1a7441d8839106e))))) (q (q (q (q (w 0x3c452947758c9e 0x24be203845e8f1b 0x20c4281838d15f2 0x20ac41484770b36) (w 0x11fc5704b0586fe 0xe3457c840708be 0x13cc2cd88310a06 0x166449a8949160a)) (q (w 0xdfc41588391052 0x2c02570c7750156 0x68458c4b058192 0x127c58cc7b71613) (w 0x13c4276882b16ab 0x29ba5c6c7750156 0xd845c7c33f047e 0x2dea590cb21067a))) (q (q (w 0x167c418838d07f2 0x1edc39e85eb1642 0x20e42798477093e 0x25242aa882b1076) (w 0x16ec5708835126a 0x1cf625287750156 0x20ac39e819f1631 0x2c842cf88308e7b)) (q (w 0x127c30e87b70a5a 0x24d4472883508ee 0xd7c17b84f30156 0x2b842aa882b1072) (w 0x1cf427481990eea 0x2ac1bf837d171a 0x8941a045558eea 0x1dd624684f28e7b)))) (q (q (q (w 0xe5c5b94937926e 0x12342764ae186fe 0x2aa590c0ab1633 0x3745ac4b7b8eea) (w 0xe141cb8af496b3 0x108c57c846b09ee 0x2d7257ac37f1072 0x171a4fbc49b13ee)) (q (w 0x2e3625b8b5d880e 0x2a64177812f0516 0x19b406e82f715c6 0x240c4d18a4b0ec2) (w 0x20ec41b85e1126a 0x2b8e27880831072 0x1e645718b4b1059 0x27dc23b84f11492))) (q (q (w 0x133c275893695c7 0x155424d89f715c6 0x11bc1458b5c926f 0x2a64412812f067e) (w 0x1d8433680dd149e 0x20c49a89031346 0x123427981a10f32 0x20dc2f08555126e)) (q (w 0x2dec49bc8391076 0x166457a49f78aaa 0x140c0c5869713ea 0x11ac237839701ba) (w 0x2c84274842315f2 0x6640d087990106 0xdf41bf848d13ee 0x20a42aa89370156))))))))) (q (q (q (q (q (q (q (q (w 0x1c643ba882a8aab 0x139c26887d7105a 0x20a427884bd1276 0x1fd238cc8370aaa) (w 0x12e4481812f0cda 0x1c642aa864d07da 0x1f5c0d08b028feb 0x20b4481866d0332)) (q (w 0x1fd638c849b0fea 0x4406383d90971 0x13b249bca59085e 0x20ac3fa871916aa) (w 0x2c3a3fac7f51632 0x20b427387d7097a 0x27de2aa87f509a2 0x103420a80e114a5))) (q (q (w 0x4dc25484ab030e 0x1fcc417819d0f6e 0x19b438f8a4f95ae 0x20cc2cc88351206) (w 0xe8c3eb882d13ee 0x12f449d84e709a2 0x155441487190fea 0x16645af4719906e)) (q (w 0x20b427387d7097a 0x1fd62aa84f109a2 0xc0407386ab03a9 0x146c231872b060a) (w 0x14b41c684ff0c3a 0x154c2cf883113ca 0x252438c85bb1072 0x20d449a88e513ea)))) (q (q (q (w 0xfe409f8a6681cf 0xf144088b770956 0x20ac3db80e71066 0x13cc23b848d093e) (w 0x1e1c4a489770df2 0x1fcc41789351512 0x139c3eb84bd0746 0x2ac27884d1105a)) (q (w 0x1fd441a85550e32 0x4fe15682ec81cf 0x39a0eacad71069 0x1edc246882b1612) (w 0x1c6405584ed093e 0x29fc3c684aa8d57 0x2cf409b84090822 0x1fcc4178a8912ee))) (q (q (w 0x1f5c25e83a31072 0x1aac268882d09ce 0x1c662aa87190156 0x4dc53f8b590951) (w 0x13ac25e8a8912ee 0x134441684e70fae 0x20ac2aa80e70d56 0x135c1c140e78e32)) (q (w 0xe6423944d789b6 0x1556189835c89b7 0xbd417982c70571 0x124c24483828d57) (w 0x1c6619083628913 0x282a3c6c4531415 0x12ca3f9c37f0a8a 0x162c32647f59716))))) (q (q (q (q (w 0x27de190862c93cb 0x18a256bc151096d 0x192a571c5fd061a 0x31415b4af58bfa) (w 0x159c581c33d0682 0x2c3e2cf85049613 0x133c24d87f31625 0x2c4e073882d09da)) (q (w 0x1a9633b86a50439 0x2c6649a87610b85 0x2c4e41689e71625 0x20b44148b251405) (w 0x39c589848f1056 0x2c860978a7e9627 0x126a592c3150c59 0x13ca59ec37f0702))) (q (q (w 0x2c4c481866d164e 0x2d2e25e84ec964f 0x2b2c2a681bf0c09 0x2dcc1d985990b3e) (w 0x1294593882b1416 0x2c9e59e80e71626 0x24ec5aac5890c99 0x208a5afc8290936)) (q (w 0xc345bbc7b701d2 0xc6e2fe862b0636 0x162c24d85491331 0xb6c178449b8b12) (w 0x177c31085c70516 0x15ca178c1c501ba 0x2664253891d077e 0xbc43238a3b097a)))) (q (q (q (w 0x146c207831b0936 0xc8c5bb42f18a56 0x29f43eb4315862a 0x279425e84e70952) (w 0x171c14583151332 0xc6c313862d0bbe 0x1d8423282f1081e 0x24d4388871f13ea)) (q (w 0x20c4282838d1206 0x20dc589840f0b3e 0x2b32178cb2701ce 0x293c3eb43159276) (w 0x2b3427984bd09ce 0x19b438f8b5f0746 0x20ac41b8b131206 0x166441a80e705e2))) (q (q (w 0x2b844bf42f1964e 0x20442de863a8637 0x23b457d877315e6 0x15dc58983c5106e) (w 0x14fc1788833106a 0x20ec59e80e71416 0xe345b9882a8647 0x14ac505449b870a)) (q (w 0x24d44fa849b0a2e 0x1294191883109f2 0x2c4c1788833106e 0x2aba191cb3d01ce) (w 0x204425684bd14d2 0x166c41a871f081e 0x2c4c1e288371206 0xc52282c2f11066)))))) (q (q (q (q (q (w 0x1294282882b15c2 0x39c1918b131052 0x7c43568582862b 0xeb41f385a90472) (w 0x275428b855b0ac2 0x126c49a8a8913ea 0x18c418a883109f2 0x20cc1e28b3d0646)) (q (w 0x39c304882f05e2 0xbc641b8b13094a 0x1e0a18ac40d1469 0x12845a34323881e) (w 0x39c247882b081e 0xbc6589883705e2 0x11aa1d6c9a10645 0xcf21c4c3890766))) (q (q (w 0x177224dc2ad044a 0x38c0c345058852 0xfbc1f684b28b7b 0x1ab626c8ae48c8f) (w 0x12224bfc0dd08e9 0x174a4d0c4230c8e 0x2684356492f925e 0xfc428b46ad8912)) (q (w 0x28d62c786489343 0x2c2a40cc8190ba5 0x39c17880ab093a 0x29a61568ab8949f) (w 0x18ec2ba83590b71 0x177c27988ed0ee6 0x20d42a286270c5a 0xbc4055849d149e)))) (q (q (q (w 0x12745a5883b01ce 0x293e07382f10156 0x127452785f10b0d 0x29f607382f10156) (w 0x504412856f0685 0xa2c25485d5025e 0x208c4818aa90e3e 0x11cc20380dd14fa)) (q (w 0x18ac17b83b30712 0x134441684e70fae 0x12742f8862709da 0x293c07382f10156) (w 0x13fc35186768713 0xe2459b882a904b 0x20b427387d709e6 0x2ac24e84ed09a2))) (q (q (w 0x169452780e705e2 0x17c431385410a8a 0xbc4055849d149e 0x127427684bd01ce) (w 0x39e07382f10156 0x1532178c34d1671 0x4bc0c44389840a 0x29f627c8516949f)) (q (w 0x2abe1bf85fb1425 0x1922572c5fb0705 0x2d541c14af38b16 0x14d40e5851895f7) (w 0x2c9e079818a9627 0x27f259bc31306bd 0x3745964b3987d6 0x109c07d846e965b))))) (q (q (q (q (w 0x2d1e17385d8967b 0x6325aac2831331 0x52c2558b5f948e 0x28261f58a0896ef) (w 0x189a360c6c10535 0x37453f4b7b8a82 0x2b5e2148ad69717 0x16525c8c4450861)) (q (w 0x103c2304b938702 0x2e5e207845e972b 0x2a16072840f1509 0x11924dbc8ed136d) (w 0x24a419a4b9992f2 0x2bee49d8afa9253 0x20525cdc28b05d9 0x17f43154b9d9276))) (q (q (w 0x192c2c68ae4973f 0x2b9641485450c9a 0x2bb44cc85fd0c51 0xd724ccc27d0506) (w 0x16e44cc858f15da 0x127449d4ba19332 0x2e9627984f11747 0x296a5d3c0831509)) (q (w 0x17e43254ba981c6 0x2eb62fc86489757 0x13e4319863714f1 0x20ac41b840f169a) (w 0x11dc24e848f0156 0x18de1e286511072 0x4dc5a6cad11621 0x1f5c5d8c083175f)))) (q (q (q (w 0x13cc0d081990f32 0x166441888330c6e 0x39c32988350b36 0x6845d387988c6f) (w 0x2ac41587b7106e 0x2e9424e848f0942 0x11dc31b883b1052 0x2ed640a8a009767)) (q (w 0x13c4550838d1056 0x20e432a88351052 0x182c53c4aa181ce 0xf1427c840f0e6a) (w 0x16e413e8b548c17 0x20dc40c85f90c8a 0x12341db882b0c16 0x2a8425e84df1276))) (q (q (w 0x20c44198503078a 0x195441a859b0b32 0x20ec4148bb31072 0x140e41680e70c6e) (w 0x26642dc460b9616 0x20d42a286270c8a 0x13b4414893b0c16 0x20b431b883b0a06)) (q (w 0x4dc5688a6c8c17 0x20cc550c0831333 0x20d40d085990f32 0x1f5c30588390caa) (w 0x13cc27684bd09ce 0x20b431b883b0a06 0x2b945d0450381ce 0xe0c2228a588c17))))))) (q (q (q (q (q (q (w 0x2a7a31bc58d0b0a 0x20c0728993071a 0x292441587b70f32 0x280c24784a1099e) (w 0x194c32888351072 0x7524c9c4771052 0x134427881a10c16 0x39c28189931076)) (q (w 0x20a431b864c8c17 0x101c5a9463789a2 0x12342cc8a591056 0x6843cc863706fa) (w 0x182c41c8655106a 0x20ec268882909e2 0x182e28180e71326 0x2b1434a895f0c85))) (q (q (w 0x15d4121818b0516 0x208c2dc80e314b6 0xbdc1898aed06b2 0x20c313862d0bbe) (w 0x6840cf87990f6e 0x194441a88390a8a 0x20ec1c187d70ca6 0x134426684d3099e)) (q (w 0x20a427684f3097a 0x39e305850301ce 0x1922281c31f0c59 0xb3c3244637848e) (w 0x264e132835c9047 0x18a454fc44f0c09 0x17b42f58b56958b 0x2bb60a084a895cb)))) (q (q (q (w 0xd02585c5cd0ae5 0x10044264b53844e 0x2e86107825296ab 0x1e6a5d9c49108e5) (w 0x8a41a14bb78802 0x2eee03181ac9773 0x2d5a5dec34d0c81 0x198a5dfc5370a72)) (q (w 0xe0a5e0c1450292 0x13b45e1c4e509c2 0x5c00987f8978b 0x2f2626f864c978f) (w 0x174a5e3c00d178d 0x25ea5e5c44f088a 0x27e24bdcb97081e 0x3944c849f9889a))) (q (q (w 0x2c5e2228b169323 0xc8e1c686f70645 0x1bde140831d06c5 0xd825cbc31706bd) (w 0xac419f4bcd84f6 0x294101804a979f 0x91c326404b8142 0x1fe448785048143)) (q (w 0x17d42ea45059082 0xc42394bd18552 0xd04062833c97a7 0x2f5e5db884c97ab) (w 0x9525ecc1370311 0x1e343134bdb838a 0x2f7614a85c48f1b 0xada5edc6bd17b5))))) (q (q (q (q (w 0x1af41294bdf8596 0xe0c22684b697c3 0x2e465c8847297c7 0xaca5f2c0c1035d) (w 0x2f9e2ee85d30596 0x11bc5f4c3b1073d 0x2fb62128beb88ea 0x17725f7c4230bb9)) (q (w 0x2fc621185d30596 0x108c5f882b30bb9 0x2f8e5208be297e7 0x157a369c6d30669) (w 0xe5c1c14bf58e8a 0x7f415c82ee97ef 0x2fe6355899d037e 0x2fee0e881c91379))) (q (q (w 0x1e725fec4f90b85 0xa542e34bff84da 0xb8c1078a109803 0x1d7c2e34a1184a2) (w 0x301635e82509807 0x1922603c29505b9 0x141c4de4c098596 0x9f41ae4c0b86d6)) (q (w 0xedc1d98472981b 0x30460428254981f 0x1a6121824900d1 0x11d4237803117d1) (w 0x159c39386488493 0x2f8a5f4c341067e 0x25b423a846f072e 0x304e1cb847297c7)))) (q (q (q (w 0xd7432482470b29 0xcc40e28b9a982b 0x2e6e35e866f04a2 0x10ba60bc0cf023d) (w 0xd1c1984c19888e 0x164c3264c1b851a 0x307e1a789be983b 0x18f2502c1c51409)) (q (w 0x1b44de4c218aee 0x3340b74c2380d6 0x13e42e2413b8276 0x309e2c48648984b) (w 0x19242b389cb0c95 0xedc40c86291236 0x309c1b883830912 0x17c42ea85d30192))) (q (q (w 0x2bcc3bb49cb9796 0x272c3158a3b058e 0x17542e983710192 0x10043ce49cb8be2) (w 0x30a635c8256984f 0x12e2615c0e31345 0x255412b4c2d899e 0x30be04789a292ab)) (q (w 0x73c4ab4c3181c6 0x30d61c689909867 0x1ee261bc0f308c1 0x30b261ac849186a) (w 0xc7c00643cf879e 0x182e477860a985b 0x23be43181350fd5 0xfda61cc0f314b5)))))) (q (q (q (q (q (w 0x1aca61dc8b9071a 0x1baa61ec21d0cc6 0x32375c013001a 0x1dda61fc27504e2) (w 0x1ff2620c27504e2 0x218a3fec013001a 0x5c3fe4c438802 0x12bc22384308ffb)) (q (w 0x19242298602988b 0x2442624c64d188f 0x2792625c5d50ede 0x10b24f2c58b188e) (w 0x27843014c47888e 0x313648e824313c3 0x8b41f7859d0b29 0x313e48e864b0c92))) (q (q (w 0x1802628c2c70679 0x1004376460193c2 0x314e50f85d493c3 0x3156566898309d1) (w 0x218a62bcc0f0a9d 0x168c5f54c59984e 0x317639584fc98b7 0x28042794c5f8cce)) (q (w 0x2faa631c78f18c3 0x29041ec4c65884e 0x2cd438e4c678976 0xbd259ac4a7070a) (w 0xc646164c6983c2 0x26e415b833e985b 0x31b62f088c298d7 0x31be3d785e10f55)))) (q (q (q (w 0x1c8a638c5b50c91 0x1922639c5990b36 0x13e44244c758be2 0xf1c1e08a6698ef) (w 0x31ee1f7859498f3 0x31f632586490452 0xd7a63fc2cf18a2 0x177c5784c8198a2)) (q (w 0x1e9c20088c095e3 0x1e5420087ea9907 0xdf41bf84e8990b 0xd8a644c4f1190f) (w 0x31c2eb4c8b863e 0x31ec3254c8d979e 0x323e1678c7b8c92 0x311a63fcc7f06bd))) (q (q (w 0x2acc07f4c47895e 0xedc57b4c9188de 0x18b2649c6290c56 0x1814227837f15ee) (w 0x18c19f4c959926 0x16c264bc2cb14e6 0x1940ae4c998a5a 0x16e42cd854e9937)) (q (w 0x327e2fe8648993b 0x32866288a6f1371 0x1922651c31f06b9 0xd642794ca58b0a) (w 0x32a61e284aa994f 0x10c45b9800b073d 0x32b610b855c9957 0xfe01f803d11e5))))) (q (q (q (q (w 0x28c0ca805f00ed 0x1de1be83b5014e 0xbb2051c19f09e5 0x23dc3c34caf8626) (w 0x11fc3dd48f789f2 0x11fc3dc4cb190ce 0x11fc3814cb390a2 0xc4c3164cb58f6a)) (q (w 0x32e61878362996f 0x32415c4cbb84ea 0x32fe1e288c6997b 0x330623583b31591) (w 0xae2661c27106b9 0x331617982ed0182 0x2632663ca6b09e5 0x5c3834cc98642))) (q (q (w 0xc7c18c8c2d0026 0x11ac1d9862c9997 0xd041138be4999b 0x9f45e34ccf867e) (w 0x4d43ec4cd18506 0x335626984f099a7 0x2f6266bc4e5198d 0x12344fc4cd9920a)) (q (w 0x287e1b98a1e99b7 0x3112233c467162d 0x6445cb4b17818e 0x1bde0cd86f6972f) (w 0x282259cc36f1671 0x5c3bb4a0986e2 0x1b6e32886da8eef 0x31a24f4c65313d1)))) (q (q (q (w 0x6a46054c4581fa 0x27960e089e49817 0x2962249c4931999 0xda43864a599286) (w 0x30f60d28c3c8e1b 0x23ea634c1c118fd 0x194452548fb8caa 0x2d5e2858b569497)) (q (w 0x2b925dfc509177d 0x68c5fd4ae58a16 0x1e16284878497f7 0x41249bc943126d) (w 0x1dda081c1030016 0xac464641058386 0x2e1632a8b848eef 0x165262ac48f18a9))) (q (q (w 0x26a41ae4c7f8486 0x1dbc30385d4991b 0x2d9e0178b66999b 0xd7266ec4f90a31) (w 0xe3428d4cdf8616 0x338e39584fe99c3 0x2672191c3c50645 0x22fa672c2b90016)) (q (w 0x78c6494ce7871a 0x33ae20087a499d3 0xc1a676c4010f59 0x234a183c6790da2) (w 0x299a368c8bf0a5a 0xb2c177438b8716 0x14b44674cef8c52 0x5c3704cf19176)))))))) (q (q (q (q (q (q (q (w 0x9d41388c3f0026 0x4c00b870299e7 0xc2c1898cf5801a 0x226a67bc20104e2) (w 0x158267cc8970bc2 0x11242374cfb878a 0x33fe05f80fe99fb 0x1552680c2e50679)) (q (w 0x2fc19f4d0384fa 0x341e537833e9a0b 0x1932684c1c1134a 0xa0c4ee4d0b89a2) (w 0x343e07c82ee9a1b 0x1582688c2ad1895 0x77c39147478e8e 0x103c2e14d13999a))) (q (q (w 0x163c3008a349a2b 0x345e2728a008c03 0x2d5a68cc1a106bd 0xd440da4b57880a) (w 0x29a40fd813e9a37 0x24c42f086ea9a3b 0x3400980170e06 0x3486039824a9a3f)) (q (w 0x1eaa680cd0104c5 0x34964648d238802 0x6c2202c4050dd1 0x349e0068013002e) (w 0x6aa694c2a10209 0x34ae0e18013002e 0x1eba696c4490c09 0x17844644d2f8802)))) (q (q (q (w 0x131c4534d31919a 0x9641ae4d338fde 0x8d43524d35934a 0x34de50184ec8d4b) (w 0xd7269cc5e110a1 0x34f618f8d3b84ea 0x2f541a0806502bd 0x350627c89ee9a7f)) (q (w 0x212a6a1c52d0c2d 0x17726a2c5770b42 0x33c6114d47818e 0x35260b8816f019a) (w 0x2aca6a5c4230ba5 0x4c43324d4d8846 0x1ac0b84d4f8266 0x1c442324d5180ae))) (q (q (w 0x1dfe1e9877e9aa7 0x34a2587cb0f0ae5 0xcea6aac27b0502 0xcc1774d57829e) (w 0xbba6acc2ad027e 0xce01981dd1a52 0x192a0eec1c1191d 0x27f2647c727162e)) (q (w 0x11bc23a896d0762 0x89448089e493fb 0x357623f8b949ab7 0x180a6afc4af0859) (w 0x2e4e63d8c491726 0x402258c4b11a7d 0x18126b0c48f0942 0x31226b1c2ad0542))))) (q (q (q (q (w 0x1cd26b2cb93048e 0x78c1764735881e 0x194454586da9acf 0x12a4578863e9517) (w 0x23b438f877315e3 0x2b1465b4d699206 0x18b26b6c5471ad7 0xd8a6b7c629153e)) (q (w 0x35ce18e8d71833e 0x1d0a317c4eb0c5d 0x1d0e180847f01d2 0xfda6bac29505bd) (w 0x27c26bbc9030df6 0x1ed26bcc06300ce 0x1ed60068013002e 0x5c009800d0e0d))) (q (q (w 0x35f61108bd49af7 0x35fe00b800d0359 0xc4c1878d271999 0x360e09a87e29b03) (w 0x1cd26c2c1891216 0x2fd4486473589f2 0x1af44864bf5842e 0x3626275862c9b0f)) (q (w 0x16dc2da864d06be 0x1d8434b4d8b86ba 0x85c09a87e89b1b 0x1a5449583310666) (w 0x17c43144d8f9b0a 0x216c19188589b23 0xc8e430886510be 0x19226c1c14b1b05)))) (q (q (q (w 0x329c2dc4d938c42 0x362c6c986490c46 0x189c32284ec9b27 0x163c0e1858d1406) (w 0x362c18c831f1b26 0x18842a28ac29b2b 0x364c2c781c31b2a 0x362e6c5831f0632)) (q (w 0x73c65689d705b9 0x364e1e28a6493af 0x275e14a84f913ad 0x1f02690c22f1a41) (w 0xcda6cac0f301c6 0x212a4b8c2df12e2 0x1d26cbc83d042e 0x1760bf817900ba))) (q (q (w 0x216203ac1370fb5 0x210a6ccc7bb01ca 0x366e6ca87b901ca 0x36760e780e30f8d) (w 0x367e12989071215 0x1b826d0c0130035 0x368e0098017001a 0x266a375c0170dd5)) (q (w 0x369e0408da5839e 0x1eec3ce885f01c6 0x36ae04087a69b53 0x367a6d6c28b1571) (w 0x30143274daf8102 0x22f26d8c1cf180b 0x193a6d9c851039e 0x85c6d74d879b0e)))))) (q (q (q (q (q (w 0x12da6dac7ab1b5f 0x108c6dbca4113fa 0xf961f286e49b73 0x36ee1d983b711a9) (w 0x1d6c46a851f1981 0x27c46dd83831672 0x108c25b8a4113c6 0x36f632987869673)) (q (w 0xe346dfc08f07ed 0x370e07982e09b83 0xb726e2c1350b79 0xaa45bc46c98d92) (w 0x1b260e786c89b8f 0x3726057829305c5 0x9946e5c08f1335 0x373e047818a9b9b))) (q (q (w 0x198a6e8ca4716b5 0x103c6004087810e 0x185c2898c069803 0x23b432787690d9e) (w 0x212c0e788b69ba7 0x32b26eac255121a 0x9dc1b04dd78aee 0x2be26edc1a11bb3)) (q (w 0xdee1b9837106f6 0x11ba6eec2231201 0x24a42554ddf8182 0x378634986869253) (w 0x2a064218d9b1501 0x52c6f1c0810311 0x17842f68c5e9bcb 0x2d865b085c69bcf)))) (q (q (q (w 0x7626f4c5370ddd 0x37ae12882530042 0x37b617f82fb0ccd 0x2f726f7c4070b85) (w 0x45a5eec89719f2 0x196c3b44df181ba 0x37ce4e7855c8cb7 0x73c6fac59b1121)) (q (w 0x1e063c083349bef 0x18a26fcc1470cb1 0x366c53f4dfb8a7e 0x37fe250862a9bfb) (w 0x36f2700c1350fc1 0x331a701c5771be6 0x52c5524e05963a 0x177c6104e07911a))) (q (q (w 0x17743b7842c9c13 0x19042ab84aa9c17 0x383613c83608aaf 0x194c20383c51685) (w 0x168444a85dd1126 0x2d0e0a5859d143e 0x2254707c4010f41 0x257c4bb8af09c23)) (q (w 0x2d0e5a1888c95e3 0x314c44a8e091125 0x3826436859d0b42 0x2d3a709c19106c1) (w 0x4d43f08e1589a6 0x2a244af8e089c2f 0x38662ce88949c13 0x172704ce090ca6))))) (q (q (q (q (w 0x1761af8a29059a 0xb362698199172e 0x2a641b082770f41 0x193c34e8e170332) (w 0x21642ce88950ca6 0x382442c834d0fc2 0x22525a1c8591686 0xd82704c65312de)) (q (w 0x194c3274e1b8332 0x387e0cf87189c3b 0x19b413c88df1b36 0x194c36c8899112a) (w 0x52c70383330ca2 0x9c44024e21911a 0x384e7098b9704ea 0x2a0453f82f71c11))) (q (q (w 0xd343f08e131b36 0xa54446814b1c42 0x385c5524e099086 0xa5413c88950ca6) (w 0x216444b88431c12 0x366c70f88989c43 0x19b455281870ca2 0x388470b83330db2)) (q (w 0x225c4218e09052a 0xc641664e1f90b2 0x9c4402819906be 0xd343f0827504ee) (w 0x387c1a687e11c36 0xb3642c88971c12 0xb32704c19906bd 0x24b40c642cd9686)))) (q (q (q (w 0x385c4464b43866a 0x19ac6de4e178296 0x388618c862a9c3f 0x3bc32c4e238bea) (w 0x2dfe13b8b7e9c4b 0xa7670b829d030d 0x9d413882c71009 0x664713c36106be)) (q (w 0x67c7134e29859a 0x1f841a6829d1b36 0xb3414588591c52 0xb361228176853b) (w 0x16c2713ca4714d9 0x38a630b89d993b2 0x2bb41f180d10e19 0x25dc0b8816f0276))) (q (q (w 0x10ec2f7413b8d1e 0x1d7c0978b8c87c7 0x10ee7038a89154a 0x5fa069c44101a5) (w 0x66402e417f88a2 0x67c540405d9c26 0x17e4167889706be 0x67c3e044418c96)) (q (w 0x17be17b830106be 0x1743f081350881 0x9d440285ef04ee 0x176421889904e2) (w 0x37f4220c3171319 0x17427384d1145e 0x226413c88950caa 0x21641388275100a))))))) (q (q (q (q (q (q (w 0x192a02ec29d1136 0x350a5c6c35d059e 0x224444a85df0caa 0x168c2ce88e50c96) (w 0xa7444d85bd0d2e 0x1f0442188990bde 0x6643f08135033e 0x37f642c805d06c2)) (q (w 0x1a545328a810275 0x210c44785bd1b36 0x106209dc7c1097a 0x6d40b686e701a2) (w 0xa4c0e981cb1846 0x2bb416f82e11122 0x1a3c4bb86690b46 0xd141a486950d2e))) (q (q (w 0x1e842de8d9b1502 0x67c0d0813b0f82 0x223451783610bde 0x24ec26887e10746) (w 0x1746fe84bd09ce 0x21b4401888f10d6 0xa7444d884310b2 0x1a7454c405d9132)) (q (w 0x9c457a88048277 0x2a0444b46e784ea 0xd745948cc905ee 0x1b9c70d87e1026a) (w 0x216414e889b00ba 0x12742fe8e208dcf 0x174a532c86d1276 0x2a0444b85f1143e)))) (q (q (q (w 0x29944028cc305ee 0x1a544bb8aed080e 0x34f466487c11b8a 0x13443f0888d145e) (w 0x226c421885909ce 0x1b9c25e805d053a 0xa76077818a80bb 0x2244373c59b1129)) (q (w 0x14741d4853c945f 0x37245524a658a32 0x2a0632786cf0526 0xb726e4c14b0665) (w 0x2a9a6fec2ff038e 0xb8a703c1430526 0x302a709c2570302 0xd2c70981cd038e))) (q (q (w 0x381c5538331028e 0x19bc36786bd1836 0x12f421d41478c9e 0x3bc605443b9516) (w 0x374c17182ff01d6 0xa5432786cf039e 0x199c0e38c069ba7 0x374c27d872b1bda)) (q (w 0x223c2a9843b068e 0x85432786cf1006 0x51e14a81470422 0xd1e12b82db0319) (w 0x19dc21dc1431bf1 0x384c1a581cd038e 0x1af455383311836 0x306e327866f0d9e))))) (q (q (q (q (w 0x1a6a6e9cc4b06bd 0x37e670b808f0ca2 0x2262703c0eb1c49 0x17444d882b1bf2) (w 0x73c5174df990b2 0x23c710c2571c27 0x24ac49f8a890ca6 0x1af41a34e258dae)) (q (w 0xd1e481864f0cda 0x814715c27d1009 0x37fc4fb835b0bea 0x6346cd84a10642) (w 0x225471086bb0cda 0x23c42183470ca6 0xcd41a687e10332 0x385c4218e25066e))) (q (q (w 0x1ca427f8518868f 0x27dc331852b1c4b 0x3bc16d88910942 0x27d40c6859f1b36) (w 0x21ac48189350cda 0x224c2dd88431006 0x1d0427f8a649c5b 0x9a451786670e56)) (q (w 0x16ec401888f04aa 0x71c5104a2f8c12 0x38be1088215039a 0x19dc34e8e070319) (w 0x21ac51782690e6e 0x28be12a8803111e 0x1e84718c1a106c1 0x38bc12a8265145e)))) (q (q (q (w 0xa341498e2d0ca6 0x210c401888f10d6 0x85c10882151c2e 0x38ce2cc8894945f) (w 0x38d670b8aa50ca6 0x198c2958e25130d 0x366c07784a113ee 0x194c4fa866d031a)) (q (w 0x28bc71686b70d76 0x21ac71a82931c5e 0x16ec4218803111e 0x85c44982151c2e) (w 0x28be6648d9a930f 0x240c17186531c25 0x63434b866d0cd2 0x210c4c38329145e))) (q (q (w 0x226c6fc83471c2e 0x23c02e882b10b2 0x38821a3c05d1056 0x23c42186d7127e) (w 0x210c14a8e17066e 0x1b5c3298c1a8daf 0x226c401888f10d6 0x1b5e4218897052a)) (q (w 0x24d40a3876117b9 0x33e444d8651112e 0x261e70b8aa4828f 0x210c5178b1f1ae9) (w 0xccc1a687e10332 0x1a5434b892b0cd2 0xa5444d8e170312 0x51c44c808f112e)))))) (q (q (q (q (q (w 0x1b5c10b88931086 0x17442c83471056 0xd1e18c835e828f 0x338c58946d7900a) (w 0x28be1498a210cca 0x133c5eeca0309e5 0x13945ee4c1b89e2 0x30460e78c1099c7)) (q (w 0x1722671cce309e1 0x13ec1f1c5c507c6 0x19dc33386a30eca 0x140628089ca9bf3) (w 0x22342af84dd13bd 0xb820a6c14d00ae 0x9940c084dd9656 0x277e19a825104ae))) (q (q (w 0x14b47194e13839e 0x3896012851b1c43 0x1cac27f8e210a31 0x28bc71282e11bda) (w 0x224c70982150422 0x73c401888f10d6 0x277e10b89de945f 0x84417d8e251379)) (q (w 0x37f416e82e3042a 0x200c447886b0662 0xa545174e13839e 0x27d44ef88931c26) (w 0x2a0449586bd0d9e 0x73c544864f126a 0x32b42bc86e693bf 0x198c510872909fa)))) (q (q (q (w 0xcd44498e01029a 0x21ac1498e2f0b3e 0x22442dd8803111e 0x17122bcc1c7039a) (w 0x1ca40da84fb0bca 0x21e04580868bcb 0x157c65680531635 0x22e11d823d121a)) (q (w 0x160c48685df16a1 0x15d41f080530c92 0x1d3c27e8cad0ac2 0x288433b86670d46) (w 0xb5c2cf88930116 0x21ac14682930652 0x22443188803111e 0x14e2dd81c7039a))) (q (q (w 0x1d3c30b85ab0b05 0x15c32486650bbe 0x32b42b0857507c2 0x5343f043e18c62) (w 0x31741f0413d827a 0x2bc486808b0cca 0x200c43582df0302 0x298c3f0408b827a)) (q (w 0x4e41ab414d8692 0x19dc34086590dba 0xc0417d87c1029a 0x224c09e808b05ee) (w 0x223c4358aa70b3e 0x275444886311006 0x193c36786bd1512 0x22e2dd893511ca))))) (q (q (q (q (w 0x22c10b859f1125 0x2a244ea889100a6 0x24d4472864f0d7a 0x193a029c1c7039a) (w 0x381c33b408b8d9e 0x24ac70b83348273 0x604170413d8d6a 0x193c49586cf066a)) (q (w 0x167c448414d9512 0x16ae0cf8d9a87c3 0x224c42189df07c1 0x4f40a6825687c3) (w 0x27542bc414d842e 0xa5444b8a891256 0x210c1f0814d039e 0xf860478256829b))) (q (q (w 0x2d0a09ec217027a 0x4f416d8e17011e 0x22542cc8893042e 0x4f6421814d0caa) (w 0x53632786bd07c1 0x534029c1cf00a5 0xa5409e8329112e 0x67c49c414d9086)) (q (w 0x1b3433685bc8653 0x210c3e08d9b05c2 0xd8418e8e2a87c3 0x15e60cf835f0882) (w 0x195444a8df707c2 0x226409e832b029a 0x24140c6413d9086 0x21642f7813c829b)))) (q (q (q (w 0x51c02e882b1086 0x15e46cd413d9132 0xb7c5448655112a 0xcc436a892b0cd2) (w 0x19544c3432b9086 0x85c4498599112a 0xcae42185ef0656 0xcac421805305b9)) (q (w 0x366c4b840538116 0x224c10b88431c2e 0x195444a85990af2 0x210c42c85ef00a6) (w 0x22640a3805d1056 0x73c2f24053827a 0x8446fe82dd0cc6 0x3bc0758217042a))) (q (q (w 0x2aa4553875f0d9e 0xd82045ca890c9e 0xaec09c432b833e 0x94c40282150422) (w 0xcac132828304fa 0xcae16f8d9b011e 0xcdc10b85991125 0x37f419543319256)) (q (w 0x225419886b50d8e 0x21ac70b808b0caa 0x22644218803111e 0x198c2f2408b912e) (w 0x22e045882a8657 0x53410a82110271 0x200c447886b154e 0x15e444a4139811e)))))))))) (q (q (w 0xbec70b81390caa 0x226418087c105fe 0x216409e80530116 0x14e02e882b1086) (w 0x20645018b7b0e45 0x162c2c9893b09be 0x201463a8b291472 0x17c44368319063e)) (w 0x117 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(20,130868802688602808906743815),(25,6899911046515666509959),(31,16617053857904990317674203731435069449),(37,7342524800849396482188),(41,1117010367815794774),(45,126033247002113479417102347),(46,963872587053916246),(52,8744666513181148037259),(58,837755298705260571),(59,60755865032504556324528270),(67,14942159963120948363279),(69,9335174031209273958486),(80,139102986313901),(81,1769625),(85,133604085973038),(92,127242468005662085500534803),(105,10183021592041931055122),(109,116560246309013),(115,1425454),(129,117659959230615),(130,98968060395688),(157,29058351121),(159,1094477526137757862),(163,1135024766325276758),(166,70370489188366),(176,119859250954395),(177,107214867234971),(191,8117544790660069171340),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(225,107214464712872),(234,131953073455150),(235,10847144907794660253702),(236,10847144912192706764806),(238,1139542662825058485),(243,819750800968704134),(244,1310769),(248,7302553858654636807934968194465862),(252,130870057148278909912268808),(270,10994520702001000833034),(271,10994736881380184383498),(278,1053937981860438154),(279,1053944579064422538),(292,1035946125889290383),(309,13577348635934796931113),(333,11289668611578937106450),(334,157233853874183),(335,11289920815357093109778),(345,837769598330101906),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(352,70374582861849),(358,6530926612800183943316),(376,7708172398800220013494626989596701),(387,247605237042488134778759692312),(394,284756435538809090376894529542),(397,76473487355208345910436034),(401,4908922549543368172693783256186894),(404,16980131993),(405,276877924064535709366595629264373272119742924759056390),(419,16711590048),(442,14794739153262386675778),(445,138555110088899),(452,1080992019110232241),(453,17115838912022541379696567684838801414),(458,12027736550504451858438),(462,126458200129735),(463,126457260597382),(464,126458200121478),(470,4722884453457749278807),(486,12175328519691929477130),(487,129207314784410),(490,128657491853515),(491,119860459298954),(492,128656552321162),(495,1630361895557636173),(497,921139219441970303187357696050),(498,2028471242602572963435951522136070),(514,122407908650548009623896081),(523,12470404365078758055954),(524,12470512451469814947858),(525,12470512453668838203410),(533,1089990970954121427),(534,981902380739747986),(535,1089988771796639890),(536,1089990970819895442),(537,1089990970954113170),(541,14351864159359312551942),(544,1482905),(545,130568268577384601418874900),(563,119861331779735),(580,1121515618656944322),(581,977399330331181209),(585,1121514518809747640),(586,16980336800),(589,1094503914618151085),(600,8154375214119725007003),(618,1139532216458084546),(619,995415927595483293),(621,972895730502123655),(622,1396212645199396886),(637,194620672491619),(638,194621209362531),(639,194621209395299),(640,9335174031210683621558),(641,136904768684201),(642,601707171482019217629267410998),(656,157234122432529),(669,13282160193960348811304),(670,13282196226605859799080),(682,16711606448),(683,63145347830456800377835441619514777626),(705,13429788193594314162220),(707,136905573990583),(725,117659959304215),(734,157233853972505),(754,549957784193497929607120731413282958934050),(768,9335169527061702672557),(773,93699757690744714754973746),(791,9187577554574616494241),(795,139104596926637),(803,130306826453197),(807,3539072),(811,1837539574789636208),(812,14351864145614343323654),(813,1697916440328028202),(814,14499438098204019736582),(815,14647012050793696149510),(816,127242025229758921382625287),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,3449143),(821,3481969),(822,3514655),(823,3547451),(824,15532703475857474396182),(825,128451098641342737766514699),(826,126033542186047456325828627),(827,14315123789751604543522),(828,14499591230488700059682),(830,3481873),(831,3514641),(832,14794739135668052885538),(833,14499591248083033849922),(837,3449113),(839,3416349),(840,3547421),(841,3383583),(845,8590147598),(846,3547423),(847,1801510777770672240),(848,1819525176280154224),(849,3187043),(850,2028392006581302911773276692037642),(851,1139547611231617208),(853,8929061901822569136274),(854,76473745663669123195527362),(855,14647165200672710262850),(860,20334166030),(862,3547439),(863,282280554095039643588122443794),(864,14757656497436332810258),(866,3383607),(868,31131906138138427236147242),(871,3547447),(872,9298276032309361516649),(873,1364623676401860634),(875,9187442413596889579606),(877,14020088512500852293692),(879,3350845),(880,1035908187906162790),(881,3318091),(882,2028448957264014187361744988487686),(884,14942313105852063088706),(885,1089970077414260850),(886,1080944184179867760),(887,15052993570294320398402),(890,702641815480746012),(891,11342651537),(892,3481935),(893,3514703),(895,3187027),(897,1116972981198831736),(899,1053922586415644778),(900,3383639),(902,282280555275775397087943393298),(904,3514711),(907,3383643),(908,136901010129049),(911,3514715),(913,15705358563),(914,1310809),(915,136355885244595),(918,3383655),(920,2312442310028077872559061452996626),(921,1616840650576674838),(922,34760565385583354886971479),(926,129205167038618),(929,38690090808156164995727385),(930,2973999),(931,1562807901146923050),(933,1040450275608510665),(936,4722776358269995270214),(940,3383659),(941,133605831188693),(943,3416435),(944,3449203),(947,11585118278274758623261),(949,3088753),(950,1414163272303001629),(951,133605831123122),(952,1630362445917470791),(954,14430052512),(955,134156727574675),(959,1058466323049701515),(960,576493741612023834),(961,1540287703315832914),(962,2454431560583041301546289728946210),(963,3473536),(964,28723617905),(965,1288079527045980185),(966,9298280542513307295960),(967,13758627997),(968,1540279456911474713),(971,1310813),(986,810742502202212376),(1002,2842752),(1017,9298280542513911234761),(1018,8929215044004330766538),(1020,819735405792378934),(1022,837768498281513018),(1024,1558304301049856026),(1026,963869287847886934),(1028,981864992377716826),(1030,16980517069),(1032,576519582350270546),(1034,139104395952333),(1036,9003105606939157643476),(1038,136905641238704),(1040,1135006073687965820),(1041,139104060121269),(1042,282282369181081190045405478946),(1130,1094495120471548102),(1131,196819561537603),(1132,196819561537571),(1133,1360113478899417105),(1134,16174653600),(1135,157236270161942),(1136,2941215),(1137,12550815771),(1138,3449209),(1139,25300221966),(1140,13872496542763753201752),(1141,1035947773545725979),(1142,3383424),(1143,1080966175620202523),(1144,576527280542253112),(1145,2028448957264014187371642338213922),(1146,3481959),(1147,4722884455657577693222),(1148,3088512),(1149,544999334170386520),(1150,1661887643309064234),(1151,11142297321521979711530),(1152,133603213631658),(1153,3506304),(1154,2351232),(1155,2482463),(1156,100617260548135),(1157,157236270161934),(1158,11142315338119512449038),(1159,8965991420966902775942),(1160,1135043461982617785),(1161,14020088512500382261301),(1162,309521583996834513706558095408),(1163,20334198798),(1164,157233853964302),(1165,837771247731761298),(1166,139104596893867),(1167,1121523864993988761),(1168,102816753746073),(1169,13490192537),(1170,132503500562592),(1171,16174743721),(1172,27808651491857247890653210),(1173,3416379),(1174,2580767),(1175,103372160682657724869828678),(1176,1134987379708313724),(1177,10884029409635961733186),(1178,3440768),(1179,73148646153823890047664332),(1181,139103053611202),(1182,139102986281120),(1183,3481903),(1184,1914056233065955342),(1185,14765744323),(1186,10588949044705714552854),(1187,1292563883072208918),(1188,3449175),(1189,2810143),(1190,396364600662245398),(1191,1292563883072307222),(1192,1400667868462891030),(1193,2941056),(1194,576486593645559822),(1195,576487143736918030),(1196,1544761063621574670),(1197,11745468576),(1198,1117027414004408500),(1199,3416445),(1200,11548112178695171801122),(1201,1135006074023149614),(1202,3800425643781877055505),(1203,14315123807345938333762),(1204,102816686686381),(1205,12550815883),(1206,14430003350),(1207,16174743727),(1209,18136064257745605194104854),(1210,1139547611231699122),(1211,3416411),(1212,2842967),(1213,34760011924706101771681818),(1214,4464359791306752598030),(1215,118211594469399),(1216,1135004421198839854),(1217,1139547611231748312),(1218,2744607),(1220,1135039057694302232),(1221,136904768676024),(1222,1507481),(1223,1499289),(1224,396364600662237198),(1225,1507377),(1226,8929260079443331440723),(1227,13208413754460270542886),(1228,481935743770664974),(1229,216198623187353614),(1230,1035923583082487942),(1231,1035930179346415643),(1232,1612345848116297803),(1233,8590114830),(1234,102816619602090),(1235,94905289007684416478355482),(1236,1116994424628682904),(1237,3039547),(1238,118761685803158),(1239,8486484158686758821927),(1240,1670866251771428886),(1241,12550750259),(1242,12549775403),(1243,4722911480553876947000),(1244,102816753819802),(1245,3122240455364105195389349438561857214248787978),(1246,2028404384168011861222355525255174),(1247,2170465435547780508135207559380998),(1248,977373487780929670),(1249,9150422825756194070571),(1250,13208332681418425950255),(1251,113643749955255696299327544),(1252,16980344949),(1253,9335174031210683580598),(1254,990912328639144083),(1255,3481963),(1256,11585073225236054728730),(1257,13355929156954310008879),(1258,3416427),(1259,284758853980834193189330411567),(1260,111230510033572262423887920),(1261,1103514963975757970),(1262,12282364073),(1264,1080944184179867665),(1265,14698438810),(1266,1139547061408850093),(1267,16980336856),(1268,14020088508102268911676),(1269,14765695187),(1270,1745107),(1271,13208413754460270772294),(1272,1094495120404332698),(1273,8080642293664194969750),(1274,3449191),(1275,136904768684185),(1276,995415928736383170),(1277,129207314825421),(1278,995413729243398294),(1279,972895731106144403),(1280,119311441690818),(1281,136903761952962),(1282,100615380688935),(1283,120960709132482),(1284,121510196502728),(1285,9298280542513307254996),(1286,121510733349058),(1287,113643749955257344492765209),(1288,6288294749438710112992674367979542),(1289,9187577558973267247304),(1290,1914089222441615402),(1291,911162558709718156508953706535),(1292,69519986937908557633470598),(1293,8486326530506415587462),(1294,837769598262837394),(1295,1859759),(1296,16616688732438838669006218255830958086),(1297,1116992775226917016),(1298,131956026245210),(1299,1094477526070509718),(1300,1117010369090683032),(1301,12282306720),(1302,8855486591412219510928),(1304,1121530462131003561),(1305,1094495120471548054),(1306,139104597450925),(1307,1094498968963555482),(1308,16980541659),(1309,136905573990569),(1310,118211594494102),(1311,819750799357165583),(1312,120410617782426),(1313,157236001456153),(1314,1094498968359362743),(1315,2842911),(1316,1802385),(1317,563016481593032760),(1318,576511335945879578),(1319,19194404878),(1320,84629271881429188815798289),(1321,247615514018863101733507317766),(1322,1292566082363932698),(1323,136903627784342),(1324,1053963273782313164),(1325,252231819058135054),(1326,40686628061198),(1327,1135037413930541228),(1328,13356005721448725102666),(1329,12349317273),(1330,891425031574052344718489354278),(1331,2028466291749516060052333485178886),(1332,73450729886136926427529384),(1333,119310703411353),(1334,1558304301117038621),(1335,1053937981860438171),(1336,3948044635120968810538),(1337,134702725243050),(1338,157234122432534),(1339,8590319642),(1340,35063091961364546388115530),(1341,1099011914909311159),(1342,13208386729564038815814),(1343,8590147606),(1345,8590114833),(1346,4243161012903637884942),(1347,1035925232752582790),(1348,3408000),(1349,563016481593065532),(1350,576529479565672508),(1351,9597616150),(1352,576509136654090262),(1353,70374851567638),(1354,576529479565672540),(1355,792726453888360590),(1356,19193348113),(1357,4722780864068645773341),(1358,8486470664938361258178),(1359,1135041812513890484),(1360,481935743770664977),(1361,14496768145),(1362,576493741612089370),(1363,576493191252230170),(1364,576491542320398358),(1365,4722911466257004249113),(1366,1035943925054292115),(1367,9335174029561080512725),(1368,4722929492202868924445),(1369,118761685926023),(1370,9187573055923462799573),(1371,157236001693722),(1372,8486331036855090659496),(1373,8043622687134687838346),(1374,15906570445),(1375,128104917180576),(1376,16174620832),(1377,139104597115074),(1378,76171514204269013099806900),(1379,1802329),(1380,8486475169637500256450),(1381,9187577558973267239112),(1382,16711909591),(1383,576527279736946744),(1384,23286988814),(1385,4722911475605067718681),(1386,73148129640483477639479442),(1387,1094495670428213395),(1388,100617260703910),(1389,19193315345),(1390,1396163716999209010),(1391,1121530463808970968),(1392,8929264583050610270409),(1393,1139547610493149365),(1394,2535600817311215543840439949131810),(1395,9187514494833246404802),(1396,1558296054712582203),(1397,1414180314733232170),(1398,12765561280206010277917),(1399,1769617),(1400,8458366497383761163934009743867930),(1401,139104597401773),(1402,139104932823221),(1403,1080992019110232231),(1404,9298276039463033012434),(1405,1139539912569716930),(1406,1745056),(1407,15637807273),(1408,116011027546259),(1409,1089973926376145066),(1410,14161502355),(1411,14832836792),(1412,8929291613992276902068),(1413,74055672631994578025996458),(1414,2028456387322249135360833805762570),(1415,1090000867967975594),(1416,1558314197728321565),(1417,13208413748962376736809),(1418,13097485548602093813766),(1419,133055739748507),(1420,576524531696156754),(1422,13758603409),(1423,1310777),(1424,10402922518),(1425,4722911482202137485337),(1426,1121523865061089449),(1427,157236001693710),(1428,139104933011676),(1429,1441849),(1430,1540347081171599447),(1431,133603213631642),(1432,136903896260813),(1433,1040449725516931207),(1434,7342218522535402225678),(1435,16711606432),(1436,1094502817254269082),(1437,70374582853646),(1438,1094493471136735379),(1439,188567989174286),(1440,8590147601),(1441,2213875024314650247182),(1442,118761685827607),(1443,73753441132041179422449815),(1444,544983389170769934),(1445,1769565),(1446,4612167953617241980942),(1447,1802397),(1449,102816082509963),(1450,131953609588753),(1451,2535581007851665233704727221649425),(1452,118761684885527),(1453,1558314196654506013),(1454,1666447868389384242),(1455,190767012429838),(1456,13651432872345567387730),(1457,3039579),(1458,12282208409),(1459,118211594018951),(1460,12282232985),(1461,183631797674058),(1462,950329897300754523),(1463,13466573562360965169186),(1464,114852675792886373922201692),(1465,8929206035155875692742),(1466,16174547089),(1467,3394610777814538043406),(1468,1139544311555596466),(1470,130307833028746),(1471,11745337489),(1472,132503500488849),(1473,19194404939),(1474,114852565094406983399596124),(1475,9335146996966924705946),(1476,129205166907531),(1477,10134487066),(1478,139102986346672),(1479,8633918497494803005611),(1480,73148055835491134084399250),(1481,76473708765688922161709228),(1482,12618090910408166268950),(1483,12147990681),(1484,1562796904956870678),(1485,1072111691360620170398830813226),(1486,1139543210634838210),(1487,1139547609419415733),(1488,1360181098931675150),(1489,1139547609755230402),(1490,139104932610208),(1491,4243161012903637884945),(1492,252231819058159630),(1493,139104530170037),(1494,139104530301109),(1495,563008783400542222),(1496,563008783400542225),(1497,118210788794518),(1498,9335137989768072847554),(1499,100065222729782),(1500,1058448728716075162),(1501,873792346357121158),(1502,114852675792881974466011165),(1503,2535600816102142132265419658395682),(1504,14942272563556993163270),(1505,121509458231453),(1506,118760679162013),(1507,819754099772031030),(1508,16980476117),(1509,133605831155925),(1510,11611144337),(1511,133603213394067),(1512,1121529913046163637),(1513,972895727079514247),(1514,12550750355),(1515,131953610326070),(1516,157236269916174),(1517,1950150451093954574),(1518,136902889455776),(1519,1103514961828012178),(1520,1950085030084952078),(1521,8523382168583801094294),(1522,873796744135131270),(1523,8966135548799832473746),(1524,9335169523211398766746),(1525,1035946125889290374),(1526,8486488680432355401862),(1527,1094498968963571890),(1528,1094498968963571893),(1529,73450582456316567458594962),(1530,32644945066125572801159182),(1531,8523364152535621886146),(1532,599232499111764944048062873734),(1533,2089335797133173826439968242941962),(1534,13651113095330943262802),(1535,6862837375892594237487),(1536,111829918476942290041921591),(1537,1878064824006098994),(1538,576487143736950822),(1539,11437499272096421175334),(1540,139104060088499),(1541,29922832695026112912244742),(1542,16174743725),(1543,128107534688406),(1544,11142297321521979711505),(1545,1040450275608436886),(1546,9335151511563211997368),(1547,84628054252211733247762440),(1548,1089992620221554834),(1549,136903896088736),(1550,139102986543277),(1551,170158963913317241869693041469126936248326),(1552,114852675792886373922201660),(1553,16616688715103144019930474951534026758),(1554,13651113095330943262770),(1555,102264245985338),(1556,211692274780913678),(1557,70372435369998),(1558,136901614207111),(1559,8590319638),(1560,70372435550233),(1561,4722830383871055749134),(1562,69519949927279535533244430),(1563,1540279456911474743),(1564,391843957598208014),(1565,100954161410866409458188302),(1566,163425616307353245215308726278),(1567,98967926202503),(1568,7158147446950403104914),(1569,131953878056977),(1570,968374537145409671),(1571,995413179554291858),(1572,1139547061408858292),(1573,9298276039463032791218),(1574,9335169527057608974507),(1575,1139544861848199306),(1576,102816753819818),(1577,1099011912761753775),(1578,616567590367932118753854718108),(1579,9150634525731381903510),(1580,131953878761530),(1581,968389380350853254),(1583,282281160255261575416230772770),(1584,118211191783584),(1585,118210520416413),(1586,8966153565944704819334),(1587,1053962723422060682),(1588,9335133468024087371936),(1589,8929066406522781909138),(1590,8929278042715825545322),(1591,9298248963432396005392),(1592,139104597450929),(1593,1974499),(1594,139104933011692),(1595,8486321992267675230262),(1596,247615514129579596624601300998),(1597,1139544862251368620),(1598,76473561182699992212930731),(1599,1080994218401956011),(1600,102816485294240),(1601,131957099987050),(1602,131951865495580),(1603,1135028616763613340),(1604,1135026966354985116),(1605,136901010202784),(1606,1116992774958588056),(1607,9335169527059689398427),(1608,7969961829223346929810),(1609,9187577558973266985127),(1610,623997044361407791257462669479),(1611,134702725243019),(1612,111225898316026438285582384),(1613,914332989407846546),(1614,9150670557825929183400),(1615,139104932954293),(1616,8633918501343362138284),(1617,16711549097),(1618,139104597450987),(1619,14497030321),(1620,1558304301117038618),(1621,599232500292505206097327055048),(1622,13355929156955920621615),(1623,136901480038566),(1624,9150422813659485626426),(1625,9150404799260976144438),(1626,74959009283906837427200087),(1627,136904768684215),(1628,100617126486176),(1629,100617059377312),(1630,1089987120784113843),(1631,1135035757280059467),(1632,8597218685024632193218),(1633,12349464749),(1634,8929061902373466046630),(1635,112163206463641),(1636,2039961),(1637,1121524962492252266),(1638,9298276039463032750258),(1639,7158178969947227742342),(1640,1085467577835462710),(1641,819740898048262171),(1642,14698152093),(1643,995402181015478425),(1644,70374851321870),(1645,995415928736506050),(1646,13208386729564038815782),(1647,12282405040),(1648,1612345848116207654),(1649,136902218088605),(1650,599232499111751435999570624679),(1651,1135033558256771143),(1652,75264635363083714307678375),(1653,126453501796454),(1654,136349106503793),(1655,9187523484988258820246),(1656,9150675058121249792105),(1657,1035926882221416550),(1658,1116991675178483832),(1659,833266548257185912),(1660,9298249001915302977622),(1661,1630361895557619754),(1662,1103500670391722134),(1663,819740354534367366),(1664,56524108186546687029100686),(1665,136905372393645),(1666,102816283811987),(1667,8633918497494601662635),(1668,8633918500243850543278),(1669,16980476123),(1670,16174735529),(1671,968375087236792473),(1672,76171477315281164759933111),(1673,5111781311830583937523975525310631),(1674,13651113095330339184727),(1675,995414829090488477),(1676,1507473),(1677,1000293334364073782189368819741),(1678,73450729886136926427553966),(1679,76171477310752275358351477),(1680,39216972464638030314626379749688213642),(1681,133050571571313),(1682,133057014268018),(1683,124806650757288),(1684,842273747646120104),(1685,810742502202335366),(1686,1135041812513841332),(1687,138548129792113),(1688,9298249016208954138736),(1689,9150566931049000927325),(1690,6899911046516270555303),(1691,136903963279554),(1692,9150404784419448447030),(1693,12349464745),(1694,16711540905),(1695,981896331747737756),(1696,108203325485551235583762502),(1697,113643749955257346237980728),(1698,6715403041492127555638),(1699,1094498966211616915),(1700,3166841946425577600608726120151796729356886022),(1701,1099011914909573335),(1702,1094495120471548039),(1703,15089733908563463725062),(1704,85837127731351193309552651),(1705,1932092074401251350),(1706,842273747646161041),(1707,842270998262947987),(1708,1094477526137757831),(1709,9335169523209788121261),(1710,103367622207080622914215958),(1711,8154424767462272884882),(1712,1121515614361501830),(1713,9298262511619103187123),(1714,76473708765688922161709233),(1715,1040432681274720431),(1716,601692661014597148005957599258),(1717,76171514204269010885206196),(1718,623997044361412269568255492265),(1719,9298280542513306992820),(1720,12349472921),(1721,11812544665),(1722,11437499272096421175318),(1723,70373710807054),(1724,1094495120404078731),(1725,1053941280395296874),(1726,102816082665619),(1727,7158147443101709697162),(1728,76171292586608009307111596),(1729,119857236893723),(1730,1288149350664855566),(1731,4722848400468588486670),(1732,1121523865396641953),(1733,16980582641),(1734,3039519),(1735,579421830598381365356782805006),(1736,1139547611231748280),(1737,481935743770910742),(1738,117657945169943),(1739,8633913996085943459883),(1740,963872585039691799),(1741,117659959230487),(1742,8486186851289478258711),(1743,3357573160184586780686),(1744,54408008319304680359378960),(1745,1035926881885814886),(1746,3800277003555106373646),(1747,3800277003555106373649),(1748,569508638730345755353794609199),(1749,1053921484755820559),(1750,8486331036854822174771),(1751,3948013091778749390865),(1752,4722830383871055749162),(1753,9150620988537844391975),(1754,599206504549969763699110838319),(1755,986406529988247702),(1756,1094495120403939478),(1757,1094502817254269129),(1758,28455182449),(1759,183623408468015),(1760,1504258906229653551),(1761,1396163716999208998),(1762,1288061932712206361),(1763,1139544311555645621),(1764,1414180314800414770),(1765,26391433494550),(1766,97309933486102),(1767,19193520150),(1768,1292601818639646749),(1769,9298276039463032733856),(1770,747786514375139103323181146126),(1771,109412398870107956040917039),(1772,11745362065),(1773,1433745),(1774,1094477526070567051),(1775,972895731106341011),(1776,2351385),(1777,157233317101585),(1778,1288079525166833681),(1779,2535600817310809674953263623241762),(1780,1010195646232350740450671951938),(1781,747804643539490373091471999016),(1782,123617129618052973334986786),(1783,1666447868389384290),(1784,10330856755609085313032),(1785,1914089222441812010),(1786,132505513279574),(1788,4125806661722910743014263376384913609589063714),(1789,1121530463808970936),(1791,136905573728409),(1792,963856087936098331),(1793,563012083009732650),(1794,873786299177443473),(1795,14351864157160289263626),(1796,1507485),(1797,8966135553199758000274),(1798,16174669984),(1799,117657408774230),(1800,131955757809750),(1802,1794205),(1803,117653516017691),(1804,117659489140822),(1805,1441949),(1806,28992053361),(1807,24764194929),(1809,136905506881717),(1811,1292591923102179357),(1812,7627097211311223121392341482930224),(1815,2028404386284037923464322595741730),(1816,1441937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576540,get4 s2576540 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576540 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9c50184e31651 0x14c0a3886d0116 0x4e604781828117 0x2e9209ec6cd0cda) (w 0x366c0c341838342 0x274436c866d1992 0x37e2198ce171086 0xd243af893f121a)) (q (w 0x1a5434c808104da 0x6640c387a10fc2 0xd7c401888f0342 0xbdc16282fd039e) (w 0x366c09e8d7505c6 0x385c1988cc90f82 0x362c44a86090c62 0x22c44b8843052a))) (q (q (w 0x174415885900a6 0x241c1294053828e 0x22e1e28ae880bb 0x4f6142827f1009) (w 0x380a0a3c0dd11bd 0xb2c64a427f89f2 0xedc1c442859926 0x18aa198c6a71b22)) (q (w 0x2b8c2fe854d076e 0xf861528b788713 0x160a2bcc0810f41 0x380442c45ef96de) (w 0x1b562fe8c7a8d8f 0x1b9e54489d50ac1 0x29923a7c08f1219 0x52c53b49398e82)))) (q (q (q (w 0x261e047890a92e3 0x27a24efc0811219 0xf144e94a2f9696 0x2a060ed8cc493a7) (w 0x2b8e51c895d09d9 0x13c258dca0309dd 0x15943fa4b51833a 0x2dbe51c864d0bf6)) (q (w 0x1b4e10b86d31219 0x2dee3f685e10fe1 0x2c9a62ec083164d 0x2044cd4c95811e) (w 0x37f661780e69bef 0x2ada5f0cbe10c9d 0xa7a700c0f3129e 0x293214fc6e90d86))) (q (q (w 0xe344e24a4d881e 0x380e04089a2938b 0xd021ddc3bb0091 0x4a709c35d047e) (w 0x300c34a4c97992e 0x39a70bcbd9081e 0x114c6b14e21811e 0x99404782529c4b)) (q (w 0x38b60478c389c57 0x373a719cc390f71 0x4c6bf4e3581ca 0x353c3774d7f8386) (w 0x5c009815e9c6f 0x38ee04087a89c73 0x231271ec0810f59 0x2f5271fc8cb0b0a))))) (q (q (q (q (w 0x390615b8011045a 0x3802683cd070679 0x2df2721c28b025e 0xbb22b5c0670ad6) (w 0x6ae00680130356 0x228a5bec0dd185d 0xbca722c7eb026e 0x1a745ec4bdb97b6)) (q (w 0x392609a8a7e9c8f 0x268c32780dd17b5 0x392e1458aa497b7 0x2f6a726c08f17b5) (w 0x4d434d4e4f8102 0x394e0ef8cc49ca3 0x395628685090c29 0x211272bc53f0c59))) (q (q (w 0x1b9272cc88d01e6 0x2e841a04e5b828a 0x397611183409743 0x57a72fcd291571) (w 0x3682730c0090016 0x4126d0c00d002e 0x52c41e4e638596 0x17ee2fd862a9ccb)) (q (w 0x23120d5c1050355 0x68c12b49c39386 0xd9c52e4e67834a 0x358c3154e6986ca) (w 0x39ae336890a9ac7 0x492736c69d130d 0xc5425440438086 0x73c6704e6f8956)))) (q (q (q (w 0x39c6154833e99c3 0x39ce00a80190dc1 0x4c00680170de9 0x39d61c687e68deb) (w 0x4c00680170dd9 0x201c43788f29cef 0x21f44794807913a 0x246a437c813115e)) (q (w 0x39e62e985d50192 0x147273dcd530d99 0x25841844e7d87e2 0x258614582e28613) (w 0xcf273fc5f50c51 0x102c372496192c2 0x11841c584629d03 0x17244d583368717))) (q (q (w 0x2bae10b8aea9357 0x2ba26fec0dd1bf9 0x12b23a3c2170e8e 0x35fa1e5c1490796) (w 0x73c66e4e83847e 0x2e4c14181049d0b 0x3a2609a81889d0f 0x2f62745ce470e41)) (q (w 0x362c4624e8d811e 0x382a747c8c71182 0x1e9a748c105002e 0x3a22749c8611bca) (w 0x23c6c24e95811e 0x23046a188c49d2f 0x70463d4e99916e 0x11c62e584709d37)))))) (q (q (q (q (q (w 0x269a74ec1051c15 0x85c4604e9f826a 0x242c4344ea190c6 0x70c00b81aa9d47) (w 0x3a965ed80e68357 0xa22753c135122d 0x3a92754c1bf0382 0x218a752c0e7011e)) (q (w 0x334c41e4bff97fe 0x3aae69788cc99a7 0x4d412a89070319 0x4d43ca4907811e) (w 0x23bc1368ead8f3a 0x26ae27c89aa9d5f 0x31ea749ce931141 0x3362758c1c10bf2))) (q (q (w 0x1f8444687a10102 0xcfc4b5815e9d67 0x2e2e0978b8a9d6b 0x1e8275bc0dd14e9) (w 0xc2c67a4eb99c06 0xd841af827b0502 0x5c6938e9c9d77 0x4c00688089d3b)) (q (w 0x52c4334ebd802e 0x9947264ebf914e 0x2e7a761c35d1d83 0x35fc19e4ec5861a) (w 0x1f42764cd291d8f 0x2040c54ecb9c6a 0x9ec1438e769d9b 0x3b360728ecc9d9f)))) (q (q (q (w 0x62452180810f25 0x3b4e6f187a09da3 0x226a086c10d02dd 0x3a343f84ecb9d96) (w 0x249618789249dab 0x18fa76bca4b0dd5 0x3b6644d889919f2 0x3b6e0c48a471951)) (q (w 0x5dc0bd845501b1 0x3b7613d835a82ef 0x2cba4bac10512e9 0x35641778101017e) (w 0x7043004edf855a 0x29a46398d108c03 0x355455c4a698b36 0x11d401b8bea9dc3))) (q (q (w 0x2f2c57c4ee385e6 0x244422788d49dcb 0x108c62585d70a4a 0xe042298a58889f) (w 0x3a8c4544ee79222 0xb361ac82cc9d47 0x3ba618581051b01 0x2b62775c1951799)) (q (w 0x3602689c1bf1a26 0x149c3914d818616 0x289c1898d111ddb 0x6c2777c2ad05de) (w 0x33d2778c0fb01fa 0x35aa76bc8211dae 0x255a677c31319de 0x292c4644957811e))))) (q (q (q (q (w 0x23c12a4ef3919a 0x2dec47487e69deb 0x21a410b88c69def 0x270c13f88ca9df3) (w 0x234c46788bd118a 0x1aac01b8bf89df7 0x2fe62378473155a 0x397a729c1bf1ca5)) (q (w 0x342277ec3131a06 0x3bcc4654d098542 0xc3c0df8d6c9de7 0x3bfe13e85b89adb) (w 0x3450d4f018b1e 0xf847808a1b820a 0x166c6c58c5718e6 0x5d42578e609e07))) (q (q (w 0x3c1e31b8c7a9e0b 0x17c435384670ba5 0x3c2e2b1864c9e13 0xbb455c81fb06b9) (w 0x164c2248a589e1b 0x3c3e325864d0c06 0x33f64ae8cfd0c05 0x2ab41878d590359)) (q (w 0xf845228d7f06e2 0x18c2d2849b0ade 0x3c4648082ad067e 0x19341b08f050359) (w 0x33f44fe864a9e0b 0x33f61408ee093fb 0xbbc17981fb1a51 0xc3c50d4ee186ba)))) (q (q (q (w 0x90c0638f049e27 0x2404522833f047e 0x1b4a782c2ad1bba 0x1fac3d4834d0102) (w 0x233443188c111de 0x3c5e12382889e2b 0x216a78cc6c71da5 0x1a6a78dc7db026e)) (q (w 0x14fc65b469b8102 0x4a422580da9e3b 0x36e07c8d0f08de 0x3a2201bc0371339) (w 0x3394662444b8102 0x15dc64c499d9572 0x33963d787a70f52 0x23244608d311849))) (q (q (w 0x31b62bb8c6c984b 0x22ec45b85e11841 0x1f8a610c8b9117e 0x2a5278fca7511be) (w 0x149c6664f218aee 0x167c156813f1a12 0x3c9648b82529e47 0x228a72fcc0d1cbd)) (q (w 0x178447d4f2793d2 0x1f8c4e987e89e53 0xbd42938c4a9e57 0xdec0dc8ee89e5b) (w 0x1bb2797c30f0626 0x1c0e3708703136e 0x3b3a798c0850f55 0x362c3004ecf8502))))))) (q (q (q (q (q (q (w 0x34160608d049e67 0x326279ac31d1319 0x362c6b64c998caa 0x3cde26f864a9adb) (w 0x379a352c1a50d49 0x69c7174de78352 0x38160c78e049c5f 0x28822f7c50b0bdd)) (q (w 0xc4c6b54a21834e 0x12c625883409ad7 0x379a79bc5f71e6d 0xc2c69a4de78a1a) (w 0x3ce6082833c9a6b 0x309445c4f3b934a 0x34c45074c259196 0x3cf63e588cb112a))) (q (q (w 0xc65b380311721 0x3b1a5b3c2431afd 0x3aa466f4b91820a 0x3cfe11f822c9d8f) (w 0xd7a65cc2811971 0x3c4c7704f418616 0x6f478186009e87 0x1664684859b1e86)) (q (w 0xbbc65e8ee29e87 0x16d46044cbd9e26 0xc2c66f82ef1813 0x3b8e7a18f33197a) (w 0x17b42f5830516ad 0x2d5e30a861d0b62 0x37436180870315 0xa2c15e82ef0536)))) (q (q (q (w 0xb5458c85c50826 0x24d43b0864f0d3a 0xd3c14d408785ee 0x20459d87d0857b) (w 0x1ea2789cc6f0bc2 0x2cea7a1c7cb1d9a 0x1e543d88b3b8102 0x2e140b3863c9e8b)) (q (w 0x2cec3e441678aee 0x59c7654b858f4e 0x3d0c7688f45170a 0x193c3b9869d1e26) (w 0x2cec3e34ecb91da 0x23ec2cf8f478f4a 0x193c789869d1e86 0x3d2e04789909e93))) (q (q (w 0x1f32765cf491d95 0x3b2c7a4c7ab1676 0xc14611809e9d97 0x43c07080df0606) (w 0x23b475c8a4b0cf6 0x1e8444a808104da 0x223c43587e1112e 0x3b2c3e0889b1006)) (q (w 0x1f3c59d88988cf7 0x19ee33d8b3b8f5a 0x4d414583431961 0x3b442e3820f025e) (w 0x1a743b0845b04a6 0x193c49a89a3127e 0x1784040826d0f0e 0x1f343e887cb0f26))))) (q (q (q (q (w 0x3b4a765c47f0f62 0x1a7407084031c6e 0x1204241864f1d72 0x21ac3f087a1112a) (w 0x3b2c3e08803111e 0x21a33dcb3b0cf6 0x2c642e28369034e 0x3d1a043c9350ec2)) (q (w 0x16645c284f90b36 0x3d147688135010e 0x193c789869d11e2 0x32c2043cf490cf6) (w 0xa2c0978135067e 0x19b43b085c71da2 0x268c481893508b6 0x11fc3c980810bc2))) (q (q (w 0x11fc3d887cd0fa2 0x4cc4de4087810e 0x308c04f8ed304ce 0x37c087867f0cda) (w 0x240c181830501c2 0x223c4018a4b1346 0x116e3d0808110d6 0x132c2e382bd1db1)) (q (w 0x1c1437786c3082e 0x4cc09a8d4f0cc6 0x12042418ed317b2 0x37c33687730ec2) (w 0x23b449a845b01c2 0x1e8404089a31206 0x21ac67c87e1112e 0x1f0444d8803111e)))) (q (q (q (w 0x67c59d82d5010e 0x3b7a043c1990342 0x2cbc3ce42bd9b02 0x240c336818b0102) (w 0x116c5978d9888b7 0x19b4768812f026a 0x6840cf89031e8a 0xaf222dc0870332)) (q (w 0x1f4215ec2ad0936 0xaf4777467f88fe 0x268c33680dd1e32 0x116c3d080811206) (w 0x67c0d08199010e 0x90c74389dc810f 0x31241a0833f16ce 0x116e2688ae2857b))) (q (q (w 0x3b4476947059a12 0xaf409789030cda 0x67c0d0824d1a12 0x380c3ce4803810e) (w 0x3d14435c1351b32 0x240c3368f191da2 0x6840cf8803137b 0x326471e48038332)) (q (w 0xc3c1ae826504a6 0x4bc1a0820f16ce 0x1af43a98f431da2 0x193c4768f470cda) (w 0x15d41268ec71206 0x3acc1268ec71892 0x167c2cc8ec708b6 0x6640438803049a)))))) (q (q (q (q (q (w 0x3b42401c19f0342 0x240c7a2866d10d6 0x67c40189bc90d7 0xbd2401c1990342) (w 0x6405f8f051dda 0x90c32684d102be 0x240419f8063045a 0xabc64d49dd855a)) (q (w 0x2b8e2ee84b70966 0x26f612689dd1379 0x1e4c5c2c4010f95 0x3c444358e109c07) (w 0x67c4de85990b3e 0x93440181990342 0x291c5764087810e 0x21ae0728a749007))) (q (q (w 0x21e04383131d85 0x1e9a4dec3710ba5 0x85c7508e1184da 0x13cc57e84a29c6f) (w 0xf5e1eb8b0e9d0f 0x1fc2759ccb110b1 0x131c3ed4eb98282 0x11fc4784ecb90b6)) (q (w 0x347c67a88051da3 0x32d43814ed98f6a 0x355e1558d568e07 0x3b7e5678a4b0da1) (w 0x3bb65258a430fa1 0x33e47768a430f99 0x355c0bb812f11e2 0x13c457e847709d2)))) (q (q (q (w 0xc2c17b8a2909e6 0x28a6481866d06be 0x5fe270817f09dd 0x91411f8a291675) (w 0xd84187824d0512 0x3572270c08706be 0x1ed467a880501ca 0x138413d8ebd0dd6)) (q (w 0xc3c1b089351292 0x1386043835f0616 0x1fc4514c08117b1 0x1382776c7af1152) (w 0x292a270c08716d2 0x1e2c4544f198e4a 0x3d1678c87d110d2 0x1e8442c8de51119))) (q (q (w 0x21943c588a49bcb 0x2cec6f28f450f9a 0xc3c1858ed904f6 0x21c1af836105ee) (w 0x1386481866d09c2 0xc443c5c08706bd 0x55c33d44e189c2 0xc3c144823f0682)) (q (w 0x21c126835f06c2 0x11fc402467b89c2 0x9ec6f2ced70f6a 0xd7c1b082f70616) (w 0x19ec75d8f459972 0x19ee0438b69010e 0x226c3e88f13141d 0x1da41af82f71e32))))) (q (q (q (q (w 0x2cee0438b3b11da 0x1fc2789ca750fe1 0x226c3e8886910d6 0x21c7a28b3a9e33) (w 0x2cee0438b3b1d76 0x39453a8cd50fd9 0x2cec3e6889710ca 0x240c33684e1010e)) (q (w 0x13860438b690cf6 0xbdc1858de519e9 0xd7c1b0827d0cf7 0x2da42708087124a) (w 0x8146b544e1810e 0x2cdc2704b3b837e 0xe3444f44e1810e 0x3d162318b951bcb))) (q (q (w 0x3d1e481866d1b09 0x3d26207879715d9 0x35942c58b671e75 0x139c37a4f3b9892) (w 0x240c38f8f4909e2 0x1bac40287fd1d7a 0x3d244f28f069e93 0x13c426f860309a2)) (q (w 0x1e2c18783611e76 0x1e2e04384e11e82 0x103c7648a9b0ff9 0x13442738ebd0dea) (w 0x237437584f1097a 0x24944028f41124a 0x13847a0878b11ba 0x13860438b37010e)))) (q (q (q (w 0x36023c5c0871455 0x28ae1568901047e 0x37ac1ee836b1265 0x15dc10b8dd70abe) (w 0x2a6e77484e09267 0x14e429b840311e5 0x2d5c6f5c5ed0bd6 0x218c658879d141e)) (q (w 0x21a442e88550ff6 0x1d4c42c87bb10ce 0x24ca774c8ed0ed2 0x14e429685370bd6) (w 0x2b3c4788e550da2 0x2a244ea88ed0ed2 0x1c947a4c787127e 0x15dc50b8dd69e9b))) (q (q (w 0x30147a688d3117a 0x27544768753042e 0x11fc4db4a179512 0x285c46287c9116e) (w 0x3d362bb8c98942f 0x226c44c88911126 0x285e4768753142e 0x9ac489850718bd)) (q (w 0x1eba489c5771bae 0x1dcc3a989130102 0x143c54489d511da 0x68c3c3893f121a) (w 0x243471e8217180a 0x2b3a62fc787127e 0x22b423f8a0f1bd6 0x1e9c40788790f92)))))))) (q (q (q (q (q (q (q (w 0x317c46288c71126 0x23b43b482d5142e 0x285c7a18894942f 0x285e481866d1dd2) (w 0x317e567852d19d5 0x383a6f5c4010f25 0x33b46f58c5f08fe 0x17ac1fd886e98bf)) (q (w 0x2b3c47885350bda 0x1f2c3d488b908fe 0x317c46588cd112a 0x285c2cf8e870746) (w 0x16ec54d823104f6 0xbdc1888a2b04ca 0x1e2c043836106be 0x2cb417a4a1789c2))) (q (q (w 0x25240e281050bb2 0x23c449a8c050bbe 0x1ff46bd847f042e 0x1ed467a8d27100a) (w 0xc2c188826504fa 0x29a41af836105ee 0x9343c58a170b32 0x347250bc4e1010e)) (q (w 0x132c3744a2b9e46 0x1f22534cbbd036a 0x169254dc89308fe 0x8fc7644b2d849a) (w 0x317e7a0890106c2 0x21644338ed10f75 0xd8478385df05ee 0xc44270878b18be)))) (q (q (q (w 0x38f60438a1706be 0x3400980170e05 0x24fc3a74703900a 0x2a6c478474f8f0e) (w 0xbdc71e874f118a 0x177c132835f0622 0x285c04383611e0e 0x38f613d8c588e9f)) (q (w 0x380a743cced1195 0x2242507ce87141e 0x283c44c88951a86 0x2bcc2ef88ed0ed2) (w 0x382a507c24d0512 0x380e0828017092a 0xc44507827b1a4e 0x3d041af836105ee))) (q (q (w 0x13843a7859f010e 0x380a3a7c78b142e 0x1d3c46e892518e6 0x13840438a171e82) (w 0x138613a80e6810f 0x1d3e187808706ba 0x23a23c5c5a301cd 0x2cfa3b5cc990ed6)) (q (w 0x17843b54a0f826e 0x2fc175476b8aee 0xcfc12c822702be 0xfd42af4a17867a) (w 0x1c243ac818508c6 0x32643ae87530d3a 0x15dc4b287ae8ebb 0x1d7606e8ceb0eba))))) (q (q (q (q (w 0x23a42bb84f90cb5 0x33e444d88971122 0x1c360465b8eba 0x22544b287a8800f) (w 0x196e06e865b1172 0x224c3d38965116d 0x326232dc0dd0cb6 0x1b0627c857711fa)) (q (w 0x1d763e387cd0fa2 0x226c44b86c11121 0x1f2a360c75d08fe 0xbaa3aec89508fe) (w 0x83c12c812f0cb6 0x994694833d067e 0x258c7a68cf28cb7 0x994360820f134a))) (q (q (w 0xd6432d8a9b0eba 0x23b43a9808704e2 0x2b3c76f8cf08cb7 0x224423f87c68d83) (w 0x1f342f087d08ebb 0x14b430b8cf908fe 0x23f679e86c10eba 0x1da432d835d05ee)) (q (w 0x39c0d0874f11da 0x61232dc087033e 0x15743a4869d0106 0xcf419f820f025e) (w 0x3942bb8cc31a52 0x340259fc8990f9e 0x19ec4d1822100f2 0x13e40728b3f06b2)))) (q (q (q (w 0x231445e87cf0f5a 0x233c44c88d31196 0x1d3c04380e70cb6 0x1daa32dc1a1033e) (w 0x2194431885f08fe 0x21843dd885910d2 0x33e443587d08cf7 0x1d3e64c88fb0aee)) (q (w 0x1dae45f834d1841 0x23ec3a78c6d118d 0x1d3e77b876b1932 0x32642bb867f1135) (w 0x19fe3a78a9b0eba 0x22543e588ef1485 0x1dcc336867f0e9f 0x23b448187530ed2))) (q (q (w 0x1da447e467b8cf6 0x9941ae82f711da 0x394724467b8cf6 0x22643e788670fde) (w 0x66432d867b0cff 0x1684073465b833e 0x1c241c684628cf7 0x1e92384c8e90ed2)) (q (w 0x196a47ec99f1682 0x75232dc0870cf6 0x21c0d0865b0b46 0x13e422e89ee8cb7) (w 0x11fc3d887cd14ea 0x11fc1a687b088bb 0xd3442c4a439962 0x39a521ca430fc2)))))) (q (q (q (q (q (w 0x30860438b3f8b3a 0x20c4c8465b8cb6 0x226c3d787d119ce 0x3b62701c47f19f3) (w 0x9c413a82f70616 0x3b4604380e69c17 0x21c0738e0b06bd 0x3747244e0b8cb6)) (q (w 0x196c5b48e0a9c93 0x1b063608ef29c17 0x196e32d8e0b06c1 0x4fa705ce0d01cd) (w 0x344409fcccd1a6a 0x3b6615680e7143e 0x290e23b8a43145d 0x217c3e3886b0fcd))) (q (q (w 0x21ac3f74ee99122 0x3bde44c87cf10ce 0x36645ab80990315 0x2d5a79ec7bb0f3a) (w 0x21ac4d187950132 0x23b43b4875301ca 0x6227a1c9030cda 0x1e843638b570132)) (q (w 0x23b43b487531e86 0x32625abc9030cda 0x4d42bb81890132 0x2d5c3c987b10f92) (w 0x23b43b487531e7a 0x236446b89030cda 0x235e49a89f50a5a 0x3bdc46b8a431535)))) (q (q (q (w 0x684774874f1e32 0x240c3b9866d0332 0x3b6407385a111da 0x168c0cf865b010e) (w 0x10b232dc08701ce 0x1c944db48d793da 0xc3c4ad870291b3 0x39c1af82f70616)) (q (w 0x168c5b4865b010e 0x196e04380e70cb6 0x34442ce8d131571 0x1c0e2cc8723055a) (w 0x2f6a32dcc210cb5 0x16c42bb8a439b56 0x1eb25abc8ed0ea6 0x393c3d24b699c9e))) (q (q (w 0x30847278ce49843 0x684476875316d2 0x2da6132835901ce 0x1c943604ce586be) (w 0x393e17b8b691b57 0x13c42798cdb114d 0x240c040866d17b2 0x221c3f78ebb0f5a)) (q (w 0x196c5b48ce51c9e 0x16416286a49c9f 0x157431e861703de 0x257c47285190ab6) (w 0x1d543ab872d0eb2 0x13e42f085b10ea6 0x20dc419852d0aee 0x20bc41c883b1062))))) (q (q (q (q (w 0x1e3c1c146a5906a 0x121c24686c1110e 0xd7c17b84f308ee 0x9945b486a51c9e) (w 0x622352c3270cb6 0x1e943f3808102ce 0x33c4296860d116e 0x16c463686168c1b)) (q (w 0x1dcc3b487530c1a 0x34bc481866d11da 0x2c645ac89a28c1b 0x22e43d484f90102) (w 0x1cb64648d311182 0x9b43d28c6f1a85 0x1da423b872d0c1a 0x6640d088ed0d82))) (q (q (w 0x684676460d85ee 0x196c1ae860d1196 0x39c35283610d4a 0x37439e8a1a8c1b) (w 0x19b40c4818b025e 0xc2c187808f1206 0x1836073860d1d86 0xab43918d091999)) (q (w 0x22e413687a48d4b 0x1cf6047814c8e5b 0x126c6c08a2b06b9 0x126e30682ad0d4a) (w 0x39da306c4010f4d 0x9946798d7b1e9a 0x2c8419d46a584ea 0xbbc17680dd04b2)))) (q (q (q (w 0x23b43a986a50542 0x2a3c13147559986 0x1d563aa835c8eb3 0x3f40d782270eb1) (w 0xaac1508c4101ba 0x14640e282ed05e6 0x231c45f86d109f2 0x27d4468888b119a)) (q (w 0x2e2c19d4759926a 0xd7413a8d2905de 0x13e42bb855d041e 0x233c46588bd118a) (w 0x196c66187590eaa 0xcee54489d50936 0x368a352c2710d49 0x39dc68f86170a5a))) (q (q (w 0xb9c5e980928eab 0x8841a0833d00c2 0x1a941b08d010342 0x1b0423b87530cb6) (w 0xc2c18787550442 0x23b43b4833b05ee 0xe145a240938936 0x1e427c85170316)) (q (w 0x233446388bf0da2 0x24c1388d0111a2 0x1b0423b87550442 0x193c34e849b0cb6) (w 0x24d44fa88ed0ed2 0xcec187830b05ee 0x2bc070865e8127 0x1e435881890316))))))) (q (q (q (q (q (q (w 0x15746808059043a 0x15dc118822114c2 0x231467b8cf509f2 0x234c46588bd0f9e) (w 0x24c467881b110a 0x275419d830b061e 0xc9c3278a890d3a 0x4fa049c49b049a)) (q (w 0x1c8c0498d11055a 0x36a049c49b0b42 0x298c1ae8b690922 0x2be32d80930622) (w 0x36e66181db1a51 0x343c07c82f3015e 0x2be32d80930622 0xc4409fc2651d49))) (q (q (w 0xc4405785a11ae2 0x33941ae40938126 0x39dc70f86a4815f 0x9c413a824d12c6) (w 0x217c3b587e6843b 0x218453a87e88677 0x66419d8c990aee 0x1dcc3a9864f0d3a)) (q (w 0x374697849b91da 0x1a96544875f184a 0x231c45f86d119b9 0x97435546b191a2) (w 0x99414582a30d4a 0xa8e049821d04ee 0x1ac2352ca830f51 0x3740e286a50936)))) (q (q (q (w 0x9dc15182ef05da 0x99449a89f5015e 0x9dc743835f0126 0x36aa057c35d015e) (w 0x2bc1ac82a385ee 0x126c67b8efa8937 0x13ca24dc0af0126 0xd345bd46a58332)) (q (w 0x21942798199145e 0x11dc3b985e11186 0x23b43b486170d82 0x2dec75b84728d57) (w 0x13e44f786a5070a 0x1aac46888c710d2 0x1a7432d852d0c2e 0x27d447687690c9e))) (q (q (w 0x24c3608477126a 0xcea355c0af05ee 0x11dc47687730d4a 0x15ec2658a948677) (w 0xa4435287850fd6 0x309443186170902 0x233469888c10f96 0x1aac464881310fa)) (q (w 0x11dc3aa82310676 0x2a2436087690ebe 0xc2c17b809311da 0xcee057830f0622) (w 0xf7c21f85e911e5 0xf7e1a68bbd0c7a 0x14bc1ef8e1b0fdd 0x22cc442881b0a62))))) (q (q (q (q (w 0x1dcc11884f90aee 0x26846de89cf11da 0x13e447a89cf0ab6 0x231467a8dbd0aee) (w 0x234c46588bd10ce 0xc3c24d833b119e 0x2be04980af0616 0x19042ef8d4b1d95)) (q (w 0x264c64c433b8c7a 0x37478943df8aee 0x7141af82f30332 0x10fe34e86bd04a2) (w 0xd8c24dc1a10f5d 0x3be421f826504da 0x6845ab443f90d2 0xf7c1af81a11c22))) (q (q (w 0x1d4c327852d087e 0x51c454443f91da 0x8741528bf105de 0x1a741ae88690e46) (w 0x51c450452f8c9e 0x8741528bf105de 0x1fa2298c8610e46 0x14c41ae457b8332)) (q (w 0x10fc073852f07be 0x193c476869d0ea6 0xf7e05780930cb6 0x85c489834b1735) (w 0xbbc0a3889e887f 0x39c67982a517e2 0x202c2dd8265087e 0x273c3b9835d0d3a)))) (q (q (q (w 0x36f432788ed0cd6 0xf7c45f885f116e 0x2bc04987230cb6 0x10fe2ef8d4a87bf) (w 0x2ef4263863d113e 0x85c5cd452f869a 0xbbc0a388a28a63 0x1c8c10e82a517e2)) (q (w 0x6643f5414790c6 0x14c41a6835f054b 0x2334132814701ce 0x218c327869d1182) (w 0x24c32d83df06ba 0x6cc4994147815e 0x3d2448984830902 0x22fc42f88b70f8e))) (q (q (w 0x275446c880b1156 0x2a2435e87530ee6 0x874073864f11da 0x2bc2dd809305aa) (w 0x994188830b05ee 0x11ba0d9c14706b2 0x216c5ad8407168e 0x239430b85df1a96)) (q (w 0x11dc3a987570e2e 0x14b417b89151932 0x132431d421d8aee 0x100c20243df8bd6) (w 0xd3c202c1b50807 0x9bc3fd885510ba 0x1f6c1ef833b043a 0x15dc0d081990f3a)))))) (q (q (q (q (q (w 0xc3c18587fd0462 0x2bc391865b06c2 0x87604981470366 0x6843ce826f0809) (w 0x17ac2f6847709e6 0x23942d886170c3a 0x8743bd87790cd6 0x21543fd87fd0462)) (q (w 0xc2c17b809310ba 0x15dc2968147061e 0x1e5404c890a843b 0x6840cc834d0fc6) (w 0x352c2798477145e 0x11dc2d886170bbe 0x19ac34e87690ee6 0x36f432788ed136e))) (q (q (w 0x1c8c32d8577043a 0x14b40a382f7015e 0xd34263810c8133 0x6643f4814b1e3e) (w 0x177c6a584f31142 0x1a443b484770c2e 0x193c47689b70d3a 0x196c04c88610f92)) (q (w 0xbdc05780930e46 0x26629681470622 0x3a8c086c0830f5d 0x177c6a584f30342) (w 0x1a743b484770c2e 0x26432788ed136e 0x24c391865b0a5a 0x2660a382f7015e)))) (q (q (q (w 0x1dcc2978e1b0fcd 0x217c45b857711da 0x1c8c32d8099117e 0x2660d980af0126) (w 0x6ce6a584231dcd 0x131c0a085570f01 0x23341a681b31146 0x25dc47687731182)) (q (w 0x277c07341b39512 0x6641b0826504e2 0x6cc3f58eeb0f52 0x218c73b864f0d7a) (w 0xc2c18780991182 0x24c391865b028e 0x10fc6994099815e 0x1fbc1a68bbd0c7a))) (q (q (w 0x375c2898c04828f 0x9c42d880e71386 0x33d40cc836104ca 0x51c704830b061e) (w 0x23b433589cf0ee6 0x15dc433865b1b7a 0x22f446988cb118a 0x24c39180af0132)) (q (w 0x23bc54c87a88133 0x193c34e80af8342 0x6ce0d08c26828f 0x23c5ed8eaf0311) (w 0x684327869d043b 0x24c2d080e706be 0x684697426f8132 0xf7e2f08d228677))))) (q (q (q (q (w 0x14b44cf8de30f49 0x1a740d083df0c2e 0x19ec47687690c9e 0x9bc04982f70132) (w 0x9bc1518093028e 0x68429087ae828f 0x193c23b869d09e6 0x21a43f888d11dbe)) (q (w 0xbdc0498147119a 0x4bc4f9414784de 0x36140c480dd0846 0x193c34e808f1346) (w 0x236442f42a38366 0x2b9453443df85ee 0x14e429b85eb0bda 0x23b43b98acf11e2))) (q (q (w 0x1f9c6d182310e4a 0x236440588751156 0x27ec5008ac8880b 0x10141ef443f8846) (w 0xc3c18582f70546 0x1684073865b04de 0xa8e0498099028e 0x5046b4828b0ecd)) (q (w 0x1dd421f88a3098e 0x193c34e866f015e 0xa8c43187eb069a 0x2640a3865b06f6) (w 0xcec46c41478126 0xbdc0a388cd117e 0x6fc540414784de 0xbdc0cc8daa84df)))) (q (q (q (w 0x318a151c1471c12 0x51c0cc865b06f6 0x3a5407341478546 0x1a7404c87ef0b42) (w 0x51c04988670c9e 0x242c66a88a68133 0x256c3d680e70102 0xc2c1878cf51dd6)) (q (w 0x1a7404c819906be 0x51c04988670c9e 0x31bc0b387948127 0x2e8204cc7ab0f4e) (w 0x624097809904da 0x23b435e869d0ee6 0x6840a3c08f0c9e 0x24c2cf80e70676))) (q (q (w 0x27cc2038b6082cf 0x37454c812f1c8a 0x2a24617869d0ebe 0x20d40d087a90c9e) (w 0x196c0b388c91a62 0x2620b3c0930b46 0x1a743b981890802 0x266047864f11da)) (q (w 0x1ebc151c1351681 0x26604c88690fe2 0x24c07381a10b3e 0xc3c72943df82ce) (w 0x24c2d183de880b 0x23bc34d87a887bf 0xf7c2d180e70342 0x3cba0b3c09302ce))))))))) (q (q (q (q (q (q (q (q (w 0x3ec6668d271bba 0x344c6848f2301fa 0x167c15685a31dde 0x1a7410e80e687bf) (w 0x12ca10ec1a10c9e 0x131c57844838846 0x363c4d3828b1142 0x1a54495834d026a)) (q (w 0x15dc795452f9b0a 0x1a544ea852f0fd2 0xd343b6452f9b0a 0x59c1ef821c8a63) (w 0x378a10ec65b0126 0x68436c87a90cda 0x1fac46088ef134e 0x204792455790c6))) (q (q (w 0x6843d7826d0b63 0x21a43f88ef9026a 0x149423a463b919a 0x113c77382e70ba6) (w 0x23c297844f8846 0x8740d08c270b3e 0x24c0b383df01ce 0x39c2cf85570cb6)) (q (w 0x196c049816707be 0xf7c2cf80e70c76 0x168c32d809302ce 0x1af477a41678126) (w 0x59c09f8362843b 0x155e3928ef2827f 0xbdc2ab81471a5d 0x59c2cf813f01ce)))) (q (q (q (w 0x3c8441041478126 0x35ec23b84ef097a 0x2f3476b8e771a3e 0x59c049859f028e) (w 0x4fc187830b05ee 0x26604c8556828f 0xd3409a808f0da5 0x9ec37a8d7b0ffa)) (q (w 0xc3c185836104ca 0x2f34410463b81ce 0x59c04c863b8c76 0x4fc187830b05ee) (w 0x24c2cf814701ce 0x3c542978c268133 0x4fe75581e9011e 0x4fa0a3c59f089d))) (q (q (w 0xc2c18781470c76 0x167c1ef80e706be 0x59c049865b0132 0x6a04cc0930b46) (w 0x5fc2188b3313c2 0x355c0bb815702a6 0x2d941448245047e 0xd7c1b0830f0616)) (q (w 0x1c9476b413f8332 0xc3c09f8eeb02cf 0x6641af82f70616 0x264049865b07be) (w 0xcbc29c832a827f 0x62430b82150422 0x38406f890d04a6 0x1a743b4875f05ee))))) (q (q (q (q (w 0x2a245ed89a30d7a 0x5de2f0864f11da 0x1f22195c1990131 0x21e445688c302ee) (w 0x23c6138d87101e 0x361a0bbc0e703d2 0x231c43487af04da 0x143c047855702ee)) (q (w 0xd7c18882f701ce 0x167c049813f0656 0xc2c0b341778126 0x10140b3c35f05ee) (w 0x3bac09f80930656 0xe0a0bbc09902ee 0xb9c3c78a011826 0x13ca197c37b1896))) (q (q (w 0xf7e17385d708ce 0xf7c23a85d11e59 0x5fc488832f0a4a 0xc3c0a38289048a) (w 0x9163a5838282ff 0x196c1af817f06c1 0x9946d7417f8126 0x7a45fa432f86c2)) (q (w 0x3af42bb808f078a 0x1ff473b88211af6 0x3bac1af830b028e 0x5dc2cf817f1972) (w 0x196c09f80e70656 0x24c2d180990126 0x1eb40d08eba8127 0x24e04988cb0802)))) (q (q (q (w 0x16e204ccec301cd 0x4bc62b834116ce 0x23c4d1818901ba 0x264185830f06b2) (w 0x196c07389030cda 0x23740b340998126 0x24c04c813f924a 0x171427c8a428133)) (q (w 0x51e544875f0bc2 0x51c3f6853110c9 0xa2c1ae82651842 0x193c33789271572) (w 0x3745fc414781ce 0x19b452584771b9e 0x230a0b3c0e71206 0x5de3f688651d3e))) (q (q (w 0x19bc0a382f702ce 0x6840cc80e70c9e 0x1fc422587ae828f 0x6640d0814710d2) (w 0x166407389030cda 0x4fc04c80930cb6 0x17a414d40998126 0x101c27c85c91632)) (q (w 0x166436189f3118a 0x4d409988a70cc6 0x37406f80e1025e 0x1d7c4d1818917b2) (w 0x240c54480810cda 0x6843f787cf0f5a 0x196c16a8199033e 0x234c442881b0126)))))) (q (q (q (q (q (w 0x23747a08cf4827f 0x20e4467813f124a 0x166c0498099117a 0x28a43ce40998126) (w 0x3a5c09fc85b0fb6 0x51e0d089030cda 0x2b8c0b3c75b15f1 0x166439181470846)) (q (w 0x24c38180e70cb6 0x33320a3c1990132 0x19bc575817f8516 0x4145f7429b8c9e) (w 0x1ff46bd829b1d7a 0x51c49288dd1e82 0x1664381872301ce 0x266049865b0132))) (q (q (w 0x1afc354800303b1 0x32b20a3c1a70cf2 0x7b40a385070a16 0xcd412b823b057e) (w 0x51e10b890d15d6 0x1a6449589d5127e 0x2620ecc14b0d2a 0x24c2ce80930b36)) (q (w 0x266187826e8127 0xcf41738c8f13f9 0x6f41ae859316ce 0xaf45c98c491aca) (w 0x30bc0ea426f9a12 0xd6477080dd19fa 0x24c768826f13ca 0x337c1878ec883ab)))) (q (q (q (w 0x9bc4f281d506ba 0x3cea0eac0931da2 0xd847a0835f061e 0x3c120eac09303aa) (w 0x3c440ea429b86e2 0xc2c72f41d58126 0xcae68686011d92 0x1774031829b0459)) (q (w 0xab44808723067e 0x24c0ea832b0b32 0x359412d89a483ab 0xcae323864c8537) (w 0x66450b84d1126e 0x17fc17580bf13b6 0x3c1c694833f1a6a 0xd6413882751aca))) (q (q (w 0x3c3a1efc09303aa 0x1840cc815f09a2 0xaf45b38d7d1a02 0x337c1878c491d92) (w 0x75404983df06ba 0xb9c647824887bf 0xaf45b3833d1a02 0xd7466f830f1892)) (q (w 0x359214dc5a10536 0xa6c1ef83611e82 0xa6e04981d50b42 0x97c1108ad91d91) (w 0xab4480872316f2 0x7542ce829b0b42 0x137c27641d58126 0x9941ac8e4c8537))))) (q (q (q (q (w 0x2df465e42bd81ce 0x16944f282bd19be 0x24c0ea80e7010e 0x1d4c3b48e28857b) (w 0x368c67a88ed0a5a 0x99417b830f1cee 0xaf41b08f4106be 0xaf604985a513ca)) (q (w 0xf7e37a808f1ca1 0x2baa225c4d115c5 0x108c225444f8516 0x349c08285d48897) (w 0x3c2c225446795e6 0x3d1c62c450b89a2 0x684285852f811e 0x39c04385a50332))) (q (q (w 0x155e04982bd03aa 0x39c2ab8ec106c5 0x1bd47248a1a8ba3 0x142c297827b0ffa) (w 0x13c2285c0e7010e 0xd84285863b89ce 0x174418785a51e82 0x24c0ea82bd0aae)) (q (w 0x23a42ef8f06857b 0x1d3c1ae893511ca 0x19b40cf81991dd2 0x1174707450b9206) (w 0x3ba42858eb31536 0x67c0d0874f1dee 0x240c33680930332 0x142e0ea893513ea)))) (q (q (q (w 0x1d3c77b89b71dd1 0x1e843638b408aaf 0x3acc54d845d0ba3 0x1d3c77b8ee90aae) (w 0xbdc18881990342 0x24d433689f50a16 0xaf42d081d51206 0x142e5078d5c88bb)) (q (w 0x23ec1c685df125d 0x19b4388867f1dd2 0x1f2a2abc5d11206 0x155c44a88ef0582) (w 0x6840cf81990e46 0x75415e845d0b42 0x1e4c15187b08583 0x1744759867f08fe))) (q (q (w 0x6640cf81a10582 0x2c7c4db42c183aa 0x33d46d1872508bb 0x3d044ad8cbb1cee) (w 0x1472160c2bd0582 0x101c1c285c9140a 0x4122abc46f08e6 0x36ec1da8c41041a)) (q (w 0xba41cf836d1986 0x353446a846f05ce 0x2cf41f0842317de 0x1bac0e28cdc841b) (w 0x31ea174ccc51af6 0x23ec17b85df1986 0x16846758ced136e 0x17460d08093057a))))))) (q (q (q (q (q (q (w 0x24220d9c1d50365 0xe1421889970192 0x374237847313da 0x19b44fa89e71e3e) (w 0x6640d98903126a 0x24c16085d108ee 0x27d406e85568367 0x2a2449a8a7f0ebe)) (q (w 0x219c3f784f9026a 0x23f40d988cf118a 0xaf416085a103aa 0x174423b81a10332) (w 0x98c48e8c7a8367 0xbcc17a83590e4e 0x11cc1c28997038a 0x361406e807908de))) (q (q (w 0x24d433689f51e3e 0x168423b8c271206 0x112c6758ced0126 0x6640d085d10366) (w 0xb042d0872303aa 0x10c20d9c093057a 0x13bc07d84d109be 0xe1423b847308d6)) (q (w 0x13e417b89ef159e 0x14b46bd86eb05d2 0x32a2174c93513ea 0x139c75e86f50282) (w 0x11dc277820d097a 0x240c38f82e908ba 0x368c6bd87fd19ea 0x6cc7a0895b1976)))) (q (q (q (w 0xb042d0872303aa 0x2ba0d9c093057a 0x256c73b420d8332 0x26604c820d1e82) (w 0x8344ad8cbb1ced 0x240c336809907c2 0xaf42d087230366 0x3b8a04cc1d50126)) (q (w 0x6ce07380871bfa 0x240c3368d85027d 0x112c0d0808f0332 0x166439181990366) (w 0x39c04c8093010e 0x7a448641b383aa 0x1ff432786bd011e 0x24947a088dd1af6))) (q (q (w 0x75407385990366 0x26604c859d0132 0x6ce04781d9130d 0xd7c6b2830f18bd) (w 0x142a0eacf4106c2 0x1e6441680e50106 0x20e441b87d70f6e 0x9bc043882b0e0a)) (q (w 0x24c04c859f13ba 0x9be0d0819f0332 0x1af40c48eaf04a5 0x85c481864f0cda) (w 0x1e9a15ec0e7011e 0xa8e15e87e90546 0x66404c859f18b2 0x11d2137c26f0342))))) (q (q (q (q (w 0x12cc29280651de2 0x108c268844b096e 0x1ff471e8360857b 0xf7c5e682a28583) (w 0x3d0420282c10c76 0x167c13781d501ce 0x1ff2151c0930132 0x3d0462c8cb9179a)) (q (w 0x7a46c18f248583 0xaf4641808f042e 0x75407380870582 0xa8c04c859f04de) (w 0x7646c241e98126 0x2f346bd8ebd011e 0x18ec15e81e91972 0x21c15185bb0582))) (q (q (w 0x9bc7a081d501ce 0x2642cf850f05aa 0x166c04c85a30126 0x2fc66740878132) (w 0xcf204cc1010032 0x35fa0eac2ed04b2 0x34a40ea41d98442 0x3943e541d584ea)) (q (w 0xab450c8a2683d3 0xcfc15581ac84b3 0x2704092426f8682 0xe3445d42a38252) (w 0x2faa15ecb9508c6 0x2d4c13742c1955a 0xba6165864a84df 0xed61d883b50255)))) (q (q (q (w 0x33ea1efc0c51a8d 0x104c740444b89f2 0x11761ed89ba8827 0xc22abc1990c75) (w 0x109c2ee40318016 0x3ec5f642af855e 0x18ee02383bc8ba3 0xf44259454b8a96)) (q (w 0xdc41b6846a8cb7 0xe041f687f48cf3 0xf440ad84b88cff 0x1a6e21289cc8d23) (w 0x324232dc65b14b1 0x123c33c41218242 0x1ac62438afa8d57 0xe061c0841f14b1))) (q (q (w 0x1b0646a867917ed 0x46c08e80cf007d 0x1f644d3883c807f 0x107457346c39096) (w 0x1762363c48f156a 0xe0a229c44708a6 0x645f345d990fe 0x2332368c37306e2)) (q (w 0x22a2369c6550ca2 0x22a2381c8c71952 0xfac1ea47059d72 0xfae79388a087ab) (w 0x3f43838d931011 0x194c465471781ba 0x20c3d147258ca2 0x12a23a5ca931346)))))) (q (q (q (q (q (w 0x1d5e52387558296 0x38c541475991be 0x3af410b8d9e8ed7 0x1db614182651af6) (w 0x1dd60a0834d1251 0x1fbc3d88ad30fb1 0x1dd61e287748ef3 0x228c3f185771561)) (q (w 0xcb44f4477b8e4a 0x1c7c3b9855f1952 0x36f448188ed139e 0x2a4a196c5770ca6) (w 0xf14196478181c6 0x22e04588a2865b 0x36123c7ce4b1ad1 0x360c04789a7125a))) (q (q (w 0x12a473687208faf 0x52c2cd8ac9080e 0x167407384bd190e 0x22843eb87e2905b) (w 0x20b62ce80e7105a 0x3bb4417c2651c61 0x1674073808f121a 0x32a439086bd0d3a)) (q (w 0x20b446388a90e0a 0x20b63528599097a 0x2552418c2831915 0xfcc5744833839e) (w 0x2a2434e89771216 0x1d521f9c4bd0c9e 0x20e620387d58faa 0x101c3abc757130d)))) (q (q (q (w 0x20e641c8ac89077 0xcb63f5832d0fd1 0x1e3e1a681410f1d 0x12f43c786a50659) (w 0x1dea46cc82d0e4a 0x236445084bd0d4a 0x167c41c48d9905a 0x20b439284bd190e)) (q (w 0x109c159483991b2 0x20e6352883891b3 0x1f8c6e280a30f85 0x1a7404388450d4a) (w 0x20e441687250c9e 0x1fac75087749073 0x174a474c3271182 0x1752479c6270a3e))) (q (q (w 0x1c8427b866f089e 0x52c1e28ca90e8e 0x175418c88d8889f 0x1d1e2c3862b0ba6) (w 0x2b2c643819919c5 0x242607187d891fb 0x39c352859f11d1 0xfcc32984bd0b46)) (q (w 0x101c40148e9905a 0x13cc3f58ae7041a 0x20b419384bd190e 0xfcc32988e90d4a) (w 0x1f5c45043f39072 0x168c3f1859f01ce 0x4ea3ebc3f30d4a 0x18fc3d1877d1b06))))) (q (q (q (q (w 0x1f8c279834d0342 0x23f42ef86a5097a 0xfcc45186530fae 0x13ca09dc839105a) (w 0x68477643f3832e 0x1c0c390869d09e6 0x39c25e859f0e0a 0x1df609d86a50b46)) (q (w 0x68434e8a990f5d 0x101c57684f30e42 0x321c3f887051592 0x234a3ebc8a9097a) (w 0x1a943eb48038da6 0xcb209dc77d0276 0xcb62cd87250f1e 0xcb4450859b0ef5))) (q (q (w 0x4ec24784bd0b3e 0x1fa42be8f2a865b 0x16742cc878501ce 0x18643f585ed0bd6) (w 0x27543b483010a5a 0x1f743d887d90ef2 0x23b43f787e70fa6 0x1de6043878f1512)) (q (w 0x270c3f787751189 0x1c94328859d0b32 0x22823bac3270ef2 0x228c40385990afa) (w 0x17b42f585350a66 0x2ef431f861d136e 0x21144af87690602 0xd340438a8911da)))) (q (q (q (w 0x1f0c3f1889f0ca2 0xcb41ed8775114e 0x123c2488d171402 0xcb609d8477097a) (w 0x230229ac2751915 0xf14530408b8116 0x13dc1458dd28afb 0x39c77c8561066e)) (q (w 0x231c38283270b3a 0x1dd43698a888eeb 0x1c744bb866f139e 0x231c38183c50e42) (w 0x1c0e38288d31152 0x21c4db830110a5 0x166445f86d3119a 0x234c3e887030b3e))) (q (q (w 0x123c24884eb1a2e 0xcb409d8477097a 0x1c8c5b68af88277 0x2bb43f4432d918e) (w 0x1b4e54489771022 0x101c23780dd1e3d 0x1b4e481866d0da6 0x19b43d18d831531)) (q (w 0x1b4e55189030da6 0x11bc5f380c10bb9 0x1c164a381868e07 0x49e06a80f5024d) (w 0x230226dc0fd09b5 0xcda3bac8a3089e 0x1a743378e93042e 0xc9c0a584a90e42)))))))) (q (q (q (q (q (q (w 0x1dee49683368ef3 0x228410b8d831b0a 0x13cc0d0808f0ef2 0x17542e9828b080e) (w 0x1674073859b0e46 0x3d41594779897a 0x4ea3bec46f0bae 0x85c538478f9276)) (q (w 0x231432a88c08faf 0x229c32a88a2905b 0x314c46c85d29073 0x3fa46cc5a30e46) (w 0x175c3be88e98182 0x1cf23bec46f1566 0x113c453473d9b06 0x37439e8655105a))) (q (q (w 0x1754391839708e6 0x1dd43be84270566 0x3a6c19388d901ce 0x113e12287228567) (w 0x1cf61bf837d0ba6 0x1a40d08b6b0a95 0x31ec1b08311061e 0x1c7437c8c150c92)) (q (w 0xdf425e8755078a 0x13dc3eb80e680d3 0x1a2188c5d518a6 0x85c78380e70b46) (w 0xc4414581af066e 0x52c3aa87210cde 0x20b439e84071072 0xacc0438b3d09b6)))) (q (q (q (w 0x12f43bc878f02c2 0x139c19383d50276 0x2bfc2dc40698276 0x9f43b64161993a) (w 0x17e43228161011e 0x4ec2ce80e700d2 0x52c56884a882c3 0xc460718c288567)) (q (w 0x21143e18217039e 0x101c3ab88a1113e 0x67c391808f0e06 0x39c25e84f30b36) (w 0x5b21eac3270b3a 0x1204066880700de 0xd1419b861b0d7e 0x1a3c49588e503da))) (q (q (w 0x1a5c6148f251686 0x373c10b8d830d2a 0x22843f187a30f86 0x101c3ab889d114e) (w 0x16e417b852b1982 0x4c118827d181a 0x13cc0d08717011e 0x37407c81610746)) (q (w 0x2cf42cd8d0d1e06 0x167407383d505aa 0x19142ef85bb097a 0x58609d80690bf2) (w 0x1f0a0f6c44f0e05 0x240c3368dc50da6 0xf563ea87e3108a 0x68405786550f59))))) (q (q (q (q (w 0x1a741938a9909e6 0x1d540a580af8e42 0x7b420383d51072 0x2ba21eac37d064e) (w 0x20e41e2814b015e 0x1e3c1ea8087105a 0x1a42fb84bd02c2 0x52c5af40698276)) (q (w 0x139c03440af8eaa 0x68429740698276 0x22e20b0c32709e6 0x21321eac8bd0caa) (w 0x147428b81cf0b5e 0x13dc0c6869713ea 0x11ac38180dd070a 0xaca227c32708de))) (q (q (w 0x52c1ea844f080e 0x167c04781611072 0x16642d080e7097a 0x58609d84e700d2) (w 0xace308860f1375 0x1cac1a483450ccd 0x7440e484ff1a92 0x1ea4159851b0a2e)) (q (w 0x22bc40987eb0f96 0x1954676444f9196 0x1a2c4fa844f0a5f 0x1a5c1e083c70d1e) (w 0x6345bb8e690d2a 0x3e41c2814b011e 0x16ec237846b01ba 0xf542738aef1076)))) (q (q (q (w 0x21c2cf85991072 0x154c2d080e702c2 0x1a609d84bd00d2 0x11aa07cc0e30e09) (w 0x150428f8383088e 0x2bcc63a872307de 0x28ec3a383191a4e 0x1a42f886a70c4e)) (q (w 0x24ea034c13b064e 0x4ec0348161891a 0x4ee1408c8a80d3 0x25b427582e706bd) (w 0x1aac1bd418d8cf2 0x1b440c685dc86f7 0xc9c034837306e2 0x63648487b080d3))) (q (q (w 0x1fc44638e271da9 0x113e40887e88783 0x2a7228fc49109e5 0x2d6c227454b888e) (w 0x2d6a227ca8912ee 0x113c32887ef1d16 0x16e2308c3c1011e 0x184235fcc9d157e)) (q (w 0x2ac2a58af9080e 0x12f42ce859b18e6 0x14940b34611990e 0x59e223848708d6) (w 0x231a369c7251005 0x30ba381c7f114da 0x101c57c852512fe 0x2a244bb8703089e)))))) (q (q (q (q (q (w 0x168c05581670da6 0xcb2381cc87097a 0x152c57c8407089e 0x184436987030e46) (w 0x201a196cc87097a 0x9ac1f5835107fa 0x1d4c3b985ed0bd6 0x15dc4768f2107b6)) (q (w 0x59c45180ab09d2 0x321c25e859b0b46 0x229c32888a10fc6 0x30ac3e141679152) (w 0x30cc1328c9d1ae6 0x21142ce80ab011e 0x22a445386510126 0x152c27483ef113e))) (q (q (w 0xfae643832d02ce 0x16942008ddb0f45 0xcb40b383eb1146 0x2c42f5829e82cf) (w 0x23c417085330586 0xc040e78acf0c16 0x21f43e588b9109a 0x1b3c23b88cb115e)) (q (w 0x346c320429f8c9e 0x17b42f58ae50dd2 0x202c3f385370a72 0x26dc56788f110ea) (w 0x23b43b48e550ee6 0x16ec14f84bd163e 0x63214fc4770b42 0x67c04789a317b2)))) (q (q (q (w 0xcb6369864f0d3a 0x21441f5c1370b79 0x214a305c7cf0fde 0xa7c3f887d107d6) (w 0xcb427984910c16 0xf6c034864f0d3a 0x13a42d08c870156 0x16642a586d30126)) (q (w 0xa7e0b3859f190e 0xc0407188e70c39 0x13cc23b84910f86 0x2ac0478a250342) (w 0x228c42285a10a5a 0x24c14f88a7113e 0x59c2cf85990da6 0x374409f4093990e))) (q (q (w 0x59e42d88690fb6 0xa7e65b85471df9 0x129c1e28b5b0fd1 0x2f640c6818a865b) (w 0xf0419687210d3a 0x3af417b8c0c831b 0x16e4334854705c2 0x266c0c582650d2e)) (q (w 0x21143e181cf01c6 0x2f4414f818d113e 0x67c055808f02ce 0x1c8c203859d0342) (w 0x13cc2cd83ef15ce 0x1a425e86c709d2 0x636049848f190e 0xa7e4608e451699))))) (w 0x1834305c08f1331 0xf04642808f053e 0x6842d180ab144a 0xc1b)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(20,130868802688602808906743815),(24,8929206034601757237383),(25,6899911046515666509959),(27,1035937327380496551),(31,25577393810344079191474197003519500690074068238353),(33,55616823422429918951276689),(37,7342524800849396482188),(41,117660227911766),(45,126033247002113479417102347),(46,1292559484488859662),(52,1094496220117393467),(58,837755298705260571),(59,60755865032504556324528270),(67,16644497536),(69,104580938887782971285930043),(73,623996742166760800759678779548),(76,7896048732895475589254),(80,139102986313901),(81,1769625),(85,133604085973038),(87,3394610782212584554510),(92,127242468005662085500534803),(105,10183021592041931055122),(109,6899911046516136337575),(115,1425454),(124,252231818252861465),(129,117659959230615),(130,98968060395688),(134,138548129792015),(144,534855084482554342030001234066),(147,65289927079803932852248712),(156,157233317101590),(157,136900540366993),(158,8892294512816187121750),(159,86446239720617425618026543),(163,4036862325767564787853464871448049601174781966),(166,70370489188366),(176,1139532216323989698),(177,107214867234971),(179,623987673119892091971343695919),(187,777499493317219479498777313327),(191,9298276039463032750131),(193,139104932610193),(198,5111768931825728345071590990954652),(213,828762948831117480),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,34458333921665899053891631),(218,14905419600110310195234),(219,873791246241448070),(220,873793445264703622),(221,873797843311214726),(225,107214464712872),(234,6899911046516002119852),(235,10847144907794660253702),(236,842272098110234792),(238,1139542662825058485),(243,819750800968704134),(244,1080947480969535511),(246,40380046990669158686786263525182881974),(248,7302553858654636807934968194465862),(252,130870057148278909912268808),(262,1288161447306862704),(270,238047489024038),(271,10994736881380184383498),(278,1053937981860438154),(279,1053944579064422538),(290,69823436044575159577313474),(292,1035946125889290383),(300,73450729886136376067539078),(309,13577348635934796931113),(311,7158178974346683564166),(319,4612203994514123972650),(322,623997044361407791257462661287),(333,16980312277),(334,157233853874183),(335,4868357726706999575875812679983118),(337,455612715245090992391564951686),(338,131952200777756),(343,1094498968694874259),(345,25577717216070220029365154163137664180975942377482),(346,1089973376620331187),(347,1089971177462849682),(348,1089973376486105234),(350,103372086837060417840930838),(352,69521167552047272040751238),(358,6826092539524871831700),(372,139102986346675),(376,7708172398800220013494626989596701),(387,247605237042488134778759692312),(388,297135834677144667480610062360),(392,2029353540382831616014),(394,284756435538809090376894529542),(397,76473487355208345910436034),(401,4908922549543368172693783256186894),(404,16980131993),(405,1139531666702352589),(406,104580717175522187203534930),(407,5903440038778924032017),(408,76473745663680668939780273),(413,138549270642801),(419,16711590048),(442,14794739153262386675778),(445,138554774315203),(448,1094503367077224661),(452,626472924366146514227314466984),(453,465523393786755840861655188370248951742470),(458,12027736550504451858438),(462,126458200129735),(463,126457260597382),(464,126458200121478),(470,4722884453457749278807),(474,7416487435122425118868),(477,1049431081818857606),(480,76170960414577851842125871),(485,1558304301049856011),(486,12175328519691929477130),(487,129207314784410),(490,1117024664419311718),(491,73148720008353628869181578),(492,128656552321162),(495,133605830647955),(496,1139544311555612853),(497,921139219441970303187357696050),(498,2028471242602572963435951522136070),(501,1288079524898250777),(505,14496800913),(513,14942371661443848749073),(514,1089998115900416169),(521,19109680895795185690677187267669344262),(523,12470404365078758055954),(524,12470512451469814947858),(525,12470512453668838203410),(533,1089990970954121427),(534,981902380739747986),(535,1089988771796639890),(536,1089990970819895442),(537,1089990970954113170),(541,14351864159359312551942),(543,73450914547251691101159618),(544,1482905),(545,130568268577384601418874900),(549,13355960682153648021546),(551,70727916408136282055336018),(553,1094498969097773234),(557,1139547061408719028),(558,3122383375952297372136621685297776514333548554),(563,9335151513212546351272),(568,74055672591451736891768982),(577,1094495670428688586),(580,1121515618656944322),(581,977399330331181209),(585,1121514518809747640),(586,16980336800),(589,138549270642704),(600,995407130629849244),(618,1139532216458084546),(619,995415927595483293),(621,972895730502393991),(622,1396212645199396886),(624,11879653422),(637,194620672491619),(638,194621209362531),(639,194621209395299),(640,9335174031210683621558),(641,136904768684201),(642,601707171482019217629267410998),(645,299616249482075197641676996622),(655,14429716633),(656,157234122432529),(663,136349106577521),(664,1414199006430904349),(666,136900943093920),(669,13282160193960348811304),(670,13282196226605859799080),(677,8486497687635838435522),(682,16711606448),(683,2072733),(693,15906463915),(700,963849490866233359),(701,128653665845276),(702,13356005721448725102683),(705,13429788193594314162220),(707,136905573990583),(725,117659959304215),(728,216198623455821841),(734,157233853972505),(744,8486488680434569994374),(748,1080980472493310064),(754,549957784193497929607120731413282958934050),(759,307042983687456028022492430370),(765,1139547609419653304),(768,1139547061408899245),(773,481935743770812445),(774,41875611087040486893190586073741492316),(791,9187577554574616494241),(795,139104596926637),(797,574469467639158560255265341574),(803,130306826453197),(807,3539072),(811,1837539574789636208),(812,14351864145614343323654),(813,1053963273782313099),(814,14499438098204019736582),(815,14647012050793696149510),(816,127242025229758921382625287),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,3449143),(821,3481969),(822,3514655),(823,3547451),(824,15532703475857474396182),(825,128451098641342737766514699),(826,126033542186047456325828627),(827,14315123789751604543522),(828,14497276099),(829,1925166),(830,3481873),(831,8929291605748087439565),(832,14794739135668052885538),(833,14499591248083033849922),(837,3449113),(839,3416349),(840,990912328303599755),(841,3383583),(845,990912328974688403),(846,3547423),(847,1801510777770672240),(848,1819525176280154224),(849,3187043),(850,1769629),(851,1139547611231617208),(853,16711868611),(854,76473745663669123195527362),(855,14647165200672710262850),(856,9335110966520906842306),(860,20334166030),(862,3547439),(863,9150670557825929183392),(864,73450766923757856256327884),(865,6369256027706776000641441565368346),(866,3383607),(868,31131906138138427236147242),(871,3547447),(872,133603750527158),(873,138555110064257),(874,9335174029561348661420),(875,9187442413596889579606),(877,14020088512500852293692),(879,3350845),(880,1035908187906162790),(881,3318091),(882,2028448957264014187361744988487686),(883,576519582752784426),(884,14942313105852063088706),(885,1089970077414260850),(886,1080944184179867760),(887,15052993570294320398402),(890,810742502202245148),(891,11342651537),(892,3481935),(893,3514703),(895,3187027),(898,252231818252861462),(899,1053922586415644778),(900,36574286196931021798826006),(902,282280555275775397087943393298),(904,3514711),(908,136901010129049),(911,3514715),(913,15705358563),(914,136355549028477),(915,136355885244595),(918,8855473062466562695215),(920,2312442310028077872559061452996626),(921,1616840650576674838),(922,34760565385583354886971479),(929,38690090808156164995727385),(930,2973999),(933,981863892194385942),(935,86447051503473951885164656),(936,4722776358269995270214),(940,414381199000559638),(941,133605831188693),(942,8486466127797655748697),(943,3416435),(944,3449203),(947,11585118278274758623261),(949,70372435370001),(951,133605831123122),(952,1630362445917470791),(955,134156727574675),(957,1292565532004139034),(959,1058466323049701515),(960,576510784042360857),(961,1540287703315832914),(962,2454431560583041301546289728946210),(963,3473536),(964,28723617905),(965,1892398),(966,9298280542513307295960),(968,1540279456911474713),(971,1310813),(986,810742502202212376),(1017,9298280542513911234761),(1018,8929215044004330766538),(1020,819735405792378934),(1022,837768498281513018),(1024,1558304301049856026),(1026,963869287847886934),(1028,981864992377716826),(1030,16980517069),(1032,576519582350270546),(1034,139104395952333),(1036,9003105606939157643476),(1038,136905641238704),(1040,1135006073687965820),(1041,139104060121269),(1042,282282369181081190045405478946),(1046,1117024664687747178),(1047,1187889),(1048,136905372278944),(1049,4722830383870988599310),(1052,1117024663614005338),(1077,1288077326143430681),(1079,594245071879327059109264850984),(1130,1094495120471548102),(1131,119861130453138),(1133,1360113478899417105),(1134,16174653600),(1135,157236270161942),(1136,2941215),(1137,12550815771),(1138,3449209),(1140,819753548673900678),(1141,1035947773545725979),(1142,3383424),(1143,1080966175620202523),(1144,576527280542253112),(1145,75264635376620353927921863),(1146,3481959),(1147,4722884455657577693222),(1148,3088512),(1149,544999334170386520),(1151,11142297321521979711530),(1152,133603213631658),(1153,3506304),(1154,2351232),(1155,2176931999320914501654),(1157,157236270161934),(1158,11142315338119512449038),(1159,8965991420966902775942),(1163,20334198798),(1164,157233853964302),(1165,837771247731761298),(1166,139104596893867),(1167,1121523864993988761),(1168,102816753746073),(1169,13490192537),(1170,132503433453728),(1171,16174743721),(1173,3416379),(1174,2580767),(1176,1134987379708313724),(1178,3440768),(1179,73148646153823890047664332),(1180,1010267275345448851108805279782),(1181,139103053611202),(1182,139102986281120),(1183,3481903),(1184,1914056233065955342),(1185,14765744323),(1186,10588949044705714552854),(1187,1292563883072208918),(1188,3449175),(1189,2810143),(1190,396364600662245398),(1191,1292563883072307222),(1192,1400667868462891030),(1193,2941056),(1195,70371965788198),(1196,1544761063621574670),(1197,11745468576),(1198,1117027414004408500),(1199,3416445),(1200,11437823592292419944470),(1202,3800425643781877055505),(1203,14315123807345938333762),(1204,102816686686381),(1205,12550815883),(1206,14430003350),(1207,16174743727),(1208,70374851567663),(1209,18136064257745605194104854),(1210,76473745663672969002844328),(1211,3416411),(1212,2842967),(1213,34760011924706101771681818),(1214,4464359791306752598030),(1215,118211594469399),(1216,1135004421198839854),(1217,1139547611231748312),(1218,2744607),(1219,157236270161967),(1220,1135039057694302232),(1221,136904768676024),(1222,1507481),(1223,1499289),(1224,396364600662237198),(1225,1507377),(1226,8929260079443331440723),(1228,481935743770664974),(1229,216198623187353614),(1230,599232499111769452597506064552),(1231,1035930179346415643),(1233,8590114830),(1234,102816619602090),(1236,1116994424628682904),(1237,284758551601710761349782781978),(1238,118761685803158),(1239,8486484158686758821927),(1240,1670866251771428886),(1241,12550750259),(1242,12549775403),(1243,4722911480553876947000),(1244,102816753819802),(1245,3122240455364105195389349438561857214248787978),(1246,134156727894211),(1247,2170465435547780508135207559380998),(1249,9150639005139001606187),(1250,13208332681419566800943),(1251,113643749955255696299327544),(1252,16980344949),(1253,9335174031210683580598),(1255,3481963),(1256,11585073225236054728730),(1257,13355929156955450859567),(1258,3416427),(1259,284758853980834193189330411567),(1260,111230510033572262423887920),(1261,1103514963975757970),(1265,14698438810),(1266,1139547061408850093),(1267,16980336856),(1269,14765695187),(1270,1745107),(1272,1094495120404332698),(1274,3449191),(1275,136904768684185),(1276,995415928736383170),(1277,129207314825421),(1279,972895731106144403),(1280,119311441690818),(1281,136903761952962),(1283,120960709132482),(1284,121510196502728),(1285,9298280542513307254996),(1286,121510733349058),(1288,6288294749438710112992674367979542),(1289,9187577558973267247304),(1290,1914089222441615402),(1294,837769598262837394),(1295,1859759),(1296,2028404386284037923462673126735878),(1297,1116992775226917016),(1298,131956026245210),(1302,8855486591412219510928),(1304,1121530462131003561),(1305,1094495120471548054),(1306,139104597450925),(1307,1094498968963555482),(1308,16980541659),(1309,136905573990569),(1310,118211594494102),(1311,819750799357165583),(1312,120410617782426),(1314,1094498968359362743),(1316,1802385),(1317,563016481593032760),(1318,4722884447410435317786),(1319,19194404878),(1320,84629271881429188815798289),(1321,247615514018863101733507317766),(1322,1292566082363932698),(1323,136903627784342),(1324,1053963273782313164),(1325,252231819058135054),(1326,40686628061198),(1327,1135037413930541228),(1330,891425031574052344718489354278),(1331,2028466291749516060052333485178886),(1333,119310703411353),(1334,1558304301117038621),(1335,1053937981860438171),(1336,3948044635120968810538),(1337,134702725243050),(1338,157234122432534),(1339,8590319642),(1340,35063091961364546388115530),(1341,1099011914909311159),(1342,13208386729564038815814),(1343,8590147606),(1345,8590114833),(1346,4243161012903637884942),(1347,1035925232752582790),(1348,3408000),(1349,563016481593065532),(1350,576529479565672508),(1352,576509136654090262),(1353,70374851567638),(1354,576529479565672540),(1355,792726453888360590),(1356,19193348113),(1357,8634040080387332194393),(1359,1135041812513890484),(1360,481935743770664977),(1361,14496768145),(1362,576493741612089370),(1363,576493191252230170),(1364,576491542320398358),(1365,4722911466257004249113),(1367,9335174029561080512725),(1369,118761685926023),(1371,157236001693722),(1372,8486331036855090659496),(1373,8043622687134687838346),(1374,15906570445),(1376,16174620832),(1377,139104597115074),(1378,76171514204269013099806900),(1379,1802329),(1380,8486475169637500256450),(1382,16711909591),(1383,576527279736946744),(1386,73148129640483477639479442),(1387,1094495670428213395),(1389,19193315345),(1390,1396163716999209010),(1391,1121530463808970968),(1392,8929264583050610270409),(1394,2535600817311215543840439949131810),(1395,9187514494833246404802),(1397,11585037213481465954351),(1398,12765561280206010277917),(1399,1769617),(1401,139104597401773),(1402,139104932823221),(1403,1080992019110232231),(1404,9298276039463033012434),(1405,1139539912569716930),(1406,1745056),(1408,116011027546259),(1409,1089973926376145066),(1410,14161502355),(1411,14832836792),(1412,8929291613992276902068),(1413,74055672631994578025996458),(1414,2028456387322249135360833805762570),(1415,1090000867967975594),(1416,1558314197728321565),(1417,13208413748962376736809),(1418,13097485548602093813766),(1419,133055739748507),(1420,576524531696156754),(1421,1121517267186106528),(1422,13758603409),(1423,1310777),(1425,4722911482202137485337),(1426,1121523865061089449),(1427,157236001693710),(1428,139104933011676),(1429,1441849),(1430,131957100691503),(1431,133603213631642),(1432,136903896260813),(1434,7342218522535402225678),(1435,16711606432),(1436,1094502817254269082),(1437,9298280542510018601129),(1439,1974318),(1440,8590147601),(1441,2213875024314650247182),(1444,544983389170769934),(1445,1769565),(1447,1802397),(1448,14765203601),(1449,102816082509963),(1450,131953609588753),(1453,1558314196654506013),(1454,1666447868389384242),(1456,13651432872345567387730),(1457,3039579),(1459,130304208887976),(1463,76473745659174319862538454),(1464,114852675792886373922201692),(1465,8929206035155875692742),(1466,16174547089),(1471,11745337489),(1472,132503500488849),(1473,19194404939),(1474,131951596077073),(1475,9335146996966924705946),(1476,129205166907531),(1478,139102986346672),(1479,8633918497494803005611),(1480,102816418201768),(1481,76473708765688922161709228),(1482,12618090910408166268950),(1483,12147990681),(1484,1562796904956870678),(1486,1139543210634838210),(1487,1139547609419415733),(1489,1139547609755230402),(1490,139104932610208),(1491,4243161012903637884945),(1492,252231819058159630),(1493,139104530170037),(1494,139104530301109),(1495,563008783400542222),(1496,563008783400542225),(1497,118210788794518),(1498,9335137989768072847554),(1499,100065222729782),(1500,1058448728716075162),(1501,873792346357121158),(1502,114852675792881974466011165),(1503,2535600816102142132265419658395682),(1504,14942272563556993163270),(1505,121509458231453),(1506,118760679162013),(1507,819754099772031030),(1508,16980476117),(1509,133605831155925),(1510,11611144337),(1511,133603213394067),(1512,1121529913046163637),(1514,12550750355),(1515,131953610326070),(1516,157236269916174),(1518,136902889455776),(1519,1103514961828012178),(1520,576487143736950798),(1521,8523382168583801094294),(1522,873796744135131270),(1524,9335169523211398766746),(1525,1035946125889290374),(1527,1094498968963571890),(1528,1094498968963571893),(1529,73450582456316567458594962),(1533,2089335797133173826439968242941962),(1534,13651113095330943262802),(1535,8855274904080005603375),(1536,111829918476942290041921591),(1537,1878064824006098994),(1539,11437499272096421175334),(1540,1139543209024053425),(1541,29922832695026112912244742),(1542,16174743725),(1543,128107534688406),(1544,11142297321521979711505),(1547,84628054252211733247762440),(1548,1089992620221554834),(1549,136903896088736),(1550,139102986543277),(1551,170158963913317241869693041469126936248326),(1553,16616688715103144019930474951534026758),(1555,102264245985338),(1556,211692274780913678),(1557,70372435369998),(1558,136901614207111),(1559,8590319638),(1560,70372435550233),(1561,4722830383871055749134),(1562,69519949927279535533244430),(1563,1540279456911474743),(1564,391843957598208014),(1565,100954161410866409458188302),(1566,163425616307353245215308726278),(1567,98967926202503),(1568,7158147446950403104914),(1569,131953878056977),(1570,968374537145409671),(1571,995413179554291858),(1572,1139547061408858292),(1574,9335169527057608974507),(1575,1139544861848199306),(1576,102816753819818),(1578,616567590367932118753854718108),(1580,131953878761530),(1581,968389380350853254),(1582,157236001693713),(1584,118211191783584),(1585,118210520416413),(1586,8966153565944704819334),(1587,1053962723422060682),(1588,9335133468024087371936),(1589,8929066406522781909138),(1592,139104597450929),(1593,1974499),(1594,139104933011692),(1595,8486321992267675230262),(1596,247615514129579596624601300998),(1597,1139544862251368620),(1598,76473561182699992212930731),(1599,1080994218401956011),(1600,102816485294240),(1602,131951865495580),(1603,1135028616763613340),(1604,1135026966354985116),(1606,1116992774958588056),(1608,7969961829223346929810),(1609,9187577558973266985127),(1610,157236001693743),(1611,1103484724587069579),(1613,914332989407846546),(1614,9150670557825929183400),(1615,139104932954293),(1616,8633918501343362138284),(1617,16711549097),(1618,139104597450987),(1619,14497030321),(1620,1558304301117038618),(1621,599232500292505206097327055048),(1622,13355929156955920621615),(1623,136901480038566),(1624,9150422813659485626426),(1625,9150404799260976144438),(1626,74959009283906837427200087),(1627,136904768684215),(1628,100616656650385),(1631,1135035757280059467),(1632,8597218685024632193218),(1633,12349464749),(1634,8929061902373466046630),(1635,112163206463641),(1636,2039961),(1637,1121524962492252266),(1638,9298276039463032750258),(1639,7158178969947227742342),(1640,1085467577835462710),(1641,837769596718465051),(1643,995402181015478425),(1644,70374851321870),(1645,995415928736506050),(1646,13208386729564038815782),(1647,12282405040),(1648,13208337187767973240879),(1649,136902218088605),(1651,1135033558256771143),(1652,75264635363083714307678375),(1653,126453501796454),(1654,136349106503793),(1655,9298280542513306984598),(1658,1116991675178483832),(1660,76170813101849437205921880),(1661,1630361895557619754),(1663,819740354534367366),(1665,136905372393645),(1666,12550594707),(1667,1053945129088696492),(1668,1053945129424298158),(1669,16980476123),(1670,16174735529),(1674,13651113095330339184727),(1675,995414829090488477),(1676,1507473),(1677,1000293334364073782189368819741),(1678,73450729886136926427553966),(1680,39216972464638030314626379749688213642),(1681,133050571571313),(1682,133057014268018),(1683,124806650757288),(1684,842273747646120104),(1685,810742502202335366),(1686,1135041812513841332),(1687,138548129792113),(1689,9150566931049000927325),(1690,842273747780362407),(1691,136903963279554),(1692,9150404784419448447030),(1693,12349464745),(1694,16711540905),(1695,981896331747737756),(1696,108203325485551235583762502),(1697,113643749955257346237980728),(1698,6715403041492127555638),(1701,1099011914909573335),(1702,1094495120471548039),(1703,15089733908563463725062),(1704,85837127731351193309552651),(1705,1932092074401251350),(1706,842273747646161041),(1708,1094477526137757831),(1709,9335169523209788121261),(1710,103367622207080622914215958),(1711,8154424767462272884882),(1712,1121515614361501830),(1713,623997043402050974995499638963),(1715,1040432681274720431),(1717,9298280542513306984628),(1718,1121529364296949929),(1719,9298280542513306992820),(1721,11812544665),(1722,11437499272096421175318),(1723,70373710807054),(1724,1094495120404078731),(1725,1053941280395296874),(1727,98967590625448),(1729,119857236893723),(1730,1288149350664855566),(1732,1121523865396641953),(1733,16980582641),(1734,3039519),(1736,1139547611231748280),(1738,117657945169943),(1739,8633913996085943459883),(1740,963872585039691799),(1741,117659959230487),(1742,8486186851289478258711),(1744,810742502202146832),(1745,1035926881885814886),(1746,3800277003555106373646),(1747,3800277003555106373649),(1748,569508638730345755353794609199),(1750,8486331036854822174771),(1751,3948013091778749390865),(1752,4722830383871055749162),(1753,9150620988537844391975),(1754,599206504549969763699110838319),(1755,986406529988247702),(1756,1094495120403939478),(1757,1094502817254269129),(1759,183623408468015),(1760,1504258906229653551),(1761,1396163716999208998),(1762,1288061932712206361),(1763,1139544311555645621),(1764,1414180314800414770),(1765,26391433494550),(1766,97309933486102),(1767,19193520150),(1770,747786514375139103323181146126),(1772,11745362065),(1773,1433745),(1774,1094477526070567051),(1775,972895731106341011),(1776,2351385),(1777,157233317101585),(1778,1035947767103152199),(1779,37783396502000237560561704),(1780,1010195646232350740450671951938),(1781,83572548313112),(1782,123617129618052973334986786),(1783,1666447868389384290),(1784,10330856755609085313032),(1785,1914089222441812010),(1786,132505513279574),(1787,216198623187353617),(1788,4125806661722910743014263376384913609589063714),(1789,1121530463808970936),(1791,136905573728409),(1792,391843957598208026),(1793,5111736737221432029928753654849561),(1794,106663165239441),(1795,14351864157160289263626),(1796,1507485),(1797,16174546990),(1798,16174669984),(1799,117657408774230),(1801,102816686645402),(1802,1794205),(1803,35063091929836597465554958),(1804,117659489140822),(1806,28992053361),(1808,1425423),(1809,136905506881717),(1810,9298262516566905512115),(1811,1292591923102179357),(1813,166038134448170),(1814,391843957598208047),(1815,247607957310063223079140941863),(1817,55011732994507992415272974),(1818,157236001628185),(1819,594281947880267333963476230187),(1820,8043591158639566749851),(1821,1080943082922696719),(1823,9335169524304802873450),(1824,599233708074473546525510582444),(1825,806229551289401399),(1826,1080983767806246939),(1827,238050374557710),(1829,806214706070511642),(1835,1121528813870317752),(1836,981902378725490711),(1837,16617195854582279560451134473835200518),(1838,102815948292235),(1840,119857237680263),(1841,134702188298408),(1842,837769592356388891),(1843,166029410197518),(1844,4496506894),(1845,235851351547918),(1847,7017998479299053705291418459914246),(1848,133603213615258),(1849,126456924520550),(1850,1035913682041233436),(1851,1080962878159519856),(1852,9003105606937009922230),(1853,1400667318371532822),(1854,1612345298024751142),(1855,1121529913448792245),(1857,98967926169768),(1858,108203104088588605979025455),(1860,157234122432526),(1862,157236270063645),(1863,1053910490579599466),(1864,73450582451812417672675496),(1865,86446830160559465074343983),(1868,7626800101776696917023053826572344),(1869,1139544862251368629),(1870,8966099522201434030248),(1872,8855491099955487432747),(1875,166579971268622),(1876,1080963428250927248),(1877,138554572406908),(1878,837755302261776400),(1880,1139544312495554741),(1881,9150548933144977547322),(1882,981887535050621074),(1886,981883686357368922),(1887,1117012566838542363),(1890,1139547609419407541),(1891,1080964528030990480),(1894,1288077325338091537),(1895,98967925956720),(1897,10552501459652729757722),(1901,481935743770640398),(1902,101166680899729),(1904,842274297670369430),(1906,9298276039463033053394),(1909,11611119761),(1912,1022435325195247754),(1916,9298212957725321977899),(1918,75264524637584925044097192),(1919,132506990739629),(1920,139104396050605),(1923,1139544862251368625),(1924,76473745663672971553079447),(1926,1035929081647349934),(1928,76473524289235485099221166),(1931,8855504605810728960144),(1933,981886983817609243),(1934,1121528813870317751),(1935,1288149350664855574),(1938,216198623455821838),(1940,4612231017211802476632),(1944,1089950282311655439),(1945,139104463233197),(1946,1384601),(1947,16980533461),(1948,842272097908900008),(1951,1053939631262097546),(1952,12282405024),(1954,103371644061172647422779414),(1955,981870489264152590),(1957,396364600662417433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576540 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea4308c083053d 0x3aac22786530fd6 0x15dc3298a94889f 0x22a445088a30c3b) (w 0x2b9c2ef8407089e 0x13cc0d0860d1426 0x123c64384bd031a 0x113e2cc818d8126)) (q (w 0x18363d281cf0f35 0x6840b3822b1575 0x172c2b985a10156 0xfbc2278a130b9e) (w 0x109c50484e909e6 0x167c573854b080e 0x321c049848f031a 0x884082409380d2))) (q (q (w 0x377c64841678552 0xd040b3833e831b 0x11cc2038b3482cf 0x123c352444f88de) (w 0x19060718dce8b97 0x13ca363c84d0f96 0x24e04981991a2e 0x3822381c2270359)) (q (w 0x367416e471785ee 0x22e40e7884c8e7b 0x1d565d487c28e8f 0x310a3abc2f71751) (w 0x4fc073476d8b3a 0x1a74577879d0eda 0x101c1e284a70e42 0x216c25e81ed10c2)))) (q (q (q (w 0x58427384df09c6 0x7b6041879c827f 0x1a43ce85991885 0x24c0b0813f15de) (w 0x251c6e7413f80d2 0x1dd60c685dc8edb 0x1de645c8c110f51 0x1db23bece8d0fcd)) (q (w 0x1f240e7878f81c6 0x39840d647d5916e 0x173c19e833f044e 0x3c1c64647d7884e) (w 0x24ec049480398f6 0x20ee730833e900f 0x28c40180ff0b9e 0x166c1228473084e))) (q (q (w 0xdf4500837f072e 0x11a41e2844e91b3 0x81c17b83bd0faa 0x16cc2da810506ba) (w 0x371c3248a350baa 0x2664425444f8e46 0x1c8c3ba844f0fb2 0xbdc3aa8844889f)) (q (w 0x19242da835d089e 0x109c75a828b0b9e 0x39c0cf808f0eea 0xdf4500859d09e6) (w 0x1dd2227c8d90e46 0x59a234c8030fae 0x67c79a895b1c72 0x371c22785a508d2))))) (q (q (q (q (w 0xdf450088d90e46 0x24c09f84bd100e 0xcf42e68648889f 0x296a234c56f0ac6) (w 0x73c67545638e7a 0xd7413282550ef2 0x19a449f856305ee 0x2f5c0c486970d32)) (q (w 0x2fa475a812f0516 0x11a42cc8775084e 0x158e2d080e7011e 0x3c5c1128d3f0ae5) (w 0x67c79a83610512 0x167c0b08aef0ac6 0x113c23485990b42 0x24c2738093027e))) (q (q (w 0x11a61008330889f 0x303a2b1cd2712e9 0x2f5449d8e6101fe 0xc641908b670682) (w 0x122435386271476 0x17c409f864907de 0x24c2738093089e 0x240426d8bba827f)) (q (w 0xabc49d8161165e 0x2cbc0318900855f 0x1f6c30580e6889f 0x195443184e70b3a) (w 0x15be43384bd010e 0x1664043865510c5 0x216c2b7886110ce 0x15be034813f0126)))) (q (q (q (w 0x1c8c2928ef108e1 0xcf462782af02c2 0x15bc09f844f055a 0x167c78842af8126) (w 0xab419e82290b32 0x4fc049856f055e 0x17c40b08586855f 0x24e049813f055e)) (q (w 0x19e424884eb1445 0x371c52285d30be2 0xdcc1b8885706f6 0x32aa034c0690126) (w 0x24e0348ac90a96 0x4fe5e18d1715c1 0xbd462280fb0359 0x1ec03f8a66855f))) (q (q (w 0xe341e283f707f6 0x1fe072894c80f7 0x1baa1bdca0d0125 0x20c41af831911ba) (w 0x11c62a38502889f 0x4d436c866d1531 0x140e3f6886502ee 0x38c1ae82f70ed9)) (q (w 0x22ec77e884f039e 0x2b14238454b906e 0x362c0df8547063e 0x73c6e6854a8a8f) (w 0x213c07188371176 0x33243e685471dfa 0xd7a2a5c59d0b36 0x140c3d5456f8642)))))) (q (q (q (q (q (w 0x152c22781a10332 0x23442ce88370b32 0xdcc4de444f9b16 0x152e63985d28a07) (w 0xd6461685910b71 0x13c45018691035e 0xd722d9c6251236 0x16cc31485cd8b6e)) (q (w 0x18a42db85548b67 0x206406485b30626 0x140c2a58c730baa 0x36a441e454b891e) (w 0x73c4ac84628b67 0xe347a5460b81d2 0x21b43df8e730db3 0x3bfa39ec477001e))) (q (q (w 0x1b646d145918b22 0x17d41ae82830f6a 0x249c40246d98b22 0x2ac2fa85910db2) (w 0x2ac39e8a030b3a 0x123c23b859b0b3a 0x188c30f849d0942 0x17d474840ab8a96)) (q (w 0x2ac276454b9032 0x2ac24c84ec8157 0x252c23240ab889e 0x80452f85b88c3f) (w 0xe8431d46d9837a 0x134463988188743 0x24ea31dc5f109be 0x18ec24786270a8a)))) (q (q (q (w 0x1dd231dc5f10a06 0x172c62a842318e6 0x32dc4fb837f06fa 0x9a46e545cb8a8a) (w 0xd3c37481b50392 0x190c6e0847b07ba 0x257c37c838d00fe 0x1f6442988470fee)) (q (w 0x1a5434c88430f36 0x23c0c58e6914b6 0x224461c88488e7b 0x1de671987c08eab) (w 0xa2c09787550e7a 0x23c6cd85dd0976 0x1f9c1a6885e8e7b 0x11946738643071a))) (q (q (w 0x1a5434b895f1292 0x173c19e80530316 0x8c41ec873d080e 0x15d45b385970012) (w 0x366c2dc808f0742 0x39c2cc8c730b36 0x13cc577859d06b2 0xdf423884bd09a6)) (q (w 0x177c65b89f70746 0x18b417b86270bea 0x2ac31d85cb0a8a 0x66446e43a1889e) (w 0xe846438e9d07b3 0x151431385f508e2 0x113c055863b0b96 0x141417b8e2c8743))))) (q (q (q (q (w 0x540078c0d1dfa 0x70c2ee828b02c6 0x278c1b8867910da 0x388c23884d3141a) (w 0x21844cc87da8b97 0x20742c845f590b6 0x152c13e83d909d2 0x39c2e580691032)) (q (w 0x31cc2cd859d0eb6 0x2ac31d84710742 0x188c1af43a1889e 0x113c639881907b3) (w 0xe84275848f0932 0xf6428144718156 0x11c4275849d13f2 0x2ae22780ab0742))) (q (q (w 0x27e446e83470385 0x16ec2a3849d09d6 0x238471a43a18156 0xe3427c83d98a2e) (w 0x21b443d87bf1ce6 0x2834295800f0cf2 0x16641d0878d0fe6 0x16ec6c58cc90b36)) (q (w 0xe862ce80e70156 0x366c2d986b91ba9 0x2a7c1658a731e1a 0x8b413283590c52) (w 0x23c6c585910b72 0x18942e6444f81ce 0xf4452484f1089e 0x123c3fa893707da)))) (q (q (q (w 0x33241d084ed0932 0x16ec2cc859b0b3a 0x283427643a18156 0xe34042860a87a3) (w 0x1efc73987f90036 0x113e00780150032 0x11c61c687331389 0x161c55c82cb1339)) (q (w 0x2112274c3131e3a 0x152e44f888d19c2 0x103c3f08b111125 0x62a196c3c1065a) (w 0x24b45ec43c18c3e 0x22343f088590ece 0x25bc27445879136 0x343418980ab0b76))) (q (q (w 0x11dc2cd8f4489d3 0x25244e8884509d2 0x39434a86971256 0x22a43e1886b069a) (w 0x2ac6c18d8b0fc6 0x172e1d08199033e 0x1d60c388df00e9 0x339c1c68b5b0fcd)) (q (w 0x25dc4a48465081e 0x166c03a86950d2e 0x6640558d8b081e 0xe842e5885a8b9b) (w 0x1c8433787668b97 0x1f441778b5b0516 0x366407283130f62 0x103c2e680dd1b36))))))) (q (q (q (q (q (q (w 0x67c0cc84570b96 0x2cfa2e5cd8b0156 0xbbc14585870102 0x6643d080530626) (w 0x172c1d08d8b0342 0x18ee04984ec8b9b 0x1fcc33c862d0a7e 0x18ea29fc48f1b16)) (q (w 0x111c566463b8cf2 0x34b456f863a8c87 0x11bc3f9853f0632 0xe846c585cd091e) (w 0x10c229fc0ab0b76 0xe8406184330c86 0x30e29f80ab0b76 0x11ac3f9859b073d))) (q (q (w 0x2ac2dd8d8b1566 0x10cc27480528867 0x166c6d644338b96 0x14c2c383131a1a) (w 0x9340478433091e 0x172c1d08d8b0332 0x13a6247846a8867 0x30e0618433167d)) (q (w 0xe842cd80931599 0x2ac2dd87f30cf2 0x402049c48f1b16 0xbbc65780331a0a) (w 0xc4c6818d6d1a52 0x27d4196854a8867 0x62c34a869712ee 0x16641168a72865b)))) (q (q (q (w 0x5c1ae85b70c52 0x303405585bb0a8e 0x6ea29fc0110186 0x113c43641bb92d6) (w 0x6ec54f444f88ee 0x16dc05585bb0c52 0x39c6c581a1089e 0x166c29f835d04ca)) (q (w 0x67c06180930866 0x2aea0ddc0ab0b76 0x14fc0dd862b192e 0x151c60683a10332) (w 0x20ec06180ab0b76 0x6ee06183a10332 0x41416585b70c51 0x151c606835d0376))) (q (q (w 0xcb20ddc0ab0b76 0x14ac31284ed097a 0x8942cd808f0b72 0x366c0558d7f16ce) (w 0xc7c18c83591606 0x362c0cc80e70376 0x30c04984330742 0x16740cf80ab0b76)) (q (w 0x39dc32988208127 0x6ee18f83190187 0xcb61ae83191605 0x12ea227c1c11605) (w 0x15741df86331bde 0x14fe4ea875f0ac2 0x328c196831903b1 0x2cac61c41d986ba))))) (q (q (q (q (w 0x1bfc03d841b016e 0x252437c896708ca 0x1a641fd83ff08f6 0xe340c589910d2e) (w 0x1ea444a88b90106 0x22bc42688c10f96 0x16ec6cd881310fa 0x174c2f88d2e80f7)) (q (w 0x1a5c4a48465080e 0x235a196c38d0ca6 0x17c42e987771472 0xcb445f441b943e) (w 0x106c3d7889b15b6 0x168c2d0807b0ca6 0x366c04981a1143e 0x228a03dc1d9033e))) (q (q (w 0x194c3f587a90c22 0x96c5e88f38865b 0x106e13a8271143e 0x152e13a82711721) (w 0x18a424e85a30a99 0x1ec1ac82750c56 0x96c19e45878126 0x1ec2a585870596)) (q (w 0xbf401e811680f7 0xbe01780308a97 0x4fa018c69d15b5 0x1344566413f89a6) (w 0x16de24784f28b0f 0x62a2e5c19d0a3d 0x1736040805d80ba 0x184600480110201)))) (q (q (q (w 0x2d621c80b50dc9 0xbca160c00b0581 0x11cc31683b315ee 0x18a614086ea8c4b) (w 0xc5e18e83170dd5 0xd8a021c0430dd5 0x38bc17046298c52 0x18ee71782548c67)) (q (w 0x362321ccd709e1 0x5ec22882c90246 0xd0419f805f02fa 0x236a02fc1530022) (w 0x12c458740d984da 0x5ee2518abc8247 0x38020bec61f0309 0x114614a82c9826a))) (q (q (w 0x231230fcdc101cd 0x20c3d446b989f2 0x25dc09784a88dcb 0x1cf66288b028e67) (w 0xb8a3b3c4d1126d 0x2d8c600478d852a 0x1f5e17b84928fab 0x13b23fac67910d9)) (q (w 0x161452c480780d2 0x32ac21548198b1a 0x20762cc887a8857 0x4bc2e38b630951) (w 0x20ee19e83410516 0x235e00a80190035 0x3b6a46cc69d149d 0x103c23248db9696)))))) (q (q (q (q (q (w 0x3c7c03a885a91c3 0x1e4623f879091cf 0x2f3247ec49d0a99 0x300c54449098342) (w 0x12b41e58e5a9223 0xe1c4bb84c3097e 0x1d445448811071e 0x141c58c43cb878a)) (q (w 0x6a42b044c38a1a 0xd941e54913834a 0x244c20787510986 0xf2e1e28a8913aa) (w 0x12b40c283f508c9 0x130e50a878687eb 0x2a323a8c3191cfd 0x1e82489c5770ca6))) (q (q (w 0x2012484c4011212 0xd841af82811942 0x1e840d089091bb2 0x3232484c0530802) (w 0xa2c19e8d07047e 0x1f041808ba9122b 0x246e02988991086 0xcf2493c59f1211)) (q (w 0x1b3c50849298552 0x3464707492f8d7a 0x24de06482b69267 0x24ec4a3c49f1545) (w 0x66c5e6494b96a2 0x313439e49559242 0x25564aa8e0e92b3 0x73c4aa8d9b0ed9)))) (q (q (q (w 0x20ac42189271122 0x1db6029893305ee 0x8fc1238c750e79 0x24ce0cd8dd8924f) (w 0x1db648485a10ed9 0x192236ac1c10da9 0x208c624490994e6 0x258e3b68e1892ab)) (q (w 0x25ae3b682791129 0x395a4bac1930c85 0x3b4a4cbcdfb153e 0x30cc6fa4999825e) (w 0x99414387a1010a 0x20ac3b688951086 0x254c74249a192c6 0x19fa4a9c8971126))) (q (q (w 0x2234227859714be 0x15742ad820f078a 0x224c27c80530aea 0x273c44b859b1122) (w 0x1db444a85990f0e 0x165c4d085b88b2f 0x166c44889530a56 0x22542cc88431056)) (q (w 0x4f22cbc9630eda 0x21410787a11212 0x9942da8c3304a2 0x4f62cd8891039e) (w 0x4f42dc85750ee1 0x23dc27c80530b2e 0x14ac44b81cf1126 0x20ac2cd889112a6))))) (q (q (q (q (w 0x273c32786bd1086 0x1db444a85990f0e 0x20c436b413d92c6 0x194444c809311ba) (w 0x26e42c28a6e8b2f 0x246a36bc82318a2 0x1b5c68c85790b32 0x3ccc4b1882b0882)) (q (w 0x14c2cb889b1b16 0x1dc609e876d112a 0xd74008806318d5 0x2c0c2c28283045a) (w 0x3ccc3b88c49100a 0x4f42cb889b1b16 0x1db444a805312c6 0x6842bc891a827b))) (q (q (w 0x20ac18e83611b16 0x2254141835d0b32 0x2254402859d0eda 0x67c4d445858eda) (w 0x362c46e8c0d0ee3 0x311a448c76d112a 0xcfc32585d70eee 0x246e15485f90eef)) (q (w 0x14c09e88910b0a 0x130e1e284c28b0b 0xcfc2ee83df1abd 0x12bc063842c9123) (w 0x36c46fa4447888e 0x2014154833d041e 0x4f4421828304fa 0x22542c2889b0b2e)))) (q (q (q (w 0x20ac13280530eda 0x16ac1b1495392d6 0x1b3c16e82e305ee 0x161444d85970c9e) (w 0x73c4a9876d112a 0x95a2d5c28b1086 0x26641a1820f0af2 0x25c32786bd0d3a)) (q (w 0x20c466640978b2e 0x68446e880518e6 0x16ac44d80970f42 0x4f42c28843039e) (w 0x25e029876d112a 0x7041a1c5991a0d 0x1db444a80970552 0x37d41268053027a))) (q (q (w 0x20aa029c76d112a 0x1db444a80530b3a 0x212c207880080a7 0x4dc46d4097908a) (w 0x1e6c29087d8827b 0x19322bcc1a10332 0x378408d458582c2 0x106405980ad030e)) (q (w 0x19544e388488833 0x804741459790a2 0xef22d5c36106be 0x2a521dec93b09d6) (w 0x684372476d8bc2 0x1ea46ec88348dcb 0x20063728083011e 0x20d427f81d10a39)))))))) (q (q (q (q (q (q (q (w 0x167c2d086a31172 0x102463c882d12ce 0xfdc2548ca907ba 0x1c2c37c88f512ee) (w 0x21f4231897b0e1e 0x33ea387c8af1026 0x1a8c32c84fd0432 0x13f410c8b149057)) (q (w 0x259c1f3855b0abe 0x2e5420484111056 0x20d44e7894908c2 0x168c38e871b1182) (w 0xfc445c84ab0b3e 0x20e4387838f071a 0x127444a86d309a2 0x204c43e83a3091a))) (q (q (w 0x11dc25e8801115e 0x104441589668e1f 0x25242308b950812 0x1c6c4608835139e) (w 0x12ac2cf85a30e3a 0xe941c683f11172 0x22bc409887d071e 0x139c67186d28813)) (q (w 0x1c3a415c4f110fe 0x1f2a24fc49f03d2 0x24ec36984a100fe 0x1c3e23b887f093e) (w 0x1344506849d0da5 0x7a4204484390fe 0xe0c36983db0942 0x21fc24f870f1276)))) (q (q (q (w 0x39144518477097a 0x58436941e99086 0x2252204c87f091e 0x2bf4415840903d2) (w 0x12aa0f4c4f109e6 0x12f426888a31c8a 0x134452988a28813 0x11dc1d5848109da)) (q (w 0x232c36988af1026 0x127e0f4819f0f96 0x1ac6276848d0d61 0x20b403f84d1112a) (w 0xf1c1e483f11146 0x472387c6d310fe 0x174132809d1656 0x16c24f870e9057))) (q (q (w 0x4cc03581890d2a 0x1f2c3f580050002 0x6640d087a9033e 0x305a000c1e91002) (w 0x99c1ae81b505ee 0x1c3e132809d04d2 0x4bc72284d10971 0x1c3e3878f249087)) (q (w 0x23242ef840717f9 0x13442418a390966 0x22e446083c51146 0x1c3c41a85a30b42) (w 0x22bc409868b0ec2 0x1fac0728895077e 0x6843d4819f0f96 0xefc42181890d2e))))) (q (q (q (q (w 0xd245a1470f8332 0xd740ea883492a7 0x8c44a988631056 0xc04181884d036a) (w 0x7564dd8a5105ee 0x204c43e86630e1e 0x1f2c46587eb115e 0xf740d087a9033e)) (q (w 0x210c0c486930d0e 0xbb2387c199077e 0x9d412e8e7705d2 0x20d425e8cc306ba) (w 0xc04792816d109a 0x46c04e809b05ee 0x1a3c06680df0232 0x62434986870d2a))) (q (q (w 0x1b41ff886e8237 0x62434c867d013e 0xc0c06889931057 0x26ec528811905ee) (w 0x46c38780e10076 0x1fac457881310fa 0x1ea40cf87cb1196 0x1a4c34383dd0342)) (q (w 0x6641df88430312 0xc540e8851a8d27 0x168446488b9106a 0xfc441680690b3e) (w 0x134445184a9078a 0x183c2768895097a 0x1a4c23b847f0756 0x1a5434c897711ea)))) (q (q (q (w 0x204c1df88430312 0x1f2c46586d3115e 0x7a44008199033e 0x1bc41543158002) (w 0x3441ae8265013e 0x47408c82f70606 0x1a2c070803b14a2 0x62434c867d0d2e)) (q (w 0x204c43e81d480df 0x62434b868b115e 0x5ac11d809e823b 0x42c08781b51846) (w 0x259a085c3050606 0x27408f80d107fe 0x5aa087c8af10fa 0x160c11e80d100da))) (q (q (w 0x23041ff855f12ce 0x756457887d0b42 0x75441a810f1e49 0x1d341fd811d0216) (w 0x46c03786630cb2 0x19f420484ed08ee 0x1a3c4bb89d50d16 0x62434a86970d32)) (q (w 0x1fac457881310fa 0x1f2c46587250da6 0x6640d087a9033e 0x1c9c19f406f9002) (w 0x42e268864b096e 0x43e0978e4511de 0x43c000831500dd 0x60f481990da6)))))) (q (q (q (q (q (w 0x25744be89011099 0x232c19e8a730516 0x12cc64d84b680df 0x30ec50088948237) (w 0x47643f859f0b12 0x164c17b8d3b1ced 0x2324500861b0bf2 0x297427c88950a22)) (q (w 0x20d42d188b91876 0x4744608ea10ab6 0x19342ef857500de 0x2754465887f0c96) (w 0x1be434b88e50d2a 0x11dc10781890d32 0x25dc037c40909da 0x1f2c08781890d2a))) (q (q (w 0x209208ec199033e 0xccc10885bb068a 0x22bc40988630572 0x12f450341d58516) (w 0x228c7308e6f0202 0xd0468e88c908b6 0x16240e481d103aa 0x16842b988351d8e)) (q (w 0x1564179882d0182 0x146c28b81c509ee 0x1fac43f88af1026 0x22e41df820f0da6) (w 0x97412a88348393 0x7220eac265038a 0x37415983ff07e2 0x204c43e82ed05e6)))) (q (q (q (w 0x1f2c3f587a9115e 0xf74369810f1196 0xa4c43141c986ba 0xa2c0e9849f067a) (w 0x38c4be87051376 0x22bc409887d0602 0x62434b868b0fd6 0x4741ee820f021e)) (q (w 0x67c3e588cb0002 0x1b4c0cc81a10f52 0x279211ec80103d2 0x12f4268808b00d2) (w 0x11dc23f84ed112a 0xc2c18789bb1cee 0x204c43e81c905ee 0x4741ee8977115e))) (q (q (w 0x24ac34b868b13ea 0x200408781890d2a 0x1fac0cf87cb1196 0x7a40d087a90332) (w 0x218c45c823d109a 0x1b4c000820f067a 0x7141f8851a8117 0x204c43e82b30116)) (q (w 0x27d434587eb115e 0xf7408781890d2e 0x1f2c4658001023a 0x6640d087a9033e) (w 0x22e440081e90da6 0x193427584728117 0xde2d0858b006e 0xdc46085591cf9))))) (q (q (q (q (w 0xc2c18781c51cee 0x39417782f5112a 0x408e808b01ba 0x43c0c4869713ea) (w 0x67c3e586d31002 0x8f442681e90332 0x7541ae40379172 0x28e4451408b85ca)) (q (w 0x98c12483c50e4e 0x75610788c10b4a 0x9262c58b0b15e5 0x11fc4dd42b393ca) (w 0xb9c0ea889501ca 0xc3c73b82b305ee 0x22c0e483590616 0x22e411e884d006e))) (q (q (w 0x25dc457881310fa 0xefc1078699127e 0x27d4000811d07ba 0x1a5449586970d16) (w 0x1b4c400810f0312 0x1fac0cf87cb1196 0x7a40d087a90332 0x12cc3938a38806f)) (q (w 0xf1419e88a309a2 0x168c46088351d42 0x4741df80370b3e 0x83c0f488010da6) (w 0x16403740378002 0x1a544bb8001006e 0x2004369810f0312 0x7a40cf87cb0332)))) (q (q (q (w 0x34421c816c8003 0xf6c1d286e9006f 0x280c07284611322 0x2b34276889508ee) (w 0x21f431884090d42 0x67c3e5887f115e 0x1ea403580010c12 0x1a544bb868f0342)) (q (w 0x4cc0c486971292 0x7a440081990fd6 0xf40f9809e80df 0xd44068886f007e) (w 0x21f40b8816d069e 0x20d201fc8af1026 0x230461d82190b46 0xfc26388a313f6))) (q (q (w 0x26441ed8407074a 0x11dc50180e508c2 0x21fc56684ed112a 0x1ac34a805b0d1e) (w 0x19f434b89490d16 0x4cc0c486990df2 0x9942aa884c8117 0x44c08a809f1872)) (q (w 0x27c1fd803e813f 0x12bc559889501ca 0x2f541a0828b035e 0x283443183a3067a) (w 0x5c40b688a3069a 0x22c25e84eb0956 0x1f2c43f806f119a 0x1a3c0268001033e))))))) (q (q (q (q (q (q (w 0x19f434b868b12ee 0x1a5402d820f0d32 0x6843d4806b0312 0x6643f581331002) (w 0x3aa41ae406f83d2 0xeac1d289908117 0x118404d8036821f 0x1ba4068847b0232)) (q (w 0x2254072810f07f6 0x23343508409159a 0x6843d488af10fa 0x67c3e581990fd6) (w 0x25dc34780010c12 0x1a5c4a4868b0d2a 0xde0f488010312 0x225423b80e50231))) (q (q (w 0x462089cacd09da 0x1f5a08ac0e508f6 0x1a74221811f080e 0x37c208ec6970d16) (w 0x47e249846f05ee 0x108c2578b611191 0x47421b811f0393 0x13ac5068115112a)) (q (w 0xd3431a88630226 0x5b40b788a30136 0x21fc26480d10956 0x6643f581a10f52) (w 0x25dc347819f0f96 0x1a5c34586950ebe 0x22e208ec8010312 0x3342a086650722)))) (q (q (q (w 0xbdc50681190c5a 0xfc4dd88a30136 0x11cc25e80dd0956 0x22542428acd091e) (w 0x6843d4887f1026 0x67c3e581990fd6 0x25dc347806f0c12 0x19f434b868b0d2a)) (q (w 0x1c5437781890d32 0x47452e838506ea 0x22bc43e8001006e 0x44a0eac80103d2) (w 0x18b44518541141a 0x11dc22c82f716b6 0x39443f8119022e 0x5b431c816a8227))) (q (q (w 0x196406681130136 0x29740ea838f1876 0x22bc409887d12ce 0x6643f581a10f52) (w 0x1a3c037819f0f96 0x1a5c345869512ee 0x20040c486990df2 0x7a40008037023a)) (q (w 0x283425588a2806f 0x43c44a8acd097a 0x1a544bb887f0746 0xfec01b406f8312) (w 0x6843d4880100de 0x40f4819f0f96 0x6841fd87a8806f 0x17460f817280df))))) (q (q (q (q (w 0x45401e809d0136 0x230441a84c901a2 0x167c2d186570dde 0xfdc1c78c3b1a9e) (w 0x1a64347868b0df2 0x43c0c586950d2e 0x22bc409887d01ca 0x67c3e581a10f52)) (q (w 0x1bc3f581310c12 0x66401b88010002 0xd4433b403d83d2 0x36e4505409d869e) (w 0x168441a410f981e 0x13e428a88c11852 0x353c37785e70b86 0x282c2a088b90722))) (q (q (w 0x11ac46a84071192 0x204c43e83f7070a 0x1be41d188cd115e 0x43c06e818b0d32) (w 0x62c34a875f025e 0xd04107810f01ba 0x123c2688a0d099a 0x1bc01e8895159a)) (q (w 0xdc0978e4511de 0x6643f5880110fe 0x197a01bc00103d2 0x1684379883503a2) (w 0x146c27c88c1079a 0xf6409887d0a2e 0x1814667822b1a11 0x43c31586ed01fe)))) (q (q (q (w 0x225417b89f1084a 0x1a5c3458115022e 0x74070803b0316 0x21f4357865f01a2) (w 0x12ec3e588af1026 0x12e450683a3099a 0x14fc397406f90fe 0x150445c803d09f2)) (q (w 0x23344648a0b0a56 0x225407283c0807b 0x1bcc1e6803d0846 0xd0410783f100de) (w 0x13ac50684cd080e 0x23bc42184b90976 0x4dc72281310266 0x1ea4400887f025e))) (q (q (w 0x1f2c0cc87eb0342 0xefc00081e9033e 0x5f201ec03707ba 0x27c4203889501ca) (w 0x11ec398406f8976 0x43e072807f02fa 0x36ec3918cb70ee9 0x12bc08788950d82)) (q (w 0xf341f8855300de 0x1f2c457887d094a 0xdfc1be83dd077e 0x1c8a089c5bb0746) (w 0x174c518854108ce 0x12a42f88983080e 0x12f40cc88a3190e 0x213208ec49d1c46)))))) (q (q (q (q (q (w 0x152c2a0841b1a3a 0xbdc437862d06ba 0x45c431889508f6 0xd3c257811f0232) (w 0x1bc04d806d069a 0x37c1f8816d02de 0x134408988cd019a 0x1fac0d087a9023a)) (q (w 0xefc0cf87cb0332 0x1a544bb868f07ba 0x20040c486970d16 0x127427684bd0746) (w 0x150453e88b880df 0xf3450583f10a56 0xdfc1ee84a509a2 0x1a7a089c8c9093a))) (q (q (w 0x12a4318840d06ea 0x232408988a3190e 0x664457887d00de 0x25dc01b83dd0c12) (w 0x62434b89f50d2a 0xe8c0f48801007a 0x424e84ed097a 0x154c1e8832c80df)) (q (w 0x1cec39481f109fe 0xdd434186e90d3e 0x21f403f847708f6 0xdea089c87f115e) (w 0x225408bcacd091e 0x182443f85bb0226 0x13e40f841139172 0x103c34183cd0e76)))) (q (q (q (w 0x39403f817d08f6 0x44c4648117112a 0x22bc43e83ff07e2 0x6843d4819910fe) (w 0x4304819f0f96 0x1a5c4fa803707ba 0x7a4400803d0312 0xa7a089c8b900de)) (q (w 0x4763f584a50b3e 0x1a7c08e83d11145 0x1fc23b847b06ea 0x21fc457887d112a) (w 0x7bc067886e823b 0xfc4dd811900da 0x19841ba8715090a 0x39bc20680e10076))) (q (q (w 0x1a446684a91192 0x12f4506893b1146 0xfc408e8457159a 0x21f4037811307fe) (w 0x1ea443f88af1026 0x1f2c0cc87eb0342 0xf740008609033e 0x1a544bb868f006e)) (q (w 0x1a6433e86970d16 0x7a4400803d0312 0x15043608a0a807f 0x167c1968a0d099e) (w 0x45444a8acd091e 0x344264816d0136 0x21f41ff86af086a 0x6843d4887f115e))))) (q (q (q (q (w 0x67c3e581990fd6 0x1a54347803707ba 0xf40c486970d16 0x18c437981e91002) (w 0x430486e30d42 0x47c20381c880db 0x2b342478117190e 0x18d408a8863112a)) (q (w 0x5b40b7809b069a 0xffc35780d10992 0x1fac43f88af10fa 0x1a2c34a875f0d1e) (w 0x18c440081890d2e 0x1bcc37186a100da 0x1f2c0cc81a10f52 0xf740008609033e))) (q (q (w 0x1b60f4803d006e 0x5b40f885c1013d 0x13b434184bd0e76 0x1fc0be847708f6) (w 0x22bc43e80e5021e 0x27d434a868f0c12 0x62434c867d0d2e 0x21ba002c06b000a)) (q (w 0x3441a88f2504d2 0x5b44668835019e 0x12f426885a11aa2 0x23040028895159a) (w 0xf1c1e483f11146 0x67c3e588b907fe 0x1a5434783dd0002 0x164400803d0312)))) (q (q (q (w 0x1b401f806b006e 0x6843d481990fd6 0x167c460400583d2 0x1b401f80050792) (w 0x54c3764005806e 0x7745c94037829e 0x228c0a58862807b 0x16614a8aa6807f)) (q (w 0x1eb2035c567189d 0x14c2036c7930602 0xa546e2806f925a 0xdac2ad8878813f) (w 0x2ac46740cf86ce 0x194c32888c901a3 0x5645828c6681c3 0x155415b410f8022))) (q (q (w 0x44e1a0833f1e7e 0x16aa08ac1a10f55 0x3af208bc35f058e 0x40208ec30f0616) (w 0x40208fc48f1bfe 0x2a7c08f4153959a 0xdfc1db8d62823f 0xa841568d6f0a9a)) (q (w 0x263c355810082db 0x3bf20b9c2ab035e 0xa7c45141c99ada 0x10bc222862a83ab) (w 0x31041ae41dd9a5a 0x193410283bc83e3 0xd0408985671d06 0x91c2b285948227))))))))) (q (q (q (q (q (q (q (q (w 0x8f632684b307da 0x104a134c2e706b9 0x25342308219070e 0x22bc44a887d1182) (w 0x1a5c4a481a51192 0x1a747558e1d030e 0x13b423b818700ba 0x23c5068a5907b6)) (q (w 0x384c2cf8541025e 0x77459d800d02da 0x10cc00e80dd1ad6 0x7c407380f701fa) (w 0x5cc15582a1001e 0xb9c6aa8265055a 0x276c11e41dd84d2 0xaac0ee8a3909a2))) (q (q (w 0x3dc07e82ad0866 0x3207bc26902e6 0x57c0898b3b1c26 0x9a459b819901ee) (w 0xa8415582ad03e2 0x5cc01a802b001e 0x65c58d400d85ce 0x2382015cbc3163a)) (q (w 0x138c60e4035871a 0x16744cb81c881ef 0xa8417382ad1b16 0x240ad826e8227) (w 0x10c20b9c00d002a 0x168c66041c98892 0x123c315862d0392 0x5417382ad02e6)))) (q (q (q (w 0xaac00680090202 0x48a080c98f01ce 0x263c0a941238456 0x47c3158e2502a7) (w 0xaac150800d0012 0x54a08fc2e7055a 0x54e155800d0012 0x19142a081230b49)) (q (w 0x24ec24e862b0c5a 0xab408f815309ce 0xb9c089800d002a 0x17ea006c101049a) (w 0x26146df41018932 0x39ac48141139b9e 0x54e18981aa823f 0x5ce0fd84691989))) (q (q (w 0x6ae06e8e4b05dd 0x23343f5808f03a9 0x77613b836283ab 0x280c31641f18342) (w 0xbcc06d82ee847b 0x9a62f88f0681b7 0x1f82037c06f14e9 0x9be3ca87b11d9a)) (q (w 0x41214fc199166d 0x68465c8bcd1e82 0x39dc32a8cf48567 0x32e47a08bcd0573) (w 0x9ec2aa42e58342 0xf8c1a28dc8862b 0x1d62196c75f1256 0x19444104387881e))))) (q (q (q (q (w 0x3a2413743a599ea 0xf0607088d084df 0x9be0c5826f1b31 0x224a1e6c1350b61) (w 0x36121e8c7a11b5e 0x1c8425443f18d3a 0xf4420783f10296 0x21647598a848813)) (q (w 0x102607384090f76 0x5b20d5c1ab14fd 0x15547868d1d1676 0x34d4695416d8626) (w 0x3417681db03c2 0x36e1898cc301b6 0x76e657800d05e5 0x148c67741e18626))) (q (q (w 0x1a2142c313050a 0x19345978891095e 0xab43b78a450b1e 0x287c293825885db) (w 0x341417a8b2f07be 0x281a12cc2ad0016 0x113c2ca42ad89a2 0x17c42e9441b98fe)) (q (w 0x10ce26c8814885f 0x19fa221c00b0ba1 0xc9c71b444587de 0x116633c8ac88893) (w 0x1b5a233c2090db1 0x394285447b8382 0x2d61b480b4890b 0x22421b4c3690825)))) (q (q (q (w 0x19e41bd441388a6 0x48e5c4812286f7 0x26da0ddc1bb0da5 0x19443b644538caa) (w 0xc3618683888933 0xb021c4c82d1d31 0x7044ac42c181f6 0x51e0a58146893f)) (q (w 0x1192257c4911a99 0x14b43a144b3870a 0x13fe2688e6089b3 0x142e5cb81910b55) (w 0x1d9a288c19909dd 0x10cc2688a5913d6 0x10cc2688943055a 0x356c39182ec8a2b))) (q (q (w 0x4d452a42ed8c02 0x14fe04785279d12 0xd84185827d0749 0xf022a5c6d306be) (w 0x18445fd8d4b0532 0x1754468454d809a 0x34842ba8cad09f2 0x133c26982f50a9a)) (q (w 0x22d444488c701ce 0x71414584d110d2 0x1536701889a85eb 0x95c1d2860705e9) (w 0x275449f8cdf066e 0x1a5434c82651256 0xd1474483cd026a 0x14fc04787af0692)))))) (q (q (q (q (q (w 0x3be42a5819f0342 0x1fc40738d0d10d2 0x166c39188bf09a6 0x13443698651099a) (w 0x23643a442f5810e 0x15d4121855d0682 0x92c0ad80728acb 0x15343e840738682)) (q (w 0x56c72e424b8ca2 0x13ac12584db0372 0x152c1d2819f0342 0x13341c186d31a1a) (w 0x21c328888b099e 0xbd4684810f09a2 0x21c26886d30b36 0x22641c683d88373))) (q (q (w 0x14ac11181ad09b6 0xe0c26985b900e6 0x68444384cf099a 0x67c3e7827d09d6) (w 0x21c3698d0d0a96 0xfec1b4407389a2 0x22641c680e502fa 0xb9c0d7846f003a)) (q (w 0x8640978b1702b6 0x90c2b28341067a 0x1f3c04787ad00e6 0x67c0d084eb181a) (w 0x13e4686854b074a 0x43c3038a7b119e 0x22cc40d80e71a12 0x1c8c45e83a3118a)))) (q (q (q (w 0x133c26683830b36 0x134436981b9110e 0xd3429f4073810e 0x1fbc03988671386) (w 0x134c07381b911a6 0x1344369859d09a2 0x6841254073810e 0x1664039417d833e)) (q (w 0x1ce04384d10da6 0x20c1c68ac71321 0x4d420389aa8373 0x270c08d83c10516) (w 0x34245f88ab910ce 0x6643f78cf50616 0x23142ce88990886 0x22f40dc85990e46))) (q (q (w 0x67c3e781a10f5a 0x21c369859b00e6 0x1234686854f0b22 0x226444384ed1402) (w 0x6843d688bd0372 0x166c039819f0f9e 0x1cc27880870da6 0xb9e03984f08497)) (q (w 0xbd6132890d1301 0xda6043859b0da5 0x120c65684f90781 0x123464e83ed0aea) (w 0x222c0be8d0d1402 0x1b4c1b484ed117e 0x92c328886900e6 0x273c17a84f1010e))))) (q (q (q (q (w 0x1b4c2d38073127e 0x21c125865110d2 0x4d40c48699167e 0x20c43481990fe2) (w 0x1b4c27881a10f5e 0x21c125865100e6 0xbd42cc88c685eb 0x21c369824b0ca2)) (q (w 0x34242c883a485eb 0x16742cc8d0d0a9e 0x13c40be8a01091a 0x222c1b484ed05ea) (w 0x21c369824b0ca2 0x17e46bf424b80e6 0x34a415689db067a 0xbb4686858d1032))) (q (q (w 0x193432589430b36 0x92c085815900e6 0xcf43938a5885db 0xae45b38d5b01ee) (w 0x1cc326864b010e 0x2b5217ac2ed0496 0x26942fc856b055e 0x3b1c1508d350bfe)) (q (w 0xa86326864b1286 0xc3c0db8d5908b5 0x56417682a105ea 0x92c4a1810b02b6) (w 0x14bc00042a180e6 0x1fbc09a8866855f 0x1ea2176c8ef0caa 0x21a17ac7ad0caa)))) (q (q (q (w 0x2962187c1a1055e 0x6e444c4369902a 0xc3c2cc85148373 0x6e445e43d98496) (w 0x1f1a0dcc7cf0f5a 0xfee3c8845f071a 0x6e41fd8d0d1009 0x23c13786971292)) (q (w 0x11dc25183b71e02 0x108c2ce84ed01ce 0x101c1ec83e10702 0x166c2cc872306d2) (w 0x6640d082a1061e 0xb9c039824b033e 0x5f62cd817c80e7 0x229c6998aa11189))) (q (q (w 0x6e646987ef0f5a 0x92e45386511151 0xa8626284c10dd1 0x19641c8859b117d) (w 0x3f407d8931009a 0x259c203841508ea 0x25dc1ff8385095a 0x1a5452e84c50982)) (q (w 0x4dc5ec83c51db6 0x22d43f887af118e 0x6e43288889103e 0x1b4c0d081990b32) (w 0x13603980870496 0x5ac522834910d1 0x143c04d81b50e46 0xe5452881190606))))))) (q (q (q (q (q (q (w 0xc06f80ad0832 0x101c38686f10e02 0x12b434183750542 0x1a3c4bb868b07fe) (w 0x297426284c108ee 0x3b6c46d86950d2e 0x231c09b8bd9078a 0x22d43e887f10f5e)) (q (w 0x6e43288889103e 0x67c02683c10b32 0x92c36981a10332 0xe22b8073010e) (w 0x1363d786510f59 0x66432885990371 0x68404380730da6 0x26c0be88d28137))) (q (q (w 0x1b4c02680830006 0x217a001c1a1010e 0x275449588b7028e 0x26e34c893f0d2a) (w 0xf143e48a9b00fd 0x224a03fcdc1071a 0x26c03f885915d6 0x177452280e70516)) (q (w 0xb54639859d0b36 0x1be434a892b026e 0xaf203fcbd90d32 0x1f3423f80e50b36) (w 0x2524203807f112e 0x1f2203fcbd90d2e 0x12b41e288931692 0x2f6434a897700fe)))) (q (q (q (w 0x166c73a407f826e 0x1f843d8847f1322 0x26442cd8de48137 0x1fc44687c308fe) (w 0x6640cf80730136 0xaba03fc6550002 0x1fc04dc1a10b32 0x1a45da84ec80ff)) (q (w 0x1cc43888a3114a 0x1a432640ad8006 0x3ee03f800300e6 0x1fb444185850279) (w 0xc0cc80fb1186 0x3ee32a807f015a 0x4dc07eca0111b5 0x46646187ed1106))) (q (q (w 0x13b45008d0d0385 0x16d466f811900d2 0x1cc07d858d0b1e 0x1fc05680030332) (w 0x26c32a80010caa 0x1bd424287b480ff 0xd72056c8051d7a 0x3ee4ce8ab91812)) (q (w 0x70c3fe814b01f9 0x3ec185811d1af6 0x16744068f3300e6 0x3ad207dc0030b36) (w 0x167416080fb1a52 0xc799819900e6 0x243445040fb8b36 0x1a6449f85f50812))))) (q (q (q (q (w 0x223207ec0e704de 0x3741918f4507a2 0xba427682eb08ee 0x9540e280fd097a) (w 0x1a5c34c8949127e 0x9940738d0904de 0x2b41858cdf12de 0x3ccc2cd8d0d01f6)) (q (w 0x6840cc819f00e6 0x26c03f85bb0006 0xaba000c6550002 0xffc150407f8342) (w 0x231204dc1371db6 0x169c350809b0b32 0x1fbc3d688a700fe 0x1cc00088851166))) (q (q (w 0xc31881a10332 0x167417a4001810e 0x23c0418799010e 0x3682000c1a10002) (w 0x45ba40038106 0x219c328886880ff 0x2b600088dc8137 0x1ff42cc832f1af5)) (q (w 0x3d046d08ebd1722 0x382c03f892500e6 0x1faa000c001015a 0xaba039c7ef0caa) (w 0x1954433407f85ca 0x1fc04340ad90c6 0x3c2424d40018002 0x7140f082f3198a)))) (q (q (q (w 0x16bc28b851b09ee 0x129472387370802 0xd7c0e0838d0ca6 0xcea03fc0010626) (w 0x342c51240878ca6 0xc54661835d1e2e 0x6f41af807f010e 0x328a03fc0010626)) (q (w 0x3b143168da1040a 0x10043c9899108ee 0x684000898f0626 0x7ec04c828881f7) (w 0x76c1ae8ee10066 0x5ca04cc0010626 0x3f60df80010626 0xa2207dc38d01f5))) (q (q (w 0x76c1ae81fb04ba 0x2cda08cc0010626 0x2cda07dc00101f6 0x403f80fb010e) (w 0x21e59b800080ff 0x101208ec6530676 0x418985431b22 0x115c04c8ceb027b)) (q (w 0x54e0a98000828f 0x6840a9898f028d 0x6842d18ec6828f 0x40a381bf061a) (w 0x3f609e80fc828f 0x408e8147166d 0x245c12a407f80fe 0x76c1a081c5025e)))))) (q (q (q (q (q (w 0x9ba08ec0010626 0x95435d866d131e 0x31d408e8cc5038a 0x39c78b8265047e) (w 0x59418a8cc306ba 0x1fc0de81c108ae 0xd7c19d80010626 0x1fe32980010626)) (q (w 0x18b42a08e61150d 0x280c1c1834109a2 0x404123823f0c9a 0x264661835d01ee) (w 0xc4c0ed886d1136 0x3431240998002 0x46431689690a46 0x76c0d08099091e))) (q (q (w 0x263c32980010626 0x330c291899c801b 0x1a9c1028cc502a6 0xc4c247862d1d8a) (w 0x3470780998002 0x1fe0d0816500fe 0x1552080c5550001 0x684697800100fe)) (q (w 0x388203fc0870ca6 0x46600083131986 0x43208ec0fd0201 0x13ac174413d8342) (w 0x39c5cf830d1ace 0x68408e808f0006 0x4f408c80010626 0xe3298001166e)))) (q (q (q (w 0x2e446828d61173d 0x4640fd8ee10066 0x76c59b813d06ba 0xc4c329807f0006) (w 0xa12001c0050002 0x37409782ef165e 0x8340c5818903b6 0x1ea404180010626)) (q (w 0x194c3f540338342 0x33a4763407f8fe2 0x46600083130bfa 0x2c9407d848f0fc1) (w 0x54c0ef81ff0fce 0x4643ca80830002 0x194c00181990fe2 0x26207dc0870342))) (q (q (w 0x372c07287e1001a 0x330c1ae80e704ca 0x6643d887f101f6 0xc0008313131e) (w 0xa943298087038a 0x31d2006c003010e 0xc54662835d1e2e 0xc4c0e081bd1986)) (q (w 0xc3204cc00103c2 0x3ee00081bf0b46 0xc14f82b31909 0xe000800d195e) (w 0x6aa006c6531a5d 0x1ebc09a8119869a 0x66418984010f2a 0x400180870342))))) (q (q (q (q (w 0x47604381a1184e 0x218c46688ef0231 0x4189811d0fd6 0x46604381990006) (w 0x148c0a98ddd1add 0x1e8c0878d090036 0x7940ef87a7175e 0x418981db03c6)) (q (w 0x1e64047859f0f5e 0x21c0cc81a10f2a 0xc4c08c81db03c6 0x1004019401b8002) (w 0x71412a86bb0cda 0x78c073808f0036 0x4189811903b6 0x6e0808265010e))) (q (q (w 0x46400080db02d9 0x330c4ce401b8036 0xcc407e830d02a6 0x1932019c0010626) (w 0x91c1a08a8709fe 0x17f40a98e831986 0xcc0ed8c9303f6 0x6c14f83130202)) (q (w 0x148c31640338002 0x68478b864d09d6 0x76c59b81fb03c6 0xcc00d80010626) (w 0x99400189568067 0xa2206dc1c501ce 0x36c65780990566 0x6c01980fd0002)))) (q (q (q (w 0x330c07d81528133 0xc4c01980fd0132 0x42aa801b0002 0xce0d08b808037) (w 0x6c04380930001 0x6e2f988f28003 0x21e3e180e31089 0x361204cc3c50225)) (q (w 0x229a06dcd8314aa 0x3c6c0c440fb8602 0xac42ee40fd9b0a 0x32fc4544101884e) (w 0x32e07a80ca821f 0x46625c8c190975 0xb8a08ec2c51a35 0x3cc424413d9cf6))) (q (q (w 0x54e0008052828f 0x17720b6c49708dd 0x12dc5f280bf0362 0x108c55983d308de) (w 0xe340a341738906 0xd020a3c46108be 0x2c74630417d84c2 0x6e6247837a8357)) (q (w 0x1c8442b808f07e1 0x20a41e284a71076 0x139c25e85df0b46 0x18dc43d84d110e2) (w 0x21c411f87f5081e 0xe0c63a888309a2 0x28426f84e3048e 0x1cd443b41c38a82)))))))) (q (q (q (q (q (w 0x21c4441887b0fea 0x1df407341df8a56 0x129c390869d04e2 0x14ac27383c50e6a) (w 0x103c05084bd0386 0x5041a0886083c3 0x113c74941e3825e 0x68413880e70d3a)) (q (w 0x293425480030e42 0x7843f484f303c6 0x1514273823f081e 0x31d40e181df1276) (w 0x28425e84d1048e 0x1e8c6d380e683c3 0x9ec13888451cb2 0x1f0a0f1c2650006))) (q (q (w 0x7963f1886b1992 0x1924581862103b5 0x14640e281e510b6 0x193c3c3869d11ea) (w 0x14ac11f81c103c6 0x139c1238c7508ae 0x31d40ef893b0a8a 0x227c27c84bd048e)) (q (w 0x13440f088a10386 0x113c43241c58142 0x1e1c25580030282 0x9cc30f40038e3a) (w 0xf1400186f91a46 0x229446484bd047e 0x28427387ed09a2 0x91c63a88bb1186)))) (q (q (q (w 0x77c49d8545038a 0x13441238c750386 0x54a001c0a1097a 0x24ec1d9800316e6) (w 0x137c25e81c303be 0x284268824718ea 0x1c8434e85788007 0x20f420781410952)) (q (w 0x1cda0e1c7d9108a 0x7160e78ce1043a 0x265442f87d5094d 0x70e0e181c5113e) (w 0x70c45d81c5109d 0x48c4ce815301ce 0x16841eb84f316e6 0x188449d85410766))) (q (q (w 0x19241df836f0bbe 0x9942958003161e 0x12f411f81bd0382 0x31d427184df09ce) (w 0xe05084d1048e 0x113a091c001109d 0x26c460041c38002 0x1f8c3ec80e9052a)) (q (w 0x114442241c58f62 0x18b20e2c1c5070e 0x3122001c003194e 0x91c26881c100d2) (w 0x3502050c0030142 0x237417a41db871a 0x360c78d41df979a 0x3cc157814c83c3))))) (q (q (w 0x150449d41e397ae 0x7ee2f88a3a83cb 0x1e6a0ffc66d01f9 0x240c079866d1532) (w 0x2cac6ba420d94fe 0x349210ec6970cd2 0x272460042478342 0x251453a425d8ebe)) (w 0xa160008a2284e7 0x158a14fce651089 0x9b446541fb83f6 0xa960d082888543)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,183),(1,1139547609419358381),(2,16107184240),(3,1338782651207984607975840436797446),(6,138548129833073),(9,98967590600843),(11,98967590600851),(13,75264598429080764441837767),(20,130868802688602808906743815),(21,1121506271398437009),(23,1089990971020664967),(24,29058318353),(25,16174743697),(26,12618090917005437362198),(27,8855279414832968810608),(30,76473708765688922161750188),(31,1080983769819512859),(33,40212879281571180919325734689263722610),(37,7342524800849396482188),(38,1135043455203942416),(41,14362787926),(44,4722884429266077171738),(45,126033247002113479417102347),(46,216198623455789070),(47,990911227583766667),(52,133605495619799),(53,1139544862049525898),(54,9150269686871960772624),(55,562982392370012182),(57,1117024659453255708),(58,1288131758479073302),(59,60755865032504556324528270),(61,75263528319747411435331713),(63,1135039057962737692),(67,981884784526180375),(69,1080965077786804368),(73,16712081569),(75,856725237389530740534217719834),(76,481935192605712406),(77,1135043458022514746),(78,117270416639030957860732957),(79,4612203964823819755545),(80,1139529467410391213),(81,1769625),(85,16712081522),(86,1117024661466521658),(87,3394610782212584554510),(90,2028471242300489109506482273075206),(92,127242468005662085500534803),(97,9298239976027773534337),(101,64987511238522682488291475),(103,199027308986435),(104,133057081180274),(105,10183021592041931055122),(108,1360149213027319825),(109,8043483010668542902286),(112,133049565028466),(115,1425454),(123,16980222125),(124,252231818252861465),(125,9150566894760553275417),(126,1288149352678916110),(128,1094498968694907027),(129,117659959230615),(130,98968060395688),(133,1139547059864952986),(134,138548129792015),(135,1135035763588563019),(137,40686628233238),(138,133051712421904),(139,12013887648),(140,8929210537655118545042),(141,8117553796211801292946),(142,1000293334364073784938147889181),(143,70374851567630),(144,534855084482554342030001234066),(145,16241279030),(147,65289927079803932852248712),(156,157233317101590),(157,136900540366993),(158,26297162157928486757777430),(159,8929264584699810431133),(163,12618608874393092939858),(166,70370489188366),(169,1753174),(176,1139532216323989698),(177,107214867234971),(179,1094477525533655194),(182,1121514518809354390),(185,73450914502215694894686402),(187,777499493317219479498777313327),(189,74962145536684829408034968),(190,102816082509967),(191,9298276039463032750131),(193,139104932610193),(198,7969961829223347151000),(213,968380583251255441),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,34458333921665899053891631),(218,14905419600110310195234),(219,873791246241448070),(220,1121522765885268168),(221,1135039059909247105),(225,133053457735850),(226,296756467056394713980866495370661489737750),(228,1103514964244193426),(234,76171182126839188633288751),(235,10847144907794660253702),(236,9187568522633732817071),(237,108203325485551235583762519),(238,101166815117457),(239,1116987826082160656),(240,119859250954267),(241,74962256072996692273872910),(242,9335174025712856965314),(243,819750800968704134),(244,131952133808240),(246,102264245534735),(248,12349464721),(252,130870057148278909912268808),(253,9335174031209408135340),(255,1932164099392897038),(262,819734305609277466),(270,10589223795069578305558),(271,10994736881380184383498),(278,1053937981860438154),(279,1053944579064422538),(286,1121523864255873208),(290,69823436044575159577313474),(291,133057014407282),(292,76473524266702093262626986),(293,1135043460169998426),(300,133603213631635),(302,1032518465439183130984138104887),(308,9335174031211019190449),(309,13577348635934796931113),(311,708166386865478340437516607502),(313,4243016879570331869206),(319,4612203994514123972650),(322,136351522750616),(333,16980312277),(334,157233853874183),(335,981886985562406939),(336,9150665990444492906513),(337,455612715245090992391564951686),(338,8855234388183685071009),(342,1139531116678054082),(343,136355549151361),(346,1089973376620331187),(347,1089971177462849682),(348,9150666023438097121409),(350,103372086837060417840930838),(356,3209999211993493815325),(358,6826092539524871831700),(372,139102986346675),(374,9150666026735557943323),(376,7708172398800220013494626989596701),(378,1117024658647949328),(387,247605237042488134778759692312),(388,297135834677144667480610062360),(392,2029353540382831616014),(395,1089972826193207410),(397,76473487355208345910436034),(404,16980131993),(405,1139531666702352589),(406,69293554643706700057063938193233428509),(417,1085470326480289964),(419,16711590048),(445,1035949424827359432),(452,931005871798913197877985361976),(453,465523393786755840861655188370248951742470),(462,126458200129735),(463,126457260597382),(464,16712081627),(466,9298276004824792498305),(470,4722884453457749278807),(474,7416487435122425118868),(477,1049431081818857606),(478,76473118375279878852583560),(480,138554706501746),(485,4722929496052166516823),(486,2176931999321182937105),(487,129207314784410),(490,1117024664419311718),(495,133605830647955),(497,921139219441970303187357696050),(498,2028471242602572963435951522136070),(501,1288079524898250777),(505,14496800913),(506,856757880895007686586844528662),(513,14942371661443848749073),(521,8966135554849025515698),(523,12470404365078758055954),(525,73148867591322213893497014),(533,73148498570862451714842824),(534,981902380739747986),(535,1139547611231699154),(536,1089990970819895442),(537,139104395944141),(541,14351864159359312551942),(543,73450914547251691101159618),(544,1482905),(546,1090001416650145997),(547,121510397894811),(548,72544182901655031775617067),(549,13355960682153648021546),(551,1089973926376087722),(553,544997684231733304),(556,1035946675981140168),(558,3122383375952297372136621685297776514333548554),(563,9298244509317503328425),(564,76473745663680668939722921),(568,31133455813279747976585238),(573,9335137971623983227054),(577,1094495670428688586),(580,1121515618656944322),(581,977399330331181209),(585,1121514518809747640),(586,16980336800),(588,563016481593196636),(591,76473708765659781815255213),(599,1094495120403931271),(600,995407130629849244),(601,1540340479806816278),(609,576520133112717354),(618,1139532216458084546),(619,995415927595483293),(620,316949224232528772159135596569),(622,1396212645199396886),(624,11879653422),(628,136903627784390),(637,194620672491619),(638,194621209362531),(640,9335174031210683621558),(641,16376553667),(642,601707171482019217629267410998),(645,11476902041),(648,14765719709),(655,14429716633),(656,157234122432529),(659,270248416054059022),(664,1414199006430904349),(666,136900943093920),(669,13282160193960348811304),(670,13282196226605859799080),(675,136905439977641),(683,2072733),(689,9335174031206992150696),(695,16711418009),(700,1288129559791099958),(701,128653665845276),(702,13356005721448725102683),(707,139104932815063),(715,931005871429744064899861381174),(725,12080996512),(729,569508639837186475852587991087),(731,16711868576),(734,157233853972505),(741,14429659281),(742,216198623455789073),(748,1080980472493310064),(754,549957784193497929607120731413282958934050),(759,307042983687456028022492430370),(762,70730204065627242857185294),(773,2089306092919755649107823954173966),(774,8486322008206566809616),(782,563013732679901276),(788,73146801299246691850002546),(791,9187577554574616494241),(793,51509613241051774149857492653679403030),(797,50180385245266858240042181398203031566),(800,157233854144537),(801,106663366598809),(803,130306826453197),(807,3539072),(812,14351864145614343323654),(813,1053963273782313099),(814,14499438098204019736582),(817,14942159955973048975366),(818,15089733908562725388294),(819,15089887040847405711394),(820,3449143),(821,3481969),(822,3514655),(823,3547451),(824,15532703475857474396182),(825,128451098641342737766514699),(826,126033542186047456325828627),(827,14315123789751604543522),(828,14497276099),(829,1925166),(832,14794739135668052885538),(837,3449113),(839,3416349),(840,990912328303599755),(845,990912328974688403),(846,3547423),(847,1801510777770672240),(849,3187043),(850,1769629),(851,1139547611231617208),(854,76473745663669123195527362),(856,1139539913106710722),(860,9150638968851158327395),(862,3547439),(863,9150670557825929183392),(864,73450766923757856256327884),(865,6369256027706776000641441565368346),(866,3383607),(867,10552618574138192035887),(868,31131906138138427236147242),(871,3547447),(872,133603750527158),(873,138555110064257),(874,1139547611030438069),(877,14020088512500852293692),(879,3350845),(880,1035908187906162790),(882,131952200777743),(883,576519582752784426),(884,14942313105852063088706),(885,1089970077414260850),(886,1080944184179867760),(887,15052993570294320398402),(890,810742502202245148),(891,11342651537),(892,3481935),(893,3514703),(895,3187027),(897,7158178969948368552070),(898,252231818252861462),(899,1053922586415644778),(900,36574286196931021798826006),(904,3514711),(907,1286201),(908,136901010129049),(911,3514715),(913,15705358563),(918,8855473062466562695215),(921,1878086262939410514),(926,1089973926577488042),(930,2973999),(931,8855473083357954695207),(933,981863892194385942),(935,86447051503473951885164656),(936,136905507012789),(938,69521130654015936266649614),(939,833196170988953614),(941,133605831188693),(942,8486466127797655748697),(943,3416435),(944,3449203),(947,76473487368719694414119116),(949,70372435370001),(952,1116994424628682913),(955,9335151513211137122482),(956,64684246648803424165101582),(957,1292565532004139034),(959,1058466323049701515),(960,576510784042360857),(961,1540287703315832914),(962,2454431560583041301546289728946210),(963,3473536),(964,28723617905),(965,1892398),(966,11437499272096353927190),(967,252231818856939545),(968,1540297598853333017),(971,1310813),(986,810742502202212376),(1017,9298280542513911234761),(1018,14497112150),(1020,819735405792378934),(1022,837768498281513018),(1025,76473708774696121416466584),(1027,133605294276823),(1028,981864992377716826),(1030,16980517069),(1032,576519582350270546),(1038,16174833770),(1040,1135006073687965820),(1041,139104060121269),(1046,1117024664687747178),(1047,1187889),(1048,136905372278944),(1049,4722830383870988599310),(1052,1117024663614005338),(1130,1094495120471548102),(1131,107212048482320),(1133,972836349491232782),(1134,16174653600),(1135,157236270161942),(1137,12550815771),(1138,3449209),(1139,1288149352678916118),(1140,819753548673900678),(1141,1035947773545725979),(1142,3383424),(1143,1080966175620202523),(1144,576527280542253112),(1146,3481959),(1147,4722884455657577693222),(1148,3088512),(1149,544999334170386520),(1150,9187559540726467076264),(1151,11142297321521979711530),(1153,3506304),(1154,2351232),(1155,2176931999320914501654),(1156,1139540460647653546),(1157,157236270161934),(1158,11142315338119512449038),(1159,8965991420966902775942),(1160,576524531696025650),(1161,563013732679901244),(1162,74962034734606702456537139),(1164,157233853964302),(1165,1139544310750339253),(1166,139104596893867),(1167,1121523864993988761),(1168,102816753746073),(1169,13490192537),(1171,76473745411448850015985837),(1172,133603213615274),(1173,3416379),(1174,2580767),(1175,1072112596985051201050039861270),(1176,1134987379708313724),(1177,11745304721),(1178,3440768),(1179,1089987120515678387),(1180,1010267275345448851108805279782),(1181,139103053611202),(1182,139102986281120),(1183,3481903),(1184,1914056233065955342),(1185,14765744323),(1187,13490135185),(1188,3449175),(1189,139101241286801),(1191,1292563883072307222),(1192,1400667868462891030),(1194,1139547061408858297),(1197,11745468576),(1198,1117027414004408500),(1199,3416445),(1200,11437823592292419944470),(1202,3800425643781877055505),(1206,14430003350),(1207,16174743727),(1208,70374851567663),(1209,18136064257745605194104854),(1210,13020405913),(1211,3416411),(1212,2842967),(1215,118211594469399),(1217,1139547611231748312),(1219,157236270161967),(1220,1135039057694302232),(1221,136904768676024),(1222,1507481),(1224,396364600662237198),(1229,216198623187353614),(1231,1035930179346415643),(1233,8590114830),(1236,1116994424628682904),(1238,118761685803158),(1239,8486484158686758821927),(1241,12550750259),(1242,12549775403),(1244,102816753819802),(1245,3122240455364105195389349438561857214248787978),(1247,2170465435547780508135207559380998),(1249,9150639005139001606187),(1250,13208332681419566800943),(1253,9335174031210683580598),(1255,3481963),(1256,11585073225236054728730),(1257,13355929156955450859567),(1258,3416427),(1259,284758853980834193189330411567),(1260,111230510033572262423887920),(1265,14698438810),(1267,16980336856),(1270,1745107),(1272,1094495120404332698),(1274,3449191),(1277,129207314825421),(1279,972895731106144403),(1280,119311441690818),(1281,136903761952962),(1286,121510733349058),(1294,837769598262837394),(1295,1859759),(1296,2028404386284037923462673126735878),(1297,1116992775226917016),(1302,8855486591412219510928),(1305,1094495120471548054),(1307,1094498968963555482),(1308,16980541659),(1310,118211594494102),(1311,819750799357165583),(1312,120410617782426),(1316,1802385),(1317,563016481593032760),(1321,247615514018863101733507317766),(1323,136903627784342),(1324,1053963273782313164),(1325,252231819058135054),(1330,891425031574052344718489354278),(1331,2028466291749516060052333485178886),(1333,119310703411353),(1334,1558304301117038621),(1336,3948044635120968810538),(1337,134702725243050),(1338,157234122432534),(1339,8590319642),(1340,35063091961364546388115530),(1343,8590147606),(1345,8590114833),(1348,3408000),(1349,563016481593065532),(1352,576509136654090262),(1353,70374851567638),(1355,792726453888360590),(1356,19193348113),(1362,576493741612089370),(1364,576491542320398358),(1365,4722911466257004249113),(1367,9335174029561080512725),(1369,118761685926023),(1371,157236001693722),(1374,15906570445),(1376,16174620832),(1377,139104597115074),(1382,16711909591),(1383,576527279736946744),(1387,1094495670428213395),(1389,19193315345),(1390,1396163716999209010),(1392,8929264583050610270409),(1394,2535600817311215543840439949131810),(1398,12765561280206010277917),(1399,1769617),(1401,139104597401773),(1402,139104932823221),(1404,9298276039463033012434),(1405,1139539912569716930),(1408,116011027546259),(1409,1089973926376145066),(1411,14832836792),(1412,8929291613992276902068),(1414,2028456387322249135360833805762570),(1416,1558314197728321565),(1417,13208413748962376736809),(1420,576524531696156754),(1423,1310777),(1425,4722911482202137485337),(1427,157236001693710),(1428,139104933011676),(1430,131957100691503),(1432,136903896260813),(1436,1094502817254269082),(1439,1974318),(1440,8590147601),(1445,1769565),(1447,1802397),(1448,14765203601),(1449,102816082509963),(1450,131953609588753),(1454,1666447868389384242),(1459,130304208887976),(1463,76473745659174319862538454),(1464,114852675792886373922201692),(1465,8929206035155875692742),(1466,16174547089),(1471,11745337489),(1473,19194404939),(1474,131951596077073),(1475,9335146996966924705946),(1478,139102986346672),(1479,8633918497494803005611),(1480,102816418201768),(1481,76473708765688922161709228),(1482,12618090910408166268950),(1484,1562796904956870678),(1486,1139543210634838210),(1487,1139547609419415733),(1489,1139547609755230402),(1490,139104932610208),(1491,4243161012903637884945),(1492,252231819058159630),(1493,139104530170037),(1494,139104530301109),(1495,563008783400542222),(1496,563008783400542225),(1497,118210788794518),(1499,100065222729782),(1500,1058448728716075162),(1502,114852675792881974466011165),(1503,2535600816102142132265419658395682),(1504,14942272563556993163270),(1505,121509458231453),(1506,118760679162013),(1507,819754099772031030),(1508,16980476117),(1509,133605831155925),(1510,11611144337),(1511,133603213394067),(1514,12550750355),(1515,131953610326070),(1516,157236269916174),(1518,136902889455776),(1519,1103514961828012178),(1520,576487143736950798),(1521,8523382168583801094294),(1522,873796744135131270),(1525,1035946125889290374),(1527,1094498968963571890),(1528,1094498968963571893),(1529,73450582456316567458594962),(1533,2089335797133173826439968242941962),(1535,8855274904080005603375),(1539,11437499272096421175334),(1541,29922832695026112912244742),(1542,16174743725),(1549,136903896088736),(1553,16616688715103144019930474951534026758),(1556,211692274780913678),(1557,70372435369998),(1559,8590319638),(1560,70372435550233),(1561,4722830383871055749134),(1562,69519949927279535533244430),(1563,1540279456911474743),(1564,391843957598208014),(1566,163425616307353245215308726278),(1567,98967926202503),(1572,1139547061408858292),(1576,102816753819818),(1580,131953878761530),(1581,968389380350853254),(1582,157236001693713),(1584,118211191783584),(1585,118210520416413),(1586,8966153565944704819334),(1587,1053962723422060682),(1588,9335133468024087371936),(1589,8929066406522781909138),(1592,139104597450929),(1593,1974499),(1594,139104933011692),(1595,8486321992267675230262),(1597,1139544862251368620),(1598,76473561182699992212930731),(1599,1080994218401956011),(1600,102816485294240),(1604,1135026966354985116),(1606,1116992774958588056),(1608,7969961829223346929810),(1610,157236001693743),(1615,139104932954293),(1617,16711549097),(1618,139104597450987),(1620,1558304301117038618),(1622,13355929156955920621615),(1624,9150422813659485626426),(1625,9150404799260976144438),(1626,74959009283906837427200087),(1633,12349464749),(1635,112163206463641),(1636,2039961),(1637,1121524962492252266),(1638,9298276039463032750258),(1640,1085467577835462710),(1641,837769596718465051),(1644,70374851321870),(1645,995415928736506050),(1646,13208386729564038815782),(1649,136902218088605),(1654,136349106503793),(1660,76170813101849437205921880),(1661,1630361895557619754),(1663,819740354534367366),(1666,12550594707),(1667,1053945129088696492),(1669,16980476123),(1674,13651113095330339184727),(1675,995414829090488477),(1676,1507473),(1681,133050571571313),(1682,133057014268018),(1686,1135041812513841332),(1691,136903963279554),(1692,9150404784419448447030),(1694,16711540905),(1697,113643749955257346237980728),(1698,6715403041492127555638),(1701,1099011914909573335),(1702,1094495120471548039),(1705,1932092074401251350),(1710,103367622207080622914215958),(1721,11812544665),(1722,11437499272096421175318),(1723,70373710807054),(1724,1094495120404078731),(1725,1053941280395296874),(1727,98967590625448),(1732,1121523865396641953),(1733,16980582641),(1734,3039519),(1738,117657945169943),(1739,8633913996085943459883),(1741,117659959230487),(1742,8486186851289478258711),(1744,810742502202146832),(1745,1035926881885814886),(1746,3800277003555106373646),(1751,3948013091778749390865),(1753,9150620988537844391975),(1754,599206504549969763699110838319),(1755,986406529988247702),(1756,1094495120403939478),(1759,183623408468015),(1761,1396163716999208998),(1762,1288061932712206361),(1763,1139544311555645621),(1767,19193520150),(1772,11745362065),(1773,1433745),(1777,157233317101585),(1779,37783396502000237560561704),(1780,1010195646232350740450671951938),(1781,83572548313112),(1782,123617129618052973334986786),(1785,1914089222441812010),(1787,216198623187353617),(1788,4125806661722910743014263376384913609589063714),(1789,1121530463808970936),(1792,391843957598208026),(1794,106663165239441),(1795,14351864157160289263626),(1796,1507485),(1798,16174669984),(1802,1794205),(1803,35063091929836597465554958),(1809,136905506881717),(1811,1292591923102179357),(1813,166038134448170),(1815,247607957310063223079140941863),(1817,55011732994507992415272974),(1818,157236001628185),(1821,1080943082922696719),(1823,9335169524304802873450),(1824,599233708074473546525510582444),(1825,806229551289401399),(1826,1080983767806246939),(1836,981902378725490711),(1840,119857237680263),(1841,134702188298408),(1843,166029410197518),(1844,4496506894),(1848,133603213615258),(1852,9003105606937009922230),(1858,108203104088588605979025455),(1860,157234122432526),(1863,1053910490579599466),(1869,1139544862251368629),(1872,8855491099955487432747),(1875,166579971268622),(1876,1080963428250927248),(1877,138554572406908),(1878,837755302261776400),(1880,1139544312495554741),(1882,981887535050621074),(1886,981883686357368922),(1887,1117012566838542363),(1895,98967925956720),(1901,481935743770640398),(1902,101166680899729),(1906,9298276039463033053394),(1909,11611119761),(1916,9298212957725321977899),(1923,1139544862251368625),(1931,8855504605810728960144),(1938,216198623455821838),(1940,4612231017211802476632),(1944,1089950282311655439),(1945,139104463233197),(1947,16980533461),(1951,1053939631262097546),(1954,103371644061172647422779414),(1955,981870489264152590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576540 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fac3f788fb0fcd 0xb06049807e8567 0xb9618080010fb1 0xb9e1c981d30a39) (w 0x103c5ca897915d9 0xbbe4f8806885d7 0x1ec2179c00b18c9 0x16ec3f942e585ca)) (q (w 0xd0415485aa8617 0xf9c2ad430d867e 0x39e4315430f87ba 0x218427c885e8627) (w 0xc8e63b884a862b 0x14f2197c0791751 0x1acc10f43318e82 0xcee4878bb8843f))) (q (q (w 0x328a1b4c9471419 0x1ddc494810508d2 0x82c1dd41058be2 0x22c468a888e8417) (w 0xdd62868507113a 0x373a1c0c71108c1 0x3b9455943879c0e 0x46f687d88723)) (q (w 0x1f4c3f287db0696 0x2efc15f85e48697 0x195430b8d430a72 0xd4a1cac5810bc2) (w 0xe54162834b064e 0x15fc37786e90dbe 0x2a2c24c87610b02 0x1f743e987e5126a)))) (q (q (q (w 0xd2e2f0861d0caa 0x1f844fd848b0489 0x101c206840b0fc6 0x10d439584fb1632) (w 0xb142c08bbf0cce 0x1f943ef8a8b0932 0x1fa432a87dd0fa6 0x7dc17285e10c3a)) (q (w 0x23ec32a86190c2a 0x169c15988f90bc2 0x9163f785e10caa 0xd2c24080a30f61) (w 0x11dc47687690756 0x28e3f78655048a 0x1e5c0ce84010f29 0x2d2c05142458146))) (q (q (w 0x9141728a4b08ee 0x2c0475a40a38fde 0x13cc0b084f0848b 0xe0c00d846a8567) (w 0x33ec407401b8912 0x6aa0d4c1a50352 0x3cc45f041ab832e 0x2ea418080d085cb)) (q (w 0x4427819f0f9a 0x23243d580810516 0x2ea2068c8371a46 0xd2e000884f163e) (w 0xee4024820306c5 0x3492101c1250252 0x1f34101831711ba 0x1eac04080d10696))))) (q (q (q (q (w 0x304005828b106e 0x2f3418b40d1817a 0x3b7402142038336 0x18a2021c19b0406) (w 0xcbc05342039dba 0x1bac14082070f9a 0x2f34000884f05ee 0x34402181a10406)) (q (w 0xa2c06082a7017a 0x22ec6fd82a48087 0x1a5c33482e3039e 0x346000884f106e) (w 0x2ea408ac0810229 0x62a101c001109e 0x233c1ae80d1022a 0x38c1af82030602))) (q (q (w 0x2f7c145884f106e 0xadc16381c1037e 0x1f32068c0010086 0x10c15b80d10882) (w 0x167c45d40438002 0x1a5c33482e3039e 0x442780e30b7a 0x16f4180894e81a3)) (q (w 0x1954327411581c6 0x2632101c69d119e 0xcbe79982a59242 0x193a1a5c043067d) (w 0x232419788d10ca2 0x80e34e88cf0406 0x66c5e6831706bd 0x80c41b8de30f56)))) (q (q (q (w 0x80c097834a8407 0x213a101c19f0ade 0x80c3e680011856 0xcbe1a385aa862f) (w 0x38c1a5c26d0b99 0x83c19781a10f56 0xc5c32a88cf067a 0x1f340218001109e)) (q (w 0x23c41b88c90406 0x30c44274317906e 0x20dc10187cd0002 0xf0479983428407) (w 0x10e02183170406 0x274c12b81c70bdd 0x24fc26283450692 0x1a6476d80db13aa))) (q (q (w 0x85c4c3808f0d2a 0x213c40b87ed0282 0x38445285a70002 0x36e43283c10aae) (w 0x20dc06d85991185 0xbdc07c40db8086 0x4427800306ba 0x8f2070ccc90f9a)) (q (w 0x384375831f0a92 0x24ec50187ed0282 0x19342fe84e309ce 0x73c43288830c92) (w 0x20dc021859f1176 0x37da070c001109e 0x9943d5820381c6 0x213c1af835d0342)))))) (q (q (q (q (q (w 0xc6437543178002 0x3842c58317063e 0x22ec0e78cc90f9a 0x442788370b3e) (w 0x9b4071890681c3 0x442781a10f56 0x6841328db4862f 0x36ba1a9c35f06ba)) (q (w 0xe0e0d087ab04da 0x1bac1c18bcd1a45 0x230c1a9831f0632 0x232432a88cf01c2) (w 0x219441b83c101b6 0x219206dc8a50086 0x10c41b88a512e2 0x283427840db81b6))) (q (q (w 0xd4e0cf80e19246 0x44417043839106 0x2efc0e38acf03f2 0x18fc2f685eb15ca) (w 0xd841a68bbd04ca 0x283426983a30fda 0x205c46484f1097a 0x193c36788d11102)) (q (w 0x12541e08a8912be 0x233c180888310ca 0xe0c3e68001109e 0x44641b804301b6) (w 0x3a4555863305c9 0xd8444b8265050e 0x22c444084cf18c2 0x12541e0864f0d9e)))) (q (q (q (w 0x233c180888310ca 0x13c43e68001109e 0x10c06d83830222 0x36c4418c1b106e) (w 0x38bc06888c28223 0xc5c13680d9121a 0x442788b11102 0x1a6449f81350f56)) (q (w 0x3cc40cc87ed1d12 0x18ec1e640d18342 0x7e67448699127e 0x225a172c5991191) (w 0x233c20382ad0f22 0x2ac268843314b2 0x2324172817711a2 0x1a5c495894901a2))) (q (q (w 0x3cc43f68e890d2a 0x1f3408881a10332 0x219441b88830706 0x12b2021c0db0086) (w 0x1c7c0a28a7f0166 0x168402140d19206 0x4461f587cc81b7 0x5de298892d1d11)) (q (w 0x70a172c22914e5 0x3b41fa41c38442 0x168c02140ed8822 0xe0e2ce8042862f) (w 0x1e24336819f0221 0x28343f688d1114a 0x13cc2768bc51276 0x4461c188c91106))))) (q (q (q (q (w 0x10c2758dd91a45 0x44608883831192 0x4442788383048d 0x2bbc3b587aa8223) (w 0xc042298477048f 0x331a1c1c3171176 0x91c3e64395833e 0x220c088837d072a)) (q (w 0x23241c188ce848f 0xe543e680430b3a 0xe0e441811106fa 0xdf41c18a03048d) (w 0xfaa123c8830222 0x167446443839c4e 0x220c5d288cf0caa 0x225a021c3c10086))) (q (q (w 0x252423b848d057a 0xfac25e869709da 0x1fb446183170706 0xe543e680e30332) (w 0x1d9a15ec88306fa 0x229426884ed091a 0xdfc1be8043057a 0x36c08882470782)) (q (w 0x11dc59140438246 0x12f404e86da81b7 0x8c20384b70cb2 0x1e4409781330262) (w 0x1c4418281870316 0x2a4452587730d3a 0x1f64476864f1206 0x1fdc41f8847108a)))) (q (q (q (w 0x8e000847701b6 0x37aa04ec0011005 0x10fc03480db9492 0x1f42088c7bf091a) (w 0x1efc0218afb1e52 0x123423b81110f9e 0x44624787c7090e 0x167c08885990f95)) (q (w 0x12fc6f68de88223 0x379c30e88f10c2a 0x1da42be84c30426 0x23b43a9857704d6) (w 0x48e32a8787139e 0x48c3e18a0d01b5 0x1efc3e287bd0f66 0x48e00087b907b6))) (q (q (w 0x48c3e8893b01b5 0x1f2c3db87c90f7e 0x143c2d1859b0f9e 0x12343df8a010222) (w 0x1ec206dc477091e 0x29240cc87931762 0x91e2f089128247 0x1e4c6a580691491)) (q (w 0x11dc47d84010bbe 0x123c3e781110e46 0x9ae3e580db0f8e 0x177c2f08ac30fa1) (w 0x1efc246847711f6 0x10c24787cf0f96 0x9ae06d87c704d6 0x1f0c034812309e1))))))) (q (q (q (q (q (q (w 0x12345ce41239a96 0xaf63df826b1402 0x9e43db80851865 0xd7400087b904ca) (w 0x23c417b80330f26 0x9ac06d87c708ee 0x1f3c15e87d10ca2 0x48c021426b891e)) (q (w 0x1f4413585df0bc2 0x1f2406d8723057a 0x44624787cf0222 0x99c10c83870ced) (w 0x1ecc0428c331066 0x43dc87c50f7a 0x1a743db80330f26 0x1f243e886510c9e))) (q (q (w 0x1f3c17d82ff0f8e 0x25bc17b80010f72 0x245416e412385ee 0x48c2ce87b7039e) (w 0x43dc864f0d9e 0x1f443e387cf0ca2 0x1a943d841238b32 0x44425e863f069a)) (q (w 0x1ec4290879284d7 0x9ac27785110342 0x193c476869d0ee6 0x1f3c3e886510222) (w 0x175a091c1230f76 0x108c5198d4d11d2 0x10c27680690222 0x44409185df0bc2)))) (q (q (q (w 0x48e00087cf0fa2 0xf7c177426b959a 0x41df80ff18e6 0xc404186fd07ee) (w 0x37446a83851a9a 0xc603481111466 0x13cc01881a10f25 0x444135837b0fe6)) (q (w 0x1a2018c59b0246 0xc4276812389a2 0x2643db426b8222 0xe143e180dd0b3a) (w 0x9ac2cc87c916e6 0xc408884ed09a2 0xb0c2f187848133 0x17243e7830f0472))) (q (q (w 0x1d8431385170ab6 0x1c6c2ef88f5139e 0x129c53c8a710e3a 0xf1404c846f080e) (w 0xecc2cc87c909f2 0x1ef43d98b73070a 0x24ec25e87c70086 0x44427684d10f86)) (q (w 0xa6c13580310f7e 0x279a04cc1110062 0xc6a14dc0310222 0x26408880310f7e) (w 0x260a018c26b0536 0x15f204ccb2903ca 0xc45c241e589f2 0x4460888aee8537))))) (q (q (q (q (w 0x446088829b0f25 0x2bd455e8b090835 0xa6e000864d1652 0x7ec1898af30e45) (w 0x388c00080990be2 0x19242ba89d283f7 0xaf6654871d139e 0x10a025c0710095)) (q (w 0x1ec3e7407197de 0x1f2c5c8865518d2 0x444000827904ea 0x19542ce87ca8587) (w 0x70c16181d90f9e 0x166c5c942c38002 0x2e0c4dc4305893e 0x157c27c87c7060a))) (q (q (w 0x1e1c34e89cf0aba 0x1f242ba820f0c9e 0x16840ec89550e7a 0xb0c021800106ba) (w 0x4161820c860b 0x4bc08887c104ee 0x168478382cb067e 0x9c413a8b9104f2)) (q (w 0xdf40bd42c3860a 0x25943cd417b8b2a 0x1d540488ba91966 0xa2c4878d9b1c66) (w 0x5f419e812f00c2 0x168c029807904c2 0x16541be839c80c3 0x104c0db864d0072)))) (q (q (q (w 0x371c5c8833907be 0x2ea465989908123 0x1e6a0bec0531c66 0x20c3d641b78106) (w 0x19546a1875c860b 0x1da423183050dca 0x2b7436686c50e22 0x366c029817d036e)) (q (w 0xe141ce80770002 0xcfc145890f0072 0xd8417b81030122 0x17c42ef89210002) (w 0x2e4410381fd18f6 0x98c113835d1b8e 0x2e442f881fd00c2 0xd7417b892118f6))) (q (q (w 0x287c6e3859d0b42 0x10ba030c0010b46 0xd043b88b29088e 0x450f80610442) (w 0xcf2030c36106ba 0x6f411081671c86 0x1de000884105ee 0x21dc43f85df0e11)) (q (w 0x168c2ce80e90a06 0x1dc49087bf196a 0x64420842f110e 0xdcc0078371002a) (w 0x4029835d00c2 0x24a42fc8c7c80c3 0x9e413a82711722 0x168463d406180c2)))))) (q (q (q (q (q (w 0xc140f1407784f2 0x20e2048c05308fe 0x10c53f82f5174e 0xb0c6cd8d0b0122) (w 0x14c030819f02f6 0x9e463482770002 0x4bc2fe85ff05ca 0x2e4403b82cb067e)) (q (w 0x167401e407784ea 0xd740ec873d0452 0x1de030800100ee 0x18403b8221089d) (w 0xd2c3d140618002 0x2e6425440779146 0x6402383bd070a 0x12f4097815f1cc2))) (q (q (w 0x1c44259409189a2 0x171c0238763077a 0x31ac145800b0032 0x1dc2078091067e) (w 0x68426880e71b36 0xd7431083210332 0x8fc2ef864d1892 0x88c48e82430b56)) (q (w 0x10c799844f041e 0x704030800100a6 0x17c46464047837a 0x246000891d047e) (w 0x1a5441689771951 0x366c2f8818714fe 0x264391417d897a 0x13ac0be8803085e)))) (q (q (q (w 0x3cdc216812f0002 0x2f542ab815f002a 0x5f602380910682 0xd7c1b089271445) (w 0x32320f1c1c10002 0x43268b291e2e 0xbdc35341fd837a 0x211408a8e01114e)) (q (w 0x4029817d0f86 0xcf41458341025e 0x6840fe84eb0122 0x5f6030804703c6) (w 0x5d40be84b10491 0x78c0d081fd09a2 0x1840488341067a 0x541ca4091808e))) (q (q (w 0x139c2688bd502be 0x67c186893d0b56 0x11e07b80470382 0x2446c589a91819) (w 0x412023c001008e 0x31ec28089cb0ad2 0x11c00085f118ea 0x8046c440919b16)) (q (w 0x11c5c88ca3040a 0x2440008b030b56 0x3c5a0bec5fd020b 0xb1c1ae835f0342) (w 0x19240308105037e 0x35a082cd8b02fa 0xb4a05dc4550176 0x81431740d78632))))) (q (q (q (q (w 0x35c5c88ca30402 0xcf419781750176 0x11c0be8105067e 0x1842b38d068177) (w 0x2440008b030c9a 0x35e02380bb15ea 0x4411685891a6d 0x2c0c06b8bdf0032)) (q (w 0x2ec325864d15ea 0x11c03080010122 0x1744da8a5a8123 0x183426c87a48177) (w 0x2043c987ad05ea 0xc043e340d79c76 0x266c05d8db3039e 0xbdc6e140bb81ae))) (q (q (w 0x1a5c1ae81cf0cd2 0x2ec0c582650e5a 0x185205dc00101ae 0x1a64472866b13b2) (w 0x14b432a826d0d2e 0x1e6c42688490316 0x2ec6598a3f10a2 0x18402980e71b36)) (q (w 0x30d205dc0010122 0x2440298cb3147e 0x258206bc00100c2 0x30a434b820f0cd2) (w 0x41604781cf0316 0xc045d4828b0685 0x22f43d287c70102 0x24402380d7020a)))) (q (q (q (w 0x366c03080e70176 0x159c63d40bb8002 0x288c167882318a2 0x2ec0d08b7506be) (w 0x2ee04880470002 0x35e3e580e91099 0x341c5c982cb18f5 0x10042cd884c820b)) (q (w 0x43cd80010176 0x208c2b3810482eb 0x288c5ba891b18a2 0x4048804706be) (w 0x5d40d0817500c2 0x5f62cd80ba82eb 0x103c3e1847f114d 0x1720fec46308ca))) (q (q (w 0x296c17b835d04ca 0x23c6cd8175041e 0x5d6030800101ce 0x83441c88db1059) (w 0x13ac0ba8341025e 0x5ec047864d1a16 0x14c63d81050bee 0x5f40d08091008e)) (q (w 0xa2c000806101ce 0x341a0bac0bb0b3e 0x2ec03080470b3e 0x18c035406182ea) (w 0xb3c4118c511372 0x1841af80011446 0xce448440618122 0x16642da8b911a0e)))))))) (q (q (q (q (q (q (q (w 0xa9403040638506 0x85c1e64047808e 0x1f643cd884b107a 0x166c416406181ce) (w 0x14c12e80431652 0x184c4e1406b8002 0x10c2038b29186e 0x13ec0b285c50236)) (q (w 0x1b7439580a906ae 0x1a0433385df0cc6 0x18c41628a39036a 0x1a5c4a486950ebe) (w 0x13c2048c8ad034a 0x24419981350af6 0x24ac029806b1142 0x22b41088a210d2a))) (q (q (w 0x8540008d97042e 0x952035c04701ce 0x19a40e38dc303e6 0x24634c893f0d2e) (w 0x22dc43c84d100d5 0x2bb2035c0e7042e 0x104433a835702d2 0x6d434086630dba)) (q (w 0x22840a58333058a 0xb8c56e81cf00d6 0x8440d286311442 0x85c43c88ad042a) (w 0x25dc495845701ce 0x1ae34b86690d2a 0x39c035808f0121 0xc04319811480d7)))) (q (q (q (w 0x58459440bb826a 0x1ac02180530d4e 0x182443d8ef91bf2 0x61434a875f039e) (w 0x71c33b843b049e 0x38bc0e681a50422 0x365c10b8879115a 0x1ae00080e7064e)) (q (w 0x18d475085c50155 0x1d7c199806b0ca6 0x13ec0c286951256 0x199c33b872b0876) (w 0x71c1278211034a 0x22b471781cf039a 0xc9c6cb821710f2 0x15ba035c00101ce))) (q (q (w 0x3a4029411b8126 0x5041a681b912e6 0x13c467187e91912 0x166c3e488b7039e) (w 0xa5460d811b1142 0x362c05580931d1e 0x21ec000884b0c12 0x52c08a411b9182)) (q (w 0x212c14a80011096 0x19a405d41698002 0x1fa46e280e30d2e 0x22b4000884b0332) (w 0x254417040bb90f2 0x166c45b81cf071a 0xacc23b805301d2 0x212c18080bb09e6))))) (q (q (q (q (w 0x1f2205dc87b0002 0x194477c80bb0652 0x934430811b1386 0x1f2205dc8c110f6) (w 0xa2c097819f022a 0xcf41a08e8f0566 0x44258631008e 0x332c1af411b90f6)) (q (w 0x231404988dd02eb 0x2ec08d88c70ca2 0x2ca205dc20f1182 0x11c36a8b030246) (w 0xbe4035411b8002 0x7e44cd8ba905ee 0x1e9c224808f01c6 0x6640d087c90fd2))) (q (q (w 0x4425824d033e 0x46c4308879115a 0x169c4168653118e 0x231c5d2820f0176) (w 0x2ec2d38653105a 0x139c2fa406b90f6 0x1e7404284bd09a2 0x85c05684f116ea)) (q (w 0x85c42b8ba500d6 0x124405040bb80d6 0x8045c881e30247 0xd7c1b0873d0552) (w 0x405d8047067a 0x1a427840bb841e 0x222c328888682f7 0xa0c64083a482fb)))) (q (q (q (w 0x280427883ef0d7e 0x123436988dd02fa 0x61605d820f091e 0xe94141846706c5) (w 0x6e636988dd1902 0x1c4c3858733125d 0xe8475e840f172a 0x1ed46d180e9039e)) (q (w 0x2ac4188cd10b36 0x78e13284bd0002 0xe4c35b89490715 0x73c074860b04aa) (w 0x1ebc45a88bf0102 0x7ce000885300a6 0x26ec65489770d11 0x1fc41ed87af025e))) (q (q (w 0x280c5e6834101d2 0x20843e888a919c6 0x22d4444888b10a6 0x128425e84770002) (w 0x7a210ac31f05ee 0x69410a86530b36 0x4029806b0432 0x83c05d81850372)) (q (w 0x1b1434341e986be 0x1d1c03f89bb05c2 0x21343e587a901ae 0x85600088af10fa) (w 0x8540f1c8dd03c5 0x8640d283db09ca 0x4029847700d6 0x2ec0c281b90942)))))) (q (q (q (q (q (w 0x3b3c1af82f7041e 0x8540f185d8842b 0x1134000805308ee 0x6140dc849d0942) (w 0x7ca0f1c20f0176 0x22a45e68a0307b6 0x194c061888b0fa2 0x6940f481e30b4e)) (q (w 0x128423b806b0432 0x6140dc835f063e 0x616132820f0176 0x61439e85031419) (w 0xd7c311849d0002 0xd8410780bb0372 0x2ec10781b9068e 0x1b2c47a89c4830b))) (q (q (w 0x13cc0c284f08373 0x1ebc32987a8830b 0xa5c14789be83c7 0xb8416f81c7039a) (w 0x214c329884c83d3 0xa439b41f38002 0x1f401d82e70726 0xa5c01989bf0f3a)) (q (w 0xb8c17b82f905fa 0x217407481b905c2 0xa60e7821710aa 0x2ac014856f0f75) (w 0xa610b885f0136 0xc5401485b700a5 0x194c43180ab0b36 0x6146cb8ef90136)))) (q (q (q (w 0x1ac10b80010176 0x222c329887e8053 0xee18c808a8067 0x22d203ec6530009) (w 0x442045c8af0ca6 0x2ee6cd809b81c6 0x233445f826d1b49 0x1203ec07d0102)) (q (w 0x68408d800d801a 0x232a0c2c029041e 0x214208ac1150802 0x6e6000884d0caa) (w 0x444145812f022a 0xbd4023833d0682 0x67c0d081850da6 0x100a08ac029041e))) (q (q (w 0x2e41aa816f0872 0x26fc36e80cd0262 0x2ea417c81b50d02 0x194c1098217034a) (w 0x266c0e681c70d2e 0x38c0c586950d1e 0x1174501416f8102 0x7a402181fb08ee)) (q (w 0x1a2c334816f05ae 0x2040c5899b0d2e 0x1e745ff8ef901c6 0x68432987bb0fb6) (w 0x3a84056819f0332 0x365c42e885710aa 0x85c0d28001022a 0x456014806b0432))))) (q (q (q (q (w 0xb840e7859b10bd 0xc040c586970cd2 0x1eec3ce89c30102 0x9340cf81a10126) (w 0x454014806b042e 0x6164d98ba882df 0x7a6040816f041e 0x1c8c6d9817f05c5)) (q (w 0x83c00089290b36 0x2040c586970cd2 0x29920bfc11502de 0x46d988bd09f2) (w 0x169c0bf80430b36 0x2040c5869713ea 0x199c3a081150602 0xbf4035821305f2))) (q (q (w 0x1a7a0bfc1a503d2 0xc042d3817f0c62 0x84c17c8681022a 0x7a417e81a500d6) (w 0x5fe08a80290126 0x7a61b283671b7d 0x22ca0c2c3010309 0x83c0bf81850126)) (q (w 0x5bc0148081022a 0x454049802882ff 0x1f4432887ce830b 0x442111c19f042b) (w 0x88c023823f833e 0x5bc014817f030a 0xa1c0cf806c82ff 0x19a416f82f706ba)))) (q (q (q (w 0xa2c09781870d2e 0x1b619e83411b16 0x1b40d080930099 0xa4107816f02fe) (w 0x18c1ae406d822a 0x28044034063981a 0x1cf42dc858d055a 0xd6462883250412)) (q (w 0x11c1a0806302df 0x24c428865110a6 0x20f40008841033e 0xb402440638002) (w 0x4ae236812b076a 0x3cc02980e3047d 0xa408a806300da 0x934107806b042e))) (q (q (w 0x40b740298002 0x18e0238093033e 0xa0c13e8e6318e1 0x166c3648da280d7) (w 0x417b82c719a2 0xa0c132828b0052 0x1944428406d84fa 0x1734071811590a6)) (q (w 0x40498223009a 0x1ac036835f02df 0x1ae1328029050e 0x14a036c6530fa1) (w 0x19a456e82df0136 0x404082530d6e 0x6ec13d81e302ff 0x994145835f05ee))))))) (q (q (q (q (q (q (w 0x1b4c0148cc903e6 0x2ec2e6418580d6 0x33240c281a103c6 0xa400086d303e6) (w 0x3aa20c2c06b04ca 0x9a415a83191a32 0xf3417a42098002 0x85e0cc81a100e6)) (q (w 0xb340ef83cd00e5 0x80406280bd0572 0x85c1af8a1d058e 0x9340008209015a) (w 0x61403582650052 0x288c0918920818b 0x48e023800106be 0x68405d85cd05e9))) (q (q (w 0x40dc8123033e 0x24dc0c6412384ca 0x9a4664848f03bf 0x11c78382cb0246) (w 0x1ac0148001018a 0x1dec07e406b830a 0x127c72040c583c2 0x48e1638001056a)) (q (w 0x48c0238d0514ad 0x415a82b7126e 0x46c0fd4123858e 0x31d428184eb16ce) (w 0x46e18f85f11652 0x2041368ba90f95 0x6e417a817f82fe 0x67c17b80290236)))) (q (q (q (w 0x9ac3bc41858342 0x2114097810a8403 0x15e45ec8a99107a 0x6643ec81a10f36) (w 0x2e1c5f5410b8002 0x19c00482ef01fe 0x18c1588339045a 0x2ac4d4859b008e)) (q (w 0x40cf81230b76 0x20f409a833680c7 0x42c34a892b00c6 0x8045d488410fb2) (w 0x16ec0c280ab011e 0xb1c0cf81990246 0x41b0835d05ee 0x1ac1458029049a))) (q (q (w 0x2045d4811480c7 0x684000804d0446 0x7cc0bf81e280cf 0x67c0d080670126) (w 0xd841ae82f700cf 0xa4145806300d6 0x22fc32988b880c7 0x2046cd805c80d7)) (q (w 0x408a41238002 0x5fe26884b6822b 0x1340e780810621 0x6160498223022a) (w 0x80645f86511179 0x802104c0810a4d 0xd840d08093030a 0x1eea0c2c0290b36))))) (q (q (q (q (w 0xd1c6d1421781c6 0x9940b7827d0506 0x166c0148185050e 0x73c1a38cd08447) (w 0xa1c132816f0446 0x9260008029030a 0xe841a38cfb1d79 0x1ad44ea80ab09f2)) (q (w 0x9240ba822304a2 0x9940b7827d0506 0x2ae0148185050e 0x5d646386511189) (w 0x14a111c24d1a0d 0x13e41c6804302f6 0x12941e28cfb07ee 0x1774021417b8002))) (q (q (w 0x271420384f90493 0x318423b80530f06 0x92c27884cf09e6 0x27d437d808502f6) (w 0x1adc35d89d51292 0x1c8c10088ff0d6a 0x9940b780630002 0x13408a817d0052)) (q (w 0x2ac0ba8185050e 0x3ccc68340ab8b36 0x95c3a2855c82df 0xc920bac1cf09f2) (w 0x41b0835d033e 0x2eb40becd8b02f7 0x1bd41e687fc830b 0x994143827d1b42)))) (q (q (q (w 0x139c0348047030a 0x6163268bad09a2 0x80605580290b6a 0x30a42fa80af135d) (w 0x166c1ca8d9b011e 0x11c2eb8371080e 0x28e425e84e700d2 0xa400085f91756)) (q (w 0x8040bd80ab00c6 0x362c01481850b1a 0x5f405540af8156 0x6165c680aa82fb) (w 0xcf442b81410579 0x21ec43887df045a 0x2ac031824d002a 0x38fc0b487c88283))) (q (q (w 0x362c2d3814b057a 0xc044eb41698156 0x2284453889f0f86 0x362c0008169108a) (w 0x5d20b4c5750156 0x218441e885f011e 0x166c1ca81691a0e 0x134427386450282)) (q (w 0x9340008185097a 0x163c2ba80630052 0x10c0be80ab0b1a 0x1aea0a0c5b5015e) (w 0x994047825303fe 0x1344301882306ba 0x19345e486490aae 0x2ac0b78d8b0052)))))) (q (q (q (q (q (w 0x2bc0a0824d00c6 0xc4320810a815f 0x30a435d8d9b0cda 0x67c6c5800104ae) (w 0x1904088826e8063 0x144c23b861a8283 0x166c2ae884909da 0x193432585750bbe)) (q (w 0x2144141835d05ee 0x21120b4c0011b16 0x5a425e84d114da 0x1a5c4bb89d511ca) (w 0xc408587d90d2a 0x23c6c580010332 0xa4000884b06c2 0x42e05782830156))) (q (q (w 0x16a0b4c4d11285 0x2884611805b8792 0x99c16f828d0526 0x21d442f87e7133e) (w 0x18346ce88b71156 0x73c0d181eb0002 0x1a5417b8031039a 0x24fc12986970cd2)) (q (w 0xd7468381410d32 0xa0c1268063037a 0x2b040cc81a1033e 0x23c05580af0216) (w 0x17ba018c59b0052 0x198c65685610786 0xa4c0e781cd09fa 0x2ea412b86a3043a)))) (q (q (q (w 0x24fc0da867701c6 0x22bc43e87cb13aa 0x9b434a86991026 0xf34744823b068a) (w 0x68403982f50412 0x6e441680ad0aae 0x7ac18f831d1a0e 0x18c014824d037a)) (q (w 0xd7417b86310062 0xa5406240ab86c2 0xa40f08f2517fe 0x9144ff40af8062) (w 0x42e023833f1d6a 0x2bc79285ad1099 0x46c021810b03c2 0x208c26884eb02f6))) (q (q (w 0xa400085750c9a 0x2ac1ae803100c6 0x2be1b081a10aae 0x9b479288e300c1) (w 0x934000884d0f36 0x18601880630052 0x26a468586230215 0xcf46838243123a)) (q (w 0x1da0a0c5570002 0x157c12b83c505b6 0x2ffc4ea893f018a 0x3f479286950d32) (w 0x1de018802903c2 0x5ec062c62309d9 0xd742688a39059e 0x230406c87a682df))))) (q (q (q (q (w 0x3f434c893f00ee 0x155c01480af00c2 0x67c0a0816f0342 0x2ac031835d06c2) (w 0xcf2030c24d0062 0x24643d84077971e 0x403987d91992 0x20f466482168157)) (q (w 0x94a057c001015a 0x2bc01482651d4e 0x19b401880ab0316 0xa413282530d76) (w 0x934031806100ee 0x262c09140618aae 0x68414481e3040a 0xa412681bb06be))) (q (q (w 0x99401886d31992 0x231c32988c080c7 0x9ec018800c80ef 0x30a2031c06100c6) (w 0x7cc01480010176 0x9b400240ab8062 0x78c05582db00ba 0xd8417b81a100ce)) (q (w 0x7cc664806306ba 0xc401480610da6 0xa632988a2800b 0x406b80e900d9) (w 0x9b43a3403183e6 0x18612b82530c1a 0x7ea002c08f0009 0x43688b291746)))) (q (q (q (w 0x14c24787f480c7 0x9ec0dd835e80cf 0x218c329886880db 0xe34207813c8157) (w 0x73c438806701d2 0x10c43b8169052a 0x16642ee859f0066 0xdcc0028857143a)) (q (w 0x4420801906e2 0xddc247845880cf 0x13a402340af86e2 0x1403385990066) (w 0xce3df836d06e2 0x32014c0291151 0xf1c339400d9dd6 0xa347178a211846))) (q (q (w 0x2440d181cd0526 0x1e3c1648e690d32 0x7cc0f180850312 0x2f3403f80290116) (w 0x6ec118814b001a 0x361af802905ee 0x1ac36581cf1281 0xa2c042859f05be)) (q (w 0x1b417b833d03c6 0xd841af832f04ca 0x14c018800d0156 0x1400081f30b6e) (w 0x340198ba4801b 0x142cc80331836 0xa62cc8004801b 0x340148ba51311))))))))) (q (q (q (q (q (q (q (q (w 0xb146fc400d8066 0x140416f83330086 0x19a409a81f90422 0x1eec3e3892b0ebe) (w 0x71c0e786950d2e 0x266c5938653008e 0x366c040826d00ba 0x1ec43e5898900a6)) (q (w 0x1f1408887b30f26 0x154c00087b90f7a 0x6640d08609000a 0x3712018c00d0126) (w 0x141c019c5c51b1a 0x1202ec2950a1a 0x38c03e40678b3e 0x1a40ef406d83c6))) (q (q (w 0xec14d84d10216 0x9340008047091e 0x3404981990342 0x45ff85b28077) (w 0x11643ab849280fb 0xec03e8295011e 0x24c033803100da 0x123c021800d0342)) (q (w 0xecc3ab823c8123 0x23c2158b7306fa 0x2bc021807d052a 0x18c048848f155e) (w 0xc4033806d0076 0x161c00681a10126 0x24c018806700da 0x2dba048c00d0342)))) (q (q (q (w 0xbdc61c40af89a2 0x1f7c70b887081af 0xd741448205047a 0x177c2c5858901ae) (w 0x23c126864b0c9a 0x35c3154123800a 0xc51640d78c8a 0x71417b835d0c5a)) (q (w 0x13ac06b86490bbe 0x366c0578123097a 0x10c14a809100a6 0x664126800100c6) (w 0xc4036803b00fa 0x14047809300ce 0x2e2001c00d0342 0x37c14c80cd082a))) (q (q (w 0xa441994031826a 0xc5eb403b868a 0x3404981a10002 0xa1c101804c8007) (w 0xd84006c2650da6 0x18e0018115042a 0x1372006c00d0229 0x340c586970cd2)) (q (w 0x684026808101c6 0xc08a821500c6 0x80c18082a0801b 0xbb417a80e30e0a) (w 0x6840cc85990372 0x1c12026c00506b6 0x6e441c80e30296 0xbdc1678ca51472))))) (q (q (q (q (w 0x1360028327009a 0x6e2031c5990159 0x11ec17b812f01f2 0x134031835d1372) (w 0x1f2a026c005049a 0x1f3c2cc80638caa 0xc002804d00db 0x14001806c809b)) (q (w 0x1b34203838080db 0xbdc16382e10bb6 0x1f6000805306be 0xf5403e84f708e1) (w 0xbac02185f90b3e 0x14c02380e9015a 0x1cc5778c6108ee 0x138c26884e71072))) (q (q (w 0x1b40028001097a 0x3aa40d080030372 0x34026824d0052 0xa475481a109e2) (w 0x36006804d049a 0x34443865510fd 0x21fa006c0030052 0x154c4438655103a)) (q (w 0x73c2cf83d4809b 0xa4002800d0372 0x366c4cd400d8006 0x73c17a80a10102) (w 0xf54132827b09d6 0x19342cf835d1446 0xc940dc82b90b16 0x140008003001a)))) (q (q (q (w 0x1664369400d8052 0x360018005001a 0xa12031c0630f9d 0x36001800d037e) (w 0x9b434b86711195 0x20410180e30316 0x73c00681a105ea 0x19c00181b907aa)) (q (w 0x14001859900c6 0x1b4c4a582ae8007 0xa4002804d0006 0xaba001c0031992) (w 0x39c1b081a10b3a 0xc59f40058006 0x96c5398f06801b 0x9e413a82b90b42))) (q (q (w 0xc073800504e2 0xa5427c80328053 0x3ac403985df0086 0xf542ab8f07105a) (w 0x18c0dc85a30b42 0x9c413a82b90882 0x1413c8029015a 0xfda002c00301ce)) (q (w 0x15646058021004e 0xc43338765065a 0x1a6437c860900ba 0x6944e883490076) (w 0x1a5449583370436 0xb8c6ba81ef026e 0xc9c47386970cd2 0x9e14a8165094a)))))) (q (q (q (q (q (w 0x7bc01387c50611 0x35d41718349034a 0x19a44e883370076 0x239c34a86971256) (w 0x59409b84a50c12 0x3652013c295064e 0x2e5402940298136 0x1b52018c477091e)) (q (w 0x2e443fe40339b16 0x34f431880270066 0x362c134804304e2 0x39c0028cc90052) (w 0x139c28840278006 0x1469e80330dea 0x1ff2019c00301ce 0x1c4c34e86d511be))) (q (q (w 0xcc2478031008e 0x34f40008029004e 0x362c134804304e2 0xc07380051992) (w 0x436a8bc6804f 0x146c582711a7a 0x35ea018c00301ce 0x34f401880270daa)) (q (w 0x362c00180e704e2 0x362c08d4027800a 0x3162018c0050632 0x362c0148075043a) (w 0x76402181a10642 0x14000835d0062 0x39c01383610332 0xd840d08bd70006)))) (q (q (q (w 0x146c58001004e 0x1f0c10e8dc4804f 0x21143f1808710b6 0x31451c40338002) (w 0x764021803309a2 0x44ad82710062 0x155c0028cc9004e 0x279a018c00301ce)) (q (w 0xc463d8ebd0c46 0x362c36a80271a7a 0xc600180e7000a 0x5fc14a875f16b9) (w 0x177c0ae80430d2a 0x5c2b18ebd1b8a 0x1bd43fe8c7b0026 0x330c5c887b5178e))) (q (q (w 0x436a85570062 0x33240138d8b1a7a 0x1600180e7000a 0x12009c489173d) (w 0x1600180e70b42 0x1b4a00bcccd0085 0x1400180e70b3a 0x308c10d805a804f)) (q (w 0xa341498e691442 0x72c0e980ab026a 0x69c14582e1067a 0x1a5434b8a5b0cd2) (w 0x168403b8adb0106 0x39c17b81bb0462 0x67c014808b0006 0x9c0cc82c103e6))))) (q (q (q (q (w 0x1ac1b081a103c6 0x168c1ae8005001a 0x7ca018c00301ce 0xce002800d04e6) (w 0x382201dc0030f15 0x3400282710376 0x13600180e70062 0x9c3a888fd1c45)) (q (w 0x3400282710186 0xc073803104ea 0x27c67c405b8076 0x26241af807b0156) (w 0x423b848f0942 0x9c40dd81f3004e 0xc413b804d00fe 0x14006800301ce))) (q (q (w 0x17602d80430076 0xf8c27c85a1118d 0x27441a486670eca 0x68c0e5892b0ebe) (w 0x4d4019809f0d2a 0x9c304829514ea 0x1fc06182bb0116 0x16c021806b009a)) (q (w 0xc4138803b04ea 0xa44c4800301ce 0xce002800d03e6 0xcc0558a730c55) (w 0x30c0dd80271992 0x9d402e800504e2 0x3400180e70062 0xc412d835c8063)))) (q (q (q (w 0x3aaa019c00301ce 0x1a544958335069a 0x83c0f9802914ea 0xb0411080ab026a) (w 0x68401981bb0332 0x146648031065e 0x3400180e7004e 0x2adc002c9050007)) (q (w 0x9e1798042801b 0x29da018c0031345 0x9dc38c40338006 0x13623c8a528077) (w 0x4a02dc14501d9 0x1b5464f80470b12 0x108c02140138632 0x18e2eb804280bb))) (q (q (w 0xada033c90f0085 0x16ec218406b8b76 0x1ce001861480db 0x10a03bc0030c2d) (w 0x107c021407b883a 0x1fe214804280fb 0x18f2040c5cf0085 0xc31f40878006)) (q (w 0x2462dd82b48117 0x2572049c2b10085 0x28dc021409b8b76 0x28657c8042813f) (w 0x23b2055c0031551 0xc47840ad8006 0x2e6001864e815f 0x240a061c0031269))))))) (q (q (q (q (q (q (w 0xc3c340c58006 0x35e0018810819b 0x29fa06fc75b0085 0xc17840ed8006) (w 0x4562dd8ae081f3 0x10a08dc8d50085 0xc1d641238d5a 0x5065e58042827b)) (q (w 0x10a0a2cad70085 0x2fc4021415d97e6 0x5be282804282cb 0x10a0bac00311ed) (w 0x16ec635417b979e 0x6166a6804282fb 0x2e4a0d3cd4b0085 0x35e402141b98b76))) (q (q (w 0x7160018aa48377 0x10a0e6cb390085 0xc6bb41d39b72 0x77e594804283b3) (w 0x2d020f1c5010085 0xc61941eb8006 0x7e60018c2e83e7 0x2c0a0fdc0031505)) (q (w 0xc7a341ff8b76 0x80e21f80428403 0x2a4a102c5bb1e65 0x16ec22242098006) (w 0xbe2dd802e8423 0x10a10ac3df0085 0xc419406980d2 0x86e2418042842f)))) (q (q (q (w 0x10a0b3c1670085 0xc3a5421d8d82 0x90e2dd85468477 0x10a122c5bb0ecd) (w 0x260c021424b885e 0x9462dd8bde849f 0x162129c5bb1a59 0xc3c040598006)) (q (w 0x98e00183ca84bb 0x1b9a132c00319b1 0xc26142678006 0x9ae2dd841a84d3) (w 0x2a420a6c0030299 0x964021426f8006 0x9c6001891084b3 0x113a0e4c5bb0391))) (q (q (w 0x16ec08c42738b76 0x836001820c8233 0x10a0b9c1730085 0xc34021427585de) (w 0x9ee0018b7084f3 0x47a13ec0031645 0x404021411f8006 0xa0e73880428203)) (q (w 0xdd200dc01b0085 0x12bc02142878b76 0xa3619d80428513 0x10a148ca330085) (w 0xc06842938722 0x70e2dd81c281a3 0x8a09fc5bb027d 0x26402140038006))))) (q (q (q (q (w 0xf62dd803c8047 0x2d42021c5bb0209 0x27b4036409986d2 0x5ec3818340820b) (w 0x22e2ef808a82f7 0xa5e06684f91be5 0xa214cc2691095 0x21040b0429b833e)) (q (w 0x292c17b8b0682c3 0x123c428816110a6 0x168c424416188ee 0xb94107884b052e) (w 0x193404d857514e6 0x1ba408e409b8c96 0x91c29b84cb0992 0x213213dc1f704f6))) (q (q (w 0x211c425827b0b3a 0x1684429883f0fee 0x2b43b4877300e6 0x26c4298d391496) (w 0x21440b087d908ee 0x1a443fc409b891e 0x28fc13288450d36 0x83c1a0427b9492)) (q (w 0x213435e812f01b2 0x39c2cd80b90066 0x26c0b08a490f36 0x3dc406804281b3) (w 0x4c4003404395f6 0xc8c6f185c50266 0x19b43b0884d0b32 0x31406188fb0606)))) (q (q (q (w 0x10c4298d391496 0x292413d879b003a 0x124424684870222 0x210441f87f71402) (w 0x58419387d908ee 0x123c428809b01ce 0x13c2021c0d91092 0x314336857902c2)) (q (w 0x2d52021c043107a 0x29ac4a5879b101a 0x366a04dcd9b1082 0x10c04d40d98942) (w 0x11c53a883c8137 0x10c3ec80c50cda 0x4bc076409b8136 0x133c2308407096e))) (q (q (w 0x2e5442288411406 0x14c23b80c50e22 0x36602180d90086 0x1b6c26380e11089) (w 0xd4418340e19082 0x3940cf80e1069e 0x1f643fb88471b36 0x1da403981f70ee6)) (q (w 0x10c0298d39015a 0x214c06c88511496 0x1ee207bc4770136 0x3644288d390006) (w 0x31438880f7172a 0x14c23b809b10a6 0x67c07040038086 0x29ac1ed86e9023a)))))) (q (q (q (q (q (w 0x11841d4840b0006 0x1cc0fb80f704de 0x3644288d391496 0x3143b487730e22) (w 0x14c04d8853015a 0x1fdc42387d90086 0xe23b8841107e 0xc23b87171495)) (q (w 0xac56d879a8087 0x12846cd80c50cda 0x10c428848f093a 0x214a015c0031082) (w 0xe001802b0aae 0x2e54015c9490185 0x38d45bf80e68087 0x3666cd81f88137))) (q (q (w 0x314336809b0f71 0x3866cd80308137 0x38140d5809b00a5 0x664631409b9082) (w 0x366c68b8b4e81ef 0x1e6c04188410062 0x26c3cd411d8136 0x134253413196aa)) (q (w 0x103c09e80f110a2 0x1c7c029830b00b6 0x314630866d0e22 0x134c01883a3108a) (w 0x12f42738bc309ca 0x26c0cc84f5036e 0x1fdc42388490262 0x13b2026c0031082)))) (q (q (q (w 0x2b6c4ba8d9b027e 0xc420809b0f36 0x136062866d009a 0x6da098c4d300d1) (w 0x20f448581338136 0x11d40258a00827f 0x1e40c28289032e 0x6243fc879b01ba)) (q (w 0x4bc0aa8a99030e 0x2104029805d096e 0x12e02684d3028a 0x4cc0c589751b35) (w 0x4fc422804b08ae 0x7ea002c0051082 0x21044ba404b9b36 0x13d409880e080f3))) (q (q (w 0x13404d811d036e 0x4c4025407980f2 0x1e40c9879b009a 0x64c08e84ed0136) (w 0x23d4066404b80f2 0x21604281f280f3 0x74a04dc1370065 0x57403882150182)) (q (w 0x29044208a008183 0x4845ee40e180ba 0x38426880a1047a 0x73404f84b71482) (w 0x1c4049805d1082 0xcaa04fc7230182 0x123c50080a1099e 0x27a070c14100ba))))) (q (q (q (q (w 0x61410e87f90efe 0x21040e98a410912 0x304038809300ba 0x5bc070818480e3) (w 0x304420809382b6 0x1c426880a0813f 0x1c604f805d01be 0x3040388093096d)) (q (w 0x1c8a038c05d1082 0x11d41cc839b0406 0x24e038805d1082 0x24c04fc0dd01d9) (w 0x24e02e84b7025e 0xa441d88525073d 0x24c3fc80bf08ea 0x17410d84b700ca))) (q (q (w 0x210466d406580e2 0xe5c506409380ca 0x324404c8bb6823b 0x1c8c2b68275017e) (w 0xa446398525109a 0x1c403280930236 0xd4a032c84100ba 0x1c60328d9b1082)) (q (w 0x10a049c3011495 0x354c062411b88ee 0x21613680848243 0x4c60b184d31285) (w 0x1aa015c02b08c1 0xd0419f822d0382 0x4fe47780ec8267 0x2407f8491020d)))) (q (q (q (w 0x1b403441078002 0x41c0c884f280db 0x41e000800901fe 0x50606286fb03d1) (w 0x51626b815102f1 0x209c0e780790a39 0xd942cd88750b3a 0x504413415586d6)) (q (w 0x16a42d080ce8283 0x3344fa89cf0a2e 0x5041b583650186 0x168c0aa887d10ea) (w 0x1a456640cf8282 0x33c000883e8283 0x2240a48188819f 0x576174806a82ab))) (q (q (w 0x28020b0c1f901cd 0x58e02e817313f6 0x10e44a80f30085 0x14cc28b83a700e5) (w 0x12b402783e480e7 0x11e452981d9094e 0x5be067840f08fa 0x2c3201dc19b0075)) (q (w 0x81c0944179819e 0x3542488193024e 0x5640ad86ec8253 0xbfc0b688ca82b7) (w 0x196433b81cb180e 0x2adc0778051112a 0x16f43e580ed1d12 0x19b43348349068a)))))))) (q (q (q (q (q (w 0x31406181c500b2 0x22bc40980a9052a 0x218c06380bf025e 0x22e40a887eb02b2) (w 0x1660678001109a 0x2252013c0bf004d 0x21340978027001a 0x1e2a006c0590002)) (q (w 0x3143368e89011e 0x5443f5815910c6 0x4426400d801a 0xe14089867a804f) (w 0x37466d846b18ce 0xefc008801903a6 0x1fc00684b70976 0x257c045806280b3))) (q (q (w 0x29d403786950516 0x1fac466834d01e6 0x12dc25e84d302fe 0x2254431807f001a) (w 0x166000884d00b2 0x2c031c067067d 0x4400680590032 0x5dc0bf88cc80b3)) (q (w 0x1ea443187eb0106 0x3400582a30326 0x1be03787ea80cf 0x514037407f831e) (w 0xa2c03f8125008a 0x4400c8be5017a 0x252c46640458016 0xa2c03380f3008a)))) (q (q (q (w 0x4400c8be5017a 0x213443180c90016 0x16404882c7037e 0x1d3a022c8950002) (w 0x31433684b709a6 0x11602280c9001a 0x340058be317d5 0x4400c8be5008a)) (q (w 0x36da022c0c90016 0x2c008801917ca 0x3252033c0c9001a 0x39c037c0c50cda) (w 0x168444a82ab109a 0x34064801118ce 0xcfc022c067008a 0x385409f4067801a))) (q (q (w 0x19c000884d01e6 0x774073407f912a 0x1ea417b81950d8e 0x371456d80ab0fd6) (w 0x31433687cb01c6 0x39a045c84d052a 0x2a6401987a91266 0x22c06580d511de)) (q (w 0x34062866d0002 0x11402c806710c6 0x18a006c07f084a 0x4400c800b029e) (w 0x11412e8862808b 0x1f2a022c00d1146 0x11600c80450c86 0x6ac44a80e50411))))) (q (q (q (q (w 0x1ea4041811e80b3 0x6412c886300b2 0x114426800d1146 0x6432140458f96) (w 0x3812022c199008a 0x124402140598032 0x213400688a308ee 0x1ea2021c0450002)) (q (w 0x2134079805903f6 0xdf463040638002 0x3d409381290092 0x1640218063112a) (w 0x10e00c800b0326 0x4426802903f5 0x46a024c0430f52 0x10c000884d0052))) (q (q (w 0xfcc00688a3008a 0x6ac44a40438092 0x10e00c80490086 0x10c022ce4501d9) (w 0x172c0144049801a 0x12602480f3112a 0x1243d4808304c9 0x3402187eb1146)) (q (w 0xa40764027804e 0x26fa021c001109a 0x33c3314049819e 0x18e067866480b3) (w 0x1972033c0cf0cb1 0x33c5e0407f819e 0x2460678c3c8117 0x1a054c0cf17f5)))) (q (w 0x168c0b04007819e 0x56c0e980dd017b 0x36fc3c540bf8736 0x1bec05f88a3078a) (w 0x167c4608385018a 0x17f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,183),(1,119309226369078),(2,102266796482614),(3,143617366974359995321851920390),(6,131956093378672),(9,9335174029558664356021),(11,9298276030114096889970),(13,616563962963247941515067539570),(17,9335174024612338483314),(19,16107331696),(20,10200997911),(21,48384350765078),(23,981902925864427635),(24,180238),(25,385050),(26,12618090917005437362198),(27,8855279414832968810608),(29,136900942962833),(30,76473708756678421083684979),(31,1080983769819512859),(33,131951596797978),(34,1080983767806246934),(35,16980295867),(36,264949393471234821048244518918),(37,12215099446),(38,100066095161398),(41,14362787926),(44,1823976541990764550),(45,12766687287315840819219),(46,120410953375858),(47,990911227583766667),(48,747788327763868571996120236046),(49,1841990940500246534),(50,986406528108871734),(51,1751918947952836614),(52,121510666362994),(53,819754100241612915),(54,8154442783510117376146),(55,5838921775),(56,986388381603119127),(57,113652235457531251960594505),(58,1288131758479073302),(59,1693419988130267192),(60,359),(61,118211795902578),(62,120410819158130),(63,1769933346462318598),(64,134704335839346),(66,508963386433069073),(67,1711436585663037500),(69,1824007879146037254),(72,17531121683048928624328710),(73,4612231017210124361753),(75,856725237389530740534217719834),(76,120409543614609),(77,6107291677),(78,9335169528161147633816),(79,1237018),(80,9298276030116244635762),(81,9150287690829002579996),(84,255045873156951779398740230154),(85,30790016974870),(86,413),(87,66528238829624),(90,2028471242300489109506482273075206),(92,432),(93,100065759125527),(94,1892374),(95,72544072541023138137129072),(96,8338914727845095194738),(97,420),(98,428),(102,424),(104,6107512851),(105,10183021592041931055122),(107,58830046847058),(108,117659959230511),(109,1040450825363849240),(111,124259646742642),(112,8338914728946553077874),(115,1425454),(118,213014),(123,14429995165),(124,940939013525403965817992208413),(125,9150566894760553275417),(126,1288149352678916110),(128,1017931725836279922),(129,117659959230615),(130,119860928594035),(131,86321797415051),(133,9335034404775606501532),(134,138548129792015),(135,1135035763588563019),(136,14429650968),(138,8523377665534265466995),(139,12013887648),(140,8080637785666051260531),(141,977344347165614102),(142,8523391177982415003842),(144,47834259308566),(145,76473745555581632492617842),(149,4381532852081048213366829793575056),(152,120409610993819),(153,579412462383023506404341268595),(156,157233317101590),(157,136900540366993),(158,517970588104065111),(160,136903829151858),(163,12618608874393092939858),(166,1745010702),(169,1753174),(170,19193880587),(173,8855423546513719083120),(174,9335043393282626437235),(177,8670960626972464005234),(178,1017933926738862194),(179,842269348861263986),(180,16980336835),(183,470970902724739800220033610105854462410758),(185,71032509456158976296632434),(186,517972787932479526),(188,247614305093047990154204168202),(189,7158178969947227603058),(190,6899915549564329934963),(191,139102919475354),(193,139104932610193),(194,986407080079450226),(198,7969961829223347151000),(211,1099002568590942322),(212,199027308847139),(213,118210520391825),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,34458333921665899053891631),(218,14905419600110310195234),(219,100065222246415),(220,76473708756678420748140659),(221,986406527370879090),(225,102816082665587),(228,1103501769634365555),(233,986406526230118514),(234,76171182126839188633288751),(235,10847144907794660253702),(236,4966629390),(237,108203325485551235583762519),(239,139104932823154),(240,119859250954267),(241,9335174026812368273522),(242,109412398879118454434881627),(243,819750800968704134),(245,213009),(246,102264245534735),(248,12349464721),(249,463901001410535438),(252,385046),(254,846825948315481241548315213846),(255,842273197957398643),(256,119857236893710),(257,71032878391039899725217906),(258,139104395567219),(260,6107389974),(261,128102769434758),(262,100065222516762),(264,1067473522573025395),(267,463901001343385614),(269,990912328974811250),(270,69823546729544850863652978),(271,14905446625006609326090),(273,1053945129088679983),(278,1053937981860438154),(279,1053944579064422538),(285,119856431587350),(287,14429724696),(289,136905372278899),(290,76473192153257771737383027),(291,4612231017211802509372),(292,124258908258418),(293,1139547610090717298),(295,1139547610493419634),(296,1103481976277581939),(297,1135041810433212531),(302,50031738937369),(305,563013182521303127),(307,58830449360938),(308,59380809293866),(309,72544293987523164351414387),(312,63779392602162),(313,842273197487636595),(314,995413728706117746),(316,102815075876978),(318,544999332492271641),(319,4612203994514123972650),(321,102816485163122),(322,136351522750616),(323,1666451723256750181),(326,581890458266250536891381235826),(328,986407080079573106),(329,76171477238713925323776114),(332,8633895941007986835498),(333,10804977687),(334,157233853874183),(335,981886985562406939),(386,136349106503695),(401,8634112154473641828406),(408,15053083657681976754216),(419,16711590048),(421,508932599234871313),(425,14698430617),(448,1932092624492707862),(452,931005871798913197877985361976),(463,126457260597382),(487,129207314784410),(501,1288079524898250777),(505,14496800913),(523,12470404365078758055954),(544,1482905),(549,13355960682153648021546),(553,544997684231733304),(580,1121515618656944322),(618,1139532216458084546),(624,11879653422),(645,11476902041),(648,14765719709),(655,14429716633),(666,136900943093920),(669,13282160193960348811304),(683,2072733),(700,1288129559791099958),(715,931005871429744064899861381174),(731,16711868576),(734,157233853972505),(800,157233854144537),(803,130306826453197),(813,1053963273782313099),(820,3449143),(822,3514655),(823,3547451),(828,14497276099),(829,1925166),(846,3547423),(850,1769629),(856,1139539913106710722),(860,9150638968851158327395),(865,6369256027706776000641441565368346),(871,3547447),(880,1035908187906162790),(886,1080944184179867760),(891,11342651537),(893,3514703),(895,3187027),(897,7158178969948368552070),(899,1053922586415644778),(904,3514711),(911,3514715),(913,15705358563),(931,8855473083357954695207),(942,8486466127797655748697),(944,3449203),(959,1058466323049701515),(965,1892398),(966,11437499272096353927190),(1018,14497112150),(1020,819735405792378934),(1028,981864992377716826),(1047,1187889),(1131,107212048482320),(1139,1288149352678916118),(1141,1035947773545725979),(1146,3481959),(1167,1121523864993988761),(1173,3416379),(1176,1134987379708313724),(1180,1010267275345448851108805279782),(1181,139103053611202),(1183,3481903),(1187,13490135185),(1189,139101241286801),(1206,14430003350),(1210,13020405913),(1215,118211594469399),(1238,118761685803158),(1244,102816753819802),(1255,3481963),(1265,14698438810),(1280,119311441690818),(1286,121510733349058),(1310,118211594494102),(1316,1802385),(1317,563016481593032760),(1324,1053963273782313164),(1331,2028466291749516060052333485178886),(1349,563016481593065532),(1355,792726453888360590),(1356,19193348113),(1369,118761685926023),(1371,157236001693722),(1374,15906570445),(1389,19193315345),(1399,1769617),(1416,1558314197728321565),(1417,13208413748962376736809),(1427,157236001693710),(1430,131957100691503),(1432,136903896260813),(1439,1974318),(1449,102816082509963),(1466,16174547089),(1480,102816418201768),(1495,563008783400542222),(1497,118210788794518),(1499,100065222729782),(1507,819754099772031030),(1514,12550750355),(1515,131953610326070),(1522,873796744135131270),(1525,1035946125889290374),(1567,98967926202503),(1581,968389380350853254),(1582,157236001693713),(1587,1053962723422060682),(1597,1139544862251368620),(1599,1080994218401956011),(1608,7969961829223346929810),(1620,1558304301117038618),(1624,9150422813659485626426),(1641,837769596718465051),(1645,995415928736506050),(1646,13208386729564038815782),(1649,136902218088605),(1654,136349106503793),(1661,1630361895557619754),(1663,819740354534367366),(1669,16980476123),(1692,9150404784419448447030),(1694,16711540905),(1698,6715403041492127555638),(1710,103367622207080622914215958),(1721,11812544665),(1722,11437499272096421175318),(1727,98967590625448),(1733,16980582641),(1739,8633913996085943459883),(1741,117659959230487),(1767,19193520150),(1772,11745362065),(1773,1433745),(1794,106663165239441),(1798,16174669984),(1802,1794205),(1813,166038134448170),(1836,981902378725490711),(1840,119857237680263),(1843,166029410197518),(1858,108203104088588605979025455),(1860,157234122432526),(1869,1139544862251368629),(1878,837755302261776400),(1882,981887535050621074),(1887,1117012566838542363),(1951,1053939631262097546),(1954,103371644061172647422779414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576540 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x112065c0270dd9 0x3740658011020e 0x56c0dd8340808b 0x74a022c0cb008a) (w 0x8fc28f40cf82b6 0x1d1c17140d58212 0xcfc0bd828b01ce 0x21fc06a87cb01c6)) (q (w 0x405c86cf109a 0xfac06a87ca81eb 0x19b407a80370fd6 0x33c451884d018a) (w 0x1b201bc001008a 0x11cc23a805f00f6 0x32c01b8011017e 0x75202fc045019e))) (q (q (w 0x5ec07380690c96 0x20402f859f10fe 0x33c01b80bf08ea 0x10a01bc33f008a) (w 0xde01b812f01aa 0xe6c101872301c1 0x17443f8a3d08ea 0x57c04f8037030a)) (q (w 0x4bc01b800b0012 0x10c43f80f68087 0x1fac0cc82788087 0x1f2c062866d07d6) (w 0x442688a301aa 0x336c25b40458086 0x10c022805d030a 0x12da01bc87f006e)))) (q (q (q (w 0x404060404380ba 0x156c11c8090808b 0x337202fc3c519f6 0x4bc019406d80f2) (w 0x3142df838080f3 0xc04074827d0156 0x27e10488a680f7 0x2fe2d1859f045d)) (q (w 0x8b2060c03301cd 0x32e0e0859f0b46 0x6f40f385510a51 0x167c2d1859b045a) (w 0x6b41b683770362 0x12f425540cf8002 0x1c7c1e2812f0c9a 0x1c1c63f80c5067e))) (q (q (w 0x166c125806b0b3e 0xdc40d88809019e 0x2fc00081ad06f2 0x32e0d681690196) (w 0x19e4067c49101fd 0x2ec0ce80a481ab 0x100404a81390f3e 0x4cc062812f0cda)) (q (w 0x2022052c0e70ff2 0x92419c8c6704d2 0x1bb41208577014a 0x166c383822d1e7e) (w 0x32c498859f0b46 0x6c410780bf0002 0x85a052c1ad06e2 0x294370820f011e))))) (q (q (q (q (w 0x442040a581ce 0x2960d680a5017f 0x762065c13113c5 0x24c43440e1871a) (w 0xc04229409390ce 0x1fc405187ea81d3 0x11cc016820a8147 0x6bc00b402d825a)) (q (w 0xdfc10e40f58362 0x99a00dc4890036 0x39a02bc05500ae 0x150426a40f78442) (w 0x27a07fc1df049e 0x1e7204fc47f01ca 0x3cc3c640e595b6 0x212462e87a4820f))) (q (q (w 0x44e02587d88213 0x1c204bcab7012d 0x524533407181e6 0x1d40d58152823f) (w 0x252c3dd80291aba 0xcc33d407590ae 0x133c66d821c824b 0xa46ba4127899a)) (q (w 0x4b624881528253 0x80a098c4d102c5 0x5ba099c05d147a 0xe3402d803501e2) (w 0x1c7c388866d027a 0xd445340f1818a 0x23414e4139917a 0xff41fc8a66827b)))) (q (q (q (w 0x3fe09180fe827f 0x36c094825d01f5 0x3ee06186690922 0x13bc288829b11cd) (w 0x4543fa893b0247 0x1d43ce411588ae 0xa4433885b15b6 0x19b408a849101f6)) (q (w 0x13ca03ac0c50e22 0x1a9447341158536 0x24c06d4129822a 0x4a423b849101f6) (w 0x1d603a80c50cda 0x8ec6ba82f703e1 0xfca049c0c30cd2 0x24c42d879d0236))) (q (q (w 0x373c47380e715b6 0x19b403a815301e6 0x2bbc0db4075818a 0x13400180fd01f7) (w 0x4062866d00ea 0x36c320878a80eb 0x31433681230922 0x1e7206dc07500d2)) (q (w 0x2f207ecdd90476 0x36c08dc15301e6 0x212c0d9878a81b7 0x36c0a2c845107a) (w 0x143c00080750b3e 0x2ecc08e84ee80eb 0x1fd406e829b0052 0x1d406dc0bd08ae)))))) (q (q (q (q (q (w 0x124401480bc823b 0x7e40eb40bd823a 0x840f7807f0d52 0x13c0a181070346) (w 0x30c01880ed0cd2 0x8607982950156 0x2643dd8cb100f5 0x3cc01880830f3a)) (q (w 0x54c010886710ae 0x8603a850f017a 0x19b4027c0fb1d11 0xc41e80c50fb2) (w 0x4010807b809a 0x49c03c84b68043 0x168c07380cb00ba 0x54a010c0750042))) (q (q (w 0x168c073802100de 0x1f6409a80328043 0x39c010883d0096 0x4a2010c0010b46) (w 0x215c6714075891e 0x373c0cc80e70126 0x1d40a980f311ce 0x1fe01080c50cda)) (q (w 0x6dc07c818310a5 0x8043b9871f0cde 0x210405680c50172 0x402687d9108a) (w 0x84000807f107a 0x39c56d80fc80ff 0x3cc4738dcf0332 0x314336807502a6)))) (q (q (q (w 0x1fc2cf81450042 0x6a03ac50f0002 0x1b0a00dc05d1662 0x1a5449581350b3e) (w 0x20f43ec808f1d12 0x365c6cd834a80ff 0x78c250879b109a 0x214c01181831b16)) (q (w 0x54c037800500fe 0x168c06580e70036 0x1603a80210002 0x1d4010848f01b5) (w 0x4002807b0236 0x4542488028800b 0x292424e8a0c8037 0xb448f402195de))) (q (q (w 0x8e190803b092e 0x1541198059043d 0x3bc0c0821703e6 0x39c019802d81d6) (w 0xee28f81528067 0x15607980290536 0x1fec2a985a10065 0x441e800510be)) (q (w 0x39c6ed879c8067 0x19b401981f915b6 0x27c0744033818a 0xfc4758ebf0f86) (w 0x1f6201fc0ed0412 0x154001804d009e 0x31433680330002 0x1c409981528067))))) (q (q (q (q (w 0x48a026c0dd0196 0x54c33680690922 0x13e0798029018a 0x134027829f0249) (w 0xce00280010066 0xce01981f90cf5 0xc40418ddb1d59 0x1401985a501da)) (q (w 0xbdc2cb404d9c2a 0x2bbc01081f108ee 0x21343ec8e89036e 0x38540268055107a) (w 0x2b43b480c50cda 0x1401985a50002 0xa466981888043 0x383407381f9011e))) (q (q (w 0x314336802106a6 0x3ab2010ce150002 0x31433680ed15b6 0xa6c2bc883c809b) (w 0x19b401081a1009a 0x8670a8001018a 0x218c3dd80e910cd 0x4b201fc03f10be)) (q (w 0xfa026c02901e6 0xfcc0a98d9b08ee 0x840d58e0519c6 0x14000804b0332) (w 0xa4079803a800b 0x664000804b0077 0xfc11d80e4807f 0x3143368021000a)))) (q (q (q (w 0x78401d80ec800b 0x292201dc021000a 0x31438f8ca9097a 0x401d884b108a) (w 0x8400281e10066 0xcc01d8bd68067 0xa6c07640338002 0x401981a117ae)) (q (w 0x16010800503c2 0x7b2019c19916e9 0xa401980310476 0x84000804b12ea) (w 0x16740604033800a 0x8401981e1000a 0x1f7c26984b4800b 0x4bc0a5813510e2))) (q (q (w 0x54a010c36f06e2 0x2adc06e804d135a 0x84062866d01da 0x4002884110ae) (w 0x8613b80e6800b 0x8b2019c22901cd 0x89c073403b849a 0x13613080e6807f)) (q (w 0x39a027c24d0129 0x96c073405584be 0x1c65a980e680df 0x39a03acc3f01cd) (w 0x34f4073407b98b6 0x20e6a280e680ff 0x39a049c16701cd 0xa3407340959bb2))))))) (q (q (q (q (q (q (w 0x2f60e180e6813f 0x39a060c70301cd 0x93405240cb82f6 0x8e01180e6814b) (w 0x48206dc53501cd 0x1d747a240e5870a 0x39e0fe838d0272 0x366a074cadb0f4d)) (q (w 0xd43e340f98132 0xc9c00240358f86 0x3f61288c7a81f7 0x14009807f1721) (w 0x41e00282730027 0x1208ac3410009 0x894002411b854e 0x48e1158004823b))) (q (q (w 0x12019c0330009 0x55c002412582b2 0x4a619e8004824f 0x12096c33f0009) (w 0xfc00240f781ee 0x4ce4dc8004807f 0x1209acbd50009 0x3ec048407180e2)) (q (w 0x50e0be80048123 0x120a2c77f0009 0x24c002414b9d6a 0x53e0ff80048127) (w 0x120a8c26b0009 0xa0c00241018202 0x27e04f800482a7 0x12003c0fb000d)))) (q (q (q (w 0x2f40024047808e 0x42e0858004817b 0x120abc2230009 0x32c00240c18182) (w 0x1601b80048197 0xb201bc0fb00bd 0xc8c2e4402d81f6 0x17e07580b10166)) (q (w 0x1140b2829301e9 0x37c32d404580ba 0x69c02e80450c0e 0x34e42e1404582ca) (w 0x22f2058c32310a6 0x46c0dc40b38d72 0x212413f885281bf 0x2124225884481d7))) (q (q (w 0x22e422588a281eb 0x4d407e812881f7 0x13e406880368237 0x273c45f88c7021e) (w 0x2e434e8155019a 0x3042128c66806f 0x2e603881150066 0x13441228abd0c99)) (q (w 0xc140ed87a681a3 0x2bbc59381090802 0x33447a80c50cda 0x3440588b3f001a) (w 0x1c443b0814708ee 0x31406184070842 0x1c401980c118ce 0x3608a80b900a6))))) (q (q (q (q (w 0x1bc038c14306b9 0x36006800b022a 0x1f6266807d096d 0x2843918145013d) (w 0x10c0bf8cdb1566 0x32a021c07d00ba 0x39401c407d801a 0xd740818d9b040e)) (q (w 0x15404980531ae6 0x101c021804d00de 0x19ec03e800918ce 0x4b2004c115001a) (w 0x19ec0608b3f01be 0x3f4096400d81ee 0x19ec006800b167e 0x9fc450400d81ee))) (q (q (w 0x1d201cc89f1152 0x2f945f540438882 0x30401f812d0192 0xdc0f287a4807f) (w 0x6c09e80e915b6 0x3344e780c50cda 0x4e46ae8034809b 0x2c405180f30a16)) (q (w 0x14c04b840f026e 0x1c7c388866d007e 0xe40618761018a 0x83c00680c1004e) (w 0x9e59f80090cf6 0x1c201ac0391145 0x13407d40398016 0x10c5eb802901d2)))) (q (q (q (w 0x31433680390042 0x83c01a80cd139e 0x3c445b40218cf6 0x14c1438263118a) (w 0x30c3b080370042 0x83c01a81a9003a 0x2cfc33d80cd139e 0x454004800d004e)) (q (w 0x9a405788a6801b 0xe24559857508ee 0xbdc2ef80810c9a 0xd7404e80690196) (w 0x1da41078047025a 0x13846b98033015a 0x7607b81531afe 0xa62010c29b0155))) (q (q (w 0x2114429884d0106 0x45c1ae82f70042 0x138400e80170516 0x3400481531afe) (w 0xcc39180f7041e 0x396409b81128013 0x14c0188189164e 0x22006c0c50cda)) (q (w 0x2c444294009967e 0x2114025884b0fb2 0x260048114802f 0x7642580eb1099) (w 0x170c088827d0165 0x101c23b80030922 0x5441088647157a 0x134463d864d0bbe)))))) (q (q (q (q (q (w 0x1e92010c0c30ec2 0x4343d487a704fe 0x2a640148099004f 0x314336818901da) (w 0x2cfc010c021003a 0x2407b820f025e 0x31c0e440358066 0xe607a884a806f)) (q (w 0xb4401b81bf0255 0x31ec01e81b91296 0xe7c23940378922 0x12440d589471cc2) (w 0x62401b8a99004e 0x1c7c336809700a6 0xe401480dd018a 0x3344e7812f01da))) (q (q (w 0xcc07b8035167e 0x4a2019c009041e 0xcc09284d102ba 0x91c42640358012) (w 0xde428884b10a6 0x5c40b585bd01a5 0x1a1411a8237006e 0x69402880670122)) (q (w 0x53c0e082bb0042 0x624076805f003e 0x19b4056868d025e 0x19ec0618761018a) (w 0x49c01a80a30066 0x46a00fcb3f0012 0x8633d8033017a 0x124409a810508dd)))) (q (q (q (w 0x3b402980dd0052 0x240978097002e 0x31438f866d0066 0x2cfc010801f0cf6) (w 0x860d08094803f 0x193410d83ed14b1 0xce02e804509a2 0x3b201ac64714b1)) (q (w 0x4bc01bc20d01f2 0xdc029403980a6 0x1c8c0198038806f 0xce004801f0cf6) (w 0x2adc6cd894b002d 0x1c7c336820d01da 0x1ea01cc053018a 0x52c3258e610102))) (q (q (w 0x37408080690aae 0x5a01ec12f01da 0x1c7c076803d0036 0xcc004812f018a) (w 0xe400f867b0e46 0x24097867b0066 0x4e6c580128013 0x3dc1a380db1afd)) (q (w 0xc456d8026803f 0x7400f81a10536 0x3143368013167e 0x19ec004820f01ee) (w 0x35fa00ec1150027 0x4540a980f700fe 0xda00ec009003a 0x74004812f0b6e))))) (q (q (q (q (w 0x62401481b6803f 0x67c062866d01da 0x74097801f0342 0xa414d8022803f) (w 0x5c076803901ba 0x4bc08380c50e3e 0x74009801f0cf6 0xe2009cb3f0012)) (q (w 0x7c00e812f0282 0x400480130cf6 0x23c03040098f16 0x2a5a009c0cd127e) (w 0x280408c40178342 0x39a00ecaef079e 0x3140298d9b0e22 0x684053801d005e))) (q (q (w 0x15c409180a50082 0x83c00986f70502 0x7608e8d7f0012 0x74005804f002d) (w 0x4746bf80130502 0x2cb410780090246 0x68409d400b8012 0x2408e8d7f0026)) (q (w 0x24596800b041e 0xb40c4400b829e 0x4401d40138062 0x4b4102806b0b32) (w 0x460058009022a 0x4a00bc5990015 0x24fc062866d1cce 0xbec16e4013819a)))) (q (q (q (w 0x14240da401d851e 0x13e474280591626 0x17c07782190426 0xc473382170026) (w 0x1d8406688f5127e 0x30c33481cf003a 0x24e200fc009011e 0x3bc0fa821900c6)) (q (w 0xc40f9821700be 0x73c28c80c30ec2 0x23c011c0cd11ea 0x7c40d80b3118a) (w 0x105a00fc0090b4e 0x1ce439f86ff0116 0x9c421b83af0a76 0xb6416d8a4b00ee))) (q (q (w 0x17840568769038e 0x7d403b402781de 0x95412b804905fe 0x17c0778027003a) (w 0x19b40188b270312 0x24fc0568769018a 0x30c3b08669019a 0x178445b88ab1016)) (q (w 0x7c45e88bf011e 0x2d200ec5a70012 0xafc545808707d2 0x5d2003c0b7000e) (w 0x15c00381d1004a 0x31433680310312 0x30c3b085c50ee6 0x1da406688f500e6)))))))) (q (q (q (q (q (w 0x34e4425808f015a 0x2c4429832310a2 0x743fb88471092 0x2400b80c30ec2) (w 0x8a003c0110016 0x24fc733801309f2 0x18242d3808f019a 0xc8431540138012)) (q (w 0x1f1c24b846f04a6 0x2c9c06e80e300a6 0x4c062866d0062 0x4400b8009011e) (w 0x4b2009c00b000e 0x2a42f485c50516 0x30c3b088470462 0x7d40318330802f))) (q (q (w 0x1b412a80250752 0x90c5e3401d82ea 0x17c02b801d002e 0x18242d380310312) (w 0x31433688530fee 0x30c3b080cd127e 0x23c42583231092 0x4400380130b32)) (q (w 0xd72003c00b0012 0x454099820f1c56 0x24066893f000e 0x55c1658e9a800f) (w 0x1e4003400b8382 0x6c02940078012 0xc4062866d164e 0x2eda008c009011e)))) (q (q (q (w 0x166c426800315de 0xe0008011000e 0x366c003c1f90011 0x1f6404d88448023) (w 0xc07f40138096 0x6e05d81f8802f 0x11c09880690d61 0x5c034401d8006)) (q (w 0xd200bc00303be 0x11c685805d09a2 0x42c040818c803f 0x2f5a011c0470002) (w 0x8c23b8ced04fa 0x27414285df0342 0x166c00b800b000a 0x11c2ab81110012))) (q (q (w 0x16001801f0002 0x2cb4011858d1401 0x1a432680050c96 0x11c00e8557003e) (w 0x402002c0030012 0x324467f82750ada 0x4148818502e6 0x1a005c00300ba)) (q (w 0x1234005400781c6 0x4a005c0030406 0x24088800b000e 0x4008859f0002) (w 0x24000801a800f 0x211403280d88017 0x212c02587d9175e 0x4005808f10a6))))) (q (q (q (q (w 0xc0048007000a 0x32002c3530007 0x147c0048005011e 0x60018001033e) (w 0xdc40004003801e 0x1e1b68000800b 0x2004c0150001 0xdbc000400b8032)) (q (w 0x463ff8000801f 0x12ea009c8730001 0x56007800500f2 0x35423a40178f16) (w 0x1400080030016 0x2fc16a800d000e 0x360008017011e 0x47c06b843d0055))) (q (q (w 0xff41fc838f02f2 0xf140a683f70292 0x19b402d86fb01e6 0x44062871f0e22) (w 0x343c540178026 0x7cc41788d6801b 0x2fc0018001010a 0x3443b86ed011e)) (q (w 0x2c00180090002 0x7ac01088d68033 0xc00084bb025e 0x26b2007c00f000a) (w 0xc406e80bb0922 0x416a801710da 0x25b406787f4802f 0x4001800b10da)))) (q (q (w 0xe3409f81208037 0x224046801b01e6 0x19ec43d82d5002e 0x44009800f10e2) (w 0x1bb400c80bf0002 0x2c000800d10ee 0x7e2001c0030012 0x1c002886d12fe)) (q (w 0x2cfc00140058002 0x3840068876800f 0x1400a8871078a 0xc2cc887b011e) (w 0x70002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h40 h55 h59 h61 h79 h94 h95 h96 h103 h111 h112 h114 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576540 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3992,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1007 82),(R u40 (R u39 Z2021 39) 40),(R Z3013 u114 114)⟩,⟨⟨(R u15 Z308 15),Z4097,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u96 Z1225 96),Z2239,Z3403⟩,⟨(R Z560 u79 79),Z1404,Z2525,Z3703⟩,⟨(R u15 Z735 15),(R u98 Z1739 98),Z2768,Z3881⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4016,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1051,Z2097,Z3112⟩,⟨⟨(R Z401 u104 104),Z4128,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1262,(R u112 Z2268 112),Z3489⟩,⟨Z597,(R u96 Z1439 96),(R u119 Z2626 119),Z3741⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z1798 u103 103),(R u127 (R u119 Z2847 119) 127),Z3907⟩⟩,⟨⟨⟨Z173,Z4037,Z173,Z173⟩,(R u82 Z1108 82),(R u34 Z2135 34),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1296 18),Z2336,Z3559⟩,⟨Z628,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2681,Z3800⟩,⟨(R u82 Z910 82),(R u39 Z1854 39),Z2932,Z3929⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4060,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u119 Z1171 119),(R (R Z2193 u47 47) u59 59),Z3323⟩,⟨(R u15 Z517 15),(R (R Z1366 u31 31) u59 59),(R u112 Z2368 112),Z3613⟩,⟨(R Z667 u79 79),(R (R u96 (R (R Z1656 u94 94) u95 95) 96) u128 128),(R (R Z2726 u55 55) u61 61),Z3837⟩,⟨Z960,(R u34 Z1911 34),Z2966,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3998,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1011 82),Z2065,Z3071⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4101,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1231,Z2252,Z3433⟩,⟨Z565,(R Z1420 u32 32),(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1752 39),Z2787,Z3885⟩⟩,⟨⟨⟨Z113,Z4021,Z113,Z113⟩,Z1064,Z2109,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,Z1268,(R (R Z2299 u47 47) u61 61),Z3500⟩,⟨Z614,Z1452,(R Z2644 u123 123),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u40 Z2871 40),Z3914⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1121 82),(R u98 Z2151 98),(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4162,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2348,Z3575⟩,⟨(R u15 Z633 15),Z1508,Z2693,Z3809⟩,⟨Z924,(R u39 Z1868 39),(R (R Z2938 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨Z244,Z4064,Z244,Z244⟩,Z1188,Z2211,Z3333⟩,⟨Z522,Z1381,Z2380,Z3635⟩,⟨Z690,(R u34 (R u1 Z1668 1) 34),Z2733,Z3858⟩,⟨Z966,(R u34 Z1922 34),Z2972,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,Z2077,Z3089⟩,⟨⟨Z332,Z4118,Z332,Z332⟩,Z1242,(R u112 Z2256 112),Z3458⟩,⟨Z574,(R u96 Z1426 96),Z2597,Z3722⟩,⟨(R u96 Z815 96),(R u39 Z1765 39),Z2795,Z3892⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4028,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z2115,Z3177⟩,⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1280,Z2311,Z3521⟩,⟨(R u15 Z619 15),(R (R Z1469 u31 31) u61 61),Z2654,Z3787⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R Z2881 u55 55),Z3918⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),(R u63 Z3265 63)⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,(R u82 Z1334 82),(R u112 Z2358 112),Z3582⟩,⟨Z651,Z1520,(R Z2699 u114 114),Z3823⟩,⟨Z936,Z1887,Z2958,Z3939⟩⟩,⟨⟨⟨Z288,Z4084,Z288,Z288⟩,(R u96 Z1210 96),(R Z2220 u123 123),Z3341⟩,⟨(R u15 Z530 15),(R Z1391 u123 123),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3644⟩,⟨(R Z695 u16 16),(R u98 (R u65 Z1694 65) 98),(R u119 Z2742 119),Z3868⟩,⟨(R u18 Z974 18),(R u40 (R u39 Z1959 39) 40),Z2992,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z2088,(R Z3094 u59 59)⟩,⟨⟨(R u40 Z363 40),Z4122,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1254,(R u112 Z2261 112),Z3464⟩,⟨(R Z587 u16 16),(R u96 Z1433 96),(R (R Z2616 u55 55) u59 59),Z3735⟩,⟨(R u112 (R u96 Z819 96) 112),Z1781,(R u127 (R u119 Z2834 119) 127),Z3900⟩⟩,⟨⟨⟨Z139,Z4032,Z139,Z139⟩,(R u18 Z1083 18),(R u34 Z2122 34),Z3193⟩,⟨⟨Z429,Z4154,Z429,Z429⟩,Z1286,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨Z624,Z1490,Z2665,Z3793⟩,⟨(R u82 Z902 82),(R u98 Z1840 98),(R (R Z2911 u104 104) u128 128),Z3923⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4054,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1156,Z2172,Z3317⟩,⟨(R Z509 u66 66),Z1349,Z2363,Z3595⟩,⟨Z663,(R u96 Z1649 96),Z2719,Z3829⟩,⟨Z941,(R Z1901 u103 103),(R Z2962 u123 123),Z3944⟩⟩,⟨⟨⟨Z300,Z4093,Z300,Z300⟩,(R u96 Z1217 96),Z2226,Z3366⟩,⟨Z548,Z1397,Z2499,Z3684⟩,⟨(R Z720 u94 94),(R u98 Z1731 98),Z2757,Z3876⟩,⟨Z995,(R u40 (R u39 Z2014 39) 40),Z2998,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3995,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1008 82),(R u40 Z2027 40),(R Z3015 u114 114)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4098,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,(R u96 Z1226 96),Z2243,Z3405⟩,⟨(R Z561 u79 79),Z1410,(R Z2537 u114 114),Z3704⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2779,Z3882⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4017,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1057,Z2102,Z3113⟩,⟨⟨(R Z402 u104 104),Z4129,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1264,Z2273,Z3493⟩,⟨Z604,Z1440,(R u119 Z2627 119),Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u127 (R u119 Z2850 119) 127),Z3908⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u82 Z1109 82),Z2140,(R Z3202 u61 61)⟩,⟨⟨(R u65 Z447 65),Z4159,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1297 18),Z2337,Z3560⟩,⟨(R u15 Z630 15),(R (R Z1499 u95 95) u125 125),Z2682,Z3801⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1862,(R (R Z2933 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1176 u95 95),(R (R Z2195 u47 47) u59 59),Z3325⟩,⟨(R u15 Z518 15),(R (R Z1367 u31 31) u59 59),(R u112 Z2369 112),Z3620⟩,⟨(R Z668 u79 79),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R u119 Z2727 119),Z3840⟩,⟨Z961,(R u34 Z1912 34),Z2968,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1012 82),Z2067,Z3082⟩,⟨⟨(R u15 Z317 15),Z4102,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1235,Z2253,Z3434⟩,⟨Z568,(R u96 Z1421 96),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1754,Z2788,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4023,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1069,Z2111,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4141,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1273,(R (R Z2300 u47 47) u61 61),Z3506⟩,⟨Z615,Z1453,Z2647,Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1810 34) 40),Z2872,Z3915⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4045,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1126 u94 94),(R u98 Z2152 98),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R u82 Z1323 82),Z2349,Z3577⟩,⟨(R u15 Z634 15),Z1509,(R Z2695 u114 114),Z3813⟩,⟨Z926,Z1872,Z2946,Z3936⟩⟩,⟨⟨⟨Z249,Z4081,Z249,Z249⟩,Z1189,(R (R Z2217 u111 111) u123 123),Z3335⟩,⟨(R u15 Z524 15),(R Z1388 u95 95),(R u112 Z2474 112),Z3637⟩,⟨(R Z692 u16 16),(R u34 (R u1 Z1669 1) 34),Z2736,Z3860⟩,⟨Z970,(R u98 Z1936 98),Z2977,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4009,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1027,Z2080,Z3090⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4119,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1247,Z2257,Z3460⟩,⟨Z580,(R u96 Z1427 96),Z2598,Z3724⟩,⟨(R u112 Z816 112),Z1766,Z2799,Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4029,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1077 18),Z2116,Z3188⟩,⟨⟨(R u1 Z421 1),Z4149,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1282,(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨(R u15 Z620 15),(R (R Z1470 u31 31) u61 61),Z2655,Z3789⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),(R u119 Z2886 119),Z3920⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3266 63)⟩,⟨⟨(R Z483 u2 2),Z4167,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1337 u94 94),(R u112 Z2359 112),Z3591⟩,⟨Z652,(R Z1521 u32 32),Z2700,Z3826⟩,⟨Z937,Z1898,(R (R Z2959 u123 123) u125 125),Z3941⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4089,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1211,(R (R Z2221 u111 111) u123 123),Z3343⟩,⟨(R u15 Z531 15),(R (R Z1392 u95 95) u123 123),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3665⟩,⟨(R Z697 u16 16),(R u98 (R u65 Z1695 65) 98),(R Z2751 u125 125),Z3873⟩,⟨(R u18 Z981 18),(R u40 (R u39 Z1962 39) 40),Z2994,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4013,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1043,Z2089,(R Z3095 u59 59)⟩,⟨⟨(R u40 Z366 40),Z4123,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1256,(R u112 Z2262 112),Z3465⟩,⟨(R Z588 u16 16),Z1436,(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨(R u96 Z820 96),Z1792,(R u127 (R u119 Z2837 119) 127),Z3901⟩⟩,⟨⟨⟨Z146,Z4033,Z146,Z146⟩,(R u18 Z1087 18),(R u34 Z2125 34),(R Z3198 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4155,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨Z625,(R (R Z1494 u94 94) u95 95),Z2670,Z3794⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),Z2912,Z3924⟩⟩,⟨⟨⟨Z218,Z4055,Z218,Z218⟩,(R u119 Z1159 119),Z2174,Z3318⟩,⟨(R Z510 u66 66),Z1355,Z2364,Z3596⟩,⟨Z664,(R u96 (R (R Z1653 u94 94) u95 95) 96),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨Z948,Z1905,(R Z2963 u125 125),Z3945⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4094,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u96 Z1222 96),Z2227,Z3392⟩,⟨Z554,Z1398,Z2511,Z3686⟩,⟨(R Z721 u94 94),(R u98 Z1732 98),Z2761,Z3877⟩,⟨(R u82 Z997 82),(R u40 (R u39 Z2015 39) 40),Z3003,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3996,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1009 82),(R u40 Z2030 40),(R Z3016 u114 114)⟩,⟨⟨(R u39 Z310 39),Z4099,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1227,(R Z2244 u48 48),Z3412⟩,⟨(R Z563 u79 79),Z1414,(R Z2538 u114 114),Z3706⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1746,Z2781,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,Z2103,Z3117⟩,⟨⟨(R Z403 u104 104),Z4130,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1265,Z2276,Z3495⟩,⟨Z612,Z1444,(R u119 Z2632 119),Z3763⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 (R u34 Z1800 34) 40),(R u119 (R Z2855 u103 103) 119),Z3912⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u82 Z1114 82),(R u98 Z2145 98),Z3220⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1299 18),Z2338,Z3572⟩,⟨(R u15 Z631 15),Z1506,Z2690,Z3803⟩,⟨Z917,(R u39 Z1866 39),(R (R Z2934 u59 59) u61 61),Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4062,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3327⟩,⟨(R u15 Z519 15),Z1369,(R u112 Z2370 112),Z3632⟩,⟨Z671,(R u34 (R u1 Z1663 1) 34),(R u119 Z2729 119),Z3849⟩,⟨Z963,(R u40 (R u34 Z1916 34) 40),Z2969,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1021,Z2070,Z3085⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4114,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1236,(R u112 Z2254 112),Z3451⟩,⟨Z569,Z1424,(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u39 Z1763 39),Z2793,Z3890⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1072,Z2112,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z415 1),Z4143,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1274,(R (R Z2302 u47 47) u61 61),Z3515⟩,⟨Z616,Z1455,Z2652,Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1811 34) 40),Z2874,Z3916⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z1129,(R u98 Z2154 98),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,(R u82 Z1328 82),(R u112 Z2356 112),Z3578⟩,⟨Z638,Z1510,(R Z2696 u114 114),Z3816⟩,⟨Z934,Z1877,Z2947,Z3937⟩⟩,⟨⟨⟨Z261,Z4082,Z261,Z261⟩,Z1192,(R Z2218 u111 111),Z3337⟩,⟨(R u15 Z525 15),(R (R Z1389 u95 95) u123 123),(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3639⟩,⟨(R Z693 u16 16),(R u98 (R u65 Z1689 65) 98),(R u119 Z2738 119),Z3861⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z2978,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4010,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1037,Z2083,(R Z3092 u59 59)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4120,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1248,Z2258,Z3462⟩,⟨Z581,Z1429,Z2610,Z3729⟩,⟨(R u96 Z817 96),Z1770,(R Z2802 u114 114),Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4030,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1081 18),Z2117,Z3190⟩,⟨⟨(R u1 Z424 1),Z4151,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1283,(R Z2324 u111 111),Z3538⟩,⟨(R u15 Z621 15),(R (R Z1471 u31 31) u61 61),Z2656,Z3791⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R u119 Z2889 119),Z3921⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨Z486,Z1341,Z2361,Z3593⟩,⟨Z653,(R Z1522 u32 32),Z2707,Z3827⟩,⟨Z938,(R Z1899 u103 103),(R (R Z2960 u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1213 96),(R (R Z2222 u111 111) u123 123),Z3349⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3668⟩,⟨Z701,(R u34 (R Z1729 u2 2) 34),Z2753,Z3874⟩,⟨(R u18 Z983 18),(R u39 Z1971 39),Z2995,Z3982⟩⟩⟩,⟨⟨⟨⟨Z88,Z4014,Z88,Z88⟩,Z1044,Z2093,(R Z3096 u59 59)⟩,⟨⟨(R u40 Z372 40),Z4125,(R u40 Z372 40),(R u40 Z372 40)⟩,Z1259,(R u112 Z2266 112),Z3467⟩,⟨(R Z590 u16 16),(R u96 Z1437 96),(R (R Z2620 u55 55) u59 59),Z3738⟩,⟨(R u112 Z821 112),(R Z1793 u103 103),(R u127 (R u119 Z2841 119) 127),Z3902⟩⟩,⟨⟨⟨Z158,Z4034,Z158,Z158⟩,(R u18 Z1094 18),(R u34 Z2128 34),(R Z3199 u61 61)⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1290 18),Z2329,Z3543⟩,⟨Z626,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2673,Z3795⟩,⟨(R u82 Z906 82),(R Z1850 u104 104),Z2920,Z3926⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4057,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u119 Z1162 119),Z2179,Z3319⟩,⟨Z512,(R (R Z1363 u31 31) u59 59),Z2365,Z3602⟩,⟨(R Z665 u79 79),(R (R u96 (R (R Z1654 u94 94) u95 95) 96) u128 128),(R (R Z2722 u55 55) u61 61),Z3832⟩,⟨Z951,(R u40 (R u34 Z1906 34) 40),(R (R Z2964 u123 123) u125 125),Z3947⟩⟩,⟨⟨⟨Z306,Z4095,Z306,Z306⟩,(R u96 Z1223 96),Z2231,Z3395⟩,⟨Z558,Z1402,Z2512,Z3688⟩,⟨(R Z722 u94 94),(R u98 Z1735 98),Z2762,Z3879⟩,⟨(R u82 Z998 82),(R u40 (R u39 Z2017 39) 40),Z3004,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3997,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1010 82),Z2064,(R Z3017 u114 114)⟩,⟨⟨(R u15 Z314 15),Z4100,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u96 Z1228 96),(R u112 Z2250 112),Z3432⟩,⟨(R Z564 u79 79),(R Z1415 u32 32),(R u34 (R u18 Z2551 18) 34),Z3715⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1751 39),Z2782,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z404 u104 104),Z4131,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1267,(R (R Z2297 u47 47) u61 61),Z3496⟩,⟨Z613,Z1447,(R u119 Z2633 119),Z3765⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),Z2859,Z3913⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4042,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1115 82),(R u98 Z2148 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4161,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1316 82),Z2339,Z3574⟩,⟨(R u15 Z632 15),Z1507,Z2691,Z3806⟩,⟨Z922,(R u39 Z1867 39),(R (R Z2935 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4063,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1185,Z2200,Z3328⟩,⟨Z521,Z1370,(R u112 Z2371 112),Z3633⟩,⟨Z681,(R u34 (R u1 Z1666 1) 34),(R u119 Z2730 119),Z3854⟩,⟨Z964,(R u40 (R u34 Z1917 34) 40),Z2971,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1023,Z2076,Z3088⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4116,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1239,(R u112 Z2255 112),Z3452⟩,⟨Z573,(R u96 Z1425 96),Z2594,Z3721⟩,⟨Z814,(R u39 Z1764 39),Z2794,Z3891⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4026,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1075,Z2114,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z417 1),Z4145,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1277,Z2309,Z3517⟩,⟨Z618,Z1464,Z2653,Z3786⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),(R u40 Z2876 40),Z3917⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1141,(R u98 Z2157 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z471,Z4165,Z471,Z471⟩,(R u82 Z1329 82),(R u112 Z2357 112),Z3579⟩,⟨Z650,Z1519,(R Z2697 u114 114),Z3817⟩,⟨Z935,Z1886,Z2948,Z3938⟩⟩,⟨⟨⟨Z262,Z4083,Z262,Z262⟩,Z1201,(R (R Z2219 u111 111) u123 123),Z3339⟩,⟨(R u15 Z529 15),(R (R Z1390 u95 95) u123 123),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3641⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1692 65) 98),(R u119 Z2739 119),Z3866⟩,⟨(R u18 Z972 18),(R u98 Z1948 98),Z2991,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,Z2086,(R Z3093 u59 59)⟩,⟨⟨Z353,Z4121,Z353,Z353⟩,Z1251,Z2259,Z3463⟩,⟨(R Z586 u16 16),(R u96 Z1432 96),(R (R Z2615 u55 55) u59 59),Z3733⟩,⟨(R u112 Z818 112),Z1780,(R Z2804 u114 114),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4031,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1082 18),(R u34 Z2119 34),Z3191⟩,⟨⟨(R u1 Z426 1),Z4153,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1285,(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨(R u15 Z622 15),(R (R Z1473 u31 31) u61 61),Z2664,Z3792⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R u119 Z2892 119),Z3922⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4052,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1155 u31 31) u55 55),Z2170,(R (R Z3290 u32 32) u48 48)⟩,⟨(R Z507 u66 66),Z1343,Z2362,Z3594⟩,⟨Z654,(R Z1526 u32 32),Z2710,Z3828⟩,⟨Z940,(R Z1900 u103 103),(R (R Z2961 u123 123) u125 125),Z3943⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4092,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1216 96),Z2223,Z3363⟩,⟨Z546,Z1394,Z2488,Z3683⟩,⟨(R Z718 u94 94),(R u98 Z1730 98),Z2755,Z3875⟩,⟨(R u18 Z985 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z2997,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4015,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,Z2096,Z3111⟩,⟨⟨(R Z374 u16 16),Z4127,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1260,(R u112 Z2267 112),Z3488⟩,⟨(R Z591 u16 16),(R u96 Z1438 96),Z2623,Z3739⟩,⟨(R u112 (R u96 Z822 96) 112),(R Z1795 u103 103),(R u127 (R u119 Z2843 119) 127),Z3905⟩⟩,⟨⟨⟨Z159,Z4036,Z159,Z159⟩,(R u82 Z1103 82),(R u34 Z2134 34),(R Z3200 u61 61)⟩,⟨⟨(R u65 Z443 65),Z4157,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2335,Z3553⟩,⟨Z627,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2678,Z3799⟩,⟨(R u82 Z907 82),Z1852,Z2922,Z3927⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4059,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u119 Z1168 119),(R (R Z2191 u47 47) u59 59),Z3321⟩,⟨(R u15 Z513 15),(R (R Z1364 u31 31) u59 59),(R u112 Z2367 112),Z3604⟩,⟨(R Z666 u79 79),(R (R u96 (R (R Z1655 u94 94) u95 95) 96) u128 128),(R (R Z2724 u55 55) u61 61),Z3835⟩,⟨Z952,(R u34 Z1910 34),Z2965,Z3948⟩⟩,⟨⟨⟨(R u39 Z307 39),Z4096,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1224,Z2233,Z3397⟩,⟨(R Z559 u79 79),Z1403,Z2513,Z3697⟩,⟨(R Z723 u94 94),(R u98 Z1736 98),Z2767,Z3880⟩,⟨(R u82 Z1000 82),(R u40 (R u39 Z2018 39) 40),Z3010,Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
