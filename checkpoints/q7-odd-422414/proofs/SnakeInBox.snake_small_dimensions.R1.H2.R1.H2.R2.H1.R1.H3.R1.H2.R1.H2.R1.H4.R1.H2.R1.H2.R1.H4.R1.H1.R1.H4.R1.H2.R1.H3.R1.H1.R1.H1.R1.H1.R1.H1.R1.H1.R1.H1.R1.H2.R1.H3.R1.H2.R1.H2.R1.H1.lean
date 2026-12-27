import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115490054304) (lf 3383707) (lf 141838208024582)) (node (lf 15944596496403) (lf 53331750395921) (lf 3424627) (lf 15944596496403)) (node (lf 123705863938201) (lf 14832803997) (lf 1572928) (lf 123705863938201)) (node (lf 133053390676114) (lf 13577380161131920359472) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 22541666230281) (lf 14027399367) (lf 3326245) (lf 22541666230281)) (node (lf 84628054144109948558278664) (lf 7718199315) (lf 83572547584016) (lf 84628054144109948558278664)) (node (lf 15503646887) (lf 1013431976446263456) (lf 1982578) (lf 15503646887)) (node (lf 1515577) (lf 66528306159701) (lf 1515577) (lf 1515577))) (node (node (lf 11476885643) (lf 7315497035) (lf 3506497) (lf 11476885643)) (node (lf 1286173) (lf 188022394601494) (lf 1245208) (lf 1286173)) (node (lf 1548465) (lf 136904835915977) (lf 1548465) (lf 1548465)) (node (lf 105565532897432) (lf 13872528070710125068344) (lf 105565532897432) (lf 105565532897432))) (node (node (lf 927820697673220230) (lf 114912858267791) (lf 3440993) (lf 927820697673220230)) (node (lf 6509830173) (lf 136903762026649) (lf 102266795671606) (lf 6509830173)) (node (lf 1974449) (lf 200118431989836) (lf 1974449) (lf 1974449)) (node (lf 35738221977629) (lf 8658034801) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 9799024774) (lf 1679561) (lf 3244315) (lf 9799024774)) (node (lf 1677910035) (lf 132505178595533) (lf 3424633) (lf 1677910035)) (node (lf 123705863905425) (lf 15034212558) (lf 131954281152576) (lf 123705863905425)) (node (lf 1396146674501828646) (lf 132506990739632) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 83572548509830) (lf 14027399305) (lf 3244331) (lf 83572548509830)) (node (lf 6789122479188201341064) (lf 6241820755) (lf 105562780467216) (lf 6789122479188201341064)) (node (lf 7046897705) (lf 16242229475) (lf 131956428636256) (lf 7046897705)) (node (lf 66524816023607) (lf 16712114389) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10537279629) (lf 14027432139) (lf 3227973) (lf 10537279629)) (node (lf 121506572230805) (lf 6510288981) (lf 131951596797976) (lf 121506572230805)) (node (lf 1941645) (lf 136355080093896) (lf 1941645) (lf 1941645)) (node (lf 33539064487963) (lf 1121531563521933496) (lf 33539064487963) (lf 33539064487963))) (node (node (lf 7674638256168252850312) (lf 999913480378728646) (lf 3424615) (lf 7674638256168252850312)) (node (lf 4362346513) (lf 136903761928345) (lf 123157516910646) (lf 4362346513)) (node (lf 16174817457) (lf 1941739) (lf 16174817457) (lf 16174817457)) (node (lf 1548475) (lf 8657969217) (lf 1548475) (lf 1548475)))) (node (node (node (lf 4764852231) (lf 5302198343) (lf 3440927) (lf 4764852231)) (node (lf 3691192343) (lf 123709085573265) (lf 3416479) (lf 3691192343)) (node (lf 1008911880453062800) (lf 12987084341976047943712) (lf 126457662455886) (lf 1008911880453062800)) (node (lf 101717107957927) (lf 64329148424243) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 1812062219) (lf 1663051) (lf 3424567) (lf 1812062219)) (node (lf 1269787) (lf 16443416787) (lf 126453501706256) (lf 1269787)) (node (lf 163834346430474) (lf 1612345848116297766) (lf 131956831289446) (lf 163834346430474)) (node (lf 66524279119897) (lf 16712130743) (lf 66524279119897) (lf 66524279119897))) (node (node (lf 5301739535) (lf 15906513101) (lf 3490127) (lf 5301739535)) (node (lf 157232310468630) (lf 6510288921) (lf 102265050841116) (lf 157232310468630)) (node (lf 11409866894) (lf 1630362445917274154) (lf 11409866894) (lf 11409866894)) (node (lf 846779546229620890) (lf 16376496316) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 5570256915) (lf 1712209) (lf 3244397) (lf 5570256915)) (node (lf 35736342732825) (lf 1117015867454455960) (lf 105565599039546) (lf 35736342732825)) (node (lf 63225878470707) (lf 16175177933) (lf 63225878470707) (lf 63225878470707)) (node (lf 1548445) (lf 3227907) (lf 1548445) (lf 1548445)))) (node (node (node (lf 13355835527) (lf 113263121064070) (lf 3178789) (lf 13355835527)) (node (lf 188423) (lf 132506252353737) (lf 3441023) (lf 188423)) (node (lf 56628540137479) (lf 123710025113761) (lf 1835104) (lf 56628540137479)) (node (lf 1107986675685277862) (lf 1108019665061036242) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 9597722763) (lf 129206509478091) (lf 3391803) (lf 9597722763)) (node (lf 10404224881745549475850) (lf 16443482325) (lf 100065759117336) (lf 10404224881745549475850)) (node (lf 15772115115) (lf 66528037642343) (lf 133057014022256) (lf 15772115115)) (node (lf 106115288719513) (lf 2039929) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 9731956871) (lf 1504246261309063238) (lf 3244381) (lf 9731956871)) (node (lf 1318945) (lf 66526963769417) (lf 126454307012636) (lf 1318945)) (node (lf 62126769446929) (lf 129758144315562) (lf 62126769446929) (lf 62126769446929)) (node (lf 102816283967642) (lf 134156258083004) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013723795) (lf 62128917192783) (lf 3457393) (lf 12013723795)) (node (lf 53330676293657) (lf 123709890928797) (lf 126456320278586) (lf 53330676293657)) (node (lf 133602945163411) (lf 62129454063665) (lf 133602945163411) (lf 133602945163411)) (node (lf 11806492703664571351072) (lf 3449251) (lf 11806492703664571351072) (lf 11806492703664571351072))))) (node (node (node (node (lf 1138823) (lf 106115489988768) (lf 3244303) (lf 1138823)) (node (lf 46731190542357) (lf 62128917192777) (lf 3309941) (lf 46731190542357)) (node (lf 106113677893777) (lf 14832738461) (lf 123158187999296) (lf 106113677893777)) (node (lf 4094107701) (lf 132507057856721) (lf 4094107701) (lf 4094107701))) (node (node (lf 40133852274697) (lf 15638012103) (lf 3211559) (lf 40133852274697)) (node (lf 84628054252200188107210772) (lf 1522279351851835410) (lf 85771570872336) (lf 84628054252200188107210772)) (node (lf 15503515783) (lf 63229100089443) (lf 2031736) (lf 15503515783)) (node (lf 35737953558581) (lf 66528306159669) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 13624369291) (lf 6241787981) (lf 3522881) (lf 13624369291)) (node (lf 33537051025421) (lf 188022394503190) (lf 123155503644696) (lf 33537051025421)) (node (lf 1941681) (lf 136905372803273) (lf 1941681) (lf 1941681)) (node (lf 136352328261814) (lf 13872528070709319761976) (lf 136352328261814) (lf 136352328261814))) (node (node (lf 1187857) (lf 122609573945487) (lf 3490145) (lf 1187857)) (node (lf 2214797329) (lf 136904298930377) (lf 105565330604086) (lf 2214797329)) (node (lf 12953460881) (lf 200118633341004) (lf 12953460881) (lf 12953460881)) (node (lf 12953559227) (lf 8658034785) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1105927) (lf 1745097) (lf 3391773) (lf 1105927)) (node (lf 1677910023) (lf 123709085573321) (lf 3449251) (lf 1677910023)) (node (lf 123708011454617) (lf 1843297) (lf 136352327729216) (lf 123708011454617)) (node (lf 1396146674501828630) (lf 132506990543024) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 109960827576454) (lf 15638143177) (lf 3309867) (lf 109960827576454)) (node (lf 7969822190145161576596) (lf 6241853525) (lf 113259361976336) (lf 7969822190145161576596)) (node (lf 1400875) (lf 16242262243) (lf 133055940280416) (lf 1400875)) (node (lf 66524279136281) (lf 136355885498580) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 1171471) (lf 14832738507) (lf 3293509) (lf 1171471)) (node (lf 8117414157133615939724) (lf 8120901717) (lf 133051108442136) (lf 8117414157133615939724)) (node (lf 11812552870) (lf 1925227) (lf 11812552870) (lf 11812552870)) (node (lf 1414163272303001626) (lf 1121531563521802424) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 7674638256168252833928) (lf 999913480378728590) (lf 3457383) (lf 7674638256168252833928)) (node (lf 6509830161) (lf 1008925627771322520) (lf 126456051843126) (lf 6509830161)) (node (lf 1466419) (lf 15906726093) (lf 1466419) (lf 1466419)) (node (lf 12953559197) (lf 8657838145) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 4765048839) (lf 6912811079) (lf 3473695) (lf 4765048839)) (node (lf 3691175955) (lf 132505178595473) (lf 3359103) (lf 3691175955)) (node (lf 19596214312) (lf 123710025212121) (lf 128656685744206) (lf 19596214312)) (node (lf 101717107957911) (lf 1666395641519816786) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 2885804043) (lf 58829174317131) (lf 3506487) (lf 2885804043)) (node (lf 3959660571) (lf 14832836821) (lf 131951059927056) (lf 3959660571)) (node (lf 1532075) (lf 1108013067185963174) (lf 136354877866086) (lf 1532075)) (node (lf 66524816023593) (lf 16577880295) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 5301723147) (lf 14027432077) (lf 3342675) (lf 5301723147)) (node (lf 157232310468622) (lf 8120901705) (lf 105563585773596) (lf 157232310468622)) (node (lf 1450033) (lf 1630361895557480490) (lf 1450033) (lf 1450033)) (node (lf 103366643826858) (lf 16376365244) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 10134659219) (lf 53331750412365) (lf 3309933) (lf 10134659219)) (node (lf 53328528777241) (lf 1810525) (lf 113262180548666) (lf 53328528777241)) (node (lf 63225878437907) (lf 1941709) (lf 63225878437907) (lf 63225878437907)) (node (lf 1581121) (lf 3293443) (lf 1581121) (lf 1581121)))) (node (node (node (lf 11208417415) (lf 126457260597382) (lf 3195173) (lf 11208417415)) (node (lf 450583) (lf 123709085524113) (lf 3473791) (lf 450583)) (node (lf 1324087979945549830) (lf 1013431976714764496) (lf 1884262) (lf 1324087979945549830)) (node (lf 1107986675685277846) (lf 1108019665061036210) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 10403045515) (lf 113263389532298) (lf 3522875) (lf 10403045515)) (node (lf 102814874558611) (lf 16443416725) (lf 102264782405656) (lf 102814874558611)) (node (lf 1450155) (lf 62129454243913) (lf 136355548954736) (lf 1450155)) (node (lf 136902151184567) (lf 66527500640313) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 13892722831) (lf 1504246261309063182) (lf 3342685) (lf 13892722831)) (node (lf 2214830105) (lf 66526963769369) (lf 128653330300956) (lf 2214830105)) (node (lf 1369155862660448272) (lf 129207784521898) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1548349) (lf 3129472) (lf 1548349) (lf 1548349))) (node (node (lf 12013756563) (lf 53331750412305) (lf 3482023) (lf 12013756563)) (node (lf 53330676293649) (lf 15101305037) (lf 131953878499386) (lf 53330676293649)) (node (lf 133603213598867) (lf 13577380161132188991568) (lf 133603213598867) (lf 133603213598867)) (node (lf 11806492703664571285536) (lf 3482023) (lf 11806492703664571285536) (lf 11806492703664571285536))))) (node (node (node (node (lf 1204359) (lf 106115221553312) (lf 3457297) (lf 1204359)) (node (lf 116558702747794) (lf 62128917192721) (lf 3252619) (lf 116558702747794)) (node (lf 123705863938193) (lf 1008927826794610844) (lf 126456722931776) (lf 123705863938193)) (node (lf 7852204085) (lf 132506789224625) (lf 7852204085) (lf 7852204085))) (node (node (lf 84122371432583) (lf 14564335817) (lf 3309863) (lf 84122371432583)) (node (lf 84628054252200188107210760) (lf 14228807826) (lf 100065222246416) (lf 84628054252200188107210760)) (node (lf 126456052375686) (lf 194621209362531) (lf 126458870415456) (lf 126456052375686)) (node (lf 35737953558569) (lf 1675403390463148084) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 13624500363) (lf 7315529805) (lf 3547567) (lf 13624500363)) (node (lf 85837127537679366701088780) (lf 188021991850006) (lf 126454038577176) (lf 85837127537679366701088780)) (node (lf 1548429) (lf 136355549880550) (lf 1548429) (lf 1548429)) (node (lf 136351858475160) (lf 136905775554745) (lf 136351858475160) (lf 136351858475160))) (node (node (lf 44531361882121) (lf 122609439694991) (lf 3514795) (lf 44531361882121)) (node (lf 4362346521) (lf 123709622395033) (lf 113261912113206) (lf 4362346521)) (node (lf 16174817457) (lf 16175177963) (lf 16174817457) (lf 16174817457)) (node (lf 12953559227) (lf 8658034753) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 1543626759) (lf 14228750536) (lf 3359007) (lf 1543626759)) (node (lf 3691192343) (lf 132505178595529) (lf 3187075) (lf 3691192343)) (node (lf 123708011454609) (lf 12987084341976316444704) (lf 1687630) (lf 123708011454609)) (node (lf 1396146674501730326) (lf 132506722107568) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 1138699) (lf 14564270217) (lf 3211569) (lf 1138699)) (node (lf 7969822190145161576584) (lf 7852499029) (lf 1179664) (lf 7969822190145161576584)) (node (lf 58827831861259) (lf 1892455) (lf 136354475212896) (lf 58827831861259)) (node (lf 35737953542169) (lf 16712130803) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 1140973579) (lf 15906480331) (lf 3342667) (lf 1140973579)) (node (lf 8117414157133615890572) (lf 6510288969) (lf 136349643374616) (lf 8117414157133615890572)) (node (lf 11812552846) (lf 1630362445917470794) (lf 11812552846) (lf 11812552846)) (node (lf 1414163272302936090) (lf 1121531562716496056) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 1812127763) (lf 999913480378695822) (lf 3391851) (lf 1812127763)) (node (lf 6510092321) (lf 1117015867454554264) (lf 131953610063926) (lf 6510092321)) (node (lf 32439284441139) (lf 16175177933) (lf 32439284441139) (lf 32439284441139)) (node (lf 1581245) (lf 3162371) (lf 1581245) (lf 1581245)))) (node (node (node (lf 10134610055) (lf 6912860231) (lf 3490079) (lf 10134610055)) (node (lf 188435) (lf 132506252353741) (lf 3383707) (lf 188435)) (node (lf 1368103) (lf 123710025212113) (lf 131955220676686) (lf 1368103)) (node (lf 135802102669491) (lf 1666395641519816754) (lf 135802102669491) (lf 135802102669491))) (node (node (lf 5033287691) (lf 58829174300683) (lf 3522871) (lf 5033287691)) (node (lf 3959644179) (lf 16443449557) (lf 136349106503696) (lf 3959644179)) (node (lf 1925291) (lf 1108012517094375590) (lf 131957099724906) (lf 1925291)) (node (lf 66524816023577) (lf 16577880247) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 5301723143) (lf 1695823) (lf 3424599) (lf 5301723143)) (node (lf 157232310435854) (lf 8120901657) (lf 1277980) (lf 157232310435854)) (node (lf 35737416572945) (lf 129758144512202) (lf 35737416572945) (lf 35737416572945)) (node (lf 103366643826842) (lf 15839494332) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 10403094675) (lf 44535523155985) (lf 3342701) (lf 10403094675)) (node (lf 35736342732817) (lf 1567303803253391388) (lf 1523770) (lf 35736342732817)) (node (lf 102816619585683) (lf 62129722695729) (lf 102816619585683) (lf 102816619585683)) (node (lf 35738222010417) (lf 3326211) (lf 35738222010417) (lf 35738222010417)))) (node (node (node (lf 13356032135) (lf 5436416071) (lf 3227941) (lf 13356032135)) (node (lf 100615582834835) (lf 7718215763) (lf 3506559) (lf 100615582834835)) (node (lf 1324114368224616454) (lf 1013431976714764448) (lf 1917034) (lf 1324114368224616454)) (node (lf 1107986675685179542) (lf 1108019114164240562) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 11476787339) (lf 128656552321162) (lf 3350935) (lf 11476787339)) (node (lf 102814874558603) (lf 5973270551) (lf 105563317338136) (lf 102814874558603)) (node (lf 1548459) (lf 66527500755017) (lf 1548459) (lf 1548459)) (node (lf 136901614297241) (lf 13872528070710125199448) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13892706443) (lf 1504246261309030414) (lf 3318163) (lf 13892706443)) (node (lf 2214830097) (lf 136904298930389) (lf 131951865233436) (lf 2214830097)) (node (lf 1581233) (lf 1941613) (lf 1581233) (lf 1581233)) (node (lf 35738222026805) (lf 2023647) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 14161240211) (lf 62127843434513) (lf 3506545) (lf 14161240211)) (node (lf 88521223381137) (lf 123709890863261) (lf 136351925076026) (lf 88521223381137)) (node (lf 102266796662930) (lf 13577380161132188991536) (lf 102266796662930) (lf 102266796662930)) (node (lf 11806492703664302850080) (lf 3514795) (lf 11806492703664302850080) (lf 11806492703664302850080))))) (node (node (node (node (lf 1204363) (lf 178126521466952) (lf 3424537) (lf 1204363)) (node (lf 1237015) (lf 123709085573325) (lf 3375481) (lf 1237015)) (node (lf 123708011454621) (lf 15101321423) (lf 128655746220096) (lf 123708011454621)) (node (lf 1499191) (lf 132506990739664) (lf 1499191) (lf 1499191))) (node (node (lf 110511187435657) (lf 15638077641) (lf 3162411) (lf 110511187435657)) (node (lf 119309428007061) (lf 5973385299) (lf 102264245534736) (lf 119309428007061)) (node (lf 3825541159) (lf 15705358563) (lf 128657893703776) (lf 3825541159)) (node (lf 35737953558553) (lf 16712114419) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 15944059559947) (lf 7315628109) (lf 3178821) (lf 15944059559947)) (node (lf 121506840682651) (lf 1777753) (lf 128653061865496) (lf 121506840682651)) (node (lf 1941693) (lf 131957033582792) (lf 1941693) (lf 1941693)) (node (lf 1531963) (lf 1121531563521933528) (lf 1531963) (lf 1531963))) (node (node (lf 82209907429036952849072140) (lf 122609439662223) (lf 3309923) (lf 82209907429036952849072140)) (node (lf 6509830169) (lf 136904298930329) (lf 1490998) (lf 6509830169)) (node (lf 12953460881) (lf 15906726093) (lf 12953460881) (lf 12953460881)) (node (lf 12685107357) (lf 8657969249) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 2617368583) (lf 1630279) (lf 3408159) (lf 2617368583)) (node (lf 204823) (lf 132506252353743) (lf 3219847) (lf 204823)) (node (lf 1008894837687255184) (lf 12987084341976316379168) (lf 123159127523406) (lf 1008894837687255184)) (node (lf 1396146124410372118) (lf 1990771) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1812045835) (lf 8560262142083443769480) (lf 3408183) (lf 1812045835)) (node (lf 7969822190145161560200) (lf 14832804051) (lf 123154966773776) (lf 7969822190145161560200)) (node (lf 163831125205002) (lf 1612345848116297798) (lf 128658296356966) (lf 163831125205002)) (node (lf 66524816023605) (lf 16712130791) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 1140973575) (lf 14832771277) (lf 3457359) (lf 1140973575)) (node (lf 1812127759) (lf 8120967257) (lf 100066027552796) (lf 1812127759)) (node (lf 11812520078) (lf 1630362445917470762) (lf 11812520078) (lf 11812520078)) (node (lf 103916399583387) (lf 16376496348) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 3422773267) (lf 999912930287337614) (lf 3457387) (lf 3422773267)) (node (lf 18143888220177) (lf 1117012018828214424) (lf 136351656640566) (lf 18143888220177)) (node (lf 32439284424723) (lf 1974509) (lf 32439284424723) (lf 32439284424723)) (node (lf 12953559197) (lf 3187075) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 11208351879) (lf 5302181895) (lf 3522847) (lf 11208351879)) (node (lf 3691175943) (lf 123709085556881) (lf 3408255) (lf 3691175943)) (node (lf 56628540153895) (lf 123710025212065) (lf 136353267253326) (lf 56628540153895)) (node (lf 100617327796375) (lf 1666395090623021106) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5033385995) (lf 1486246156249423882) (lf 3359035) (lf 5033385995)) (node (lf 3959644171) (lf 14564368533) (lf 85772107743256) (lf 3959644171)) (node (lf 12550758539) (lf 1908841) (lf 136355146301546) (lf 12550758539)) (node (lf 66524279021593) (lf 16577781943) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 9961593089371192508422) (lf 44535523106831) (lf 3490135) (lf 9961593089371192508422)) (node (lf 157231907782670) (lf 66526963769429) (lf 123155772080156) (lf 157231907782670)) (node (lf 62126769446953) (lf 129758144512170) (lf 62126769446953) (lf 62126769446953)) (node (lf 103366643761306) (lf 134156258083004) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 10403111059) (lf 53331750412361) (lf 3375473) (lf 10403111059)) (node (lf 53328528744465) (lf 15101305045) (lf 123157785346106) (lf 53328528744465)) (node (lf 133603213631667) (lf 62129722499121) (lf 133603213631667) (lf 133603213631667)) (node (lf 11806492703664571351088) (lf 3350935) (lf 11806492703664571351088) (lf 11806492703664571351088)))) (node (node (node (lf 13745036271623) (lf 7047094345) (lf 3309861) (lf 13745036271623)) (node (lf 100065692762246) (lf 5704933395) (lf 3539327) (lf 100065692762246)) (node (lf 12282290311) (lf 1013431976714698912) (lf 1966192) (lf 12282290311)) (node (lf 1107986125593821334) (lf 2007157) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 13624270987) (lf 6241755211) (lf 3375425) (lf 13624270987)) (node (lf 85772310036618) (lf 188022394601542) (lf 113259898847256) (lf 85772310036618)) (node (lf 1941675) (lf 66527500754985) (lf 1941675) (lf 1941675)) (node (lf 136902151184537) (lf 13872528070710125199416) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13892706439) (lf 1504245711217672206) (lf 3375457) (lf 13892706439)) (node (lf 4362346525) (lf 123709622493337) (lf 136349911810076) (lf 4362346525)) (node (lf 1450129) (lf 62129722712141) (lf 1450129) (lf 1450129)) (node (lf 35738222026781) (lf 2015454) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14161436819) (lf 62128917192781) (lf 3391859) (lf 14161436819)) (node (lf 106113677893785) (lf 15101304989) (lf 113262583201856) (lf 106113677893785)) (node (lf 133053122240658) (lf 13577380161132188794928) (lf 133053122240658) (lf 133053122240658)) (node (lf 106115490054320) (lf 3547567) (lf 106115490054320) (lf 106115490054320))))))
set_option maxRecDepth 65536 in
private def p2451797 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa29ec27904b1 0x1032110c26f0442 0x14fe21f840d892a 0x150629283390a59) (w 0x13222a1c495087d 0x151629d852905b6 0x1102221c3ff0885 0x110620a81fd07fa)) (q (w 0x11822a3c48b0911 0xef2230c4890916 0x124c1ed44898672 0x125424944018802) (w 0xf6c2a5c45f0a93 0x10da2a7c3110a9b 0x117420f4437892a 0x125610381130896))) (q (q (w 0x121a235c3fb08d5 0x12241ed85498a92 0x15461ff84168913 0x1074238c48508e1) (w 0x11222a9c11306c2 0xd86103836108e2 0xf6a238c17703a5 0xffc24f4555893a)) (q (w 0x105e20b855787b6 0x13522acc1df09b9 0x66a2adc1f903be 0x3a4257455d810e) (w 0xb3c2a7455f81da 0xeee1dd83808ac3 0x117c23b81fd0622 0x5ec0044563887e)))) (q (q (q (w 0x159e148826c8acb 0x3522b4c1a90311 0xf42046c0e7011a 0x10fa2b5c13d027e) (w 0xd941c34437886e 0x15be23284628adb 0xc822b8c47b089d 0x119422845738532)) (q (w 0xfe61fc843088a3 0x1402218c4910871 0x83221cc51907d6 0xc8417d82f70516) (w 0x12641ed4575863a 0xbec143831e8933 0x15d417282df041a 0x155c21a4575860e))) (q (q (w 0xbec17b820c8aaf 0xf540a182028aef 0x52a2bdc1ed0af3 0x15d4286457d8242) (w 0x1606143820c8aff 0x1152219c3fd0865 0x160e20884558916 0x10cc0c745858586)) (q (w 0x80a2c3c171082a 0x162e0f6858982ba 0x10522c6c121033d 0x111c10343fd87fa) (w 0x44c1fb8420882b 0x10861da83de87ef 0xf2a2c7c03b02a1 0x1040e94591874e))))) (q (q (q (q (w 0x10c4217459383aa 0x16561d3839a885f 0xf1e1d683a7078d 0x165e1f083e70a59) (w 0x16660f681690405 0x166e10081410409 0x5422cec58501a9 0x150c249459f8242)) (q (w 0x1362249c3db03f6 0x75a2a1c4f903be 0xd222c7c1370b1e 0xd261c58389044e) (w 0x35224ec4650939 0xf8c29d45a1882e 0x66a2cbc5970a52 0xe322d1c09d02ea))) (q (q (w 0x11e22d2c2250456 0x51c1ac43fb87f6 0x122c2404479827a 0x9bc124823c8903) (w 0x10dc0e545a784da 0x12341f6443783f2 0x44c00084190b53 0xe861d083c08b57)) (q (w 0xaa23fc49108fd 0xfb4000402b845a 0x4ec0a743ed87de 0x6a426643ef82a2) (w 0xa3410645ad834e 0xffe1ff843a8b5f 0x106020804306b5 0xf4a21dc1390299)))) (q (q (q (w 0x6222d8c39f03b6 0xec42964189885e 0xeb4194442f89d2 0x11ec23745b3875e) (w 0x4fc0a1814c88df 0x4f40a0814c8b6b 0x16e60b881ca8b6f 0xf52236c49108d9)) (q (w 0x54c1bf45bb8572 0x16fe0d5850a8b7b 0x832234c48b08d1 0xad410645c18566) (w 0xb8e171820c8b87 0x171628283230a0d 0x111a145c28b0b01 0x111e10380010b52))) (q (q (w 0x20c0408023003e 0x7e07780a3014a 0x8e0b6816f0b55 0x832040c1c50401) (w 0x5dc0ec40a38532 0xc7c112831c82db 0x160615a83ce82df 0x11f22d4c2850621)) (q (w 0xed40cf447d88ca 0xae41cc45c782ee 0x16461d685908b93 0xe722e5c08f01a1) (w 0x15241e045cd82ee 0x153418645cf87b6 0x840db80a48a9b 0x2960a383ce8043)))))) (q (q (q (q (q (w 0x11ec0dbc49b07b5 0xb9416f820c8937 0xb7616e82e28ba3 0x832051c2950145) (w 0xa562d2838906e2 0xd52171c0b301a1 0x118a11cc23906ce 0xa0c1bd446388fa)) (q (w 0xda41ab433b8676 0x155e2ab818a88fb 0x113a219c43308ad 0x34212fc25f0936) (w 0x1442d0449b882e 0xb042c180d48b4b 0x16162c280d08b07 0xf6a2e9c2770621))) (q (q (w 0x12c2d04497892e 0xf6c24e84568bab 0x175e10a849d8586 0xf7a2ecc09b0939) (w 0x119422b45db875a 0x1196084832088af 0x10d22eec3ff093d 0x6f41e54435888a)) (q (w 0x177e04d80d0888b 0xf4a2f0c339065d 0x112410340a5814a 0x178e04d818a8893) (w 0x81a2f2c3a7079d 0x15241e142078896 0x104c069444b87b6 0xf6a209c44f08f6)))) (q (q (q (w 0x11411d444f8bba 0x72a2a4c35706aa 0x152c187444f889e 0x76c0ff454b87b6) (w 0x14f610a853c8bbb 0x34a1d9c3b307bd 0x6c0cc45e780a2 0xed42e645e98336)) (q (w 0x16a61f385a88b9b 0x22b1c3e50ac5 0xfd400043f387e6 0x61f8800087eb) (w 0x44a1f8c4190225 0x107408944198836 0x44e20f81128837 0x102a1edc49f07b5))) (q (q (w 0x122c203440b8922 0x101623d8404880f 0x106220ec48d084d 0x12140004419891e) (w 0x106e242841a8003 0xfca20fc4850891 0x117410343f388ba 0xfd621e83f4840f)) (q (w 0xb2e16982cb040d 0xe6a169c1df03f1 0x10fa213c2a500fe 0xabc2e4443d8802) (w 0xe6c158839c8893 0x9a401f823c8563 0x7ac101403f84da 0x11ee04785a488bb))))) (q (q (q (q (w 0xbf414b8105063d 0x122e21e81fc890b 0x96a229c3f508a5 0x173a209c0510826) (w 0x5041c5448d8356 0x23c2ce448f87aa 0x127e0d085dc8923 0x7e22cec3af07bd)) (q (w 0xd742de45a5887a 0x172600b80088b7b 0xb022aec16b0ab9 0x38c2c145dd88ae) (w 0xf7a2c1c2d5011e 0x14406a45eb876e 0x17be0f182028bdb 0x8322f8c3ab079d))) (q (q (w 0x11d2180c3010606 0xacc2c043f787ee 0xe222c0c5f108eb 0x124a2f9c38b044e) (w 0x6141d245f582a6 0x9621d2c3bd0786 0x80a1dec243047e 0x116417a45f78206)) (q (w 0xd411b441f883e 0xd8211bc25d04b2 0x96619c837b048e 0xd86123823f0699) (w 0xcce19a82230665 0x15b222cc17f03b1 0x75a112c2250456 0x28c18f456d817a)))) (q (q (q (w 0xafe10a82be8bf3 0x2b405780730109 0x173c2d881f880e7 0x106c2148130815f) (w 0xa8404a82c48837 0x10a61a1820c812b 0xba617482e10419 0x74c0eb807b02fd)) (q (w 0x1541fa844c82ff 0x25412e823700a6 0x10740974237842a 0x12041c9441d87e2) (w 0x4ec1c543938932 0xd542a483570492 0x5dc0ea424986ca 0x11361b783d086ab))) (q (q (w 0x7fa213c4270731 0x1064216454983c6 0xea4106415b82b6 0x16c61b483d0885b) (w 0xd9e10683670be1 0xcc2186c4610619 0x352230c33f022e 0x92c2e045f18136)) (q (w 0xa2614485ae8497 0xd9411284750419 0x11d61038482844b 0x118e1bd84630621) (w 0x177a096c12d06a5 0x9441064483882e 0xf0c1bc81fc84a3 0x15bc2a3843f0622))))))) (q (q (q (q (q (q (w 0xde62aa84990802 0x7521e1c3390701 0x15dc1b345af8aca 0xf4c1b6842c86cf) (w 0xdb61a181ed07aa 0x10b61b781690715 0x93c1e882b90419 0x89c1c1836d03da)) (q (w 0xdbc0b4838886db 0xffc0e6436d86da 0xdb61b6842c8707 0xf7a1c4c14307a1) (w 0xec41e6442d8762 0x17f609b81d68bf7 0xfd22ffc12b0299 0x832300c0b5016e))) (q (q (w 0xd8a301c2fd05f2 0x6b40fc4605848a 0x4940a841ad83ba 0xd5c126823a8c0f) (w 0x82c178423b86b6 0x11d41d2424d85da 0xbc6148831e85db 0x3320b3c16708b9)) (q (w 0xf521d2c0cb00ea 0x74a22ec1410286 0xd2223ac1d700f6 0x1e4004460982c2) (w 0x116609b84588c17 0x7ea306c1210339 0x72a307c1df01ea 0x6419a41898312)))) (q (q (q (w 0xbe41454019802e 0xdcc1ea428b8642 0x11e02385aa86e7 0xe1a1cac3230729) (w 0x9e423143878686 0x3ac254446387ce 0x2cc26e45ab8a06 0x157c2d5461189f6)) (q (w 0x4bc1f9842a8abf 0x52c01d85c8825f 0x11d409985ab829a 0x4cc2e4c1d70266) (w 0xf4415c83aa8c27 0xc341e0461587aa 0x185e1db8334861b 0x5fa10cc3330431))) (q (q (w 0xabc152433383d2 0xeae2dd83aa855f 0x11f22ddc36f0c11 0x16dc0eb447d826a) (w 0xa1428a46098266 0x47c0a8427b84f6 0x1866051838c8a2b 0xbf418f82530199)) (q (w 0x186e1d383d084a7 0x8ea30ec13b03ad 0xb1c18e423b8272 0xa5c14d820c8c3f) (w 0x5400d814e852f 0x6740cc860b8c16 0x15dc182462187ba 0x93e15c8301049e))))) (q (q (q (q (w 0xf241e5822b068d 0x4fc0a1814a8573 0x188e13c830e860b 0xf521bec33906f9) (w 0xf52127c3d1049e 0xd04106462585e6 0xa4402d826a8c4f 0xb5425d426b860e)) (q (w 0xb54261462989fa 0xb44296462b859e 0x7fa316c62b099a 0x52a317c15d03da) (w 0x1e40c0403d807a 0xd2203cc19d0332 0x8a419041818242 0xf40a7420d841a))) (q (q (w 0x8242e88572807b 0x82411e82208453 0x8861d685948413 0x122211ec3e70c45) (w 0xf9c19d448987c2 0x116600384588677 0x15a12cc3e104b1 0xcc202bc0010806)) (q (w 0x7140ff44038646 0x165609f814a8ae7 0xae61d881210571 0x672311c2090435) (w 0x109a15cc3b10572 0x108c08d44278892 0x108e1db860c8237 0x172210cc2190669)))) (q (q (q (w 0xeac22643358272 0x5742a4444986de 0x75c02180be889b 0xce41df404388ea) (w 0xd5e19483568c1b 0x762318c1410079 0x18ce0ba819b00ee 0x66231ac17503a5)) (q (w 0x62a31bc3b70242 0x4cc23a418b82e2 0x18ee05984d48c73 0xe9c1e4463d81a6) (w 0xc8c28d463f875a 0x190e1f1854a8c83 0x12ea322c3e30a9d 0x23c25c4647811e))) (q (q (w 0x39c25746498136 0x26c0c6464b81c6 0x49c0c281128c9b 0xbf617e85d0830b) (w 0x122a327c0e50989 0x58c10146518352 0x74c0c8814a8ca7 0xad615a82ee8323)) (q (w 0xc1212ec21504b9 0xb642e942ef8242 0x1e61c780788ba7 0x53232ac46f069d) (w 0x6410c465780ba 0x196602f83ee8433 0xf6a32dc0b707d9 0xa4419043838706)))))) (q (q (q (q (q (w 0xbe414b4291860e 0x12142e88321063a 0xe7415882a48cbb 0xac602585fe854b) (w 0x17421cec09707d9 0x58c2fb4287850e 0xfb61f2865082c7 0x173a00bc0170249)) (q (w 0x2cc0e545f78c5a 0xd0e1a186188bff 0xa5a066c2b70199 0xade18e831f05be) (w 0x183230cc3a707a5 0x2d432d460d87c2 0xe7232dc3f10ca3 0x10fc0fb439d8126))) (q (q (w 0x197e1d4828883ef 0xe2a03fc07f02f9 0xdc4214417d86ca 0x182a1b2c38b071a) (w 0x4842118199007a 0xe3601e862086e3 0xd4a1b1c3f706c5 0xada1a9c49708da)) (q (w 0x47c1c641098212 0xe3609b856c856f 0x600084090171 0x2e60a3813f03ad) (w 0x53a1fbc05f029d 0x10260a9804b022a 0xfc21acc36b06b1 0x17c0a8436b8346)))) (q (q (q (w 0x12ac13c84b28853 0x8ac175427b84f6 0xace1e583c90566 0xbae099815f0299) (w 0xf262d685bf0979 0x18522b6c3dd0bd1 0x7a40ea81770172 0x1d415d80848173)) (q (w 0x21601d80be80eb 0x32a0eac09b09cd 0x79c2fe42bb8092 0xaee0f882ba8b5b) (w 0xc0e0f8830306e5 0xdce1b481f10c35 0x15b62c9856d0011 0x2f42c9c0bb0011))) (q (q (w 0x17a60b8844e8b7f 0xfca10cc3dd0431 0x6a428b45fd8066 0x1fc1cd460b89ca) (w 0x111a1cdc3dd0732 0x3842694621853a 0x134607084d08cc3 0x34a331c1ed0891)) (q (w 0x3ac25146658166 0x37426b466781c2 0x3b407384bc8cd3 0x39c07084b68cd7) (w 0x12fc16d85168cdb 0x12ec16d84fc8cdf 0xc2e185862c85b7 0x151633782790a89))))) (q (q (q (q (w 0x19be07580e70941 0x153a176c2ad05d9 0x40c0b3467184f2 0x16c60f685b082cf) (w 0x16c2339c3390895 0xeae0f683690756 0x121c13f828305d9 0x1004322854d0912)) (q (w 0xb8c26a42ed8672 0x19d60c386488b63 0x198a05ec0bd0b59 0xf841be45ad86da) (w 0x82e105834286fb 0x174a07ec0fd0cb9 0xedc1b8434387c6 0x174e1b7838a86e3))) (q (q (w 0x74a32ec08f05c5 0x33418e4195832a 0x36c17140cd85f2 0xc7416f85f885f3) (w 0x15541fe863c8bf3 0x18ac2a0844a8cc7 0x18ae16a84c68a83 0x13da33bc1750011)) (q (w 0x18442e54679859e 0xaf42f046118992 0x12dc26582e30646 0xf7a15ec62b05aa) (w 0x19a42574195832a 0x36c32e44af8cce 0x131432e84d88997 0x197426f462b89f2)))) (q (q (q (w 0x162232ec4cd09fa 0x36c26b458983d6 0x6600c80608ccf 0x652231c33908c5) (w 0x5742a48615027e 0x18a20cac42103ca 0x19cc31542bd857a 0x12c22a4c6110cba)) (q (w 0x15bc2a086730b52 0x12522a0c62d0aaa 0xe841d1854f0502 0x14a4259833d067e) (w 0x112c2a085310a72 0x18b424c85470bee 0x14b42d484b48503 0x152408182810a76))) (q (q (w 0x15bc1fe80d90c5a 0xaf42a441038aaa 0x41c308865d0c56 0x18bc0d081b90206) (w 0x155424c83fd08d2 0x40e1d580d9032a 0x40a0cac67909f9 0x100a081c58b0842)) (q (w 0x4541f74281822a 0x17ac2dd8102857b 0xbfc0f785788207 0xe8607585a8867b) (w 0xe8e07085bf09a5 0x6cc0d782ad0929 0xa0c28d86730912 0xb3c322854d04fe)))))))) (q (q (q (q (q (q (q (w 0x198229cc1030a02 0x3b4280454181da 0x15be07684fe8a93 0x15222bcc0ed0a09) (w 0x2a229cc5390206 0xe8a015c0ab0056 0x14e428f43a381da 0x44c00685fc8a73)) (q (w 0x16ec29c85228b53 0x100421f80ae8a73 0x17d62fa814c815f 0x14322fbc0b3083d) (w 0xa84310403f807e 0xcf6083833c8bfb 0x12fa308c11f0cb1 0x10c1ad44bf81ca))) (q (q (w 0x4de09b86068087 0x128a1adc5950715 0x12b22cac0e901be 0x188628685a100a2) (w 0x18a6337864b0985 0x130a2b7c56f0a1d 0x1352315c50301ca 0x36c25e464b81be)) (q (w 0x39425b465989a6 0xd6e090835a8cbb 0x19722a4c5490a31 0x9e428f465d81be) (w 0xa6c23246618a1a 0x13fc07484aa8537 0x140c06f84d688cb 0x54c15844ab8a82)))) (q (q (q (w 0xf8428f42b1839a 0xf8c28b45418a46 0x194c31445178a1e 0x1564284462981b2) (w 0x194e32e86588ab3 0x75a2d7c38d0b5d 0x164c2d746598266 0x76c2e44593871a)) (q (w 0x16be0fe81f902a6 0x13a232ec0ed0a59 0x5ac21b466981da 0x484211819f0342) (w 0x5600a8514833f 0xe1a21bc6310b1d 0x123a105c20b0286 0x82e105857706de))) (q (q (w 0x15dc1d4836f079d 0x28e10580a30532 0x532105c0e30951 0x4d400bc14b002e) (w 0x10e09c80428533 0x7e40d0815306e1 0x14fc069438783f6 0xdfa1e7c0b30c1e)) (q (w 0x117c23b830f048e 0x1c4223424784fe 0x105c06b427f8552 0x145606c859a891f) (w 0x220fbc40103ed 0x166e214858f80ba 0x185a307c3dd0c65 0xe3402146318242))))) (q (q (q (q (w 0xe360b0838a8087 0x5160a0814500d5 0x18ce28083e90a3d 0x140405183e50a45) (w 0x11161d884448147 0x6221ccc3ad0731 0x41418e418982e2 0x28c319466f85fe)) (q (w 0xdbc1c640a38872 0x28c2a58502871b 0x157c05185a50abe 0xa4c147827103b6) (w 0x9c42a54439871a 0x28c14782930abe 0xf2c2f4842e8527 0x7c4144863b0752))) (q (q (w 0xa4c0f484f70a56 0x76c21c81a10b22 0xe3414783b90146 0xa341b7824e8513) (w 0x13d2144c38d0512 0x197c052428d8b62 0xa261c6828905e6 0x1432147c1610c25)) (q (w 0x4e42d742898512 0x84e109832e8527 0xdfa1c6c60b09fd 0xfec1dd437f82b2) (w 0x14321d4c1b70916 0x5740a743bb860e 0xfee07285ca8797 0xb12217c04b0c11)))) (q (q (q (w 0x28c2aa42c588ae 0x10be058842e8873 0x14ae0a1813f0b91 0x28c24945af87aa) (w 0x7cc05182928b63 0x16401280688527 0x8a430185f8804b 0x78c0ae85c880b3)) (q (w 0x7041e642298266 0x172617485908383 0xa6a187c285061d 0x4242bb829b85ca) (w 0x48e09184288b97 0x202cc10100b1 0x105c0694001805e 0x10a606c8492805f))) (q (q (w 0x156e051855b0a01 0x7322f4c5e10a09 0xff424d80d30b52 0x73624b84310aaa) (w 0x16c22d4c1590925 0x3d60f980f503be 0x3121a6c6050699 0x282062c0830552)) (q (w 0x20c06282a700ca 0x20e1db858c80cb 0x125a050c0df05a5 0x192c28042a98146) (w 0x13f40d484f08b1b 0x13d42c6855a8b63 0x17e633585028ab7 0xd22301c09b0315)))))) (q (q (q (q (q (w 0x78c0c8460586de 0x646226815d0266 0x24416184330315 0x894144443385aa) (w 0x69432d80d2844b 0x122c2a880970346 0x7cc05183db0b42 0x72c0ee83f08513)) (q (w 0xdaa0e5c0cf073a 0x72c24d85570ca2 0x28c1ed83ff0046 0x14c02a802383e6) (w 0x7f414481a50397 0x7cc0518401087e 0x4c621581308513 0xc7a1b5c10102dd))) (q (q (w 0x212215c2ff0202 0x8b42e0408580f6 0xd9a054c0a90156 0x10da055c2df05ca) (w 0x4ec00a4197832e 0x560c98677056e 0x64e29280e70989 0x10b2116c66b0c55)) (q (w 0xe5428e4015802a 0x52172c521056f 0xf8c1864015832e 0x18a431781a1073e) (w 0xbcc31781b90c5a 0x109a0cbc3d107aa 0x7b40cb430d87ba 0xc2e1858644832f)))) (q (q (q (w 0x3641b7805d04f6 0x162c0ae813f029a 0xf4c1cf85ce84f7 0x934316822f0602) (w 0x9ec030826304ce 0x6841f18029021e 0x5341b783450c5e 0xa62c5815d027e)) (q (w 0x13ec16d846309e5 0xab42fb406189f2 0x90c1e080d3043e 0x15442a2844b0a9a) (w 0x12641ed830b0a8e 0xa402d806107c6 0x36408f814d0096 0xbbc09f81a10372))) (q (q (w 0x162c0ae830506de 0x65c1ae81ed0c5e 0x18ba014c5230322 0xa601480618376) (w 0xf2c0a6813f0301 0xa428c410f82ba 0x6461b685168053 0x65e0de82e70bf5)) (q (w 0xf7c1ee83b10205 0x8be21685410373 0x113a0c8c1910371 0x8ba0dcc49b0aba) (w 0xcac00c41918322 0xeac1db814f007a 0x10843028181021a 0x18bc0dd836f0b32))))) (q (q (q (q (w 0x6611781650322 0xcac0a782610c2d 0x18141d585d30242 0x18bc0b281bb0842) (w 0xa200cc22f0032 0x67200cc0190776 0x4f40b64015802a 0x11041fd403d86aa)) (q (w 0x2640618000829f 0x1442f6806700da 0x540cc40018bce 0xa408140158762) (w 0x134c06e84a880cf 0xe9c1cc406d8b2a 0x40e1f3830e8187 0x91a0b6c3e30a71))) (q (q (w 0x37c1e7418187ce 0x6660d584328323 0x2aa0cec36d0449 0xfa41c340ab85ce) (w 0x8961f583788377 0x2ba032c0ef00c9 0xee40b640af87ca 0x5b61f0867281df)) (q (w 0x67a117c3e70ce1 0x17ac2dd419f876e 0x165c03340298052 0x4fc1a440298052) (w 0x12d41f084b280cf 0x130423d84ac848f 0x42c06c8019049b 0xd32130c029021a)))) (q (q (q (w 0x81c2338473064a 0x196209827500ca 0x1254062829f008d 0x8d4119801f0362) (w 0x23c01083e100ca 0x7941aa401f85aa 0x7c058863b09ea 0x1044205846d080e)) (q (w 0x84410a8217081e 0x23c2c1849101aa 0x12b428e852105aa 0x36400c84c109aa) (w 0xa408681070216 0xc640b4817c803f 0x7c28f85210842 0x16b200fc3e10052))) (q (q (w 0x148c2a0801f071e 0x42c06c824c803f 0x64014801f021a 0x9840878246803f) (w 0x43400f804b00a2 0x80a00cc0290032 0x5b200fc15d0b6e 0x18ec27a402185aa)) (q (w 0x18400c858a8053 0x11fc172851a8033 0x19b433384c2808f 0x19607f858880c3) (w 0x13d2062c1e90b5d 0x197428540ff8c7a 0x43e2d884e0821b 0x13b428481a90a75))))))) (q (q (q (q (q (q (w 0xf542de81fe82d3 0x6c606c858882fb 0x84630c81470bc9 0x54210bc1a10b49) (w 0x175c27f42478b36 0x92a126c0a30a0a 0x9ac14881090536 0x5bc2e14109860e)) (q (w 0xd1a130c2ff0cde 0x142a113c227070a 0x28c28485050786 0xbec17b862684d7) (w 0x574051427588ba 0x8541dd803e84f7 0x9ec0db846b065e 0x88c11382fb066e))) (q (q (w 0x9d428d83230aee 0x148201fc45d0a3a 0xfc0a081430c36 0x15dc1a08356807f) (w 0x50c30d813b007e 0x128201fc45d0282 0x3640788321052e 0x14040ef80f50926)) (q (w 0xbfc0e083dd09aa 0x83207ac0a305ee 0x7061e6807307ba 0x54c0e081a103ed) (w 0x117417d82f705fe 0x54c0ef8429007e 0xfc07a80a30a02 0xbfc26a815308ba)))) (q (q (q (w 0xbfc26a40f588ba 0x103426541c188ba 0x140407882d3087e 0x17ec0d081c10982) (w 0x57405180f5032e 0x28c0a740f5807e 0x75c07880b10a02 0x54c27a84c10a02)) (q (w 0x640cb81410276 0x135401f85fb0342 0x13d201fc45d05fe 0x4ec07a803f0666) (w 0x3c60a081430c36 0x207ac10b0af5 0x1554249840507fa 0x9f40ac8191036e))) (q (q (w 0xfc1b2400180a2 0x2c401e81e90892 0x18f406a80d303aa 0xc5417b82ff01fe) (w 0x428f84170626 0xc1c28680a300a2 0xbfc2c6850109aa 0x7f40d080728003)) (q (w 0xfe2c685010146 0x2c405681bd0171 0x354069808703aa 0x6842ad40ad81fe) (w 0x240a2863900e6 0x1a40358039004a 0x103421f803f02a6 0xc5c18a82f7015a))))) (q (q (q (q (w 0x9c17f858d0626 0x962bb8001095a 0x1a40a9843d007d 0x12b401380250096) (w 0xbdc17f85770002 0x28c1898317062a 0x960f4861c8003 0x9e0eb808503a5)) (q (w 0x401cc3170b15 0x7a409980268003 0x126c05880290c12 0x194c05184c1011e) (w 0x617f80010072 0x7ea01cc08f0981 0x37c0ef86630562 0x13541ed83ff0886))) (q (q (w 0xa4051850109ea 0x1a61cf8488807f 0x6407a81430ae5 0xfc1d3800107aa) (w 0x4052803f03da 0x62c24f85b880d7 0x10441fc840f0862 0xfc00080f480e7)) (q (w 0x148c16380f0810b 0xbe40cc858500e6 0x85426a84c101b6 0xfc00c86490052) (w 0x1ac29080850776 0x146c10c83ee80e7 0x1ac195830700e6 0x1ce01f801909ce)))) (q (q (q (w 0x1cc0f6836907a9 0x1ce27a803f0002 0x1304290858705f1 0x214324806b09aa) (w 0x1cc08a803f0032 0xfc00c84e709ea 0x139c00c8438807f 0x41415d406b87fa)) (q (w 0x3942f684ad00e7 0x143427380190a02 0xfc00083070162 0x3642bd8500810b) (w 0x1ac04283fb01a2 0xe601c84c10002 0x186400c81ef0101 0x1ae00081ef020e))) (q (q (w 0x10d40c681150609 0x7c41e483d507b6 0xe433a80010422 0x1ae01f806b0146) (w 0x28c2ab81710a41 0x13040d385008103 0x1ac01c86750102 0x129a01cc03f067a)) (q (w 0x1684058805100e6 0x13cc01f80010936 0x28c27880e5060e 0xcf401c84bb0c8e) (w 0xe942d54039807e 0x50c0a4813f0196 0xf5401f80390202 0xe601f81f10002)))))) (q (q (q (q (q (w 0xfe27180e90949 0x14628080e90959 0xdfa035c09b09dd 0x31401c407384fa) (w 0x10b430a40018002 0x2fa01cc1e90002 0x16d2040c1d708ea 0x4fc04081d70076)) (q (w 0x7a406282ff0072 0x134a01cc0010842 0x6ac0da84cf0032 0x20625f84fe8077) (w 0xcc201dc03b096d 0xaca042c129024e 0xeb42e4859105ba 0xbfc2af40a5874e))) (q (q (w 0x11c24b406d80da 0x2b62a78518808f 0x1734152807d0079 0x4da01ec177076a) (w 0x172a001c00300ba 0xa1c18e407d8002 0x12c21d40b9863e 0x19e0338016818b)) (q (w 0x354068804f0ca1 0xa5c02480cc809f 0x12617f8001063e 0x154a065c1ad0cb5) (w 0x31406940cd848a 0xf6c249855102a6 0x17cc127838a818b 0x6f41d8819a81e3)))) (q (q (q (w 0x3fe17980ae81eb 0x11613780450b4d 0x155a094c13f002d 0x28c24d85a50392) (w 0xbfc1b5413783e6 0x6d416a80ae828b 0x53e00c85008293 0x5de090804b07dd)) (q (w 0x14620c6c2ff0639 0x148a0c8c51f07ce 0x65e16184c105aa 0x7120cdc3b30a41) (w 0x6410181ff0216 0x594078410b8146 0x165c1b780a30b2e 0x3c6051815d0216))) (q (q (w 0xf141e883890251 0x28c0788019075e 0x28c317800107be 0x28c078836d0322) (w 0x1482051c0a303da 0x28c20b40f18bb6 0x544025802e8217 0x12c303402f8146)) (q (w 0xff428580d30032 0x11d40ed8555018a 0x316051832d000a 0x34c02586230b4d) (w 0x2c4062855507fa 0x28c1968007000a 0x14b408484b4800f 0x36c07080dd099a))))) (q (q (q (q (w 0x1c062c4df01b2 0x85c28540078176 0x11d40ed80190c1e 0xcb401781250146) (w 0x42c2ef4005800a 0x14cc04184ef005f 0x1ec03b80b1000a 0x13ba002c0bb018a)) (q (w 0x1c29980830906 0x1ec05d80c5000a 0x1605180b100ee 0x76c0f181fb0a15) (w 0x10fc0c7816b03a6 0x28c208840d07f2 0x17d405185d4800f 0x28c0ed81e30a16))) (q (q (w 0xd3c1ae861480ef 0x14dc1918085083a 0x18d4004802d0086 0x6dc0c1846b08de) (w 0x14cc194848b0926 0x5442cf8153023e 0x6428581c7029a 0x28c03b84710a42)) (q (w 0x140ba81d0805b 0xb402e805f0012 0x1dc0eb402d80ee 0x45400380d08087) (w 0x54c058802d09de 0x91c02180050b56 0x1e04d8043000a 0x5d427781e7018a)))) (q (q (q (w 0x16002847503b2 0x16dc32b805f0011 0xb600281d70282 0x10e00281410b55) (w 0x1c27784710c29 0x50c28584b501d2 0x16ac021822902be 0xf42002c005005a)) (q (w 0x182003c1e90a56 0xb606c85f90b12 0x1412021c05b0611 0x1552030c4b101d2) (w 0x28c2d040778146 0x3a407284a080f7 0x2ee2f48508810b 0xcaa062c5650a41))) (q (q (w 0x28c1884109871e 0x47e1d385208217 0xdea092c0a3077d 0x5ec29041298146) (w 0x5d60bc852082a3 0xe020bcc0a303f1 0xe3c194417b8146 0x646051854c8307)) (q (w 0x155a0d3c4210a41 0x171c29041ad8146 0x71605185d88383 0xf6a0e8c0a30801) (w 0x28c24c41d98146 0x7b6051849683c7 0x126a0dbc0a3036d 0xe3c2c041f18146))))))))) (q (q (q (q (q (q (q (q (w 0x7e6051854e83ef 0xe4a0fdc38f08b1 0x88429041fd8146 0x836051854a83ff) (w 0x148210bc4710a41 0x28c12f42198c7e 0x88e05184928443 0xe0a113c5910a41)) (q (w 0xe3c0bf42458146 0x93e1cd852082ff 0x14e212fc0a305d9 0x28c0cf426f8146) (w 0x9d62c98520833f 0x188213dc3730a41 0x28c245427d8146 0x30e0618520850f))) (q (q (w 0x282148c3c70a41 0x28c0e640a18146 0xa5e05183a8839b 0xd4a14dc0a30bad) (w 0x28c247429f8146 0xac6051849c854b 0x6e2159c30d0a41 0xe3c05541b98146)) (q (w 0xaee1c783328157 0x16a2108c2110a41 0x28c2d242d38146 0x1ce051807285ab) (w 0x5f216dc0a30919 0x294290417d8146 0xe3c0518046814b 0x32e05180ca808f)))) (q (q (q (w 0x2b201ec03d0a41 0x28c2b040ad8146 0xb96000831c8147 0xa32176c55909f5) (w 0xbbe03b83fd0956 0xbde0db83230ca9 0x6dc2378641069d 0x1464167852285f3)) (q (w 0x21c04181d485f7 0xc1619c84028107 0x133a185c07d0949 0x3cc27184a502ce) (w 0x133a079c0f901ee 0x13a417f80db81b6 0x13a2079c4b901e6 0x3de07080dd0616))) (q (q (w 0x3ac27440f381e6 0x3e607984cf05fe 0xc2e334816709c5 0x133c17f80f9094a) (w 0x1f418540f381e6 0x3e407b84ce81f3 0x3dc06d84b881ef 0x7bc13083d281b7)) (q (w 0x13a42718001090a 0x12e406d80e701ca 0x36e07980d901ee 0x42e880a704a5) (w 0x12e427482e50402 0xfc07180eb03de 0x36c25280f301b2 0xfc06e84ce807f))))) (q (q (q (q (w 0xad201fc0db094a 0xa2c17240a782de 0x37617f82e481b7 0x40405c82fd01b5) (w 0x58409980168173 0x3ae2bc852481c7 0x5b2079c3410521 0x5c427a40f7859e)) (q (w 0xa7415681fc81f3 0x7f610f821282df 0x5e2084c1350211 0xb1403b41358352) (w 0x4a6138812882f3 0x8920dcc1a10371 0x142a100c1a9059e 0xa8a051c5030146))) (q (q (w 0x5e4153807108a6 0xc402a82150536 0xb8a038c07b03e2 0x37c04d80a10a7e) (w 0x37e07482868143 0x17fa074c46903c5 0x171414f421383be 0x56406f421f8696)) (q (w 0x94e13f82c081bf 0x216042820b0979 0xfb2105c29b0c9d 0x142427684b301f6) (w 0x92c1ac40fb8a76 0x15ac05283270456 0x8441598219044e 0x6e416a40a5823e)))) (q (q (q (w 0xb4408541b987ba 0x17c421785de8217 0xac412b81f88433 0x61408c83f2844f) (w 0x8ae04d85e3031e 0xbc2125c3230a69 0x57414c4257860e 0xa2e000866e84c3)) (q (w 0xa2148c0010855 0x40a240c18182 0x9160598244828b 0xf3403c83370501) (w 0x3a420142818762 0x1dc1c885dc81d3 0x6ac04882db035a 0x874121827e8357))) (q (q (w 0x6440188011035b 0x39c04685df0216 0xb041fe81d108be 0x23603b84570122) (w 0x342048c22700f5 0x8d409640e7881a 0x4b6019841a8217 0x89e10a82cf0389)) (q (w 0x832110c2150441 0x1144139825b047e 0x5742af423f80ee 0x364101815d82be) (w 0x134431d818884b7 0x7ac09e814b022a 0x76c2f782050342 0x57400c803f01b2)))))) (q (q (q (q (q (w 0x14a407084dc8297 0x4c61f9813082bb 0x63a0c4c0550c01 0x1ec21a804b057a) (w 0x2340e241eb83b2 0x8160b8818e811b 0x9ce28c82d10981 0x9ca003c11f000d)) (q (w 0x1c428d42738002 0x3fe07f819080e3 0x862046c08d09cd 0x93213fc2930a7e) (w 0x94a040c0810416 0x87400880310486 0x7c403d819108ae 0x2b428c80770562))) (q (q (w 0x6440d681f8815b 0x7c403d80310022 0x6b603b84570582 0x9cc04780010159) (w 0x143c0d682c2811f 0x6b603b829b08ae 0x6b428880910a49 0x23c000822c8123)) (q (w 0x23c00c808c811f 0x236000851904e6 0x1302047c01904c1 0xdc110408d811a) (w 0xafc2fe805301a6 0x11542b883bd04ee 0x6440fc80990aa2 0xa6c0ec81e3036e)))) (q (q (q (w 0x4242be4037842a 0xa1c13381530c62 0x48421181a107de 0x2b404381d5029e) (w 0x1e204cc2fb0612 0xf740de8121002a 0x109200ac099011a 0x63a04cc11d07e6)) (q (w 0x139c1f7811501f2 0x1ec02581d9086a 0x2c4025860901f3 0x75400a81f100f6) (w 0x16da00ac549002a 0x812084c47904ca 0xef411b411d8136 0x53e11e8279042a))) (q (q (w 0x6b600a818308f9 0x16ea102c0150a35 0xb8414a420b802a 0x14742018281066e) (w 0x82c0de8079022a 0xf740d681e308d2 0x816102808d02c2 0x5340a382630715)) (q (w 0xc240b08133051e 0x18941064147840a 0x4fc09e838b04e2 0x51c00a8161002e) (w 0x10bc03d413f8a32 0x34603b83fd01a2 0xde04d803709c9 0x51e288822f0a61))))) (q (q (q (q (w 0xcdc08a80e90a39 0xbec0de85fb00f2 0x146c04683dd058e 0xc1203cc015035a) (w 0x147c07b8489030a 0xc8c0b781fd040e 0x90c0f184690a3a 0x11a074c19103f2)) (q (w 0xae407a839f02d6 0x3a429180f5837a 0x146c03c80ad010e 0x540d6813f011a) (w 0x11c0b5856c80f3 0x11142d1839f03d2 0xb1c1678005037a 0x11e099808d07ba))) (q (q (w 0x146c07480f50009 0x4cc02380ad010e 0x4fc046830900f2 0x11e28c81ad002a) (w 0x8d412e8055088d 0x9e40a783bd012a 0x1e611e82150a7a 0xc404ac1810bf9)) (q (w 0x47408c83970812 0x139c0b885f10bbe 0x74428e832309ea 0x76421a807707fa) (w 0x147c28d81ed08fe 0x540d6813f008e 0x3a614181f8802b 0x4fc28f8015059a)))) (q (q (q (w 0xdc0a340158a32 0x26c06840378122 0x1524023801509ce 0x11e11480158002) (w 0x2460468065095d 0x5400c81d501f1 0x52c12d4047808e 0x400a8519008e)) (q (w 0x11e0ea81f0802b 0x11a068c13d002d 0x6a405040f58052 0x28627384d50a46) (w 0xfbc131816106b5 0x21c17740f98242 0xb3c11281a10846 0x45628084dd09be))) (q (q (w 0x45409ec1df0371 0x10fc04380e6822b 0x14a40ef81bb033e 0x13d407c811509ae) (w 0x21e28080290612 0xdc409d8175048d 0x48404381bd0c6e 0x3d400a8309011a)) (q (w 0x39e167825e810f 0x4f426c84dd09be 0x135a07cc029002a 0x13d42dd80f9027a) (w 0x5405240f98052 0x3d404680f9037a 0x20a043c501010e 0x174004807b02ea))))))) (q (q (q (q (q (q (w 0x541f786110096 0x97c28f405d8242 0x146428d852305f6 0x54184805d0b76) (w 0x2340de80a48107 0xc2402e8083002a 0x20e0d4813680bb 0x139c0ea84f50a46)) (q (w 0x13ba052c05d0a02 0x3ca07cc4eb04be 0x844181830105d2 0x21c0528015011a) (w 0x9ec193824e81e7 0xa6208ac015023e 0x3cc08a411f82be 0x1524043805d014a))) (q (q (w 0x17400c80f480bb 0x21e02e808d00ca 0x3640488043003d 0x163a021c05d010e) (w 0x18440e083ef013a 0x17600a808d0242 0xe2403a81110055 0x53432c809f05d6)) (q (w 0x7a40918475004e 0xc2402e81c30266 0x9d2013c08d0086 0x5409981e70246) (w 0x9e0218309004e 0x9c003c015000d 0x42419340278086 0x4cc00a803d042e)))) (q (q (q (w 0x50431c80be802b 0x540018017004a 0x9c02183090266 0x32406380a8804b) (w 0x79c046830307aa 0x70c00482470036 0x2f40f386390cb2 0xc2400a80170286)) (q (w 0x10c01380250266 0x10c1148043000e 0x15bc11380ea800f 0x600080068013) (w 0x5dc0694007834e 0x17aa00ac07707fa 0x75409b40178002 0x13d42f584e70352))) (q (q (w 0x42a485010a46 0x96000819a8037 0x9e2ad80590c91 0x163407280590981) (w 0x4da015c0010a02 0x5c27381a9004e 0x148c01581d90886 0x400d84f50a02)) (q (w 0x9e00083de8037 0x8e02981570045 0x1464015c20109cd 0x6c00b85230a3e) (w 0xa2c03e80a6807b 0xd7403984ad020a 0xa417f83d507a6 0x147c0dd801503b6))))) (q (q (q (q (w 0x74423b81d90886 0x1f425640158002 0x6a40c580df0c92 0x76421a801509ce) (w 0x143427a85230a3e 0x158a00ac01b007a 0x147a021c159050a 0x15fc260405381be)) (q (w 0x83c0508199020a 0x14c256805b0ace 0x13d429184e70352 0x5412a8017007a) (w 0x152400ac0010036 0x14407e84c08037 0x5401ec0e50b1a 0x21200ac0010036))) (q (q (w 0x140200dc0d90aea 0x95a00ac025002a 0x55c0e5405185fe 0x4da029c28900f6) (w 0x1f425140598136 0x1ce04d808280bb 0x7c203ac09701a9 0xfd203ec07b0312)) (q (w 0x1f603e80970126 0x1be018806f00ad 0x400a826f0a31 0x77c122408389ce) (w 0x2360c18248810f 0x24600080ef09f9 0x244087819501fd 0x24600a84fd09ee)))) (q (q (q (w 0x24404180730a45 0x20e00080ee80e7 0x8f41a182d704b1 0x16ea048c279045e) (w 0x134069409d802a 0x22c04480cb07e6 0x44c1f8815b009e 0xdf4066817a809b)) (q (w 0xce40d781b303ea 0x6d426484c5009f 0x2ac080818c8113 0x27e00084d90117) (w 0x27c045804f05d9 0x13e000834b0112 0x136426282ff0291 0xbb401084b68113))) (q (q (w 0x132419f804c8043 0xf4c1cf860d024a 0x10fc044802105fe 0x1dc1fe81d1090e) (w 0xa1c0ee81df03b6 0xbb406f805c8043 0x40430f80ae8113 0x13c010808905fe)) (q (w 0x40e8847703be 0x21c09686648043 0x4a2027c07707fa 0x7dc18f809f86ba) (w 0xec17f828b020a 0xce40ac84a1009e 0x74423b84c9098a 0x40d981b5035e)))))) (q (q (q (q (q (w 0x13740ac805c809f 0x340b9813080bb 0xb8c33282130066 0xffc03b83fd010e) (w 0x22c02e408783b2 0xb54111804f010e 0x274291834b0042 0x427a8073002a)) (q (w 0xf6416580688043 0x44c17f835d06be 0x1324262803b06fa 0x4c08d403b898e) (w 0xc1420c85e10027 0x150c26d804f8646 0x6a40f1846905da 0xce40bd40698366))) (q (q (w 0xa44138851b0a3e 0x6cc0fa803b00d2 0x76c0e88477036a 0xcba01dc1dd03be) (w 0xc1419184190026 0x150c26d833902ae 0x414024401385da 0x12cc0aa804c8093)) (q (w 0x12c2026c4c90092 0x27c1ec40498092 0x1834163839f0636 0x37c024833902da) (w 0x180c00982ff009a 0x7442438477087e 0x11a41fc807707fa 0x7740ef81db03c6)))) (q (q (q (w 0x4e000803b050e 0x146c163816d0a3d 0x22417f8101063a 0x40ef803b0026) (w 0x132402784c48027 0x5cc0e6403b898e 0xffc02e80b30426 0xb540d981af03b2)) (q (w 0x9440fb40498446 0x514148831d05be 0xec02482ff0202 0x4d40d781b50366) (w 0x13d4010801305aa 0x10fc04e852300e6 0x540f1846903a2 0x28a009c5010002))) (q (q (w 0x45c2b4402184e2 0x7740e480970cb6 0x10fc0d48135026e 0xee0f183f903a2) (w 0x146c01d800709cd 0x4c00a84f50a46 0x8e01182888077 0xec0098007008d)) (q (w 0x4e2a480078a02 0x4009803d000d 0x14400d40078a02 0x1a009c58d01b2) (w 0x167200dc0010b3a 0x8fc17a403b8002 0x1f415580cf08b6 0x2dc0fc820d00a6))))) (q (q (q (q (w 0x1d201ec0c109ce 0x4216404980aa 0x34a027c007009b 0x147c0248023007a) (w 0xff4330850d09ce 0x6c04684f500ee 0x7540384023809e 0x8c0788006807b)) (q (w 0xa8411540238002 0xc8c08582b7072e 0x1434273851d02e2 0x12041fc84f50a36) (w 0x6c154846d03c6 0x1432011c023009e 0x13c00d8023007a 0x4078401b8a32))) (q (q (w 0xf609380988047 0x18c14681670959 0x26c03b83fd04fa 0x13e00c84e68093) (w 0xf40c740498092 0x12ec0b8818b016a 0x65c16380110356 0x115c08380b901b6)) (q (w 0xc40f183f900ee 0x4600085230052 0x4428c82cf0159 0xcb403d81f10a46) (w 0x42ce809b0092 0x46000819b009e 0x13d40c581a10a29 0xfc04d81e307f2)))) (q (q (q (w 0xb2008c0110032 0x440cd402d837e 0xc8c10840118002 0x183420f852306c2) (w 0xe7c1ae81a10676 0xaac1e983d502fa 0xa1408183a105e6 0xa40f78163095a)) (q (w 0x117c059851b0a3e 0x11b40e8848708ee 0x136201ec01103da 0xf42ef404980ca) (w 0x1474027807707fa 0x1240c9403d8a32 0x14540f9802c8093 0xb40d884de805b))) (q (q (w 0x38428a81a101ee 0x3642c4815c80a3 0x1464070804900a2 0x23a01ec011007a) (w 0x3a201ec03d0022 0x26c0f5404985b2 0x19a027c04f02e2 0x400c816501e2)) (q (w 0x13e01e804f0022 0x640b280d10405 0x13c01e80d90022 0x12c00f401189ea) (w 0x36401f809b054a 0x4619e8010803f 0x139c0088029005d 0x3642c540118032)))))))) (q (q (q (q (q (q (w 0x1fc06140118022 0x4134401983fe 0xbe000826c8053 0x82201ec0010909) (w 0x407e404f8002 0x14e00085a680a3 0xa6a000c0010089 0x3742c64045858e)) (q (w 0x44003405581b2 0x18e008850080bb 0x17c42f1811900dd 0x13e427d80df0bbe) (w 0x180c0ec84350aa2 0x9540ec84350c9a 0x474007865a80cb 0x13d4007c5df0be2))) (q (q (w 0x18c03281a50346 0x8c0ec84350aa2 0x4400d406580ba 0x146200dc06500c6) (w 0x6e00d806301da 0x154402c81a3001d 0x1640d281d9086a 0x194a007c06309ea)) (q (w 0xb9c16e8085007a 0x44007803d80aa 0x174011801b00ba 0x95411c819c8037) (w 0x1560c1805d0036 0x15602a802300b9 0x60c02a82490035 0x5400dc05d0046)))) (q (q (q (w 0xec00d40158022 0x15240074015802a 0x244297401b8022 0x149c29a85370a26) (w 0xee0e8847708be 0x1a02ac24b0a61 0x3c00d8011007a 0x1c0c38018800f)) (q (w 0x3c0128326801f 0x139c003801500ba 0x1c026805c800f 0x14c027821a800f) (w 0x461578210801f 0x1a00ac1c7000d 0x5a413f40198452 0x6e00381f309da))) (q (q (w 0x8c410780210051 0x142c2e2821f0176 0x860db846b0a0e 0xa7c12081e106c5) (w 0x15423082f7026a 0x14c429d84dd0a6a 0x11ac0e8843f09da 0x4e40034029836e)) (q (w 0x13e0628006807b 0x1a02ac1d3000d 0x4cc003405983ae 0x18e0f2800680bb) (w 0x1a032c151000d 0x73c003406783d2 0x1be23a800680d3 0x4ba038c1fb000d))))) (q (q (q (q (w 0x8ec0034015802a 0x1d6304800680e7 0x1a03ec5bf000d 0x1964003407f8746) (w 0x21e0bf8006810b 0x1a044c335000d 0xaec003408b8526 0xe601c8006811b)) (q (w 0x1a001c003000d 0x38c0034005800a 0x1e10c8006812f 0x138c27682d30949) (w 0x2762ef84ec8133 0x14a00ac0330029 0x17c1fb8033803a 0x140409a84e6813f))) (q (q (w 0x2860ec844303b6 0x212033c06700b1 0x152429180190142 0x6c28440858032) (w 0x1f40a9809e8037 0xac276802907da 0x148c01e812b0006 0x21409580190042)) (q (w 0x26c07c4021807a 0x27403581f1059e 0x7642a880b103e2 0x2010c021010a) (w 0x71406b820f0096 0x1544167803d0136 0xfc058852303b2 0x21a000c0850042)))) (q (q (q (w 0x284043402180c6 0x860008021000a 0x3ec0fc829704d5 0x74017811f04e2) (w 0x54c027824700be 0x11dc044805500de 0x1400181d10142 0x760008021011e)) (q (w 0x13c123805f0065 0x64050805500de 0x140018021003a 0x47c2af40018002) (w 0x57c04f40058032 0x1400c855f00fe 0x604280030002 0x190c1cf82f307ad))) (q (q (w 0x121c1ba8377024a 0xfb40d4835d03a2 0x139c28f8523000b 0x6401d82f90a02) (w 0x214095803d00d2 0x104039401d8002 0x7600e808c8043 0xe340d4809109d5)) (q (w 0x110c1a585010116 0x74423b845f03b2 0x154400384ee8053 0xa400d400783b2) (w 0x1e00080070032 0xe7402b82330829 0xd44112803505ae 0x11bc00281a90126)))))) (q (q (q (q (w 0x7440218049036e 0x340498015001a 0x1407384ea800b 0x7642a881f101a6) (w 0x27401d80a10a02 0x6429181d90aa2 0x2c4003801d0002 0x240864005810a)) (q (w 0x4002803f0032 0x26c04c40018a32 0x76c025805b00f6 0x1601e805900ea) (w 0x14003c0b1008d 0x25428f40058032 0x27c107815302f2 0xb3400780530016))) (q (q (w 0x17c4056804b0062 0x7642a881d10136 0x14023800309ce 0x1c403940038046) (w 0x9c01185b30042 0x147c03c851a800b 0xdc16682c90a1a 0x1dc22f845108ae)) (q (w 0x42004c00303a2 0x240ff80c300ca 0x40018005064e 0xc01685488007) (w 0x604b85190002 0x428c80830a45 0x19a000c001009a 0x16003800380ba)))) (q (q (w 0x1400080190025 0x1441638080800f 0x11417240098516 0x24232806d00c2) (w 0x163401f80d90136 0x2c400f80048013 0x1400380090006 0xe400040038002)) (w 0x17404640018006 0x400b8001004a 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2451797 : (runProg 5 (evenMask 217) (s2451797,get4 s2451797 0) p2451797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u87 := (R (R (R Z4024 u23 23) u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1655 u95 95) u128 128),Z3341,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z460,Z2026,Z3837,Z460⟩,⟨Z816,(R u126 Z2374 126),(R (R Z4069 u45 45) u109 109),Z816⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z2884 u55 55),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z158,(R u98 Z1826 98),Z3496,Z158⟩,⟨Z587,(R u43 Z2080 43),Z3895,Z587⟩,⟨(R u87 Z961 87),(R Z2486 u128 128),(R (R Z4130 u45 45) u109 109),(R u87 Z961 87)⟩,⟨Z1394,Z2968,Z1394,Z1394⟩⟩,⟨⟨(R u65 Z237 65),(R u34 Z1911 34),Z3618,(R u65 Z237 65)⟩,⟨Z671,(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3930 u45 45) u109 109),Z671⟩,⟨(R u86 (R u82 Z1113 82) 86),Z2681,(R u86 (R u82 Z1113 82) 86),(R u86 (R u82 Z1113 82) 86)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z3094 u59 59),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩⟩,⟨⟨(R Z348 u79 79),Z1991,Z3760,(R Z348 u79 79)⟩,⟨(R u15 Z781 15),Z2265,Z4034,(R u15 Z781 15)⟩,⟨(R u87 (R u86 Z1212 86) 87),(R (R (R Z2778 u22 22) u50 50) u62 62),(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z1512,(R u63 Z3269 63),Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1735 98),Z3445,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u15 Z513 15),Z2040,Z3860,(R u15 Z513 15)⟩,⟨Z821,(R (R (R Z2430 u79 79) u107 107) u109 109),Z4075,Z821⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2907 u119 119) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),(R u98 Z1838 98),Z3521,(R (R Z188 u66 66) u84 84)⟩,⟨Z612,(R u34 Z2122 34),Z3903,Z612⟩,⟨(R u18 Z985 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4137,(R u18 Z985 18)⟩,⟨Z1401,(R u126 Z3003 126),Z1401,Z1401⟩⟩,⟨⟨(R u86 Z287 86),(R u98 Z1932 98),Z3635,(R u86 Z287 86)⟩,⟨Z704,(R u43 Z2224 43),Z3936,Z704⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z2697 u84 84) u114 114),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1453,(R Z3119 u128 128),Z1453,Z1453⟩⟩,⟨⟨Z404,(R Z2005 u119 119),Z3787,Z404⟩,⟨(R u15 Z785 15),Z2269,Z4041,(R u15 Z785 15)⟩,⟨(R u86 Z1223 86),(R u126 (R u86 Z2788 86) 126),(R u86 Z1223 86),(R u86 Z1223 86)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R u63 Z3273 63),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u43 Z1751 43),Z3463,(R u1 Z101 1)⟩,⟨(R u43 Z522 43),Z2046,Z3875,(R u43 Z522 43)⟩,⟨(R Z827 u79 79),(R Z2460 u47 47),Z4108,(R Z827 u79 79)⟩,⟨Z1369,Z2922,Z1369,Z1369⟩⟩,⟨⟨(R u1 Z205 1),Z1852,Z3575,(R u1 Z205 1)⟩,⟨Z618,(R u98 Z2151 98),Z3912,Z618⟩,⟨(R (R (R Z1046 u17 17) u22 22) u23 23),(R (R Z2616 u55 55) u59 59),Z4154,(R (R (R Z1046 u17 17) u22 22) u23 23)⟩,⟨Z1410,(R u127 Z3051 127),Z1410,Z1410⟩⟩,⟨⟨(R u15 Z309 15),(R u98 Z1943 98),Z3686,(R u15 Z309 15)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u43 Z2230 43),Z3945,(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R Z2724 u55 55) u61 61),(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨(R Z1494 u95 95),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u1 Z424 1),Z2011,Z3813,(R u1 Z424 1)⟩,⟨Z789,(R Z2274 u107 107),Z4050,Z789⟩,⟨Z1248,(R u86 Z2795 86),Z1248,Z1248⟩,⟨(R u126 (R u86 Z1546 86) 126),Z3321,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1794 u97 97) u107 107),Z3488,(R u65 Z127 65)⟩,⟨(R u43 (R u15 Z530 15) 43),Z2054,Z3883,(R u43 (R u15 Z530 15) 43)⟩,⟨Z937,Z2470,(R (R Z4124 u45 45) u109 109),Z937⟩,⟨(R Z1389 u95 95),(R Z2959 u125 125),(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R u65 Z221 65),Z1881,Z3591,(R u65 Z221 65)⟩,⟨(R Z643 u45 45),(R u98 Z2160 98),Z3923,(R Z643 u45 45)⟩,⟨(R u87 Z1064 87),Z2652,Z4162,(R u87 Z1064 87)⟩,⟨Z1426,Z3071,Z1426,Z1426⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1979 u47 47) u55 55),Z3745,(R u87 Z332 87)⟩,⟨Z777,Z2240,Z3955,Z777⟩,⟨Z1202,(R (R Z2750 u119 119) u125 125),Z1202,Z1202⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R u126 Z3229 126) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z2019,Z3829,(R u65 Z446 65)⟩,⟨Z796,Z2368,Z4059,Z796⟩,⟨Z1277,Z2878,Z1277,Z1277⟩,⟨(R Z1629 u31 31),Z3333,(R Z1629 u31 31),(R Z1629 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1656 u95 95) u128 128),Z3385,(R u65 Z24 65)⟩,⟨Z472,Z2028,Z3848,Z472⟩,⟨Z817,(R u126 Z2375 126),Z4070,Z817⟩,⟨(R u18 Z1299 18),Z2897,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z159,(R u98 Z1828 98),Z3500,Z159⟩,⟨Z588,(R (R Z2089 u33 33) u45 45),Z3896,Z588⟩,⟨(R u87 Z962 87),Z2499,(R (R Z4131 u45 45) u109 109),(R u87 Z962 87)⟩,⟨Z1395,Z2969,Z1395,Z1395⟩⟩,⟨⟨(R u65 Z238 65),(R u34 Z1916 34),Z3619,(R u65 Z238 65)⟩,⟨Z679,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3931,Z679⟩,⟨(R u86 (R u82 Z1115 82) 86),Z2690,(R u86 (R u82 Z1115 82) 86),(R u86 (R u82 Z1115 82) 86)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z3096 u59 59),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩⟩,⟨⟨Z353,Z1993,Z3762,Z353⟩,⟨(R u15 Z782 15),Z2266,Z4035,(R u15 Z782 15)⟩,⟨(R u87 Z1216 87),(R (R (R Z2779 u22 22) u50 50) u62 62),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨(R u86 Z1528 86),(R u63 Z3270 63),(R u86 Z1528 86),(R u86 Z1528 86)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1736 98),Z3452,Z88⟩,⟨(R u15 Z517 15),Z2042,Z3861,(R u15 Z517 15)⟩,⟨Z822,Z2435,Z4077,Z822⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2909 u119 119) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1839 98),Z3524,(R (R Z190 u66 66) u84 84)⟩,⟨Z614,(R u34 Z2128 34),Z3906,Z614⟩,⟨Z1023,(R (R (R Z2539 u81 81) u97 97) u114 114),Z4138,Z1023⟩,⟨Z1404,(R (R Z3015 u90 90) u114 114),Z1404,Z1404⟩⟩,⟨⟨Z300,(R u98 Z1936 98),Z3639,Z300⟩,⟨Z721,(R u43 Z2226 43),Z3937,Z721⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2700,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z3120 u128 128),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z405,(R Z2008 u119 119),Z3789,Z405⟩,⟨(R u15 Z786 15),(R Z2271 u107 107),Z4044,(R u15 Z786 15)⟩,⟨Z1235,(R u86 Z2789 86),Z1235,Z1235⟩,⟨(R u86 Z1540 86),(R u63 Z3274 63),(R u86 Z1540 86),(R u86 Z1540 86)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u43 Z1754 43),Z3464,(R u1 Z104 1)⟩,⟨(R u15 Z524 15),Z2047,Z3880,(R u15 Z524 15)⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50),Z2462,Z4109,(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u22 22) u50 50)⟩,⟨Z1370,(R (R Z2933 u59 59) u61 61),Z1370,Z1370⟩⟩,⟨⟨(R u1 Z206 1),Z1855,Z3578,(R u1 Z206 1)⟩,⟨(R u15 Z621 15),(R u98 Z2154 98),Z3914,(R u15 Z621 15)⟩,⟨(R u87 (R u86 Z1051 86) 87),(R Z2642 u119 119),Z4156,(R u87 (R u86 Z1051 86) 87)⟩,⟨Z1412,(R u127 Z3055 127),Z1412,Z1412⟩⟩,⟨⟨(R u15 Z315 15),(R u98 Z1944 98),Z3706,(R u15 Z315 15)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u43 Z2231 43),Z3946,(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1182,(R (R Z2726 u55 55) u61 61),Z1182,Z1182⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z434 65),Z2013,Z3816,(R u65 Z434 65)⟩,⟨Z790,Z2329,Z4053,Z790⟩,⟨Z1254,(R u126 (R u86 Z2799 86) 126),Z1254,Z1254⟩,⟨Z1606,Z3325,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1796 u97 97) u107 107),Z3489,(R u65 Z128 65)⟩,⟨(R u43 (R u15 Z531 15) 43),Z2055,Z3884,(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R Z938 u17 17) u23 23),(R Z2482 u128 128),(R (R Z4127 u45 45) u109 109),(R (R Z938 u17 17) u23 23)⟩,⟨(R Z1390 u95 95),(R Z2960 u125 125),(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1900 u97 97) u109 109),Z3596,(R u65 Z231 65)⟩,⟨Z650,(R u98 Z2163 98),Z3924,Z650⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2653,Z4163,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1427,Z3091,Z1427,Z1427⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z1982 u47 47) u55 55),Z3749,(R u87 Z336 87)⟩,⟨(R u15 Z778 15),Z2242,Z3956,(R u15 Z778 15)⟩,⟨(R (R Z1205 u22 22) u23 23),(R (R Z2752 u119 119) u125 125),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z1500,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z1500,Z1500⟩⟩,⟨⟨(R u65 Z449 65),Z2020,Z3830,(R u65 Z449 65)⟩,⟨Z797,(R u126 Z2369 126),Z4061,Z797⟩,⟨Z1280,(R Z2880 u55 55),Z1280,Z1280⟩,⟨(R Z1630 u31 31),Z3335,(R Z1630 u31 31),(R Z1630 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1657 u95 95) u128 128),Z3395,(R u65 Z25 65)⟩,⟨(R (R Z510 u66 66) u90 90),Z2031,Z3854,(R (R Z510 u66 66) u90 90)⟩,⟨Z818,(R Z2377 u109 109),Z4073,Z818⟩,⟨(R u18 Z1303 18),Z2904,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z172,(R u98 Z1836 98),Z3505,Z172⟩,⟨Z590,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3901,Z590⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z2512 u17 17) u33 33) u50 50),Z4135,(R (R Z967 u81 81) u84 84)⟩,⟨Z1399,(R (R Z2990 u50 50) u62 62),Z1399,Z1399⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1917 34),Z3620,(R u65 Z239 65)⟩,⟨Z693,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3934,Z693⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z2695 u84 84) u114 114),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R (R Z1444 u84 84) u90 90),Z3101,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩⟩,⟨⟨Z366,Z1999,Z3763,Z366⟩,⟨(R u15 Z783 15),Z2267,Z4038,(R u15 Z783 15)⟩,⟨(R u87 Z1217 87),(R u126 Z2781 126),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u126 Z1530 126),(R u63 Z3271 63),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3460,(R u1 Z99 1)⟩,⟨(R u15 Z518 15),Z2043,Z3866,(R u15 Z518 15)⟩,⟨Z823,(R Z2458 u47 47),(R (R Z4104 u45 45) u109 109),Z823⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z194,(R u98 Z1840 98),Z3546,Z194⟩,⟨Z616,(R u34 Z2134 34),(R (R Z3908 u45 45) u109 109),Z616⟩,⟨Z1043,Z2594,Z4139,Z1043⟩,⟨Z1406,(R u127 Z3045 127),Z1406,Z1406⟩⟩,⟨⟨(R u15 Z302 15),(R u98 Z1937 98),Z3670,(R u15 Z302 15)⟩,⟨Z723,(R u43 Z2228 43),Z3938,Z723⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R Z2721 u55 55) u61 61),(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z3122 u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z417 1),(R Z2009 u119 119),Z3803,(R u1 Z417 1)⟩,⟨(R u15 Z787 15),(R Z2272 u107 107),Z4046,(R u15 Z787 15)⟩,⟨Z1236,(R u126 Z2793 126),Z1236,Z1236⟩,⟨(R u126 (R u86 Z1541 86) 126),Z3317,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u43 Z1763 43),Z3465,(R u65 Z125 65)⟩,⟨(R u43 (R u15 Z525 15) 43),Z2051,Z3881,(R u43 (R u15 Z525 15) 43)⟩,⟨Z917,Z2463,Z4110,Z917⟩,⟨Z1371,(R (R Z2934 u59 59) u61 61),Z1371,Z1371⟩⟩,⟨⟨(R u1 Z207 1),Z1868,Z3579,(R u1 Z207 1)⟩,⟨(R u15 Z630 15),(R u98 Z2157 98),Z3916,(R u15 Z630 15)⟩,⟨(R u87 (R u86 Z1053 86) 87),(R Z2646 u119 119),Z4158,(R u87 (R u86 Z1053 86) 87)⟩,⟨Z1413,(R u127 Z3057 127),Z1413,Z1413⟩⟩,⟨⟨(R u15 Z318 15),Z1958,Z3719,(R u15 Z318 15)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u43 Z2233 43),(R (R Z3951 u45 45) u109 109),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1199,(R (R Z2747 u119 119) u125 125),Z1199,Z1199⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z437 65),Z2015,Z3817,(R u65 Z437 65)⟩,⟨Z791,(R (R Z2354 u45 45) u62 62),(R (R Z4055 u45 45) u109 109),Z791⟩,⟨Z1273,Z2872,Z1273,Z1273⟩,⟨Z1617,Z3327,Z1617,Z1617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u34 Z1800 34),Z3491,(R u65 Z130 65)⟩,⟨Z541,(R u43 Z2067 43),Z3885,Z541⟩,⟨(R (R Z940 u17 17) u23 23),(R Z2484 u128 128),(R (R Z4128 u45 45) u109 109),(R (R Z940 u17 17) u23 23)⟩,⟨(R Z1392 u95 95),(R Z2964 u125 125),(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1903 u97 97) u109 109),Z3613,(R u65 Z232 65)⟩,⟨Z652,(R u43 Z2179 43),Z3925,Z652⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2655,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1430,(R Z3092 u59 59),Z1430,Z1430⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z1983 u47 47) u55 55),Z3756,(R u87 Z342 87)⟩,⟨(R u15 Z779 15),Z2261,Z3957,(R u15 Z779 15)⟩,⟨(R u87 (R u86 Z1210 86) 87),Z2753,(R u87 (R u86 Z1210 86) 87),(R u87 (R u86 Z1210 86) 87)⟩,⟨Z1501,(R u127 Z3258 127),Z1501,Z1501⟩⟩,⟨⟨(R u65 Z450 65),Z2021,Z3831,(R u65 Z450 65)⟩,⟨Z814,Z2370,Z4063,Z814⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2881 u55 55),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z1631 u31 31),Z3337,(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3434,(R u65 Z28 65)⟩,⟨Z512,Z2039,Z3858,Z512⟩,⟨Z819,(R u127 Z2416 127),Z4074,Z819⟩,⟨Z1341,(R (R Z2906 u119 119) u128 128),Z1341,Z1341⟩⟩,⟨⟨Z185,(R u98 Z1837 98),Z3517,Z185⟩,⟨Z607,(R u34 Z2119 34),Z3902,Z607⟩,⟨(R u18 Z972 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4136,(R u18 Z972 18)⟩,⟨Z1400,(R u126 Z2992 126),Z1400,Z1400⟩⟩,⟨⟨Z249,(R u34 Z1922 34),Z3632,Z249⟩,⟨Z701,Z2223,Z3935,Z701⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R Z2696 u84 84) u114 114),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1447,(R Z3118 u128 128),Z1447,Z1447⟩⟩,⟨⟨Z377,Z2002,Z3773,Z377⟩,⟨(R u15 Z784 15),Z2268,(R (R Z4040 u45 45) u109 109),(R u15 Z784 15)⟩,⟨(R u86 Z1222 86),(R u126 Z2787 126),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u86 Z1534 86),(R u63 Z3272 63),(R u86 Z1534 86),(R u86 Z1534 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1746,Z3462,(R u1 Z100 1)⟩,⟨(R u43 (R u15 Z519 15) 43),Z2045,Z3868,(R u43 (R u15 Z519 15) 43)⟩,⟨(R Z825 u79 79),(R Z2459 u47 47),Z4105,(R Z825 u79 79)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2912,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z199 1),Z1850,Z3574,(R u1 Z199 1)⟩,⟨Z617,(R u98 Z2148 98),Z3909,Z617⟩,⟨(R (R (R Z1044 u17 17) u22 22) u23 23),(R (R Z2615 u55 55) u59 59),Z4153,(R (R (R Z1044 u17 17) u22 22) u23 23)⟩,⟨Z1407,(R u127 Z3049 127),Z1407,Z1407⟩⟩,⟨⟨(R u15 Z305 15),(R u98 Z1942 98),Z3684,(R u15 Z305 15)⟩,⟨(R u15 Z735 15),(R u43 Z2229 43),Z3944,(R u15 Z735 15)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1481,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1481,Z1481⟩⟩,⟨⟨(R u1 Z423 1),(R Z2010 u119 119),Z3806,(R u1 Z423 1)⟩,⟨Z788,(R Z2273 u107 107),Z4048,Z788⟩,⟨Z1247,(R u126 (R u86 Z2794 86) 126),Z1247,Z1247⟩,⟨(R u126 Z1542 126),Z3318,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u43 Z1764 43),Z3467,(R u65 Z126 65)⟩,⟨(R u15 Z529 15),Z2052,Z3882,(R u15 Z529 15)⟩,⟨Z926,Z2465,Z4112,Z926⟩,⟨Z1381,(R (R Z2938 u59 59) u61 61),Z1381,Z1381⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1877 u33 33) u45 45),Z3589,(R u1 Z212 1)⟩,⟨(R u15 Z632 15),(R u98 Z2158 98),Z3918,(R u15 Z632 15)⟩,⟨(R u87 Z1063 87),Z2647,Z4160,(R u87 Z1063 87)⟩,⟨Z1414,(R u127 Z3062 127),Z1414,Z1414⟩⟩,⟨⟨(R Z323 u23 23),Z1965,Z3722,(R Z323 u23 23)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2235,Z3952,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1200,(R (R Z2748 u119 119) u125 125),Z1200,Z1200⟩,⟨(R (R Z1497 u95 95) u125 125),(R u126 (R Z3228 u125 125) 126),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),Z2016,Z3826,(R u65 Z443 65)⟩,⟨Z795,(R u126 Z2367 126),Z4056,Z795⟩,⟨Z1274,Z2875,Z1274,Z1274⟩,⟨(R Z1628 u31 31),Z3328,(R Z1628 u31 31),(R Z1628 u31 31)⟩⟩⟩,⟨⟨⟨Z146,(R u34 Z1811 34),Z3495,Z146⟩,⟨(R (R Z564 u79 79) u107 107),(R u43 Z2068 43),Z3886,(R (R Z564 u79 79) u107 107)⟩,⟨(R u87 Z960 87),(R Z2485 u128 128),(R (R Z4129 u45 45) u109 109),(R u87 Z960 87)⟩,⟨(R Z1393 u95 95),Z2965,(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),(R u34 Z1910 34),Z3614,(R u65 Z233 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3928,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2656,(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1439,(R Z3093 u59 59),Z1439,Z1439⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z1984 u47 47) u55 55),Z3758,(R u87 Z345 87)⟩,⟨(R u15 Z780 15),Z2262,Z3959,(R u15 Z780 15)⟩,⟨(R u87 (R u86 Z1211 86) 87),Z2756,(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z1503,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z1503,Z1503⟩⟩,⟨⟨(R u65 Z452 65),Z2025,Z3835,(R u65 Z452 65)⟩,⟨Z815,(R u126 Z2371 126),Z4067,Z815⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2883 u55 55),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3339,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2451797 ok2451797)
