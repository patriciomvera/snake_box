import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2381883 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094124077) (lf 1925351) (lf 126455514972206)) (node (lf 117659959222406) (lf 99740291233316286277107722) (lf 3187075) (lf 133055940280416)) (node (lf 7046897705) (lf 48934106587207) (lf 3457359) (lf 7046897705)) (node (lf 100067639189666) (lf 53332287299617) (lf 95667175669776) (lf 100067639189666))) (node (node (lf 13356032135) (lf 12953551032) (lf 63228563054643) (lf 12885426234)) (node (lf 53330676293649) (lf 5436399631) (lf 3293461) (lf 53330676293649)) (node (lf 128654404575394) (lf 53332287348821) (lf 3514795) (lf 128654404575394)) (node (lf 1499191) (lf 1053968771944571042) (lf 11677319192) (lf 1499191))) (node (node (lf 3154255887) (lf 125358554317000) (lf 8121131093) (lf 15369502784)) (node (lf 1417379) (lf 5436448785) (lf 3309867) (lf 1417379)) (node (lf 25841409253391) (lf 123709622509769) (lf 3441009) (lf 25841409253391)) (node (lf 35737953558569) (lf 1612345848116297766) (lf 12214255651) (lf 35737953558569))) (node (node (lf 5570224147) (lf 7047094345) (lf 136904835801273) (lf 15369683030)) (node (lf 56628540137479) (lf 14363033811) (lf 3473723) (lf 56628540137479)) (node (lf 3288702993) (lf 6241869901) (lf 3539321) (lf 3288702993)) (node (lf 136902151184567) (lf 136904835915977) (lf 15436374118) (lf 136902151184567)))) (node (node (node (lf 1543626759) (lf 12953559213) (lf 7315726417) (lf 12214288438)) (node (lf 84628054252200188107210772) (lf 6241755211) (lf 3350935) (lf 15704342629)) (node (lf 15637815465) (lf 12617996333166656897094) (lf 3408215) (lf 15637815465)) (node (lf 7852171315) (lf 12986944728738332016672) (lf 9664225296) (lf 7852171315))) (node (node (lf 9740205152083120300038) (lf 581699) (lf 1666395090623021106) (lf 15033172026)) (node (lf 1335331) (lf 1504253957957566478) (lf 3211553) (lf 1335331)) (node (lf 4094009357) (lf 53332287348761) (lf 3359079) (lf 4094009357)) (node (lf 1396146674501828630) (lf 860261) (lf 548888) (lf 1396146674501828630))) (node (node (lf 11745239183) (lf 6912925767) (lf 136905641320629) (lf 136352327729216)) (node (lf 1876137) (lf 123709085556881) (lf 3506479) (lf 1876137)) (node (lf 1360112928808026126) (lf 1117012018962530504) (lf 3539313) (lf 1360112928808026126)) (node (lf 66524279136281) (lf 128108608643271) (lf 12885426211) (lf 66524279136281))) (node (node (lf 1237015) (lf 15638012103) (lf 1121530463204868280) (lf 136353804124246)) (node (lf 100617059360903) (lf 7852433491) (lf 3408193) (lf 100617059360903)) (node (lf 106114751783085) (lf 15101305037) (lf 3391869) (lf 106114751783085)) (node (lf 1116994424628740264) (lf 1630362445917470794) (lf 16241680498) (lf 1116994424628740264)))) (node (node (node (lf 4764917767) (lf 35738221944865) (lf 202317388120144) (lf 12214550582)) (node (lf 1810621) (lf 14832738507) (lf 3383707) (lf 16643981413)) (node (lf 58827026571307) (lf 119311441748119) (lf 3359067) (lf 58827026571307)) (node (lf 12416622771) (lf 15101296848) (lf 9664503824) (lf 12416622771))) (node (node (lf 5033517067) (lf 630857) (lf 134156727894226) (lf 15704342586)) (node (lf 811043) (lf 6510223437) (lf 3195173) (lf 811043)) (node (lf 12685025453) (lf 53332287332377) (lf 3309929) (lf 12685025453)) (node (lf 101717107859607) (lf 1908965) (lf 827416) (lf 101717107859607))) (node (node (lf 26940249612303) (lf 127008023060679) (lf 66528306077785) (lf 1876035)) (node (lf 1026919682631073954) (lf 50033618231379) (lf 3408183) (lf 1026919682631073954)) (node (lf 35737416622125) (lf 1558297154291458130) (lf 3342709) (lf 35737416622125)) (node (lf 35737953443865) (lf 1908841) (lf 737315) (lf 35737953443865))) (node (node (lf 47830433718279) (lf 15638143177) (lf 7852499005) (lf 15435874394)) (node (lf 8486285992611741450374) (lf 14564368595) (lf 3547567) (lf 8486285992611741450374)) (node (lf 106114751733905) (lf 794719) (lf 3383707) (lf 106114751733905)) (node (lf 172627352576050) (lf 15906726115) (lf 11677417518) (lf 172627352576050)))) (node (node (node (lf 11208351879) (lf 1441187618913386528) (lf 1990771) (lf 126456051843126)) (node (lf 1228942) (lf 15906611405) (lf 3326221) (lf 136354877866086)) (node (lf 58827831861259) (lf 972895731106496662) (lf 3375457) (lf 58827831861259)) (node (lf 12416622741) (lf 106993846205060452603936802) (lf 133050571571216) (lf 12416622741))) (node (node (lf 1171471) (lf 1876169) (lf 133605831098546) (lf 117660629778496)) (node (lf 1859747) (lf 794705) (lf 3162407) (lf 1859747)) (node (lf 15906349229) (lf 66526963769369) (lf 3457387) (lf 15906349229)) (node (lf 100617260679318) (lf 57731273482311) (lf 16241279000) (lf 100617260679318))) (node (node (lf 792713258540826760) (lf 1646665) (lf 1693419988130267192) (lf 16643981379)) (node (lf 56628540153895) (lf 63227757748243) (lf 3326265) (lf 56628540153895)) (node (lf 35737416622097) (lf 53332555817045) (lf 3424633) (lf 35737416622097)) (node (lf 94300641405253634983526424) (lf 66527500754985) (lf 1876003) (lf 94300641405253634983526424))) (node (node (lf 12282159239) (lf 7181279307) (lf 208914994659388) (lf 15033213024)) (node (lf 3825541159) (lf 16443449557) (lf 3162443) (lf 3825541159)) (node (lf 32439284424723) (lf 1843297) (lf 3506559) (lf 32439284424723)) (node (lf 35738222026805) (lf 7315742765) (lf 11677679662) (lf 35738222026805))))) (node (node (node (node (lf 1335431) (lf 4362575925) (lf 1925295) (lf 128654538260526)) (node (lf 31338296188951) (lf 1671371) (lf 3195139) (lf 136354475212896)) (node (lf 11879653543) (lf 48934106587159) (lf 3490127) (lf 11879653543)) (node (lf 133052988022946) (lf 12986944728738600517712) (lf 100065222246416) (lf 133052988022946))) (node (node (lf 7305658333200028598407) (lf 12953551024) (lf 1666395641519816786) (lf 548922)) (node (lf 1297071879269580816) (lf 5033746447) (lf 3375385) (lf 1297071879269580816)) (node (lf 1417261) (lf 66526426882133) (lf 3162467) (lf 1417261)) (node (lf 31339772796967) (lf 1089997568963535010) (lf 12214255640) (lf 31339772796967))) (node (node (lf 3154239499) (lf 1630279) (lf 8121131061) (lf 126456722931776)) (node (lf 1482915) (lf 6510223433) (lf 3359023) (lf 1482915)) (node (lf 1360113478899417126) (lf 136904298930391) (lf 3457393) (lf 1360113478899417126)) (node (lf 35737953558553) (lf 1612345848116068390) (lf 12215148598) (lf 35737953558553))) (node (node (lf 5570453523) (lf 7047159881) (lf 136905574121688) (lf 126458199326806)) (node (lf 88858040197222780681601030) (lf 16242082003) (lf 3522875) (lf 88858040197222780681601030)) (node (lf 4362477609) (lf 6510321749) (lf 3187075) (lf 4362477609)) (node (lf 136902151184565) (lf 1049465172316979368) (lf 15704342563) (lf 136902151184565)))) (node (node (node (lf 2617368583) (lf 105565801316524) (lf 7315726385) (lf 105565330604086)) (node (lf 84628054252196339615170568) (lf 6241787981) (lf 3449251) (lf 15705350250)) (node (lf 15637881001) (lf 12617996333166656897046) (lf 3424599) (lf 15637881001)) (node (lf 4094107701) (lf 123709890961617) (lf 117657408552976) (lf 4094107701))) (node (node (lf 109962438189190) (lf 614467) (lf 134706483716307) (lf 827450)) (node (lf 319523) (lf 1504253957957533710) (lf 3244321) (lf 319523)) (node (lf 7315365933) (lf 66526426882121) (lf 3424615) (lf 7315365933)) (node (lf 1396146674501730326) (lf 893029) (lf 14362001432) (lf 1396146674501730326))) (node (node (lf 11745222791) (lf 5839052807) (lf 1103514964915290292) (lf 14362001475)) (node (lf 1482925) (lf 123709085524113) (lf 3522863) (lf 1482925)) (node (lf 11879702695) (lf 1117015867454554312) (lf 3391859) (lf 11879702695)) (node (lf 35737953542169) (lf 15638257863) (lf 12886237248) (lf 35737953542169))) (node (node (lf 30238247673875) (lf 14564335817) (lf 136904768684216) (lf 15033172058)) (node (lf 127005875364007) (lf 6241853525) (lf 3473729) (lf 127005875364007)) (node (lf 106114751783081) (lf 123160135106764) (lf 3416479) (lf 106114751783081)) (node (lf 1116998273120764072) (lf 1630362445917470762) (lf 16643981347) (lf 1116998273120764072)))) (node (node (node (lf 9597689991) (lf 35737953509409) (lf 202317388120112) (lf 123157516910646)) (node (lf 14832607373) (lf 14832771277) (lf 3211529) (lf 16644874360)) (node (lf 58827831877675) (lf 118761685926086) (lf 3391835) (lf 58827831877675)) (node (lf 12685058227) (lf 15101264080) (lf 15369109520) (lf 12685058227))) (node (node (lf 9814001136676590682123) (lf 11953940565911115726914) (lf 134156727894194) (lf 16241279034)) (node (lf 1368227) (lf 663629) (lf 3227941) (lf 1368227)) (node (lf 11879686285) (lf 66526426865689) (lf 3342697) (lf 11879686285)) (node (lf 101167352135846) (lf 1941733) (lf 1875992) (lf 101167352135846))) (node (node (lf 44532435656719) (lf 118210990497927) (lf 66528306077753) (lf 15435874371)) (node (lf 1368103) (lf 63227757764691) (lf 3424567) (lf 1368103)) (node (lf 3288719405) (lf 1558297154291458122) (lf 3252619) (lf 3288719405)) (node (lf 66524816023593) (lf 8121032807) (lf 1335386) (lf 66524816023593))) (node (node (lf 47832447000599) (lf 14564270217) (lf 7315628093) (lf 15704342618)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 3178821) (lf 8486322021408760414342)) (node (lf 797232803100295312) (lf 6376087639) (lf 3408255) (lf 797232803100295312)) (node (lf 172627352576042) (lf 1062978719843958954) (lf 105564793733166) (lf 172627352576042)))) (node (node (node (lf 13355835527) (lf 1441187618644951072) (lf 64329148555347) (lf 128655075131446)) (node (lf 35736342700049) (lf 15906480269) (lf 3490065) (lf 133056611369066)) (node (lf 90067113590792198824411146) (lf 118761685827734) (lf 3408225) (lf 90067113590792198824411146)) (node (lf 16443187381) (lf 106994141352965631956762658) (lf 136349106503696) (lf 16443187381))) (node (node (lf 25839664226315) (lf 1745101) (lf 2007157) (lf 12885639232)) (node (lf 368681) (lf 6510223377) (lf 3309863) (lf 368681)) (node (lf 1433647) (lf 66526426767385) (lf 3506539) (lf 1433647)) (node (lf 1515577) (lf 57731273482279) (lf 16643981336) (lf 1515577))) (node (node (lf 936845489248256140) (lf 5436416071) (lf 1693419988130136120) (lf 14362034262)) (node (lf 30239724199943) (lf 102157552558725185994768402) (lf 3359035) (lf 30239724199943)) (node (lf 4362477615) (lf 53332555817037) (lf 3449251) (lf 4362477615)) (node (lf 106115288719541) (lf 8121032777) (lf 1335397) (lf 106115288719541))) (node (node (lf 14429642887) (lf 7181393995) (lf 208914457788476) (lf 15369764960)) (node (lf 2751782921) (lf 14564368533) (lf 3293515) (lf 2751782921)) (node (lf 63225878470707) (lf 53332555800657) (lf 3539327) (lf 63225878470707)) (node (lf 35738222026797) (lf 893005) (lf 123156980039726) (lf 35738222026797))))) (node (node (node (node (lf 1327238) (lf 4362575917) (lf 1892527) (lf 133052584837166)) (node (lf 48930482233367) (lf 1679437) (lf 3293443) (lf 15435874405)) (node (lf 12416524455) (lf 48934106488855) (lf 3162451) (lf 12416524455)) (node (lf 1482805) (lf 12986944728738600517664) (lf 9664151568) (lf 1482805))) (node (node (lf 13745036271623) (lf 12953518256) (lf 1666395641519816754) (lf 14362001466)) (node (lf 1297089473536073744) (lf 6375923727) (lf 3490073) (lf 1297089473536073744)) (node (lf 4094009387) (lf 53332287348809) (lf 3309923) (lf 4094009387)) (node (lf 30239992635415) (lf 1089999767986790562) (lf 475160) (lf 30239992635415))) (node (node (lf 3154239495) (lf 5839069255) (lf 112434528969722038816768052) (lf 128655746220096)) (node (lf 1417385) (lf 5436416017) (lf 3408175) (lf 1417385)) (node (lf 1360113478899417102) (lf 136904298930389) (lf 3482023) (lf 1360113478899417102)) (node (lf 66524816023607) (lf 1612345298024710182) (lf 475171) (lf 66524816023607))) (node (node (lf 1243039680132456466) (lf 14027399367) (lf 136905574121656) (lf 128657222615126)) (node (lf 88859811120682653817520134) (lf 1744981) (lf 3350935) (lf 88859811120682653817520134)) (node (lf 3288670225) (lf 6510321741) (lf 3219847) (lf 3288670225)) (node (lf 136902151184553) (lf 1117020815994978472) (lf 15704809578) (lf 136902151184553)))) (node (node (node (lf 4764852231) (lf 1581121) (lf 7315529777) (lf 12214362166)) (node (lf 84628054252200188107210760) (lf 7315628109) (lf 3482023) (lf 16241279077)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3473751) (lf 1400875)) (node (lf 7852204085) (lf 123709823844560) (lf 9664413712) (lf 7852204085))) (node (node (lf 2885804043) (lf 680003) (lf 134706483585203) (lf 1876026)) (node (lf 352291) (lf 1504253957554880526) (lf 3293473) (lf 352291)) (node (lf 11879686315) (lf 66526426882073) (lf 3457383) (lf 11879686315)) (node (lf 1396146124410372118) (lf 958565) (lf 737304) (lf 1396146124410372118))) (node (node (lf 95667176464518) (lf 6912794631) (lf 1117027413064843444) (lf 737347)) (node (lf 1876141) (lf 114912656949392) (lf 3162419) (lf 1876141)) (node (lf 792729753094504590) (lf 51133398278219) (lf 3424627) (lf 792729753094504590)) (node (lf 66524816023605) (lf 15503777959) (lf 14362001443) (lf 66524816023605))) (node (node (lf 47830433718291) (lf 15638077641) (lf 7852630109) (lf 827482)) (node (lf 127005875298439) (lf 7852466261) (lf 3506497) (lf 127005875298439)) (node (lf 106114751783057) (lf 6510338139) (lf 3506557) (lf 106114751783057)) (node (lf 33539064487979) (lf 1630362445917274154) (lf 16644333688) (lf 33539064487979)))) (node (node (node (lf 10134560903) (lf 1441187618913452080) (lf 202317387923504) (lf 12214640694)) (node (lf 120958896734348) (lf 15906513101) (lf 3227913) (lf 128658296356966)) (node (lf 32438747488267) (lf 972895731106496662) (lf 3490139) (lf 32438747488267)) (node (lf 16443154611) (lf 1859683) (lf 126453501706256) (lf 16443154611))) (node (node (lf 1207006484530069517) (lf 1679561) (lf 134156727763122) (lf 16643981370)) (node (lf 1400995) (lf 6510223433) (lf 3309861) (lf 1400995)) (node (lf 15906250925) (lf 66526963769417) (lf 3359083) (lf 15906250925)) (node (lf 101167352135830) (lf 2007269) (lf 15435874328) (lf 101167352135830))) (node (node (lf 82209907429036952849072136) (lf 127008023044231) (lf 66527500640313) (lf 15704342595)) (node (lf 30239724216359) (lf 63228026216531) (lf 3522871) (lf 30239724216359)) (node (lf 35737416622121) (lf 1558297154224275530) (lf 3375481) (lf 35737416622121)) (node (lf 66524816023577) (lf 7047274569) (lf 15033172003) (lf 66524816023577))) (node (node (lf 47832446984211) (lf 1663051) (lf 208914994790492) (lf 16241279066)) (node (lf 1384489) (lf 16443416787) (lf 3293509) (lf 1384489)) (node (lf 1466419) (lf 778331) (lf 3441023) (lf 1466419)) (node (lf 172627285393450) (lf 1941613) (lf 11677491246) (lf 172627285393450)))) (node (node (node (lf 11208417415) (lf 106115557171377) (lf 64329148555315) (lf 133053121708086)) (node (lf 53328528744465) (lf 5436432455) (lf 3178773) (lf 136355146301546)) (node (lf 90068884532266470469812234) (lf 118211594469526) (lf 3440993) (lf 90068884532266470469812234)) (node (lf 16443220149) (lf 106994141370980030466244642) (lf 286744) (lf 16443220149))) (node (node (lf 1140973579) (lf 1876173) (lf 8121131123) (lf 123158187999296)) (node (lf 10773348927599370633250) (lf 663569) (lf 3326247) (lf 10773348927599370633250)) (node (lf 26941189349415) (lf 123709622509781) (lf 3375473) (lf 26941189349415)) (node (lf 35737953558581) (lf 57731273252903) (lf 11677319203) (lf 35737953558581))) (node (node (lf 936845489248239752) (lf 5973286983) (lf 1693419987324829752) (lf 123159664394326)) (node (lf 56628540203047) (lf 102158438002440724053245970) (lf 3391803) (lf 56628540203047)) (node (lf 3288719377) (lf 6510321755) (lf 3473785) (lf 3288719377)) (node (lf 136901614297269) (lf 8121032745) (lf 1876131) (lf 136901614297269))) (node (node (lf 14429905047) (lf 6107521035) (lf 3129438) (lf 126458870415456)) (node (lf 7046766631) (lf 16443482325) (lf 3359055) (lf 7046766631)) (node (lf 92487031301390908245950482) (lf 53332555800609) (lf 9663873040) (lf 92487031301390908245950482)) (node (lf 4362575931) (lf 892973) (lf 11677769774) (lf 4362575931))))) (node (node (node (node (lf 1105927) (lf 12953559221) (lf 15705358510) (lf 136351119769646)) (node (lf 48932092846089) (lf 5436448843) (lf 3326211) (lf 15436914790)) (node (lf 12416589993) (lf 47834326425623) (lf 3359063) (lf 12416589993)) (node (lf 4094074931) (lf 12986944728738600452128) (lf 105562780467216) (lf 4094074931))) (node (node (lf 22541666230281) (lf 106115490054320) (lf 1666395641519685682) (lf 737338)) (node (lf 10625756967207516176400) (lf 1504253957957566534) (lf 3178785) (lf 10625756967207516176400)) (node (lf 4094042157) (lf 66526963769431) (lf 3342691) (lf 4094042157)) (node (lf 1396146674501828646) (lf 827491) (lf 12885426200) (lf 1396146674501828646))) (node (node (lf 9731956871) (lf 6912811079) (lf 136905641320661) (lf 133053792796736)) (node (lf 1482921) (lf 6510223377) (lf 3457327) (lf 1482921)) (node (lf 1360113478899384334) (lf 136904298930377) (lf 3506545) (lf 1360113478899384334)) (node (lf 66524279136297) (lf 15638257891) (lf 1335354) (lf 66524279136297))) (node (node (lf 14228553877) (lf 14564270279) (lf 136905573990584) (lf 133055269191766)) (node (lf 127005875314855) (lf 5973385299) (lf 3375425) (lf 127005875314855)) (node (lf 4362477585) (lf 15101305045) (lf 3375485) (lf 4362477585)) (node (lf 864792845495992488) (lf 1925227) (lf 16241279011) (lf 864792845495992488)))) (node (node (node (lf 2617434119) (lf 35738222010401) (lf 7047094321) (lf 117659958689846)) (node (lf 1548429) (lf 14027432139) (lf 3547567) (lf 16242221170)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3490135) (lf 32438747504683)) (node (lf 7852236853) (lf 15101296856) (lf 123154966773776) (lf 7852236853))) (node (node (lf 5033287691) (lf 811075) (lf 133605898215603) (lf 15435874362)) (node (lf 417827) (lf 1712209) (lf 3178789) (lf 417827)) (node (lf 12684992683) (lf 66526963769429) (lf 3506535) (lf 12684992683)) (node (lf 101717107957911) (lf 1876195) (lf 15033171992) (lf 101717107957911))) (node (node (lf 1187857) (lf 56630687883271) (lf 2039929) (lf 15033172035)) (node (lf 1876149) (lf 1728595) (lf 3359031) (lf 1876149)) (node (lf 1450033) (lf 12765570287955625001034) (lf 3309941) (lf 1450033)) (node (lf 66524279119897) (lf 1044962122311188646) (lf 14362632278) (lf 66524279119897))) (node (node (lf 30238247673863) (lf 14027399305) (lf 7852630077) (lf 1876058)) (node (lf 6715398561535624495238) (lf 7852499029) (lf 3522881) (lf 6715398561535624495238)) (node (lf 106114751766673) (lf 6510338135) (lf 3359103) (lf 106114751766673)) (node (lf 1414163272303001642) (lf 1630361895557480490) (lf 100067235512366) (lf 1414163272303001642)))) (node (node (node (lf 10134610055) (lf 1441187618913452064) (lf 202317119488048) (lf 15369420854)) (node (lf 1237135) (lf 14027432077) (lf 3490059) (lf 133056342933606)) (node (lf 58827831894059) (lf 118761685926038) (lf 3318163) (lf 58827831894059)) (node (lf 12685090997) (lf 63229100089443) (lf 128652524994576) (lf 12685090997))) (node (node (lf 112161729937549) (lf 1745097) (lf 1099011914909499570) (lf 12885450816)) (node (lf 1466531) (lf 663625) (lf 3326245) (lf 1466531)) (node (lf 12684992653) (lf 53332287234073) (lf 3391851) (lf 12684992653)) (node (lf 101167352037526) (lf 1892455) (lf 15704342552) (lf 101167352037526))) (node (node (lf 114910844559501) (lf 126457260597382) (lf 1693419988130267224) (lf 16241279043)) (node (lf 56628003282983) (lf 50033618214931) (lf 3211577) (lf 56628003282983)) (node (lf 3288719401) (lf 1810525) (lf 3408249) (lf 3288719401)) (node (lf 66524279021593) (lf 7047274537) (lf 15033720928) (lf 66524279021593))) (node (node (lf 47832446984199) (lf 6107537483) (lf 208914994790460) (lf 16643981402)) (node (lf 3288670247) (lf 14832836821) (lf 3342661) (lf 3288670247)) (node (lf 32439284441139) (lf 778327) (lf 3473791) (lf 32439284441139)) (node (lf 1548349) (lf 893035) (lf 117659421818926) (lf 1548349)))) (node (node (node (lf 13355901063) (lf 106115490054320) (lf 64329148424243) (lf 136351656640566)) (node (lf 53330676293657) (lf 5436432399) (lf 3227925) (lf 136355683172466)) (node (lf 95669055742114) (lf 1777753) (lf 3490145) (lf 95669055742114)) (node (lf 16443154581) (lf 133606435250403) (lf 1335320) (lf 16443154581))) (node (node (lf 1140973575) (lf 1876181) (lf 7852679221) (lf 12885729344)) (node (lf 1384611) (lf 6510223437) (lf 3162411) (lf 1384611)) (node (lf 26941189349391) (lf 136903762043093) (lf 3408241) (lf 26941189349391)) (node (lf 66524279136309) (lf 1612345848116297798) (lf 11678277678) (lf 66524279136309))) (node (node (lf 3422740499) (lf 7047028807) (lf 136905641238713) (lf 14362124374)) (node (lf 56628003266567) (lf 133605092925651) (lf 3440955) (lf 56628003266567)) (node (lf 4362477613) (lf 6241869909) (lf 3506553) (lf 4362477613)) (node (lf 106115288719529) (lf 108807751456828358694338600) (lf 15435874339) (lf 106115288719529))) (node (node (lf 118209782145159) (lf 7181262859) (lf 3162371) (lf 128657893703776)) (node (lf 3825606697) (lf 1761367) (lf 3408207) (lf 3825606697)) (node (lf 133602945179827) (lf 53332555735073) (lf 10939924496) (lf 133602945179827)) (node (lf 4094124085) (lf 130307430383788) (lf 15369355310) (lf 4094124085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a862c7815d0bf5 0x1a8e0ae81670be5 0x1a8c2c0815b0b0d 0xae41b882a68d47) (w 0x8a411783be8d4b 0x2ac05883c08d4f 0x1aae13582408d53 0x14a2356c6a3082d)) (q (w 0xf4c34145298ae2 0xce42da46af8cfa 0x1ace2b884e68d63 0x19f2277c48f09dd) (w 0x1562358c6990d62 0x59c10d46b58ab6 0x1ae62b884c28d6f 0xe242ac855b0a39))) (q (q (w 0x15661e984568a3b 0x1aee248856f08f9 0x146435ec5710add 0x1b061c486bf88fa) (w 0x136a361c5290aa9 0x123429644db8ae2 0x6d2363c3c50d8b 0x1af42aa46c9820a)) (q (w 0x1564365c47d0d7b 0x130e35984c28d9b 0x1aaa367c3390b55 0x15c429e46d1851e) (w 0x11f420b86d38ade 0x126e290849a8dab 0x16d236bc0dd0285 0x1ae429e46d983aa)))) (q (q (q (w 0x1b7619685ae8db7 0x6d236fc57908f9 0x2741c446e180d2 0xf4c35646e3858e) (w 0x1b9608b81448d5b 0x1332373c455082d 0x7140d344cd8ac6 0x1bae0fe82148dd3)) (q (w 0x1bb622181ff08ed 0x1bbe0ab83dd0825 0x1bc6132826b0635 0x6021e6c3cd0635) (w 0x136c27346f38322 0x127e2a9849e8deb 0x159a37bc5cf0009 0x148428f46f98922))) (q (q (w 0x1bf61c384ed0df7 0x15dc37fc5450a01 0x140a380c47d0556 0x132626485038a42) (w 0x13a2269c48b09a5 0x1442381c5690ad6 0x15ac26e47058ae2 0x174e2e980048e0f)) (q (w 0x12384c7050acd 0x175c00245cb8b96 0x171e2e380048baf 0x8cc385c48909ed) (w 0x15d423e470d896e 0x1c4609a82228e1f 0x1c4e1ba83770cb5 0x51c38ac48d098d))))) (q (q (q (q (w 0x1ae42b3471789d6 0x1c660dd81aa8d73 0x9042eec5dd0009 0x133e2b884ce8e37) (w 0x141a38ec55b0a15 0x152238fc5550ae2 0x122a4c417091e 0x15142bb45c38b86)) (q (w 0x131e23e84c70e43 0x123c2654723828e 0x88a393c1470e4b 0x15ac2b4472982d2) (w 0x135c2b284b08e57 0x173c06844b1817a 0x13cc11944d78cc2 0x2f424484b68b9f))) (q (q (w 0xebc1da84328913 0x2cc05b81b8896f 0x1be637c84fc8e5b 0xf0a397c56b0a25) (w 0x19c2245c48b0a56 0x1acc2b7473185aa 0xf0a359c47d0432 0x12c40ec473387a6)) (q (w 0x16fc00244b18d22 0x1cb639680048e6b 0x10c239bc3970cfd 0x3c239cc3af076a) (w 0x14842bc473b8166 0xec41da84648af3 0x1cfe24685428e7b 0x1d062fb83270c0d)))) (q (q (q (w 0xece1d9829507fd 0x7ca1ffc5710a69 0x56410d4535822e 0x15362ad854c8e87) (w 0x1d1623c8703042d 0x1d1e30880dd0ce1 0x11723a4c70308f1 0x27c2d5474b8aaa)) (q (w 0x1d3e1ba866a8e9b 0x12bc3a8c56308fd 0x152a3a9c0bd0002 0x70c2d5454b8ad6) (w 0x120423f80008eab 0x1206395853e88ff 0x5ec3abc43d084d 0x13742b584c48eb3))) (q (q (w 0x1d760ea85aa8eb7 0x1d7e0e181c50b75 0x181a37ac6f503e5 0x1d3a3b0c635022e) (w 0x123c271474f86e2 0x1d8e21e8478891f 0xe8a3b2c0dd0789 0x1d2a1d1c0b9075e)) (q (w 0xf4c22e474b87a6 0x150c24684ea8ecf 0x150e0e485aa891b 0x14e23b4c1c30b5d) (w 0x138627085398a8a 0xfb23b5c17b03e1 0x15ac29b476d822e 0x7cc27083ea8a6f)))))) (q (q (q (q (q (w 0x1dbe0b8805889c3 0x7ba3aec75d042d 0x1b6c0a24771891e 0x1dce06e81a68db7) (w 0x13cc282c5630a09 0x13e62b184f88eeb 0x11ea3bbc27300b9 0x724324477987ee)) (q (w 0xc5c13382568ef7 0xfdc20a4267863a 0x1dfe2ad852a8efb 0xc72364c6c90e75) (w 0x18ea3c0c01d0042 0xbe41c7478386ea 0xcf41a082408f0b 0x7240db860a8f0f))) (q (q (w 0xd1c12047898376 0x1e3606281ea8f17 0xe8e1f984010745 0x9023c7c7870635) (w 0x66c225479185e6 0x15823c9c46308d6 0xcb422d45618e4e 0x19123cac43d0e4f)) (q (w 0x118a3cbc643072e 0xf4423547998876 0xf8a3cec1bb0f37 0x1e7e23184670216) (w 0xfb23d0c10908d5 0xeec20947a38a72 0x1e9e36d84148f4b 0x1c4235cc6b908f5)))) (q (q (q (w 0x1d9a09cc3b30272 0x132a1d9c0dd0ac2 0x1b240dc44cb8a92 0x15862cf80048a93) (w 0x174a2cfc14f0449 0xdd433746c986ea 0x8940cb82228e23 0x31c06581730f53)) (q (w 0x12442b3847a8f57 0x43a884f28923 0x64c11044f38466 0xe823a8c6f30302) (w 0x1d4a3d6c4050806 0x11323d7c17702f2 0xdd433b419d833a 0x1ece179838e8f63))) (q (q (w 0x7a205fc0bf0009 0x88c11087b5820e 0x34410480948f6f 0x18423dcc1b703be) (w 0x45c27047bb86ea 0x19c4200867307ee 0x1634313815d0766 0x16b21d9c3750bf2)) (q (w 0xe5421944e186ea 0x1d4422683b30f7b 0x7dc3d587b10e22 0x1edc3dd81c90f76) (w 0xa5c3d580670f72 0x1ec418f80390722 0x1e1c17882e30686 0x11c18e84e10e22))))) (q (q (q (q (w 0xc6c001804b0032 0x1b2403d80990036 0xc6c388878706d2 0x1b2403d80990036) (w 0xe4c149838e8767 0x8ec3dfc3490f73 0xecc38947c1846a 0xe44368838e8767)) (q (w 0x1f0e0ef82208da3 0x31c0ed80f10365 0x1c3638680bc81e3 0x1f1611281310441) (w 0x19943e3c4010cc5 0x57415e87a68f93 0xe3a3d3c3f7022e 0x5ca3e5c39104d6))) (q (q (w 0x89423287c50212 0x1f361bb85f68f8b 0xe823e7c26d0725 0xdc42fd43a1875e) (w 0x1f4e29085468fa3 0x1cd23eac2fd0861 0xe423ebc0990032 0x1af422d47d98592)) (q (w 0x1f6e21e86bd88fa 0x15ca3eec6bf0709 0x11f41a787df8e5e 0x9c0eb808c8fc3) (w 0x9dc13e84f2804f 0xd3c24885108fc7 0x14461fb83e88923 0x1f9616b82d109e5)))) (q (q (q (w 0x11723c5c3450f15 0x14761e983390a3a 0x17402d80130055 0x1f9e1ae83528027) (w 0x10423e9c7d30a3d 0xe741df47e98572 0x15e428747eb8a4a 0x15cc23e457988fa)) (q (w 0x1fbe1ae87dc8fdb 0x15ca3f8c3390b41 0x1fce23e85690ad6 0x13dc11947f588ea) (w 0xc3404185a089ef 0x146c284845b070a 0x11d42b4856b0aae 0x16821c2c43b06ba))) (q (q (w 0x1c842964509865a 0x155e1e983bf08fa 0x1172390c2af0719 0x18041e983bf0d86) (w 0x1fde1f884308d87 0x1fee18987f985f2 0x1fda3fec3290b41 0x148428747ff888e)) (q (w 0x9241c287f68a1f 0x1d04400c3f506ea 0xe3a401c6070bee 0x1fdc402c2f905fa) (w 0x1fec3ff88030bf6 0x1fee30085f904ae 0x11f40fa848f0af5 0x135627884d48fff))))))) (q (q (q (q (q (q (w 0x200e23e81a90af6 0xc5a403c0730392 0x1fe400fc313003e 0x111c40086068ff3) (w 0x200440285fa9003 0x1fe42fb87f70c02 0x181a400c5f90ff6 0x20043fb84470a12)) (q (w 0x1fde3fd87f90bee 0x1f4e20887d30705 0x1fda3fcc57708f9 0x13540d647f78802) (w 0x7c12b83128ff7 0xae41c1831f1003 0x53c02d8580900b 0xe1c20a803900a2))) (q (q (w 0x17dc12482b90556 0x146c27f853f100a 0x10ec23a85690ad6 0xfd41f886010862) (w 0xd741b6829b052a 0x1462ff87f70482 0xe0a14dc2b90829 0x1e7c18f851b8d7e)) (q (w 0xd0c3cf45698bfe 0xe361a1838c900b 0xa5402883910bf5 0x1fdc2ff82410532) (w 0x6d400e873a80a3 0x1442fc47f78366 0x10b42b440518802 0x20262b587ec8ad3)))) (q (q (q (w 0x10ca405c43b0fe9 0xae440583f10ad2 0xdb41ae805107ea 0xae43f887d287e3) (w 0xfd41ae860706da 0x17ec1f8860707a6 0xe421f8c5f90c02 0x11f21fac299052a)) (q (w 0xfd41f845698da6 0x1b4e17887b287eb 0x1442ff83f50482 0xf4c1df405187e2) (w 0x146200805087e3 0x7cc1fac80909b9 0xdb41ae851a89bb 0x17e415c8801063e))) (q (q (w 0x17ec1a188008f67 0x1ff41c147b38f66 0xdbc2b785710a32 0xe3a404c2b908fa) (w 0xc7c3dc480b86ae 0xf5428b87ea901b 0x2400087e5090a 0xc24186827d05ae)) (q (w 0x13f428386a50556 0x146429085710a5e 0x9241b783830a3e 0x17d43fe83d58572) (w 0xf9c20c85fd0b7a 0xd742fb8601050a 0x1ecc2ff82410bf2 0x1c43f183528a0f))))) (q (q (q (q (w 0xc342d082d705a2 0xadc1c9831f0612 0x17f42de85f5055e 0x142c2b9856b0a26) (w 0x262289c5750ab6 0x156c285830d00d2 0x140415580390aea 0x203412485770a8a)) (q (w 0x180423e82490a26 0x15ae15783908a27 0xc242b9c31f071d 0xd5c2b582a7069a) (w 0x151428585010a26 0x11f42ba85770ab6 0x1f3412086010492 0x17dc2ff85070bf6))) (q (q (w 0x8ca280c5f90f66 0x145c123850789ea 0x2f41ca84b5077e 0x110422180ff0862) (w 0x156422e84170876 0x14842af852f0a8e 0x1f4c1c183fd0a3e 0x10c2285c2b907a6)) (q (w 0x6542264513872a 0x6da28fc4310872 0x17bc002807d0f02 0x16fc36181bb0392) (w 0x17fc28f83950c0e 0x8cc38584bc8a5f 0x15de365845c8abf 0xc7403e85ef0392)))) (q (q (q (w 0xf4c1ba852f0486 0x16842fc86010c0e 0x14be2808801063e 0x17d43a0835d0a15) (w 0x181c14285fd0b7a 0x1c2e2fb83730c02 0x90438587bf0bf5 0x17e429785ff0a02)) (q (w 0x14be3ba82328a03 0x1a92385c33f1001 0x146413b857109fa 0xc7c1ae838307aa) (w 0x17d43cf82490572 0x10642ff85fd0b7a 0x13f6223860107ce 0x13f228ac5210a29))) (q (q (w 0x13f62fd85f70f9a 0x1c2c27e878b0f3d 0x1404223823b0bfe 0xfec1ea44478bf2) (w 0x1d04124838506ba 0x16f42fa88010bee 0x181c1f384190bfa 0x140417c8601088e)) (q (w 0xf562ab8600870b 0x17e227ec6cd0c01 0xe3c2fd4385870a 0x140417e82f9070a) (w 0xe1440087cc870b 0x1f4a1c2c50105f2 0x17e41ae850b07f6 0x16f42fa82b907a6)))))) (q (q (q (q (q (w 0x181c19e85fb0bfa 0x140418f8601088e 0x1a43eb81b68a17 0x72428685ef061a) (w 0x6ec29685a10a8a 0x9241e986c3077e 0xc7c21883950c02 0x111c303850b0bee)) (q (w 0x9242ab450b870a 0xe5430386010bee 0xae41c1450d8862 0x111c400850c8a5b) (w 0x20021c2c50b070a 0x111e3e887cd067a 0x7c21c2c501070a 0x1afc1c343f587ea))) (q (q (w 0x11f43ef83508a03 0xe4417b83928a17 0x151612483d48a1b 0x1a922abc249054d) (w 0x10041c246a58492 0x142a35fc6d3070b 0xdd41ab86c3859e 0x38a369c3850bf2)) (q (w 0x145c0eb81c90976 0x14ac27a845d0782 0x15c42ad82330aaa 0x91c2b785750882) (w 0x16841ea847d09fa 0x14003838f063e 0x17f42df85bd0bea 0x904142860107a6)))) (q (q (q (w 0x1afc2fc83750da6 0xc22119c3950bfe 0x17dc3e682490af2 0x181c3cf8805063e) (w 0xb3c2ff842b0466 0x1b42119c601070a 0x1afc17043d58522 0x1c7c18444f5870a)) (q (w 0x1441ea83f28a57 0x13d416f82410466 0x902028c5ff070a 0xf562ff82df06d2) (w 0x181a2adc7b90481 0x15d618f834309fa 0xf561c283d509e9 0xaf40f7846f0821))) (q (q (w 0x138c3ec85810be2 0x15ec2b884f10a7a 0xc7c23e84fd0ade 0x201430383d30f72) (w 0xdd43008175085a 0x17fc16f82410bf2 0x15d41c7442d821a 0xf5421684330876)) (q (w 0x17e41ba84f500a2 0x119a028c233070a 0x2e41d0423383c2 0x60e05b81828743) (w 0x112a077c0b301dd 0x2e41d243d5876a 0x47e05a811e874b 0x3ca090c0b50241))))) (q (q (q (q (w 0x2dc0c040f38166 0x10b61da844c8303 0xf921f1c3b107c5 0x2dc37943e58762) (w 0x113610686a28897 0x672271c0b90f59 0x8ac140419d85fa 0x476056811c8503)) (q (w 0x11121efc3a907bd 0x2bc0be4445875a 0x38e05580e282fb 0xb7216dc22d05b5) (w 0x2b408d42dd845a 0x39605580e48237 0xe621cdc0b10735 0x2c41ce43998162))) (q (q (w 0x13c61b687e6873b 0x12c227ac0b70ea1 0x7543c444b18bd6 0x3c606180f08adf) (w 0x1fba2b8c22b0fc5 0x8b43f2457586da 0x121624280008b7f 0x2243c4870001)) (q (w 0x125c01940018906 0x120e25780bc8067 0x2f224bc4b30179 0x15ec23e40bd896a) (w 0x129629084a488fb 0x148a019c5210065 0x158c25c44af8ac6 0x12d62b184be8967)))) (q (q (q (w 0x1252000c5650001 0x154c24b44958aa6 0x128628b84a0892f 0x13ea256c5170959) (w 0x145c24244b98a2e 0x12fe28b8506890b 0x12f224cc4e50931 0x139426c44bd89ca)) (q (w 0x121e272848689b3 0x12059c0b30009 0x2e400240c38186 0x2a605480048173) (w 0x1205ac0b50009 0x30400240b7816e 0x13962ed80048183 0x1227dc5e10009))) (q (q (w 0x17b400245078bd2 0x14862f280048a2f 0x342002c57f0009 0x8bc1cd40038006) (w 0xe66117839881a3 0x3421cdc22f0739 0xe9c1cc40d1874e 0xe6e1d3839a8733)) (q (w 0x138a1cec3af0749 0xed40ce43a5875e 0xcac19184be833b 0xabc16486ac8647) (w 0x148e295855889c7 0x155a028c40100a1 0xbc41c7452b84f6 0x13fe39784fe8aa7)))))))) (q (q (q (q (q (q (q (w 0x6e22abc1af0895 0x14420345598032 0x159600180b68ac7 0xe422bdc2e10861) (w 0x1aec3a5457f86ae 0x17861ba85f88bb7 0x1f822f2c72f0fd9 0x1aec27345e984f6)) (q (w 0x1fb439783548bdb 0x86424684148d5b 0x142429146bf83fa 0xbcc3ea45098492) (w 0x10cc17a84388a47 0x14ec28a835285eb 0xd5c301827b0a22 0x17e41ba83950bf2))) (q (q (w 0x14e4288453b8a46 0x9ec1ca86d18ff2 0x1b4e02886030bf2 0x1e12368c6d10c05) (w 0x90436984310a76 0x14ec2a980510bfe 0x178402885ff0482 0x81610284888a77)) (q (w 0x10422a9c2090445 0xb3c28946d38ad2 0x1bce3dc853a8a27 0xd22385c5ed0435) (w 0x10e238fc53b0476 0xda43ec4741872a 0x1bce38f86f28e97 0x10ec20a848108ed)))) (q (q (q (w 0x79411287c5029e 0x2540fb82090006 0x1afa240c7ab00ce 0x12042f986a30136) (w 0x17fc2d085f10e6a 0x13fc1aa44818b02 0xc7401c82cf0552 0x1cd412a807b0132)) (q (w 0xe4414b84810de6 0x158c1b4856b0e96 0x9ec1fb853b0476 0x10d2028c0510c06) (w 0x9142df4481859e 0x14ee0e486bc89ff 0x1d022b1c0390131 0x1c322b5c175059e))) (q (q (w 0x5d43de46bf8226 0x1aec29e877c8de7 0x178402885f88e3f 0xb54284860080a3) (w 0x20042fb4509887a 0x17e417982f70a12 0x14430285ff0482 0x17fc12082f3088e)) (q (w 0x53c0fb8222888f 0xfc12682aa8a13 0x111e22386068e83 0x9ec23a8709069d) (w 0x1d46200860307ee 0x9ec23a86f9054d 0x100430146f987ee 0x17dc18982430df2))))) (q (q (q (q (w 0xabc1ab875105aa 0x10f42fc82f305ee 0x90402886050c0e 0xc3a223c4470bfe) (w 0x111c1c946f980d2 0x17842ff824105ee 0xbf417b879e888f 0x1d4622385ff0482)) (q (w 0x10441a785150a8d 0x100430183f704f6 0x151e16a82af06ae 0x12461fb827b0921) (w 0x151c2fb83cb0625 0x1d44231839307a2 0x17e417e82f305ee 0x14430285ff0482))) (q (q (w 0xe3c1e5c5e1088e 0x151e039830a888f 0x109c18581750dc1 0x152c28781bb0bde) (w 0x1fb436f87db0a76 0x1f6a29dc31f087a 0x16822f0c5f303aa 0xcf42fb82d50a76)) (q (w 0x14430285ff0482 0x15c229dc4470c0e 0x10ec21146e1848a 0x14c625f85308ea3) (w 0x2623bac4010c01 0x7c39a4781808e 0x10f420084fc8e6b 0x14ee29d85f889fb)))) (q (q (q (w 0x1f323c2c0790131 0x90429d838f067a 0x1c321e5c3cb0bfe 0x105a29dc3fd07f6) (w 0x6ec2298225029e 0x88409881728f13 0x1e2422e47ad844a 0x155422b853d0aaa)) (q (w 0x1ece0fb82208f13 0x92438047bd88ee 0x1efe1fb84108e03 0x9041e58345088d) (w 0x7f435943cb8bfe 0x86c2468416888f 0x1f363dc83ca8f8b 0xc723e8c0670129))) (q (q (w 0xfdc3de431d8036 0x16842f084fd0c06 0x1fb43ed872b0376 0x144302843d063e) (w 0xc4a27ec7cd0c0e 0xb722f0c243059e 0xa741c142dd8a5e 0x1cbc37d8309069e)) (q (w 0x1c3c3f686df0e3a 0x14be37d8382853b 0xa723dec2b90a35 0xc7c3de429d85aa) (w 0x1f4e04f82168f9b 0xf7420b80ff08b1 0x1f561fb847481ff 0x1f5e30387f10f79)))))) (q (q (q (q (q (w 0xd423efc2e30625 0x2415647e1859e 0x11d23f1c24b061a 0xd743eb47e58882) (w 0xa2c14482a68faf 0xbc00484868fcf 0xb6a3f5c2ab054e 0xb6e212842300c6)) (q (w 0xaac153802f0501 0x1f5e3eb85f88503 0xfa6146828907d1 0xc4a299c4890a65) (w 0x10f43ea47ef84a2 0x203612a831a8fe3 0x86a129c2530481 0x13f42fd480f89ce))) (q (q (w 0x17ec3e584fd8fae 0xd5c28548118fae 0x17e416a88111027 0x1ab2408c6050bee) (w 0x74c37546ad84f6 0x1514300481582c6 0xd3c13b83228a8b 0x149428f82cf0612)) (q (w 0x151412483950736 0x17fc1f384010c02 0x17dc30385f50bfa 0x204402882370832) (w 0x1c742fc87d70bf6 0xc8e3f6872f0e1e 0x180c28fc27b06a5 0x1fb439785f90646)))) (q (q (q (w 0xc8c1ab87ca8647 0x1f5c2fd881100a2 0x151612483088647 0x852303c2490619) (w 0x110429d81d302c6 0x204623d84790886 0xacc40bc3fb0821 0x8dc13287de9033)) (q (w 0x8dc12887de9037 0x207e40d8392903b 0x207a410c2cf084d 0x17ec19184fd0682) (w 0x204c2fc44fd8fae 0xe4c1328313059e 0x13f40288341071e 0xc8e3eb85fb0646))) (q (q (w 0x140227ec07b1019 0x13e42e747d78572 0x14c41ef44f98502 0x204e15c83868a63) (w 0x6e40db81910305 0x208e03c80ed103f 0x20961b183210705 0x1aae17b82930d55)) (q (w 0x862413c1fd042d 0x6c4077482983fa 0xc6c1e7801d020a 0x38c24284ba81df) (w 0x8dc13687928363 0x1036206847a8977 0x46e24184b50235 0x20ae387854d0845))))) (q (q (q (q (w 0xd7430287fd0539 0x1cd214ec5fb0bf2 0x1b7c28a8351059e 0x17dc2fd85f906ba) (w 0x774233429d853a 0x8dc11d83ca8e6b 0xc3c02f87ea8797 0x149429384bf048a)) (q (w 0x69413e81b08ffb 0xa9c02f80f7001e 0xe64124830f0786 0x11b421184270ffa) (w 0xd7c39084170822 0x16f42fa85fd06ae 0x15341a8881905aa 0x140c28785150efe))) (q (q (w 0x1aec36f870f0a7a 0xf9c2ff879307a2 0xb5414e83cb0646 0xf52007c5f90c0a) (w 0x100440283e3018e 0x17dc3c987df04d2 0xf2c19185ff001e 0xd5c390400f853a)) (q (w 0x17a420d8474834b 0x14f42b38411034a 0x9ec30286bb0da2 0x180c1fb829d0bf2) (w 0x17fc3c983d1001e 0x3e14e83cb0646 0x17ec2fc835d0f9a 0x6c61ae87bc834b)))) (q (q (q (w 0xa762bc82d50a89 0x1dd21e5c54d0e1d 0x6941a185f7053a 0x18142fc800f063e) (w 0x1ab4301441b8646 0xd0c2fb82d50836 0x18142fc800f034a 0x9a418c400f8646)) (q (w 0x112439a41a5870a 0x1d140fe85f08633 0x7842f985a1013e 0x4cc04a441b8376) (w 0xc7c0d885fa8847 0xae43df41b18bf2 0x6bc40185ee8a8b 0x10d40d2817500d2))) (q (q (w 0x1f8400781bb0362 0x17ec1ae85450c06 0x145435d853d0bee 0x6c423383d10dbe) (w 0x89c2f941a58646 0x105c1c3814f0422 0x117c23c81f70572 0xd7419181a50876)) (q (w 0x159c29e85190bf6 0x1b0a0d2c3d10d76 0x200a0d7c5fb06ba 0xb9c16e806300c2) (w 0x6bc1c2825906a2 0xfec301841b0bde 0x17d42fe87bd07ee 0x6ec36f85150832))))))) (q (q (q (q (q (q (w 0x118c21d847508d6 0xc8c00781b1034a 0x1aec2b385fb06ba 0x17ec1ae880880c3) (w 0x9243ba406180c2 0x18603085f880c7 0x18402883470f9d 0xc4a0d2c323001e)) (q (w 0x1441a381af8fc2 0x1b7c28a85f90646 0xe4a0d8c061001e 0xd1c0d8822784ca) (w 0xc8c030800f00a2 0x2642df86f88363 0xe4c16585810e82 0x14412c85bd0bfa))) (q (q (w 0xaac01c82a704fa 0x18040d885f700c6 0xfec1fb86030802 0x159c281850f08ea) (w 0x10ec2fc86bb0dbe 0x1441a381a508c6 0x18e191800f00c2 0x18402883470725)) (q (w 0x18c1578323001e 0x3c02883471016 0x151a007c32300c2 0x9b423140618652) (w 0x10ec0dd846880c7 0x57c0b18488834b 0xf6406c83c08363 0xb760f0822081b3)))) (q (q (q (w 0xc8e25f854f0889 0x1e421c2c1bb034d 0x4641f743d98522 0x117e17882e28837) (w 0x86a071c3d701c5 0x139c1c4845d081e 0x1c3c35d86fb0d6a 0xb5418545478dbe)) (q (w 0x15e60ba81b28a9f 0xbe623282f907a9 0x14ea1eac1830365 0x4722c0c4430882) (w 0x168a25ac483096a 0x168a2dec61f0672 0x187a2f8c61f065a 0x1bf441445f583aa))) (q (q (w 0x17b437545f986ba 0xf6c1ee853a8bf7 0x1236246877c8bfb 0x120a2ffc3390fb9) (w 0x902300c15102aa 0x170a301c36906ce 0x19404546ad8006 0x1b0e17882e08117)) (q (w 0x154a356c6170d59 0x81c11046d182de 0x82410386ac8df3 0x1c8622884748dfb) (w 0x1cd604c801b0635 0x186a289c5130a21 0x5ec21247418802 0x11a621d84688eeb))))) (q (q (q (q (w 0x51a3c8c7250289 0x45c36d44cb8996 0x117c18d46db8efa 0x10c40ca818088bf) (w 0xfe423b41958872 0x1f360a7814c8f27 0x20a23e7c1610179 0x16b23efc167091a)) (q (w 0x1d6c0f947fd813e 0x202e03d80989013 0x1ada3b4c7690c25 0x60c0da46b78136) (w 0x1cec06381051053 0x5742c2482d903e 0x20c60bd8426905f 0x118a419c73d0d25))) (q (q (w 0x152c2134835863e 0x20de3928142884f 0x50a41cc17b034d 0xe9c3a944c38986) (w 0x133c0d34753845e 0x1040a3483b89ce 0x20b400c881e907b 0x210603c86f6907f)) (q (w 0x50c0f780d30af1 0x2da2bcc725091e 0x2de0db81b300f2 0x7ba0d9c0dd0cf9) (w 0x1d3a421c17703fe 0xfdc23b43b38766 0x211e12482aa908b 0x522424c2bd082d)))) (q (q (q (w 0x374391484b898e 0x6ce0d986128e47 0x3a426c2bd0b1d 0xae415447738ee6) (w 0x1dc63b8847c909f 0xc283485183fa 0x5a400148538d1e 0xc2e3485582d6)) (q (w 0x12c04c48578c5a 0x53420280f290b3 0x216e257839a81e7 0x217632080030b95) (w 0x30a42fc04b0b95 0x92431c48618096 0xbcc17048638c86 0x41c082814c90cb))) (q (q (w 0x219e1d28432820b 0x1f3a434c3f3080d 0x149c06847cf897e 0x9ec153486b8912) (w 0x21be13d82a890db 0xda41c882970129 0x416090810490e3 0xa090c07d0e59)) (q (w 0x1cb2439c1e303ca 0x26243ac07d008e 0x10f434d487780fa 0x21ee200861890f3) (w 0x16fa43ec0410b05 0xe4a13bc27d04ee 0x10ec240487f863e 0x22060f282248903)))))) (q (q (q (q (q (w 0x8522b9c3570ae5 0xb2c120483b9076 0xf4c20948838592 0x1b4e1fb86d2910b) (w 0x1184085827107c9 0x45c37a82148217 0xf9608b83ea84e3 0x902230c4c9028d)) (q (w 0x70c38546f587c2 0x1b1c3fc4887813e 0xcb42d246c7872e 0xcb428b48898c6a) (w 0x784235488b8ac2 0x1e40748022911b 0x2cc05b40238096 0x1b7619386dc911f))) (q (q (w 0x1b742dd83290d05 0x1b3e367865c9123 0xb32449c1df0449 0x19a244ac2370476) (w 0x104244bc8910d9e 0x9a440048998a7a 0xca42db42698626 0xca4340489b8cfe)) (q (w 0x21cc290489d8b72 0x914298489f8d16 0x1ab2114c3a90452 0xe4a298c16f02e2) (w 0x220c0b948a18f0e 0xc4618886c29147 0x1b3a420c07d1081 0xdcc2a746cf8dba)))) (q (q (q (w 0x14ae1ba852a8a9f 0x206a36ec36f1049 0x2c43a9481b84d6 0xc8e1d683228ea7) (w 0x8a214ec3750539 0xddc3f142298492 0x14ee1d5853a8fc7 0x17f22fcc36d0bf1)) (q (w 0xeac2c045fd8752 0x1861b780608b03 0x204a1b7c371109d 0xdc43de481386e2) (w 0x17a61ba85e88f7b 0x181e20286070c31 0x10b617a842d0865 0x207a18ec0170639))) (q (q (w 0x10142f7482581d2 0x229620185ee909f 0xf0a453c3970781 0x95c18d48a98492) (w 0x22ae00b81b684af 0x152456c1bb0f65 0x14cc1ef403f807e 0x14ce08183d487bf)) (q (w 0x40c39d80791051 0x1e4447473b87aa 0x2dc07480b29053 0x22c60248098915f) (w 0x22ce34b83d30d3d 0x76c42ac85509f5 0x145a45ac6870c86 0x78445bc6930006))))) (q (q (q (q (w 0x22e6083816903b6 0x11ea45dc27b06a9 0x22fe23c88bd8b02 0xfba460c43d0ccd) (w 0xda43c348c384f6 0x231e1e98848918b 0x1a3a464c2c50a75 0x214a465c693087a)) (q (w 0x232c0018517087a 0xebc00180b8919b 0x234615e8598919f 0x183a469c1250235) (w 0xe5c1f845f18be2 0x235e1e9845891ab 0x22aa46cc2bd0ef9 0x9ac23548ab8032))) (q (q (w 0x1fcc3b148db84da 0xd44240847891bb 0x1b7c35d85150ace 0xbe617c888c8903) (w 0x1d3a46fc17b0351 0xd0c1c948e18726 0x239603d856091c7 0x158238bc7170429)) (q (w 0x1482473c5b30006 0x2d2474c68b0006 0x233c21648eb8006 0xc5a476c1e103be) (w 0x17fc2d248ef80d2 0x175a2ffc74f0c52 0xdc04a48f18006 0x21be437861a806f)))) (q (q (q (w 0x23c2479c3390705 0xc27d48f18cf6 0x16da47bc68711eb 0xaa247cc69d0392) (w 0x11f2264c1450992 0x37434c4837906e 0x10ec37948fb8c3e 0x1dfc22c86e90782)) (q (w 0x6b2374c6b509a6 0xb5441846f382f2 0x11641dd88389063 0x1aec23e855509aa) (w 0xed41d8846291fb 0x92413d869491ff 0x1a52480c2ab0552 0x1bac322490381ba))) (q (q (w 0x241e1fb83e4920b 0x88a385c1c50e15 0x5bc111490982da 0x1e36065878c9217) (w 0x1162486c2bd0e3d 0xd8c25f46cb8d96 0x1f4e0ea87d2921f 0x16aa102c2030409)) (q (w 0x1f4e23e84ef0fa6 0x154240bc2bf102d 0x103428049118362 0xd941b184f6881b) (w 0x63448884449227 0xd961b2890e9223 0x243e21e844310d5 0x50c0a2800b01c9))))))))) (q (q (q (q (q (q (q (q (w 0xd943908382922b 0x71c0df84888e43 0x104c2298476922f 0x120c259891488a7) (w 0x199c46087749233 0x105423983868eeb 0x24762c084109237 0xe1a48fc53907d5)) (q (w 0x245c27b492186ba 0x12fc1b287e49247 0x14f420888170586 0xf6c39047e58ace) (w 0x1c862b387e5081e 0x1f961fb891f0ff1 0x24961c783671105 0x59c42449278726))) (q (q (w 0x162c04d85aa9253 0x10ec422492b8092 0x10e417a82e0908b 0x101420183a105c3) (w 0x139c26d81f085eb 0x5ec0fe892d842e 0x18e43aa860f0cce 0x237a497c6250c1e)) (q (w 0x137c26985ab0386 0x24ac04c806903e2 0x5ec31c81fd125e 0xbd4312860f0cce) (w 0x24be10484d685eb 0x100c43388450cc9 0x1ea4440892e908b 0x1bec48d49318446)))) (q (q (q (w 0x1fe436f82c70e7e 0x24ba48dc74f0cba 0x1fcc422492f840e 0x211617a87f38766) (w 0x1c4c499c5691091 0x8840f1866907a6 0x1014331884503ee 0x135c0b6858b029e)) (q (w 0x211617a816b02d2 0x1be2490c2c71241 0x1c4c401493583c6 0x6ec430809900d2) (w 0x218626b860f0df2 0x218249bc17b07e9 0x5ec17a816b02d2 0x189430788450cce))) (q (q (w 0x88c0fb87f2908b 0xfd23f9c84505ea 0x88c0fb88618766 0x183c3f9866702f6) (w 0xbd642282f50c4a 0x1fce333817b10c1 0x183c2d581c31259 0x18e40fe82f502ea)) (q (w 0x70c0d448458c4a 0x7c426f84d30b56 0x2114495809900d2 0x7f417a81750c1e) (w 0x135a422c6250c72 0x8840b581690322 0x64c0c048618446 0xbd642282f510c2))))) (q (q (q (q (w 0x252410c43b1041 0x56c223484585f6 0x24ae0bc83f490c3 0x1baa496c15b0dd5) (w 0x7f413844c38986 0xe6c15283c484e3 0x6ac00484850a4a 0x5ec0bc84cf0a52)) (q (w 0x20ec38b84e7022a 0x7f42fd86eb0986 0x1734325875501ba 0x183c3e3815b07ce) (w 0x56c3aa8270854b 0x183c31c82a50cca 0x9c631282f50bee 0xa960e380d5034d))) (q (q (w 0x1494261c39b0781 0x36c06a87ae8a53 0x2f22fdc10f022a 0x19940a983f70e42) (w 0x173432f864b0802 0x354331865d0e9e 0x210c0a2814901ba 0x1c8619a83828e2f)) (q (w 0x354278802f0f5d 0x53c0a1865b01b6 0x7cc0fb82010446 0x197c325871703ea) (w 0x1bec28a86bb0b9a 0x1c943f687070dbe 0x13c632e874f08fa 0x5d432d835d0901)))) (q (q (q (w 0x1c5e32e874f07ea 0x53c0a380dd0f8d 0x183c38b81f70446 0x1d3c138847d0e4a) (w 0x17dc31281170cca 0x150c0d5471785ea 0x8823aac09900d2 0xe160fb81ed070a)) (q (w 0x1c5c01c81410ea9 0x183c23e84d509e2 0x9c431282f50bee 0xe62278c6690e9e) (w 0x120c0dd84af11fa 0x43c0fb81ff0442 0xa943ff876b022e 0x1c1c2a584d50eea))) (q (q (w 0x23040bd87ed08fa 0x197c33484f10cce 0xbd42fb860f0b9a 0xa963a782710c4a) (w 0x5bc3d7803b0b15 0x51426b80db01aa 0x53c0f181e50286 0x7dc10089310442)) (q (w 0x197c32587ff03e6 0x1c943f687070b9a 0x40420b403b88fa 0x11415c81ab0f5e) (w 0x192c1fa809900d2 0x11f426a85cd0cbe 0xe1401c86bb0a7a 0x43c38b813f0282)))))) (q (q (q (q (q (w 0x11f426a803b022a 0x19743a786250c1e 0xbd42fb8271054a 0xe1608b8770827f) (w 0x199c0bd874f07e9 0x162c04e891a89e3 0x79426b85ab02de 0x88c110814f03c6)) (q (w 0xa9409f84f103ee 0x9c430786250cba 0x3d400387ae827f 0x197c325892f0dee) (w 0x43c08a82230b9a 0xfd43f6870703e6 0x183c17a85f704e2 0xe6c1e242a58c4a))) (q (q (w 0x245c3d78527001a 0x26403481ab038e 0x53c15244f18072 0x100433184f1028e) (w 0x45408785fb0cca 0x13543bf81f3022e 0x1c3c1fa87070e4a 0x197c32587ed08fa)) (q (w 0x17dc33484190b9a 0xa96312860f05ea 0x1c62278c1570b01 0x53c04c822500d2) (w 0x1c5e0a481430072 0xa9613883b30549 0x1c6638a87130ff1 0x69c26a83b308f9)))) (q (q (q (w 0x37438c814303da 0x150c2fb84010cc6 0x88c0a7860f0cd2 0xbc1f7475583ee) (w 0x12bc0d480d10f5e 0x35404c848300d2 0x50c01c80dd01b6 0x14dc39284d50dca)) (q (w 0x1dc608b87ed08fa 0x53c3aa86650766 0x8040ff85430446 0x192c33482a503ee) (w 0x189430785cd0cbe 0xbd42fb82710832 0x12141eb8528854b 0x103c1e145298f5e))) (q (q (w 0x11412681470556 0x45408783f50a52 0x1bfc36284d50e2e 0x1fe423e892b0e2a) (w 0x197c32583e70766 0x93606e84190b9a 0x1c5c268870703e5 0xecc26341f3822e)) (q (w 0x374126866503e6 0x199408b803a83e7 0xecc0f986630802 0x198c06e883c8077) (w 0x1dc438a86650802 0x173432f864b0ff2 0x5bc2c583b30832 0x6ec0f181e509ae))))) (q (q (q (q (w 0x7fc1118221029e 0xee01d81f70402 0xe441c983690f15 0x183c01d82a483e7) (w 0x9c431282f50bee 0x9363f9860e8077 0xe3c18f854308b5 0x1ad42b3876306ae)) (q (w 0x199c3b584df09b6 0xa9633488c10c1e 0x20e4267855511ad 0xf74244445b81ba) (w 0x116408b83990a4e 0x152c2aa81f50eea 0x20e426884cf0e0e 0x8040bd85cd0cbe))) (q (q (w 0x23042a1845b03fe 0x45c3ff44c78cce 0x5ec1e587750732 0x122429387130cce) (w 0x150c22d84c701aa 0x2304152820103fe 0x199c2e6865f0cd2 0xec12642a58c1e)) (q (w 0x20f2126c2710c4a 0xecc38f43cb8e32 0x162c1e580dd0f92 0x7cc26b82af02de) (w 0x8840a781e303ca 0xa9412681f70446 0x1984138813f0076 0xbd42fb860f0c4a)))) (q (q (q (w 0x4fe0ad82148077 0x50a126c15b0285 0xe741e74271821e 0x1d3c3e942a58802) (w 0x19a431281fd0cba 0x10ec1e8883485eb 0x1bec23b87e90712 0x13ac276872b0e7e)) (q (w 0x7ba1e5c2b909d2 0x21842fb445b822e 0x133e0dd88ae898f 0x19941fb83cb042e) (w 0x7f432e874f0806 0x131c01d82f50c4a 0x19743a686250e9e 0xf2e1cb87e485eb))) (q (q (w 0x10a217ac2f50c71 0x56c35944c7872e 0x137e1e986d489a3 0x7f435d84e70eb9) (w 0x1db2274c6390c4a 0x13a433444eb84f6 0x1e2c49244e98e26 0x162c276c74b03e6)) (q (w 0xbd4330844702ce 0xbd627486390c4a 0xbd2164c2c90f15 0x202437242f58e26) (w 0x1e0437b44e9822e 0x16ac04d858b1082 0xbd617a86390076 0x77c497890b09ad))))))) (q (q (q (q (q (q (w 0x14a601d82f503b6 0x8841128171125d 0x1d92294c2f50a52 0xca42d345438492) (w 0x1d7c2fa85a28a97 0x1d7c3bd85a68beb 0xa6e0ad829a8bef 0x1632307c0410b0d)) (q (w 0xa7c1a9465f86ba 0x3742308846853f 0x1b560ba83f488c3 0x115a073c0e707a9) (w 0x6da38bc3ad0752 0x51c10d80d30376 0x1c6613d8596836f 0x123a6c2051225))) (q (q (w 0x1d8434e47558006 0x1d7e13083228ebb 0x105a3b0c15b0e15 0xad439045fd8bfa) (w 0x1d8e06e88a88e43 0x22da3b6c2490789 0x10a23b8c6ad038a 0x1c323bac17b05aa)) (q (w 0x1dee33685d10c9a 0x13ca3e3c35d0ce5 0x1c2423a42d385a6 0x1c2609688ea89e7) (w 0x18d23e4c0dd114d 0xb823e9c62f11ae 0x10436d47f38aca 0x1c02404c58f109a)))) (q (q (q (w 0x197632e867d109a 0x5bc0b881db116d 0x1fca380c2230442 0xc2e947f3919e) (w 0x20ee15c86c0906b 0x18d241ac66f1069 0x164c3aa48a98672 0x22a645485a48eab)) (q (w 0x16d2460c1711101 0x1042c648eb8652 0x23f40ae814691fb 0xd743de490b8b1a) (w 0x24ae1ae85ac9237 0x146c498c65f013a 0x146e1bc88970572 0x20d249cc55311d1))) (q (q (w 0x23b249dc209040e 0x1662476c1db0aca 0x1d741e5493d8576 0xf2e34f86990d3a) (w 0x8640f80211059 0x2ca073c0c701cd 0x11b444c482d8006 0xf4c36687bd0d76)) (q (w 0x4d40b948998572 0x17f62fe8414826b 0x1fda499c15d1265 0x60c3fb493f8326) (w 0x21e61fb88788fef 0x19924a0c3f70fe9 0x146c360489b9136 0x40c05b451b8572))))) (q (q (q (q (w 0x40e09d87ad044a 0x250e2d283290c49 0x1eb24a2c13b080d 0x4ec37c82250a66) (w 0x264455888e8a67 0x251a4a4c07d128f 0x3b405b48299052 0x1e43c04947911e)) (q (w 0x40e081888f1297 0x174a43ac87510ed 0x1419c809d0aea 0x40c0f085610a2e) (w 0x146e44b851a8aeb 0x21de08181e106f2 0xc10484230445 0x19c11a823906d6))) (q (q (w 0xc6c18e82df0696 0x7840ed837910ee 0x1e404c801b03be 0xf3a211c1030aea) (w 0x3044764575885e 0x108c4a585dd03be 0x9bc01544238206 0x145a015c05900b6)) (q (w 0x145a02cc4fb0bb6 0x26202dc5070fb6 0x21de03e804d809a 0x208c43b889700b5) (w 0x7840dd83790276 0x2624a6c4230206 0x146c41fc07d107e 0x7841bc813b129a)))) (q (q (q (w 0x225a28dc4230206 0x146c4a5805b10ea 0x40c0dd81e10846 0x1042cd410386f2) (w 0x146e02085988847 0x21524a6c13b0d45 0xddc42348558d0e 0x211e1ba886c86ef)) (q (w 0x12ea1b6c36d1241 0xea41ef44bb8472 0x46e056811a87bf 0x243a436c0ad11a5) (w 0x2bc2fd48d38162 0xdce1b989008bf7 0xbe2057c0af0f5d 0x31408242f983c2))) (q (q (w 0x4161ba829e818b 0x147a14fc3710e41 0x9ac25d437186ea 0x147e1d688d28977) (w 0x104c16383f70b2d 0x6c22f4721882e 0x5c4449445f863a 0x224e1fb867e8f5f)) (q (w 0x115c2ae873f1091 0x163a469c6830d5e 0x19fc09d86a1121a 0x1a842c788d30802) (w 0x234e341843d0276 0x110c22081d71191 0x115c22e8413082e 0x232602086e483af)))))) (q (q (q (q (q (w 0x163c20080410cb9 0x45c0ae85968cbb 0x225c08188d29203 0x1eb2469c1030d02) (w 0x252c2eb40e781ce 0x1f6a469c10311a6 0x243e47388b7065a 0x14361c9850d0691)) (q (w 0xe8a490c7c1059a 0x5cc09a812d0506 0x243c49741358446 0x1f044a281350412) (w 0x77c0dd813b11a6 0x189209ac53303b6 0x22cc2bb42839112 0x16e4333869f065a))) (q (q (w 0x4d629981bb026a 0x99413680b3079d 0x248402d831f0726 0x39c0dd8823073a) (w 0x234c09a84010276 0x1fdc0c980f080b7 0x8843d7894b0276 0x1af2059c94700b6)) (q (w 0x233445b84d7065a 0x222c02c40e791ce 0x76c36880e680b3 0x16c3d780b30376) (w 0x2ce1d1869a80b7 0x39e1b38845071d 0x1b44078c207116d 0x31c08482f8826b)))) (q (q (q (w 0x81c41683d48213 0x42416e873d0262 0x16e02d81e1044a 0xc342a782490ce1) (w 0xbe6404867e8213 0x23c4314816f0cba 0x8bc2af43d5829e 0x241c1f68915050e)) (q (w 0x8be1fb81170efa 0x23a4200868711d9 0xf4c1ed8441045e 0x1c5429c83a907ba) (w 0x1fe42bb86bd0e7e 0x135c4738857065a 0x6ec02d81a1116e 0xb04386428783b6))) (q (q (w 0x110c22083dd07b6 0x18c439381d70e3e 0x188c2e288890b0a 0x18942d286350c56) (w 0x14ce35d85550a7a 0xf4c1ed8441045d 0x15dc35e871707ba 0x14dc35d85550a7a)) (q (w 0x157e3fc87150fda 0xc7c1c982af0e3d 0x1e94483465d8abe 0x20dc32e869907ee) (w 0x14dc35d853d022e 0xcb42ed465d8fda 0x197434e85b70d2a 0x1c361fb88848cbb))))) (q (q (q (q (w 0x197433486630cca 0x21aa32ec6bb0a7a 0x241c37786ed074e 0x159c29e880987ee) (w 0xedc3f685370d76 0x108c08b88370156 0x20b63fc87150dca 0x2f42fe82c1097d)) (q (w 0x110c22083dd07b6 0x1a2419687270aee 0x165c2f186550b6e 0x1974416869d0cca) (w 0x1aec2aa853d0342 0xaf42fe42c18a66 0x110432985950bbe 0x15dc35e83d30886))) (q (q (w 0x16d2299c6bb0a7a 0x198a32ac57d118e 0x14cc196858b118e 0x14ce35d853d0caa) (w 0x108c32ac2bd06ed 0x19a4211c59b0d32 0x10043fc86ff0a66 0xa1c091816f0582)) (q (w 0x76c1ea814f0832 0x1f0c11182210376 0x22fa160c10300b6 0xf5612c87cb06ae) (w 0x876160821d1051 0x77c3d4820910ad 0x14ce160821d044a 0x8940ef8209050d)))) (q (q (q (w 0x24e2143c2c1043a 0x7dc3f687070a6a 0xb0411281df0f52 0x15da299c21d0a66) (w 0x4a29ac6cf0d5e 0x1a1a009c3930eee 0x239c476832d0bb6 0x1ea410481df0376)) (q (w 0xcec48e465d844a 0x143422e8459055e 0x192c33183d507a6 0x159c32e85ab0b9a) (w 0x1aec29a873f0aaa 0x8940dd81f70ff2 0xe44a5802a87ab 0x1bfc00982af0556))) (q (q (w 0x166c3fc81370492 0x1a0c33488b70d32 0xa1c0ae815707aa 0x8940ef87a90206) (w 0x14cc20082c1043a 0xcb42db401380b6 0xc02c402b8cca 0xc9c314400389ae)) (q (w 0x1c3442a405b8c4a 0x15dc3ed88b2826f 0x198c19685b4843b 0x21541e98720850f) (w 0x5b40b4820711e2 0x894110814f02d6 0x1a0c0dd85348583 0xfdc209814f044a)))))))) (q (q (q (q (q (q (q (w 0x1aec29e867f0d5e 0xe2a9800287ab 0x176c299c687116a 0xb040dd81db03be) (w 0x225c35d853d041a 0x1c043d781348583 0xb042dd86e30b36 0x1464009800f07aa)) (q (w 0x3c20188970d76 0x4dc47441358026 0x5ac0b48207026f 0xb061128221029e) (w 0x76c0dd820d0a65 0xabc36943d583be 0x176c18f802b0726 0xb040dd83d507a6))) (q (q (w 0x1aec29e8013001e 0x5ac0b480f08583 0xa078c2250442 0x6ec0ed81df1172) (w 0x100c160869301e2 0xe09a8013001e 0xa09ac2090e51 0xe009800f080a)) (q (w 0x250434540139292 0xd9c40d82411196 0x1ee41c9838f06ae 0x10f435786ca8583) (w 0x4da1eac6810d06 0x4de0b4816b029e 0x233422c83d311ed 0x1cec063893e8a67)))) (q (q (q (w 0x4da29ac2250442 0x52c40f41378ad2 0x6d20a5c00300fa 0x52c29a456980fa) (w 0x15a40c981828297 0x52e0a58003043e 0x76c0018137107d 0x22e41e541838296)) (q (w 0xf520c1c14b0306 0x104419c82af0726 0x14f421e88790b72 0x155422c821d063e) (w 0x52c0dd83d30d76 0xc7c16086b08327 0x6ec001821d0326 0x154c45b41938296))) (q (q (w 0x76c0ef81830326 0x45c2bc41838296 0x224a10fc00f0327 0x105c18f82af0726) (w 0x14f41e985db110a 0x2ec11742c18d76 0x157c404833b0666 0x1a1431786950b6a)) (q (w 0x159c29b82c10bbe 0x1aec3f687250a7a 0x4dc007810308fa 0x6ec0c184190342) (w 0x2ee009814f03b6 0x1de41bd820911e1 0xabc111839303ee 0x176c3698567063e))))) (q (q (q (q (w 0x77c0ed81bb0d76 0x24e41e980bb0026 0x2ec00981df03b6 0x88c10488f4826f) (w 0x77c0ed81370d0e 0x87a009c0bb0026 0x89407881f7029e 0x2ee31a847d0442)) (q (w 0x1d7448383bb106d 0x53c0b48413001e 0x77c45b82090446 0x1cfc29c80bb03b6) (w 0x1a741fb86350ff2 0x3a009c0130d32 0x13c420840bb8806 0x1a9c3548459082e))) (q (q (w 0x35c26140f187a6 0x13dc25f84890a4a 0xabc07840d78886 0x14f42aa877f0726) (w 0x1aec387831f0676 0x35c22c41378bb6 0x1cfc36285551032 0x1fe435d833b0666)) (q (w 0x193c2ea85db0246 0x19e447885af0d5e 0xb7c12040d78cfa 0xabc07882591002) (w 0xc7c2d983930f72 0x1aec2aa85db026e 0xce409a88e6826f 0x5a6081800f043a)))) (q (q (q (w 0xd9c066881b0481 0x1ee41c9838f0a66 0x1aec1ea831f0aaa 0x6ec0018169043a) (w 0x52e0a581df03b6 0x1fe439f86c5026d 0x6c438878e826f 0x1f404c804d00ce)) (q (w 0x1b44111813301ce 0x1a1c47b804d8412 0x76c0dd800f026e 0x35c001840303be) (w 0x25240dd81db03be 0x40c001841907ce 0x4c0a58403001e 0x77c02688ec81af))) (q (q (w 0x20fa026c94903b6 0x39e00980030806 0x3c081804d0d05 0x35c34980e70806) (w 0x21da009c0030026 0xc009882310ea 0x42c2ba81b8809b 0xc7440680ed04aa)) (q (w 0x1f44a480990e5a 0x39e17c862881af 0x132085c7ef0481 0x1014009800301ae) (w 0x16c31a40038026 0x1360dd89488027 0xdda02dc6d111e1 0x7542b040d78572)))))) (q (q (q (q (q (w 0x2742c341378b96 0x188404f85a48297 0xbd409b805882d3 0x176a02cc1210006) (w 0x52c2d3413783aa 0x2fc06181ea8297 0x22ec31d4183911e 0xd7420641db8c8a)) (q (w 0x1aec2b3844703fa 0x87e18f88ee83d7 0x1d0a02cc0590a2d 0xbc412b422f8bda) (w 0x131a12bc2e3046e 0x1b1c32242c185aa 0x99a178c6430c8e 0x27c2be425784ae))) (q (q (w 0xb6416940a18142 0x1fc1a1873485a7 0x94a17cc74f0e26 0x1e1c00f831b05be) (w 0x1fc04c401f8e9e 0xdd433842538e26 0x19c105887086f7 0x640dc817f0f1a)) (q (w 0x8ec3a782531156 0x1fc00f83b305f2 0x26200fc7110e26 0x1c4c03f801f08be) (w 0x8ee1ba858c803f 0x94e1e981d50f89 0x7c396807d0e25 0xbe61a188fe803f)))) (q (q (q (w 0x1d3a1ddc4bb0599 0xdd431343cb8722 0xe8e08683a287ab 0x1e02206c0410f4d) (w 0xecc3c144c780f6 0xdd61ba867289e3 0x1c44462453387ee 0x12321e5c3cb0e9e)) (q (w 0x14d60b386b7057a 0xf2e38983cb11c1 0x1d12129c16704a5 0x79c39e45538876) (w 0x165a2afc0cf0192 0x1c4430145699252 0x123435b45758e9e 0xb2c11d816709c2))) (q (q (w 0xecc3c181c50aea 0x7c3dd8375055e 0x12363d883cb0e9e 0x94e1e582af04a5) (w 0x1e0c23a87030d6d 0x10ec27083b30a66 0x236c11d84630376 0x12342ba82cb04da)) (q (w 0xf2c3a783570716 0x1c4c26386c8891b 0x1eec0e485350476 0xdd43d884f1003e) (w 0xd0c1c7437589c2 0x1c4c3a783750a67 0x180c1c74375891a 0x14d603d8734891b))))) (q (q (q (q (w 0x100404d825306f5 0x180c16582538476 0x1c441ba83cb0e9e 0xdee27087b109e2) (w 0x8ec231809b0aa5 0xb2c13681c303fa 0xd5c1d986030f06 0x1c443a783cb0716)) (q (w 0xdec1ea801f0f76 0xe7c0ca401f89c2 0x220c129423b9002 0xdd41e5874f067a) (w 0x1c4c1d987830e22 0x13843d8874f071e 0x1d3c3898533003e 0xbcc400401f803e))) (q (q (w 0xdd600f86ba84a7 0x19ca1bdc5f70c15 0x5c18d438b8ef2 0x14243bc439f8036) (w 0xf2e00f84468767 0xf560dd89490ed1 0x111e1b8801f0bc9 0x16da270c7fd0c75)) (q (w 0x7f41c544f1813e 0x14bc2b645098c76 0x142600f85090572 0x1df2297c01f0fb9) (w 0x1b5424043b38766 0x8dc1b54481803e 0x15ac1a74237846a 0x9ec08b845b07de)))) (q (q (q (w 0x7c1ff870509b6 0x16bc04d858e869f 0x27c2eb40a18142 0x7c06e884a87df) (w 0x8cc225846687ff 0x116e17982fd086a 0x1a2a26dc4470c89 0x42a299c883088e)) (q (w 0x7c248410b8e72 0x2641cf81828923 0x9940d7455380fa 0xe4c29982cd035f) (w 0x7c3f6872f0f72 0x16da299c35706ce 0x19fc34e82b911e6 0x7c36f86fb088e))) (q (q (w 0x1442299c3570a66 0xf4c3bd851f04f2 0x804369871f02ca 0xb2c1c582af0b1a) (w 0x110c220839304b2 0x250430185370e56 0x19dc33783570fda 0x1b4a13cc01f0ce6)) (q (w 0xae43de894108a2 0x19cc13c866b003e 0x9e61ab85330cee 0x14ea1c5c1fd0901) (w 0x194c2ef860304b2 0xe6c1f844518d0e 0x204424482470a4e 0x11441e986a90d4e))))))) (q (q (q (q (q (q (w 0xff41d58357102a 0x36642d80d887e3 0x180c12c85810b9e 0x172431b860b0c86) (w 0x110420083f10c82 0x11e41d583fb0886 0xf9c20c835708f6 0x1fb4395847d09de)) (q (w 0xfc600f870f0efe 0x13dc2e780d90911 0xdec2ed845905da 0x100432183d31032) (w 0x18dc305860304b2 0x804320863f0b92 0x10641f881fd03fe 0x155429e827907ce))) (q (q (w 0x7c387877f0d76 0xb2c1c940d98aa6 0x3641c5864887e3 0x11bc07f40d986ae) (w 0xa7c3f4832f0a76 0x18f41e982b90f7a 0x7fc2e486370c86 0x14f42aa848103fa)) (q (w 0x7c36f86bb0df6 0x7ac04f85ba8717 0xe2c3418649003e 0x9e41ab80d90802) (w 0x33c1d7842c81b3 0x180c06781810717 0x6be0d78392885b 0xc3f6872f085a)))) (q (q (q (w 0x36600f80d906ae 0x10b639787e11001 0xd5c00f84518fda 0x9e406c8401046e) (w 0x8dc1ab845081b3 0x12e4123828088a3 0x110c20080bd0ce2 0x11e411882b707fa)) (q (w 0x140c40a881108f6 0x1fb436f84ef0e56 0x19341f3835708fa 0x7c0fe85d10cda) (w 0x94c44142318cee 0x3c06e890b0596 0x19c433783930806 0x10040018611003e))) (q (q (w 0x91e00f847d0e4a 0x14ec23c818b08b1 0xe6c1e080f70b02 0x105c19785cf095e) (w 0xae444c87e9053e 0x1dfc40c82470cd6 0x1cac37d853d0aaa 0x1fb436f86bb0e1e)) (q (w 0x19341f3841906ae 0x19c41e985d10cda 0x9e4118863b0802 0x36600f80d90cee) (w 0xda447f86f508c5 0x13c40f540f786ce 0x7f423d83f70cfe 0x7c3f6872b09b6))))) (q (q (q (q (w 0x7f423c843b01ee 0xd5c3f6872b09b6 0x7ae200801f01b2 0x18e402806303e5) (w 0x7c3f6872f035d 0x11441ab88ff0c06 0x6be00f80d903d6 0x7ae3bc834f0acd)) (q (w 0x8c6235840501dd 0x42c1f082510856 0x91e1b480f70c06 0x1f418d82270c05) (w 0xfdc2798370844f 0x4be097811e84a7 0x118a13cc8ff0f3d 0xa0617e8523078e))) (q (q (w 0x94446d842b01dd 0x90408580f707c2 0x3be47f84050502 0x101c09a83f7113d) (w 0x100c06088a28503 0x11d40fb82230502 0x1ec1ba856708f2 0x236c378843b03ca)) (q (w 0x3bc1b3860300c6 0x23fc1ab87b90726 0x10ca060c0d9035e 0x8cc23184f5078e) (w 0x13f4129852081df 0xd5c20080ef0876 0xa0438483f281df 0x7dc110822303ca)))) (q (q (q (w 0xdd42b3847908ea 0xdac21583d90532 0x9e422d88010876 0x30411b893501de) (w 0x3640d788ff06ae 0x118c1e484308183 0x18e47f806281df 0x6be0f287a11101)) (q (w 0xbcc17e80ef0625 0x30433780d9048e 0x10ec3a4821481df 0x163423181bb02ce) (w 0xe4c441826d11b6 0x3641ab83670c06 0x30431d81fd0cde 0x91e00f85008467))) (q (q (w 0x19ac15c835709c2 0x2ea119c0c10466 0x135433981ab01ba 0x6ec308847d1282) (w 0x1bc446d888d00d2 0x10ec301839304da 0xd5c077867100c6 0x36411980c10cde)) (q (w 0x13f42e940bb803e 0x4b443440ef8182 0x24ec41a8223026a 0x304400842b035e) (w 0xa4414c82790892 0x8dc077845b06d6 0x2ee05d80d90466 0x30640082f30ab5)))))) (q (q (q (q (q (w 0xb3c0fe84910d15 0x19bc39c86410802 0x36605d8357118a 0x190434381370b65) (w 0xc7c06c88c50d26 0x36600f80bb0686 0x33c1c580030301 0xd0c06c88c5003e)) (q (w 0x1ef444940d98176 0x7c3f6872b08f6 0x4b60f5867e81df 0x3ba09bc5090cd5) (w 0x136c18f835703fa 0x4dc1ab80bb01b2 0x2ec06c831f06ae 0xf542f6821481df))) (q (q (w 0x7f4201800f02b6 0x1ef209bc01f0c7a 0x4dc0f5c31f06ae 0x3be05d80d901de) (w 0x53c0f2805b01cd 0x4b40fb82230442 0x39e0b5888080b7 0x16c007813511e2)) (q (w 0xd5c00f834b126a 0x16e11b866b05ee 0x13aa096c0410009 0x7844a4413787ee) (w 0x3640f5805a8467 0x1dca02dc0ef0176 0x53c0dd814303da 0x12040fb82230442)))) (q (q (q (w 0x37423e872509aa 0x7c007866b0c26 0x1c8a0f5c4030466 0x7ac33e42338082) (w 0x8dc02d84010696 0xd5c05d82f701b2 0x1b4447b405b81de 0x1ef206cc9351182)) (q (w 0xd5c05d805b063e 0x2ee13d851080b7 0x18f2077c3d31251 0x14b20a5c0a10296) (w 0x10ec28941eb803e 0x1fb44a085e90a6e 0x94e318801f04f6 0x160a140c01f0a15))) (q (q (w 0x18a2148c59501ba 0x944118429982d2 0x23fc215860307c2 0xda41a180f70216) (w 0x16c12940f786ce 0x42e02d862706ae 0x18d41ab81690bfd 0x13da0b4c05b0c52)) (q (w 0xf4c44281b11032 0x18bc0c7844108de 0x155420088110fa6 0x1aec39584e70a7a) (w 0x171430481c50fda 0x7c31a86230c56 0x8c6201810a831f 0x9643108357031d))))) (q (w 0x23142a9862d0c06 0x5a402d862d0216 0x20bc119862e82d3 0xfc420086090b0a) (w 0x42c46286030006 0x7c007805b0c5a 0x31f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(1,136352395354206),(2,9664774160),(7,11677712430),(9,1117015867252219962),(15,95),(16,8929260069003407507606),(17,891813343278465159),(19,693282995252667918627511648273),(21,1053959968669909081),(25,15827639704705904508939),(27,8117486230121823240336),(29,14362787926),(31,82209907429036952849022983),(38,14429904953),(40,1094498417932353582),(44,1117019163707097182),(45,133605495595067),(48,12618009843415447429145),(49,9187577553475373564119),(69,46528578015425499835378629327546630152),(80,123154966519841),(84,1097763),(87,2028404386284037923462673126735878),(89,8929287092249566265450),(90,1400966),(91,12349530278),(92,1859718),(93,199018786078811),(94,14905419600110310195234),(95,1384582),(96,69521647356570215791648968),(97,1482886),(98,1053944029375701134),(104,194621209362531),(107,1504258906900848654),(108,1121522764005646438),(113,88859922021831174867181574),(114,10847144912192706764806),(115,136902151102633),(119,1657391190238568465),(120,7627097243045267550776388003233839),(121,55012618834602977764950150),(123,9187573050425502048471),(127,13873608934620693921833),(129,869295339906777135),(130,1558296054712639503),(132,103371643597290340931526678),(133,133606368059607),(141,247605539200129040543652315146),(142,10994736881380184383498),(143,11678351531),(144,14429905030),(150,79173830172687),(151,12685000875),(154,12953444525),(155,1630361895087595567),(156,15906513089),(159,1441187618913452079),(165,123158188392481),(180,1117026313083478208),(190,11289920813158069854226),(192,12215287987),(193,136352328245382),(199,74962366947158258297086126),(201,1072111691360831840131811246127),(202,133605831098550),(206,136355885326525),(210,1121523865060548665),(215,136903694753961),(216,15089887047994768236578),(217,8486511180284925698087),(219,6491118844266153468700924303376398),(235,62481180028238114666491172244628381713),(237,12766200846879239585856),(245,193520556802136),(249,136904500322512),(258,15089887047995372142626),(270,74962330076133125312413752),(271,118211593576471),(275,8412728729038246043831),(276,36271648796553706417479720),(279,3468280650622654742545),(280,133605495595183),(281,3800452647788931833873),(283,15034196169),(285,73450914484199096959172790),(291,53332488618016),(294,1360122824748253222),(299,1089997568090488966),(307,1035946125889290374),(308,1049465171511795922),(312,11142099159290017587238),(315,247615514129579596624601300998),(316,1121530463070650568),(320,6174761042),(321,136353803870266),(323,1035945570160394329),(328,8486322008206566809616),(332,123158187687969),(333,1657384043010334767),(334,517970588104065111),(335,1585333595798208585),(338,1089998668676251814),(352,111829881547431942942285874),(356,9187505493132019638417),(361,19109680895795185690677187267669344262),(365,916177787583101432530488442964),(366,136902151209143),(368,133605831131314),(376,599233709660938525574489964582),(378,14362869846),(380,136904567431383),(392,14564352151),(396,1121529912375042229),(398,118211594018951),(401,297140974714950986839901093940),(434,14942313113000029519938),(438,1585320401255530513),(439,183624952004622),(440,190222693007451),(441,100953940049925980071526414),(442,413),(443,1504258906229702670),(445,1116998272918487097),(450,3948026603128125538351),(454,1121520017039089872),(460,194620672491619),(461,194621209395299),(462,16242262243),(463,118761685377159),(464,15705358563),(465,1090000867967975467),(466,1859759),(473,14021182926792185053264),(477,1121529362149638288),(485,35738087718944),(486,1040450275608158358),(495,297137347494716228791800496162),(497,128108541313192),(498,13355929156955920621615),(500,1630361895557636173),(503,1008879988172398617),(504,123709555286161),(506,51681073520690),(511,463901001343385614),(518,58827831894033),(525,13355924648406880313355),(529,100954456558789183211757615),(531,1878064824006098994),(534,1032511513968596814163297927259),(546,13724918087124272185396),(547,7181402203),(549,12416630963),(550,95667175825457),(553,114861530212022954393804848),(559,1089989317391147143),(560,255044061059643067450268180494),(564,1121523865061097589),(574,3539038),(575,14351864145614343323654),(577,14315123789751604543522),(578,14942159955973048975366),(579,15089733908562725388294),(580,15089887040847405711394),(581,1896072624640409638),(582,125359426830536),(583,3547451),(586,3252489),(587,14647165183078376472610),(588,3350797),(589,3514641),(591,3252501),(592,3318037),(594,3514649),(598,3318049),(599,3187043),(600,614054529363309102598229131288),(601,3186983),(602,2150183023526277184971203076702218),(603,16309330098),(605,136905439715529),(606,3350823),(607,14942313105852063088706),(609,108211921663782136115421222),(611,14429593735),(612,28412708573288342992797710),(613,3837283081693209870350),(614,3186995),(615,12282355769),(616,423374103127646240),(617,3449143),(618,3547447),(619,963869287847886934),(620,3350841),(622,51681073520682),(623,544992186069549104),(625,911191878703055571515830378599),(626,1097829),(628,3947873480190300905486),(629,13355929156955450859567),(630,136904500322449),(631,3547457),(634,12953501875),(635,15052993570294320398402),(636,454634856505791657618867499522093308493890),(637,15436136550),(638,127008090284167),(639,2028466291749516060051783729364998),(641,3514703),(642,3187027),(643,16241442930),(646,1117016417009008840),(647,3514711),(648,199018786078794),(650,3514715),(651,16644096120),(653,1089950282311655439),(654,299612622926008835875686055961),(655,4464639043075850993704),(656,15704572010),(660,14362484822),(661,12322906983029065572432),(663,53332488683552),(664,7121262966551994310710),(666,14497276039),(667,3416427),(668,3481963),(669,32946327961798488759795746),(673,13208332681419566800943),(674,202317321011297),(675,36573585135079580034859040),(676,8486326530506415587462),(677,864744460742484032),(678,3449203),(679,12618090910408166268950),(683,12416606359),(684,824256598411174023),(687,136904567161014),(688,1097752),(689,1228815),(690,1026919683100868776),(692,13577857559734986276929),(695,7084297404314104045593),(696,247615514018863101733507317766),(697,15100256345),(699,544992735825428536),(701,1099011914909532372),(703,15101198429),(704,36574323072387726801436706),(719,12953518129),(734,1116992769656299574),(735,2028466291749516060052333485178886),(737,12214911030),(739,1097786),(741,12885999680),(743,14315123807345938333762),(745,1097818),(747,15033483360),(749,544992186069614648),(750,1876102),(752,118761684885575),(760,1117010367546597430),(762,136351656190009),(764,29319808793399880902377504),(765,247607957310063223079140941863),(766,911160442019496553499058372642),(768,117269494144196338226946082),(769,125359426871496),(771,846805999452776386206116528150),(775,864770297587687439),(810,1504258906229186574),(815,79171347521552),(848,1008901983707070513),(849,105564794388529),(850,1504258906900848714),(853,125359158403281),(854,819754099772031030),(855,1117019166458323040),(857,423374103127654432),(858,3449209),(860,166583260119100),(861,3383390),(862,544999332895195192),(863,145657470096019569166547312004427082432546),(864,436900846807679008),(865,14564376787),(866,3481959),(867,4243233078744483151910),(870,544999333499224152),(872,12953428113),(873,58830852178000),(875,11142297321521979711530),(876,1035894441594331193),(877,3947963552182848315406),(878,1585320400987529296),(879,3506270),(880,2028466291749552949036331521163270),(882,11142315338119512449038),(883,13577348622738778431536),(884,8539496118570289373311757392994342),(885,1441187618846343216),(886,1711434386102509621),(887,1657391190573965353),(888,118211527385238),(889,11437247068317056942099),(891,14362394710),(892,12953518261),(893,3514721),(894,869298644146520118),(895,3481935),(900,1026919682966642856),(901,4464535439940503601184),(902,1657391190507315248),(903,3440734),(906,3481903),(907,206716307021912),(908,1053921483749416976),(909,116561924391046),(910,3449175),(911,58830180974640),(913,3800452647788931833870),(914,3547439),(915,13872496542762007986201),(917,3416445),(919,3416411),(920,1035891143059628115),(921,1612355193964904486),(923,8634085096041432768608),(926,16711983288),(927,3481969),(928,127005807689782),(931,1035927975893524519),(933,15101173905),(934,2028481148842970340628111674376226),(936,1666466560019808338),(937,29922832695026112912244742),(938,810742502202146832),(939,1666398390298755122),(940,13651135613327402033207),(941,2580783),(943,2434178864865653283477311055216692),(944,4464535439940503592992),(945,13208337187767973240879),(946,13208332681418425950255),(947,1693419987257720888),(949,1414193508939948087),(950,1612345298024849446),(951,7121204400513036157064),(952,74960116241692341310070841),(954,111829881506892948957519927),(956,208914390679612),(958,202317320814640),(959,3449191),(962,12282085511),(963,1026944424662982860),(964,15200986377992186560592),(965,1121521666642092236),(968,1950085030084952078),(969,1711431637256339501),(970,13872496542212252172313),(971,8634112159971199967296),(972,136904768684149),(973,136903694680169),(974,136903694032953),(976,1121515066820534441),(977,1914089222441615402),(978,13577290083641479004199),(980,12953493680),(981,106115020210320),(982,869295894830579856),(985,12953518141),(986,1116994424628740273),(987,1116998823077920948),(990,6510313560),(991,202317321011280),(992,136354543091917),(995,128649974784093),(996,108203104088588605979025455),(997,15101296841),(998,788223404419432497),(999,16617053857906804222948496783427518481),(1000,990908478871994508),(1001,13873068562588792995896),(1002,208914994782300),(1003,53332622934048),(1004,123709823754385),(1005,544998783139381304),(1007,3947963555482121273361),(1009,12619077197077225750535),(1010,58830449524778),(1011,1504253958830006342),(1012,202317388120161),(1013,8296332500252484392701897606357010),(1014,3407966),(1016,1711434386572664924),(1017,8966144558197707735208),(1018,63778922938460),(1019,73148498417721920294600872),(1020,3473502),(1021,1950088878576943126),(1023,51681006338090),(1024,1035946675981140168),(1025,423369154989801494),(1027,4464535452035131523097),(1028,517290349550164463064228655564797193322530),(1029,14429569159),(1031,1855518784363036704),(1032,63144820470468388544544095762658066466),(1033,193520556802080),(1035,202317119627341),(1036,24696913997),(1037,133055337078985),(1038,1089998117913944265),(1039,133053189243030),(1040,1666466566462398514),(1042,1089971726882881671),(1043,1441187618846343200),(1044,1507511),(1045,522480785271013458),(1047,79168729915439),(1048,111829918476942290041921591),(1049,15369437304),(1050,98967590600794),(1051,423364756406353958),(1052,11437499272096421175334),(1053,53332622901280),(1054,1360113478899384337),(1056,12282159190),(1057,1414162722278776874),(1059,1504261105521393734),(1060,202317119225873),(1062,123154966773841),(1063,127005807263790),(1064,423374103060561962),(1065,1089970077414260850),(1067,98967590600762),(1068,11745280135),(1070,864790096045736000),(1071,105564861489216),(1072,423374103060537376),(1073,1035945574924869696),(1074,14832812243),(1075,134156727500975),(1077,282281160255261575416230772770),(1078,247606446115881703097323814922),(1079,827014675118119710667733123086),(1080,123708816982164),(1081,9187505475537685807239),(1082,14429905041),(1085,129204830912566),(1086,819734300642893839),(1087,15101198425),(1088,136902151110825),(1089,1026944424327389329),(1090,1657391190574424112),(1091,3579091724402445123609),(1096,136354474958935),(1097,128657893728352),(1098,14295900304),(1099,136354475982937),(1101,1053965472469172313),(1102,1089994262777110615),(1104,1026944424528707788),(1105,564568667813847565138505597096),(1106,129204830519342),(1107,13208386729564038815782),(1108,136345952133178),(1109,101167351849095),(1110,12952510521),(1111,12349530287),(1112,11745280145),(1113,1117025763930816617),(1115,1116991675178483832),(1118,7707615266241616572059408075653154),(1119,940871003257457556479508021282),(1120,136902151053457),(1121,1630361895557619754),(1122,1026944424931434711),(1124,11142315338119512449041),(1125,136355684065397),(1127,124806650757288),(1128,133050571571281),(1130,13208413755560050876486),(1131,1693419988130259000),(1132,202317320552465),(1133,136903225057464),(1134,544998783139414076),(1135,11437499272096421175318),(1137,136904298914000),(1138,14429642776),(1140,1053941280395296874),(1141,1035883995898519639),(1147,1035926881885814886),(1148,1117021357562339383),(1149,9150620988537844391975),(1150,79170877382671),(1151,16711983320),(1152,8633724777281293246507),(1153,8634112112688173015079),(1154,96722699510146236577939504),(1156,106115489980561),(1158,58830180712465),(1160,2434178864865468816027776591470626),(1161,15052993577442286829634),(1162,747804643539490373091471999016),(1163,123617129618052973334986786),(1164,411078048925814595148352666896638757109794),(1165,6510305368),(1167,1914089222441812010),(1168,1117016417008943248),(1169,20106601885204116591857456178595725346),(1170,1026944424595824785),(1171,125359426830481),(1172,202317119365137),(1173,6510321688),(1174,1441187618846343215),(1175,963876435814318166),(1176,79171347521569),(1177,57180913262609),(1178,16711688373),(1179,517965638221127735),(1182,1089950282312065105),(1184,63778855829596),(1185,117654254460986),(1186,15705358383),(1189,12282110087),(1190,105562780344367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2381883,get4 s2381883 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2381883 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee17982f70475 0x3c419781531245 0xa1415c87bd09be 0x1dfc14f823b06d6) (w 0x1c3c37d853d0aaa 0x40c30486df0d76 0x8dc20086290c5e 0x8c40078169031e)) (q (w 0x171431586230c6a 0x7c085805b06ae 0x40e0e286e881e3 0x88c11087ab0f69) (w 0x161416581f282d3 0x3c0ad87230082 0xd0c47f86210806 0x8ca0c7c01f0c12))) (q (q (w 0x215c09a800f105e 0x18c46d844903ca 0x63c1f881f30b0a 0x42c02d862f0c12) (w 0xd0c47f860301ee 0x89a031c0f1003e 0x3c41a1806311fe 0x1fb418f842c80c7)) (q (w 0x16c1ab86290f7a 0x42c03182370802 0xbf413c4063803e 0x18c02d862681e3) (w 0x18e00f870e80b7 0x1d8207bc01f0e15 0x104265410b803e 0x7c3eb418f857a)))) (q (q (q (w 0x8c61ba8518844f 0x20720dac3110369 0xc22119c603118a 0x7c1c44237803e) (w 0x94600f83528477 0xe1a129c01f06a1 0x7c1c1429f803e 0xbf600f830c85e7)) (q (w 0xc2a184c01f061d 0x7c1aa430b803e 0xaa600f82a8861b 0xa9a155c01f0555) (w 0x7c15642a7803e 0xc3e00f87da855b 0x200a188c01f0a39 0x7c4034313803e))) (q (q (w 0xd3e00f86bc8697 0x1fb21a8c01f08f9 0x7c36f4353803e 0xda600f87f886ab) (w 0x1ffa1b5c01f0fd5 0x7c3f34383803e 0xe2600f84f8870f 0x1b02007c01f001d)) (q (w 0x7c428438b803e 0xf2600f86d2878f 0x20aa1eac01f0d8d 0x7c44343d9803e) (w 0xff600f860687c3 0x21ba203c01f0d99 0x7c264442b803e 0x10c600f87f4885b))))) (q (q (q (q (w 0xfd2228c01f11b9 0x7c48643f5803e 0x116e00f87e488b3 0x1c7a1c2c01f0709) (w 0x7c430446f803e 0x11f600f86b288f3 0x1c8a240c01f106d 0x7c2304491803e)) (q (w 0x12e600f84dc88c3 0x24da264c01f09a1 0x7c10e44cb803e 0x134600f85da843b) (w 0x24ca26dc01f1281 0x7c08444dd803e 0x138600f85768213 0x162001c01f0005))) (q (q (w 0x7c1174059803e 0xbc600f82f0845f 0x20ea0edc01f03b5 0x7c2a344f1803e) (w 0x7e00f84de89e7 0x10da26fc50f05f9 0xdcc33241b5836a 0xddc32d437384f6)) (q (w 0x4ac1ef44378ce2 0x117a27cc417082a 0x1a3c1194501802e 0xcc419b84f68467) (w 0x79e0cd81e68663 0xcde04c807b0a0d 0x3a284c35d0ce9 0x45c216450b880a)))) (q (q (q (w 0xa3420a442d84f6 0xafc28c853d053e 0xafe3cd8412851b 0x144e158835b053d) (w 0x50a28ec3570ef1 0x4041ef452381f2 0x148e291891887bf 0x6de2778725036d)) (q (w 0x2f40de81f90429 0x36c0878115090a 0x1c940a3814501aa 0x11c28340db89de) (w 0xc9c11882f28a5b 0x199c44e87bc8463 0x214a299c379066e 0x824103808f0ede))) (q (q (w 0x14b42848532811f 0x14262dc809d0b32 0x262299c17110a5 0x14cc112452d8a5a) (w 0x22a299c6d10df2 0xf6c185802905a2 0x1294287817907ba 0x6141aa831309c2)) (q (w 0x23c34f87b7065a 0x1e400a88730c3a 0x19d42838633000e 0x6ec04b83370cce) (w 0x127c29680690a66 0x29425586d1092a 0x16e4284820d0d1e 0x15c04a4015809e)))))) (q (q (q (q (q (w 0xd3c2b388bc80af 0x9dc128408b86ea 0x1c1aa82810a2a 0x19d42f3868d0a0e) (w 0xd5c347860304b2 0x199c28486810722 0x1a043478391118a 0x39c429408f8a12)) (q (w 0x248204ac135126a 0x12c283417984d6 0x1a0404a8179066e 0x5e604780150a12) (w 0x117e04b845f0a0d 0x14f42fe4337866e 0xd2c1ba834f0312 0xb94001861d0392))) (q (q (w 0x179c32b869f0692 0x9ac157831f0b72 0x5e4302815d011e 0xcdc33380150b32) (w 0x13a408f80b28313 0x18cc43881f70412 0xa3c14a851b00ce 0x1a0449a878b068a)) (q (w 0x574347808f0a12 0x542cc81790c0a 0x9d41d1408f8312 0x57428d82a9028a) (w 0x1c9c33340b38b32 0xf7445985810466 0x179c32b84151092 0x1a7c347860304b2)))) (q (q (q (w 0x88c0fb88be82f3 0x7240bc814f02ca 0x25434f80030c3a 0xecc34d80b3001e) (w 0x1c9429e85550ace 0xd541a883750a06 0xd5c2cc85e70cae 0x1a04347860304b2)) (q (w 0xe4c15781390a12 0x1a0400a808f071e 0x204200ac5b90a12 0xd441ba84ef0ace) (w 0x1cac1a9408f83fa 0x2ce2778350812b 0x740a6810d0971 0x12445886330a0e))) (q (q (w 0x53c2dc809b0b32 0x7600a86470422 0x191c00e815b0c09 0x1004459401d802a) (w 0x1e2c23784170d36 0x1a3c1c8838f055e 0x166428486810e96 0x5432385b90136)) (q (w 0x7543758632829b 0xd9c44181f30d3e 0xdd4273853d029a 0x16e404d85990d1e) (w 0x142434080150c8e 0x45c1c14015803a 0x5360598214803b 0x19120b2c5590a91))))) (q (q (q (q (w 0x34c3e641798802 0x8ce16a82808313 0x16fa135c2d50619 0x51c00741198232) (w 0x169c039860a84eb 0xd262fa837a866f 0x3a1bdc8830721 0xdd440743a38806)) (q (w 0x127e16a8308892b 0x18a10bc0b3042d 0x14f2274c4250a9a 0x1052284c41706ea) (w 0x1cfc373453382ce 0xc222a3c369092a 0x25423b45498a1e 0x15660ad84948aa7))) (q (q (w 0xd4a1b9c3730551 0x1bfc1b44427884e 0x15ae04a87788ab7 0xda22b6c14f08dd) (w 0xb7400145758f46 0x16ac04d86390076 0x22aa16ec5290b16 0x26416e892f03be)) (q (w 0x26c31c803b1082 0x1bdc294858b0b56 0xb7612183ce83bf 0x79e23181e708d5) (w 0x10ec294c3f70aa5 0x15de15c846e8aa7 0x204a2bcc4d506a1 0x15e40d5458b86ba)))) (q (q (q (w 0x173615c823a8af3 0x11622edc0691161 0x7241a745e5829e 0x15d613d85748bd3) (w 0x12422f6c35d048d 0x25423d45f58082 0x524480882e812b 0xc9427b4149828e)) (q (w 0x1d9c30c45f78642 0x156c29545ff8c3e 0x88408387088a57 0x137c1aa46078446) (w 0x59c1e544df8492 0x1896025880a8c47 0x10c204ac1fd0129 0x16fc11b4637887a))) (q (q (w 0xe6c06f83c48c83 0x18d40e2862081bf 0x192e3fd8350878b 0x2321c1c17b0705) (w 0x39607280f901f6 0x3e630e80730b71 0x25423b82ef0889 0x3ee1ba856703fa)) (q (w 0x13a2188c2b90621 0x1cdc33e44e9872e 0x194e194857c8c9f 0x127a32ec15b0ef9) (w 0xc7c26f449f8492 0x199615c884c8cc7 0xc62334c2bd0555 0x7740bf8449036a))))))) (q (q (q (q (q (q (w 0x6d60b6822482ff 0x77612d825f0821 0xca412dc07305f9 0x191c160863a84bf) (w 0xc6632286430c72 0x191432184e90c8d 0x13a60e185b68893 0x872169c22d05a5)) (q (w 0x1a4185421d889e 0x1a9e10087928cdb 0xdc21b9c373086d 0xabc262872f0afe) (w 0x19c21b8c42d0dca 0x10de32d858d0caa 0xe00181e11051 0x7862c786a11079))) (q (q (w 0x24aa262c55b0ca9 0xa7e11d829f0652 0x15fe2d281d50c69 0x16142c385f90b19) (w 0x19fc44985748cb7 0xf14304466b8cd6 0x1aa60e28826878b 0x196e2c782b90cb5)) (q (w 0x8da188c1c90621 0x1cc2da46b18492 0xbd4001803a8d67 0xc2c359861885eb) (w 0xbdc07846b38d62 0xa24115838881e3 0x113423e42f7854e 0x22843c389248713)))) (q (q (q (w 0x17c42ff46b78e96 0x118235dc1bb0006 0xf8a230c04102ba 0x100421543e384da) (w 0x1b0612488d48d7b 0x190a363c1170971 0xaf429946c989a2 0x1b2e0ad84148a67)) (q (w 0x1b362c3894d11b1 0x120a367c07309bd 0x6f40e0860104e2 0x45402183fe84e3) (w 0x1b4e03a86f28c03 0x120427381a30dd5 0x7f408b8375070a 0x18c41cb862e8dab))) (q (q (w 0x1b8e08b86d68dbf 0x18e2373c6030721 0x253424846e9898a 0x3c20086430072) (w 0x18f2379c0470096 0x1b2432483431236 0x2dc0dd831f0c76 0x5c18d86f30c16)) (q (w 0x1ba400c801b0802 0x190c01c80470b0e 0xc140d540178802 0xe6c293891709c2) (w 0x13541b486c50782 0x17ec25c40b786a2 0x10f441846c987ea 0x1bce1ae82308dd3))))) (q (q (q (q (w 0x134237ac94d0ef9 0x1c3434d46f783aa 0x165a380c6970d3e 0x1252160c5950582) (w 0x11e4314444d889a 0x1c16287830a8e07 0x151e0ad85470715 0xcbe1b1832f0f79)) (q (w 0x11041a782eb08e9 0x139c10a820509ee 0x104c1ed83750ace 0x145a1b1c3750a7a) (w 0x59c322447580f6 0x27400247078b2e 0x165a384c07b11ca 0xd741d9470b8082))) (q (q (w 0x1c3e475867c8e1b 0x3ea012c025007d 0x6c420e803f8aa2 0xfdc42183eb078e) (w 0xd4424783690a72 0xfa07dc1fd0a52 0x1d7c209403f8362 0xfac1e380fb083a)) (q (w 0xda429c873f1086 0x14a41778351091e 0xfdc04a828b03fa 0x3ec13086be81f7) (w 0x11bc20981c10516 0x13bc1b4873f0dd6 0x7f429482ef06a2 0xfa04ac3f7012a)))) (q (q (q (w 0x19642f580950ed6 0x7f41a8848f0d22 0x3ee31a869d07ee 0x7f407d817707e9) (w 0xf6c3e740fb8c6a 0xf1e263850684c3 0xc4a07cc00301f1 0x17ec364841d915a)) (q (w 0xd443928145028e 0x6ec36481aa89df 0x141e111822503ee 0xd4426a84ef029e) (w 0x26422f866689df 0x195c277806901f2 0x146c001861d0d1a 0x141a07cc6050c66))) (q (q (w 0x14b222fc35109aa 0x4249450780d2 0xf6c1ee82d70052 0x199c270830b011a) (w 0xc7c34f85b90376 0x24d437c8015078e 0x10c0b88853124e 0x179c277845f008a)) (q (w 0x1874347868d0cae 0x143c252804f0006 0x18cc1aa85070da2 0xa630280f90cea) (w 0x541e3893d0bd9 0xd6c179408d8cce 0x13bc02182a10b7e 0x97c03082450496)))))) (q (q (q (q (q (w 0x179c2dc889d00e6 0xc30e868d0cae 0x2341aa86fb0a1e 0x18cc33a80290d02) (w 0x156430240298c0a 0x16e404f8226811b 0xa6a07cc0290c8e 0xda439f864708e6)) (q (w 0x181426480290c0a 0xa432385b9013e 0x7ec31940f981f2 0x13da113c0290c8e) (w 0x14bc1c58359056a 0xd5437d85130662 0x544113847c8663 0x89e01486470c0a))) (q (q (w 0x5560aa81d10929 0x1814014822f0c8d 0x199c1bb80e4845f 0x1a403e84b3010e) (w 0x120c0128055028e 0x12942818715036e 0xda41a882270936 0x7440e5861d06aa)) (q (w 0x179c28d822f0386 0x26c30281590d1a 0xa432385b90b32 0x54046402591a2) (w 0x1a7a02ac0290c8e 0x9402a81d509da 0x16e407c86810d1e 0xbf2012c0290c8e)))) (q (q (q (w 0x92014c249064e 0x101401240558806 0x236196825a810f 0xa9a072c4030d35) (w 0x542f640f9869a 0x14a40c6821682b3 0x19d20c6c1b1040a 0x180a0acc2b902b2)) (q (w 0x72e0ac86810d1e 0x746157856d0d35 0xd0c2dc86cf0ccd 0x1a5c18f821d0d3e) (w 0x1a0411281bb010e 0x14741c7421d82b2 0x7dc1ba8567043a 0x1a6c0ac86810446))) (q (q (w 0x72c1c741d183a2 0x166210ec1590d02 0x1efc0b388b30592 0x564340868f08de) (w 0x874113c2af010e 0xdd429e86470d36 0xe4c34041d183a2 0x72c1c8421d82b2)) (q (w 0x7460e881590d02 0x1a040e4887f09a1 0x1a7c043869702b2 0x1e2c10e422f8b72) (w 0x1a040e88235045e 0x22ca117c68f02b2 0x8bc15783c90976 0x1540e8869b010e))))) (q (q (q (q (w 0x1a7c37b85b880ab 0x564340868f0f16 0xc32380870d2e 0x74618f80550c3a) (w 0x8be0ac83910d01 0x8bc0e882350395 0x14f411380e48397 0xc323802506ea)) (q (w 0x3960e580550c3a 0x1a6c38083f7057d 0x9424a81bb0806 0x14f40728647002a) (w 0x1874001808706ea 0x39410e401580aa 0x540b38599124a 0x1874001864701ca))) (q (q (w 0x1a3c0ac868100aa 0xc20285f2802b 0x229c2058480804b 0xe4202ac3690d8a) (w 0x374081854109c6 0x169c2dd83d30b46 0xe4439f84e2810f 0x1341e9845d0aba)) (q (w 0xc7c201800f010e 0xd0c2dd85b30f0e 0x5740c7408780b6 0x168c028857d01ba) (w 0x21c00184030fb2 0x16cc3c3834100b6 0x16d41a185bb07a6 0x21e21e840680a3)))) (q (q (q (w 0xc7c02885bb002a 0x14620083430b6a 0x1adc2be840d0a15 0x1442db85b30b4a) (w 0x40e21e852881cb 0xaf42be805b0fb1 0x16dc2d987870792 0xd0c2dd83d300a2)) (q (w 0x21a028c0e50b6a 0x541a185bb063e 0x14607285b500a2 0x16da043c55b108d) (w 0x239404c40e58802 0x5641cf856082b3 0xe5c05d405180a2 0x63e0ae801e82b3))) (q (q (w 0xa9a0e5c2930775 0xc24192838104ee 0x143c281824909be 0xc0c12941d186aa) (w 0x844240421d86fa 0x87418442278972 0x74210ec2490d62 0xe041818377008a)) (q (w 0x140c2878515043a 0x3e4179421d86aa 0x9ec06f827681f3 0x173c2578105055a) (w 0x3e415a82b106fe 0xda428a86fb0d8a 0x92416882d506aa 0x1a400381d081bf)))))))) (q (q (q (q (q (q (q (w 0x167402480990ac2 0x3e605085af0b62 0x16841aa850301bd 0x16c42d4859d01f2) (w 0x131c2b040df8b5e 0x37c0e8c5ab020b 0x23942d540df8142 0x28402480f90132)) (q (w 0x168410e81d081f3 0x16c42ce80df01f2 0x28206fc0a10b5e 0xac417940f9820a) (w 0xdba10ec35b03a3 0x10142d0422f8086 0x9dc10e85bf045e 0x1674122824b0602))) (q (q (w 0xdfc128421d8b62 0x1902117c27d054e 0xad415883810fc6 0x9ec0724235854e) (w 0x145410e822f046a 0xd5428c85030a1e 0x16bc2d8859d06ea 0x3e42d580df0b6a)) (q (w 0x26433685aa81bf 0xa04287837d020a 0x37c2b0804706aa 0x7ba050c0a10b5e) (w 0x37e0bd8839027a 0x5a2072c0a10b59 0xcb433b40f98006 0xbf418482d50b5a)))) (q (q (q (w 0x5a6001844a827b 0x5210ec0030f6d 0xe54210822f8872 0x3c41c74235859e) (w 0x92e039831281e3 0x94e001853110f9 0x138212dc2bd08c1 0xf6c15b84170426)) (q (w 0x114a149c3750a7a 0x8540e681d30a76 0xcda0e6c4f70362 0x169a0e9c07301ca) (w 0x2742b040e581ca 0xade2bb8630856b 0x4ce09981310fa1 0xafe1b083fb0861))) (q (q (w 0xb2641a816f11f9 0xb2442b81170ae9 0x5bc0b888e907ee 0x5ec0a0864a82e3) (w 0x10414842c98706 0x354057801c8603 0x165c2c281170902 0x10c02285910b12)) (q (w 0x5bc091814f0082 0x15e2091c0cb04a6 0x26411080690376 0x4c401c84010602) (w 0x5bc06582530246 0x1a416441238006 0x520b7c0390132 0x10d400a42c98866))))) (q (q (q (q (w 0xc2620c839c8607 0xb8a1a6c42f0029 0xb7c00a42e38832 0xd6620c84ba85bf) (w 0x521adc4191035 0x106440f436f8af6 0xe06433801486fb 0x521c1c4191195)) (q (w 0xb8400a4195832a 0xe7620c87f685c3 0xbc2010c4190041 0x106428042f18832) (w 0x95e20c82568777 0xa9202dc05b0029 0x1fcc00a42a58832 0xc6620c8318878f))) (q (q (w 0x52210c4190891 0x5fc00a442f896e 0x5fe20c8824802b 0x9d20e5c4190395) (w 0x1c0c31e42758d46 0x10c635789288833 0x85a219c1670929 0x70c2d244358386)) (q (w 0x11260bd83128873 0x112e1b48397123d 0x182222fc5750c4d 0x1186318862f0f92) (w 0x1086305817b0841 0x182a239c4c70bad 0x124e32186450f92 0x7224dc4f10c51)))) (q (q (q (w 0xeec04c401d82f6 0x1b8413544b780f6 0x8dc185801100da 0xd5416a850f0a2a) (w 0x1854172833d0076 0x18442d1831f0b82 0x153c38e80628023 0x1a403d803b00db)) (q (w 0x18641e882a4846f 0xeec01d829d0a12 0x6400d800f02ba 0x160c15780990096) (w 0x8dc1c8801106f6 0xc7c30b86110b86 0x6ec3d983488023 0x7cc30f830f08a2))) (q (q (w 0x185c00883570d56 0x1bf41114011863e 0x6e04f860b1182 0x1b9a11bc4c70b85) (w 0x5d4181426b8c2e 0x1604365850a853b 0xd3c29e83dd0c32 0xa4c1ba84e109a2)) (q (w 0x18342e0860b0692 0x13b430f82af063e 0x4dc2f742a58c2e 0x1aec20084050c36) (w 0xa9411286110c12 0xda429c83750aaa 0xa9630b86b709da 0x9ae15287cb04d5)))))) (q (q (q (q (q (w 0xbec02b81310415 0x9ac298837b0722 0x1bac30440578c2e 0x4c410888108263) (w 0x170430a860b0692 0x1eda105c61f0c1a 0x82c298805d0126 0x9cc1ba84e70ace)) (q (w 0x180c3558259068e 0x15e30b805706ae 0xd5c30182590115 0xc7c30b860d0b82) (w 0x17fa02ec61f01ea 0x155429e83b30e82 0xabc18f808b8ace 0x1bb413040938722))) (q (q (w 0x186c1fb87bf0efa 0xd841af85ff0802 0x14f42aa85670126 0xc7c30685c10c2a) (w 0x3d4308809b0c16 0x168c1c882af0c3e 0x2204304805d06ea 0x8940fb86fd0376)) (q (w 0x160c04d860b0446 0xd5c35c405d8b46 0xabc02983910dca 0x104a029c3f708de) (w 0xdd4162853d0b02 0x1864203801f07a6 0x17bc029861b0802 0x1bf407a816b0c12)))) (q (q (q (w 0x170430f87b703ee 0x1740a7831f0c1a 0x15c2c1809b0c16 0x21ec30d401f8b46) (w 0x17bc129840d098a 0x4cc356816b0c12 0xd0c1a286030076 0x182c02e801f068e)) (q (w 0x185c02b85830136 0x41c3d0401f8b46 0x15e1ac848c80a7 0x48c262405d8726) (w 0x16c09a803b0bde 0x13b41c781e70b06 0x100430c839307c6 0x14c356861700ba))) (q (q (w 0x9b43cc4053803e 0xd5c301872b0faa 0xabc3be838f0a7e 0x14c22c861a80bb) (w 0x185c4938583029e 0x2443db4053803e 0xe3c2c1809b0c16 0x168c30b8053124e)) (q (w 0xdd40454053803e 0x11440dd805b0be2 0x182c11181f7044a 0xabc16585830136) (w 0xe3c1c983570c06 0x7c30f85a30c2e 0x220437e408b80a6 0x160c04d860b0446))))) (q (q (q (q (w 0x22c2d18617124e 0x1df200fc01f00a6 0x11ec404837f02a6 0x10041ed85810c36) (w 0xd3c29e85670a72 0xdd41b4830f09c2 0x134430c84050bde 0x8dc44b860d0b82)) (q (w 0x8940dd81f70c3e 0x1edc30486fd01ea 0x2742c185310036 0x7c309809f0c16) (w 0x44493401b8b46 0x26c04f85830c26 0xc3a00fc5a30c2e 0xe4c301835b0be2))) (q (q (w 0x187c0dd8617071e 0x182c103822103c6 0x14e008801b003e 0x14c3098339061d) (w 0x8840dd81e30c3e 0x168c00f860b040e 0x225c48d401f8036 0x160c00d8935046e)) (q (w 0x168c04f860b013a 0x186a029c6110c26 0x245420084970222 0x12cc30c83dd0e4a) (w 0x12ac26884e106a2 0x2942f785f1094e 0x1854027816d046e 0x53c1bc81850b82)))) (q (q (q (w 0x6ec49a861f041a 0x22e029801b0df2 0x66c0c8801f0701 0xc0a048c01b0df2) (w 0x24445188a110ca 0x21c4045803706ce 0x1be40c8819b0332 0x32c0638617040e)) (q (w 0x7e029801f0036 0xd241ba84e70261 0x182c04d858309da 0x168c30b814f003e) (w 0xd84408401f80a6 0x4c410883db039a 0x139c29e85670882 0xd242708375069e))) (q (q (w 0x1adc27685f10c3e 0x1854305809b0b06 0x168c30b860d0b82 0x1844029801b030a) (w 0x6e00d801f0f52 0xd2200fc2cf0605 0x18642ff83d30f12 0xde1ba85550c3e)) (q (w 0x186c30881370a15 0xda429c80370802 0x13b42f882af0c12 0x942029c6170d6e) (w 0xb4416b80710ae2 0x170430a86b309be 0xd5428a850f0b46 0xec2f884010c32))))))) (q (q (q (q (q (q (w 0x22c223861a8117 0xd5c28682590c22 0x1adc27680530722 0x5f41fa40538c2e) (w 0x110c032849d099a 0x128c00d834f0112 0x1024229408b86ea 0x8940a785fd03ae)) (q (w 0x170404581bb039e 0x159c2aa853d0c1a 0x194044408b86ea 0x88405e81bb0942) (w 0x22c0fb81ff0402 0x9c18582d105ae 0x6c2e0861500da 0xd5428783750946))) (q (q (w 0xe44157818e804f 0x14c2c184030bde 0xab2045c6190c3e 0x264358803904ee) (w 0x1a403885030a1e 0xec12484df06aa 0x185430188c504b2 0xc7c2d186170b82)) (q (w 0x100430c808b0c22 0x22e02088a480e3 0xd5428182bd0855 0x14c2c1861100e2) (w 0xec28783fc80e3 0x1a42e1807b06aa 0xe402085ef0132 0x14c2c1831f00e2)))) (q (q (q (w 0x9c047860a80e3 0x170c03d803b0be2 0xe4304809900d2 0x160c30685c10c2a) (w 0x9641ab861f00a6 0x185c1c786030c22 0x100401b40278b46 0xd6c02d40378be2)) (q (w 0xd54281842b006e 0xe3c3018611055e 0x9e01383930c2e 0x9a01bc6bd0c31) (w 0x131401b402780e2 0xc2c27f82fc806f 0xe401e809900d2 0xd54281850f006e))) (q (q (w 0x170c00385c10c2a 0xd0c3c582850076 0xabc0298583063e 0x185c308802703e6) (w 0x1740ae884e806f 0x14c2c184010c36 0x9c01b861703e6 0x1314045861a807b)) (q (w 0xf430c405d8a56 0xe3c02d803b00ba 0x7cc1578611006e 0x14c2c18617004e) (w 0xdc0088056806f 0x9e30b802703e6 0x109a01bc09f01c9 0x85c310403d85aa))))) (q (q (q (q (w 0x15e26385ca80a7 0x202c04c87090bad 0x1c610880de80bb 0xa72045c309079d) (w 0x6c27840918876 0x460088613063e 0x24e00d84f10c25 0x29631489430935)) (q (w 0x6da063c6530b1d 0x15241aa40df8082 0x8cc2388426820f 0x4c60bd82d50996) (w 0x112a036c06d0cdd 0x13409f416b87ee 0x1d54023871a809b 0x85c034809b0132))) (q (q (w 0x8fc11e823900da 0x33406780c910ba 0x33c06684d70b66 0x6ec47f831f0192) (w 0xed41d7836f0e7a 0x217431681fd047e 0x11e06480cf019a 0x8fc1da83af06dd)) (q (w 0x21740fe810280db 0x33c06480cd00da 0x11e31680470d26 0xe7427381bb027d) (w 0x100c2008375001e 0x33406780c910ba 0x21740fe80470d16 0x33c066862d00da)))) (q (q (q (w 0x2cc02640478192 0x59c267814c809b 0x13400788b10b26 0x33c064885d03fa) (w 0x11c316807d019a 0x6ec39e8770808f 0x13606680c9019e 0x16ca059c1fd0995)) (q (w 0x1ad442e804d0f2a 0x11c2af869300c6 0x33c06684d700da 0x2d407941038192) (w 0x56c0078049098e 0x18b40fe814d029e 0x33c064885d009a 0x3ce0818047019a))) (q (q (w 0x164c2d9809b0865 0x33442e804d01e6 0x11e02380cf0192 0x1360678181085d) (w 0x111a03fc07f02fd 0x19ba079c66f06ba 0xc7c081c7bd06ba 0x14ec3f4417d91fe)) (q (w 0x19442ec81bf08aa 0x155407f832f0c2e 0x1341c183750a7a 0xcd415c80470006) (w 0x3fe0be86930206 0x3fc46b84010d0d 0x1a4c1c183750aaa 0x134079868b02fa)))))) (q (q (q (q (q (w 0x135a026c0470006 0x7a40d582f900e6 0x33406480cf0376 0xc026867b0c2e) (w 0x1242079c5b3008e 0xf4c39985090542 0x1dfc06e88330b3e 0xc007861700c6)) (q (w 0xd4426a80f3008e 0xc007861701ba 0xb7417e40ff808e 0x135c18f807301a6) (w 0xbe447f85b301e6 0xebc06786931066 0x185c1d880cd0192 0x11c026867b0006))) (q (q (w 0x198412a85dc81e7 0x3cc30b85b3011a 0xd4426a80630e3a 0xf3c12180470006) (w 0x40e1d783b101a6 0x1eb41128171028d 0x113c0f481030b3e 0x1c9426a871d01e6)) (q (w 0x3c067835100c6 0xc07f86870802 0x6d2079c0c9008e 0x101407940ff83d2) (w 0xc7c1ba87888207 0x164c16682bd0726 0x1a4c023823d0472 0x3fc026867b05f2)))) (q (q (q (w 0x11c079800307a6 0x13433d82f90d26 0x324066810311ee 0x176c17e40ff819e) (w 0x19543aa8393063e 0x924031871d01e6 0x40c47b8377055e 0x32406780cd09ae)) (q (w 0x13433d83690dfe 0x3fc036417181fe 0xe4c034866280db 0x8f411c82cd0132) (w 0x3fc26b804d0cf6 0x324066810311ee 0x1360b88039019e 0xc30b84cb0c59))) (q (q (w 0x13448481f700da 0x1882023c04701e6 0xb8c02d404d8ab2 0x32602386b680db) (w 0x12041a883010f21 0x33e0238240819b 0x1e2a079c0470f0d 0x11c2b240ff808e)) (q (w 0x5c602388828207 0x7ca0bec04710e5 0x11c301417f808e 0x61602383c68303) (w 0x3020c7c047124d 0x11c30340c1808e 0x6de02384ec8333 0x1b1a023c0470dcd))))) (q (q (q (q (w 0x12c2eb41cd83ee 0x237c2a98380839f 0x88c034855703ee 0xc3098099044a) (w 0x19fc314806309a6 0x5b422c858e83af 0x73c33f81d7029e 0x53c0fb8452839f)) (q (w 0x75e0dd82250442 0x53c0b6866508dd 0x19fc0e781bb044a 0x11f41778910839f) (w 0x78e294856b042e 0x12d20f3c1fd0ed5 0x145418641f3824a 0x8b4115864d06aa))) (q (q (w 0x82e4a585ca83ff 0x16ba106c4c70a2d 0x61c24442118496 0xc4c10b815502a2) (w 0x27c0e183e10662 0x1f64079415183fe 0x114021847e82ab 0x10ec164404383fe)) (q (w 0x1db42ef418782ea 0x8ea115c0ab0162 0x84c038422d8652 0x8ce0ff848480e3) (w 0x12fa11bc1ff090d 0x7fc2e7423983fe 0x8f60ff84f68477 0x211fc1ff08fd)))) (q (q (q (w 0x7fc1b5400183fe 0x92e0ff83228483 0x1602128c1ff0a75 0x7fc1b2425383fe) (w 0x9860ff891284ab 0x17f2057c1ff015d 0x7fc047426b83fe 0x36e0ff80da811f)) (q (w 0x1b22139c1ff0bed 0x7fc04a427783fe 0xa160ff8330812b 0x13ba14ec1ff06c5) (w 0x7fc3a642a183fe 0xd3c048831283ff 0xa9600184f48123 0x82a036c06d10c9))) (q (q (w 0x32c09942c58006 0x60e00181828267 0x182c30487df0b05 0x1aa434e42d58c36) (w 0xb7630d86450c62 0xc14120838704e5 0x7e427c424180ea 0x125423e853d0202)) (q (w 0x1c12171c3750a12 0x17a41898355083e 0x1e92172c1c900e6 0xbbe1ba84810a7a) (w 0x16d217cc27f0835 0x1217dc595013a 0x8fc24142b5856a 0xc1648d85ac8603))))))))) (q (q (q (q (q (q (q (q (w 0xc2610482070ea9 0x17340c5826307bd 0x139c28c82190436 0x8f60d8823c8433) (w 0xac41548289048d 0x862144c3550a06 0x4ae20b84150256 0x197c263835d0ba5)) (q (w 0xce4106859a8433 0x146404e821903d6 0x20c0d6420d86ea 0x3a041c17b1072) (w 0x107426542a9836a 0x1b4442b42b182f6 0xc3610688c1126a 0x8bc158808503d5))) (q (q (w 0xc00d8281059e 0x174c10c83750a32 0x24d43688103119e 0xc3446084c7013a) (w 0x1c2404c4085841a 0xcfc04b83168207 0x1d54111813305be 0x1ef204bc9350612)) (q (w 0x25c0d7831f0cbe 0xeec15a409780b6 0x8340428103012e 0x6441814085813a) (w 0xe7c15a40978336 0x4140818305063e 0x1442d74085810a 0x18a4206867e813b)))) (q (q (q (w 0x19f435084908207 0xe400781030802 0x6c2eb805d0096 0x214239858f0006) (w 0xa82081c0c900bb 0xd6c0c041338082 0x66e0e484d08323 0x6be221844104d5)) (q (w 0x202c01c81470156 0x8943d6814f017e 0x1c941ba853d0276 0x45405741eb86a2) (w 0x123c0f884b9021e 0x20bc0d740af86a2 0x2fc00380af0b8a 0x17a40f581e901ea))) (q (q (w 0x3e40fb80030e2e 0xdd42aa853d0276 0x1c07a80ae835f 0x18d434888b7000f) (w 0x81c10481af0a2e 0x11c15780f903ee 0x4ec18f83410686 0x7dc2288474815f)) (q (w 0x9940e580f9062a 0xd9c0c0805b00da 0x2bc1c7839306ae 0x21404e80030036) (w 0x1b6081813b00ba 0x7a447485e50449 0x30c05f800507e6 0xa3c31280b9016a))))) (q (q (q (q (w 0xd0c0798047052a 0x11e09a80030682 0xe3c1c9819100b5 0x3c02e8047808e) (w 0x17602e80c900da 0x1b61c783f10181 0x237a042c155071d 0x2f2057c30f043e)) (q (w 0xb3c11740bf84aa 0x662060c0b90502 0xaf421640c3825e 0x18842c3863b0c8a) (w 0x165a079c94d0072 0x26c2c2858d06e2 0x144007894d01e6 0x2640a580390096))) (q (q (w 0x12e03d805d098e 0x7b42c240f38802 0x26c0e18215034e 0x190a07ac60f0282) (w 0x51c24882910136 0x139c00d80cd01ea 0xd4426a872506ea 0x12c08683f2819b)) (q (w 0xe418e8145069a 0x1c94066809902ca 0xa3c14a80f306a2 0x253402886f1059a) (w 0x52c25b807b001e 0x134207ac4c700ba 0x26c2ca859b0ade 0xe3418f804b002e)))) (q (q (q (w 0x26402d8019073e 0x3d425b805101e6 0x131c0a5807b10b2 0x2842e9401780ba) (w 0x5c02e8057013e 0x6602e814b08e6 0x12e2c2809b0c41 0x172c002809b00a1)) (q (w 0x5e00c801700ba 0x5e00b80c90031 0x112200cc15b0da9 0xab2028c4cb041e) (w 0x174a02ec6690e32 0xa94060407b82a2 0xac410c84c70ba6 0x21d42e18069009e))) (q (q (w 0xd204fc4c70b8e 0x9f401984b90252 0x1ac24c8237022a 0xd54144828500de) (w 0x13c00b82a1020a 0x2a427288750b86 0x1242e9800f098e 0x171c04f80990072)) (q (w 0x1ec4724033898e 0x2a4272809900d2 0x13ec0ad8490806b 0x1ac01c803480d7) (w 0xcc01a805680d7 0xd626388750b86 0x13c4171825d0555 0x140c085815b0572)))))) (q (q (q (q (q (w 0xedc01a803906aa 0x170c00b800f00d6 0xcc02b80a90b8e 0x6aa01ac875098e) (w 0xf8403484d50312 0x41404c83510386 0xcc02b80350092 0x131c23985c3016a)) (q (w 0x122c031403590ea 0x49c23d4057816e 0x104420980bd06fe 0x110440b82530472) (w 0x8c4236841080d7 0x6fc22b806b0586 0x1cac29e8555038e 0xc9c1a9837509c2))) (q (q (w 0x43c0d181ee80d7 0x36c021848304e2 0x84c0e081bd041e 0x1f1c3de406f8e4a) (w 0x1ee00b83791136 0x17b204fc443017d 0x19cc03d80a18572 0x2c00683d48153)) (q (w 0x2d60fe84348017 0x150c0d681750469 0x1b440c240b781ba 0x3060fd8522817f) (w 0x132a06dc4df0c85 0xb4c08340f383ee 0x40e0fe81e281eb 0x14aa035c3d300d5)))) (q (q (q (w 0x19dc34c869d0572 0x1824081861a820b 0x43630586150b82 0x149a04ac03f0129) (w 0x51a093c39b046e 0x1c5c348412982b6 0xf142798628825f 0x178442341418c6a)) (q (w 0xea41d58412828b 0x55611984c082a3 0x5961d483ab0fd1 0xb220a0c8a90281) (w 0xfe421d83eb072a 0x9320c2c1130d4e 0x83c22941898156 0x197437782b3053a))) (q (q (w 0x18d431883f702b6 0xdd42b3853d0c56 0x6660e280fa8323 0x44e08983f907d5) (w 0x6be1d683ab08ed 0x6fe34c849f0ced 0x5c0ef832b0525 0x23a40438834838f)) (q (w 0x7040b1821a83d7 0x209c1e881a483df 0x6960fe83c90a52 0x11f2103c0a10c4d) (w 0x4ae1ba853d0256 0x200413c82cf0ea1 0x2c422d85e2841b 0x73c007420f815a))))) (q (q (q (q (w 0x109421e86768437 0x8be17285a4843f 0x8ce1c887cb0599 0x19fa03dc07b0cfd) (w 0x2c409340a98152 0x5c03581de8163 0x18bc24f862680d7 0x18bc12d8584824f)) (q (w 0x16940cd8634846b 0x65c0f4419b8c5e 0x8de1b68290832f 0x20e40dd80f30441) (w 0x53c0e6822281e7 0x1612129c1170902 0xbda12ec62706da 0xae4409824902ca))) (q (q (w 0x3ca135c3250642 0x13ec2e3827981ba 0xa0619384f084fb 0xc07981b30745) (w 0xa16314835109aa 0xd4426a84b704f9 0x30c065811e84fb 0x32e454849a8187)) (q (w 0x86415d85ed0ba5 0x9f613e800e823f 0xc313874701e5 0x1bec2c5835109aa) (w 0xa1614283a306aa 0xe642938917015d 0x109410082cf05ea 0x10f42658757007a)))) (q (q (q (w 0xd4426a817b076e 0x87a01ec0630a9a 0xa12057c17b0eea 0xc44472421f8802) (w 0x189412b84fb0a2e 0x2a4065801d001e 0xbd414081048197 0xf22065c21f0196)) (q (w 0xb6a140c46307a2 0xa0421d83d9028a 0x83412c823b0a0a 0x204c18f82eb07d2) (w 0x18ac36f849b0572 0x15341aa86fb0a06 0xbfc1a9853700c6 0x1bec08f8812828b))) (q (q (w 0x74007862506aa 0x87c05480cb028a 0x9fc00580f48197 0x204c1928241070e) (w 0xae412486a501ae 0x140c315862f0936 0x1dfc11583550df6 0x90415840f580c6)) (q (w 0x13c415c81651026 0x14f41aa86fb0a06 0xbd411580f506ea 0x18c3bf80a90196) (w 0x1541f240cb843e 0x193c00781b3022e 0xc31481cf0cfa 0x32c1a985370152))))))) (q (q (q (q (q (q (w 0x742854055843e 0x29427e85c68197 0x2a2052c49b063e 0x15410f80a50196) (w 0x51c11b867080ab 0xcc0ae80410922 0x1bec00188130432 0x2961a8872506aa)) (q (w 0x2c403b80b7020d 0x9242a186010da6 0xd4426a83e701ba 0x19c205bc0630efe) (w 0x29417a80b70142 0x154201800f040e 0x78423982f48143 0x18a433e81b3016e))) (q (q (w 0x100c392800f0142 0x100402a800306a2 0x28644b84f080ab 0x91c18f8535023d) (w 0xce01986650716 0xcc17a82b9053d 0x19aa019c3550df6 0x18a40e7800f022e)) (q (w 0xce02a80a90066 0x15600780dd04a5 0x184c15c85ed0c21 0x24a019c0330006) (w 0x11415040938b7a 0x1b4c03980b1008b 0x1ccc31a85bb0c02 0x3743b185430752)))) (q (q (q (w 0x1dfc1248403001e 0xf9c1a8806309aa 0x240c07940a585ea 0x32e1a884d5003a) (w 0x18bc31a83d308c1 0x18c3bf80030196 0x94c3858148823f 0x66a0a4c3510e4a)) (q (w 0x2342db41b38506 0x1cc09341cf8d3a 0xf4c3b141278b4a 0x15f20f0c62f0c6a) (w 0x9241e98849011a 0x137c03b80b0840f 0x9f2106c6010a86 0x1cc43ac42198806))) (q (q (w 0x78210fc62f0d32 0x87c201800f04f2 0xd4426a821905ea 0x866031854d0efe) (w 0x82446780070171 0x7dc0cd812f07e6 0x8cc18f8139051e 0x1eac00780c301f2)) (q (w 0x100c042838f0722 0x8641ba855500b6 0x127402182a0800f 0xb44221808900ca) (w 0x17a403981c905ae 0x19c414385b50d66 0x8ac05286850d32 0xbd4201800f03c2))))) (q (q (q (q (w 0x143c3bf8219000e 0xc1aa8063094a 0xaf41e440078066 0x19606e81488087) (w 0x22610384590b35 0x19ca052c16d001d 0x2e6318869d0dd2 0xe5c36080af0c69)) (q (w 0x1612057c2f50172 0x32402340438086 0xbd4057821e8173 0x1dfc08f800f0172) (w 0x11a057c0630a9a 0x11e057805b010a 0x2140238065001d 0x16c1c7831f0336))) (q (q (w 0x58428f4047815e 0x17a405d846f07ba 0x19c434a85950f12 0xc7c15780470d32) (w 0x16c1c780850722 0x14dc1ba8379013a 0x65a023c0af06a6 0x6d44848049018a)) (q (w 0x5a41c040858006 0x53c1118225033a 0x14f404282330112 0x9240e787c1015e) (w 0x143c02382f506ea 0x9240e7805506aa 0xbd40d983550a1e 0x91408c4055808e)))) (q (q (q (w 0x1acc1b083ed0fc6 0x111c13d83f7011a 0x19c434a85b5050e 0x8ac02a86850d32) (w 0x140c02382f50366 0x18c3bf83550a1e 0x11e00183530a6e 0x17d2003c033000e)) (q (w 0x3cc02ac585105e 0x1cc099408581ba 0x72c1c74089801e 0x1b204ec34311c6) (w 0x143c09382f50686 0x8d417a406d86aa 0x374079806d013a 0xd4426a8403001e))) (q (q (w 0xd0c02d838e80db 0x16c05b82f480b7 0x100c00781b700aa 0x4c417a405580da) (w 0x19c431781b7013a 0x2242ca406d80aa 0x6dc20185b505ea 0x18bc342806d00b6)) (q (w 0xaf4153405580aa 0x161413d80bb0772 0x10e31386310086 0x5fc09a82af03d5) (w 0x3c12480e7126a 0x27406582f500db 0xd4c29b81b70086 0x22602a83550a06)))))) (q (q (q (q (q (w 0x16c17a806500d9 0x140c0db80430112 0x1541a9853706aa 0x4d407388f68087) (w 0x1a5409b800f126a 0x14dc021862f0ce2 0x1c021c05506a6 0x8bc31a40078066)) (q (w 0x3a032c2f50506 0x3ac007406d81d2 0x126024800e8113 0x3a04ec13b02e5) (w 0x31400740af874a 0x30e42f800e8173 0x3a011c023001d 0x22c400740c5915e))) (q (q (w 0x8609d80208197 0x1132073c13b0711 0x4ec07c40e98276 0x3e609d827481d7) (w 0x3a08cc859001d 0x1fc007411f8c4a 0x1fe00b81de801f 0x49e07980dd043d)) (q (w 0x832098c2fb0cf9 0x78407986d3112e 0xd4403184d50efe 0x374019807f002e) (w 0x11209ac3a307ce 0x150c1d380b100ee 0x1b4c031877f0c02 0x1161a884d501ba)))) (q (q (q (w 0x15341a884d5024e 0xae437940b180c6 0x4d433e86990ce2 0x212093c03300fe) (w 0x1692042c35109aa 0x4d6314824904be 0x135409a80f30089 0x1fc031871d06a2)) (q (w 0x3641f380dd0066 0x11206cc1270746 0x1c741f38135010a 0xcc03f83a300c6) (w 0xcc06c813101b2 0x21609a862e808b 0xaa43d480b903d1 0x29600180a50092))) (q (q (w 0x1bcc2e8806b0ce1 0xc9c09780a50cca 0xdd42aa821b020a 0x296019804500fe) (w 0x26404086d102f9 0x5c00180490552 0x199449883b28103 0x86c05480a50102)) (q (w 0x1141ba85670a7a 0x7403240818066 0x1144a2808080cb 0x112040c401008b) (w 0x5d41c240458a16 0x192052c201030a 0x11404080a9002e 0x48c37240658066))))) (q (q (q (q (w 0x75c04f834e8173 0xfdc0a9815707b6 0xae415b82310f12 0x18ac00986290c6a) (w 0x159c29e80170b8a 0x11404080a906ea 0x202204fc03300fe 0x25c10e40a5814a)) (q (w 0xb3c36381f70442 0x5c44b830500c2 0x27c031871d00ca 0xcc04080a900fe) (w 0x27c08b866b008a 0x19602280810152 0x18a431382b90e19 0x27e46080be812f))) (q (q (w 0x24c4179840d018d 0x74335809f0cca 0x5c49a8097022e 0x159c29e85190152) (w 0x114040806506ea 0xca022c03300fe 0xce00180450036 0x11600380170365)) (q (w 0x72403982cf0121 0x1a6414385b50d66 0x86402283a30162 0xf9c00183550a1e) (w 0x1004003807f002e 0x100402a8032800f 0xcc0238007800e 0x22a023c50b008b)))) (q (q (q (w 0x574424824307a2 0xc3a02ac59700ba 0x116202ec6370ae6 0x8e2032c585105e) (w 0x17a415f83330676 0x11c37781110a3e 0x2ec06885250b4a 0x75c02e862708be)) (q (w 0x18ac318863507ee 0x14dc1ba85670a7a 0x1c02283b706a6 0xf4339405d8066) (w 0x142c00e86890d3a 0xd4426a80f30156 0xf602e8007008a 0x5d421d801f0615))) (q (q (w 0xac1a5872700e6 0x143c1ba85550076 0x9da00fc5b706aa 0x3240a480eb03ee) (w 0x7c344804700ba 0xf4001869d11f2 0x1b9200fc033000e 0x2341f681530546)) (q (w 0x19dc2d683f71012 0xfe4435402b822e 0x210c01584eb1186 0x63c01d831f025e) (w 0x159c2aa853d0192 0x1c941aa850f06ea 0xd4c29b8351091e 0x734075402b822e)))))))) (q (q (q (q (q (q (w 0x35405580030056 0xf4023801f04a6 0x1141db803300ba 0xae032850a803f) (w 0x18c401581b70065 0xcc00f8043000e 0xf605c809c8057 0x3cc06981b700a9)) (q (w 0x14f428184d502de 0xdd41aa83510a16 0xac019801f0086 0x7a022c0070ce6) (w 0x142a023c033036e 0x1cc02385970266 0x11402d85b70076 0x10c00180070d12))) (q (q (w 0x1e0158033003e 0x8840a781e50079 0x45c25c81f70446 0x11c1a887250a16) (w 0xcc021802b000e 0xc0198027003e 0x18a445484d08007 0x6841e286350c5e)) (q (w 0x54c0a140078006 0xd4402b8725021e 0x18f200fc0dd07a6 0x172431f864300d6) (w 0x61c0d3402b8006 0xdd42aa88d71072 0xf041ca835109aa 0x18c3bf83d301ba)))) (q (q (q (w 0xf632183490067 0xcb431c811f0b95 0xc5431c40438b4e 0xb3c0348307063e) (w 0x10f43ab81ad080e 0x15341a884d502f6 0x18c3bf87330486 0x42c01e8620808b)) (q (w 0xf61d181a10006 0x112023c3370075 0x18fc321801f01ba 0x7e00186210b92) (w 0x4fa022c43d0fa5 0x69c0f0822703da 0x13541ba84e701ba 0x714031877f06a2))) (q (q (w 0x1fc1d183e7003e 0x24b43174055807a 0x139c00f81c500aa 0xf403f83e706ea) (w 0x5ec1cd401f8746 0x1dc00681ad0eca 0x9c436984af047e 0x4fc0a3811500fe)) (q (w 0x23ec0ad824d08f2 0x13543bf81fd0746 0xd4403184e70e4a 0x18d41f381a106ea) (w 0x1a442f580030c92 0x9a2006c01f0d32 0x7e23584671042 0x124436b802d03e5))))) (q (q (q (q (w 0x109201ec5c50c5e 0x190a02ac3ad074e 0x15e0018621016e 0x49408e805f02a9) (w 0x6ac0168009015a 0x124436b8839034e 0x260ad813f01ba 0x13240f781bd0079)) (q (w 0x18ac310804d02b6 0x1c941ba84e70006 0xd0c00f402d86a2 0x20e40d681bb008e) (w 0x11a200fc64301ba 0xb3c1e1842707a2 0x1a418d83170486 0x1dfc1a884d5035a))) (q (q (w 0x9ac0dd803b00c6 0x13c42f68839063e 0x68432182b901ba 0xdd429e851902f6) (w 0xd54281835109aa 0xe8c20c802d08f2 0xf600683e70006 0x169a023c0030531)) (q (w 0x218c1aa850f04be 0x11c05980030c7a 0xf601e807f002e 0x5ec00f84790059) (w 0xf9c0d08003005a 0x15341a884d5007a 0x7e00683a300c6 0x18bc31084390011)))) (q (q (q (w 0x1c941ba84e70006 0x12a2004c35109aa 0x96c03b80a70002 0x20c36981ad0c02) (w 0xc2e4864301ba 0x1fc1a884d506f2 0xe8c00f800902f6 0x2405983e7007a)) (q (w 0x18ea000c3e70746 0x11e4004c2b90bda 0xc1d18419005a 0x16c01d401f87ce) (w 0x68400f83a300ae 0xb423c800d0002 0x21200fc3e70746 0x7c03f83550a1e))) (q (q (w 0x1fc1d180b7005b 0xbf201ec001003e 0x944114807504c6 0xfec0e081bd00de) (w 0xa6c09f86dd082e 0x177c33e815b0572 0xb40fe81af007a 0x1fc000844f00ae)) (q (w 0x14f428c84e7003e 0xd4424783750ace 0xe8c00683550a1e 0x1fc0db8234805b) (w 0x34016801f0746 0x33405b85b4807b 0xf400181b7129a 0x1fc01681a10746)))))) (q (q (q (q (q (w 0x10040068001003e 0x1cc08c85608003 0x2431e400d80d2 0x188421c85588013) (w 0x12c2d2401f8006 0x3d40a2803a805b 0x18a400086310342 0x2cc0044007800e)) (q (w 0x142003c0070006 0xdca01ec09900d2 0xf401c80490cca 0x15341aa85030632) (w 0x11c0bd801700c6 0x1e0008003000e 0x46a025c20310d9 0x14c23e81bd02be))) (q (q (w 0x5ac28880310096 0x1b7c318862103de 0x139c001862b0c5e 0x41a9853706ea) (w 0x18ec0ac86448063 0xd4c29b80b30c86 0xc601880010006 0xdcc21b82bd0581)) (q (w 0xf601e80390092 0xc31a83c50089 0x14cc0db8584808b 0x18841fb80450097) (w 0x14f40d080030c62 0x1c00083750aaa 0x3f40708300800f 0x10fc1ea83bf05b2)))) (q (q (q (w 0x218c08982f90852 0x190c32287970842 0x14dc3bf81a10b92 0x15340bd805506a6) (w 0x1c0bd803d00c6 0xc018801700fe 0x18c2a683550a06 0x102c1f240078002)) (q (w 0x19143cb84930dc6 0xc31081a10c86 0x18c3bf83510e4a 0x1c00083530a6e) (w 0x144415181288063 0x1b7c31880dd0eca 0x1dfc1a887250c5e 0x41a9853700c6))) (q (q (w 0xc40f38031000e 0x1e2858351091e 0x622018c0490295 0x7c003403d815a) (w 0x161c16386f4808b 0x1360db86cc8093 0xc028c01d0c89 0x2cc0228001000e)) (q (w 0x12b40514045808a 0x144310405384be 0x14600080070006 0xa7202ac0470089) (w 0xf143f886ef0516 0xabc02a817f0c6a 0x18c40ad865d07ee 0x14f40d080030c56))))) (q (q (q (q (w 0x14401e83750ace 0x1c00083510e4a 0xc274890480ab 0x144000837509ce) (w 0x1c02a801d00aa 0x114028805500e2 0x1c1a884d5091e 0xc0a08620800f)) (q (w 0xbb4222401d8c52 0xf22022c4db0a5e 0x7fc161838b04c6 0x80c1028551008a) (w 0x18a400e844f03c6 0xc310862b0b8a 0x63c3618194803b 0x59c2c280af0192))) (q (q (w 0x7bc00e863501ee 0xc310837509ce 0x12c0d080010c62 0x139c29e81ef003a) (w 0x188400381a106ea 0x431883f70006 0x110c11e401d803e 0x235c0e388851032)) (q (w 0x171431a83c507a6 0x14f400186210c56 0x3c200fc3750aaa 0x7c0bf81710596) (w 0x137c083831f05ce 0x14cc2c280cb00d2 0x18840d0862f0492 0x18c41fb80470006)))) (q (q (w 0x1fc00083750a7a 0x7200fc50b003a 0x642022c0030532 0x11423782af02fe) (w 0x188400e801f02b6 0x400185c50c62 0x2640348028803b 0x190c31e86490062)) (w 0xfc07f0006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1925175),(1,193),(2,9664774160),(3,942135),(4,123158187737120),(5,517972787932028935),(6,47832447172631),(7,968374534259236910),(8,119309226369078),(9,1117015867252219962),(10,1121520564311597170),(11,1761313),(12,481920898216419375),(13,12214255649),(14,475191),(15,103372308198062418267848737),(16,8486398590847621685295),(17,891813340661211182),(18,127005874454574),(19,15100985398),(21,8486511146747673632801),(22,105562780418081),(24,1008911879244202017),(25,4464575969038682218543),(26,15034146961),(27,1008911876157349921),(29,14362787926),(30,166030618255395),(31,2434171435411844288752491644198946),(33,864757654881828910),(36,111228259602847365264310319),(38,111230362896510067885473839),(41,8215222669785458896217412699693072),(44,136354878382214),(48,12618009843415447429145),(49,420),(54,100616522227758),(61,128657893703713),(63,704545),(67,58829979648070),(68,127005875298350),(71,36573695806528026944430114),(73,1117015865104801846),(74,19940732398895945324943847756459835426),(80,1117015867252285472),(82,63145794622822810432645099556249657378),(87,1859630),(90,292766415063351321),(94,14905419600110310195234),(96,27586980878749665626088987342541916282733447168034),(97,105562713358382),(98,12349530158),(101,10067517486),(103,14228750536),(104,194621209362531),(107,1504258906900848654),(109,8486367013419199496214),(111,1072111387911702669827462397969),(113,88859922021831174867181574),(114,123158187483160),(115,648554084496171040),(116,648554084227735584),(119,1657391190238568465),(124,11142698190817015939086),(125,1117021358501929015),(127,136904298930380),(129,297140067762403910381937639456),(132,12618608837559453409302),(134,70729244816901221718081568),(140,10067435566),(144,14429905030),(149,297136440615920113026936881184),(150,79173830172687),(158,12618689902352678830102),(165,123158188392481),(166,35738154893360),(168,24696889392),(178,24696889441),(188,127006478778432),(191,16711950544),(192,15101305032),(193,16644497542),(198,1012667294590757331856315924512),(201,1072111691360831840131811246127),(204,1117021354810875959),(210,792356888744389755589047574560),(215,25502195772),(216,15089887047994768236578),(219,16711950481),(223,103372308198005247086092310),(232,1585320401323098189),(233,67706930267846502879862807),(237,1558374126816215104),(238,202317387866183),(261,105565398376512),(263,1916963),(264,8264573738418621046834),(267,35738154893344),(277,196828017123363),(278,12986944724889504055321),(281,123709823746192),(291,53332488618016),(293,36272091640008665385730100),(298,1824012831176761416),(299,1035946121862627443),(302,1585346240181649440),(303,12618009843414642122777),(304,1837523630058872904),(307,1035946125889290374),(309,61151628041262602118884343343112445984),(313,15052993577442018517068),(323,1035945570160394329),(326,1855536377958367264),(354,12282110016),(362,70729244816914413575913504),(366,96723216208178772049739808),(368,124259176693874),(369,2434141716387387684655361838825504),(375,3984960645111929495594),(376,70730646814484068185931814),(378,1753174),(393,30790016974870),(420,136352328237113),(424,432),(425,416),(426,428),(436,424),(442,413),(446,100616455241843),(453,53332220182560),(464,15705358563),(465,1925166),(485,35738087718944),(486,1040450275608158358),(490,517972787932479526),(500,1630361895557636173),(503,1008879988172398617),(511,463901001343385614),(524,1008911876090093600),(529,100954456558789183211757615),(534,32342123342433154566053902),(536,111230326025557510051078161),(537,35737886261265),(547,7181402203),(556,7181041681),(557,7181451306),(572,35738087710752),(583,3547451),(586,35737886392352),(591,12618090917005437362198),(598,3318049),(600,614054529363309102598229131288),(606,3350823),(609,108211921663782136115421222),(610,56630687440910),(612,35738154819616),(616,66527366414392),(618,3547447),(620,3350841),(621,7785504860),(622,6979706897),(623,56630755123222),(632,6510280736),(637,15436136550),(641,3514703),(644,6979977264),(645,1892398),(647,3514711),(650,3514715),(656,15704572010),(661,481941791085092944),(667,3416427),(674,202317321011297),(675,4464548958986394001440),(677,864744460742484032),(684,35737886384160),(689,1228815),(692,13577857559734986276929),(699,7181443120),(703,136343804395577),(741,12885999680),(745,1097818),(758,53332421509152),(764,29319808793399880902377504),(775,864770297587687439),(785,35738087587857),(807,8634112177563386011744),(813,8265006115318392946704),(815,79171347521552),(820,183623139598350),(855,1117019166458323040),(864,13208413755560050876503),(866,3481959),(873,11437373171306787553299),(874,3947895998188907528239),(876,1035894441594331193),(877,3947963552182848315406),(882,11142315338119512449038),(885,1441187618846343216),(893,3514721),(895,3481935),(899,1053947875585507377),(903,1035951066443358295),(906,3481903),(914,3547439),(927,3481969),(937,29922832695026112912244742),(941,2580783),(958,202317320814640),(959,3449191),(962,12282085511),(971,8634112159971199967296),(974,136903694032953),(992,136354543091917),(1000,990908478871994508),(1002,208914994782300),(1033,193520556802080),(1043,1441187618846343200),(1044,1507511),(1057,1414162722278776874),(1073,1035945574924869696),(1080,123708816982164),(1082,14429905041),(1096,136354474958935),(1097,128657893728352),(1098,14295900304),(1106,129204830519342),(1124,11142315338119512449041),(1133,136903225057464),(1154,96722699510146236577939504),(1168,1117016417008943248),(1172,202317119365137),(1174,1441187618846343215),(1189,12282110087),(1190,105562780344367)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2381883 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x209a014c15d1191 0x41ba84e70332 0xf4c2a24045803a 0x114321863d0c92) (w 0xdd4273853d05ba 0x11e00180010342 0x294324404b8a16 0x1560cc855880a3)) (q (w 0x83c02383b700a2 0x14f42b3853705ba 0x12c1ba835309ce 0x400e80070342) (w 0x5d417040478006 0xc404c80690352 0x1c1d0801f0332 0x143c1a884d5002e))) (q (q (w 0x4001804706aa 0xac324401f8a16 0x72015c0470006 0x11c03d802b0032) (w 0x142015c001003e 0xac1db80190b92 0x14f42b383530a6e 0x403d801f06ea)) (q (w 0x11c0018007003a 0x2600180088033 0x3940e9832901b5 0x18f40d0800900fe) (w 0x14a00fc50b0006 0x54c3a980bd049e 0xbbc369802f02ae 0x135403f80dd07fe)))) (q (q (q (w 0xae1aa850f06a2 0x136c0e882e90495 0x18412f81dd04aa 0x149425680a30652) (w 0xfb4027802b01a2 0x143c29b80491086 0x116c28c853d091e 0xdd41a8835506a6)) (q (w 0x7c08b800900fe 0x18fc322863d07ee 0x7400380030b92 0x7e00c844f0002) (w 0x149c34a81a30985 0x6c408181f10816 0xd44247820f007e 0x6bc1e580630efe))) (q (q (w 0x209c0de856703fa 0x74003837509ce 0x7c00c844f0002 0xf2c00e402b8a16) (w 0xac00f802f82b6 0x6f40bb82108057 0x175433c8893012a 0x7c03f807b006e)) (q (w 0x1c00e8019089e 0x6601580010006 0x190c1a4804309a1 0x142c00181a10c92) (w 0xd0c295803a803f 0xd5c0bf838f055e 0x684321863b088e 0x400c801f0c8a))))) (q (q (q (q (w 0x114015c50b0006 0x16dc2ce81028063 0x159c0fe80b5035e 0x4015801d06ea) (w 0xc60038031089e 0x19241a480330149 0x159c29e80070067 0xb7410783530a6e)) (q (w 0x4001837509ce 0x154018801d0342 0x191201bc0010062 0x14f400c8003009a) (w 0x4018803706ea 0xdc0178030806f 0x5d405782e0805f 0x1c06580690626))) (q (q (w 0x23a018c02f002e 0x2484119825906ae 0xc40fe81af0f82 0x83c0cc80170032) (w 0x159c00f80fb003a 0x5e000802f06ea 0x7e00b81b70031 0xfa018c7071209)) (q (w 0x1bac18983f702ee 0x6bc10784e70062 0xc61ba856703fa 0x84c0e1877d0b6d) (w 0x340bf82af0062 0x6400e8003003e 0xac0038017089e 0xbc03f83750a7a)))) (q (q (q (w 0x684019400d8002 0xdd42b3853d0b92 0x14f402683530a6e 0x1c001864506ea) (w 0x40068019003a 0x139c496801c800f 0x5e003800d06ea 0x5c0e186d50b6d)) (q (w 0x34000801d02b6 0x26c2db4001800e 0x445240078b2e 0x160c16382d4801b) (w 0x10ca00bc0010006 0x30200cc5850afe 0x13242ac872503f2 0x18f408b815b06a2))) (q (q (w 0xc33c85d50cfe 0x9a00ec6290002 0xb3c0ed401f8002 0x1454007807d04ce) (w 0x4305802506aa 0x2c07140278006 0x35c17883bf097a 0x9c17a886304e6)) (q (w 0xe8c322879707d2 0x91c281877f0a6e 0xd54031835309e2 0x182c15c80250c86) (w 0x2e00080030c7e 0xdf2012c0010125 0x164013c06d00f2 0x5a012c0250a16)))))) (q (q (q (q (q (w 0x139c0d24017806a 0xae4006861b06ea 0x2c00086090022 0x9ac387400d804a) (w 0x14f428c838b0bda 0x961aa850306ea 0xae03e800f04ad 0x632006c50b001a)) (q (w 0x942bb826102c6 0x13c44098165064a 0x14f43bf82b90456 0x142c1ba80630a32) (w 0x2e005800d05ea 0x1f41be808904ad 0x4309800d801e 0x16bc0ea845c801f))) (q (q (w 0xbe34186af1122 0x1554001863d0a16 0x2c00782f506ea 0xf2c20781a48063) (w 0xdf403484df063e 0x193c1ea83bf01a6 0x18f4314867d0492 0x1dfc1ba84e70006)) (q (w 0x19fc000861300c6 0xbd401883a30a16 0x1422005c00b001e 0x440ad85590f3a) (w 0x2c15c85470c3e 0x3e00080030c16 0xc6c1be83cd0041 0x3c03e84f1063e)))) (q (q (q (w 0x152c278400f8016 0x3c008c2f50006 0xca40fd84b08043 0x1424080818b0026) (w 0x156426484f10a8e 0x3c17a80010572 0x4e005802102b6 0x9cc1eb84d903b1)) (q (w 0x13c4284822d0256 0x13240c5828d0572 0xdd429e81510ab2 0x1bec392803d02b6) (w 0x113c018c35506a2 0x3c17a80210026 0x2c20c800b0002 0x229400b400b8006))) (q (q (w 0x21d412e400f8002 0x197a009c3750a32 0xae412388750c46 0x3e00780090026) (w 0x6942d240138142 0xe2c012822d063e 0xdd415c84e70a32 0x3c00982f50012)) (q (w 0x17e4308400f8a16 0x182c30482b902b6 0xd42009c0010006 0x1f443a865b01be) (w 0x240ad80130006 0x4e0508009801e 0xc2008c0090021 0x4c22780110002))))) (q (q (q (q (w 0x26007800905ea 0xb144a6860f0859 0x4001860b0c42 0x163c43a82f4801f) (w 0x1cfc2aa8431005e 0x4309836906ea 0x19fa008c0030c7a 0x19e431481030746)) (q (w 0x113c001863d0baa 0x2e004800b0022 0x2c00480030831 0x72008c50b0017) (w 0x4400583b70012 0x7c004c00b0802 0x1b041d186448017 0x190c32483690d8a))) (q (q (w 0x2a008c2f50006 0x3bc2c240138056 0x15a200bc6350c5e 0x1cfc1e983a30d82) (w 0x131200ec3690d8a 0x742cd80218ac6 0x1b6424a401d8196 0x7434c859502ce)) (q (w 0xa1c084401d8196 0x1a409e8249037e 0x4c17a8011003a 0x174a008c3550a1e) (w 0x1f417a8013893e 0x143c065806900f2 0x1a4010401d86aa 0xbd40138013000a)))) (q (q (q (w 0x143c00f801d001a 0x1862002c00906aa 0x21a006c001001a 0xe8c1718695048a) (w 0x6dc2ca8167057a 0x190c227800d05ea 0x19c42ef862f0006 0x160088009000a)) (q (w 0x113c00080030219 0x30c3c285ca801b 0x4e03c81188023 0x7e005801d8306) (w 0x1400088a50019 0x1f54290400d803e 0xd5c23180230876 0x8cc132826d04de))) (q (q (w 0x7dc43880ff019e 0x22540dd821700ce 0x6dc008817f018a 0x159c00483a30006) (w 0xe8c1d0801506ea 0x1600f800d000a 0x174c27d852b05e9 0xabc00985210242)) (q (w 0xef4334400d82fe 0x161c30784dd01f2 0x137410585868023 0xc321864907a6) (w 0x564a581828027 0x11e400c401f8016 0x14009801f000a 0x6dc00440198016))))))) (q (q (q (q (w 0x44321401f8032 0xef40a340118006 0x161449480410cd2 0x67c23240218c5e) (w 0xf4443882970fa2 0x236c28480cf0302 0x8e0bf82af112a 0x6ec001894d0012)) (q (w 0x4407381f701d2 0x7c1b487150dfe 0x142c002c0050032 0x18c40b384588033) (w 0xa40bc401f8b0a 0xda438a82c50b0e 0x188400280190016 0x11e42bf40058006))) (q (q (w 0x2e00c80050ab2 0x7dc0dd81b70045 0x140ad84c90ab2 0x1600c800b0012) (w 0x18ec32282bd001d 0x6a004c0030b0e 0x2e0008005003a 0x1400080130035)) (q (w 0x1400a801a801f 0x75448240138002 0x137200ac69d0b6e 0x7542da857d07a6) (w 0x139c00b84230dd6 0xda41ba873f0dfe 0x4c4a6800500fe 0x2e005800f0006)))) (q (q (q (w 0x139c0dd81930029 0x3e1ba8351029a 0x3a004c4010011 0x1004001801f03fa) (w 0x4c00e894d0012 0x1400d80030016 0xfbc162400b8002 0xc0a5894b01ca)) (q (w 0x6dc007c0010036 0x32009c0050016 0x3c000801b0746 0x8540fe8020801b) (w 0x6ec001894d0022 0x4c000801b1052 0xda437f87150e7e 0x34002837509ce))) (q (q (w 0xb2006c00b000a 0x4b436d40118006 0x1b943ad81f4802b 0x2640dc803902ea) (w 0x45c00a807901da 0x142c4a68009000e 0x5fc157800d0802 0x2c00780110006)) (w 0x1400980010036 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h39 h55 h56 h59 h61 h62 h76 h77 h78 h79 h80 h95 h97 h103 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u73 := (R u79 (R u78 (R u77 Z645 77) 78) 79)
  have u69 := (R u79 (R u78 (R u77 Z646 77) 78) 79)
  have u93 := (R u79 (R u78 (R u77 Z647 77) 78) 79)
  have u109 := (R u79 (R u78 (R u77 Z648 77) 78) 79)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u64 := (R u63 (R u62 (R u56 Z3266 56) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2381883 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u62 Z1509 62),(R u127 (R u119 Z2843 119) 127),Z4028⟩,⟨(R (R Z562 u73 73) u76 76),Z1877,Z3318,Z4138⟩,⟨(R u18 Z985 18),Z2172,Z3684,(R u18 Z985 18)⟩,⟨(R (R Z1282 u73 73) u93 93),Z2453,Z3900,(R (R Z1282 u73 73) u93 93)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2932,(R Z4050 u93 93)⟩,⟨Z797,(R u39 Z1965 39),Z3418,Z797⟩,⟨(R (R Z1074 u69 69) u93 93),Z2224,Z3763,(R (R Z1074 u69 69) u93 93)⟩,⟨Z1341,(R Z2537 u97 97),(R Z3922 u76 76),Z1341⟩⟩,⟨⟨(R u39 Z310 39),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u62 Z2977 62),Z4072⟩,⟨(R u82 Z902 82),(R u56 Z2027 56),Z3524,(R u82 Z902 82)⟩,⟨Z1141,Z2254,Z3828,Z1141⟩,⟨Z1399,(R (R Z2616 u55 55) u59 59),Z3983,Z1399⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1811 34),Z3117,Z4117⟩,⟨Z937,(R (R (R Z2112 u73 73) u97 97) u109 109),Z3594,Z937⟩,⟨(R u56 Z1198 56),(R u62 Z2337 62),Z3864,(R u56 Z1198 56)⟩,⟨Z1427,Z2681,Z4006,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u78 Z1540 78),(R u56 Z2871 56),(R Z4034 u93 93)⟩,⟨Z588,(R u34 Z1910 34),Z3328,Z4143⟩,⟨(R u82 Z1009 82),(R Z2191 u59 59),Z3718,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R Z2460 u64 64),Z3904,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z164 u2 2),(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),(R Z4056 u93 93)⟩,⟨Z830,(R (R u39 Z1982 39) u55 55),Z3470,Z830⟩,⟨(R u18 Z1093 18),Z2230,Z3784,(R u18 Z1093 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),(R Z3926 u76 76),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z334 79),(R u39 Z1763 39),Z2995,Z4077⟩,⟨(R u82 Z909 82),Z2052,Z3542,(R u82 Z909 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2273 u76 76),Z3832,(R (R Z1155 u31 31) u55 55)⟩,⟨Z1404,Z2623,Z3987,Z1404⟩⟩,⟨⟨Z512,(R u98 Z1828 98),(R Z3121 u123 123),Z4122⟩,⟨Z960,(R u34 Z2125 34),Z3615,Z960⟩,⟨Z1210,(R u78 Z2370 78),Z3874,Z1210⟩,⟨(R Z1444 u76 76),(R (R Z2721 u55 55) u61 61),Z4012,(R Z1444 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1620,(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z4040 u109 109)⟩,⟨(R u78 (R u77 Z707 77) 78),(R u98 Z1936 98),Z3341,Z4149⟩,⟨Z1027,Z2200,Z3733,Z1027⟩,⟨(R u82 Z1316 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3910,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1719 34),(R (R Z2959 u123 123) u125 125),(R Z4060 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2013 39),Z3489,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1113 82),Z2236,Z3799,(R u82 Z1113 82)⟩,⟨Z1375,(R u98 (R u82 Z2583 82) 98),(R Z3932 u76 76),Z1375⟩⟩,⟨⟨Z361,Z1780,Z3085,Z4088⟩,⟨(R u82 (R Z916 u66 66) 82),Z2065,Z3574,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1184,(R (R Z2299 u13 13) u61 61),Z3849,Z1184⟩,⟨Z1411,Z2647,(R Z3997 u109 109),Z1411⟩⟩,⟨⟨Z521,(R u98 Z1839 98),(R u62 Z3196 62),(R Z4127 u109 109)⟩,⟨Z966,(R u98 Z2145 98),Z3620,Z966⟩,⟨Z1225,(R u63 (R u39 Z2390 39) 63),Z3881,Z1225⟩,⟨(R (R (R Z1470 u13 13) u31 31) u61 61),(R u119 Z2727 119),(R Z4018 u93 93),(R (R (R Z1470 u13 13) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1630 u31 31) u64 64),Z2912,Z4044⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1948 98),Z3380,Z4156⟩,⟨Z1043,(R Z2220 u123 123),Z3758,Z1043⟩,⟨(R u82 Z1328 82),Z2511,Z3915,(R u82 Z1328 82)⟩⟩,⟨⟨Z300,(R u98 Z1737 98),(R (R Z2964 u123 123) u125 125),Z4068⟩,⟨(R u82 (R u65 Z866 65) 82),(R u56 (R u39 Z2019 39) 56),Z3498,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1120 82),Z2242,Z3806,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2597,(R Z3937 u76 76),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u80 80),Z1799,(R (R Z3093 u59 59) u64 64),Z4099⟩,⟨Z926,Z2080,Z3587,Z926⟩,⟨Z1190,Z2330,Z3860,Z1190⟩,⟨Z1418,Z2656,Z4002,Z1418⟩⟩,⟨⟨(R u79 Z555 79),(R u39 Z1855 39),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4133⟩,⟨(R u18 Z972 18),(R u98 Z2157 98),Z3661,(R u18 Z972 18)⟩,⟨Z1247,Z2435,Z3885,Z1247⟩,⟨Z1501,(R u62 Z2762 62),(R Z4024 u109 109),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 Z1513 62),(R u127 (R u119 Z2847 119) 127),Z4029⟩,⟨Z571,(R (R (R (R Z1900 u69 69) u97 97) u103 103) u109 109),Z3319,Z4139⟩,⟨(R u82 Z997 82),Z2174,Z3686,(R u82 Z997 82)⟩,⟨(R (R Z1286 u73 73) u93 93),(R Z2456 u64 64),Z3901,(R (R Z1286 u73 73) u93 93)⟩⟩,⟨⟨Z139,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R Z2933 u59 59) u61 61),(R Z4051 u93 93)⟩,⟨(R (R Z798 u14 14) u15 15),(R u39 Z1971 39),Z3432,(R (R Z798 u14 14) u15 15)⟩,⟨Z1076,Z2226,Z3765,Z1076⟩,⟨Z1343,(R Z2538 u97 97),(R Z3923 u76 76),Z1343⟩⟩,⟨⟨(R u39 Z316 39),Z1746,(R u62 Z2978 62),Z4073⟩,⟨(R u82 Z903 82),(R u56 Z2028 56),Z3536,(R u82 Z903 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2255,Z3829,(R (R Z1151 u31 31) u55 55)⟩,⟨Z1400,(R (R Z2619 u55 55) u59 59),Z3984,Z1400⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4118⟩,⟨Z938,(R (R (R Z2115 u73 73) u97 97) u109 109),Z3596,Z938⟩,⟨(R u56 Z1200 56),(R u62 Z2341 62),Z3866,(R u56 Z1200 56)⟩,⟨Z1433,(R Z2696 u120 120),Z4007,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1548 u93 93) u126 126),(R u56 Z2872 56),Z4035⟩,⟨Z589,(R u34 Z1916 34),Z3333,Z4144⟩,⟨(R u82 Z1011 82),(R Z2193 u59 59),Z3719,(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),Z2472,Z3907,(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u34 (R u1 Z1666 1) 34),Z2946,(R Z4057 u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u39 Z1983 39) u55 55),Z3471,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1094 18),Z2231,Z3787,(R u18 Z1094 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),(R Z3929 u76 76),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z343 79),(R u39 Z1764 39),(R Z3016 u126 126),Z4081⟩,⟨(R u82 Z910 82),Z2055,Z3543,(R u82 Z910 82)⟩,⟨(R u119 Z1162 119),(R Z2275 u76 76),Z3835,(R u119 Z1162 119)⟩,⟨Z1406,(R u119 Z2626 119),Z3988,Z1406⟩⟩,⟨⟨Z515,(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),(R Z4124 u109 109)⟩,⟨Z961,(R u34 Z2128 34),Z3617,Z961⟩,⟨Z1213,(R (R Z2376 u109 109) u126 126),Z3875,Z1213⟩,⟨(R Z1446 u76 76),(R (R Z2722 u55 55) u61 61),Z4013,(R Z1446 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1623,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z4041⟩,⟨(R u78 Z717 78),(R u98 Z1942 98),Z3352,Z4150⟩,⟨Z1032,(R (R Z2217 u111 111) u123 123),Z3735,Z1032⟩,⟨(R u82 Z1319 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3911,(R u82 Z1319 82)⟩⟩,⟨⟨(R Z218 u13 13),(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),(R Z4062 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u56 (R u39 Z2014 39) 56),Z3491,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1114 82),Z2239,Z3800,(R u82 Z1114 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),(R Z3933 u76 76),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z362,Z1781,Z3086,Z4091⟩,⟨Z917,Z2067,Z3575,Z917⟩,⟨(R u56 Z1186 56),(R (R Z2300 u13 13) u61 61),Z3854,(R u56 Z1186 56)⟩,⟨Z1412,(R u56 Z2652 56),(R Z3998 u109 109),Z1412⟩⟩,⟨⟨Z522,(R u98 Z1840 98),(R u62 Z3197 62),(R Z4128 u109 109)⟩,⟨Z967,(R u98 Z2148 98),Z3632,Z967⟩,⟨(R Z1231 u120 120),(R u63 Z2394 63),Z3882,(R Z1231 u120 120)⟩,⟨(R (R (R Z1471 u13 13) u31 31) u61 61),(R Z2751 u125 125),Z4019,(R (R (R Z1471 u13 13) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1631 u31 31) u64 64),Z2920,Z4045⟩,⟨Z794,(R u98 Z1950 98),Z3397,Z4159⟩,⟨Z1044,(R (R Z2221 u111 111) u123 123),Z3759,Z1044⟩,⟨(R u82 Z1329 82),Z2512,Z3916,(R u82 Z1329 82)⟩⟩,⟨⟨Z303,(R u98 Z1739 98),Z2965,(R Z4069 u109 109)⟩,⟨(R u18 Z890 18),(R u39 Z2020 39),Z3505,(R u18 Z890 18)⟩,⟨Z1129,Z2243,Z3808,Z1129⟩,⟨Z1394,Z2598,(R Z3938 u76 76),Z1394⟩⟩,⟨⟨(R Z403 u80 80),(R u34 Z1800 34),(R (R Z3094 u59 59) u64 64),(R Z4114 u109 109)⟩,⟨Z934,Z2086,Z3589,Z934⟩,⟨(R u56 Z1191 56),Z2331,Z3861,(R u56 Z1191 56)⟩,⟨Z1421,(R u56 Z2664 56),Z4003,Z1421⟩⟩,⟨⟨(R u79 Z556 79),(R u39 Z1866 39),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4134⟩,⟨(R u18 Z973 18),(R u98 Z2158 98),Z3668,(R u18 Z973 18)⟩,⟨Z1248,Z2446,Z3886,Z1248⟩,⟨Z1502,(R u62 (R u56 Z2767 56) 62),Z4025,Z1502⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u62 Z1515 62),(R u127 (R u119 Z2850 119) 127),Z4031⟩,⟨Z572,Z1905,Z3325,Z4141⟩,⟨(R u82 Z998 82),Z2179,Z3697,(R u82 Z998 82)⟩,⟨Z1288,(R Z2458 u64 64),(R Z3902 u93 93),Z1288⟩⟩,⟨⟨Z146,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R Z2934 u59 59) u61 61),(R Z4054 u93 93)⟩,⟨(R (R Z801 u14 14) u15 15),(R u39 Z1976 39),Z3437,(R (R Z801 u14 14) u15 15)⟩,⟨(R u18 Z1081 18),Z2228,Z3773,(R u18 Z1081 18)⟩,⟨Z1355,(R Z2539 u97 97),(R (R Z3924 u76 76) u93 93),Z1355⟩⟩,⟨⟨(R u39 Z319 39),(R u39 Z1751 39),Z2989,Z4074⟩,⟨(R u82 Z906 82),(R u56 Z2030 56),Z3538,(R u82 Z906 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2261,Z3830,(R (R Z1153 u31 31) u55 55)⟩,⟨Z1401,(R (R Z2620 u55 55) u59 59),(R Z3985 u93 93),Z1401⟩⟩,⟨⟨(R (R Z484 u2 2) u14 14),(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),Z4119⟩,⟨Z941,Z2117,Z3613,Z941⟩,⟨(R u56 Z1201 56),(R u62 Z2343 62),Z3868,(R u56 Z1201 56)⟩,⟨Z1438,(R Z2699 u120 120),Z4008,Z1438⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1606,(R u56 Z2875 56),Z4036⟩,⟨Z590,(R u34 Z1922 34),Z3335,Z4147⟩,⟨Z1023,(R Z2195 u59 59),Z3721,Z1023⟩,⟨(R u18 Z1303 18),(R (R Z2482 u111 111) u128 128),(R Z3908 u109 109),(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1668 1) 34),Z2948,(R Z4058 u93 93)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u39 Z1984 39) u55 55),Z3473,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),Z2233,Z3789,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),(R (R Z3930 u76 76) u109 109),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R u39 Z1765 39),(R Z3017 u126 126),(R Z4083 u109 109)⟩,⟨(R u82 Z912 82),(R (R Z2060 u103 103) u120 120),Z3553,(R u82 Z912 82)⟩,⟨(R Z1176 u95 95),Z2281,Z3837,(R Z1176 u95 95)⟩,⟨Z1407,(R u119 Z2639 119),Z3995,Z1407⟩⟩,⟨⟨Z516,(R u98 Z1837 98),(R u62 Z3194 62),(R Z4125 u109 109)⟩,⟨Z963,(R u34 Z2131 34),Z3618,Z963⟩,⟨Z1216,(R u63 Z2385 63),Z3878,Z1216⟩,⟨Z1452,(R (R Z2724 u55 55) u61 61),Z4014,Z1452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1628 u31 31) u64 64),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z4042⟩,⟨(R (R u78 Z723 78) u80 80),(R u98 Z1943 98),Z3353,Z4153⟩,⟨Z1037,(R Z2218 u111 111),Z3739,Z1037⟩,⟨(R u82 Z1323 82),Z2488,Z3912,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z273 u2 2) u14 14),(R u98 Z1735 98),(R (R Z2961 u123 123) u125 125),(R Z4063 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2016 39),Z3495,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),Z2240,Z3801,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z3934 u76 76),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z378,Z1792,Z3091,Z4093⟩,⟨Z922,Z2076,Z3579,Z922⟩,⟨Z1187,(R (R Z2302 u13 13) u61 61),Z3858,Z1187⟩,⟨Z1413,(R u56 Z2653 56),Z3999,Z1413⟩⟩,⟨⟨Z528,Z1852,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4130 u109 109)⟩,⟨Z970,(R u98 Z2151 98),Z3639,Z970⟩,⟨Z1235,(R u63 (R u39 Z2396 39) 63),Z3883,Z1235⟩,⟨(R (R (R Z1473 u13 13) u31 31) u61 61),Z2753,Z4020,(R (R (R Z1473 u13 13) u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1643,Z2921,Z4047⟩,⟨Z795,(R u39 Z1959 39),Z3412,Z4160⟩,⟨Z1048,(R (R Z2222 u111 111) u123 123),Z3760,Z1048⟩,⟨(R u82 Z1332 82),Z2513,(R Z3920 u76 76),(R u82 Z1332 82)⟩⟩,⟨⟨(R u39 Z304 39),(R u98 Z1740 98),(R u62 Z2966 62),Z4070⟩,⟨(R u18 (R Z900 u2 2) 18),(R u56 (R u39 Z2021 39) 56),Z3506,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1130,Z2250,Z3826,Z1130⟩,⟨Z1395,Z2604,Z3981,Z1395⟩⟩,⟨⟨(R Z405 u80 80),(R u34 Z1801 34),(R (R Z3096 u59 59) u64 64),Z4115⟩,⟨Z935,Z2088,Z3591,Z935⟩,⟨(R u56 Z1192 56),(R u62 Z2332 62),Z3862,(R u56 Z1192 56)⟩,⟨Z1424,(R u56 Z2665 56),Z4004,Z1424⟩⟩,⟨⟨(R u79 Z557 79),(R u39 Z1867 39),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4135⟩,⟨(R u18 Z974 18),(R u98 Z2160 98),Z3680,(R u18 Z974 18)⟩,⟨Z1259,Z2448,(R Z3895 u76 76),Z1259⟩,⟨(R u62 Z1504 62),(R u62 (R u56 Z2768 56) 62),Z4026,(R u62 Z1504 62)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R u78 Z1538 78),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4032⟩,⟨Z585,(R u34 Z1906 34),Z3327,Z4142⟩,⟨(R u82 Z1007 82),Z2185,Z3716,(R u82 Z1007 82)⟩,⟨(R u18 Z1293 18),(R Z2459 u64 64),Z3903,(R u18 Z1293 18)⟩⟩,⟨⟨Z158,(R (R Z1658 u80 80) u128 128),(R (R Z2935 u59 59) u61 61),(R (R Z4055 u93 93) u109 109)⟩,⟨(R Z802 u15 15),(R (R u39 Z1979 39) u55 55),Z3469,(R Z802 u15 15)⟩,⟨(R u18 Z1087 18),Z2229,Z3774,(R u18 Z1087 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2551 18) 34),(R Z3925 u76 76),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u79 Z331 79),(R u39 Z1752 39),Z2994,Z4076⟩,⟨(R u82 Z907 82),(R u56 Z2031 56),Z3540,(R u82 Z907 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2266,Z3831,(R (R Z1154 u31 31) u55 55)⟩,⟨Z1403,(R u119 Z2621 119),(R Z3986 u93 93),Z1403⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u98 Z1827 98),(R (R Z3120 u123 123) u128 128),Z4121⟩,⟨Z952,(R u34 Z2119 34),Z3614,Z952⟩,⟨(R u56 Z1202 56),(R u78 Z2368 78),Z3873,(R u56 Z1202 56)⟩,⟨(R Z1441 u76 76),Z2700,Z4011,(R Z1441 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1618,(R u56 Z2878 56),Z4039⟩,⟨(R u78 (R u77 Z705 77) 78),(R u98 Z1932 98),Z3339,Z4148⟩,⟨Z1025,(R Z2196 u59 59),Z3722,Z1025⟩,⟨(R u18 Z1306 18),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3909,(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1669 1) 34),Z2958,(R Z4059 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,Z3488,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1107 82),Z2235,Z3791,(R u82 Z1107 82)⟩,⟨Z1370,(R u98 (R u82 Z2577 82) 98),(R Z3931 u76 76),Z1370⟩⟩,⟨⟨Z353,Z1766,Z3071,Z4085⟩,⟨(R u82 Z914 82),Z2064,Z3572,(R u82 Z914 82)⟩,⟨Z1182,(R Z2297 u61 61),Z3848,Z1182⟩,⟨Z1410,(R Z2644 u123 123),Z3996,Z1410⟩⟩,⟨⟨Z520,(R u98 Z1838 98),(R u62 Z3195 62),(R Z4126 u109 109)⟩,⟨Z964,(R u34 Z2134 34),Z3619,Z964⟩,⟨Z1222,(R u63 Z2388 63),Z3880,Z1222⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),Z4017,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1629 u31 31) u64 64),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z4043⟩,⟨(R u79 (R u77 Z761 77) 79),(R u98 Z1944 98),Z3368,Z4155⟩,⟨Z1038,(R (R Z2219 u111 111) u123 123),Z3756,Z1038⟩,⟨(R u82 Z1325 82),Z2499,Z3913,(R u82 Z1325 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u98 Z1736 98),(R Z2962 u123 123),Z4065⟩,⟨(R u82 (R u65 Z864 65) 82),(R u56 (R u39 Z2017 39) 56),Z3496,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1119 82),Z2241,Z3803,(R u82 Z1119 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2594,(R Z3935 u76 76),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z395,(R (R Z1795 u97 97) u103 103),(R (R Z3092 u59 59) u64 64),Z4097⟩,⟨Z924,Z2077,Z3582,Z924⟩,⟨(R u56 Z1189 56),Z2329,Z3859,(R u56 Z1189 56)⟩,⟨Z1414,(R u56 Z2654 56),Z4000,Z1414⟩⟩,⟨⟨Z532,(R u39 Z1854 39),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z4131 u109 109)⟩,⟨(R u18 Z971 18),(R u98 Z2154 98),Z3641,(R u18 Z971 18)⟩,⟨Z1236,(R u63 (R u39 Z2399 39) 63),Z3884,Z1236⟩,⟨Z1500,(R u62 (R u56 Z2755 56) 62),Z4023,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1654 u95 95) u128 128),Z2922,Z4048⟩,⟨Z796,(R u39 Z1962 39),Z3415,Z4165⟩,⟨(R (R Z1070 u69 69) u93 93),Z2223,Z3762,(R (R Z1070 u69 69) u93 93)⟩,⟨(R u82 Z1334 82),Z2525,(R Z3921 u76 76),(R u82 Z1334 82)⟩⟩,⟨⟨(R u39 Z307 39),(R u98 Z1742 98),(R u62 Z2972 62),Z4071⟩,⟨(R u82 Z901 82),(R u56 Z2025 56),Z3517,(R u82 Z901 82)⟩,⟨Z1132,Z2252,Z3827,Z1132⟩,⟨Z1398,(R (R Z2615 u55 55) u59 59),Z3982,Z1398⟩⟩,⟨⟨(R u1 Z420 1),(R u34 Z1802 34),Z3112,Z4116⟩,⟨Z936,Z2093,Z3593,Z936⟩,⟨(R u56 Z1197 56),(R u62 Z2335 62),Z3863,(R u56 Z1197 56)⟩,⟨Z1425,Z2671,Z4005,Z1425⟩⟩,⟨⟨Z558,(R u39 Z1868 39),Z3317,Z4136⟩,⟨(R u18 Z981 18),Z2170,Z3682,(R u18 Z981 18)⟩,⟨Z1265,Z2450,Z3899,Z1265⟩,⟨(R u62 Z1507 62),(R (R Z2805 u120 120) u126 126),Z4027,(R u62 Z1507 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
