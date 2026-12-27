import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2563551 : Store4 := (node (node (node (node (node (lf 155655) (lf 11745452175) (lf 14564368537) (lf 3342709)) (node (lf 96216999387271) (lf 30790016876566) (lf 128108608643271) (lf 16241680498)) (node (lf 120407060603019) (lf 4094074909) (lf 131957100691630) (lf 16912449637)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 139104664395965) (lf 8486285992611741450374))) (node (node (lf 2617434119) (lf 32439284441139) (lf 1810525) (lf 133050571571216)) (node (lf 14161207443) (lf 8120639543) (lf 108807751488355205353373736) (lf 138550143057966)) (node (lf 8117414157133615939724) (lf 491576) (lf 134706483585203) (lf 138555109113976)) (node (lf 12416524425) (lf 1728595) (lf 3178773) (lf 12416524425))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 14832738461) (lf 136349643374616)) (node (lf 3691175943) (lf 1116994424628740264) (lf 58830449360938) (lf 126456320278586)) (node (lf 1368227) (lf 1630279) (lf 139104933028083) (lf 1368227)) (node (lf 102816082649227) (lf 5973385299) (lf 3178801) (lf 102816082649227))) (node (node (lf 95118293082253) (lf 12416622771) (lf 1053968771944571042) (lf 11677319203)) (node (lf 7969822190145161576584) (lf 102816351084699) (lf 110016824881924623227781164) (lf 126458467762266)) (node (lf 56628540153895) (lf 13490512009) (lf 66528238829624) (lf 56628540153895)) (node (lf 12685025453) (lf 14497235142) (lf 3342675) (lf 12685025453)))) (node (node (node (lf 1138823) (lf 3288719401) (lf 1794139) (lf 83572547584016)) (node (lf 1204243) (lf 101717107859607) (lf 15504007335) (lf 16912769148)) (node (lf 837755303000948874) (lf 8389107741) (lf 7584194609) (lf 133056342933606)) (node (lf 3825541159) (lf 7315628109) (lf 139104060407996) (lf 3825541159))) (node (node (lf 13355786375) (lf 32439284424723) (lf 14832853205) (lf 10200834072)) (node (lf 7748434236364146507923) (lf 8120639541) (lf 128108608430249) (lf 12214640694)) (node (lf 213006) (lf 614467) (lf 134156727763122) (lf 213006)) (node (lf 1400875) (lf 12470404363979179180050) (lf 3195173) (lf 1400875))) (node (node (lf 2885804043) (lf 6863008549520194945170) (lf 9298154428528259072156) (lf 100066027552796)) (node (lf 10268893319) (lf 1531963) (lf 130307900137643) (lf 136351925076026)) (node (lf 10773348927599370633250) (lf 13490512007) (lf 139104664576181) (lf 10773348927599370633250)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 3195187) (lf 8633913990596238000266))) (node (node (lf 1140973575) (lf 12685090997) (lf 893029) (lf 12483584058)) (node (lf 6107144219) (lf 846779546229620890) (lf 139104396091597) (lf 136354072559706)) (node (lf 56628540137479) (lf 1663051) (lf 136905574121688) (lf 56628540137479)) (node (lf 8707709976289488486540) (lf 14094483606) (lf 3309923) (lf 8707709976289488486540)))) (node (node (node (lf 1335435) (lf 3288670225) (lf 50033282596890) (lf 100065222246416)) (node (lf 3422740499) (lf 101167352135830) (lf 66528037642343) (lf 119858445107246)) (node (lf 414364153013288980) (lf 103916399599773) (lf 64329148555347) (lf 133056611369066)) (node (lf 7046832169) (lf 14832738445) (lf 3187075) (lf 7046832169))) (node (node (lf 13355901063) (lf 92484965266054652776169490) (lf 139103053766869) (lf 10201096216)) (node (lf 117108525703317) (lf 66524279021593) (lf 9150666052579048063176) (lf 131953610063926)) (node (lf 10805813393) (lf 11953940565911115726914) (lf 66528306159701) (lf 10805813393)) (node (lf 58827831894059) (lf 14295916691) (lf 3326245) (lf 58827831894059))) (node (node (lf 5033517067) (lf 3825639475) (lf 14765719712) (lf 10469810204)) (node (lf 819738705199775878) (lf 32439015923739) (lf 68727060930667) (lf 15435874371)) (node (lf 1876137) (lf 598087) (lf 9150688575524852891828) (lf 1876137)) (node (lf 3020251149) (lf 16443416787) (lf 3277117) (lf 3020251149))) (node (node (lf 3154239499) (lf 16443154581) (lf 1941733) (lf 1335397)) (node (lf 6107127827) (lf 4094124077) (lf 8855504637150434525356) (lf 15704342629)) (node (lf 100617059377319) (lf 7181262859) (lf 136904768684216) (lf 100617059377319)) (node (lf 26941189316623) (lf 14564368537) (lf 3309929) (lf 26941189316623)))) (node (node (node (lf 1006706695) (lf 97318524526737) (lf 120960977617050) (lf 15369109520)) (node (lf 5570453523) (lf 3825655861) (lf 66528037642313) (lf 128654538260526)) (node (lf 121508719730843) (lf 851282596235411612) (lf 63779392733234) (lf 136355548954736)) (node (lf 11342766217) (lf 4966629390) (lf 3285391) (lf 11342766217))) (node (node (lf 92918464454791) (lf 100617462112403) (lf 139103053766813) (lf 126454038577176)) (node (lf 1677910035) (lf 136901614297241) (lf 58830516477995) (lf 12482797626)) (node (lf 319523) (lf 1745101) (lf 68727597867093) (lf 319523)) (node (lf 90068884532266470469812234) (lf 16309182611) (lf 3326247) (lf 90068884532266470469812234))) (node (node (lf 13624270987) (lf 4094107701) (lf 1859683) (lf 131951865233436)) (node (lf 101715631349911) (lf 32438948806682) (lf 68727060930637) (lf 16643981379)) (node (lf 1026919682631073954) (lf 860233) (lf 66528306077753) (lf 1026919682631073954)) (node (lf 7315365933) (lf 16443482325) (lf 3293509) (lf 7315365933))) (node (node (lf 122887) (lf 31339772698647) (lf 57181517660198) (lf 15704342563)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 1974447) (lf 16241279077)) (node (lf 100617059360903) (lf 119860459298954) (lf 68727262249020) (lf 100617059360903)) (node (lf 26391433494542) (lf 16711885001) (lf 3342701) (lf 26391433494542))))) (node (node (node (node (lf 548871) (lf 792729753094504590) (lf 16711885001) (lf 3252619)) (node (lf 792713258540826760) (lf 30239925518358) (lf 15638257863) (lf 16643981347)) (node (lf 120409073885339) (lf 8389107765) (lf 1974385) (lf 16913309820)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 139104597410012) (lf 8486322021408760414342))) (node (node (lf 4764917767) (lf 63225610018867) (lf 68725718605909) (lf 136349106503696)) (node (lf 12013756563) (lf 66524279136297) (lf 136905372803303) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 491568) (lf 133605898215603) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 63228026200147) (lf 3211543) (lf 15637881001))) (node (node (lf 900812294652502150) (lf 133603213631667) (lf 16980353181) (lf 138548666662936)) (node (lf 10256632912558071889926) (lf 1116994424628740248) (lf 15906726115) (lf 128655343566906)) (node (lf 1400995) (lf 6912811079) (lf 136905641320661) (lf 1400995)) (node (lf 129205167055019) (lf 6241820755) (lf 3211569) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 1089997568963535010) (lf 12214255651)) (node (lf 1269787) (lf 103366643826858) (lf 132507057873101) (lf 128657491050586)) (node (lf 30239724199943) (lf 15638143177) (lf 66527433523256) (lf 30239724199943)) (node (lf 15906250925) (lf 118761350283414) (lf 3342685) (lf 15906250925)))) (node (node (node (lf 1204359) (lf 3288719377) (lf 50583642456138) (lf 85771570872336)) (node (lf 1812111379) (lf 100617327796375) (lf 127008828350631) (lf 100067235512366)) (node (lf 981870491076804746) (lf 95509714816837451367415836) (lf 62129655578672) (lf 136354877866086)) (node (lf 7046766631) (lf 14832738507) (lf 1139544861982818492) (lf 7046766631))) (node (node (lf 10134610055) (lf 63225878470707) (lf 14832853197) (lf 95667712540696)) (node (lf 10182981059645284720658) (lf 3825541145) (lf 136905372803273) (lf 15369420854)) (node (lf 180238) (lf 680003) (lf 133605831098546) (lf 180238)) (node (lf 32438747504683) (lf 12470512450370236071954) (lf 3227941) (lf 32438747504683))) (node (node (lf 5033287691) (lf 8929043885775664726162) (lf 14832836769) (lf 102265050841116)) (node (lf 12282175639) (lf 33539064487979) (lf 15772442795) (lf 138550948364346)) (node (lf 1482915) (lf 15503777927) (lf 139104933028053) (lf 1482915)) (node (lf 1417261) (lf 6241820693) (lf 3277107) (lf 1417261))) (node (node (lf 3154255887) (lf 12416622741) (lf 958565) (lf 548899)) (node (lf 50029725442067) (lf 102816283967642) (lf 139104396091565) (lf 138553095848026)) (node (lf 88858040197222780681601030) (lf 6107537483) (lf 136905574121656) (lf 88858040197222780681601030)) (node (lf 1433647) (lf 1777753) (lf 3342691) (lf 1433647)))) (node (node (node (lf 1335443) (lf 7583703081) (lf 121510733439131) (lf 102264245534736)) (node (lf 5570224147) (lf 101167352037526) (lf 62129454243913) (lf 11677769774)) (node (lf 414364153013288972) (lf 139100906021037) (lf 64329148555315) (lf 136355146301546)) (node (lf 7046897705) (lf 15906480269) (lf 3195139) (lf 7046897705))) (node (node (lf 13356032135) (lf 92487031301390908245950482) (lf 121510733455517) (lf 119856968712216)) (node (lf 954862087250813074) (lf 94300641405253634983526424) (lf 8855486620552901755048) (lf 133053121708086)) (node (lf 10805780625) (lf 1679561) (lf 66528306159669) (lf 10805780625)) (node (lf 58827026554891) (lf 133605361361107) (lf 3162407) (lf 58827026554891))) (node (node (lf 10403029131) (lf 4094074931) (lf 1802400) (lf 15369207836)) (node (lf 1253401) (lf 32989308665898) (lf 62129722712109) (lf 15704342595)) (node (lf 1482925) (lf 5973286983) (lf 9298262528114529304756) (lf 1482925)) (node (lf 7315234859) (lf 14295916693) (lf 3350935) (lf 7315234859))) (node (node (lf 122891) (lf 1499191) (lf 2007269) (lf 1876131)) (node (lf 3959644171) (lf 4094124061) (lf 9298240007367613317292) (lf 15705350250)) (node (lf 96218610196615) (lf 129207314784459) (lf 2072701) (lf 96218610196615)) (node (lf 25841409253391) (lf 1777865) (lf 3342697) (lf 25841409253391)))) (node (node (node (lf 1543626759) (lf 132503030833297) (lf 120960977551514) (lf 126453501706256)) (node (lf 12013707411) (lf 66524279136309) (lf 66528037642281) (lf 131953073193006)) (node (lf 103914654638229) (lf 1135011022027194524) (lf 63779392602162) (lf 138554572243056)) (node (lf 15637749927) (lf 925773) (lf 3293443) (lf 15637749927))) (node (node (lf 110510650499207) (lf 133602945179827) (lf 16980353237) (lf 128653061865496)) (node (lf 1677910023) (lf 136901614280857) (lf 59380809351242) (lf 119859250413626)) (node (lf 352291) (lf 1876173) (lf 68727597867061) (lf 352291)) (node (lf 102816082665643) (lf 133605361344659) (lf 3162411) (lf 102816082665643))) (node (node (lf 11476885643) (lf 7852204085) (lf 63229100089443) (lf 133051376877596)) (node (lf 7969714099905612644488) (lf 103916399648939) (lf 68727060930605) (lf 16912449603)) (node (lf 1368103) (lf 7047159881) (lf 66527500640313) (lf 1368103)) (node (lf 11879686315) (lf 16443416725) (lf 3342661) (lf 11879686315))) (node (node (lf 3154239495) (lf 30239992635415) (lf 57181517430822) (lf 16107044899)) (node (lf 102814874558611) (lf 33539064438813) (lf 1925351) (lf 16242221170)) (node (lf 127005875364007) (lf 128656552321162) (lf 68727262117948) (lf 127005875364007)) (node (lf 25841342136334) (lf 14564270233) (lf 3285391) (lf 25841342136334))))) (node (node (node (node (lf 548883) (lf 1450033) (lf 14564270233) (lf 3187075)) (node (lf 792721505079378060) (lf 101717107957927) (lf 15638257831) (lf 16644333688)) (node (lf 120409073868947) (lf 4094009373) (lf 7584194665) (lf 128658296356966)) (node (lf 1384489) (lf 761933) (lf 139104597409980) (lf 1384489))) (node (node (lf 4765048839) (lf 63225878454323) (lf 68725718605853) (lf 138548129792016)) (node (lf 14161240211) (lf 66524279136281) (lf 136904835915977) (lf 12214362166)) (node (lf 1812127759) (lf 458800) (lf 134156727894226) (lf 1812127759)) (node (lf 15637749897) (lf 63227623530515) (lf 3244315) (lf 15637749897))) (node (node (lf 1138699) (lf 133602945163411) (lf 139103053717661) (lf 10469269532)) (node (lf 10268893331) (lf 1116994424628641944) (lf 130307900334283) (lf 131953878499386)) (node (lf 1466531) (lf 6912794631) (lf 136905641320629) (lf 1466531)) (node (lf 129205167022219) (lf 7852433491) (lf 3309873) (lf 129205167022219))) (node (node (lf 1171471) (lf 12148170901) (lf 827491) (lf 12215148598)) (node (lf 1946378251) (lf 103366643826842) (lf 139104127639757) (lf 131956025983066)) (node (lf 56628540203047) (lf 15638012041) (lf 136905641238745) (lf 56628540203047)) (node (lf 15906349229) (lf 14497235094) (lf 3318163) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 7583703087) (lf 50583642456090) (lf 9663963152)) (node (lf 3422724115) (lf 828762948696850582) (lf 1044962122311188646) (lf 102266258800686)) (node (lf 1286173) (lf 103916399665309) (lf 132506990739632) (lf 138553901154406)) (node (lf 3825606697) (lf 15906480331) (lf 1139544861982818492) (lf 3825606697))) (node (node (lf 13355835527) (lf 63225610002451) (lf 16980353243) (lf 100065759117336)) (node (lf 86321931657363) (lf 8120639529) (lf 136905372803241) (lf 126456051843126)) (node (lf 88521223381137) (lf 811075) (lf 2007157) (lf 88521223381137)) (node (lf 58827026571307) (lf 14698586323) (lf 3260709) (lf 58827026571307))) (node (node (lf 2885902347) (lf 8929061900174174208146) (lf 1802456) (lf 10469531676)) (node (lf 12282159251) (lf 33539064487963) (lf 1062978719843958954) (lf 14630469699)) (node (lf 1417385) (lf 126457260597382) (lf 139104933028021) (lf 1417385)) (node (lf 3288703019) (lf 14564368595) (lf 3309875) (lf 3288703019))) (node (node (lf 139279) (lf 16443187381) (lf 1876195) (lf 14630469667)) (node (lf 50031738724379) (lf 1548349) (lf 139104127393965) (lf 15435874405)) (node (lf 88859811084653856798556166) (lf 7181393995) (lf 136905573990584) (lf 88859811084653856798556166)) (node (lf 26941189349415) (lf 66526426865689) (lf 3178857) (lf 26941189349415)))) (node (node (node (lf 89070240874630) (lf 7583703057) (lf 121510733373595) (lf 119856431841296)) (node (lf 3422773267) (lf 100617260679318) (lf 66527500755017) (lf 15369355310)) (node (lf 103914654638235) (lf 139100906021021) (lf 64329148424243) (lf 138554169589866)) (node (lf 11879653543) (lf 614415) (lf 3227907) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 92487031319405306755432466) (lf 139103053766861) (lf 10201374744)) (node (lf 954862087519248530) (lf 136901614297269) (lf 9150634525732254580904) (lf 136351656640566)) (node (lf 88521156264080) (lf 1745097) (lf 68727329415253) (lf 88521156264080)) (node (lf 90067113590792198824411146) (lf 16309248211) (lf 3211559) (lf 90067113590792198824411146))) (node (node (lf 13624254603) (lf 3557187605) (lf 1769632) (lf 126454307012636)) (node (lf 396347555212083220) (lf 32989308665882) (lf 68726792478797) (lf 16107044931)) (node (lf 1876141) (lf 7047028807) (lf 9298276040562678857908) (lf 1876141)) (node (lf 4094042157) (lf 14832836821) (lf 3178821) (lf 4094042157))) (node (node (lf 3154239499) (lf 31339772796967) (lf 1892455) (lf 15435874339)) (node (lf 6107127819) (lf 8389107771) (lf 1974507) (lf 16107044965)) (node (lf 100616656707719) (lf 120410282221707) (lf 68727329366077) (lf 100616656707719)) (node (lf 26391433527334) (lf 2040025) (lf 3178861) (lf 26391433527334)))) (node (node (node (lf 2617368583) (lf 132503030800529) (lf 990912328639266970) (lf 128652524994576)) (node (lf 10403111059) (lf 3825655849) (lf 108807456308923179341512744) (lf 133052584837166)) (node (lf 121506840682645) (lf 4094107697) (lf 63228495937586) (lf 136355683172466)) (node (lf 12416589993) (lf 925769) (lf 3326211) (lf 12416589993))) (node (node (lf 92919001391241) (lf 102816485367955) (lf 14832803997) (lf 131951596797976)) (node (lf 3691192343) (lf 136901614182553) (lf 59380809351210) (lf 12483076154)) (node (lf 417827) (lf 1876181) (lf 112434528969722038816768052) (lf 417827)) (node (lf 102815948431499) (lf 1089990970819895442) (lf 3244331) (lf 102815948431499))) (node (node (lf 13624369291) (lf 4094074901) (lf 106993846205060452603936802) (lf 136349911810076)) (node (lf 7969822190145161576596) (lf 103916399648923) (lf 110016382146554406048989228) (lf 14630559834)) (node (lf 30239724216359) (lf 14564270279) (lf 66528238960728) (lf 30239724216359)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 3162451) (lf 12684992683))) (node (node (lf 385039) (lf 30790016974886) (lf 56631426072614) (lf 16107462768)) (node (lf 120407060603027) (lf 68723570860077) (lf 1925295) (lf 16643981413)) (node (lf 127005875298439) (lf 1679437) (lf 68726725247036) (lf 127005875298439)) (node (lf 11879702699) (lf 16711884953) (lf 3277173) (lf 11879702699))))) (node (node (node (node (lf 9518817198302440800262) (lf 3288719405) (lf 16711884953) (lf 3219847)) (node (lf 792721505079361672) (lf 101717107957911) (lf 15504007367) (lf 16912449571)) (node (lf 120409073868939) (lf 8389107757) (lf 62129722695729) (lf 131956831289446)) (node (lf 3288670247) (lf 893005) (lf 139104597278908) (lf 3288670247))) (node (node (lf 11208302727) (lf 63225475784723) (lf 12839352759550854397980) (lf 85772107743256)) (node (lf 14161436819) (lf 3825639449) (lf 136904835915945) (lf 119858981978166)) (node (lf 213014) (lf 581699) (lf 134156727894194) (lf 213014)) (node (lf 8560118009301034123400) (lf 63228026183699) (lf 3178789) (lf 8560118009301034123400))) (node (node (lf 1812062219) (lf 133603213598867) (lf 139103053652125) (lf 95667980976156)) (node (lf 100615582834823) (lf 1116994424494424216) (lf 130307900334251) (lf 133053390143546)) (node (lf 1859747) (lf 15503794375) (lf 139104664576213) (lf 1859747)) (node (lf 8633859947400709554314) (lf 7852466261) (lf 3162419) (lf 8633859947400709554314))) (node (node (lf 1140973579) (lf 16443154611) (lf 860261) (lf 12482723875)) (node (lf 3959660571) (lf 103366643761306) (lf 139104127639725) (lf 133055537627226)) (node (lf 56628003266567) (lf 1044953874296258696) (lf 136905641107641) (lf 56628003266567)) (node (lf 15906218125) (lf 14497136790) (lf 3162467) (lf 15906218125)))) (node (node (node (lf 1204363) (lf 7583703085) (lf 50583642390554) (lf 95667175669776)) (node (lf 1812127763) (lf 101167352135846) (lf 1908841) (lf 11677491246)) (node (lf 270231922305826828) (lf 139100906021045) (lf 1990771) (lf 131957099724906)) (node (lf 3288670217) (lf 15906611405) (lf 3162371) (lf 3288670217))) (node (node (lf 11208417415) (lf 63225878437907) (lf 14832853149) (lf 102264782405656)) (node (lf 99516339658901) (lf 8120639513) (lf 136904835670185) (lf 128655075131446)) (node (lf 10805813401) (lf 696397) (lf 68727597867123) (lf 10805813401)) (node (lf 58827831877675) (lf 16309199059) (lf 3309861) (lf 58827831877675))) (node (node (lf 5033385995) (lf 1482805) (lf 14765719712) (lf 119857237147676)) (node (lf 12282159239) (lf 33539064422427) (lf 1941613) (lf 827459)) (node (lf 1482921) (lf 1646665) (lf 9298276040563618513076) (lf 1482921)) (node (lf 4094009387) (lf 14832804051) (lf 3211577) (lf 4094009387))) (node (node (lf 3154255887) (lf 16443220149) (lf 1908965) (lf 14631067738)) (node (lf 3959644179) (lf 4094124085) (lf 9298240007368016167116) (lf 15436914790)) (node (lf 88859811120682653817520134) (lf 6107521035) (lf 1121530463204868280) (lf 88859811120682653817520134)) (node (lf 26941189349391) (lf 1777877) (lf 3228009) (lf 26941189349391)))) (node (node (node (lf 1105927) (lf 91882494582086001678942224) (lf 120960977617098) (lf 9664503824)) (node (lf 5570256915) (lf 1515577) (lf 66527500754985) (lf 126455514972206)) (node (lf 121506840682651) (lf 139100905906333) (lf 63779392733266) (lf 133057014022256)) (node (lf 12416524455) (lf 5033746447) (lf 3260675) (lf 12416524455))) (node (node (lf 84122371432583) (lf 102816619602099) (lf 121510733389981) (lf 15369175064)) (node (lf 1237015) (lf 136901614297257) (lf 1925227) (lf 138550679928886)) (node (lf 1335331) (lf 1876169) (lf 68727329415221) (lf 1335331)) (node (lf 90068884478223274941366282) (lf 14698569875) (lf 3309863) (lf 90068884478223274941366282))) (node (node (lf 10403045515) (lf 7852171315) (lf 14765719712) (lf 128653330300956)) (node (lf 396347555212083208) (lf 32989308600346) (lf 68726792478765) (lf 16241279043)) (node (lf 1876149) (lf 729161) (lf 2039929) (lf 1876149)) (node (lf 7315267629) (lf 16443449557) (lf 3227973) (lf 7315267629))) (node (node (lf 3154239495) (lf 31339772796951) (lf 57181517660230) (lf 15436374118)) (node (lf 6107389979) (lf 33539064504349) (lf 1974503) (lf 16108003440)) (node (lf 127005875314855) (lf 129207314768011) (lf 68727262249052) (lf 127005875314855)) (node (lf 26391433527310) (lf 1777817) (lf 3244397) (lf 26391433527310)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 120410617757850) (lf 131951059927056)) (node (lf 12013723795) (lf 3825655833) (lf 108807751456828358694338600) (lf 136351119769646)) (node (lf 121508719763613) (lf 4026990640) (lf 134706483716307) (lf 138554706460786)) (node (lf 15637815465) (lf 925713) (lf 3350935) (lf 15637815465))) (node (node (lf 110512261177481) (lf 133603213615283) (lf 16980353229) (lf 133051108442136)) (node (lf 3691175955) (lf 833265998702641304) (lf 59380809154602) (lf 15369453626)) (node (lf 811043) (lf 125358554317000) (lf 112434676557187076642734132) (lf 811043)) (node (lf 129205167038635) (lf 1744981) (lf 3309867) (lf 129205167038635))) (node (node (lf 13624500363) (lf 7852236853) (lf 106994141352965631956762658) (lf 138548935098396)) (node (lf 7969822186296669536392) (lf 103916399583387) (lf 110016824868412175078228012) (lf 15369715802)) (node (lf 56628003282983) (lf 15638012103) (lf 66528238960696) (lf 56628003282983)) (node (lf 15906218155) (lf 14564352151) (lf 3293523) (lf 15906218155))) (node (node (lf 96216999387275) (lf 30790016974870) (lf 15638257891) (lf 16241279011)) (node (lf 102814874558603) (lf 68723570860061) (lf 1892527) (lf 16644874360)) (node (lf 6715398561535624495238) (lf 630859) (lf 139104664527069) (lf 6715398561535624495238)) (node (lf 11745452199) (lf 16711885013) (lf 3309941) (lf 11745452199))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x183a391c3b507c1 0x11da392c215041a 0x188a393c327065a 0x3dc0934729842a) (w 0x1cb607182e48e57 0x15721fdc3fb067d 0x3dc360472f8922 0x17942d747318dc2)) (q (w 0x1cce19881490bb2 0x137c2d586030bed 0x1cd60b281f489bf 0xc9239bc24305c5) (w 0xbcc32c4739841a 0x1cf606483e68e77 0x5239fc0f70251 0x171a3a0c145048e))) (q (q (w 0x8cc2d385c78c0a 0xa8413e42338292 0x1d1617a831e8e87 0x1cb23a3c26d0aa9) (w 0x984124472d85da 0x7740ef85848e93 0x1d361fe85708e97 0x523a7c31505c9)) (q (w 0x1a2400a466f8cde 0x19a633480148ea3 0xcfa3a9c59f0bb5 0xfea3aac43f0876) (w 0x10b422943fb87e2 0x11cc18c85848eaf 0x1d660aa815708e2 0x19ce19f86730029)))) (q (q (q (w 0x1d6e23884730b05 0xcfa332c6650029 0xff42b6475d886a 0x173c30385a88ebf) (w 0x16642e545cf8292 0x16122ccc5ad046a 0x5623b0c47108e6 0x16c2344c7030d12)) (q (w 0x15b22cfc1490b3e 0x11cc29345b18a82 0x1d9602d82e28ec7 0x1d9e0a081450529) (w 0x149a26fc4df0291 0x1d5422647698a82 0x15a23b5c5710956 0xbcc32f476d8a82))) (q (q (w 0xc24191476f85ea 0x1b0417986548ee3 0x196c17986c68ee7 0x191c18486a08eeb) (w 0x195c18487148eef 0x1dee248847a8ef3 0xace37e85cf0565 0x2d22e7c7670029)) (q (w 0x11cc292426584ca 0x5040c0476788da 0x11bc239856a8303 0x1dfe0d882d68efb) (w 0x53c161478185fe 0x82c19242c3858a 0x98413482e4858b 0x1e16302858e8f07))))) (q (q (q (q (w 0x1e1e0a480070b4e 0x15823c4c1ad0366 0x6c40fd478b8a62 0x1e3e15087128f1b) (w 0x1a146c21f0519 0x15e22c7c5910b1e 0x14bc28d45918a5a 0x76e0ed81c88f23)) (q (w 0x19023c9c2ed0641 0x1a7a3cac29f0542 0x1a2a3cbc6c90362 0x5940fd47998542) (w 0x1e76297857a8f37 0x118a3cfc16508f9 0xc92231c14708da 0x12442b147a18542))) (q (q (w 0x14b417685868f47 0x10c6218875c8f4b 0xf5c2a8475d882e 0x1ea611582d48f4f) (w 0x17723d5c3d90b11 0x10b422645dd8c0a 0x1a6c105861e8f5b 0x15f23d7c1eb041a)) (q (w 0xf3422647b189a2 0xf341e7844c8f67 0x107a3dbc33f0f6b 0x10ac19f47b9876a) (w 0x1ef621584168f77 0xcfa3dfc3d5067d 0xcfa3e0c3ef07e6 0x53416347c38806)))) (q (q (q (w 0x1f1e3e0844c8f8b 0x154a3e4c3cf067d 0x1f2e2b4857104da 0xafa3e6c4290f75) (w 0x68c25947cf84c2 0x6023e8c5690ada 0xa543e9c291032e 0x1c3c285d48fab)) (q (w 0x13f423045d58662 0x8a43c3478589fe 0x9bc2aa42298442 0x11cc3e547d78b02) (w 0x116429347d98ad2 0x1f7612182948fb7 0x14323efc24305d5 0xbb42c447e1840a))) (q (q (w 0x118623684608fc7 0x1cf23f2c3b507c9 0xf64292473d87f6 0x1fa61d984190fcf) (w 0x15a23f5c42d0b0d 0x15b23f6c4af07f2 0xf920d1c5690346 0x5223f7c3e906ba)) (q (w 0xe4404145998b32 0x107c1c584188fe3 0x28c16e81088fe7 0x1fde121852a8feb) (w 0x17523fcc52f0ac1 0xf921b5c36b06de 0x1741bd436f87ea 0xc823fdc419082e)))))) (q (q (q (q (q (w 0xb4428e47fd8612 0x134425d42d18982 0x200607b840e8fff 0x103a1ffc3ff0f85) (w 0xb8a3e1c36d01d2 0x49a401c26704de 0x1f4094480581ce 0x18ac1578562900f)) (q (w 0x202e12185269013 0x1f7a406c06d0255 0x176c198480f838a 0x204624884768bb7) (w 0x32c31548138d36 0x205e2618524902b 0x20661eb83d90899 0xf9240dc13308a9))) (q (q (w 0x1132018c3e10062 0x130c295481d87ae 0x207e40c88168987 0xbb417f82e30d19) (w 0x208e1f5844c9043 0x2096018834d07c1 0x1132413c3f50fa1 0x99c2aa882987ea)) (q (w 0x13941c788170d2a 0x205e40f8695067e 0xa4440fc02f0301 0x205c261482b851e) (w 0xa440a7881e8987 0xe3c2264817851e 0xebc1fa833f103f 0x158a416c6950986)))) (q (q (q (w 0xfdc404482f854a 0x20261f5869f0922 0x1132418c39f0c1d 0x20ce1c788099012) (w 0xabc41ac1330c55 0x20de28585630e4a 0x1a5c41688330d35 0x20b434a87b6905b)) (q (w 0x138c3db482d8986 0x130e2618695105a 0xcc2271c0a10521 0x9bc17245d78bae) (w 0x130e27d84c28f6f 0x160a416c4a30ad1 0xfd441248338a82 0x20ee3bb857a9073))) (q (q (w 0x12ca3dec3730f79 0x4c4307419b8336 0x20fe1cf8453107b 0x191c1cf883d08ad) (w 0xcc241ec421084a 0x116429245d98bb2 0x124439784770a5a 0x14ac13385549083)) (q (w 0x210434f48438a4a 0x16e2420c6970d36 0xac40b583310ea6 0x1cbc2b184790a72) (w 0x1a4c330868f105e 0x210c22c869f0922 0xd0c1a286950ae6 0x18ac34b869b1082))))) (q (q (q (q (w 0xdf441283eb07ee 0xac641c8695067e 0x1572198c2af0641 0x14b441285b987d6) (w 0x1a5426187550b06 0x1a6c41c869f0922 0xac615886a10d2e 0x11dc23e818b0941)) (q (w 0xac627a82b08ea7 0x1a6a417c107083d 0x204c34b48418e5e 0x210642086969027) (w 0xac641283ef0561 0x2092058c0b107b9 0xabc40a43dd87de 0x10ec2c148158f32))) (q (q (w 0x211e076840c908b 0x212622983d508a9 0xac2425c7550b05 0x21363da82b189f6) (w 0xdaa427c0e90819 0x102c206853901d6 0x204c1a183450af6 0x1a5c34986610d1e)) (q (w 0x110434886471042 0x11641d084210856 0x212c35084cb0a46 0x13d426182b10a3e) (w 0x3ae34a884d067e 0xa5c15282910d15 0xf7c1fb862b0ac6 0xac4291844d07d6)))) (q (q (q (w 0x1a5c27a869b0922 0x209c34f40eb81d6 0xac434a851f01d6 0xfac42040eb89ea) (w 0x204e41185628987 0x11043238421109d 0x213642786469043 0x191c21083a1109d)) (q (w 0x1a541d7833f0882 0x4a2427c2b10d22 0x214e074885180da 0x1a5c29088271011) (w 0xc92404c6950d36 0x210434f4855853e 0x14b422683eb07ea 0xac442788090a4e))) (q (q (w 0xac41da80eb09ea 0x26e04d826481d7 0x932132c14708c1 0x5040bf424d828a) (w 0x1186239855082ff 0x92a2a8c4730aa5 0x50c0e4424b828a 0x71e0a181c68393)) (q (w 0x153a0c1c1410305 0x514124454f88e6 0x154e23987468493 0x13c22aac4730aa9) (w 0x11bc25844f188e2 0x12ce23784b28963 0x13ba279c47109e5 0x11bc25a44ef88e2))))))) (q (q (q (q (q (q (w 0x1d1e0a28748896b 0x76a3a4c4730f4d 0x51c3c241db8286 0x1e9e1ec87d68f0b) (w 0x12720dbc13b036d 0x4ec0dc449d88ce 0x127e233849e8373 0x14fa250c4670941)) (q (w 0x11ac29e453f88d6 0x8d609e82348a7b 0x5aa118c13d0461 0x11a4270416b8272) (w 0x137623484dc89c3 0xeaa1d4c32b0751 0x4ec0da43ab8656 0x5be09c816e836b))) (q (q (w 0x117a0b6c13902d9 0x4fc22e445f827e 0x8ce09e823288bb 0x1132159c6830565) (w 0x4ec3c447d7887a 0xdae194836a8f13 0x1a3b5c77d0ed5 0x1674003459b8b36)) (q (w 0x164e2c980068b3b 0x1a2cac595000d 0x169c0a440078b2e 0x169e2d481488b2f) (w 0x5222d4c5ab0291 0x16bc0a445ab8b5a 0x16b630285e68293 0x16ea2d7c6050b65)))) (q (q (q (w 0x181c2e445b38c0a 0x164e30385928b77 0x17ba2d3c6070b4d 0x180c2ca45c98c06) (w 0x16a630185a88b2b 0x1a2ebc6030bad 0x17ec2d540078bf6 0x177e2f285de8b57)) (q (w 0x17622cdc5e50b35 0x174c2ce45d98bca 0x5060a080148b3b 0x520a5c14b0029) (w 0x4dc00a4147828e 0x50e0a18014826f 0x520a2c1450029 0x19dc00a45d38ce2))) (q (q (w 0x179e34080148bcb 0x522f7c67d0029 0x340ac40158d0a 0x460088158801b) (w 0x117a009c01302b1 0xcb422e4159865a 0x566232815888bb 0x1e1222ec46508b9)) (q (w 0x11cc3d3445f88da 0x3ae27d80ea8bf7 0x1492301c2870e8d 0x2064302c0eb04ca) (w 0x157a303c695067e 0x1ed43034671863a 0x1492303c695067e 0x9c0c04677903a))))) (q (q (q (q (w 0x440068144804f 0x1a0605e827e8cfb 0x1132342c68b054a 0x10423c2c3a11042) (w 0xc823d3c0f706da 0x2066157880985e6 0x1a1412187a70d19 0x1e141fb862b043e)) (q (w 0x3ac34c82650a4e 0x18141d086910c0e 0x1e1615787fc8d0b 0x102a342c6850d3d) (w 0x2106210882186da 0x3ac34c83a1089a 0x1a44342860507ea 0x210c21f844c8c0b))) (q (q (w 0x1cca342c3390d2a 0x994342484f86ae 0xc92342c0eb0c0e 0x8141914857855e) (w 0xbb42ae848f0a1a 0x10fc26184e90b12 0xce413286951086 0x1a7c29680eb0c0e)) (q (w 0x130e302868507d6 0x1a1624a84970e65 0x191c42cc3090af5 0x1a8429684210882) (w 0x181c30284c30a82 0x130e26183f5089a 0x110432382ff0af5 0x16c0e3485b8842)))) (q (q (q (w 0xb94171815310bb 0x217e3aa85fb0aaa 0x218600580a10fa9 0xbac17281dd038d) (w 0x217e34a885e90c7 0x217c42dc85b0d19 0xce434a87550d42 0x1134290852d01d6)) (q (w 0x217e30386050986 0x1a442bd872d0819 0x216c21086a10742 0x217c2a0844d0d42) (w 0x130c290852d0c0e 0xa443cc485b8c0a 0xfac1ef8561052e 0x216c34f84c30a42))) (q (q (w 0x216c1fa86050a5a 0x18162cd85cc8987 0x162416e81150211 0x14ac05186951086) (w 0xdd41c684531052 0xce413287f3082e 0x39c16a41158856 0xed408a479985e6)) (q (w 0x45607586070986 0x1f9a261c2130291 0xf442954607879e 0x13dc34d47e78a4e) (w 0x1a841b6885b8ffe 0x181c34c869108b2 0x1a8242fc4290876 0x12ec267884510b6)))))) (q (q (q (q (q (w 0x1a4440e836d08b2 0xcfc42f86990ff6 0x207607581150d2a 0x211634c87ff0d35) (w 0xcfc42f881d0ced 0x19de07581150d2a 0x20762c381e509e1 0xcfc42f87b30ced)) (q (w 0x19de07581150d2a 0xc8a3d9c3070b3d 0x20b242dc7250eee 0x10943e1485f8a86) (w 0x191c21087c290cb 0x21a6098883090cf 0x21943238441107d 0x114a41fc6990d36))) (q (q (w 0x21b6220886b8262 0x20fe075883f0ced 0xc92437c18d0465 0xe842944871840a) (w 0x45427b883e90e7 0xb8c276885c907f 0x217621f858905ca 0x162243ac2a50ac1)) (q (w 0x90c42e48778f26 0x2174404868c90bb 0x161c29688750d16 0xfac43486470f26) (w 0x18ac34f82af08a6 0x19dc21f844d07ee 0x3ac34d883f0d42 0x21a6032812890bb)))) (q (q (q (w 0xabc42e84e910ed 0x1a7c22683f70c56 0x19dc41f86a1087e 0x20fc350843f1052) (w 0x6bc399483f8cee 0x1f6e10f87da90bb 0x211243cc2970f25 0x1a84421845909ee)) (q (w 0xda41c688770d2a 0xed43158417055e 0x454075844d07ee 0x20fc348842b0672) (w 0xa3a075c69f0cee 0x10ac4144115832a 0x20fc34880eb032b 0xd2c1f440eb8cee))) (q (q (w 0x19de1d3836a88b3 0x14bc21e84211075 0x10ec35080eb0d3a 0x20fe34f8695067e) (w 0xcfc1ec83d50fa1 0xf8243dc83f0d2a 0xf5443d85690906 0x1a5419f83d9079e)) (q (w 0xf3c41c4483907e 0xf641ea8483105a 0x113441f8695067e 0x20b610f851a8907) (w 0x20fe297842510b1 0x1a8443dc7930b0d 0x21fe15787f890fb 0x15e243ec2af10fa))))) (q (q (q (q (w 0xfbc241488189a2 0x1cca241c695067e 0x1ff2441c4db09b2 0x38c0934885852e) (w 0x207640e8582910f 0x15b2444c3a107c9 0x1032445c2970a5a 0x2182446c0e9084a)) (q (w 0x20fc3504861814e 0x1a5422087550c8e 0x3ac34e86910906 0x1c9442b862a907f) (w 0x9bc2304725825e 0x1a7c41f844c90af 0x1c960988724907f 0x18aa447c02d07d1))) (q (q (w 0x21fe1f583f710fe 0x224634f80eb0d3a 0x215e2c188570b11 0x1a84241843f08a5) (w 0xcfa448c83f1122 0x2082449c445088e 0xe8420548958742 0x151c1d780b0912f)) (q (w 0x151e2cf85f88163 0x15da44cc0f70821 0x2841de489b89a2 0x137244ec3e707c2) (w 0x32c1f344dd8bee 0x15262a48526913f 0x8c2450c38d06f5 0x33c22c48a384ee)))) (q (q (q (w 0x22961a083e688b3 0xe061c483810975 0x17ca2e4c5c90bed 0xd1c1f048a78b3e) (w 0x40608087b89153 0x22ae08383770835 0x71a04dc09b01bd 0x205a456c2eb0626)) (q (w 0x155240bc5550aa6 0xd2c1f348af84de 0x22ce131824a9163 0x162245ac2eb05ce) (w 0x87c13f48b785ba 0x22ee02f82e69173 0x71445ec0ff05cd 0x113e1f5844e917f))) (q (q (w 0x1432460c2f50645 0x10bc41d48c3899e 0xcc2462c4211077 0x1dde42d88350eee) (w 0xc7a41ac20f0291 0x14e444182ad0426 0x216e2be857b0a76 0x1132392c7250eed)) (q (w 0x1a7c350869d10fe 0x1a7429788c50eef 0x1152462c69f0d42 0x224644888c787e6) (w 0x232619a83471139 0x15dc102848f1185 0x18ac15783250abe 0xccc19a8449025e)))))))) (q (q (q (q (q (q (q (w 0x14bc448844b107e 0x108434f86a10d3a 0x21fc3928454907f 0x23143bb883f0d36) (w 0x1dde350869f0d3a 0x1ddc07583f30899 0x1ddc46380ea907f 0x191c40a87fc90ff)) (q (w 0x1a7c1da842f07ca 0x1ddc07583f30d42 0x2dc4444815907e 0x1a6409588211123) (w 0x4c4307806d09ea 0xccc40a86910892 0x1ddc07583f3066a 0x1dde41f887f0842))) (q (q (w 0x21fc3bb87250d35 0xe8428d47258d3e 0x114c46387548eef 0x20fe3928695102b) (w 0xc942ec85331069 0x126c24c878b0ac2 0x1a3c3498837055e 0xfac1fb862b0cc2)) (q (w 0x133c274869b089a 0x1a7c34e872510ae 0x1e2e1be8339107e 0x120a41ac4e910ad) (w 0x14b42b0478b8f16 0x1014315887d055e 0x1a7434f844d07d6 0x110c433478b8f16)))) (q (q (q (w 0x1c943c5842d0d22 0xe9c05d836a906f 0x103420781270746 0x1a4c099862b01d2) (w 0x1a6c1b5c8310cc2 0x1a4441b869909ea 0x110c216834f0c8e 0x20fc3c584210eaa)) (q (w 0x198634e87250d2a 0xa3a3c5c4431099 0x1e9419048318486 0x20de15787a58ac2) (w 0x11341f584050c56 0x1c9433080eb0d3e 0x49c448840c8cc3 0x191c225842101d2))) (q (q (w 0x198421686910886 0xc82330c725107e 0x10cc19f469f852e 0x16f40db4437886e) (w 0xd241f347258b52 0x21362748582907f 0xa5414982610499 0x21f606788b090cf)) (q (w 0x1f2a43fc3d90f95 0xc82448c3350956 0xa240bf48c385ea 0xf9c246802f032e) (w 0x153415a856a82ff 0xb9c051824a918b 0x13ec23148cb85c6 0x1dc4284857c88c7))))) (q (q (q (q (w 0x1a84448869b0612 0x120c21786470842 0x1984348844d0856 0x16cc0da45098d2a) (w 0x1eb428448cd8b2e 0x142633083f50d22 0x15b2467c2410529 0x9bc2a848d1856a)) (q (w 0x234e15b857084df 0xce424144a7894e 0x108422648d5866a 0x12cc0a7855091af) (w 0xd7c27a84fb104e 0x102434a87cb113a 0x236646a86610a12 0xd7c46dc7551051))) (q (q (w 0x102444e88d90d2a 0x237633088d50a12 0x120c3aa84e510ed 0x191a241c2970d2a) (w 0x1154210844306d6 0x1424241834f1052 0x1a6c33085710d3a 0xdae46c88dd09ea)) (q (w 0x20f441085110aed 0x14241b6869d108a 0xdac34c869b09a2 0x198434a87cb0946) (w 0x2272241c6a111aa 0x123c3ec44a38682 0x1a5c22d84a308ee 0x1a6434e84090906)))) (q (q (q (w 0x2354330850906d6 0x1a5446488da8907 0x198424185090812 0x1d4c2e484e08a23) (w 0xd641c3850503a6 0x128c23b84bb0982 0x15cc288869708b6 0x1a641b688d50906)) (q (w 0x19842ab869306d6 0xdae34e85090812 0x1982241c3a30ced 0xf821b5c36b07ea) (w 0x2342158c2b106be 0x6fc17144a38a8a 0x1a7c14845098486 0x17261dd852a8a23))) (q (q (w 0x49a33bc1e50b0d 0xe3420b4693817a 0x90c1724697871e 0x1d4e18183208d33) (w 0x11223e5c4eb0b09 0x102441484550262 0x3ac201833311aa 0xe7c307866106d6)) (q (w 0x21163fe8646907b 0xe7c30784550262 0x1a84201856d052e 0x183e330836b01d6) (w 0x20f4348883b0899 0x1a84201860f0a5a 0x183e330836b01d6 0x1a2a41dc2431055)))))) (q (q (q (q (q (w 0xb9410f82430d02 0x18ac2bd82f50d1a 0xdac0978117023e 0xa5c2268455108a) (w 0x12ac2b485710a5a 0x3ac201860f0d36 0x235c350866106d6 0x19841b580eb0806)) (q (w 0x10b43c586908c1f 0x3ac201860f089a 0xac41d0866106d6 0x3ac20185410ad2) (w 0x1404307866106d6 0x15042b484a50956 0xdac07584030c1e 0x100c22684210cc2))) (q (q (w 0xac6330836b01d6 0xdae10b85a70b85 0x170e19a854b0fa1 0x183e19f84e510ad) (w 0x167a330c3a107d1 0x11e2346c20f0426 0x8ca34dc49702c2 0x17fc29e423384a2)) (q (w 0xe2c3df45ff8bb2 0xee406683e48d43 0x1f261c587c88f17 0x11da41ec5cb0461) (w 0x2dc093484586b2 0x23461e683bc90ef 0x13c241ac3391069 0x1d0417243398672)))) (q (q (q (w 0x183e3aa860e91ab 0x15b246cc7551069 0x100c3aa48db8a9a 0x1542201c45508a6) (w 0x14e444148dd87ae 0x16cc0dc48df8a76 0x70417348e18b2e 0x23960d481f691c7)) (q (w 0x1842473c3f707cd 0xabc35a48e9873e 0x23b60e182ea91d7 0x1ada477c05b0285) (w 0x126c44148f18612 0xaa43a944998932 0x81c104859691e7 0x3c407a859a91eb))) (q (q (w 0x110421e833e91ef 0x138247dc44d11f3 0xa9c19048fd870e 0x8240a448ff85de) (w 0x98c1754901840e 0x44332490385ce 0x1922482c6ab0026 0x23c6220843f11e2)) (q (w 0x1492482c00d1209 0xb9a483c3d7079a 0x98c2c349098386 0x1eee1ea87ba9217) (w 0xb92482c6ab1209 0x78c2c4490d848e 0x1d042e4490f83c2 0x151429345c98cca))))) (q (q (q (q (w 0x28c1714911847e 0x23a4358491385ce 0x2456074812891d3 0x15a248bc4310831) (w 0x14b42b7487f90fe 0x2466133824a8adf 0x246e19f83d50831 0xc6a48ec29f0641)) (q (w 0x24860f0891f84c6 0xf9a491c28b05d5 0x27c0a248d191a2 0x14941338248924b) (w 0x135c2bc49278a56 0xf941ae834c9253 0xed4295492b87d2 0x1494133852a925b))) (q (q (w 0x73c3c3492f876a 0x24bc124852a9263 0x70445a4933876a 0x246e3f9891a926b) (w 0xcfa279c38f09e5 0x57c3c34937868e 0x123c285493982ce 0x1df437f493b8ae2)) (q (w 0x24fe115827c927b 0x1e1a42ac20d10a9 0xf9a4a0c32d08ca 0xafa4a1c36306be) (w 0x25162b681a304d2 0x15ea137c58104dd 0xfac45245819116 0xf941a3891a9117)))) (q (q (q (w 0x22b417248a587d2 0x88417c82d2915b 0xbe627685888443 0x1462276c45b0dc5) (w 0x1504405491b88b6 0x133416d8248928f 0x160c2c2838b04c6 0x149405383ff09ca)) (q (w 0xafa4a4c5410a4e 0x55c0a8893d07ee 0x161249ec5571292 0x11bc33e84e70626) (w 0x68c2b4874704c2 0x1494053893d0ada 0x184a49ec5410a4e 0x10ac20d4949873e))) (q (q (w 0x253603e812a9297 0x252a4a7c16503f1 0xed4292494b86e6 0x1b14073865892a3) (w 0xb9c02e837892a7 0x115408b844892ab 0x7941738957889a 0x112441449598e8e)) (q (w 0x24f44ac81e90622 0x1f441da83350666 0x1d1c0df84f509f6 0x68c2b682610cfa) (w 0x11bc2938525014e 0x13324acc3f50ad2 0x6fc0f181e112aa 0x133402a837892ab))))))) (q (q (q (q (q (q (w 0xed44aa895903ce 0x13d427d87d10666 0x98433e8747037e 0x149405381a30ada) (w 0xfd42b4846f0a4e 0x79e17a82d280ab 0x1d1e0da859b0b7d 0x1bec008800d0bcd)) (q (w 0x44006866892ab 0x13fc0c146698d7e 0x4c33441838406 0x16141ec84608cd3) (w 0x1f9c2a949598b12 0x9a417145538a4e 0x257618988ca92b7 0x13c23d5c7ab08c1))) (q (q (w 0x16140e3838f09f2 0x160a3a5c74b0b0e 0x9844ad46778cee 0x6740cb820292b7) (w 0x153e3d5854e92bf 0x14923d5c45f0a4d 0x24aa2b3c3e50ace 0x17ac0ac496189fe)) (q (w 0x1f0422a41598b3e 0x25961dc892a92c7 0xdea4b3c95f0305 0xa524b4c41f0fe6) (w 0x13dc132496b82f2 0x15042c2496d89ea 0x25c622d86ac92df 0x21ca4b9c38f09e1)))) (q (q (q (w 0xe7c32c48738a5a 0xcd422449758c16 0x29429449778666 0x25cc2c34979921a) (w 0x25ee13689738b0a 0x25f61f2803101a1 0x15ac2b683630335 0xcd40cd857092ff)) (q (w 0x26064bf855107ae 0x63412c8385109d 0x142c2bc857703aa 0x260e248850a909f) (w 0x2444514985841a 0x12ac28648a384a2 0x42602e8108930f 0x12d628684f70969))) (q (q (w 0x103a4c4c1b10979 0x40c20c498b86da 0x2274005834c931b 0x171c2cb498f877a) (w 0x264e252833e9323 0x103a4cac45b08f9 0xe84295499781da 0x266e1b687149333)) (q (w 0x26761f0835f1049 0xa4c147809f0499 0x26861fd8454933f 0x268e1f0835f0ae1) (w 0xb9417381c11249 0x269e22089a0934b 0x9ba3ddc3f30f75 0x11bc0cd426f87b2))))) (q (q (q (q (w 0x19f6009867c8337 0x2c24b5c0cf12d5 0xcdc44840b187e2 0x250609f89409123) (w 0x210a4d1c3f91345 0xcf42e148438ece 0x17fe23585fe8b87 0x25fa3a3c13b0e8d)) (q (w 0x11a4441497f8efa 0x126623384989107 0x24e246fc46911bd 0x119c34249398272) (w 0x2c622280b08d0b 0x24d24bcc24712f1 0x77c2784935801e 0x19a635f86689353))) (q (q (w 0x26ae3f385550a4d 0x219a447c02b111d 0x116c23c49ad82f2 0x9340058180935f) (w 0x26ce1a683e69363 0x1c824dac39f0c45 0x5aa4dbc70d0922 0x229c24f49b98b6a)) (q (w 0x2ce1ed80b2893f 0xf6e2b582670521 0x229e38484910e39 0x26ee38284910e25) (w 0x3400880130029 0xdb426049bd8dfe 0xd961b28042937f 0xb924e0c28505c5)))) (q (q (q (w 0x32c14849c3813a 0x271e1218552938b 0x9924e4c4eb0b11 0x90c41889ab02ee) (w 0x13ac2a787ca9397 0x1f2e22087c08a9f 0x1bfc37d852f0e05 0x1d442978954939b)) (q (w 0x340088013002a 0x27041014751939a 0x1c5c1cf86209383 0x440098146939b) (w 0x19f24e7c46d001a 0x4c0a049d1846e 0x27561e8855093a7 0x1c5a4ebc39f0c49))) (q (q (w 0x23324ecc71b0a5e 0x16ac2e849db839e 0x27761ff844c8ba3 0x42a4efc52f0d69) (w 0x278648982e700ba 0x157a4f1c52112f9 0x13f435749e58922 0x14aa4f4c4d113cf)) (q (w 0xed401849eb814a 0x27be081841a93db 0x2742417c377105d 0x27c617582e70622) (w 0xbaa231c4630999 0xbc14849f3813a 0xa424fac2431062 0xbe017817513a2)))))) (q (q (q (q (q (w 0x1efa4bdc15312f5 0x1efe1f283e906ba 0x11824fbc39b0bb5 0xce64b989590672) (w 0x256220ac41513c1 0x26e2230c33903c6 0xda420f49e18b4e 0x27ee066829093f3)) (q (w 0xa44149817713a1 0x1034439857a93fb 0x27fe46b857a90e7 0x15c2500c52d0af5) (w 0x9fa501c56b11ba 0xadc4e74a058456 0xf440184a07856a 0xb922a8c8dd0aa2))) (q (q (w 0x1edc40548dd861e 0x16c02f87b88f6f 0x282e0dd89129413 0x2836009800d0285) (w 0xa541488269032e 0x2846073864e941f 0x1b82509c1290e7e 0x3dc5084a1588b6)) (q (w 0x285e1b688009423 0x18e250cc0e90c95 0x179250dc165017a 0x1bbc0088013001a) (w 0x255600989548bcb 0x287635a81650e15 0xed43f987bf0831 0xd7c1b18722943f)))) (q (q (q (w 0x1c8c240899c9443 0x288419f86a10c0e 0xed420c87f30f72 0x2886221844c8d43) (w 0x24c2511c07d0731 0x28960fc81f50092 0x1d0c23c852d0fb5 0x83419147db8abe)) (q (w 0x28a605b894c944f 0x4aa515c0710b35 0x11bc2b44a2d80d6 0x90c2944a2f88e6) (w 0x28ce04f83e49463 0x28d622f84cb038d 0x1eca3e2c1530f89 0x1a3430047b38606))) (q (q (w 0x56251bc25b0a7a 0x5b20acc52f0a76 0x15d42854a398042 0x3cc2c745758abe) (w 0x13762d484dc9477 0x12f22d4c0b70255 0x21b44d04a3d89a2 0xb5413b8126947f)) (q (w 0x290e17a82d49483 0x290a522c0c10b1d 0xb3413f4a4381ce 0x4bc2294a47824e) (w 0x14fa525c4431493 0x16bc2cb43c5878a 0x2ae1e580aa949b 0x1dda1e5c12f08ad))))) (q (q (q (q (w 0x15042c347778a5a 0x2946060812a949f 0x2302529c07d03ed 0xd542504a55841a) (w 0xa0a52bc47908fa 0x250252cc1fb024a 0x28ea4a0c16302ba 0x296e2cb8a3b81de)) (q (w 0x296417e816302ba 0x58e16c82d30442 0xb4a522c0bf1489 0xffc22a4a5d8362) (w 0x2986229844114bf 0xf1628c83c50a39 0x167c2d6860108ba 0x14cc28c45ad8b2e))) (q (q (w 0x17a62f4814908ba 0x7d2515c0771455 0x29c12441ab8356 0x154e2a982908493) (w 0xb5c16980950465 0x298e22d8a3c8467 0x25fe4bf82671301 0x23f616588fd0979)) (q (w 0x15b24c0c2ed0645 0x23142a684b306c6 0x1534131897286c7 0x8ec2a4426382a6) (w 0x151e2a384e08477 0x167c1c185f909c1 0x25ca2a4c9890982 0x17cc52b454d8a9a)))) (q (q (q (w 0x11da532c59f118b 0x3dc4034a678686 0x29ae515890094d3 0x19c624886711305) (w 0x1132536c171133d 0x2dc14947498e92 0x29c6221858894df 0x114a1cac395097d)) (q (w 0xa843244a738266 0x1816302823494eb 0x22f253bc20b0f41 0x77418d48bd8382) (w 0x3e253cc2e505d6 0x1ac207cc5950b4a 0x18122cac905095a 0xac22d2c13d012a))) (q (q (w 0x8441924605929a 0x17441854a7b853a 0x174614c85968617 0x29f6039807901f1) (w 0x29fe290852300a9 0x18b2540c07d0561 0x21c2475c79511d6 0x445064a83852e)) (q (w 0x4c008810a941b 0x1ae035861e950b 0x7da4aac6fb12a9 0x2722543c20b00de) (w 0xa8430849c98626 0x13244504a898c46 0x504147405f80be 0x1964184871a8993))))))))) (q (q (q (q (q (q (q (q (w 0x196407486e49143 0xb9c489810a9517 0x2a3e1808320951b 0xcac36688210da5) (w 0x2a4e52383209523 0x4a254ac21f05a9 0xa5c1494a9781ce 0xb3c0fb4a9982b6)) (q (w 0x7e454c8324859f 0x2a6e1b6861c9533 0x2a76004800b0215 0x2a7e19087391141) (w 0x2a8632e83090e41 0x1322551c0f70d45 0x1e5c38944c9828a 0xaf4256874c8f2f))) (q (q (w 0x142618985088e9b 0x7ea061c5a30185 0x25ba2d1c13b0272 0x372552c4e7062e) (w 0xd642ff40af815e 0x2a9e10687a08bff 0x2aa647a85af02dd 0x1032160c19d0581)) (q (w 0x166a241c40f0906 0xf40434aab8092 0x21e53a865c807b 0x241648282a11379) (w 0x4400680130bdd 0x1bd436a8732937b 0x19404247338cf6 0x9e0cc8026810b)))) (q (q (q (w 0x6661b484210839 0x253a20ec165135d 0x1f448a4a7580fa 0x1b144f286c8955b) (w 0x6c43874aaf8d82 0x26c4e24ab18d8a 0x39c305409b8196 0x1ec432b4ab38c26)) (q (w 0x44006866e956b 0x1bdc4de40138026 0x4e36f80128cdf 0x1da24decaad0cbd) (w 0xcc4954ab78cfa 0x210a55cc29307d2 0x3dc3754abb920e 0x1fe438b4abd8d96))) (q (q (w 0x6c438a4abf8e36 0x38c4034ac18d96 0x2afe55f87189587 0x46008800d13a5) (w 0x274e32580e90d75 0x267a562c0330301 0x246a4cfc82b1362 0x26c638b870f13b2)) (q (w 0x2b1e402872b0c9d 0x1cba564c7b10dc9 0x6941b24acb8a5e 0xd9623786a0834b) (w 0xf6a350c26912f5 0x27c4e143db856a 0x1ede11b87b692f7 0x153a24fc467093d))))) (q (q (q (q (w 0x4ec466454f82a6 0x270e09d89da919b 0x283a0acc13f02b1 0x11a426e49db83ba) (w 0x283e0968a3e89bb 0x8a22a3c4690a8d 0x10541734229827a 0x272e0a789ca882b)) (q (w 0x5624bfc77d12fd 0x26c4383415988d6 0xb446849b18e32 0xde4231402d911e) (w 0x223e076865e86f3 0x23462b187f9136d 0x26824dbc8050cbd 0x260a4d0ca730856))) (q (q (w 0x7ac2804a3f89a2 0x195407686e0959b 0x2b4627f82b0959f 0x20f2569c2410289) (w 0x2344453483d800e 0x13e415848a78ac6 0x229e4538abe91a3 0x80a56ac39f0c39)) (q (w 0x116c38a407f80fe 0x2b66036862495af 0x209256dc4fd0561 0x2b761da87bd0f82) (w 0x213a536c14f14d9 0x38c428484f9106 0x2b7e1da84169107 0xcfa570c0f710a1)))) (q (q (q (w 0x45441548a99152 0x20ae12089fa822b 0x26ac41881ff1005 0x90c22f87ab138e) (w 0x9943db89aa8f57 0x1f723dbc243101e 0x1f523e9c2430fa6 0x1322571c241019a)) (q (w 0x219a572c147138e 0xbaa433c295014e 0x9040a14ae7924a 0xb12574c2e705ca) (w 0x3344674aeb855e 0x2bb621c8418919f 0x16a2577c31515d1 0x6c5554af180ca))) (q (q (w 0x10e432e4aab8292 0xcd41e689b295e7 0x288a1e6c92b077a 0x21844954af586da) (w 0x238e4718ae890c3 0x242a271c0a709c5 0xd8406f426784ce 0x1edc572490b86ba)) (q (w 0x27ae05189ea8f6f 0x2662572c45b137d 0x33450f4999843e 0x2bde209882895d3) (w 0xf9a4e3c9c713e9 0x2c01640338066 0xccc272884a805b 0x2be60e082ea9097)))))) (q (q (q (q (q (w 0x91612283b90a55 0x28ba456c2411159 0xdd420b4afb87ea 0x2bfe144857095fb) (w 0xdd61ba81070835 0x1fea580c20d03f1 0xe7c30a4afd95fa 0x2c1606c897c9607)) (q (w 0x4bc06c85b112ed 0x2c260b28742960f 0x183c3e083b50f79 0x1ec2585c3ef0eb6) (w 0x24dc3914b0d8612 0x68c3e78526926f 0xafc3be47cf8ada 0x1b2a15fc15702a2))) (q (q (w 0x1b0c3628b0f961a 0xebc41c4b118c96 0x15242fc3f510be 0x262c37540558a42) (w 0x223c3754b138e2a 0x2b2656486e2911f 0x18da58acb13081a 0x103258bc6ab017a)) (q (w 0x4c44eb4b1981ee 0x20324ebc71b08aa 0x4c43178613017a 0x2dc3954b1b825e) (w 0x25260988948963b 0x2c7e3578a750e09 0x222605b88891629 0x2b224cbc36d132d)))) (q (q (q (w 0xe844234b1585ea 0x2a544394b21904a 0x1e06508878090e7 0x285c32b82ff10e5) (w 0x193a17fc42101ee 0xac417f86e30f02 0x285c38a42ff89f2 0x13d417f86eb0842)) (q (w 0x18540d88a8685ff 0xac40988a690dc6 0xbfc27a84f908aa 0x1e06410861c85ff) (w 0x21ca50bc8951049 0x4a439c0f705ea 0x22a210dc21d0436 0x1084439421d8ece))) (q (q (w 0x55c23689aa9647 0xa8c0b08280964b 0x10841ce885a964f 0xbd433686dd0d9a) (w 0x2c8c17f86e90dca 0x28bc4c985689653 0x5fa4c9c43d0882 0x180a0bfc57109fe)) (q (w 0xf944d1852b013e 0xae615c89c48c07 0x14923e8ca2f0fa1 0x1922240c5690902) (w 0x12041f04b2b817a 0x2c52596c3cf07b2 0x2c8c17f842109f6 0x25dc50087d0962b))))) (q (q (q (q (w 0x2c5417a82ff0842 0x4c45814b159652 0xbfc3728b1508aa 0x223c5894b159646) (w 0x223e58a842109f6 0x2c8e41084fb0e29 0x10f4220821d0742 0x2c543758421111e)) (q (w 0x25dc590865e911f 0x2c5444786eb0842 0x2c860988454911f 0x2c5417f89d7111d) (w 0x18cc15788c285ff 0xfdc21088730dd2 0xac2439c2ff07ea 0xf425a488f944e))) (q (q (w 0x275e1b687fe807b 0x1c84321876f0661 0xbfc1fa83f70f96 0x210a17fc8730e06) (w 0x1c54439c265112a 0x20844238656962b 0x2ca605b8ac6908f 0x211e42383a107ca)) (q (w 0x1ba431988190c9d 0x28444284819908e 0x206440d88470c2a 0x206617f84430842) (w 0x14aa423c3490e79 0x2cbe1f28927013e 0x2cc605680c501b5 0x10341d08b1d07c9)))) (q (q (q (w 0x1b9258ec42101ee 0xbcc27a84fd111e 0x2c7417f84430c9e 0x33c41f48199032) (w 0x223e106831e907f 0x2c1c29382870f9d 0x12944a182650806 0x15a451785b10eaa)) (q (w 0x2ca44a14b1d8a82 0x15042b48a2f0eaa 0x206617f88190886 0x2ca6597821d04c9) (w 0x1d64597c3f30ea9 0xbfc40c82c90eb3 0x1d9c44a86f29033 0xbfc22188188ecf))) (q (q (w 0x2066475832485ff 0x1c4c30e8a770d5d 0x189a44ac2b11042 0x3a4595c94d1656) (w 0x285a599c2b1081a 0x2cd621086c309ee 0x2cde4058243102d 0x9941d084f91666)) (q (w 0x2cd421084f7104a 0x1c12599c2ff12ee 0x23c413e81651042 0xb9410f842111d6) (w 0xbb4210840d01c6 0x1b0c3e1864a966b 0x13e459b88949673 0x13dc41282650742))))))) (q (q (q (q (q (q (w 0x115459981331672 0x22564bb82ff0842 0x225644a896d0c0d 0x108436184f710e5) (w 0x2cce475832090e7 0xe840758b37166a 0x13dc132884309f2 0xf541fb844910e6)) (q (w 0xf564bb82ff112a 0x22844788aa71541 0x1e1431e48739666 0x26f451387190cb2) (w 0x71c3e2882a8f0b 0xb9454e805b0286 0x90c3c282ed0e6e 0x13fc075844910e6))) (q (q (w 0x25dc21082ff1622 0x208432b41c787aa 0x225620680e90f0b 0x22523d5c7ab166d) (w 0x9944218aa18742 0x1c520e3c421038e 0x2092599c3090f86 0x22240934aa19542)) (q (w 0x3a455a865e9113 0x1ffa444c8891516 0xdb444d821302b2 0x197432b83070f42) (w 0x23c44508b330cbe 0x154a0acc4211112 0x32c14a83e70916 0xfdc23a81590486)))) (q (q (q (w 0xfdc22489771542 0xf5417f8b11038e 0x121c41241598842 0xf3c30383ef07c2) (w 0x22320acc97702b2 0x25dc22588250742 0xbfc32586cb09f6 0xf5615087fc838f)) (q (w 0x81430980850251 0xc24074832310a2 0xfdc22a40858c96 0x11241c880848917) (w 0xf72042c2ff0d96 0x71c04243dd879e 0x25dc0ac84fb07ba 0x1f7401987d2810b))) (q (q (w 0x133429182ea8067 0x1f43d781f70352 0x103407188730266 0xe3c1c583a10842) (w 0xe2e071840c838f 0x71c59b84cb0fbe 0x112427e80eb0842 0x112c41283a112ee)) (q (w 0x13ec1ee808509ea 0x71e22a897702b2 0x1f7c1ef8a9d0fa9 0x2cdc40b84cb0a52) (w 0x71c1fb88730486 0x21427e80eb09ea 0x56427d83dd0892 0xf54353408592ee))))) (q (q (q (q (w 0x13dc13283dd0f56 0xbfc35d86eb12ee 0x2b24042864f0dd2 0x1bac32783090842) (w 0x289c0754159810a 0x56427a86e509fa 0x214375864f0612 0x22343c2408592ee)) (q (w 0x71e074869282b3 0xf56320865d0d6a 0x1aec225c8210d85 0x56450b87148aa7) (w 0x56641c83a107ea 0x1ff4099829f0c65 0xc24191820b0c2a 0x564375864f0d4e))) (q (q (w 0x13e407583f508aa 0x1fc40d2850c82b3 0x42c02b838b0436 0x29e401980cf026a) (w 0xe3c0ac82430572 0x154c27c89110892 0x99441c83a10772 0xfd442f845509ee)) (q (w 0x25dc042842105fe 0x1ebc3b8897482b3 0xa7c35841a5937a 0xc2451387fd0c7a) (w 0x1f405e812a8437 0x26f410d8b2a8573 0x1fc40f087368437 0x42c542805700b6)))) (q (q (q (w 0x1e2c43e8a790086 0x86c25384a30486 0x3ac58881a50266 0x25dc17f842109fe) (w 0x2cb42248159145e 0x1b92021c08507ea 0x1bac32786e3161a 0x10e0ac84210086)) (q (w 0x80c2598aff0305 0xb8c18d81e1029a 0xd3402b805b07ce 0x2c4453c8a9d0216) (w 0x14842a2850107ea 0x20e41dc83f50fa2 0x25dc17f84210086 0x1c3a021c159010a))) (q (q (w 0x10c22a40eb90ca 0x1e6a021c08507ea 0x13d4021415980fa 0x7140858a78834b) (w 0x192c44686ca8437 0x133417f821b0d76 0x1f442a285210a3e 0x1f24224838f034a)) (q (w 0x20e41ee83a10772 0xfd4517804309f6 0x19f2021c977010a 0x25f2042c23f0376) (w 0x22f446a41a59466 0xc6e06488b08437 0x216173808505c9 0x1f72253c89707c9)))))) (q (q (q (q (q (w 0x50a0bec17d019e 0x1cdc34c805b01f6 0x23ac1628780899b 0x115409781310562) (w 0x10c3d587670f96 0x210c1d084f90896 0xbfc27b82650c0e 0x2dc51645458842)) (q (w 0x29840988613094e 0xdb435f842107ea 0x10c17f86c30562 0xb922a9c4f90a8a) (w 0x4bc34c890d13c6 0x11544ab8569023e 0xfd451788f90956 0x15142a987718882))) (q (q (w 0x13dc13286070086 0x125c0ec89908a8b 0x157c2bb857b046a 0x149c4d5852d049e) (w 0x1d0c140821f0122 0x2cdc35382a102ca 0x108437484f90d22 0x19b436e86070a1e)) (q (w 0x1dc437086bb0dd6 0x99430385450d76 0x151602182ff09ee 0x10f422087cb0439) (w 0x1b0c41083a10aa7 0x216a3b8c4210d7e 0x1c4c387840d0e5a 0x208436986790de2)))) (q (q (q (w 0x148c47c834f1646 0x1cb61d0842108da 0x154a3c0c8210de5 0x23922a9c46d0e5a) (w 0x4c417387af00fa 0xac422a811f022e 0x10843c087cb09fe 0x10f42a988430742)) (q (w 0x1cb607d81468aa7 0x10c2a285530ee1 0xd1c0bf455385fe 0x28bc28f88f9094a) (w 0x11041fa8993043a 0x50c171417f887a 0x22f410d874101f6 0x1cb607f872c8437))) (q (q (w 0x90c5038177051d 0x1ac415c863c8ee3 0x10c0bf85528f03 0x1e1655386a68aa7) (w 0x13343c247ab907e 0xfc1b347858dd2 0x4c1cf84a90c2a 0x1eac3c2830d0622)) (q (w 0x23e41a384ff0d22 0x1ba437286df0f96 0xbfc2a9817f0d76 0x112a009c5450086) (w 0xc0c261403f8842 0x216c2ba88f7060e 0x1244150834f081a 0x1c14357870f11f2))))) (q (q (q (q (w 0x2a4433c86f10e26 0x271c4108767162a 0xfc210821b002e 0x99430388430742) (w 0xbfc02185450026 0x1c4c46f870e8897 0x6142be857b0cf2 0x23e433e8821069e)) (q (w 0x26ac3b38b151522 0x1084176830d0622 0x99430388430742 0x2c7c106870e8953) (w 0x112c59b82b11042 0xe8401f84a90842 0x4c13286071086 0xfe02182ff0a8a))) (q (q (w 0x2b242ed8b270f65 0xf9c29c839b016e 0x271c1a485770d4e 0x19b436e86cd0436) (w 0x1b9437186eb09a2 0x2b221cdc34f0dd2 0x1a9a225c42105da 0x2cdc03e820d129e)) (q (w 0x23e4225839b0d22 0x99430384210f96 0x1b8437286eb0dbe 0x10c17f803f0d76) (w 0x180a01fc0130a8a 0x10841fa88f9112e 0x99435f86c306da 0x14841c582e48737)))) (q (q (q (w 0xc439e83a10f9e 0x28bc132821b0692 0x86c08f8a608437 0x28bc47c84410842) (w 0xbfc1cd850107ea 0x10c2a28013007e 0xe2e0e081428437 0x133428081190fbe)) (q (w 0x86c132883f048a 0xe6c1fa8a2f11f2 0x151400982ff007e 0x255c042421b8086) (w 0x14b456487ed05da 0x11041fa88f91136 0x1b9437186070842 0x99436f86eb0a8a))) (q (q (w 0xbfc10d86bb0026 0x4c2808043007e 0xfe27e80138a8a 0x4c43178aeb0c25) (w 0x1f2c3648455025e 0xbfc15886bf0086 0x13d40094085807e 0x1ebc507863c8437)) (q (w 0x1f4140894f017a 0x1c1c35882a102ca 0x206450788e88737 0xe6e1cd820d154e) (w 0x1c6450e807d1601 0xa843ed439b8736 0x13ec1cd82b08897 0x10c009803f0436)))))))) (q (q (q (q (q (q (q (w 0x12440b2844a8737 0x1aac34a86ff0953 0x13ec1cd86f70dde 0x86e10d803f0026) (w 0x1e2c41f872d0f6d 0x2c9459b87cb11f2 0x10f410d824309f6 0xfc04280130086)) (q (w 0x9fc50d827c807f 0xf3c1ec8a30810b 0xe6e54185708437 0x13d4362820d14e9) (w 0x1b0435184fd0562 0x10c0bf801305fe 0x132c02a897c82ff 0x4bc173890d05ca))) (q (q (w 0x29841fa811f022e 0xfc0bf83f5145e 0x298202ac0430026 0x4c27a86c51292) (w 0xfc1fa8043145e 0x203c0a1417f85fe 0x5fc26681190fbe 0x23e402a878b107e)) (q (w 0x4c02183f5145e 0x5943584013807e 0x564358403f8e0e 0x210435d40438e0e) (w 0x10ec59483a10d86 0x15635f8b2f087e 0x13d436284910895 0xac427d86c102ca)))) (q (q (q (w 0x46635186c909fa 0x100c58381c70c5d 0x4642a085691286 0x2cbc3aa86a30d76) (w 0x154221864b0d7e 0x1b7a02ac2ff0026 0xb1430d41198ece 0x22544cc808482ff)) (q (w 0x8140fc408584ca 0x87c293857f0a1a 0x5942258743091e 0x21440d807d02fe) (w 0x99427c82b10842 0x29dc30a40858542 0x253405e86331036 0x21627c82b1010a))) (q (q (w 0x5fe32e87c30e25 0x46459780850dd2 0x216009842109ee 0x1a9c32487c30d5d) (w 0x2162108085038f 0x2dc1e7c4ff0c09 0x1d54597834707ce 0xf6600984210232)) (q (w 0x1efc29580b71171 0x10f621088210742 0x1a4c31d881b15a9 0x10f432b870f01d2) (w 0x4640bf82650542 0x2a3c2d2417f8842 0x394095827f00f2 0xa8431980bd0d26))))) (q (q (q (q (w 0x206c581443d8dd2 0x5fc32786e5087a 0x2a4421f82ff0a1e 0xf6408c8b2f010a) (w 0x10840e380130842 0xac45568658810b 0x2a9c556865c8233 0x1b9208cc2b10232)) (q (w 0x46437486e10952 0x13ec27a84fd0562 0x2ab43244119810a 0xac408c817f8d4e) (w 0x4c221808509fa 0x4661fa8b1c810b 0x2120e3c9cf156d 0xba21ecc0130232))) (q (q (w 0x25bc06884c7153a 0x29fc2018b07128a 0x15a44ce89430772 0x150402a83f50eaa) (w 0xf6449e846d09f6 0x4c2218013010a 0x1aec2108b3880ab 0x216009844305fe)) (q (w 0x1a6439b883f11dd 0x11cc2fd8755165e 0xd9a068c2451016 0x25cc18789cf0342) (w 0x147c41880cb0f8a 0x874244847f07ce 0x25b43aa8b2f068e 0x10fc068846d04ca)))) (q (q (q (w 0x21402a821b0026 0x1a6402d8736810b 0x192c55686ba80b7 0xbfc04284fd0562) (w 0x181210dc0130886 0x11b45978033016e 0x4c06884fb09fa 0xce02a821b010a)) (q (w 0x250a042c0130232 0x1d643aa85691452 0xac417f86bf0a82 0x4c019808509fa) (w 0x1fb4251866881a3 0x111c552889307fe 0x21406886bf0a82 0x4c019805505fe))) (q (q (w 0xc4c3b889ce810b 0x5f40a3805b061e 0x150451883b9128e 0x16c41ef829081a3) (w 0x3441328509140e 0x15044a382431462 0x4c02a8033010a 0x20941ee898e8027)) (q (w 0x1f2c46440338026 0x3340a1405591f2 0x1042042c29512d6 0x1f3401940d181c6) (w 0x15a425587548067 0x4662a083f5145e 0x86e093872b1431 0x152015c02b0059)))))) (q (q (q (q (q (w 0x10b4414402d885e 0x8765138ad080ab 0x122a122c3f508a9 0x8e44fd42ff8266) (w 0x41c49182028473 0xc2432d43678382 0x250c25943d98e3e 0x10f610a86208807)) (q (w 0x1752223c10313e1 0x24c2225c3c3012e 0x23c02680210312 0x4ac09481f903ee) (w 0xadc4aa447f84b2 0x128e00588608917 0xc8a24fc193093d 0x49a23fc32508fe))) (q (q (w 0x22e05c80d50116 0x1882254c9a708a5 0x6c416c44b39036 0x105620a84628987) (w 0x25a2263c24113e5 0x502265c1050142 0xa4c14881790482 0x24840a681828283)) (q (w 0x116c389414d923e 0xaf415d8a0c8307 0x13362fa84e0857b 0x1142284c43f1069) (w 0x15a228fc4430262 0x4c2264545933a 0x152e2a5898e8aa7 0x15d6563821b0d75)))) (q (q (q (w 0xbe22bfc0670251 0x108420642f98626 0x19a610f88628c07 0x206a348c0a70495) (w 0x29cc3aa8695880a 0x1cf60b2827c8e5b 0xa0412980910b31 0x84c107832104fa)) (q (w 0x54c2a64599864a 0x14b426786708a9b 0x1d6641187a48ce3 0x295a254c12f0951) (w 0x1bc23f476784ea 0x12fe1b684be80df 0x12400d81af0f0d 0x1dc6093812905ae))) (q (q (w 0x92a3c2c39d13ed 0xb5a3c5c3b7076a 0x1e1a3d5c0ed05e6 0x63c00c81d504ba) (w 0x35c192808b01aa 0xbd42be40198256 0x35629785768117 0x106206bc3f31615)) (q (w 0xca084c4170212 0x25820c7c82907ea 0x1c3c22d851d0742 0x1cdc10f871709fa) (w 0x5e40bd870705c6 0x17bc136882a84bb 0x6ec50681c112e6 0x5c437b825d0386))))) (q (q (q (q (w 0xc4c337425d82f2 0x5c412e8417861e 0x19bc134829084bb 0x15de0b886f713a2) (w 0x1c6c16e88850521 0x15dc188865904ba 0x87c4bf89b08afb 0xbb419082970522)) (q (w 0x7742be87df09fa 0x15de12e817b0aee 0x15f62bb817911c5 0x265420683410cc1) (w 0x13f432c870f084a 0x17bc08380ff0dca 0x1c6c383815b0146 0x1c5c0bc857d01c6))) (q (q (w 0x9742bb873702f6 0x3ec07f85ee82f7 0xb8c0dd817a881b 0x21620bdc5770376) (w 0xad44bc871913b2 0x50432c871b04da 0x17bc08286e5084a 0x5ec4e8866f0eca)) (q (w 0x97438d81710dee 0x15f420686590aee 0x976149817b82f2 0x41c1e6440d90f2) (w 0x243ee84ff11c6 0x1036206817b001e 0x151a230c4611361 0x1e4c19c45778706)))) (q (q (q (w 0x26c412e8297046e 0x5ec3ee84fd09fe 0x21a4101457d843e 0xc4c173846101c6) (w 0x13f44d8857d0376 0x87c0bd87dd09fe 0x220c30f4461846e 0x80c176808105ce)) (q (w 0xa5c19282050642 0x118415b866f0376 0x9042f7823704ba 0xce212ec17b081a) (w 0x97414a440d8d42 0x64190417b82f6 0x21212ec0470033 0x4ac03282030382))) (q (q (w 0x5ec1438289016e 0x256a0cec66f033a 0x2144ad44618382 0xa1c144819d08c2) (w 0x21e4171419d82f6 0x5ec143819d0376 0x2dc44382ea833b 0x1941b3428982f6)) (q (w 0xc8c0958969040a 0xe8418a81271516 0x5ec05b851d1362 0x1c3c383845b05da) (w 0x87c27f871709fa 0x1186144824305ba 0x11842bec88705cd 0x4aa230c17b016e))))))) (q (q (q (q (q (q (w 0x33c492466180ca 0x5ec0ce81c1051e 0x20ac2f746a188c2 0x6740e086a102f2) (w 0x33c2f7446188c2 0x1d960bd86a1819a 0x1c1c27e891b0e1d 0x14b4147821f0e2e)) (q (w 0x80a3c3c19d1062 0x15ac0cf86618cc2 0x5ec05b84ff0f0e 0x67423087650382) (w 0x27440f0866088c3 0x5ec05b86f708c2 0x67414787650382 0x6740e0857c833b))) (q (q (w 0x6763b2817b016e 0xa2c3b281c10511 0x1b220bdc19d02f6 0x3dc362419d8542) (w 0x17ec20c42898dca 0xb6611582d888c3 0x1b4a2fdc20d03e9 0x1986194832d0976)) (q (w 0x15e429ec3c90a79 0x4a23b2c2f50116 0xa6414e82f114b6 0x4ac19283230182) (w 0xb5417785968f0f 0x17423dbc125148a 0x1edc093827f1476 0x1cc03c82298452)))) (q (q (q (w 0xc943c382f1053a 0x101430745d18646 0x3ac37244018802 0xbe621f82f881d7) (w 0x1812202c0cf15a5 0x13a4286443f89fa 0x1e1e48d86568c0b 0x15ac1ff826f06e9)) (q (w 0x78433e819f0ae2 0x41c4718af106ce 0x101400482370486 0xef20cfc2870efa) (w 0x13fc4ce426f87a2 0xfd42b6857104de 0x9041438243033e 0x71420a419f8562))) (q (q (w 0x6f60de81e886cf 0x67a0f4c20d0e35 0x38c43b419f9452 0x2dc54a829086eb) (w 0x1c6c075865887a3 0x10561ac849e81d7 0x127e0cb87831419 0x49a2b5c3ff0ae1)) (q (w 0x10b408543d187a2 0x67e0cf82928f07 0x1ede26381dd12f5 0x77424f89cf0ec5) (w 0x9a40cb82430fbe 0x1cdc4bd8142832f 0x1edc51a87f68287 0x28600784c70142))))) (q (q (q (q (w 0xa4414a81970d31 0x12243e941978486 0xa540cb89eb08be 0x286121800b0142) (w 0x257201dc03b0105 0x10b43e341dd82a6 0x26a40ee84f0852b 0x67e0cf828e8913)) (q (w 0x127e106850d0e1d 0x5d4263c2b7033d 0x1d8e1068ab089e3 0x2b8a292c5410a49) (w 0x10d441a47b78016 0x50e02d8142886b 0x265a3e3c33b1095 0xccc4234425884a))) (q (q (w 0x132e00784ca8f93 0x21fa3e5c00f1159 0xcd41ee47cf945e 0x1c9609d872487bb) (w 0x13ba200c4070801 0xcac22544898912 0xd9e45f83668897 0x152a24fc205093d)) (q (w 0xcdc3e444ef8aca 0xd8e15a83628a97 0x128a06bc3f501ad 0x150427744a3819a) (w 0x1f262ab88a689df 0x27b23e8c3f713d9 0x41c57c47db87fa 0x11c00e85a48fdb)))) (q (q (q (w 0x203e2338478803b 0xac217ec2fd1251 0x150c240481782e2 0x150e55e8b128903) (w 0x206631782af0d91 0x206e50989d30251 0x208e1dc82470a55 0x1a8a412c99b0dd5)) (q (w 0xa8438c419d833a 0x1cf431648318d62 0x794419462d8c72 0xa84461473d949e) (w 0x2a2420c6e9106b 0xc2436540a9818a 0x1f023b7c76f0c96 0x211e3ad844d109a))) (q (q (w 0xf92080c3770201 0x51c295484b87fa 0xf9420c8925013a 0x2b7c1da803106ee) (w 0x1340e68724909b 0x1f4a42cc2d505a6 0x21b44b147d393ea 0x1d541af889c90b7)) (q (w 0x78c4b7843b02aa 0xe6c487842d03c2 0x38413580da8737 0x110c329875481b7) (w 0x217e50889d284d7 0x1d52430c4430ae9 0x15040d144a5894a 0x21ce25f86ae8347)))))) (q (q (q (q (q (w 0xc8a1e8c29707a1 0x2b8430f48798f5e 0x21fe55186a690fb 0x1bd436a87af08fd) (w 0x83452948838cf6 0x22265458126910b 0x22361908a271061 0x196432e872f0ca9)) (q (w 0xbe40aa89dc9127 0x1d2633b81530e92 0xde244ac15507fd 0xbe427381bf06ce) (w 0x6fe3a4842d0626 0x14c1ff839b0379 0x42c18982f902aa 0x140450581bb05ce))) (q (q (w 0x110c189815312b2 0x14e0df8749085a 0x80c4e0828b1571 0xb9c02b82e30a02) (w 0x10ec48983bd151a 0x6fc02981e303be 0xc4c3a48443085a 0x1d543e088c880a7)) (q (w 0x10b417c815500a6 0x261c3aa40538e92 0x153c27588950736 0xbe40aa874900a6) (w 0x110c3c140538626 0x1a6405081df0b12 0xc4c029873700b6 0x23412a886e80a7)))) (q (q (q (w 0x444190832303a2 0x2c4b240578226 0x2861578626811b 0x165a088c50f1121) (w 0xa6414e88f50356 0xdfc1c384ba8357 0x64c0c48478837b 0x28bc13481c68313)) (q (w 0x68e52785b10346 0x6fe1d783f107c9 0x71e361845b0d81 0x1cd20efc9710d5d) (w 0x17cc25041e38362 0x9a62df81b884ab 0x1f321b3c74111d9 0x1cf40d143798d2a))) (q (q (w 0x1341a285d48347 0xd441d383a3137e 0x116c4c58399037a 0x12a21a8c36d1042) (w 0x1c321bfc6090c32 0x1bc310439b89a2 0x82c03743f18dae 0x10ee15787a280df)) (q (w 0x128638683090ca9 0x1c7438f8a3f0e21 0xbb42be44e78e12 0x2c4d64501944e) (w 0x161c33b83188afb 0x186656288e68bab 0x46c08e88bb13dd 0xf4c04d83bd01fe))))) (q (q (q (q (w 0x37c0ba83e50b9e 0x13e4013861901c2 0x90c06582931056 0xe441fd4027938a) (w 0xc2070c45514e6 0x1dbc19040ff9576 0xab42ad884e8237 0x94c2f4411d8552)) (q (w 0x157c4f2849b0932 0x176408e84db0a5e 0x19443ce80d509b2 0x14bc44d864d0c8a) (w 0x1ef41fd88a8823b 0x145c1d083a30c9e 0x167c1df85eb08ba 0x35412c84db0932))) (q (q (w 0x191432886530f3a 0x14bc44d86570c9a 0x15842ae81930142 0x140c449852f0e5e) (w 0x191a0bac65d0a5e 0x4cc305806f09fa 0x4741f6862708aa 0x195c0ba83eb06ae)) (q (w 0x193432286511136 0x182a08ec65d0a5e 0x114a0bac133073e 0x5d608e81750842) (w 0x1fe41f588d70239 0x47632e81750142 0xf820bac2150c39 0x9661ff833f0902)))) (q (q (q (w 0x144c1abc6010ec9 0x88425e81e70d1a 0xe4617a888109a2 0x230a1abc68d06ad) (w 0x3dc21343bf8532 0x178c11587a91486 0xe1417a868d06ae 0x142a1abc3bf0116)) (q (w 0x79c1c885130bfe 0x22041e48221097a 0x1344045838505ea 0x8841ac885c8443) (w 0x1d14285829d070a 0x22c17a88810792 0x1b64341835709a2 0xbd444083c90dfa))) (q (q (w 0x1b2438984d10116 0x28ea045c6c9077e 0x886095812700d2 0x26d21abc13110b5) (w 0x80c4af867d0432 0x29ca10cc2610dfe 0xe7c31180370fe2 0x1f142a581bf067e)) (q (w 0x1c6410c81db0392 0x25ac14987dd09f2 0x1bfc0048179019e 0xed43d386e8806f) (w 0xac401b892b0742 0x2dc032871300fa 0x1dc201bc129024e 0xc84112822f031a)))))))))) (q (q (q (q (w 0xdc38e82d50646 0x1c4c37e86d90d06 0x1fa45768842806f 0x3dc32e86e9076a) (w 0x26d20e4c0e301ce 0x1bfc27c871906ae 0x72401b82f30cba 0x110c229403784ca)) (q (w 0x76e37d8a608393 0x296a10cc1310879 0xaac192426191fe 0xa9c54743598412) (w 0x196c072858f11ea 0x4a405c80bb06ae 0x1bec03e894d08fe 0x1b5c37c806f0c42))) (q (q (w 0xe1634e863f0cfe 0x1c7c1848a0f0cb5 0xe3c22443918e5a 0x29cc0708849007a) (w 0x1cb409989a10d2a 0x82c38b86210952 0x1a7437d8205041a 0x1f423f403d870a)) (q (w 0x1b5c33f803d01c3 0xe4201ec69d0df2 0xc8c1f883850df6 0xe3e34e86f90cfe) (w 0x1a741c7820b0965 0xf61c2803d080e 0x3c409380930821 0xe1627e803c81e3)))) (q (q (q (w 0x291a1c3c38709bd 0x1fc4e6438f817a 0xa2c1768323040a 0x13e449a82eb05ce) (w 0x1fe1ba803d0382 0x1fc2f3809d15cd 0xc8c0c282168517 0x1c7c4aa84d109ae)) (q (w 0x171432d8315061a 0x49c03c88f701d2 0x1b5c33f812b101a 0x12fc176803d03d6) (w 0x1c4405b84cb0dce 0xa2c0dd81a9070a 0x179c04e803d134a 0x74093407f80fe))) (q (q (w 0x246200ec6d70256 0xb94173874b080a 0x1acc278871c8517 0xc8448e8955055e) (w 0xa2c176830f0626 0x2034310872d0c7e 0x38c00580090df6 0xe1403f80b7024e)) (w 0x517 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073959),(9,16309264602),(10,1116972981198831736),(12,247614606660330014823837515786),(14,73144218205571239960174614),(19,72846267106935650368544921),(21,133055537864839),(22,1089998118719299741),(23,68915671629080378624761991),(24,14497235079),(25,1035953273453609160),(27,614091710363202360099753361467),(29,7416383830889780576391),(30,16241770610),(31,8855473083357954695207),(33,8855473083357954695210),(41,139100771770541),(42,16980582619),(43,2312442310631655208032702946320410),(45,1094478076094898315),(47,15906463915),(53,1080943082922696719),(55,450396249775161361),(63,1089973924295393394),(66,6752310067930112245898),(67,1116992773615460380),(69,74962034730071763123576887),(70,133606099042451),(77,65289816507440175504367752),(80,702645112874147868),(84,7748434236364347834515),(85,10183021592041931055122),(87,65288783476248604570755222),(88,1139544310682984601),(89,1103480874954039442),(97,14462490561363849658374),(104,85218258731082),(106,563016481593196636),(107,1139539913106743513),(109,7969808679346279465096),(112,450396249842376738),(117,9298240005717674393712),(120,6107512851),(124,1825580289944514897476308764278790),(127,9298276039463032995975),(128,1094503916765421707),(132,8117553796211801292946),(136,9298280541962477576307),(138,8486331036855090684078),(140,1139547611231822045),(141,138550948626488),(142,9150287690829002579996),(155,80273610948643),(160,6899911046515867697290),(161,8965964399369407094918),(162,98416089710726),(163,124804368777350),(164,14905419600110310195234),(165,99515601338502),(166,5111635216467800335646038409986182),(172,56628540203050),(177,2535548808413768866215935795871778),(181,10846928735012546469894),(182,10847144907794660253702),(183,10847144912192706764806),(186,1053921485226065969),(189,1080966727188471920),(190,1094501715594895495),(191,981884784794320943),(192,1035923583082487942),(193,9150638968851158327395),(196,56631425966121),(199,136904634564808),(202,16711901389),(203,1094477526070411414),(204,986403777450582091),(205,1080992019110232231),(206,1116994974383554617),(207,1121499123901980838),(209,1139547611231650008),(210,972892980448223384),(213,960671695807917995167299452962),(218,10994520702001000833034),(219,10994736874783114616842),(220,10994736881380184383498),(222,7181451341),(223,133604958216342),(227,8634112156672665083962),(228,16979853469),(237,1121529358860918898),(238,9335142475223409205418),(239,8634112154473641828406),(241,3948067134974747607087),(243,68723436568618),(244,1135039055814598703),(268,8928949297534743748657),(269,102265051111446),(270,15503073340),(272,14351864159359312510993),(276,16616688732438838410733783525577801734),(280,11289668611578937106450),(281,2312442300960211771139970346336296),(282,11289920815357093109778),(284,101167352160403),(285,1139544311555612853),(290,2039968),(292,950361788171845811),(293,1089971177462849682),(294,1089973376486105234),(298,15053083657681976754216),(300,75264598429087361310228680),(302,2028458857761423481437976642371599),(304,2028404386283632045547957185093638),(305,9335174029561348661427),(306,15705358563),(307,139102986346675),(308,14905446625006609326090),(309,139103053611036),(311,1103514964244193426),(324,1080983769819512859),(325,1139543759182291058),(326,828762947891413043),(330,139103523528908),(344,1425454),(345,614054529363309102598229131288),(348,3691372569),(350,9187505471138766872729),(351,136904567079064),(352,1116994424628740273),(353,136351858475160),(354,3758481425),(359,2250768515762013560846),(360,34760565358550211042435099),(364,517946396431958042),(380,139101979762861),(382,563013732276854829),(383,1253521),(389,2515266397298923014271456770277404),(397,127008089776263),(408,8120664089),(412,626472622208523650349258932396),(424,2332742054721878788405403396096014),(427,15302107281),(428,3154452505),(433,76473745650164369345388712),(434,133606300934298),(435,73450914353572713774268550),(437,2271877479334687806636249575604240),(439,16711827606),(444,1026942225773437073),(447,86321326653456),(448,58830449516621),(450,16242270322),(451,307042076882518938999410982946),(453,842269349062525062),(455,274752016621166617),(458,59380808892431),(461,9298194903193631940710),(468,1522266157712302098),(469,1522279351851835410),(482,112434676557185976996626482),(485,120960775856281),(486,8929260079446553149574),(487,1892374),(488,824191721117523994),(490,9150404801464227528795),(492,1135040157474242621),(493,1121523862846480534),(494,15436849365),(509,125358889861273),(511,136904500256972),(512,9335142501614775640217),(513,1080992019109970070),(514,842273747645948042),(518,626472622208523650349258973356),(522,36271648864092855810228258),(523,9335133469124001595504),(526,4243233079294842822703),(530,563008783400787997),(536,1139536064883155144),(538,9335169527061702992077),(539,1026942225773822109),(541,544997684231733273),(543,1925142),(547,68916852234211894783967389),(549,2028471242300489109506482273075206),(551,14765260889),(556,127007687368839),(559,1859759),(560,9150688562879261024410),(561,1090000867967975594),(575,3689646078708750237710),(577,284756435575738605669514952710),(580,73148867591322213893497014),(581,75264561328408890006929522),(590,13282160193960348811304),(591,8707917172654175821871),(592,1135033560404377661),(593,126456119541907),(594,9335174025712857022685),(595,972859989058871370),(596,15302107289),(600,1117024664621465800),(602,9150670557825929183400),(607,59380809293866),(609,481917599077490714),(611,1121499123834757286),(612,828762946549137542),(614,14315231909132372639788),(622,277331515939561726010775109666),(624,13429788193594314162220),(625,116010826260627),(627,623996742129925865997706600496),(630,8634058074443668545626),(631,626472924550627491054408589512),(632,1121499123834757255),(633,1135039063399309484),(640,842266596390330390),(644,1139547061408899277),(648,100617260548156),(655,139102717714577),(658,1139547611231699154),(670,13724918087124272259124),(671,13724936103172250435636),(673,9298212975321669402716),(674,1121530463070650578),(675,307042983687456028022492430370),(676,1382798666589732142444542366306068702817484834),(677,13490135175),(678,9335174029561348718773),(679,9335169527061702738093),(680,1135041812513587335),(681,16309240024),(682,1135043461982617780),(691,9187573047675716051094),(693,1121523865866567864),(695,1121523865061097589),(698,119859250954262),(699,307042983687451524422865059874),(702,8929061901823173116039),(703,1744969739),(704,9187451394952519974969),(711,14351864145614343323654),(712,134698563895356),(713,14499438098204019736582),(714,75264229273503114548084790),(715,14315123789751604543522),(716,282284484801080870261500461090),(717,14942159955973048975366),(718,15089733908562725388294),(719,15089887040847405711394),(721,3154403342),(722,282270278373146871828672757766),(723,14499591230488700059682),(724,1237006),(725,14794739135668052885538),(726,168799994745461830155495944966730982686754),(727,3186983),(728,1139547611231617208),(729,3186987),(732,119305132736616),(733,3219763),(737,9335174029561080512725),(739,3186995),(740,601707171482019217629267410998),(744,3689646084756601176098),(745,80273610948709),(746,9335151500564874297500),(747,14647165200672710262850),(749,15052993570294320398402),(750,3187027),(751,3318099),(754,1035926881885814886),(759,1080944184179867760),(765,62125561430054),(769,121502142447642),(770,1139543212446818480),(771,133605831188693),(775,76473708765686172980248776),(790,69519949927261940864114712),(816,15704358979),(818,819735405792378934),(820,8633918495294235951155),(823,1080962878159519856),(824,9039972015757404725309),(825,7822338331537795268742),(827,139104597278893),(830,1026919683100868776),(832,30790016974873),(834,2454431560583041301546289728946210),(836,1135006073687965820),(838,15089945614031377539106),(840,1089987120515678387),(841,3691200537),(842,13490135185),(843,130306826453197),(844,1094478076094898330),(845,544992186337779753),(847,1515580),(848,1080964526017429616),(913,133605361385670),(914,262473513392659557448776220682),(915,6980165699),(916,1116971880479072305),(917,6107389974),(918,139103522988177),(919,544999334170386520),(920,1035947773545725979),(921,594245071879327059109264850984),(922,463901001410535466),(924,7583760431),(925,1080949679992578107),(926,1139547611231649965),(927,6107389966),(928,1094477525801844870),(929,66524144877606),(930,68723436617776),(931,163425616307353245215308726278),(933,9335151508261589835914),(934,136905372278937),(935,1139513522008596634),(936,76171477310752275358351477),(937,8389066805),(938,139103523545288),(939,16980336800),(940,139102985855032),(941,16980418780),(942,9335079442422691348680),(943,136905573728409),(944,16980418748),(945,8855491099951259574315),(947,7301964596777753263759890567290920),(948,1139547611231699122),(949,1139547611097399480),(950,1139547611231748312),(951,138550948626493),(952,17780452848009836217045239751548026898),(953,1035930179346415677),(954,1089973374874959933),(955,134704335314994),(956,1135035759427665981),(957,544997684231585830),(958,16711983288),(959,481918149437284378),(960,1080963976328511535),(962,1837530777085706306),(963,70727916354087589706612764),(964,2170465435547780508135207559380998),(965,986404329086156979),(966,481917598876090382),(967,1117021357562339383),(968,563016481592983602),(969,1548344),(970,136349642858551),(971,9150639005139001606187),(972,3959832605),(973,463901001343385614),(974,563016481593065532),(975,463924642386993199),(976,8120623152),(977,544997684231733304),(978,1139531660124684344),(979,58829979664443),(980,517946946456313882),(981,50031738830877),(982,16980336856),(983,131951059410991),(984,563012083009683516),(985,15089999657227509891106),(986,1745107),(987,1035930730914758803),(988,133605361270938),(989,125359158419673),(990,129207314825421),(991,1026942225169875094),(992,15302598860),(993,58830046847005),(995,139104597401805),(996,76171255940843675956478008),(997,76473192009125538680750227),(998,125359158419656),(999,9298280542513307295960),(1000,133605360869511),(1001,73450729886136926427529366),(1002,8486326530506415587462),(1003,14497259677),(1004,9298280542513307254996),(1005,1121529912576123015),(1006,1094477526070509718),(1007,1094477526070542490),(1008,132506990739505),(1009,139104060407869),(1010,133605361385622),(1011,133605831123122),(1012,1094498968963555482),(1013,139104597270716),(1014,986391134678147211),(1015,14094508182),(1017,120410617782426),(1018,851278746333962378),(1019,1094498968359362743),(1020,563016481593032760),(1021,1053963273782313164),(1022,8389066781),(1023,563012083009732682),(1024,50583642390587),(1025,134702725243050),(1026,3959660566),(1027,385050),(1028,3959881757),(1029,1099011914909311159),(1030,180241),(1031,56631627628582),(1032,544997684231815238),(1033,120954400079928),(1034,16980410528),(1035,100616656707630),(1036,1116994972370288697),(1037,119859250954254),(1038,9335151511563212128460),(1039,15906570445),(1041,133605830910099),(1042,1135035763588563019),(1043,9187577558973267345608),(1044,2040028),(1045,102816686727315),(1046,98414076256338),(1047,1058466323049701515),(1048,1117024661197946937),(1049,1139547611231781084),(1050,68727597391927),(1051,1139531660124684313),(1052,136904634417352),(1053,73450729886136926427529384),(1054,1338782651207984607975840436797446),(1055,118760746180743),(1056,9150566914004221386807),(1057,9298276039463033012434),(1058,56631426097222),(1059,139104597450972),(1061,136903291773078),(1062,1094503916833038552),(1064,213009),(1065,6107144209),(1066,62126098341913),(1067,9335169527061367455956),(1068,2150183024130998385228195511517224),(1071,119859250954267),(1072,1139532216390860822),(1073,8633918497494601515146),(1074,68726658129949),(1075,8929174493463661822102),(1076,1171482),(1077,14765236369),(1078,13758603409),(1080,1450040),(1081,8633895941007986835498),(1082,544999332492271641),(1083,1237018),(1084,131951059501103),(1085,139104597278776),(1086,1080943082923057211),(1087,981886985562406939),(1088,563013732679901244),(1089,1080943082922696718),(1090,7583686698),(1091,1269782),(1092,1080983767806246934),(1093,10067058759),(1094,1117024661197520943),(1095,62126433959983),(1096,9298280542513911234761),(1100,50033282596923),(1102,1089990971088339142),(1103,118760544854169),(1105,1378133375638200343),(1106,8523422703179470684310),(1109,1058466873409495179),(1111,1135043461982617789),(1112,127008089751687),(1113,1089975025887764626),(1114,8929066404872709161106),(1115,9335115471767922434203),(1118,846779546028187787),(1120,8389091376),(1121,8389091384),(1122,123314861323729655803740198),(1123,1646752),(1125,8929070911221921120426),(1126,247605539200129040543652315146),(1127,102816619479187),(1128,1974318),(1129,1121523865061089449),(1132,76473708765689471515074760),(1133,1139547609419415733),(1134,1139513522210095258),(1136,2150183023526277184971203076702218),(1139,13288808598),(1141,136351656902713),(1142,1058448728716075162),(1145,8389599285),(1146,14315123789751940145186),(1147,14942272563556993163270),(1148,125359158263965),(1149,125358822719645),(1150,7383104138712821802452667733532716),(1151,3959857177),(1152,14905419600110645796898),(1153,102816485294234),(1154,9150404814659709632569),(1155,133605831155925),(1156,1058449279075868826),(1157,7416487435122425118868),(1158,1094478076094660755),(1161,103366643761299),(1162,6107144206),(1163,9335079442422691332250),(1164,1103514961828012178),(1166,4026982425),(1170,98416425255046),(1171,8966135548799832473746),(1173,126457931284614),(1174,133605831172274),(1175,133605831172277),(1177,8966135553747634798738),(1178,8929066404873044705419),(1179,73450766964291902237212876),(1180,2089335797133173826439968242941962),(1181,9187451427389522673712),(1183,517946396499173414),(1184,245128752427198072621331791882),(1189,129207314784410),(1190,385046),(1191,463901001410535438),(1192,134156727894235),(1193,1080966175620202523),(1194,1089970077414260850),(1196,9335169527061367193780),(1200,115460466196614),(1201,15302492320),(1203,55919534564749182701256838),(1204,1053962723422060682),(1205,100617260753031),(1206,1974499),(1209,9335151511563211866284),(1215,623997044361407791257462661287),(1216,1548336),(1217,544997684567400496),(1218,544997684567400495),(1220,486447590205251631),(1221,58830046847002),(1222,990912328639144093),(1226,517972787932479526),(1230,128108541444306),(1231,599232499111769452597506064552),(1233,136903292166328),(1236,1080994218401956011),(1237,9298276039463032750258),(1239,517972787999858726),(1241,1035946674974015622),(1243,1134992876326314006),(1244,14462490573459618586630),(1245,9150639029324163661929),(1247,58830449500202),(1249,247606446115881703097323814922),(1250,101167352135833),(1252,1139543211641364653),(1253,623996742166819330510323900585),(1254,133057014268018),(1256,8412557571359201657000),(1258,1135041812513841332),(1259,563012083009732699),(1261,68915745411550324989280394),(1263,9150404784419448447030),(1264,2028374673607142817089751238328326),(1266,544999334170386488),(1267,100067303047222),(1268,6715403041492127555638),(1269,133605830647955),(1270,133605361385607),(1271,990912328102273181),(1276,120410617364555),(1277,101167352135827),(1278,69823878640316744065187990),(1279,118755645358140),(1280,134698563764284),(1281,9298280542513306992820),(1282,517946396499173398),(1284,133605361016971),(1286,1026919682631098536),(1287,125354862911633),(1290,8486484121854260568154),(1294,9150620988537844391975),(1295,1094500068474699926),(1296,16980312221),(1297,4966629423),(1298,136123914136696357036982884273683326713862),(1299,7583793199),(1300,1237039),(1301,14942159963120948363279),(1303,16711983320),(1307,2434178864865948503441732438204450),(1308,10847144907794660253719),(1309,14351864159359312551942),(1310,563012083009732650),(1312,270248417060904986),(1314,14351864157160289263626),(1316,14765236377),(1317,16979828889),(1318,10884029392041627942946),(1320,3691102215),(1322,68727060521007),(1323,108807751488354105707266086),(1324,2029367053930761338907),(1326,481918149437308975),(1327,136904500150432),(1328,136904499789981),(1329,4612203994514123972650),(1330,19940691821695221934719340174572306466),(1331,57181517660233),(1332,6107389999),(1333,247607957051781782249547120655),(1334,8929061902373466005673),(1335,101167352037399),(1336,139104060145821),(1337,14765203601),(1339,66524144853009),(1341,3691323409),(1342,222849156487367541195838472207),(1344,1425423),(1346,68916815309192502525001883),(1347,3154460689),(1348,1116992772810154000),(1349,1080983767806246939),(1353,32439351566358),(1355,3959660558),(1356,824241198402494478),(1357,1053921483749416976),(1358,119857237680263),(1359,1135039057962139695),(1363,66528037232687),(1364,16949685320931284633034605010952142854),(1365,16616688715104353277841031299877453839),(1367,74962256289192566078259256),(1368,8855491099955487432747),(1369,837755302261776400),(1372,1035943375365660822),(1374,1135026965348057115),(1375,76171477310785256679997496),(1376,9298212957725321977899),(1377,1269807),(1378,1035937327380496551),(1381,4612231017211802476632),(1382,131957100691503),(1383,8486484144393913065499),(1384,1892398),(1385,842273747645841542),(1387,9298212923639857995875),(1388,138548129792015),(1389,1925166),(1390,8966176092194413961416),(1391,133605428519114),(1394,517972787932651562),(1396,8966144560946687983763),(1398,1139531116342124698),(1399,76471457997153916479946886),(1401,9335169515515353694236),(1402,58829979566127),(1403,136903896227995),(1405,2040037),(1406,1053963273782313099),(1410,65289742724966930873245842),(1412,544992183452057647),(1414,563012083009683485),(1415,76169189333482645899132957),(1419,125906296438807),(1420,50583642456123),(1421,837758051913515063),(1424,14496800913),(1431,139103523545305),(1432,7969714102104837218440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563551,get4 s2563551 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563551 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe520edc12f03b5 0xdd6388871f09a2 0x6a445a840505d5 0x4ac005800906ea) (w 0x1fc05b812701c6 0x13e438b828b070a 0x8640e4407f807a 0x6ec02981dc8517)) (q (w 0xce40b884c686eb 0x25cc171880313a2 0xe460a0803c82e3 0xe44136848b0671) (w 0xf437d81710382 0x9fa0b8c50312e6 0x1acc2cc80bd003a 0xc0403f837502e2))) (q (q (w 0x18fc32d877505e6 0x854310872d0516 0x1be433f8385064a 0x76176803d0df6) (w 0x1ecc440825b0641 0x13e401e41718d1a 0x236c257895484db 0x13fc01e428b8ae2)) (q (w 0x1d5447c83d88723 0x101c31f43958df6 0xc943d0829f0e3a 0x196c586871e877f) (w 0x23ec210875507a7 0x1c5c38886fb089a 0x23e41e943d984da 0x1c4437d84210eaa)))) (q (q (q (w 0x9721e9c26d0e2e 0x2f4349812b053e 0x85431081330c7e 0xfac1e98453077e) (w 0x1be436b867f07b2 0x196a12ec26d0e2e 0x7438f87fd06ae 0x1a5431f829f0642)) (q (w 0x196a1e9c25d0df6 0xa2a0edc30903b6 0x1c7c525877506ea 0xa7c38e863f03b6) (w 0xc943d083bf052e 0xf4c31082150646 0x1c5a0edc25d007a 0x76e1c281db04da))) (q (q (w 0xfec38e843b0c7d 0xe4438486fb07fe 0x15c16a425d87d6 0x1b1c3ba80ed0f56) (w 0x15e32d81db0df2 0x18fa00ec01d0641 0x1bec15789cd0e5a 0x1f0c38843bf8a06)) (q (w 0x110c32d842109ea 0x1c721e9c42d0dce 0x7414b83bf0516 0x15c02983d30e2e) (w 0x1d54221842d0dce 0x1acc37d844d0842 0x63c38e405783b6 0x7412e83bf0666))))) (q (q (q (q (w 0x7602b83910df6 0xf400e84f90e2d 0x1884539863e803b 0x139c3e48215055e) (w 0x1c5c1f5801d0e3a 0x14f444040578722 0x5c418e86010f62 0x7438f86f90cfe)) (q (w 0x1fc1ed8a028517 0x230428586c7091e 0xa5c15382ab0516 0x1c7c26881db0d66) (w 0x196a03fc557003a 0x1fc19287fd0432 0x1c4402b84070c7e 0x7438f8717070a))) (q (q (w 0x1c4202bc45304da 0xccc1ca87b109fa 0x1084136871704ba 0x7438f803d00ae) (w 0x139c268893a80af 0xc9414b84fd0e22 0x15c00e871f007a 0x1fe1c8826d0e2e)) (q (w 0x10840988b0d0cb5 0x7438f844d08aa 0x1fc10a862100ae 0x13f4388826d0e2e) (w 0xe9428e401d807a 0x17dc2c785d7044e 0x141c27085470bea 0x12c00f81d70322)))) (q (q (q (w 0x26bc0fd81f506aa 0x7e22d84c10706 0x133c27e89850561 0x14e43c2403d8c82) (w 0x162432187b30e5e 0x18d4318862905da 0x83439c82ad0646 0xfac01e84fd0562)) (q (w 0x2b7400983f50c82 0xf631c863707e6 0x743078acb0c85 0xfac01e86410c6e) (w 0xfd431c83ef07e6 0xf427a863c807b 0x18a4070403d89f6 0x18ac10686350c62))) (q (q (w 0x15e27f84f70c7a 0x2a1c31383570c11 0x18ec31b81b1084a 0x14bc440407f807a) (w 0x176c346898281c3 0x1cbc1ce825b0a72 0x18c431484d10ac6 0x1f041be83eb0c6a)) (q (w 0x124401e863b0c6e 0x15c31c83f50c82 0x182443685d483b7 0x14b41cf880b0476) (w 0x1d542b1872f11d6 0xfcc1f581db0c86 0xf413286370f82 0xfd4320863d0922)))))) (q (q (q (q (q (w 0xc8a0edc0570c72 0x25cc2ed82ed0d1a 0x2044321834305f2 0x96c296852f0a62) (w 0x18c431485630e5e 0x1f041be83eb0c6a 0x190431e84910c6e 0x76c00e845b07ea)) (q (w 0xf431d80570c72 0x134c0d784bc8433 0x20441a185db0b3e 0x1cbc12d81890a62) (w 0x116c10c862f0ac6 0x18f424881db003a 0xfac31a86310c52 0x18ec31b87c106fa))) (q (q (w 0x190402b8639007a 0xf0c2bd41db87ea 0x1464112868505ea 0x14bc28b855d05fa) (w 0x7422d88d90c86 0xdf431b86310c52 0x234210cc6410c72 0xa8417a82330362)) (q (w 0x15842ae819305fa 0x76c10c850f0c6a 0xfac1f986370f82 0x15c01e863b0c5e) (w 0x23420c9c3f50c82 0x14b44a8863300fe 0x86413286430326 0x18ec02b81db0c5e)))) (q (q (q (w 0xfcc31b87c1007a 0x23aa03fc3eb07ea 0xa5c29583df0522 0xfac52e8561043e) (w 0x1624315852d05da 0x1d5427484f9108e 0xfac317821900fe 0x99431d87c107e6)) (q (w 0xfd43208057007a 0x1f4a03fc63703b6 0x23ac14b87f707be 0x13e4423852d0ac2) (w 0xfcc1f5875511b2 0x15c01e82650f82 0x18dc0ed83f50c82 0x272c41d419380fe))) (q (q (w 0xe845148ab88433 0x86400e845b0a2e 0x18e43158561052e 0x86627c86410c76) (w 0x190410c88eb0ac1 0x1fc0ed805707d6 0x8661fa8193007a 0x87c31588eb0c59)) (q (w 0x74405852709f2 0x190c10c852d0a5e 0x9940ed807f0326 0xfd4320803d00ae) (w 0x744a88552807b 0x190401e852d0a5e 0xf44ff405784ca 0x18c4314806e80ff))))) (q (q (q (q (w 0x189c1ab86090c6a 0x18dc315807f0612 0x13d4321805709f2 0x18aa03fc82900af) (w 0x64e05b84f9129a 0x2244009803d0fca 0xf431b807f0066 0x4a019c4f700ae)) (q (w 0x129a02bc44d085a 0x13d431d836d0326 0x113421686330842 0x1db2019c033007a) (w 0x114203fc1a3094a 0xf422641938886 0xbd42c088c2807b 0x1ec427e863a83b7))) (q (q (w 0xcc31e8a270562 0x4a10cc6430842 0x8641848627085e 0x116c4eb42278c86) (w 0x52447b84828467 0x1f40fc815f02ce 0x18ec27e862b041a 0x7401686390466)) (q (w 0x23e4319834f044e 0xc1c1818627085e 0x18a432182190612 0x18f431b86350c62) (w 0x120a019c4210066 0x7448a81270036 0xd3c21086350c52 0x18cc07486370eaa)))) (q (q (q (w 0xcc2218627085a 0xf4019842d0026 0x24fc0f682d28067 0x6c40b1403d8456) (w 0x57e496801c81d3 0x188a0b1c06d0c21 0x2f4019421980da 0xc9c1948a22844f)) (q (w 0x242c014804084bb 0x106206fc3e301be 0x14ac00e426d885a 0xbdc11282d48517) (w 0xbe64d5801c8557 0x118217ec5270039 0xf521a1c9510f16 0xe7c3118a7306ae))) (q (q (w 0x1bfc1a186e90026 0xbac27c871908be 0xd0e17387df1206 0x13e404087290e31) (w 0x5e44c082050406 0xb9c00583431166 0x29c49289608103 0x1c62040c081002a)) (q (w 0x8ce119834f89f2 0x1c8411984fd0e25 0x1e448a42338dd2 0x12ec0e983a70e8e) (w 0x116c1b689bf0a3a 0xc5432e84fd0e26 0xb2436c86e90466 0x87c173804503d6))))))) (q (q (q (q (q (q (w 0x2041a1870b003a 0x1ec40cc87fe8103 0xe841368721069e 0x13f4389845b0a3a) (w 0x87c17382ed0102 0x2061a1801d0e16 0x16f41a288450bad 0xdb426081b50e8e)) (q (w 0x20604082ea8333 0x89a0dac36d0731 0x72119c6ff0952 0x1cec191408d811a) (w 0xf4419043438d8a 0xe164dd870e869f 0xe4636288110d81 0x634115829910b1))) (q (q (w 0xe761da801c872b 0x72126c50f0499 0x14a400e423f847e 0xe9e3a0801c874b) (w 0x92a1dac5230039 0x143c1de424b8a1e 0xefe2a0801c877b 0x721d7c3af0039)) (q (w 0xeec00e43b38766 0xee61dc801c8777 0x721e9c5210039 0x91c00e42438486) (w 0xf563dc801c848f 0x721ecc50f0fb1 0x210c00e43db8fd2 0xf86419801c87bf)))) (q (q (q (w 0x215a1f1c7dd0039 0x143c44e43ed8a1e 0x2c6058801c87df 0x721f8c6070039) (w 0x1c8c00e43f38fce 0x1096483801c880b 0x72213c9330039 0x143c49a443b925e)) (q (w 0x11262e4801c887b 0x72228c50f0f9d 0x243400e44538ace 0x11863b4801c88bb) (w 0x72240c9ed0039 0x143c2a7448392a2 0x126628787508917 0x154224dc80b0039))) (q (q (w 0x143c4ac44a58a1e 0xce62878338894f 0x72259c9270039 0xd9400e44c79412) (w 0x132e50f801c86cb 0x72231c50f08c5 0x8ec00e44d98b62 0x136e287897e8477)) (q (w 0x1f2226fc50f1195 0x143c55f44e18a1e 0x13a6287899e89cf 0x29b2283cadd0039) (w 0x143c21a45138a1e 0xae287802a886b 0xf32290c50f10cd 0x2ba400e43cd8a1e))))) (q (q (q (q (w 0x149e4f5801c8a47 0x72009c0130039 0x2b7c00e417d82fa 0x16e02d801c8a53) (w 0x72295c50f1165 0x143c284453d926e 0x15063ef801c8a13 0x72292c5250039)) (q (w 0x143c48c41198232 0x154628789d48a9f 0x12222a9c6990039 0x143c50144898a1e) (w 0x65e0cb801c8ab7 0x22d20a1c1430039 0x143c20045678a1e 0x16063ed801c8803))) (q (q (w 0x772137c50f04dd 0x1cf400e41dd8a1e 0x16f6426801c8b63 0x72080c1010039) (w 0x96400e45c59046 0xde01b801c84b3 0x722bec50f0af9 0x68c00e45c98fa2)) (q (w 0xd9e1b3801c8347 0x722e7c7e50039 0x143c34841bf837e 0x3fe07f801c8bab) (w 0xb21bac50f06e9 0x15c00e402d8a1e 0x7603f801c80af 0x29ca03fc50f0819)))) (q (q (q (w 0x1cec362437986f2 0x143e3da83bc881b 0xb9a01cc039034d 0x157a0d3c45d0716) (w 0x116c25e445d8a5e 0x12fc50a84bc8baf 0x1b0c4ca86c08bb3 0x179e24889ae8bc7)) (q (w 0xd8a20ac4150a15 0x10743514363829e 0x28122f4c6c30d82 0x17ae31e86b1053e) (w 0x2cba261c22b0985 0xc243ce45f58d56 0xfd435a85f50d6e 0x23aa2fac6490842))) (q (q (w 0xfac2fbc7f907ee 0x23ac3d245ff8d6a 0x17fc35b83f70c0f 0xfd42fa83eb0d6a) (w 0xfac2ab85f68beb 0x17dc1fa86b48bef 0x110c1f586068bef 0x17dc35b83f50d6a)) (q (w 0x17dc35b8a4b0bea 0x1aa423f45f58bea 0x17fe35583568bef 0x1a2a303c3730a51) (w 0xe7c35884f900de 0x184435286630d52 0x135c0cc460f8bfe 0x1abc0ef81bd0976)))))) (q (q (q (q (q (w 0x1a8c07a83a31212 0x2004078840f0816 0x1a2c35686a50d52 0x6641b689e68333) (w 0x198c354806f0d16 0x47c35386110d4a 0x1134210842f022e 0x17fc2fa8a210d6e)) (q (w 0x115c2208962822f 0x45e2fa86ab022e 0x17d4355802d0899 0x10bc009402d822e) (w 0x12cc2938418822f 0x9cc4e4896d073a 0xe8448b411f885a 0x8ac3d4851b01c6))) (q (q (w 0x12ac27c82b10bd2 0x14b40aa8273091e 0xbb433b84f709ea 0x10b44e484eb0b12) (w 0x16240f0850d023e 0xc820ccc4eb085a 0x2c2438241e1833a 0x8ac1698a5d0f2e)) (q (w 0x13e427a82b103c2 0x122c18982ed04e6 0x47e27b811f0332 0x6660a98313094d) (w 0x29c20f0c26b0b19 0x1ea2135c31709d6 0x1d9c1e2431785e6 0x16ac2cf85fd0be6)))) (q (q (q (w 0xd421d1c299053a 0x13e415889bf03de 0xc8417685890842 0x1b0c35d83a3064a) (w 0x140c35e86b90cce 0x47c27581cb0ae6 0x102e1048a6486a3 0xac40b2880f02ca)) (q (w 0x72c281832509f2 0xe8c13a880e881f 0x146409e8223081e 0xd4418985850a5a) (w 0x13ac0e585730a06 0x1594277899c84eb 0x6a40fa849f0956 0x13e4158816503ba))) (q (q (w 0x116c0e383130b0a 0x155c275827304ea 0x1e4a0eec11f09ea 0x13ac2458199033a) (w 0x10843e186e08333 0x1c1432a83130b12 0x66427a81dd0d82 0x47c13584eb04e6)) (q (w 0x2b3c18b86548333 0x13d427683a283bb 0xa84076813b0dba 0xbcc40487a905a6) (w 0x8ac0e585730a06 0x47c135819903ba 0x9d622d865681db 0x161429684f50f0d))))) (q (q (q (q (w 0x9d41d142d389d6 0xbb419084f50542 0x3b4322865105a6 0x140c0cc822b03ba) (w 0x47c13581cb0ae6 0xa8419040ed89ee 0x77608c85b08333 0x1e54396806f1511)) (q (w 0x1b6437e832104e6 0x13e415881990d06 0x77607681dd02aa 0xbb42c4811f0025) (w 0x3b607684eb03ba 0x47e13f8a3904f9 0x57c293809f0995 0x1aac3e041dd884e))) (q (q (w 0x297a135c39d0fe6 0x10b41ef856b160a 0xf6c20c87f304d6 0x57c123839d06ca) (w 0x9ae355826503ba 0x10ac34b88b70fe5 0xe741fa87c107be 0x9aa13ac42502be)) (q (w 0x120429e8665105e 0xe7426587f307fe 0x1aac0ee815f048e 0x112413a8480848f) (w 0x1aac0ee826b820e 0x91c21683de85a7 0x91e169839d07e2 0x774123826b0831)))) (q (q (q (w 0x992123c39d0d56 0xfa41a4834b0a0e 0x21dc123839d0d56 0x9ae1ce841901c6) (w 0x173c1ae84870699 0x9ac332809d07d2 0xe74294841900ba 0x1aac3dd426b848e)) (q (w 0x201432442d384d6 0x199441781010d46 0x173c05b8481013a 0x1a8a189c39d05a6) (w 0x25343458367100a 0xf541bb860f0c92 0x173c05b84810626 0xd1c3e6431385a6))) (q (q (w 0xb4c202824704ca 0x91e189826b0d56 0x2a62135c2971185 0x38434442d3816e) (w 0x4bc3fe86528627 0x10b43ad431788aa 0xbcc0f08702868f 0x11cc19b82ed05ea)) (q (w 0x110c18c41e188e2 0x11cc0ab85850eb6 0x223a18cc47102aa 0xac427486f7052e) (w 0x54427e84f509f6 0xa5c18f434982ae 0x11c423787e0863f 0xd7610686f706a3)))))))) (q (q (q (q (q (q (q (w 0xb541b2c21f05f9 0xf6e07b847308da 0x13e4102831f0229 0x5442388337096a) (w 0xc6418986f2822b 0x54435f81e10692 0x45437b815502ae 0x1bfc1ed82d5043e)) (q (w 0x45635f80f703c2 0x1b7a189c0e10de5 0xa4a08acafb022a 0xfa41fb8ac5058e) (w 0xb1e0a8815707ca 0x33c33981c50a01 0x1edc1de82c7016e 0xcec19b84fd0562))) (q (q (w 0x45424d8afb067a 0x18da163c46d08e6 0xfac1fb8563055e 0x116c408834107de) (w 0xcf424882c70de6 0x45424d8afb0dfe 0x5542f2846d08e6 0x9a163c15702a2)) (q (w 0xa5c157863707ee 0xb1c37b8351064a 0x9e57d86ff022a 0x13ec1a08af50de5) (w 0x1f40fc815b091a 0xac41ae846f08da 0x9e36f802709fe 0x241208ac4ff1501)))) (q (q (q (w 0x5440ab82970efa 0x101c51742c782aa 0x4540da42bf857e 0x1e820dac6df0dde) (w 0xafc37f86ab06a2 0x6d427d86f28633 0x2c5c1fb8316836b 0x9fa18bc027058e)) (q (w 0x11cc236831706ca 0xc5e01386ab058e 0xfbc37783410369 0x1fe424c83eb13ca) (w 0xb1c19e8689062e 0x1bfc0aa815702a2 0x9c18c86f7057e 0xb1c3c98760836b))) (q (q (w 0xc82013c1b5004e 0x1bfc15086bf03c2 0xedc12641b595f6 0x108431b8419138a) (w 0xc843ce8297055e 0x11cc2418afb0dfe 0x1a2435f81e108da 0x5540a88027068e)) (q (w 0x38c1e8424d82ae 0x1afc0f0824d0642 0x1bdc27e831283c3 0xc8c1ae83510562) (w 0xd1c3448afb0dfe 0x11b401384730906 0x9360aa815102ae 0x263417283a11059))))) (q (q (q (q (w 0xc24329842f0206 0x1a2424c824d05da 0x55c0a881e1068e 0x11cc2418afb02aa) (w 0x27ba0f0c46d004e 0x13f445e842f06f6 0xbb418482b10ca6 0xcec3d0832106ba)) (q (w 0x2bec34482c70dfe 0x78435581b5068e 0x5540a88157004e 0x546217898c804f) (w 0x1cb20aac0cf0af9 0x1ce43624157804e 0x78614b828e836b 0xcfa126c02706ad))) (q (q (w 0x9c3aa42bf804e 0xc2601383fa858f 0x1f02189c0270861 0x9c4134317804e) (w 0xc7e01383fe8633 0x10da006c0270019 0x9c33e4337804e 0xcf6013875c8677)) (q (w 0x274219fc0271149 0x9c0174347804e 0xd2601387be805f 0x27f21a8c02713b5) (w 0x9c2654357804e 0xd960138a6086bb 0x2a121e8c027141d 0x9c50643db804e)))) (q (q (q (w 0xffe013850687f7 0x2cba202c0270a45 0x9c29e440f804e 0x109e01387cc884b) (w 0x111a15ec0270579 0x9c2544431804e 0x63e013818e886f 0x1002008c0270021)) (q (w 0x9c14a4401804e 0x111e013856a852b 0x205212cc02704b1 0x9c00e4449804e) (w 0xde60138378803b 0x77222ac02714bd 0x9c13a41dd804e 0x9e01387ba84eb))) (q (q (w 0xc8419183c9146d 0x67a236c8810f62 0x11be0a982b5005e 0xac2238c2790649) (w 0xe54460425d84ba 0x22621cac2f51186 0x1a3a239c32b0652 0x13dc36884f90f3e)) (q (w 0x2382243c32d064e 0x13f4330448b839e 0xcb419384770a0a 0x121c36a86d104ba) (w 0x20a2243c25d09fe 0x13fc12e44998026 0xcb41938810893f 0x1982254c4f90daa)))))) (q (q (q (q (q (w 0x1b6c21683e1099e 0x1b4c19683290ffe 0x13e436a84a90db2 0x97427e849f0da2) (w 0x11ce23986b887c3 0x65a254c3e10931 0x1a94195832901a2 0x3461f086cd090e)) (q (w 0x50c31882ed0661 0x1a9406880cb019e 0x34625486d9090e 0x11ca0a1c4911025) (w 0x3461f086cd01a2 0x344195832d0a39 0x8c417883208653 0x15642da85bb0b4e))) (q (q (w 0x11f4393818b02d6 0xc9c194851704ae 0xc33586cf065a 0x7ac243832b000a) (w 0x1b6436880d104ba 0xfd42b44003893e 0x145c2968727091e 0xcac196849f0da2)) (q (w 0xfea001c00301a2 0x1132002c46f09e2 0x4bc05940d18026 0x4a2059c1210246) (w 0x162a091c07301ea 0x320c5c3d7088a 0x214430d400d89e2 0x97610a832484af)))) (q (q (q (w 0xcfa193c17b0d89 0xca625183b7019a 0xcae1d683dd0831 0x230a125c2670495) (w 0xa74192432d853e 0x8242a343d78426 0xc5a1eec1d7041a 0xf861ce85bd0f7a)) (q (w 0x1ac438c88350d89 0x11c42fb44458e36 0x253403e81f90272 0x121e10684738006) (w 0xc03d80750b1d 0x201c0268a4480eb 0x23d403a81fb0006 0x9f43d0809104a6))) (q (q (w 0xfc38c88310502 0x121c37a867b0d62 0xd4c2ae4075911a 0x3203dc49508ee) (w 0x17c1f6400d88de 0x13fc3c082b080bf 0x218a1f6c0c902fa 0x123c071848d076a)) (q (w 0x18f415285630822 0x241fa83f70e32 0x22c41f5817d0d62 0xd2c1f683e90742) (w 0x13ec38786e506da 0x38c334448789fe 0x18f4152841104fa 0x1ac41fa83f70e32))))) (q (q (q (q (w 0x121c0ad870f06da 0x22c40be800909fe 0xd2c1f683e90742 0x372004c4fb0dca) (w 0xfdc0978b310342 0x41c2f740dd815a 0x13f4540417d820a 0x103419042a58252)) (q (w 0x121e0f78a9687db 0x1964362834305ae 0x7ac3ea448d881a 0xa4414b8808892b) (w 0x41436280a3013a 0x2a5a051c0fd0cb2 0x8940e6818d1556 0xb5416b83ed0686))) (q (q (w 0x1b1437a867b024e 0xd0e001840d0cb2 0x24fc151884b0e31 0x1242c7859702c2) (w 0x18f40938a970182 0xb6417d82f70d26 0x19ec044822b05aa 0x29404e80e30dea)) (q (w 0x3f432c81050d8a 0xc05186b10e0e 0x23604e808c8147 0x45454b409d8146) (w 0x3f432c81050d8a 0x10fc4b4409d813a 0x274007835d016e 0x17cc24e40a38776)))) (q (q (q (w 0x1fcc1a4841881fb 0x274005800f124a 0x254c1a14115814e 0x1e3453581f482c3) (w 0x6a402141f58006 0x27419f832905d6 0x10e4a680b703d6 0x10c15888ed12d1)) (q (w 0x4541db809d001e 0xb6622d870e8087 0x2bb44fd826b0e35 0x45404e808902c2) (w 0x10c36280a3076e 0x18f405e85ea84d7 0x2b40b042f78d62 0x22413582f70152))) (q (q (w 0x28c02186c5013a 0xa42021c3b7022a 0xbd41a7409d90ee 0x28e02186c50512) (w 0xb9403e85a906a1 0x9040bd82b105d6 0x28e00780a301f6 0x3c00580fb15dd)) (q (w 0xac403581288153 0x1ae021828909fe 0x3c35084e31571 0xbc41088596815b) (w 0x23fc19083250b1e 0x2b400d8067052e 0x224035872b0e7e 0x10c37286f50cf6))))))) (q (q (q (q (q (q (w 0x28c38d80a90d8a 0x934001861f0c7a 0x1ae051871b1496 0x2cc406e88c70081) (w 0x4bc1e883f7018a 0x89c40640418016 0x10430f806b0d62 0x10c4448041849a)) (q (w 0x1ac17f822680d7 0x1ac429861e80d7 0x10c02086590dca 0x28e1fb844c80d7) (w 0x10c54582a501d5 0x20dc38c40a98082 0x2a41f583f5081e 0x180c37240a98c7a))) (q (q (w 0xe8402180411516 0x1ac400786a107ca 0x2a4007c44d00d6 0x1041fb800e8083) (w 0x10606283e4801f 0x1a035c0030f11 0xc2cd40078006 0x2b6001859c8153)) (q (w 0x163a06ec0030bb5 0xc2c940eb8006 0x45600188f681f7 0x24e2135c0030e8d) (w 0xc34242f78006 0xbfe0018a2485f7 0x2912194c0031455 0xc51d433f8006)))) (q (q (q (w 0x3e600180f88687 0x29f21a4c0030b49 0xc23f43518006 0x103e00187708777) (w 0x62114c0030451 0xc2e840198006 0x11fe0018784887f 0x982037c00300dd)) (q (w 0xc41e42618006 0x8860018220893f 0x3a200fc003003d 0xfc14040038006) (w 0xd72074c6b10562 0x99413a417d82fa 0x1fbc1f4834b07fe 0x1fb40a681a684eb))) (q (q (w 0x131c02c82b10a82 0x9c24085ef129a 0x10c20f841904da 0x2dc443839d02a2) (w 0x5f413a85ce80b3 0x1a0202cc39d00b2 0x126c17e86b1043e 0xfac13285610a5a)) (q (w 0x2a2c152414d855e 0x14e418382fa82a3 0x158c2b083210a76 0x13ec38387a50e36) (w 0xc5c1be83eb0cf6 0x18f41fa8719055e 0x53438c417d87ee 0x16c05e86b0829b))))) (q (q (q (q (w 0x1bd419082ed0032 0x242f780450cf6 0xfac0078059029a 0x18f41fa8719055e) (w 0x11040a8400987ee 0x16418b800902fa 0x2402c80d08013 0x6601380d68013)) (q (w 0x4a4022c2cf0645 0x16e07382d680b3 0xc8c19082151511 0x1b0c41a871281af) (w 0xa0a0a6c7150d5e 0x103c38a4151845a 0x10620bec6870e02 0x17140ee4275873a))) (q (q (w 0x1e8c445877a859f 0x12ec0e9826a85af 0x11620e9c36d137e 0x2721a5c265076a) (w 0x1f41dd409d8d3e 0xab42cb437d841a 0x23cc1918325060e 0xffe4a9848c876b)) (q (w 0x1c9220fc33f0b2d 0x7c2eb44418092 0x11661298320803f 0xc82246c231054e) (w 0x97e29f82a704be 0x126e03c83450731 0x1e4061c0fb0185 0x3ee091873f0e56)))) (q (q (q (w 0x47632f811d0cb1 0xbe2251c3370c0d 0xf7a254c147028a 0x1fbc15f44b384ca) (w 0x22e0458720896b 0xac21dec0a50779 0x2a6c1cc44bb8406 0x52c2544399873e)) (q (w 0x24741c781b48297 0x8341dd44c7853e 0x96419a84248997 0x13c2604259863e) (w 0x6ec158404f809a 0x138e02781288377 0x17ba057c2bb015d 0x3ac2f640438086))) (q (q (w 0x1b9443e83268577 0x13a63d783ba864f 0x47a275c2f508d9 0x1d8c0fc44ed949a) (w 0x55c11344ef83f6 0x140635a821909e3 0x19240ab88eb1011 0x55c309450582c6)) (q (w 0x1a412983488a0f 0x4ac093827f00ce 0x201c56840698642 0x722293c0f70a47) (w 0x132c56845398262 0x1b1429183cf024a 0x149c27b86bd0cce 0x89c126821a879f)))))) (q (q (q (q (q (w 0x21ac30a421b82ae 0x1bac293c443073e 0x87429182f510be 0x13dc1e786e50d76) (w 0x2b42f083aa843b 0xf3e07883c30757 0x142e23384690a15 0x6de0db80a90b7d)) (q (w 0xbc4177821309d9 0x1cc03c82288a47 0x10fc095820f0426 0x14f6184844c8a77) (w 0x35c1908a7311d5 0x14fe32486b105e6 0x1e621a8c22d06a1 0x1b2435a865d0456))) (q (q (w 0x148e29181988ab3 0xca417f85b702dd 0x157602c832300ee 0xaa42ae8aa903e9) (w 0x20222aec1b1055a 0x158e07382f31482 0x5160a2814702bd 0x201c05b80e306b9)) (q (w 0x17ec33d4565929a 0xdf438c45698272 0x1b122b5c6fd0d06 0x15f635e866706fa) (w 0xfdc3d282af0065 0x15ac21687ad07d6 0x87427b84ff0562 0x1574010878c8b0b)))) (q (q (q (w 0x7a437a870f1186 0x1142d180ef041a 0x16144a6807d0252 0x13fc158856b0afa) (w 0x13ec139847509ee 0x10ac0138424808b 0x158c0b144258852 0x23ac0438a9706f2)) (q (w 0x11410e8321033a 0x49c333835082c7 0x434502827f0256 0xd464758227021b) (w 0x1142ac819d0eb1 0x182a27fc21d085a 0x1914328853b09e2 0x13fc179853f073e))) (q (q (w 0x11427b8163081a 0xd420b1c21d085a 0x1d5c0b1802d025e 0x58e022821d0812) (w 0xd460cc80e10d6d 0x89a27fc76f0ab2 0x22c150810d1492 0x53427f842f005a)) (q (w 0x102427b8163088a 0xb602284fb043a 0x47c0b680010469 0x84c2cb85af0b8e) (w 0x6642cc88f3060e 0x6742b286cb0f42 0x1af433386c90d46 0x1114016821d08ea))))) (q (q (q (q (w 0x62c2804509ee 0x198c1288091081d 0x158c3cc88050d52 0xc8c043818d01ce) (w 0x173a086c76f0642 0x47e05b822707ee 0x183c04582a11526 0x11140a68001021a)) (q (w 0x87401684f70b0a 0x16a000c04509f6 0x2bcc20d402d85e6 0x11fa022c0e301ce) (w 0x16e29985310d1a 0x1e841508aa70a45 0x1bb433a86ad0456 0x135c25e408b8e0e))) (q (q (w 0xbdc0fa4163835e 0x297407980ef044a 0x1bf415887970efe 0xf120b6c7130d06) (w 0x167c2fc860111fa 0x1ba20fac2ef05e2 0x103c07180f704da 0x14641d0822f044a)) (q (w 0x87634186fd0a2e 0x6be0d781d70979 0xc8c0d784f902d9 0x1a0c37e818903ea) (w 0x1c2c389845b0a06 0x26ba11ac6c909ea 0xc940fa8191030e 0x1c4c11a845b0642)))) (q (q (q (w 0x1a0c37e850309ea 0x7d636480010e16 0x162427283170899 0xbb4179865d0886) (w 0x289c56d42358d92 0x12c0544235846a 0x49c09484c10036 0xf1411782cd0596)) (q (w 0xbc42cf81490c02 0x114374404b85de 0x103c1688b1906d2 0x97c11785150792) (w 0x55c3008641078a 0x85412d86230d1a 0x6240258323043a 0x116c39086830dfa))) (q (q (w 0xc94109804a808b 0x1c4c22d80450642 0x1c840fa8719046a 0x1bf4341870b0d92) (w 0x15fc05440458002 0x88405d80b904c2 0x12e0a4859706d6 0x2e631283eb1641)) (q (w 0x14f205dc2271409 0x1b440d8435085a 0x10d414a41f5886e 0x93403e881b043b) (w 0x13e4158806f0c26 0x2342110c6670d7a 0x182a11ac61300de 0xcc525815703ea))))))))) (q (q (q (q (q (q (q (q (w 0x96e0ab860a83eb 0x7d617982af03e9 0x97e22d81b10a91 0x195c32a86450ca2) (w 0x183430b825e84c3 0x110c435861d0c36 0xac4105820904c2 0xbc40fa832509f2)) (q (w 0x140c02282f305de 0x7d6110800109ea 0x81c13084870059 0xc8c28184f90562) (w 0x97e19082ad0552 0x13e4158820b06fd 0xabc12f844310d6 0x8840fa83210646))) (q (q (w 0x7d627a80450002 0xd644c485770981 0x13e432182b11582 0x1dbc17782f1086e) (w 0x1c5434386cb0a06 0x1e64117817c8417 0x190c21b865f01ce 0xc8415482af055a)) (q (w 0x1c3438a845b0416 0x427a81f50d96 0x7641c3417d808a 0xaa4156831d1306) (w 0xc9402d8aae83b3 0x1b1433386bd03b2 0x4360804502fa 0x854283405b896e)))) (q (q (q (w 0x7d619083231032 0x184c269806f13c1 0xab418e81571306 0x1af440c82a10552) (w 0x5aa105c1f50cce 0x1fac2da86bb0436 0x14b429986130b4e 0x2abc12e820f0426)) (q (w 0x9410581b5064a 0x1b0c0e385e70722 0x1b140fa82ed00b6 0x11435e86670d82) (w 0x18e202dc00102fa 0x18f431a862903b2 0x4bc0c9420b855e 0x86e32a81938802))) (q (q (w 0x1034322865103b1 0x12dc105821b0326 0x974126861a8417 0x2b6a10dc7070caa) (w 0x12a110c40d0e72 0x1bd431e84970f5e 0x27942af851f0cf6 0x161c3d2852d07d6)) (q (w 0xbb410d82210886 0xc9417882ef05e6 0x103412e825a8437 0x4bc22787a48443) (w 0x82c10d82210886 0x110454b420b85e6 0x14e4050421b805a 0x83410786090436))))) (q (q (q (q (w 0xaa431e8635042a 0x96a050c2ad055e 0x6da12dc659042a 0x734024801b045e) (w 0x2a5c3cc813b03de 0x96a0dbc02d100a 0xc8c05081b70326 0x11425b820b0642)) (q (w 0x28602d800102fa 0x182c2da806f02d5 0x55c2d38811004a 0x1914328845b0bce) (w 0xa8420687730cae 0x292c15782ad0066 0xbbc17982af0066 0x944dc419385e2))) (q (q (w 0x116c2d384770417 0x124439c82130bce 0x1dcc32b86450ca2 0x844025425f881a) (w 0x18f429c87af0c3e 0x186a108c67b0dea 0x84412e81430a72 0xbcc05d825f0886)) (q (w 0x64c19282f105de 0x2ec52582208177 0x204205dc2f30326 0x6bc10685a70416) (w 0x18a431c845b0bce 0x50e31d863d0c6a 0x103c0ad85e70dd9 0x8bc158820302c2)))) (q (q (q (w 0x1dfc09d81a900ca 0xb454b8799036e 0xab4154825b01ce 0x292c19182050642) (w 0xaa415782ad0286 0x2ec19083230332 0x5f4022805b0142 0x97405c405b8002)) (q (w 0x1c343b781d909c2 0x12dc38d86870e02 0x18941e8811c8143 0xabc10a81b70c86) (w 0x12dc05083210646 0x1c6c3658001008a 0x5aa050c17d00b6 0x165c2da8343100e))) (q (q (w 0x1c0415082ad0b4e 0xbc417780250d0e 0xd4c06e40b98d96 0x13844f2868d078e) (w 0x1b2c17780b9064a 0x20442f386870e02 0x1c6c386871508b6 0xab410789e08173)) (q (w 0xc8c0cc8a270552 0x940de80b90642 0x1c5422d85e71022 0x1c04343871b0142) (w 0x114000805b0e1a 0xa9c025402582fa 0xaac1594045831a 0x43432e827301ce)))))) (q (q (q (q (q (w 0x7ac0228641086e 0xc840c681af02da 0x1c4c17a88c108b6 0x1bf4341870b0d92) (w 0x140c01285730002 0x135c2d5404589ea 0x8c43b785cb0af2 0x206415082ad086e)) (q (w 0x12e33386bd0ae6 0xbec26a838101a9 0x1fe42af83070782 0x146404c804b0642) (w 0x1b0c0e3851711e6 0x12e29786670d82 0x1434226848f0b71 0x8142108579099e))) (q (q (w 0xbd429788c10f3a 0x427a80450096 0x295456d4045804a 0x299a025c7190d92) (w 0xe0429a80dd0926 0x116c3d8888102e2 0xc840c6804b0e26 0x1b2438c82f51182)) (q (w 0x12e37e86830e16 0x1dec3c8815b0519 0x227c1f283410742 0xa5c0ce88190196) (w 0x1cbc24883eb0abe 0x16e29786c10d8a 0x295442c821f1389 0x28433d84dc8143)))) (q (q (q (w 0x15cc0db811d0c1e 0xaa41508297031a 0x1e741c484690642 0x14bc17a857903ae) (w 0x1cca050c8c10096 0x116c28b807b0786 0xcc05084d10e0e 0xabc2bc838903ae)) (q (w 0xc843ce818d0552 0x16c17a852f1182 0x9400080450096 0x244112840e804b) (w 0x1d62022c12705aa 0x110c36484371032 0x162433885868097 0x2860fa805b85da))) (q (q (w 0x12e55e804b10bd 0x21ac158806f0c29 0x2e636e866d09f2 0x110c05c85270dc9) (w 0x2af442f804b01ee 0x941ce826c8097 0x99205dc6cb0173 0x2e206ec1dd09ea)) (q (w 0x10bc13a40b981c6 0x2ec07380b90cbe 0x12e012804b01c6 0x28205cc80711a1) (w 0x1b1436586c10026 0x12c01286c90172 0x13f401b40a18002 0xde05c856b0562))))) (q (q (q (q (w 0x1ad42b182330cb9 0x940008037024e 0x186a01bc0a10096 0xfb205dc63902ae) (w 0x55c29c863d055e 0x16c1a7410d864e 0xfac3d2414384ae 0x55c019844d055e)) (q (w 0x2e4009810d0286 0x401288070562 0x43602580a1006e 0x50e35884f10c3d) (w 0x2ea0b0c60f0a09 0x2f4428814300b6 0x4c0b08199024e 0x94000810d0252))) (q (q (w 0x12c05080370172 0x16e0ab88ea806f 0x150c41283cf0f4d 0xac403984fd0e2a) (w 0x1cfc00d8687100e 0x12c05081270dd6 0x1e8a01bc037004a 0x173c55c83eb052e)) (q (w 0x1b0436480a1873a 0x49c05c86c5016e 0x9401b804b0002 0x87c3f182d4821b) (w 0x9941bd815f0d2e 0xcf402e8313054a 0x2dc1ae839d0fde 0x284386405d824e)))) (q (q (q (w 0x49c05c871b016e 0x4086805d0e42 0x17601b804b004a 0x173c36283eb0f45) (w 0x1b24360819d01ba 0x28605b80250002 0x14a425a837304c9 0x10e4058839d03ba)) (q (w 0x158c05e865d0c82 0x12d2058c0b70d6a 0x4241b984c50316 0x994189833d05da) (w 0x173c3f7808d0332 0xe7412381dd06ba 0x9401b80a10162 0x402e8127016e))) (q (q (w 0x128c184408d8096 0x7742e787ef04ca 0x2f432f8643073a 0x23436586b70ac6) (w 0x402e8127016e 0xde01b804b004a 0x1b243748a6915b5 0x1af443582348097)) (q (w 0x15f456d405d8cce 0x236009885f00ba 0xc841578a490c65 0x4c04682f501ee) (w 0xdc02582a510be 0x84c466404b804a 0x13444c184bf041e 0x4c02e82890afa))))))) (q (q (q (q (q (q (w 0x23cc36186c10d7a 0x1aec07a885f0d92 0x104421183aa80bb 0x1cc1b6898b01e2) (w 0x17409381290036 0x433386bb0d86 0x12e012804b006e 0xabc319843710bd)) (q (w 0xbd407b86e90642 0xdc02582f5069e 0x21fc07b884080bb 0x24407d86a680e7) (w 0x49c16a8a41027a 0x230c47580d300e6 0x17401b804b05ea 0x2064217811a8097))) (q (q (w 0x38c13a835d0196 0x9402580370ae6 0xac427e826480bb 0xfa41a6807d01fe) (w 0xed2039c39d0fde 0x1c419480eb1202 0x2dc039407191e6 0x15cc02e81270252)) (q (w 0x40258025006e 0x10cc1bb84b280bb 0xca039c65d002a 0x32c06780730662) (w 0x10141ae83d504ea 0x15e2039c0e3073a 0x1ca046c46b08d2 0x942b9800101ce)))) (q (q (q (w 0xdc02e82f50096 0xf84210857a80e7 0x57c1d282650a5a 0xbd41ce82d5043e) (w 0x94000805d00e6 0x66202ec04b006e 0x15cc13a842f0ede 0x1b24012804b006e)) (q (w 0x49c071805d0d46 0x173c1fb862e80e7 0x9403980b7017a 0x1ce02e86a30096) (w 0xd7406480c50029 0x99404380e30202 0x7742b188351482 0x23ac17a8321048e))) (q (q (w 0x17403982f50642 0x401280370096 0x962108a00802b 0x1b2a01bc01308ad) (w 0x12e309862f02ae 0x294202ec5a30775 0xad411c407380f2 0x2861fc8110810f)) (q (w 0x1702058c2b70a25 0xd3c0c682170686 0xbd446088c302c6 0x19ec387871b08b6) (w 0x87c16685108173 0x2dc49583a10a3a 0x1c32062c12b0252 0xbc411440c983ce))))) (q (q (q (q (w 0x132c51380f300ee 0x24fa069c3d70986 0xd0c37a803f0356 0x1cc2398807041a) (w 0x207434b858280e7 0x146428e852d0742 0x19e451e868681bb 0x96207dc13b027e)) (q (w 0xd22080c39d032a 0x1dc141828104a2 0x9a2023c04702ca 0x253c02681cd0152) (w 0x2fc06081250f36 0x49c023812a809b 0x49c4068ab2808f 0x4361fb82268213))) (q (q (w 0x1492088c3b70081 0x130208dc4610492 0x49628e83a113f2 0xac209ec1c30561) (w 0x5cc158413f82f2 0x58e0e082b082c3 0xac20b5c2010561 0x7f4158416d83fe)) (q (w 0x5ce0f5818082e3 0xac20bcc45f0561 0x2584158417d887a 0x62e4b382b08303) (w 0xac20c6c96b0561 0x7ac3db419393d2 0x21604282b0833b 0x1f2a0a0c1410561)))) (q (q (q (w 0x5ec15841ab83d6 0x6be1b382b082f7 0xac20dbc3750561 0xe2c15840818102) (w 0x69e0d382b0837b 0xac2074c1eb01d1 0x2c415841c1864e 0x5560aa82b08163)) (q (w 0x15c42b687771339 0x1cd4024848a8387 0x75e33386c1129e 0x76623584650a31) (w 0x2f412680550ae9 0xe7c2b9804b0c26 0x1bc02541e78d8a 0x12e33386bd098e))) (q (q (w 0x70e14b83f50385 0x50a0f5c0150e72 0x19ec01f828300de 0x12c11581d903d6) (w 0x2b6c2b981eb84e6 0xf5c14c81d683eb 0x1b140da820d144e 0x1ce41f641b58d7a)) (q (w 0x13640d182970886 0x7d41df87c7063e 0x15ba0d1c01515b6 0xe8423d851b091e) (w 0x2dc1f383e50682 0x5940ebc3fd0506 0x215414b870d0c86 0x7d6115873914aa)))))) (q (q (q (q (q (w 0x184a0fec13106c9 0xc8c31782150266 0x91458d876f123a 0x7fe00a81a30d8a) (w 0x43410a8b210c49 0x158c29d843f0cbe 0x7641ca86870e36 0x68c25b81ff0456)) (q (w 0x7d433d807283ff 0x7fc0da81a304e6 0xda039c4b7002a 0x47c4a64037821a) (w 0x4bc3b78878821b 0x253411380370266 0x1cc0d18adb021a 0xe3c48e403789ea))) (q (q (w 0x63a039c643053e 0x13ec01b410d8142 0x61c09c84ec806f 0xc9449f82f105de) (w 0x47e11581d90642 0xf617a803d0e89 0x4ce31984370c9d 0x1c2a09cc3fd0221)) (q (w 0x79c00a408b8116 0x68e18189c2830f 0xc8c14c820f1199 0x1ffc02881a30642) (w 0xf5c0c386cb14c6 0x1b040e386c30d8a 0x89a028c0370d7a 0x14ec32b817507a2)))) (q (q (q (w 0x1c1a0bac563087e 0x70c04541a385b2 0x8ac139845b023e 0x47e1fa85448117) (w 0x5d633c81750e1d 0xe84296811f0029 0x5d4045851d0a32 0xdc028822b03b2)) (q (w 0x78c18e893e80a3 0x22e1158a5d02ca 0x47e2b981eb00a1 0x1e7c3ff839709dd) (w 0x1b0c36286cb02ca 0x14401b86c1038e 0x7d40a64175823e 0x14401b82730e1e))) (q (q (w 0x3220dac175023e 0x32611581b10116 0x14408f8175036a 0x164208fcad100a3) (w 0x18bc21b875f0ede 0x5d63658297053e 0x3ec52a80d30e29 0x1c3a07dc22b03b2)) (q (w 0x47a001c71b0006 0x4ec2b4404b8096 0xbc406985ac8363 0xf5c39c8a270532) (w 0x8ac0ec85730aae 0xbc44a080dc81a7 0x3cc077828905de 0x130c52e844314b2))))) (q (q (q (q (w 0x34c38783ff1562 0x11d42b9804b0456 0xdc0d880510002 0x15f408f4001823e) (w 0x76407d80028097 0x6c4000804b0456 0x46a000c037023e 0xdc139846104c6)) (q (w 0x540bc80038002 0x9941fa801c8097 0x5d412e40038006 0x1b14268824d0c26) (w 0x1dbc01b86cb0d86 0x199c00a855708da 0x1b0c00086c50d7a 0x7602586cb006e))) (q (q (w 0xa7403b80bf05fd 0x132c0b280470532 0x199c3608739144e 0x1052023c20d0d7a) (w 0x1ce45138299060e 0x11c23a8aa7041a 0x740c386cb09a2 0xdc36186670002)) (q (w 0x1914275401d8d8a 0x197c32b86590ca2 0x740008563086e 0xdc02580150aae) (w 0x18f431484ea808f 0xbd4196808d0c76 0x155c023805180e6 0x400e804b002a)))) (q (q (q (w 0x40014047806e 0x197a001c015006e 0x195c32c865109d6 0x12c21b80508097) (w 0x400181b10ac6 0x155c01b8047003a 0x88c1854001802a 0x7646880008007)) (q (w 0x9f40ea82090005 0x1cd2001c321064a 0x102a023c1ad040e 0xc8419280030602) (w 0x428181c70746 0x1af433385570ae6 0x1b0400a804702ca 0x18ea025c0370d86))) (q (q (w 0x8ac0b2808b03ae 0x72028c29f052e 0x14e43b9404b8096 0xb140b283210c36) (w 0x12e025893f003a 0xa5c00083f50ed5 0x46a025c0150096 0x12c08c846104ce)) (q (w 0x401b827304ca 0x12e00084f7002a 0x9fa033c06709c5 0x5a4054833f045a) (w 0x5242cb85f314ae 0xc8418183070f66 0x1464296875e8117 0xc94181840a811b)))))))) (q (q (q (q (q (q (q (w 0xa7453240d38642 0x1c14028803c81bb 0x29ec033808a807b 0x1dbc1b281310c26) (w 0x199c00085030642 0x1b2c01b86c30d7a 0x14600a85570096 0xde408482770119)) (q (w 0x10dc32588650d76 0x14414b829f0c5e 0xdc0e386c3002a 0x14602586cb0d82) (w 0x32438a803d0299 0xdc025827300a2 0x1a4309401d803a 0xd9421b8131044e))) (q (q (w 0x12c00e83210ede 0x94226403d802a 0x10dc203875f0ede 0xf414b829f0c5e) (w 0x9602586cb002a 0xf603984370cbd 0x74132827303b9 0x290407b8133006e)) (q (w 0xf417a832d1186 0x76012804b0ac6 0x2012c7b301f9 0x112000c01d09ee) (w 0x94410d401d8312 0xb5419081cd0426 0x39c179802d0646 0x2b6c1a5818c805b)))) (q (q (q (w 0xe7455c892b08a6 0xbcc22d801c806f 0x192401680e71012 0x198c354860f0d5a) (w 0xf6200ec0010d46 0xdbc20183ad00aa 0x10b4587403d87ea 0x93432588290842)) (q (w 0x203456d86130d86 0x74058803d016e 0xb432b4045802a 0x76c4db402d8de2) (w 0x9344148421085a 0x10bc084404b87ea 0x2dc022804b1052 0x5400e80b1007a))) (q (q (w 0x2654221802c807b 0x56c56d88290bc6 0x14841d883d90682 0xdbc20183cd07ce) (w 0x740aa83f50162 0xf62016c03d002a 0x15d43eb850f133a 0x2184414404587ea)) (q (w 0xb405b80cd008a 0xb601e8015003a 0xd3c30d824d0ee5 0xb439886c110a2) (w 0x2e200ec01d007a 0x20a403c806d085a 0x1c1c3628155018a 0x43588adb0346))))) (q (q (q (q (w 0x1cea016c01d002a 0xa240e0834f03fa 0x7435886c5005a 0x91a00ec0150002) (w 0xa1c22340018002 0xe740ca815f133a 0x540bc83f5006e 0xa3a000c01d0002)) (q (w 0x126400a402d827e 0x15f2000c001003a 0x7f43d7807d00b2 0xdf200ec0150002) (w 0xde0d8820d0a16 0x6000801d07fe 0x18f200ec1e10e71 0x2b44000403d855e))) (q (q (w 0x220a01bc0370003 0xdc03e83ff03fa 0xa4a000c001002a 0x201bc0c7027e) (w 0x2344000404589ee 0x14625584508097 0x20a40c781170886 0x14202ac3f50002)) (q (w 0x4226818f085a 0x15440d400187ea 0x14600a804b00fa 0xdbc02880010739) (w 0x12c00a894d016e 0xaa41ee4001808a 0x1161648000802b 0x151a025c54f12e5)))) (q (q (q (w 0xc1426083830602 0x68c34d85d70332 0x1c1c38c86590e1e 0x1c82028c6b10cf6) (w 0x117202ac70b14c6 0x1c4c38a83850f1e 0x15438c40598d5e 0x5f42ea896880ab)) (q (w 0x19e000890305d6 0x2034c45b0e19 0x8f4000406d846e 0x1e611f800080e7) (w 0x2045c30f0001 0x714000408d861a 0x2e609e80008163 0x2062c3a70001))) (q (q (w 0x41400040c7820e 0x39e08180008193 0x2077c2e10001 0xb8c00040f385ba) (w 0x3ee173800081ef 0x207ec2e90001 0xc54000410385ca 0x41e1758000820b)) (q (w 0x8c2084c0450371 0x90c0004117808a 0x46e0dd80008233 0x208fc1630001) (w 0xb6c00041318482 0x4f618880008267 0x20a6c2df0001 0x22ac000415587c6)))))) (q (q (q (q (q (w 0x5a6489800082c7 0x9aa0bac17d0001 0x114451417d808a 0x6261a38000830f) (w 0x20dac82f0001 0xd5c000402f805e 0x6ee46e80008373 0x3e20e0c0450615)) (q (w 0x67400040f9808a 0x70e4158000833b 0x20e2c8cf0001 0x50400041c78a82) (w 0x73626f80008283 0x20eac4310001 0x5ec00041ab8356 0x75e2a9800082f7))) (q (q (w 0x20edc4890001 0x65c000419f833e 0x7762b38000832f 0x2029c0530001) (w 0x6bc00041e38b8a 0x79e022849e835f 0x20dbc1b70001 0x6f400040818102)) (q (w 0x69e0d38000837b 0x20f5c46f0001 0x1400041f595a6 0x360068000800b) (w 0x20ffc4170001 0x1140e940098012 0x63a7800083a7 0x132100c0450919)))) (q (q (q (w 0x114001404d808a 0x24c0ef851c8007 0x12a2022c0bf0122 0xe74167843b01fe) (w 0x15541f88afc8407 0x10ec241839d0406 0x21a443884ba8407 0xadc40b819e8417)) (q (w 0x84626d819e841f 0x77c35b89df0a2d 0x60e0c1870a8427 0x60c2978ad70e19) (w 0x85e17680f6842b 0x1ce09980730671 0x86e1a881990d61 0x8863568a630d6d))) (q (q (w 0x8963568ae50d4d 0x8a63838ae50dc9 0x8ae0b4804b01ed 0x8be1f285c30779) (w 0x209422d80f103a5 0x3c6091870d0e2a 0x1608d80050379 0xdb422d849b03a5)) (q (w 0x23409e83fa83a7 0xedc4b4408d83aa 0x19a09ec0b9037a 0x7560ba813d15b6) (w 0x17e216805f0835 0x87c092879100d1 0x15410d82ed0206 0xeb402f88d100b2))))) (q (q (q (q (w 0x6a405c89690742 0x5d40ea800b03ba 0x10a41d9841880ab 0x9940da81ae80d3) (w 0x9b4013803107be 0x9e034839d04ea 0x4cc19c403180aa 0x35c02d832080ab)) (q (w 0x40c034c2ed00b7 0x2344007807301af 0x1ce08d8adb037a 0x15cc00080d700a1) (w 0x4295804a8003 0x2b6c039800b11a2 0x1b8a000c11b0352 0x12e37086eb14c6))) (q (q (w 0x1b92028cae50735 0x144114404b8096 0x6a402580590bb2 0xc400088d115b6) (w 0x3e034800e8003 0x14600081dd01f6 0x86c039c2ed01f5 0x20456d805100b2)) (q (w 0x21ca000c8d10002 0x3c0de40518326 0x1e40dd400f834e 0xb0c01c813480b3) (w 0xfdc25884490166 0x26a440f83330726 0x24034874b0b12 0x58408f800b0026)))) (q (q (q (w 0xfec01880b9001e 0x5c408d800100b2 0x1a9c02886b68017 0xe60f181bc801f) (w 0x4cc028c8af05f9 0x23ac113827e80b3 0x40c10f800f0146 0x2407f83af00b2)) (q (w 0x2c01c81a90026 0xc400080b904ca 0x16c004400b91a2 0x219435b400f85da) (w 0x1a9c30786af0c92 0x3ec17681990073 0x2040188adb001e 0x2344000800b01f6))) (q (q (w 0x1abc11086b08003 0xcc43a81828017 0xfac2fa83f70a2e 0x76c34b881f0742) (w 0x10b44b985890a5a 0x1874531861a801f 0xde4018cad90c3e 0x4a40938851044e)) (q (w 0x2344007c00f0016 0x53408d81a901c6 0x9ba051c0b90002 0x89435740a5814a) (w 0x2940a780de8167 0x1fc19c815704e2 0x26ca052c3f712e6 0xfdc1268695153a))))))) (q (w 0x294428803101af 0x2cc11380b70252 0x28c46880e3024e 0x6a405c811b029a) (w 0xa38002 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019163640152110),(1,2515303547287054543458491374518300),(2,1121496924006006830),(3,1805962143481282566),(4,16107061360),(5,623994323983120690773282439210),(6,136901479989383),(7,337599989572097869100042298336592880025626),(8,98967590600871),(9,14832844914),(10,307045703770550163687250190370),(12,139103993290969),(14,824256599484669999),(15,20605366676720917908702815054700265506),(18,2535578530763325079249585648762914),(19,9150621008881091756078),(21,119856365101171),(22,828762948696596526),(23,828762948294205575),(24,5111761502069724527677943096410127),(25,1245208),(27,828762947018874926),(28,1135035763589038134),(29,7416383830889780576391),(30,1080947481573720121),(31,8855473083357954695207),(32,118761349914771),(33,1080984316354281584),(34,8634112154473641205779),(35,481941788668846125),(37,623994323983120710564492034090),(38,32040334496790677607899159),(39,58830448975883),(40,76171477238712274647400562),(41,16980041901),(42,5132063720527541229725601855004787),(43,16980312178),(44,76171477238712274647343218),(45,1139547057381318716),(46,54978802999310),(47,76473708662090733341327475),(51,70730240941108692509417518),(52,1139547057851646065),(53,264949393471234821048244518918),(54,12282405043),(55,54978735783953),(56,309521583516948913874618408966),(57,11409768509),(58,1117024664419745839),(60,12148170866),(61,544999333499256905),(63,626472622134709627167687671923),(64,9150620981943056924718),(66,6752310065730753216558),(67,136901480063123),(69,16980091061),(70,986392234525261981),(77,65289816507440175504367752),(78,100617259810842),(80,1135044011469906035),(81,9150620988541267501102),(84,1823976541990764550),(85,10183021592041931055122),(86,1841990940500246534),(87,75263602079690012673384598),(88,15771984011),(93,1139537156407230480),(97,16321753051493542756696070),(98,98415552807026),(99,14698111115),(100,14698111123),(104,14631501938),(105,170161124152290926953622041072106723393570),(106,563016481593196636),(107,8486484143847580549265),(109,7969808679346279465096),(110,163354147403327258089405351697026803613730),(112,4612231017211802509372),(115,14698127515),(116,72544035498868365467181078),(117,1751918947952836614),(118,139104395567159),(119,12013887643),(120,5111746645579884471570256844144646),(121,12685041819),(123,12617924778),(124,27202085446041802861789190),(125,12617859226),(126,103366039781530),(128,136904701599858),(129,12617924762),(130,16980091037),(131,11946770586),(132,1342130966025822218),(134,1135044011470143603),(136,120411020009619),(138,1824007879146037254),(139,1378131176279400466),(140,12282388594),(141,11611234350),(142,9298276037809067155484),(143,11476754478),(145,745483),(152,12282388627),(155,80273610948643),(156,136903895752851),(158,8080444104492721422382),(159,100616522227758),(160,828762946817572910),(161,9335133465270676545552),(162,986368592005087346),(163,124804368777350),(164,14905419600110310195234),(165,9298275986130812846194),(168,517944196267687955),(170,100616455241842),(172,56628540203050),(175,124259512238194),(177,129207382007947),(180,12617859219),(181,11476787246),(182,11476983854),(183,10847144912192706764806),(184,11879669806),(185,1035920284480225327),(186,819739803905843246),(188,1859630),(189,131953677172782),(190,1697298636805591089158),(191,981884784794320943),(192,115458788343854),(193,9150639029324633497699),(195,168229104672791),(196,100617327837352),(197,55919534564746432043073582),(198,100617260425262),(199,16711991496),(202,16711901389),(203,100615649935474),(204,8120664119),(205,1080992019110232231),(206,126456119320623),(207,136901547188390),(209,8855491124144945102947),(210,972892980448223384),(213,9335106444225487724591),(216,16106512419),(218,129207314825355),(219,139099831689262),(220,1040432681274671254),(221,139100369076378),(222,94018043166766),(223,117108257243250),(224,307039355139001662269479469084),(225,12349530259),(226,12282282131),(227,100616723710066),(228,16979853469),(230,846776797584769139),(233,34760565381073155102228490),(235,103366375194738),(236,7718346802),(238,819748601005752435),(239,8634112154473641828406),(240,100617260679225),(241,15167807602),(243,16322417255883433553510406),(244,1135039055814598703),(245,136901480063111),(250,100617327558790),(254,16711393425),(255,1139542659805020272),(256,1378131176212078610),(257,76171477274748770261057650),(261,765703199876562970),(263,136901479964718),(264,623997044287575753677516202099),(265,623996741834759920031632080950),(266,76171477274750962438660195),(267,11946770493),(268,136349106503695),(270,1139547061341610099),(275,10200997911),(277,626470204061502300142557282419),(279,5132066196407472397690687641010291),(285,1139534962821079154),(290,2039968),(291,120408737988662),(293,9335043393282626437235),(294,1286289),(298,15053083657681976754216),(302,7583760401),(306,15705358563),(311,1103501769634365555),(314,120960977158258),(325,124258908258418),(348,3691372569),(349,1625818158386462726),(350,1121498023584948377),(351,14228750536),(352,1116994424628740273),(355,16980353224),(361,824185123242172430),(363,5534568219797096955942),(379,255045873156951779398740230154),(380,9298276030114096889970),(395,1777868),(396,1121530463741853896),(397,127008089776263),(404,1823983689890152463),(405,126458535780506),(411,121510733349021),(412,626472622134709627167352127603),(413,98968060395688),(415,1751930493898776586),(430,120406859235442),(433,9335174029561080242357),(439,16711827606),(444,14698094737),(446,62129118240802),(460,8633724806970925957134),(462,14698569842),(465,168799994745476685738199031603118953824290),(468,1522266157712302098),(476,14161174642),(477,450386354170511374),(485,120960775856281),(486,8486484141098331586675),(489,134704335839346),(493,8043591158639566749851),(503,981903480251269235),(505,124259109585010),(509,98967590625448),(526,4243233079294842822703),(527,247604632505755320172889169930),(530,127008425861234),(531,14832853192),(547,136904768585912),(549,2028471242300489109506482273075206),(552,9298280537015010918515),(554,16711778464),(556,3758530611),(561,1062978718233084019),(568,30239791308823),(569,12214206511),(576,120411019862130),(586,8486326530504804843567),(588,16711893106),(590,13282160193960348811304),(592,1135033560404377661),(594,1135041808352469107),(595,9335169523759611019379),(612,828762946549137542),(613,508961736628649998),(614,14315231909132372639788),(622,277331515939561726010775109666),(627,76171477301709337948520504),(628,8855085728705661911054),(633,1135039063399309484),(640,9335169494068232380431),(644,1139547061341495411),(647,119860928594035),(660,120960977551474),(677,13490135175),(678,9335174029561348718773),(680,1135041810433212531),(685,9298280537012527595635),(704,1121516714007257202),(714,75264229273503114548084790),(721,3154403342),(727,3186983),(729,3186987),(737,9335174029561080512725),(739,3186995),(740,120406792003698),(745,80273610948709),(747,517973337956999210),(750,3187027),(751,3318099),(754,1035926881885814886),(759,1080944184179867760),(762,119309226369078),(770,1139543212446818480),(775,12215099446),(823,1080962878159519856),(841,3691200537),(845,544992186337779753),(924,7583760431),(929,66524144877606),(934,136905372278937),(937,8389066805),(956,1135035759427665981),(968,563016481592983602),(969,1548344),(973,463901001343385614),(974,563016481593065532),(976,8120623152),(982,16980336856),(1018,851278746333962378),(1020,563016481593032760),(1021,1053963273782313164),(1022,8389066781),(1027,385050),(1030,180241),(1035,100616656707630),(1044,2040028),(1052,136904634417352),(1055,118760746180743),(1082,544999332492271641),(1083,1237018),(1085,139104597278776),(1089,1080943082922696718),(1090,7583686698),(1122,123314861323729655803740198),(1128,1974318),(1129,1121523865061089449),(1139,13288808598),(1145,8389599285),(1146,14315123789751940145186),(1152,14905419600110645796898),(1157,7416487435122425118868),(1189,129207314784410),(1190,385046),(1191,463901001410535438),(1204,1053962723422060682),(1226,517972787932479526),(1233,136903292166328),(1239,517972787999858726),(1250,101167352135833),(1263,9150404784419448447030),(1294,9150620988537844391975),(1297,4966629423),(1299,7583793199),(1323,108807751488354105707266086),(1335,101167352037399),(1339,66524144853009),(1349,1080983767806246939),(1358,119857237680263),(1359,1135039057962139695),(1377,1269807),(1382,131957100691503),(1384,1892398),(1389,1925166),(1403,136903896227995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563551 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x140202dc05b0d61 0x16c09481270332 0xbb4468800101c6 0x324216824b01ee) (w 0x862052c0010146 0xde4059c2ed0332 0x1ac205cc129044e 0x1ad435786b701c2)) (q (w 0x2e617680b901bf 0x44c08786930155 0x16840e781d101be 0x4ec02480eb02fa) (w 0x7340a9824f001e 0x49c022801b0172 0x28c56d80e30252 0x407380a5023a))) (q (q (w 0x66402d400f91a2 0x49c094850105da 0x407181b70456 0xf9200dcadb0146) (w 0x35c05981690a1e 0x4a405b822707ee 0x40718039024e 0x6c0078adb0146)) (q (w 0xe343fd400f91a2 0x1fd421685890a52 0x39c1ce815f0406 0x3c56d8265018e) (w 0x36c17c401b8002 0x239c09780290392 0x49c05b822707ee 0x78c08581bd0c1e)))) (q (q (q (w 0x3c077811f01c6 0x2b6c000801b04ca 0x12603480f68053 0xfdc30788750065) (w 0x6041f28a9d07d6 0x3cc2c3852d07a6 0x2400985010092 0x49c05b812911a2)) (q (w 0x14407b400981c6 0x242c160818a8093 0xf2c54e80b5069a 0x239c0df804900f2) (w 0x2401c822707ee 0x49c09480b700ca 0x4c014800101c6 0x2b6c13281e30036))) (q (q (w 0x268c41c4001801e 0xfd42404009873a 0x109c2a5813c801f 0x19c0ba8407089a) (w 0x5c401d401395b6 0x20340328031027a 0x109c00982270256 0x18c0d4842d0016)) (q (w 0x10ac033811b085e 0x2b6c0ba83f5089a 0xf92005c8d10002 0x49c1fa80b715ee) (w 0x2e005800101c6 0x18c15e80830269 0xd7c1b084430ae2 0x63c41482450666))))) (q (q (q (q (w 0x170c0b5817107de 0x2c00081b707ea 0x29c1b7401382ea 0x4c0ee8107013e) (w 0xd7c1f740138002 0x63c414833508a2 0x4009801b87ea 0x21dc11740138016)) (q (w 0x2c00080e307ea 0x2c000801b0026 0x3640d2400b91a2 0xd740af800908aa) (w 0x261fa8195073a 0x4e000800b02f2 0x104c145800f0189 0x4c0638179089a))) (q (q (w 0x41fa80010016 0x6000800b0932 0xca005c1a901f5 0xc8414b82af138a) (w 0x41a007c0fd05da 0x85428d40138312 0x6341d0821f0a3a 0x47c09e805f12d2)) (q (w 0x9e00080270656 0x205c1b0808d0135 0xfdc4738293069a 0xabc01980370196) (w 0x3ec1768321052e 0x419580270102 0x15408c402795b6 0x784190402980da)))) (q (q (q (w 0xbb41fd8039902e 0x401481030376 0xe62014c11b15b6 0x4741a0824d0062) (w 0x6843fe825d006a 0x3c40c48141052e 0x4fc015818d019e 0x2b6c025817b002e)) (q (w 0xb5c30d402b8002 0x74c25040318c46 0x974018824d0ef2 0x3340ad82970642) (w 0x6f404481c50386 0x2b6c02581230056 0x46c0d4802702f6 0xae0008029023e))) (q (q (w 0x4640eb83f300b1 0x2b6c13280010056 0x32c1e640298052 0xa5c1578033006e) (w 0xc603983208057 0x20400781310056 0x40138029038e 0x1404383fa801f)) (q (w 0x16000820f0236 0xc2009c0530025 0x4c0838211052e 0x3c1078005038e) (w 0x212002c8d10002 0x3bc08f800102da 0xb4264400f800a 0x3dc1768321052e)))))) (q (q (q (q (q (w 0x31c0648001001e 0x3cc19c4013800a 0x14c009802780da 0x4e0008adb000a) (w 0x414009803907b5 0x9c07b82ed0116 0x14c56d800f000a 0x21dc0aa40138002)) (q (w 0x9c40b8010804f 0x99402980130476 0x2b6c000800501c6 0x38c10b809c8023) (w 0x4e000800f000a 0x82c14b8a6f024d 0xf32014c13f004f 0x2dc01481f5018e))) (q (q (w 0x4c400780e3024e 0xa60008013000a 0xa408c83f30091 0x2b6c13280010022) (w 0x9a008c8d1001e 0xa14002800f01c6 0x83c0c480530422 0x4c00080110232)) (q (w 0x1d4000cad111a2 0x4ac0268128800b 0x12dc008c07d001f 0x2c44280008027) (w 0x4005ca2705da 0x1ac433d8010804f 0x12dc01380010e0e 0x304180806a8023)))) (q (q (q (w 0x3a41908209008a 0x11c1d18003064a 0x68c3878995003e 0x1ac4383803f0022) (w 0x15cc013867b0dea 0xe00285570002 0x46111829904f9 0x34a009c67b0025)) (q (w 0x68c387804701ba 0x1c6c01f80110026 0x19ec37a86b10e0e 0x155c00080030016) (w 0x1627a8003800a 0x7c409580bd0175 0x28740b28a770f42 0x119c035400b8002))) (q (q (w 0x1140608209135e 0x44095894f001e 0x60c1d140138276 0xc8c3d081cf0dfa) (w 0x4ec00981ef064a 0x7ea013c50302b2 0x2404060806b0652 0x1e840c28281045a)) (q (w 0x1c142f282a10e86 0x9c33a86ed0e16 0x15cc076800b0022 0x54190400b8002) (w 0xe0c25382ed0646 0x15cc2eb84c1099e 0x7cc0f6805c802b 0x172c10085188053))))) (q (q (q (q (w 0x1ac00380c30a66 0x4ac02280230057 0x1abc0d9866303de 0xa423c849708fa) (w 0x11cc35681df0d52 0x77c35a86af002a 0x400586630d5a 0x4a005c003000a)) (q (w 0x4e0b2815900fa 0xae400ac74d0c71 0x4e07680130bca 0x59c1c180eb0999) (w 0xa60fd85d70982 0x265452b83450575 0x824103802903da 0x1f4239808f009e))) (q (q (w 0x77c3578807129a 0x140c00986630d5a 0x2c27a85570ae6 0x3a005c0030002) (w 0xd6c012400f8b46 0xa840cc855f0ac2 0x88c14d827c8027 0x1a6c2338148804b)) (q (w 0x6b422d841d0152 0x3c02280c10366 0x9409585a30f36 0xb6000807d02ca) (w 0x6440d980ad1189 0x253c3cd80450182 0xc60b284790256 0x1a0c0c1871300fa)))) (q (q (q (w 0xb60008503005a 0x17c42ee81150751 0xf041ad849d0bda 0x9ec3fc855f0a36) (w 0x304297815d04f2 0xa8c0c8855e8067 0x940fc81fb00d6 0x4a402280c10066)) (q (w 0x1c1437686750256 0x1c2c386807d0a5e 0x962818001005a 0x1e742bc83890895) (w 0xb604c81e704a6 0xb40b380231329 0x14640958129009e 0x1abc03e802d80f6))) (q (q (w 0x1adc0ef86b513be 0x198c35486ad0426 0xc0008005004a 0x2f400a40338016) (w 0x116c01840158256 0x140c03e85a3001e 0xc6000800f8aae 0x45409083370dc1)) (q (w 0x1284480812d00c2 0xc9430d82ed0606 0x15b414b806f0642 0x2841fe83e50aa2) (w 0x2dc06080bd0c72 0x5409581290bca 0x1c3437686750002 0x14000807d0062))))))) (q (q (q (q (q (q (w 0x5600180330016 0x14dc28c818708b1 0x172c35481cb05ee 0x1e3318167000e) (w 0xd540c880ad04a9 0x26544d781f90046 0x1743a98900806b 0x2a42ca8571052e)) (q (w 0x13c01a8167000e 0x140c0958129008a 0x1adc35486630aae 0x1abc0ef86ad0bea) (w 0xcc00a84f500fa 0x1e00180010016 0x107a005c0bf02a1 0x4ac0d681b302ba))) (q (q (w 0x5603e81f703f2 0x1bb433a824f0002 0x195409680ae8067 0xcfc31c80e507fa) (w 0x4ac09480b7017a 0x2c19440378cea 0x186c01b800b83e2 0xcc037890111ea)) (q (w 0xc003824f004a 0x1c1437686750002 0x93c00a4033800a 0x66200ac6ed0cea) (w 0xcfc38580e50382 0x2c0958129006e 0x23d410482070c36 0x15cc00a806f1202)))) (q (q (q (w 0x19d437687050066 0x40028007049e 0xc00780248017 0x3e000800b000a) (w 0x3c2b98031004d 0x14001800b02ca 0x11417b400b8002 0x7e409581b3035a)) (q (w 0x81c17b400f83ee 0x140c1278557006a 0xb200ac6a90cc6 0x5435a821313be) (w 0x4a40078045009e 0x93c35b807d0256 0x77c35686a90cc6 0x1f400740158d5e))) (q (q (w 0x1abc35686a9049e 0xbdc011847c801f 0x4a4022804f0152 0x7c23e40258256) (w 0x240401281f103de 0x542b9800f040e 0x1aa435681df0d5e 0xc002800b0cc6)) (q (w 0x2b0c003824f0002 0x14bc00940038002 0x1e03e8000800b 0x83400886f51201) (w 0x7ec0fc81b30152 0x168c09580c1017e 0x1ce40a1400b8002 0x9ec13c81d900de))))) (q (q (q (q (w 0x409585a30016 0x1c3c37884ca8017 0x13dc00085a30016 0x3e23881f88017) (w 0x1e00180070015 0x132a005c4f70005 0x1ac400086a90cc6 0x1f4003800b0023)) (q (w 0x1e00184fb0002 0x2e1bb80b108c5 0x1c62009c4fb0005 0x8240d886f5000a) (w 0x1623981e9041a 0x5638084cb0e35 0x3e447a82990ff9 0x288c1b8836d067e))) (q (q (w 0x18f41fe83e70682 0x3c10686f50e1e 0x2f405f80b70b46 0x4ac00a81290182) (w 0x400380130b46 0x12007c00100fa 0xc007800108ea 0x1ac0fd4005800e)) (q (w 0xc27b8004800f 0x1f427b8010800b 0xe00280030002 0x2c07d81e509e5) (w 0x160b180c70162 0x2e15b8177033d 0x3e03e82d31299 0x12bc0cd4011841a)))) (q (q (q (w 0x4e15b88d3033e 0x5cc337833b0039 0x4c1b18053001a 0xc62009c00107ea) (w 0xfd40f5883f094a 0x4dc1be85ee802b 0x6c00280150ba6 0x4e000819d0026)) (q (w 0x2a2a00ac0190f59 0x1f44418129049a 0xc00080150022 0x6e00880008033) (w 0xcac18b883f057d 0x10c09480e31296 0x64002801b00fa 0x16000800309f6))) (q (q (w 0x24041e680170229 0x4a41dd88f3016e 0x1c6c38c86e50256 0x1400886f500fa) (w 0x67400980190362 0x1627d80010006 0xa009c02f0525 0x19ba008c0010022)) (q (w 0x5e02981ff0a9a 0xa44242806d0ab5 0x7f454f8297033e 0x409584e9016e) (w 0x2c00b867b0dea 0xa5c3c9807e8017 0x139a00bc0530372 0xf941f583f7007a)))))) (q (q (q (q (q (w 0x45c3c883a10e32 0x1c6c47988f50b8e 0x201c05b808f002e 0x2c38c83bb0256) (w 0x19ec37a800104e6 0x5e01685168017 0x4403e800b1599 0x1600280010006)) (q (w 0x7b401a400b89ee 0x23c22d804f0052 0x181422340118b46 0x1b419d82b7095a) (w 0x253410280b7092a 0x14c0068001001e 0x3600580050006 0x23d42d7816f000d))) (q (q (w 0x3408640078412 0x1462006c0050016 0x45c51181fb0972 0x1c2e380230042) (w 0x4240fd400791ea 0x1f42d18006801f 0x25c04a8790800f 0x49c095807700e2)) (q (w 0x244049851a8033 0x7627a80048037 0x1c2c1dd82070021 0x201c4a686fd0e26) (w 0x21ea008c07d0b46 0x20fc14b826f058e 0xc5c1e6801307ca 0x6ac284821d00a6)))) (q (q (q (w 0x201c071894d016e 0xd1401540138002 0x13c01481ed132a 0xeec22d82070412) (w 0x4c38687010e2a 0x201c2d1808f0022 0x140c139807d129a 0x14001801d0002)) (q (w 0x352008c00d0016 0xea419783c309ba 0x177c2e381170f22 0x81c104890111ea) (w 0x4e47985a30776 0x23d417b85b3001d 0x3e2d183bb040e 0x4a400780f50025))) (q (q (w 0x3e00c801b11e6 0x173428c81870641 0xbdc05485370606 0x13c103803502ce) (w 0x1c4c38581830776 0x23c03e85a30dfa 0xeea009c94d100e 0x168c3768705000e)) (q (w 0x2534403808f00fa 0x3c22d8016800f 0x79a007c52f0b46 0x7644d7804f02ce) (w 0x3c23384650de2 0x4c29788f3000e 0x253440385a3011e 0x2c00884f500fa))))) (q (q (q (w 0xc1398001001a 0x65a001c0050a06 0x253409480b701c6 0x403e80030002) (w 0x1e4a68000800b 0x2e307824702fd 0x40058227000d 0x1262000c0050006)) (q (w 0x109413a40078006 0x6d40a2400b8006 0x42c0839d0272 0x52a006c0070006) (w 0xfdc1ce8111036a 0x5400080030b92 0xfdc068400d801a 0x34007c0010006))) (q (q (w 0x41dc8040801b 0x31c00440118006 0xc1fb80568013 0xc08040138002) (w 0x31c0a34015800e 0x80c18d80110016 0x34000800307ee 0xc06880150026)) (q (w 0x312005c00107ee 0x42c0815f0012 0x3400582650006 0xc1014001800e) (w 0x400682650026 0x2800f0016 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h39 h40 h55 h59 h61 h64 h79 h95 h96 h97 h103 h107 h112 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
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
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2563551 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u119 Z1171 119),(R u112 Z2262 112),Z3849⟩,⟨Z332,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2623,Z4012⟩,⟨Z653,(R u32 Z1512 32),(R u119 (R Z2855 u103 103) 119),Z4151⟩,⟨Z966,(R u34 Z1910 34),Z3222,Z966⟩⟩,⟨⟨(R u1 Z102 1),Z1236,Z2329,Z3915⟩,⟨(R u65 Z447 65),(R u32 Z1401 32),Z2673,Z4033⟩,⟨Z721,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2948,Z4167⟩,⟨(R u82 Z1010 82),Z2064,Z3412,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1273,(R u112 Z2370 112),Z3938⟩,⟨(R u15 Z529 15),(R Z1442 u96 96),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),Z1746,Z2992,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1063,(R u34 Z2119 34),Z3545,Z1063⟩⟩,⟨⟨Z287,(R u82 Z1316 82),(R Z2537 u97 97),Z3981⟩,⟨Z616,Z1490,Z2779,Z4127⟩,⟨Z926,(R u98 Z1829 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z926⟩,⟨(R u82 Z1113 82),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3706,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u32 Z1187 32),Z2276,Z3895⟩,⟨Z406,Z1375,(R u119 Z2633 119),Z4016⟩,⟨(R Z665 u79 79),(R u32 Z1516 32),(R u40 Z2875 40),Z4155⟩,⟨(R u18 Z972 18),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z118 65),Z1247,(R u112 Z2356 112),Z3920⟩,⟨Z455,(R u32 Z1407 32),Z2683,Z4042⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1023,(R Z2086 u43 43),Z3489,Z1023⟩⟩,⟨⟨(R u1 Z206 1),Z1282,Z2380,Z3944⟩,⟨(R u107 Z547 107),Z1447,Z2736,Z4063⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1781 107),Z2998,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1074,(R u34 Z2134 34),Z3555,Z1074⟩⟩,⟨⟨(R u15 Z305 15),(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨(R u15 Z622 15),(R Z1498 u125 125),Z2793,Z4131⟩,⟨Z937,Z1852,(R (R Z3118 u123 123) u128 128),Z937⟩,⟨Z1126,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3773,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1199 32),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3901⟩,⟨(R u1 Z420 1),(R (R Z1390 u95 95) u123 123),Z2652,Z4024⟩,⟨(R (R Z694 u16 16) u142 142),Z1534,Z2920,Z4159⟩,⟨(R u18 Z983 18),(R u98 Z1949 98),Z3318,(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1256,Z2361,Z3926⟩,⟨Z498,Z1414,Z2694,Z4046⟩,⟨(R u112 Z818 112),(R u34 (R Z1729 u2 2) 34),Z2968,(R u112 Z818 112)⟩,⟨Z1038,(R u107 Z2094 107),Z3496,Z1038⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3953⟩,⟨(R Z559 u79 79),Z1464,Z2755,Z4091⟩,⟨(R u82 Z909 82),(R u40 (R u34 Z1800 34) 40),Z3015,(R u82 Z909 82)⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3602,(R u18 Z1082 18)⟩⟩,⟨⟨(R u15 Z314 15),(R u82 Z1334 82),(R u98 (R u82 Z2586 82) 98),Z4003⟩,⟨(R u15 Z631 15),(R u32 Z1502 32),Z2802,Z4143⟩,⟨Z948,(R u39 Z1868 39),(R (R Z3122 u123 123) u128 128),Z948⟩,⟨Z1135,(R u107 Z2253 107),Z3799,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1211,(R (R Z2325 u111 111) u125 125),Z3911⟩,⟨(R u1 Z426 1),(R u32 Z1395 32),Z2664,Z4029⟩,⟨Z707,(R Z1547 u96 96),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4163⟩,⟨(R u82 Z999 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3324,(R u82 Z999 82)⟩⟩,⟨⟨Z173,Z1264,Z2365,Z3934⟩,⟨(R u15 Z513 15),Z1430,Z2719,Z4051⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1739 98),Z2977,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1048,(R u107 Z2106 107),Z3506,Z1048⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),Z2488,Z3957⟩,⟨Z597,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2767,Z4099⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 (R u34 Z1811 34) 40),Z3086,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3639,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1349,(R (R (R Z2616 u55 55) u59 59) u179 179),Z4007⟩,⟨Z643,Z1507,(R u127 (R u119 Z2841 119) 127),Z4147⟩,⟨Z960,(R (R Z1900 u97 97) u103 103),(R (R (R Z3199 u61 61) u64 64) u190 190),Z960⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u107 Z2257 107),Z3817,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1176 u95 95),(R u112 Z2266 112),Z3854⟩,⟨(R Z402 u104 104),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u119 Z2626 119),Z4013⟩,⟨Z654,(R u32 Z1513 32),Z2859,Z4152⟩,⟨Z967,(R u34 Z1911 34),(R (R Z3224 u125 125) u128 128),Z967⟩⟩,⟨⟨(R u1 Z103 1),Z1239,Z2335,Z3916⟩,⟨(R u65 Z449 65),Z1403,Z2678,Z4034⟩,⟨Z722,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2958,Z722⟩,⟨(R u82 Z1011 82),Z2070,Z3424,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1274,(R u112 Z2371 112),Z3939⟩,⟨(R Z536 u43 43),(R Z1443 u96 96),(R u119 Z2727 119),Z4060⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1752 39),Z2994,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1064,(R u34 Z2122 34),Z3546,Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),(R Z2538 u97 97),Z3983⟩,⟨Z618,(R (R Z1495 u95 95) u125 125),Z2782,Z4128⟩,⟨Z934,(R u98 Z1839 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z934⟩,⟨(R u82 Z1115 82),(R (R u107 Z2218 107) u111 111),Z3749,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),(R (R (R Z2297 u47 47) u61 61) u173 173),Z3896⟩,⟨(R u1 Z411 1),Z1381,Z2636,Z4017⟩,⟨(R Z666 u79 79),Z1525,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4156⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R Z3228 u125 125),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1248,(R u112 Z2357 112),Z3922⟩,⟨(R Z483 u2 2),(R u32 Z1411 32),Z2690,Z4043⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1025,(R Z2088 u43 43),Z3491,Z1025⟩⟩,⟨⟨(R u1 Z207 1),Z1285,(R u112 Z2474 112),Z3945⟩,⟨(R u107 Z548 107),Z1452,(R u119 Z2739 119),Z4064⟩,⟨(R u82 Z903 82),(R u107 Z1792 107),Z3003,(R u82 Z903 82)⟩,⟨Z1076,(R u34 Z2135 34),Z3559,Z1076⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1328 82),(R u34 (R u18 Z2561 18) 34),Z3989⟩,⟨Z625,(R (R Z1499 u95 95) u125 125),Z2794,Z4132⟩,⟨Z938,(R u39 Z1854 39),(R (R Z3119 u123 123) u128 128),Z938⟩,⟨Z1129,Z2223,Z3774,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1200 32),Z2309,Z3902⟩,⟨(R u1 Z421 1),(R (R Z1392 u95 95) u123 123),Z2653,Z4026⟩,⟨(R (R Z695 u16 16) u142 142),Z1535,Z2921,Z4160⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3319,(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1259,Z2362,Z3930⟩,⟨(R Z509 u66 66),Z1418,Z2696,Z4047⟩,⟨(R u112 Z821 112),(R u98 Z1735 98),Z2969,(R u112 Z821 112)⟩,⟨Z1039,Z2096,Z3498,Z1039⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1293 18),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3954⟩,⟨Z565,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2757,Z4093⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),Z3016,(R u82 Z910 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2152 98),Z3613,(R u18 Z1083 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1341,(R u98 (R u82 Z2587 82) 98),Z4004⟩,⟨(R u15 Z632 15),(R u32 Z1503 32),Z2805,Z4144⟩,⟨Z949,Z1886,Z3177,Z949⟩,⟨Z1141,(R u112 (R u107 Z2254 107) 112),Z3800,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1224,(R (R Z2326 u111 111) u125 125),Z3912⟩,⟨(R u65 Z440 65),Z1398,Z2665,Z4030⟩,⟨Z709,(R Z1552 u96 96),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4164⟩,⟨(R u82 Z1000 82),(R u40 (R u39 Z2014 39) 40),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨Z174,Z1265,(R u112 Z2367 112),Z3935⟩,⟨(R u15 Z517 15),Z1436,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4055⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1740 98),Z2978,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1051,Z2109,Z3517,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),Z2499,Z3958⟩,⟨Z613,Z1478,Z2768,Z4101⟩,⟨Z917,(R u34 Z1813 34),Z3091,Z917⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),Z3641,(R u82 Z1103 82)⟩⟩,⟨⟨(R u39 Z319 39),Z1355,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4009⟩,⟨Z650,Z1508,(R u127 (R u119 Z2843 119) 127),Z4148⟩,⟨Z961,(R (R Z1901 u97 97) u103 103),(R (R (R Z3200 u61 61) u64 64) u190 190),Z961⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u107 Z2258 107),Z3823,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1182,(R u112 Z2267 112),Z3866⟩,⟨(R Z403 u104 104),Z1369,(R u119 Z2627 119),Z4014⟩,⟨Z663,(R u32 Z1514 32),(R u40 Z2871 40),Z4153⟩,⟨Z970,(R u40 (R u34 Z1916 34) 40),(R (R Z3225 u125 125) u128 128),Z970⟩⟩,⟨⟨(R u1 Z104 1),Z1242,Z2339,Z3917⟩,⟨(R u65 Z450 65),Z1404,Z2681,Z4036⟩,⟨(R u15 Z735 15),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2959 u123 123) u125 125),(R u15 Z735 15)⟩,⟨(R u82 Z1012 82),Z2074,Z3445,(R u82 Z1012 82)⟩⟩,⟨⟨Z194,Z1277,Z2374,Z3941⟩,⟨(R u107 Z542 107),(R Z1445 u96 96),Z2732,Z4061⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1765 39),Z2995,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1069,(R u34 Z2125 34),Z3550,Z1069⟩⟩,⟨⟨Z300,(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z3984⟩,⟨(R u15 Z620 15),(R (R Z1496 u95 95) u125 125),Z2787,Z4129⟩,⟨Z935,(R u98 Z1841 98),Z3111,Z935⟩,⟨(R u82 Z1120 82),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3756,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1191 32),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3898⟩,⟨(R u1 Z414 1),(R Z1388 u95 95),(R Z2644 u123 123),Z4018⟩,⟨Z671,Z1532,(R (R Z2911 u104 104) u128 128),Z4157⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R Z3229 u128 128),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1251,(R u112 Z2358 112),Z3923⟩,⟨Z486,(R u32 Z1412 32),Z2691,Z4044⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),Z2965,Z814⟩,⟨Z1027,(R u107 Z2091 107),Z3493,Z1027⟩⟩,⟨⟨(R u1 Z211 1),Z1286,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3947⟩,⟨(R u107 Z554 107),Z1453,(R Z2751 u125 125),Z4083⟩,⟨(R u82 Z906 82),(R (R Z1795 u97 97) u103 103),Z3004,(R u82 Z906 82)⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3560,(R u18 Z1077 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),Z3997⟩,⟨Z628,Z1500,Z2799,Z4141⟩,⟨Z940,(R u39 Z1866 39),(R (R Z3120 u123 123) u128 128),Z940⟩,⟨Z1130,Z2239,Z3793,Z1130⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1202 32),Z2311,Z3908⟩,⟨(R u1 Z423 1),(R (R Z1393 u95 95) u123 123),Z2655,Z4027⟩,⟨Z700,Z1536,Z2922,Z4161⟩,⟨(R u82 Z997 82),(R u40 (R u39 Z1962 39) 40),Z3321,(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1260,Z2363,Z3932⟩,⟨(R Z510 u66 66),Z1424,Z2697,Z4048⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1736 98),Z2971,(R (R Z824 u79 79) u96 96)⟩,⟨Z1044,(R u107 Z2102 107),Z3500,Z1044⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1296 18),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3955⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2761,Z4095⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),Z3017,(R u82 Z912 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),Z3632,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 Z316 39),Z1343,Z2594,Z4005⟩,⟨(R u15 Z633 15),(R u32 Z1504 32),(R u127 (R u119 Z2834 119) 127),Z4145⟩,⟨Z951,Z1887,Z3195,Z951⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u112 (R u107 Z2255 107) 112),Z3810,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1227,(R Z2327 u125 125),Z3913⟩,⟨(R u65 Z443 65),(R u32 Z1399 32),Z2670,Z4031⟩,⟨Z710,(R u32 Z1617 32),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4165⟩,⟨(R u82 Z1007 82),(R u40 (R u39 Z2017 39) 40),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,Z1267,(R u112 Z2368 112),Z3936⟩,⟨(R u15 Z518 15),Z1440,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4057⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1742 98),Z2989,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1057,(R Z2115 u97 97),Z3521,Z1057⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),Z2511,Z3959⟩,⟨Z614,Z1479,Z2776,Z4125⟩,⟨Z922,(R u98 Z1827 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z922⟩,⟨(R u82 Z1107 82),Z2166,Z3697,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4010⟩,⟨Z651,Z1509,(R u127 (R u119 Z2847 119) 127),Z4149⟩,⟨Z963,Z1905,(R (R (R Z3201 u61 61) u64 64) u190 190),Z963⟩,⟨(R u119 Z1159 119),(R u107 Z2259 107),Z3847,(R u119 Z1159 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1184 32),(R u112 Z2268 112),Z3868⟩,⟨(R Z405 u104 104),Z1370,(R u119 Z2632 119),Z4015⟩,⟨Z664,(R u32 Z1515 32),Z2872,Z4154⟩,⟨(R u18 Z971 18),(R u40 (R u34 Z1917 34) 40),(R (R Z3226 u125 125) u128 128),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1245,(R Z2351 u48 48),Z3918⟩,⟨(R u65 Z452 65),(R u32 Z1406 32),Z2682,Z4040⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1021,Z2083,Z3488,Z1021⟩⟩,⟨⟨(R u1 Z205 1),Z1280,Z2375,Z3943⟩,⟨Z546,(R Z1446 u96 96),Z2733,Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),(R u107 Z1780 107),Z2997,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1072,(R u34 Z2131 34),Z3553,Z1072⟩⟩,⟨⟨(R u15 Z302 15),(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3985⟩,⟨(R u15 Z621 15),(R (R Z1497 u95 95) u125 125),Z2788,Z4130⟩,⟨Z936,(R Z1850 u104 104),Z3113,Z936⟩,⟨(R u82 Z1121 82),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3765,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1197 32),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3900⟩,⟨(R u1 Z417 1),(R (R Z1389 u95 95) u123 123),Z2647,Z4020⟩,⟨(R (R Z692 u16 16) u142 142),Z1533,Z2912,Z4158⟩,⟨(R u18 Z982 18),(R u98 Z1948 98),Z3317,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1254,(R u112 Z2359 112),Z3924⟩,⟨Z497,(R u32 Z1413 32),Z2693,Z4045⟩,⟨(R u112 Z816 112),(R u34 Z1723 34),Z2966,(R u112 Z816 112)⟩,⟨Z1032,(R u107 Z2093 107),Z3495,Z1032⟩⟩,⟨⟨(R u1 Z212 1),Z1288,(R u112 (R (R Z2483 u104 104) u111 111) 112),Z3951⟩,⟨(R u107 Z558 107),Z1455,Z2753,Z4087⟩,⟨(R u82 Z907 82),Z1799,Z3013,(R u82 Z907 82)⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3582,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 Z310 39),(R u82 Z1332 82),(R u98 (R u82 Z2583 82) 98),Z3998⟩,⟨(R u15 Z630 15),(R u32 Z1501 32),Z2800,Z4142⟩,⟨Z941,(R u39 Z1867 39),(R Z3121 u123 123),Z941⟩,⟨Z1132,(R u112 (R u107 Z2250 107) 112),Z3795,Z1132⟩⟩⟩,⟨⟨⟨Z88,Z1205,(R (R Z2323 u111 111) u125 125),Z3910⟩,⟨(R u1 Z424 1),Z1394,Z2656,Z4028⟩,⟨Z701,Z1546,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4162⟩,⟨(R u82 Z998 82),(R u39 Z1971 39),Z3323,(R u82 Z998 82)⟩⟩,⟨⟨Z172,Z1262,Z2364,Z3933⟩,⟨Z512,Z1429,Z2700,Z4049⟩,⟨Z830,(R u98 Z1737 98),Z2972,Z830⟩,⟨Z1046,(R u107 Z2103 107),Z3505,Z1046⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3956⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2762,Z4097⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1810 34) 40),Z3071,(R u82 Z914 82)⟩,⟨(R u18 Z1089 18),(R u98 Z2157 98),Z3635,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1344,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4006⟩,⟨(R u15 Z634 15),Z1506,(R u127 (R u119 Z2837 119) 127),Z4146⟩,⟨Z952,Z1898,(R (R (R Z3198 u61 61) u64 64) u190 190),Z952⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u112 (R u107 Z2256 107) 112),Z3813,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,(R (R Z2328 u111 111) u125 125),Z3914⟩,⟨(R u65 Z446 65),(R u32 Z1400 32),Z2671,Z4032⟩,⟨Z713,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2946,Z4166⟩,⟨(R u82 Z1009 82),(R u40 (R u39 Z2021 39) 40),Z3328,(R u82 Z1009 82)⟩⟩,⟨⟨Z186,Z1268,(R u112 Z2369 112),Z3937⟩,⟨(R u15 Z524 15),(R Z1441 u96 96),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4058⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2991,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1058,Z2117,Z3524,Z1058⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),Z2512,Z3960⟩,⟨Z615,Z1481,Z2778,Z4126⟩,⟨Z924,(R u98 Z1828 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z924⟩,⟨(R u82 Z1109 82),(R u107 Z2200 107),Z3704,(R u82 Z1109 82)⟩⟩,⟨⟨Z329,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u119 Z2621 119),Z4011⟩,⟨Z652,Z1510,(R u127 (R u119 Z2850 119) 127),Z4150⟩,⟨Z964,(R u40 (R u34 Z1906 34) 40),Z3220,Z964⟩,⟨(R u119 Z1168 119),(R u112 Z2261 112),Z3848,(R u119 Z1168 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
