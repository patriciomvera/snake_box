import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2520326 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12482797626) (lf 90119) (lf 90119)) (lf 58827026554891) (lf 123709085524113) (lf 136904835801273)) (node (lf 96216999387275) (lf 91882494582086001678942224) (lf 6241738779) (lf 3522863)) (node (lf 14429905047) (lf 1116994424494424216) (lf 1941733) (lf 3375473)) (node (lf 1335331) (lf 117661167575174) (lf 110016824868412175078228012) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 15704342595) (lf 9597689991) (lf 9597689991)) (lf 8633859947400709554314) (lf 6241853525) (lf 1711436585662906428)) (node (lf 114910844559501) (lf 3691405331) (lf 68725987057749) (lf 3440961)) (node (lf 972878684850651272) (lf 1126002723126591642) (lf 127558852591782) (lf 3539321)) (node (lf 1876137) (lf 15638143177) (lf 62129722695761) (lf 12215148598))) (node (node (node (lf 1812062219) (lf 15436791910) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 972895731106496662) (lf 2048222)) (node (lf 12013723795) (lf 16443154611) (lf 6510338127) (lf 3457359)) (node (lf 85837127663781805736280076) (lf 139100906021037) (lf 136904835915977) (lf 10939924496)) (node (lf 96218610196615) (lf 7315628109) (lf 7852548179) (lf 15704809578))) (node (node (node (lf 95117487743115) (lf 16107044965) (lf 95117487743115) (lf 95117487743115)) (lf 792729753094504590) (lf 119311441666201) (lf 3375385)) (node (lf 30238247673863) (lf 100617327796375) (lf 123709958095064) (lf 3309923)) (node (lf 10335993998) (lf 1679561) (lf 138004616011947) (lf 95667712540696)) (node (lf 12416524455) (lf 62127843434573) (lf 139104933028021) (lf 128654538260526)))) (node (node (node (node (lf 1335431) (lf 12483076154) (lf 1335431) (lf 1335431)) (lf 90068884532266470469812234) (lf 1080978823225868432) (lf 1121530463204868280)) (node (lf 11745222795) (lf 132503030849705) (lf 1558297154291384346) (lf 3408183)) (node (lf 48930482233367) (lf 1414163272303001642) (lf 57731273482279) (lf 3539313)) (node (lf 811043) (lf 5973286983) (lf 132507057873069) (lf 14362574876))) (node (node (node (lf 13355835527) (lf 1753166) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 14295916693) (lf 139105067180253)) (node (lf 936845489248256140) (lf 100617462112403) (lf 68725987057693) (lf 3547567)) (node (lf 3959660571) (lf 4094124061) (lf 62129454243913) (lf 3391869)) (node (lf 1026919682631073954) (lf 5302231115) (lf 1657386792527921232) (lf 639011))) (node (node (node (lf 5033385995) (lf 16913186940) (lf 5033385995) (lf 5033385995)) (lf 26941189349415) (lf 66526963769429) (lf 3326211)) (node (lf 14161436819) (lf 12685058197) (lf 1827031) (lf 3391835)) (node (lf 103914386186381) (lf 1135011022429913260) (lf 8855486620552901755048) (lf 9664225296)) (node (lf 100617059360903) (lf 14832771277) (lf 203417436569682) (lf 16644333688))) (node (node (node (lf 95118293082253) (lf 16912449637) (lf 95118293082253) (lf 95118293082253)) (lf 96218677297294) (lf 136903762026649) (lf 3227941)) (node (lf 118207768879251) (lf 100617260679318) (lf 1859683) (lf 3211625)) (node (lf 14899396750) (lf 1876173) (lf 1062978719843958954) (lf 10201186328)) (node (lf 11879653513) (lf 62128917192783) (lf 1135043461982748852) (lf 102266795671606)))) (node (node (node (node (lf 89070240874630) (lf 131953878499386) (lf 89070240874630) (lf 89070240874630)) (lf 102815948431499) (lf 679955) (lf 16980598971)) (node (lf 44532435656719) (lf 797232803100295312) (lf 6510321749) (lf 3359035)) (node (lf 119307280507017) (lf 138001394393259) (lf 1612345298024710182) (lf 3539315)) (node (lf 1859747) (lf 7047159881) (lf 139104396091565) (lf 126454307012636))) (node (node (node (lf 9740205152083657170950) (lf 15435874382) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7315267629) (lf 16443482325) (lf 139104664395965)) (node (lf 1812127763) (lf 837768498751226002) (lf 123709890863261) (lf 3260741)) (node (lf 10537361547) (lf 8389107765) (lf 66528037642313) (lf 3383707)) (node (lf 30239321546759) (lf 7181262859) (lf 132507057856721) (lf 15033172003))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 66526963769369) (lf 3482023)) (node (lf 117108525670547) (lf 1499191) (lf 53332287299617) (lf 3375457)) (node (lf 990878240020267148) (lf 21475328032) (lf 59930565173323) (lf 15369109520)) (node (lf 6715398561535624495238) (lf 14832738445) (lf 2007157) (lf 102266258800686))) (node (node (node (lf 918828891648401546) (lf 136354877866086) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288719377) (lf 136903761928345) (lf 3162407)) (node (lf 100615582834823) (lf 136901614297257) (lf 128658163130530) (lf 3391851)) (node (lf 53328528777241) (lf 56630151028807) (lf 68727060930667) (lf 126454038577176)) (node (lf 15637749897) (lf 53331750395921) (lf 66528306077785) (lf 123157516910646)))) (node (node (node (node (lf 4764852231) (lf 1753155) (lf 4764852231) (lf 4764852231)) (lf 129204361715851) (lf 1744981) (lf 68727329366109)) (node (lf 114908697059469) (lf 3691421747) (lf 6241820701) (lf 3277117)) (node (lf 828746454143238280) (lf 846779546229620890) (lf 127558852821190) (lf 3375481)) (node (lf 1417379) (lf 15638012103) (lf 8855504637150434525356) (lf 138548935098396))) (node (node (node (lf 900803498022609030) (lf 16912449614) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906218155) (lf 119311441649815) (lf 1139548160517701820)) (node (lf 10403094675) (lf 7852236853) (lf 1008927826794610844) (lf 3211591)) (node (lf 12550627475) (lf 95509714816837451367415836) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 56628540137479) (lf 6241755211) (lf 132506990739632) (lf 1876131))) (node (node (node (lf 13624369291) (lf 15435874405) (lf 13624369291) (lf 13624369291)) (lf 97318524510375) (lf 123709622509769) (lf 3326217)) (node (lf 954862087250813074) (lf 1396146124410372118) (lf 12986944728738332016672) (lf 3490145)) (node (lf 990895282651824268) (lf 614467) (lf 1630362445917274154) (lf 136349106503696)) (node (lf 3288670247) (lf 12322848423588720590862) (lf 8389566549) (lf 123156980039726))) (node (node (node (lf 43433863553039) (lf 138554169589866) (lf 43433863553039) (lf 43433863553039)) (lf 7583703085) (lf 9150562459341049888920) (lf 3309867)) (node (lf 14429642899) (lf 833265998702641304) (lf 893029) (lf 3244397)) (node (lf 2214797329) (lf 12027736542807803314182) (lf 68726792478765) (lf 138548666662936)) (node (lf 58827026571307) (lf 132506252353741) (lf 206716307046488) (lf 128655075131446))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12482887738) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 132505178546321) (lf 136905574121688)) (node (lf 9731956871) (lf 97318524526737) (lf 6376022043) (lf 3211569)) (node (lf 118209782145159) (lf 1531963) (lf 2007269) (lf 3408241)) (node (lf 319523) (lf 126457260597382) (lf 110016824881924623227781164) (lf 102265050841116))) (node (node (node (lf 11208302727) (lf 16107044931) (lf 11208302727) (lf 11208302727)) (lf 8633913990596238000266) (lf 14564368595) (lf 1711436585126035516)) (node (lf 792713258540826760) (lf 3959840787) (lf 53332555767837) (lf 3473729)) (node (lf 1269787) (lf 1548349) (lf 127008761233574) (lf 3187075)) (node (lf 1482925) (lf 14564270217) (lf 62129722695729) (lf 12482723875))) (node (node (node (lf 2885804043) (lf 15705227370) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 999917878962077846) (lf 3162371)) (node (lf 14161207443) (lf 12685090997) (lf 778319) (lf 3490127)) (node (lf 86322065875085) (lf 139100906021021) (lf 136904835915945) (lf 95667175669776)) (node (lf 127005338443943) (lf 14027432139) (lf 7852548147) (lf 16107044899))) (node (node (node (lf 112709673787531) (lf 16108003440) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688294) (lf 136903762043033) (lf 3375389)) (node (lf 1252013892092182534) (lf 101167352135846) (lf 123709958095056) (lf 3342691)) (node (lf 122056126677134) (lf 1745097) (lf 138004481728683) (lf 100065759117336)) (node (lf 11342766217) (lf 53331750412361) (lf 136905641074869) (lf 131953073193006)))) (node (node (node (node (lf 1204363) (lf 15369453626) (lf 1204363) (lf 1204363)) (lf 102816082665643) (lf 1728595) (lf 136904768684216)) (node (lf 11745222791) (lf 132503030849681) (lf 1558297154291318810) (lf 3424567)) (node (lf 10330573015638421454856) (lf 1414163272303001626) (lf 1612345848116297798) (lf 3359091)) (node (lf 1368227) (lf 7047028807) (lf 139104127639757) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 15033172046) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 14832836821) (lf 139105067180221)) (node (lf 936845489248256136) (lf 102816485367955) (lf 139103322218709) (lf 3178821)) (node (lf 3959644179) (lf 8389107771) (lf 62129454243881) (lf 3416479)) (node (lf 1368103) (lf 7181295691) (lf 1657386792527921200) (lf 1335374))) (node (node (node (lf 9597722763) (lf 15033213024) (lf 9597722763) (lf 9597722763)) (lf 26941189349391) (lf 53332287332377) (lf 3350935)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 1843297) (lf 3490139)) (node (lf 121506572230797) (lf 1135011022027194524) (lf 9150634525732254580904) (lf 9664315408)) (node (lf 127005875364007) (lf 15906513101) (lf 203417436569650) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 16913309820) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 136904298930377) (lf 3260709)) (node (lf 10268893319) (lf 101717107974297) (lf 7181492323) (lf 3228009)) (node (lf 122056126677134) (lf 1876181) (lf 1126029664986939562) (lf 14362542104)) (node (lf 15637815465) (lf 53331750412305) (lf 1117027413064843444) (lf 12214362166)))) (node (node (node (node (lf 4764803079) (lf 136351925076026) (lf 4764803079) (lf 4764803079)) (lf 129205167038635) (lf 118211795902611) (lf 16846250171)) (node (lf 44533509398541) (lf 1080961229026328744) (lf 6510321741) (lf 3391803)) (node (lf 119309428007063) (lf 102816351084699) (lf 128108608643239) (lf 3277173)) (node (lf 368681) (lf 5973286921) (lf 132507057627309) (lf 128653330300956))) (node (node (node (lf 84122371432583) (lf 15704342606) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 14832803989) (lf 1139548161054703836)) (node (lf 3422740499) (lf 1482805) (lf 139103322218653) (lf 3293509)) (node (lf 12550643867) (lf 4094009373) (lf 66528037642281) (lf 3408255)) (node (lf 56628540153895) (lf 13691871370) (lf 132507057856689) (lf 15033720928))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 123709622509781) (lf 3514795)) (node (lf 99516339658901) (lf 170427993702438) (lf 12986944728738600517712) (lf 3408225)) (node (lf 990895282651873428) (lf 175925887369248) (lf 59930564976683) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 15906480269) (lf 8389599349) (lf 11677491246))) (node (node (node (lf 918828892453707914) (lf 138553901154406) (lf 918828892453707914) (lf 918828892453707914)) (lf 7583703087) (lf 9150593986187843240136) (lf 3309863)) (node (lf 118207768879239) (lf 136901614297241) (lf 1876069) (lf 3457387)) (node (lf 2214830097) (lf 43435608825863) (lf 62129722712141) (lf 128653061865496)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 1693419988130267224) (lf 12214640694)))) (node (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 129205167022219) (lf 5973385299) (lf 68726792364093)) (node (lf 114908697059465) (lf 3959857203) (lf 8389369933) (lf 3350935)) (node (lf 972861642219094152) (lf 1126003273486450858) (lf 127558852821158) (lf 3408249)) (node (lf 1482915) (lf 14564335817) (lf 9298226494919463764140) (lf 11677319203))) (node (node (node (lf 900812294115631238) (lf 15034138720) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 118211661586583) (lf 1139544861982818492)) (node (lf 12013707411) (lf 12416622771) (lf 1135028616360984732) (lf 3342663)) (node (lf 12550627467) (lf 103916399665309) (lf 136905372803303) (lf 3539327)) (node (lf 88858040197222780681601030) (lf 7315497035) (lf 132506990543024) (lf 15435874339))) (node (node (node (lf 13624500363) (lf 15436914790) (lf 13624500363) (lf 13624500363)) (lf 97318524510351) (lf 136904298930391) (lf 3375377)) (node (lf 954862087519248530) (lf 101717107957927) (lf 123710025212113) (lf 3514795)) (node (lf 14966546583) (lf 680003) (lf 1630361895557480490) (lf 138548129792016)) (node (lf 7046766631) (lf 12322848423038629232654) (lf 8389566517) (lf 11677769774))) (node (node (node (lf 43433863536651) (lf 136355548954736) (lf 43433863536651) (lf 43433863536651)) (lf 3288670225) (lf 9150593986187843141784) (lf 3359023)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 958565) (lf 3309933)) (node (lf 53328528744465) (lf 127008023060679) (lf 68727060930637) (lf 10469269532)) (node (lf 58827831877675) (lf 123709085556881) (lf 136905641238745) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 14362820666) (lf 1138823) (lf 1138823)) (lf 90067113590792198824411146) (lf 132506252353681) (lf 136905574121656)) (node (lf 96216999387271) (lf 132503030849709) (lf 5570650139) (lf 3326259)) (node (lf 7896026202252887867526) (lf 33539064487979) (lf 1892455) (lf 3457393)) (node (lf 352291) (lf 1646665) (lf 139104396091627) (lf 10469531676))) (node (node (node (lf 10134610055) (lf 16643981379) (lf 10134610055) (lf 10134610055)) (lf 8633913991695749628042) (lf 14832804051) (lf 139105067245805)) (node (lf 936828446616682632) (lf 92484965266054652776169490) (lf 68725987057741) (lf 3506497)) (node (lf 1946378259) (lf 4094124085) (lf 1908841) (lf 3219847)) (node (lf 1876141) (lf 15638012041) (lf 62129722499121) (lf 12483584058))) (node (node (node (lf 5033287691) (lf 16107880560) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 999917328870719638) (lf 3187075)) (node (lf 12013756563) (lf 12416622741) (lf 15101321431) (lf 3539279)) (node (lf 103914386186389) (lf 139100905971869) (lf 136905372803273) (lf 100065222246416)) (node (lf 100616656707719) (lf 14832738507) (lf 7852417075) (lf 16107462768))) (node (node (node (lf 95118293049483) (lf 16643981413) (lf 95118293049483) (lf 95118293049483)) (lf 96768768688270) (lf 136904298930389) (lf 3178789)) (node (lf 10268893331) (lf 101167352135830) (lf 123709958062288) (lf 3424615)) (node (lf 14899429526) (lf 1876169) (lf 1126029664987136202) (lf 102264782405656)) (node (lf 15637749927) (lf 62127843434569) (lf 139104664330421) (lf 136351119769646)))) (node (node (node (node (lf 1335435) (lf 126456320278586) (lf 1335435) (lf 1335435)) (lf 96218878664843) (lf 696403) (lf 1121530463204868280)) (node (lf 783705509597364358) (lf 132503030833297) (lf 1558297153620230170) (lf 3473719)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 1612345848116297766) (lf 3391859)) (node (lf 1400995) (lf 5973352521) (lf 139104127639725) (lf 10469810204))) (node (node (node (lf 13355901063) (lf 827470) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 16443449557) (lf 139104664527069)) (node (lf 936845489248239752) (lf 102816619585683) (lf 123709890928797) (lf 3195205)) (node (lf 3959644171) (lf 68723570860061) (lf 66527500755017) (lf 3539325)) (node (lf 30239724216359) (lf 5302214667) (lf 1657386792527724592) (lf 1753123))) (node (node (node (lf 10403029131) (lf 15369764960) (lf 10403029131) (lf 10403029131)) (lf 26941189316623) (lf 66526963769417) (lf 3416479)) (node (lf 86321931657363) (lf 16443154581) (lf 53332555800657) (lf 3539291)) (node (lf 121508719730837) (lf 4094042145) (lf 9150666052578913616040) (lf 14362476560)) (node (lf 127005338427527) (lf 14027432077) (lf 203417436438578) (lf 16912769148))) (node (node (node (lf 112711552868493) (lf 128658296356966) (lf 112711552868493) (lf 112711552868493)) (lf 3288719405) (lf 123709622395033) (lf 3309861)) (node (lf 12282175639) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 18143888220177) (lf 125358554317000) (lf 1126029114627145898) (lf 123155503644696)) (node (lf 12416524425) (lf 62127843434513) (lf 1135041811574325428) (lf 12214452278)))) (node (node (node (node (lf 1543626759) (lf 138550948364346) (lf 1543626759) (lf 1543626759)) (lf 102816082649227) (lf 14363033811) (lf 138555311341754)) (node (lf 44533509398537) (lf 1080961228892078224) (lf 8389402717) (lf 3440955)) (node (lf 119309428007061) (lf 138001260109995) (lf 128108608413863) (lf 3342709)) (node (lf 10773348927599370633250) (lf 14027399367) (lf 139104127393965) (lf 131951865233436))) (node (node (node (lf 92919001391241) (lf 16107044942) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 16443416725) (lf 1139548161054703804)) (node (lf 5570224147) (lf 4094074931) (lf 139103053717661) (lf 3342661)) (node (lf 102814874558611) (lf 8389107757) (lf 108807456308923179341512744) (lf 3441023)) (node (lf 30239724199943) (lf 1679437) (lf 132507057660081) (lf 1876003))) (node (node (node (lf 13624270987) (lf 136354475212896) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 136903762043093) (lf 3547567)) (node (lf 117108525703317) (lf 170427993702422) (lf 12986944728738600517664) (lf 3440993)) (node (lf 990895282651873420) (lf 21475229728) (lf 1630362445917470794) (lf 128652524994576)) (node (lf 8486322021408760414342) (lf 12322848423588720623686) (lf 8121131093) (lf 11677581358))) (node (node (node (lf 1171471) (lf 131957099724906) (lf 1171471) (lf 1171471)) (lf 62125695688721) (lf 8265118743802991411352) (lf 3162411)) (node (lf 118209782161559) (lf 136901614280857) (lf 827491) (lf 3539307)) (node (lf 53328528777233) (lf 56630151012359) (lf 62129722712109) (lf 131951596797976)) (node (lf 1400875) (lf 53331750363153) (lf 206716307144808) (lf 15369420854)))) (node (node (node (node (lf 4764917767) (lf 1876035) (lf 4764917767) (lf 4764917767)) (lf 6862972516324592599178) (lf 6241820755) (lf 1711436585663037532)) (node (lf 114910844559503) (lf 3557187603) (lf 6241755165) (lf 3375425)) (node (lf 972878684850667668) (lf 1126003273486450842) (lf 1044962122311188646) (lf 3424633)) (node (lf 1417385) (lf 15638077641) (lf 9298240007367613317292) (lf 11678277678))) (node (node (node (lf 900812294652502150) (lf 1753189) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 999917878962176198) (lf 3129438)) (node (lf 14161191059) (lf 12685058227) (lf 1826911) (lf 3359055)) (node (lf 837755303000948874) (lf 139100906021045) (lf 132506789404873) (lf 83572547584016)) (node (lf 88859811084653856798556166) (lf 6241787981) (lf 132506722107568) (lf 15436374118))) (node (node (node (lf 7453250302387237781643) (lf 15704342629) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 123709622509721) (lf 3162391)) (node (lf 1237015) (lf 101717107957911) (lf 123709890961617) (lf 3539297)) (node (lf 14966546575) (lf 811075) (lf 138004616012003) (lf 85772107743256)) (node (lf 7046832169) (lf 1712209) (lf 112434676557187076642734132) (lf 15369355310))) (node (node (node (lf 43433863536647) (lf 138554572243056) (lf 43433863536647) (lf 43433863536647)) (lf 7583703081) (lf 9150593986187708924056) (lf 3440943)) (node (lf 12282159239) (lf 1116994424628740248) (lf 1876195) (lf 3342701)) (node (lf 6509830169) (lf 118210990497927) (lf 68727060930605) (lf 10940022812)) (node (lf 32438747488267) (lf 132505178579089) (lf 136905641238713) (lf 136351656640566))))) (node (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 90068884478223274941366282) (lf 1008921229187940496) (lf 136905573990584)) (node (lf 11745239183) (lf 97318524493969) (lf 1558297154291384394) (lf 3359031)) (node (lf 1253401) (lf 32439015923739) (lf 57731273482311) (lf 3482023)) (node (lf 417827) (lf 5436416071) (lf 132507057873101) (lf 10469621788))) (node (node (node (lf 11208351879) (lf 16912449603) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 16443416787) (lf 139105067245789)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 53332555702301) (lf 3522881)) (node (lf 1946378251) (lf 4094124077) (lf 66528037642343) (lf 3375485)) (node (lf 1876149) (lf 1663051) (lf 62129454063665) (lf 1335363))) (node (node (node (lf 2885902347) (lf 16644751480) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 1777753) (lf 3293443)) (node (lf 14161240211) (lf 16443187381) (lf 1843423) (lf 3359067)) (node (lf 121506572230805) (lf 139100905906333) (lf 136905372803241) (lf 102264245534736)) (node (lf 127005875314855) (lf 15906480331) (lf 6644457523) (lf 16643981347))) (node (node (node (lf 112710479093899) (lf 16644874360) (lf 112710479093899) (lf 112710479093899)) (lf 96768768655502) (lf 123709622493337) (lf 3195173)) (node (lf 100615582834835) (lf 101167352037526) (lf 123709823844560) (lf 3457383)) (node (lf 14899429518) (lf 1745101) (lf 1126029664987136170) (lf 10201096216)) (node (lf 12416589993) (lf 44535523123217) (lf 1135043461982748884) (lf 138550143057966)))) (node (node (node (node (lf 1335443) (lf 128655343566906) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 5704933395) (lf 16980599019)) (node (lf 1187857) (lf 132503030800529) (lf 1810525) (lf 3522871)) (node (lf 119307280507029) (lf 1414162721943142426) (lf 1612345848116068390) (lf 3424627)) (node (lf 1466531) (lf 7047094345) (lf 139104396091597) (lf 15369207836))) (node (node (node (lf 13356032135) (lf 1876046) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 14564368533) (lf 139104664527037)) (node (lf 1204243) (lf 819754100241744018) (lf 139103322218701) (lf 3227973)) (node (lf 10537361555) (lf 4094074909) (lf 66527500754985) (lf 3359103)) (node (lf 56628003282983) (lf 58829174300683) (lf 1657386792259289136) (lf 1753251))) (node (node (node (lf 11476770955) (lf 126458870415456) (lf 11476770955) (lf 11476770955)) (lf 25841409253391) (lf 53332287234073) (lf 3449251)) (node (lf 99516339626131) (lf 9002857885867424759956) (lf 53332555800609) (lf 3318163)) (node (lf 846763051944411276) (lf 21475328048) (lf 1925227) (lf 123154966773776)) (node (lf 127005875298439) (lf 15906611405) (lf 203416228479026) (lf 100067235512366))) (node (node (node (lf 112711552966797) (lf 131956831289446) (lf 112711552966797) (lf 112711552966797)) (lf 3288719401) (lf 136904298930329) (lf 3326245)) (node (lf 14429659287) (lf 101717107875993) (lf 126459139874978) (lf 3342697)) (node (lf 2214830105) (lf 1630279) (lf 1941613) (lf 15369175064)) (node (lf 15637881001) (lf 62128917192781) (lf 2039929) (lf 14362787894)))) (node (node (node (node (lf 2617368583) (lf 639043) (lf 2617368583) (lf 2617368583)) (lf 129205167055019) (lf 14228807826) (lf 2072701)) (node (lf 82209907429036952849072136) (lf 1466419) (lf 6510321693) (lf 3522875)) (node (lf 119309428007049) (lf 138001260044443) (lf 127008828350631) (lf 3252619)) (node (lf 1384611) (lf 14564270279) (lf 9298240007368016167084) (lf 136349911810076))) (node (node (node (lf 110511187435657) (lf 16643981390) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 9003002018649834406036) (lf 1139548161054572732)) (node (lf 10134659219) (lf 7852171315) (lf 139103053652125) (lf 3162439)) (node (lf 102814874558603) (lf 8389107741) (lf 108807751456828358694338600) (lf 3473791)) (node (lf 56628540203047) (lf 5436448843) (lf 132506990739664) (lf 1335397))) (node (node (node (lf 11476885643) (lf 138553498501216) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 119311441764505) (lf 3383707)) (node (lf 117110136348821) (lf 170427993604118) (lf 12986944728738600452128) (lf 3473761)) (node (lf 8117414155484147122316) (lf 581699) (lf 1630362445917470762) (lf 131951059927056)) (node (lf 1384489) (lf 12322848423588720623630) (lf 8121131061) (lf 14362722350))) (node (node (node (lf 43431850270727) (lf 136355146301546) (lf 43431850270727) (lf 43431850270727)) (lf 3288702993) (lf 9150593986187843240088) (lf 3244331)) (node (lf 12282159251) (lf 136901614182553) (lf 860261) (lf 3178861)) (node (lf 6509830173) (lf 12027628456416746422278) (lf 68726792478797) (lf 136349643374616)) (node (lf 32438747504683) (lf 62128917192721) (lf 206716307144792) (lf 126456051843126)))) (node (node (node (node (lf 4765048839) (lf 15435874371) (lf 4765048839) (lf 4765048839)) (lf 8633913991695816810658) (lf 7852433491) (lf 1711436585663037500)) (node (lf 97316510998665) (lf 3959873587) (lf 8389369885) (lf 3408193)) (node (lf 972878684850667656) (lf 1126003273486385306) (lf 1044962122311188646) (lf 3449251)) (node (lf 1482921) (lf 14027399305) (lf 1974385) (lf 12214255651))) (node (node (node (lf 1138699) (lf 1876182) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 999917878962176150) (lf 2056415)) (node (lf 10403111059) (lf 12148170901) (lf 794719) (lf 3440975)) (node (lf 1286173) (lf 103916399599773) (lf 132506789404841) (lf 85771570872336)) (node (lf 100617059377319) (lf 7315529805) (lf 1085497268139327664) (lf 15704342563))) (node (node (node (lf 86321394720907) (lf 15705350250) (lf 86321394720907) (lf 86321394720907)) (lf 96218744414351) (lf 136903762043081) (lf 3293463)) (node (lf 30238247673875) (lf 101717107859607) (lf 1013431976714764496) (lf 3162467)) (node (lf 14966513807) (lf 11953940565911115726914) (lf 130307900334251) (lf 10939990040)) (node (lf 11879653543) (lf 53331750412365) (lf 139104933028053) (lf 126455514972206))) (node (node (node (lf 9731956875) (lf 138555109113976) (lf 9731956875) (lf 9731956875)) (lf 7583703057) (lf 6241804363) (lf 3457327)) (node (lf 14429642887) (lf 1116994424628641944) (lf 1908965) (lf 3285391)) (node (lf 6509830161) (lf 127008023044231) (lf 110016382146554406048989228) (lf 95667980976156)) (node (lf 58827831894059) (lf 132506252353737) (lf 136905641107641) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0a440c4f90b01 0xf52441c27f04e6 0xdb2442c3e90982 0x220c2d748878736) (w 0x19f638f867c9113 0x1a72445c4510ee1 0x11443ba488d8e62 0x1a9a447c87b10a6)) (q (w 0x22461aa86a78caa 0x222e438888b109d 0x1a84449c71f0e39 0x225e1aa85f5112b) (w 0xdb244cc27f06a9 0x1cc433d489b88c2 0x1c7438f86d4913b 0x1c762fb84d90dab))) (q (q (w 0x18f244fc5270be5 0x1b4232bc6570e5e 0x1cc439748a18e62 0x229631e86d11147) (w 0x1cc434848a789b2 0x1b9e32886e68d23 0x228c38c48a98a22 0x17d2455c63d1147)) (q (w 0x223433d48ad8e32 0x22be0f2854c8cf7 0x1c02458c3c3110d 0x22d639788b38e62) (w 0x1be245bc63d0b5e 0xd7c2c086af0e2e 0x22e610b82688b03 0x1c0245dc1b704a1)))) (q (q (q (w 0x9cc1aa48bd913a 0x230624b8794917f 0x1cea39cc7390c79 0x1e52461c63d0caa) (w 0x3cc22148c58652 0x2226293888881e7 0xd52463c1ff04a5 0x4040b548c98d3a)) (q (w 0xe6428a854a9197 0x233e195834e919b 0x9cc468c2510cf6 0x2356011803c91a7) (w 0x235e1ca839b0885 0x15aa46cc3950705 0x1a7246dc26500aa 0x131c0b448dd8d22))) (q (q (w 0x23862c285b691bf 0x182a471c1cb0a35 0x11b427248e588c6 0x1ca439586d291cf) (w 0x23a607781648da7 0x1f5a475c0ef02d1 0x3bc3f748ed91d2 0x42477c16501da)) (q (w 0x23ce04488f18f5e 0x1e8447ac0890021 0x23d43f348f78f9e 0x1b6c36c48f58f9a) (w 0x135c47dc6a511f3 0x1b0638386c091fb 0x1b0a47fc3ff09c9 0x193c34546c38db6))))) (q (q (q (q (w 0x1ca4395869e9203 0x1b1e39886c69207 0x1c9a349c72b0d25 0x23f41a949058d8e) (w 0x24263e68010920f 0x423d9c7b30021 0x4bc09887a58f4a 0xd7c32586b49217)) (q (w 0x1cd431e490d8cde 0x230e461868e8e6b 0x243e25784ab06d9 0x98a44dc4571135) (w 0x130c41449118396 0x2456328867e9227 0x4248bc6a304aa 0x24661b687b98f72))) (q (q (w 0x17da343c7310d0d 0x140c3194895912a 0x1e84008491b8a02 0x19fc38387368f43) (w 0x247612a867f8c7a 0xba2340c6550d01 0x1cac394491f8396 0x194c36c84d69243)) (q (w 0x1b6609d80108ca7 0x248e41f87af0351 0x18d2492c6ab06bd 0x6a2493c5010a06) (w 0x19ba3e6c86b0f9a 0x1732325c1950c96 0x9a2326c64d0e1a 0x1844320466f80a2)))) (q (q (q (w 0x24ae04481669253 0x4e4496c0e502c9 0x24c62628640925f 0xc6a36cc7af0db1) (w 0xd4a3d7c31d00ae 0x63c174493391f6 0x2240b549358316 0x15aa49cc13b126f)) (q (w 0x1a2249dc613042e 0xa7c185493d8d26 0x245e48b8352927f 0x1b444a0c7310d79) (w 0x25161ff890e9287 0x1fea364c72b0d91 0x25163fa87ff128a 0x251e422853b1081))) (q (q (w 0x14824a4c58f0b75 0x1a2a4a5c1c30a7e 0x14f4487467d8cfa 0x1afe38f86be929b) (w 0x1e624a7c1cb04d1 0x1cba4a8c32b0652 0x223631e8353111a 0xca43c84953866e)) (q (w 0xcdc3f34955901a 0xcdc43c49578efe 0x149c28749598f26 0x854337831e92b7) (w 0x1e74008466f8c7e 0x24d649a801092bb 0x2e4219814701b5 0x1eae3d5801092bf)))))) (q (q (q (q (q (w 0x36a4b0c4eb10a1 0x23642de40db857e 0x258e209843e91b3 0x152a0e9c18b03a5) (w 0x25962dd85b9073a 0x259e27f85030c09 0x39c4b4c2ad05c9 0xe6c1d085bc92d7)) (q (w 0x25be328870492db 0x25c63c5849f10ad 0x167628083cb0b39 0x25ce19681ff0619) (w 0xbf617f819f05f9 0x1c3a17fc27106a9 0x1cc4385470f8e3e 0x1cc62e986208e17))) (q (q (w 0xa424bac0070279 0x240c1a8497783ce 0x1a224bdc62112f3 0x5924bec70d0e56) (w 0x1c642fc497f825e 0x3fc07c80109303 0x2616280859a9307 0xd4238dc9210e35)) (q (w 0x237418549878d3a 0xa7c4c4c35111bb 0x2636261882a9317 0x19944c7c7230c85) (w 0x17d24c8c1950006 0x1cac38649938a4a 0x172c4be82d48e1b 0x26560ff825692fb)))) (q (q (q (w 0x19ee129867b06a5 0x190e32286430005 0xc22322c9210e05 0x8d41114703853e) (w 0xb524cbc26904ce 0x6341344999853e 0x26324cbc9970316 0xa7c187498d897e)) (q (w 0x195632a86969337 0x144234bc0ff02d1 0x13f4277499d836e 0x1a4439344ef8322) (w 0x15c02c856c933f 0x16ec1ce840680b3 0x1542b649a18b72 0x16142b349a380a6))) (q (q (w 0x269e2e885ca934b 0x1a8a35ec8b30d79 0x7d413446518ca2 0x262619489889167) (w 0x1c124d4c21704c9 0xc8c31b46518ca2 0x161431947058ba2 0x262614f89889357)) (q (w 0x173a4d6c07504a5 0x14c0b349af853e 0x30c0b249b180ae 0x26d621685ea9367) (w 0x1bca49ec93d0611 0xb2c31946f38e0e 0x8ec13247078c72 0x77c13249b7846e))))) (q (q (q (q (w 0x265c02b82689373 0x1bc639586f09377 0xc224dec56f0c71 0x14f42db49bf8caa) (w 0x22f645e82529383 0xb4a4e1c1ab0a39 0x592327c64f0d16 0x6dc169468b81f2)) (q (w 0x271e2b785b6938b 0x20e24e4c4310c71 0x14942fc49cb8ba6 0x273e1d180ac939b) (w 0x27463f182710ead 0x27424e9c24704e6 0x15c431149d19106 0x275e1cb838293ab))) (q (q (w 0x16b24ecc445087e 0x1c7c37249db8ae2 0x277608081648e3f 0x59a4efc4bd09c1) (w 0xbc22249e180ae 0x10ac1b649e38056 0xf2446b843f13cb 0x279e21284e091af)) (q (w 0x152a4f4c4bd02d1 0x27ae2db85bb03d6 0xdb24f6c42d06d9 0xdb24f7c42d0746) (w 0x9424f8c45308b2 0x11ac1b6467d8cfa 0x27d64f884e493e7 0xdb24fbc29705d1)))) (q (q (q (w 0xb1c2f649f9884a 0x138a4fdc6030c16 0x3140b249fd897a 0x1c02500c2e913ff) (w 0x12f42724a038d0e 0x281e2128416940b 0x180c30381ef0a91 0x282e10c82689413)) (q (w 0x74a506c6f30ab1 0xba41728a0f83c2 0x594509c0c51423 0x1d7c0084a1581ee) (w 0x285e261882e8ebf 0xd7c001898f0d55 0x263e26188368d57 0x4250cc9e7087d))) (q (q (w 0x130c3d54197832e 0x28761ff836c9437 0x287e301850313f5 0x1fb2510c07f02cd) (w 0x130c3b44a238986 0x289e2118416944b 0x28ae2228a298886 0x3fc46f8a2d8052)) (q (w 0xf242704a2f800e 0x24340ca4a3189ca 0x138c1cd84e0921b 0x28d621686329467) (w 0xe0251bc1290f11 0x24cc26a4a39872e 0x28ee1fb84d89267 0x24ba079c89b01e5))))))) (q (q (q (q (q (q (w 0xe5c21f4a3d898e 0x18dc3f34a3f888a 0x145e28b84ee9483 0x138a521c2a905c9) (w 0x228c2fb4a4587f6 0x291e2e988a38c7a 0x1cca524c8a509a9 0x18f42438a4b8d92)) (q (w 0xea41d686aa949b 0xe741ca8520875b 0x294619b8350949f 0x166a44ac89506a1) (w 0xc1c2e7459b879e 0x15c42aa4a538ab6 0x295e29d85bc94ab 0x2966236846706d9))) (q (q (w 0x9ac52dc5250b79 0x27ca52ec3550bf2 0xfe450e49f388ca 0x16dc11f859a943b) (w 0x164c1b64a5f8b7a 0x15a2530c96d0b72 0xe6c458836d0796 0xb04165831a94c7)) (q (w 0x2a4010803c94cb 0x12542454a67815a 0x26e64dc826894d3 0x188a0f6c1ed0075) (w 0x1fc0b04a6b869a 0x29be1f485a894db 0x29c60e3853f0a35 0x18f2539c3e309b1)))) (q (q (q (w 0x12a45244a758e66 0x1f9c1a1877e94ef 0x290453cc495092e 0xbbc1734a41892a) (w 0x12545244a7b838a 0x29062478a4094fb 0x18f4394872b0e65 0xd7a395c61d0e53)) (q (w 0x1c9c30f46b58d6a 0x240e48186228e67 0x1cbe39788a109a5 0x1cea450c3dd07a9) (w 0x18f41878a7f8caa 0x1a3e354868e9503 0x1aa631e82d50e76 0x2a0e21e802d087d))) (q (q (w 0xc2a542c17d1491 0xf742714a87865a 0x2a0c1c1843c9513 0x2a3622d84de9517) (w 0x74a455c8ab113d 0x2a3e17182e50056 0x18f2548c1530efd 0x149c28548b5916a)) (q (w 0x2a5606182e49527 0x150c28d81e10c15 0x2a660e3851a952f 0x1abc1af4a9b8a86) (w 0x16a4322861c8d5f 0x146c01783808c8b 0x22bc2914a9d8a32 0x14ec30148af8a32))))) (q (q (q (q (w 0x2a863ce8982953f 0x2a8e0fa83a70ad5 0x1522552c17f0e85 0xf742734aa783ca) (w 0x111407a847c9553 0x1acc1af4aab887a 0x160611885808d67 0x14e2556c3fd0b75)) (q (w 0x76e285851103b6 0x18f2557c45b1515 0x20c008472f8e5e 0x4c44c18169025e) (w 0x5fc476877f0e86 0x1b2a3cec79d02ee 0x29fc31e46cb8db6 0x159402d83b28db7))) (q (q (w 0x1b6c18549838ace 0x1afe35f86e48db7 0x123c24a86330fcd 0x18f452584888dcb) (w 0x138c21584e49497 0x2ac629d85b694ff 0xf62559c05102d1 0xac1714ab586de)) (q (w 0x78c46a4ab785ca 0x2ee05d80da83c7 0x74206dc18f0561 0x140c2f341d18316) (w 0x179e28185ea8563 0x13c22f5c5030bd9 0x63c15744f18322 0x8760c6821c855f)))) (q (q (q (w 0x88a10fc18d043d 0x6341104223831a 0x7560c581d48443 0x17a22f6c4ff1199) (w 0x63411245e98a06 0x16662808598844b 0x15322a4c4ff0a91 0x14042cb454d89fe)) (q (w 0x152e27f854a8b2f 0x26d2466c50313dd 0x131c51848d58a06 0x27be2628a8c936b) (w 0x14d2103c185040d 0xd5c1bc453589ee 0x8260c2820886f3 0x14e229bc4f70a6d))) (q (q (w 0x13ec2ee453989ee 0xa960c382a48bbb 0x160a0ddc1830375 0x13e42bf458389f2) (w 0x8160c282048aff 0xdda0dec1830379 0x624276437786ae 0x2a362638a2089db)) (q (w 0x29ea505c0891415 0x12fc5344a7b81e2 0xeb61ac83ac94d3 0xa53ec4bf14f9) (w 0x192400146478c8e 0x192633281948007 0x652332c6670329 0x19ac0ca46678cd2)))))) (q (q (q (q (q (w 0x65633681948cd3 0xd7a335c6ad06bd 0x1cec31e435f8d62 0x18f639b863c8cdb) (w 0x1ada356c7230dbd 0x1c8c32e46b18e46 0x19c639186708cbb 0x199233ac7230ce9)) (q (w 0x1c9433546658e4a 0x1ade38b86ea8cd7 0x1aba333c7170ccd 0x1bfc33446af8e2e) (w 0xd7e37f835e8cd3 0x191a32fc6cf0cbd 0x1b3c35946478d9e 0x196634d86588d67))) (q (q (w 0xa342c69b0d09 0x62c00840038d36 0x66e0cd80108317 0x420c8c1910021) (w 0x63400841818302 0x63e0c78010831b 0x420ccc1990021 0x1edc008469b8f4e)) (q (w 0x1b7e3de80108d9f 0x42375c7c50021 0x1f2400846ff8efa 0x1c8e3e080108e2f) (w 0x6a2008c7410021 0x340d440098012 0x3e00781a8801b 0x6a627a835d09d9)))) (q (q (q (w 0x17b2276c4fd09e1 0xfec44444f183ca 0x4a454345ed87ba 0x1cde32b88ac8e4b) (w 0x1cee0068009031d 0x16ea3a0c32906a1 0x130c3ea477d879e 0x14b4297890c8f4f)) (q (w 0x1ede02b82208a5b 0x1ef600380c31421 0xc8418e82370441 0x1f1632b869c8f83) (w 0x59a3e4c8b50b59 0x22b603a88898246 0x16dc2de823f1309 0x2954379863c950f))) (q (q (w 0xc7255cc7e10fc6 0xcd43254abb8266 0x188c482848a957b 0x2416196849f0252) (w 0xd4a55fc7c506a9 0xb2406c49039206 0x5940a88155016e 0x2b062588a448593)) (q (w 0xd4a561c1dd0c95 0x244ae4ac58d3a 0x240a563c00d001e 0x16dc2de856f04d6) (w 0x15c43e449038a76 0xeb620883ac9593 0x1882565c36f07a9 0x255e4ab8acd8e52))))) (q (q (q (q (w 0x1392567c6a706a1 0x123c4ab4ad1898e 0x1f9c3f285d3095a 0x255e3ee836d0956) (w 0xc7c18d8139055d 0x2b4426d864095a7 0x2b563ee836d0856 0x16ea56bc7c506a1)) (q (w 0x12f43204ad98ade 0x17242a8861c95b7 0x255a2a8c921090e 0x171424449578f4e) (w 0x1b24392c6210e4a 0x195c53a87270d26 0x1f4456ec129065a 0x16a435e83d495bf))) (q (q (w 0x2b8e1ee84e495c3 0x1f842b883ab15c2 0x1f8c3ea8adf0c26 0xdbc30185250efe) (w 0x188256fc63f087a 0x2a7c5574ae18b8a 0x109424787d715be 0x18fc25684ab0fce)) (q (w 0x10ac56a843112ae 0x255e3d387dd06da 0x54a56ac4c709c1 0x2b2c21e4adf81aa) (w 0x2b52572c40b08fe 0x9c0c5495792ae 0x2ba62e885c895cf 0x260a575c6b30dd9)))) (q (q (q (w 0x1acc37d4aed8b0a 0x14d237dc2330afe 0x5a2374c6650dd2 0x2fc4ae4aef8106) (w 0x1f5a578c43f1506 0x3740b44af388a6 0xdb4579895695eb 0x3740b249578fba)) (q (w 0x48c0a94af38246 0x22d645a85a895ef 0x2a7257cc5710b51 0x102c21f4afb8a76) (w 0x2bfe2c485b895fb 0x1c92580c32b1119 0x16ba392c49f0252 0x255a328c3550ca2))) (q (q (w 0x3243de49b5936a 0x2c0e16586388f7b 0x16da582c2cb0bcd 0xeac5264b078a4a) (w 0x111c52387e4949b 0x18cc58286389613 0x138c26287d6960b 0x2c2e4ab84af0796)) (q (w 0xdbc45785ed0fbd 0x195c361870107aa 0xfe41d587e30e72 0x138c3f084ed07ba) (w 0x2c2c582863f0c1e 0x12bc3f283670fba 0x1f5458487e712ae 0x1ae41bc45ed936a)))))))) (q (q (q (q (q (q (q (w 0xf142b249b58cd6 0xff455283529613 0x2a962dc85b704d6 0x2c2e2aa822d0b05) (w 0x1f745634b0d8ab6 0x2c3e0bb8932958f 0x29e62478a790c71 0x2214588c01906f1)) (q (w 0xc32589c3e907ae 0x6543e883230452 0x17442eb8a410c6e 0x8a6247879b0fb6) (w 0x6a4114847f0b91 0x1b8458983ab0902 0x14c433586b30d72 0x16a42d685270a66))) (q (q (w 0x124424987d30fb6 0x1c3c336865507d2 0x1c0439c86c30e6a 0x132432042298cae) (w 0x1cba520c7d70903 0x1704451472f87d2 0x1abc37c8b0d162b 0x1bc41d58a4d081a)) (q (w 0x3bc3b04b0d94ea 0x1354264817d087e 0xeac2758554962f 0x2c662b785850fc2) (w 0x18e458dc32306a1 0x13ac5884b1d891e 0xeac2aa83d707aa 0x8a43f185850fc2)))) (q (q (q (w 0x1bc43618b1d0ade 0x19b453a87390d4e 0x133433586b90fca 0x1f4c3ed8493099e) (w 0x8a63f28449089a 0x1aee00c80030d75 0xf5c5898411008e 0x29342ac848b110a)) (q (w 0x29d437886c90756 0x2c7e1f487390d86 0x2c4c20880410d75 0x121c245888507ae) (w 0x3bc21f404187d2 0x2c8620586bb8992 0x1acc37081a90b92 0x149c58f80410752))) (q (q (w 0x1f4c3ed85a90be2 0x1d84224844d0f36 0x1b2439a870f08a2 0x1c0439c86c314ea) (w 0xdb258fc3e90cae 0x18e4591c4b5096e 0x2c865908a4c964b 0x16ec593c26b06a9)) (q (w 0x16a2594c4d707ba 0x155458988850a0e 0x195c37886c30e02 0x1bf2595ca750e72) (w 0xd1431a4b2d8c96 0x17cc0bb85d10efe 0xa3c1468525158e 0xfac3a185bb0b6e))))) (q (q (q (q (w 0x23e444984d307ba 0x1f9c39c87351492 0x28d62158a34965f 0x2c12598c28d158d) (w 0x294c2464b33946a 0x103420886aa94a7 0x156c2b9820314a6 0x149c27583710b52)) (q (w 0xdbc00c88af0fbe 0x1f8c1f4888507ae 0x1e6c3e987db0fba 0x257259ac3ab0fca) (w 0x2a0c0b381550096 0x10dc3eb877f01a2 0x122c20581230252 0x29d436483ab149a))) (q (q (w 0xf5435c8b1081a3 0x1134266866b07ae 0x146c0ef85bc966f 0x2b1c1ea853f07ba) (w 0x10dc21e80d706de 0x10a457b848c81af 0x35c3eb44378816 0x34424b877f086e)) (q (w 0x164458c836d0fbe 0x189431586290b1e 0x2cd41d5863f0fba 0x1ce4361863d12de) (w 0x1c3c53a86c90de2 0x13b430887d10e6a 0x1d82068c60f0fc2 0x1f5c4768b1708a2)))) (q (q (q (w 0x2934245840b0246 0x23e453a86c90756 0x13ac52940d78e72 0xeac2668b3715ca) (w 0x16da312c4910926 0xdbc1ea83dd139a 0x5f43b049cd887a 0xc8c4768ae586a2)) (q (w 0x102c2468123086e 0x10dc4d98416886f 0x2734205848d0246 0xeac3e987db0c4a) (w 0x224c387866d0d4e 0x29d437886c90e6a 0x1dfc24787390d86 0x2cd406880d7092e))) (q (q (w 0x1ce4361863d12de 0x1f5c276870f0de2 0x1f9439a8a750d92 0x18443e8860f0fc2) (w 0x4a454840d18c7e 0x2c5424640d78246 0x15541b6842f01ae 0x15bc31586290b1e)) (q (w 0x1f4430787e10fba 0x29d437886c90c22 0xf7c58640d7888e 0xd4221bc4d307c6) (w 0x1d84191862b82fa 0x26ce21684570c76 0x56429283cd0b6d 0x174446a82cd0be6)))))) (q (q (q (q (q (w 0x27aa166c4470c76 0x2a9426c853f07ba 0xd1c1a28ac70f3a 0xdb423e82cd0646) (w 0x123c24b877f1366 0x34422380d7086e 0x25bc59a859f0fae 0x1b2437886c311f2)) (q (w 0x18f4353870f1126 0x19b439a8a750e72 0x1f8427687d10756 0x290431f860f0c22) (w 0x1f4c3ed87dd0fce 0x3463ea87e50fb2 0x6a206bc5330be9 0xad42e585f50a4e))) (q (q (w 0x1acc37080d7032a 0x1874310857d0af6 0x224c490844d0892 0x1cd453a872f0e1e) (w 0x15c430e40d78ba6 0x12542e980d7059b 0x2cda06bca751242 0x175c2e488a308fe)) (q (w 0x1acc37081950352 0x149c299853104f2 0x1b0c1f485a90b5a 0x25bc39a870f0e72) (w 0x14c624884930c7a 0x1f9406b84cb01a1 0x15f63ed87d30f36 0x10f24d9c447163d)))) (q (q (q (w 0xdec2e489cd8816 0x149c2f887df0352 0x1b8444082310b5e 0x1f6c35786b30df2) (w 0x220622383850fa6 0x121c4e6c36f1399 0xfa444083a9110a 0x1f5c2648449088e)) (q (w 0x1b2c3618b210fca 0x1e6c06b87350e1e 0x1ce42be87db0fa6 0x26cc2288761088e) (w 0x18f44b7872f0fae 0x183c11448818fca 0x1e6c06b87e70fc2 0x22043f287db0fa6))) (q (q (w 0xc2088a528453 0x13ac2ad8043040a 0xf5c59b857506ea 0x8a41d58b2b110a) (w 0x1c3c36586c30f36 0x1ad453a86f10e6a 0x1abc33b866b0d72 0xe143e987db0926)) (q (w 0x1f941f487390afa 0x14c2114c8810922 0x15f41b18b050ade 0x1f843078881091e) (w 0x1e6c3f280d70fce 0x65206bc7db0fa6 0x16bc2eb853183b2 0x149c275889f0a1a))))) (q (q (q (q (w 0xfa45958b130aea 0x25bc39a88930e3e 0x8a406b83ab0c7a 0x124433586b30d72) (w 0x15f41c288810926 0x1f4c3ed87390d86 0x105a06bc7e50f36 0x30e221843d0186)) (q (w 0x1d843eb84c90f39 0x2ca2114c7e508a2 0x8cc2bf457d8b0a 0x1f9c2e9861d0c42) (w 0xf7c35786f90afa 0x1f4c3ed822909ae 0x248433686a70fc6 0x1f94224844d14ea))) (q (q (w 0x1be42bf42298fc2 0x15f629e85188467 0x2c84114457f86f6 0x111c3eb84510ec2) (w 0x1f9439c88f901ae 0x183c2c28b2e8453 0x14944e348818fce 0x22042e985f30c3a)) (q (w 0x29d449087351126 0x1ce447c84d307ba 0x1f8452384369103 0x1ce447c82291102) (w 0x1f8c3f287d30fb6 0x184c320422981ae 0x1f841d58b36886f 0x1f4c3ed85851632)))) (q (q (q (w 0x12543f384910926 0x125458e87e69103 0x18943e849b3899e 0x18fc30786110fc2) (w 0x1c3c37888811366 0x29d436186cb0d4e 0x1f6c39c866d0e6a 0x12543f387e50fa6)) (q (w 0x111c06b87e30452 0x15fc06846258fae 0x161458c84ed0fbe 0x1e72440c7e70996) (w 0x3441b18b050c7e 0x30a3cec7e70996 0x2c1431f85b70732 0xf74068836308c2))) (q (q (w 0x1f9c265879d09b2 0x1e761ee8a5c81a3 0x3443b0817d09b2 0x1f9439c88f91102) (w 0x1a9c44986f10fae 0x123c336873514ea 0x35c3f18229092a 0xdec28c40d18c4a)) (q (w 0xe641ca85b681af 0x16ec1ce85b88453 0xf5c58883d48c4b 0x26ce07a84429103) (w 0x271e1de83b907a9 0x16a42d783c10b01 0xdbc22145818a4e 0xf041dc85549523))))))) (q (q (q (q (q (q (w 0x1ade35b86f88783 0x1352552c64b0ddd 0x1b7257bc35111f6 0x174c1664b0d959e) (w 0x148c1cc851a9623 0xc841a082209627 0x2c1e583850a962b 0x16da587c329161d)) (q (w 0xdfc2214b1787ba 0x2c7615e82ae9633 0x2c861908b1f863e 0x2ca61cd83a111c1) (w 0x86c595c137063d 0x3442f687d8965f 0x2cd650e84e28bdb 0x131459a845309c1))) (q (q (w 0xd8c1ca80c2966f 0xd8c1bd80c29673 0x2cf659c84e49677 0x2a1e1b0853d150d) (w 0xa5c59fc40b0b99 0x17b422c8b3c9683 0x3443ec87d7098a 0x260c29e84ee81a3)) (q (w 0x17b6307858511c2 0x1c16451870506a1 0x240c1ee8b0d09ad 0x2c6607f8b189207) (w 0xfa4452c8a509ad 0x1fc0bd87429687 0x23b40b38aa10ec2 0x14da476c7d702ca)))) (q (q (q (w 0x3e43eb453795d6 0x59c012807f12ba 0x1d40b3495d82ca 0x146401781d09543) (w 0xaec06d4aeb8a36 0x73c5a2c2e905ce 0x117c2214b4781fa 0x111c303437b86f6)) (q (w 0x110c03a8ab49693 0x2cc42034ab582d6 0x2cc62dc85b703ce 0xdb25a5c54506d9) (w 0x35a5a6c45f08aa 0xe5c54e40d78a82 0x11a41b64b4f8a32 0x10c44fd4b5188e2))) (q (q (w 0x2d5629d8a9f16a7 0x221e21583c9110d 0x2d5e1b1854513f5 0xd425acc5870b6d) (w 0x77429b4b5b8656 0x2d7619583528a6f 0xac0f082df03a1 0x181216fc4430a3e)) (q (w 0x1ad25afc5e105da 0xd0431c4b61883a 0xcf431b4b638b1a 0x3141574b658bc2) (w 0xe744fd4b67863e 0x19d41024b6986c6 0x1c3c2e446758c92 0x2db62758b6b8e6a))))) (q (q (q (q (w 0x121421e836f1109 0xab417444858816 0x178c176860696df 0xcec153831c96e3) (w 0x2dd616585ea96e7 0x2b1a5bbc4c90fad 0x15742c48b79952e 0x182c2f183671662)) (q (w 0x1f7429d8a9f13f6 0x12242058af096f7 0x135c47681230262 0x2b7436886cb0efe) (w 0x1f5c24a86570e72 0x2dec3f183e911db 0x1f9c06887d71676 0x184c3e8863f0fb2))) (q (q (w 0x48c4ae4add9482 0x2d5c545840b0912 0xfa41f587e30e86 0x1b2c06887dd11da) (w 0x1f9c24a87d70e72 0x18fc30987d115ba 0x18e23a1c7d91482 0x23b6307858d068e)) (q (w 0x1d0c4aec60f0c81 0x182a3a1c7d70992 0x2b762a18a4185e2 0x151c2dc81e70c15) (w 0x255a5bdc58515e3 0x5925bec36306ce 0x28c44ab4b7f8c7e 0x15240cf85ea92af)))) (q (q (q (w 0x2e0e50e88e09703 0x1f5c2628b3d12ad 0x170432247438e86 0x1f8c55c83e90ae2) (w 0x1f8424a8a4d0756 0x11c2bb86aa8c8b 0x156c2aa837506e2 0x14ec3ef84eb0a16)) (q (w 0x1c7c3788a690c8a 0x29d420684110d96 0x1f6c52687390e6a 0xeac068879b0fa6) (w 0x191629284950fc2 0x15bc2b88b310fc5 0xd9c2e885e30c3a 0x27ec301860b06c6))) (q (q (w 0x3443ee86570e4e 0x1f9c32284950fc2 0x194a4abc7430fb2 0x184453c465387ba) (w 0xd141a38ac694f3 0x18fc2ef80c29663 0x1f5c59886390c76 0xdbc24784970efe)) (q (w 0x1cbc1c48040967b 0x22142d4856f167a 0x14ec2a187e307d2 0x3443cd87d30a0a) (w 0x14944ab87d90756 0x1b2c36186570e02 0x1063a187e10e72 0x294c10184110005)))))) (q (q (q (q (q (w 0x124453c86b50fa2 0x1e6c3e987db0926 0x1e6e2aa856f0ab6 0x293420584c90879) (w 0xdd41b887d70f36 0x1f7c275850b06de 0x1c7c38786f10082 0x1ce439a8a750d96)) (q (w 0x1f643a187e10756 0x1212020c52512ae 0x121624584870992 0x14da243c59116f1) (w 0x22142d685a90716 0x15bc24387e307d2 0x14142f787d30fb6 0x14641ee8aca890f))) (q (q (w 0x78428f45378b6e 0x1f8c442836f167a 0x182c2f084870a6e 0x147e24884930c06) (w 0xa7c3e782f315c9 0x182c2e885cb060a 0x15bc53c87d10c06 0x1f7c27585550ab6)) (q (w 0x1b0c38786f10a3e 0x1cd453a869d0e02 0xeac27686570e72 0x255c3ec87430fc2) (w 0x1f8a28fc04101a2 0x121c24285378a6e 0x1f5c06b836d076a 0x1c0436186cb081a)))) (q (q (q (w 0x1f7432b8739149a 0x1d0c3f083ab09da 0x17842ef851f0fb2 0x255c06880410c06) (w 0x1f443088320876b 0x17442e58297060e 0x156c09181f50c06 0x1b2c38786f10916)) (q (w 0x13ac39c873514ea 0x10428f83b50fbe 0x1f841d580d112ae 0x123c55440418e86) (w 0x29342e0861c876b 0x1c0439385a9076a 0x1041d586571572 0x1d0c3f087e30ae2))) (q (q (w 0x1f744fd85250a76 0x1f9c0208b7d01a2 0x1f5c26280c2876b 0x15bc583848586de) (w 0x1c7c3788a1d0aaa 0x13ac39a8a751572 0x1f743f383b50fbe 0x2df43a187e10756)) (q (w 0x243c56a43b58082 0x150402087dd076a 0x22844f7448781a2 0x35c16f890f06de) (w 0x1ce436187d7098a 0x1f841d584ed0fba 0x121c30583b50e86 0x160a06bc0d10082))))) (q (q (q (q (w 0x168411681db0d6e 0x15542ad838f077e 0x1c7c37883d50a16 0x1ce439a8a750d86) (w 0x35c3ef84eb090a 0x1045be83b50c2e 0x1f6c3a187e10756 0xeb2020c0d10bde)) (q (w 0x5f453e40d7881a 0x3443eb84630ec2 0x1f9a0edc041088e 0x18ea16fc1db12ba) (w 0x125c2b7877f1662 0xfa439785a9091e 0x150c32b87e30e02 0x111c29285fb0a76))) (q (q (w 0x3440ed87e70082 0xfa447087e2875b 0x165429b43b587ba 0x2a6c1b78ac7110a) (w 0x1f745a68b5f0a32 0x76c3f3804101a2 0x121639c86c3075a 0x16f2243c12302c9)) (q (w 0xf543f1851f87ba 0x2bac1b781df110a 0x1f5c24285190a36 0xb7c27687390d86) (w 0x25743f042df875a 0x76c3f382df0756 0x48c0b042df96ee 0xb7e16f87d8875b)))) (q (q (q (w 0x13520edc1db0fb1 0x1d84372848582fa 0x1f745a684630b16 0x195c36887d9088e) (w 0x76c3f3860f0bf6 0x121229bc0d10082 0x142c1ba83710f36 0x19141d584eb0fce)) (q (w 0x1f6429285370fc2 0x1c7c36586570da2 0x29d437887350e1e 0x1ce43eb84630ec2) (w 0x34422382df0fbe 0x5f426c45378082 0x1f640ed87e7076a 0x118c3b086570da2))) (q (q (w 0x10406884470fae 0x12143ec43b58a6e 0x118c3b086570da2 0x34402084470fae) (w 0xdd41b8879a890b 0x1e6a29bc4eb0756 0xf6c28883e3002e 0x1f9c242853707aa)) (q (w 0x1f841d584eb03b6 0x1c7c38786f1076a 0x1cd453a86c30d96 0x1f6416f87df0e72) (w 0xb7e50e8b5883b7 0x1f5a1dac4c702c9 0x34402081db08b6 0x34654b8aea8083))))))))) (q (q (q (q (q (q (q (q (w 0x240a0edc28d0b7d 0xfa457c44858656 0x168603480a28a6f 0x1c92322c5910c69) (w 0x161c1b646b7865a 0x1c9607c897e8dcb 0xa0614086650d05 0x19962a3853b03a5)) (q (w 0x17242e782b70bb9 0x53a341c1a9056f 0xa342dd474380d2 0x182c17980d08eff) (w 0xdb42c58b0481a3 0x183c4d5479b8c1e 0x1b5636a84d48fa3 0x12e2335c66b0d71))) (q (q (w 0x9f432546b986c6 0x6cc28647d984f2 0x2c9c2de47db8a5e 0x1f7e1e289e48fbb) (w 0x16145948a3506d9 0x1f8e44886dc8fc3 0x11ca3f3c1e70b79 0x1f52450c36106ce)) (q (w 0xe3c28540418082 0x80e101855a92af 0x25fe1b3858f1609 0x294e2a182f70c15) (w 0xd5253cc3dd114d 0x1a7426c85f90b4e 0x1cd432b88f91126 0x3dc0b24aa98e72)))) (q (q (q (w 0x11ac48784e29573 0x1e6e487879a958f 0xa9615286850d69 0xdb2342c5e10c0d) (w 0x221c3014acb8862 0x2b1c2724ae58c66 0x2be648784e0958f 0x16da582c6550619)) (q (w 0x16da583c36d079e 0x163c3198b278bf6 0x2cc616386348c67 0x36a59ec42d0bd5) (w 0x2d6617182e701ee 0x12225bbc0ed02d1 0xd0c3c04b798252 0x2df624a84970ffe))) (q (q (w 0x1d8a5c2c12f0f41 0x85c1904b8781de 0x2e2e02b818c9713 0x2d7624a88fd16b9) (w 0x1ff43f78451170d 0x2e363e288ce970f 0xc825c2c1311709 0x174c3fe4b8f8436)) (q (w 0x2bde2288af69723 0xdb25c9c33106a1 0x160a5cac4b1095a 0x125c5874b97877e) (w 0x2e6e19283509733 0x6524a4c3fd1291 0xc825cec26d04de 0x2b125cfc31f057a))))) (q (q (q (q (w 0x1e82562c6570652 0x2e863fa800f001a 0x2e825d1c3eb0e89 0x2141334ba18012) (w 0x2e961458264810b 0x184c5d3c217063d 0x2eae14282649753 0x2eb64dc81d504d1)) (q (w 0x27ca5d7c2bd0c6d 0x99a16fc46505be 0x70c28d4bb18516 0x16ec2b086409767) (w 0x131c0998166976b 0x4ec09c87a0976f 0x159c1e383b29773 0xd8c23d4bbb8ada))) (q (q (w 0x1fd45d0447788ee 0x55405c815888f7 0x7c41d28a669743 0x7940ea4bbd815a) (w 0x2f060e18262977f 0x31618f80c50635 0x2e8a5e1c23b0b75 0x2e8e3e787ed010e)) (q (w 0x25ca5e2c3e90fd9 0x267c4ea4bc78252 0x180a4b9c32d12e6 0xa7c2e5499f96a6) (w 0x27ec5c08a0896a7 0x2e062b7855693f7 0x63a5e4c2c1055d 0x25925e5c0c1004a)))) (q (q (q (w 0x22f25e6c19d050a 0x215a45ec9db03fe 0xf0c2034bcf94aa 0x8ec15e834a97a3) (w 0x266e0fa899a97a7 0x63a5eac2e10641 0x8545904bd78182 0x2f6e0e582e697b3)) (q (w 0x2f760c6818b04d1 0x146429181e503a1 0x2f8614f82d297bf 0x22625f1c0cd0239) (w 0x3e43af4be582f2 0x36c1724be78ed6 0x2d140e9819f03c2 0x18d41e784b897d3))) (q (q (w 0x1a441854beb8c6e 0x2fbe277856897db 0x19ae1ab866b06ed 0x26425f8c68104a1) (w 0x110a4c8c35d09ea 0xb4a5f9c3a10732 0xc225fac69d0d0e 0x275a5fbc2d30492)) (q (w 0x275e222843f0052 0x2fe65f480271689 0x148a548c4471521 0x17d25fdc0270052) (w 0x3dc4784bfd8ba6 0x2c5418e4bff81fa 0x140058104962b 0x300e5ff816a9803)))))) (q (q (q (q (q (w 0x2f5a4d6c1f51359 0x301617382e301fa 0x213a38dc71b0c3d 0x14ec28d4c07836e) (w 0x302e0d582509813 0xb9252dc3dd14b5 0x18e24ffc0f713fe 0x13ac2ab4c0d8b2a)) (q (w 0x13b45754c0f83fe 0x1b964b686e49823 0x6ac4fb4c138b76 0x305e122800c982b) (w 0x172a60cc13102cd 0x15142db4c1b89d6 0x159c1e3856c983b 0x307e1f685ae878f))) (q (q (w 0x1e2a603cc070fe1 0x27140204c21866e 0x308e0998164938b 0xf5a612c5890acd) (w 0x9cc2d54c2787d2 0x26fe4df866c9853 0x191c33c4c2b8656 0x6341314c2d840a)) (q (w 0x240c5800d0012 0x243d24c2f801a 0x5a2618c80b001a 0x30d60758c338116) (w 0x99261bc5bb0ff5 0x2b9a61cc2150112 0x2b9e132826300a2 0xc62618c00f1861)))) (q (q (q (w 0x8540c64c3b855e 0x30fe09d831e987b 0x30ba062c0c515cd 0x31418f4c2f801e) (w 0x179a620c20b018b 0x18e4621c6350862 0x1c6e38d85f4988b 0x16e42de83cb1309)) (q (w 0x312604589b6988f 0x312e072813902d5 0x66a626c4470235 0x632627c0890116) (w 0x98c133820d0116 0x1b542fb4c51850a 0xc8411b831c8dab 0x3156076816498a7))) (q (q (w 0xc6a62bcb130701 0x7841314c598586 0x310c5b14c5b83ce 0x310e1a0858d0c1e) (w 0x2b4a62ec36f0a45 0x27242f34c5f8682 0x2dfe5bf8c529393 0xc7a630c5911799)) (q (w 0x105a631c20b136e 0x3196221838306c6 0x17a262cc2bb18b1 0xfdc41a45e99392) (w 0x125c3cc49c987d6 0x7241344c67892a 0x4ec09c87b298d3 0x72c0464c6b900e))))) (q (q (q (q (w 0x289c6324c6d93ae 0x1e5c228875c944f 0x152e5f9854a98cb 0x2d12637ca1d0b79) (w 0x13b428d4c718392 0x201c24b878298e7 0x31de2c285b898eb 0xf5a63cc3ab07a9)) (q (w 0xf340ac4c7b8756 0x1a2a63ec4b109c6 0x42345c4c90272 0x31fe04580870112) (w 0x28a64f1802f1451 0xba2640c1011269 0x184c5dd4c838392 0x321e09d8164990b))) (q (q (w 0x40403f80831269 0x1f2c29688729913 0x14b627b85d30bae 0x4ec0b38053063d) (w 0x138451884ba9917 0x323e3098220991b 0x2f2e0b38bcb0639 0x324618c80c11875)) (q (w 0x2f2a649c4eb0fed 0xc5c1344bcb9916 0x85c6424c8b8c82 0xd9427f8a9c990b) (w 0x12ea64bc4fd192b 0x25c264cc36106c6 0x3264519497198ce 0x2fec0e682669937)))) (q (q (q (w 0x327e0e08084993b 0xd3a639c61318e5 0x10041b64bf597ea 0xac1334ca187f6) (w 0x32965eb8ca3804a 0x12e2653c2e705c6 0x10c459183c9121e 0x32ae1078c249953)) (q (w 0x181430383a1154d 0xd8c553860a995b 0x32be65685eb085a 0xc72658c367080d) (w 0xb041658a6500ae 0xfa426b4cb38c7e 0x99c0298222996b 0x7840ce8c5b196f))) (q (q (w 0x149c2d54cb983ce 0x287454345ab84e6 0x4c0184cbb86c6 0x25c26c83d90726) (w 0x2c0c4d5401387d6 0x32a431c40318b0a 0x14ec2dc40978c6a 0x1ce436183d68727)) (q (w 0x9924d5c4c30756 0xcf431a4b0380ea 0x2292654c6110bc2 0x287426f4cbd87ba) (w 0x33062c28634997f 0x1812661c17d15ad 0x33162f0863b0586 0xdb2663c3ab0915))))))) (q (q (q (q (q (q (w 0x13145574cc98806 0x30c0038382955f 0x15c445a4ccb882e 0x7bc1d0854c916b) (w 0x7fc2ab4ccd8c02 0x33462a1851a999f 0x18ea669c48f0c71 0x2afa66acb23068e)) (q (w 0x22a431e4cd782fa 0x62c60248a989d6 0x20ec228876a99b3 0x280607b8a0099b7) (w 0x28c4270839d1595 0x2d62518c4c709ca 0x1022565c19f037e 0x137c66ec36306ce))) (q (q (w 0x338666d884699bf 0xb8a671c3ab10f1 0xe645454ce58582 0x14c1314ce7887a) (w 0x12ac2cc863a99d3 0x86446d459986ce 0x33a6674826691b7 0x33ae1b08a5911fd)) (q (w 0x311c302842d0dc9 0x3e45ee46e58c16 0x33be09c893499db 0x25a2678c547188d) (w 0x182c670496981ee 0x11d43014cf3888e 0xd94281836b09fe 0xc7c10a8bd699eb)))) (q (q (q (w 0x26f42d64cf7863a 0x1cbc38089bd891e 0x1fea67cc3e90cae 0x125c2454bc5978a) (w 0x94c0fa856a99f7 0x33fe069812099fb 0x241e1948177120d 0x34065a882f519fd)) (q (w 0x340e07280eb0f41 0x166a503c0c7140d 0x13fc553459b8a02 0x2d963088b64954f) (w 0x232a5ffc10117fd 0x3b468148cb8992 0x23ae26488ea9a07 0x2d8a597c613165d))) (q (q (w 0x3c39d4b638c1e 0x34160758aee8e77 0xc2630c1a518c1 0x40c64140318c1e) (w 0x2ce61cd8b389907 0x300a5abc36516ad 0x6244c84c039196 0x341e31f8a2a9323)) (q (w 0x1f82621c1a31885 0x1c5a347e18c1e 0x30b60c28c2c968f 0x32b2518c4ff1461) (w 0x69466a4cad92ce 0x33c60ce8cf099ab 0x2982680c1a71a01 0x12fc5ae4a61834a))))) (q (q (q (q (w 0x14b62ea852c96bb 0x2ad2636c02718d9 0x13040094ab58992 0x33e62608cf88027) (w 0x32d2613c4c1184d 0x12fc5cc4cb58982 0x2f360d28bcc9733 0x1cba5ecc00b17b1)) (q (w 0x130c526472f8982 0x17b61b085ec949b 0x30c257bc17d15ed 0xcdc4bd4c319016) (w 0x342e2e987fe9a13 0x1432600cc010279 0x144ba4d0d89d6 0x7c0dd497582d6))) (q (q (w 0x20e41f5875a8377 0x1cfc1f587869a1f 0x33a411c82229a23 0x3dc5214d1384c6) (w 0x345e1e183b29a2b 0x34661b485011305 0x346e27f85010b71 0x259268ec20f09d9)) (q (w 0x2ae268fc1cb037e 0x15c5734d21825e 0x34962b184ec9a47 0x153628d8b130a99) (w 0x3a693c0f70319 0x149c43f4d159a2a 0x22460c4d2990e6 0x34b604388de9a57)))) (q (q (q (w 0x872697c1c716b1 0x159c698c56500b6 0x34d60ef8b589a67 0x62a69bc6150c81) (w 0x5a269ccc050392 0x345469c4d3b810e 0x34fe16586049a7b 0x35063a783ed1055)) (q (w 0xb926a1c0d302b1 0x1cc26a2c6050582 0x3c5ee4d47865a 0x3400787169a93) (w 0x2d126a5c8670012 0x315c2914d4d81fa 0x353e080816898af 0x21226a8c4ed0a99))) (q (q (w 0xeac2ad4d538ba6 0x355e31f81669aab 0x27626acc0dd02c1 0x109c21f4d5b8992) (w 0x357e10782629abb 0x1ca1d2c3a50079 0x323c18e407387a6 0x323e00580bf0632)) (q (w 0x18e2622c6111889 0x17a43224d618b22 0x8e418d4d638b22 0x359e25889f09acb) (w 0x24006800f0321 0x7d418d4d6989fa 0xa9c39d4d6b8aae 0x35be007818a9adb)))))) (q (q (q (q (q (w 0x21f26b8c4270bd5 0x127c3cb4d738ba6 0x1a6633486989aeb 0x17d24fdc43113f5) (w 0x25bc4ed4d778a4e 0x7146b682e49af3 0x1f6435a4d7b8056 0x35fe49d84ec9afb)) (q (w 0x159a6c0c6110c69 0xe5c4f24d838c26 0xc6a4f2c43f088a 0x31645694d858646) (w 0x177c21586069b0f 0x9c01282e69b13 0xe741cd860a9b17 0x363e15385ea9b1b))) (q (q (w 0x15326c8c23b19d1 0x3ec1724d9383d6 0x365e0e582e29b2b 0xb9417381c71ad9) (w 0x1ca639487309b33 0x2f6a6cdcb3d0c15 0x72c62b4d9d8202 0xc726cfc4ed168e)) (q (w 0xf6a6d0c611067a 0x13926d1c7390d86 0x3fc5f34da588b6 0x34007875e97cf) (w 0x369e3b780090ede 0x3c00680090e45 0x6fc1734da990be 0x240c64dab85de)))) (q (q (q (w 0x243d54dad801e 0x36be417800f001a 0x36c641881b70fd9 0x2692154c2a905c5) (w 0x14ec57549a58c1e 0x36d61d5882a9b67 0x36de0d581f504c5 0x1fe24fcc9f91505)) (q (w 0x1eca6dcc7e903fe 0x1eca6ddc6ff092e 0x36f6006800f0012 0x36fe0ba81710e79) (w 0x992461c8c317c1 0x370600280270446 0x31ee3fc8c7b0fd9 0x36f26e1c00d0021))) (q (q (w 0x2436f4dbd909a 0x216e42d800d001e 0x19b26e2c1b717c1 0x11c1034bf197e2) (w 0x62a103c3090616 0xb2c0d18cb3191e 0xb1c17182e50056 0xa7c61542cb8582)) (q (w 0x17d42848be09967 0x195c33687190d1e 0x181c518860a9b8f 0x17445a44dc988de) (w 0xe7c04d803a9693 0x59405c811b0077 0x26e31f80e502d2 0x2e628184ff0c05))))) (q (q (q (q (w 0x305e029804b182d 0x36ba6e5c1e70525 0x34e26e6c2f505ee 0x30126e7cc3912d2) (w 0x21c5d24dd199d2 0x7060e082669ba7 0x17d26eac4c702cd 0x133c1a84dd79aa6)) (q (w 0x29d435389210e62 0x12843594dd98cda 0x2af61988abc9bb7 0x23c2455c5d31155) (w 0x377e61a8ddd8262 0x5926f0cddd02cd 0x378e0998bcb9796 0x379614182871245))) (q (q (w 0x128625284a10d69 0x376a539c44d14e5 0x72c6c94ddb894a 0x21c5db4d9391c6) (w 0x37a60d58be09bcf 0x375a6f5c01b0379 0x37a428d4dd78a4a 0x4d609a88f09bd3)) (q (w 0x2d4a6f6c12f1259 0x21c0b34b539aa6 0x2a4c0dd850c9bdf 0x19c40de41bb8a4e) (w 0xc9400d81bd8c92 0x1a9c347835117c2 0x37c614f866d0d52 0x2d626f9c21904c9)))) (q (q (q (w 0x1bcc2ab42a98552 0x2fee5fd8c569beb 0x23c26fbc1311441 0x14ec3024df98116) (w 0x33460e18cd09bf7 0x311a119c6670465 0x18f2333c3930472 0x19b26fec5711bea)) (q (w 0xa144914b05960a 0x16244914dff8512 0x380e2568ca09c03 0x381e2728e0589c2) (w 0x307a704cac114b2 0x37b43c44e0b84fe 0x23c40bc81730ed6 0x21c04580890e9a))) (q (q (w 0x383e02b88f09c1b 0x3846072812f02c1 0xcac4818b431089 0x244c32b4e13892a) (w 0xcac70ac3510d3a 0x7d413582649c2f 0x1d3270ccc2b1602 0x12544528e1b87d6)) (q (w 0x3864414883b010e 0xa7c32084bd098e 0x75270cc8050fde 0x9a413280eb03be) (w 0x1dac3a6808702c2 0x48c0fa817d02fe 0x131c36d8c2b1076 0xa7c1958641097a)))))))) (q (q (q (q (q (q (q (w 0x386670c88050fde 0x9a406e81ab05b1 0x5fc3a6808702c2 0x125439488471c26) (w 0x20ec347812303ea 0x19b436d8c2b1052 0x386432084bd098e 0x201419587ef053e)) (q (w 0x2d265a4862085b3 0x2fc1328ca31c1d 0x188c2a9848a9c1f 0x1dac6ef87888aa7) (w 0x59c05f817902e6 0x26626efce0d02d2 0x48c18586951202 0x38340b4816701ba))) (q (q (w 0xb6431f829f1c2e 0xb6640287ef0656 0x229a34ac1ab04c1 0x384e41d898d19c2) (w 0x248a70bc4c71075 0x31da70cc345068e 0x23f41aa4e1d8a7e 0x18e43128b2291fb)) (q (w 0x15bc6694e1f8b22 0x25bc47c85ad09ae 0x1382669c6a30d4a 0xfbc6be4e2194b2) (w 0x388e2c689229afb 0x2de25dfc027177d 0x107c2ee4b79892e 0x19c633886488bbb)))) (q (q (q (w 0x6f2712c5e11245 0xb4c4cc801b03b2 0x371c1928327053e 0x1eb441e8847157e) (w 0x1c342e5866d0d1e 0x6f63f7829f14ea 0x163c2a38b510c15 0x16444914dc785ee)) (q (w 0x38a641f8dc71c4f 0x38ae3f7829f1009 0x223259fc5d1167d 0x3944794e2d84d6) (w 0x1382479c16502ce 0x377a717cb3508ca 0x1b6a6efc17f1c2e 0x34c48981530246))) (q (q (w 0x131c4448bec9c2f 0x5f41a7883b0d3a 0x248c14f8e170ed6 0x9ac14182871c32) (w 0x22266ef874d010e 0x2fb67088c351bc1 0x244c13281f5137d 0x1d340438889053e)) (q (w 0x1fbc4028e151bbe 0x23c2444c2d91092 0x2fb44798089025e 0x141c6f848f3986a) (w 0x11fc1ea85ad03ba 0x211465a83e914de 0x25bc71485cb0b9a 0x178438686c311f2))))) (q (q (q (q (w 0xa7c53a87390c7a 0x20ec2e8856f037a 0x18fc26386370c72 0x20f4489882911e6) (w 0x212412387ef0f5a 0x2224193832305b2 0x4c46fc41bd900a 0x12f40b28169025e)) (q (w 0x1a1c4cc80dd0cda 0x9ac1aa869d0d4e 0x5a470781668a0f 0x5a40978df897db) (w 0x4b45404de182ca 0x190c13181f51be3 0x2f840d581d90c92 0x335c34780df01c2))) (q (q (w 0x263441d866d0d52 0xa7c3d6883d1032 0x4bc05b81529bf3 0x22c04488f11bc2) (w 0x37e42638de197da 0x1fbc0de876b0a0e 0x222419283270646 0xb1c08c41bd900a)) (q (w 0x56431b815b013e 0x23cc069863f02a6 0x27e14182871246 0x284283c42f02b1) (w 0x131c27084e31942 0x27c3b5817d1076 0x27e6ef874d107e 0x244c13381ab1185)))) (q (q (q (w 0x21c04f88050fde 0xc8c0de8ddf0e9a 0x27e16c88491112 0x1a743488a37127d) (w 0x138c2338ca0837b 0x6f41a8488989c2 0x1fbc51b8988837b 0x383e402809f0f12)) (q (w 0x36de5f08db70611 0x385614f86870d22 0x1d343b588891075 0x383c6ef816f02ee) (w 0x383e04f8789107e 0x1fbc1a88e150d39 0x1b6a70ac1770652 0xca43f78e17853e))) (q (q (w 0x27c51b84bd0f12 0x300204fce0f100a 0x10040b380bf11ce 0x212441f890f1a76) (w 0x3006043809f05b2 0x383e4c6826b157d 0x1dac259883b02fa 0xc9c6fc4e2991e6)) (q (w 0x20ec4c68cc3064a 0x12cc71488f30ed6 0xb6442487ef100a 0xfa44144cc3813e) (w 0x20ec0bb81bc9bf3 0x330c3c483290fde 0x5cc4c541bd900a 0x6f46008a370e9a)))))) (q (q (q (q (q (w 0x330c3c483290fde 0x11ac47f41bd900a 0xfac47e4c01921e 0x15bc5984cc39bbe) (w 0x1c0401b85ad19fe 0xfa432b844719c2 0x386449188450e5e 0x1d3414182870516)) (q (w 0x2cc641d826b1986 0xb4c24583070ab1 0x18f448086cb0de6 0x6ac1d587350e72) (w 0x15bc2c28d131086 0xb5a183c8050c4a 0x6ac0a58cff9ab2 0x21c01b82670146))) (q (q (w 0x22944808ddf0e9a 0x1cbc1f4873519c2 0x2c8c5988307108a 0x52e41d848f107e) (w 0x9ac1458cc30e99 0x2d0c4228e15060f 0x1fbc0a5878902ee 0x27c24782d91092)) (q (w 0x20ec414863f097a 0x52e40281bd098e 0x18d43e4c56f0f91 0xa1c70c89230bc2) (w 0x2cc6422826b0506 0x2cc43a68ddf1149 0x123c183884507d2 0x2cc6145874c860f)))) (q (q (q (w 0x241c5a183eb108a 0x9ac183878902ee 0x18b43014307891e 0x241e2a2896d0c4a) (w 0x363403482f71245 0xdc05580a31a02 0x5f43a6876b010e 0x241c4228b431bbe)) (q (w 0x123c41f8b23096e 0xca40bb898a920f 0xc1c4838789146e 0x131c414883b0296) (w 0x27c0de84bd0c7e 0xb6442487ef100a 0x52e1e98158813f 0x6f60f78c771971))) (q (q (w 0x125c45242d99c4e 0xf4e2168a60860f 0xe4c6fd86e50c16 0x210441f8845128e) (w 0x2d0e0978ddc920f 0x20ec1958dd9148d 0x32ca661c98d1092 0x211a659c84303fe)) (q (w 0x2d6a661c8051986 0x3712680c66d0d4e 0x21046acc66d0d1e 0x14441c585389bb3) (w 0x34044244ddd8a1a 0x161c1fe8ab09a03 0x21144a3860b16a2 0x380270ac505107e))))) (q (q (q (q (w 0x241c1c982f705ea 0x2e341358273108a 0x1414680817d0ed6 0x212465988491bb2) (w 0x20144c6883b1986 0x241e04f87d70fde 0x6dc195829f17e9 0x29fc60984e49967)) (q (w 0x9c4422874d080a 0x131c41f826b04e6 0x1b8c0fe80029827 0x6a418481b50162) (w 0xa7c5f08999127e 0x1c2c3d6881916a6 0x32cc34e86870d22 0x1fbc2a78c13119e))) (q (q (w 0x212419589070fae 0xe4238805013e 0x25b45a9c3cf06d9 0x37662728cb38b76) (w 0x1d342028a7f166a 0x234413582711c03 0x20fc0db88d3108a 0x210c0ff84c71092)) (q (w 0x1a74348870291a3 0x1c0e0ff832b119e 0x16ec53f8b531669 0x21143a68cbb080a) (w 0x1c0c135827304e2 0xc42188d11082 0x131c3eb87ef107e 0x201404f8849120e)))) (q (q (q (w 0x21244898b8c8007 0x2ef42df48d19826 0x27cc23783cf07a2 0x1d3420284e509c6) (w 0x9ac1398271108a 0x1c0c469c4c7107e 0x241c00188d11086 0x212404f87d70fde)) (q (w 0x24f41694003900a 0x234644989928e07 0x210a483c1ad05a5 0x1254310493d83fe) (w 0x26fe0ff89be9327 0x27ca5a9c0dd05ad 0x2ef627184e50962 0x3562609ca371009))) (q (q (w 0x230c4024cbb931a 0xd3a461c98d0fde 0x1a4c35383090492 0x230c14f8a750cda) (w 0x27c3eb87ef100a 0x17742e748c3931a 0x1c540d485dd8b96 0x389e324864b0d5a)) (q (w 0x2d432381fd1be1 0x37c653a870d0b9e 0x384c45f8b970ab1 0x191c083817d0092) (w 0x7fc54080b101c6 0x1ab437e8df10352 0x654324864b0cbe 0x1a3c5f08907036a))))))) (q (q (q (q (q (q (w 0x19b435486f10d4e 0x20646ac829f14ea 0x1f5c3f787ad107a 0x26340018617013e) (w 0x230c19283271076 0x280c1694559900a 0xb4a2d5c1b70b56 0x1a3c5f0467d8cfa)) (q (w 0x4b409586469407 0x6a40ff8a810257 0x192c35687150bba 0x6d40d681950c92) (w 0x19b4386868f17c2 0x206465d829f14ea 0x263430b87ad107a 0x15642f78325064e))) (q (q (w 0x1f5c3f788051186 0x27022acc003013e 0x175c2e548c3949e 0x2e5e37081950352) (w 0x173437185d70c95 0x2e5c6f880b50352 0x16ea371ca750e1a 0x1d342028cbb8b0a)) (q (w 0x9ac1398271108a 0x2fd4381893d1ab3 0x24f60db829f0e07 0x15bc2c285ab1089) (w 0x138a2d5c60f0c72 0x21143a68df1880a 0x7fc128827304e2 0x19b425e85ab1086)))) (q (q (q (w 0xb4c346868f122a 0xca43c484b3053e 0x16ae0db893d0646 0x7f40fb8647172d) (w 0xb5418583090162 0x1a7434386910e16 0x20644218d59069e 0x6d42d587ad107a)) (q (w 0x138a381c703035a 0x1d3420285bd129a 0x9ac1398271108a 0x12f4348869d069e) (w 0x1c0c0ff89bf0612 0x16ac420883f1c56 0x1f5c0018559108e 0x1c0e40287ef013e))) (q (q (w 0x17dc08480b101c5 0x1c644be8355061e 0x1c4438586a70caa 0x197c35681a90b96) (w 0x6d40d681950c92 0x17443d6883d0cfa 0x16b425e8a888213 0x1a34347896f0cda)) (q (w 0x12f4710876a8cbf 0x65432386e301be 0xb4c48382d5036a 0x211408481fd0cbe) (w 0x18dc2b785850b16 0x210c3078d590c72 0x1eb441f883d1032 0x37c2084c4b30b56))))) (q (q (q (q (w 0x19b4422874d097a 0x19f4347827304e2 0x4b432345ab85a6 0x20643548a810162) (w 0x6b40ca89130f5a 0x4240ff85ab036a 0xc943c484b31c56 0x1c0c19183270652)) (q (w 0x1fbc40287ad107a 0x1564001809f0fae 0x10ac6594109908e 0x18d427489a6825b) (w 0x210c3078585134a 0x1c3418781f503fe 0x120c2e745ab8d26 0x7f432386e10352))) (q (q (w 0x24fc18480b103fe 0x1a4438586571332 0x1a740db81b50d0e 0x6a614f834f17ea) (w 0x2e8431d85e101b1 0x119463e83cd0796 0x2ef427089f308de 0xc8c19487890966)) (q (w 0x6a2241c4c7107e 0x1f5c46987ad1032 0x27c40284830fde 0xe08485590006) (w 0x584536808311e1 0xbb41788922813f 0x8d411f856a8213 0x16f42c98b4a8353)))) (q (q (q (w 0xff466444838b76 0xc22241c4830ab3 0xa34491459383fe 0x1e43a6865f851e) (w 0x34e233ec26b0cf6 0x2f445f7468d8262 0x374c1c985bb0c4a 0x238a370c20f0b12)) (q (w 0x33a465246e38a4a 0x1c0e0e58bdb05c6 0x2124195898d15ad 0x1a340b04711900a) (w 0x1a3607680871c22 0x23bc2b7863f0acd 0x1c9c09181f50c46 0x13bc32b86db1856))) (q (q (w 0x2014195898d1c2a 0xa5c168883b092a 0xc17980ed05ca 0x234c4df884291a7) (w 0xa5c402832b131a 0xc17980ed05ca 0x32b41608cae91a7 0xc2c03a83ac927b)) (q (w 0xeb644e869104aa 0x1b443938b4909a5 0xcac13983e9075a 0x6ac34687d711a6) (w 0x20a417282e7052e 0x1d3417980ed092a 0x5f40bf87890ed6 0x2124661871102ee)))))) (q (q (q (q (q (w 0x20ec4c68003100a 0x347c46d8ca6875b 0x234e16186348e23 0x98a0dec2890379) (w 0x2536142820f1a3e 0x248c469c2c711a5 0x20fc3078585129a 0x338453c8a5c92fb)) (q (w 0x195c38c869d108e 0x25a4d3c98d1076 0x248a52ec5bb0c4a 0x269c1758d9f18c2) (w 0x25f600181bd12fa 0x8640e584ef1349 0xa2468a8d391416 0x183c2c28711129a))) (q (q (w 0x9ac28f4711907e 0x14942f88355114e 0x2104275850d0b96 0xb9c5ed82970356) (w 0x1c3438f80ed05ca 0x29d439a89a70d3a 0x263438888430cae 0x25f442380031076)) (q (w 0x135a28fc845075a 0xd4435288f9092e 0x33543c483290e23 0x16ec31285fd07ba) (w 0x4246ff82d90b72 0xb66001880505da 0x2c8c2238b0f0f11 0xc42a28607091e)))) (q (q (q (w 0x9ac6ff8b5f0bc2 0x25360018805107e 0x223424783230c75 0x16cc30384471492) (w 0x9ac6ff8b5f0bc2 0x34f24bec003108a 0x16e446d86e10a8e 0x20fc3078585129a)) (q (w 0x1b86001883b131a 0x182c30283d31245 0x1c7c286852516be 0x6ac0df84eb0e6a) (w 0x25f43818dd11082 0x147c16c86e11086 0x20ec4c68003108a 0x11342c042d9875a))) (q (q (w 0x195c45384910e02 0x20f440c8841114a 0x9fc55f43d3908e 0x72c13380870e9a) (w 0x263441483e907a6 0x153c00186171076 0x39c478451f9c1e 0x32e40e58d508dc3)) (q (w 0x19c40dd48db8006 0x13ac13e8279064a 0x1a7438f835506a2 0x20f442086570e6a) (w 0x211c00182d10f5a 0x210c46d81bb900a 0x167c1d6898d0a3e 0xf4a28fc7d705b2))))) (q (q (q (q (w 0xf4e2a7882907d2 0x1c0a46dc98d157d 0x20ec4c683d31c1e 0xf4e30b80030fae) (w 0x364a0ddc98d0375 0xc2cf870309da 0x147c1e988430376 0x6ee3eb82d9075a)) (q (w 0x20a41aa83e919a5 0x72c131826b0476 0x1634107856709de 0xf4e001860f0212) (w 0xc8c6fc89bd1149 0x183c32b888d0e02 0x83c712451f84d6 0x99c13281bf195a))) (q (q (w 0x17847118566929b 0x329c0df8cad04be 0x13bc4a6860f1346 0xf4c001859f0a3e) (w 0x362459184b88a3f 0x150431a86370b16 0x2d645af85e1057a 0xf4c28f81cb1b2e)) (q (w 0x20ec4c6883f0c1e 0x7c32342bd8006 0x168c1d8850d0a16 0xa8c18285570ab6) (w 0x1f640ca87150bba 0xd541a88b9b04fa 0x1a74378870d0e3e 0x13ac32b8a750e6a)))) (q (q (q (w 0x1eb441e88191082 0x210c40285ef0c2e 0xa8e0018109044e 0x13b44b786e30b5d) (w 0xd543a686a307ee 0xf4e001826b1bca 0xf4c13384ed17f5 0xc17682a30396)) (q (w 0x15241d086068547 0x2d821e9cb5f0bc2 0x192c4538a4907de 0x2dac305829b088e) (w 0x14a429582270b96 0x143449185d10a4a 0x2d640d581bf195a 0x167c3d6883d1032))) (q (q (w 0x1c7c53a870d0006 0xfbe40288410e6a 0x13ac1f7819f07a5 0x20ec4c680031082) (w 0xb41c043d38b3e 0x13b4589852307df 0xa8c1e981cb17b6 0xb640dd82bd1086)) (q (w 0x20ec4c680030fae 0x8ec6b141bb875a 0x234c0f382a39246 0x1f4215ec60f0b0a) (w 0x17d426b85d1091e 0x1a84352889311f2 0x149404b832306a2 0x32ec63b862507ba)))))))))) (q (q (w 0x211c41f8585057a 0x7bc54c42bd8c1e 0xf4e3e288be85b3 0x263415e851f908a) (w 0x34c44d242bd9076 0x183c12381a309de 0x14a60dd83ad0b0a 0x16c10e82371ac5)) (w 0x14a427789a50aca 0x161430781bb048e 0x529875a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14362820790),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,3925385817382702699704222881551757502893400078),(24,1139543212648267957),(29,941344690694856838),(32,11677712430),(44,1126029114626760843),(57,1067447680156934282),(66,792729752825897095),(75,76473782525637020488368316),(77,75868065115602514605138054),(79,963854992720150673),(92,16711983320),(93,116560246309013),(97,999917878962192582),(98,9224218816400871252138),(104,75264192600716640590872729),(107,30226208005707572233650182),(109,102266662445202),(121,68916963040788673358667911),(132,1121513967376064684),(149,14942159969718018203654),(150,8892357585753643548848),(154,7896048723000072159366),(165,8744747595568908574868),(192,80273610948643),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,1126029113016328365),(221,1008923976757788704),(222,9335137971074227364009),(224,792729753027199111),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(237,8892393620597372199057),(241,109962371203209),(246,900821639964467334),(257,13355924648406880313355),(258,10994520702001000833034),(259,777516413555760094553181634604),(260,10994736881380184383498),(270,837765199746654346),(271,1053944579064430763),(272,1053937981860438154),(273,1053944578930204810),(274,1053944579064422538),(276,132506990485703),(281,2271899778577775211286597128749090),(320,2271877479334687806636249575604240),(337,626473226892798879152335102120),(338,16617053857906804222975521130776256530),(340,837770698042949779),(343,100067639189650),(344,138555110105300),(347,112443752373287389384835154),(350,626472621950197164727968587808),(356,67103500510853794400239756),(357,9039909001651203514542),(358,14020088509751939129436),(364,1040455771153162409),(367,75264524660127665212891353),(382,136351858475160),(383,175925014822929),(387,436900846270414877),(431,14794739153262386675778),(443,1468216364308684806),(444,1468229558448218118),(445,9187519002281500024982),(457,1121528814205984944),(466,1049431082355728518),(470,138553499238586),(474,15100756118),(480,1630361895557636173),(483,1126029114627170474),(489,62128715587616),(503,117661167575191),(539,15772401851),(571,1117015867454570648),(573,819754099772031030),(576,2048215),(577,75264524628591469214933137),(578,5050916748228279694519476251222048),(579,14899396635),(592,123315045737123898500644930),(630,1917155),(631,1884387),(632,136355079839911),(643,8117544790661948219532),(651,15235342503),(655,1080981564621709344),(660,614091105937186063475191267360),(662,623991297499098544450279325740),(664,122105197364106410166902818),(666,13282160193960348811304),(667,111225787599529900205940815),(668,13282196226605859799080),(676,1080992019110232232),(677,74961998034795331998515350),(678,9150666051479267508390),(680,8458680984928513353349667094233170),(681,7708172341677700133828067770851354),(684,1085492868750647441),(702,1085494518957547718),(703,1085494518957662409),(704,4103505916690493054526937070523963172245274690),(705,13429788193594314162220),(713,11585037196439035723823),(715,1135039063399415980),(716,626471413208890032881357258924),(717,1135037413930541228),(718,1135039063399211180),(720,6494033123002691993736),(725,8458391275228301654159227101765658),(750,112443752373287389384572978),(755,136355885252788),(756,9224489064268377325748),(757,138554908508340),(758,1139543212648169673),(786,132506990485680),(789,175928370495513),(793,626473226929692370600772370637),(798,3473502),(801,14351864145614343323654),(802,9335178535360469106861),(803,14942159955973048975366),(804,14315123789751604543522),(805,15089887040847405711394),(806,229255959691314),(807,231450889044006),(808,508963937866612768),(809,15828247720897538654240),(810,3547451),(811,3383390),(812,3350793),(814,3186967),(815,1085485170021507217),(818,9187564044322335940742),(819,623997044324487282614945054891),(820,14794739135668052885538),(821,30226244894692669781499910),(822,3539038),(823,8228094636420488282251),(824,10884029392041627942946),(826,2028384577127457100133599765872650),(829,2213825487468602064910),(830,4888590607225059100806709493710880),(831,2482270),(832,3547439),(833,7545972555182002948027001007145042),(834,1139547609419415733),(835,3383607),(837,14429937811),(838,6789226074074728571025),(839,3547447),(840,3383611),(841,3416379),(842,792729753094307879),(843,122060220252295),(844,11695686131284848214050),(845,80273610948675),(851,3547457),(852,51680737902614),(853,2028448957264014187361744988487686),(854,3187043),(855,14647165200672710262850),(856,3187015),(857,14942313105852063088706),(858,15052993570294320398402),(859,114860719424487787386593309),(860,1008927826257715356),(861,118761685926041),(862,3023183),(863,2941263),(864,3481935),(865,3514703),(867,3383643),(868,3416411),(869,3514715),(871,80273610948709),(873,3121505),(874,36574286124868480227016736),(876,963873134997553286),(877,423371354281492506),(879,1035908187906162790),(880,7896030706402270986374),(882,5111783787106310499644423416447148),(883,3481959),(884,2271889873848535090615370251567138),(885,1080944184179867760),(888,3416427),(889,3481963),(893,2271899778577775247328590166507581),(895,702641815480746012),(897,1040432681274704047),(898,792358098925096896530299420704),(899,1139548160517701813),(901,3383667),(902,3416435),(903,3449203),(904,3579091732649117745181),(907,1116972981198831736),(909,4612231017761222754364),(910,36574286124868479958515744),(911,3449191),(913,1053922586415644778),(914,122060220375187),(916,563016480183779388),(917,563013732344250460),(919,508960090381549647),(920,1711436585998450748),(921,1855551773738893372),(922,3440734),(923,66528238960734),(924,3506270),(925,1026919683100868776),(928,175925820129309),(929,6936754980772325261457),(943,684627416971264024),(958,1085489020191482032),(959,1085497266528428177),(973,76473708734157127096631496),(974,113650834045416353091428384),(976,819735405792378934),(978,837749804301860922),(979,11677720622),(981,80273610948686),(983,1126003273486450827),(985,1008886590141939808),(987,1053937981860438171),(988,125903880405126),(990,1035943925054292115),(992,75566497644411818020651146),(994,2629726),(996,1067415240402665520),(998,1135006073687965820),(1000,1139544862318485724),(1004,15089945614031377539106),(1005,13208413748962376736809),(1006,1441284387480666144),(1007,1026942225639629000),(1008,9335137998015148269772),(1009,23689822240),(1011,1085495067505270953),(1069,1035926881885814886),(1088,827042477460491789297842208840),(1089,95667176218673),(1090,12322934001327489499206),(1091,125359158403281),(1092,8412728729588269785233),(1093,9150621011629736509529),(1094,51681073430560),(1095,9150666047626010296409),(1096,29058531360),(1097,3449209),(1098,544999332492312608),(1099,544999333565956128),(1100,175929444007953),(1101,1026940026482163865),(1102,3383599),(1103,13872496542763753201752),(1104,1117015867454570701),(1105,66528238878808),(1106,436900847076114464),(1107,436900846807679008),(1108,481941791286280230),(1109,4612231016111619686488),(1110,14898389007),(1111,74962256293719262832951494),(1112,1026940026280878283),(1113,96218408665131),(1114,4612194984016132948048),(1115,508963938806399024),(1116,1058448728514674830),(1117,11142297321521979711530),(1118,309519165923712734181814820878),(1119,175929444130848),(1120,1080949679992873053),(1121,1085497268072161446),(1122,1080949679992578107),(1123,11142315338119512449038),(1124,27649245216),(1125,118209782169742),(1126,134704738697353),(1127,175930249535536),(1128,231462835003508),(1130,136355885293748),(1131,68916963067816319242608790),(1132,8892375605098747134086),(1133,15032778784),(1134,1445688469694595098),(1135,15100723342),(1136,1139543212648366288),(1137,1044962122311065775),(1138,1121523864993988761),(1139,1013431975909335193),(1140,122060220350617),(1141,14429659278),(1142,1139539913106366621),(1143,122056126701622),(1144,117657543196806),(1145,999916776765759641),(1146,9297816617319285096494),(1147,6715272446999947296814),(1148,3514721),(1149,2892097),(1150,3579091739247529820192),(1151,1085491220154351817),(1152,3449143),(1153,5050916748228279694519476251230240),(1154,4612172458869156962333),(1155,1396146124410445865),(1156,1134987379708313724),(1157,837755852756664378),(1158,2028448957264014187371642338213922),(1159,1139536065151606984),(1160,1040432131049119914),(1161,1753183),(1162,3481903),(1163,2213825487468333629454),(1164,7822338331537795268742),(1165,139105000005852),(1166,423364756406321166),(1167,1040432131183337622),(1168,3416445),(1169,117659825176744),(1170,14315123807345938333762),(1171,139105000005820),(1172,16980361403),(1173,122057535996043),(1174,122056126701715),(1175,122058341294227),(1176,16779059415),(1177,29319919527920163138961440),(1178,824241204979908742),(1179,999895334879674507),(1180,999901933358727307),(1181,1062978718233223343),(1182,623997044287575777866839122087),(1183,1414163272303042586),(1184,3383631),(1185,2892111),(1186,68010231755555856700014646),(1187,1121524414682103910),(1188,1139543210634641553),(1189,1085494517078286505),(1191,1040432130981970062),(1192,138548934582331),(1193,563001633689305117),(1194,1035930179346415677),(1195,13208332681419164295238),(1196,1135035759427665981),(1197,13208413754460270542886),(1198,16980467934),(1199,121508115734677),(1200,1053965465020031072),(1201,8191327264458348347539),(1202,74962293209726508034556072),(1203,16711983288),(1204,102816686727315),(1205,842274297670213779),(1206,132505715417264),(1207,3481969),(1208,138553498763357),(1209,309519165923766777377276010522),(1210,8191192124029706289287),(1211,833263249520951440),(1212,25568968736),(1213,563013731270230048),(1215,9335178537559492624589),(1216,226507516346456),(1217,1126029664987136204),(1218,1135037413930401964),(1219,27649343520),(1220,265742616732344346),(1221,270248416926498842),(1222,1835103),(1223,16643981407),(1224,29922832695026112912244742),(1225,1711436585662947388),(1226,11142315338119445266446),(1227,8633913992245169733770),(1228,170428262178838),(1229,1414224295198384154),(1230,13208332681418425950255),(1231,9298280537015480721624),(1232,8892393616199057277072),(1233,1126029114626662539),(1234,1139543212648317098),(1235,9150670551229798744096),(1236,1058448728581857422),(1237,58829241442318),(1238,1360181105307025455),(1239,1666385743700254775),(1240,14899568779),(1241,8191327264457341984921),(1242,252569994259103259350857695238),(1243,103915594293390),(1244,96218677321870),(1245,8633913992245169840270),(1247,3948026603128125538351),(1248,1085497268072218825),(1249,1044962122311188519),(1250,11437765008666241982514),(1251,12322848430735546228806),(1252,131947905556497),(1253,138546586230862),(1254,999917878961135687),(1255,8006823787225169404044),(1256,131953073455153),(1257,131951059410991),(1258,14020088508102268911676),(1259,8486502191235264069775),(1260,8486502191235264069766),(1261,13577366650333239574576),(1262,122060220588186),(1263,123709823844447),(1264,122057267462283),(1265,999917328870465671),(1266,68916963067816319242567830),(1267,1013431976446304467),(1268,10067492959),(1269,74962293209726508034818248),(1270,1103507267595632840),(1271,1121520017039089872),(1272,1026944424662982860),(1273,1121521666642092236),(1274,8412728729587934691532),(1275,100616455241779),(1276,564567761451555793583522513031),(1277,5111783788315346990716298077077704),(1278,123709823778911),(1279,122058140213395),(1280,122058072965267),(1281,238048227287078),(1282,123709555343455),(1283,14832787611),(1284,75264635363109006095352008),(1285,129204361674891),(1286,1914089222441615402),(1287,1035929630799093894),(1288,8486326530506415587462),(1289,69519986919883712622649478),(1290,8486502173640662081670),(1291,1876063),(1292,8302034751048260427926),(1293,80273610948703),(1294,1085492869623087313),(1295,1135044010866049236),(1296,122056126636171),(1297,12214591542),(1298,10201325592),(1299,69521425950599833015435398),(1300,8191322734466214019207),(1301,999917328065020050),(1302,8191322725120096723079),(1303,123709958054023),(1304,134705812611288),(1305,123709958095049),(1306,1139548160517677269),(1307,117658213638171),(1308,119311374540934),(1309,106389641527148872540094481),(1310,123707608735891),(1311,999917328870744214),(1312,1121523865061089449),(1313,828762948898046099),(1314,1013431976714674321),(1315,68727597678680),(1316,436900847076180000),(1317,51683221192730),(1318,58830046773327),(1319,127007620407462),(1320,175930249314333),(1321,1121523315305160857),(1322,13356005721448725102666),(1323,1121528813870252208),(1324,1026944424662892697),(1325,132502963167313),(1326,76473782548159417946702000),(1327,76171219020335037466517712),(1328,8892375597952793968813),(1329,71032804635589902595661994),(1330,1126034609567867050),(1331,62871522110316104501043340),(1332,1558314197057093658),(1333,14020088505352482856993),(1335,13577312604388730871887),(1336,1085494518957400233),(1337,106389936675054051289276448),(1338,3407966),(1339,4612122919274195189789),(1341,100616656593031),(1342,68725987016736),(1343,123709958037712),(1344,423370803921633306),(1345,999917878962176135),(1346,436900847076179993),(1347,9298244509318174605513),(1349,8486502191785355919560),(1350,123705394077835),(1351,8486331036855090659496),(1352,999917324843294791),(1353,13208413754460270772294),(1354,950360688727310483),(1355,1121523315976634537),(1357,1121523315976364201),(1358,1044962122311319752),(1359,1121530463808970968),(1360,14899429391),(1361,1126029664985899051),(1362,13318999609771288756258),(1363,1080992019110232231),(1364,4464621025928227258400),(1365,5030592245946530158944270576828599),(1366,1085497266327126161),(1367,9187514500331140169928),(1368,1121528814205984976),(1369,122056193785995),(1370,827009236169686802115452338255),(1371,101167352135815),(1372,122058072866963),(1373,1126003273486450845),(1374,15089999657227509891106),(1375,6308626464),(1376,1013431975707648145),(1377,123616539322239865447612450),(1378,423370803787333661),(1379,9335174022963675250896),(1380,4612194984015461744688),(1381,837770698043023529),(1382,563013731404709948),(1383,29058629664),(1384,15101264080),(1385,9224218816401273946282),(1386,15101296856),(1387,6308724768),(1388,132505111232621),(1389,2048095),(1390,1121523315305275561),(1391,8117526762517462991001),(1392,14020088496555785945139),(1393,123709958062161),(1394,626473226929705890196754301137),(1395,792729753094414482),(1396,203426093613138),(1397,8560329705972183711912),(1398,9335178533710799323340),(1399,122055858200711),(1400,1121528814205862057),(1401,14898389015),(1402,14899331095),(1403,4464548966684787441689),(1404,9335079445722031653064),(1405,9187564043226314358984),(1406,999917878961684563),(1407,1085496718383251629),(1408,563001634427633696),(1409,96768768688143),(1410,423371354281426970),(1411,72846340947973834312122568),(1412,9224435015574619922637),(1413,7383693401798483610300883088785451),(1414,23689920544),(1416,14020088512500718198876),(1418,626473226376046830916977508490),(1419,132506990739537),(1420,1040453574210543751),(1421,21476384800),(1422,103916064104594),(1423,75564763627951440673325202),(1424,9224214310052061986962),(1425,1139536064882999453),(1426,76473782525637019884290205),(1427,9187582063123053093072),(1428,1139543212648243401),(1429,9224218816400468451467),(1430,13466573562360965169186),(1431,1058449279075721355),(1432,1085485169820164112),(1433,9335178537559157080281),(1434,8892357587953002447060),(1435,1085492869623152855),(1436,122060220801225),(1437,1040453574210543817),(1438,138554908549300),(1439,203426094538802),(1440,203423812575348),(1441,117658281533574),(1442,837770147146154130),(1443,127006076756103),(1446,1121521666105204940),(1447,1044962122311344342),(1448,1121521666105114777),(1449,170434436194342),(1450,76171514199764864455123160),(1451,1135044011470029001),(1452,837770698043064486),(1453,175930249535520),(1454,4612122911575667769376),(1455,1139547610493149365),(1457,1139539913106481325),(1458,1139547609687875765),(1459,75564800543959236168016042),(1460,9298280534815652061385),(1461,63778251849810),(1462,522476387560046674),(1463,842273746773524627),(1464,1121515068766740661),(1465,9224214310602556022938),(1466,138554908508349),(1467,122058072858766),(1468,12765583799853414572061),(1469,9335174030111171870889),(1470,6973711533054597242934),(1471,842270998464250006),(1472,1630433364417462314),(1473,76473450479742294387597524),(1474,819741454247182390),(1475,9150404798711757217846),(1476,9224430485583491883162),(1477,94018647244934),(1478,68725785452592),(1479,9224430485583491711115),(1480,1116992771535577142),(1481,175930249486368),(1482,1026944424931295389),(1483,67133518578305132504567109716080394274),(1484,436897546326376477),(1485,175925820301344),(1486,14905419600110645796898),(1487,1126002723327918234),(1488,990895282651816076),(1489,6715258910908740976686),(1490,1085463728873414798),(1491,9224430486133851676826),(1492,1058449279075868826),(1493,1085463729074946190),(1494,8486322025257252274310),(1495,9335178535359059763379),(1496,1085463728604979342),(1497,1044962122311000233),(1498,8892389111500186714283),(1499,123707608768654),(1500,842273196279382070),(1501,1126029114626883722),(1502,9187505493132355174557),(1503,1049465169229701263),(1504,1040428282691272873),(1505,1085497266528559277),(1506,1080963972637270070),(1507,11585118287070851620893),(1508,134702389682322),(1509,1126021965251305626),(1510,9150670557827942441133),(1511,896344759033901351275193958474),(1513,1135011021960126620),(1514,75564763632450092297044119),(1515,98416425255046),(1516,9224214310052397531275),(1517,1040432681274695830),(1518,788210208669253766),(1519,8523413684433464967302),(1520,170428262178854),(1521,7969822188495894134931),(1522,175929443950609),(1523,968357492902936600),(1524,69520097640890996886749318),(1525,76473782561663618685304988),(1526,999916776833015950),(1527,1062978720112394410),(1528,423364756406353958),(1529,1049460773398061206),(1531,777520038636113977860776402991),(1532,69520097640890996886749327),(1533,1040455773099180175),(1534,206716575621224),(1535,12282159242),(1536,76473745654666872280039645),(1537,999899732926120074),(1538,101167352037514),(1539,8486511180284925698087),(1540,1121528813870399654),(1541,1360178899908419626),(1542,9335178522163913654445),(1543,13355929156956256165935),(1544,8634121188615428358312),(1545,117660227698715),(1546,100615380688935),(1547,584376614251204040031361687691),(1548,122056327938187),(1549,1666395640982986802),(1550,1121528814205796553),(1551,13577312602188029493265),(1552,1008892086827352125),(1553,122058341326998),(1554,9224457533572756381866),(1555,12322934001327489499150),(1556,1657386792527921199),(1557,563001634427650090),(1558,163425616307353245215308726278),(1559,8412526042313250930856),(1560,837768498281513018),(1561,122057535963271),(1562,122057535987847),(1563,8707800051580771631158),(1564,102816149790859),(1565,56826413423925238221193362),(1566,842269349062525062),(1567,1126003273486385291),(1568,9224218816400871252141),(1569,1139547060938694829),(1570,9335169523759611076788),(1571,9298244509318241452204),(1572,103915594293383),(1573,999901931882307726),(1574,689133216292995161),(1575,99517547561103),(1576,1085463729074913426),(1577,1126002723126616218),(1578,122058072866969),(1579,1040455773099180166),(1580,1126002723596443818),(1581,101716571013289),(1582,127008760971335),(1583,76473782304935348033396906),(1584,9335169526511208620205),(1585,9224214306203972616334),(1586,9150287705671201398812),(1587,138548934877277),(1588,824254950485901447),(1589,1008891537675518010),(1590,4503227309702921337917116584681610),(1591,8892375604000980631728),(1592,6863013050369096958087),(1593,1130531065322496166),(1594,1008908581582118970),(1595,1139543212648366256),(1596,12322906978080524984390),(1597,100953939833754846755209230),(1599,96217066496016),(1600,968374534997622918),(1601,968374537145409671),(1602,1058470169796796554),(1603,122058341269643),(1604,968374534997680271),(1605,8191196638075767971982),(1606,9298172445126060310684),(1607,56826413405907541311021203),(1608,56826413423925238221193367),(1609,1035927977034801206),(1610,127008962789590),(1611,15504023766),(1612,138553297805468),(1613,1135030816055304348),(1614,1040455770549117063),(1615,792729753027223687),(1616,1026944424327389329),(1617,96768768532615),(1620,1139547610761617589),(1621,9224457533572756398253),(1622,9187577558973266985127),(1624,1008923428546740368),(1626,12987016787981905813536),(1627,70729023428980979902275750),(1628,1053944579802652841),(1629,1139543212648169648),(1630,941305654743367712),(1631,72846193360510996046348500),(1632,9335178535360469491900),(1634,9335174027362191507637),(1635,12765628835850359529498),(1637,69521425955105635827343560),(1638,131957033476281),(1639,13355929156955920621615),(1640,1121523315976298665),(1642,9335151509361906786461),(1643,53332622573593),(1644,828762946549137542),(1645,1008923974476701785),(1646,131955691233424),(1647,72543851211630997833162896),(1648,1117015867252736089),(1649,1135035757279961163),(1650,1103483076057931942),(1651,8597218688323234226386),(1652,96768768655499),(1653,8892357587953002291353),(1654,7932888164652555518086),(1655,6899906527521399718022),(1656,9298280541963685331113),(1657,8560298174177856389209),(1658,1121522216330772632),(1659,75564800543955386132258950),(1660,626473224678613065227280441392),(1661,12765583799852877455386),(1662,747791350300017260119726612494),(1663,1396200556410101798),(1664,1135024760150253600),(1665,84122774093878),(1666,122056059527303),(1667,1130521717258764434),(1668,563013731270000669),(1669,1135007169776623670),(1670,1612347497450889254),(1671,1134986279256858705),(1672,702640713217220636),(1673,8744810635517526139046),(1675,14027415690),(1676,137454725931234),(1677,16175112368),(1678,124806315221163),(1679,614091105974070521880817033383),(1680,122058072891539),(1681,792729752087707787),(1682,16846184619),(1683,824252750187544710),(1684,9298276032309361516649),(1685,122057536020619),(1686,123706803404945),(1687,8523233532751855911081),(1689,75566571647587284057178284),(1690,6863017558368784359593),(1691,138554170392762),(1692,828762948495360138),(1693,122057535963281),(1695,1121523863249158325),(1696,1008885488952279121),(1697,8117414168678488023180),(1698,9187523484988258820246),(1699,14020088512499308519453),(1700,564555066033151200969620537478),(1701,1116991675178483832),(1702,837770147146121351),(1703,122060220588174),(1705,138552827388021),(1706,1630361895557521450),(1707,16845586574),(1709,1035946125889290374),(1710,9039904513996642492566),(1711,1058442681200779430),(1712,9335178533709792379053),(1713,76473782579687361432944813),(1714,9224439493333106442413),(1715,8412728729038313152669),(1716,124806650757288),(1717,896344153243159276059278270562),(1718,8412557571359201657000),(1719,68915413320611904489603206),(1720,138554908500148),(1721,1135039055613829232),(1722,1116978477884440669),(1723,1693419988130340967),(1724,15680295474736128458800),(1725,68915671629080378624761991),(1726,18777373921608059924081185396179214370),(1727,1062974320186712239),(1728,1139544861982556347),(1729,1062978719843836074),(1730,1126002723126591549),(1731,9224218816401475289258),(1732,1139547609755197624),(1733,101167351849095),(1734,136903225057464),(1735,9298262511619103187123),(1736,851276548451647627),(1738,968375087236792467),(1740,69823878640316744065187990),(1741,9298280544162574434484),(1742,1040449723772100783),(1743,8634116675670220660911),(1744,1139513522210095258),(1745,423381800648753166),(1746,1121520017173307600),(1747,810742502202212376),(1748,1053941280395296874),(1749,824254950418882710),(1750,8412526040113959207050),(1751,98967590600782),(1752,1035927975088218151),(1753,75264524642109965081100456),(1754,123152483745867),(1755,777520042916281023267550453810),(1756,8633913996085943459883),(1757,8264843986837359870045),(1758,1008905284121591904),(1759,684626314707345437),(1760,70729023428980979902242951),(1761,564555065922452710034360025104),(1762,1396172513293557807),(1763,76473745654671820283256985),(1764,136904298659993),(1765,1080965627274182828),(1766,1121498023584800846),(1767,842274297670402223),(1769,132502896590993),(1770,15100756110),(1771,1693492013994524793),(1772,596756016009306080161174257840),(1773,122408351372412926619615298),(1774,891425031574052344718489354278),(1775,117659488493585),(1776,67103500519878037561794717),(1777,1126021965251305629),(1778,963869288183488657),(1779,1013412732240896145),(1780,11438026287822232051767),(1781,10847144907794660253719),(1782,122056328028307),(1783,122057535996049),(1784,1085491220154384529),(1785,1058442681200525451),(1786,1914089222441812010),(1787,122056327962763),(1788,117655328268369),(1789,1121530463808970936),(1790,4612194984015730294826),(1791,1085485170021507247),(1792,72846193360510995643367440),(1793,8412728729037775806609),(1794,68917073752784910815568017),(1795,8412728729588001382545),(1796,8412728729584041926801),(1797,1657386792259280913),(1798,999916776765644833),(1800,86321931640974),(1803,423371354281533466),(1804,1139528366153859229),(1805,963849491604709455),(1806,9335137998015349260457),(1807,626473226634485901031325933725),(1810,9335174032308785479848),(1811,503638508511075218679651362702857299361826),(1814,97313087782944),(1815,9187564041576979874012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2520326,get4 s2520326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2520326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1c1868aa30915 0xca41a9869d0d22 0x20fc5918a370f12 0x2702295c48f0c1e) (w 0xa4429586e38806 0x32ea295c58504d6 0xc4247852b197a 0x2634402819f0346)) (q (w 0xeb40dd82471076 0xc15e8d348a57 0x2d62151c60f0546 0x25c11b89a50a26) (w 0x31dc70e86251246 0x14a429582a31976 0x183c001883f0b0a 0x147c1d681bb057a))) (q (q (w 0x160a151c98d0376 0xdc435742bd965a 0x1be428588290832 0x160c29283fd06da) (w 0x16e42dd86250e9a 0x2afc135827104da 0x333c2ad856f0776 0x20f440c859f09d6)) (q (w 0x21040ff8617107e 0x1cd438f8a750de2 0x2322294c805131a 0x14a4422852b84e6) (w 0x14a6421898d0cae 0x156c469c3bb0b05 0x1bd24a6c6f1199e 0x15bc2748ccf159e)))) (q (q (q (w 0x14fc0e385b90a36 0x14f420185bc8deb 0x2c8c069815292fb 0x248c0918c131c32) (w 0xc41f86f5061a 0x1bd64be880503fe 0xdb414b85e5059d 0x564091806b0b56)) (q (w 0x201417580d302a6 0x16ae41f8b230006 0xc8c70c8c130619 0x2c8c0aa49bd900a) (w 0x1bd40918c1300d2 0x20140ff883f061a 0x10d42f346f592fa 0x1a466a89c182b2))) (q (q (w 0x2c8c2d589230b22 0x26f437a83290f12 0x29d44d3865514e2 0x1d344be84ed0cda) (w 0x20fc46d826b04e2 0x210c0ff898d0006 0xa8c28f8529100a 0xa8e0dd83ad131a)) (q (w 0x8743c482351c3d 0x223402d83230652 0x20fc27789a50aca 0x147e2c2860f100a) (w 0x386419187110f11 0x18941ee8547012e 0x147c1358cbb18ee 0x91c41f860f0b0a))))) (q (q (q (q (w 0xeec0d782bc8a3f 0x2454667855b04a2 0x13ac53a863d0de2 0x20f44468327064a) (w 0x7fc2cf86170f5a 0x1bf42c14529900a 0x333c2ad864b0776 0x26fc378829b0b57)) (q (w 0x1eb441e84eb14ea 0x20140ff859f0c2e 0x1bd6294826d04de 0x1bf4275894d14e9) (w 0x9b437a83250c96 0x210c0ff852904de 0x1eb441e88410a3e 0x147e2cf8617100a))) (q (q (w 0x7d430588b10ad5 0xc8c11d867d0212 0x23f2084c83f1052 0x177c0848639091e) (w 0x31dc1ee8ae504d6 0x20fc307858511c2 0xc28f853b16be 0x16441148a9c8213)) (q (w 0x13b454d85191246 0x147c29d8b5f0212 0x426001883b131a 0x424422827311b5) (w 0x4260dd83ad0546 0x22320ddc7150bb9 0x227446442a384e6 0x3340a2809e8a3f)))) (q (q (q (w 0x386417780350232 0x3794133414581da 0x1a3447882eb0392 0x21c70881610262) (w 0x100c2f6452981da 0x20fc2c286391646 0x149c45b45ed8c1e 0x1a3642388410cfb)) (q (w 0x1cbc01b80d31899 0x123c2188b230bce 0x20a441f86350c72 0x1f242f688450c1e) (w 0x20a42f6884507d2 0x3b42f6884504e6 0xc29487d7028a 0x48c4fb830e8deb))) (q (q (w 0x94403a81ab02c2 0x32a388c1ff118e 0x48c04f80cd0f7a 0xd344df830d052e) (w 0x18f434989150e22 0x5dc3c4898d14ea 0x1dac076817f0e9a 0x7fc41d800302fa)) (q (w 0x23c2065c7d7100a 0x23bc0b48d0500a2 0x1f2607682d11a42 0x1c42371c6e31649) (w 0xdb2388c6810caa 0x48c2c78b2315be 0x211418686e312fa 0x1c441358273069a)))))) (q (q (q (q (q (w 0x7fc065866d0caa 0x201441f86f51086 0x1f5c0a280ed131a 0x1d343e4863f0a52) (w 0x1e240be876b02fe 0x32e41d800302ee 0x33e406d844717c5 0xc1798cad0bc2)) (q (w 0x11c430540db908a 0x18da238c2f30a82 0x11c459188ed1c4a 0x211413980db038e) (w 0x20a4001883f0bda 0x29d4378855a81b7 0x1c4438445ed89d6 0x251c2b78c2904e6))) (q (q (w 0x2c8c54e86390a4a 0xeac2f6884108e2 0x36c42184ed03fe 0x32c17982e705ca) (w 0x14a43eb87c90c7e 0x1d340768829028a 0x5f40bf87890ed6 0x201441f810902ee)) (q (w 0xeb441d898d0006 0x192c3778ddc8197 0x244c680880481b7 0x51653f8dd88213) (w 0xca43c484b31bc1 0xd5413583510646 0x201406586570d3a 0x380442241098212)))) (q (q (q (w 0xd54135827304e2 0x32c41f86570d3a 0x2d62084c1090fae 0x131c08443ad8356) (w 0x146a084c9130196 0x1494238c1ff1816 0x2ef44f98e048a53 0x27cc27046ef9582)) (q (w 0x243a37ac4e307f6 0x377c59847118802 0x22c60bc876a8f93 0x138459a874d08ce) (w 0x2fb245bc83f1be2 0x1ca23e4ce0d0f92 0x201246dc8050656 0x2ef247ec849171a))) (q (q (w 0x1daa4a6c4ad143a 0x5124bec16f11ce 0x1f5c138874d080a 0x9ac41f88b70f92) (w 0x32c08488fd098e 0x1e241ff897c828b 0x20fc45b84b3121e 0x4240658145098e)) (q (w 0x4c40b78788828b 0x59c4448bff0ed6 0x377c706874d02d2 0x291c42343ff907e) (w 0x32c27084471092 0x11bc458874c8f93 0x11be270883f0dea 0x1f2606581090f92))))) (q (q (q (q (w 0x3722458c48f11b5 0x32845de48b785e6 0x5bc3a68789095a 0x20fc45b876b02f2) (w 0x22dc4588846916f 0x42406580030f92 0x35e435147c99092 0x32c26387c88d47)) (q (w 0x13b429485ae8f93 0x183c38086811086 0x1a3432086570cda 0x11bc1ee87d704e6) (w 0xc40284e307fe 0x51442281090196 0x51606584c70f92 0x131c1ffc40111cd))) (q (q (w 0x5bc0b9876b0e9a 0x514259890f0f12 0x424065883f0f92 0x1b942dc40cb9226) (w 0x51603c82528213 0x1482237c2151655 0x62c174452986de 0x35b40078009001a)) (q (w 0x1b9656c887a8d1b 0x18123e4c5d312f5 0x9ec1aa48b19b36 0xce634c8338916f) (w 0xe4a34cc3370f0d 0x1fea46dc2430476 0x1d5a47ec7f70a76 0x25f64e4874b07d2)))) (q (q (q (w 0x14823d7c63f0f5d 0x10c46c749a78a86 0x195c34e82fe937b 0x27de24a84d49393) (w 0x16f251bc4951599 0x992536c547051e 0x14a253cc20b0506 0x10b46c745298356)) (q (w 0x2a2629d8dfb0c16 0x360254cc00d1b59 0x181a54dc5030a02 0x2b362f08aa385ea) (w 0x2baa48ec1b71239 0xbac3464acf83be 0xd046b24ad985de 0x2b641724adf8c7e))) (q (q (w 0x68c11c8b6695b3 0x1ebc1104aeb8c7e 0x16e2587c63f0636 0x229a589c547051e) (w 0x1e433d4b2587d2 0xd046b0467b84e2 0x2c4a596c63f1657 0x18fc5694b319b8e)) (q (w 0x2d2e24a875a9693 0x21f25b0c3c9080d 0x12e25b3c795066e 0x1ad25c6c5bb07fa) (w 0x2e32251c4a70946 0x19142c88b2d0862 0x192a253c28d0c7e 0x13244144b8d865e))))))) (q (q (q (q (q (q (w 0x2f8e6b68ad897a3 0x2b325f6c3471ac1 0x13dc2f94bf596a2 0x14ec3054c0b89f6) (w 0x18841df86fa9827 0x2b7c54c46fb8c3a 0x1cea56fc63f0636 0x18e454d8adf15d6)) (q (w 0x1b241db848a95bf 0x2bae2498a75114a 0x2dca626c211063d 0x4dc09a4b738c7e) (w 0x31f60348154826b 0x32961a888bf16cd 0x47c08c842f0175 0x346b68da08177))) (q (q (w 0x18fc19f8c4c823f 0x2d9431f8ade885f 0x240078dc295bf 0xb9c01180ba989b) (w 0x31f2011c0f1156e 0x151430540bb868e 0x462078cb5106da 0x12dc6064ab781a6)) (q (w 0x54a606c3470c7e 0x28a63ec0d3068a 0x387c2534ca780be 0x19fc12b44a78c7e) (w 0x31762748c5c8cff 0x146a656cd8f0c0d 0x254a657c1ef03c2 0xa5c1694cb382ee)))) (q (q (q (w 0x330e09d83b2997b 0x1aa2664c0eb11e1 0x35c2444cd381ba 0x18fc5dd40d78916) (w 0x5dc0bf873e9777 0xf3c23484b89a03 0x4cc6548acd16ca 0x11a631f831f1692)) (q (w 0x4cc3c48177157d 0x1d46698160959b 0x1a0414b81f504a6 0x2b34336831d063e) (w 0x5dc3c44acd8c7e 0x1fbc56680409693 0x6445dd4acd8196 0x26b40b04ca98046))) (q (q (w 0x21224d6c63f063e 0x26b2659c7891966 0x3b4669c66d0d02 0x34540998cb29a2b) (w 0x4ec01188f09967 0x19b434089ad0266 0x10407682f312d6 0x1e241d58cfa9a2b)) (q (w 0x48c09988291086 0x19b43658681135a 0x26b602080ed0e72 0x4cc09d83131951) (w 0x32a607682e512d6 0x310c5f182ef19a6 0x2a6c07689ad1a2a 0x2b3406580411966))))) (q (q (q (q (w 0x161c55649ad8992 0x2b361398844955b 0xf742b78a6b1149 0x1c9c13585bd0b72) (w 0x32f418e4a6b8cae 0x122c4a38123036e 0x212424a83ab14d6 0x1a3c41487ef1086)) (q (w 0x18fc39c866d0d96 0x3c2621cacd04e6 0x252456f8dcd1b12 0x2a6c3a58b31094e) (w 0x25245fa8da881e3 0x2a6c3aa8b31094e 0x36cc2f6884095bf 0x2b7c3a68b310756))) (q (q (w 0x13b40fa884501e2 0x9ac6218a9b08d2 0x32c020827104e6 0x375c53540f1935a) (w 0x1c644248847092a 0x2b7e56684698cae 0x2cc621584330235 0x156c1ed8c5d1081)) (q (w 0x6ac124824d036e 0xeac587829705a6 0x20a43a68843094e 0x1a3c37988450fde) (w 0x1ce4336863d0d86 0x2a6c138827304d6 0x3c4065804115be 0x330c5f740f1935a)))) (q (q (q (w 0x18fc1098589063e 0x29ae24a8a6a961f 0xdb449185e31545 0x14ec2a28547161e) (w 0x21245568a6b16a2 0x9ac5668d1b0e9a 0x1044d68adf04e2 0x20c0b045e381e2)) (q (w 0x16141ce80969547 0x2a6c5668c771976 0x9ac020863f0bc6 0x3c606580f1135a) (w 0x8c6c5813302c1 0xb941738a8903a6 0x8e07682f319e2 0x113422485770d69))) (q (q (w 0x1ca4451872b157a 0x21244238d53092a 0x206441e87ad1086 0x9bc065826b0046) (w 0x1044d680f1159a 0x7d403a82568047 0xc7c0b081ab0d02 0xbcc65482e70cda)) (q (w 0x32c23480ed0c7e 0x1044d68acd0046 0x4ec04f402381e2 0x29ec15682e70316) (w 0x129c5f18ad905de 0x9ac68d80ed0e9a 0x8c56680cb04e2 0x132402089ad01e2)))))) (q (q (q (q (q (w 0x20cc2b888348047 0x19b4353834e81e3 0x35a45dd439d8646 0x129e443815088d3) (w 0x248a2f1cacd0739 0x3423449ad8676 0x5dc56b44699532 0xf745a488a494f7)) (q (w 0x2a2619f82430b76 0x7bc1b680d50241 0x1d3449183fd006a 0x9ac68d82710676) (w 0x134c0bb84470f12 0x16ec31283dd114a 0x188c5448a6b0ade 0x1ce432b88f90e4e))) (q (q (w 0x21241358323092a 0x8c02085e3073a 0x29ec3ca41ef8196 0x3c37f45e384e6) (w 0x1ca535c00d0012 0x16ec05680ab0096 0xd4401a86a50ca6 0x248c3a68177092e)) (q (w 0x9ac13885e30f12 0xcf41a18341073a 0x8c06583230082 0xd3a011c4c903de) (w 0x5dc562407384d6 0xbd417b87cc83df 0xe760bb878685ef 0x24322f1c32915ad)))) (q (q (q (w 0x194e3e188611046 0x21e253dc29f17ed 0x132441d4a89892a 0x2ac2011c023155b) (w 0x8d454c4ac58b1e 0x343256cc1eb159b 0x13ac6aa4adf836e 0x21d46bb8876961f)) (q (w 0x35dc4094b4990da 0x34625ddc80d1022 0x1dd2234c4691ad2 0x114441b4bef82fa) (w 0x11444094bf58ed2 0x1d64228873c97ef 0x135426b8bf507d6 0x1a1617686849887))) (q (q (w 0x1cfa626c7511899 0x31766df875d02f6 0x32a63bc845110fd 0x343a5fbcbf70ec9) (w 0x32ce26c84d5092a 0x32cc62184951951 0x24f66cc893c9887 0x135c5fa83e9111d)) (q (w 0xc7a65ec4cb09aa 0x354c3104cc38266 0x2dca669c849108e 0x10cc06c4b738266) (w 0x34ca67dc14f02aa 0xd9c23e4d158b0a 0x34c6523887c9a33 0x1ef45a2802f17d1))))) (q (q (q (q (w 0x34be0cf8d2e9a6b 0x34f600680091add 0x11f24c0c6571301 0xe5e21f8445072e) (w 0x179a23ec5271301 0x28e26a8c8d51aba 0x290a21cc02d0872 0xfdc4ed4a3981ce)) (q (w 0x290e2b8872a87ef 0x872535c78f14d5 0x73c602421d9362 0x3f457741cf99b2) (w 0x30166448d4e9363 0xf26acc0510119 0x357605180a9073e 0x5a26b0c13102c9))) (q (q (w 0x356608081651ab2 0xea0f8c1f10749 0x12f401140218042 0xee0778be68047) (w 0x239a09bc137085d 0x130c63c43a5898e 0x239e2638df0885f 0x35125bcc4bf16f1)) (q (w 0x3046474be785da 0x13062608a728183 0x3012539c60f1a29 0x346c4b24c058992) (w 0x2da61b28b6892cb 0x358a58ac6111629 0x61433a4c798346 0x26e003809a8ceb)))) (q (q (q (w 0xaf2119c4f90465 0x69424142bd89f2 0x323e2618da28907 0x42268ac1a51c3d) (w 0xd9467541099a36 0x331e2618cc699d7 0x4b25b4c39b16d1 0xa34241412d9a36)) (q (w 0x12fe25f8a368907 0x35a51bc3471a29 0xfac1eb40d78986 0x32c61b18cb09a2b) (w 0x227a693c0fd1a4d 0x227e41a88311396 0x2a626a2c18f0641 0x16442dd4d638472))) (q (q (w 0x27064e0863a9acb 0x25d64eb897513b1 0x24d26b7c1290f25 0x5a402889ff1b16) (w 0x21426bbc10102ca 0x1c342a84d798ae2 0x27fc0e745518d92 0x36266fb87b2839f)) (q (w 0x11e26c5c2970631 0x1e0a6c9c4e514fe 0x291c6944d97893e 0x141c2704d999302) (w 0x25c43944507895a 0x2cd26cdc85510ae 0x237a6d0c4e108ce 0x273c5334da380ea)))))))) (q (q (q (q (q (q (q (w 0xab40c749cf89ca 0x36666cc8d309b5b 0x19aa6dfc1cb0a99 0x1e2a335c50d003e) (w 0x7d41864c6598ca 0x27c450c4dc384ca 0x351a50cc3fb1942 0x32dc1314d47893e)) (q (w 0xdbc0d5895a996f 0x173c60a85109b8f 0x10fc221840b06de 0x1ee41058a98982b) (w 0xab416d8ce904c6 0x30562758c1485b7 0x2ff26e8c0811be5 0x32a444787190a4e))) (q (q (w 0x2ff66cc86571116 0x31fa6ebc1391571 0x5f43af4dd982fe 0x37640b3813b1bbb) (w 0x5f43b24dd79bae 0xab407d8a109bc3 0x2ff62658bfc9be3 0x37ce0768dd902d1)) (q (w 0x22ae36f88ab1211 0x25ae4b58a0f16dd 0x3b44b58c871155 0x39c4b548ab97fa) (w 0x1e546fb875681cf 0x21f453e817702fe 0x2ff407388ab0dd6 0x2c9438c889e81cf)))) (q (q (q (w 0x24bc6f9489f8cae 0x39c5fe889f1157 0x2d0450840e79a62 0x10244fc0f5087e) (w 0x24d2295c6570a56 0x2af435a496b81ea 0x15ec39487bb103e 0x13dc2938d290a66)) (q (w 0x134413985af0b5a 0x1134224852b099e 0x133e32b87010082 0x133c6b9889f1089) (w 0x111c5fe8a750e1a 0x149c39b44cf81ce 0x128458845339082 0x13d41aa8b490fb2))) (q (q (w 0x102c2e4818906ba 0x174c29980f5087e 0x1a7422684471726 0x1c3432b87270e32) (w 0x3d460a453394ea 0x14cc439884910f2 0x29d43868447086e 0x14ce45587350e3e)) (q (w 0x10fc43a840b16d9 0x35cc422843701ea 0x111c267853310de 0x37ca073cbfd01ce) (w 0xcac25f44cf9a42 0x1c642e98bbb097f 0x3245a245338cae 0x14cc439457b85d2))))) (q (q (q (q (w 0xdbc39a871f12b6 0x10fc2bd81ab0886 0x2ff406580f5088e 0x12fa299c0e71b32) (w 0x14cc43e88111ae6 0x37dc36f40e781ce 0x12fe3c88753142a 0x12fa299cdf70dd5)) (q (w 0x13440bb817f0cfa 0xd0408f44bf84e6 0x375a268c611063e 0x1fc0b5467d9156) (w 0x1344108811e913f 0x1d741a18de2823f 0x1844295817702fa 0xab40c644d181ce))) (q (q (w 0x1342455c31f063a 0x2c4609d8a0f98aa 0x283c58880ed19dd 0x3d437044d189a2) (w 0x4e409986fe8dc3 0x2112588c13b141f 0x2d0626881650202 0x2d2609d81390dd5)) (q (w 0x32a268c4d11682 0x2afa5a0c4d10202 0x2d040b5807f1106 0x3154510873c9107) (w 0x220e441817f02fa 0x2ae45a0cc550ebd 0x220e441852b02fa 0x2db6223843f0195)))) (q (q (q (w 0x1b8605f86e10ebd 0x5a409880ed0eb9 0x14ac5ddc17d02ee 0x1025fec88300a2) (w 0x4bc3c844bf897e 0x2ff40bb847d0dbe 0x12fe441852b097e 0x23046fb82ff0ead)) (q (w 0x14ae32b869d1492 0x132c16888ef111d 0x14ae25f80410a56 0x1a7409887410f29) (w 0x12fc29588110cae 0x2ae4375452b89a2 0x292409788c09107 0x2fc063888f96da))) (q (q (w 0x134429586eb1106 0x348429944d1897e 0x5dc0bf87950eae 0x98225fc4bf09a2) (w 0xc8419182e11c5a 0x32c308821519ee 0x39c044816b1196 0x353c06544d1897e)) (q (w 0x134626880510276 0x1a743088b1b1155 0xc8c56b452b8cae 0x371c2bd45339156) (w 0x220e07d8b6d0886 0x220c477c96b0ebd 0x11f422384510196 0x20c2441c7350e3e)))))) (q (q (q (q (q (w 0x1d0c3a9496b964a 0x216c3c8827f0646 0xbac5bc835506a2 0x6fc6ca869d0d96) (w 0x2f406486570e72 0x3d45b6857b0816 0x20344b5888b0196 0x132c29588830dbe)) (q (w 0x39e26884bf01ce 0x222e10b82ad0641 0x65c0cd81070601 0x24d2477c8ef19b2) (w 0x1b7c23e84510dc2 0x39c26881390dc3 0x2fc5b6896a95af 0x220c07386e1018e))) (q (q (w 0x2d02073c4d115ae 0x1b8649584d182fa 0x220e30883431155 0x39c25f8ab90dc1) (w 0x5dc0be875c8dc3 0x22ae0058df30262 0x23bc0638d2112e9 0x22ac33e80cb17fe)) (q (w 0x39e25f80e70dc2 0x211233ecdf31bb9 0x2112370c0891196 0x229c3618447156a) (w 0x21c41a897d0e72 0x1b8437580f702d6 0x502370c0e7097e 0x7bc18386630126)))) (q (q (q (w 0x34ec3ab83290cae 0xca457b877501da 0x4c440887951182 0x370a049c1230276) (w 0x4e444741418caa 0x24c37580bf018e 0x24e07384bf0dc2 0x2fbc0bb84cf0f29)) (q (w 0x24e25f80e70126 0x24c43d83d30fc9 0x22446540e79256 0xc1e049884683df) (w 0xfa459284471569 0x3ec39c86c3106e 0x21ec0738717060e 0xc1e09d80e78126))) (q (q (w 0x204c2f181310f2d 0xc1e04980e7060e 0x24c18381390e2d 0x4bc3cb44bf81ce) (w 0xc1c38b88130bc6 0x39e04984bf01ce 0xc1e09c813b0e2d 0x1d646908df70e2d)) (q (w 0x39c0bb817f0f2e 0x27c70d40938126 0x2924670882901da 0x27e00584cb114a) (w 0x27c073c4970f11 0x13c21a8156813f 0xc7c18e82c10bce 0x123c30883430c6e))))) (q (q (q (q (w 0x195c3688a491966 0x27c62a8ce11bee 0x289c4eb409f8996 0x12fe00588cb0202) (w 0x6242e7409f813e 0x7d45c04187830e 0x10441df82a4899f 0xcc42a8872b0b96)) (q (w 0x29d466988491aa6 0x195c39387350e1e 0x2e92152c83d1032 0x13ac15240818102) (w 0x112422688411086 0x132c4b88a49114a 0xb4447882ad162a 0x37c447745518606))) (q (q (w 0x1b8653e88488cc7 0x125427582a51149 0x113442488411086 0xb44152c6e10892) (w 0x198c18185511106 0x184c2994551813e 0x3512299c09f0aa2 0x1546309888b042e)) (q (w 0xc0c168852b0549 0xa9604f85330aa2 0x14b41aa822f06a1 0x228c34e8493104e) (w 0x195c5248a7d1302 0xd5413588d88a57 0x111c221852d8f8a 0x152c49480fb0a56)))) (q (q (q (w 0x23bc07d8b6f037e 0x27c0498533054a 0x2fa2152c0cb013f 0x27c152800b0202) (w 0x14ce51389d88a57 0x14ac04f81ef0195 0x1c6434e879c8a57 0x195c36884d90aa3)) (q (w 0x34d45b646638126 0x111c06581010886 0x31e2370c09f0cc6 0x183c53989a5046e) (w 0x6fc2a587dc8f3b 0xf7407d89d90af6 0x23bc32b88a70d3a 0x14ac37082a50126))) (q (q (w 0x13c429646e1813e 0x111c5b684430af6 0xa9447780fb0dc2 0x27e049852b013e) (w 0xa9614481bf04c5 0x2762278c5891799 0x1a74382452b8f7a 0x8dc539452d8cae)) (q (w 0x63c58a46e1934a 0x1ef61ee85be8e0b 0x2eba3e2c0c91529 0x23bc36c42c18582) (w 0x27c09c809f0276 0x1f9647788f08fbb 0x27c06581011566 0x2db433148838fba))))))) (q (q (q (q (q (q (w 0x27c44180bf018e 0x5f439e409f8fba 0x3b4510866382fe 0x27c55c816509a2) (w 0x4ec0bb8a0e89a3 0x220e0288bba8fbb 0x220c5ff8a131269 0x3402445c4d1013e)) (q (w 0x2fc0978169010e 0x27c26888830cfa 0x12fc423409f9116 0x211a25fc09f0e2e) (w 0x2ae425f44d183de 0x19f63528350897f 0x306a441c447087d 0x40c4f4488b9396))) (q (q (w 0x130c418488f9226 0x23660038a2c9157 0x244c08184bd111e 0x23be2618834911f) (w 0x1bfa4b5c4c31395 0x149c328497582e6 0x36606c81569397 0x2ae24f4c2ad1629)) (q (w 0x4044ec8533018e 0x283e44784bd1226 0x16da4fec9fd1319 0x200a509c4ff0a02) (w 0x130c41c4a278986 0x2a56261874a945b 0x273c2b482350439 0x72c28b8c6d1a6e)))) (q (q (q (w 0x24d4500868b038e 0x243c1e783d1088a 0x27c450380510fbe 0x5940b4845d08b2) (w 0x223c4c684bd09ca 0x283c4898101142e 0x14450d421d93fa 0x5940b483d1818e)) (q (w 0x1f7e26187868a2f 0x225619b896b1129 0x116c4f883cb1665 0x72c5008a1a926b) (w 0x5940b48d5900a2 0x263425e84531942 0x283c080821d111e 0x12f428b421d942e))) (q (q (w 0x12f410e843f111e 0x34ba10ec9130202 0x30146ac42d985b2 0x223e4bc861e8a2f) (w 0x116c22c886706d9 0x273e4fd8a0892f3 0x1cf244ac8951459 0x3fc57749fb82e6)) (q (w 0x22560b78894940f 0x1f7a078c4c301e1 0x243c4f884b1112a 0x28944c78447142e) (w 0x22564fe898d08ba 0x34ea261c4c31065 0x225427249fd81de 0x2256489898d097a))))) (q (q (q (q (w 0x283e0b781790e7d 0x15324fdc9fb0eb9 0x2812559c18b032e 0x263444a891308b2) (w 0x1f2619b87c8912b 0x27524e5c27f1395 0x5e40084a05866e 0x2bbe29d8b4e95af)) (q (w 0x210c4228a051091 0x77c6784a058f12 0x2bde6d9853b0a36 0x12f4272845b1225) (w 0x185244ac895131a 0x243c320892b0276 0x109446b80f91436 0x137448989f906da))) (q (q (w 0xf2425e8a17131a 0x25ac6844b15912a 0x123c2028a9502da 0x2e543ef890f145a) (w 0x10944c786bb144a 0x263426e891306da 0x2cce44a83c9142e 0x48c09d8973144d)) (q (w 0x2ccc20488ef151a 0x243c516848f0986 0x3e450d8b950fbe 0x27e41b6842511ae) (w 0x285c4c684dd1226 0x1e9c44a83c9097a 0x244c25e8b39162a 0xf744e54973912a)))) (q (q (q (w 0x4ec6ea49cb912a 0x1c2432a8bc7144e 0x23bc078807f0b52 0x2a7c2928a1b0812) (w 0x2abc30187a701f2 0x10942188b1511ae 0xdb44fc8a2d0fbe 0xf7425e890f172a)) (q (w 0x263426e8a170986 0x244c4b988950792 0x244c44a84bd1672 0x244c59b898c81e3) (w 0x1a8c5f245a9942e 0x1a8e44a83dd04fe 0x2a523d3c9df1319 0x1e9c2298ca10d46))) (q (q (w 0x285c4898895131a 0x59446c83d08d47 0x117407786bb11d6 0x28b43518a2507a3) (w 0x23bc489898d097a 0x130e26180f10b52 0x22ac29286871bd1 0x2f944e586510d3a)) (q (w 0x22541ee817904fe 0x2a54513821d1446 0x114c49a8ca10c22 0x225425e84ed09c2) (w 0x23bc4c78a171226 0x263426180f10b52 0x289422e84e08987 0x244c4c684bd0986)))))) (q (q (q (q (q (w 0x3fc50d44c381e2 0x13822d4c91301f2 0x12f4261865188b6 0x3c60788913131a) (w 0x5e43ef8e031529 0xcac4b5897b02de 0x28b42478895131a 0x28944c78a27142e)) (q (w 0x1a4c091830a8987 0xb5403f86891baa 0x2a7c06e85a90812 0x10941968aaf11ae) (w 0x28c45ca836d0fbe 0x289c4cf8b39053e 0x28b44898a171446 0x263426e821d097a))) (q (q (w 0x130e26188950792 0xed453181231335 0x26642e580dd09d2 0x1c6434786550e16) (w 0x111c22985f70e42 0x263c4b5829f0f4e 0x130c0788895131a 0x8745118a171226)) (q (w 0x12f44898651144e 0x2a3210ec4c3131a 0x184c56d43b58276 0x244a10ec21d01e2) (w 0x8744c684bd07a2 0x8743078ada843b 0x283c4fd40f181e2 0x254446e834e843b)))) (q (q (q (w 0x1d940b7878287a3 0x130e0788656897b 0x16a643c8cc71071 0x194601480250885) (w 0x195e415817f0e95 0x331a344c17f0ea9 0x5f43b946a3915a 0x1f7e47f8b948f4f)) (q (w 0x1d3a344c68910a1 0x198e331876d02f2 0x19fe07881b70cfd 0x6a43bec3c90ef9) (w 0x151c5204895878a 0x22b605c8a089157 0x214a46bc4c91631 0x348460248dd9af2))) (q (q (w 0x244e1d58a5491df 0x3ca200c40109c9 0x1e9c42840f386fa 0x334074811a86fb) (w 0x1e9e2c2862481d3 0xd3a35cc3610d71 0x1164487496b84e6 0x1cbc0bb879492e7)) (q (w 0x1cbe0788a49073a 0x1cf24c6c4e91225 0x5bc0b9875f076a 0x4ec5468a0e931f) (w 0x263e4c7875d0dfe 0x3fc0b480830439 0x263e34584c5131e 0x1d1234cc6991071))))) (q (q (q (q (w 0x27f24cdc753036e 0x73404249cb8992 0xde63588378810b 0x4cc4efc4c911d1) (w 0x27ee22e84e493f3 0x148a4d3c1c3134d 0x215a4fec37f039a 0xc8c06248dd91ba)) (q (w 0x2a2a504c35104d6 0xd5250bc4250856 0xe744154a099412 0x286e0788a4a873b) (w 0x332a511c5470b6d 0x1b52512ca8b142e 0x3ec0c646d581e2 0x1362513c2e91906))) (q (q (w 0x3c426a44d981e2 0x122e078848a89ab 0x135a244c0f10911 0x3c426944d781e2) (w 0x1236078848c89a7 0xf621ebc0f107ad 0x3c41ea43d981e2 0xf6e07883da87ab)) (q (w 0x29224a9c0f112a5 0x3c44994a2d81e2 0x28c60788a3a9267 0x1aa251dc0f1148d) (w 0x3c445146a981e2 0x1cde07887369147 0x1cd2336c0f10cd9 0x3c453a473581e2)))) (q (q (q (w 0x1ce60788738948f 0x220231ec0f10c79 0x3c4540488181e2 0x1ade07886b69493) (w 0x271a482c0f11209 0x3c424249c781e2 0x292e0788ab4890b 0x102481c0f11205)) (q (w 0x3c4580404181e2 0x229e07888a694c7 0x30aa4e2c0f11389 0x3c445a4a7581e2) (w 0x22a607888a8916b 0x1c72540c0f116d5 0x3c4542471d81e2 0x2a560788cd6950b))) (q (q (w 0x31ea452c0f11149 0x3c43954aaf81e2 0x1ca607887288e57 0x2afa36dc0f10db5) (w 0x3c46fe4ab581e2 0x154e0788552957f 0x2b224dfc0f1137d 0x3c44464ac981e2)) (q (w 0x17b607885ec911b 0x247256dc0f117e1 0x3c44fb491d81e2 0x2bae0788aea93ef) (w 0x32f2580c0f11609 0x3c41e94b0581e2 0xa8e07882a287a7 0x11f258ac0f11c2d))))))))) (q (q (q (q (q (q (q (q (w 0x3c4521447d81e2 0x2c660788d9a9487 0x310a599c0f11a29 0x3c44c04b4181e2) (w 0x29de0788a769303 0x272204fc0f1013d 0x3c404949c981e2 0x2c960788b248127)) (q (w 0x178a554c0f11551 0x3c429645e381e2 0x3c607884be8a5b 0x1a346b68c5905c9) (w 0x316c17342e58c7e 0x9a2172c2e5037e 0xab4170818f004a 0x1a360128c68897f))) (q (q (w 0xc82337cd910cdd 0x18fc0ae8dcf05b6 0x98c0e481bf04ca 0x2dae365873885b7) (w 0x1e45bcc2650081 0x13f450e4b8180ea 0x99401381d4975f 0xfe42d889829777)) (q (w 0x98c5df82648b63 0x2f1e1d58842977f 0x317a46cc02511b1 0xb1c6b84bcd8c22) (w 0x1ad25f2ca9f1826 0xbe25f7c44b089e 0x1fc0514bf1858e 0x23ee47d84d897fb)))) (q (q (q (w 0x2f6a562c3f91589 0xbc44d3846b07de 0x35fc62b43ef95ba 0x253c34684bf00aa) (w 0xb8c5ac8235047e 0x1560e58bdb0e06 0x135a235c12d09c9 0x152225fc3df0926)) (q (w 0x33946fd468d97e6 0x177c54f49a785da 0x30562548d0897e7 0x8fe558823f14ad) (w 0xbfa295c0070a55 0x16241c948fb91f6 0x28605081588b13 0x257e270895f0235))) (q (q (w 0x2e3e09d8613171d 0x348a615c921148d 0x1a9c3364c438016 0x317e0ff8a4898b7) (w 0xfa426c894307b1 0x2e263098b8898d3 0x85463189b90019 0x2e9c58e8b889373)) (q (w 0x1af41eb4c7b8c26 0x72c29146bd93b6 0x320e645816a93b7 0x18da643c6c1085d) (w 0x9040564c8b8586 0xb7c54f4cb38476 0xf141d94cbd8a76 0x340048d48878b))))) (q (q (q (q (w 0x164411b863a99a7 0x3396131804099af 0x35ba5ddcbbb04c5 0x1afc28645938b26) (w 0x98c03a81ab07ae 0x138a35fccd7136e 0x12bc4bf49b7895e 0xf7455083d692ff)) (q (w 0x12cc2704aa189c6 0x33be2008af899af 0x2a7c684cce70c05 0x2be647f8af89a2b) (w 0x287220acccb0829 0x13b2665cab10a06 0x120a54bca9716f6 0x164466a8b7b8bbe))) (q (q (w 0x2a7c5f98cca9a47 0x13b423888329997 0x18e4308860f1006 0x227447c84d7091e) (w 0x1f5417f869d0d4a 0x20ac32b826b050a 0x332c1c983dd0e96 0x164411f848311b6)) (q (w 0x2a5c29d8bf31b5e 0x47a238ca9f0bc2 0x1d043c5411f8276 0x130c4c3489d900e) (w 0x34a62c28096930f 0x2722697c0071a99 0xf0c4c14d3182f2 0x40421f49838aca)))) (q (q (q (w 0x200a69ac40b1052 0x35163088d378bc6 0x19146a4c323130d 0x1da43c3816f1a8a) (w 0x181c2a282f319aa 0x1a146d785910c06 0x34c43a546459156 0x32ae65584830faa)) (q (w 0xaf413781af15b5 0x7fc667855b0776 0x1d026a2ca470de2 0x120c51b8787141e) (w 0xa6c6a287d5050a 0x32ac41984eb0b96 0x130c39a869d0e1e 0x89c3d4859f0c2e))) (q (q (w 0x31061428c408907 0x16f414b85fd151d 0x1c3c14685590b96 0x13ac69887350e96) (w 0x1f544178cab1066 0x120c40183411882 0x19142e885df09de 0x22ac3428daf1062)) (q (w 0x225411b86388907 0x120a44ac591134a 0xeb4286448388e2 0xeb627587350e3e) (w 0x172c655c70f0e69 0xd046208a8f052e 0x225441984eb075a 0x182c292854506da)))))) (q (q (q (q (q (w 0x20bc241876905e6 0x22ac3428daf1062 0x191427785df0ba2 0x34d454043ad88e2) (w 0x18fc307883309d6 0x20c432285d1075a 0x345441443ad88e2 0x172c2e785d10816)) (q (w 0xa7c27587350e1e 0x184430788031066 0x20a2241c8310c7e 0x1aa41b780dd0882) (w 0x1c7c30185250a16 0x173c2e8840b0e6a 0x1c3c418829f0b96 0x11c41d687ed0e6a))) (q (q (w 0xd440b787688c8b 0x1e1c2a3860d1b9a 0xc8c1a083431b5e 0x2292306c63716ca) (w 0x2256247862d162e 0x18e41a08af11b5d 0x15bc3178d6a951f 0x291c3788483151e)) (q (w 0xa5c2f086451006 0x1cd438785d10b96 0x18be1d687ed08e2 0x20ac2a386571129) (w 0x31044988daf1626 0x20a4318862d0bc2 0xdbc5a984408c5b 0x18b43ea8db11152)))) (q (q (q (w 0x240424188311052 0x102c32288030e6a 0x1fb423885d11502 0x18d2316c62f075a) (w 0xd441918a09099e 0x243c6d8839d0faa 0x14942a2850d1646 0x200c316860d0c06)) (q (w 0x120c418882f0c8a 0x291c37887350e3e 0xeb43f684c30d3a 0x11c441884eb08e2) (w 0x16c1e287d0899f 0x1fb424185850aca 0x20cc4d28471075a 0x195c446460d899e))) (q (q (w 0x31dc5c1855904d6 0x8dc6d785471446 0x177c1e286390646 0x159402d860d0bc2) (w 0x1fb4241882f134a 0x20cc2c28471075a 0xeb623884ef099e 0x1c02238c4c719dd)) (q (w 0x1462241c5af0986 0x314a267ca9d072a 0x2f1c1eb45658c7e 0x18b63268a468c1b) (w 0x18be10b808704c9 0x2124318c3ab0d79 0x191630986111086 0xf5c326c6c10c79))))) (q (q (q (q (w 0x1f5c28f8cfc8caf 0x1c242d6856f1276 0x32c1f686451122 0x147e1d58843074e) (w 0x3ac4788b1d171d 0x28f46f18c5502ca 0x1dac41d8133098e 0x5cc0bc817f0f12)) (q (w 0x19141d588430a3e 0x195a28fc0cb07da 0x13b426745ad87da 0x1b2c35183d68c8b) (w 0x1a8e1d587390d86 0xf5a35ec2711119 0x188c5c082330752 0x9ac13d82771726))) (q (q (w 0x223436186a70e4e 0x85c39c866d0986 0x1a8c42186bd0082 0xf743d68173066e) (w 0x167c41484db091e 0x2e543c4890f1092 0x8ce202874d107e 0x9ac139862f0081)) (q (w 0x1c9c502834f108a 0xcdc33684c30d4e 0x2e5424788490f12 0x223213bc83f121e) (w 0xea619b827f02e6 0x1d3213bc36304ed 0x1e2442282770752 0x8cc2558849095a)))) (q (q (q (w 0x2bfc491423386c6 0x37fc1318bc10a26 0x131c7044277842e 0x37dc49788f08753) (w 0x20fc1d480231a0a 0x34141da88f0895b 0xed641d84c7147a 0x1daa26dca3b1091)) (q (w 0x32c0b78177076a 0x111c1a184da876b 0x1d0c06044db908e 0x27cc47880b709b6) (w 0x308c5608e070106 0x131c6f38bb7151a 0xed43c480cb107e 0x136e506863c8183))) (q (q (w 0x1e2406581330181 0xcec4dc40c1876a 0x384407588f119ee 0x23cc043863f02c2) (w 0x5f43b584ad0266 0xed43c480c11076 0x20ea060c83f0196 0xed6060874d02fe)) (q (w 0xb22289c1330195 0x2e546d0462f99ba 0x147c2d646a399d6 0x9c435188450b5b) (w 0x377c03a87d71052 0x1dac3c484c7176e 0xed4065817902e6 0x30641f80c10e9a))))))) (q (q (q (q (q (q (w 0x20a403c82750b59 0x38243a688f30fae 0x9d641f86a3108a 0xbfa1dacc550005) (w 0x125442445ad8d4e 0x1af624781550686 0x30426b85ad0db9 0x12c41483eb0d7a)) (q (w 0x59c3a680eb11e2 0xed449784ad02ca 0x9d441d88f30fae 0xb1c17d42758a26) (w 0xcfc4d643b58bfe 0xea641f83a88a27 0x4842d6c447114d 0x78410a88f1019a))) (q (q (w 0x99c13281c107ba 0xd441d80c10156 0xea40118de50006 0x2642534121833e) (w 0xea629f85bc8383 0x482253c0cd02a1 0xc13a84ad010e 0x384466481608243)) (q (w 0x12b431f808708de 0x48428982750266 0xb0c69f41218006 0x12b62638de288df) (w 0x182a35ec0290701 0x18f2384c60317e2 0x130c39947438de6 0x1b640b347338ae2)))) (q (q (q (w 0x1b4236ccc4b1a0a 0x1a3c33647d58986 0x23ce2638022912b 0x19b435380c1117d) (w 0xc8c151493b8fae 0x125465a49ad8182 0x28360608829140b 0x243a547c0c11569)) (q (w 0xb5a1ffc88907fe 0x85c5044895912a 0x125c65a8828953b 0x14947054af19076) (w 0x1cd415a864e95ff 0xd54117827d0672 0x4fc261869d06a2 0xc0c06087ad107a))) (q (q (w 0x125c245464f8c2e 0x34b4323883b0762 0x20643d6876b01c2 0x2c4e09180dd0fde) (w 0x12241f9840d0d65 0x1b2424b8aeb09ae 0x131c1ff4489948e 0x2c4c244883b15d7)) (q (w 0xa5c150831d0246 0x240436482d305ae 0x6543a68735148e 0xcbc13e827f1086) (w 0xd5454e8323045e 0x20f434e86d106a2 0x20fc06088190f5a 0x24ec32787890c22))))) (q (q (q (q (w 0x122626180030fde 0x193e3098c5b1539 0x3746968a0d1075 0x9fc347874d05ae) (w 0x130c3688ab50cda 0x1fbc06084891092 0x131c57844899276 0x9fc1fb46c98182)) (q (w 0x1a74060889887ef 0x24ec04382669133 0x2ad413584890356 0x130c06088990e9a) (w 0x2266191888c8913 0x184419e8a651b01 0x283610b89a49277 0x243c255853d18dd))) (q (q (w 0x1ba60ee86e88957 0x99c28e83950d79 0x70e29f81c30752 0x23c415581390639) (w 0x8540e18923193a 0xd4450483230416 0x184406084c30d3a 0x9ac0018489108a)) (q (w 0x15bc52e41c3951e 0x282419181f50aae 0x18f434e86f306a2 0x70c42084eb0986) (w 0x20fc0608a8f04d6 0x211450688430c22 0x2a7a0e1c0030912 0xe56423853b169e)))) (q (q (q (w 0x211c2ff8b5715f5 0x14745a78c128a3b 0x211c29d81c3072a 0x1c6a1cac489108a) (w 0x14942d980c50646 0x15bc24488450006 0x26a44d183b28a3b 0x159c1e3856d0b6a)) (q (w 0x32122dac613042e 0x187c1918ba700b2 0x9ac1aa869f1242 0x85c2b3856f0182) (w 0x16f202cc0030c26 0x159c02c851d0b6a 0x21140018613042e 0x9ac55a40598912))) (q (q (w 0xc622dac0c10a3b 0x1e241918297026a 0x1a3c528835105a6 0xc2fa87210d4e) (w 0x9c42487ef0182 0x9e13181ab04ca 0x9c29284cf0b79 0x30428e8489108a)) (q (w 0x4d62928736804f 0x82c2da869f988e 0xe546a98059004e 0x212424488450006) (w 0x82c34f40278386 0x12244228003042e 0x6743278c4680b3 0x30402c8bbb177e)))))) (q (q (q (q (q (w 0x16d424488450006 0x20a202cc0270386 0x15b41ee83a70cae 0x33c42de80750c26) (w 0xc5dd8bbf04ca 0x20a21cac489108a 0xa840ca8647075e 0x172c00f81b30af2)) (q (w 0x142c159850d0aae 0x248c37386f30e1e 0x17b431e87350a4a 0x210c6238cf109d6) (w 0xe540fa82170416 0x20643d6883d0b6a 0x122442280030fde 0x9c42081c31092))) (q (q (w 0x20a200fc059108e 0x15dc32586b506e2 0x14342ab81b30af2 0x149437386f30a16) (w 0x210c62384eb0c7a 0xe540fa82170416 0x20643d6883d0006 0x210424488450fde)) (q (w 0x174c42385d90bb6 0x9c00f851d1092 0x25ea00fc0c10386 0xc8c2898789093e) (w 0x21246a985b5018a 0x37ec423819f0182 0x9dc3098c5914ca 0x85c244884509de)))) (q (q (q (w 0x9e001801f09da 0x85c01385851275 0x7c27684ef04ee 0x7e24488450006) (w 0x1acc091849d0915 0x172414b841b0642 0xe4429a86ed0b96 0x206441e85f70bea)) (q (w 0x2eba013c3a70c26 0x123c26b883b0466 0x211c01385d10fa2 0x1b1c385889311f2) (w 0x1a7435086a5152e 0xf741e183530fc2 0xd0c470826b0f12 0x75c29f8e1d0646))) (q (q (w 0x24ec5e6892315a6 0x1414274883f0182 0xc309856b09de 0x122442284ed0b0a) (w 0x156414887a6804f 0x149444b4059812e 0x3162dd85b704d6 0x248c2f0884700b2)) (q (w 0x10c42e8883f0182 0x16146c086130c72 0x1660018489108a 0x18e46228887152d) (w 0x23840cf85850c26 0x70e27684ef0a7e 0x70c191867b1051 0x20fc060828f0e9a))))) (q (q (q (q (w 0x248c19e80588387 0x70c70e40598006 0x211400f87d700b2 0x84c0fa84ef0912) (w 0x9e2768003004e 0x304a0e1c4951075 0x3522119cdfb167a 0x8c13a42778182)) (q (w 0x30441d871d19b6 0x1e240138d53003e 0xe464e4874c84eb 0x9d21cac0c1080a) (w 0xf741ca883b182a 0x1f5c24488450182 0x9c6a98849003e 0x3142af8ad284eb))) (q (q (w 0x184c0608d5304ea 0x2114013827709da 0xa1e1c0030912 0x25dc1c9441b95a6) (w 0x184c20d82130abe 0xc00f827709da 0x9c1e188470466 0x9de244884509de)) (q (w 0x15bc1ca81c30e55 0x9dc32f839314ae 0x9c42484ef0fae 0x211c2448845003e) (w 0xf7445341c38786 0xe44060865f14ae 0x32f454f883b088e 0xf0c42381c30ba2)))) (q (q (q (w 0x7c3eb883f0182 0x13bc2768489108a 0x11bc2af8d868387 0x211429d83930212) (w 0x13b430984ef0912 0x67c14880270006 0x9de00f81c30346 0xbfc2de88d10d41)) (q (w 0x9dc4238d5304ea 0x1f5c060874d0522 0x9c2448845003e 0x9de0e181a3033e) (w 0x4d41cac5b50b79 0x21144238d5304ea 0x2a7a09ac0270912 0x1014163883b0b5a))) (q (q (w 0x9ac2de810907ba 0x9dc09a853b151e 0x13bc01381c30346 0x9e24488450182) (w 0x1dac5f78abd0c55 0x129425487890242 0x42640c87ad107a 0x4d62ef8b1b0c6d)) (q (w 0x4843c48b8d0945 0x211c67084c106a2 0x4244248611026a 0x20f4001826f04da) (w 0x1f5c06088190f5a 0x101441d883f0ab2 0x2ad42478489108a 0x229426186d10d3a)))))))) (q (q (q (q (q (q (q (w 0x2114202883b114e 0x7c1ee80c10912 0x95c4e188408213 0x15b42d881f50cfe) (w 0x1e41d588430c26 0x4861d388290e9a 0x9c445b8a950025 0xee41c486b50cb2)) (q (w 0x20ec45288a70842 0xf5c1ec836f0242 0x1b0c084874d00f2 0x1a7432d86d10d02) (w 0x20a4261866d0e72 0x30440c883d0006 0x1f5c24488450fde 0x4e1ee8027003e))) (q (q (w 0x238410981eb00b1 0x211400189a51976 0x16600f80270912 0xb4a084cd530e6d) (w 0x9bc13689910542 0x944286807b00fa 0x248c0db867f0566 0x4244238547128e)) (q (w 0x122442287ef0a4a 0x1b9c336868f0d02 0x7c3eb88290c7a 0x7d4109807b872a) (w 0x16424488450006 0x16403d41218026 0x12244228c250026 0xc30980270242)))) (q (q (q (w 0x1cac2e182d280f7 0x2e741eb86b3077a 0x1b0c336868f0496 0x10641b88a8f0e72) (w 0xdb4159850f0a1a 0x251c2a28923036e 0x149408488470a8e 0x1fbc40c87ad107a)) (q (w 0x1b9c2448845107e 0x212400f87d70c7a 0x70e28e85bc826b 0x164060807b026a) (w 0x211461280131052 0x15b41d383c70912 0x9c09085670ade 0x1552013c0030c26))) (q (q (w 0x123c1d58a4d0b82 0x1cdc19e85e50c6e 0x14f4423892306da 0x2b7c42089470752) (w 0x14942b7858f0b22 0x18442da85bd0b76 0x211441f87ef0006 0x1b9c42180130912)) (q (w 0x20a4013863d0de6 0x211a001c01f0fae 0x14940848adf128e 0x1b9c3eb84890fde) (w 0xc0e1801f0c7a 0x211406080271086 0x136a001c0130912 0x1edc18d40138756))))) (q (q (q (q (w 0xcec617401f863a 0xeac2464027867e 0x1ee615862280b3 0x4261f283e10d69) (w 0x48609483291601 0x223209ac27f1119 0x1ca20e1c1730652 0x2e140b24275865a)) (q (w 0xace24b8a2c84ef 0x1ea18ec08b0d2d 0x174c395407b8656 0x27bc22d8a24867b) (w 0x18fc7044371898a 0xe9e3a1855a872b 0x9541dcc6810cd9 0x2e3c10d8b1e8787))) (q (q (w 0xf96142804087c3 0x10660ce859112c9 0x94220dc29f1491 0xa245e0425184e6) (w 0xd742aa88208863 0x77c45c448986b2 0x330a132c21704ca 0xd0c55d448b8686)) (q (w 0x86e10d8c3e89b7 0x32b2096c8870259 0x22c42a483630742 0xa1439d44e9854e) (w 0xa9c15282630a1f 0x26f466f8d8e8a27 0x19bc02a845b0c0e 0x144c153873b09d2)))) (q (q (q (w 0xb8410a82dd12ce 0x13a64b0884e80ab 0x16fa29ac0fd1b59 0x233401c858f07fa) (w 0xe60f983a30222 0x3092088c2150a25 0x19467d41f38c26 0x4ec07682ad067e)) (q (w 0x22c42a3873b0a6a 0x19615382dd12ce 0x288441d8c5d1459 0x3b418f89710c7e) (w 0x16ea1d1c1010276 0x90c11d8bfd1962 0x3b40f884650746 0x1cec29a8211000a))) (q (q (w 0xa9c4b388b10a8e 0x90e032844705ba 0x1e24060827112a5 0x2a343eb874d1092) (w 0x355c18f43a388ea 0xe8c121804b0482 0x151409d80ed00ca 0x84408082e10222)) (q (w 0x22c42a3873b0a6a 0x19616e82a712ce 0x1c3c4a38c1b1085 0x19430385d10e6a) (w 0x13bc39d821103e6 0xa5c45882330a8e 0xb744b3859f054e 0xd4a032c5350202)))))) (q (q (q (q (q (w 0xc8c261869d0182 0x7ce3088101063e 0x94c41480790e99 0x7d43eb866d0d02) (w 0xe4135828f03e6 0x47c2a388ab0c0a 0x444080813b00ca 0x1417082dd12ce)) (q (w 0x237461440398a6a 0x290c266806590a6 0x130c3808617116a 0x21144d680408223) (w 0x16bc1f4874e83e7 0x28c41489d3183e 0x14940f881eb0e02 0x211467980410986))) (q (q (w 0x9cc67c882883e3 0x1f5c41d872f1182 0xc7c0278cfb03e2 0x13e002863f03e6) (w 0x20a40608b251089 0x13c08f41f19076 0x14942e881111092 0x211467986070082)) (q (w 0x26e40f884471086 0x3b4080863f02be 0x14dc032404f8276 0x149442288431092) (w 0x20a43208cf30c22 0x7c402084c30e02 0xe402780ed0202 0xab415382dd0a6a)))) (q (q (q (w 0xa9c156804f1256 0x14d409d803905ba 0x13fc23a8608809f 0x13c1b2850306d6) (w 0x13e076810105ba 0x19626389291161 0x9840f5811f00a9 0x4ec54682e1042a)) (q (w 0x1f5c16e89670a6a 0x25041eb807500f2 0xeac70583ed0e02 0x210c42288290e9a) (w 0x13c54680650a4a 0x40401c82dd054e 0xd3a027c5350276 0x9cc02ac4c30d3a))) (q (q (w 0x86c191804100cb 0x13c50588450c26 0x14d4080803905c2 0x25f46a088528073) (w 0x140308d5c809f 0x57e19b873e8223 0x7c617885471161 0x14331807f1ab9)) (q (w 0x2f4c16d88f31a92 0x84409b831f0482 0x4ec31f82a7033a 0x24f41734137898e) (w 0xa9c39d82f103e2 0xbcc67a41f18072 0x4dc0f841f392ce 0x4de26484c703e6))))) (q (q (q (q (w 0x21120f8c2171b05 0xfb41ec41f39bf2 0x25b450e84748437 0x37ec6098a57085a) (w 0x145455342339a36 0x90e01c82e68483 0x32fa129c2c1055d 0xb8a16dc36d12da)) (q (w 0x71417882438486 0xb762808d62838b 0x122a170c45312f1 0x183c66042e38c22) (w 0x10b630884da8747 0x35da232c2eb1471 0x131c200448b8992 0x136e25984e28803))) (q (q (w 0x1b22289c4c71465 0xd8407945158992 0x14d600589e881e7 0x4b229bc8eb0db1) (w 0x674088412d9a36 0x14f65098a5e8223 0x267a2a4ca1313d5 0x249c04b45678172)) (q (w 0x15b60038a14812f 0x285a28bc4c90a2d 0x183c57645ad86c6 0x16c626289f48b5f) (w 0x28622dac4f70dd1 0x2c1f045c9898a 0x176605c89ce87c3 0x335a2f2c1770bc5)))) (q (q (q (w 0x131c26d45ed898e 0x27e2f7809e89b7 0x14aa079c36501e5 0x183c69440fb81f6) (w 0x17de2638e068a57 0x24d21f0c61307c1 0x131451244dd89ba 0x127424c86b28c0b)) (q (w 0x11a631f84688933 0x1d5a120c3990481 0x9c43a7439980f2 0x18262648c6c893b) (w 0x16da315cde1100d 0x161c4c185bb15b2 0xac22043c7878e 0x2f02015c37f0a46))) (q (q (w 0x2eea0f5cbb303d6 0xf1c2d74441841e 0x193e3ea8b04878f 0x195e1eb8c271a81) (w 0x20e232cc287193d 0xcdc40a465b892a 0x143a337c9510f06 0x116426f450f8512)) (q (w 0x221c583467b8a92 0x5cc3a7469f8856 0x204235ecd010f16 0x161c51146c787d2) (w 0x1b66019811a8d93 0x135426c83e30941 0x1ba606e86a88943 0x12cc66b8a3313d9))))))) (q (q (q (q (w 0x16c44f88e048ddb 0x18a429e471b9582 0x1a7c5aa453d8b6e 0x116c30246298a76) (w 0x1c865b58cc68e3b 0x243a397c3ab07ad 0x15aa39bc4b30f1e 0xca43c3456b878a)) (q (w 0x70e13881c28e87 0x15523dbc1ff1601 0x131c49447d18de6 0x142e335850a8fab) (w 0x322a335cd250a45 0x215244bc63f058e 0x5dc3bb875907fe 0xffe433816f02e6))) (q (q (w 0x1d62466c8f318a9 0x131c043885502fe 0x3442468c16502c2 0x237651688a7092e) (w 0x1552490cdab17c5 0x295a1dbc3b7077e 0x1db21dfc3930796 0x1e2a3b6c75d02ee)) (q (w 0x24d63b6817d02de 0x24f640784eb1019 0x8a4a0cc930ff1 0x7fc45d49519776) (w 0x25865ca84e292a7 0x374c61a80e51715 0x5924b2cd3b1bde 0x16ba4b3c1010992)))) (q (q (q (w 0x16be30785851612 0x355402383750d55 0xedc1c38411081a 0x29342758cc707b6) (w 0x1bcc36083ab0e5e 0xede39c86cb0c7a 0x30241c981df1b65 0x1aae29588e083bf)) (q (w 0x229a4bccd1f04cd 0x46a0bdc3eb02f6 0x13a45e744238846 0x2ad24c1c85310a2) (w 0x10dc276499193a2 0xd266598348933f 0x108a4d1c00718e1 0xa1413144238852))) (q (q (w 0x13924d4c1c90416 0x172626280b90b92 0x1ea4d6c4c513f5 0x1ee53188a50b4a) (w 0x238a4dcc4471475 0x131427049bd89da 0x227e098889e9387 0x273e098812f0e2d)) (q (w 0x1d524f4c0790e5d 0x35a460449eb84fe 0x1f9c30549ed9a7a 0x33b40b445478a8e) (w 0x3f3c0871bee 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1753270),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(9,59380809195562),(15,75566497648920365718945964),(16,114910240563337),(17,123160269013145),(19,68915745429563624255717533),(21,8523413694331284504711),(24,1139543212648267957),(28,1121499123834839191),(29,118207634554904),(32,1425454),(39,131956428898385),(42,491568),(44,1558304300445851674),(50,7583793199),(57,21476286524),(61,4612194978517769216032),(64,1085463728873414795),(66,1040428282691068039),(73,74962256289212361784475745),(75,9335178530960275210428),(77,9261238417431947583635),(79,8486502173637977514081),(80,66498631664601462463430801),(92,16711983320),(93,9335043388333347782801),(96,1753121),(97,999917878962192582),(98,8892393607397393727520),(101,1753274),(104,75264192600716640590872729),(107,856684733725530249477381898246),(108,4462655056206179551408873255616652),(109,487304290122605574901487157182466651111458),(115,117658213949533),(116,7969961800084342595720),(120,74961887318280648151580769),(121,999917328266371207),(125,8486502191233452327059),(132,123314603015258981840576578),(136,6494033120253912924299),(143,9335079424828693086347),(144,3959767069),(149,14942159969718018203654),(150,132505983983792),(154,62126433763345),(155,76171514118675878886400139),(160,130872714015405558066536474),(162,11142189231282564972561),(165,8744747595568908574868),(175,702640715096104976),(189,436897547668365329),(192,80273610948643),(195,24830951459),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,92918531571846),(204,95117554827398),(205,99515601338502),(212,1126029113016328365),(221,123324084749819051956928562),(222,9335137971074227364009),(224,564566249851293671611146838159),(225,32438747373585),(226,1121499123834757255),(231,1040453572062797962),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(237,8892393620597372199057),(239,75264524664630714949877934),(241,109962371203209),(245,1040455770481967273),(246,900821639964467334),(247,968374536943911051),(248,1062978719843836079),(249,131955757424721),(257,13355924648406880313355),(258,10994520702001000833034),(259,777516413555760094553181634604),(260,10994736881380184383498),(269,12322933991431280402446),(270,85772108693537),(271,1053944579064430763),(272,1053937981860438154),(273,1053944578930204810),(274,1053944579064422538),(276,132506990485703),(281,75264524642103368145567896),(287,1121528813870252205),(288,131957033328807),(289,1121499123901980838),(296,1360149213027319846),(297,9335178522162370076818),(306,1058448728514699406),(314,563016480049291293),(315,8191174110180952555574),(320,2271877479334687806636249575604240),(337,62126433886240),(338,1085468127255675049),(340,837770698042949779),(343,100067639189650),(344,138555110105300),(345,53332219789341),(347,112443752373287389384835154),(350,307042983687456028022492430370),(352,1139548159443640499),(356,67103500510853794400239756),(357,9039909001651203514542),(358,14020088509751939129436),(364,1040455771220271273),(365,596756016009306079611418411184),(366,130304208887976),(367,75264524660127665212891353),(368,1013429227600052344),(369,139100771664029),(370,564568062428483459448483168406),(379,9298280511173198815356),(382,136351858475160),(383,175925014822929),(387,1116995522328051832),(398,122060220522631),(412,2515266397298923014271456770277404),(414,68727597793372),(420,76170001332538897415151752),(431,14794739153262386675778),(440,9187514500331140153544),(443,1468216364308684806),(444,1751956334972559366),(445,9187519002281500024982),(446,1053965468308422689),(456,117657408233504),(457,1121528814205984944),(458,9261292469422830854289),(459,614085967522769794793001386134),(460,8855085735304879267855),(462,123155771932705),(465,1139544862318485692),(466,123709018415257),(467,58830449360938),(468,1085494517749383337),(470,1139547611097399374),(474,1103501218134016168),(475,264950301936689644872428437518),(476,303),(479,1121528813870227632),(480,1630361895557636173),(481,26391433494542),(482,14832722058),(483,76473782548158868191199412),(488,9297861607130432667674),(489,7583686688),(490,1504246261309063238),(491,1504246261309063182),(492,1504246261309030414),(493,1504245711217672206),(496,1058448728984338571),(498,132503030833198),(503,75264155680200296123195561),(507,13577366650333239713809),(511,9335169516058465017885),(512,123709555286161),(522,8486502191785154601160),(524,9335169526511208628397),(525,32439284351002),(529,959382729375531144),(534,139100771729565),(535,1504261104783188038),(536,1085494515534741673),(539,15772401851),(540,14564253847),(544,71032878224385271357874344),(562,100617461899411),(564,1058468520059568296),(565,8892344075504785686704),(567,136904768463029),(568,1139536065151565969),(571,1117015867454570648),(573,819754099772031030),(574,66528037625944),(576,2048215),(577,62129386946608),(578,616566985867709923647262515232),(579,14899396635),(580,199027308986435),(581,14429913271),(582,190221015138330),(588,14942313110799596929053),(590,1008885487811043375),(592,8276094665860160089353458796740640),(593,123314123386407213708361757),(595,8117274542246364078220),(597,76473450461725696653500592),(598,1126023614518747293),(606,837755302798901281),(607,1585320400450592800),(608,12987052816778052313120),(609,413),(615,1044962122311319761),(616,9150409315509349736568),(617,1585320401323098192),(618,1585320401323098144),(619,1585320401323032608),(620,1585320401054597152),(621,139103322112157),(622,76473782489606574738956497),(628,1053968771675086944),(630,1917155),(631,1884387),(632,9150670557278186627245),(643,8302034749397180588172),(645,7261360160768999016160686343028808),(647,8892357563211104788655),(649,15101296841),(650,193529012690973),(651,968374536876736646),(654,1450016),(655,64681700669368924675121166),(660,127558851551271),(661,76473450479740094089068732),(662,9335178522158275690528),(664,122105197364106410166902818),(665,8486502191231237505158),(666,76473192009125538680750227),(667,999901931882291342),(668,13282196226605859799080),(670,9261351021170822717648),(675,1121528812863619241),(676,9150670557827942711496),(677,74961998034795331998515350),(678,9150666051479267508390),(680,15201202550773226545184),(681,940939006552453628516024803354),(684,1085492868750647441),(690,1004405533187612826),(691,1135044010866090200),(693,9224435015574283960458),(694,1035949972368244883),(701,950361788238839958),(702,1085494518957547718),(703,1085494518957662409),(704,4103505916690493054526937070523963172245274690),(705,13429788193594314162220),(708,9187564045425672847533),(713,777497072587320667857341505563),(715,1135039063399415980),(716,626471413208890032881357258924),(717,1135037413930541228),(718,1135039063399211180),(720,6494033123002691993736),(724,12766281934764289785882),(725,33067857343278268256500813882572209388418291269666),(726,1035949974918717653),(727,1139543212648317149),(728,1026944424528707788),(730,277330306866150144393750085666),(740,9187491977385200500881),(748,76171514195260714602135752),(750,112443752373287389384572978),(753,3959685149),(754,6510043165),(755,136355885252788),(756,9224489064268377325748),(757,138554908508340),(758,139103322177693),(763,1026944424595398801),(770,8486515705333084250312),(772,532377692250503800826799186058),(774,12323479001203898703886),(786,132506990485680),(788,76171514199764864455123144),(789,1008908581313396769),(790,7785300018),(791,4868328016752475135566624815448204),(792,37783101309046965963980814),(793,626473226929692370600772370637),(798,424),(801,14351864145614343323654),(802,1053969871657418961),(803,14942159955973048975366),(804,14315123789751604543522),(805,15089887040847405711394),(806,335),(807,9150666008039900545056),(808,999917878961627271),(809,594245071879327059109264850984),(810,3547451),(811,100953570727747032017616910),(812,96218610016391),(813,138544975421518),(814,3186967),(815,1085485170021507217),(817,123155504037921),(818,9187564044322335940742),(819,623997044324487282614945054891),(820,14794739135668052885538),(821,1130530513351958694),(822,432),(823,138550948626493),(824,10884029392041627942946),(826,247605539200129040543652315146),(829,5030634340139659691400424112971984),(830,28723085344),(831,463901001343385614),(832,3547439),(833,7545972555182002948027001007145042),(834,1139547609419407541),(835,3383607),(836,1053965467771551777),(837,14429937811),(838,72544146395566073649102998),(839,3547447),(840,3383611),(841,3416379),(842,792729753094307879),(843,122060220252295),(844,138548934721597),(845,80273610948675),(847,8892375604000712237256),(849,8892357587953001930905),(851,3547457),(852,3691397142),(853,76473450479742294387392700),(854,3187043),(855,14647165200672710262850),(856,3187015),(857,14942313105852063088706),(858,15052993570294320398402),(859,14021083914122044071965),(860,123160135016604),(861,118761685926041),(862,123155772473377),(863,189339366680804412994347176927521002374045564848955466),(864,3481935),(865,3514703),(867,8855274878243026100282),(868,9187564045424129581225),(869,3514715),(871,80273610948709),(873,3121505),(874,4464634536726975152160),(876,7969682573058819367047),(877,32989308665882),(879,1035908187906162790),(880,76473450479738993235148974),(881,5132068672590003842837173687787665),(882,9150521906047507890285),(883,3481959),(884,10133889074),(885,1080944184179867760),(886,76473598022165837978894493),(887,9187505493132354756753),(888,3416427),(889,3481963),(890,9187505493132355272849),(893,517249969260297448407461202620828797698114),(895,702641815480746012),(897,1040432681274704047),(898,626468388938715869480406302854),(899,1139548160517701813),(900,9187523502580377649304),(901,3383667),(902,3416435),(903,3449203),(904,9335079445721964486801),(907,1116972981198831736),(909,8412728729587934273681),(910,9187514500331542864072),(911,3449191),(912,58830046748698),(913,1053922586415644778),(914,122060220375187),(916,68727597662268),(917,68727262249052),(919,1504261104783187982),(920,1711436585998450748),(921,563013732679901244),(922,420),(923,1139534415615557660),(924,428),(925,1026919683100868776),(928,175925820129309),(929,85767141957691),(943,684627416971264024),(950,1008892088638775320),(958,132505983885488),(959,1085497266528428177),(973,76473708734157127096631496),(974,76473708761182573218447534),(976,819735405792378934),(978,837749804301860922),(979,1139543212648112304),(981,80273610948686),(983,1004406083547447435),(985,1008886590141939808),(987,481918149437284378),(988,125903880405126),(990,1085497268139065425),(992,75566497644411818020651146),(994,116010826260627),(996,563016480049070109),(998,1135006073687965820),(1000,1914089222441812042),(1002,16980385979),(1004,15089945614031377539106),(1005,13208413748962376736809),(1006,842258351462817825),(1007,72846193360510996113457309),(1008,9335137998015148269772),(1009,23689822240),(1010,1116993322700849286),(1011,8191322738864730284166),(1069,1035926881885814886),(1088,100957333674368742474727496),(1089,999917328870326361),(1090,12322934001327489499206),(1091,125359158403281),(1092,8412728729588269785233),(1093,111834936018360733971103794),(1094,4026925088),(1095,563013732343971872),(1096,29058531360),(1097,3449209),(1098,3691298838),(1099,1139533316036698293),(1100,12683968544),(1101,1026940026482163865),(1102,11806925115755695177760),(1103,999885439006548107),(1104,1117015867454570701),(1105,8121122904),(1106,53332488618016),(1107,53332220182560),(1108,58830784872486),(1109,1121528812863414441),(1110,9187577558973267247304),(1111,74962256293719262832951494),(1112,1135044010865787060),(1113,96218408665131),(1114,563012083009781840),(1115,175924612169745),(1116,1058448728514674830),(1117,11142297321521979711530),(1118,309519165923712734181814820878),(1119,175929444130848),(1120,1080949679992873053),(1121,1085497268072161446),(1122,1080949679992578107),(1123,11142315338119512449038),(1124,27649245216),(1125,118209782169742),(1126,100616992145561),(1127,175930249535536),(1128,9150373275167190089761),(1129,13429788193594314154028),(1130,136355885293748),(1131,127008090284167),(1132,122060220260487),(1133,1121528813870096557),(1134,702640713217277984),(1135,15100723342),(1136,1139543212648366288),(1137,1044962122311065775),(1138,1121523864993988761),(1139,132506252443793),(1140,122060220350617),(1141,14429659278),(1142,1139539913106366621),(1143,999917327058444433),(1144,117657543196806),(1145,14966702233),(1146,9297816617319285096494),(1147,6715272446999947296814),(1148,3514721),(1149,3579064711050481106961),(1150,9187527987483609186358),(1151,1085491220154351817),(1152,3449143),(1153,616566985867709923647262523424),(1154,563009332015751197),(1155,1396146124410445865),(1156,1134987379708313724),(1157,837755852756664378),(1158,2028448957264014187371642338213922),(1159,1139536065151606984),(1160,1040432131049119914),(1161,13356005721448725102671),(1162,3481903),(1163,2213825487468333629454),(1164,7822338331537795268742),(1165,139105000005852),(1166,463901001410535438),(1167,1040432131183337622),(1168,68915671624572380950765718),(1169,117659825176744),(1170,14315123807345938333762),(1171,139105000005820),(1172,16980361403),(1173,122057535996043),(1174,122056126701715),(1175,122058341294227),(1176,16779059415),(1177,3579082729847909646368),(1178,123155772538913),(1179,999895334879674507),(1180,999901933358727307),(1181,1139540460647653546),(1182,1053968769124950074),(1183,1414163272303042586),(1184,1053968768856514614),(1185,2892111),(1186,68010231755555856700014646),(1187,1121524414682103910),(1188,1139543210634641553),(1189,1085494517078286505),(1190,75264524628598619127914653),(1191,1040432130981970062),(1192,569520126145240954462455267481),(1193,91277847448039477437923375),(1194,1035930179346415677),(1195,13208332681419164295238),(1196,1135035759427665981),(1197,13208413754460270542886),(1198,16980467934),(1199,557140121031213908621675118728),(1200,8412728729587464863901),(1201,8191327264458348347539),(1202,1085489567732277393),(1203,14429905050),(1204,102816686727315),(1205,175929444237359),(1206,132505715417264),(1207,3481969),(1208,138553498763357),(1209,9335079445721964552407),(1210,5756041752418271371281),(1211,833263249520951440),(1212,614091105974070521880817033358),(1213,563013731270230048),(1214,131951059804241),(1215,9335178537559492665549),(1216,8121024600),(1217,896344759624742164817232265290),(1218,1135037413930401964),(1219,491552),(1220,265742616732344346),(1221,270248416926498842),(1222,13356465095208189386831),(1223,8302003209903990308897),(1224,131953073455136),(1225,1711436585662947388),(1226,11142315338119445266446),(1227,8633913992245169733770),(1228,170428262178838),(1229,8486322008206566809616),(1230,13208332681418425950255),(1231,15235530939),(1232,8892393616199057277072),(1233,837770147750133895),(1234,1139543212648317098),(1235,9187564043223428407462),(1236,8892172917275381571719),(1237,58829241442318),(1238,123709488234649),(1239,1666385743700254775),(1240,122058072793223),(1241,8191327264457341984921),(1242,252569994259103259350857695238),(1243,1139534415682732237),(1244,14563647609),(1245,8633913992245169840270),(1246,1053969871657164975),(1247,481918149437308975),(1248,626472621987072624182892404876),(1249,123709823844567),(1250,1396211548909133874),(1251,1504253408134668358),(1252,3154378769),(1253,118209245290641),(1254,999917878961135687),(1255,1116979029653635192),(1256,131953073455153),(1257,131951059410991),(1258,14020088508102268911676),(1259,8486502191235264069775),(1260,8486502191235264069766),(1261,1040455772025577647),(1262,122060220588186),(1263,14429667481),(1264,122057267462283),(1265,999917328870465671),(1266,68916963067816319242567830),(1267,1013431976446304467),(1268,12322906970383876218897),(1269,1053921485226065969),(1270,75264524642111064458494120),(1272,1026944424662982860),(1273,1121521666642092236),(1275,1585335794821431328),(1276,118210050629785),(1278,1040455773166362759),(1279,122058140213395),(1280,122058072965267),(1281,238048227287078),(1282,12987070839973862826016),(1283,122060220276871),(1284,11807042209897038299168),(1285,129204361674891),(1287,85771570913305),(1288,8486326530506415587462),(1293,6174687258),(1294,1085492869623087313),(1295,1135044010866049236),(1296,122056126636171),(1298,8486502194534202138824),(1299,64986515114354248252702858),(1300,8191322734466214019207),(1301,999917328065020050),(1302,53332488683552),(1303,123709958054023),(1304,12987016787981636993041),(1306,1139548160517677269),(1307,9335178533706839466141),(1309,8389599320),(1310,123707608735891),(1311,999917328870744214),(1312,1121523865061089449),(1314,1013431976714674321),(1315,416),(1317,100953275899619970961244239),(1318,58830046773327),(1319,127007620407462),(1320,175930249314333),(1321,1121523315305160857),(1322,13356005721448725102666),(1323,1121528813870252208),(1324,1026944424662892697),(1325,132502963167313),(1328,8892375597952793968813),(1329,68723436552224),(1331,62871522110316104501043340),(1332,1558314197057093658),(1333,810742502202245148),(1334,1121528812326428817),(1335,13577312604388730871887),(1336,1085494518957400233),(1337,76473450479738993033724076),(1338,68723436568618),(1339,563003285641101341),(1340,842269349196734606),(1341,94912114091322507063074863),(1342,68725987016736),(1343,123709958037712),(1344,7785431122),(1345,999917878962176135),(1346,53332488683545),(1347,9298244509318174605513),(1348,1135035756072149085),(1349,8486502191785355919560),(1350,123705394077835),(1352,999917324843294791),(1353,13208413754460270772294),(1354,6509953049),(1355,9335174030110903435433),(1356,1026919682631098536),(1357,139103590383803),(1359,1121530463808970968),(1360,100953607972574779276910666),(1361,84672462856327),(1362,13318999609771288756258),(1364,544997683829080096),(1365,5030592245946530158944270576828599),(1366,15034212448),(1367,12323478983611712454670),(1368,1121528814205984976),(1369,74962256293718157952106630),(1370,393248),(1371,6789217056979600720008),(1372,122058072866963),(1374,15089999657227509891106),(1375,563012083009732650),(1376,1013431975707648145),(1377,123616539322239865447612450),(1378,9335174030110903509197),(1379,9335174022963675250896),(1380,563012083009585200),(1381,837770698043023529),(1382,1026919682966642856),(1383,70126220951324129169359015),(1384,15101264080),(1386,15101296856),(1387,5387097863744825597977),(1389,26391433527334),(1390,1121523315305275561),(1392,14020088496555785945139),(1393,123709958062161),(1394,626473226929705890196754301137),(1395,792729753094414482),(1396,203426093613138),(1397,1139536065151049873),(1399,9187564043226314383574),(1401,14898389015),(1402,14899331095),(1403,623997044324487282064853745838),(1404,9335137994166656286936),(1405,9187564043226314358984),(1406,999917878961684563),(1407,1657452763560927249),(1409,96768768688143),(1413,7383693401798483610300883088785451),(1414,23689920544),(1415,1630361895893065770),(1416,102814740168732),(1418,32989308706842),(1420,9298276029012973977660),(1422,103916064104594),(1424,9224214310052061986962),(1425,1139536064882999453),(1426,508960090113040416),(1427,9187582063123053093072),(1428,1139543212648243401),(1429,9335178533709792370861),(1430,9335137991417541386413),(1431,1058449279075721355),(1432,995412625906122888),(1433,12322861933837510909966),(1434,8892357587953002447060),(1435,1085492869623152855),(1436,122060220801225),(1437,1040453574210543817),(1439,203426094538802),(1440,106394770402076797124223008),(1441,117658281533574),(1442,837770147146154130),(1443,127006076756103),(1444,1080966725309087856),(1445,1134986277444886544),(1446,1121521666105204940),(1448,1121521666105114777),(1450,76171514199764864455123160),(1451,1135044011470029001),(1452,837770698043064486),(1453,175930249535520),(1454,4612122911575667769376),(1455,1139547610493149365),(1456,1008927826593251472),(1457,1139539913106481325),(1458,1139547609687875765),(1459,1135039057962598461),(1460,138555176919241),(1462,999914578480644185),(1463,842273746773524627),(1464,1121515068766740661),(1465,1004405533523222685),(1466,138554908508349),(1467,122058072858766),(1468,96768432914478),(1469,9335174032310597427345),(1470,6973711533054597242934),(1471,842270998464250006),(1472,792726998207307791),(1474,819741454247182390),(1475,9150404798711757217846),(1476,1058448728716075162),(1480,1116992771535577142),(1481,175930249486368),(1482,1026944424931295389),(1483,67133518578305132504567109716080394274),(1484,436897546326376477),(1485,175925820301344),(1486,14905419600110645796898),(1487,1126002723327918234),(1488,990895282651816076),(1489,6715258910908740976686),(1490,1085463728873414798),(1492,1058449279075868826),(1493,1085463729074946190),(1494,8486322025257252274310),(1496,1085463728604979342),(1498,8892389111500186714283),(1499,123707608768654),(1500,842273196279382070),(1502,9187505493132355174557),(1503,8597218666330316988586),(1504,1040428282691272873),(1505,1085497266528559277),(1506,1080963972637270070),(1508,134702389682322),(1509,1126021965251305626),(1512,1826894),(1514,75564763632450092297044119),(1515,98416425255046),(1516,9224214310052397531275),(1517,1040432681274695830),(1518,788210208669253766),(1519,8523413684433464967302),(1520,170428262178854),(1522,9298280541963484332243),(1523,1121523862846480534),(1524,69520097640890996886749318),(1525,76473782561663618685304988),(1526,9335178533709792256157),(1527,123314123386405014953541657),(1529,9335174030110903435477),(1530,1116976276981882958),(1531,9150422813660022513722),(1532,69520097640890996886749327),(1533,1040455773099180175),(1535,12282159242),(1536,76473745654666872280039645),(1537,999899732926120074),(1538,118209782104209),(1539,8486511180284925698087),(1540,1121528813870399654),(1541,206716307021912),(1542,1139533315029967005),(1543,13355929156956256165935),(1544,8634121188615428358312),(1545,1121528813870317752),(1547,584376614251204040031361687691),(1548,122056327938187),(1550,1121528814205796553),(1552,1008892086827352125),(1553,122058341326998),(1556,1657386792527921199),(1557,381),(1558,163425616307353245215308726278),(1559,8412526042313250930856),(1560,837768498281513018),(1561,122057535963271),(1562,122057535987847),(1563,8707800051580771631158),(1564,102816149790859),(1565,56826413423925238221193362),(1566,842269349062525062),(1569,96768768565387),(1570,9335169523759611076788),(1571,9298244509318241452204),(1572,103915594293383),(1573,999901931882307726),(1574,810742502202146832),(1575,99517547561103),(1576,1085463729074913426),(1578,122058072866969),(1579,1040455773099180166),(1581,321),(1583,481917599077490714),(1584,9335169526511208620205),(1585,9224214306203972616334),(1586,9150593952648576835612),(1587,138548934877277),(1588,34155733468823776454246414),(1589,1008891537675518010),(1593,1130531065322496166),(1594,1008908581582118970),(1595,1139543212648366256),(1596,9335178537559492362413),(1597,8670811987841110982802),(1598,9335043392731394293913),(1599,96217066496016),(1600,968374534997622918),(1601,8191196638075767931022),(1602,1058470169796796554),(1603,1914088670873903174),(1604,968374534997680271),(1606,9298172445126060310684),(1607,43435675926542),(1608,56826413423925238221193367),(1610,127008962789590),(1611,15504023766),(1612,138553297805468),(1613,1135030816055304348),(1614,1040455770549117063),(1616,1026944424327389329),(1617,96768768532615),(1618,11807051246232075100192),(1619,6493961058811382947976),(1620,9298275989428407902297),(1621,371),(1623,127008761127081),(1624,123159598211216),(1626,12987016787981905813536),(1627,8633913992795529773222),(1628,1053944579802652841),(1629,1139543212648169648),(1631,72846193360510996046348500),(1634,9335174027362191507637),(1635,1558304301116940314),(1637,76473745654671270729228504),(1638,131957033476281),(1639,13355929156955920621615),(1640,1121523315976298665),(1641,8412526041763293757582),(1642,9335151509361906786461),(1643,1139534415682797725),(1644,828762946549137542),(1648,1117015867252736089),(1649,1135035757279961163),(1650,96768433111086),(1651,8597218688323234226386),(1652,96768768655499),(1653,1085491220154228889),(1663,1396200556410101798),(1664,85771571437601),(1665,84122774093878),(1666,122056059527303),(1667,1130521717258764434),(1668,75264635318068610969821394),(1669,1135007169776623670),(1670,1612347497450889254),(1671,1134986279256858705),(1672,702640713217220636),(1673,8744810635517526139046),(1675,14027415690),(1676,9150593986187239162008),(1677,16175112368),(1678,124806315221163),(1679,614091105974070521880817033383),(1680,122058072891539),(1681,76473745654651475627057297),(1682,16846184619),(1683,100616790794378),(1685,122057536020619),(1686,123706803404945),(1687,102266863665287),(1689,75566571647587284057178284),(1691,102259816136733),(1692,828762948495360138),(1693,122057535963281),(1694,1026919682631073959),(1696,1008885488952279121),(1697,8117414168678488023180),(1699,1711436585998180381),(1700,1548320),(1701,1116991675178483832),(1703,122060220588174),(1704,9150688564528863936662),(1706,1630361895557521450),(1707,16845586574),(1709,1035946125889290374),(1711,1058442681200779430),(1712,122056328003723),(1714,1139543210835968173),(1715,8412728729038313152669),(1716,124806650757288),(1720,138554908500148),(1722,1116978477884440669),(1725,68915671629080378624761991),(1726,18777373921608059924081185396179214370),(1728,1139544861982556347),(1730,1126002723126591549),(1732,67708036959933376402341984),(1733,846779545692618803),(1734,136903225057464),(1737,74961702850856957110714520),(1739,837755300987248698),(1742,1040449723772100783),(1743,8634116675670220660911),(1745,15100723215),(1746,1121520017173307600),(1747,810742502202212376),(1748,1053941280395296874),(1750,842273747645841542),(1751,98967590600782),(1752,1035927975088218151),(1753,75264524642109965081100456),(1754,123152483745867),(1755,777520042916281023267550453810),(1756,8633913996085943459883),(1757,8264843986837359870045),(1758,1008905284121591904),(1759,74962256293718160435437736),(1760,70729023428980979902242951),(1762,1396172513293557807),(1764,136904298659993),(1765,1080965627274182828),(1768,1058442681200550027),(1769,132502896590993),(1770,15100756110),(1772,788210208736026657),(1773,122408351372412926619615298),(1781,10847144907794660253719),(1782,122056328028307),(1783,122057535996049),(1786,1914089222441812010),(1787,122056327962763),(1789,1121530463808970936),(1795,8412728729588001382545),(1797,1657386792259280913),(1805,963849491604709455),(1811,503638508511075218679651362702857299361826),(1815,9187564041576979874012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2520326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb45a2831505d1 0x34943358c57000e 0xb46418b468cd7 0x72c4ed8c570052) (w 0x276e2638d20805b 0x1a5a392c4c90e49 0x1c8441546978992 0x6ac16949ef90a2)) (q (w 0x27ee094879693eb 0x1bb428380690b31 0x131c2718ac11942 0xf8c35a40698966) (w 0x2fbc51688a70922 0xf8e39c88f9097e 0x23ea2ccc26f1569 0x138a376c17d08a2))) (q (q (w 0x964623446b88d6 0x14ae3d3852a91f7 0x133a3d3c48f0a59 0x247a506c23f0a76) (w 0x3b45ed4a138576 0x199e29d8666942b 0x243250bcabd130d 0x8bc1c684490572)) (q (w 0x224c1a889810bea 0xae6261869d0e6a 0x1f7a1c6c52b1975 0x16cc5df452b825a) (w 0xa7420785ce921b 0x1bdc37c86430d5e 0x7742d18583057a 0xe2c02280190462)))) (q (q (q (w 0x1a04686825715b6 0x1c3431e86e70cda 0x13ac1d383bb148e 0x116c4dc8776808b) (w 0x95c3cd877884af 0x11643b7845b08a6 0x10e46d18c8e84af 0x17cc292851906de)) (q (w 0x174c1d584c30e32 0x24c430884ed0ef2 0x1dcc22d8777088e 0x321a14ec76904ae) (w 0xfb4457863d06de 0x2cdc3ba440f8b3e 0x291439e84ed081e 0x1dcc22d89f1098a))) (q (q (w 0x1dbc48782570ed2 0x1dbc59b443988b2 0x2e5413a875c8a33 0x11643b78519091e) (w 0xa743b2845b0eee 0x263213ac4390ef2 0x1cf431e840f0de6 0x15c4482875d0e36)) (q (w 0x10e43bc82750eea 0x1dbc14e87650756 0x1dcc22d8459098a 0x1dd213ac76904ae) (w 0x9d43b8844708fa 0x1f4214ec45b0eee 0x18f42b784eb0756 0x11643b987710a92))))) (q (q (q (q (w 0xa7450e82750ed2 0x116c12b876f08a6 0xa762e9877684af 0x188419b87df0eb9) (w 0x95c262876f091e 0x130c39384e10ef2 0x1de414e8257098a 0x103e12b89c2853b)) (q (w 0x95c2078b570c09 0x1094061440f853a 0x10e626284df087a 0x10ba28cc4c509c9) (w 0x2d5427045498c9a 0x103c262876f053a 0x13143b78af904ae 0x2b8c564429d84ae))) (q (q (w 0x1cf401d8d2c881f 0x103c135827f1872 0x24a421b87790ee6 0xa743ba8257098a) (w 0xec2628164881f 0xa741e987748b07 0x4cc4c7840f0ec2 0x17ce48e87708b47)) (q (w 0xec26285a302c9 0x17ce2f987628b47 0x120c2928c731641 0xfb42f983c30356) (w 0x1d402981010ed2 0x9cc262816702ca 0xa743ba840f0ec2 0x4ec546873d0016)))) (q (q (q (w 0xca458a43c38b46 0x48c098875d081f 0xf0c3b287631baa 0x86a1e1c4c51a9e) (w 0x1b0429282550a52 0x1dc431e8483122a 0xfb44ee8763123a 0x1cf43b4876113a2)) (q (w 0x1d403f808900a2 0xa743ba84c50786 0x10fa14ec5830437 0x5a21e1c75f018e) (w 0x120e262821b0076 0xa7424186510785 0x95c262821b0076 0xa7627589128437))) (q (q (w 0xf242628b390811 0x2ca451a84788787 0x36da1e4c60f0b0a 0x102614f868f0caa) (w 0x11e6098812f0319 0x2492241ca030cd9 0x1daa294c4910926 0x1c943af45838992)) (q (w 0x160c2d1ca071bee 0x17ce331876d0ed6 0x4cc1a186111795 0x1bde13989528ca3) (w 0x2cda3b0c6c507b1 0x1da62638af912e6 0x2e605c86290c09 0x1dde26489d702d5)))))) (q (q (q (q (q (w 0x36923cdc4c9087d 0x189404b47d1898a 0x2a6c40540978b76 0x22be567851a8fbf) (w 0x131c56387110de9 0x1c464d588768deb 0x3f462482e502d5 0x1c4338b1d0116)) (q (w 0x23644f1826885cb 0x1c3c2e788470816 0x18fc43b84eb0e6a 0x21c4172831f1752) (w 0x1ddc42342e5852e 0xb9438b80c917ae 0xedc03b87588193 0x8b430c8081185a))) (q (q (w 0x35542aa841110f6 0x13ac2e785cb053a 0x21dc38786f30756 0x184c39a863d10fe) (w 0x1f1c43288250c22 0xfc41b82470606 0xb942688bd885cb 0x3260648871052e)) (q (w 0x155452686191501 0xb961d5863d0de6 0xdd435789570a91 0xe9c1028c2d0cee) (w 0xdd639a871f0756 0x123c42a83dd0cf5 0x10c6638a690e22 0x10344238375008e)))) (q (q (q (w 0x15dc2bc82e50822 0xa742aa887b0ade 0x18f41d386cb0de6 0x13ac43f83ab0e72) (w 0xc8443b863f0c22 0x209443880c91712 0x20dc123830310ca 0xf6c1c389b48193)) (q (w 0x209400080430e22 0x61d5854f10ca 0xf9c03a8ba50eb1 0x1abc1b9854907b6) (w 0x41028c2d0cee 0x2094489857710f6 0x1ce4361824710ca 0x35541d58555045a))) (q (q (w 0x352a116c63d0de6 0x18445cf831f0682 0xcfc6ba862085cb 0x2e7c18f8d4b0646) (w 0x352a1c3c2e510fe 0x18846ba833f0676 0xf7438843b78646 0x143c2dd8b8109a3)) (q (w 0x1ccc30f887b0ade 0x153c261872710ce 0x1abc1b983da8aef 0x814616867700ee) (w 0x15dc30d80130002 0x126c42a871b0eb2 0x21944128d75092a 0x1ce4361824710ce))))) (q (q (q (q (w 0x352c11383ab108e 0x1342000c50503d6 0x143c5d585bb00ea 0xb34395887b0ade) (w 0x1c9c4338d4b0002 0x60f5854f0986 0x117413a817906a9 0x21542dd843904d6)) (q (w 0xf6c59983dd06de 0x27d413440778e22 0x2043ac807700ea 0x153c2b7857110f6) (w 0x1de3fe887f0756 0x55c42a804b176d 0x1cac2478d75092a 0xaac15f871700ee))) (q (q (w 0xedc18c8001054e 0x17042e383870c7e 0x27f4172887f045a 0xc0c2a784ed03d6) (w 0x1a9c39c86c3106e 0x130c393866d0d1e 0x1414423840d0822 0x1a3c16940018192)) (q (w 0x6ac19082970cda 0x8ec13181cb0ffa 0x318c6a54077863e 0x85c3098b9f04ca) (w 0x32403b8d4a8103 0x1de3098217173e 0x22c5eb88d11119 0x184c18f83230642)))) (q (q (q (w 0x3245e0826b0102 0x204044821700ee 0x206045830680ef 0xfb4372407780ee) (w 0x21dc388801307ba 0x1d412d81f5106e 0x7ae043875900ee 0x21fc54389611ae9)) (q (w 0x215421884c705ca 0xf741f683eb10f6 0x3240008711149a 0x21dc433807503d6) (w 0x1d6403b88370102 0x1c9c5704001810e 0x1de26186db1436 0x206143828319a5))) (q (q (w 0x20d2064c2851abd 0x183c60841eb8732 0x35a427f851a840b 0x1204065422d8e76) (w 0x2314408425b8c7e 0x1df435f863a84cb 0xf7420385250bfa 0x18942dc884f09d2)) (q (w 0xa142c883930b76 0x9d630788511b6a 0x32a141c27f1569 0x25a417387c50c12) (w 0x22c04487b301ee 0xafe26484428557 0xb3655680f702d1 0x201c63582ad16fd))))))) (q (q (q (q (q (q (w 0x28da156c0f7000e 0x2274429885704ea 0x1a9c135827f0656 0x1d3c3368ab5130e) (w 0x198c00782ad0606 0xaac17982f105da 0x213416680871056 0xaae045869684eb)) (q (w 0x260a156cca910ad 0x125445242cd9b6a 0xb9e24f872085cb 0x4cc26489290695) (w 0x4ec15581990336 0xb9c48443078272 0x1eac58881230c22 0xaac0c88c850e46))) (q (q (w 0xc6a1b9c1390276 0x30f40c78373060e 0xc1e09d82ab0272 0x29a42478aa10f65) (w 0x42a18dc3ab198e 0x25427280dd088e 0x1ecc1b783551a0e 0x2ccc1ed817907ba)) (q (w 0x132403a8c7f07ae 0xaac4fc875f0f56 0xb4a04ac2ab17ba 0xe9c33a8c2d0362) (w 0x15e42ed85c10b8a 0x4943118a4d0c42 0x1bfc19b849f024e 0x1844484831b012a)))) (q (q (q (w 0xc1c18184c9048e 0x198434e86cf0d36 0x1b2c36184c30e4e 0xeac39a89010e72) (w 0x2c8204ac2ab0f56 0xb441838095031a 0x31ec39140958556 0xb4418382ab012a)) (q (w 0x2ccc42b40958d16 0x42e41c8ce30eb6 0x1a2c092cc810f41 0x24aa04ac2ab012a) (w 0x25604a83070992 0x127c19685530619 0x8645d641b18252 0x135a183c0050112))) (q (q (w 0x4c449b430d87ba 0xcb610d876c8637 0x48c135829f07a1 0x283c37f8def1886) (w 0x132425e832d02de 0x3fc07780f9012a 0x5e43f38010865b 0x3fc1968d2b0076)) (q (w 0x1d7a196c4c901f2 0x5e43d982950d46 0x1ee40cc819715ce 0x1c9423c8c7f1bb2) (w 0x22c04480870992 0x31c4ba8c7e86e7 0x283c10d845d087e 0x22404583730d7a))))) (q (q (q (q (w 0xcb40b28169010e 0x50436e432d8992 0x50649984d504d6 0x19aa1b9c29f0d51) (w 0x13ac6fa43878396 0x20c441983998c7a 0x7d42b78012876f 0x15bc0fa8561076e)) (q (w 0xede20a8a8a8027 0x214426f84471145 0x18fc2e9833d092a 0xeda19ec61110f2) (w 0x118c1be43b78c7e 0x21441db844714fa 0x15bc19e887706e2 0xd8400988790b36))) (q (q (w 0x18444c283cb06ce 0x4c42185610472 0x26643fc433d8ac2 0x32c29980dd03de) (w 0x2c02b866d0d1e 0x88c10f880f000a 0x158431f8013067a 0x289c1c340138472)) (q (w 0x33c0ab41ef8396 0x302412c8666819f 0x87e47d851a82af 0x15e02980571aad) (w 0x462b88830bf1 0x2dc0b5863f04be 0x18fc17e82cf017a 0xc5c1888c9d062a)))) (q (q (q (w 0x312c12f8c568003 0x1cd44498001012a 0x55c1b382b10c7e 0x634292831503de) (w 0x14fc16e85b3193a 0x4c2768221043e 0x88c30889850b2e 0x611c856100ae)) (q (w 0x4e3c988a90f21 0x15e40788a91019 0x6ea05bc5271a19 0x2f61aa8b9b0fb2) (w 0x35f20abc6110195 0x2e6c24881bb87e6 0x5f45428a95114e 0x213c0f7c66d0d4e))) (q (q (w 0x216440f877110de 0x118c223880d0f76 0x87e308815708b6 0x227211cc48f1459) (w 0x96633686a7126a 0x1fc2158c59519a9 0x32e417880410dee 0x183c4288611100e)) (q (w 0xb140a58cc4859f 0xac41678dbd0586 0x214c1b682591646 0x19b43408611109a) (w 0xb160be85f28297 0xf4c4088c0f10e9 0x18ec2b78d130082 0x28b41358323091e)))))) (q (q (q (q (q (w 0x52c1628ab5130e 0x111c31e86f3043e 0x115422d846308be 0x55c2ff8ccd0c1e) (w 0xb146de414b8c22 0xb3e50387b2843f 0xb1416eca071b11 0x24d4392863f0cc6)) (q (w 0xc4622d846305fb 0x207c3b881ef10dd 0x28b218ac7bb10b2 0x7ba18bc80718ea) (w 0x1d743bd878d0f0a 0x99a0f7c4971182 0x2a5413589c518fe 0x1cf219ec7351202))) (q (q (w 0x1c9431f833d0b46 0x2e6c38985dc867b 0x21d441184eb06be 0xcf451883f510c2) (w 0x23e43078617053e 0x1a9c39a870f0e72 0x124445383bd0cda 0x1fb219ec447145a)) (q (w 0x7bc19e87fb164a 0xc562238a2d062a 0x13a43f8829f0179 0xc5442987b11096) (w 0x1a9c39a870f0c2e 0x200a05ec60f0cda 0xc564088807164a 0xc44308848b017a)))) (q (q (q (w 0x118c22d85ef0296 0x10205ec44702ae 0xf4c12c8d410fce 0x214c428882b0a92) (w 0x184417e860f0c7e 0x1f9c1498a668297 0x7bc03582b10c7e 0x229c51683dd12fa)) (q (w 0xdb417e83150296 0x150c2fd836f06fe 0x2f428d852309fe 0x117c231845b08aa) (w 0x13b4308844702ae 0xa7c62f40bd8c1e 0x55e68182768297 0x7be31f8df71a0a))) (q (q (w 0x1ffa12cc1711459 0x1fc213bc7fd1476 0x118c22d876304b2 0x9663c08447091e) (w 0x25cc3f884470471 0x25cc3f881770fea 0xcdc39442398fea 0x9643fe82390ffe)) (q (w 0x1ff211cc781091e 0x111c15942599372 0x23a2158c7810527 0x1d142648a071772) (w 0xac40b881750ec6 0x29143a242b18f02 0x26ac3fc42b382da 0xf743d087ed07c2))))) (q (q (q (q (w 0x3754271868b00ea 0x131451784c51772 0x8e611c82b10fe2 0xa4e3c081770525) (w 0x117410d82b3130d 0xa4c3f884c5095e 0x8e43f487810652 0x5dc4c342938ffe)) (q (w 0xca43fa89f10fe2 0x8e611c87e90f02 0x1e04223817714ed 0x962158c2390526) (w 0xa4c15887f108b6 0xd8468c42398472 0xa4e59287fa84b3 0xa158caeb0e89))) (q (q (w 0x117400142398472 0xdb41e682c88567 0xc46229800285fb 0xa19ec0ff0005) (w 0xcf426388df11b2 0xc4417e8239170a 0x131c3fa851309c6 0x9da159c2b30472)) (q (w 0xacc44384b3177a 0x8e426384470fea 0xc9c5618ab484ef 0x17542eb89870d6a) (w 0xbf6593863a8567 0x229c1ee8b25186d 0xc4622382770fe2 0x243c3c081710fe1)))) (q (q (q (w 0x100219ec7f51646 0x1e040b687450472 0xcf40be87f10966 0xac43f8416d8ec6) (w 0xac63fa817702e6 0x5fc3f8433d82da 0xdc619e87810966 0x3a444f80f30f41)) (q (w 0xdc26480ef08c2 0x3a66fb8d02806f 0x58c052805f1a05 0x2c8c01b800281e7) (w 0x1e041b887450fea 0x1e8201bc16d067a 0x1fc0418b85094e 0x2e1204cc1670132))) (q (q (w 0x26604c816d9a0a 0x46431b81e70769 0x50c0a48d030db2 0x294079805f170a) (w 0x17e04c81ef0156 0x17c03f808302ad 0x2ec63e847a80bf 0x2660198035170a)) (q (w 0x5840408ca71a05 0x11ea055c08718fa 0x2063fa80810b42 0x19640408897156d) (w 0x21c0558b8502b6 0xdc04c805f0046 0x1e02040c7f515d6 0x11c2040c0810562)))))))) (q (q (q (q (q (q (q (w 0x1e040b887f10472 0x2ae04087630fea 0x1fc4263827719ad 0x2043b1817d0177) (w 0x5fc05d40818156 0x2b52055c0810e8a 0x1e040ba87f10472 0xdc04087450156)) (q (w 0x2061358054806f 0x1094055c6bb0005 0x1fc426388890856 0x5cc3a287f502ee) (w 0x2ee3c0816f0ec6 0x131c05d82771919 0xdc3c081770fe2 0x3ce68181188177))) (q (q (w 0x46605d816d02cd 0x50e03f80830f41 0x55e08c8149819a 0x52408c807f01e5) (w 0x372a079c0bb0232 0x52605180a50ab2 0x53c0e082c30691 0x44c611812f02c6)) (q (w 0x2ec01b87f5022a 0x8ec050416181e6 0x28c0528149110e 0xd9c0b08d3b0286) (w 0x45408980bb0fea 0x28ec3fe40a181e6 0x1ffc3fa80a116a2 0x342a050c447006e)))) (q (q (q (w 0x2d443fe88a3006e 0x2ec3fa80a100d6 0x3a405d40a1888e 0x28c0ab811a8147) (w 0x24b2050c0bb0142 0xcc05d8143170a 0x2b52019c1190142 0x2860bf87f104ee)) (q (w 0x2cba051c0330e8a 0x233c1a787e90646 0x18c43fc84c30d3a 0x340c69587cf00f2) (w 0x9fc08d83dd0fda 0x1fec23683a5073e 0x5fc3f886a3172a 0x2ec01b87ff0fea))) (q (q (w 0x28e05180330e8a 0x340c0b281470141 0x2ec05180330e8a 0x1ca46e487fc8143) (w 0x53461d87e90656 0x5fc3f88ad5091e 0x33406980370ffe 0x43408780330e8a)) (q (w 0x59c02980a302ca 0xce05080bb0262 0xcc01bc4c90005 0x17dc0bc87448067) (w 0xcc3b180bb0fea 0x5f43f840a184ee 0xce01987630142 0xa050c32b130d))))) (q (q (q (q (w 0x1fd42708b951672 0x28e13b84c709ca 0x2ee4038c751149 0x2472066c5911839) (w 0x9ac142804100f2 0x3ce20181da81d3 0x1dfa086c6111655 0xdb466a86bd07fa)) (q (w 0x16440d281a30bce 0x44e1ff8796821f 0x18ea08cc2d10005 0xe841cd8c790a7a) (w 0x23542c88cd5068e 0xd0462241438346 0x10a435d41478346 0x1564077889b023a))) (q (q (w 0x1af45e183fd126a 0xbec1a38591034a 0xb443b4819d0346 0x1cdc31d4149834a) (w 0x4640d28768829b 0x2c8c11480c282af 0x25740a189c1096a 0xa3411e86bd0992)) (q (w 0x5862c881a50346 0x3e40cc8c170221 0x6940ce81a30d76 0x35440158cb10223) (w 0x68c31d88d5084e 0xac088843e82c7 0x12d409684250d7a 0x1064276810f02c6)))) (q (q (q (w 0x359431f860f0c4a 0x55c2c88c7902c2 0x912015c1190292 0xa3403f806113c2) (w 0x254449a40618b22 0xd1c46d819d098e 0x201a087c2370476 0x164a088c78302ee)) (q (w 0x13bc14f8b150dc2 0x10433686550222 0x236c19186bd1ba6 0xac1a08237068e) (w 0x5266008e2e825b 0x694168810f025a 0x34140cc410f8056 0x226c512412d925e))) (q (q (w 0x55e16886b90006 0x1b40ab8b7b0c75 0x1840968225048a 0xe341c9893512ca) (w 0x43c0d286bd051a 0x3ca030c5910056 0x3ce2c88d230a8a 0x317c0cc8c350081)) (q (w 0x2e840aa81230262 0x8f403789a0825b 0x16444768689025a 0x102c055406f81e6) (w 0x151430185d10c5a 0x1bc25b8b2316a2 0x5f42f98747053e 0x19440d282d102fe)))))) (q (q (q (q (q (w 0xac030810f01e6 0x213c59d80028157 0x2d441d689a101d2 0xa7c03784b71646) (w 0x2ac3a788070cc6 0xb4403080f30ca2 0xac2c8810f034a 0x8c17c8d8c80c3)) (q (w 0x28dc1b68285183a 0x6940ce81a3181a 0x164431f86350bbe 0x12e4146894880df) (w 0x18d42ef806f0d7a 0xb44030863f0c72 0x186087802b0b22 0xac03084c70291))) (q (q (w 0xbf465f402b834a 0x12cc31d85df143a 0xd1c2c881a5098e 0x21444a9884e80c3) (w 0x19b44538681100e 0x9ac1428041040a 0x17ec17e8a6107ba 0xac0ce82d1088e)) (q (w 0x1644086863b0bbe 0x18fc59c83b680df 0x36ca055c2d10006 0x3a60ce8393050a) (w 0x2ac60e83b70005 0x177c276806f01d2 0xb4431d8bed11da 0x1be03083470b22)))) (q (q (q (w 0x1bc0d280cd1645 0xc26480c28157 0x2294428854906de 0x12d424784ef0b5e) (w 0x1468b40c3875a 0x13b446181a903a2 0x3a459182850c4e 0xf740618393153e)) (q (w 0x6940ce82d10156 0x1bc03085910056 0x2ae5a6800280c3 0xb4403784b700c2) (w 0x183c0a14061834a 0x1be030834718f2 0x2c8a061c2290af9 0x183c27680c3034a))) (q (q (w 0x1644030834718f2 0x33606e83728187 0x200c06283dd0a91 0xdbc21f80cd101e) (w 0xac1688003087a 0x31e4307863f028e 0x179c21385d100de 0x30c31d80610346)) (q (w 0x10fa062c591068e 0x204c14f80030dd2 0x18ec2f38427018a 0x51c0d182d10186) (w 0xd1c63c863f0b22 0x1062037c06f00c2 0x184015806f0a3a 0x1be69b878680c3))))) (q (q (q (q (w 0x1e4c40781291311 0x18fc37481648187 0x98c0d58482818b 0xc3c02081f5050a) (w 0x30c06281230296 0xac03086110c1e 0x1a4c52340c5853e 0x1da400140c5818a)) (q (w 0x14742dd83dd0176 0x1841688591034a 0x18630880c50056 0x14744c38323012d) (w 0xae030802b0b22 0xe4a030c26f01b5 0x7b4598409784d6 0xb4a05dc433023a))) (q (q (w 0x227a062c2d51bd6 0x132416740db8dd2 0x132414f80db0e4a 0x23bc01940db82fa) (w 0x198c328862b01b6 0x12cc06085f30992 0x1dbc0b7878e81b7 0x11c44f880c081d3)) (q (w 0x24d4257821d01d2 0x8c2f940db81b6 0xcc53e40e9898e 0x3ce13b87f1088e) (w 0x2352055c7f50155 0x184421686370582 0x9dc3f8823916fa 0xe3c159410d891e)))) (q (q (q (w 0x1e7c3f989811146 0x1ff424988a70fd6 0x29f43ff810d0fd2 0x9dc3f88a2d0156) (w 0x17a055c033088e 0x96411c84b70132 0x1fb202fc0ab04ee 0x8c02f874507d6)) (q (w 0xcc2238259114e 0x17e05582770fe2 0x1e426c8943155d 0x1f3c01987ed07d6) (w 0xf7436487fa8133 0x1a9447c84d91462 0x11ec191827106a6 0x162c47687070c72))) (q (q (w 0x26425b80330c1e 0xc4204cc7ff0f9e 0xbf41a2847b051e 0xfa43fd8d230b1e) (w 0xd8413b87f10066 0xf740558239096e 0x111c04c87450fda 0x2ac3ff823900be)) (q (w 0x111c45382770fe2 0x3cc13b87f10066 0x2662648a0680bf 0x2e12079c28b077d) (w 0x96426489df186a 0xc7402f410d9142 0x34ac3928124821f 0x43e02f8239021e))))))) (q (q (q (q (q (q (w 0x2e8c6818b8502d5 0x11d44538d2b186a 0x8e40198447021e 0xd9c1b082770fe2) (w 0x43e02f82470156 0x123c1ee86330ffd 0x28b44538a7d0ff6 0x43c31f87ed164a)) (q (w 0x1fc4055805f021a 0x111c019823904ee 0x22c6ec87b280bf 0xa4c3f840ab8112) (w 0x30c2086c0330fda 0xcac394410f85ea 0xe343228a56825b 0x34745fd41438a76))) (q (q (w 0x36da0a3c26704c6 0x236c4f64149853e 0x2ad20a1cd1b0286 0x51c617415582fe) (w 0x85c27641578396 0x5860f38caf1782 0x58e26482eb0005 0xc48f8313129d)) (q (w 0x8c264815b02ba 0x8ec116415b898e 0xc7c01b81cb1222 0x8c0b0863f0642) (w 0x56e0ad8163098e 0x82c6b48c951531 0x8c0b0816302b6 0x96c3b584c70992)))) (q (q (q (w 0xa0c3a7415b8992 0x132450a800282bb 0x13b20b1c4c70046 0x58c2c1416d9172) (w 0x5fc3d9415b82b6 0x73413441638022 0xefc1b641718116 0x41c0ad417588e6)) (q (w 0x32c40a18a1e820f 0x304c29d8a5705da 0x325c0ab414395ba 0xaec69382e882af) (w 0x72c381891119d2 0x30bc0b0825a82b7 0x72c381814702b6 0x1f5a0a3c4c9192e))) (q (q (w 0x182c1638157117e 0x211470585250c06 0x20a43a68add0286 0x211c37687d68353) (w 0x1a9c4b781a9028e 0xfac26b86dd0dae 0x1dac3a68829092e 0x132401b87891076)) (q (w 0x51e26381070cc6 0x586381816102ad 0x2114362851f0cad 0x1bb442381431122) (w 0x5843eb807904e2 0x1d344148b7307d6 0x132441d876b0196 0x131c0a381070cc6))))) (q (q (q (q (w 0x51e12389908287 0x55e264815b02ad 0x50e26481430005 0x25b452b8cb102e9) (w 0x1c0c178815682b7 0xdc64b815b1322 0x13240a184770cc6 0x2ad20a1c4c7020e)) (q (w 0x9ac26381070cc6 0xb1c4f641438286 0xa241428c13153e 0x56e3f184d882af) (w 0x214a0b0ca970e11 0x1544453417587a6 0x2c9442284c30353 0x20ec0608829108e))) (q (q (w 0x197c2de41c199c2 0x251c1ee884916ca 0x229c53e848f108a 0x32c0608a2d164a) (w 0x304c17689ec839b 0x111c1ee81f3047e 0x11fc1d5868283b7 0x76c45282e51102)) (q (w 0x249438986ad0d62 0x113c2258add06be 0x1c3c25f81cd088e 0x1ce439a86c311f2) (w 0x20642f78c970a0a 0x20a4060883b107a 0x16342b58b62839b 0x1a1408f89230426)))) (q (q (q (w 0x7340e041db8196 0x131c0838143006e 0x41c264876b0992 0x1844083c641006f) (w 0xdc4cf8c568287 0x72c00141c18116 0x2bbc5ab41c18382 0x5b401641cd95f6)) (q (w 0xdc0e080030396 0x30ac4ea416d8082 0x86010895e8383 0x248a0f6c0950081) (w 0x7be0d081a7034a 0x287a102c4c71845 0xdac1b4886705c2 0x127c19b872909fe))) (q (q (w 0x7bc08082050f1e 0x6940d381a10f9a 0x53443542138faa 0xd94191832b0652) (w 0x346a0a6c5010a06 0x9fc02a40818102 0x1940208d2d0ea2 0x202112c101029a)) (q (w 0x3132040c80b029a 0x9ac13885bf080a 0x13fc0d281a1034e 0x20443142298a02) (w 0x84c0f7880b044a 0x9cc11488628103 0x2c5457989988427 0x19b434784c7029a)))))) (q (q (q (q (q (w 0x20640580810fea 0x24620a6c45d0d75 0x2edc6268a8d11b2 0x1dbc4c781790266) (w 0x2ad43458417029a 0x20404a80410426 0x6841b5836906ca 0x7bc26381a5034e)) (q (w 0xb940bf87508103 0x16dc68d83dd0516 0x204426850109fe 0x69c0d281a10f9a) (w 0x87c074853683df 0xa441728a95013a 0x16dc68d83dd04d6 0x69c0d0850109fe))) (q (q (w 0x1f34040884d034a 0x7bc0d381a50342 0x1f341958054813b 0x9ac0d381a50342) (w 0x27604e880b1a36 0x5f43fa88cd0edd 0x1edc446829f0246 0x104040884d137e)) (q (w 0x217c68d826b01d3 0x2740d284fd14e6 0x5fc44641ef8606 0x346c135828b0ea2) (w 0x7be040884d03de 0x3414223809b1231 0x36c2698c4d1bee 0x130c45286d102fe)))) (q (q (q (w 0x123c31f853d07ba 0x18ec49383a30f1e 0xd940f783230652 0x13fc1b583690a06) (w 0x6940d381a10a02 0x26e04e8081109a 0x2234452826b0f79 0x123c191850109fe)) (q (w 0x1e3c0bb86111236 0x26c40587df0686 0x26e040884d013a 0x24c04ec1031345) (w 0x40e0dd88a481b7 0x5fc10f89cb1899 0x21340d281a70342 0xc8c49341bb8102))) (q (q (w 0x246c2478cb483df 0x6940d081a71b5e 0x26c4318081109a 0x20fc0dd84c30da2) (w 0x9cc0f780e88427 0x217c020809b10c6 0x140427e82131a66 0x20ba0f7c80b034a)) (q (w 0x20442681bb196a 0x123c491809b10c6 0x69c0d084c30da2 0x6ec1a84213834a) (w 0x84c31d8323107e 0x140428184c30d3a 0x4ac2088a1a8377 0x19240ca83b10c86))))) (q (q (q (q (w 0x216c27581af074e 0x231c28d848f002e 0xc9c34081ab0c76 0x19b456d8323064a) (w 0x10413981ff01d2 0x7bc307885f0376 0x13fc279850309fa 0x68440e87b50a02)) (q (w 0x26c43181a5034e 0x125403d40179016 0x218c4058081109a 0x68400b87cd0136) (w 0x37ba074c1a7034a 0x704091885f08d2 0x1f34195849500ee 0x3a40bf8c4d002e))) (q (q (w 0x213404d88631016 0x69c0d281a10102 0x1dc4b5804080ef 0x26c43184c30d3a) (w 0x68400b87cd0656 0x5e40581a5034e 0x5dc3b789f90f1d 0x5c040884d02fa)) (q (w 0x20617988e480ef 0xf4a00bc095002d 0x218c00b804100ee 0x69c0d289230136) (w 0xf4c40840178342 0x26e459855a80ef 0x1a041ec8db104a9 0x3a639c866d0d86)))) (q (q (q (w 0xdb20d0c0170e35 0x5c44d41a5802e 0x6be00b89f0834f 0x27ca0ddc0171439) (w 0x5c52c41c1802e 0x3e00b800e83df 0x22006c0170019 0x5c5aa4009802e)) (q (w 0x87e00b8b4c8427 0x2cda112c0170fc1 0x5c59a4229802e 0x8de00b8ae4845b) (w 0xb7a11cc01716a1 0x5c39d423b802e 0x96600b8ca0848b 0x347a131c017185d))) (q (q (w 0x5c6bd4277802e 0xa2600b89e4850b 0x2a62149c0170dc5 0x5c26e42b1802e) (w 0xaee00b89728567 0x2e52160c0171acd 0x5c2ac42c3802e 0xb7e00b8470859f)) (q (w 0x2be2170c0170bed 0x5c08f42eb802e 0x9e00b8026823f 0xe5217cc0170d45) (w 0x5c2d842fd802e 0xc4600b84aa861f 0x34f2189c0171599 0x5c490431d802e))))))))) (q (q (q (q (q (q (q (q (w 0xc8600b869e863f 0x143a19ec0170ddd 0x5c1e34341802e 0xd1600b86288687) (w 0x27b21a3c0170d55 0x5c4bc4349802e 0x1a600b8068869f 0x1bd21a9c0171c5d)) (q (w 0x5c16d4365802e 0xda600b852a85b7 0x25321b5c0170719 0x5c703436d802e) (w 0x55e00b815686e3 0x8b200bc01703b5 0x76e1b383610586 0x68c17682850485))) (q (q (w 0x7d458183da845b 0xd5c39c83a70d86 0x2ad2142c35d06b2 0x1b0c1ed83d50122) (w 0x1d241ac83570e72 0x246142826b0516 0x23cc40d8a950ecd 0x1b0c1ed824b098e)) (q (w 0xd641ab8739074e 0xb5a1b0c04106ba 0xf6c03a824f15ea 0x19b41d386c30d1e) (w 0xd741ac83570e72 0x24604883610082 0xc8c1b5424f902e 0xd861aa835104d6)))) (q (q (q (w 0x32ac1ad835d135d 0x2004309810686e7 0x93e127882106e6 0xc8c40d84ad0f09) (w 0x2ad402a817f02e6 0x16f4135828b0e92 0x184c10b81f1121a 0x13bc16883731002)) (q (w 0xdcc4004173849e 0x205c32683d483e3 0x5cc1ee835906ae 0x85e373863c82e7) (w 0x5cc3e981b70a22 0x93c40f835d06ae 0x5cc048882082e7 0xd5c4ce4091902e))) (q (q (w 0x361402a417386ba 0x295414b88270c22 0x1c3c37981f50b9e 0xd6439a863d074e) (w 0x208c139835b06ba 0x41c40f424f8122 0x184c39a871f02e6 0x7c43e9824f1042)) (q (w 0xc7449d882682e7 0x29542b781f5050e 0x12241d382850136 0x18f4379835d1042) (w 0xf541f6874914f2 0x1d40b983731002 0x205c39c86c307b6 0xd641ab80911046))))) (q (q (q (q (w 0x200440c84c5086e 0x205c44283731036 0x244411835906ae 0x1a6a048c7390d86) (w 0x4c40978b451452 0x1fac08084c90266 0x1fac08081650122 0x26e40c84c90122)) (q (w 0xca441389291001 0x20642648987066e 0x206c04d878502ee 0xd641ab8c8e8137) (w 0x5a4080881882e7 0x26c0b98075098e 0x24640b80910fd6 0x26e11681c50561))) (q (q (w 0x24220b9c3df09ad 0x30120e2c0ff01f2 0x67422041f18e4a 0x8b63f189f6833b) (w 0x40a0aac1550ead 0xaf2081c091069a 0x93e118827304de 0x166413682b50c95)) (q (w 0x2a541f186a9130e 0x6ba142c09102fa 0x5bc3a04287948a 0x21f45ad8810852f) (w 0xf8c2cc864a856b 0x16bc01842bd8122 0xd361788aca8063 0x287a016c0370059)))) (q (q (q (w 0x15221abca571962 0x24426685290712 0x29040f2824286b3 0xc41a141e585e2) (w 0xd0e13289868063 0x21d41adc3b9118d 0xf7413580ac86bb 0xdce2758874815b)) (q (w 0x5dc5b68b0d09a9 0x5de13287951182 0x5dc429814d1089 0x24b40638b49025e) (w 0x2112072c0e5000e 0x1e52072c0e50992 0x5de261869d052e 0x21121becb9b0579))) (q (q (w 0x5dc3ba43878e4a 0x2042072c38701ca 0x39642280e50d16 0x6820bbcb67130d) (w 0x26dc18741a1898a 0x2c2c6aa4387898e 0x244323438d8756 0xe560488580871f)) (q (w 0xd7a1cdc0910d5d 0x244359435f8122 0xe8604886b4873f 0x376a1d2c0910c85) (w 0x24425143ad8122 0xed604886fa8763 0x422095c0910255 0x24424c41098122)))))) (q (q (q (q (q (w 0xef604884a08773 0xae21e3c09107c5 0x24402242b98122 0x2460488374808b) (w 0x37ba1bac4c718a9 0x132c16243cb898e 0xbae26382ea858b 0x32da1b6c36d06a5)) (q (w 0x183c01843d19b82 0xf5604a80028063 0x25ea1f1c26b1119 0x8f402e43ed8952) (w 0x131c6fb405d841a 0x11f4548895a841b 0x516138814487eb 0x34321fec1cb134d))) (q (q (w 0x22c47a4217842e 0x5fc0ad43ff8082 0xd5a0adc08f1a1e 0x1d6a1abc53b02ae) (w 0x22c46f440196b6 0xebc101440381fa 0x4c461a86ea8407 0x32c3ba89df0992)) (q (w 0x19241d280af01be 0x21844088265064a 0x11c18540df8f86 0xe9432442658612) (w 0x11602283988617 0x172a19bc337130d 0x1b4c26b43998a12 0x2a7a20ac61d081b)))) (q (q (q (w 0x304a20cc3bf043e 0x1062215c3bf043e 0x2f6a215c42b058e 0x2fdc36a442d9426) (w 0x16d42fa44339026 0xa3e14783a88873 0x1ffc2b784950829 0x151c54b839307ba)) (q (w 0x304c38485d103ce 0xea63fd88fd153e 0xb7639284c905b9 0x1eca20ac4c911b1) (w 0xc0c3458c6b1442 0xa1a181c0990992 0xa1e26482df0576 0x132422982c10591))) (q (q (w 0x2da405c83c28577 0x21441ad88068173 0xd6e2648a2a8593 0xf0e264841502d1) (w 0x1324271443d81fe 0x9a40f383128883 0x6d416941e784ce 0x241c2828b97071e)) (q (w 0x118c0898c0b13b2 0x1c6421e84c9088e 0x1c3c336868f0986 0x7f433780410e6a) (w 0x52c58a818503ee 0x48c077841b053e 0x10409e80c7015e 0xf640568254815f))))) (q (q (q (q (w 0x1ce433686c30d02 0x45c1b7831d00da 0x15b455581ab038e 0xcc2328a0113fe) (w 0x34ec0208111015e 0xe7403a80ef0992 0x11840d3845708c6 0x1af409e80c70d76)) (q (w 0x3bc2648169126a 0x3bc2648165126a 0x1fc0b4406d926a 0x24d435e80ef00da) (w 0x2b616e806d8992 0x2ac391814b0081 0x5a439281231216 0xcc21e84c902ca))) (q (q (w 0xb12057c06d03e2 0x1c04614411381de 0x36cc26185250dd6 0xbec2b785330c06) (w 0x6440c6819b0ad2 0x1aec01a8413084e 0x35408d811d0082 0x10f42648d3b08ae)) (q (w 0x44c1b383b303e2 0x1b408980af058a 0x1b42648df7015a 0x2a40f4803c815b) (w 0x4bc253403d814a 0x2424539854c814b 0x1aec195872308c6 0x105c2998b150296)))) (q (q (q (w 0x62c0c881f10066 0x2940cb81990f4a 0x10421e889f00d6 0x132424384c91a76) (w 0xcac4df872280d7 0x1e944848569053e 0xf3c3928191031a 0x10403583c5096e)) (q (w 0xcc21e82c51a76 0x2b4089889f03e2 0x692035c06d0992 0x1c9420b84c9147e) (w 0x1ac03680ad0226 0x58a035c06d05ba 0x13246b0843d0e4a 0x1b4035866301de))) (q (q (w 0x138459c82c280d7 0x692036c4c9035e 0x5e43a340a5884a 0x1d64096875a8153) (w 0x2a6054848f02f2 0x117409880670575 0x139c22e825715ae 0x19e21e84b10e4a)) (q (w 0x1324272845d0439 0x2b4033830e815b 0x277c01088ea80cf 0x5e410d803b08ba) (w 0x1324008819b032e 0x18ba010c725087a 0x2b64ef84c90452 0x17b405680b90151))))))) (q (q (q (q (q (q (w 0x277c025821b0576 0x132401081311832 0x31c0a6402180ce 0x23ac0b28051027a) (w 0x1324010821d01de 0x66c17d402180d6 0x104c08e8035180a 0x96435d84290846)) (q (w 0x3bc22e85c9087a 0xd6264845d09ca 0x1e62033cdd30081 0x19bc0b787970e52) (w 0xe1c220848f0582 0xd410d851908b6 0x5bc1708a6a8153 0x10f40cd8199032e))) (q (q (w 0x2b407c8168815b 0x3e44b140ad8992 0x15a46d440af8992 0x1bac139859d117a) (w 0x66c0cc81971212 0x2bc0c8818d0f4a 0x2b403a80870082 0xf7421e825905be)) (q (w 0x345c0d7821b080a 0x1ac01a80a907f6 0xcb401940a98042 0x30141fd81af05be) (w 0x1943ca40ad8016 0x19bc10d840502de 0xfec0d782df041a 0x8405480ad0082)))) (q (q (q (w 0x279c35d406580d6 0xfec12c81af00ca 0x196010806b0992 0x11640d780630079) (w 0x10f426489ad09ca 0x84054806500fe 0x13244ae402180d6 0x18e26489b2807b)) (q (w 0x19613582610081 0x53a035c28b0081 0x362a054c0d30676 0x37402a86a90646) (w 0x840b281010066 0x59c4e980530992 0x104264813b151a 0x369a02ac021012a))) (q (q (w 0x65c0cc817911d6 0x254008808d0336 0x4621e80210d16 0x8401a81a1131d) (w 0xd602a80118022 0x8740ed806d061d 0x4ec546816501de 0x8426480350022)) (q (w 0xc0c3ee81648023 0x132449a86bd01de 0xd60088021087a 0x17cc331817d05b9) (w 0x84008803513f2 0x25414280408023 0x37434581810d9e 0x7c43d089f90b46))))) (q (q (q (q (w 0x308c07f868b0f56 0x8618184c91bee 0xd606e81b71129 0x5a406e82850075) (w 0x1c940c086cf0992 0x269405089088077 0x9cc0ff86eb0e46 0x644008891d0cfe)) (q (w 0xea02ac6df031a 0x1eac3d2805500ea 0xec3d540558e4a 0x37dc39281f10f42) (w 0x242201dc0990992 0x1b6392801116b6 0x1b41d5895d0e45 0xdbc1ed87250992))) (q (q (w 0x130c361869d17be 0x15401d80750e72 0x6443d287a10082 0x1c942648df70f56) (w 0x1a5201dc1f10132 0x37434782d704d6 0x168c0b4866d152a 0x63401d89cb010e)) (q (w 0x1c9416e8df70f42 0x840f884c90132 0x130c34e837c8043 0x1561bf835a8077) (w 0x2602036c0110181 0x14c204ac8a714b6 0x203c2498be1073e 0x174c43c86370c22)))) (q (q (q (w 0x21743df85d10bae 0x1124226866d0d1e 0x124c1cf40ad891e 0x37457e40af832a) (w 0x2bc14c82d50b9a 0x1efc05685f503ba 0x1c34261871910ba 0x111c336868f148e)) (q (w 0x210c2648449089a 0x21d2056c22f0646 0x17d429285a70b7a 0xa22057c3dd04d6) (w 0x18dc2c7857f014a 0x14343088d8110da 0x2f842e180dd101e 0x1a3c27682d305ae))) (q (q (w 0x132439a871f0cda 0x21e42f885d11086 0xf7c41940a58ba6 0x21d405281d90572) (w 0x2bc2f885d70206 0x261c19180ad114a 0x21743df844906aa 0x29626187190d3a)) (q (w 0x11e0238049074d 0x32c17682cb0c0d 0x36b2024c4c90006 0x82c02040ad826e) (w 0x2dd43d78d38815f 0x2dc415389690c0e 0xc02482ed0d0a 0x1e22024c4c90196)))))) (q (q (q (q (q (w 0x7d41c682e30a2a 0xe6c2758b0f0df2 0x5c25f88411086 0x23e43788bd1006e) (w 0x18fc4248739148e 0x112c2278ce1088e 0x132441e80cb0006 0xcdc3c440178b06)) (q (w 0x32c05685651686 0xde30b84c90006 0x7cc15e89a90081 0x1a745c980371052) (w 0x89c00b84c305ca 0x20f43d680cb1246 0x111c67080490006 0x32c0f285830992))) (q (q (w 0x132467084470006 0x132406084c91076 0x1e9c4244017898e 0x211c41d8a7d145a) (w 0x30400b84c90c7e 0xd2201bc4c70992 0x39c51640498862 0x1324065883b16e6)) (q (w 0x13240018017098e 0x29b45968922815b 0x1d3424783dd108a 0x28b44538b251092) (w 0x2f4441d8a7d02f6 0xdc00b84c90196 0x30200bc0ad098e 0x5e2c180170992)))) (q (q (q (w 0x282201bc2d91b7d 0x5c18f820b0c7e 0x5c01180ed04b6 0x229a00bc4c30d3a) (w 0x5c001402387e6 0x131c26480c10992 0x260048c56802f 0x312056c1e717b5)) (q (w 0x10b405640b98ce2 0x67c14840ad8396 0xdac1d182930bd2 0x3062c2860f18f2) (w 0x2db2069c3350871 0xbaa06ac0f50af6 0x39e307897f044a 0x205207ac01712b9))) (q (q (w 0x2fd2081c8131476 0x232206ac01701aa 0x2734217411384fe 0xf7c25284d6822f) (w 0x4761c786788237 0x1c64226833101a5 0x1e8c2618103130e 0x34e40988150ba6)) (q (w 0x32a081c0a110fd 0x20d40e58aa901aa 0xdc02040d5906e 0xc9413e80b8806f) (w 0x178c3c0412d864e 0x15ea09bc0a3025f 0x16c4cb414d8876 0x34c55a405b929e))))) (q (q (q (q (w 0x13e453740d3900e 0x4b41a8414f89ee 0xe8422483bc825b 0x336208dc11b0982) (w 0x1f0a0b1c1cb0552 0x1020b7c18304a2 0x268c0204179869e 0x3c406385328303)) (q (w 0x65e00b89d9002e 0xc20d3cc5b06c1 0xec40b941af89de 0xcbc0ca864b073e) (w 0x15ec0d583f482e7 0x79600b809d13b2 0xe5206dc01701b5 0x2c9465a84c10892))) (q (q (w 0x4b20a7c14f07d2 0x1fdc14f8ab507a6 0x1a7443788590f76 0x4b639a89010986) (w 0x29f4224844d0769 0x130c393849505ca 0x155c46983a683d3 0x1bf438a85dd060a)) (q (w 0x1c3c19283270c96 0x8c42ab41f38e6a 0x76410b41f783f6 0x261c55a81f303ba) (w 0x111c1b841dd89d6 0x14bc13d89810eb6 0x7fc2d541fb802e 0x1e443bd878d09d6)))) (q (q (q (w 0x15bc44741fd8f26 0x83600b82f88417 0x1663fc80590fd9 0x11f210bc4470a59) (w 0x25dc6094225888e 0x2ac42c3821f06ae 0x31da113c23f14ae 0x177c16742318a3a)) (q (w 0x161430788e1046e 0x304c0ab8976846f 0x133c5068aef14ae 0x2d7c6d942578a76) (w 0x295c14783490516 0x2fca12cc53b047e 0x96416784cf08aa 0x177c0d242598a76))) (q (q (w 0x2fec0f38b5884b7 0x5c4ae81cb09da 0x25744de41e78d0a 0x9f41aa4261802e) (w 0xa26172881484fb 0x84a145c6c71005 0x10fa147c34508be 0xefc20c821f1ae2)) (q (w 0x96412b4291802e 0x8c629d823109da 0x148a12bc0170c81 0x8d41b5414d829a) (w 0x8d637089a514e6 0x962149c45f16ad 0x8de29d823709da 0xbd41c9859108f5)))))))) (q (q (q (q (q (q (q (w 0x2a5c60981570e12 0xe4a12cc53b00be 0x55c19585d10416 0x82e02f87ff153e) (w 0x2ba2153c0a110f1 0x5c54588ad0816 0x1efc55f87ca8553 0x8a0c4c1850312)) (q (w 0x174c0f44023889a 0x22944e5804e83d3 0xa2c14442b98c9e 0x1244011850a8577) (w 0x20dc27585270926 0x1c7c418882d106a 0x222c41b40238e6a 0x5c68442c59062))) (q (q (w 0x149445a82b68597 0x17bc16586030816 0x174408b8a80856f 0xe141af8713056e) (w 0x111c21083c10552 0x24f418a828b196a 0x23e436188091022 0x1bc439a870f0e72)) (q (w 0x1e5208bc017148e 0x32d4145887d0362 0x23e43658c67114a 0x1c9c33686550e72) (w 0xb943ff41b18986 0xade1b18a1e8517 0x1d1c4018bf702f5 0x5c222417b8eca)))) (q (q (q (w 0x5a600b8168859f 0x5920b5c01702d5 0x5c0b34165802e 0xb5600b8a8282cf) (w 0x24a216cc0171515 0x5c47f42dd802e 0xbe600b8ab885c3 0x300a17dc0171769)) (q (w 0x5c21b4303802e 0xc3e00b8c34860b 0x152a18ac0171a09 0x5c673431d802e) (w 0xcb600b8c9a863f 0x27fa19dc0171401 0x5c675434f802e 0xd8e00b8a7e86bf))) (q (q (w 0x364a1b5c0171a41 0x5c1cb4371802e 0x73e00b81ce86fb 0x37da1bfc0170a0d) (w 0x5c4d84387802e 0x27e00b809e871b 0x24a1cac01716d9 0x5c4954093802e)) (q (w 0xe6e00b8532872f 0x2882078c01701e1 0x5c62a439d802e 0xe8e00b8938873f) (w 0x16b21d3c0171449 0x5c6f743b3802e 0xef600b868c876b 0x37b207dc01701f5))))) (q (q (q (q (w 0x5c69d43c5802e 0xcf600b833c87b3 0x34aa1efc01712c9 0x5c5bb43f3802e) (w 0xd4e00b835287eb 0x11aa16dc01705b5 0x5c1b443fb802e 0xdb600b836c86d3)) (q (w 0x76a18dc0170635 0x5c1bd41db802e 0x5e00b8c3286f7 0x174c5f083990be9) (w 0xb841614399853e 0x2aca114c2290582 0x6fc02042c18322 0x74612381d0837f))) (q (q (w 0x10210cc2190081 0x724020420f841e 0x22e04580408393 0x102046c2470119) (w 0x91c110426784ce 0x9a613480408443 0x10210ac2150081 0x22402041cb8396)) (q (w 0x21e04380408113 0x10212fc25f0081 0x91c0e9425d84ba 0xb0e4dd804083a7) (w 0x342170ca0b0081 0x252c02040d1848e 0x10665d68040882f 0x2842211c24717d1)))) (q (q (q (w 0x2f740204425848e 0x10be1238bde884f 0x102218c24717f1 0x3184020430f861e) (w 0x10e66288040886f 0x102131c2630081 0x34e4020443b99d2 0x9de13b8040887b)) (q (w 0x10221fc2470cc9 0x313c02044419946 0x111661c80408887 0x102225c94f0081) (w 0x367c02044539a5a 0x115e471804088ab 0x10222ccd9d0081 0x91c6d943d187a2))) (q (q (w 0x6f60de804088bb 0x10222fc2470f39 0xe5c02042a5854a 0x11861238516872f) (w 0x8d2232c2470e09 0x13c40204235848e 0x11ae6e8804088d3 0x2bda1d1c3a30081)) (q (w 0x3344020446d848e 0x11ce12387c088e3 0x10223ac9fd0081 0xfbc0204085810a) (w 0xed61da804087df 0x10207dc24701f5 0x91c29a44779886 0x9e013804088f7)))))) (q (q (q (q (q (w 0x10200fc247003d 0x272c020447f923e 0xf661ec80408907 0x102243c2471199) (w 0x91c0ef43418682 0xb6016804083bf 0x1021efc3df0081 0xfcc02044899762)) (q (w 0xf2e1e5804087e7 0x102245c247115d 0x32402044098812 0x124661e80408193) (w 0x1020a4c1490081 0x55c02041418282 0x3ce079804082af 0x102183c3070081))) (q (q (w 0x9d4020417182e2 0xf561ea804084eb 0x10218dc31b0081 0x32dc02040ab8156) (w 0x6760ce80408927 0x1021abc3570081 0x17402043fd87fa 0x37e06f804080bb)) (q (w 0x10200bc0170081 0x100c020442d885a 0x12602480408807 0x10206dc0db0081) (w 0x98402042ab8556 0xae615c804084c3 0x1021a6c34d0081 0x91c06041e783ce)))) (q (q (q (w 0x7960f280408183 0x10202dc05b0081 0x58c02040ad815a 0x35606a804082c7) (w 0x10204ec09d0081 0x82c020424784b2 0xf141f987a48083 0x96c303420b861e)) (q (w 0x35a400442598a82 0x96e30a82568013 0x2ad40d5826b04cd 0x1266336868f17c2) (w 0x2fdc1e984830e8d 0x11f403680030226 0x204440688070986 0x109a24dc2d11026))) (q (q (w 0xc3c68083c50156 0x2ae0be85f307be 0x204c081c06d0205 0x1d1c0108804893f) (w 0x46c50b827b0943 0x130c4c386d10cde 0x202440a8803156a 0x1c94424411b8f46)) (q (w 0x261c337849907fe 0x46c05080f50236 0x8400143ff81ea 0xcac252c75b0947) (w 0xffc4e489870cde 0x46e07a82d10236 0x1a1c38588930731 0x215c5ad869d0d42))))) (q (q (q (q (w 0x3d408d8807109e 0x1ecc1e286bc8237 0x46a1ccc30f07be 0x46e07a849f00da) (w 0x9fc22382df0e8d 0x1a741b0881108fa 0x46c40684c3156a 0x17b4259821687ff)) (q (w 0xb7c1128954842f 0x85c3ca827f0e7e 0x46c55a89870e82 0x130c34e83ff0c1e) (w 0x8a410683c8842f 0x6bc10b420d8bda 0xf2c220890a835f 0x126210bc74708a6))) (q (q (w 0x85c5ad875b010e 0x261c135827f0cde 0x6bc08d82b5156a 0xdfa112c4c30d3a) (w 0xda416d808f00e2 0x23e0ed821700e3 0x21cc0fd80710501 0x2d6c19287cb10d2)) (q (w 0x19bc11781db011e 0x2ad44c3826b0646 0xc1c112859f08d2 0x1a740d7811b05a2) (w 0x23e1e980718986 0x1d1c0edc36911cd 0x76e0ed875a83f7 0x9ac33781fb16b6)))) (q (q (q (w 0xad44e48ab5130e 0x130c34e8071011e 0x1c603681af0236 0xf2c05f84410e2d) (w 0x9ac13f875908a6 0x21ec1688307119e 0xcac4b584c30d3a 0x130c34e80f510fe)) (q (w 0x1c443d88130236 0x1e5c4fd840e811f 0x23c409811b041a 0x1c4409810300e2) (w 0x181c59f831e80e3 0x3741ec408f8c16 0x99c3a381ab05ae 0x1a3c55a826b04fe))) (q (q (w 0x13d42e541038cda 0x118c047411b89f6 0x824059811c811f 0x10c00a81850456) (w 0x22ec5f082d305ae 0x389a00ac1b7123a 0xc9c5f08325035a 0x5440687bb053e)) (q (w 0x25aa059c27312d6 0x1d1a00ac273002a 0x2ad4081827f010e 0xa7c08d80b28207) (w 0x47615d88068167 0x21c3ad41ad81ea 0x21f455a849904fe 0x6b407a81af8142))))))) (w 0x35b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16846266539),(1,1753270),(4,8523359631341660733606),(6,98967590600843),(7,98967590600851),(8,1761313),(9,8634112140176970268700),(10,792375328036005895255970209839),(11,10067435566),(15,75566497648920365718929455),(16,123159732002961),(17,614090803520709706499526082592),(19,6973711529760827613230),(21,139104395567159),(22,1040455773099319342),(24,139104396075234),(25,12214255649),(26,83020040560687),(27,74962256293718160636829742),(28,1121499123834839191),(29,2028481144611250271051053510426649),(30,16980467927),(32,5111783787106088913442640075538464),(34,2515283741154743727621145616498722),(35,58830448975883),(36,75264524642084675642540078),(39,131956428898385),(42,1040449721490096263),(43,8634112156669644849190),(44,12766200841380875911194),(45,579425761341856577560853463086),(46,61057284817148273964965934),(47,14564114486),(48,3991996744684384869592982791661288652735299618),(49,972895730301067417),(50,765703205647949870),(51,132502560841774),(52,76473413581746696365514897),(53,132503030603822),(54,33),(55,102265051004960),(56,1117021915640709175),(57,21476286524),(59,1080966169043001376),(61,4612194978517769216032),(64,1121523864993980569),(66,1040428280677720110),(67,9731956782),(68,9597706286),(69,9597673518),(70,648596970684858415),(71,111834825828848030161510450),(72,1193230081073897596169519801971692696416436234),(73,9150666050926625734753),(74,8892123343589384847392),(75,1121528814205984817),(76,14429593735),(77,9187320822454533054599),(78,968376186748067886),(79,1035928528602734689),(80,8389091360),(81,123707273224246),(82,70726625036956537220161568),(84,6899897521421925163148),(85,8892339525717347123233),(86,1040432129304018990),(87,102815948431406),(89,33800793904509212887382192755900795065663509422127),(91,13208413754460539248678),(92,51509653890049695051188111275354030114),(93,547234787217611050929297162374),(94,9335183041708808675494),(96,626472622171607642554435346479),(97,8633913981795782025248),(98,93702598165046504173453352),(100,1085496714423746606),(101,1753274),(102,10133921847),(103,66497856869814173953056908),(104,75264192600716640590700591),(105,623996741465626841690057162784),(106,5030631862746800343423188048658464),(107,856684733725530249477381898246),(108,4462655056206179551408873255616652),(109,614090803521196144193589485614),(111,326701979066783845137091858860586649600006),(114,16107331696),(115,1139547061341741281),(116,69519949603010464140615694),(120,9150620989089882620001),(121,9187564043224904507438),(122,2072811),(125,1035946124077326383),(129,6862697734067374637088),(131,2048231),(132,15053052125886106181711),(133,100954604150800153473679374),(134,1080987068085764150),(135,75262495293066586417733690),(136,1008908581581832225),(137,226506978885649),(139,2776769487173891067625875156527103270619398176),(140,1753143),(141,24831107122),(142,9298240000217967968288),(143,1139513522344231051),(144,3959767069),(146,968354193495605302),(149,1823990286959992838),(150,8855473083357283704864),(151,819740898048262176),(154,62126433763345),(155,1013409975676354592),(160,2880342351894699312315700334559258),(161,16980435131),(162,1360130521329647633),(163,131951059394592),(164,94912114613740613862350894),(165,481917599413035034),(166,69823804979456082401747110),(167,61151627521332319459823603763085172768),(170,1080943082923106352),(171,9187564043225642967086),(173,9297717512835627876369),(174,1008885488952279072),(175,702640715096104976),(176,626472924403049035414726164632),(177,69822329100303200804716590),(178,1261718),(179,1261710),(180,1228942),(181,10335993998),(182,127007955836974),(183,1360219032015683619),(184,127005002620974),(185,3925067284006751415210772587647460635234795549),(186,1080987062314065952),(187,1135039057962598432),(188,74962293209700666021363758),(189,9150422813663176695866),(192,837770146072289326),(195,24830951459),(196,138554169499683),(197,91819019944070),(198,94018043199622),(199,98416089710726),(200,124804368777350),(202,14905419600110310195234),(203,74961887286755450491551841),(204,95117554827398),(205,99515601338502),(206,8671005642625155178542),(208,123709487816849),(210,14228750536),(211,139104396075040),(212,15201202550773830582304),(214,72544220155500968775368736),(215,9298239909499467317280),(216,623994322211899952091846271008),(221,132506252378321),(222,9335137971074227314734),(223,100616656707630),(224,136904298930380),(225,32438747373585),(226,1135025313731919996),(228,100616522227758),(229,127005875298350),(230,9298280541963484414166),(231,127005942538378),(232,819747502366441519),(233,1035920284480225327),(234,1035927981128999046),(237,76171218979771849729081360),(238,60150082125197759355537472044530941984),(239,75264524664630714949877807),(241,109962371203209),(242,59487618297954263892152409728427548718),(243,626472924034042086998635110446),(244,37783396479484438514507808),(245,1080943082922696719),(246,14429937710),(247,123709622419609),(248,118209782194321),(249,492749472769620044640452281518257154097186),(251,13355924648405873598509),(253,72846082504380875324997648),(254,4036753423447950028777249575226029833590210588),(257,13355924648407215857675),(258,123707608768662),(259,777516413555760094553181634604),(261,837755852621824046),(263,129204227498030),(265,9298280541963484373208),(266,102815813951534),(267,68008940334838161003102224),(268,129204093018158),(269,123709487775768),(270,85772108693537),(271,136903762043084),(272,1053936882281431087),(273,1053944578930204810),(275,5111783787106236708162332008251536),(276,132506252402845),(278,563003285641232416),(280,9335174030110903418912),(281,75264524642103368145567896),(282,9335137998015013797935),(283,1139547611097522321),(284,136903761952921),(285,9187564045425740357849),(287,1121528813870252205),(288,131957033328807),(289,1121499123901980838),(290,98968060395688),(291,76473745654668518660423726),(295,37480722140563735369343010),(296,1360149213027319846),(297,9335178522162370076818),(299,250),(300,76473745618639723924390072),(301,16913350842),(302,97317987409966),(303,94019452526638),(304,1139538264577204270),(305,810744701494034478),(306,1414163272303001611),(307,96768164479022),(308,93469629595694),(314,9187487455639067426862),(315,74962293209700666021568558),(318,175929444081696),(321,7583563793),(322,247617327223034997203731161110),(323,139103322169489),(324,9297996736011988058144),(325,9297978721613478543392),(327,9298280541963484373207),(328,623997044324473762466791555222),(329,1135044011470020809),(331,175925820104729),(334,13356005721448725143631),(337,62126433886240),(338,1085468126920122414),(339,1135035756071837728),(340,916150893558925516148043219042),(341,14429511726),(342,9298276029012705771609),(343,100067639189650),(344,98967590625448),(345,9335178524913498251473),(346,11807051246234088898592),(347,1135044010866049225),(348,614090803299835166374700105760),(350,2028481144610992016634021576704025),(351,118761685827734),(352,9150666051473898553478),(353,8633913987296629211182),(354,111834936590385506880700466),(356,70730425426523139070091278),(357,9187577553474769576146),(358,896344759624742164817232355424),(359,118211594469526),(362,118761685926023),(364,1035946675981140168),(366,2072763),(368,129203757473838),(369,139100771664029),(370,68725986951200),(371,563008782595235866),(373,139104395993304),(379,9298280511173198815356),(380,12282183827),(381,1085496716772638891),(382,1130527212065464465),(383,175925014822929),(385,100615649869962),(386,1925307),(387,1058472368484212782),(389,247603725516224686323537100806),(390,1585381974309830688),(391,10268762158),(392,9335137995815923720368),(393,98967926169768),(394,10268844167),(395,8264979100320383057952),(397,86321730248750),(398,9150634525731381903510),(400,1085495068377948360),(406,138553566240924),(411,8388870173),(412,2515266397298923014271456770277404),(413,12282282131),(414,136904298438801),(416,1085466478256726062),(417,1080966175620202528),(418,9298280541963484373192),(419,9335137998015416565948),(420,9187564043223227007144),(422,1121498574078943278),(423,12349530259),(425,136905372737756),(427,623997044324473767417009537070),(428,117269752556264099083395151),(429,118210788769938),(430,72544182757539843632652302),(431,132506252288153),(432,1441290985154633760),(433,15101239504),(434,139104932864145),(437,12282208403),(438,136905372737693),(440,9150598488137800417432),(441,1080992560946405475),(442,123707340308633),(443,1468216364308684806),(444,1751956334972559366),(445,1121523315238314134),(446,74961665925842512922214550),(451,10537279627),(454,12282110087),(455,1823976541990764550),(456,117657408233504),(457,1121528814205984944),(458,115461204394073),(459,10335903790),(460,72846045462253045388001313),(461,1035946121862725766),(462,10335953035),(463,12282183833),(464,1837523629186318408),(465,102814404665390),(466,1751918947952836614),(467,1035949424827359432),(468,41376907140269058784390328597715796000),(470,14942425704640249831496),(472,15052993577442286829597),(473,126458670014677),(474,10335952942),(475,9261301471678176067784),(476,1824012830908153885),(478,8855486620552029077654),(479,1121528813870227632),(480,1630361895557636173),(481,14429634695),(482,10537345171),(483,15052993577441346977817),(485,123705394077742),(488,8633913992795328143406),(489,7583686688),(490,12550848558),(491,1504246261309063182),(493,1504245711217672206),(495,132501419991086),(496,1058448728984338571),(497,11878760480),(498,132503030833198),(502,4612208489314503622685),(503,75264155680200296123146286),(505,10537230382),(506,12282175630),(507,13577366650333239713809),(509,132506252345520),(510,9187564043223428407342),(512,11807051193449007284240),(513,123707340152878),(516,15975673034356197613614),(518,1715924790516776992),(522,14429577351),(523,1085494517078237230),(524,8486322022506594091054),(525,32439284351002),(529,69520097640877802478682159),(530,8486326530504804843567),(531,657603620183785518),(533,9187564043225575891120),(534,1040432131384459310),(535,8523413684433464639535),(536,69520097640877802478755887),(537,614074480144493365903556558880),(539,9335169526511208603694),(540,1085462629093359662),(541,96768164454446),(542,828762946549137454),(543,9187564044321865908271),(545,99515601379374),(546,102816149495854),(549,1040432130646196270),(553,123705125642286),(554,8634116675670220660782),(555,1044962122311065646),(556,1040449723772100654),(558,75264524642109965081051183),(559,76473708761182573218447407),(560,968374534997590063),(562,626468388938625793089275478063),(565,1058442679187234862),(566,623997044324487282064853745711),(567,136904768463029),(568,1121523315976249390),(569,75566497644411816678342703),(570,1040455773166034990),(571,96767426256942),(572,94018781536390),(573,76473192009125537338515503),(574,66528037625944),(575,1040432131183132718),(576,2048215),(577,118207768829998),(578,616566985867709923647262515232),(579,100615649959983),(580,1085458779393343534),(581,8560329705972183736367),(582,190221015138330),(584,842267148361449518),(585,8633913992795328397358),(589,74962256289213461496807479),(590,1008885487811043375),(592,1008908581648941072),(593,123157517410449),(594,9298167919532240240656),(608,12987052816778052313120),(609,413),(621,139103322112157),(628,1053968771675086944),(630,1917155),(631,1884387),(654,1450016),(668,13282196226605859799080),(675,1121528812863619241),(676,58829241442374),(691,1135044010866090200),(701,950361788238839958),(708,9187564045425672847533),(716,3154452512),(724,12766281934764289785882),(748,76171514195260714602135752),(750,112443752373287389384572978),(753,3959685149),(754,6510043165),(757,138554908508340),(758,139103322177693),(761,123155503128600),(770,8486515705333084250312),(774,12323479001203898703886),(789,1008908581313396769),(790,7785300018),(798,424),(804,14315123789751604543522),(805,15089887040847405711394),(809,594245071879327059109264850984),(810,3547451),(813,138544975421518),(814,3186967),(817,123155504037921),(820,14794739135668052885538),(822,432),(823,138550948626493),(826,247605539200129040543652315146),(830,28723085344),(832,3547439),(835,3383607),(837,14429937811),(839,3547447),(840,3383611),(844,138548934721597),(851,3547457),(852,3691397142),(856,3187015),(859,14021083914122044071965),(862,123155772473377),(864,3481935),(865,3514703),(869,3514715),(879,1035908187906162790),(885,1080944184179867760),(888,3416427),(889,3481963),(903,3449203),(907,1116972981198831736),(910,9187514500331542864072),(911,3449191),(913,1053922586415644778),(919,1504261104783187982),(920,1711436585998450748),(922,420),(924,428),(928,175925820129309),(929,85767141957691),(944,1945599024791339022),(973,118761685926038),(976,819735405792378934),(981,80273610948686),(985,1008886590141939808),(994,116010826260627),(996,563016480049070109),(1000,136904298914000),(1002,16980385979),(1004,15089945614031377539106),(1005,13208413748962376736809),(1010,1116993322700849286),(1094,4026925088),(1096,29058531360),(1100,12683968544),(1102,11806925115755695177760),(1106,53332488618016),(1107,53332220182560),(1108,58830784872486),(1109,1121528812863414441),(1112,1135044010865787060),(1115,175924612169745),(1117,11142297321521979711530),(1119,175929444130848),(1120,1080949679992873053),(1122,1080949679992578107),(1125,118209782169742),(1127,175930249535536),(1131,127008090284167),(1133,1121528813870096557),(1134,702640713217277984),(1139,132506252443793),(1144,117657543196806),(1147,6715272446999947296814),(1148,3514721),(1153,616566985867709923647262523424),(1156,1134987379708313724),(1157,837755852756664378),(1163,2213825487468333629454),(1178,123155772538913),(1182,1053968769124950074),(1183,1414163272303042586),(1184,1053968768856514614),(1186,68010231755555856700014646),(1194,1035930179346415677),(1196,1135035759427665981),(1203,14429905050),(1207,3481969),(1208,138553498763357),(1219,491552),(1221,270248416926498842),(1225,1711436585662947388),(1226,11142315338119445266446),(1228,170428262178838),(1229,8486322008206566809616),(1247,481918149437308975),(1251,1504253408134668358),(1252,3154378769),(1255,1116979029653635192),(1257,131951059410991),(1261,123707340333203),(1263,14429667481),(1268,12322906970383876218897),(1269,1053921485226065969),(1271,1053965464550211610),(1282,12987070839973862826016),(1293,6174687258),(1295,1135044010866049236),(1302,53332488683552),(1310,123707608735891),(1315,416),(1317,100953275899619970961244239),(1319,127007620407462),(1320,175930249314333),(1321,1121523315305160857),(1329,68723436552224),(1336,1085494518957400233),(1338,68723436568618),(1341,94912114091322507063074863),(1344,7785431122),(1348,1135035756072149085),(1350,123705394077835),(1353,13208413754460270772294),(1354,6509953049),(1355,9335174030110903435433),(1359,1121530463808970968),(1361,84672462856327),(1362,13318999609771288756258),(1367,12323478983611712454670),(1368,1121528814205984976),(1370,393248),(1378,9335174030110903509197),(1384,15101264080),(1386,15101296856),(1407,1657452763560927249),(1415,1630361895893065770),(1416,102814740168732),(1418,32989308706842),(1420,9298276029012973977660),(1424,9224214310052061986962),(1440,106394770402076797124223008),(1442,837770147146154130),(1443,127006076756103),(1445,1134986277444886544),(1453,175930249535520),(1454,4612122911575667769376),(1455,1139547610493149365),(1456,1008927826593251472),(1460,138555176919241),(1463,842273746773524627),(1468,96768432914478),(1474,819741454247182390),(1475,9150404798711757217846),(1480,1116992771535577142),(1481,175930249486368),(1484,436897546326376477),(1485,175925820301344),(1486,14905419600110645796898),(1506,1080963972637270070),(1508,134702389682322),(1514,75564763632450092297044119),(1520,170428262178854),(1522,9298280541963484332243),(1523,1121523862846480534),(1525,76473782561663618685304988),(1531,9150422813660022513722),(1533,1040455773099180175),(1535,12282159242),(1538,118209782104209),(1539,8486511180284925698087),(1540,1121528813870399654),(1545,1121528813870317752),(1552,1008892086827352125),(1560,837768498281513018),(1565,56826413423925238221193362),(1586,9150593952648576835612),(1587,138548934877277),(1588,34155733468823776454246414),(1600,968374534997622918),(1604,968374534997680271),(1608,56826413423925238221193367),(1612,138553297805468),(1618,11807051246232075100192),(1624,123159598211216),(1626,12987016787981905813536),(1635,1558304301116940314),(1637,76473745654671270729228504),(1639,13355929156955920621615),(1644,828762946549137542),(1650,96768433111086),(1663,1396200556410101798),(1670,1612347497450889254),(1672,702640713217220636),(1683,100616790794378),(1687,102266863665287),(1697,8117414168678488023180),(1699,1711436585998180381),(1700,1548320),(1706,1630361895557521450),(1709,1035946125889290374),(1716,124806650757288),(1739,837755300987248698),(1750,842273747645841542),(1752,1035927975088218151),(1754,123152483745867),(1756,8633913996085943459883),(1757,8264843986837359870045),(1762,1396172513293557807),(1789,1121530463808970936),(1805,963849491604709455)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2520326 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a741e98b5b10f9 0x6b403b82098986 0x242c1da41ad81ea 0x4440bf830f0e8e) (w 0x2042088c8070c56 0x21f200ac80d002a 0x1a04261869d0166 0x1cd4387866d0d1e)) (q (w 0x1aa406e81648167 0x2cc1958b150246 0x2da42ec40b3853e 0x5fe22d87d115aa) (w 0x6bc081c1031021 0x520d7c06d01ea 0x1a3c34084c30d3a 0x4ac0ca40158cda))) (q (q (w 0x2cc00a420d836a 0x1c42f7854f035e 0x3714439401581ea 0x672059c66d0d1e) (w 0x28441c419d87ca 0x1ac17d8066844b 0xa241ee83eb0e8e 0x13bc01888071006)) (q (w 0xbdc047422b802a 0xc9c0d9864a811f 0xf1c4c38b9b17c2 0x19b434784c30d3a) (w 0xa7c39a870f0236 0x1de404788488367 0x1f2c42b88730366 0x1cd4112870f0142)))) (q (q (q (w 0x1c4018822b053e 0xb4400a84ef033a 0x2a543bc408f80da 0x19bc4c3419d94c6) (w 0xc3a38021044b 0xb44401828907d6 0x8ac05080b28457 0x201c5ad88568167)) (q (w 0x130c34e80b30457 0x23c00a84ef046a 0x18141a9408f80da 0x13bc22d80310526) (w 0x23c00a82d10006 0x2724200401580e2 0x9fc10b866e80e3 0x2e2047c98704d6))) (q (q (w 0xc9c19281d90306 0x1a3c4c38ab517c2 0x1cd4387811b0cda 0x141408180b3853e) (w 0x3140c982068173 0x3161c786730cf2 0xf6168803d0005 0x40e4ef830f1215)) (q (w 0x201c08184950865 0x1e0a0c9c2d10006 0x174c0c9866f07da 0x201c409803d102a) (w 0xc3c1e28908807b 0x2c4062419387e6 0x266413281830036 0x1a74343869117c2))))) (q (q (q (q (w 0xf2062c3511316 0xf600a85050166 0x19c1da808508f1 0x2ac1cc866300d6) (w 0xf7c49a40ab87e6 0x5401e80ab0d7a 0x8a4001403d835e 0xf40d780ab85a2)) (q (w 0xf407381ae83b3 0x20546cb87c8840f 0x204c0ec8783040e 0x39c33780c483b3) (w 0xa7c00a85050a9e 0x6bc01e81d90156 0x1a9c0398408807b 0xf6036803c80e7))) (q (q (w 0x2ae42989d302a9 0xf4c05580210685 0xf41e98845007a 0x17b415984da8157) (w 0xd0c34e82b50c1e 0xb441e980030986 0x2ae03680ab007a 0x1a3c32a8a7b119d)) (q (w 0x34a062c32b0d4e 0x167c00a8505034e 0xbfc252866e81a7 0xb441b0835116b6) (w 0x34c261869d007a 0x69c05540d38156 0x9ac0fd866e81cf 0x39c55a89c9130e)))) (q (q (q (w 0x39e06980ab007a 0xbfc13581db0cdd 0x2ad41b0835116b6 0x34c07384c30d3a) (w 0xf603680ab007a 0x2ae11c82590c15 0xe4c5b4806b080d 0xf4c43e40d39562)) (q (w 0x19b407a811d018a 0x54a062c1af00da 0x87c0d28a9f086a 0x8b2073c293051e) (w 0xefc50f826b088e 0xc8c29d80e706ce 0x39e24a89030cde 0x242c23a856302e1))) (q (q (w 0x1254481866f01ce 0x46412b8815100e 0x5401e80c501ea 0x46624a848481cf) (w 0xd5c3cd846b0389 0x1d6a08ec15717ca 0xefc079826b02b6 0x215c08e8447043e)) (q (w 0x3d406282d10006 0x350a079c015007a 0xf34067411d88de 0x89c10f844308de) (w 0x1ac0ab82690092 0x6ac3c5812303ea 0x1adc49f83090292 0x1a74343869105a6)))))) (q (q (q (q (q (w 0x1cc1a886cd0e5a 0xcac14f853b051e 0x39c07981190006 0x31407a801505a2) (w 0x47435e4073807a 0x2da45b083cd0cc6 0x2ac406980670092 0x73412b855d0ac6)) (q (w 0x14ec07a80730022 0x12601e8015018a 0x304c52982f50691 0x2f943cd40738472) (w 0xea067c46301de 0x1f2c3bc819d04da 0x33c001403b90d2 0x205442b88390076))) (q (q (w 0x3d401e801505a2 0x1d9201dc049018a 0xaf42a38c13021e 0xcc419a83dd088e) (w 0x125448188a5145a 0x1e8c40488071006 0xf400a803b0142 0xee0368049018a)) (q (w 0xf40d6851d0b11 0x37ea024c03b002a 0x5642f58a1f022a 0xd1433186bd1962) (w 0x236c5b4828d047a 0x31429d823f0b12 0xf401d81a30092 0x2ad201dc0f5002a)))) (q (q (q (w 0x204401d80f5011e 0x824059404980ee 0x3d400a85050092 0x8ec2b383528093) (w 0x3d400a80490a76 0x56036803d0076 0xb4440181170005 0x126c4038015101e)) (q (w 0x20cc0a7886c8077 0x1b44428887510ee 0xa01ec4c30e02 0xc9418540498572) (w 0x60c0dc80b504f2 0x2f844cc8ab5130e 0xa7c08d866d0d1e 0x1a7413e87350e1e))) (q (q (w 0x286101808f8986 0x1cd438785cf0046 0x13ac52386f1053e 0x194a011c2d1025a) (w 0x1f6c2eb84c103ee 0x8c43d8ab5106a 0x130c36880490782 0x107c52386f10e3e)) (q (w 0x4b427585cb0b9e 0xa7c39a870f05a2 0x214c050882a8047 0x4b427585cf0046) (w 0x1cd438782d1007a 0x8e14f8a470de2 0xfcc18783c50e45 0x6cc2f287730f26))))) (q (q (q (q (w 0x21443df883310da 0x126010804e807b 0x17942238787114e 0x174405088290596) (w 0x13ac2e785cb0816 0x1c3c14f8a470de2 0x2ce01e80b30e6a 0x1bc43e181dd10dd)) (q (w 0x1c3c14f811b148e 0x2842e740b58e6a 0x2cc427882b09d2 0x8c2f7803d016a) (w 0x1bc439a870f0c2e 0xec14f8015148e 0x6cc0c987788047 0xa9c43988390362))) (q (q (w 0x48c1da403d802a 0xcac03d8b4b162a 0x1c040c4803d07ee 0x5401182a70986) (w 0x124172403d8076 0x211443e88350362 0x5401182a7007a 0x8c15382cd0076)) (q (w 0x5452386f10076 0xee06681688047 0x1d4043804f0c19 0x1ce436188290076) (w 0x5401181110022 0xee1b9886e8047 0x291c37880a10589 0x1cd438784eb0b9e)))) (q (q (q (w 0x226431d403d853e 0x331c1eb848f0b4a 0x174404880470086 0x173c2e5841f0822) (w 0x1c3c39c86cb0d86 0x15d42b78b0f0e6a 0x1bc41d585550ae6 0x10740844049948e)) (q (w 0x10c663848d07ae 0xa6433a864b008e 0xeac2aa85750092 0x1b2c3618803161e) (w 0x1e8c52386f10e72 0x203c49e880d1012 0x130c34e881104fa 0xa744014043802a))) (q (q (w 0x203c4088043102a 0x5452386f1101a 0x27ac19180688087 0x1a741aa89870186) (w 0xdda023c0150986 0x23c0dc83890406 0x177405b8a9308fa 0x192433486b10e26)) (q (w 0x46c52386f10e3e 0x173c261869d04fa 0xa7c39a870f09d6 0x1ea2024c327064a) (w 0x261a03dc185161e 0xb44096807b0092 0x185c0238a470de2 0x37a023c0230086))))))) (q (q (q (q (q (q (w 0xb4c10189990372 0xec0fb87db06a2 0x21d455a8835016a 0x1a7430b804710de) (w 0x1c7c336868f0986 0x5452386f10e6a 0x4b201dc043053e 0xa01ec2d1007a)) (q (w 0x8c168803d02fe 0x10c00a803b054e 0x130c34e803b056a 0xee03b802380da) (w 0x8c01ec3d310e9 0x8341284043802a 0x3714437804784fa 0x26fc0b78325064e))) (q (q (w 0x46c02181ff0296 0x130c34e803b053e 0x1c3c336868f0d02 0x2e403680230e6a) (w 0x6140b7402380da 0x10e03b80228077 0x11a024c8bf10e9 0x1c3c08d84c30d3a)) (q (w 0x19b4340803b0e6a 0xc9c192814b03fe 0x1d5a03bc29f137e 0x1e5441a81450946) (w 0x7fc4df832900ee 0x19b434082d1007a 0x1a40a3403d853e 0xc8c19480770f2a)))) (q (q (q (w 0x130c34e89870092 0x10c00a8023007a 0xc9c023887c807b 0x52c4df8a75064a) (w 0xf401d82a703fe 0x1a74021829f0236 0x1c3c33686810986 0x1b400a80230e6a)) (q (w 0xe841f888a48047 0x1e0c45b864b0762 0x120c08182990e8e 0x2fdc224844d05a6) (w 0x124c04a81ab100a 0x1a74347826b045e 0x130c3368ab5130e 0x1e8c00a80230056))) (q (q (w 0x44440388131012 0xfec1fc81ee8077 0xee4663403d85d6 0xebc1eb812707ce) (w 0x88c5bc80751006 0x1d9407083a5007e 0xce43248195007a 0x374229874704f6)) (q (w 0xb4c16b82a10532 0x9ac11784930356 0x261c34786c30d96 0x19b439c806d156a) (w 0x1e8c011802b0c2e 0xec00a880f1012 0x192432e80e28077 0xb4c00d8987064e))))) (q (q (q (q (w 0xa7c354866d0d1e 0x6ac13584928037 0xac00a82d3156a 0xf614f866d0d1e) (w 0xee03680230076 0x106a01fc4b311cd 0x9240ca80438256 0x2f8408d8183036a)) (q (w 0x12841928047853e 0x1c3c336868f1392 0x2ad4137826d0e6a 0x1e0a024c9870076) (w 0x1a63d1880902e6 0x1e343bd80b10035 0xca419289990296 0x1124226806f00d2))) (q (q (w 0x227404a80a508a2 0x23e44c380150092 0x1a3c261869d0e72 0x9b413580230cda) (w 0x6e01d8ab504de 0x124034c5e30f2d 0x6e036801b1026 0xb443a382870005)) (q (w 0x239c4cd40498036 0xb440fe8be10966 0x19b434786170b3e 0x1d041928a470de2) (w 0x1a744c389c90092 0x2ad4137826d0986 0xec01180150036 0x1d1c18888e68093)))) (q (q (q (w 0x19b4347804680df 0x1bc19287350e1e 0x9ac136826f0092 0xec55a89c9130e) (w 0x6e03680230036 0x75c01dc2990671 0xf440d581d505a6 0x2ad4135822f0926)) (q (w 0x185c00a82d1130e 0x8c40487a30056 0x4fc023c66d0d1e 0x30c421580028093) (w 0x13b454a847104d6 0xb44024820b0eca 0x201c00d802b002a 0x2a9429c40498046))) (q (q (w 0x15c68681d70716 0x124c1e881ab03aa 0x2ad4199832f04d6 0x17bc015859f130e) (w 0x203440788090f46 0x6c00a87350e3e 0x1e0c037c2d10046 0x178454f40778092)) (q (w 0xc5c23884471862 0x54024807709da 0x12600d80230056 0xb4c117826f0075) (w 0x19b43478987156a 0x7e413688ba8077 0xec197806080ef 0x167c49e8987156a)))))) (q (q (q (q (q (w 0x1e8c2f786170046 0x1cd438f81b71012 0x6c336868100ee 0xee00a880f101a) (w 0x784055821f0465 0x1174245858f152e 0x18629d851b03be 0xb44024803b09da)) (q (w 0x12600d8023002a 0x12401ec03d0045 0x9240218b9c80ef 0x2ad40c181b5064a) (w 0x19b43478be1130e 0x1cd4387829f0236 0x11a021c04900ee 0xf401dc03b00de))) (q (q (w 0x1d4c01f8954807b 0xf417f81b7130e 0x1a74021802317c2 0xec336868f0986) (w 0x70403981608077 0x10c01d853b158a 0x6c011802b05a2 0x5600a825b00da)) (q (w 0x6e0c8818b1811 0x86418982ed02c5 0x72c1a6844b04ce 0xee14187468047) (w 0x13b401b403d9022 0x1ecc1c3878a806f 0x273c034403f8cc6 0xb22021c09f01e2)))) (q (q (q (w 0x31c0b24047893a 0x1e0419482a28093 0x543f487fb0146 0x534080879a80df) (w 0x120c3b140738396 0x43408984510e8a 0x1fec3fe87ef0986 0x31a406a4077802a)) (q (w 0xb3c072844706de 0x15ec5a280750f36 0x36c08081cb015a 0xa2a03bc0770196) (w 0x2ad203dc01501ea 0xe141d08b9b0fb2 0x1e7c4a083c10552 0x1fe402f87fb0fe6))) (q (q (w 0x1fa4261869d0842 0x291c37887350e1e 0xe241bc408f802a 0x1cbc2a483590032) (w 0x2294361808f0a0a 0x1fcc03b810d0e72 0x2f1403d87f90fda 0xe0a00cc0cb002a)) (q (w 0x229c22382bf056e 0x3d41a683bd0202 0x64080809d00ee 0x200c5ae883880f7) (w 0xdbc6728c6904d6 0x1e6c167820f088e 0x10b42bd8075048a 0x1ec0e5802308fe))))) (q (q (q (q (w 0x27403b80f5069a 0x1e1a011c0190202 0x13c41c81f1066e 0x6407a802307d2) (w 0x271c3a540238196 0x1f6400983a103e2 0x13d414d832904fe 0x261c55a8057070a)) (q (w 0xdbc1c18a810c5a 0x61c30182bf0ba2 0x1b0c38784470842 0x1ce439a88a7114a) (w 0x13c0808d5b0816 0xe6c06388cb010e 0x356c1de857b0356 0x2740118077069a))) (q (q (w 0x1e6a009c0190202 0x116422b814d0c02 0x6408080130396 0x32c01184ed00ee) (w 0x2d140e5839a8027 0x32c011c09d0202 0x64009805781ca 0x1fc40f2884e8027)) (q (w 0x21c0ae4019802a 0x1cd438f8019015a 0x404011827510aa 0x214c06580150fe2) (w 0x661e980138026 0x1d8203bc0150ff6 0xbc1ad407b9122 0x3945a28093011f)))) (q (q (q (w 0x24603b81010032 0x24e64489d31121 0x232c09885e30f29 0x2445a386eb0126) (w 0x19b4072881100ee 0x24606580130032 0x2d14009808f0845 0x1dc00c80e50202)) (q (w 0x29c47c830c811f 0x2314460804d0cfa 0x274c64481f11196 0x1ea026c0e504d6) (w 0x13e41a804f03d6 0x1f4365844f01ad 0x48c48b867d1732 0x232c46287951182))) (q (q (w 0x1340278c8903e2 0x904040877503c6 0xdec375835b06de 0x2d140d5808f168e) (w 0x21843e180130202 0x6441a80e51022 0x5d406580770122 0x2240c740138026)) (q (w 0x66056847f0116 0x4c00a81370fd1 0xa5c13f873e809b 0xdd410d803d156a) (w 0x114c1cd80c713b6 0x4c04e81011ab6 0x32c33686a7009a 0x99c04586ea807b)))))))) (q (q (q (q (q (q (q (w 0x15a027c0e50876 0x60201ec04d007a 0x1d0c09a405781fa 0x1d0439f40778e96) (w 0x5e07e801680fb 0x2064ed83f30fca 0x1be01e806f0025 0x32a047c3d30079)) (q (w 0x1bc04780e5180a 0xe6c0178b4480df 0xbe08080fb06b6 0xf601e806f028d) (w 0xdc170833b0581 0x13401e81cb1a5e 0x13b403981e6806f 0xcf433780f5017a))) (q (q (w 0xf400981070396 0x2fc23b842680df 0x114c1e58087010a 0x2234135827f0e8a) (w 0x1fec05187810652 0xf400980150fd2 0x109c0c88bfa80e7 0x34bc4ed83f30046)) (q (w 0x2bfc130408f8396 0x23c03b866f0e7e 0xd44194863d12de 0x1bc01d84c30d3a) (w 0xdc261869d06a2 0xee01e80730026 0x16c02e83cb0529 0xfbc04482e10586)))) (q (q (q (w 0x6407e81010dd6 0x72c01d80e5009e 0xf4009803700e6 0x1dd200cc3d30027) (w 0x1fc3ca83f5052e 0x3d41ae4037870e 0x274c0f58a6310fa 0xdc375403b9022)) (q (w 0x130c34e803b071a 0x4c00c80e51022 0x1f92009c06d009a 0x336200cc36b070e) (w 0xe7c1fa834f00a2 0x5f401f403785e6 0x17cc49a813f06d6 0x10c201dc38d006e))) (q (q (w 0x3b41fa843d039e 0xdac1cf813105e6 0xcc01d86bd0cc6 0xeb45ce403d802a) (w 0x298c5c9832b0e62 0x1360648d68807f 0x14ec00a8261048d 0x134276404f8026)) (q (w 0x115c1fe81cb069a 0x5402087e8809b 0x14ec026804f0026 0x16441a440418026) (w 0x2b140e088ab1996 0x252026c53b16be 0x1fc43fe876308a2 0x95a027c013002a))))) (q (q (q (q (w 0x600981790002 0x13a028c4790769 0x21c1ef806b0002 0x1ffa000c01300ce) (w 0x164018854f03d2 0x292c3cd81230816 0x1b2c45380cb170e 0x18f439c83eb0d82)) (q (w 0x1fb43fe805f0e8a 0x167c00a87f30fe2 0x4a027c01309de 0x27c3d940598062) (w 0xc3c1b589cf00b7 0x176076831b073e 0x1be065809d032d 0x3b402e866f1632))) (q (q (w 0x8aa03bc04f00e7 0x22634e86d11682 0x13bc02c80770986 0x1bc44e40598002) (w 0x1a7402780ed00ba 0x88c134405d8986 0x1be00281c90116 0x9da021c04302f5)) (q (w 0x15541358ce50ade 0x2c3c1d58ab503ea 0x20ac42784e910a2 0x10dc02e806f0086) (w 0x1bcc000804f0026 0x222021c0590c7a 0x13c261804300e6 0x36e458740018002)))) (q (q (q (w 0xfc3ff845f0ff2 0x1b4439386f30982 0x1ff4261863d0d3a 0x1fcc3f887ed0fee) (w 0x4c00a87e90f3e 0x27243a3404389de 0x1d540e18792809f 0x1d2c0e1878680b3)) (q (w 0xbe01780ca80bb 0x502000c0010086 0x114419484970252 0x1fc43fe87630f02) (w 0x14424481cb0fd2 0x21c1ef806b010a 0x10e009801500ce 0xcac24a840d1325))) (q (q (w 0x2e1c15f40519722 0x1524453836f0196 0x1443ff860f0ff2 0x17c3a2825707d6) (w 0x543f487f10fda 0x293c1be838080a3 0x29c42af85bf1962 0xa9420b853f05de)) (q (w 0x11fc2bd800f0682 0x58c3f280f7085a 0x2d1c00980c905c2 0xcec011400f8396) (w 0x72c00784ed005a 0x3e000804300a2 0x22444ca82710ea9 0x232c5a280750356)))))) (q (q (q (q (q (w 0x2aba016c6810202 0x1e41f583230182 0x32c010874506a2 0x1e04260803f0ffe) (w 0x1a7436887270d82 0x1ff4261863d0bc6 0x1e7c3f987f10fda 0x4c00080150fd2)) (q (w 0x31c602403f801e 0x404223879b02ca 0x252021c805062e 0x4f413580c7072a) (w 0x5a40b2807f1122 0x146336801301da 0x6a4033c5e318c9 0x10c261801300a2))) (q (q (w 0xfc0008b470032 0x2d1c00c804300d2 0x2142021c001007e 0xca40ff8b1901ea) (w 0x10c403878b0242 0xfc5a3800f0032 0xb406540198002 0x121c044817b01ea)) (q (w 0x3c1b587e50262 0x64000803f168e 0x1ea000c66d0986 0xdbc03c827107d6) (w 0x19c065806300fa 0x17422384c30d3a 0x3c00088dd009e 0x215a000c019007e)))) (q (q (q (w 0x9c40238a6301ea 0x201c415874f00f2 0x600780190002 0x3e00982290195) (w 0x16ea00cc2870195 0x19bc1e7888d04d6 0x3c1b180190976 0x4009840511ce)) (q (w 0x351c4a28ad08033 0x130c3c08ad50e4e 0x1fa405187fd00be 0xb6009859f002a) (w 0x2b52007c00f0001 0xfec0dd84670176 0x89201fc0ed06be 0x4c00784ef0062))) (q (q (w 0xc3c28e803e8087 0xc742de403f8026 0xc0c0de81bb04ba 0x1f14209857b018e) (w 0x4040118d5b0016 0x10dc03780cb0026 0x401680130086 0xc02021c04304b6)) (q (w 0x14fc0808459085a 0x19bc07a826108aa 0x10c4c38081007e 0x401680190026) (w 0xb617f87468003 0xfe261869d00e1 0x1a040a281210e7d 0x3d401f40438cda))))) (q (q (q (q (w 0x17402181ff00b2 0x130c34e800f005a 0x603680010032 0x25043fc81f51aa9) (w 0x1e8447b83070832 0xfac0658a4b01f2 0x1fb45c283b50e8a 0x1bcc360801500be)) (q (w 0xaac065400f8c7a 0x10400a87f1001e 0x66c28e8262801f 0xd341b583f30332) (w 0xdb401e800f00ae 0x2232007c0010026 0x7cc2ad83bb049e 0x25043fc8db9199e))) (q (q (w 0x2e6c5ad87ff046a 0x18f434e86f30b32 0x17bc2cf84ef0986 0x1fcc3cf87e9007a) (w 0x54009800106da 0x33c1c04019801e 0x236c2908a4f068e 0xd240e884ed047e)) (q (w 0xb1c29d8a5301a2 0x5402f8c13153e 0x6428283a90026 0x1fc4007803d0b3e) (w 0x17c009800106da 0xfac0744019802a 0x1d141b7807904e2 0x8446b80ff057e)))) (q (q (q (w 0x1fb402f87f10196 0x4c1b68019002a 0x36200cc00f0002 0x8fc46d8cb116c2) (w 0x5ac5f3804b0692 0x4c429d837b038e 0x4046408423168a 0x32c1b580130042)) (q (w 0x4009836d006e 0x5a2016c00f0032 0xb45a380fd0862 0x3e007801906d6) (w 0x543f48033025d 0x8c0248d5a8033 0x6406580570202 0xcec21c4023801e))) (q (q (w 0x72c1fe80110012 0x641a680230082 0x2600780010026 0xcc3f4800f025d) (w 0x46004802f002a 0x6600a812f0fd1 0x11840b4800b0119 0xf8c148400b8202)) (q (w 0x2f9c00582370cde 0x4c5a3853b0202 0x3c00480110032 0x157404b40098002) (w 0x19bc30a81cd111a 0x41c00480130462 0x26000800f0022 0x1341098c990641))))))) (q (q (q (q (q (q (w 0x24019803d06a6 0x400780110a76 0x184c000c013002a 0x2e09d80008013) (w 0x2007c1330001 0x184400040118272 0x5618c80008027 0x200cc0af0001)) (q (w 0x8440004023842a 0xbe19f8000805b 0x2019ca3d0001 0xc14000403d85ba) (w 0x1065b78000807f 0x2021cc910001 0x1a2c00040479876 0x13622280008093))) (q (q (w 0x2027c4650001 0x2c4400040518746 0x166239800080af 0x202ec1430001) (w 0x47c000405f88f6 0x9e013800080c7 0x2033c2e30001 0xf84000401f803e)) (q (w 0x1ae121800080d3 0x201cc0390001 0x1f54000406f9642 0x1ce248800080e3) (w 0x203bc1ed0001 0x5b4000407987aa 0x1f6102800080f7 0x2042cdad0001)))) (q (q (q (w 0x2f5400040878136 0x605480008113 0x23e17881bf00d5 0x1c5a048cc2110ad) (w 0x2c3c3f6405b80b6 0xbb403540938fee 0x23c00c825f0562 0x640438072812b)) (q (w 0x21e24b8cc68033 0x48c02b82e70f55 0x5aa04bc0110016 0x3c404dc0fd0116) (w 0x20a40438788813b 0x5c02d409f9086 0x20ec04e800b0022 0x21202dc07900ee))) (q (q (w 0x5aa04ec03900a2 0x25601180951a4e 0x52050c34f0879 0x25404280a39a92) (w 0x9ac44c8014814b 0x136028804d0072 0x254026809b0149 0x23c2026c05b00f2)) (q (w 0x2ad41358b790116 0x64008800b00ee 0x16c03c804d0022 0x5c01b8662809b) (w 0x16c03c804d0076 0xde04987f8802f 0x9e013802f0529 0x102017c1c90315))))) (q (q (q (q (w 0x349c039816b04be 0x8e03c809b0046 0x20401dc21d130d 0xf2c1ba80150646) (w 0x8e0118079002e 0x26c01183970109 0x100c478402380f2 0x5c011800b0022)) (q (w 0xea011c07700f2 0xdd400a8323004e 0x5c04780950796 0x1e2013c0790046) (w 0x66201dc023013a 0x284176834b05f2 0xec013836d002a 0x1e404d809500e2))) (q (q (w 0x561cb80170046 0x21455a808b00c9 0x2ffc22982e9043a 0x28400c802f05e6) (w 0x54007800b0022 0x5600b80790046 0x5600a807700f5 0x120200bc29905a5)) (q (w 0x11445440198012 0x8c1258ab48047 0x741c74027836e 0x2e7416982d70542) (w 0x1a0400b802704aa 0x8c100866d0d1e 0x22c200bc1b71152 0x1ac21f81d3033e)))) (q (q (q (w 0x9e0c6806e803b 0x59c0b280250119 0xbe077839a804b 0xee00583c31901) (w 0x10633686a71949 0x1bc15781a30441 0x20c0b3404580b2 0x1bac50287b2809b)) (q (w 0x392028c9090f56 0xf41ce805107a6 0x13400a873911f2 0x242028c015028e) (w 0x23e41518699196a 0x3c4b8873902ee 0x1b401e801500a2 0x1b7c01a839a80a3))) (q (q (w 0x11b200dc01b024a 0x1dc201ac01500c2 0x16642c87bb050a 0xb5a02dcdb105ad) (w 0xdc02d8059036e 0x291c378866d0d1e 0x2d2c1f589e8806f 0x196c6338a89070e)) (q (w 0x344202cc7390d86 0x10a4085815114a2 0xedc03a807f0096 0x111c0b383a705b2) (w 0xa4c02c8a2d114a 0xdc0fa806f0026 0x1a9c39c86c300d2 0x301c16b40598cda)))))) (q (q (q (q (q (w 0x19b434780590fe2 0xd41cd80dd01de 0x5400d806909da 0xa00dc00300a2) (w 0x6e00d80358092 0x260048069004d 0x28b41568a5118c9 0x23e45a0802112e2)) (q (w 0x16633686a70e72 0x6c240801313be 0x1fc1268cfe80b7 0xbfc6da874f07b6) (w 0x1fc43d98851156a 0x10bc1b7805b1056 0x1a9c39c86c3002a 0x24276866d0d1e))) (q (q (w 0x374077803680b7 0x9c0fa805302d6 0x9e004801500de 0x9c009802f00b1) (w 0x308200dc05b0036 0xd4400b874f0042 0x1fc4427885105fe 0x16c00d87b11096)) (q (w 0x2433686a7002a 0x5aa00bc0350006 0x5c00180ff082a 0x6e080839a802f) (w 0x1eb442180231081 0x6ac41e808903ea 0x19c46e883a8043 0x840b5807f00a6)))) (q (q (q (w 0x22ac178844700d6 0x17403180130c2e 0x84078883a8043 0x5402f804f0036) (w 0x386c414402180ba 0x1b0c414860d1076 0x1d4014835b0e72 0x8407e8aa302d6)) (q (w 0x5a010c01500be 0xb4051402392ce 0x3601c8bff001a 0x5ac042807f0721) (w 0xbb4178800d084a 0x13b400a81cd003a 0x14400b803f0042 0xe745a0400d8046))) (q (q (w 0x3b407b87e51076 0x340b2873911f2 0x5c01f80210046 0xd6c1c8400d80a2) (w 0x3f4551816b0052 0x5400b800d000e 0xc46638722800f 0xcdc39c89090d96)) (q (w 0x15c3d581911b76 0x44007800b0246 0x5e0088054801b 0x5a00cc0190005) (w 0x1c006800301fe 0xecc5f5401780a2 0xc8c00f8bc904a6 0x76009802b130e))))) (q (q (q (q (w 0x1fb43c080870ff1 0x4400e401f8fe2 0x3c39c86cb003e 0x102c16a401d8246) (w 0x27bc51684471436 0x3c006801d12e2 0x6400b80030246 0x360038051002a)) (q (w 0x1c08080110075 0x1b2c04f400d801a 0xfc006883b0e72 0x1e003800f0246) (w 0x1a006c05300dd 0x134012400780da 0x340224005800a 0x5e0098480801b))) (q (q (w 0x6340cd834b0085 0x1c54681650332 0x261c0af875a8033 0x6400a801d9392) (w 0x6843ab4017802e 0x5c11489c907a6 0x59200bc015000e 0x5e01a8017020a)) (q (w 0x74024805d0035 0x232c024807d1912 0x634051401b8202 0xe4200fc017010a) (w 0x5c00d801f151a 0x5c17c8015000e 0x5c0028014802f 0x4c17e8018800b)))) (q (q (q (w 0x5940758009001a 0x1c1ba81670066 0x400e4017802a 0x1a9c1a88323008e) (w 0x234029804b0cda 0x3ac004800d0026 0xdd40b3803302ca 0x1400b8015000e)) (q (w 0x87400e400180da 0x260078040800b 0x239c236871d0005 0xcb4276806d0012) (w 0x25c484400d801e 0x341c680138e46 0x2c003801506ca 0x3601f80010022))) (q (q (w 0x87400a803d0039 0x36000800f001a 0x4e008800b0025 0xa1c001838d11e1) (w 0x1c00080110016 0x16a404c80968007 0x2564196848f06e2 0x244c388e7080a)) (q (w 0x48c39c86cb00da 0x1c00a8003001e 0xe006803f0002 0xc01e800f0009) (w 0x72001c001002a 0x3c009831500da 0x54001803f007a 0x2))))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h28 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h80 h95 h96 h97 h103 h109 h119 h123 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2520326 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4051,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1039,Z2055,Z3117⟩,⟨Z329,Z1205,(R u45 Z2285 45),Z3543⟩,⟨(R u79 Z557 79),(R Z1446 u96 96),(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨Z830,(R (R Z1794 u97 97) u103 103),Z2778,Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4093,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1072,(R u34 Z2128 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z395,(R u57 Z1251 57),Z2341,Z3616⟩,⟨(R Z617 u80 80),(R Z1499 u95 95),(R (R Z2645 u119 119) u123 123),Z3864⟩,⟨(R u82 Z909 82),(R u98 Z1839 98),Z2871,Z3984⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4118 u43 43),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),(R Z2220 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),(R u63 Z2390 63),Z3684⟩,⟨Z695,Z1535,Z2681,Z3899⟩,⟨Z949,(R u34 Z1922 34),(R u57 Z2920 57),Z4008⟩⟩,⟨⟨⟨Z276,Z4145,Z276,Z276⟩,(R Z1176 u95 95),Z2258,Z3432⟩,⟨Z520,Z1381,(R (R Z2484 u80 80) u128 128),Z3773⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1735 98),Z2735,Z3922⟩,⟨(R u82 Z998 82),Z2014,Z3004,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1048,(R Z2060 u103 103),(R Z3121 u123 123)⟩,⟨(R u79 Z340 79),Z1215,(R (R u45 Z2299 45) u61 61),Z3574⟩,⟨Z572,(R (R Z1469 u31 31) u61 61),Z2598,Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2783,(R Z3950 u43 43)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4103 u43 43) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),(R u98 Z2152 98),Z3211⟩,⟨(R Z403 u80 80),Z1264,Z2345,Z3620⟩,⟨(R u45 Z628 45),(R u32 Z1503 32),Z2653,Z3874⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1854 45),(R (R Z2880 u55 55) u64 64),(R Z3993 u103 103)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4123 u43 43),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1130,Z2235,Z3327⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),(R u127 (R u79 Z2427 79) 127),Z3735⟩,⟨Z705,(R Z1548 u96 96),Z2696,Z3904⟩,⟨Z960,(R u98 Z1942 98),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4014⟩⟩,⟨⟨⟨Z287,Z4151,Z287,Z287⟩,(R (R Z1181 u95 95) u119 119),Z2265,Z3491⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),Z2488,Z3794⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u98 Z1740 98),(R Z2749 u119 119),(R Z3928 u103 103)⟩,⟨(R u82 Z1008 82),Z2019,(R Z3013 u121 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4061,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1057,(R u57 (R u45 Z2083 45) 57),(R u127 Z3154 127)⟩,⟨Z362,(R Z1229 u96 96),(R u45 Z2330 45),Z3589⟩,⟨Z600,Z1482,(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1813 34),Z2794,Z3955⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4108 u103 103),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1089 18),(R u98 Z2160 98),Z3222⟩,⟨(R u1 Z417 1),(R Z1286 u121 121),Z2370,Z3637⟩,⟨(R u79 Z646 79),(R u32 Z1513 32),Z2664,Z3881⟩,⟨Z925,(R u45 Z1872 45),Z2897,Z3999⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),Z2242,Z3335⟩,⟨Z492,Z1341,Z2453,Z3758⟩,⟨(R Z719 u80 80),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2706,Z3911⟩,⟨Z964,(R u98 Z1949 98),Z2965,Z4018⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4156,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1190 32),Z2269,Z3498⟩,⟨Z546,Z1429,(R (R Z2539 u97 97) u121 121),Z3803⟩,⟨Z790,Z1752,Z2755,Z3934⟩,⟨(R u82 Z1012 82),Z2026,Z3085,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4081 u43 43),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1065,Z2117,Z3194⟩,⟨Z383,(R u57 Z1239 57),(R u45 Z2336 45),Z3602⟩,⟨(R Z612 u80 80),(R Z1494 u95 95),(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R u82 Z902 82),(R u98 Z1828 98),Z2802,Z3960⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4113 u103 103),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1109 82),Z2205,(R Z3227 u128 128)⟩,⟨(R u65 Z437 65),(R u18 Z1306 18),(R Z2377 u109 109),Z3644⟩,⟨(R u79 Z656 79),Z1525,Z2673,Z3885⟩,⟨Z937,(R u34 Z1910 34),(R (R Z2907 u119 119) u128 128),Z4004⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4141,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1156,Z2254,Z3359⟩,⟨(R Z509 u66 66),(R (R Z1367 u31 31) u59 59),(R Z2460 u64 64),Z3762⟩,⟨(R Z723 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3916⟩,⟨(R u18 Z971 18),(R Z1983 u55 55),(R u57 Z2971 57),Z4025⟩⟩,⟨⟨⟨Z310,Z4161,Z310,Z310⟩,(R u32 Z1197 32),Z2273,Z3524⟩,⟨(R u79 Z551 79),(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z3813⟩,⟨(R u32 Z794 32),(R Z1770 u43 43),Z2762,Z3939⟩,⟨Z1027,Z2051,(R (R (R Z3096 u28 28) u59 59) u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4053 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,Z2056,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u79 Z331 79),Z1211,(R u45 Z2289 45),Z3546⟩,⟨Z558,Z1447,(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1795 u97 97) u103 103),Z2779,Z3945⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4095,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1074,(R u98 Z2145 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R Z400 u80 80),(R u57 Z1254 57),Z2342,Z3617⟩,⟨Z618,Z1500,(R (R Z2646 u119 119) u123 123),Z3866⟩,⟨(R u82 Z910 82),(R u98 Z1840 98),Z2872,Z3985⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4119 u43 43),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),(R Z2221 u123 123),Z3317⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u63 (R u45 Z2396 45) 63),Z3686⟩,⟨Z702,Z1536,Z2682,Z3900⟩,⟨Z950,(R u98 Z1932 98),(R u57 Z2921 57),Z4009⟩⟩,⟨⟨⟨Z277,Z4146,Z277,Z277⟩,(R (R Z1177 u95 95) u119 119),Z2259,Z3451⟩,⟨(R (R Z534 u15 15) u43 43),(R (R Z1389 u95 95) u123 123),(R (R Z2485 u80 80) u128 128),Z3774⟩,⟨(R (R u79 Z772 79) u80 80),(R u98 Z1736 98),Z2744,Z3923⟩,⟨(R u82 Z999 82),Z2016,Z3007,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4058,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1051,Z2064,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u79 Z343 79),Z1218,(R (R u45 Z2300 45) u61 61),Z3575⟩,⟨(R Z590 u28 28),(R (R Z1470 u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2787,Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4105 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R u98 Z2154 98),Z3212⟩,⟨(R Z404 u80 80),Z1267,Z2367,Z3632⟩,⟨(R u45 Z637 45),(R u32 Z1504 32),Z2654,Z3875⟩,⟨Z917,(R u45 Z1866 45),(R (R Z2881 u55 55) u64 64),(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4133,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1132,Z2236,Z3328⟩,⟨Z455,(R u82 Z1332 82),Z2435,Z3739⟩,⟨Z706,(R Z1552 u96 96),Z2697,(R Z3906 u103 103)⟩,⟨Z961,(R u98 Z1943 98),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4015⟩⟩,⟨⟨⟨Z288,Z4152,Z288,Z288⟩,Z1182,Z2266,Z3493⟩,⟨(R u79 Z543 79),Z1423,(R u57 Z2499 57),Z3795⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1742 98),(R Z2750 u119 119),(R Z3929 u43 43)⟩,⟨(R u82 Z1009 82),Z2020,(R Z3015 u121 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4063,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1058,Z2094,(R u127 Z3165 127)⟩,⟨Z369,(R Z1230 u96 96),(R u45 Z2331 45),Z3591⟩,⟨Z601,Z1490,Z2624,Z3847⟩,⟨(R u18 Z890 18),(R u34 Z1814 34),Z2795,Z3956⟩⟩,⟨⟨⟨Z172,(R Z4109 u103 103),Z172,Z172⟩,(R u18 Z1094 18),(R u98 Z2161 98),(R Z3224 u128 128)⟩,⟨(R u1 Z420 1),Z1288,Z2371,Z3639⟩,⟨(R u79 Z647 79),(R u32 Z1514 32),Z2665,Z3882⟩,⟨Z926,(R (R (R Z1900 u97 97) u103 103) u109 109),Z2898,Z4000⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),Z2250,Z3337⟩,⟨Z497,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2456 u64 64),Z3759⟩,⟨(R Z720 u80 80),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2710,Z3912⟩,⟨Z966,(R u98 Z1950 98),(R u57 Z2966 57),Z4020⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4157,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1191 32),Z2270,Z3505⟩,⟨Z547,Z1430,Z2541,Z3806⟩,⟨(R u32 Z791 32),Z1753,Z2756,Z3935⟩,⟨Z1021,Z2028,(R (R Z3092 u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1069,(R u34 Z2119 34),Z3197⟩,⟨Z386,(R u57 Z1242 57),(R u45 Z2337 45),Z3613⟩,⟨(R Z613 u80 80),(R Z1495 u95 95),(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨(R u82 Z903 82),(R u98 Z1836 98),Z2804,Z3981⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4115 u43 43),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),Z2211,(R Z3229 u128 128)⟩,⟨(R u65 Z440 65),(R u82 Z1316 82),(R Z2380 u109 109),Z3651⟩,⟨(R u79 Z658 79),Z1532,Z2678,Z3886⟩,⟨Z938,(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128),Z4005⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1158,Z2255,Z3392⟩,⟨(R Z510 u66 66),Z1369,Z2463,Z3763⟩,⟨(R u79 Z763 79),(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),Z3917⟩,⟨(R u18 Z974 18),(R Z1984 u55 55),(R u57 Z2972 57),Z4026⟩⟩,⟨⟨⟨Z316,Z4163,Z316,Z316⟩,(R u32 Z1199 32),Z2274,Z3536⟩,⟨Z554,(R Z1442 u96 96),(R u34 (R u18 Z2561 18) 34),Z3816⟩,⟨Z795,Z1780,Z2767,Z3941⟩,⟨Z1032,Z2052,Z3111,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4054 u43 43),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1044,Z2057,(R (R Z3119 u123 123) u128 128)⟩,⟨Z332,Z1212,(R u45 Z2294 45),Z3561⟩,⟨Z562,Z1452,Z2594,Z3829⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,Z2781,Z3947⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4099,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1075,(R u98 Z2148 98),Z3208⟩,⟨(R Z401 u80 80),Z1256,Z2343,Z3618⟩,⟨(R u45 Z625 45),(R u32 Z1501 32),Z2647,Z3868⟩,⟨(R u82 Z912 82),(R u98 Z1841 98),Z2875,Z3986⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4120 u43 43),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,(R Z2222 u123 123),Z3318⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),(R u127 Z2414 127),Z3688⟩,⟨Z703,Z1545,Z2690,Z3901⟩,⟨Z951,(R u98 Z1936 98),(R u57 Z2922 57),Z4010⟩⟩,⟨⟨⟨Z281,Z4149,Z281,Z281⟩,(R (R Z1179 u95 95) u119 119),Z2261,Z3488⟩,⟨(R u79 Z539 79),(R (R Z1390 u95 95) u123 123),(R (R Z2486 u80 80) u128 128),Z3787⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u98 Z1737 98),(R Z2747 u119 119),Z3924⟩,⟨(R u82 Z1000 82),Z2017,Z3010,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4059,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1052,(R u57 (R u45 Z2070 45) 57),(R Z3123 u128 128)⟩,⟨(R Z349 u103 103),Z1224,(R (R u45 Z2302 45) u61 61),Z3577⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),Z2788,Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4106 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),(R u98 Z2157 98),Z3220⟩,⟨(R Z405 u80 80),Z1273,Z2368,Z3633⟩,⟨(R u45 Z638 45),Z1510,Z2655,Z3879⟩,⟨Z922,(R u45 Z1867 45),(R (R Z2883 u55 55) u64 64),(R Z3995 u43 43)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4134,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1135,Z2240,Z3331⟩,⟨Z486,(R u82 Z1334 82),Z2446,Z3741⟩,⟨Z716,(R u32 Z1620 32),Z2699,(R Z3907 u43 43)⟩,⟨Z962,(R u98 Z1944 98),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4016⟩⟩,⟨⟨⟨Z289,Z4153,Z289,Z289⟩,(R u32 Z1184 32),Z2267,Z3495⟩,⟨(R u79 Z544 79),Z1424,Z2511,Z3799⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2752 u119 119),Z3931⟩,⟨(R u82 Z1010 82),Z2021,(R Z3016 u121 121),(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4064,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1063,(R (R (R Z2111 u97 97) u109 109) u121 121),(R (R Z3175 u109 109) u121 121)⟩,⟨Z372,(R Z1234 u96 96),(R u45 Z2332 45),Z3593⟩,⟨Z607,Z1491,Z2630,Z3849⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1826 98),Z2799,Z3957⟩⟩,⟨⟨⟨Z184,(R Z4110 u103 103),Z184,Z184⟩,(R u82 Z1103 82),(R u98 Z2163 98),(R Z3225 u128 128)⟩,⟨(R u1 Z421 1),(R u18 Z1293 18),Z2374,Z3641⟩,⟨Z650,(R u32 Z1515 32),Z2670,Z3883⟩,⟨Z934,Z1905,Z2901,Z4002⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4139,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),Z2252,Z3339⟩,⟨Z498,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2458 u64 64),Z3760⟩,⟨(R Z721 u80 80),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),Z3913⟩,⟨Z967,(R Z1979 u55 55),(R u57 Z2968 57),(R Z4022 u103 103)⟩⟩,⟨⟨⟨Z300,Z4158,Z300,Z300⟩,Z1192,Z2271,Z3517⟩,⟨Z548,Z1436,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z792,Z1765,Z2757,Z3936⟩,⟨Z1023,Z2029,(R (R (R Z3093 u28 28) u59 59) u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4088,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1070,(R u34 Z2122 34),(R (R Z3198 u61 61) u64 64)⟩,⟨Z389,(R u57 Z1245 57),(R u45 Z2338 45),Z3614⟩,⟨(R Z614 u80 80),(R Z1496 u95 95),(R Z2643 u119 119),Z3860⟩,⟨(R u82 Z906 82),(R u98 Z1837 98),Z2805,Z3982⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4116 u43 43),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R Z2217 u123 123),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z441 65),(R u82 Z1319 82),Z2382,Z3680⟩,⟨(R Z669 u109 109),Z1533,Z2679,Z3895⟩,⟨Z940,(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128),Z4006⟩⟩,⟨⟨⟨Z244,Z4143,Z244,Z244⟩,Z1161,Z2256,Z3422⟩,⟨Z512,Z1370,Z2472,Z3764⟩,⟨(R u79 Z765 79),(R u34 (R u1 Z1669 1) 34),Z2731,Z3918⟩,⟨(R u18 Z983 18),Z2011,Z2991,Z4027⟩⟩,⟨⟨⟨Z319,Z4164,Z319,Z319⟩,(R u32 Z1200 32),Z2275,Z3539⟩,⟨(R u79 Z555 79),(R Z1443 u96 96),(R u98 (R u82 Z2577 82) 98),Z3817⟩,⟨(R u32 Z796 32),Z1781,Z2768,Z3942⟩,⟨Z1037,Z2053,Z3112,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1046,(R Z2059 u103 103),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u79 Z334 79),Z1214,(R (R u45 Z2297 45) u61 61),Z3572⟩,⟨Z565,Z1464,Z2597,Z3830⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2782,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4101,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u98 Z2151 98),Z3209⟩,⟨Z402,Z1262,Z2344,Z3619⟩,⟨(R u45 Z627 45),(R u32 Z1502 32),Z2652,Z3873⟩,⟨(R u82 Z914 82),Z1852,Z2878,Z3991⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4122 u43 43),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2223,Z3325⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R u127 (R u79 Z2418 79) 127),Z3733⟩,⟨Z704,Z1546,Z2691,Z3902⟩,⟨Z952,(R u98 Z1937 98),(R u57 Z2932 57),Z4013⟩⟩,⟨⟨⟨Z282,Z4150,Z282,Z282⟩,(R (R Z1180 u95 95) u119 119),Z2262,Z3489⟩,⟨Z541,(R (R Z1392 u95 95) u123 123),(R (R Z2487 u80 80) u128 128),Z3789⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u98 Z1739 98),(R Z2748 u119 119),Z3926⟩,⟨(R u82 Z1007 82),Z2018,(R Z3012 u121 121),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,(R u57 Z2074 57),(R u127 Z3152 127)⟩,⟨Z353,Z1227,Z2329,Z3579⟩,⟨Z595,(R (R Z1473 u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2793,Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4107 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),(R u98 Z2158 98),Z3221⟩,⟨Z406,(R Z1285 u121 121),Z2369,Z3635⟩,⟨(R u79 Z645 79),(R u32 Z1512 32),Z2656,Z3880⟩,⟨Z924,Z1868,(R (R Z2884 u55 55) u64 64),(R Z3996 u43 43)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4135,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1141,Z2241,Z3333⟩,⟨Z491,Z1337,Z2448,Z3756⟩,⟨(R Z718 u80 80),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2700,Z3909⟩,⟨Z963,(R u98 Z1948 98),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4017⟩⟩,⟨⟨⟨Z293,Z4154,Z293,Z293⟩,(R u32 Z1187 32),Z2268,Z3496⟩,⟨(R u79 Z545 79),Z1428,(R (R Z2538 u97 97) u121 121),Z3800⟩,⟨(R u32 Z789 32),Z1746,Z2753,Z3933⟩,⟨(R u82 Z1011 82),Z2025,Z3071,(R Z4039 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4079 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1064,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3177⟩,⟨Z378,Z1235,(R u45 Z2333 45),Z3596⟩,⟨Z611,Z1493,Z2636,Z3854⟩,⟨(R u82 Z901 82),(R u98 Z1827 98),Z2801,Z3959⟩⟩,⟨⟨⟨Z185,(R Z4112 u103 103),Z185,Z185⟩,(R u82 Z1107 82),Z2166,(R Z3226 u128 128)⟩,⟨(R u65 Z434 65),(R u18 Z1297 18),Z2375,Z3642⟩,⟨Z652,(R u32 Z1516 32),Z2671,Z3884⟩,⟨Z935,(R u34 Z1906 34),(R (R Z2906 u119 119) u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4140,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),Z2253,Z3341⟩,⟨Z504,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2459 u64 64),Z3761⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3914⟩,⟨Z970,(R Z1982 u55 55),(R u57 Z2969 57),(R Z4023 u43 43)⟩⟩,⟨⟨⟨Z307,Z4160,Z307,Z307⟩,(R u32 Z1196 32),Z2272,Z3521⟩,⟨(R u79 Z550 79),Z1440,(R u34 (R u18 Z2557 18) 34),Z3810⟩,⟨(R u32 Z793 32),(R Z1768 u43 43),Z2761,Z3938⟩,⟨Z1025,Z2031,(R (R (R Z3094 u28 28) u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4091,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1071,(R u34 Z2125 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z391,(R u57 Z1248 57),(R u45 Z2339 45),Z3615⟩,⟨(R Z616 u80 80),(R Z1497 u95 95),(R Z2644 u123 123),Z3861⟩,⟨(R u82 Z907 82),(R u98 Z1838 98),Z2859,Z3983⟩⟩,⟨⟨⟨Z194,(R Z4117 u43 43),Z194,Z194⟩,(R u82 Z1115 82),(R Z2219 u123 123),(R u127 Z3255 127)⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),(R u63 (R u45 Z2385 45) 63),Z3683⟩,⟨Z671,Z1534,Z2680,Z3896⟩,⟨Z948,(R u34 Z1917 34),(R Z2911 u128 128),Z4007⟩⟩,⟨⟨⟨Z275,Z4144,Z275,Z275⟩,Z1167,Z2257,Z3428⟩,⟨Z515,Z1375,(R Z2482 u128 128),Z3765⟩,⟨(R u79 Z768 79),(R u34 (R Z1729 u2 2) 34),Z2733,Z3921⟩,⟨(R u82 Z997 82),Z2013,Z3003,Z4028⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4167,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u32 Z1202 32),(R u45 Z2281 45),Z3540⟩,⟨(R u79 Z556 79),(R Z1445 u96 96),(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u32 Z797 32),Z1792,Z2776,Z3943⟩,⟨Z1038,Z2054,Z3113,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
