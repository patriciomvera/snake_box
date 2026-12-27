import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2084002 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342595) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 53331750363153) (lf 134706483716307)) (node (lf 3154255887) (lf 6863008549520194945170) (lf 53332287348821) (lf 1139544861982818492)) (node (lf 3691192343) (lf 33539064422427) (lf 139103053717661) (lf 3252619)) (node (lf 8117288054694580748428) (lf 5973352521) (lf 131957033582792) (lf 15033172003))) (node (node (node (lf 9597689991) (lf 131956428636256) (lf 9597689991) (lf 9597689991)) (lf 26941189349391) (lf 5839151123) (lf 112434528969722038816768052)) (node (lf 360314359609671692) (lf 12685058227) (lf 103972048106303450790821912) (lf 3227941)) (node (lf 118209782145159) (lf 68723570860085) (lf 15101304993) (lf 128652524994576)) (node (lf 319523) (lf 630859) (lf 1062978719843958954) (lf 102266258800686))) (node (node (node (lf 109960827576454) (lf 133056611369066) (lf 109960827576454) (lf 109960827576454)) (lf 62125695688721) (lf 7852499029) (lf 2039929)) (node (lf 1204243) (lf 30790016876566) (lf 136903761928345) (lf 3178821)) (node (lf 7969822190145161560200) (lf 35738154893360) (lf 893029) (lf 126454038577176)) (node (lf 56628003282983) (lf 7315496973) (lf 139104127639757) (lf 123157516910646))) (node (node (lf 13624270987) (lf 63225878470707) (lf 48934106488855) (lf 1121530463204868280)) (node (lf 14161240211) (lf 35737953542169) (lf 6510321693) (lf 3309923)) (node (lf 102265051635850) (lf 5839069255) (lf 127008761233574) (lf 126454307012636)) (node (lf 7046766631) (lf 5033746447) (lf 132507057856689) (lf 133053390143546)))) (node (node (node (node (lf 1204363) (lf 16912449603) (lf 1204363) (lf 1204363)) (lf 837765199679471754) (lf 132505178579089) (lf 134156727894226)) (node (lf 122891) (lf 8929061901273685835922) (lf 66526963769431) (lf 3227907)) (node (lf 3691175955) (lf 32989308600346) (lf 1135030266232471708) (lf 85771570872336)) (node (lf 1812127759) (lf 14027399367) (lf 59930565173323) (lf 15436374118))) (node (node (node (lf 10134610055) (lf 15435874405) (lf 10134610055) (lf 10134610055)) (lf 26391433494542) (lf 133605092925651) (lf 136905641320661)) (node (lf 88520417992841) (lf 12416622741) (lf 123709622509769) (lf 3309863)) (node (lf 963870386017198214) (lf 35738221912093) (lf 1013430876934635680) (lf 138548129792016)) (node (lf 1368227) (lf 7181262859) (lf 62129722712141) (lf 123156980039726))) (node (node (node (lf 1812062219) (lf 136355548954736) (lf 1812062219) (lf 1812062219)) (lf 62126769446953) (lf 16443416787) (lf 66527500640313)) (node (lf 5570224147) (lf 100617327796375) (lf 6241804363) (lf 3293509)) (node (lf 3959660571) (lf 581699) (lf 57181517660230) (lf 136349643374616)) (node (lf 56628003266567) (lf 15906480331) (lf 138554371817676) (lf 131953610063926))) (node (node (lf 7453250302387237781643) (lf 92487031301390908245950482) (lf 48384350666774) (lf 68727329235005)) (node (lf 10182981059645553156114) (lf 66524816023577) (lf 8389369885) (lf 3228009)) (node (lf 414364153013288980) (lf 5839052807) (lf 62129454243881) (lf 136349911810076)) (node (lf 7046897705) (lf 4966629390) (lf 132506990739632) (lf 14362001472)))) (node (node (node (node (lf 1105927) (lf 128657222615126) (lf 1105927) (lf 1105927)) (lf 4094009387) (lf 132506252353681) (lf 2007157)) (node (lf 3154239495) (lf 7852171315) (lf 66526426882073) (lf 3350935)) (node (lf 5838921751) (lf 103366643826842) (lf 1843297) (lf 100065222246416)) (node (lf 180238) (lf 14564335817) (lf 59380809154602) (lf 16107462768))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 96768768688270) (lf 133055135768722) (lf 134706483601589)) (node (lf 114908697043081) (lf 16443154581) (lf 119311441666201) (lf 3309867)) (node (lf 396347555212083220) (lf 103916399665309) (lf 106994141352965631956762658) (lf 95667712540696)) (node (lf 827433) (lf 15705137290) (lf 68727060930637) (lf 131953073193006))) (node (node (node (lf 5033385995) (lf 138555109113976) (lf 5033385995) (lf 5033385995)) (lf 132503030849681) (lf 14564368533) (lf 66527433523256)) (node (lf 10134659219) (lf 100617260679318) (lf 6174687306) (lf 3342663)) (node (lf 221195) (lf 827465) (lf 128108608643271) (lf 95667980976156)) (node (lf 127005338427527) (lf 14027432077) (lf 62129722695729) (lf 12482773050))) (node (node (lf 86321394720907) (lf 133602945179827) (lf 119311441748119) (lf 68727262117948)) (node (lf 99516339658901) (lf 136901614297241) (lf 53332555702301) (lf 3244397)) (node (lf 86322065875085) (lf 127008023044231) (lf 66528037642281) (lf 12214255651)) (node (lf 58827831877675) (lf 5436448785) (lf 1990771) (lf 15704342592)))) (node (node (node (node (lf 2617368583) (lf 138552827412566) (lf 2617368583) (lf 2617368583)) (lf 7315365933) (lf 5839167571) (lf 68727329415253)) (node (lf 79174434898054) (lf 4094074901) (lf 66526963769417) (lf 3277077)) (node (lf 100615582834823) (lf 35738222026805) (lf 6510313552) (lf 117657408552976)) (node (lf 123705863938193) (lf 14564270217) (lf 130307900137643) (lf 16644333688))) (node (node (node (lf 9740205152083657170950) (lf 133056342933606) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 35737416622125) (lf 6241820755) (lf 139104664330421)) (node (lf 7674638247921714299016) (lf 31339772698647) (lf 136903762026649) (lf 3277107)) (node (lf 7969714099905612644488) (lf 103916332548252) (lf 133056343859362) (lf 10201096216)) (node (lf 1482915) (lf 7315497035) (lf 110016824868412175078228012) (lf 102266795671606))) (node (node (lf 11476770955) (lf 1466419) (lf 9003002018649834406036) (lf 136905574121688)) (node (lf 10403111059) (lf 35737953558553) (lf 1810525) (lf 3178845)) (node (lf 102814874558611) (lf 1745097) (lf 127558852821190) (lf 10469531676)) (node (lf 1035923583015338118) (lf 8707854109071898132620) (lf 62129655578672) (lf 12483076154))) (node (node (lf 1171471) (lf 102816619585683) (lf 14430134423) (lf 139104597410012)) (node (lf 954862087519248530) (lf 136351858458776) (lf 123709890928797) (lf 3178869)) (node (lf 121508719763613) (lf 1646665) (lf 132506789404873) (lf 524323)) (node (lf 58827831861259) (lf 6510223377) (lf 63779392733266) (lf 16912449600))))) (node (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 62128917192721) (lf 134706483716275)) (node (lf 139279) (lf 8929061901273753084066) (lf 66526426882133) (lf 3162371)) (node (lf 5838675991) (lf 32439015923739) (lf 139103053652125) (lf 3187075)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 136355080093896) (lf 15033720928))) (node (node (node (lf 10134560903) (lf 133055940280416) (lf 10134560903) (lf 10134560903)) (lf 26941189316623) (lf 63227757748243) (lf 112434676543674628493180980)) (node (lf 360314359609671688) (lf 12148170901) (lf 123709622509781) (lf 3260709)) (node (lf 819738705199775878) (lf 68723570860061) (lf 15101272273) (lf 131951059927056)) (node (lf 352291) (lf 7181279307) (lf 129207784521898) (lf 11677466670))) (node (node (node (lf 109961364447366) (lf 136355146301546) (lf 109961364447366) (lf 109961364447366)) (lf 35737416605713) (lf 7852433429) (lf 66528306077785)) (node (lf 1812111379) (lf 30239925518358) (lf 9150593986187843240136) (lf 3195205)) (node (lf 1269787) (lf 4362567736) (lf 958565) (lf 128653061865496)) (node (lf 56628540153895) (lf 3984911095072614334476) (lf 139104396091597) (lf 12214640694))) (node (node (lf 11476885643) (lf 63225610002451) (lf 47834326425623) (lf 2072701)) (node (lf 14161436819) (lf 66524816023605) (lf 8389369941) (lf 3342691)) (node (lf 102264984453258) (lf 6912811079) (lf 1908841) (lf 128653330300956)) (node (lf 3825606697) (lf 5369315398) (lf 132507057660081) (lf 136351925076026)))) (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (lf 1053937981793255562) (lf 132506252353737) (lf 134156727894194)) (node (lf 3154239499) (lf 1482805) (lf 53332287348761) (lf 3260675)) (node (lf 5838659603) (lf 32438948806682) (lf 1135030266232406172) (lf 9663963152)) (node (lf 1745010702) (lf 14564270279) (lf 59930565173291) (lf 15704342563))) (node (node (node (lf 11208351879) (lf 15704342629) (lf 11208351879) (lf 11208351879)) (lf 25841342136334) (lf 118211795902611) (lf 136905641320629)) (node (lf 114908697059465) (lf 16443187381) (lf 136904298930391) (lf 3326247)) (node (lf 963870385950048390) (lf 68723839311917) (lf 1859683) (lf 85772107743256)) (node (lf 1400995) (lf 7181262859) (lf 62129722712109) (lf 11677769774))) (node (node (node (lf 2885804043) (lf 138554572243056) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 14295916693) (lf 66528238960728)) (node (lf 3422773267) (lf 101167352135846) (lf 6241804315) (lf 3342661)) (node (lf 3959644179) (lf 614467) (lf 57181517660198) (lf 138548666662936)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 138554573168844) (lf 133053121708086))) (node (node (lf 1155085) (lf 92487031319405306755432466) (lf 47834259308566) (lf 68726792364093)) (node (lf 86321931657363) (lf 66524279021593) (lf 68725987057749) (lf 3260777)) (node (lf 414364153013288972) (lf 6912794631) (lf 66527500755017) (lf 138548935098396)) (node (lf 1400875) (lf 1712209) (lf 132506990543024) (lf 15033172032)))) (node (node (node (node (lf 1006706695) (lf 131955757547606) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 1008921229187940496) (lf 68727597867123)) (node (lf 385039) (lf 4094107701) (lf 66526963769429) (lf 3326217)) (node (lf 84023517546404981246148614) (lf 103366643761306) (lf 53332555800657) (lf 102264245534736)) (node (lf 1745010702) (lf 15638077641) (lf 58830449360938) (lf 16241279011))) (node (node (node (lf 13356032135) (lf 16912449637) (lf 13356032135) (lf 13356032135)) (lf 96768768655502) (lf 133055269986450) (lf 139104933028053)) (node (lf 97317584773257) (lf 1499191) (lf 136903762043033) (lf 3178801)) (node (lf 396347555212083208) (lf 139100906021045) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 827437) (lf 1679437) (lf 68727060930605) (lf 133052584837166))) (node (node (lf 5033517067) (lf 11879694480) (lf 16443482325) (lf 136905641238745)) (node (lf 10403094675) (lf 1515577) (lf 6174687258) (lf 3162451)) (node (lf 483355) (lf 827469) (lf 128108608643239) (lf 100066027552796)) (node (lf 127005875298439) (lf 15906611405) (lf 62129722499121) (lf 12482797626))) (node (node (lf 112710479126669) (lf 102816485367955) (lf 14564384967) (lf 68726725247036)) (node (lf 117108525703317) (lf 136901614280857) (lf 68725987057693) (lf 3309933)) (node (lf 121506572230805) (lf 126458200129735) (lf 108807456308923179341512744) (lf 12215148598)) (node (lf 32438747488267) (lf 6510223433) (lf 64329148555347) (lf 16107044928)))) (node (node (node (node (lf 4764852231) (lf 15033213024) (lf 4764852231) (lf 4764852231)) (lf 7315234829) (lf 63227757764691) (lf 68727329415221)) (node (lf 95667109314694) (lf 7852236853) (lf 53332287234073) (lf 3211543)) (node (lf 118207768879239) (lf 35738222026797) (lf 6510280784) (lf 123154966773776)) (node (lf 123705863905425) (lf 15638012041) (lf 129758144512202) (lf 16912449571))) (node (node (node (lf 84122371432583) (lf 136354877866086) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622121) (lf 7852433491) (lf 1117027414004367540)) (node (lf 7674638256168252850316) (lf 30239992635415) (lf 136904298930377) (lf 3309875)) (node (lf 7969822190145161576596) (lf 138551150198964) (lf 133056612294818) (lf 117657945423896)) (node (lf 1474722) (lf 6241787981) (lf 110016824881924623227781164) (lf 12214337590))) (node (node (lf 13624254603) (lf 32439284441139) (lf 1761367) (lf 136905574121656)) (node (lf 12013723795) (lf 66524816023607) (lf 6510321749) (lf 3318163)) (node (lf 102814874558603) (lf 1745101) (lf 127558852821158) (lf 117658213859356)) (node (lf 1035927981061849222) (lf 5436432455) (lf 62129655382064) (lf 126456320278586))) (node (node (lf 1140973579) (lf 133603213631667) (lf 14430036119) (lf 139104597409980)) (node (lf 1237015) (lf 1531963) (lf 139103322218701) (lf 3277173)) (node (lf 121506572181645) (lf 5436416071) (lf 136904835915977) (lf 1335360)) (node (lf 90067113590792198824411146) (lf 7583965201) (lf 63779392733234) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 132506252353741) (lf 134706483585203)) (node (lf 3154255887) (lf 8929043885775664726162) (lf 48934106603545) (lf 3187075)) (node (lf 47830433718279) (lf 32989308665898) (lf 1135030266232471756) (lf 3219847)) (node (lf 8117414155484147122316) (lf 7047159881) (lf 136355549880520) (lf 827427))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 26391433527334) (lf 7718199315) (lf 112434676557187076642734132)) (node (lf 79724190736521) (lf 16443154611) (lf 136903762043093) (lf 3309861)) (node (lf 963853893275631750) (lf 35738221977629) (lf 15101272225) (lf 133050571571216)) (node (lf 417827) (lf 876619) (lf 1941613) (lf 11677491246))) (node (node (node (lf 1138699) (lf 138554169589866) (lf 1138699) (lf 1138699)) (lf 62126769446957) (lf 14564368595) (lf 66528306077753)) (node (lf 1812127763) (lf 101717107957911) (lf 8265118743802991411352) (lf 3227973)) (node (lf 3959660571) (lf 4362567728) (lf 1892455) (lf 131951596797976)) (node (lf 30239724199943) (lf 14027432139) (lf 138554573168874) (lf 126456051843126))) (node (node (lf 13624369291) (lf 63225878437907) (lf 48384350765126) (lf 68727329366109)) (node (lf 7748434236364146507923) (lf 35737953443865) (lf 6241820701) (lf 3178857)) (node (lf 1286173) (lf 56630687899719) (lf 66528037642343) (lf 131951865233436)) (node (lf 3288670217) (lf 5369315342) (lf 132506789224625) (lf 138550948364346)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 1053944578863022218) (lf 123709085524113) (lf 134156727763122)) (node (lf 3154239495) (lf 3825639475) (lf 66526426882121) (lf 3293443)) (node (lf 3691175943) (lf 103916399648939) (lf 1843415) (lf 10939924496)) (node (lf 213014) (lf 15638012103) (lf 59380809351242) (lf 15704809578))) (node (node (node (lf 13355835527) (lf 16107044965) (lf 13355835527) (lf 13355835527)) (lf 97318524510375) (lf 133605092909203) (lf 139104664576213)) (node (lf 114910844559503) (lf 12685058197) (lf 123709622509721) (lf 3162411)) (node (lf 1253401) (lf 68723839311901) (lf 63229100089443) (lf 10200834072)) (node (lf 1466531) (lf 129206375243915) (lf 68726792478797) (lf 126455514972206))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 91882494582086001678942224) (lf 14832836821) (lf 66528238960696)) (node (lf 5570256915) (lf 101167352135830) (lf 6241738779) (lf 3162439)) (node (lf 221203) (lf 680003) (lf 57181517430822) (lf 10469269532)) (node (lf 100617059360903) (lf 14832771277) (lf 1974385) (lf 136351656640566))) (node (node (lf 9887652997286160605194) (lf 102816619602099) (lf 14564384979) (lf 68727262249052)) (node (lf 99516071190675) (lf 101717107974297) (lf 53332555767837) (lf 3342697)) (node (lf 103914654638235) (lf 98531217821732469624815622) (lf 66527500754985) (lf 11677319203)) (node (lf 32438747504683) (lf 6510223437) (lf 132506722107568) (lf 827456)))) (node (node (node (node (lf 4764803079) (lf 133055269191766) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 1080978823225868432) (lf 66528306159701)) (node (lf 96216999387275) (lf 3825639445) (lf 53332287332377) (lf 3244301)) (node (lf 100615582834835) (lf 102816283967642) (lf 53332488683600) (lf 9664200720)) (node (lf 88521223381137) (lf 14027399305) (lf 130307900334283) (lf 16241680498))) (node (node (node (lf 7305658333200028598407) (lf 128658296356966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218677297294) (lf 1744981) (lf 139104933028021)) (node (lf 114910844559497) (lf 31339772796967) (lf 136904298930389) (lf 3211569)) (node (lf 119307280490633) (lf 139100906021021) (lf 133606435250403) (lf 102264782405656)) (node (lf 827445) (lf 5436448843) (lf 68726792233005) (lf 136351119769646))) (node (node (lf 9597722763) (lf 16107577518) (lf 14832803989) (lf 136905641238713)) (node (lf 12013707411) (lf 35737953558581) (lf 6174621722) (lf 3277139)) (node (lf 3959644179) (lf 11953940565911115726914) (lf 128108608413863) (lf 102265050841116)) (node (lf 819750800901554310) (lf 14832738445) (lf 62129454063665) (lf 117660227125306))) (node (node (lf 112159850864778) (lf 133603213615283) (lf 14564384919) (lf 139104664527069)) (node (lf 117110136316053) (lf 101717040857240) (lf 105181121531399715324264476) (lf 3342701)) (node (lf 121506572230797) (lf 117661167575174) (lf 108807751488355205353373736) (lf 12482723875)) (node (lf 58827831894059) (lf 7583965257) (lf 64329148555315) (lf 16241279040)))) (node (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 7718215763) (lf 68727597867093)) (node (lf 1187857) (lf 7852171285) (lf 66526963769369) (lf 3178789)) (node (lf 118209782161559) (lf 35738222026781) (lf 15101305049) (lf 9664503824)) (node (lf 123156108116112) (lf 8560262142083443769480) (lf 129758144512170) (lf 16912769148))) (node (node (node (lf 110511187370119) (lf 138553901154406) (lf 110511187370119) (lf 110511187370119)) (lf 35737416622097) (lf 6241853525) (lf 1135041812513849524)) (node (lf 7674638256168252850312) (lf 30790016974886) (lf 123709622395033) (lf 3277117)) (node (lf 7969822186296669536392) (lf 138551150149788) (lf 827491) (lf 123155503644696)) (node (lf 1368103) (lf 7315529805) (lf 139104396091627) (lf 12214362166))) (node (node (lf 10403045515) (lf 63225878454323) (lf 48934106587207) (lf 136905573990584)) (node (lf 14161207443) (lf 66524279136297) (lf 6510321741) (lf 3162467)) (node (lf 85772310036618) (lf 14228750536) (lf 1044962122311188646) (lf 123155772080156)) (node (lf 3288670247) (lf 5436432399) (lf 62129386946608) (lf 128655343566906))) (node (node (lf 1140973575) (lf 133602945163411) (lf 972895731106496662) (lf 139104597278908)) (node (lf 1677910035) (lf 33539064487979) (lf 123709890863261) (lf 3309941)) (node (lf 121508719730829) (lf 5973286983) (lf 136905372803273) (lf 14362001443)) (node (lf 90068884478223274941366282) (lf 62128917192781) (lf 63779392602162) (lf 15033172035))))) (node (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 123709085556881) (lf 133605898215603)) (node (lf 3154239499) (lf 8929061900174174208146) (lf 53332287348809) (lf 3195139)) (node (lf 47832447000599) (lf 32989308665882) (lf 1008927826794610844) (lf 83572547584016)) (node (lf 8117414157133615890572) (lf 5973286921) (lf 1925227) (lf 15435874339))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 26391433527310) (lf 102158438002440724053245970) (lf 139104933028083)) (node (lf 114908697059469) (lf 12685090997) (lf 119311441764505) (lf 3326245)) (node (lf 963870386017198226) (lf 68723839311925) (lf 15101206689) (lf 136349106503696)) (node (lf 811043) (lf 614411) (lf 68727060930667) (lf 117659421818926))) (node (node (node (lf 1006739467) (lf 133057014022256) (lf 1006739467) (lf 1006739467)) (lf 35737416572945) (lf 14832804051) (lf 66528305946681)) (node (lf 3422740499) (lf 101717107859607) (lf 9150593986187708924056) (lf 3260741)) (node (lf 237595) (lf 4362534960) (lf 57731273482311) (lf 133051108442136)) (node (lf 56628540203047) (lf 14832738507) (lf 131957302051020) (lf 128655075131446))) (node (node (lf 13624500363) (lf 92484965266054652776169490) (lf 48384350765078) (lf 68727329366077)) (node (lf 10182981059645284720658) (lf 66524816023593) (lf 8389369933) (lf 3211625)) (node (lf 51131384569883) (lf 6912925767) (lf 62129454243913) (lf 133051376877596)) (node (lf 7046832169) (lf 5369282574) (lf 132506990739664) (lf 548928)))) (node (node (node (node (lf 89070240874630) (lf 126458199326806) (lf 89070240874630) (lf 89070240874630)) (lf 3288703019) (lf 132505178546321) (lf 133605831098546)) (node (lf 122887) (lf 4094074931) (lf 48934106505241) (lf 3326211)) (node (lf 5838659591) (lf 103366643826858) (lf 1835222) (lf 95667175669776)) (node (lf 213006) (lf 13490512009) (lf 59380809351210) (lf 16107044899))) (node (node (node (lf 11208417415) (lf 16241279077) (lf 11208417415) (lf 11208417415)) (lf 96768768688294) (lf 117661972979858) (lf 139104664576181)) (node (lf 97316510998665) (lf 16443220149) (lf 136903762043081) (lf 3244331)) (node (lf 48932092846103) (lf 95509714816837451367415836) (lf 106993846205060452603936802) (lf 10939990040)) (node (lf 1859747) (lf 13691871370) (lf 68726792478765) (lf 128654538260526))) (node (node (node (lf 2885902347) (lf 138554706460786) (lf 2885902347) (lf 2885902347)) (lf 91882494649641645356941328) (lf 16443449557) (lf 66528238829624)) (node (lf 5570453523) (lf 101167352037526) (lf 5570650139) (lf 3211591)) (node (lf 3959644171) (lf 811075) (lf 56631426072614) (lf 10940022812)) (node (lf 127005875364007) (lf 15906513101) (lf 62129722695761) (lf 138550679928886))) (node (node (lf 9887797121270329483274) (lf 100617462112403) (lf 119311441748167) (lf 68727262249020)) (node (lf 99516339626131) (lf 136901614297269) (lf 68725987057741) (lf 3178861)) (node (lf 121506840682651) (lf 127008023060679) (lf 66528037642313) (lf 11678277678)) (node (lf 58827026571307) (lf 7583965261) (lf 1085497268139327664) (lf 15435874368)))) (node (node (node (node (lf 1543626759) (lf 136353804124246) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 1728595) (lf 66528306159669)) (node (lf 96216999387271) (lf 7852204085) (lf 66526426865689) (lf 3227925)) (node (lf 118207768879251) (lf 1548349) (lf 6510313560) (lf 9664225296)) (node (lf 123705863938201) (lf 15638143177) (lf 130307900334251) (lf 16643981347))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 5973385299) (lf 136905641074869)) (node (lf 7674566190327676371080) (lf 31339772796951) (lf 123709622493337) (lf 3162419)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 128658297348258) (lf 10201071640)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 110016382146554406048989228) (lf 138550143057966))) (node (node (lf 10403029131) (lf 16107577488) (lf 16443416725) (lf 136905641107641)) (node (lf 14161191059) (lf 35737953558569) (lf 5503533082) (lf 3211609)) (node (lf 3959644171) (lf 1679561) (lf 127008828350631) (lf 10469507100)) (node (lf 1035927981531652258) (lf 15906480269) (lf 62129655578704) (lf 123157785346106))) (node (node (lf 112160656171146) (lf 133602810945683) (lf 14430134471) (lf 139104664527037)) (node (lf 117110136348821) (lf 136351858475188) (lf 139103322218709) (lf 3285391)) (node (lf 121508719730843) (lf 126457260597382) (lf 136905372803303) (lf 12483584058)) (node (lf 58827026554891) (lf 7584096337) (lf 63228563054643) (lf 16643981376)))) (node (node (node (node (lf 4764917767) (lf 128657893703776) (lf 4764917767) (lf 4764917767)) (lf 26941189349415) (lf 7718232147) (lf 68727597867061)) (node (lf 26939175854093) (lf 12416622771) (lf 66526426767385) (lf 3195173)) (node (lf 118209782145171) (lf 68723839311931) (lf 15101305041) (lf 126453501706256)) (node (lf 123156108083344) (lf 1663051) (lf 129758144315562) (lf 100067235512366))) (node (node (node (lf 110511187435657) (lf 131957099724906) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 7852466261) (lf 1135043461982617780)) (node (lf 7674638256168252833928) (lf 30790016974870) (lf 136904298930329) (lf 3350935)) (node (lf 7969822190145161576584) (lf 35738222010417) (lf 860261) (lf 10201374744)) (node (lf 30239724216359) (lf 7315628109) (lf 132507057873101) (lf 117659958689846))) (node (node (lf 11476787339) (lf 32439284424723) (lf 48934106587159) (lf 136904768684216)) (node (lf 12013756563) (lf 66524279136281) (lf 8389402717) (lf 3260771)) (node (lf 102265051635858) (lf 1630279) (lf 127558852591782) (lf 10469810204)) (node (lf 3825541159) (lf 5436399631) (lf 132507057856721) (lf 131953878499386))) (node (node (lf 1140973575) (lf 133603213598867) (lf 1777753) (lf 139104060407996)) (node (lf 1677910023) (lf 33539064487963) (lf 139103322218653) (lf 3342709)) (node (lf 6936696433977169445004) (lf 7047028807) (lf 1117024664621465800) (lf 14362632278)) (node (lf 90068884532266470469812234) (lf 62128917192777) (lf 63228495937586) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x906120824b0f45 0x904387823f0e29 0x214e1fb83e28483 0x21561a4834f0a91) (w 0x177242bc39106b9 0x159441248598482 0x12743a2485b903a 0x63242ec8491042)) (q (w 0x364188485f82a6 0x218e0a1831090c3 0xd72432c5350ab1 0x159432548678962) (w 0x1b2436d86a490d3 0xb32435c355036e 0x54c0c7486d85a6 0x1b1438086f090df))) (q (q (w 0x8d22dcc3550b72 0x7ac18948718406 0x4640e682ce90e7 0x21de13d830e90eb) (w 0x1d9243cc23f068d 0x3ec166487b89c2 0x21fe2b2885890fb 0x1772440c1f5044d)) (q (w 0xd1c28d88838c92 0x6b413f800e910b 0x1a7438186b6910f 0xaf2134c1b704d2) (w 0xc7c1a046b785b6 0x222e155863e9113 0xc8630f83210cdd 0x642446c31710c5)))) (q (q (q (w 0xa7c140488f8202 0x224e18f83429123 0x1a5a44ac5bd0bcd 0x156a34bc6950e02) (w 0x1eec3f78577039e 0x225e3fb87f30f46 0x197a44cc4b30cbd 0x189c306489b897e)) (q (w 0x1fe419a87d0913b 0x228619a8310913f 0x3a451c77f001d 0x3a452c15902b6) (w 0x1e0c007477b8ef6 0x1dde3bb800e8f07 0x229e27d84f706b9 0x8ba433c4a710cd))) (q (q (w 0x240af48a9839e 0x964183415f82c2 0x1dce3b9800e82c3 0x1fa43df82db102d) (w 0x22b60e782d09157 0x2092457c4b30cb9 0x22c63e087eb05b6 0x6ea459c2f10599)) (q (w 0x1b041aa477f8efe 0x1e763ce81ba916b 0x1a460db86910d4d 0x1972353c05d0469) (w 0x18c18748b78c4e 0xb4245dc3111173 0x8ba45ec1a9035a 0x80c2cf48bf8406))))) (q (q (q (q (w 0x230e313860a9183 0x212a462c5350b39 0x1962463c83d0aee 0x15dc40748c98c4e) (w 0x73c2af48cb9026 0x233e0e78234919b 0x234618f831d0ed5 0x1f82469c32d0689)) (q (w 0x1fca46ac767063a 0x1fd246bc7f70aca 0xcb43db48d9883e 0x15942a648db8ea2) (w 0x804353831291bb 0x237e3b7800e8d4f 0x3e245ec8bd001d 0x34e069845502e6))) (q (q (w 0x3e222ac52d103d 0x51c3ae48e18546 0x2396100823091c7 0x160a0ecc1a903b1) (w 0x239e2f585e90726 0x23a608a82790599 0x23ae1c883970bd9 0x23b6032859f0a75)) (q (w 0x23be3d384890f69 0x23c63ae84e9104d 0xd1a479c3cf0b95 0x17ac42348f5847a) (w 0xa7c153831091ef 0x23ee381868291f3 0x23f60db80010d3a 0x1fc247fc5630c99)))) (q (q (q (w 0x1a0c000490185b6 0x184c2fe46838d0a 0x240e18b83428d0b 0x241616c82db0e91) (w 0x1ed20ebc1a903ad 0x1e8a483c7e303ea 0x21ca484c79f05b6 0x71c1154873862e)) (q (w 0x243630986709217 0x153a487c52b0b35 0x6bc29c4911838e 0x18c03285a28a73) (w 0x17c03085a29227 0x245616d834680c3 0x167248bc5650ca1 0x114c28349198b7a))) (q (q (w 0x184418b867c9237 0x247e2de8678923b 0x19f2490c2610bfd 0x19e2491c4d90c22) (w 0xc1a492c67f055e 0x7d42c8492784c2 0x24ae29685929253 0x1572496c5a50cfd)) (q (w 0x71c15e455d837a 0x24c62d285e6925f 0x1b4e36087030da5 0x1c8a499c5630a91) (w 0x8fc49ac7b1047a 0x90449a4937843a 0x24e62d38672926b 0x176a49dc2df0fed)))))) (q (q (q (q (q (w 0xc8c3ab493d8b4e 0x2506226835c927f 0xd724a1c5830bcd 0x96416849458976) (w 0x25262cf87f0928f 0x196432f82ab0c79 0x2536248864e9297 0x19624a7c29f05e9)) (q (w 0x76416849518b02 0x1cbe397800e92a7 0xd5400088fb0d81 0x96c12f88fc8d83) (w 0x2556157863e91f7 0x182a4abc40b06b9 0x9ec16849598a56 0x257613d831492b7))) (q (q (w 0x19e24afc2370bdd 0xd6c2854961889e 0xa9c0dd45098a12 0x9ec18882cd0a17) (w 0x2596229860892c7 0x3a4b3c67d0f6d 0x21aa4b4c11f0242 0xb9c22183c10436)) (q (w 0x5ac338867305c6 0x63210dc34302d2 0x9ec30743c18206 0x25b613782cc92d7) (w 0x13424b7c6130c9d 0xe9c360497189be 0x51c10d49738742 0xe242af4975865a)))) (q (q (q (w 0x14d430449778726 0x142e285865c92f3 0x17224bdc32d0685 0xc0c2ff497d87a6) (w 0x184432543038b26 0x26062d3858c92ff 0x13524c1c5770bd9 0x1064360498582a6)) (q (w 0x15a40e549878842 0x1b6c354854f0a92 0xd9c08780010d1a 0x261c235810b074e) (w 0x15241f380190ace 0xe841d383670a9e 0x12f425b835c9313 0x8dc2b185ec9317))) (q (q (w 0x263617483470ca2 0x255a4a2c4b51289 0x51c26a4957880a 0x25f42f3498f874a) (w 0x264e1d285929323 0x265615282af061d 0x10a4cbc083031d 0x266605f80bb0042)) (q (w 0x193a4cdc4df09a9 0x24c0c7499d85a6 0x15a412485d8933f 0x1b2436d86a5036e) (w 0x10fc14d832b06aa 0x182a4d0c66d0ce6 0xffc2eb49a384f6 0xa940dd45678ace))))) (q (q (q (q (w 0x10bc4d2c6090c1e 0x269e29a837506b2 0x6ea4d4c6310375 0x26a430589ab84e2) (w 0xfdc2eb49ad86ba 0x10bc28687a9135f 0xd642bc87b1134a 0x15842b181d5135a)) (q (w 0x169429a876f0ab2 0x26c626f866c935b 0x26ce308862d0f6e 0xdbc30487a906ba) (w 0x26b44d384770a1a 0x168c2ce83ad0b4a 0x269e00485350ede 0x183c10386310501))) (q (q (w 0x1dbc29a89a70c12 0x129c39849a78012 0x26b607d810108fa 0xafa4dac9a90c19) (w 0x24244da89b784b2 0xddc4d6879f0ede 0x6ea4dac79f134e 0x12dc0cd813b01ea)) (q (w 0xaac14f860c9373 0x26dc30642f785ee 0x26de080847d089e 0xd9c4ddc49108d1) (w 0x48c08089b70f4e 0xb7c4d387ad0012 0x6324dbc79f0e62 0xc443d049bd828e)))) (q (q (q (w 0x27060418190937f 0xbdc4dc49c38e1e 0xfec2f687b085ef 0xbdc4e149b987d6) (w 0x143c09581110ede 0x26dc3cf86410012 0x269c4da87a706ee 0x197414f81ba85ef)) (q (w 0x12e40838730936b 0x1e9c4dbc36708d2 0x18344da847f094a 0x1eb43cf876f0c52) (w 0x271608884689387 0x269c4e182f70f69 0x12944da860c85ef 0x138428b49a78c52))) (q (q (w 0x271e088818c9387 0x25cc1f183bb09a9 0x1c403449c9930e 0x138438780790ea2) (w 0x165c28b8997031e 0x113c3d0860902a6 0x1ea43b7847d12c6 0x81c4ae40698a1a)) (q (w 0x11f423f806892c7 0x1e840a9818d01f6 0x1a617b837712c6 0x272e29a89a90c11) (w 0xfcc28d49cd8ede 0x13743658355139f 0x434785170d7e 0x129c39880ff01fa))))))) (q (q (q (q (q (q (w 0x1e9407d847d08fe 0x1ea421a87ab0eda 0x127428b49d18a1a 0x50c4e8818c93a7) (w 0x2734022837700d2 0x146c1fb87b080d3 0x137c3db85bd13a3 0x251428749d58a2e)) (q (w 0x1dbc314860d136a 0x145a4ebc06906b6 0x15b40e549d989b2 0x1aa429985490a9e) (w 0x434686db0dc2 0x54c0c6810f0216 0x17c43d5876d0f4a 0xd9c3d080450b0e))) (q (q (w 0x143a4edc7b50f4e 0x275c4ed49dd8a22 0x1eb403482b312c6 0x1cc24b1c2f7139a) (w 0x18b419e49d78782 0x9ec306830f0c62 0x1b6c35448a5914a 0x40f081cb0d1a)) (q (w 0x43c085854f0a92 0x1e9445287a110be 0xacc022876f0eda 0xd9c03185a30a56) (w 0x258c4e687ad0f4e 0x1d42034c2f700d2 0x19bc2748317030a 0x114c3db82f78cda)))) (q (q (q (w 0x1824308862d08ae 0x1a402d80650b2a 0x1e40c840698b4a 0x22961b384688b2b) (w 0x26d43d6847f136d 0x182430687a70a6a 0x258e3b78629134e 0x221c30785970629)) (q (w 0x6343d08143134f 0x1a41bb89ad10be 0x23c24689c8935b 0x64c234846b0112) (w 0x1e841b3811102a6 0x1eac3b687a5134e 0x1dbc00780c1086a 0x269e3d387ad0f6a))) (q (q (w 0x261a4dbc4f30a2d 0x23c246866d09ce 0x64c234846b0112 0x18b43db83670222) (w 0x50c06f860d0c22 0x1eb44d687a7134e 0x16943d5876d0f4a 0x1ed43b78069001e)) (q (w 0x221c104496392c6 0x11f24d3c60f0b46 0x27264b489ad86ee 0x3ec08a89bb0e61) (w 0x1dbc007827d01ca 0x39406c895281cb 0x1ed44e487a706ce 0x1834227862908ae))))) (q (q (q (q (w 0x1eb44b1879f04fa 0x1a400789a70a6a 0xd6c03483af0ede 0x39619a875080d3) (w 0x258e26f84e10f6e 0x1ea24b3c4df12ce 0x26d423f894513aa 0xd6c3b786290c1a)) (q (w 0x1cc407d813a934f 0x272626f85169377 0xb424b3c4d912cd 0x11fc23e80331356) (w 0xc3b7896913aa 0x25a628687a900d2 0x27363b782750375 0xa0444880f50279))) (q (q (w 0x9c4d9860d139a 0x1274398811b08fa 0x1ea44b489d508fe 0x142d2876f0a1a) (w 0x1b2c1aa402780d2 0x25a609d87308d97 0x18324d9c1430319 0x1dbc4d449ab9356)) (q (w 0x1da4d4c76f1356 0xec05b852909f2 0x1e4041870f0336 0x25cc1f183e907d6) (w 0x123424884210e62 0x444234846b08fe 0x27743d489a90f3e 0x1ed401387a706ce)))) (q (q (q (w 0x1eac3b687a5134e 0x44001843506b6 0x1dbc4e587ad00d2 0x1a629585a2804f) (w 0x1ec44d3c5650a91 0x26ae08e87309353 0x1eb24e5c8910cb9 0x177c32c49a99352)) (q (w 0x275618f87a2939b 0x64a4edc5650bad 0x15224eec10f011e 0x26843d149df8a56) (w 0x27861f583e29343 0x1ec24f1c1110321 0xb7c15f49e590d2 0x26343d149e7820e))) (q (q (w 0x27ae4e487a893d3 0x19724f6c3671351 0x44415f49ef853e 0x27ce308866c93e3) (w 0x1e9428a85671341 0x1eb43d887ab0eda 0x169426f87b107ee 0x17043db85bf0766)) (q (w 0x176a4d0c02706ba 0x276c3da49f587ee 0x1cc4081846893b7 0xb3401781d893ef) (w 0x132c23549f98596 0x27ee088866d031a 0x1e844fec1530615 0x7ac4fd879f04f6)))))) (q (q (q (q (q (w 0x96430485a30c22 0x11fc25f89f693ff 0x1ed2501c9511403 0x14ac3018a03134e) (w 0x27fe3d687b113fe 0x27e2501c62b0375 0x1e7c5018a059116 0x27fc306861113f6)) (q (w 0x1ea428687a706ce 0xf242d2876f1342 0x16fc3d685c10f6e 0x197a013c02706ba) (w 0x14d44d249339266 0x134a013c76f004e 0x11244a849a182a6 0x27fe2d289ae934b))) (q (q (w 0x2692503ca0312a1 0x1cc24d2c35d128a 0x9041748a098336 0x282e3d185d90ca2) (w 0x1522506c36708c9 0x1b2436d86e10a66 0x283e246848306aa 0x19b4308895113b5)) (q (w 0xfdc2e087b709be 0x1694214846d06ba 0x276e3d887ad004e 0x119423f8a0711dd) (w 0x9c20b876f06ce 0x276e4ed87a70f5a 0x188c36486db0df9 0x19441fe829706aa)))) (q (q (q (w 0x15942b385d70c96 0x1ed429589a68acf 0x184423f89510c16 0x38c06b82f708ca) (w 0xf5c21787b701c2 0x16941ad85c107a6 0xd9c3d88027082e 0x276c3d4850d0f4e)) (q (w 0x66c38742f78f5a 0xfac4dc8529140f 0x1cc42eb85d9046e 0x15fc2b284650922) (w 0x269422284470f6a 0x105c2d282f706ba 0x1e9c1b387b1004e 0x1eb44ed87a90a1a))) (q (q (w 0x158c4ef860a85ef 0x135a2bfc659136a 0x42c4b983e90312 0x12344d2c46b021e) (w 0xd9c2bf87b508ca 0x1eac3b7876d0f4a 0x11242228435082e 0x16fc1ae84290f4e)) (q (w 0xbde3d6802705ee 0xb422bfc0dd0599 0x168a4dac5610062 0x158c4d749b98412) (w 0x182a4edc4770ab2 0x19f2508c62b04e2 0xd7422284470a16 0xdd2285c5c10c4e))))) (q (q (q (q (w 0xd52509c3af0006 0x16944f946c58d8a 0x9c28587b709be 0x18444d849f38ede) (w 0x285e1cf84d0942b 0x2866217835b0b95 0x27cc30580e313b6 0x1ec417b85350b4a)) (q (w 0x276e3b780270a16 0x14d40718a030c15 0x276c3d4850d1432 0x1dbc013850b05ee) (w 0x276e2b185d68a17 0x27ce2ad803306e9 0x286e2b18a198ab2 0xc2250ec5850ab1))) (q (q (w 0x1e8c18f8a1f82a6 0x1edc0f582070f42 0x3c1e485c10b46 0x10a4216837106ba) (w 0x288629a80270ede 0x2862511c2af0621 0x28745108a258b0a 0x142e17b85350a16)) (q (w 0x26e2510c5770cb1 0x7542b049b9875e 0x9d44dc800306ea 0x182c29a81bb04e2) (w 0x16fc1ae84290892 0x14d4013876f0a16 0x189c33c402785ee 0x142e32b82cc85ef)))) (q (q (q (w 0x11f24dcc2f1059d 0x137c28c4a2786be 0x28ae23f85169453 0xbdc4a88a2d89b2) (w 0xfdc51487b70c4e 0x1ec4013850d0f52 0x28c601d80b6945f 0x1452519c3f70a31)) (q (w 0x7ac4fe4a3587ee 0x28e63088670946f 0x1c3a51dc1990e1d 0x9c43064a3d8106) (w 0x28d43d44a3f8c56 0x136427d8a4188fe 0x1edc31382f712a2 0x166c1c289de9487))) (q (q (w 0xf8c047839f12e6 0x173c4fd4a4587ce 0x1b6c37085330a92 0x29141fa83550d92) (w 0x184423584210832 0x4444e2847f12a2 0x1e824fdc3670b0e 0x166c4b5839f130a)) (q (w 0x173c4c483e2948b 0x19b4522852b0a92 0xd9c3d5876d0f4a 0x28ec2944a458f3e) (w 0x262251dc3eb07f6 0x28ec1f1839f121e 0x291426c84e90ea2 0x27ec50089510c22)))))))) (q (q (q (q (q (q (q (w 0x1db43d283670a1e 0xd741d985f10f56 0x9c3d88a2f0f4e 0xd740138a430f5a) (w 0x1b241aa490f8f62 0x262617487308d93 0x18444fdc52b0c11 0x28062b288690a92)) (q (w 0x182430782a50c7d 0x290e1b38548945f 0x11fc28d4a458aca 0xd0a524c3f7148f) (w 0xfdc5144a4b85d2 0x124c10b85b8949b 0x146c2eb85dd0932 0xfdc2b287ab0f4a))) (q (q (w 0x161c3d683b30f62 0x1ed428687a9149a 0x283c50045b98f62 0x1eac3b687a506ce) (w 0x15941d985870be2 0x1e9c3d687b10f6a 0x16e61ae890f0b72 0x15d2487c4090bd5)) (q (w 0x28062a4854f03c2 0x6ea507c4051285 0x1834527c67b0542 0x11fc4e54a518c4e) (w 0x29444e487b69397 0xf92528c76f004e 0x29561fc8a538106 0x183252bc76f0375)))) (q (q (q (w 0x11fc52b862b13de 0x18224f7c7a914a2 0x158c2a4852b1406 0x10143d385e706ce) (w 0x9c3b789ef0a1a 0x27be2dc835d0f5a 0x54c0a380e50f41 0x1edc33f818f01cb)) (q (w 0x1ea438780831452 0xfac4ab83cd0812 0xd7401389ef1286 0x20c1f345b98b72) (w 0x1b4c1aa49ef8e1e 0x280e1f58a288da7 0x129432e829f14ad 0x29462dc86290c1a))) (q (q (w 0x28fc13a82771395 0x18343b781bb0a2e 0x272e2dc862909be 0x251432c85631485) (w 0x14ac1ad89cb0f52 0x1e9c2dc86290c12 0x1eda4e5c7ad14a2 0x9c3b789cb149e)) (q (w 0x1dbe2dc86290c1a 0x146a4e5c9e50f59 0x290e4a189e587d6 0x293e17488db0685) (w 0x1162528c5b10bad 0x19c1d74a5981e6 0x26aa52dc59d0b36 0x26ae3d1890905d2))))) (q (q (q (q (w 0x27ba52ec4f70cf1 0x250c4f7c41107d6 0x298633c87b694bf 0x1454531c4d909be) (w 0x27b64f687ac94cb 0x296c1b3852b14be 0x166a52fc7ad0f6a 0x2914429852b073e)) (q (w 0x290c3d84a4586ce 0x1ea447787ad148a 0xd6c3da87a714be 0x290e3b780270b72) (w 0x1462522ca4d0f61 0x297e3db867909b2 0x299e3d883f7148a 0x250c1f58a2914bd))) (q (q (w 0x280c4a14a5f94ce 0x297c31687b7148a 0x1dbc521850d0f52 0x134a2dcc0270b72) (w 0x229c33c476f8292 0x290e1b383e29407 0x23bc52fc5630c95 0xc12533c7b51432)) (q (w 0xa9452b4a69863e 0x16e429a860f0c12 0x29ae2bb85e68b73 0x134a536c14309a5) (w 0x11fc4e24a6f828e 0x1d4426c8a6e94e3 0x29bc3a84a7389fa 0x29de0a3899694eb)))) (q (q (q (w 0xb2a53cc2d9068d 0x1e8253dc2cd005e 0x181c52d4a7d8612 0x152253fc5b9004e) (w 0xd9c4d28465070a 0x112453f860b0a56 0x1db43d2835d086a 0x1e9c2dc84170f56)) (q (w 0x35447049a58f5a 0x14de0d7853691c3 0x752143c1ad050d 0x6bc29d41d58352) (w 0xa160d682848a77 0x832104c1ab0411 0x6ac105420d8356 0x76e0d481da8417))) (q (q (w 0xa0a144c1ad0511 0x6b41404283835a 0x22460d688908503 0x15ca0fec1a303f9) (w 0x150c31145738a7e 0xdb61a4836c8c47 0x15d20ffc1a303fd 0x150c31245758a7e)) (q (w 0x18862a186208c4b 0x99a135c1a504d5 0x6840e54267834a 0x16ee2a085ba8397) (w 0x109a2dbc5410b6d 0x68c0fd4427869a 0x14c60d3853083f7 0x14ca297c1a70a5d)))))) (q (q (q (q (q (w 0x6941344533834e 0x29fe0d581ba84d3 0x25ca476c1af11d9 0xd344c349738696) (w 0x1e00381ba930f 0x2346c68d0001 0x1a1c000468f8d1e 0x1a2634480008d0f)) (q (w 0x6da000c68b0001 0x1a7c0db468b8d3a 0x1a7e35081b68d3b 0x6da350c6a3036d) (w 0x1b0c1aa41b78d4a 0xd5636383548d47 0x1b32352c7030db9 0x1c0c35646c38e06))) (q (q (w 0x1a1e38286868d5b 0x1a8a34ec7050d39 0x1c0437446a38e0a 0x1a2638086888d8f) (w 0x1b1234fc7010d3d 0x1bdc36f46c58e02 0x1b7637b86ea8d9b 0x1a82000c6f70001)) (q (w 0x1bdc1aa46a18dee 0x1a3636d868c86ab 0x1a4a364c6db0d91 0x1afc35546938d7e) (w 0x1a3e35f868e8d57 0x3a0d4c1a9001d 0x6bc00741b98372 0x6ae0d5800e835f)))) (q (q (q (w 0x3a0d6c1ad001d 0x1e5400746bf8f12 0x1b7e3c8800e8db7 0x3a374c74f001d) (w 0x1e3400746eb8f32 0x3e386800e8def 0x6ea005c00b0375 0xd3c298400d801a)) (q (w 0x14be1a7852e8377 0x6ea298c34f0a65 0x14f429741bb8a7a 0x14c629e85308a5f) (w 0x2692299c06311d9 0x1c062dc835d0852 0x19643da8a0f1351 0x11942a4847f0ac6))) (q (q (w 0x105c013860b0a56 0x1c0e3d685b90e02 0x1c1624684830d91 0x6241f4470d88ca) (w 0xe7c3a7c4d708d6 0x9c38186010b36 0xd6c21780e3082e 0x1e9c1b385b90e02)) (q (w 0x10ba380c7ad0a1a 0x1c0e07181ad06e2 0x75416682ab0019 0x38c1ba860b0ac2) (w 0xd6c217800501ba 0x166c033850d075e 0x16e43808535118a 0xe945214701804e))))) (q (q (q (q (w 0x1e3616288908f13 0x7623c8c33f0c99 0x1c0d64795804a 0x54c1e047998016) (w 0x26960cb873111db 0x54c4d4c3a509ad 0x290e18e8342941f 0x2a063a882e912f5)) (q (w 0x17aa541c3a509a1 0x38c3054a8587a6 0xba41a34a87885e 0x15ac2b6886a9513) (w 0x15b6031820a8ad7 0x384545c20b0629 0x22342694a8d8012 0x9042ed4a8f8ce2))) (q (q (w 0x2a4e18085909523 0x283a54ac2cd1211 0x1a3435d4a97882e 0x2a6e0a283069533) (w 0x1cc454ec10308cd 0x2a8623f84bf153f 0x271a551c249036d 0x170c4a14aa5828e)) (q (w 0x25962238964954f 0x2aa630584490c1d 0x6643d18a810e61 0x1edc3da870f0336) (w 0x18a41f580830a52 0x1e241f4844f0c5a 0x25943a784170c12 0x1d42540c367074a)))) (q (q (q (w 0x136427e8aab931e 0x2a36546842e955b 0x6f43da89b90e61 0x192c3cf80fb0206) (w 0xe0c4e284690a9a 0x22404789870702 0x18243c483e90c22 0xd741d9874f082e)) (q (w 0x14dc3b687ab1502 0x14343d38367074a 0x26e638087af0f5a 0x179a540c15503f5) (w 0x26043d84aaf8b92 0x2a043414ab18f5e 0xefc36488b50d62 0x12c1b483610426))) (q (q (w 0x16342c984d109ae 0x1e943d583e507c6 0x1a32540c3a50eda 0x1640c04ab3829a) (w 0x43c085868e956b 0xcac3484ab78322 0x90446d83449573 0xf8c1af8a1c9577)) (q (w 0x288255ecab10a56 0xd843604abf8c52 0x13e45554ac186d2 0x276c32c4aab89b2) (w 0x1ec42d38abd0c52 0x13a44c749db8f5e 0x276c51d8751157b 0xd744dc87b11556))))))) (q (q (q (q (q (q (w 0x276e38087af074a 0x104451eca3d07c9 0x12444c64ac387d6 0x65c3d18731158b) (w 0x2b0c2948abd0ea2 0x276c55f87b51556 0x14343d3835d1372 0x276e38087af074a)) (q (w 0x16344fdc41713f5 0x297407285a509ae 0x1edc453862d0cfa 0x1ebc1d2835d13b6) (w 0x19ac26a49db8e02 0x29740a983070f6e 0x163413d85a50f42 0x14ac12c89e70f3e))) (q (q (w 0x182430687310f6a 0x111425b8945089e 0x14343d383a513b6 0x19ae38087af06ba) (w 0x276e1f584071479 0x1d424f3c52b0b19 0x14ac50d4a3d9476 0x101c0cc85289437)) (q (w 0x28ec1f280830e1e 0x19ac5568abd0ea2 0x297638087af074a 0x1eba555c0dd085d) (w 0x40c4e04aad955a 0x65c0cc87310e1e 0x14a455e8751158f 0x29743d88405155a)))) (q (q (q (w 0x1ebc335850d0f4e 0x22ec1054a5d8e02 0x2b2634786e2955b 0x1d3a565c1e70d21) (w 0x28bc50e841706be 0x1e9c3318ab10a56 0x1b82566c7af074a 0x22404783c11566)) (q (w 0x1e9455881910376 0x40c3d783a50eda 0x1e9c56684bf0e62 0x26e42a285f10a1a) (w 0x2974380866b06b6 0x2b3611b83469567 0x105c3064acf8bd6 0x158c0de855e95a3))) (q (q (w 0x271432882c106be 0x2b4e3cf89090222 0x23c0448361130d 0x2b560c8846708d2) (w 0x18fc2c981eb1329 0x2a34517860d0a56 0xb9c1344a8d84f6 0x18fc327828b15af)) (q (w 0x105c210860d0c22 0xc2426b825903e2 0x1e840a9831f060e 0x1ed456982b3151a) (w 0x198c3d785f10f56 0x279a546c7a30f4e 0x179c50c8ad38b4a 0x14341d28a8d0aee))))) (q (q (q (q (w 0x297423f8ab3080a 0x1ebc335835b1372 0x51c1e04a5d8e02 0x6dc2d5858c951b) (w 0x10e450c86c90a56 0xb9c17185630ade 0x193c32584d509ae 0x280c33f861101ca)) (q (w 0x26e43b687a50f56 0x1ed41d284fb0766 0x19ac52e87b70a1a 0x10e63d187010f5e) (w 0x16942c6852b1449 0xe944dc847f0872 0x1ec438087af0a1a 0x135c22f818c8b57))) (q (q (w 0x1e9c33f843901ca 0x1edc28684fb0f62 0x1c043d783a514ba 0x1c1450544398cd6) (w 0x6ec50c86e10ac6 0x10e42d2858d0a56 0x1eac3d885ab0a52 0x26e42a285f10f4a)) (q (w 0x1ed43d384fb0766 0x29743db850d13b6 0x19ac38087af074a 0x16ae3178a568873) (w 0x1edc21c85c31406 0x256221cc66b14ba 0x12fc4eb470184b2 0xf3c28687a70a52)))) (q (q (q (w 0xbdc313867d01ca 0x1edc33584fb0872 0x240c3d1495994ba 0x19744ebc2d31373) (w 0x189c33e89590a4a 0x29743db84fb0872 0x24e43d844398cd6 0x154c165466b8f5e)) (q (w 0x276e2bb899092b3 0xd12436c25910d9 0x3ec0c54a03846e 0x237e1b888de8317) (w 0x25ca505c4b5157d 0x134c26a8a25884a 0x2ace2d2866c94bb 0x29ba56cca5b0f5d))) (q (q (w 0x14343d38adb883e 0xd7427c875109b2 0x1e9a56ec4390f66 0x16942f54adf8a1a) (w 0x2b8646982370ce6 0x2a3c571c2590bf9 0x134c0a987a1151f 0x10e43d98613083e)) (q (w 0x2b9e2488a9c95cb 0x175a574c1970e62 0x159452d8aeb8b4a 0x2bb63d887ad0a72) (w 0x2874370835f0e19 0x15142fc852b0a5e 0x2ba429483eb15da 0x2b9427484e70ea2)))))) (q (q (q (q (q (w 0x1e943d587b70c26 0x107c2c387b515ba 0x134a386c4390f66 0x115c0c14ae5883e) (w 0x3940a3867d0ea2 0x123423240e58286 0x42c08783e112e6 0x2bb626b818d031e)) (q (w 0x10d43b687ab01ca 0x2bb2578c41f15df 0x2ba4579c751028e 0x1eac3868af115eb) (w 0x2b741ae84350eda 0x10e43d9841f0f6a 0x2bc62d2859a8e1b 0x63257bc32d0ce1))) (q (q (w 0xcd433e4af981f6 0x1c363868ade95f7 0x14ac57ec5cb14b5 0x25a2580c5f915ff) (w 0x1e8c16989ab05d2 0x2c0e50e87ac92d3 0x2a043a7852d06be 0xfac3d3841f074a)) (q (w 0xd7421a85290a1a 0x14ec3d787b315ba 0x2bd2386c70d0872 0x1c3428687a7083e) (w 0xd7421a876d0f56 0x1c3621c87b30f6a 0x21f257ac02b0351 0x12426b487d84b2)))) (q (q (q (w 0x11fc54e4b0587ca 0x107c25b8731153b 0x1ecc1ae84a30f4e 0x25ca386c70d0872) (w 0x2c261b48b0786c2 0x1694295858915b1 0x184c33785f91586 0x1e9c21c87b3083e)) (q (w 0x61c0ad80748b13 0xc7c07987a10306 0x198c2c4831711b6 0x107c1ae8ae70e62) (w 0x14343d385290822 0x1e8c21c87b315ba 0xd722c4c7b50e1a 0x1c363d3841f15de))) (q (q (w 0x1eda577c68f0dd9 0x2b74286870d0b12 0x162621c87b30f6a 0x1c362fc8a1b0c95) (w 0x1ecc3d3841f1539 0x128c25b87310872 0x296a251c35d0b12 0x65c57945898b7a)) (q (w 0x1eac24887311437 0x1eac50d4a9d8eda 0x107c54e8a9f0eda 0x2a7630985f89437) (w 0x1bca579c147031d 0x864585c5b70d92 0x1a743738572961b 0x2b26564852e961f))))) (q (q (q (q (w 0xd7421a8a1b15bd 0x1ed425184390f66 0x286e20b84668947 0x2c0a588caf90599) (w 0x19ba581c35f06ce 0x14ac5814b138b4e 0x16cc2d8886a962b 0x25cc0a68192962f)) (q (w 0x27bc1b4836108c2 0x20c3b687ab1586 0xd0a230c4110e1e 0xb4c2b185d70cce) (w 0x2c04308865d0cb2 0x27be331841f0f62 0x2c6600f810b160d 0x2b0c230819108ca))) (q (q (w 0x1c3c041876d0f56 0x10d43d189ef0822 0x1e9c20f852907d6 0x2b7421c87b30a1a) (w 0x11861ae84a3096a 0x19e43d8856315d5 0x1edc319891f0cb2 0x2b7429483eb08c2)) (q (w 0x11861ae84a3096a 0x1edc575c5a70bad 0x135c2ac80e50ac6 0x14b43d8835f0f5a) (w 0xe945408ac30e9e 0x107c23087af0a76 0x14a428683eb0f4e 0x2b7421a84390f66)))) (q (q (q (w 0x11861ae84a3096a 0x1974561c9d70cf9 0xb4c4bd4b1b8c66 0x28ec30887510cba) (w 0x1ec43d189ef1602 0x2b824f7c41f0f6e 0x1edc3a888db09d2 0x1e9c4f787a3158e)) (q (w 0x2b7458d850d0a4e 0x11841ae84a3096a 0x216246dc4390f66 0x22d40cc87b107de) (w 0x1a0c3a885630aee 0x5440a681471432 0xd9c1b084d70f5a 0x1e9c20f874f06d2))) (q (q (w 0x1ebc29d83a50a1a 0x1db43d287ab11b6 0x1184251835d086a 0x2862230c4390f66) (w 0x184432e44a38aee 0x236e33882d310b3 0x11824f7c31f0689 0x10e43d9841f14e6)) (q (w 0x51c27484d294e7 0x18443098a6095bb 0x17e458a83e694c3 0x1014387808314c2) (w 0x14a41f58407079e 0x14343d3841f14e6 0x10e43d987b508c2 0x2b8653b870e94e7))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c1208a890e61 0xabc33f4b15832e 0x1d442748a749637 0x2bb427284d2963b) (w 0xabc31d44e5828e 0x2ba4272875095db 0x14343d3841f09cb 0x1ecc3da876d0f56)) (q (w 0x2c52539ca730872 0x9641884b158332 0x1c344e54b1f8286 0x16fc52f85e69643) (w 0x1c343d64a5f8c26 0x1ebc1d2874f06ce 0x1e9c20f8b2114be 0x11fc230850d0a46))) (q (q (w 0x1ed421c87b30c26 0x14ec58184648e1b 0x118421c85c10b86 0x19e4576867e94bf) (w 0x1e9c20f8a5e95db 0x2bb421c87b30a1a 0x118427d843906b6 0x29cc23f870d0f6e)) (q (w 0x298c01385c68e1b 0x145452fc35d0c5a 0x29ce3d883f70f66 0xf941b4804b130d) (w 0xe94540859310a6 0x2a061fb876d0f56 0x2a043d7853514cd 0x136c36486e10376)))) (q (q (q (w 0x1e9c32585150ade 0x1ecc3da87a50f56 0xdb2581c54507ee 0x6c3518b218d9e) (w 0x192c42983e50ade 0x1eac26d8b2387ee 0x15141d987b10f4a 0xe9422d87b51396)) (q (w 0x29cc3d883f70a2a 0x28741d688de964b 0x16e429a842d0b36 0x2c0c59287af004e) (w 0x1ec43d987b51396 0xf9246fca730766 0x24d41d280bb00f2 0x176c3d787a3046e))) (q (q (w 0x16941eb85c1079e 0x1ec41fb851514c6 0x2c961e3859a9607 0x29cc46f86111605) (w 0x1e8c50185e891bf 0x170c26c867f062e 0x1192539c5171407 0x105c36481bb06ca)) (q (w 0x1a2c30481b70d4a 0x1e8c0f8852b05c6 0x16943d085910b1a 0x1eac26e8a6312ce) (w 0xd963d9876d0f4a 0x1b9c29b85450ae5 0xfb420b86a30c12 0xd9428a84d10706))))) (q (q (q (q (w 0x29cc1ae84350c5a 0x193c325856303d2 0x1e943d587af074a 0x16721b2c5cd0f66) (w 0x19fc30089630412 0x2992373c4d914c6 0x14d4300894307d6 0x285a532c5b9004e)) (q (w 0x296c2cd83ad0dce 0x9c2dc841714ca 0x1e9c3d987b506ca 0x11940aa8ac086cb) (w 0x182412c8417060e 0xd740fc852b1552 0x1e8418b85910b1a 0x259c33e85a50b86))) (q (q (w 0x136426e844114c6 0x18443b687a50f56 0x84c2dd4a73874a 0x1bc4593c5930b1a) (w 0xfb430486c50a56 0x145420b841907e6 0x1eac1d28a7309a2 0x18442e687b70f4a)) (q (w 0x247c5928a5a94e7 0x29cc3d7802714ca 0x1edc3d383650c22 0x2b4c30443658f66) (w 0xd74316842914c6 0x1822501ca0314cb 0x16341ae852b0c5a 0xfac2f385a50b86)))) (q (q (q (w 0x280c2688515082e 0x280e1d2864b0ac6 0x170c2d5c5ab14c5 0x109a532ca6515a7) (w 0x280c3d946d38da6 0x18041d6859a9407 0x247a1d6ca630dce 0x14d43008943079a)) (q (w 0x285e50b859a8dcf 0x10a41ae83ad0dce 0x1ebc01385b9082e 0xeb63d987b51406) (w 0x247c3d783a514c9 0x105c54146e789b2 0x184437385169407 0x1edc46f8365075a))) (q (q (w 0x258c33f43658f66 0x96454a43ad89b2 0x298432785fd05a6 0x1b9e3d3846701f6) (w 0x135c02780c50d1d 0x1a3a46fc3a50b22 0x17fc0638973160a 0x1b9c2d288df0a5e)) (q (w 0x136c36486cb0dc2 0xd841b484d909ba 0x1194233851506ce 0x1e943d587b107ee) (w 0x1b9e3d3841f0eda 0xda426e88df0d95 0x119423384d106c2 0xd743d78435074a)))))) (q (q (q (q (q (w 0x1eac2d285c30b7a 0x119a4b1c76d0f4a 0x193c16982e91376 0x2bb453084570f46) (w 0x258c2f884d914c6 0x258e3d487b5083e 0x119426883db0a29 0x107c37389631377)) (q (w 0x258e3da87a90f4e 0x214c54ac01b06d9 0xc22582c3f707ca 0x1e8418b8b29841e) (w 0x185c4b3867d036e 0x13643b687ab0c22 0x259c26485f892cf 0x2c141d284cd0a5e))) (q (q (w 0x1a8c36486cf0dc2 0x176c2b285710ade 0x13743d287ab0bae 0x193a4b3c3f709b6) (w 0x2bb4530845712d2 0x259c2d28a6194c6 0x136422d87b50be2 0x2cb604786c09657)) (q (w 0xf8c1f483f30096 0x192c2b1855906be 0x39426b84250be6 0x16441ae852d0f5a) (w 0x1eac2d285c30b1a 0x14ec1d2876d0f4a 0x2982597c5f10b0e 0x298626c87b50be2)))) (q (q (q (w 0x2cbe2de8b2f0f5d 0x137426c87b514c2 0x1ea459587b109b6 0x7a42b9496392c6) (w 0x145a530c64f0c96 0x258e3db87a912c6 0x1ebc1d2852d0b19 0x26ea595c5a50b7a)) (q (w 0x258c1b24b31883e 0xd0c3d143658f52 0x115c18b896912c7 0x1ed45318aed0cfe) (w 0x14b454a4b3389b2 0xe942c683e507c6 0x259c3d885bd0f5e 0x1ed42f88b330b4a))) (q (q (w 0x137428986a30d9e 0x126447787a50f56 0x2cd63da84930912 0x12400d868f0da1) (w 0x214c1f28b05084a 0x2cde1fb84d109aa 0x2ce6280850306b9 0x263c07285010ea1)) (q (w 0xd743d783a509aa 0x19ea072c5c30b7a 0xd1c18b89690562 0x8dc52b87a3068a) (w 0x25a628c83eb0bd6 0x2cd451987b101ca 0x1342072c7b511de 0x105c50b4b3b882e))))) (q (q (q (q (w 0x182259ec5b90a6a 0x18b421489e793ce 0x170c3d7835d074a 0x1ec44b485a5004e) (w 0x1ecc3da88ef1466 0x175a59fc7b701ca 0x163458288530a8e 0x169401387af074a)) (q (w 0x16ac582c4890932 0x1b3c28987b30f62 0x1e943d584dd0d46 0x29625a0c4990926) (w 0xd7252cc62d0852 0x1d445a08a5915a6 0x1ecc59f84d909c2 0x23bc24e873101ca))) (q (q (w 0x1edc3da87a906ca 0xd9652087b081cb 0x1b9a520c6910de9 0x1ea423f896708b6) (w 0x2bb2373c7b10f6a 0x1b9c2d28a63089e 0x1b9e26c87a90be2 0x2c0c2b386111645)) (q (w 0x1ec43db87a50f56 0x169401387af074a 0x159e3d9845b0f6a 0x1ebc18481eb1189) (w 0x1eac59183a5099a 0x151426d84dd0f4a 0x1e8430883171396 0x159c1d68a630cfe)))) (q (q (q (w 0x297c1ad84c308b6 0x137426d86e70f66 0x1ea43d8836509b2 0xd9623f87b70f6a) (w 0x250a261c44d12c1 0x28ac3d44567967a 0x2bb24b0c0e50dcf 0x1ed42f88b2f0986)) (q (w 0x11144f3496788fe 0x1ebc1ae83a50c5a 0x1ecc2d280270b86 0x259c3d985ab0f6e) (w 0x258426c84dd09b6 0x1edc3d480e506ca 0xc0e18184d681cb 0xf941f186cf1529))) (q (q (w 0xd9624c85130d46 0x15c42ee81e30c99 0x19342b2852e8b57 0x6dc14782930bf6) (w 0x16c436486e10b56 0x124c33686710b66 0xfdc3098a350932 0x259e23b8a1c92c3)) (q (w 0x25844e5c5a70cd9 0x22124b0c4df0c26 0x1cc40ca87a30482 0x146c270849d0ea2) (w 0x2cd43db48858a32 0x1eac3d2876d12c2 0x28cc3da83f7110a 0x22161fb851b08fe))))))) (q (q (q (q (q (q (w 0x16da4b0c5bd12d1 0x279e33686710432 0x1bc44b087b70c26 0x1eac28c83ed0d8a) (w 0x23bc23f87b10f4a 0x1ebc3da84930932 0x63c00b8a5c92c3 0x1d440a3818d14b3)) (q (w 0x14641fc870f032a 0x16da52ec76d0f56 0x15e42ac4a5f8de2 0x14b45934ad386de) (w 0x1ec40728ad30f5a 0x2c0e2f885870a76 0x2422591c08f0d1d 0xc441a38a5704da))) (q (q (w 0x17ac3d082370f46 0x169418b814302a6 0x2c0c309866d0ce2 0x1ed41d284d50f62) (w 0xfac1f686c50de2 0x1cc452e89610a32 0x23bc24c8493093a 0x221428887a50f56)) (q (w 0x158c49846c58f6a 0x1b1636285169213 0x217a4b0c2a50621 0xd9252cc15314b2) (w 0x16f459587af074a 0x136c26e87a50f56 0x297624484df0f6e 0x1c3c581c08310dd)))) (q (q (q (w 0x2ccc1d681950f42 0x13843a884df0f6e 0x127439888ef08fe 0x1ed42f88a5d0f6a) (w 0x297644287b10d8a 0x1c3c0ca89e90e61 0x39428d83eb07f2 0x14ec3d68ad3165f)) (q (w 0x17c428885bd1656 0x2bb2595c7b50f6e 0x6540728b3386b2 0x144428d83f90e1e) (w 0xfac4f440e58f6e 0x2cac07287310a36 0x1eba072c7b50be2 0x1e942d285bd11be))) (q (q (w 0x2ccc59748df8eda 0xda41b086cb11be 0x1e9c20f846708ca 0x14443d287ab01ca) (w 0x137426c87b50be2 0x1edc270875109b6 0x22143d886c509be 0x28cc3d840e594ba)) (q (w 0x22161ab8a5a8d8b 0xd540a686d5084d 0x2a0c28c83ed09aa 0x237e3d287ab074a) (w 0x109a4f4c53515a5 0xf6c4b8899b019a 0x1b5437085310a92 0x14641f683550d92))))) (q (q (q (q (w 0x1e943d5866d0c86 0x1eb42de87b70b4a 0x237c3d7802713d2 0x1ecc24c84890926) (w 0xe341c485e6884f 0x141c31786788dab 0xd5c1ac819514ae 0xfac1fc85670e1e)) (q (w 0x1ecc288851912d2 0x127439888df0f5e 0x11fc24c84890926 0x39447786c5084e) (w 0x17a24b4c7b70f6a 0x6da52ec5eb0726 0xd1c1a281df0656 0x14c43d1828b0a96))) (q (q (w 0x158c37087ad14ae 0x179c36489e9046e 0xfac1f685670bd6 0x1db43d287ab0a32) (w 0x124c46f87af0f66 0x1b1421384990912 0x25a43da80e511de 0x159e4f48026884f)) (q (w 0x8dc46fc3470f45 0xf9454a83e292d3 0x14d44428b3c93d3 0x109e2138516910b) (w 0xfa254ac535145d 0x25cc34184d50092 0x14c4234854f003a 0xfb436488b50dc2)))) (q (q (q (w 0x26ec20c84210a2a 0xfa2595c7ad06ce 0x2cbe1b48469002e 0xe94599c8650f5d) (w 0x15943d6836506de 0x122458285d70ac6 0x126435186cf0a26 0x136c26e87a50f56)) (q (w 0x3240c646cf8b4a 0x53426b4b058996 0xdac025868f160a 0x16441b283e307ca) (w 0x1ec42de87af074a 0x1edc3b685a50d9e 0x1b2c289848909be 0x13743d287ab0932))) (q (q (w 0x14d42cd436589b6 0x2c1619b8a568d9f 0x13641b28b358cfe 0x137c3db84e10ea2) (w 0x1ed407287b311de 0xa5c3114365884e 0xfdc28d48ef8ca2 0x27461b289d0967b)) (q (w 0x299259fc4290c11 0xe942c6852b15a6 0x1edc2d285670f5e 0x1d4426c8b3509be) (w 0x1ecc26f87b709c2 0x159e21389d101ca 0x192a532c62d167d 0xa6c4b148ef91de)))))) (q (q (q (q (q (w 0x4fa4b1c64f0c46 0x1cc42588195007e 0xb4c3d189ab05d2 0xf8c1fc870f12c6) (w 0xd5437d88ef0a8e 0x1634532835d06f2 0x170c3d78537074a 0x1e943d585a50b7a)) (q (w 0x1d4426d84dd0f66 0x1eb426f87b709c2 0xd141f5895e92c7 0x1e8c32585630a36) (w 0x19fc53183170c22 0x1ed44e8856712c6 0x109c26f87b709b2 0x214a2b3c36501ca))) (q (q (w 0x2cca4afc4650992 0x1ecc3d681bb1502 0x1e943d586c90dc2 0x1bec477856306ce) (w 0x257c1af836106aa 0x137c26e87a50f56 0x29cc533435589b6 0x6ec37086c906f2)) (q (w 0x1ebc1d2858d0a56 0x1e943d585a50b7a 0x137c3db84db09ba 0xd543d887ad0f66) (w 0x109c1b285670f4e 0x136459a87b501ca 0x137c3db84e10ea2 0x16443d746fb884e)))) (q (q (q (w 0x29f24b1c5a50b7a 0x258c33f83ad062e 0xfa41f989870096 0x13242658b2f07c6) (w 0x1ec437d836708ca 0x1eac2b387a706aa 0x137426c87b50eda 0x39421384df0f6e)) (q (w 0x18bc30540e586ca 0xeec1db83e286ab 0x13400b868e86cb 0x23ba213c3e707c6) (w 0x1a942ac86f90ac6 0x159e29587ad0376 0x182237cc3f30d91 0x1b8429746fb882e))) (q (q (w 0x258e1ee818e91df 0x1bc24d5c9b90cf9 0xd642dc46c78d8e 0x1bcc4f346f1952a) (w 0xd5c2e546f38d92 0x156a4dcc6cf004e 0x1b024e8c561071a 0xf1c52d49e78112)) (q (w 0x19ea533c5350d9e 0xa841424a738c06 0x225253ec3150626 0xc4a540c391072e) (w 0x2cfe1038b3382b6 0x2a7e23f84bd153d 0x25cc1b3810f08d5 0x17f426b852f04ca))))) (q (q (q (q (w 0x138c36486e10bf2 0xde40a984d309ce 0x1db43d287ab0e1a 0x107c3db86130b0e) (w 0x1ed407287a90f4e 0x107c5074b418f66 0x1ecc3d38b410f5e 0xb9c4444b418f42)) (q (w 0xaac1664b438492 0x38c00681d50c16 0x2194217803301ba 0x14d4378857913a2) (w 0x12f44fb4b4586b2 0x13a410d49f788fe 0x14a44d287510f46 0x1db43d287ab13aa))) (q (q (w 0x3943d487a70f6a 0x27744c3421b82a6 0x135426983a1074e 0x27dc10d84d9134b) (w 0x54c5a287ad06ce 0x1e9c3db876d0f56 0xd644ab83790f42 0x3943d48b410872)) (q (w 0x275620b8a2e8437 0x15e40a9853709ae 0x86c3d783a5155e 0xd641ab87a112ae) (w 0x3943d48b410872 0x1bc41cf8b3a8437 0xe8438249dd9372 0x28bc20b846509a2)))) (q (q (q (w 0xd9c29585310dc2 0x161c4ee87ad13da 0x1e9c3da87a50f56 0x2d0421c83590be2) (w 0x2cee10d80e50f52 0xe942d38a9309a9 0x1edc59d87af0cd6 0x19ae10d87b10f42)) (q (w 0x1bc41d78009085d 0x161c29889ed1372 0xd5c2f887a70f6a 0x1b24370821b06b2) (w 0x139c3d287ab09c6 0x10e41bc87b70cd6 0x1bc607287a91682 0xc842c881f1036d))) (q (q (w 0x1bc43d783a50b4e 0x1ed43b687a31686 0x1b2410d87b10f42 0x139c3d287ab09c6) (w 0x10e41bc87b70cd6 0x7c607287a91682 0x2a3a10dc52b13a9 0x2ba458e432189b2)) (q (w 0x107c07287a90f6a 0x43c4b9466b8f4e 0x19ac19085288de3 0x107c386840b153e) (w 0x1edc3da87b30c26 0x3943d481f10f4e 0x105c50687ac8643 0x26e620b84648cd7)))))))) (q (q (q (q (q (q (q (w 0x25d24eac6470ce1 0x65c3a8897589d2 0x1eac3d18ac50e62 0x1832549c76d0f4a) (w 0x1e7c20b827b140a 0x2ba63d389c508ca 0x11ac268814d0de1 0x2acc2f346f189a6)) (q (w 0x14ac2a485630c86 0x120c3788417145e 0x2a4c29484d915d2 0x1eac3d6836713ee) (w 0x1e9c3db87b50eda 0x102c1bc835903e2 0x3943d483210872 0x15e45a28aae9527))) (q (q (w 0x10e41ab840b1526 0xc8607287a90642 0x11fc25e898912dd 0x2a462068a909313) (w 0x2aec3d14a938b4e 0x2aec5278a089577 0x1a940dd4a098f46 0xcac1d2868b1562)) (q (w 0x2c5c4ee86730f5e 0x15c430f861d0f5a 0xba4328864f0aca 0x1eac23f84bd0e62) (w 0x1edc3da876d0f4a 0x10e41bc85f10f62 0x1eba527c0e50f52 0x21943d64abb8b4e)))) (q (q (q (w 0x176c4328aba95d3 0xe2443f82410f5a 0x10e41f5840d0726 0xb9c124834090ff) (w 0x19c430f861d162e 0x86c4c04abb8ce6 0x27b210dc3a51506 0x86c3d789dd15fe)) (q (w 0x277658a8a088437 0x14a43d783eb1525 0x184c20f89891602 0x1e8c1ab87b10f6e) (w 0x139c0818ad49313 0x11fc25e8a4f0e62 0x26243d9887f0a52 0x1edc3da876d0f56))) (q (q (w 0x1c3419087b10f4e 0x21fe3d180e50f52 0x2626309841f151d 0x13644c4821b0f65) (w 0x1e9c3db87b510fe 0xd5c19087b103e2 0x3943d4870d06b2 0xd9c57487ae83e3)) (q (w 0x20c1f283e7074a 0x10341c983890e1e 0x27740f8421b87d6 0x1ea43da83210f62) (w 0xfbc52841f181ca 0x1ea428681f08643 0x15e455741f181ca 0x2b843a8470f86ae))))) (q (q (q (q (w 0x2a4243fc1970336 0x15e429c498987d6 0x27762de889514b6 0x14a43d683970ab1) (w 0x1d3c26c835f06ce 0x1ebc29d83a51506 0x1c341ab840b13ba 0x14343d3841f03e2)) (q (w 0x28263d980e50f52 0x2bb429485a51311 0x13fc53a498986b2 0x1ec454f898909b2) (w 0x107c0f8870d1412 0x3943d4850d0f4e 0x1e9c20f84e50f66 0x1db43d587b30a1a))) (q (q (w 0x139607287a90f6a 0xb7c08286ab0395 0x153423486e305d6 0x15941b385310ca2) (w 0x161c43287ad13da 0x1ec427285f10f6a 0x1aae13d82ca820b 0x158c3d6836913bd)) (q (w 0x225444289730b36 0x1064210839f0b7a 0x263c26984d50f5e 0x136427f8751028e) (w 0x1e9c1bc876d0f56 0x1c3621c840b0a1a 0x16941d285670b19 0x179c3d7841906ce)))) (q (q (q (w 0xe5c5408a9f13ee 0x1c34294847f0716 0x1e9c2f886630f6a 0x139421c840b0a1a) (w 0x1c360f880e50f52 0x64a10dc21b0871 0x16a44c381510112 0x159c4b987af0b1a)) (q (w 0x118c1b38369020a 0x27dc39884190842 0x12f41c58397153e 0x1ed43b687ab08fe) (w 0xde42f881f10cc6 0x1ec43d384e50872 0x3943d4850d0e1a 0x1d440a389a4820b))) (q (q (w 0x41429484d909fe 0x7c43b687ab0436 0x1e9c272843906f2 0x41607287a90a1a) (w 0x4fc0a080d101f1 0x2b1443f873081a3 0x102c08287b50f46 0x14343d384e50872)) (q (w 0xd0a0f8c0e50f52 0x1cc2272c64f123a 0x51c1e08997140e 0x7c43d88b150ea2) (w 0x3943d487b5020a 0x39607287a915be 0x1462082c2d30685 0x1abc0fe41f187d6)))))) (q (q (q (q (q (w 0xcc0ea45678d3e 0xa1a386c55b0ab2 0x1ed616882cf053e 0x145c169847f0cb9) (w 0xb4c1a3487f8686 0x108c085846a9313 0x12bc252835c934b 0x13ac240851493bf)) (q (w 0x15641c58a1893db 0x281e4f285e693ef 0x12e626084b906b9 0x252a504c0891659) (w 0xf3442b4a4f88a6 0x15f44a54857889a 0x15ec4a54a5186b2 0x2a3e31a8a5694eb))) (q (q (w 0x15dc5034a91923e 0x2972503c47f0b7a 0x19b24b4c2d312d2 0xbbc32d4a938c32) (w 0x1a343544a9f8c6a 0xccc33e41cb8396 0x37c14246a98c6a 0x19ca557c30f0626)) (q (w 0x1e8c19688d30ba6 0x1a2c35681fa958b 0x2bfe31b8a5695c3 0x2c062bb8a211296) (w 0x11aa58ac39f15e1 0x1ec41b483f7084e 0x18440658a2112e6 0x151429785f90bfe)))) (q (q (q (w 0x1b84365841f0eda 0x1e943d583a10d92 0x19642b1854c963b 0x19b44b98611003a) (w 0x166c23585a5018a 0x2c743d6853906ce 0x12044b8839f09a6 0x1eac20f8b31090e)) (q (w 0x161c3d980e50eda 0x2c763d487b709be 0x11f2580cb0101c9 0x197416784490aaa) (w 0x2cb6178811d0cbe 0x11f2598c2ef0cb9 0x9b41884b3b882e 0x29143db4b418662))) (q (q (w 0x26ca580c7a91602 0xa7c3cf83110202 0x128418b8a5705de 0x1b5c3d086730cba) (w 0x1a8c52c85a50c22 0xd6c21a8a5b0de6 0x19043b687a50f56 0x29663d9858701ca)) (q (w 0x107416988590de5 0xe7c3d18971068e 0x16fc2f5859b046e 0x1eac4e48a5906ba) (w 0xfac26f85870f4a 0x1ec43d983ed07e6 0x29440728a2907ee 0x14e451483f70f62))))) (q (q (q (q (w 0x1edc0728b1d1602 0x13640f846f38f52 0x16f454885770bce 0x19f20f8c0e50f52) (w 0x13843a88a8f160a 0x39428c885989b2 0x1bcc0f887b107ee 0x21643d441f18f52)) (q (w 0x2a4242cc6f301ca 0x16f42cd8a5b078e 0x7c442c85390d8a 0x7c607287a90de6) (w 0x14a43a8819904a5 0x285c2f584d909d2 0x10144a585770a72 0x2944230835b0b7e))) (q (q (w 0x107c3db80e503e2 0xd6c23046f38f66 0x31c213485986b2 0x1b8c364836108d6) (w 0xe9c0e544278dc2 0x31c0ee801d0576 0xd9c235854d07c6 0x17e42fe84270a5e)) (q (w 0x28ec2ee85d70cca 0x136427184e90ea2 0x107c3b687a50f56 0x2b143a841cb8642) (w 0x16941e985d71476 0xfd41ed86f0884f 0x107c268876d0f56 0x11ac00b83e68ccb)))) (q (q (q (w 0x1a2c58b868306c2 0x17742eb8249048a 0x186c06587a30cca 0x14ac2fc85ff0c32) (w 0x1db43d287ab0b36 0x13441cf84d300a2 0x29d42308427083e 0x21644a585630396)) (q (w 0x3943db86f30f62 0x109e3d9858703e2 0x175c30c83f512e5 0x31400e8af10cda) (w 0x14e41b3846b0a9a 0x13441cf84270f5a 0x1ec42b181cb09a6 0x1db43d586f31296))) (q (q (w 0x7c442c80e50b0e 0x2b7c3d9841f0f6e 0x2a3c33c41cb83e2 0x109e23088a70b82) (w 0x15ec230ca8f0cb1 0x72c07281f1084e 0x1cc4083879e884f 0x18d432e82f305de)) (q (w 0xd9c2358a570ccb 0x1ecc20f84270f5a 0x7c20e5c1cb01ca 0x72e0e587a70a1a) (w 0x1ec40f8c3f715d5 0x16b436044278f5e 0x16341b58363009e 0x1eb429685490b26))))))) (w 0x10944cd84270aee 0x1e943d58a83083a 0xe943d980e50eda 0x109e2b184df0f5e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1474695),(5,1474699),(6,1474707),(7,657604719695413264),(19,8966185102140568354862),(48,129207784038539),(52,129206173646947),(104,534854176828936409132123234440),(105,121508115734677),(114,16644423726),(130,12415672380),(175,12483526811),(176,98410317701146),(197,10133651470),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(219,14905419600110310195234),(220,99515601338502),(221,194621209362531),(229,1090000316936863790),(234,100067236438150),(235,126456052433063),(236,126455515504774),(237,126456052375686),(248,563012083009781857),(253,10994520702001000833034),(254,10994736874783114616842),(255,10994736881380184383498),(260,102266259726474),(261,128654538793098),(262,128655344099466),(269,8966131044649643204654),(288,95667176218673),(307,11289668611578937106450),(308,282280554095039643588122443794),(309,11289920815357093109778),(320,837769598330101906),(321,1089973376620331187),(322,1089971177462849682),(323,1089973376486105234),(324,1089973376620322962),(379,1139547611231781084),(385,4243233075994898808891),(400,68727060889677),(426,1139544311555596466),(434,6241755206),(438,12027736550504451858438),(470,76473265796096880548749358),(480,5838684185),(531,73148646212345940218224686),(540,1094498417932353582),(554,8634085096041432768608),(560,9335174025162094133294),(593,9187564043226314358984),(604,136903761952921),(609,139104060383445),(626,9335043359741414219832),(644,138553499295900),(645,9187582049925356470422),(663,194620672491619),(664,194621209395299),(665,1090000867430719627),(667,15705358563),(668,16242229475),(669,16242262243),(686,1044962122311188519),(691,2150183021712667094620374800023562),(693,20106703344301110340738612848971055138),(694,128654538793115),(697,13282160193960348811304),(698,13282196226605859799080),(703,950360688727310483),(708,1139543212648317132),(714,1171478),(725,544999334170198057),(731,13429734148749316948012),(732,8966176081197418266670),(733,13429788193594314162220),(784,13724918087124272185396),(785,13724936101522781667380),(786,13724936103172250435636),(818,626472923480482116803513139223),(821,8486452629091186827310),(833,14351864145614343323654),(834,563016481592983602),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3350793),(843,2269453),(846,14499591230488700059682),(847,14647165183078376472610),(848,14794739135668052885538),(849,14499591248083033849922),(850,3187043),(851,846779546028261515),(852,1139547609687875765),(853,1094477526137757862),(854,3186987),(859,544971292731129894),(863,1035908187906162790),(864,2028448957264014187361744988487686),(865,3187015),(866,1080959574590849070),(867,2990441),(868,14942313105852063088706),(869,15052993570294320398402),(870,3285347),(871,1094504467595583690),(873,2312442308819152052944432278290450),(874,132506990485703),(877,1089951383434608754),(878,3285353),(879,1080944184179867760),(883,1008925625220300846),(884,702641815480746012),(885,1116972981198831736),(891,1053922586415644778),(892,122407429021691294629068866),(893,134156727894099),(896,134156726853683),(897,8523350641186648252554),(898,122408203798455938494070850),(902,1044962122311057582),(903,9298244509318174605513),(919,684627416971264024),(935,47834259341382),(951,50583038287901),(953,819735405792378934),(955,837749804301860922),(957,80273610948672),(959,14362771542),(961,1008886590141939808),(964,58830785011792),(966,837771247530205330),(968,4464634540573453688881),(970,126455515504777),(972,12081062034),(974,16912908412),(986,8929061901822569136274),(1065,62128917135430),(1066,6980165699),(1067,14832836817),(1068,123709353738286),(1069,9150621011627119288416),(1070,9150666047626010296409),(1071,483350),(1072,846779546229465235),(1073,103366643826715),(1074,1094503917638443206),(1075,119311441690777),(1076,544999334170386520),(1077,2028448957264014187371642338213922),(1078,100615380738099),(1079,483342),(1080,1058448728514674830),(1081,102814672461867),(1082,828762948495417479),(1083,1094478076094898346),(1084,62126769504303),(1085,1080949679992873053),(1086,101167351095319),(1087,9187577480348923600956),(1088,481917598943272974),(1089,4464621021529240969264),(1090,73450951463264430974533678),(1091,1094477525801844870),(1092,562985691509096496),(1093,1135043461982617785),(1094,102816283074587),(1095,3691192334),(1096,837771247731761298),(1097,68723839295544),(1098,1139543212648366288),(1099,68308736531263476317208622),(1100,1121523864993988761),(1101,1121523865665077401),(1102,1139547611231568050),(1103,851266649557827642),(1104,1139513522008596634),(1105,963850593868234838),(1106,56630755123222),(1107,139103322218696),(1108,1040432131049119914),(1109,1117010367546572857),(1110,1040432131183337622),(1111,1121530462063755417),(1112,1117015865104793657),(1113,1121496924475826326),(1114,14315123807345938333762),(1115,1139547611231617208),(1116,846779546229497995),(1117,103366643826827),(1118,824241204979908742),(1119,1058448728581857446),(1120,1062978718233223343),(1121,1139547611231699122),(1122,1094504467595583658),(1123,9298280537558256320614),(1124,1139547611231748312),(1125,9187528005075795230806),(1126,1044962120432017583),(1127,1040432130981970062),(1128,1134992872366907451),(1129,68723839205405),(1130,8929061886975671803965),(1131,1117024656030490688),(1132,133046746112064),(1133,9187451394952519974969),(1134,544997684231585830),(1135,95661270106158),(1136,116560246309013),(1137,123155772080155),(1138,842269899086741643),(1139,1117025214578606256),(1140,842274297670213779),(1141,132505715417264),(1142,5838954521),(1143,222108463186019),(1144,1135030261869445213),(1145,138554573168849),(1146,35737886384145),(1147,8929287095548503801968),(1148,102816753819802),(1149,16616688732438838669006218255830958086),(1150,2028404384168011861222355525255174),(1151,128101225758776),(1152,1053908840372183095),(1153,12684107832),(1154,1116976274834137143),(1155,9150422825756194070571),(1156,132505110683753),(1157,463901001343385614),(1158,563016481593065532),(1159,1085497266327126161),(1160,463924642386993199),(1161,129207784136843),(1162,66524816007216),(1163,544997684231733304),(1164,1139543212648317098),(1165,1103505068840812700),(1166,139102985822269),(1167,1139544862318485724),(1168,517967838720778295),(1169,139100838338653),(1170,139104060407989),(1171,517946946456313882),(1172,486447588594638895),(1173,517972787932512298),(1174,139102986403949),(1175,463901551636135983),(1176,132506722107501),(1177,9187451427388851503174),(1178,1080959577744744497),(1179,1080943079768596527),(1180,563012083009683516),(1181,1116927895785627673),(1182,563012083009585200),(1183,702630265642000443),(1184,121510599164104),(1185,9150670557827942711496),(1186,136904298930380),(1187,100616455241779),(1188,1062960574143217728),(1189,9298280542513307254996),(1190,544999332425170969),(1191,101717040849048),(1192,9187577558973267247304),(1193,8486326530506415587462),(1194,1135043461982617789),(1195,132506252378321),(1196,8597223194669492920498),(1197,1094477526070509718),(1198,1094477526070542490),(1199,4169401060955410587718),(1200,1103485275349622938),(1201,5436432410),(1202,133605831188693),(1203,74962256293718162583216328),(1204,8892393603553398472750),(1205,1094498968359362743),(1206,828762948898046099),(1207,563016481593032760),(1208,68725986967626),(1209,30226244881179669325561862),(1210,309521583517061521460642988061),(1211,127007620407462),(1212,1099011915513651410),(1213,68723839270941),(1214,138554371817693),(1215,134698295427160),(1216,563012083009732682),(1217,1121528813870252208),(1218,6174621755),(1219,247614305056154502556540813318),(1220,12415672368),(1221,123709622419609),(1222,8892267458776856535065),(1223,7181402141),(1224,9298244509318241820880),(1225,7181451306),(1226,134702725243050),(1227,213009),(1228,62871522110311706454532236),(1229,68725986902042),(1230,101712946692184),(1231,385050),(1232,6174687291),(1233,1099011914909311159),(1234,63227757641747),(1235,544997684231815238),(1236,7181320218),(1237,9335151500564067975214),(1238,69521204589670402100478086),(1239,62129655578721),(1240,68727262249057),(1241,1269782),(1242,8523413676186859257991),(1243,68725987016733),(1244,116004383023174),(1245,436899747296108626),(1246,237590),(1247,6936777508116310212654),(1248,180241),(1249,6510280733),(1250,48384350666807),(1251,5838921754),(1252,8389402712),(1253,563013732679901276),(1254,9187577559523492823249),(1255,6510280777),(1256,127008761258150),(1257,66526963793945),(1258,4612231004565807792185),(1259,103916265390126),(1260,14831853656),(1261,76171514199766513923891408),(1262,76473487400253687496016073),(1263,136903762043084),(1264,14026358854),(1265,5838921742),(1266,14026547288),(1267,2028448957264014187361744988528646),(1268,12027736550504988753992),(1269,1008901982431936558),(1270,563003285574426704),(1271,68723839295536),(1272,47832514355250),(1273,8560329705974331408583),(1274,62129655521328),(1275,1044962122311344342),(1276,1035929081647349934),(1277,134156726853715),(1278,3959832618),(1279,130299712045153),(1280,891353100192596835057327996998),(1281,14160846940),(1282,623996742240588306150480822446),(1283,76473745654670720973348961),(1284,247613398103517356855681761295),(1285,9187573055923462873301),(1286,56630755123282),(1287,7181320251),(1288,1121529913046130869),(1289,963882484068057287),(1290,134698563895393),(1291,1062978719843057746),(1292,1044962122311319752),(1293,116004383023126),(1294,9150666051479267770566),(1295,4027015210),(1296,1121530463808970968),(1297,1103484725191131290),(1298,284756435280554673344960806918),(1299,972895731106103367),(1300,8389402704),(1301,14563418204),(1302,14832836705),(1303,9298276039463033012434),(1304,62870046267194771252543623),(1305,7584096348),(1306,62128917282904),(1307,11476099122),(1308,134698563764284),(1310,557139516568277056614746669084),(1311,1121529911972389045),(1312,13466573562360965169186),(1313,35738087784477),(1314,1080959576469938222),(1315,14563418192),(1316,14563549281),(1317,66524816048153),(1318,8389533793),(1319,76171514217785310546993368),(1320,9298280542513911234761),(1321,5369315345),(1322,6510166033),(1323,12081020974),(1325,129758144512204),(1326,132506990485680),(1327,14610325769466728251436),(1328,108807788399861599707005000),(1329,9003074053146342563886),(1330,1139544311555875029),(1331,1094504467595583709),(1332,562985691509047338),(1333,1121528814205984976),(1334,10402627666),(1335,6174687261),(1336,119302850658359),(1337,9335147005764091478195),(1339,237585),(1340,35737819283481),(1341,101167352135815),(1342,8929066404872709161106),(1343,1474731),(1344,1139543212648243401),(1345,7181402194),(1346,1085489020191482032),(1347,9003105606938889191635),(1348,66524815949849),(1349,8633918497494601515146),(1350,5838708761),(1353,563013182588420181),(1354,76171477315286115515269330),(1355,14160846907),(1356,11326598117525976858630),(1357,32989308665885),(1358,563016481593114706),(1359,1139547610493149365),(1360,75263934283220617913843758),(1361,1000289707586632952700958244898),(1362,5838921757),(1363,76473708761179823231574216),(1364,133605831123122),(1365,117661972979863),(1366,8633923006042299809963),(1367,8929070911221921120426),(1368,72544183036799307769004078),(1369,130300517449820),(1370,66497229585940075653529739),(1371,15089828501748159987722),(1372,1012672734756945604285477224482),(1373,20771641885506027784754795814830178338),(1374,8389484573),(1375,9187573055923462799573),(1376,2028456387322249135360833805762570),(1377,9335151500564807139374),(1379,8301818548025683533870),(1380,262474119589653374185372729350),(1381,123616539322239865447612450),(1382,11878801464),(1383,1085497266527543352),(1384,134156727500883),(1385,1085494518957662409),(1386,3689745179342975287318),(1387,20106885878549323872915251850792763410),(1388,8707881128468557938734),(1389,63228093325341),(1390,8389279773),(1391,123706735771694),(1392,2028384577127457100133599765872650),(1393,98414076256338),(1394,63228093325338),(1395,66526292623385),(1396,73450914556247342731542574),(1397,563012083009781840),(1398,9335169527061367455956),(1399,13318846477486608433158),(1401,237582),(1402,91819019985034),(1403,563013731270271005),(1404,1237018),(1405,1139544860908806301),(1406,1135039063265132748),(1407,1121531011685269550),(1409,483345),(1410,1139514621251788846),(1411,247614305093043486554576797702),(1412,30226355602178159979806738),(1413,2271899778577775247328590166507564),(1414,2271899778577775247328590166507581),(1415,2271889873848535090615370251567138),(1416,101167352135706),(1417,563013732679901244),(1418,129207783759947),(1419,20771479616325677961960456857401491490),(1420,30226355602178159979806743),(1421,1139545411738632373),(1423,103366642786331),(1424,14462706768234112671750),(1425,15089733908562725429258),(1426,1062978719844114637),(1427,110016824881923523581935690),(1428,270248416523952154),(1429,21011026356650375228764521093730361361693957013538),(1430,75264155639668451246006425),(1431,48384350699527),(1432,1121530462130856117),(1433,846779545692643467),(1434,9335115471767049838638),(1435,19109944604262466171681623185107206178),(1436,139103053611165),(1437,972895730300797011),(1438,7584096344),(1439,1058449279075721355),(1440,842273747780214938),(1441,4612231016109069262889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084002,get4 s2084002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3944a58aff0cb1 0x72c3d487b7084e 0x138459a87508de3 0xdf459b46f389b2) (w 0x1bcc5418a35083e 0xfdc42985d70b4a 0x1e942a285770f62 0x1ea41d280e50eda)) (q (w 0x72c3d785630de2 0x109434746f38f66 0x1b2c3d0830303f2 0x1eac26e84db075a) (w 0x16942c9876d0f4a 0x54c0fd43038b1a 0x1094027868d0d62 0x84c1818a8309aa))) (q (q (w 0x164c2c6836b06c6 0x1bcc3d6852d0a92 0xe943d9876d0f4a 0x1bc43d481cb0f5e) (w 0x118437843ad8ac6 0x28f21d6c3ad01ca 0x19b2230c4d909d2 0x175c2308a830be6)) (q (w 0xeb41d287b31562 0x72c3d787b10b4e 0x3944a585630aee 0x11863db83ad10b2) (w 0x252a378c36715bd 0x14b437885490ac6 0x1ebc3d984610f5a 0xeb442c80e50396)))) (q (q (q (w 0x1e84332885e88c3 0x295c28686a90f4e 0xeb423088a701ca 0x26fa332c0e50af6) (w 0x1e8c1a1831705fe 0x135c2fe814304b2 0xb4c32c8611083e 0xe9433287b30cbe)) (q (w 0x2b7c07281cb0f5e 0x1b1c2dd4665875a 0xef42e782131402 0x15242c685930706) (w 0x1eb429686f107c6 0xeb423086630cca 0x1eac0e587af074a 0x72e3d980e50c82))) (q (q (w 0x27221d6c41d1449 0x1a0220ec1cb08fe 0x13842d28751160a 0xfdc51a85d709b2) (w 0x158c32985770f62 0x10743db81cb08fe 0x29240e5446181ca 0x173c50387b08b9f)) (q (w 0x10743db81cb01ca 0xfdc44a87b08b9f 0xfac2f6466587d6 0x27dc23985588d8f) (w 0x72c23085cf0a76 0x10743d444618f52 0x17045318516883b 0x194c3d4847f13be))))) (q (q (q (q (w 0x3940e5841d0f6e 0x194e20f8a0c8b9f 0xdac1b183030a2d 0xe9429687b70a92) (w 0x158c2e787af084e 0x1eb432987a70f52 0x72c3d9847f08c2 0x1edc332851a884f)) (q (w 0x72c23f87a9083a 0x1b9c0e54427884e 0xdac1b183028b9f 0xc0a332c52d074a) (w 0xfa42a783f30032 0x1edc2e7866507c6 0x1ebc1d2852d083a 0x1ea423087ad084e))) (q (q (w 0x107c55043038f66 0x39418184ab0f4e 0x16e20e5c7b30396 0x14d41c589f708de) (w 0x142c305430390ca 0x109e3158b30883b 0x15ec0138a6705ed 0x19f4582875088c3)) (q (w 0x19ea237c4d909c2 0x4040c6450b8b4a 0x199613d83108b9f 0x2caa378c47f13d5) (w 0x161c2dc830306f2 0x17c43b687a50f56 0x1ea44dd84170396 0x26e430446f388fe)))) (q (q (q (w 0x1cc63d6853706ce 0x225631582750c19 0xbda378c6f10f6d 0x1ea44ef85c113b2) (w 0x72c37880e508fe 0x118433585b89373 0x11863d3847f072e 0x11fc3d4895f0de5)) (q (w 0x118418187ad06ce 0x1e9c0e580e50de2 0x247c3d843039372 0x1184379830309b2) (w 0x72c37880e50c4e 0x28d2181c9b90f4e 0x1ea42bb87b108de 0x1bc4072862708fe))) (q (q (w 0x13644d544618396 0x118432d82d30dce 0x72c37880e50c4e 0x14dc236860888c3) (w 0x1bc4072862708c2 0x1cc2237c3030396 0x11fc23787a708c2 0x72c37880e50c4e)) (q (w 0xfac49843038606 0x118626f85150cda 0x1ec42bb8a210c22 0x137c18180e5146a) (w 0x1694442446f8f52 0xfdc0f885d70f5e 0x3942b185770f62 0x19ae3d484df0396)))))) (q (q (q (q (q (w 0xf8a373ca210d89 0x33436983f306fa 0x16b4378c99b086e 0x22143d783a51506) (w 0x1b9c308866d0b4a 0x72c2f887a50f56 0x1ea426f830301ca 0x1bec541446f88de)) (q (w 0x1bce3d786e78a6e 0x1bee3db8a450f51 0x14ac2a483db0a31 0x105c268839f0b36) (w 0x15f437985b9004e 0x137c07281cb0df6 0x1edc23787ad0f52 0x180450b40278ac6))) (q (q (w 0x2a0a237c5b9082e 0x11bc3d783a50de2 0x1ec42be835d0766 0x18a433685a51466) (w 0x1e943d580270c22 0x137c07281cb0be2 0x9e3db89eb0f52 0x72c26f896908dd)) (q (w 0x19643158a568b73 0x3940e580270c03 0xe8436440278606 0x119426884870902) (w 0x14c430486e1082e 0x120629585f10b0e 0xfb402480190d81 0xfa420c842107e6)))) (q (q (q (w 0xe9454187891336 0x11ba00cc36709be 0x19b42d286c50afa 0x643d784810c22) (w 0x1eb41b385490a9a 0x1e943d585630cd6 0x137c07281cb0eda 0x196407240198f52)) (q (w 0x15a458b446f8606 0x14c43d18549064e 0x27b424386c90dc2 0x1ec41fb8a350b62) (w 0x1e943d5865f0b72 0xc0c07285f10eda 0x1eb41b385870ce2 0x19b42d281cb110a))) (q (q (w 0x137c00c846f0c22 0x11744f044818f52 0x19b42d284610bce 0x2a0c2d387b109be) (w 0x19b424087af074a 0x1ea426f846f0c22 0x663db80270032 0x2ba2013c3270685)) (q (w 0x1ea2230c35f06ce 0xcd4283446f9466 0xbde31382f70cf6 0x11bc3d885770de5) (w 0x72c18186270cb2 0x19ea240c0e50032 0x1ec424085bd13ae 0x64313865d08de))))) (q (q (q (q (w 0x11be07281cb0606 0x197423784d91585 0x72c18180190c4e 0x2a1c304401981ca) (w 0xd9c2a4852b0607 0x158c42c850d0f4e 0x10e4237c57b0f5a 0x120607281cb0032)) (q (w 0x1a32243c50d0031 0x14ac56c4569818a 0x19b42a485a50b4e 0xd5c28687a706ce) (w 0x15ec3d685630f6e 0x3940e580190872 0x27e2240c4810c22 0x62426945b984f6))) (q (q (w 0xe9c047898708d6 0x1e9c23083e307ce 0x16c42d387af090e 0xde43b687ab0cda) (w 0x120432c86110f6e 0x72c00c84390976 0x174c46f446181ca 0x196430887b70cda)) (q (w 0x12ec240865f05a6 0x3940e580190872 0x15f4300446188c2 0x10e425d84610f62) (w 0x118607280190396 0x1e9c563821b0a51 0x136407284bb0a1a 0x6421c84e90ea2)))) (q (q (q (w 0x86e23087b70396 0x86c313846f0cb1 0x72c00c84390976 0x16fc1ae401981ca) (w 0x72e31b865c81cb 0x86e126869d0d69 0x189221cc57703b1 0x11862fc85ff0522)) (q (w 0x11be32f82f10e19 0x64a240c2a51445 0x1704576448782a6 0x3ec0c845d386ba) (w 0x18061ac85068bcf 0x19ae12282490d21 0x188234ec143031d 0x2502310c6c90dfa))) (q (q (w 0x10fc31046b5878e 0x18a430446c58536 0x19b2379c4290de3 0xd72362c6730d8a) (w 0x130e2de8a810986 0x10237dc11110bd 0x9dc30646fd804a 0x1d4635c82668e63)) (q (w 0x10c23b6c57708dd 0x170c57647a9888a 0xd6c2e347ab86b6 0x19442ea83468f5b) (w 0x107c23345d58a36 0x1ec620f84648f5f 0x174a3dbc8870621 0x96416545d3914e))))))) (q (q (q (q (q (q (w 0x221631a865c90b3 0x18f246fc6350cf9 0x14d450e4931889e 0xbc06e81a892bf) (w 0x1f3c19a875292d3 0xc4a4d5c4df09c2 0x7ac11349b98402 0x26fe18e83449377)) (q (w 0xc524ebc2e90f99 0x12744e449e18406 0x27b629a85a293d7 0x1f32500c1eb0461) (w 0x15c458b4a07893a 0x53c347456f8ade 0xb8c01345718296 0xd0c14b8670804f))) (q (q (w 0x8ec3454a17864e 0x5443464a238472 0x13e41ae4a25829a 0xef42dd4a3b89fa) (w 0xc641708342947b 0x8e411d81b6948b 0xc4c150831494af 0x34005877294b3)) (q (w 0x11143044773800e 0xcd433f4a63889e 0x2a0604b823294eb 0xc4a543c52b0ab1) (w 0x11142174a8f8406 0x2a86150867c9523 0x2aaa558c20d0469 0xf241d74aab888a)))) (q (q (q (w 0xc42561c5a30b3a 0x5640c14ac584fe 0x172c3674ac781de 0x9d4315860a95b3) (w 0x190e321866c95bf 0xc3a4fdc9fb1301 0x602574c31301be 0x12cc39e4af180ea)) (q (w 0x8a257fc2d91162 0x293c32c4b01837a 0x2c162c0894a949f 0x6b258ec2a10679) (w 0xa941404b2b81b6 0x23f2598c60f0c12 0x80453e4b358422 0x2cde12589ee94fb))) (q (q (w 0x8d25a2c1cf059d 0x15825a3c1ab0352 0x7d411241d583aa 0x2bfe57f87c09693) (w 0x23f25a5c2090b45 0x141a5a6c1c90382 0x2d3e33e867b07a6 0x2d4632f85630bb1)) (q (w 0x2d4e308847f0cb1 0x23f25aac2610579 0x15825abc34f0a7a 0x15825acc02b005a) (w 0x6f442c4b5b8062 0x2d762bb855a90b3 0x251a5afc8eb01c9 0x15540ec4947837a))))) (q (q (q (q (w 0x2d8e31389a296c3 0xa842d0830d0501 0x170433c867b078e 0xc344ef8302861b) (w 0x189c305860901c6 0xa7c3cc430d94c6 0x38c18685a18cba 0xc36313860b0c12)) (q (w 0xf262ce83c90b45 0xf9a5b2c46d0605 0xfec2ee4b6786ce 0x2dae049819096d3) (w 0x1f0439e8b6d8202 0x2dc611f834496df 0x119a5b9c3fb0e35 0x1e40c74b758222))) (q (q (w 0x2de604989e296ef 0x298e5318b650c11 0x298c30580e30b41 0x267c00c45a18c12) (w 0x2d965b5801894c7 0xf925bdc0fb16d5 0xd9c1f44b7d87ee 0xf242e5859c96ff)) (q (w 0x7ec34686b09703 0x2c00386da9707 0x2c0038776970b 0x6ac0d4822e970f) (w 0x2bd25c4c00b000e 0x176118822f00ba 0x17257ac00d170d 0x345c44b8795d2)))) (q (q (q (w 0x2e1e5c383129713 0x19fc33d84530c75 0x2e36006877a9717 0x2e325c7c201000e) (w 0xb425c6c0070016 0x222a5c8c1cd0232 0x17225c9c60b1552 0x2e562f485ed079e)) (q (w 0xdd25cbc3f90a31 0x14d42b04b9993a2 0x1fbc1b387e89737 0x2e7e29a855a973b) (w 0x18325d0c2a7061d 0x111c2174ba381c2 0x2e8614f8ba0974b 0x2e9e26f84e10ed5))) (q (q (w 0x1caa5d4c1a905a1 0x17b25d5c769093a 0x13843aa4bad92ae 0x16f42f44baf8fae) (w 0x2ece1d283e29763 0xfa25dac3a507c9 0x7341684bb786be 0x2eee313867a9773)) (q (w 0x2ef61d383a1130d 0x2b0a5dfc3d30b8d 0x18445684bc18406 0x23c65d388f095a3) (w 0x19f25d1cba31589 0x10ba5d3c67b177e 0x7441194bbf8a1a 0x10341ae4bc396b2)))))) (q (q (q (q (q (w 0xbc1194bc5880e 0x2f265958bc78052 0x141a5e5c2cf0596 0x114c59c83cd114e) (w 0x19741cb8580979b 0x2f462c0865e979f 0x2a1a209c35b0825 0x18c1884a8786be)) (q (w 0x2f4e15282af132a 0x4e25eac5650bb1 0x255c3874bd7807e 0x5401c4bd986b2) (w 0x28c28d83e7070e 0x2c6c48f403987f2 0x2f3433f43878b7a 0x15dc2f4491f8cf6))) (q (q (w 0x2f3603c82309637 0x2f6e31a83330cf5 0x196a5eec5bd0cf5 0x2f7e31a867d054e) (w 0xd725f0c3a509a9 0xcdc33e4be3881e 0x2f9e4ef8a9097cb 0x10ba5f4c1f50b1d)) (q (w 0xd725f5c375000a 0x153a5f6c5bf0af2 0x124439a4bef8a5a 0x12443994bf18fc6) (w 0xe4c2c24bf38f9a 0x1224248873c97eb 0x1d24245882497ef 0x127439d4bf997ee)))) (q (q (q (w 0x38c1434bfb9016 0x10525fec2a50c0a 0x183a5ffc35906b6 0x2fec40b4c01882e) (w 0xe944224bf997f2 0x301615282ca9807 0x301e3a3848b1045 0xa1a02fc05f045d)) (q (w 0x302616782cb01b6 0x1d202fc05f0465 0x19fc02b83d787ae 0x2d7a605c183030e) (w 0x197c5ca865b089e 0x303612585da96bf 0x2caa139c2730621 0x303e18883130402))) (q (q (w 0x176a608c2031329 0x1da496c4d9125a 0x8c0204c1380b6 0x305e0788140982b) (w 0x131260cc63906b9 0x2aaa60dc35706b6 0x2fdc5fd447188e2 0x2b1e1988ac69557)) (q (w 0x2ee23ccc00d0f31 0x69c5ab4bb98242 0x1b4e1a686d296af 0x2e0a310c5430c41) (w 0x12945964b838346 0x2c5e2a08b16894b 0x2d322b7c53f0add 0x14fc2b54b2d8342))))) (q (q (q (q (w 0x49c00281288ad7 0x4a613f8ba2824f 0x277253ec00914f9 0x2141f349dd86ae) (w 0x182a5a6c36707f2 0x1e825d1caa90c7e 0x7343da47a1933e 0x219429a89f297ef)) (q (w 0x2fee296854a93e7 0x3076019855503b5 0x1c2260fc3f90e51 0x17c1064c2187f2) (w 0xd5c2e44c23845e 0x30961b3854c8b93 0x309e03c81bd0465 0x20f2614c2a10599))) (q (q (w 0x17242c14c2b86ce 0x30b6070860e8b93 0x1612617c2711719 0x2332618c55b13a2) (w 0x2142619c56306be 0x82261ac83d0aca 0x30de2ce859b00ce 0x19f261cc2af0cb5)) (q (w 0xa941664c3b89fe 0x15944214c3d8cb6 0x345a34c3f906a 0x2c00686ea9883) (w 0x2e642b046eb800e 0xe7c1d289489733 0x310e30988189293 0x80c5c34c45902a)))) (q (q (q (w 0x312606c815c988f 0xb32021c39b0085 0x9ec5c94c4b823a 0x313e20f85f8989b) (w 0x1c005800d035d 0x314e136879898a3 0x211a62ac00d0351 0x1b0262bc84b0c26)) (q (w 0x13a43b345a98b52 0x2b861088ae098b3 0x1af262dc1a300a6 0x184c3e646bd8d42) (w 0x57262fc7cb18bb 0x3186574831300ca 0x1efa631c1030f5d 0x15943264bf397e6))) (q (q (w 0x319e07f868e98cb 0xc52634c2510461 0x25c11a4c6b98a6 0x31be01882ce98db) (w 0x9ec355802f0599 0x31ce62982cc98e3 0x18ea63ac4910f5d 0x1eb65d38b8b0f5a)) (q (w 0x31de29b83710abd 0x31e60158029059d 0xe461c983910cbd 0x31ee13d826d0c79) (w 0xc5263ec1cd0469 0x3641664c7f81b2 0x17262e48b949903 0xb2a641c11f0599)))))))) (q (q (q (q (q (q (q (w 0x11d40924c85839e 0x134c5688670990f 0x15bc246864a95a3 0x98415f456f962e) (w 0xaac16382f49913 0x11ec32f8a210abe 0x3142645c57708ea 0xbbc6284c8d9742)) (q (w 0x32461998310991f 0x1cba649c2f50cb9 0x1cbe003800b001a 0x3400580070ded) (w 0x32566288ba28def 0x196a64bc5770e19 0xe944c24c998c4e 0x32760ed805e9937))) (q (q (w 0x327e08881010e75 0x32863eb89d30e69 0x328e41189d30e8d 0x2c00680070f05) (w 0x60c02b8074994b 0x51c3aa4ca7830e 0x1cd408187d49953 0x1ccc08187be9957)) (q (w 0x4043a04c9f993e 0x2ed43e34cad838e 0x3e005800e995f 0x8a25c2c00d1709) (w 0x32ce0408cb1838e 0xfa265ac23d0689 0x32e61b38cb78126 0x2cd265dc1110581)))) (q (q (q (w 0x32f611482250096 0x1adc2a586110e01 0x9d41aa47018c9a 0x330616c8342997f) (w 0xc14183804f03f9 0x45c08d81aa83fb 0x2f4c43081a89987 0xb2c166802f055e)) (q (w 0x8a2662c2a50556 0x24c2434cc78126 0x5fc0398504890f 0x21c3464cc98306) (w 0x33364bd875c9997 0x2ae1ca80ab0081 0xf941b383a51069 0x9043f94ccf87ce))) (q (q (w 0x95405d4241926e 0x334e13d860c99a3 0xc7440c8c3b0eb5 0x20438c4c3b863e) (w 0x335e27586c899ab 0x1bfa55cc3271571 0x13ac3654cd98cd6 0x12644e744eb89de)) (q (w 0x335e2778cd6939f 0xb3a30ec61d0d91 0x302266dc1d30232 0x22ac1a14cdd8be2) (w 0x190e321851499bf 0x1762670c1591145 0xd72671c64d0cce 0x8141184ce593a2))))) (q (q (q (q (w 0x239604a88e499cf 0x8ca674cb591731 0x275428b4ceb839a 0x53c34149d58686) (w 0x33be2bb865a99db 0x337a678c4bf0cb9 0x297a66fc7e9063e 0x2fb42f54a5f8d3e)) (q (w 0x12fc4e4880a99e7 0x18ac3bf4cf588fe 0x1cec67a865d19ef 0x33d644982d305b2) (w 0x11fc25f8b3d1015 0x1efc67a8cde99f3 0x224c3f44cdf8fd2 0x1a7c35781fc99eb))) (q (q (w 0x203453489ef041e 0xb5c16a831f0efa 0x205413087e919ea 0x7f610e8cdf0f7e) (w 0x224c4558cf70c15 0x1a7e2c387e90a6e 0xfe4357ca471441 0x94433787190c22)) (q (w 0x15dc53585ed0b4a 0x11fc67b8a20948f 0x291e52383eb0a36 0x19bc2b18b530a35) (w 0x204c2d381f107ee 0x7c6405831f148e 0x197c3088b131195 0x1cec0f884bf0cba)))) (q (q (q (w 0x224c16988ab05b2 0xc7c3df869f0a8a 0xc1a0f8c1fd0fd2 0x1a7e18f81fd82a6) (w 0x1efc0f8881504c2 0x6320f8c7d50fd2 0x2da2523c307056e 0x2aa42174a698496)) (q (w 0x1e45004b538c1e 0x8ca500c18f0612 0x330439d4b6980f2 0x1a0a67ac7bf19bf) (w 0x96434f4cfb821a 0x7c63ea87e903e2 0x1dfa54dc3231535 0x1b4c2694cfd866e))) (q (q (w 0x340667e881899ff 0x2eec33e83d30971 0xb4c45586270cba 0x206411b8d01068e) (w 0x23fa680c7e903e2 0xe542f648ff8c22 0x22ac1a34d038736 0x341e0a98a009a0b)) (q (w 0x340668087d5062e 0x4fc0a080eb0255 0x342e317877e9a13 0x7c440c8d0d8cfa) (w 0x343c27f850e9a1f 0x21ba0f8c1f11032 0x7c2687c23100f2 0x7e418441f19a02)))))) (q (q (q (q (q (w 0x1d6c4df87e883f3 0x340611b87d503e2 0x1d6c0a2831d1401 0x7c468087d50fd2) (w 0x340601581da83e3 0x33d40c682ff057d 0x1cec64f87bf05b2 0x7c63ea87e903e2)) (q (w 0x1fa267accfd1a19 0x189267ec237068a 0x12c3414d0d8876 0x21bc1858109021a) (w 0xb5c345815310be 0x1df440687fb068e 0x8dc3df881504c2 0x33f43f483190636))) (q (q (w 0x7f613081fc99fb 0x54c18581eb1a1d 0x1f543df881504c2 0x7c60f887d519fa) (w 0x1a041ebc19507ad 0x3541528183030a 0xa24141800901be 0x60c1eb81848507)) (q (w 0x2cc400480df01aa 0x19f433f860317fa 0x7ac18442838506 0xf5e5e285288513) (w 0xc2a340c4bf0c66 0x189c33e4cfd82ae 0x344627085189a1f 0x1a0c046810d0321)))) (q (q (q (w 0x291c511814b029e 0xd0a0a7c343068a 0x89a0a7c14f05aa 0x1fec0a74a478126) (w 0x1efc0a7c77d101a 0x20643f4831f0f4e 0x15d2689c1f10faa 0x34562a5854f06fe)) (q (w 0x17ac47583d306b9 0x346615c81909a2f 0x346e16e81bf0579 0x347611582bb0325) (w 0x1a2c0a5c14b19d9 0x33ee0848cfa99db 0x7cc0e281bf11f5 0x126428a4d1f83da))) (q (q (w 0x348e0fa83049a43 0x53e3df814f0fd1 0x230c40882591a45 0x53c3ea4d25861a) (w 0x204a0a7c1f10f4e 0x169411b823f1636 0x20440fa858f044a 0x203c692852b0a6a)) (q (w 0x17ec68685fe9a4b 0x349e37f852f1a1b 0xb5434586910d4a 0x14d41864d2985ae) (w 0x8ec04388fa9a57 0xbf41158225002e 0x71c696c6b70582 0x1fec6964d2f8636))))) (q (q (q (q (w 0x34b618d877d101a 0x14d430588ff0ab5 0x16ec11f888091ff 0x164c2c783b9009a) (w 0xbf447d88ff1022 0x1a4437a87fb04b2 0xc643be831b101a 0x19441418bf88773)) (q (w 0x156c4e885631672 0x1d6c18b853511fe 0x1fa43ea814f063a 0xa0e68988ab102e) (w 0x164c18580510ad1 0xafc141881103ea 0x1a2c35281bb0772 0x6f40e281bf036e))) (q (q (w 0xc6418d85f11a5a 0x205c4558d2f101e 0x344c33187e9029e 0x1f543df81f10f4e) (w 0xa0e3fd880d0efa 0x32434681f319f9 0x52c18543b98bfe 0x1a941dc852f03ea)) (q (w 0x346c0e281b70d16 0x205413082bf16aa 0x20343fd8d2f0506 0x7c43d387bf0efa) (w 0x1f540a783190636 0xa0e45588170fd2 0xee625c8a790e75 0x158c4098659047e)))) (q (q (q (w 0x14ac29b854b0b7a 0x343c28085030606 0x71c2a286271776 0x189422084d28ad3) (w 0x5c34680c90bfa 0x8a437f81f30602 0xcfc0db8691044a 0x9845aa82c305ae)) (q (w 0x1fec0e38569102a 0xc5c331877d101a 0xc743ad83190636 0x2fa440845698c82) (w 0x1404181852b0a6a 0x189c5dd8d0f0b4a 0x2d246944625901e 0x98418d82bd067e))) (q (q (w 0x55c0aa868c8deb 0x343429781f50616 0x1a2c34886a50dfe 0x1bd40e281bf036e) (w 0x15a4312881504c2 0x198c3be880d0ff6 0x1d6c18c831b062e 0x53c1418641063a)) (q (w 0x1e9c3df87d50fd2 0x8a20a7cd1303e2 0x5c47d4155846e 0x2360468cca8507) (w 0x79c47d804d09ad 0x183c30884170c9a 0x20343fd85350c16 0x5c11282590efa))))))) (q (q (q (q (q (q (w 0x1e9c11587bf0582 0x349a2b4c7d503e2 0x16f42f546258dc6 0x204c38c84110deb) (w 0x332e11b823f047a 0x34364088cfd8682 0x242c3be87fb0119 0x34340fa834114ae)) (q (w 0x1df4406825b04be 0x89212fc1c7057a 0x8ec1414ccb9996 0x89411582c1009a) (w 0x332c40882838b22 0x1fec17e867f0b4a 0xc5c0e3877d101a 0xc743ad84ff0636))) (q (q (w 0x97e0e386b704be 0x10442f585a50505 0x8f411c88130e32 0x7d41a08237047e) (w 0x20343fd8cfd1022 0x53c3f488ab0efa 0x1efc0f887a71a26 0x16945f44ccb8faa)) (q (w 0x1a9420881bb0bd6 0x8f451188130e32 0x20441a08237047e 0x205466581bd11fe) (w 0x203412c826104b6 0x22ac12f880f0efa 0x344c0a788170fd2 0x1f543df81f10f4e)))) (q (q (q (w 0x96c6918d0c84b7 0x344c0a787e91156 0x96e3ea81f10f4e 0xd744e881bd0ad1) (w 0xbfc18d85350b82 0x22ac12f880f05fa 0x19fc0f887a7102e 0x1d6c27f867d0c5a)) (q (w 0xc5c0a787e9063a 0x1efc130881504b6 0xa0a1a0cd130faa 0xa0e3be880d0ff6) (w 0x1a2c35281bb17d1 0xd044088283037e 0x98417e867f0b4a 0x22ac12f877d101a))) (q (q (w 0x1efc0f887a7102e 0x13fc18c831b062e 0x1f5412d831d0eb6 0xa0e0a78d130fd2) (w 0xbf629a862d19c9 0x14bc17e85fb1029 0x6f40df868b0d4a 0x203c3be880d0d6e)) (q (w 0x1a2a17ec6111022 0x170417e434199f6 0x97c408867f0cfa 0x55c346425f89fe) (w 0x1fec15f830b018a 0x7140df81b70efa 0xa0c12f81f50d6e 0xc6c18e83190eb6))))) (q (q (q (q (w 0x1fa4455825b062e 0x1efc3ea877d101a 0x53c68981f10f4e 0x113468b4157902e) (w 0x7b60f6834084b7 0x1fec185819303e6 0x7ce049877d101a 0x19642b1854b1a49)) (q (w 0x1efc66f8627097e 0x343c27f875a84bf 0xc22141c317063a 0x20343fd825f1a3e) (w 0xa0c0a987bf0efa 0xc1c12c88c30a56 0x97e3f481530506 0x2d540a981bf03e5))) (q (q (w 0x327c15f428384c2 0xd0c18c828285fb 0x9840f942838f7e 0xb540a987bf102a) (w 0x97c40a828305ae 0x7c43d387bf0faa 0x1fa40ab814f1a26 0x137c0a98ad0829f)) (q (w 0x7c65c982cc82af 0x55a0f9c5351731 0x1dfa0abc15302c2 0x1b5c250425f85de) (w 0x10245f142838d46 0x1286049886e8683 0x28e443f45698f4e 0x1b5e07d885e8d47)))) (q (q (q (w 0x2d14165805f1791 0xa9c33d487f839e 0x17c5e548ff8556 0x17ac52e891e9473) (w 0x2f2608a88a296ab 0x326468783971671 0x18d45e74bcb916e 0x9c41aa4a9f953e)) (q (w 0x6f42a64bcf8a6a 0x194421f862297c7 0x29042dd46238c9a 0x15e420785ec8b77) (w 0x2906515865e881f 0x197a5f4c635174d 0x1306178857b0982 0x326615082a70595))) (q (q (w 0xc7c4f782371a0d 0x332e3f487d51032 0x332c3d384a10fa9 0xd1411b8a009997) (w 0x15a450087d499bf 0x54c3f48345046e 0x7ac6344a018faa 0x265c2c880790e32)) (q (w 0x16f440883a510de 0x2f52672c5a50faa 0x60a3c8c5650f22 0x1ed40cc80d501be) (w 0x265c07d871905a2 0x203c0e78cf5031a 0x53c67288130f22 0x30ec3088153102e)))))) (q (q (q (q (q (w 0x1d6c27f867f0b4a 0x143c3f487d5063a 0x1e4650083171996 0x15a2494c3a51251) (w 0x1fa22b4c7d50f22 0x1e463ea815319be 0xc5c61d86350efd 0x332c3f487d50f22)) (q (w 0x1e9a2b4c5690a1e 0x1f540a98569133e 0x1e461768c168ad3 0xd0a500cb5f0bd1) (w 0xb6c3a94b5f85b6 0x9ae54c826a9877 0x4f254cc4df10a1 0xcc43b94ccb804a))) (q (q (w 0x33d611e891499cb 0x21ce1a28873044d 0x28e267eca25036d 0x8045994a39839a) (w 0x341e0ad8c6a9667 0x34003800b1751 0x2c7c15f4ba998a6 0xcf619e83109a1b)) (q (w 0x8aa689c5950465 0x50c4cf4d1783d6 0x34963468a569a3f 0x25ea693c41f0bf9) (w 0x209c3f5875d1162 0x1a6600086989a53 0x34b61a4834d08d5 0x6f411182330031)))) (q (q (q (w 0x9aa697c23700f2 0x3032698c1a50196 0xd1a606c4030b4e 0xcba699c2d7048e) (w 0x137c338432f8d7a 0x34d60708a908d7b 0x1a2a69bca2b0cb9 0x2c7418a4d3985aa)) (q (w 0x31b258ec2030626 0x181c2d04c6d8406 0x307c28c4d3b8c0a 0x34fe07d89b29a7b) (w 0x35061fc83f70e45 0x2b726a1cbd30015 0x7ac0344d45883e 0x32e4115854f073e))) (q (q (w 0xafa034c1c706ce 0xc426a3c11105b6 0x1c6a0bcc17902de 0xfe45144d499382) (w 0xe5e1cb84c49a97 0x8aa6a6cc9f16d5 0x275c3994d4f8126 0x24ec39b49d7920a)) (q (w 0x40c5b54905920a 0x1aa468782849277 0x5be19a815902de 0x354631a82f30cb9) (w 0x82c0c285c100e9 0x19fc142800901d6 0x35443cc40759a1e 0x117e22f84d2850b))))) (q (q (q (q (w 0x354e006800b02b9 0x29ec18788bb0355 0x21c67d88b49aab 0x13545798437076a) (w 0x146428b838109a6 0x21e0a384e1031a 0x355e08986870d35 0x1c826acc2d311e9)) (q (w 0x295a6adc7230b7a 0x1da26aec10f144a 0xbb45d44d5f810e 0x145c22f818c9ac3) (w 0xccc662867a88bf 0x35866b082cc9ac7 0x145c0c684cb08cd 0x359e19689d49acb))) (q (q (w 0xc3a03ac0750621 0x29fc2ce4aad955a 0xb6c3884d6998a2 0x248c28b4d6b8e4e) (w 0x158c36349238c9e 0x27d611f89f48d8f 0x2c6b6c1a90595 0x1e641884d6f800e)) (q (w 0x35ce1a18b8c9ae3 0xf9a6baca290ff1 0x234c3f94d778126 0x35e6519884b0eca) (w 0x2bca6bdc4df0e51 0x35fe3b28d7d8126 0x2bcc3ab4d819466 0x1d726c2c0931b07)))) (q (q (q (w 0x350428c4d879afa 0x20644bd875a9b13 0xcb44254d8b8fd2 0x21c3dd4d8d8eca) (w 0x1fb43bc87e70eae 0x333666687ea9b1f 0x36466a08a291095 0x14641f58ab30bd5)) (q (w 0xcc44b04ab38c22 0x94c559879c92c3 0xc52559ca331b22 0x364e3cc8d9194fe) (w 0x63c0a189611565 0x32d2559c0190126 0x1a7634e8313062e 0x1a724b0c14312c1))) (q (q (w 0x2acc6bd823d1376 0x64259865d0126 0x1fe46a587148d3b 0xc5234ec69d1377) (w 0x1e6453f830f02da 0x5b6287869d05e6 0x8f447a8d190451 0x1fac3e0871b0d3b)) (q (w 0x64049816d1567 0x3844d6416d833a 0x32d60ae8005022e 0x12046cac7990679) (w 0x15f42bb8d43196a 0x12cc44c865d1b02 0xbcc6a98d94996b 0x361c28788f1196a))))))))) (q (q (q (q (q (q (q (q (w 0x5b600c816d032a 0xc9c65ac6c914ad 0x27241a189150926 0x1c2c38e872705b6) (w 0xfe41f983ed0e2e 0x352c3884d438a32 0x33d43944d439a86 0x350e6a188510f9e)) (q (w 0x137c42889150f9d 0x26ec6a18d7b047a 0x1a724ddc0931566 0x1e5c6af4ab38126) (w 0x32d26a1c8071062 0xfb43ac875f0e9a 0xcb419384930932 0x24544ea89c91452))) (q (q (w 0x359c3e64cb59a86 0x1daa65accb50ea6 0x363c0498cb515e6 0x26ec0ca8d2911e2) (w 0x1c7a0b6c01902da 0x8ac11b81c71306 0x50c18981eb044e 0x1a7428c83eb031e)) (q (w 0x32d65cb87109377 0x26ee00c89bb1b11 0x32d2694c211065d 0x26ee00c80931376) (w 0x26ec6a1cb970e29 0xcd403a83129377 0x5bc53f830e80eb 0xcd44dd84d900ea)))) (q (q (q (w 0x143c2598d51033a 0xa2c3cc407582da 0x8ec0a1832f0622 0xd1c1a1818f0472) (w 0x1c2c38e872705b6 0x198c17d8cb50d3a 0x646a1833502ca 0xf920b7c0190126)) (q (w 0x26ee1d289230a26 0x1c9c16d88791ab6 0x32d626c867f0d3a 0x89c17382e31a51) (w 0x34a611e88f5068a 0x1f0c3b887110f9a 0xf9265ac663196a 0xfe40c78d5f899a))) (q (q (w 0xcd40b78cb50e2a 0xbec0ce809302ca 0x1d60b680750032 0x1fac00c8ab30e35) (w 0x63a03ac0750f82 0x24c1a28a3302ce 0x354c18a416f847e 0x35441428ab394fe)) (q (w 0x65428782858966 0x13c427686ca996b 0xb6c0b7876889db 0x2bcc3a9416f90f2) (w 0x5be049816f09e3 0x11fc6a9cbb708f9 0xafc491841701f6 0x1d8c12c83a51506))))) (q (q (q (q (w 0xb6c00c8093155a 0x19ec204891a9247 0x10262de86f50cfe 0x10243b189bb1245) (w 0x1da416d8347046e 0x2002204c0190126 0x8aa48dc34d1506 0x1022491c1a30342)) (q (w 0x35fc27880191afa 0x5be00c809302de 0x363a204c3250d21 0x1da20b7c01902de) (w 0x13c24ddc09315e6 0x363c04989bb16be 0x5be00c816f062e 0x65465a850f1b0e))) (q (q (w 0x1d600c816d00ea 0x12940798ccb03b1 0xbc408e82cf0966 0x1554218847c82db) (w 0x155658082ce894b 0x26ee13d853503e1 0x3582580c3170209 0x332e08e8cb598a6)) (q (w 0x1ee203ac0750a1e 0x5140c74d6793c6 0x64407d85549b03 0x21ba6c7c2d31b0f) (w 0xc7c4f783090442 0x52c5114d9582a6 0xc041134d97831e 0x14fc3254301831e)))) (q (q (q (w 0x35646c34d998a86 0x47417885549ab3 0x155611e869d0f72 0x15543f18a291a51) (w 0x1dd43ec871307f2 0x15560ce81650126 0xb3a34ec4a10031 0x8a41a381bd05a6)) (q (w 0x6425085549a53 0x1f5a2aac50f00ea 0x642aa8d878942 0x35f43aa455580ea) (w 0x646cec4a11b37 0x15540ca80751b3f 0xb4c0b08c4a8aab 0x155425087d09b43))) (q (q (w 0x197a03ac0750032 0x53436045558aee 0x19c41de8b0c9b47 0x16f46b44b0d8cda) (w 0x14641da84d49b4b 0x28940c74da789ba 0x24541938a571b53 0x2d4a6d5c4df13aa)) (q (w 0x36b613d8c71035e 0x572670c15b19c1 0x36326d7c003000a 0x23826c6c34310f2) (w 0x114609f813708a2 0x205a559c7991565 0x7ac5234db199ea 0xc4459f88869b67)))))) (q (q (q (q (q (w 0x36de55c84ea9b6b 0x3a6dccb410dd5 0x364a007c007001a 0x33ec0c84dbb8666) (w 0x36fe15287989b7b 0x29ec167802508a1 0x325c35f44518232 0x1c0068c510016)) (q (w 0x325e0a987b88d7f 0x197a6e0c0730301 0x370e25c835d0afa 0x35626e2c0410281) (w 0x3c409b4d598102 0x35be3cc8d6e9b8f 0x210a6b6c1ad1ad9 0x363c1a34907920e))) (q (q (w 0x42c0c64d8f8126 0x236065808c9b93 0x24c0c7814310e5 0x34926e5c01910e7) (w 0x373611f882d1006 0x373e41487ff1a49 0x373c2a188551659 0x260c2d285630cda)) (q (w 0x746e685eb0bda 0xc4c0f5822b0342 0x63c0a18151029a 0x1a8c1f58317064e) (w 0x8e411b81911452 0x29fa351c09309be 0x1afa42ac84b1aa2 0x1afe2f688c71aa2)))) (q (q (q (w 0x2152463cd5f0a31 0x355a35fc2370d7e 0x7435f81c70f7a 0xc4c0f5822b0342) (w 0x50c259845b025a 0xabc6dd879c8d7f 0xc5c1a182d30cba 0x53446383eb0d7e)) (q (w 0x6440c7814302a2 0x6411f80930966 0x642878dcb0d46 0x115c25281d88d47) (w 0x4fc09d802504f6 0xb3447488990cba 0x1a8c08e82f1059e 0x129628780750966))) (q (q (w 0x1a8e5b5810d1b51 0x1a8c52b828b0dd5 0x1e5c418880710e6 0x12943e680190126) (w 0x50c6dc87688d7f 0x1afc049818f15e6 0x36aa252c4a50032 0x25cc1978971069a)) (q (w 0x193424985430536 0x33ea35fc0930ca2 0x15cc2f686e51006 0x248c0e386bf0ac6) (w 0xc4c1f581eb0456 0x273c0a18151118e 0x4240868af3031e 0xc5c04982fb16d6))))) (q (q (q (q (w 0x1afe363864c8ae7 0x8e411d833f0ae5 0x646e58237047e 0x345c1894573894a) (w 0x6440a18a25003a 0xc9c363ca57031e 0x231a42ac3170126 0xa6c35fc18f0d7e)) (q (w 0x5bc0b2832f1247 0x190417d88550f9e 0x8ec11c82370126 0x1ef43b887c3067e) (w 0x15cc388823f0f92 0x12942878dcb047a 0x242c1b645738032 0x1a3c35886d103fe))) (q (q (w 0xd240a68151144a 0x44e34d811290ab 0x1b1a34dc4df13a9 0xcd41a1809305c6) (w 0x190434d87cf02de 0xd1411e87110f86 0x15cc5af87710f7a 0x5be00c850f094a)) (q (w 0x5ba252c27b1ac1 0x365a0b7c50f1996 0x24c5b58301021a 0x2d8423e43018632) (w 0xb3c09f8bfd004a 0xbc444c8c4b0cba 0xcac2db866c8ae7 0x1f946a88da48b6f)))) (q (q (q (w 0x10dc54187dd0b6e 0x1bbc26d8517087e 0xfcc67d87df116a 0x1ee40a883f707da) (w 0x231c3ba87d30fb2 0x24c5b584a1031e 0x64287816f0966 0x1e5c18087cc8b6f)) (q (w 0x16dc3f188071062 0x288a180c01902de 0x1ee40a882d519f6 0x63c3ba87d30fb2) (w 0x2dac1a283430942 0x5bc18085b78126 0x12cc2b943018032 0x9c46254573823a))) (q (q (w 0x12843f1469b85da 0x6403a83010ae6 0x1f7a180c16f0a1e 0x8dc11f8a571246) (w 0x1ee416d89150d46 0x24c3ba87d30fb2 0x16de00c85b70942 0x295c19783ed0c39)) (q (w 0x1afc14d88c7139e 0x1f643e987750f42 0x8ec11c82370126 0x6411f87df067e) (w 0x16dc6cd81651b1e 0x5bc18084a10032 0xe940ff461d8032 0x1ab400f822b07d2))))))) (q (q (q (q (q (q (w 0xb3c5118683037a 0xb4c1718151029a 0x1dd41a18b6b0f42 0x8e404987d90fa6) (w 0x16dc08e83450032 0x54c6d0834283ff 0xc042db861d03fe 0x24520b7c50f02de)) (q (w 0x8f46ac41ff847e 0x16de5128dc88603 0x9b430ec2ed13f1 0xa5e14b866e8d47) (w 0x1ab6166811516a5 0x7d469188590455 0x1b1e43987d68d7f 0x289452b828b1949))) (q (q (w 0x206c5b5810d031e 0x1b1c04987fd0f02 0x1b1e0b780190f82 0x5b432e8c7b1895) (w 0x10e20b6c4b305e2 0x22640b682cf08a2 0x1b1a0b6c11d05e2 0x5bc3eb850f1996)) (q (w 0x19ea0b7c0190942 0x348221ccb8b054a 0xeb4269445187e6 0x18ac32e43ad89aa) (w 0x16fc48746c785e6 0x21661b3854e8f43 0x1da2439c3310efd 0x3437448c79876)))) (q (q (q (w 0x1f6a374c00b000e 0xcdc57a490f86ce 0x1c00686de9247 0x107c2ff49f98016) (w 0x200c4354b2d84c2 0x21125b0c78f105a 0x38c4484bfd89be 0xc3a448c6090c16)) (q (w 0x16340f585a514e6 0x29ce295853b0b26 0x19f461dc89f0ead 0x345e33184d909c2) (w 0x34860e381f51a9d 0x14b43fa8cbf1719 0xfac2f585a50b1a 0x2df41f282370fe6))) (q (q (w 0x1f4404983a51962 0x10ec35e4d239a42 0x1a0c18988b5062e 0x7dc066814307da) (w 0xf941bd836b03d6 0xfa411589711336 0x348c3fc8093074a 0x1de43f68d210fa2)) (q (w 0x1fc43d181c70fce 0x1a221dc7ef0a6e 0x1a63f787bb0126 0x24641cf8b7d0fe5) (w 0x12cc4644d218b46 0x23245d888d69193 0x14ac29c854b0ac6 0x2152464c7ef1a42))))) (q (q (q (q (w 0xfa44c283f306d6 0x235e26f899b07ca 0xf6c28a86430d89 0x152c2a785f106fe) (w 0x167c29585390b4a 0x235c1cf83a10b46 0x83c46487f909be 0x32c4115823703d6)) (q (w 0x1fb403487e90126 0x71c3f587e70ef2 0x10ec2c387bb0fde 0x5bc3dd87a30fd6) (w 0xf6e6a88b8c80d3 0x2f221dc50f0966 0x2d6401281bd02aa 0x1bba28ac1d50ac2))) (q (q (w 0x7bc0fb8a3d1b7a 0x145429585930b1a 0xfac1fc835f0e2a 0xe945be83e507d2) (w 0x1fc43dd87e70ef2 0x1c520f7c6630f46 0xd7c1f583f90a2a 0x1fac03a81ee83ef)) (q (w 0x5bc3d1809300d2 0xfa40fb83e483df 0x1d41d281f78f46 0x1e8c04980690fd6) (w 0x1694535451582de 0xc5413a8b8c8c87 0x164c0a187d103d6 0xe9426f899b130a)))) (q (q (q (w 0x145429d852b0fd6 0x5bc3f881ef0ff2 0x7dc58a89ae83df 0x1db42b187f30a2b) (w 0x1d428784b308de 0x24c0f780690fd6 0x2e32237c16f0f46 0x21523b6c89905e6)) (q (w 0x8ac0e283ad02a6 0x16942d9859f03d6 0x26bc1f3839f06fa 0x1fcc1fb8b7d146a) (w 0x137c3b685630aee 0x116c25983db0ff2 0x1fac3bc87ed0a1e 0x1fd43d180930b0e))) (q (q (w 0x7bc034846f0a6a 0x19ca0e2c16f0f76 0xa2c0db821509be 0x1fe421a8b8d0d92) (w 0xfb41f985bd17da 0xd7c28a83e70fe6 0x6fc2ad85610ac6 0x1694113822b037a)) (q (w 0xe7c2d1859b03d6 0x1f9c3bc87ed03ee 0x19ea0dfc7bb0f46 0x17ec4938611062e) (w 0x17ea0fbc26102a6 0x18440a181eb1a3a 0x10e433d8c91061e 0x21c3ab43db8666)))))) (q (q (q (q (q (w 0x1f441ed8b8b113e 0x1f9c3bc87ed03ee 0x16f433187f50fd6 0x64c30b81ec810f) (w 0x54c68d85fb0616 0x25fc68b41ed84c2 0xdb424c845106fe 0x424086868f0da2)) (q (w 0x143c22d81ed16ca 0x1f9c3bc87ed074e 0xf9c3d180930fd6 0x21c3f983f716fa) (w 0x1e8c04985450fd6 0xeb2043c7f50fee 0xc440a18193021a 0x137c35e8451062e))) (q (q (w 0x96413087d10c26 0x21c3fc86130bf6 0x6fc29585350fea 0x1eec3f587790fda) (w 0x21e3fb87a30126 0x21a0dfc35712bd 0x1a40b78075038a 0x2bbc2ba406983de)) (q (w 0xea41f981c903c2 0x2d9c4d28bef0a92 0x21e29683671972 0x1fa42b9843b02d9) (w 0x1de403a85cd010e 0x24c32087eb0fce 0x21e0b787a300d2 0x21c3f983a516f9)))) (q (q (q (w 0x5bc3d187eb0126 0x5b604987a2810f 0x1acc07d814b0325 0x7240e0824f059e) (w 0x22041158215037a 0x1f420e0c1f50d7e 0x2d341fb81c10b72 0x1fc43f3877916ce)) (q (w 0x31ea0e2c7a30fde 0x15cc4578c4b116e 0x78617884b30de6 0x5b40f081c50fd1) (w 0x1d417880870fea 0x1fc43f780690fd6 0x1b02043c16f0a6e 0xfcc0e481c58836))) (q (q (w 0x2fbc23283a90746 0x122465c8b67134a 0x32d43e841c986ce 0x4741d2859303ea) (w 0x14b404981c90fd2 0x1e8c3f387790fda 0x18444ce81c08393 0x105c4b586090fa2)) (q (w 0xf9c5a6846507ee 0x12241b387e70ef2 0x1fac0e487f502da 0x21c3fb80690a6e) (w 0x5bc3f787a30fe2 0x1fa434d8b8c8383 0x1fac0e487f50382 0x1fbc3f880870fee))))) (q (q (q (q (w 0x27f2043c16f00d2 0x72c5c641c183ea 0x1fcc2df84b91b86 0xf9c1cf83f70b36) (w 0xbc43f583671972 0x7260b780690f46 0x15cc35188e91add 0xbc40b681c90fd2)) (q (w 0x21c3f7806900ea 0x2d2a0b6c53902de 0x1b2c3478cb5008a 0xfcc07d810f0836) (w 0x11a4232839f07da 0x1fb465c83e7134a 0xd9c3d187e70ef2 0x1fbc3d184890126))) (q (q (w 0x7263fb85390fea 0x16940e5c6131361 0x786690859d0ff2 0xb4416782ed0f31) (w 0x7840f5822b037a 0x7243f4811d0126 0x1fd429c816d0fee 0x21c3d180690fd6)) (q (w 0x9c430e408782de 0x5bc0348087171a 0x4746398572810f 0x1a403a850f05e2) (w 0x5b611b8cc680eb 0x1f420e4c4e10ead 0x9643d181c118e6 0x5bc034811d1896)))) (q (q (q (w 0x7b6270898e8383 0x7040f7c2ed1719 0x5bc3f880690a1e 0x5441d584d68383) (w 0x2bb435a859e83ef 0x219c25384b10b82 0x105c309847d0ff2 0x14ac2ab85ff0bf6)) (q (w 0x6f411581eb03c2 0x47462582cf04b2 0x1f420f0c7f50fee 0x7bc0f0424f90de) (w 0x1e8c3f5850f0126 0x70403a808700d2 0x2f3c5c641e182de 0x27b41cf899a86db))) (q (q (w 0xea60f5830a8747 0x1f4412c81530746 0xdb43fc89bb03e2 0x78429a850f023a) (w 0x1d404380690fd6 0x2fea034c16f0382 0x345a94075838e 0xbc09c40878f32)) (q (w 0x7063cc8b5282df 0x78615082af0c15 0x7c623c846d0275 0x2be05a80af07b1) (w 0x325205ac86f0fc9 0x346b7436d8f32 0x314453f8ac28747 0x29ec08a81a88757)))))))) (q (q (q (q (q (q (q (w 0x2e9a1ecc2cd0596 0x22ec0ae43db8c5e 0x40c6b2415d8622 0x31440e0441b8916) (w 0x127438341c1801a 0x145c28c83f90e4e 0x50c5a0824e8877 0xbbc442424f831e)) (q (w 0x1d2c24e885088df 0x122e49d874a8913 0x146c28b84df183d 0x10ec26f8488894f) (w 0xfdc42e443b894e 0x129e28885170a32 0x93e049824f1b05 0x2e3228ac4df0ff1))) (q (q (w 0x28cc3f9424f849e 0x15d63cc88c28ae7 0x14122dfc1530fc9 0x1f4c34c461d879a) (w 0x4840d746998eea 0xfe439246a3823e 0x214454d87688d7f 0x7d442246d18fc6)) (q (w 0x125436541f58fca 0x168a379c3fd07fe 0x1c62a476d840e 0xa9414348558016) (w 0x220608a896c90bb 0x4fa44fc2071ad9 0x32843f148c38082 0x2ae01080aa9193)))) (q (q (q (w 0x248a120c21d0481 0xbbc61e48d7866a 0x218606d88609247 0x2b824afc2a71851) (w 0x1504585496d8346 0x26762a08a5e92ff 0x23ea2ddc5410b75 0x161c53948fb834a)) (q (w 0x26ee1fc83e49363 0x2532209c3590825 0x1d14424881318ae 0x28d61af839c93fb) (w 0x1f5251ec5a7103d 0xfec5b347d597e2 0x29ce69687fa94bf 0x2c00681a91731))) (q (q (w 0x2b8662880071537 0x2bb640884910e85 0x1d42577c2790359 0x172447340018002) (w 0x2c2e68180408b93 0x28ba58ac61b04cd 0x142c5ea4b4d92ca 0x251e4a3854e8a17)) (q (w 0x320a5bec14917c1 0x3646074b8b84f2 0x2f3e116830e9763 0x339a5eac27d1905) (w 0x6ac5c04bef812a 0x7660ec895a97f7 0x303e0d78c4d1ad9 0xc4c18882790355))))) (q (q (q (q (w 0x2f2608e8bc8983f 0x4da614c2e90e8d 0x28ca61ec0eb032a 0x33643114c5589c2) (w 0x31ce214860c8c47 0x1fc263dc19502fd 0x1e42f349a99352 0xa5e14b83429907)) (q (w 0xd0c18380fb10d9 0x16942c84c95831a 0x2a9e553835c9943 0x1b243238a57068d) (w 0x25c428c83b5161a 0x126424984df004e 0x331e17682cc876b 0x4ea4dcc9b9183d))) (q (q (w 0x38c2bf4c1f832a 0x15fe52a871281c7 0x4f2550c2a51541 0x30b21c7c38b071e) (w 0x14b44c940df81be 0x33664b28504985b 0x30020e2c4230389 0xc7c0ab442384b2)) (q (w 0x30066268c7082af 0x31ca673c32d0ea9 0xe341bb462d8c5a 0x2fee0d78bfa98e7) (w 0x182a681c32d1271 0x1f224a7c65d129e 0x27da68bc71114d2 0x340c40c4d1b8aee)))) (q (q (q (w 0x34763ad88111026 0x4e409f82a901f1 0x2b261a78ac881f3 0x2112690c9050f75) (w 0x2df43f84d2397c2 0x1eea696c7d10eae 0x356604987ef1962 0x1c4c6afc1011381)) (q (w 0x35860cb81990e6a 0x1fdc39b89eb0fd5 0x104e209861c9adf 0x20d46c7c0931961) (w 0x326c40f4d978f8e 0x36860b08ad09b37 0x54c6d04da58292 0x14126d0c4d9063e))) (q (q (w 0x28826d4c35706b2 0x105c4d04dab8c56 0x350e6a187ea9b73 0x299c29a83d319b1) (w 0xfcc50b862099b3 0x272428c843f07da 0xf744c246bd8d7a 0x28a46e1c86f1b7b)) (q (w 0x368428687eb09b2 0x372e46d83429b43 0x2d32542c3cd1509 0x2afc30e4b4d8a56) (w 0xf4c4a1461d93b6 0x26b26e6c3cd157f 0x2d24d6c00501b6 0x136417d85191b7a)))))) (q (q (q (q (q (w 0x36866d0850d104e 0xb02191c3231b49 0x1e3216ec2dd0386 0x154430440db81b6) (w 0x28cc413478d8cb2 0x28f651e88209b4b 0x28ba6dec3a51301 0x280e42285371406)) (q (w 0x207c42189d30e85 0x2df43ae49d39506 0xf744374b7d903e 0x366c6e7c4d50a32) (w 0x8ca6cdc4d902a6 0x14346cd4dd184a2 0x374e128840e9b37 0x2b5a6eac25114b9))) (q (q (w 0x16f452e4ad785b6 0x208442d862294bb 0xd1c18c823714ba 0x1e0440d86630686) (w 0x29942834623904a 0x216e533853507a6 0x5a41a1829515ad 0xc241a280c7041e)) (q (w 0x1d7418e818d060e 0xa5640d85f109b2 0x299c33a8db912f1 0x355a33acda109b2) (w 0xe9c04782db05d2 0x261443786230192 0x2ce433a818d1342 0x20943f58153052a)))) (q (q (q (w 0x116c28687fd0f02 0x366c6d085f109b2 0x18061ab8600852b 0x188e26c81531b9d) (w 0x19d62de825111cd 0x217c07d8b3b1341 0xa56311829491cf 0x2272311ca430eb9)) (q (w 0xce206dc47901b6 0x11f42238b4f054e 0x224628688910aa2 0x2d3a3c6c78d08f9) (w 0x109c3c684470672 0x36c31386591122 0x36e28682fb116e 0x14dc305829f0f31))) (q (q (w 0x189c45b80db1123 0x2ce42bd889081b7 0x189c32c88b701b6 0x35a206dcda1052a) (w 0x216c4a885bd11fe 0x143431388b70c02 0x2ce41c688e69123 0x189c32c80db1122)) (q (w 0x36e6d084d9052a 0x2df2254c4a9114d 0x368406d84a91456 0x216c6e648e789b2) (w 0x275c1a34a2b8c02 0x130c2818a2a94cf 0x368459c88e695af 0x239e06d8295095e))))) (q (q (q (q (w 0x52418b82890b3d 0x11fc28b84ab0eba 0x2d3c28383d3078e 0x36844738627089a) (w 0x36c14a84ab09b2 0x36c14a84af1672 0x9ec50240db9b42 0x263c3ab41499346)) (q (w 0x24e43f842958fe2 0x27ea257c7f90fe6 0xe944e58a830c22 0x1f946de87de91cf) (w 0x143428449fb8fba 0x2df60a385ce9677 0x355e3a487690f9a 0x20fa6cdca830fb9))) (q (q (w 0x24c4854da1957a 0x1fbc48587ba9b73 0x276c2634dcf8126 0x1e62263cda9089a) (w 0x2ccc3db4dd784ea 0x376611b8a668f6f 0xfb4369814d17c1 0x146454184930932)) (q (w 0x2a144ef4ddb9392 0x9446ed87e30c3a 0x136422d8a550e26 0x1f5c3f287d90be2) (w 0x36c3ee83a50a1a 0x105c07d8d529bbb 0xe940418a831382 0x376a6a9c81f0e36)))) (q (q (q (w 0x352c39087270e3a 0x187c67e8be09a97 0x193c1218247021a 0x354c48a89c108fe) (w 0x207c38d87c11162 0x209440d87fd0f02 0x90e22d8d431a96 0x90a123cdd70621)) (q (w 0x187e28685f109b2 0x313460782011919 0x2ee416886ab023e 0x209a607c27b039e) (w 0x1364607861f1a7a 0x104c4ed8ddd0a1a 0x275435e44138a1a 0x2a060e88a808c3f))) (q (q (w 0x56c0ac81ab00b9 0x2e344ea8ca480bb 0xc5c26c879d0dd6 0x2c6c02e87b70662) (w 0x104c1288a8112fa 0x104e59d8ddd0a1a 0x34f24becbd91475 0x376c3f14bd98486)) (q (w 0x1f642f884d908b6 0x25f43eb87e50fba 0x1872607c0db1676 0x25f460789db10ae) (w 0x221c545497d9676 0x54450b8d2493b7 0x2dac0c780cd021a 0x1f0404989151506))))))) (q (q (q (q (q (q (w 0x1e0440f87eb104a 0x289a607c81b0ffa 0xe9454183e9082e 0x33f624986d2944f) (w 0x1e2c4158843076a 0x3ec0c7814d144e 0x246c23f838107da 0x116c28b851916d6)) (q (w 0x17341dac0930be2 0x104c2868019181e 0x1a46b74c0f89b2 0x303e209850d181e) (w 0x32424c83ed0da5 0x145c28c8b6b086e 0x211441388511506 0x136422d8c0f1066))) (q (q (w 0x104c00c850d0be2 0x74c090895a8827 0x18c0ac81aa8da7 0x3642607c8770cca) (w 0x1b4c60781770662 0x25f459d841304f6 0x14141e684c68827 0x104c30e844d0966)) (q (w 0x13646cd44138a1a 0x1876541881e898f 0x14141e68da9157d 0x104c29b89650a1a) (w 0x2a14128857e92fb 0xe9428685050fae 0x14dc4b280db0fba 0x2645a3457f8826)))) (q (q (q (w 0x944003800d0016 0x2b7c2868505150a 0x104c29b89650afe 0xc9c511457f92fa) (w 0x32c467d86bd157f 0x1f943e987d90eea 0x349626c818f02a2 0x34943dc8a1115e9)) (q (w 0x14343eb809316d6 0x17c43e887db0032 0x1904209853701b6 0x25fa508c57f12fa) (w 0x1b1435e84950432 0xe04422882b0e86 0x145c28c891b1506 0x20746c787c08d7b))) (q (q (w 0x105c3cc860e92ff 0x17342f886bd1a4b 0x356411b897f0a6e 0x136403485eb046e) (w 0xf341d98adf0c82 0x2844286850507a6 0x104c29b896512fa 0x107235ec57f0032)) (q (w 0x19544c8441d88e2 0xf3435e89a30b72 0x15fc508850d0a0a 0x104c29b896512fa) (w 0x1cf46af871a8827 0x289c390457f8f82 0x2dac23f83f901f6 0x15fe2bf85170a32))))) (q (q (q (q (w 0x2a0c20b8b4d1b79 0x13643ee87e50fbe 0x25f61208db28d7b 0x25fe0e8858518ed) (w 0x1edc4c8c159035d 0xdb24bfc97f1666 0xdb635e897f0662 0x90e1218bd9104d)) (q (w 0xdb44b28967145d 0x207c473882086db 0x239c3f946bd904e 0x291a4b3c7f90fe2) (w 0x268e00c897f8482 0x259c51983b51095 0x13641dac0190d7a 0x104c2868da906da))) (q (q (w 0x24f21b6c0db1676 0x26040dd86e30cd6 0xe9449c83f7064e 0x1f943e887df0fae) (w 0x15143ba87dd0fb2 0x207c6de88208d7b 0x22546284939904e 0x2d3653683109423)) (q (w 0x2d345ecc33118a1 0x136450884170c0e 0x13642f8850d0d7a 0xdc40e88560969b) (w 0x5640d5830e9a7b 0x2ccc3db8d43910e 0x1edc0bb8d928f6f 0x1af45a68adf1a7a)))) (q (q (q (w 0x104c06d85f109b2 0x1af659d836d0a1a 0x14ac49cc5171271 0x56c4c84b4d88fe) (w 0x29b626c8a6c9323 0x1e3251eca3d104d 0x48c3038603169a 0x303c4c88ac50622)) (q (w 0xf5405b897c8247 0x14140bc830f079a 0xbd432e84530c06 0x225423e80230052) (w 0x14ac4fd86d306e2 0x8e034801901b6 0x27ec01186071559 0x24e2011c0db0a56))) (q (q (w 0x1a4091802308fe 0x143435e852b13f6 0x36c2098b3b06da 0x14ac4fd8bd909b2) (w 0x8e06d84131676 0x64091c5a713e9 0x1f943e887df0fae 0x56c6a1478d8fba)) (q (w 0x2a2a4bec9db1273 0x11f420b860514da 0x1b4c2b0894f005e 0x25f2302c78d06e2) (w 0x2c30289db02ee 0x14343c68adf00d2 0x6428b8b6e82ef 0x25aa302c4b308fe)))))) (w 0x5dc302827b083a 0x143435e80230f1a 0x2cec06d84d906da 0x238826)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1474695),(5,1474699),(6,1474707),(7,12080775184),(12,1425454),(17,9298253516517429453015),(19,68727597441077),(28,79792682979110599140712462),(33,128103306305670),(46,6899875013319594303622),(47,96768768655499),(48,129207784038539),(52,15033811097),(58,4243233079294842822703),(67,133605831131316),(70,122406174435908355400884239),(85,14026924169),(87,71334740848004539675189385),(90,138550948364302),(104,534854176828936409132123234440),(105,121508115734677),(109,133605495595067),(111,133605830647955),(113,116010826260627),(114,1085497818096500936),(124,534854175943384603354314457224),(130,12415672380),(137,118477903405421912725274630),(145,4612194984015662948399),(147,117659959230615),(148,1099011912359174291),(164,5111781311830436557243762615967918),(165,14351864159359312551942),(167,117660227911766),(170,97309933486094),(171,1094443435437858875),(174,846779546229506194),(175,12483526811),(176,98410317701146),(182,11878653990),(183,65288156192370657376403591),(188,995398333932773533),(197,10133651470),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(219,14905419600110310195234),(220,99515601338502),(221,194621209362531),(223,74962367014719950362878150),(224,16309207220),(226,19109680895795185690677187267669344262),(228,85768417288256),(229,563016481593196641),(234,8523413684433464967302),(235,126456052433063),(236,73450729886136376067539078),(237,126456052375686),(240,133605830926517),(246,7181443101),(247,101717107744832),(248,7933050312382290796692),(249,8966176092743229816966),(250,9298212957725321977899),(251,7181320203),(252,481918149437112331),(253,10994520702001000833034),(254,63225945612343),(255,544997681681326127),(260,102266259726474),(261,128654538793098),(262,128655344099466),(269,2271877479334687806636249575604240),(288,131951059410991),(289,5111781309110132052625870996521052),(291,133603280773274),(295,12281446447),(301,1085489020795486384),(303,1121513967376064598),(307,11289668611578937106450),(308,282280554095039643588122443794),(309,2312358120432819174024336059219974),(313,846779546430816403),(320,837769598330101906),(321,2434136767347830231678982132613144),(322,9335174015814298992793),(323,1089973376486105234),(324,94012271190042),(330,128653330186304),(331,563009331411779637),(366,544992183451983894),(379,626472924476854022259514900667),(382,7896026202246511779890),(384,100609676402705),(385,1099011914909532372),(390,9335174031210683580598),(400,68727060889677),(401,1094443435102265373),(407,2515266397298923014271456770277404),(414,9298001285247925452954),(416,132505379938449),(426,1139544311555596466),(434,6241755206),(451,1139543212648267957),(455,7416487435122425118868),(456,136903225057464),(459,8597191663976556691608),(465,12349530292),(468,94012204007450),(469,15772057738),(470,34760307077106081101725702),(474,5111781311830805528160632774705244),(476,616559731685958715687525867568),(480,5838684185),(484,129207784546474),(491,8302025743848803926161),(492,828762948696744074),(493,9335147007963584495797),(516,1012665177679282903948303024157),(519,1085494517279621265),(521,9298253520365921476823),(525,6510272537),(529,133605830058035),(531,1121529912375042229),(540,9335169527061367193779),(541,1135043455740936289),(552,66526963793993),(554,8634085096041432768608),(559,53332488675354),(560,112434676557185976996888658),(567,1139547609419407541),(568,14564352151),(576,134702725243034),(579,3959808022),(580,9298275989428407902297),(581,1134990677303287855),(592,483375),(593,9187564043226314358984),(594,1094477526070403222),(595,1117024659184558172),(596,1139534415615697111),(599,9298240005709217923132),(604,136903761952921),(608,1121523314298642585),(609,1139543212648243404),(611,1053963821322485818),(626,9335043359741414219832),(629,123315045737123898500644930),(630,123314123386407213708361757),(632,100066027552782),(644,138553499295900),(645,76473560948476523544633392),(650,138544975421504),(663,194620672491619),(664,194621209395299),(665,1090000867430719627),(667,15705358563),(668,16242229475),(669,16242262243),(682,1121528813870317752),(686,1044962122311188519),(691,2150183021712667094620374800023562),(692,14362820694),(693,2454431560583041301546289728946210),(694,128654538793115),(695,170161290386944800003175935223805742743586),(696,15089733922307694616582),(697,131947905646656),(698,1139547611231699124),(703,4746638509378568833322274397741070),(708,1139543212648317132),(714,1171478),(720,136905574211810),(724,153825742750172195952898288657786420150278),(725,544999334170198057),(731,14942254549158483615750),(732,8966153550553824026798),(733,307042983687456028022492430370),(735,138550948364315),(740,9298276038364058402992),(743,3691200537),(745,76473708765686172778922184),(746,4464621025927824416824),(755,1237006),(768,123160135016604),(782,1053965464550211666),(783,37783138157505713306869820),(784,297140974714950986839901093940),(785,8264843959344669614136),(786,1010196553185014907750503055410),(790,1139544310817661106),(801,1121528813870252141),(809,63228831531095),(818,1094478076094898330),(821,123616834470152191827386402),(826,76473708761182573486792849),(832,626472924550591456755938697361),(833,14351864145614343323654),(834,563016481592983602),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,3350793),(843,2269453),(844,10220333918252827754502),(845,1094492919233421465),(846,1425467),(847,68723839295538),(848,14794739135668052885538),(849,1022435325195247754),(850,3187043),(851,846779546028261515),(852,1139547609687875765),(853,1094477526137757862),(854,73450582433781526690152601),(855,9187577559523089195088),(858,121510599155912),(859,544971292731129894),(863,1089950282312065105),(864,2028448957264014187361744988487686),(865,3187015),(866,20771621605574722358532351492748804162),(867,1121529912375025817),(868,14942313105852063088706),(869,15052993570294320398402),(870,3285347),(871,1094504467595583690),(872,9298276008122253246514),(874,132506990485703),(875,1237051),(877,1089951383434608754),(878,3285353),(879,1080944184179867760),(883,9003105611338008584284),(884,12080873500),(885,16644472952),(888,1121529913046376658),(889,1010193227901060130431339872281),(890,1139543212648169648),(891,15704948842),(892,122407429021691294629068866),(893,5838954551),(894,109962371137673),(896,601675432936124829964601581606),(897,8523350641186648252554),(898,122408203798455938494070850),(902,1044962122311057582),(903,9298244509318174605513),(919,12080840728),(920,1099011913835520147),(935,47834259341382),(936,14757656497436332810258),(950,1058470170803527819),(951,50583038287901),(953,12215287862),(955,837749804301860922),(957,80273610948672),(959,14362771542),(961,1008886590141939808),(964,58830785011792),(968,65288746582760457151651976),(970,126455515504777),(972,1474739),(974,16912908412),(976,1085496716571312273),(980,133055471313042),(981,9335169527061703000269),(982,76473708765688922161774772),(983,63227824889878),(984,63227824889926),(986,8929061901822569136274),(987,8965964399368870273158),(1002,9150548933144977547322),(1065,62128917135430),(1066,1474727),(1067,14832836817),(1068,56631426211878),(1069,626471110792954177138867232924),(1070,1103514962096447634),(1071,483350),(1072,103366643605651),(1073,103366643826715),(1074,1094503917638443206),(1075,119311441690777),(1076,544999334170386520),(1077,2028448957264014187371642338213922),(1078,100615380738099),(1079,483342),(1080,1058448728514674830),(1081,963874236656754774),(1082,828762948495417479),(1083,1094478076094898346),(1084,62126769504303),(1085,1080949679992873053),(1086,101167351095319),(1087,1040432681274704047),(1088,828762948898070675),(1089,4464621021529240969264),(1090,1139547609419415733),(1091,1094477525801844870),(1092,562985691509096496),(1093,1135043461982617785),(1094,102816283074587),(1095,3691192334),(1096,626472924476849517010888614044),(1097,68723839295544),(1098,1121529911972421813),(1099,68308736531263476317208622),(1100,1121523864993988761),(1101,1121523865665077401),(1102,1139547611231568050),(1103,71031291813405979613216902),(1104,1139513522008596634),(1105,963850593868234838),(1106,56630755123222),(1107,139103322218696),(1108,1040432131049119914),(1109,1117010367546572857),(1110,1040432131183337622),(1111,1121530462063755417),(1112,1117015865104793657),(1113,1121496924475826326),(1114,14315123807345938333762),(1115,1139547611231617208),(1116,846779546229497995),(1117,103366643826827),(1118,824241204979908742),(1119,1058448728581857446),(1120,1062978718233223343),(1121,534850550051387489403358281862),(1122,1094504467595583658),(1123,9150404801458388541468),(1124,9150593969141251276858),(1125,9187528005075795230806),(1126,1044962120432017583),(1127,1040432130981970062),(1128,1134992872366907451),(1129,68723839205405),(1130,8929061886975671803965),(1131,139100905775162),(1132,133046746112064),(1133,9187451394952519974969),(1134,544997684231585830),(1135,1139547609687883957),(1136,116560246309013),(1137,123155772080155),(1138,842269899086766219),(1139,1094443436511944796),(1140,842274297670213779),(1141,132505715417264),(1142,5838954521),(1143,222108463186019),(1144,138553498763357),(1145,138554573168849),(1146,35737886384145),(1147,8929287095548503801968),(1148,102816753819802),(1149,2028404386284037923462673126735878),(1150,2028404384168011861222355525255174),(1151,139104060121269),(1152,1053908840372183095),(1153,12684107832),(1154,136349642858551),(1155,9150639005139001606187),(1156,132505110683753),(1157,463901001343385614),(1158,563016481593065532),(1159,1035930174715650106),(1160,463924642386993199),(1161,129207784136843),(1162,66524816007216),(1163,544997684231733304),(1164,1139543212648317098),(1165,15704227907),(1166,139102985822269),(1167,1139540462124204220),(1168,517967838720778295),(1169,1121523862846480534),(1170,139104060407989),(1171,517946946456313882),(1172,59380809031727),(1173,517972787932512298),(1174,9334899240155627520048),(1175,463901551636135983),(1176,1135041812513890484),(1177,9187451427388851503174),(1178,1080959577744744497),(1179,1080943079768596527),(1180,8965964399367662297222),(1181,5838856217),(1182,563012083009585200),(1183,702630265642000443),(1184,121510599164104),(1185,9150670557827942711496),(1186,136904298930380),(1187,6752183927553227538483),(1188,129753781198912),(1189,9298280542513307254996),(1190,544999332425170969),(1192,9187577558973267247304),(1193,8486326530506415587462),(1194,1135043461982617789),(1195,132506252378321),(1196,8597223194669492920498),(1197,1094477526070509718),(1198,1094477526070542490),(1199,103916131229846),(1200,1103484725190959131),(1201,5436432410),(1202,133605831188693),(1203,9298253519816164606016),(1204,116009685147786),(1205,1094498968359362743),(1206,247606446115881703097323814922),(1207,563016481593032760),(1208,68725986967626),(1209,30226244881179669325561862),(1210,309521583517061521460642988061),(1211,127007620407462),(1212,1099011915513651410),(1213,68723839270941),(1215,131951059394602),(1216,563012083009732682),(1217,1121528813870252208),(1218,6174621755),(1219,247614305056154502556540813318),(1220,12415672368),(1221,123709622419609),(1222,8892267458776856535065),(1223,7181402141),(1224,1022419930287661190),(1225,7181451306),(1226,134702725243050),(1227,213009),(1228,62871522110311706454532236),(1229,68725986902042),(1230,277331515939561726010775109666),(1231,385050),(1232,6174687291),(1233,131953073455146),(1234,63227757641747),(1235,544997684231815238),(1236,128648363900954),(1237,6973711533054597242934),(1238,69521204589670402100715667),(1239,62129655578721),(1240,9335074921779089465418),(1241,1269782),(1242,8523413676186859257991),(1243,68725987016733),(1244,6936818045462168944774),(1245,53331280142350),(1246,237590),(1247,35738087718941),(1248,180241),(1249,6510280733),(1250,48384350666807),(1251,5838921754),(1252,8389402712),(1253,563013732679901276),(1254,9187577559523492823249),(1255,8120967241),(1256,127008761258150),(1257,9150639026028245909586),(1258,4612231007314788229180),(1259,1116992773347090489),(1260,14831853656),(1262,9335142504913780211913),(1263,136903762043084),(1264,1058448728716075162),(1265,5838921742),(1266,14026547288),(1267,2028448957264014187361744988528646),(1268,12027736550504988753992),(1269,68727597703193),(1270,1094503917571096746),(1271,68723839295536),(1272,47832514355250),(1273,8966176093294126874824),(1275,1044962122311344342),(1276,16107602032),(1278,623996742129952878801927929912),(1279,130299712045153),(1280,9298280541963551178928),(1281,623996742166819354151702462556),(1282,623996742240588306150480822446),(1283,9150404769024406110233),(1284,247613398103517356855681761295),(1285,9187573055923462873301),(1286,56630755123282),(1287,7181320251),(1288,1121529913113460923),(1289,963882484068057287),(1290,134698563895393),(1291,68725651284021),(1292,1044962122311319752),(1293,116004383023126),(1294,9150666051479267770566),(1295,4027015210),(1296,1121530463808970968),(1297,117269494144196338226946082),(1298,1823994135250690054),(1299,7969961796232964440078),(1300,8389402704),(1301,42041866005991375639153274678920454300),(1302,14832836705),(1303,9298276039463033012434),(1304,62870046267194771252543623),(1305,7584096348),(1306,8560262142083443261511),(1307,11476099122),(1308,828762948562706567),(1309,123709890822301),(1310,9298240005718076661856),(1311,1121529911972389045),(1312,1121523862912901212),(1313,35738087784477),(1314,35738087759897),(1315,3221610538),(1316,14563549281),(1317,66524816048153),(1318,8389533793),(1319,9298280542513307295960),(1320,9298280542513911234761),(1321,5369315345),(1322,6510166033),(1323,122105197422654854925770786),(1324,102816485294234),(1325,129758144512204),(1326,1139543212648112304),(1327,508963388580306958),(1328,108807788399861599707005000),(1329,1425434),(1330,1139544311555875029),(1331,1116992773347090480),(1332,62129386823697),(1333,1121528814205984976),(1335,6174687261),(1336,119302850658359),(1337,14361845782),(1338,1139540462862295197),(1339,237585),(1340,35737819283481),(1341,101167352135815),(1342,8929066404873044705419),(1343,1474731),(1344,1040428282691068039),(1345,7181402194),(1346,132505983885488),(1347,127558851780679),(1348,66524815949849),(1349,8633918497494601515146),(1350,5838708761),(1351,1058449279075868826),(1352,119311374639250),(1353,563013182588420181),(1354,76171477315286115515269330),(1355,14160846907),(1356,1135043453593067613),(1357,1040455773099294854),(1358,563016481593114706),(1359,76473745650164369412513973),(1360,139102986346675),(1361,1000289707586632952700958244898),(1362,5838921757),(1363,76473708761179823500034248),(1364,133605831123122),(1365,1008923974476701785),(1366,1053945679448522926),(1367,8929070911221921120426),(1368,8633913992245169733770),(1369,12550832284),(1370,66497229585940075653529739),(1371,15089828501748159987722),(1372,123617277192009961460531234),(1373,20771641885506027784754795814830178338),(1374,8389484573),(1375,960679253106959632739512737826),(1376,2028456387322249135360833805762570),(1377,129207784259722),(1379,8117409665079062012051),(1380,32040297801453765893636102),(1381,123616539322239865447612450),(1382,11878801464),(1383,1085497266527543352),(1384,8965919329282165276698),(1385,1085494518957662409),(1386,3689745179342975287318),(1387,5132063721434494096576327475470551),(1388,76171292834334579537576138),(1389,63228093325341),(1390,8389279773),(1391,1121529913046163637),(1392,15503900852),(1393,98414076256338),(1394,63228093325338),(1395,66526292623385),(1396,103366643761299),(1397,563012083009781840),(1398,8634040080387332194393),(1399,842273747645841542),(1400,544755278406032920444406988938),(1401,237582),(1402,12483723322),(1403,563013731270271005),(1404,1237018),(1405,1139544860908806301),(1406,1135039063265132748),(1407,67707852753721205614714937),(1408,12685090881),(1409,483345),(1410,623997044361407791259610415304),(1411,247614305093043486554576797702),(1412,30226355602178159979806738),(1413,1085464276884332678),(1414,20771540470983943131799324541116284994),(1415,2271889873848535090615370251567138),(1416,101167352135706),(1417,563013732679901244),(1418,757657087291571744494617780242),(1419,2535581007851665260734022372622370),(1420,30226355602178159979806743),(1421,1121528814205984944),(1422,9298217461878128607386),(1423,103366642786331),(1424,14462706768234112671750),(1425,15089733908562725429258),(1426,1062978719844114637),(1427,110016824881923523581935690),(1428,270248416523952154),(1429,98416425255046),(1430,517967839056322615),(1431,48384350699527),(1432,8966135548799832473746),(1433,846779546028187787),(1434,16616688737389691836617105506075492358),(1435,563012080190840849),(1436,139103053611165),(1437,138553297920156),(1438,7584096344),(1439,1058449279075721355),(1440,842273747780214938),(1441,4612231016109069262889),(1442,1040432681274695830),(1443,788210208669253766),(1444,481917598943272998),(1445,8670987639222433071242),(1447,9335151502765642449052),(1448,9187451427389522673712),(1449,1094498968627724434),(1450,1139543212715114672),(1451,29922832695026112912244742),(1452,127008760782983),(1453,1040455769877831815),(1454,1121528813870399654),(1455,66524816048183),(1456,594245071879327059109264850984),(1457,9335174031210079281335),(1458,1425430),(1459,56630687957006),(1460,96768768655375),(1461,385046),(1462,3691372569),(1463,1008906382290452527),(1464,62126769537071),(1465,1008885488952279121),(1466,48384350765111),(1467,1171482),(1468,5838921775),(1469,1237039),(1470,3691225113),(1471,56630687907854),(1472,1135039063265132714),(1473,163425616307353245215308726278),(1474,16241819762),(1475,846779546095444138),(1476,12081037487),(1477,968376736571383955),(1478,1474624),(1479,842272098110234688),(1480,824256600088977543),(1481,9298276039463032791218),(1482,1135039612953886896),(1483,6510313489),(1484,1040455773099180166),(1485,1094503917571063974),(1486,126458199072832),(1487,1094503917638443174),(1488,102816753819818),(1489,9298276039463032750258),(1490,121510397894802),(1491,1139544862251368636),(1492,102816619593878),(1493,9150287705671201398812),(1494,1085495068646342832),(1495,1008908581582118970),(1496,6936818041062511763590),(1497,7181303878),(1498,7181303822),(1499,13355270158),(1500,968374537145409671),(1501,1139547611231781052),(1502,30226355597674560419545094),(1503,123709286932626),(1504,1058470169796796554),(1505,1040455770549117063),(1506,123709286916241),(1507,96768768532615),(1508,6752197464743073595478),(1509,9335174031207529119901),(1510,96768768688143),(1511,6936818042713524265127),(1512,9187559539076259971256),(1513,134702725243019),(1514,1094492919300546707),(1515,65289410570967669760229521),(1516,124807254859933),(1517,1139547610761617589),(1518,1139544862318485692),(1519,1139547610493452469),(1520,7181402138),(1521,91816201084998),(1522,1139544860908757149),(1523,1121515618388508818),(1524,9335174029561348718773),(1525,963886882651439303),(1526,8892398125847945208020),(1527,1058442681200550027),(1528,9150422813659485626426),(1529,9150548930945954291766),(1530,136355549880529),(1531,73146875099735434166681735),(1532,1117015867252736089),(1533,9298240006262598221958),(1534,1135035756072149085),(1535,131955691233424),(1536,76171477315281164759916679),(1537,138554169589835),(1538,1103483076057931942),(1539,8929233021562488823895),(1540,8929061902373466046630),(1541,76472675504782428916056208),(1542,4612194984015662948369),(1543,8965964399369407144070),(1544,1103511113872875695),(1545,112163810410637),(1546,109961297395849),(1547,65288783476248604570755208),(1548,1139545409590984885),(1549,1008925627905581208),(1550,128106460790951),(1551,65288783368158364753363089),(1552,702640713217220636),(1553,1053944579198673062),(1554,57181517570086),(1555,96768767614991),(1556,8928908745346887721017),(1557,1135033558256771143),(1558,63229100089386),(1559,133602945163328),(1560,1117024664487215270),(1561,1040432130981437511),(1562,9298276032309361516649),(1563,1062978719843827886),(1564,1121523863249158325),(1565,851248503589388316),(1566,55616380669045303061651592),(1567,9150639029324163661929),(1568,810744149724708998),(1569,9298122849998177460310),(1570,9298249001915302977622),(1571,1058449279075877039),(1572,85772310077578),(1573,968375087236792473),(1574,76171477315281164759933111),(1575,63779392733271),(1576,1859764),(1577,12550856883),(1578,7584096285),(1579,9298249016208954138736),(1580,1089956880120168541),(1581,247610677466957843638193053736),(1582,9150404784419448447030),(1583,9150675031733708955702),(1584,914334090999971996),(1585,63227824889881),(1586,544999334170386488),(1587,123615100178949695544115210),(1588,1085463728873414798),(1589,102816619511962),(1590,8670811983992216232071),(1591,896317493198766215),(1592,1094477526137757831),(1593,128108541304966),(1594,544998782669103126),(1595,8634121186418619629703),(1596,101167351849095),(1597,56825306493165181198278796),(1598,824254950485901447),(1599,842270998262898835),(1600,828762948696760467),(1601,1237135),(1602,1040432681274720431),(1603,977364692157743238),(1604,517946396499173398),(1605,9187564043225575653527),(1606,124807120625834),(1607,136904432885943),(1608,1139513522210095258),(1609,9187577545775906193560),(1610,824194469963718682),(1611,102266795638811),(1612,103916131229862),(1613,7181402171),(1614,8486322025807343607942),(1615,117659959230487),(1616,130299309146154),(1617,8929233021562958790748),(1618,15033860192),(1619,66498447197151379519078544),(1620,102265050841115),(1621,963872585039691799),(1622,8486186851289478258711),(1623,1053942373731975182),(1624,463901001410535438),(1625,463901001410535441),(1626,102816619372694),(1627,4966629423),(1628,56630687907887),(1629,47832514355238),(1630,136123914136696357036982884273683326713862),(1631,1139544311555645621),(1632,35738154885145),(1633,968367938397724810),(1634,134702725259445),(1635,824258249557745814),(1636,5111721881337825933207185560600721),(1637,118210050842777),(1638,1008892086827352120),(1639,1053968762481016846),(1640,72543223806126719480479884),(1641,1099011913835569335),(1642,963849490866233359),(1643,122408351372412926619615298),(1644,9298253517067185291485),(1645,1040432681274515591),(1646,6863017558368784269427),(1647,788165672944754714),(1648,7896048723000072126550),(1649,37783396483986936012668976),(1650,851283146125320246),(1651,6862891425685662310458),(1652,1040455773099180175),(1653,824255500577259655),(1654,2028404386283927211470834052063238),(1655,1121530463808970936),(1656,1121530462734844057),(1657,72846451650961772264423600),(1658,544971292731105297),(1659,1121531013698863190),(1660,9187455947484508856406),(1661,14351864157160289263626),(1662,20106885878558996460207921833785753618),(1663,2312442310632614573846270505598994),(1664,126456052375695),(1665,4612194984015327404061),(1666,9150548930941524910128),(1667,842273747042017419),(1668,4381530368342877992108297727049862),(1669,1139545412208345174),(1670,6936817975635126476822),(1671,1139547611231649980),(1672,6510215197),(1673,96768768655382),(1674,108807751488354105707266086),(1675,8855256889684583260214),(1676,31339772698638),(1677,9187564043226314383574),(1678,623994323983048618884050108481),(1679,1269807),(1680,1116992773347082297),(1681,1135035757280067610),(1682,133605830852691),(1683,63779392643122),(1684,6752183906659150979086),(1685,9335174031210683621558),(1686,1053944577855815744),(1687,3288653839),(1688,282270278373146871828672757766),(1689,35737819226129),(1690,119311374639259),(1691,1121530459982667868),(1692,960671696029278924051612762146),(1693,136905506840755),(1694,1040455773166362759),(1695,1269911),(1696,131951059804241),(1698,68727194968093),(1699,544983388030165042),(1700,123154966773782),(1702,117659959230511),(1703,3154460710),(1704,1139547609419391129),(1706,6936818046012461826194),(1707,1116992773616238712),(1709,9335119933581074186256),(1710,16617114680374698255545491563479261207),(1712,8301872591221211742263),(1713,1139540460647669941),(1714,53332220239894),(1715,837769592087986190),(1716,15839617204),(1717,9150404794861318774800),(1718,828762946549137542),(1720,103366643843226),(1721,12080087096),(1722,138544975315008),(1723,5369282607),(1724,9298239962828600213552),(1725,1134986277444886544),(1726,385053),(1727,131951865233455),(1728,3959660558),(1729,10469507086),(1730,10469507119),(1731,123157785346095),(1732,131951059804252),(1733,1135024764311224376),(1734,9298239962826452434991),(1738,68723839295535),(1739,8634112154473037430831),(1740,8121000024),(1742,12483526703),(1743,12483674268),(1744,1080992561818894365),(1745,2028448957264014187361745592467462),(1746,1135030259722100828),(1747,6510190618),(1748,138553499295945),(1749,9187573055923462799541),(1750,73450139590326567721648266),(1751,10470252679),(1752,74961296409915862293012497),(1754,73450914358082910672863366),(1755,20771215915288153484462613428554760226),(1756,56628540203050),(1757,139100906021018),(1758,68727060914274),(1759,2007219),(1760,66498483964537087903039633),(1761,6174679099),(1762,534850550051387489403224064134),(1763,55617266144289887205113992),(1764,5838684179),(1765,9187451394952520015932),(1766,9150670554528803823816),(1767,1035927974148694058),(1768,1085463728604979342),(1769,1085494517279613073),(1770,1085497266058682513),(1771,16308986035),(1772,1116992775025524801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289419583271545 0xde42698abb19c6 0x20fc51d856505b6 0x20ac42188350f8e) (w 0x259c501891b0f16 0x1edc0088c011506 0x28bc20b84c709b2 0x104c011853712ca)) (q (w 0x2e8a0bbc0db1676 0xdb629b83310f32 0x259c6cb823f107d 0x5dc0a480191506) (w 0x105c263836d09b2 0x8c29b8965145e 0x52659d80db0826 0x90c0ca80971461))) (q (q (w 0x14dc2f88c0113a6 0x246c30f861c82ef 0x1edc18b84af1406 0x131c2f884d902ee) (w 0x2cec2098a2f082e 0x14141ea83cd01b6 0x8c29b89650292 0x52420984d9076a)) (q (w 0x1f7426c88e68047 0x6aa0a4c7e50fbe 0x145c41041778402 0x145c40f424391ce) (w 0xed6526883e86db 0x266c18b8143048d 0x239c41087f31b96 0xed440f441d874a)))) (q (q (q (w 0x369442543b5883a 0x11fc121836c883b 0x524286841d076a 0x1364209802301b6) (w 0x14c40ee854a8047 0x191c3528ab9068e 0x15ac58688b50d96 0x9c1f6832b0926)) (q (w 0x14644e789d50a2e 0x143466c87d70fb6 0x161c2f884d90fa2 0x1f4c3ec87750046) (w 0x173406d87e50fc6 0x143451987d68293 0x36c0a487df09b2 0x90e44787348293))) (q (q (w 0xd0c11b8317170d 0xf4c1e388c086db 0x104e5198824876b 0x111c2298dd70c19) (w 0x8c28683b50a0a 0xb6c38044af8292 0x181611b8914898f 0x187615f8cad0579)) (q (w 0x1f043998a070a2d 0x18764eb861d0d7b 0x1fbc3dd8d21125d 0x183412c861d8c3a) (w 0x3734282844708a6 0x12bc26c801900d2 0x8c2868cd91b52 0x1f2451987c08da7))))) (q (q (q (q (w 0x33c1d3826a8e03 0x134c26a8011069a 0xc9c18881431272 0x9640d285f1062e) (w 0x1faa067c9d70686 0x107406787f31466 0x136400c80690c3a 0x12bc0a48b3b01b6)) (q (w 0x1b4c011850d19b2 0x111c2298cd2819f 0xac668897e84d7 0x11e40f581d912b6) (w 0x5e400c8dcd0b3e 0xf4c1e68da91676 0x334c28283c707aa 0x8c66c826b140a))) (q (q (w 0x12bc28680cf04f6 0x28cc3ef40cf8292 0x20dc6dc87c88293 0x17ac16b8acc82f3) (w 0x1f7c36285a5133a 0xfb41f983270656 0x146430f8a3307d6 0x1ee43e887d70a2e)) (q (w 0x1dd43ec87d30fca 0x111c508896483b3 0x324a1eac3b50a0a 0x10762238453112a) (w 0x7ac5428237148d 0x12be1e983c70b3e 0x141230fc27510c5 0x167a257c41d095e)))) (q (q (q (w 0xf4c44a86d394fe 0x12bc35a89df08da 0x36a41ea80690032 0x33c320850d03b2) (w 0x17c406d80230b0e 0x114c4a843d589b2 0x12be6d4850513be 0x7ac0bc8a3316dd)) (q (w 0xed42cf80690032 0xf5425783d3078e 0x36c2f884d903b2 0x336406786410b0e) (w 0x2bd20bcc50d0046 0xf5606d81d9884e 0x11b41e98a3f0da5 0x33c1ea86b513be))) (q (q (w 0x14340bc80231b52 0x12be11f8a4687ab 0x323c6388b8b113d 0xf4c1e3859b0b3e) (w 0x33c1ea826b0a0a 0x8e0bc80230a1a 0x33f2067c565098d 0x33428c851707da)) (q (w 0x1f8c541845117c2 0x1f5c3ec84d908b6 0x1b9c3ee40cd8fba 0xf1e51687d682f3) (w 0x13641e38a210291 0x189c0bc86270fae 0x8c2f884d9019a 0x522066c0db0a1a)))))) (q (q (q (q (q (w 0x8c3eb84d91456 0x16f40a4417981b6 0x26b414082a10cf6 0x111c229862d089a) (w 0x180442d81790a0e 0x14343eb802309b2 0xcba0bcc0db019a 0x2b3452e42818536)) (q (w 0x5e459c814907ab 0x8c26c87d105b6 0x1f5c3f187b9019a 0x2eea0bcc0db0a1a) (w 0x254416985bd1206 0x189c30083c7116e 0x15f40a443c78fa2 0x140c59c89df0cb2))) (q (q (w 0x189c3eb84d9078e 0x143406681791a56 0x210a0bcc02301b6 0x33fa1e3c769131e) (w 0x369c1c084930212 0x114628c8517031a 0x2e0a263c6051509 0xca4111801d0092)) (q (w 0x1adc513899317c2 0xafc07d80c90686 0x1bdc16d8a83122a 0x1134295825904ea) (w 0x131c28389650c5a 0x33f2111c4d91236 0x145c0a683ed07e6 0x1d7454184510a32)))) (q (q (q (w 0x116c111875f0ec6 0x13641e385f109b2 0x8c26c80db052a 0x264a111c50d02f2) (w 0x263c40f429583d6 0x263c3b243298eba 0x20fa1e3c51907ee 0xca619483c71466)) (q (w 0x88e28684d90446 0x141c10088870c59 0x94454282311502 0x1e404987110f3e) (w 0x1f043a98af314aa 0x28cc3e443c7874a 0x88c3e087c7078e 0x14340bc802309b2))) (q (q (w 0xf343008aa68447 0x88c29b8a650a0e 0x1434194850d0046 0x143442d422389b2) (w 0x71c06743298046 0xf1e5b68736819f 0x247c1e6c3331565 0x8c30085bd1286)) (q (w 0xdb61b6834688a3 0x141c31682751565 0x1d121dac023076a 0x104a263c76516fa) (w 0x6403484c703fe 0x114438084d9076a 0x88c194817909b2 0x11442b943b58a1a))))) (q (q (q (q (w 0x5e41da87eb09b2 0x88e28682230652 0x7fe41281ff1041 0x2082194c4131091) (w 0x1a067c81d019e 0x34f463b857907b6 0xed619a87b703a2 0x8dc20780930afd)) (q (w 0x7fa1edc9d7068e 0x1a435e83db094e 0x1a0ffc3b50032 0x1edc1edc537197e) (w 0x13fc19a8b3903fe 0x13640bc82230046 0x104e5b68742881f 0x108e54184230c39))) (q (q (w 0x1f1a209c5370826 0x6403484130846 0x13640ff8537081e 0x88c0bc8b3909fe) (w 0xed41ed41ff8046 0xc3a1dac3350f6e 0xf6e19a82031bae 0x103e29a8cbf0755)) (q (w 0x33a209cdd914b9 0x104c3808329094e 0xf6c00c8069081e 0x13fc26c81ff167e) (w 0x88c0bc83351672 0x2b4c25340cf8046 0x26c400c80690846 0xcd43f883a5076a)))) (q (q (q (w 0x16f42b941ff8fd6 0x1a41e343299182 0x2cfc1d783290032 0x33c3dd87eb03fe) (w 0x13fc28184d91672 0x8c0bc8223066a 0x32fc2cb88fe819f 0x88e226841c83ff)) (q (w 0x2d3a194cc510ae9 0x14343138223079a 0x8c0678179050a 0xa16236889c8447) (w 0x277c32c857d0b8d 0x165c64643b58c4e 0x140c5e583b5061a 0x13fc17b83351672))) (q (q (w 0x33c11185030a02 0x21da067c02302f2 0x2aca031c66500c6 0x5e628383d31ac6) (w 0x33413580230a1a 0x2ee41054223819e 0xcd4607887700c6 0x8c066827b0446)) (q (w 0x35f400c4223819e 0x5243aa867505ef 0x216c0a389970e26 0x88c01184d90eaa) (w 0xc3606d850d0fae 0x474625860708f9 0x296c16982e90e6a 0x16f41ea8ad70daa))))))) (q (q (q (q (q (q (w 0x14343f180cf0046 0x140c59c814901b6 0x1f4428687d7061a 0x88c01180db09b2) (w 0x33c13581788293 0xbe20bcc50d0046 0x48463884a503fe 0x5e419a8c0f10ee)) (q (w 0x33c01182230292 0x140c4ef81d88293 0x1bd442b889082f3 0xbdc011814904a2) (w 0x33c0a481790eaa 0xce20ecc0db0046 0x11342368b4f147e 0x265c38981d912a2))) (q (q (w 0x1434300885b028e 0x36c06681790eaa 0x8c0a48627019e 0x36e1998c50819b) (w 0x323c45b84710599 0x189c5b1827b19a6 0x8c0678149019a 0x2ee408f81aa8047)) (q (w 0x2e8416640cd85a2 0x31f2067cba918a6 0xb343e541498052 0x6ae118801882f3) (w 0x21a0ecc03318dd 0x34c2043c3030c56 0x2bcc3aa41ff811e 0x17c04c82328447)))) (q (q (q (w 0x177c52d426b83b6 0x149432e42f7880a 0x8bc6808230861b 0xe946678810876b) (w 0x63442f8ca8878f 0x80c63085a2879b 0x125424d86ca87ab 0x8dc43f801887b7)) (q (w 0x2dc41a182d3081f 0x301432e4413868a 0xefc2ed441d85de 0x14621dfc3fd0a32) (w 0x33ba211c3ed09ba 0x492228c2ef180a 0x2cd2238c0030012 0x314027801d03be))) (q (q (w 0x6440c78229044e 0x2ae414b401d8526 0x31aa0efc4eb0d22 0x13cc57b42978286) (w 0xd1c00e8344894f 0x4c4061818c803b 0xf3c2cf40c381fa 0x13ae18f8308898f)) (q (w 0x4d60c08135017d 0xbb45c2450180e6 0x141e4c585288a0b 0x77455c45738336) (w 0xbe22bfc3470686 0x9e463f460791f2 0x18b6090877a8c3b 0xb340e682790351))))) (q (q (q (q (w 0x9443f94279859e 0x73c2b046758e2a 0x2f0459983d48d6b 0x1b4e49c8db48d7b) (w 0xbda36ac1d31369 0x2c6c2f485eb0a72 0xd7c2ac8b9c8bd3 0x54c0a38c3a8dcf)) (q (w 0x1e3620f84d68e03 0x197442dc2a70cf9 0x1aa43bf48638c6a 0x1c62048878ad2) (w 0xbcc53f48918016 0x227e5d08aae913b 0x3012473c00915e1 0x2454393491b8556))) (q (q (w 0x275c690492f8e2a 0x253e5ce83e69273 0x11aa4b3c43308b1 0x188c3eb497d883e) (w 0xd0c0e446238fd6 0x166c1e28a5a8393 0x28641c485588b37 0xdd40168870933b)) (q (w 0x32d2016c5570712 0x28ec2944389822a 0x17e454387b0935b 0x17742b186450c92) (w 0xfc0684649883e 0x222c66949b1914e 0x220e44183469117 0x2a191c4e90645)))) (q (q (q (w 0x14d456186bd03c2 0xcd418746bd8406 0xd0c44683c0936b 0x9ec6408dac911b) (w 0x276e0de8d4e93a7 0x27d60c9846307d1 0x89206fc0df16a5 0xe943c649fb8482)) (q (w 0xf1e1e383e49407 0x138c26b81f71b45 0x2a0c1b4836109ce 0x18320fbc3a50e9e) (w 0x17e2502c2af0542 0x164a503c5430a7a 0x7da508c1a3034e 0x107c3a78a070692))) (q (q (w 0x64a0fbc3a51422 0xf842354a078126 0xec05e4a118326 0x5d447c4a27812e) (w 0x1cc4c58573182e 0x262a518c0b71457 0x2da523c51d1b82 0x33ea526c1390052)) (q (w 0xa409c4a558112 0xec05f80bd02e2 0x2be44c4813e82e3 0x29b657c813894cb) (w 0x65452380f10efd 0xec5bb80b6948f 0x1cc523814319c2 0x53c0ca85231316)))))) (q (q (q (q (q (w 0x2f140798a6c948f 0x29b601d81950a52 0x5d40b9851f1499 0x50c670803b14da) (w 0xa8c53f4173832a 0x5d6189831102fe 0xfc0ba8a2b0efd 0x21cc0ca8a3b0a3e)) (q (w 0x14a40798bc482eb 0x5cc43981750306 0x143c0a78195148e 0x1df4406801c82e7) (w 0xa9c61c41758ff6 0x28ae4c4865c82ff 0x2792523c1730e75 0x2f6c3bf49e588fe))) (q (q (w 0x197c25f873a949b 0x2e02536c2d305b2 0x34bc1604a858406 0x2a8e070842e950f) (w 0x9d40f080df0621 0x1fa20f0c77f01bf 0x1bcc28c4aa79a0a 0x1d6c16c8a468de7)) (q (w 0x291e3df88d3068e 0x1e9c3f4823f02e9 0x14620bac7a70126 0x327c0c84abb8806) (w 0x2b5e101836c958b 0x80c32e89950efd 0x22ac169814f02ea 0x19bc19f8b5095e3)))) (q (q (q (w 0x20442d3865d0c22 0x1fa445582d315e2 0x1cec4558cf91032 0x2bc63f487bf05b2) (w 0x22ac57884d9110d 0x1a02586c80b1466 0x354432e86331362 0x158c53449b18336)) (q (w 0x2cd638c8b338cbe 0x33e41698b0d1362 0x1efc16c873b15e2 0x2cd2578c8ab0fd2) (w 0x1cec67c8af102e6 0x1efc16988ab05b2 0xa3c15e4af18fd2 0x854124832f161b))) (q (q (w 0x20340b28343068e 0x2cd633182fb0efa 0x1fec3be8a55031d 0x17dc26b4a558286) (w 0xc422fbc3a51326 0xaf4160825914aa 0x85419282490d16 0x20341a18347062e)) (q (w 0x2bc459a875b0efa 0x29560a787bf0fd2 0x1c641608173193d 0xd1c4bd824b0eb6) (w 0x1fa45788a551032 0x13a468e4a558f7e 0x1d6c25f89b11032 0x20642798d1c9363))))) (q (q (q (q (w 0xccc3bf4af18eb6 0x26c44058af1166b 0x92c39d871902e6 0xd1416988ab05b2) (w 0x1efc0a783170686 0x2cee2c387e90b9a 0x17342c38be90efd 0x13b41fe8518967f)) (q (w 0xc940db86910d92 0x92412284930932 0x22ac48a85d50686 0x1fec3be880d102e) (w 0x145a192c7e90f7e 0x126c28d43fd8de6 0x2cfc19243ff87fe 0xa3c17e43259676))) (q (q (w 0xd0c1248245065e 0x5cc39d82d914f2 0x1df440683250eb6 0x1fa40a782fb0f7e) (w 0x24b455d42fd8cc6 0xbf438c824b0806 0x77a17ecb3b0fd2 0x92412283fd07fe)) (q (w 0x1cec16c8a790afe 0x169c606871902e6 0x203417e881915e2 0x17343df87fb0efa) (w 0x77e2c387e914aa 0xb6439d8cf91665 0x92c1a382d31156 0x26c2122c7e90f7e)))) (q (q (q (w 0x22ac16c873b02e6 0x1fa42e687bf05a6 0x1d6c6978af285fb 0x173a192ca5502e6) (w 0x53c3df8c9f1a1a 0xbf41a383250e76 0x77c40582450e32 0x77e2c387e91676)) (q (w 0x8bc11b8d19068d 0x6f443880790406 0x29543f481df1022 0x5d63df814f02ea) (w 0x77e19989950cf5 0x2462122c9150f7d 0x9143f442fd8406 0x13dc2bc8bac848b))) (q (q (w 0x79c5874325914e 0xffe1d28ca087fb 0x7ac28783250cfe 0x20441a1836d062e) (w 0x53c0ba881305fa 0x22ac3f48245046e 0x16945aa43258c82 0xdb418b81eb0b1e)) (q (w 0xc94407852d0686 0x91411b87e91156 0xbf440888150c82 0x9160a781751026) (w 0x7ac2c785a51499 0xdb625c8660864b 0xc941da44038e76 0x17842014325829e)))))))) (q (q (q (q (q (q (q (w 0x2f6c16982d90b86 0x8dc3bf83470c6a 0x53c407852d064a 0x204c3f488110f7e) (w 0x1134262432582ea 0x2884179851d0716 0x221c3bf86350cb6 0x205c19285770ab2)) (q (w 0x53c40a82fd048a 0x2882122c1751026 0xbf640b857713ee 0x205c32b8a510945) (w 0xa945e78a00864b 0xc942aa8931055e 0x156c122814f05fa 0x5d440988170aee))) (q (q (w 0xc9611b8aa685fb 0xe2e0ba88130bda 0x158c201c8ab0c99 0x26741c5444d8c82) (w 0x100a1c5c641089a 0x11345ca44038c82 0xbf4622838a8933 0x80c24c42fd848a)) (q (w 0xed40ba8813029e 0x9143df87e90c0a 0xee4330438b85fa 0x16745d089950bc2) (w 0xee63bf82370792 0x17ec37682b51a29 0xd1c1a282d71572 0x1df440688110a5a)))) (q (q (q (w 0x80c1dc42b5901e 0x205c4098237056a 0x34bc15d81908933 0x14b42b1854b0bf6) (w 0x80c4088b95056a 0x1efc3f48499076a 0x5d4409814f102a 0xbf440782451032)) (q (w 0xd8c36542b58716 0x70c2d785ad0d22 0x158c2a4854b0b1e 0x80c4088b950a5a) (w 0x20340a783b503d6 0x204c3df87fb0efa 0x186430d880f02ea 0x199c2c741c39032))) (q (q (w 0x80c408852d068a 0x163a15dc80f03d6 0xb5c333858d18b6 0x20442968347068a) (w 0x70c11b82bb0772 0x184c30d88170fd2 0x206417e880f056a 0xbec3df880d048a)) (q (w 0x20540ba8813029e 0x13a433841c3843a 0x2e1c18b88730eb6 0x205c40c8c45064a) (w 0x1dfc5d0899519de 0x80c0ba88130a72 0x9160a781c30a76 0x80c12285bd03bd))))) (q (q (q (q (w 0x53c0e1853b0efe 0x29720e1c1751026 0x2b3c48f834104a6 0x1fa43bf86351156) (w 0x16f433d867f08a6 0x1dfc19981751026 0x14ec122c1c3029e 0x5cc67a8718856b)) (q (w 0x1e9c3278aab0577 0x1fa43df82db0386 0xbf63ad82b5188a 0xc9620888f50e31) (w 0xc9440584a705f9 0x70c3d381751026 0x1fa43df82db1032 0x227a17ec2b5188a))) (q (q (w 0x2c6c500817f0b2e 0x14e40ba88130aee 0x94c15a814f0a76 0x1c646d881c30efe) (w 0x1fa40e187a70f7e 0x17b411b8a4682ff 0x205c62282fd089a 0xad440c81751026)) (q (w 0x206217ec17f0fd2 0x5fc3f482b5148e 0xaac357880a864b 0x17b450083eb0822) (w 0xbf42bb8325046e 0x14e415a877f02fe 0xd0a0bfc1751026 0x1cec16c83db1572)))) (q (q (q (w 0x13bc279875b02e6 0x1efc3fd877d101a 0x19f4580865c856b 0x102427642fd8c66) (w 0x273c1a181730eb6 0xbf440b88ab17f2 0x8ec11c82b51032 0x1e9c3fd877d101a)) (q (w 0x204c208880b0682 0xad623f84d902ea 0x245440c82fd102d 0xd043df82b5148e) (w 0x146c23f851909b2 0x5d440984111016 0xad63f481c307d6 0x242c115855d101d))) (q (q (w 0x20442d182f703d6 0xe7c38c8085074a 0x34cc53c803885fb 0x1b2c3f48693047a) (w 0x146c21e83b706fa 0xd7c17e880b0a32 0x1c6404283e507ce 0x1efc3fd880d056a)) (q (w 0x70c3d381751026 0x89a01cc3eb02fe 0x3114201422799aa 0x1cec01d8034856b) (w 0xaf416182d901f6 0x2d5c06082631146 0x21411d82390e32 0x152c03c808b0122)))))) (q (q (q (q (q (w 0xdcc0eb828b044a 0x15f43bf81c71216 0xad440b88cb0aee 0x5d440987bf0ac6) (w 0x1fa40e187a7102a 0x22e5238226810b 0x1fa404285ed046e 0x204c0a781eb040e)) (q (w 0x1e9c122881902ea 0x1e9a048c0390386 0x1162045c1c30116 0x66c07a86370a12) (w 0x1dfc1ae81730972 0x2e405d857d0086 0x18402d88170866 0x21415a80030012))) (q (q (w 0x8f42f687190ac6 0x91440c808b046e 0x204c01c81c30f4e 0x2441e485a302ea) (w 0xaf2021c7e902fe 0x19b433985f5067e 0x295c1f286c90776 0x3354658405b8442)) (q (w 0x10d41b1805b148e 0xd74145854d0a96 0x232c2be877f038e 0x20342b182b5102e) (w 0x204c3df87fb0efa 0x70c3d3881502ea 0x94a02dc7e91032 0x2162f68237148e)))) (q (q (q (w 0x20643f4804300b6 0x204c01c81c3048a 0x168c1cf83c902ea 0x5fc048859d0b4a) (w 0xf4c2f0836c8087 0x1dfc354863517b6 0x205c16982d90e76 0x204c11b8915068e)) (q (w 0x2a0c2f9858c80b7 0x18e433e84d9074a 0x1dfc1ae84030666 0x203c4658579102e) (w 0x158c2d285c300ea 0x53c02d85ed0bd6 0x20540ba88130f7e 0x1e9c02188110072))) (q (q (w 0x205a02dc7e90386 0x158c15a80751196 0x1e9c40a81750f7e 0x16c40c80850386) (w 0x204c02188110fd2 0xe601c81c302ea 0x2e8447c85bd0ad9 0x2e94306404391fe)) (q (w 0x164202dc12904ea 0x2160f58075874a 0x22e33e805b0efd 0x22a048c1eb07fd) (w 0x2cd40a780391a16 0x111c551408b829e 0x3d64bd88188173 0x202a0bfc8731b15))))) (q (q (q (q (w 0x1cec23f84bf136e 0xb4c45582d90cba 0x1fa4439875b02fe 0x53c04588190f7e) (w 0x5fc157877e82ff 0x1fa404580f482ff 0x3d415d875a81eb 0xafa07ac7e90f7e)) (q (w 0x295c0c68191011a 0x203464f802714ce 0x20643df87fb0efa 0x22ac3f488170116) (w 0x236455881701ea 0x37c2a98b770465 0x80c3bf81430b92 0x23400c8b87048e))) (q (q (w 0x5d4409808b0072 0x152a046c17f029e 0x71c2d080f58a56 0xe42b1808d1196) (w 0xe467b87bf02ea 0x2b7c3bf41c3811a 0x70c00c8c470a6e 0x5d4409808d0aee)) (q (w 0x2360bf814f0072 0x2b7c18782030a6d 0x2b7a0e1c77f04ea 0x1e9c0e3877f01ea) (w 0x1efc2bb88cb0386 0x5fc2b1814f0072 0x8dc55381751026 0x100466b408d811a)))) (q (q (q (w 0x6dc23f85170a36 0xb54195865f1016 0x205c1698a6d05ae 0x24541a383450e32) (w 0x1fec3be880d148e 0x206411b808d0f7e 0x353207ac7e90116 0x3354114417382e6)) (q (w 0x71c0b98719047a 0x290445541738f7e 0x1d6c279897b05a6 0x22c40c87e902e6) (w 0x10442f64173811a 0x23407a81731016 0x32ca0b9c1751026 0x1fa40b98719047a))) (q (q (w 0x14d44ce41738f7e 0x203c2f68b9502ff 0x22c04680f502e6 0x5ce0ba88130072) (w 0x2345ca82030769 0x3d40ba88130116 0x5fc0a781730f4e 0x23407a85ed172a)) (q (w 0x5d440980390116 0x22e1988b888073 0x26a2046cd170f75 0x280c3e340f591b2) (w 0x134360414f8f96 0x1dbc4c280c9086e 0x6340c780171b4e 0x146428b8381028a))))))) (q (q (q (q (q (q (w 0x5d64d387ee82e7 0x5fe1fa83ef0d95 0x4c10a829911f9 0xd1c061813103ca) (w 0x19b2009c1910266 0x261c23240c38c26 0x75e29a8ac28387 0x79c1c2843d16c1)) (q (w 0x2e9a0f2c64d0c9e 0x20fc29685fb0c22 0x211c29c80650b46 0xc3c43b86df04b2) (w 0x26e40e7883715d2 0x25344094065839a 0x1fcc4248b8b05d2 0x2fa436f86110556))) (q (q (w 0x29fc1008745174e 0x7340328cb50406 0x19419989f880cb 0x27e415382cc80cb) (w 0x7344dc422198a6 0x56c36f42278442 0x315c57b424582b2 0xbbc3f981291092)) (q (w 0x9e43b2884b0556 0x27e445c86df09d2 0x884032884b18a6 0x73411382450eca) (w 0x4a65ac88ce80cb 0xb42110c2ed13f1 0x196032822798a6 0x124009c0130685)))) (q (q (q (w 0x1e3c4018191031a 0x95a131c7f3105a 0x9e602f8235012a 0x98a14cc2011741) (w 0x2e8406688130922 0x3ec42489f90532 0x19416282c705a6 0x27e2110c2210e8a)) (q (w 0xc52110c22105de 0xa6603280fb1366 0x8bc11b83450fe5 0x19418b82990592) (w 0xad44d98312856b 0x25aa15ac06501f6 0x1aac0e789690a6e 0x98a15dc2010406))) (q (q (w 0x204c24887f305d2 0x46409082638e8a 0x212407d82cb1656 0xad403282210402) (w 0x4545c58262858b 0x3ec16281cd0dbe 0x19411082011092 0x11fc4994263856a)) (q (w 0xad61b3852d114a 0x31c415d861d0dbd 0x2e62162c22100ca 0xad441b81cf16b6) (w 0x98c110806501f6 0xb14423853b08b6 0x48436f4263907e 0x98c4094121823e))))) (q (q (q (q (w 0x1b7a090c0650242 0x194101861d0292 0x314c16541218242 0xa62110c22104c7) (w 0x19416481210402 0xb6c3e840658442 0xd1c3dd41218fc6 0xa664f187ca8443)) (q (w 0xc2a15ac1530fbd 0x8fc11242c584c2 0xd3c2c68800858f 0x2d2442042fd8696) (w 0x33b40c743258fc2 0x43416a82d70636 0xdb60c88347068a 0x33ec18383190d15))) (q (q (w 0x52c69c43738312 0x23ec1b9818d057e 0xc6c16b8089011e 0xb5e1a2834706da) (w 0x217a1b6c1450ecd 0x6545eb43738202 0x19f44ca8aae8717 0xee608c8bc8876f)) (q (w 0x4dc09d83991281 0x4f4054813a8733 0x12dc25e85d28777 0x96e42b825a8803) (w 0x2072201c8f30b35 0x8fc49e440988aa 0x11361b3897c888f 0x1fa21e5c3cb1825)))) (q (q (q (w 0x11563fa84538f5e 0x10c21e2c3c5098d 0x8fc3fc44498892 0x112432e44999096) (w 0x2dcc41044498f52 0x81c5c044a79a82 0x131611f8d28896f 0xc0a263c2030b39)) (q (w 0x9c466344ed92ca 0x8fc2d387f089df 0x13ce2ee85d70932 0xf9a284cda10ec9) (w 0x23e453f455987f6 0xbbc3158cee8ab7 0x15b6178889a8abb 0x15fe0c6887d060d))) (q (q (w 0x163e019803112b5 0x25722cec4910ca1 0x16be13d82cd0ab6 0x13b22eac0830e4d) (w 0xbb444044ed8046 0x159e0d185668be7 0x5c21fec53f07f9 0x12fc2004171832a)) (q (w 0x14060ca85008803 0x8c20e2c34d0389 0xbbc54f45f58406 0x186e0cd86808c0b) (w 0x2da206dc0db0cf9 0x219c09c461d846e 0x20c007465780e6 0x1e6409282d08cc3)))))) (q (q (q (q (q (w 0x1a060068855000e 0x1d1a349c00b0755 0x1a143b446af8782 0x98a376c41f028e) (w 0x24c1e346f3837a 0x88e43782228edf 0x2e043d3caa10f31 0x6b410288c517da)) (q (w 0x10a43058d3d10ca 0x25e429a842d08ee 0x2fb45c047a98046 0x6e44328205118a) (w 0x18bc54a842d08ee 0x11de29a8d3d0c62 0x1f3a3dfca7f0791 0x245242bc74b0202))) (q (q (w 0x5cc3b5487d9a5e 0x20243cd88330fca 0x27544688ce69103 0x348a443cd2d1102) (w 0x15c0c3489b8b7e 0x1f9202bc16302be 0xba43f1415f8942 0x2cf43e441638e6a)) (q (w 0x228e58187e4913f 0x183a455c86f0fbd 0x1f7213fc42d04fe 0x21bc3bb48b990de) (w 0x623bbc079012a 0x23160e681eb1a9e 0x232e00280090131 0x236640f8a3d00e9)))) (q (q (q (w 0x1e741d28d2512e1 0x1a4c2868ca50dee 0xa361468d3091eb 0x2cc247dc2c30582) (w 0x1bdc0068af5152e 0x23fe17c83a291fb 0x2c47f83b905a1 0x23f422d88550f32)) (q (w 0x1f422bac8f50aea 0x1ee247ec34510be 0x1efc2c441218242 0x15d634985748f7f) (w 0x1e6453f89b51565 0x35ea2bac8f50aea 0x23d61d2851914a6 0x90e43782430f71))) (q (q (w 0x23d651488f51089 0x90a284c3f70a11 0xc7c66048ff8126 0x246647f80189217) (w 0x22aa48fc49d09c9 0x48e04988b90246 0xed22bacc510ae9 0x1f42455c5eb0b2e)) (q (w 0x1faa45cc7151606 0x28a4244492d9aea 0x28a442b49318a36 0x361c091815e90af) (w 0x245469781908247 0xb7c08082c10fd6 0x80c46c49338e7a 0x222412881eb0fae))))) (q (q (q (q (w 0x1e46978233046a 0x35240c881bd104e 0x187a4a0c7eb0582 0xd0c0c787d7062e) (w 0xec32b461f9126 0x8c19887b7030e 0x15d4078850d00d2 0x2e540f24657832a)) (q (w 0x14ac2a986111302 0x207c307860d074a 0x1ddc27381d7085a 0x8c45688a81012a) (w 0x83c12c83b5045e 0xc2411b830703d6 0x1f5c444831f02a6 0x3ec3f5828b0cae))) (q (q (w 0x1f0449980691282 0x14344138ccd0aea 0x1c6c041861e83cb 0x15d43f588b103ca) (w 0x7962868827104a 0x303c00c81cd0199 0x1f5c049887700c6 0x3334449861f062e)) (q (w 0x15d43f582710686 0x11e4306461f8a1a 0x9c464288ad0556 0xba430f47778aea) (w 0x79434d87eb0e7a 0x14344128575104e 0xb34458862283cb 0x183419b82a708f2)))) (q (q (q (w 0x2a8430580db0cfa 0x15d401181e50c5e 0xa1443140db8a1a 0x7962ba80231542) (w 0xafc0c8815103fd 0x7fe0808373031a 0xb4c17987c10e7a 0x1834236865d084e)) (q (w 0x18ac3fe828b0be2 0xa1628680db0aea 0x22bc39e890b0fd5 0x9c414f87d70f82) (w 0x794413828504ea 0x15d428680db0c56 0x18ac317885081b7 0x6241ee899a850b))) (q (q (w 0x187e28c83cd0446 0x36c286866311e2 0x2be05788668c47 0x222615382ad03e1) (w 0x8c550867d0c1a 0x28cc42549338aea 0x36c311893311e2 0x2506286806904a2)) (q (w 0x23c430fc61f1101 0x15d44a0862f129b 0x2ba4a0c50d01b6 0x4ec09b85c50762) (w 0x2f4c4ca8cc30406 0x8c15582b10c5e 0x143403482510aea 0x10b4444815c815f))))))))) (q (q (q (q (q (q (q (q (w 0x250413a80af0c1a 0xab409e40af8aea 0x11e4216815d054e 0x15d413a860d08da) (w 0x11b423c813c8763 0x23c431188808b8b 0x8c50286238cfa 0x222628680db0aea)) (q (w 0x1714156867d1299 0x36c2ba80231112 0x188a444c3b10a1a 0x8c1d88889054e) (w 0xec628680db0aea 0xec431788f11af1 0x15d412880af0166 0x8dc286806901b6))) (q (q (w 0x4dc23a8140815f 0x11b423c813e8763 0xec415882a30c1a 0x26fc38943b18aea) (w 0x14641fc8c210e2a 0x143447880db0c47 0x7c4156815c9113 0x222413a860d085a)) (q (w 0x67411b85751266 0x1020f8c50d015e 0x330c002813b0962 0xa945e9899502ba) (w 0x23c431182af0562 0x15d41d881f10c5e 0x2bc0ce823701b6 0x10b40ae41f18a1a)))) (q (q (q (w 0xa7c499860d1112 0x6740f882ab054e 0x14342ba8237015e 0x7c65858d88815f) (w 0x145c23f813b178e 0x1a406d85750562 0x6741d888f1015e 0x7c406d44b18a1a)) (q (w 0x94010823283e3 0x1ea425388f48043 0x12c4010826b1616 0x2bc03480db0762) (w 0x7c2012c50d033a 0x11b423c81390042 0xaac14f82a90c1a 0x1a42ba88f1004a))) (q (q (w 0x96286819d015e 0x674012862f1265 0x1f72012c5750a1a 0x2eba0cec9a11326) (w 0x7ac102819d143e 0xeec01d82310372 0x11b423c842d0b8a 0xa9c156852b082e)) (q (w 0xd5430683170666 0x15d40118aa10cfa 0x94057850d00d2 0x14642848880833b) (w 0x154c1188b950402 0x2a040dc805f012a 0x187a0f8c8f10a6e 0x36c3d483b50406))))) (q (q (q (q (w 0x67447880af00d2 0x10b439843558a1a 0xd540f843b18aea 0x143403480db0aea) (w 0xec40ce8025015e 0x6e45f7888683e3 0xa7c36885c50076 0x182412c82750546)) (q (w 0x36c2ba81f10c16 0x23c401280af00d2 0x6761d8850d033a 0x15d40ce82f3115d) (w 0xeec2ab8232833b 0x9fc08b853708fa 0x2bc30f815d085a 0xac415582a5004a))) (q (q (w 0x23c428b847f055e 0x15d40ce862f00d2 0x8ca0f8c0db0a1a 0x4f41dd803b03b6) (w 0x11dc5f783b51986 0x23c428b847f03e2 0x18ac15582b10c5e 0x1a40578025033a)) (q (w 0x9628680db0aea 0x25ec6ab849d0e6d 0x24e428b84891756 0x1434478802501b6) (w 0xd0c38084d2815f 0x105c0e483171272 0x2a8433e860d062e 0x24e405786630c5e)))) (q (q (q (w 0x9406d85750046 0x11b4082865c815f 0x2bc2ba862b0c1a 0x41414f8d36820b) (w 0x23c42ba862b01b6 0x41628680af03ca 0x23443aa832d0fc9 0x67413a815c833b)) (q (w 0xec40f28105062e 0x2be2ba80af0c56 0x1eec39b8b7d0ead 0x2f92012c025015e) (w 0x1a447f40af8c5e 0x14342ba8275043a 0x1f3c0ab87b8820b 0x370a0f2c6b70393))) (q (q (w 0x1fe43e8892d09be 0x21440ab87e283e3 0x1d2a0abc1f103ca 0x27243e785bf0b9e) (w 0x55c457865d08fe 0x9405780db0a1a 0x9d415282590046 0x299a0abc575053e)) (q (w 0x1f8a0f2c2431a5e 0x1c4a121c91513de 0x8cc4378cc30776 0x8dc697822f00be) (w 0x11fc32e81e50486 0xa8c51489c907f2 0x41400c82a5053e 0x9d40f88157037a)))))) (q (q (q (q (q (w 0x8c2ba8025015e 0xb5a082c50d01b6 0x20cc3f280b51a5e 0x55c0d081051012) (w 0x94057827503e2 0x143406d80230aea 0x2bc13a81f10392 0x36c0118575004a)) (q (w 0x15c0c141058a1a 0x14641ee84d480af 0x26344254157831e 0x144c1fb81c98e96) (w 0x195c49884df07d6 0x63407d89971af6 0xc440a181571532 0x9405781050662))) (q (q (w 0x145406d80230aea 0x2bc0a180db02ae 0x15d419883110046 0x135a0abc025020a) (w 0xbcc0c6885712c6 0x225420b846d0cba 0xc440a181570c56 0x8c05781050662)) (q (w 0x55e2ba80db004a 0xc5c14283b100ad 0x7ac45a8309139e 0x8c467d80f1032a) (w 0x1d2c6bd82370032 0xb5c25080790112 0x2d41b9818d132e 0x20cc3fc85bf0fca)))) (q (q (q (w 0x13743e788090f36 0x2bc0ab84df09b6 0x36c0118575004a 0x14d412888aa83cb) (w 0xfe43ee82b50e26 0x26842698a831466 0xfac305860d082e 0x15ac1fe41f18a32)) (q (w 0x124c326821704ff 0x108c519866d0486 0x1f4c3f281210fc6 0x370c3e887750f72) (w 0xe0414586110c56 0x2462121c5170a32 0x79412181f100d2 0x9401180af020a))) (q (q (w 0x55c286857501b6 0x33c4628c0e804b 0xb3415382d1037a 0x15d4012827108f2) (w 0x6e45668bee820b 0x21bc04980191772 0xb4c216869b1192 0xb34155860b0a6e)) (q (w 0x11b4213827108f2 0x55e28680250aea 0xfdc32786690391 0xd0c49883eb0a26) (w 0xb4c34d81571532 0xb3415582a70cfa 0x109c011827108f2 0x36c012857508da))))) (q (q (q (q (w 0x1fdc4f5873682af 0x1a6c06d81570ff2 0xa9c33e846d084e 0x9c423c82cd0556) (w 0x55e0118575004a 0x48c1a0816d0bd9 0x14d42a98019049e 0x10a428681570eee)) (q (w 0xa9c33e82d1037a 0xb34155860b0046 0x15d4012827108f2 0x41402b819f020a) (w 0xaa4216869b0a1a 0x9c423c82cd054e 0x4160118575004a 0x4140ae87771b3d))) (q (q (w 0x9c423c82cd054e 0x48e2168575004a 0x57409181570875 0xaac153867d020a) (w 0x11e42168427059a 0x9c406d802308da 0x41601285750d36 0xf3403889b30309)) (q (w 0x355407d86a30876 0xac43178bd5059a 0x183451f860f0556 0x9c434d8105140a) (w 0x8c2ba80db004a 0x36e1728346804b 0x1b2436581b70cd6 0x29fc2d141058506)))) (q (q (q (w 0x1d5c53b87148247 0x5b60cb819b02af 0x14e42ff82591159 0x35b20dbc5f10a56) (w 0x72617685f310ea 0x1f120f2cc59109d 0x33043fa41f18222 0xa164a2865e8487)) (q (w 0x16821a0c19d0fa1 0x158c5f143558c56 0x11941b381f08763 0x81413c43fd88ce) (w 0x11b645287ee84f3 0x19cc50b82170d15 0x11de1a2834303c6 0xc14027820f0acd))) (q (q (w 0x82c43b420f860e 0x18444e5406380c6 0x12261788cf088f3 0xf32258cad70031) (w 0x143440a4509993e 0xb4c1a387f48a2b 0x107c57145578cbe 0x158c01b8a348ad7)) (q (w 0xfec53480a30ab2 0x3b40ae40378496 0x28e068814111c2 0x15d609f82a90271) (w 0x1da2e2c86102b9 0x173e27d84ff00aa 0x1d5447c8dbb1ae1 0x187e0a1814702a6))))))) (q (q (q (q (q (q (w 0x1474290818b0ae9 0xd1c5c6418b80f2 0x2fc11b861f0316 0x148428f84ff0b9e) (w 0xbb4095418b85a6 0xc004800b01f2 0x14340c580b700ee 0x147c27d84f709fe)) (q (w 0x14e20c5c51d0a42 0x16f42d18255190a 0xd7c4be83248b9f 0x9442f08019073a) (w 0xb2c0de85cf0b8e 0x8dc00180590256 0x2dc05e80770796 0x55202cc56901f6))) (q (q (w 0xb2c05f8019037a 0x6e40958055012a 0x183402c80790052 0x3b4051867b085e) (w 0x34415682b111c2 0x14340c58141027e 0x147c27d84f709fe 0x156453851d0a42)) (q (w 0x8dc28e852114c9 0x15427f8157028e 0x2f7464d876280b3 0x34405182b10eaa) (w 0xd1416983170282 0xdc3b240b7868e 0x1c244538083016e 0x13dc26c80590eae)))) (q (q (q (w 0x8dc27f851d0a42 0x28a01bc51f00aa 0x1660a080d1055a 0x15d447080d30621) (w 0x3ec1e640a38272 0x1474290813f016f 0x215411940d189fe 0x13fc6ce40d38552)) (q (w 0x554069801882ab 0x34c05b813881a7 0x13fc28e852101a2 0x13fc6c140b7806e) (w 0x2aca068c0190126 0xb4c1a389370086 0x10e27f80d10032 0x1640518c490ab5))) (q (q (w 0xc5c1538d728147 0x10c11882010146 0xdc05b805905a6 0x15428e852109ee) (w 0x320c07c403789fe 0x147402a80371196 0xde27f84f70a42 0x51c01f89970e25)) (q (w 0xdc27f8755114e 0x13545de84d280ab 0x1c74385886f011e 0xde40a984d9132e) (w 0x14342b48037007e 0x2aca02ac8a700aa 0x2acc02a40598372 0x2b5c5d340a389fe))))) (q (q (q (q (w 0xd1c11b8b0b0086 0x218409d82d30556 0x164051833301da 0x15428e852109fe) (w 0xdc453803d007e 0xa7c09583988087 0xccc0ae88e118a6 0x143402180091566)) (q (w 0x148427d84f709fe 0xdc453803d00aa 0xdc453803f02ae 0x54c654403789fe) (w 0x10e27f83cc807b 0x1ba202ac9bd0ecd 0x15420f84d3028e 0x1544de875a80ab))) (q (q (w 0x15627f84d90a1a 0x51c07f83790759 0x1df440a873b114e 0x1364286875b101a) (w 0x16602a84ff006e 0x40c3a38adb0e55 0x13fc26c805500b2 0x15628681c1006e)) (q (w 0x32ac39b8a430e55 0x15a40c680598206 0x2de28681c08147 0x1d1a068cc9f0085) (w 0x34e3e5880503fe 0x2dac00c89b3151d 0xdc64f80550666 0x277445340ed8a1a)))) (q (q (q (w 0x15428f8bdd0c5e 0x6466889fa81f3 0x80c03b809b037a 0x22ec6d782d103d6) (w 0x9b464885c5061e 0x13ec27f80f901da 0x15419985210a3e 0x26e03a87c680ef)) (q (w 0x10e415f80ed8b4a 0x221207cc2591272 0xc4c0f580f911f2 0xccc0c681431922) (w 0x2b9435740f9993e 0x1d6c4c7881082ab 0x9b4648814302aa 0x147426c850d01f2))) (q (q (w 0x1dc02a84ff006e 0x1dc317805a80ef 0x16e02a850d0666 0x38c169803d0145) (w 0x18bc138860d085e 0x13dc27f850d0a12 0x1de02d8055006e 0xdc28e846f01a1)) (q (w 0x156286805b00aa 0xdc02c805b0085 0x143402d856909fe 0xf457285688087) (w 0x16c27f84d90a1a 0x213461487f480b3 0x1dc02a804300b2 0xf042b44037806e)))))) (q (q (q (q (q (w 0x327a021c03d0a1a 0x28c18380fb10da 0x1cac39a831d031a 0xf428680430e6e) (w 0xb4466388548087 0x9640c687b901f6 0x1d5420f85fd154a 0x337a02ac03d0fc2)) (q (w 0x1ba45c68059863a 0x184402a803d1b3e 0x14342b480430cfa 0x16434e405b806e) (w 0x3ec0888cc70ea6 0x14342b4803d079a 0x14a41ca814080b3 0x3d40b684010ba6))) (q (q (w 0xac431c82ab00b2 0xf402d8aa10c6a 0x10c33e861100aa 0x15601b850d0ad2) (w 0x645f781c90745 0x1ee411b82d30fba 0xd0c1d280930e26 0x88c4cb89c7068a)) (q (w 0xf43f0841f09ae 0x96402c833880b7 0xc5c021805b060e 0xf4286856900aa) (w 0x16e169857e80b3 0xce415685f312cd 0x135c5e289490cee 0x1c540f585290f76)))) (q (q (q (w 0x265c50f816d124e 0x1fd420f80f50802 0x15418b80590fa2 0xf42868569006e) (w 0x281419c40558086 0x12343e64059882e 0xb343e1877112e6 0x3ec088810f0216)) (q (w 0x1de232846b087a 0x134c03b83e10445 0x18bc1538cf109ae 0x14342b480371542) (w 0x10c02c8339007a 0x24c0d5404380aa 0x2f142b9405980f2 0x19f431781c08147))) (q (q (w 0x15401b850d0086 0x15620885728087 0x63408889970e21 0x3e629785f881a3) (w 0x13d4220843d0ca6 0x1a0c34686d90dc2 0x135c4d083a1074e 0x1d1c0a9841f141e)) (q (w 0x40c085872d0e72 0x1444331885f021e 0x14342b4804302ca 0x143405781c082ab) (w 0x2be01b804302aa 0xdc57a88d711bd 0x13920aac0af0086 0x5545f887e302c6))))) (q (q (q (q (w 0x2bc2b480370fa2 0x3402b40af8a1a 0x28a0aac63b01e6 0xdc0c38c0b00e6) (w 0x55e02180af032e 0xdc33e81c102a9 0x10c05781970a1a 0x297c43787da82ab)) (q (w 0x2c0c391415d8106 0x280c37b416d8fbe 0x1a4c46b8b8502a6 0x15a405b804302aa) (w 0x37421941558a1a 0x62e079813908b2 0x55a0d5c76f0031 0xcdc078867d0c72))) (q (q (w 0x55e02180af006e 0x7fe1e786930b8d 0x27e40078b9902b9 0x1a4c29d8855000e) (w 0x14a40ff86790c36 0xdc0ab8155097e 0x15a402180af032e 0x1040c541ff8a1a)) (q (w 0x104420580070c66 0x14a428681ff12ae 0xdc0ab8155097e 0xca402180af032e) (w 0xc3a021c15702aa 0x2acc3d38a7f11ae 0xdc35480af85f6 0x90400e41558086)))) (q (q (q (w 0x1fcc3c7882d1006 0x10c01b80ae82af 0xb2c2578dce8317 0x7fe6a781bd1862) (w 0x204c49d80a30e89 0x165c00c897f03fe 0xaac31c81eb0406 0xccc2e0867d061e)) (q (w 0xdc0c589251542 0x28e28681550086 0x107c1b3807709ad 0x2044420883515ca) (w 0x16140a18a1900ea 0x2a841ab81eb1922 0x16942e382ab132a 0x14ec33f867d0f5a))) (q (q (w 0x62e19980ae80ef 0x28c286804300ee 0x2ba03bc03702aa 0x271c0a740a38556) (w 0x28c1ec8039029f 0x10c18888bb0286 0x1e9c28680370cfa 0x265405740a3806e)) (q (w 0x7fe01b867d0086 0x21045768c630e85 0x7fa156c8431022 0xab433f85a5010a) (w 0x14340aa80a3006e 0x21601b80430316 0x28e2de83871ad1 0x1de01b8077010a)))))))) (q (q (q (q (q (q (w 0x13c2042c58f06e9 0x24c01c8b6b0222 0x2bcc4f1875282ab 0x10c01b818a83ff) (w 0xe944fa84d68317 0x351c3e342ad8126 0xc9603a8720861f 0x62c33e862f015d)) (q (w 0xde021803700ee 0x107c5728b1f0bf9 0x20fc0fb88128087 0x1de24c823f108e) (w 0x216a057c2f119b5 0x32543fb418b8556 0x1f8c0a287f7063a 0x13840b943398ed2))) (q (q (w 0x271c2b4850d104a 0x1e5c40383390f9a 0x1da43f181451062 0xce61be86ca82e7) (w 0xca21cac5f114a1 0xca668788b7054e 0xe6613e80d91159 0xe763ee852d0fb5)) (q (w 0x16221d1c0fb0b5d 0x14621e5c5bd164a 0xec0b743d987e6 0x24ac2d3883c82df) (w 0x20400e44018b22 0x10e640287250103 0x1d0a040c23d0101 0x203224cc8110782)))) (q (q (q (w 0x150c29e882f189e 0xad41e08744895f 0x13d60028bf689e3 0x13de3a585bf0781) (w 0x16ba27dc2ed1b8d 0x25ac5a980e101ba 0x36346c2450984f6 0x19bc5a1856e8ab7)) (q (w 0x15fe0ce83428adf 0x13d22c4c1d11861 0x139c365458f8232 0x21546288b5c8b2f) (w 0x1b8430c80f88b8b 0xe9c1d2868d12e6 0x173e1388b5281f3 0x17d22e9c3eb1211))) (q (q (w 0x264c3c5461980f2 0x207a30dc1a3034e 0x8dc02c461f97c2 0x2f82311c93d176a) (w 0x1b843648a2509c6 0x1e4c1b483670376 0x2822317c82f100a 0x1d3c1f484190842)) (q (w 0x188c1f783f50c5e 0xe9403a8dbd03d6 0x20143c9850d102a 0x213c42385a7105e) (w 0x138c20c8a8287df 0x10865228cec87eb 0x9fa317c1031149 0x854220838307da))))) (q (q (q (q (w 0x193c328851b0536 0x1e4c1a18ca3068e 0x1fd41748511100a 0x1d213fc747093a) (w 0xcbc14782bd043e 0x29e41a182390476 0x19fc2d285bd1082 0x20bc3c982fb066a)) (q (w 0x213c270876709b2 0xb6443c884709be 0x1f8210fc7f50f66 0x2c3210fc21f06e6) (w 0x1b2c41c8691038e 0x8dc11c823b1306 0x125424d83eb07da 0x146453c8343109a))) (q (q (w 0x20143c9827f0a2e 0xb6443c8847105e 0x87c3fa87470f66 0x1bcc16341c78e8e) (w 0x41418d82110fc2 0x2dc416982e1077e 0x20143c9823f10f2 0x12543fa87b3105e)) (q (w 0x2e12082c49d0936 0x24a4197421f85de 0x2f7428b884109c2 0x11bc31a85bb08fe) (w 0x1e4c18b8b850516 0x173413f884d105e 0x213c0e387cb0846 0x1fd43d9823b0472)))) (q (q (q (w 0x146c26d86f8858f 0x295c34883db0a2e 0x8ec163834305c2 0x20bc40287930472) (w 0x1fd43a387b30846 0x1f843798224858f 0x1fd43d9831b0422 0x136c1f986ca8423)) (q (w 0x108c1ed85170a36 0x8e41088344844b 0xb1a108c7f50f66 0xb841a383431572) (w 0x20bc11287930d22 0x213410f8211100a 0x71c3e585cd04fe 0x36a108c7f50e8e))) (q (q (w 0x301c08240db8476 0x36c1088847167a 0x14443d981c70f96 0x10e2082c7f50e8e) (w 0x1c9411e882f0f26 0x24ec28a41c78fea 0x1ecc3a381051046 0x63c0878a24820b)) (q (w 0x143440a809316d6 0xdc427832714ae 0x20143c983470686 0x8463fa87b3105e) (w 0x87e25f8a511359 0x2dac00e8d5d031d 0x1e4c28688150126 0x1fd43d9882f100a)))))) (q (q (q (w 0x1fd442682e30473 0x154423427f8422 0x2dc426c872506b6 0xa4c50b80810c7a) (w 0x8e4678884f0516 0x844169827f006e 0x1ecc41788050f26 0x135a02ac1050fea)) (q (w 0x3260a6818d0192 0x65401d84fb1709 0x65409a4211820a 0x3ac10886da826b) (w 0x10d41ae4211820a 0x4dc52b803f0d92 0xc5c1a182d305c6 0x4d403882110306))) (q (q (w 0x12e440a884d0532 0x2dac07d850110ce 0x1e4c402801d046e 0x24c0c78143105e) (w 0xfac08281950f66 0x136428d83f307da 0x1fd402a88230a2e 0x4ec5808182826b)) (w 0x26f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1474695),(5,1474699),(6,1474707),(7,12080775184),(9,2028458857761755621914343507148810),(12,1425454),(14,30225580753343826241011726),(16,96768768417927),(17,16309264599),(18,1990871),(19,68727597441077),(22,581901642305997168734142685359),(27,2072801),(28,14362787926),(30,12483526683),(33,6936818008624502374487),(42,133056007880818),(43,66497856892333821558685842),(44,11812552719),(45,824191721117523994),(46,6899875013319594303622),(47,96768768655499),(48,129207784038539),(49,8966171565502290649262),(50,1080966727188471920),(52,15033811097),(58,7248633898),(59,623994928667409458959724453935),(64,3689646088054599073809),(66,8966081500107618345143),(67,1121529913046384852),(69,851283145722814621),(70,1080963975791575094),(72,15906201707),(77,1053942375611023402),(81,139104396075228),(85,14026924169),(87,1121523313090437255),(90,138550948364302),(91,16309297332),(92,121510397894811),(97,563016481593196636),(100,606227),(102,64986515114354248252702858),(103,102816619511958),(104,100065222516762),(105,8929043870378138992692),(109,35737282355225),(111,1094498968627798197),(113,116010826260627),(114,1085497818096500936),(118,1067481766761513002),(122,1089999758523105306),(124,170160293181962032263434393246388942159878),(130,133052585148530),(137,118477903405421912725274630),(144,1116994974383554617),(145,129207784521908),(147,117659959230615),(148,8523413676186657964167),(154,73148018757325711572090968),(155,4462664951263164533409928814166081),(164,824254950485975175),(165,14351864159359312551942),(167,1089999764898635802),(170,117659959263279),(171,1080943082922696718),(174,1035930176460611601),(175,138550948364335),(176,98410317701146),(177,9150422813657874776121),(182,131953878761584),(183,65288156192370657376477319),(184,534852967607865303783185719431),(185,136351925371000),(186,8486047271590289784896),(187,842269349062525062),(188,8929052891873461289014),(191,15053052125886106181698),(197,139102986379445),(206,1135009371148263485),(212,91819019944070),(213,1053968771004612688),(214,98416089710726),(215,124804368777350),(219,8375646064413279936594),(220,99515601338502),(221,194621209362531),(223,74962367014719950362878150),(224,16309207220),(225,2028458864109022075338154135601158),(226,2332724718724998253256490438705158),(227,133050571571247),(228,824258249356419210),(229,563016481593196641),(234,8523413684433464967302),(235,1094503917570834570),(236,109413756493959),(237,126456052375686),(239,1139540460647653546),(240,1094498968627798102),(242,1135040157474242653),(246,7181443101),(247,101717107744832),(248,1035927976699158551),(249,8966176092743229816966),(250,9298212957725321977899),(251,68727195131991),(252,481918149437112331),(253,10994520702001000833034),(254,63225945612343),(255,100066027823118),(260,102266259726474),(261,128654538793098),(262,128655344099466),(263,2150183024130998385228195511517224),(269,2271877479334687806636249575604240),(271,5111783787408689496964476267896985),(272,100059316666416),(273,12483526670),(274,1837523630058651673),(275,102816619479190),(288,131951059410991),(289,1089933786013425689),(290,8855279414832968810608),(291,133603280773274),(295,12281446447),(301,132505983983792),(303,1121513967376064598),(305,102816686727334),(307,11289668611578937106450),(308,282280554095039643588122443794),(309,8486322025807343648902),(313,846779546430816403),(316,1080993114930593931),(320,2515308499047396165929477815418908),(321,2434136767347830231678982132613144),(322,1121523865665241272),(323,1089973376486105234),(324,94012271190042),(326,282270278373169389826809610246),(330,11476492386),(331,102816619511835),(332,1089971173032910862),(342,58829710942234),(346,131953878499355),(349,73449143452635238231269527),(354,517946396431958042),(363,30225580753349874091950114),(366,544992183451983894),(379,8892389117548709028049),(382,15704358979),(384,100609676402705),(385,1099011914909532372),(390,1121530462734844065),(391,70728875607292471864205362),(400,68727060889677),(401,133599051866141),(402,1053921484889997328),(404,1139547611231650008),(412,123314123350373469155549250),(414,9298001285247925452954),(416,1135009371148230714),(426,136905506963637),(434,6241755206),(438,1089956879381520411),(441,3959873561),(451,1139543212648267957),(452,102816619372691),(453,65289410557456870878118033),(455,7416487435122425118868),(456,136903225057464),(458,9298280541962477576307),(459,8597191663976556691608),(460,8966158051953823932563),(462,8634112156672665083962),(465,1094477526070411287),(468,94012204007450),(469,15772057738),(470,34760307077106081101725702),(472,128104312660038),(474,1035927981665935530),(475,76473487305652255388516522),(476,824242854582894678),(477,65288783350142316842197135),(479,62128917159984),(480,5838684185),(482,129206643695786),(483,1053968771003842574),(484,129207784546474),(485,1139543212648317149),(486,12483526678),(490,8670987631525918793884),(491,8302025743848803926161),(492,6510313545),(503,9298249016215933436011),(506,68726658097237),(510,1035927975759634514),(511,15905677354),(512,76170812655971631136063530),(513,1135039063265132753),(516,8634112177563386011744),(519,1040432681273663534),(521,1040432126820360252),(525,6510272537),(526,1121515066753458342),(528,16616688747295327807977961454347427846),(529,794701),(531,1121529912375042229),(541,1135043455740936289),(547,4612194984014522097711),(548,1121529362283692178),(550,63228831522838),(552,9187564043223428407462),(553,963833548081987606),(554,1089988763473936406),(559,53332488675354),(560,112434676557185976996888658),(566,1035876298645831702),(567,1139547609419407541),(568,117657945956491),(571,117270416639048001968898082),(572,1103450635766685788),(576,134702725243034),(579,3959808022),(580,1121530462734835865),(581,1134990677303287855),(588,1053959970750283802),(592,483375),(593,9187564043226314358984),(594,1094477526070403222),(595,131956428898385),(596,1139534415615697111),(599,16242098277),(600,1058448721131798574),(603,9298240006267967332491),(604,136903761952921),(608,1121523314298642585),(609,1139543212648243404),(610,6752183933048570896398),(611,1062978719843836079),(626,9335043359741414219832),(629,562985691508981786),(630,134156727894237),(631,1094475326912929942),(632,1080966175351767127),(633,76171182126781460782907439),(634,8929061901823173116039),(635,1135009370880311383),(642,1089972826931404914),(643,8302025739450220544153),(644,1094498968627798199),(645,76473560948476523544633392),(663,194620672491619),(664,194621209395299),(665,1090000867430719627),(667,15705358563),(668,16242229475),(669,16242262243),(682,1121528813870317752),(683,9187568547375025635376),(684,62127104729102),(685,1135039057962139695),(686,9187573055923462529205),(691,262473513392659557448776220682),(692,14362820694),(693,98414076256343),(694,1121523865665069209),(695,1393961290849851747155748174344687723263459362),(696,15089733922307694616582),(697,8302025739450220486801),(698,7969808679346279465096),(703,1135009371148263480),(708,9150666051479267565703),(711,8929061901823173140615),(714,1171478),(715,123315045737121698873409602),(717,129758144512209),(718,544992735355404313),(720,136905574211810),(724,153825742750172195952898288657786420150278),(725,544999334170198057),(727,1094477526070411414),(731,14942254549158483615750),(732,8966153550553824026798),(735,138550948364315),(738,136905372786868),(740,9298276038364058402992),(743,8966135550998654394514),(745,132498466873425),(746,136349106503695),(755,1237006),(756,75264561580639609889235120),(761,100617461899411),(762,1058448728581857422),(763,517972784442589210),(768,123160135016604),(770,9335174029561080242357),(771,1116995524341481624),(780,1058448728581857295),(781,1916963),(782,96218407903247),(783,1053965464550211610),(784,297140974714950986839901093940),(785,765680663713898576),(786,1010196553185014907750503055410),(790,7932924193449842917440),(791,56630755123225),(801,1121528813870252141),(804,571964872399149121081144975408),(809,63228831531095),(816,12080775183),(818,1094478076094898330),(821,123616834470152191827386402),(826,797233348828725264),(832,117660026568856),(833,14351864145614343323654),(834,563016481592983602),(835,14499438098204019736582),(836,14647012050793696149510),(837,14315123789751604543522),(838,14942159955973048975366),(839,15089733908562725388294),(840,15089887040847405711394),(841,1925300),(843,2269453),(844,10220333918252827754502),(847,68723839295538),(848,14794739135668052885538),(849,1022435325195247754),(850,3187043),(851,846779546028261515),(853,1094477526137757862),(854,73450582433781526690152601),(858,1040455772025577647),(862,1094503917570973871),(863,1089950282312065105),(864,2028448957264014187361744988487686),(865,3187015),(866,20771621605574722358532351492748804162),(867,1121529912375025817),(869,15052993570294320398402),(870,3285347),(871,1094504467595583690),(873,8966176069101917806726),(874,1040455771018903687),(875,1237051),(877,1089951383434608754),(878,3285353),(879,1080944184179867760),(883,1044959372725772352),(885,16644472952),(886,74959156763271187390677019),(888,1121529913046376658),(890,1139543212648169648),(891,15704948842),(893,5838954551),(894,109962371137673),(897,8523350641186648252554),(898,122408203798455938494070850),(902,1044962122311057582),(903,9298244509318174605513),(919,12080840728),(935,47834259341382),(936,14757656497436332810258),(950,1058470170803527819),(951,1053968771003842607),(953,12215287862),(957,80273610948672),(959,14362771542),(961,1008886590141939808),(964,58830785011792),(966,63227757674522),(968,65288746582760457151651976),(970,126455515504777),(972,1474739),(974,16912908412),(976,1085496716571312273),(979,16980345011),(981,9335169527061703000269),(983,63227824889878),(984,63227824889926),(986,8929061901822569136274),(987,8965964399368870273158),(991,1139543212648317108),(1002,9150548933144977547322),(1065,62128917135430),(1066,1474727),(1068,56631426211878),(1070,1103514962096447634),(1071,483350),(1073,1139547609688113333),(1074,1094503917638443206),(1075,119311441690777),(1076,544999334170386520),(1077,2028448957264014187371642338213922),(1079,483342),(1080,1058448728514674830),(1081,963874236656754774),(1082,828762948495417479),(1083,1094478076094898346),(1084,62126769504303),(1085,1080949679992873053),(1086,544971292731039759),(1087,1040432681274704047),(1089,4464621021529241034800),(1090,1139547609419415733),(1093,623996742166720263963106812087),(1094,6899883972134162595865),(1095,3691192334),(1096,12081029262),(1097,68723839295544),(1098,1121529911972421813),(1099,68308736531263476317208622),(1100,1121523864993988761),(1101,1135035761441079388),(1102,136901614198937),(1103,1080963972637327414),(1104,1139513522008596634),(1105,138550948364305),(1106,56630755123222),(1108,1040432131049119914),(1110,1040432131183337622),(1111,1121530462063755417),(1112,1117015865104793657),(1113,1121496924475826326),(1114,14315123807345938333762),(1115,1139547611231617208),(1116,12483428416),(1118,824241204979908742),(1119,1058448728581857446),(1120,1062978718233223343),(1121,534850550051387489403358281862),(1123,9150404801458388541468),(1125,9866182799),(1126,1044962120432017583),(1127,1040432130981970062),(1129,68723839205405),(1130,8929061886975671803965),(1132,9298240005718076555306),(1133,9187451394952519974969),(1134,544997684231585830),(1135,1139547609687883957),(1137,123155772080155),(1138,842269899086766219),(1139,544755278406032920444407013520),(1140,842274297670213779),(1141,132505715417264),(1142,5838954521),(1143,222108463186019),(1144,138553498763357),(1145,138554573168849),(1147,8929287095548503801968),(1148,102816753819802),(1149,2312358120432929795938135138451462),(1150,102258608308246),(1152,1053908840372183095),(1153,12684107832),(1154,136349642858551),(1155,9150639005139001606187),(1157,562985691509088281),(1158,563016481593065532),(1159,1035930174715650106),(1160,463924642386993199),(1161,129207784136843),(1162,66524816007216),(1163,544997684231733304),(1165,134702456807590),(1166,139102985822269),(1167,76472675203006613091188761),(1168,517967838720778295),(1169,1121523862846480534),(1170,139104060407989),(1175,1116971876116463632),(1178,1080959577744744497),(1180,136351656902713),(1181,5838856217),(1183,702630265642000443),(1185,9150670557827942711496),(1186,136904298930380),(1187,6752183927553227538483),(1189,9298280542513307254996),(1191,1035945567408619534),(1192,9187577558973267247304),(1193,8486326530506415587462),(1194,1135043461982617789),(1195,132506252378321),(1196,8597223194669492920498),(1197,1094477526070509718),(1198,1094477526070542490),(1199,103916131229846),(1200,1103484725190959131),(1206,247606446115881703097323814922),(1207,563016481593032760),(1209,30226244881179669325561862),(1210,309521583517061521460642988061),(1211,127007620407462),(1212,1099011915513651410),(1214,63227757641750),(1217,1121528813870252208),(1219,247614305056154502556540813318),(1220,12415672368),(1221,123709622419609),(1223,7181402141),(1224,1022419930287661190),(1225,7181451306),(1226,134702725243050),(1227,213009),(1228,62871522110311706454532236),(1229,68725986902042),(1230,1044962122311319761),(1231,385050),(1232,6174687291),(1233,131953073455146),(1234,63227757641747),(1235,544997684231815238),(1237,6973711533054597242934),(1239,62129655578721),(1241,1269782),(1243,68725987016733),(1245,53331280142350),(1248,180241),(1249,6510280733),(1250,48384350666807),(1251,5838921754),(1252,8389402712),(1254,9187577559523492823249),(1255,8120967241),(1256,127008761258150),(1257,73450139590326567721721994),(1259,1116992773347090489),(1260,14831853656),(1261,11207565354),(1263,136903762043084),(1264,1058448728716075162),(1265,5838921742),(1266,14564335713),(1267,2028448957264014187361744988528646),(1268,12027736550504988753992),(1270,1094503917571096746),(1271,68723839295536),(1272,47832514355250),(1273,8966176093294126874824),(1276,16107602032),(1278,623996742129952878801927929912),(1279,130299712045153),(1283,3154329622),(1285,9187573055923462873301),(1286,56630755123282),(1288,391858252591349782),(1289,963882484068057287),(1290,134698563895393),(1291,68725651284021),(1293,116004383023126),(1294,9150666051479267770566),(1295,4027015210),(1296,1121530463808970968),(1297,117269494144196338226946082),(1298,1823994135250690054),(1299,62870636662092568835793031),(1300,8389402704),(1301,1121530462129889328),(1302,14832836705),(1303,9298276039463033012434),(1304,37388756585692602962602792232005255304),(1305,7584096348),(1307,11476099122),(1308,828762948562706567),(1309,123709890822301),(1311,1121529911972389045),(1316,14563549281),(1317,66524816048153),(1319,9298280542513307295960),(1323,122105197422654854925770786),(1324,102816485294234),(1325,129758144512204),(1327,508963388580306958),(1328,108807788399861599707005000),(1329,1425434),(1331,1116992773347090480),(1333,1121528814205984976),(1335,6174687261),(1336,119302850658359),(1337,14361845782),(1338,1139540462862295197),(1340,35737819283481),(1341,101167352135815),(1342,8929066404873044705419),(1343,1474731),(1344,1040428282691068039),(1345,7181402194),(1346,9298240006267967332527),(1347,252231818991026191),(1348,66524815949849),(1349,8633918497494601515146),(1350,5838708761),(1351,1058449279075868826),(1352,119311374639250),(1353,563013182588420181),(1354,76171477315286115515269330),(1357,1040455773099294854),(1358,563016481593114706),(1360,139102986346675),(1362,5838921757),(1364,133605831123122),(1366,1053945679448522926),(1368,8633913992245169733770),(1370,66497229585940075653529739),(1371,15089828501748159987722),(1372,123617277192009961460531234),(1374,8389484573),(1375,960679253106959632739512737826),(1376,2028456387322249135360833805762570),(1377,129207784259722),(1378,117659959230478),(1379,8117409665079062012051),(1380,32040297801453765893636102),(1381,123616539322239865447612450),(1382,11878801464),(1384,8965919329282165276698),(1385,1085494518957662409),(1386,3689745179342975287318),(1387,1058448728513847352),(1388,76171292834334579537576138),(1390,8389279773),(1392,15503900852),(1394,63228093325338),(1395,66526292623385),(1397,563012083009781840),(1399,842273747645841542),(1401,237582),(1404,1237018),(1405,1139544860908806301),(1406,1135039063265132748),(1407,67707852753721205614714937),(1409,483345),(1410,623997044361407791259610415304),(1411,247614305093043486554576797702),(1412,30226355602178159979806738),(1416,101167352135706),(1417,563013732679901244),(1418,757657087291571744494617780242),(1419,2535581007851665260734022372622370),(1420,30226355602178159979806743),(1422,9298217461878128607386),(1424,14462706768234112671750),(1425,15089733908562725429258),(1427,110016824881923523581935690),(1428,270248416523952154),(1430,517967839056322615),(1431,48384350699527),(1432,8966135548799832473746),(1435,563012080190840849),(1436,139103053611165),(1438,7584096344),(1440,842273747780214938),(1442,1040432681274695830),(1443,788210208669253766),(1445,8670987639222433071242),(1449,1094498968627724434),(1450,1139543212715114672),(1452,127008760782983),(1455,66524816048183),(1456,594245071879327059109264850984),(1458,1425430),(1459,56630687957006),(1461,385046),(1462,3691372569),(1466,48384350765111),(1468,5838921775),(1469,1237039),(1471,56630687907854),(1472,1135039063265132714),(1473,163425616307353245215308726278),(1474,16241819762),(1476,12081037487),(1477,968376736571383955),(1478,1474624),(1479,842272098110234688),(1480,824256600088977543),(1481,9298276039463032791218),(1482,1135039612953886896),(1483,6510313489),(1484,1040455773099180166),(1485,1094503917571063974),(1486,126458199072832),(1487,1094503917638443174),(1489,9298276039463032750258),(1494,1085495068646342832),(1495,1008908581582118970),(1496,6936818041062511763590),(1497,7181303878),(1498,7181303822),(1499,13355270158),(1500,968374537145409671),(1503,123709286932626),(1504,1058470169796796554),(1505,1040455770549117063),(1506,123709286916241),(1507,96768768532615),(1510,96768768688143),(1512,9187559539076259971256),(1516,124807254859933),(1518,1139544862318485692),(1519,1139547610493452469),(1520,7181402138),(1523,1121515618388508818),(1525,963886882651439303),(1526,8892398125847945208020),(1527,1058442681200550027),(1529,9150548930945954291766),(1530,136355549880529),(1533,9298240006262598221958),(1534,1135035756072149085),(1535,131955691233424),(1537,138554169589835),(1540,8929061902373466046630),(1543,8965964399369407144070),(1544,1103511113872875695),(1546,109961297395849),(1548,1139545409590984885),(1549,1008925627905581208),(1550,128106460790951),(1551,65288783368158364753363089),(1553,1053944579198673062),(1554,57181517570086),(1555,96768767614991),(1557,1135033558256771143),(1558,63229100089386),(1559,133602945163328),(1560,1117024664487215270),(1561,1040432130981437511),(1562,9298276032309361516649),(1563,1062978719843827886),(1566,55616380669045303061651592),(1567,9150639029324163661929),(1569,9298122849998177460310),(1570,9298249001915302977622),(1571,1058449279075877039),(1573,968375087236792473),(1574,76171477315281164759933111),(1575,63779392733271),(1576,1859764),(1577,12550856883),(1578,7584096285),(1582,9150404784419448447030),(1583,9150675031733708955702),(1585,63227824889881),(1586,544999334170386488),(1587,123615100178949695544115210),(1588,1085463728873414798),(1589,102816619511962),(1590,8670811983992216232071),(1593,128108541304966),(1594,544998782669103126),(1596,101167351849095),(1597,56825306493165181198278796),(1602,1040432681274720431),(1603,977364692157743238),(1604,517946396499173398),(1605,9187564043225575653527),(1606,124807120625834),(1607,136904432885943),(1610,824194469963718682),(1611,102266795638811),(1612,103916131229862),(1614,8486322025807343607942),(1615,117659959230487),(1617,8929233021562958790748),(1618,15033860192),(1619,66498447197151379519078544),(1621,963872585039691799),(1623,1053942373731975182),(1626,102816619372694),(1627,4966629423),(1628,56630687907887),(1629,47832514355238),(1630,136123914136696357036982884273683326713862),(1632,35738154885145),(1633,968367938397724810),(1634,134702725259445),(1635,824258249557745814),(1636,5111721881337825933207185560600721),(1637,118210050842777),(1641,1099011913835569335),(1645,1040432681274515591),(1646,6863017558368784269427),(1648,7896048723000072126550),(1650,851283146125320246),(1652,1040455773099180175),(1653,824255500577259655),(1655,1121530463808970936),(1656,1121530462734844057),(1657,72846451650961772264423600),(1661,14351864157160289263626),(1665,4612194984015327404061),(1667,842273747042017419),(1668,4381530368342877992108297727049862),(1672,6510215197),(1673,96768768655382),(1677,9187564043226314383574),(1679,1269807),(1683,63779392643122),(1684,6752183906659150979086),(1687,3288653839),(1688,282270278373146871828672757766),(1690,119311374639259),(1693,136905506840755),(1695,1269911),(1698,68727194968093),(1703,3154460710),(1704,1139547609419391129),(1707,1116992773616238712),(1709,9335119933581074186256),(1712,8301872591221211742263),(1714,53332220239894),(1715,837769592087986190),(1717,9150404794861318774800),(1718,828762946549137542),(1723,5369282607),(1725,1134986277444886544),(1726,385053),(1727,131951865233455),(1728,3959660558),(1738,68723839295535),(1740,8121000024),(1747,6510190618),(1749,9187573055923462799541),(1755,20771215915288153484462613428554760226),(1758,68727060914274),(1759,2007219),(1762,534850550051387489403224064134),(1764,5838684179),(1768,1085463728604979342),(1769,1085494517279613073),(1770,1085497266058682513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc108c0f11709 0x208c28b84d9026a 0x63c0a18b6b01f6 0x1fd402a87b30126) (w 0x1b2a09ac105032a 0xfb455c8cc9086a 0x14641ec884f062e 0xb4c26c8b390686)) (q (w 0x8441c5813b026e 0x4140ca813508fe 0x8ec5b580fb1046 0x20bc3c98805003a) (w 0x1ecc049818f0286 0x1d9a02ac7f500aa 0x63c02a8105828e 0x1ecc0e387b30126))) (q (q (w 0x4d61a287f480ab 0x4de017802910e1 0x15447289c10e49 0x1b841b181ba838f) (w 0x1fc341868d116a 0x2ecc392843500f6 0xfac2088957176a 0x1ee41788050f26)) (q (w 0x63a03fc2370269 0x4d61a282370c32 0x1c92108c4eb0fe9 0x8e602a8251132e) (w 0x96407d82b702f1 0xffc420417985a6 0xc5c11c8b550b7a 0x8e6108884f0612)))) (q (q (q (w 0x208a11dc38513fd 0x5e4183427f9466 0x1f840a2818d0686 0x21020bcc16511aa) (w 0xcb46818147026a 0x208c01b884f03ca 0x5e40b2805518aa 0x331c18f8160826b)) (q (w 0x213c65a8b850fc2 0xa620b0c7f5006e 0x29fc3928b410106 0x16b403d85eb04a2) (w 0xfbc03a89930b4a 0x1540f582031082 0xdc2868815109e 0x51c3b3814d0286))) (q (q (w 0x2e1203dc1530fc2 0x1f8403d83130662 0x50c0a381530ece 0x1d1c0b087ca80f7) (w 0x6341e089c701f6 0x1ee286881500f6 0x1a3c33f823b0d95 0x10f400b808909b2)) (q (w 0xc5c6d3886f0a32 0xc241fb8b3d018e 0x213c423818d0616 0x1e4c3f082110472) (w 0x1ec411882f100a 0x169453a884e82c3 0x1d43b384d909be 0x80c42081ed17c2))))) (q (q (q (q (w 0x208c02a81eb02c2 0x2bec427416180f6 0x265451484d90ece 0x2e141fb8a33026a) (w 0x1c9463487f5108e 0x1540c7899700f2 0x4d60b0807b1046 0x5e626c87a70599)) (q (w 0x28cc42782d30f96 0x211c4f7834705ae 0x1c9463482370fea 0x21bc4cb807900b2) (w 0x20143c9818d01f6 0x1ec4118055105e 0x4d609a87e102c2 0x29423f89d90301))) (q (q (w 0x50c07d8c3d0776 0x65403d8823026a 0x25c04a86db01d6 0x8c403c819100aa) (w 0x54c3f040a580aa 0xc420c0c13502c3 0xb0c12c81810116 0x15411981bd0286)) (q (w 0x5820c0c1350b2a 0x6043e58b851682 0x23da0c0c1350286 0xfac1fb81e58b4a) (w 0x80c4208bb500ea 0x6040c4886f0fc2 0x4d402a80a503d6 0x582052c07b1046)))) (q (q (q (w 0x2945c2814311f2 0x4d40828725026a 0x8cc0de88fa814b 0x64403c804900fa) (w 0x2e5a03ec055100a 0x1f40c489bb099a 0x1f603d8823026a 0x28e46b680fb038d)) (q (w 0x1f2c28288e9196a 0x29402a82fb00fa 0x1fd203ec13502c2 0x158c2ab884d1106) (w 0x146c23f82370bba 0x282052c07b1046 0x3c40c2806b0106 0xc5c0b38b850ece))) (q (q (w 0x211c128807f0e4a 0x15428c84d9014a 0x1f411b81350286 0x208a035c07b1046) (w 0x211a03fc07b0d7e 0x15403f825107ee 0x1ac03d882300fa 0x29ec643865c80d7)) (q (w 0x3bc15182b1059a 0xba43e58183109a 0xd1c53c819f05a6 0x1fc28c407d8e8e) (w 0x2e1203fc07b1046 0x13640b3876700fa 0x1fd41a2831700fe 0x1ec09a8143013a)))))) (q (q (q (q (q (w 0x1d9a03ec23700d6 0x27bc19687e11682 0x9fc26c88de80ff 0x1f2c426807f109e) (w 0x211c5c2831705d2 0x9441a2834714f2 0x8dc03e87250fea 0x1ec09a814300aa)) (q (w 0x181203ec06b0e8e 0x21fc23788df04b6 0xb4c17487cb109a 0x15602a834714f2) (w 0x328c23f846f1099 0x213203fc8230a2e 0x34a050c8df123e 0xcfc05084d900fe))) (q (q (w 0x1f4035874700aa 0x1ec41183170516 0x137c41140558fea 0x79436240a180f6) (w 0xfac1c083ed1466 0x28428c85171946 0x20bc4028055109e 0x1f4035807b1046)) (q (w 0x12541de862080ab 0x328c33886730702 0x1d1c40285190a2e 0x1ec41184df1046) (w 0x154145806b109e 0xcdc1b687e080fb 0x292c3fa40a18666 0x1f2a052c8df109a)))) (q (q (q (w 0x29426c807f0486 0x4d402a807d0142 0x156035874700f6 0x2e12035c4d909c9) (w 0xa7c456405580aa 0x23c064868e80f7 0xce41d28bb50112 0xe14141407d9766)) (q (w 0x2862bb8b9480ff 0xe04249829b10d5 0xd0c328864d042a 0x34e0e88c6c814b) (w 0x3be16d8a871229 0xd0a082c5e10769 0x323464241358c8a 0x59e4e0871482c3))) (q (q (w 0x3640a489130ef5 0x314c45689e102c2 0x165446740d98406 0x11520c0c8ad01f6) (w 0x25e43f487370922 0x29fc17782ab0fee 0x3343bd80dd022a 0x3ec0e78181040a)) (q (w 0x1fda06ecc85115a 0x1fa42b18c8f0b3a 0x2ee42af85610e6e 0xb4c06e80310232) (w 0x3760e788ad190a 0x94438a80830bcd 0xc1410c868a8303 0x1fcc185814b0bb2))))) (q (q (q (q (w 0x158c32882eb0302 0x52411b855f03d6 0xa2c0088bc70062 0x1de414387b50ef6) (w 0x1f440e787ed0fce 0x61606c80dd04b2 0x73c13782f91811 0x67e09680dd01b2)) (q (w 0x67c3da84710309 0x190409680d9039e 0x3741378b8c830b 0xc1433385fa833f) (w 0xc2c2b886250bb2 0x15840f585630a56 0x4401881490abe 0x1fcc13c82370ef6))) (q (q (w 0xa2c177845110fe 0x1fdc0cf82870f6a 0x15143f38779030a 0x9643e88587039e) (w 0x52606c805501ba 0x12443fb841d1719 0x1fa40e7814908fe 0x6160cf87a28293)) (q (w 0x1fe429586130bf5 0x11445ee8b990fee 0xa1c0d682a104f2 0x9640e7818510ba) (w 0x1cdc2c7805501ba 0x5263d180d90292 0x1ed20c2cc2f01b9 0x73c3cc826f0bce)))) (q (q (q (w 0x1e406c818501ba 0x18b43da419f919e 0x67c1028a7f04de 0x61406e80d9039e) (w 0x3663d181850292 0x3643f883a507d1 0x1e43d186b506be 0x59a06ec0d90a76)) (q (w 0x1b5c3da414984a2 0x1f4406e8ab10012 0x314c3d180d9039e 0x6e464c8bb081bb) (w 0x17a0b3c201171e 0x3ec618820d0292 0x374456803102ce 0x73c06c853b0d6a))) (q (q (w 0xbbc53f40318f46 0xc43d180dd190a 0x14ec0c08c308063 0x73c018822f01b2) (w 0x47c5cc40dd8f46 0x156438a411f839e 0x225c08f877b012a 0x151415980dd0c82)) (q (w 0x14ec09486b506be 0xc4467807901b2 0xa7c5c640318f46 0x1e8c0188b45115a) (w 0x37661984688063 0x2c176802508e1 0x22b208fc0290132 0x1e8c018811f185e))))))) (q (q (q (q (q (q (w 0x32141388798823f 0xc43d1811f0253 0x47c12b8232823f 0x146a0a4c7a3039e) (w 0x4920b3c3f9093a 0x240b387eb0a1a 0x15743fb87150006 0x22b409482ed0e6e)) (q (w 0xc40a48b8d04e2 0x105c57341678f46 0x2ac40668cd30fd2 0xbb43fb873702ce) (w 0x2e34138855d0556 0x47c46781490252 0xc406c87a3039e 0x25414a88ce823f))) (q (q (w 0x22b406c87f10d46 0xbbc0e78c310a56 0x2e340188271190a 0x4a608f87a304a2) (w 0x1fa424880dd0ca1 0xbbc39b87f70252 0x321407d82d303de 0x1e8c5c68271115a)) (q (w 0x181c10640dd8062 0x3641cc887f191e 0x3345cc88ad022a 0x17c018877b04fa) (w 0x37454081cf045e 0x2c4a06cc7a3023e 0x8c02a40dd8c26 0xc5c19f850a8047)))) (q (q (q (w 0xc7c46d8892823f 0x5262968dbc8253 0x59e0c680170759 0x2e6c02a418195e6) (w 0x136c26e88b4830b 0x71e0418710833f 0x22120f2c60f00a9 0x20c52f41ef93be)) (q (w 0x8665da88428423 0x171211cc02500a9 0x11e4276423b9b56 0x188c1f5852909b2) (w 0x36f403a852b03d6 0x281c00c42438b4e 0x1eec252873684b7 0x1f4407d81110206))) (q (q (w 0x943f48323031a 0x9be01b87f9028e 0x1d5c270814708bd 0x9bc3f580250fd2) (w 0x1a5c037426f8eae 0x85c023809f01ce 0x5a43398a170832 0x13a456e834502d6)) (q (w 0x42c5468af3065a 0x702023c147031a 0x1f3c3a5806f89de 0x2a340c680fb008e) (w 0xdc0128147154a 0x16c2bf409f8766 0x1cac65a819d0eaa 0x271c1e080fb0ea6))))) (q (q (q (q (w 0xe8c0ff405b831a 0xe0436540e78322 0x2b54347807d80fa 0x5440738189011e) (w 0x32402d8143007a 0x1dac3b183a507ea 0x27c3a687590ebe 0x27e01b83b304de)) (q (w 0x1d6c4088abd1031 0x27e01b8025013e 0x51c02383a109a9 0x2044422804789d2) (w 0xfac2b941698ec6 0x118c3a587291766 0x6341e0899709b2 0x51c4c7881909ae))) (q (q (w 0xdc0128abd074a 0x1f603e8ad482d7 0x11dc03a832b03f5 0x1ac403e84e70b5a) (w 0x23c512868f0d06 0x54407381890126 0x50c0a9803d029a 0x1d6c3b5805b07ea)) (q (w 0x5ac3a687590ebe 0x94137809f02d2 0x9ec568405b806e 0x13a402385690072) (w 0x1f61968025028e 0x16e204fc27b1621 0x9ec101833d11f2 0x1f4137416992ba)))) (q (q (q (w 0x24c46384b080fb 0x50c01e80e702d2 0x1d6c01b805b04de 0x1bc39540e7804a) (w 0x271c1e080fb0ea6 0x1f43ad80e7031a 0x36fc459406f804a 0x3ec081872b0912)) (q (w 0x15a203ec75b031a 0xcb40238ad104f6 0x9403e802509d2 0x9ba037c06f04de) (w 0x1f60128039008e 0x50c01e8b1d0031 0x1d4c088818d16d6 0xe402d803700fa))) (q (q (w 0x2a943e7407d804a 0xe401b807d0ed6 0x5a401e407d804a 0x1f402d80370286) (w 0x16c1018c8c81cf 0x298c012807d0a12 0x27e03e80e7013e 0x27c0ce8c950fc9)) (q (w 0x1f401b826f00de 0x9c436a406f81ce 0x640e781f30382 0x94284803d133e) (w 0x1f602d806f0a6a 0x16241ad85e114b5 0x2cc45cf8d3b085e 0x145e181d116a6)))))) (q (q (q (q (q (w 0x8c204fc535004a 0x18450e8a5b0bc2 0x6e41ac835b040a 0x1a4c15282770606) (w 0x940f98c1d0a6a 0x1846df85a080c3 0xa9434940e78a6a 0x39c4f983590606)) (q (w 0x2bf2073c0250a6a 0x944f98bad06ae 0x2bf20b4c535006e 0x33ca0b5c535037e) (w 0x5a460e816b05ee 0x240eb822d010e 0x7cc0738aa916a6 0xf44cf8019013e))) (q (q (w 0x27e29a8037004a 0x14d401280df0381 0x64012815481cf 0x1bc03e809f0d7a) (w 0x1504336406f80b6 0x940e0407d8a86 0x1dba012c4bf0d8e 0x35fc2798563133a)) (q (w 0x14ec01b83eb0a1a 0xbcc31b8cf0813f 0x2b4448825482d3 0xf1a056c1690822) (w 0x6261f5850d0cc2 0x50401482f10255 0x2ae46580ab0272 0x622095cb890355)))) (q (q (q (w 0xd64286853b0946 0x4aa0d5cbff02d2 0xfac28681ab1416 0x5a43498bff02d2) (w 0x14e42cd876e8257 0x94a0d5c3eb0a1a 0x196422b80ab1122 0x5a45ff812b0bca)) (q (w 0x2ae29185270a1a 0x702095ccbb038d 0x255c12b41bf8d8e 0x180c4ac41d78156) (w 0x183c164856083e7 0x230c08a8bbf03e6 0x148c2868cdb06ea 0x18f42c083930a4e))) (q (q (w 0xbc424480ab006e 0x37120f9c56d0726 0x7ee15282b114f6 0xe4c0fd895703e5) (w 0x149c2b6848905e2 0x2d920f9c0ab0a46 0x2320fdc0fb178e 0x8400c809313c6)) (q (w 0x149c0eb81fb027e 0x148c32f89570ac6 0x2ac28681f30072 0x840208d088043) (w 0x14340f9852700de 0x502010c5230722 0x18f4158813b182a 0xdc67883910042))))) (q (q (q (q (w 0x8605585270a46 0x7ee01082f3000d 0x2360de8cbb0119 0x7fe286803900be) (w 0x7fc04c808d0465 0x55a046c50d0072 0x6404982410bba 0x158c4ab81fb011a)) (q (w 0x148c1f580371296 0xb4c0f981d70156 0xbcc28681c10042 0x5bc0ed40218042) (w 0x8cc03c83c6811b 0x166a04cc50d0d26 0x104420380370b96 0x2b404c80188157))) (q (q (w 0x23405583c70126 0x5a429c852707d6 0x1034582895108ae 0xdc01084110a46) (w 0x148c5e882f10a1a 0x236010840d0822 0x26742958c4f00a9 0xe404686110caa)) (q (w 0x10ca04cc50d05e2 0x147c04c8459001a 0x26628682f30a46 0x2b404f8b890031) (w 0xbcc1ae809901e6 0x8420684070822 0x2a6a04cc2f30d26 0x50401d86930a76)))) (q (q (q (w 0xdc286863d08ae 0x33c404680210a4e 0x2f12046c5230132 0x264678808d0c6e) (w 0x148c28681bf0042 0x23040f589a28043 0x1434570408d8b3e 0x143434082f48133)) (q (w 0x1e740fb86f6813f 0x27a056c0370d26 0x13cc278409f8042 0x50601b8019155a) (w 0x55e41f81f71095 0x1f3c0b4c1f70f8d 0x2f0c5cc81bd0582 0x5040ab85dd046e))) (q (q (w 0x327c01c80550a76 0x6ba0a0c0370a1a 0x29c05880e1006a 0x60c2a9855100e2) (w 0x1bc305860d030e 0xf3201ac5270a3e 0x10cc07081830622 0x254401a8bc508b2)) (q (w 0xa7c293851f0822 0x327c09382a70552 0xe4c010850d05de 0x148c04f82ab0cb2) (w 0x642a98d12806b 0x1bc0a0855b0806 0x10544a883d1030e 0x147c1f5803704ae)))))))) (q (q (q (q (q (q (q (w 0xaa414f82d30a4e 0x14341778c9f054e 0x19641c985630042 0xd4291809f0556) (w 0x141358018814f 0x116403784330356 0x27344ab85e5194e 0xd405384051442)) (q (w 0xaa415382ef0cb2 0x147c286809f0556 0x62201ac5270a46 0x255c31b86290bd2) (w 0x177c2aa84110cba 0xd4291865f0bca 0x1dc4ca8122813f 0xf9411481eb073e))) (q (q (w 0x24c01b850d0456 0x13cc2d2859a80ef 0x6403b87f30bae 0x6f42c081cf0aa6) (w 0x19741f5803704c6 0xd432f85630722 0x100a03bc09f0a46 0x7dc2fc87f10a56)) (q (w 0x184401b87f9083e 0x27c29180350cba 0x143403b803900aa 0xc440a1814e814f) (w 0xe45c48dbf055e 0x642cd82370a1a 0x17742eb823f0b4a 0x197c2b1865d07d6)))) (q (q (q (w 0x29c03b8523006a 0x29c2018156814f 0xe402a809f006e 0x313a053c50d00ee) (w 0x1dc01c80a70a56 0xd432e86110a1a 0x121a03bc0550a46 0x8fc39b87d10206)) (q (w 0x158c00c84f10bba 0x107c508878c814f 0x1cdc3e8810302a6 0x10843ee412780aa) (w 0x8cc2a9859b0f16 0x160403c808f15d6 0xf04539819109ee 0x15a41c880210206))) (q (q (w 0x85c2d282370a1a 0x27c2ee82490bae 0x148c01a865f0ac6 0x159a0a0c03707d6) (w 0xc1c3c6805304ba 0xc7c57581530612 0x1540a087350e96 0x85c25780a7043a)) (q (w 0x177409382490bae 0x148c01a865f0ac6 0x15a401b84f107d6 0x8404f850d00ee) (w 0x197431580b68043 0x860108523006a 0xc0a01ac8930e25 0x143401b863f18a2))))) (q (q (q (q (w 0x217c38940538042 0x9c416680fb1382 0xd66b5803480ef 0xd40418b371acd) (w 0xd62b480d10b7e 0xa9c0c383d1194d 0x1dc01a409f8552 0x5b445c80370a1a)) (q (w 0x147c0298957013e 0xd603780210a4e 0x2b9412e84e30add 0x184c18f81530bfa) (w 0x1c2c39487130e2e 0x107c39387150e46 0xd1c32487e280a7 0xfac125815d10de))) (q (q (w 0x20c28685690042 0x14342b4805302da 0x15445c80370042 0x32ba01ac03512ae) (w 0x239a029c111038e 0xabc22c843301c2 0x1de1ad80f7194e 0x27e29a82f713e5)) (q (w 0xb42053c8a30e51 0xcea05bc1390dfa 0x45402b80410f22 0x147c07980b70232) (w 0x9641ac85270a46 0xf04383831f060e 0x2c0c2b4871502a6 0x143401b8035014e)))) (q (q (q (w 0x3dc023870881ef 0x29c2b48b030e2a 0x642023c0370a1a 0x20c1f383e51632) (w 0x11c3ec87750e26 0x10d4286856907d6 0x278c64b4035806a 0x15a4041804781a2)) (q (w 0x1c4207bc0350a1a 0xd407b87130df6 0x4aa01ac50d0ad2 0x143401c82db10fa) (w 0x90c02a40f78e22 0x149c29181f7024f 0x1c52095c50d0072 0x3de010872701ee))) (q (q (w 0x5344b9848308cd 0xd841b484cf0283 0x3dc1f383e50326 0x1c74010872707d6) (w 0xe438881110e16 0x2c1c1f240f78a1a 0x1f0c4ab843507ce 0x42c088810f0ee2)) (q (w 0x32c0c9414f87d6 0x15462f89730bfa 0x261c4ab809f086a 0x1dc43e187cf0f8a) (w 0x53c20583eb16ce 0xe9c01c836906c2 0x684161409f8742 0x10d44ab40cb834a)))))) (q (q (q (q (q (w 0x25cc03e883282bb 0x64c0a684cd02ba 0x27c065836906c2 0xfac01c83e5029e) (w 0x64c1f284cf08d6 0x8407b8083029e 0xdc1f5850d0072 0xdc479808c80fb)) (q (w 0x120c4b9408d806a 0x1f41cf808c813f 0xfac07b808307ca 0x20ac4c3814080fb) (w 0xda41d383a10326 0x14c5da861b06c2 0x1f410c83e707ca 0x84286803907d6))) (q (q (w 0x2232029c0f70106 0x31d403ec05504f6 0x62046c10305d2 0x265c0a18b1d0102) (w 0x1d8c3a6875f0eb2 0x107c01a8add0e12 0x32e01b805503ee 0x147c28680770159)) (q (w 0x1de02a85270a46 0x32d2065c0cb12ae 0x20c0c880f781f6 0x50602980350e42) (w 0x14cc18a82c912ed 0x6bc10383c5082a 0x14e41c48cb50232 0x32c47981410806)))) (q (q (q (w 0x14c01a803703ee 0x19241a340cb80aa 0xdc52f824b107a 0x51c03b876a8283) (w 0x5044258957132e 0x32c42887290106 0x841f5803700aa 0x264455a895c80ef)) (q (w 0x2dc08c8115035e 0x147c205895701e6 0x9ec03785270a46 0x14c28680350a12) (w 0x25545df8cd2816f 0xdc2d78665022a 0x274c5df888a8197 0x2ffc065815902b6))) (q (q (w 0x143401b806f016e 0x2de02980350042 0x80c14b407780ee 0x20440408019132e) (w 0x1df438c8083176a 0xfac03b880d0ff6 0x1de2868053006a 0xf3c1c985df0829)) (q (w 0x14ac1f3859b0dce 0x1fa420f83eb0bf2 0x843fb86130a1a 0x7dc3f880370ff2) (w 0x1fa438a87f90106 0x143405b805500ee 0x2dac06c4077806e 0x1cdc0418103129e))))) (q (q (q (q (w 0xd2040c7e90e2a 0x179c02981cf044e 0x2d9c3a040b78106 0xfac05b81910206) (w 0xf1a065c08300ee 0x1cec17480b715ae 0xc0400c80cb102e 0x14c04080350106)) (q (w 0x1dc28683eb0042 0x1c9c0468706816f 0xd405b850d0e32 0xfac01080530102) (w 0x1a3201ac0770a1a 0x1d429886e10b6e 0x224047805903d6 0xf1a03bc34f034e))) (q (q (w 0xfac01b850d0806 0x20fa040c0350822 0x176c20188370f12 0x2041f58077046e) (w 0x1de01b80350822 0x1e2441e8243106d 0x149c29183eb006e 0x20fa046c0350822)) (q (w 0x169403b40b7987e 0x23405b80778b36 0x842868563133a 0x32e2f880350822) (w 0x153203bc5f100ed 0x20d42ee83671a5e 0x23403b83c7107e 0xd420883eb0a1a)))) (q (q (q (w 0x16144ce40778196 0x8428680770197 0x1de01a8411081a 0xd20a0c1e10ad1) (w 0x309441a40ab8156 0xe94200414f816e 0x53c69785dc82bb 0xfac040815d016e)) (q (w 0x15405581570042 0x2de01b80350822 0x8428681eb0196 0x53e01a840d0822) (w 0x1034010850d0195 0x30fa065c0350822 0x8dc2ed85dd0b16 0x32c04080b700b2))) (q (q (w 0x1540558157029e 0x841f5803700ee 0x164203bc0350822 0x111c2d3808912da) (w 0x20441d28bb501ba 0x1fa401385ab0156 0x50417d8055188a 0x15a440c88171026)) (q (w 0xdc286853d00ee 0xd4208802107d6 0x36f4055881080ef 0xdc28688191026) (w 0x20603b80350822 0xc3a05bc41f1539 0x1fc434f87dd0a12 0x2dc02a8aa904b2))))))) (q (q (q (q (q (q (w 0x14344218845178a 0x20403b80350042 0x2dc02a40cb806e 0x2674046883b107a) (w 0xfac286878917ea 0x1dc01a84110042 0x2ac06580370102 0x139c2d8866c80ef)) (q (w 0x5441d384d68103 0x2ae0a68dc8811b 0x176c0a3821500d9 0x16c426a86730786) (w 0x1a24365869509ce 0x25cc1f280890d1e 0x20dc3c388290156 0x14ac05b80550a6a))) (q (q (w 0xda41b083670692 0x1a3c2cb84d080db 0x107c055808d12e6 0x1e5c41d853500aa) (w 0xd841b4806d1062 0x1fda036c34906ce 0x1f8c0a98309063e 0x5d43f940cb8042)) (q (w 0x1f7c4d387da829f 0x104418f814e82af 0x287c03b852b006a 0x2dc02a853502ae) (w 0x7ac460852b0196 0x35dc00c88f30b3e 0x10d403683e3073e 0x2742088077178a)))) (q (q (q (w 0xdc1f58021006a 0x45413c8bfa80db 0x10440db858f039e 0x14d402a8037006a) (w 0x2c246bb40cb80ee 0x1e343e780cb0032 0x14ac3f285bf165a 0xfac01a8bc5086a)) (q (w 0x107c01b879b1066 0x32e03b853500aa 0x24c6bb8b0907c9 0x2dd432382c0829f) (w 0x157c3e781bd0222 0xb41018bf502c2 0x17fc3a582590196 0x15420f85f915ce))) (q (q (w 0x64428852b0a6a 0x1b4419879b029e 0x10d428680210156 0xd42088077178a) (w 0x1522016c03707d6 0xb461a883d1856 0x1dc295806d1096 0xdc01080350822)) (q (w 0xd8c0ee8b16805b 0x269c2a585dd0bae 0x10943a8406d8aca 0x16ac2fc85fb0d42) (w 0x104c02a8c450656 0x9c036880f0a6a 0x204c17d82b30fd2 0x20343fd877d102e))))) (q (q (q (q (w 0xb42b480391032 0x1dc5e284350a56 0xfac01080350822 0x2042016c0370a1a) (w 0x104429588131b7a 0x1dc016850d006a 0x74c5ec8c0e80db 0x2140378bf50abe)) (q (w 0x103420880210a1a 0x1dc29b853b006a 0x442468972810b 0xd7c1ba83e3138a) (w 0x32c2c2855e8197 0x2ac4808cbb037a 0x1f1c421878b1056 0x2f1421a840d0256))) (q (q (w 0xfac01080350822 0x1dc01685370a1a 0x2e441ba40cb80da 0x53c2c28019119a) (w 0xc1c12c84990156 0x1fc43ee831f02a6 0x90c21a878b1056 0x149c29180cb010a)) (q (w 0xd42088bc5081a 0x14ec28683eb0042 0x1b403b802d0a6e 0x2ac2d689e68043) (w 0xd841b4858d07ca 0x20b441f8bb3074a 0x1b401088030f1e 0x1dc5e284350a56)))) (q (q (q (w 0xb41f580350822 0x163404485a88043 0xd841b48bb50156 0x212c4228c031766) (w 0x2064419879b1012 0x10d4295802d0042 0xd42088077178a 0x8601b850d07d6)) (q (w 0xb654a863112f1 0x78c13082d5041d 0x1b629a8354806b 0x15203bc27100a9) (w 0x9dc02a408584ea 0x4ae31580548197 0x1520a7c60900a9 0x14d402a41578c1a))) (q (q (w 0x5862f8853a82bb 0x1520b6c5f10861 0x10a402a416f8c4e 0x60e216805482eb) (w 0x1520c3c27b00a9 0x17c429c418984fa 0x6ae51780548327 0x1520d7c95b00a9)) (q (w 0x2a5402a41bf947e 0x76e432805483af 0x1520f0caa900a9 0xc0c02a41e38d9e) (w 0x7ee213805483e7 0x1ed20ffc5f10f55 0x2b6402a42078be2 0x85e2f88a7c841f)))))) (q (q (q (q (q (w 0x15210cc5f1149d 0x313402a42419726 0x92e5d180548487 0x152129c9f300a9) (w 0x1aac02a425590ee 0x976669805484af 0x152135c89500a9 0x22dc02a426f9662)) (q (w 0x9d65a9805484e3 0x15213bc9ed00a9 0x17c44fe42798d5a 0x9f63db805484f7) (w 0x15213fcc0f00a9 0x34ec02a4247848e 0xa4e4ae8054850f 0x1520e0c1c100a9))) (q (q (w 0x21c02a42978da6 0x37e06f8054810f 0x15214cc6bd00a9 0x17c41db429b8576) (w 0xaa63328054854f 0x1122155c4ed00a9 0x16bc02a42af8be2 0xaee3788054856f)) (q (w 0x15207ac5f101e9 0x18c02a42c786aa 0xb262e7805480c7 0x13d216ac5f1095d) (w 0x17c410f42eb8be2 0xbd61948054843f 0x15217bc5f110b9 0x17c401843018a12)))) (q (q (q (w 0x8ee11d80548063 0x152181c6c700a9 0x16c02a430589de 0x186030805480b7) (w 0x1520b5c16b00a9 0x1bc02a40e781ce 0x96012805480df 0x1520a0c14100a9)) (q (w 0x1b402a402d805a 0x14e029852880ab 0x1b61068aa10621 0x19fc33e85c31831) (w 0xc5649c896e861f 0x136425585170f81 0x28b43e0432388fe 0xcb43dd43278952))) (q (q (w 0x1f3419387cf121a 0xc8e3a984d90646 0x26dc4eb84ad0f81 0x1f343a9847f12de) (w 0x1f0452487c8864f 0xc8c43384ad03fe 0xca63dd83270f9e 0x1f3c19489d709c9)) (q (w 0x11fc3e687bb064e 0x11fc4e143238646 0x1d4c25587c1064f 0xc9e19387528653) (w 0x2292191c3290645 0x1f02194c7c5193e 0x327a197c327006e 0x11fc3d74339897e))))) (q (q (q (q (w 0x1f0219dc3230072 0x1f3c3a9847f136e 0xc8c197833b0672 0x1f2420285ee8647) (w 0x19bc11b85d10b4a 0x1eec2b1832d11a6 0xc543e6432d9316 0x11fc19787cf0646)) (q (w 0x192c19387c1065a 0x1f3c19187cd18ba 0xc5623f8753065e 0x1a0c0a581f90a5d) (w 0x16cc530414b8d4a 0x19bc0a586e50d16 0xcac06e414b863e 0x1b74350852f14c2))) (q (q (w 0x52c13386b90d9a 0xdfc34285f90a8e 0x1ef43b887c308c6 0xb8c309864b03d2) (w 0x42c087847f12de 0x52e3d8803881bb 0x1eec0a580dd0f5d 0x24e423f84ad0072)) (q (w 0x37623f864112de 0x12fc01c8c9f0f5d 0x11fc06e87cd0956 0x37401b87ce81bb) (w 0x52e169896e81bb 0x5440c7804d0f19 0x145c1bd819f0d06 0x1ebc085810f0a36)))) (q (q (q (w 0x1f0c01c804d8f62 0x1f0423f87bd0ee2 0x7fc44f41e981ba 0xc6c565834683f3) (w 0x185c09a86450d96 0x5ec1eb41358c2a 0x2c428340f381e6 0xfe01f8a3b00e6)) (q (w 0x1cc4c580f30271 0x3ce12c81568163 0x4a09cc417029d 0xf040a887bb1272) (w 0x1f0c09681030922 0x4e3e687bd0ee2 0x8dc3dc8a2704f9 0xd0c1a38893062e))) (q (q (w 0xec04b8a30829f 0x6643b98ce504fa 0x2ca413441578042 0x27bc18f869f02a6) (w 0x53c17381570f72 0x1f3401087c3004e 0x1f3c00987330156 0x6642868039006e)) (q (w 0x295c00e40138f76 0x43c34687bb004e 0x24c4cf8b6b02a2 0x1f0c05580130f3e) (w 0x1f3c01c87bd0ee2 0x4e28687cd006e 0x4c32c812b0ee5 0x21bc13e87b8829f))))))))) (q (q (q (q (q (q (q (q (w 0x2fc03c809702fa 0x28ec0a7839b017a 0x25e01081990a52 0x1eec3b9812b1455) (w 0x25e0098097046e 0x1542958dbd0f8d 0x9443b980870f92 0x1cc45287c51332)) (q (w 0x12ec4a284b5193e 0x66404b847f097e 0x1f3c28680390042 0x327a043c013006e) (w 0x4c2868191004a 0x4e043879f0126 0xe542bd819315f9 0xc5c02140878432))) (q (q (w 0x21c3e68c5d121a 0x28ec27e89a10f72 0x107c29487c709b2 0xe400980dd03ee) (w 0xdc010850d0f9e 0x143456240138332 0x4c021c7110106 0x8442868038810f)) (q (w 0x1f143e480130e22 0x4c0cb8042812f 0x1f3404f84d08087 0x2ac20f8653021e) (w 0xde42868039072a 0x136427f8a3b0322 0x4c0218053038e 0x1dc43e187c5012e)))) (q (q (q (w 0x14bc05b409781ba 0x65c10f86e30f9a 0xe464f81f7156e 0xdc010850d0f9e) (w 0x25c2a287bd0ee2 0x1c444cb81511382 0x27e00981c70026 0x17e42ff82910001)) (q (w 0x133c51286e10a5e 0xf940628151003e 0x265c2ac886f176a 0x1dc438881c71382) (w 0x4c38883fb0f7a 0x25c2a2809f0f92 0x4c0e38046803f 0x21bc00981c6808f))) (q (q (w 0x339412340978f72 0x3440a1801f012e 0x4c02984ad0072 0x14dc20b81aa80a7) (w 0x27e3e3870f1506 0x1a3c0e184830d95 0xfc4062810f02a2 0x2d9c1b3819101a2)) (q (w 0xa640ae870c817f 0x27c05f87c50af2 0x1ef43b887c30f9a 0x255c1bc84d90e22) (w 0x27e2868039038e 0x4c04f83030ee5 0x13e427f801f012e 0x25e0298a3b097a))))) (q (q (q (q (w 0x32bc1f2839f041d 0xfec01c8b670f8a 0x25c3e481c70046 0x1c4402984ff09fa) (w 0x10c043801f0026 0x7e30880f28027 0x8e06e89e50f81 0x10e23f83290071)) (q (w 0x33bc11b82d30441 0xd7422780431306 0x1f2425c89df0046 0x1f0423f851b07ee) (w 0x36c6db404381ba 0x8dc3cf87bb068a 0x1dc43e189831ba6 0x1c4402183290f7a))) (q (q (w 0xfdc1fc83f30f92 0x11fc28d85170046 0x277c01c80dd0f82 0x1f12011c4b90e66) (w 0x130c0b08d1b0ca6 0x1f0423f83f70f92 0x1f3c4ef803901ba 0x3743e0851b0046)) (q (w 0x4d4140402388fe 0x193c0f382150706 0x24e45338a4b0ca2 0x13401c88670e66) (w 0x272426e87cd0f76 0x11fc28b851b0046 0x5943de87710f86 0x8e06e87c1062a)))) (q (q (q (w 0x16942e081eb0135 0x140c19a867f054e 0xc5423f89c90f9e 0x10e01180dd0f82) (w 0x892026c08910dd 0x3fc07e804d0d1e 0x1ef43b887c310be 0x10c3dc80dd0f82)) (q (w 0x10e0f484b30e66 0x13644e481f90f9d 0x1f0423f80430a2e 0x6a2011c02301ba) (w 0x374451380bb00e2 0x8140b0404384a2 0x362026cb471732 0x5846744053849e))) (q (q (w 0x1c611782330406 0x1fe43ab84e91219 0x128c68d8394810f 0x67449f87f8812f) (w 0xf4269409f8682 0x27c47e40bf91e2 0x34615c8346813f 0x36e3fd811114e5)) (q (w 0x164c0f58bcd07d1 0x3761a7834b0692 0x169448a8a6b100d 0xd241f182fd07d6) (w 0x8dc3f385870696 0xd2465b40dd81ba 0x4d600c80f38696 0xbfc4f840dd81ba)))))) (q (q (q (q (q (w 0x53e16c8cc10782 0x16f433f84d909a1 0x266a0abc34d0696 0x55c404834b02a6) (w 0x1c5a0abc0dd1002 0x2a3c1288143132e 0x20040ab87d3188e 0xcc4349415781ba)) (q (w 0x5ec0fe87d282f7 0x374400850f0472 0x3763fe8157062e 0x3743ac84e114dd) (w 0x1e9206ec7fd069a 0xd2c1a480dd196e 0x14343a787fa81bb 0xd2c1a480dd02af))) (q (q (w 0xd44f740dd869a 0x248201ac31f1126 0x36a0bdc34d069e 0x6760bd817d8472) (w 0x17b411b83470fcd 0x1f4c10184c7020a 0x5f40c982b3033a 0x178c1da419d81ba)) (q (w 0x5ec3e98203098e 0x3740be81930566 0x24443d2417b833a 0x1ffc1a7834902f6) (w 0x2264539417b81ba 0x153c2a482b90ac6 0xb6c16c88070e72 0x3743ff834f0692)))) (q (q (q (w 0x309c1f4417d85a6 0xd3c1a583490a9e 0x5ec0be87e6833b 0xf8c2e9858c82f7) (w 0xd3c1a583490a92 0x5ec40080dd0ffe 0xd2c1a4874e81bb 0x143406d417b869a)) (q (w 0xd2c1a488530ffa 0x1fea06dc0dd1006 0x323412140dd82f6 0x37611c80dc82f7) (w 0x17fa0bec3171495 0x37606e834d069e 0x67404182510e2d 0x200a0cec7ff0322))) (q (q (w 0xd2c1a4819d10a6 0x251c06e419d8ffa 0xd3c1a4819d01f6 0x4d43ff80db0f7a) (w 0xd1c30e819081bb 0x200c6e88716826b 0xfa442983f900f2 0x1ff41a5834907c6)) (q (w 0x1e9406d87bd039e 0x55a06dc0dd01e6 0x36c1a6834b0692 0xebc0738b4a81b7) (w 0x9d46df81f306b6 0x6140e8815d0472 0x9d206ec003000a 0xa1c03040f39b7e))))) (q (q (q (q (w 0x1860ae826f04ea 0x1540f08cf302d5 0x2b0c349822d0196 0xdc14c80610012) (w 0x5740ea82390042 0x15606e818503b6 0x2d2c5618599186d 0x2152030c2390602)) (q (w 0x8e403080090592 0x61402a81cf02ba 0x7cc00480f280ab 0x9dc1ae836f075e) (w 0x18602a815d0792 0x1840f082870575 0x5d450940cb82ba 0xd6402a83c904ee))) (q (q (w 0xdd206ec15d00c2 0xd6402a80070472 0x32c06e802d00c2 0x14340e0402d806e) (w 0x6e2030c15d058e 0x2fac12583710306 0xd5c03081d70e06 0xdc02a815d14b6)) (q (w 0x19e01681e300ce 0x574033835b14b5 0x39c1198b4a80cf 0xc5ac80330bc2) (w 0x15411c837504a6 0xdc1ad820f06b2 0x57401680670b32 0x75c11c8bea8067)))) (q (q (q (w 0xcc01b805500c2 0xc04004820880c3 0x8b46df870d04ea 0xdbc1078bad03e6) (w 0x5741ab89d1071a 0x19c2cc803700aa 0xb60308033005a 0xce0448151031d)) (q (w 0x15606d80fd18cd 0x6340c8814d1645 0x1cdc112803300aa 0x36c3f587790fda) (w 0x19e52c889080c3 0xcc413940cb80f2 0x39e5ec824681bb 0x22f2079c2390a1d))) (q (q (w 0x56c0ac814315f2 0x55e12a8331000e 0x19a0acc0650fbd 0x217c3eb40678406) (w 0x124146415b8a2e 0x271c4f182c31976 0xb3c64f415d81b6 0x1f0c00e416b81f6)) (q (w 0x24c11481a101a2 0x1e620bac0db16d6 0xc44189817701ba 0x60e1e5838682ef) (w 0x135c02483650d81 0x120c4b983e909a2 0x61606d841f091a 0x6840d388590f0d))))))) (q (q (q (q (q (q (w 0x9fc19881c0833b 0x354400741a98472 0x15dc5ef85c48357 0x7ac02c8d808387) (w 0x5141a28309046e 0x33ec0cf4145863a 0x145c1f981c78066 0x85a0eac0db0a36)) (q (w 0x2eca0ebcbc11226 0x36c289819f06fa 0xfcc21b88b483b7 0xdc0fb883c83c3) (w 0x78e41a880f0a1e 0xcd418980910cfd 0x24626c84df107a 0x24c00c8a7f0195))) (q (q (w 0x1a1c1f98b2083d3 0x64408683e507d2 0x29d441e41f381b6 0x266c3b084d90b4a) (w 0xe940f68be100ea 0xb143ed81d7106a 0x1fa0fcc1930f8a 0xefc4418a7909b6)) (q (w 0xfdc59e8a330bba 0x31a411b88370fde 0x6403c882900b2 0x36c041871f0126) (w 0x14640f084d080ff 0x20d41d280910a2e 0x1d84341842303ae 0x54c0a3814d0fb6)))) (q (q (q (w 0x1fc0f581f90286 0x23c287801908b6 0x20a43c380930112 0x36c28881930f8a) (w 0x2460c187be80ff 0x1f6c5618261146d 0x1a412881d717de 0x223c5cb87410e3e)) (q (w 0x137c03f85110f8a 0x1fe0c98091107a 0x134421e84e71169 0xd841b4868301f2) (w 0x7c4055808d08d6 0x1434407841f07fa 0x20a43c3807f103a 0x36c0c98091107a))) (q (q (w 0x3e606d8ac080ff 0x11fc3a081970a51 0x3e423584650206 0x1e1c26c84e309ce) (w 0x1d8404680ab1052 0x2d041d5418395ba 0x50c3ed839f0eda 0x60c57289a109a2)) (q (w 0x203c20f8add0ec2 0x24441e80210a1a 0x19a03fc07f0326 0x278c4e380790286) (w 0x85c52c83aa8307 0x19410180d3048a 0xfe01f80b080cb 0x139c29480f914e1))))) (q (q (q (q (w 0x27e2058c4d909c6 0xad40c640d381ba 0x7c61d28b2683c3 0x25d20e3c0db038d) (w 0x36c38241f981b6 0x7fe06d868c83fb 0x22d2104c0db0d1d 0x36c365420f81b6)) (q (w 0x86606d86828423 0x289210fc0db0d0d 0x36c5c1422181b6 0x91606d8cbc845f) (w 0x34c2123c0db19f5 0x36c00e424b81b6 0x94e06d82d6803b 0x5fa133c0db0505))) (q (q (w 0x36c112417f81b6 0x9a606d8420844b 0x292000c0db0001 0x36c0cf40a581b6) (w 0x55e0ab829281b7 0x7e327801f057d 0x37a0cfcce10ad1 0x21cc2b440df8472)) (q (w 0x8e611c827884df 0x8ba139c1d3040d 0xe944c9858d0426 0xbbc0718a908427) (w 0x18a117c1fb037e 0x3ec09a40639206 0x61c3fc81cf115a 0xb4c3fc80630a6e)))) (q (q (q (w 0xaa2031c7e50486 0x1fe41a183171a3e 0x5ea121c7e505a6 0x1f9412180190406) (w 0x1bc079406380c6 0x353a0bdc79d0662 0x34fc154424383d6 0x276c0d7427582f6)) (q (w 0x5ec12a81eb04ea 0x26cc149417b8032 0x61c16680fb0536 0xbbc3ce417b82f6) (w 0x18e17d817b00c6 0x1f3c04ec09d014e 0x956031815e82f7 0x1d2c2d181c914fd))) (q (q (w 0x30ac2a483c10a56 0x14341d785631032 0x9445f787a10bda 0x1ca420882550032) (w 0x18c159817b0b7e 0x30ac40c417b907a 0x6f42b1854d0a1a 0x10441288c230bda)) (q (w 0x20f4031809d0e52 0x57c00c409d82f6 0xab2031c063013a 0x2763e887f102a6) (w 0xb44103829f0381 0x14015802918f2 0x8dc675402b8a1a 0x21e41a3815f8032)))))) (q (q (q (q (q (w 0x9562b484f102f7 0x245a13ac2ed000d 0x1fbc39b87f70922 0xb4c13a84f102f6) (w 0x5ee015850d0ad2 0x8dc49a819b0179 0x6f43ca80930452 0x21d408c8019059e)) (q (w 0x1a7c3a540bd8042 0x2f412a816311da 0xdc015850d0ad2 0x2f60bd8a7b04b2) (w 0x7ac07d823504b5 0x54c0de830b059e 0x1fbc3f987f711ba 0x96405e8b9d0fa2))) (q (q (w 0xac286817b14f6 0x9cc07d8486817b 0x1f4406c809d005a 0x2f42868569000a) (w 0x1a7c0fa801882c7 0xb412c8ab10616 0x14001827305a2 0xdc0a981d30056)) (q (w 0xc7c144823482f7 0x464503874b0032 0xdc1e0817b01f6 0x74c015850d0ad2) (w 0x5ee0b180bd02a6 0x2ac429580b70059 0x7d628685691862 0x6411f80930039)))) (q (q (q (w 0x1f943ef87e303ea 0xc0bd87d90eea 0x2f40e9802b006e 0x27bc05340bd82c6) (w 0x8cc6e882371172 0xdc2508019039a 0x1a2a05ec0bd0056 0xd141a3832b05ce)) (q (w 0x288c0af4163804e 0x9c019821902c6 0x1f443f180ab0022 0x2f43ec87750fca) (w 0xac2868569006e 0x1bc0cb813e817b 0xb3c43a82f70f2a 0x122408c84bf14f6))) (q (q (w 0x2f400282f1015e 0x8f46ca871282bf 0x7d66ca84f682f7 0xdc0fa893b0e69) (w 0x64286856902be 0xb4403b889083eb 0xac0fa81cd05d6 0xa8c02b809e8057)) (q (w 0x10741868a7b0a3a 0x1464c891b05de 0x8dc00380bd006e 0x7d401780fb178e) (w 0x23b439b40058056 0x15a40af80050fa2 0xb454540058a1a 0x139c2684007830e))))) (q (q (q (q (w 0x1214583802b81f2 0x1c20f845308d6 0x40c503814302a2 0x1de400280110006) (w 0x1fa4055821d0fda 0x36401b87f90a1a 0x6bc309856a800f 0x2bc08c87f705a2)) (q (w 0x1fe43f480070e6e 0x74c002850d006e 0x1e5c0fb8ac8800f 0x184c055808d0bfe) (w 0x32d2017c41f1a4e 0x17fa04fc0050232 0x1aec29785f9162a 0x1cb410481ff0dc6))) (q (q (w 0x24ec0fb80ab011a 0x44159808d883e 0x122c2a2800505f6 0xd0a04fc037013e) (w 0x86469482d3157e 0x3ec0628151059e 0x20340498b6b133e 0x4404f88190efa)) (q (w 0x1c0e9850d006e 0x4dc0b085608023 0x26240e98b4503b2 0x4400c8071046e) (w 0x1c0e980050a1a 0x1c5668bc68023 0x74c12b82d3035e 0x55c1058011000a)))) (q (q (q (w 0xc008806f005a 0x6f41214007800a 0x140d7806f02ae 0x89c002401196f6) (w 0x2b0c0f589db16f6 0x1c00881930006 0x1c10580ce800f 0x2dec10e80050006)) (q (w 0xb4469f83108007 0x7344488c531932 0x1c0148226800f 0xc00c81cd000a) (w 0x1f6c655844c8007 0x162b484f71126 0x21a450686110271 0x3ac01d86de800f))) (q (q (w 0x460ca813b027e 0xa606d80890431 0x7ba01dcc510245 0x27e19b88df0a06) (w 0x22fa057c29f0199 0x2d1205ec1d70aa6 0x77c349407b80f6 0xc3a066c2030b7a)) (q (w 0x892067c3371672 0x3f43b887c30412 0xcc5b58b6d01fe 0x23c0a6820881d7) (w 0x89402a8191031a 0x3e601987710f86 0x4b407c82d900c1 0x6f409a806081fb)))))))) (q (q (q (q (q (w 0x3e400c81010582 0x3ae07e812d01d6 0x3e666e84750839 0x634047814d0431) (w 0x15601980550322 0x184432e82ef0d25 0x69c3cb861b0bf6 0x8941078055034a)) (q (w 0x125424e847f0846 0x23c00040fd8936 0x406019819110be 0x54c25089970499) (w 0x86400083470d66 0x109408080ff025e 0x1e144d785fb0bf2 0x15040d981b1036a))) (q (q (w 0x3f42a1853f0a7a 0x152207ec0330566 0x132c414818f07be 0x20b42fc88310386) (w 0x14fc29e8d991066 0x1e3a07fc4d90a86 0x15430d879b0146 0xfcc07f8225041e)) (q (w 0x2cf428d84d909b6 0x18407e89c90a2e 0x143407980eb0846 0x5845694055825a) (w 0x14340798387019e 0x322c49185c480c3 0x51c0c040a38aee 0x54c5a087e281d7)))) (q (q (q (w 0x59c0c740fd8286 0x46611f801c81ff 0x73c5a2826301f1 0xbc407cc50d01e6) (w 0x462091c50d00d2 0x24c02a872d0e7e 0x46405187448233 0x48c02980f90032)) (q (w 0xbbc397405380aa 0x14e091805500a6 0x50c39a8b410e5d 0x3fc09480a38e56) (w 0x27241f9847f01d6 0x1cfc39b84df1452 0xdac1f441198e5a 0x3243778219011e))) (q (q (w 0x1d0c1d2852d03e2 0xcc39687450122 0x181439741238e96 0x4643a581230b9a) (w 0x4660c987410846 0x31cc23e80e3055d 0xbc443a88990966 0x14c08c8069023a)) (q (w 0x14e02a850d01e6 0x2fbc01e83a90739 0x2cc0ca8cb50462 0x4ec09e80410152) (w 0x5b46b683590896 0x21d420b80e30bfe 0xa8c0058d6c8083 0x11f41bb838f01aa))))) (q (q (q (q (w 0x312c43a82590082 0x474286806901e6 0x2a642a82068083 0xbb400682ed196a) (w 0x21e04387f68167 0x10206ac1530fa1 0x47428680f30166 0x1ec3cc88ac8083)) (q (w 0x1042868069023a 0x32d400680a88083 0x35ec0ca8056801b 0xa841518aa111e2) (w 0x342f98cc704da 0x146c28b83f909b2 0x3cc08e804108fe 0x2724091400d8a1a))) (q (q (w 0x1063a08193167a 0x16941f58dd51285 0x137c0618a290876 0x108c3a281230cc6) (w 0x15e3a081930e92 0x19ac30b82e318c9 0x84402b83f71106 0x1cfc3a080410926)) (q (w 0x1d244e784230e5a 0x30c426481b680af 0x1b0c09a89e901f6 0x104c44180db067e) (w 0x17341fb8a33167a 0x2a60e78545139e 0x1d2c39580610e5d 0x14645148d1109b2)))) (q (q (w 0x1d2402b80a90e8a 0x3cc02987370e7e 0x3402a845b0a1a 0x17c05782f880c3) (w 0x1c1c128887f1152 0x2a43a2806107f2 0x3cc22d8057039e 0x1d2439f87370a1a)) (w 0x14e02a8053001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,15100993671),(2,623991300930503716375684980792),(3,68308773433764872922529879),(5,1474699),(6,118209782161505),(7,12080775184),(8,4868313150589752855071399657685104),(9,123707273224246),(12,1425454),(14,3689641575109122867214),(15,63473070155292609173970966),(16,1843409),(17,119309226369078),(18,136904298406002),(19,68727597441077),(20,247617327739620385313364500486),(21,20771215890526632984631788582861946890),(22,129208120254578),(23,74958013020095474299191302),(24,1040432126954569774),(25,11),(26,309519770349819128640803627054),(27,2072801),(28,14362787926),(29,15772238004),(30,12483526683),(31,68007981018575742337949837),(32,69518842956006874617053208),(33,4888575750432803563758522981294222),(35,8301872602766084071478),(38,4685766509677164152980518955171955),(41,118209782341729),(42,14429200409),(44,11812552719),(45,128657961222258),(46,6899875013319594303622),(49,76171219002316787645644914),(50,4868360206517230983721201292959856),(51,1058448728514576526),(52,15033811097),(53,9334597487985141751864),(54,626468390156264043585104724106),(55,15100772466),(56,69823362131478281614311539),(58,7248633898),(59,100617462112370),(61,1040432131384664214),(62,56524034088773082251984921),(63,8892389115899373576294),(64,68727262289997),(66,102816485367922),(67,9298275991626826907708),(69,851283145722814621),(70,3083235779525256091065389540564998),(72,139104396075234),(75,76171514199764864320847987),(76,15503990964),(77,1053942375611023402),(78,1053944573225074735),(79,9335174015814097871005),(80,9298280541963685781680),(81,6752192910008772681752),(82,164713947582160565438961510717025050492962),(83,138550948528252),(85,712723),(86,123707138662487),(88,306288693402230076750398235179289443188746),(90,138550948364302),(91,563016481593114711),(92,121510397894811),(94,581902246916359316603516870771),(95,1135030263883202642),(100,606227),(101,842269348995481615),(102,1139543212647997615),(103,1139543210299138205),(104,292764215570391063),(105,8855279414832901808240),(106,12482773019),(108,127005874454574),(109,1747451637511462984),(110,842272646657949843),(111,124257364779122),(113,116010826260627),(114,1085497818096500936),(115,1022419930287652978),(117,4243201547498300915741),(118,1067481766761513002),(119,544971292730900495),(121,1835122),(122,1053905540562288666),(123,102816619372567),(124,9187518998431128805551),(126,9150409318808085790747),(127,4243201547498300915738),(128,1992482575181083230226),(130,72846525437937515333279914),(137,118477903405421912725274630),(143,626471408818019940703429697593),(144,1116994974383554617),(145,559594841513447745979723382808),(147,68010047067407401110872171),(148,9187451394952520015931),(149,136905640812658),(154,788221198617477142),(160,124259176169558),(162,4362559517),(164,563013182924087399),(165,833234658661392472),(167,391848905669009433),(170,117659959263279),(171,842273747042017394),(172,1080964527627829306),(173,1008908577287110678),(174,34457595853724774448676870),(176,15705333875),(177,117270416733627992190091298),(180,8633895950355446554678),(181,963871486468358167),(182,116562393710707),(183,139104933027954),(184,534852967607865303783185719431),(185,136351925371000),(186,100059920597039),(187,6936818041062914474118),(188,1139511873076641885),(189,6862837382490133766191),(190,103911969529881),(191,1837530777085706321),(193,1058448728514027575),(194,2454456318477317161423346642075654),(195,102816619585650),(196,100617327632498),(197,139102986379445),(201,15436898419),(206,15435751459),(207,963856642323038294),(212,842273746169413746),(213,9335174016361773006864),(214,98416089710726),(219,8375646064413279936594),(220,99515601338502),(221,194621209362531),(223,1121511768218574962),(224,14362771570),(226,2332724718724998253256490438705158),(227,30226724577590380475990039),(228,824258249356419210),(229,563016481593196641),(234,3689785712287968149527),(235,8670987630975827435635),(237,14315155341340832407641),(240,131953878499350),(241,1053968771004129382),(242,124258908258418),(244,102816418054159),(246,7181443101),(249,2069045965934727234570058742218762),(251,68727195131991),(252,37783396425422548939063325),(253,1121515066753458290),(254,14942407690241203429452),(255,1823976541990764550),(260,1841990940500246534),(262,128655344099466),(263,1747451636638908488),(264,1837523629186318408),(265,32342381497763845858476038),(267,6899902034917157068915),(268,1751918947952836614),(269,2271877479334687806636249575604240),(271,1769933346462318598),(272,222653386547206),(273,12483526670),(279,1121513967241830514),(284,8338757084265414074482),(285,1121528813870317682),(288,9298276030114432434290),(290,16616587303057544092882480982233595910),(291,1751930493898776586),(293,34456525915544701768908806),(295,12281446447),(297,3689641581156973805602),(302,1098993770350174322),(303,1121513967376064598),(305,102816686727334),(307,297135835857889432578000748568),(308,2028401910403553474787407386845190),(309,1121511768487010418),(311,117660429033558),(312,1139547609419415666),(317,623996742056048774829434601528),(319,6936818045460960821362),(322,1121523865665241272),(330,11476492386),(331,8670816494188309299314),(339,76472675504797274000932979),(341,134155587002482),(346,131953878499355),(347,842273745968218226),(354,517946396431958042),(362,14362239077),(366,544992183451983894),(378,1139547609688113266),(384,1017931176080760946),(386,824258247879999602),(400,68727060889677),(402,1053921484889997328),(434,6241755206),(441,3959873561),(459,8597191663976556691608),(472,128104312660038),(474,1035927981665935530),(476,824242854582894678),(480,5838684185),(486,12483526678),(490,8670987631525918793884),(516,8634112177563386011744),(519,1040432681273663534),(525,6510272537),(526,1121515066753458342),(529,794701),(550,63228831522838),(560,112434676557185976996888658),(566,1035876298645831702),(576,134702725243034),(592,483375),(595,131956428898385),(603,9298240006267967332491),(608,1121523314298642585),(610,6752183933048570896398),(635,1135009370880311383),(663,194620672491619),(664,194621209395299),(667,15705358563),(691,262473513392659557448776220682),(692,14362820694),(698,7969808679346279465096),(735,138550948364315),(740,9298276038364058402992),(746,136349106503695),(762,1058448728581857422),(763,517972784442589210),(768,123160135016604),(781,1916963),(783,1053965464550211610),(791,56630755123225),(801,1121528813870252141),(809,63228831531095),(826,797233348828725264),(837,14315123789751604543522),(840,15089887040847405711394),(841,1925300),(844,10220333918252827754502),(847,68723839295538),(851,846779546028261515),(879,1080944184179867760),(885,16644472952),(886,74959156763271187390677019),(890,1139543212648169648),(893,5838954551),(919,12080840728),(935,47834259341382),(953,12215287862),(959,14362771542),(961,1008886590141939808),(983,63227824889878),(1002,9150548933144977547322),(1071,483350),(1073,1139547609688113333),(1075,119311441690777),(1079,483342),(1085,1080949679992873053),(1094,6899883972134162595865),(1096,12081029262),(1097,68723839295544),(1101,1135035761441079388),(1102,136901614198937),(1104,1139513522008596634),(1106,56630755123222),(1110,1040432131183337622),(1111,1121530462063755417),(1112,1117015865104793657),(1116,12483428416),(1119,1058448728581857446),(1127,1040432130981970062),(1129,68723839205405),(1132,9298240005718076555306),(1137,123155772080155),(1138,842269899086766219),(1141,132505715417264),(1142,5838954521),(1143,222108463186019),(1144,138553498763357),(1148,102816753819802),(1153,12684107832),(1154,136349642858551),(1155,9150639005139001606187),(1157,562985691509088281),(1159,1035930174715650106),(1161,129207784136843),(1162,66524816007216),(1166,139102985822269),(1169,1121523862846480534),(1170,139104060407989),(1175,1116971876116463632),(1180,136351656902713),(1193,8486326530506415587462),(1199,103916131229846),(1200,1103484725190959131),(1206,247606446115881703097323814922),(1207,563016481593032760),(1209,30226244881179669325561862),(1214,63227757641750),(1217,1121528813870252208),(1224,1022419930287661190),(1227,213009),(1231,385050),(1234,63227757641747),(1235,544997684231815238),(1237,6973711533054597242934),(1239,62129655578721),(1248,180241),(1251,5838921754),(1252,8389402712),(1255,8120967241),(1265,5838921742),(1271,68723839295536),(1272,47832514355250),(1276,16107602032),(1286,56630755123282),(1290,134698563895393),(1293,116004383023126),(1294,9150666051479267770566),(1297,117269494144196338226946082),(1299,62870636662092568835793031),(1300,8389402704),(1323,122105197422654854925770786),(1324,102816485294234),(1329,1425434),(1340,35737819283481),(1343,1474731),(1344,1040428282691068039),(1346,9298240006267967332527),(1348,66524815949849),(1352,119311374639250),(1353,563013182588420181),(1362,5838921757),(1374,8389484573),(1379,8117409665079062012051),(1385,1085494518957662409),(1399,842273747645841542),(1401,237582),(1407,67707852753721205614714937),(1409,483345),(1431,48384350699527),(1438,7584096344),(1440,842273747780214938),(1442,1040432681274695830),(1455,66524816048183),(1456,594245071879327059109264850984),(1458,1425430),(1459,56630687957006),(1461,385046),(1462,3691372569),(1468,5838921775),(1471,56630687907854),(1472,1135039063265132714),(1476,12081037487),(1477,968376736571383955),(1484,1040455773099180166),(1495,1008908581582118970),(1497,7181303878),(1499,13355270158),(1523,1121515618388508818),(1526,8892398125847945208020),(1527,1058442681200550027),(1529,9150548930945954291766),(1534,1135035756072149085),(1537,138554169589835),(1544,1103511113872875695),(1549,1008925627905581208),(1550,128106460790951),(1551,65288783368158364753363089),(1557,1135033558256771143),(1558,63229100089386),(1569,9298122849998177460310),(1576,1859764),(1577,12550856883),(1585,63227824889881),(1589,102816619511962),(1597,56825306493165181198278796),(1604,517946396499173398),(1610,824194469963718682),(1614,8486322025807343607942),(1615,117659959230487),(1618,15033860192),(1621,963872585039691799),(1626,102816619372694),(1628,56630687907887),(1633,968367938397724810),(1634,134702725259445),(1637,118210050842777),(1645,1040432681274515591),(1667,842273747042017419),(1683,63779392643122),(1684,6752183906659150979086),(1687,3288653839),(1690,119311374639259),(1698,68727194968093),(1704,1139547609419391129),(1707,1116992773616238712),(1709,9335119933581074186256),(1712,8301872591221211742263),(1714,53332220239894),(1725,1134986277444886544),(1726,385053),(1758,68727060914274),(1759,2007219),(1768,1085463728604979342),(1769,1085494517279613073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x35f44cf84a10145 0x15400680530032 0xaf40ee80a4801b 0xc442f682590ac6) (w 0x2d7c48a8317046e 0x2a4a029c3eb05b6 0x169409182670a26 0x17ac0c987410082)) (q (w 0xfac211873f1306 0x1d241fb874507e6 0x9440ba80188083 0x1cdc0298041046e) (w 0x1cfc0a181530e6a 0x1d1439984230e5a 0x1061fc870707ee 0x634029c1c701fd))) (q (q (w 0x1cfc1f9804100af 0x1cba020c7330e5a 0x83c4e7874910c6 0x1cb439f818d048e) (w 0x10f426c80330846 0x86406d405f88fe 0xf8c1f2801b06fa 0x17c030c14d099a)) (q (w 0x28a428c851b0e96 0x1cfc39680330082 0xcc03040418e66 0x22bc240889080bf) (w 0x1462030c0cb113a 0x182051c51b00be 0x186286806900f2 0x354409d819511e1)))) (q (q (q (w 0x1a445788910562 0x34433a40a58a1a 0x6f469782330bba 0x1324230852f0a9a) (w 0x273c1be838507c6 0x1bfc51480db03b6 0x22410482190dc6 0x265c086810900f2)) (q (w 0x1a4051818d031e 0x3cc02a800d0082 0x146421e850d08b6 0x80c07640a38a36) (w 0x26ac153867f03d6 0x87c08940a989b2 0xc1c48e85fc815f 0x1ee405780c7084a))) (q (q (w 0x6340c7808f0152 0x28a4019805f0f9e 0x3402080690146 0x143422d80f300aa) (w 0x17e28c84d90a36 0x191c30888af0f2d 0x1dc415e85fb05a6 0x3cc0d281a1034e)) (q (w 0x33441540a38a1a 0x2d84419858d0fb2 0x26bc51484c904c2 0xd443e185f90bf6) (w 0xd4c0d981b1036a 0x150c29f853d0a82 0x146c21e80a300be 0x3402080690a32))))) (q (q (q (q (w 0x143422d80f300aa 0x22bc50a87ce80bf 0x8c3b982f31aa2 0x17ac2d2850d01e6) (w 0x33c3b940238f92 0x7ac3a981051ba6 0x1bd43e3809b03da 0x8c3e681cb0f9e)) (q (w 0x9442f585a50bda 0x3cc02a804100d2 0xfe4388850d08b6 0x17c1fb87c907d6) (w 0x9440074023801a 0xfe403489f91712 0x1804036409b87ee 0xccc0ca816d01c2))) (q (q (w 0x330c2e4857508fa 0x3cc0c988e503ae 0x9444758359076a 0x4f2036c50d00d2) (w 0x35c30080bf0316 0x11f40ca841702da 0xd6428680f30aea 0x46c64e8cc28147)) (q (w 0xe341cd806d0146 0x9441da858311d6 0x10a036c50d00d2 0x6441e68079032a) (w 0x10403480fb022e 0xfac22d8055001a 0x28e28680f300be 0x6540dc80950085)))) (q (q (q (w 0x2d40e587e28087 0x10ac23e40a990de 0x30740398bed10ce 0x1646e880bb041a) (w 0x10c00480a900f2 0x374c2d28195019e 0xfac2f6806d1502 0x1a4128805f0136)) (q (w 0x3cc02a800d0082 0x26051850d08b6 0x13540f582c5175d 0xf411183dd00b2) (w 0x1a412880090087 0x154020802300be 0x3422d850d01e6 0xe9406e87628013))) (q (q (w 0x2bcc0c781f30286 0x1ce060861b0066 0x83c054c4930a2d 0x1d4421882b0052) (w 0x23c02c821903d6 0x186c0dc80c100e6 0x2a0400480bd11ca 0x9442f6806d0a8a)) (q (w 0xfb41f983eb00d2 0x8c04d85a50066 0x116c02a804100be 0x2628680f3001a) (w 0x14b40678ad30e3d 0xe940f6858d0e12 0x1ca42de8d5b02c2 0xfdc00487270396)))))) (q (q (q (q (q (w 0x17c04d85a507f2 0x3422d80550082 0x4ea004c50d01e6 0x654078847b08e6) (w 0xf4c3b28a1d0316 0x20fc2e381ed06ae 0x154020809b02c2 0x212c253800d08b6)) (q (w 0x3cc2d288490396 0x2402f83f70a1a 0xad402981e080db 0x8c1f9806900ca) (w 0x3422d80550082 0x20b428684a701e6 0x17c1fb80090f1e 0x21ec075405380da))) (q (q (w 0x1963c7882d0eca 0x91c0ea8493041d 0x85410d82dd00db 0x1fcc41b8b5f122a) (w 0x20b43c7806500a6 0x26c14580091092 0x340208069043a 0xfcc1fb845b00aa)) (q (w 0xcc02f83f907da 0x2628680f30046 0x842029c03300d9 0x53410480290152) (w 0x14c0c8818d011e 0xfdc424882d0f1e 0xa601983ed07e6 0x17ac11b8251125d)))) (q (q (q (w 0x10403480090052 0xfac22d8055001a 0x3cc011805f07f2 0x258438440098a1a) (w 0x234c07f88af0e26 0x35ec39482f30252 0x1c2c0d5800f0e2a 0x1a411b82510e3a)) (q (w 0x12cc02f83f907e6 0x15400680410012 0x3e22d850d01e6 0xa62d280e50649) (w 0xac40518c1f0085 0xbcc45786370052 0x4140f584b314fe 0x3402080691306))) (q (q (w 0x17b42be845b00aa 0xfac00785eb0012 0xfe428680f30046 0x5c402e402980be) (w 0x21145fe866c8087 0x22bc308802903ae 0x29fc03a82f31aa2 0x16940c9810503d6)) (q (w 0x3c2f585ed1306 0x12cc02f83eb00d2 0x15400680410012 0x3e22d850d01e6) (w 0x239402180d30dbd 0x1a40ca8a270966 0xfcc02b40298a1a 0xd1c16980108087))))) (q (q (q (q (w 0xa40c8823701f6 0x50c15a821700c2 0x1e3c03287f30086 0x12cc00784a7105a) (w 0x3402080690012 0xfdc1f5845b00aa 0x3cc011805f07e6 0x7ac02c40098a1a)) (q (w 0x1faa006c18f058a 0x1e04006823704a6 0x2092006c1531036 0x27c40e8dbf023e) (w 0x209c169807b059a 0x27bc1a380fb0eba 0x54c42f8145192a 0x3cc00687c10fd6))) (q (q (w 0x20842868009194a 0x14343eb823704a2 0x924410400f8012 0xb4c048868b068e) (w 0x994166881f0432 0xc2c0c982590bee 0x8cc0f58827039e 0x3ec18d8319063e)) (q (w 0x1e4044808f00b2 0x1e04437885f192a 0x1f043f581531036 0x143400480f3001a) (w 0x3c581871a801b 0x143400487d7001a 0x243eb815314c6 0x2d04652400d8a1a)))) (q (q (q (w 0x50c004850d11c6 0x2092007c00d031e 0x10242c940119512 0x8cc40f81cf074a) (w 0x16400c81eb0406 0x3cc00780790126 0x3e006850d0012 0x249445880a111b1)) (q (w 0x187c2fb84d9057a 0x7ac40f80750b4a 0x37447140238f82 0x1e0c65280230286) (w 0xe942c984091502 0x7ac10081bd103e 0x16411985f50e36 0x5da011c0790106))) (q (q (w 0x2eda014c1d10116 0x58440f8561074a 0x84a014c029117e 0x64c0eb881f0812) (w 0x4243ae81430052 0x644579818f021a 0xcc17d80190046 0x1a439e40238f82)) (q (w 0x1f04011821d16da 0x2428680f3001e 0x74127400f801a 0x24c39e8b6d0f82) (w 0x206c3c0801900d2 0x3c11b850d0012 0xf54616881e803b 0xd14683831712da))))))) (q (q (q (q (q (q (w 0x20740e6822d0f06 0x2e2c07c82630326 0x3cc16982e505c2 0x8dc00682fb1036) (w 0x1fac00e821d001e 0xd1c28680090066 0x243f5800f046e 0x3c11b80110a1a)) (q (w 0x4628680090fd6 0x14340088ccb0e79 0x187a008c00d0012 0x2bfc05288af1822) (w 0x24541a3882505a6 0x3ec38d88910fd6 0x63c0c6899700f2 0x740078237001a))) (q (q (w 0x143400480110f82 0x22bc1528a7e803b 0xc5c16983130622 0x24541a28347104a) (w 0x3400e81430fd6 0x443e0800f046e 0x1faa006c50d0012 0x1f04006873d14f2)) (q (w 0x2400782370022 0x36449c40098a1a 0x5340c6400d85d2 0xbbc662865c801f) (w 0x2401c85690023 0x23e405c826a803b 0x8e155800918a2 0x8a014c0090a1d)))) (q (q (q (w 0x8e17a827102de 0x12441e080fd02e5 0x3252020c0090ad2 0x14e0a98043863e) (w 0x1f5402080558e6e 0x242b4803709ee 0x327c64440418052 0x1f540208bf31272)) (q (w 0x67c5a040418012 0x1fa424f81f90eb6 0x2440b877d1032 0x53408086ec80af) (w 0x40c428879701fa 0xdc02b84910782 0x10400482d50516 0x15e01480030566))) (q (q (w 0x349c080810f0001 0x184c05580330003 0x1cb43a4873b0e96 0xa2c01b82b300ae) (w 0x10417d80290012 0xc5c198808680af 0x9646978311068e 0xdc49c82bf0582)) (q (w 0x6340a18009193e 0x15c5f98c9f0322 0x10600480290082 0x54c64f80430e6d) (w 0x13dc476804390be 0xdc00487d50ad2 0x20413d40578052 0x158c34885ed0422))))) (q (q (q (q (w 0x193411b821503ce 0xba401383470686 0x1fa424f84971886 0x205c39d877d1032) (w 0xa416a80370042 0x50c0f440598012 0x17e08183c10322 0x2ac01980270001)) (q (w 0x1d243a587370c26 0xacc02c805f0e5a 0x15c17d8041006e 0x2c426840018052) (w 0x2ac1f081990083 0x21443cb8d570baa 0x11340fb88ee80b3 0x1cb43a58221016e))) (q (q (w 0x117400d80590922 0x6440c6897d0092 0x45f98039193e 0xa401b802105aa) (w 0x743bf40018012 0x6e000847f0012 0x1a2c2da832b0cdd 0x6741728219041e)) (q (w 0x23c00c81cf000a 0x6445b580d50092 0x30427b82d50782 0xb3407d81250022) (w 0x107432e86111b7e 0x11fc004828b05de 0xa40018001006e 0x2b400d8485091e)))) (q (q (q (w 0x1cba002c0290036 0x1d2c02a87350022 0xa401b847f000a 0x25cc01540058002) (w 0xdcc055846b0eea 0x23c1e08049083e 0xb541e680470322 0xdc27b80090072)) (q (w 0x12142478029193e 0x4600480050072 0x6e47c84810cb9 0x7600483c10071) (w 0x6c00480ad0071 0x11fc008801d0286 0x601480050002 0x50c00c80670e85))) (q (q (w 0x2dac0fb873500f2 0x1ccc37d8191031a 0xe464f80010e96 0xa401b8009000a) (w 0x1fa40be827e8003 0x205c2b4800300de 0xa400080090072 0x26445a0805e800b)) (q (w 0x24001830100de 0x83c2d680748023 0x32c10c884303d6 0x54400c808f0306) (w 0x3c5b581910286 0x15c0088bf3031a 0x214441887970206 0x14248848f090a)))))) (q (q (q (q (q (w 0x401480370012 0xc0d4806e800b 0x2401c85690023 0xae0fd81c0803b) (w 0x14000800908fe 0x1f7c09387dc808f 0x148442f80370fca 0x35841e6405988fe)) (q (w 0x164294885f0f72 0x8423f823b005a 0x37440bf87de80b3 0x25cc10481bd07c6) (w 0x23c1b3871302ba 0x54400c80790106 0x1dd43ec87db0f72 0x6340078b6b0322))) (q (q (w 0x11c00e805910be 0x74242848f0206 0x11e00280290002 0x6a015c0090055) (w 0x240c681c10286 0x17e00e810300b3 0xa423f8005008e 0x400840058002)) (q (w 0x1cda008c02900ae 0x5740de8939026a 0x278c5b5808f0032 0xbec0088bf3193e) (w 0x2439d800100ae 0x10c39a4011800a 0x1401b874b0012 0x327c02c40058052)))) (q (q (q (w 0x2400880050056 0x2062000c00108fe 0x272428b82e900d6 0x2440b880b0fd2) (w 0x460008c63000b 0x12015c06b0a2d 0x1f2002c41b0002 0x23c134404385d2)) (q (w 0x6440c681e7042a 0xba432883470686 0x408180430fae 0x202c40d87810022) (w 0x143f588250012 0x7e50d801e8087 0xb7c00f40478002 0x327c00287c1104a))) (q (q (w 0x10c01c80110002 0x25bc40c40058012 0x9fa008c009006e 0xba4008806f1206) (w 0x205c2b480030fd2 0x1ebc021c0090072 0x10c0818001000a 0x20ea02bc001000a)) (q (w 0x22943e240598c5e 0x11a4449890e80c3 0xba401b800109ee 0x194481829680cb) (w 0x11b4174806f0006 0x40308001005a 0xb402c8103005a 0x4002804300ae))))) (q (q (q (q (w 0xb7c083804680c3 0x18402b802d00b2 0x10e00280010086 0x16c0ab852b0529) (w 0x1fa417480110282 0xe440b85691022 0x7dc42840118012 0x103c1a240479086)) (q (w 0x1f8a030c31f0942 0x1f3442880610352 0x224c03e87e280c3 0x1f34001806105a6) (w 0x16c3fb803710a2 0x96444687e280c3 0x18448282bf1216 0x16442880570fee))) (q (q (w 0x10c0088103006e 0x3202cc001000a 0x36174846d16d6 0x105c074825d0d31) (w 0x119c00a829d0886 0x1844099813108d2 0x193c42f800f0092 0x16c0b2818d0322)) (q (w 0x3c00f8012801f 0x40088059001a 0x10c002805700b6 0xc5c13f8caa801b) (w 0x3e64f83431126 0x400881030019 0x159a002c0050086 0xcfc18d804b048a)))) (q (q (q (w 0x54c183886f0616 0x6f412c81870e6a 0xb9c171816b059a 0x1d24396873f05a6) (w 0x43c0858c9f01f6 0x3600480050e76 0x22943a087af0059 0xb3412c802e8023)) (q (w 0x1d2400086530296 0x143a580090e76 0x24006800e802b 0x43c001801500de) (w 0x1d2c00880fb193e 0x1cec0008029006e 0x1439b85870012 0x327c1698178801b))) (q (q (w 0x3594015851701f6 0x2439d87490002 0x1cdc00280370e7a 0x7dc39d400f800a) (w 0x1400687430012 0x46002800f0e96 0x3c3a580011391 0x6ec1094015800a)) (q (w 0xcc06488a510be 0xada00fc3a5165e 0xc02a873500ba 0x6400f80fb193e) (w 0x58c37182371446 0x2cbc01382190412 0x1bc1d280c90066 0x1cfc00080150e7a)))))))) (q (q (q (q (q (q (w 0x2439d87490e5a 0x1d2c00887370e86 0x160068005001e 0x51c188826f0eb5) (w 0x242b4818d0286 0x3ec12f82cc801b 0xe40028c53001a 0x463180090ad2)) (q (w 0x2400e850e801b 0x38c5f3400f801a 0x7ec0df82ef1836 0x1ba008c0050012) (w 0x132c0ad40158026 0x8ba00ec18d08ce 0x1400481c10012 0xe5c32d401f801a))) (q (q (w 0x50c00d88f9088a 0x2400e826b0782 0x1409581030002 0xb6412582be8057) (w 0x354024808f029e 0x54081818d0322 0x14945638a90805f 0xbc02f826b0a3a)) (q (w 0x24145802b00de 0x7c007800d000a 0x3600680090382 0x3e09a81bd0581) (w 0x2407d8923193d 0x1d142bb8d65000a 0x1cec0028001167a 0x1cba00fc00d0012)))) (q (q (q (w 0x3439e801f001a 0x63c0288b7e803f 0xfcc50681c50112 0x145c28d810f06ca) (w 0x7c3a08367114a 0x1cec396873f0002 0x7e006873d0012 0x9ac0428d351141)) (q (w 0x272400e874b0046 0x1ccc552872b000a 0x1cec000801f0022 0x327c006873d0012) (w 0x1cbc004801f0022 0x314c4564011801a 0x15404687350032 0x3ec64f8111021e))) (q (q (w 0x1d0401b874b0f5e 0x4004873b0ca6 0x1d1200ec00d0022 0x6ec6de858d0c86) (w 0xcc59782090dc6 0x1cb400280010192 0x1d2c01080090e76 0x1d0c1d28545006e)) (q (w 0x34008801d005a 0x6a402a8734800b 0x1d044528c9f0006 0x400e806f000a) (w 0xdc3a580090e76 0x2bba000c00d0022 0xc5c66d82cb0d4e 0x8dc1a3834505a6))))) (q (q (q (q (w 0x15a43f481cf00e2 0x1600080090072 0x336c5a281150099 0x4d403c82d3119e) (w 0x73c00080090322 0x4600d8890801b 0x242b483b91969 0x6e00480390002)) (q (w 0x7600081c91711 0x7e00081c90dd5 0xbc432f83b10839 0x1e400840238002) (w 0x460c681910286 0xc40db80fb0019 0xc0e78b99043a 0xa4002841f0012))) (q (q (w 0x3ec0bd8d28800b 0x24c45c80b516d6 0x407b8b6a801b 0x6401b800d0057) (w 0x31ea006c029000a 0x3ec078803f12be 0x2dac0158143007a 0x2640cd8019133e)) (q (w 0xa4002800d0002 0x2c4898a58800b 0x242b4801b0406 0x168c102801e8017) (w 0x43c1cf8023030a 0x194c226874f08fe 0x2b41b389a5083e 0x2416a807f033a)))) (q (q (q (w 0xa400281930016 0x2465a85688017 0x10fc4b9400d8002 0x2d9c3298d270702) (w 0x340ce8cb9021e 0x3ec062895304b2 0x1fc4cf8b6b0126 0x1401482d50006)) (q (w 0x2e00580190012 0x8142b481c90159 0x40048b81150a 0x131406a400d806e) (w 0x12dc577401b856a 0x2dac07d89530036 0x3400c899f0126 0xdc00281930016))) (q (q (w 0x2005c0290006 0x7fc52b400d996a 0x16fc06a810f004e 0x13c0068569120e) (w 0x8a411580fb0346 0x267c0498b6b018a 0x73c16a80190012 0x245cc8097037a)) (q (w 0x5840148003006e 0x67c635400d8016 0x30b455e81eb0eb6 0x242b488111032) (w 0x1d3a00dc003006e 0x1f7200fcc03083e 0x3d2011c1f700a6 0xd9c00f802301aa)))))) (q (q (q (q (q (w 0xdc005800903c6 0x3ec65a801f8052 0x78c000801b089a 0xa4004800d0016) (w 0x20640a48812801b 0x3ec226401b9022 0x78c00f801a8047 0xa401b8009000a)) (q (w 0x32d200fc00d0016 0x78c00d80010046 0x2c0048005001a 0x1600f8029006e) (w 0x55404989e30025 0x1f3c37d87e48017 0x44407789e2801b 0x2401c87cf0ff2))) (q (q (w 0x2400580388037 0x1f3c0c1800c8017 0x4c6a28752803f 0x2c41f084d08027) (w 0x1dd420f80ab08d6 0x35401e8035032e 0x278c4e381830112 0x161c00f80130222)) (q (w 0xb5401b80210002 0x2401c800b0032 0x42009c029000a 0x6c0888047097e) (w 0xdc00087cf001a 0x2401c800b0032 0x2e0098029000a 0x1d8c1f081970081)))) (q (q (q (w 0x186c0fb80ab08d6 0x84000841f154a 0x224088800905aa 0xa4009816913c6) (w 0x2c00480050072 0xbb403b82ca800b 0x2e0028001039e 0x3600280e701bd)) (q (w 0x461288bef0039 0xa2009c0951121 0x482005c00b0132 0x63406a800f10be) (w 0x5400485690222 0x2c007c029000a 0x3ec18280988017 0x64014800516d6))) (q (q (w 0x15a200dc0010016 0x5200ec009013a 0x2c00c801b16f2 0x1401480090ad2) (w 0xa3c17f824a8017 0x271c4f88089011e 0x184444d867113c6 0x54142865905a6)) (q (w 0x13f41ae84c10af6 0x12fc29484d909f2 0x15a4010802d0016 0x1bc0cb80370012) (w 0x2e0148001000a 0x3ec1cf83050075 0xd9c04189c107d2 0x1400087db0e26))))) (q (q (q (q (w 0x29c02980090ad2 0xa401b800b1172 0x1c0fe86e08037 0x269c190852b0a62) (w 0x1f940ac83670aca 0x143ec87e30fb6 0xa40048569006e 0x14c410486e2803f)) (q (w 0xcc05589a7002e 0x20f442580b510be 0x6740028c2b10a2 0x242b48029006e) (w 0x3ec18286928043 0x6c008801f10be 0x161c002800b0002 0x18c01087e48023))) (q (q (w 0x6e0148037000a 0x86469480271445 0x1dd43e887e30126 0x6c250801f8fb2) (w 0x254c0c481ad008a 0x2dac07d810b021e 0x2c2b480110032 0xa400180050012)) (q (w 0x8240bf40118b0e 0x2ac0038017087a 0x226c42f80331766 0x20f44258845016a) (w 0x1f94428879b1066 0x15a400280631856 0xa401b80090a6e 0x62400981ac800f)))) (q (q (q (w 0x1c4c0f2801380ee 0x2dfc3a78083082e 0x1f6c3ee8367074a 0xc0048569000a) (w 0x22e200bc0290a6e 0x14009401b80a6 0x8e2009c0290006 0xdc00280010482)) (q (w 0x4c00d40218052 0x7a009c00b002e 0x3ec085810f0d3e 0x4c00c801d16d6) (w 0x9640048569000e 0xa400181ad008a 0x4429b80210312 0x2d92003c0050016))) (q (q (w 0x242b48111001e 0xa40028007002a 0xa40028024800f 0x6a2000c0070002) (w 0xe01480050006 0x6340a1800d0381 0xc01c80150222 0xa403780010012)) (w 0xa 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h84 h86 h95 h96 h97 h103 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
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
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084002 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4093,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,Z2029,Z2946⟩,⟨(R u15 Z308 15),Z1282,Z2224,(R Z3229 u128 128)⟩,⟨(R u15 Z518 15),Z1455,Z2374,Z3854⟩,⟨Z719,(R u34 Z1810 34),(R (R Z2696 u84 84) u114 114),Z3999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4137,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1132,(R u45 Z2077 45),Z2989⟩,⟨(R (R Z377 u16 16) u136 136),(R u82 Z1319 82),Z2247,Z3491⟩,⟨Z558,Z1507,(R u111 Z2465 111),Z3913⟩,⟨(R u18 (R u1 Z833 1) 18),(R u45 (R u39 Z1854 39) 45),(R Z2751 u125 125),Z4018⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4159,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1192,(R u34 Z2134 34),Z3071⟩,⟨Z406,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2269,Z3632⟩,⟨Z617,(R (R (R Z1628 u31 31) u64 64) u160 160),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z924,(R u34 Z1924 34),Z2787,Z4041⟩⟩,⟨⟨(R u65 Z233 65),Z1248,Z2179,(R Z3123 u128 128)⟩,⟨(R u65 Z450 65),Z1406,(R u45 Z2333 45),Z3773⟩,⟨(R (R Z668 u79 79) u109 109),(R u39 Z1751 39),(R (R Z2646 u119 119) u123 123),Z3955⟩,⟨(R u18 Z974 18),(R u39 Z1971 39),Z2898,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4101,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1070 u86 86),Z2053,(R (R Z2959 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z315 15) 39),Z1287,Z2229,Z3321⟩,⟨(R u15 Z524 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2378 u109 109),Z3896⟩,⟨(R u15 Z735 15),(R u98 Z1826 98),Z2706,Z4006⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4141,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2093,Z2994⟩,⟨Z384,(R u82 Z1328 82),Z2254,Z3505⟩,⟨(R Z563 u79 79),Z1514,(R Z2487 u128 128),Z3917⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1868 39),Z2756,Z4025⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4163,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1200,(R u98 Z2151 98),Z3091⟩,⟨(R u1 Z421 1),Z1381,(R u45 Z2281 45),Z3639⟩,⟨(R u45 Z628 45),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3938⟩,⟨Z936,(R u98 Z1937 98),(R (R Z2804 u86 86) u114 114),Z4046⟩⟩,⟨⟨Z244,Z1259,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3196⟩,⟨(R Z484 u2 2),Z1413,(R u45 Z2339 45),Z3795⟩,⟨(R (R Z694 u16 16) u142 142),(R u39 Z1764 39),Z2654,Z3959⟩,⟨(R u18 Z985 18),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),(R (R Z2907 u119 119) u128 128),(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4119,Z88,Z88⟩,(R u18 Z1081 18),Z2057,Z2965⟩,⟨(R u39 Z319 39),(R u18 Z1297 18),Z2233,Z3328⟩,⟨(R u15 Z531 15),(R (R Z1496 u95 95) u125 125),Z2435,Z3901⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1836 98),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4010⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2115 u97 97) u109 109),Z3001⟩,⟨Z392,(R u82 Z1334 82),Z2258,Z3524⟩,⟨(R (R Z588 u16 16) u140 140),Z1532,Z2512,Z3922⟩,⟨(R u18 Z893 18),(R (R (R Z1904 u97 97) u103 103) u109 109),Z2767,Z4030⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4167,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1218,(R u98 Z2158 98),(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨(R u65 Z434 65),(R (R Z1393 u95 95) u123 123),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3651⟩,⟨(R u45 (R u15 Z633 15) 45),(R u34 Z1721 34),Z2623,Z3943⟩,⟨Z962,(R u98 Z1944 98),Z2872,(R Z4050 u96 96)⟩⟩,⟨⟨Z275,Z1265,Z2200,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨Z497,Z1430,Z2344,Z3813⟩,⟨Z702,Z1792,Z2665,Z3983⟩,⟨Z1032,(R u39 Z2015 39),Z2912,(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4123,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1094 18),(R u45 Z2065 45),Z2971⟩,⟨(R (R Z348 u79 79) u103 103),(R u18 Z1305 18),Z2240,Z3417⟩,⟨Z546,Z1501,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3907⟩,⟨Z818,(R u98 Z1840 98),Z2736,Z4014⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4155,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1184,(R u34 Z2122 34),Z3010⟩,⟨Z402,Z1349,Z2265,Z3559⟩,⟨Z613,(R (R Z1547 u86 86) u96 96),(R (R Z2538 u97 97) u114 114),Z3926⟩,⟨(R u82 Z903 82),(R u34 Z1911 34),Z2778,Z4034⟩⟩,⟨⟨(R u65 Z226 65),Z1235,Z2166,(R (R Z3118 u123 123) u128 128)⟩,⟨(R u65 Z443 65),Z1400,Z2329,Z3742⟩,⟨Z650,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3947⟩,⟨(R Z966 u84 84),Z1955,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4057⟩⟩,⟨⟨Z300,Z1273,(R u111 Z2209 111),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z510 u66 66),(R (R Z1446 u84 84) u96 96),Z2368,Z3842⟩,⟨Z713,Z1799,Z2679,(R Z3987 u96 96)⟩,⟨Z1043,(R u39 Z2020 39),(R (R (R Z2933 u59 59) u61 61) u185 185),(R Z4078 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,Z2031,Z2947⟩,⟨(R u39 (R u15 Z309 15) 39),Z1283,Z2226,Z3317⟩,⟨(R u15 Z519 15),Z1464,Z2375,Z3866⟩,⟨Z720,(R u34 Z1811 34),(R (R Z2697 u84 84) u114 114),Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4138,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1135,Z2080,Z2990⟩,⟨(R (R Z378 u16 16) u136 136),(R u82 Z1322 82),Z2250,Z3493⟩,⟨(R Z559 u79 79),Z1510,(R u111 Z2466 111),Z3914⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1855 39),(R (R Z2752 u119 119) u125 125),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4160,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1196,(R u34 Z2137 34),Z3085⟩,⟨(R u1 Z411 1),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2270,Z3633⟩,⟨Z618,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨Z926,(R Z1929 u166 166),Z2793,Z4042⟩⟩,⟨⟨(R u65 Z237 65),Z1251,Z2185,Z3177⟩,⟨(R u65 Z452 65),Z1407,(R u45 Z2335 45),Z3774⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z1752 39),Z2647,Z3956⟩,⟨(R u18 Z981 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z2901,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1072 u86 86),Z2054,(R (R Z2960 u123 123) u125 125)⟩,⟨(R u39 Z316 39),Z1288,Z2230,Z3323⟩,⟨(R u15 Z525 15),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2379 u109 109),Z3898⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u98 Z1827 98),Z2707,Z4007⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4143,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2094,Z2995⟩,⟨Z386,(R u82 Z1329 82),Z2255,Z3506⟩,⟨(R Z564 u79 79),Z1515,Z2488,Z3918⟩,⟨(R u82 (R u65 Z862 65) 82),(R u45 Z1872 45),Z2757,Z4026⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4164,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,(R u98 Z2152 98),(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),(R u45 Z2283 45),Z3641⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3939⟩,⟨Z938,(R u98 Z1938 98),(R (R Z2805 u86 86) u114 114),Z4047⟩⟩,⟨⟨Z247,Z1260,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3197⟩,⟨Z486,Z1414,Z2341,Z3797⟩,⟨(R (R Z695 u16 16) u142 142),(R u39 Z1765 39),Z2655,Z3960⟩,⟨Z1023,Z2011,(R (R Z2909 u119 119) u128 128),(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4120,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),(R Z2059 u103 103),Z2966⟩,⟨(R u39 (R u15 Z320 15) 39),(R u18 Z1299 18),Z2235,Z3359⟩,⟨Z536,(R (R Z1497 u95 95) u125 125),Z2446,Z3902⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1837 98),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4011⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2116 u97 97) u109 109),Z3003⟩,⟨Z396,Z1341,Z2259,Z3545⟩,⟨(R (R Z590 u16 16) u140 140),Z1533,Z2513,Z3923⟩,⟨(R u18 Z896 18),Z1905,Z2768,Z4031⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z1229 u84 84) u86 86) u96 96),(R u98 Z2160 98),Z3111⟩,⟨(R u65 Z437 65),Z1394,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3697⟩,⟨(R u45 (R u15 Z634 15) 45),(R u34 Z1724 34),Z2624,Z3944⟩,⟨Z963,(R u98 Z1948 98),Z2875,Z4051⟩⟩,⟨⟨Z288,Z1267,(R u111 Z2201 111),(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨Z498,Z1436,Z2345,Z3816⟩,⟨Z704,(R (R Z1793 u97 97) u103 103),Z2670,Z3984⟩,⟨Z1037,(R u39 Z2016 39),Z2920,(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4133,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1095 18),Z2067,Z2972⟩,⟨(R (R Z352 u79 79) u103 103),(R u18 Z1306 18),Z2241,Z3424⟩,⟨Z547,Z1502,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3909⟩,⟨Z821,(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z4015⟩⟩,⟨⟨⟨Z172,Z4156,Z172,Z172⟩,Z1187,(R u34 Z2125 34),(R Z3015 u114 114)⟩,⟨Z403,Z1355,Z2266,Z3560⟩,⟨Z614,(R (R Z1548 u86 86) u96 96),(R (R Z2539 u97 97) u114 114),Z3929⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86) u114 114),(R u34 Z1916 34),Z2779,(R Z4035 u96 96)⟩⟩,⟨⟨(R u65 Z227 65),Z1236,Z2170,(R (R Z3119 u123 123) u128 128)⟩,⟨(R u65 Z446 65),Z1401,(R u45 Z2330 45),Z3756⟩,⟨Z652,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3950⟩,⟨(R Z967 u84 84),(R u39 Z1959 39),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4059⟩⟩,⟨⟨(R u39 Z304 39),Z1274,(R u111 Z2214 111),(R (R Z3225 u125 125) u128 128)⟩,⟨Z512,Z1447,Z2369,Z3847⟩,⟨Z715,(R u34 Z1800 34),Z2681,(R Z3988 u96 96)⟩,⟨Z1044,(R u39 Z2021 39),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,Z2051,Z2948⟩,⟨(R u39 Z310 39),Z1285,Z2227,Z3318⟩,⟨Z521,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2376 u109 109),Z3868⟩,⟨Z722,(R u34 Z1813 34),(R (R Z2699 u84 84) u114 114),Z4001⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),(R u45 Z2083 45),Z2991⟩,⟨Z380,(R u82 Z1323 82),Z2252,Z3495⟩,⟨(R Z560 u79 79),Z1512,(R u111 Z2468 111),Z3915⟩,⟨(R u18 (R u1 Z838 1) 18),(R u45 (R u39 Z1866 39) 45),Z2753,Z4020⟩⟩,⟨⟨⟨Z194,Z4161,Z194,Z194⟩,Z1197,(R u98 Z2145 98),Z3086⟩,⟨(R u1 Z417 1),Z1370,Z2271,Z3635⟩,⟨(R u15 Z621 15),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z2594,Z3936⟩,⟨Z934,(R u98 Z1932 98),(R (R Z2801 u86 86) u114 114),Z4044⟩⟩,⟨⟨(R u65 Z238 65),Z1254,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3194⟩,⟨Z455,Z1411,(R u45 Z2336 45),Z3793⟩,⟨Z671,Z1754,Z2652,Z3957⟩,⟨(R u18 Z982 18),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z2904,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1074 u86 86),Z2055,(R (R Z2961 u123 123) u125 125)⟩,⟨(R u15 Z317 15),(R u18 Z1290 18),Z2231,Z3325⟩,⟨(R u15 Z529 15),Z1478,(R u127 (R u111 Z2414 111) 127),Z3899⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1828 98),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4008⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1156,Z2106,Z2997⟩,⟨Z389,(R u82 Z1331 82),Z2256,Z3517⟩,⟨Z565,Z1516,Z2499,Z3920⟩,⟨(R u82 (R u65 Z864 65) 82),Z1888,Z2761,Z4028⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1205,(R u98 Z2154 98),(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),(R u45 Z2285 45),Z3642⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3941⟩,⟨Z960,(R u98 Z1942 98),Z2859,Z4048⟩⟩,⟨⟨(R Z268 u2 2),Z1262,(R u111 Z2197 111),(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨Z488,Z1423,Z2342,Z3800⟩,⟨Z700,Z1770,Z2656,Z3981⟩,⟨Z1025,(R u39 Z2013 39),(R (R Z2910 u119 119) u128 128),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1087 18),(R Z2060 u103 103),Z2968⟩,⟨Z329,(R u18 Z1302 18),Z2236,Z3375⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3903 u96 96)⟩,⟨Z814,(R u98 Z1838 98),Z2732,Z4012⟩⟩,⟨⟨⟨Z139,Z4153,Z139,Z139⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3004⟩,⟨Z398,Z1343,Z2261,Z3546⟩,⟨Z606,Z1536,Z2525,Z3924⟩,⟨(R u18 Z898 18),(R u34 Z1906 34),Z2773,Z4032⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z1230 u84 84) u86 86) u96 96),(R u98 Z2161 98),Z3112⟩,⟨(R u65 Z440 65),Z1395,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3703⟩,⟨(R u45 Z637 45),(R u34 (R Z1729 u2 2) 34),Z2630,Z3945⟩,⟨(R Z964 u84 84),(R u98 Z1949 98),Z2878,Z4054⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1268,(R u111 Z2203 111),Z3220⟩,⟨Z501,(R (R Z1441 u84 84) u96 96),Z2355,Z3817⟩,⟨Z706,(R (R Z1794 u97 97) u103 103),Z2673,Z3985⟩,⟨Z1038,(R u39 Z2017 39),Z2921,(R Z4076 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u45 Z2070 45),Z2977⟩,⟨Z353,(R u18 Z1308 18),Z2242,Z3488⟩,⟨Z548,Z1503,(R u111 Z2462 111),Z3910⟩,⟨(R (R Z827 u79 79) u96 96),Z1850,(R (R Z2748 u119 119) u125 125),Z4016⟩⟩,⟨⟨⟨Z176,Z4157,Z176,Z176⟩,Z1190,(R u34 Z2128 34),(R Z3016 u114 114)⟩,⟨Z404,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2267,Z3602⟩,⟨Z615,(R (R Z1552 u86 86) u96 96),(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨Z917,(R u34 Z1917 34),Z2781,Z4036⟩⟩,⟨⟨(R u65 Z231 65),Z1242,Z2172,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u65 Z447 65),Z1403,(R u45 Z2331 45),Z3765⟩,⟨(R (R Z666 u79 79) u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2643 u119 119),Z3952⟩,⟨(R u18 Z971 18),(R u39 Z1962 39),(R (R (R Z2884 u55 55) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u15 Z305 15),Z1277,(R Z2220 u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z513 15),Z1452,Z2370,Z3848⟩,⟨Z717,(R u34 Z1801 34),Z2690,Z3995⟩,⟨Z1046,Z2025,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,Z2052,Z2958⟩,⟨(R u15 Z314 15),Z1286,Z2228,Z3319⟩,⟨Z522,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2377 u109 109),Z3895⟩,⟨Z723,(R u34 Z1814 34),Z2700,Z4005⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4140,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2088,Z2992⟩,⟨Z383,(R u82 Z1325 82),Z2253,Z3496⟩,⟨(R Z561 u79 79),Z1513,(R u111 Z2470 111),Z3916⟩,⟨(R u18 (R u1 Z840 1) 18),(R u45 (R u39 Z1867 39) 45),Z2755,Z4023⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4162,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1199,(R u98 Z2148 98),Z3087⟩,⟨(R u1 Z420 1),Z1375,Z2275,Z3637⟩,⟨(R u45 (R u15 Z622 15) 45),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z2597,Z3937⟩,⟨Z935,(R u98 Z1936 98),(R (R Z2802 u86 86) u114 114),Z4045⟩⟩,⟨⟨(R u65 Z239 65),Z1256,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3195⟩,⟨(R Z483 u2 2),Z1412,(R u45 Z2337 45),Z3794⟩,⟨Z681,(R u39 Z1763 39),Z2653,Z3958⟩,⟨(R u18 Z983 18),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R Z2906 u119 119) u128 128),(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4118,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1077 18),Z2056,(R (R Z2964 u123 123) u125 125)⟩,⟨(R u39 (R u15 Z318 15) 39),(R u18 Z1293 18),Z2232,Z3327⟩,⟨(R u15 Z530 15),(R (R Z1495 u95 95) u125 125),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3900⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1829 98),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4009⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4147,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z2998⟩,⟨Z391,(R u82 Z1332 82),Z2257,Z3521⟩,⟨Z575,Z1525,Z2511,Z3921⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2762,Z4029⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4166,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1208,(R u98 Z2157 98),(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R u45 Z2294 45),Z3644⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3942⟩,⟨Z961,(R u98 Z1943 98),Z2871,Z4049⟩⟩,⟨⟨(R Z270 u2 2),Z1264,Z2198,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨Z491,Z1424,Z2343,Z3810⟩,⟨Z701,Z1780,Z2664,Z3982⟩,⟨Z1027,(R u39 Z2014 39),(R Z2911 u128 128),(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1089 18),Z2064,Z2969⟩,⟨Z332,(R u18 Z1303 18),Z2239,Z3415⟩,⟨Z542,Z1500,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3904⟩,⟨Z816,(R u98 Z1839 98),Z2733,Z4013⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,Z1182,(R u34 Z2119 34),Z3007⟩,⟨Z401,Z1344,Z2262,Z3553⟩,⟨Z612,Z1545,(R (R Z2537 u97 97) u114 114),(R Z3925 u96 96)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z2776,Z4033⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z1234 u84 84) u86 86) u96 96),(R u98 Z2163 98),Z3113⟩,⟨(R u65 Z441 65),Z1399,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3726⟩,⟨(R u45 Z638 45),(R u98 Z1735 98),Z2636,(R Z3946 u96 96)⟩,⟨(R Z965 u84 84),(R u98 Z1950 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4056⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1271,(R u111 Z2207 111),Z3221⟩,⟨Z504,(R (R Z1442 u84 84) u96 96),Z2367,Z3823⟩,⟨Z707,(R (R Z1795 u97 97) u103 103),Z2678,Z3986⟩,⟨Z1039,(R u39 Z2019 39),Z2932,(R Z4077 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1130,(R u45 Z2076 45),Z2978⟩,⟨Z356,(R u82 Z1316 82),Z2243,Z3489⟩,⟨Z554,Z1504,(R u111 Z2463 111),Z3912⟩,⟨(R (R Z828 u79 79) u96 96),Z1852,(R (R Z2750 u119 119) u125 125),Z4017⟩⟩,⟨⟨⟨Z185,Z4158,Z185,Z185⟩,Z1191,(R u34 Z2131 34),(R Z3017 u114 114)⟩,⟨Z405,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2268,Z3613⟩,⟨Z616,Z1617,(R u34 (R u18 Z2557 18) 34),Z3932⟩,⟨Z922,(R u34 Z1922 34),Z2782,Z4039⟩⟩,⟨⟨(R u65 Z232 65),Z1247,Z2174,(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z449 65),Z1404,(R u45 Z2332 45),Z3771⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,(R (R Z2645 u119 119) u123 123),Z3953⟩,⟨(R u18 Z972 18),(R u39 Z1965 39),Z2897,Z4061⟩⟩,⟨⟨(R u39 Z307 39),Z1280,Z2223,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u15 Z517 15),Z1453,Z2371,Z3849⟩,⟨Z718,(R u34 Z1802 34),(R Z2694 u114 114),Z3996⟩,⟨Z1048,Z2028,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
