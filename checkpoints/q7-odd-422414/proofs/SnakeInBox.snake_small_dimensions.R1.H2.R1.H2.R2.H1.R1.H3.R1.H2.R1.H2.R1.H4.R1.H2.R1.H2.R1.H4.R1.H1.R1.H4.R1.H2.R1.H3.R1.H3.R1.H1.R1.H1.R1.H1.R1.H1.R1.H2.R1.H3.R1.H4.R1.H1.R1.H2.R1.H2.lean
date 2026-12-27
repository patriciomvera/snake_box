import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2563694 : Store4 := (node (node (node (node (node (lf 155655) (lf 97318457409704) (lf 118211594469526) (lf 3342667)) (node (lf 117108525703317) (lf 66524279021593) (lf 106993846205060452603936802) (lf 3416479)) (node (lf 52229017165847) (lf 13490512009) (lf 7047094321) (lf 13825064990)) (node (lf 15637881001) (lf 114912858316945) (lf 3359007) (lf 15369617486))) (node (node (lf 1663117) (lf 133603213615283) (lf 51133398278171) (lf 3359067)) (node (lf 12215058583) (lf 103916399599773) (lf 1892455) (lf 100065222246416)) (node (lf 2214830097) (lf 129207314784459) (lf 134156727894226) (lf 15435874339)) (node (lf 12550791339) (lf 102158438002440724053245970) (lf 3211559) (lf 133055537627226))) (node (node (lf 43432789811215) (lf 12685058197) (lf 1810525) (lf 3506535)) (node (lf 7969822190145161576584) (lf 1679561) (lf 1908841) (lf 100065759117336)) (node (lf 1876141) (lf 15906480331) (lf 134705476960436) (lf 102266795671606)) (node (lf 1433647) (lf 7852433429) (lf 3326259) (lf 1433647))) (node (node (lf 114908697059465) (lf 101167352135830) (lf 6376087631) (lf 3424627)) (node (lf 51129505521691) (lf 127007486189767) (lf 130307900137643) (lf 102265050841116)) (node (lf 127005875314855) (lf 12322848423588720623630) (lf 3187075) (lf 15369453626)) (node (lf 96218677297294) (lf 52232775720983) (lf 3440961) (lf 96218677297294)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 66526426882073) (lf 3490127)) (node (lf 30238650343447) (lf 101716906541208) (lf 128658297356515) (lf 3359103)) (node (lf 10551960966121102983182) (lf 15638143177) (lf 202317119488048) (lf 1875998)) (node (lf 58827026571307) (lf 14027432081) (lf 3490079) (lf 13825409102))) (node (node (lf 1400987) (lf 133053390684339) (lf 12765570287955625000986) (lf 3244381)) (node (lf 48930482233367) (lf 103915929829532) (lf 1612345848116297766) (lf 117657408552976)) (node (lf 10805813401) (lf 14698537163) (lf 1099011914909499570) (lf 100067235512366)) (node (lf 1417261) (lf 133605361361107) (lf 3244331) (lf 15704342629))) (node (node (lf 43433863667727) (lf 31339772796967) (lf 6241820701) (lf 3391851)) (node (lf 50029859676187) (lf 1876181) (lf 8121032745) (lf 117657945423896)) (node (lf 30239724216359) (lf 15906611405) (lf 66527500640313) (lf 119858981978166)) (node (lf 25841409253391) (lf 14295916693) (lf 3473719) (lf 25841409253391))) (node (node (lf 7674566190327676371080) (lf 3825655861) (lf 6375989279) (lf 3342709)) (node (lf 121506572181645) (lf 126457663258823) (lf 129758144315562) (lf 119857237147676)) (node (lf 126456052383911) (lf 114912858267791) (lf 3293443) (lf 12483231802)) (node (lf 3288719401) (lf 47834326425623) (lf 3547567) (lf 3288719401)))) (node (node (node (lf 92919001391241) (lf 63225878470707) (lf 14564384969) (lf 3342675)) (node (lf 47830836371475) (lf 172627285327898) (lf 827491) (lf 3473791)) (node (lf 18144022470681) (lf 58829979623499) (lf 64329148424243) (lf 983070)) (node (lf 10994736874783114616866) (lf 50033618231379) (lf 3293473) (lf 126458199326806))) (node (node (lf 10537279629) (lf 7852204085) (lf 121510733373595) (lf 3514795)) (node (lf 119307280507017) (lf 21475229728) (lf 128108608413863) (lf 126453501706256)) (node (lf 352291) (lf 5436448843) (lf 66528306159669) (lf 117659421818926)) (node (lf 11879686315) (lf 133055538430163) (lf 3408175) (lf 983141))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 14832853197) (lf 3375473)) (node (lf 50029859659795) (lf 56630151028807) (lf 1925227) (lf 126454038577176)) (node (lf 56628540203047) (lf 1695823) (lf 1693419987324829752) (lf 128655075131446)) (node (lf 1360112928808026126) (lf 14832803989) (lf 3391803) (lf 1360112928808026126))) (node (node (lf 7674638256168252833928) (lf 8120639543) (lf 1810641) (lf 3424633)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 893035) (lf 128653330300956)) (node (lf 11879653543) (lf 114363102445710) (lf 3449251) (lf 1876035)) (node (lf 3288719377) (lf 12617996332616565440534) (lf 3260741) (lf 3288719377)))) (node (node (node (lf 109962438312073) (lf 92487031301390908245950482) (lf 1794139) (lf 3490135)) (node (lf 47832447049751) (lf 103366643826842) (lf 1876195) (lf 85771570872336)) (node (lf 2214846489) (lf 12175328519691929477186) (lf 1666395090623021106) (lf 13825064995)) (node (lf 129204361732267) (lf 50033618214931) (lf 3227941) (lf 14630559834))) (node (node (lf 112710479126669) (lf 16443154611) (lf 120960977617050) (lf 3359079)) (node (lf 6789122479188201341064) (lf 680003) (lf 1044962122311188646) (lf 85772107743256)) (node (lf 1417385) (lf 7315529805) (lf 112434528969722038816768052) (lf 126455514972206)) (node (lf 15906250925) (lf 6241820755) (lf 3522863) (lf 15436021862))) (node (node (lf 44533509398543) (lf 101717107859607) (lf 14832803997) (lf 3482023)) (node (lf 120409073885339) (lf 56630151012359) (lf 1630362445917470762) (lf 10469228572)) (node (lf 88859811084653856798556166) (lf 44535523106831) (lf 25502318684) (lf 113262180548666)) (node (lf 96768768688294) (lf 52232775721043) (lf 3522875) (lf 96768768688294))) (node (node (lf 3422773267) (lf 8120639541) (lf 1712289) (lf 3187075)) (node (lf 18144022454295) (lf 7047159881) (lf 130307833233580) (lf 11677319198)) (node (lf 12416589993) (lf 5436465225) (lf 3383707) (lf 983107)) (node (lf 401449) (lf 118211661586583) (lf 3211591) (lf 401449))))) (node (node (node (node (lf 1161964990027153414) (lf 97318457376912) (lf 1777753) (lf 3359055)) (node (lf 116560313385109) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3441021)) (node (lf 52229017165839) (lf 14564335817) (lf 202317388120144) (lf 14362001438)) (node (lf 15637749897) (lf 14027448521) (lf 3408159) (lf 126457662455886))) (node (node (lf 1269903) (lf 133603213631667) (lf 52232909905995) (lf 3391835)) (node (lf 14362542231) (lf 103916332548268) (lf 57731273482311) (lf 102264245534736)) (node (lf 2214797329) (lf 14698520779) (lf 134156727894194) (lf 15704342563)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 3309863) (lf 14630715482))) (node (node (lf 43433863553039) (lf 16443220149) (lf 6241869909) (lf 3539303)) (node (lf 7969822190145161560200) (lf 1745097) (lf 8121032807) (lf 102264782405656)) (node (lf 1876149) (lf 14832771277) (lf 66528306077785) (lf 12214362166)) (node (lf 26941189349415) (lf 14564368595) (lf 3359031) (lf 26941189349415))) (node (node (lf 114908697043081) (lf 101167352037526) (lf 6376087583) (lf 3473779)) (node (lf 10478164982626875818004) (lf 127008023060679) (lf 129207851638955) (lf 10469531676)) (node (lf 127005875364007) (lf 12322848423588720590862) (lf 3195139) (lf 126456320278586)) (node (lf 1450033) (lf 48934106488855) (lf 3473729) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 12691760790363645214744) (lf 3244369)) (node (lf 47830836387863) (lf 1531963) (lf 133056343867619) (lf 3383707)) (node (lf 10551960966121102950414) (lf 15638012041) (lf 1990771) (lf 15435874334)) (node (lf 58827831877675) (lf 14027399313) (lf 3522847) (lf 119861129461846))) (node (node (lf 1663131) (lf 1482805) (lf 12765570287955624935450) (lf 3293533)) (node (lf 48932092911641) (lf 3825606689) (lf 1612345848116068390) (lf 119856431841296)) (node (lf 10805813393) (lf 15772278987) (lf 133605831098546) (lf 102266258800686)) (node (lf 3288703019) (lf 133605361377491) (lf 3309867) (lf 15705350250))) (node (node (lf 9961593105863934074886) (lf 31339772796951) (lf 6241755165) (lf 3457387)) (node (lf 50029725442067) (lf 125358554317000) (lf 108807751456828358694338600) (lf 119856968712216)) (node (lf 56628003282983) (lf 14832738445) (lf 1693419988130267224) (lf 12214640694)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3506487) (lf 1360113478899417126))) (node (node (lf 7674638247921714299016) (lf 66524279136309) (lf 14832836817) (lf 3252619)) (node (lf 121508719730837) (lf 126458200129735) (lf 1062978719843958954) (lf 10469810204)) (node (lf 1384489) (lf 114363102478534) (lf 3326211) (lf 13825065027)) (node (lf 3288719401) (lf 12617996333166656897094) (lf 3178821) (lf 3288719401)))) (node (node (node (lf 110511187435657) (lf 63225610002451) (lf 14564384921) (lf 3359063)) (node (lf 47832446984211) (lf 1414162721943142426) (lf 860261) (lf 3506559)) (node (lf 18144022470673) (lf 58829979639883) (lf 1666395641519816786) (lf 11677319203)) (node (lf 10994736881380184383522) (lf 63227757764691) (lf 3326241) (lf 128657222615126))) (node (node (lf 11611021453) (lf 12416622771) (lf 120410684874907) (lf 3162467)) (node (lf 119307280490633) (lf 175925618933792) (lf 127008828350631) (lf 128652524994576)) (node (lf 417827) (lf 6241755211) (lf 7852679253) (lf 119858445107246)) (node (lf 12684992683) (lf 133055538446547) (lf 3440943) (lf 1876088))) (node (node (lf 13892968591) (lf 1396146124410372118) (lf 14832853149) (lf 3408241)) (node (lf 50031738740763) (lf 56630687899719) (lf 59930565173323) (lf 128653061865496)) (node (lf 56628003266567) (lf 44535523139655) (lf 7852630109) (lf 133053121708086)) (node (lf 97318524510375) (lf 16443416725) (lf 3440955) (lf 97318524510375))) (node (node (lf 1812127763) (lf 66524279136297) (lf 1810593) (lf 3449251)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 7315742797) (lf 133051376877596)) (node (lf 12416524455) (lf 113813011087502) (lf 3482023) (lf 15435874371)) (node (lf 3288702993) (lf 119311441748167) (lf 3293509) (lf 3288702993)))) (node (node (node (lf 1171597) (lf 92487031319405306755432466) (lf 52233044189267) (lf 3539287)) (node (lf 47832446984199) (lf 103366643761306) (lf 1908965) (lf 9663922192)) (node (lf 2214846481) (lf 120410416455883) (lf 134706483716275) (lf 14362001443)) (node (lf 12550774955) (lf 63227757748243) (lf 3309861) (lf 15369715802))) (node (node (lf 1171471) (lf 12685090997) (lf 120960977551514) (lf 3408231)) (node (lf 7969714099905612644488) (lf 811075) (lf 1044962122311188646) (lf 10200793112)) (node (lf 1482921) (lf 7315628109) (lf 134706483601589) (lf 128654538260526)) (node (lf 15906349229) (lf 6241853525) (lf 3162419) (lf 133056611369066))) (node (node (lf 79724190736521) (lf 100617327796375) (lf 14832738461) (lf 3539313)) (node (lf 14698373275) (lf 98530627489893313900199942) (lf 1630362445917274154) (lf 10469269532)) (node (lf 88859811120682653817520134) (lf 43435743043599) (lf 25502253148) (lf 117660227125306)) (node (lf 792729753094504590) (lf 48934106587207) (lf 3350935) (lf 792729753094504590))) (node (node (lf 5570256915) (lf 3825541145) (lf 120960776274080) (lf 3219847)) (node (lf 18144022454287) (lf 14027399367) (lf 130307430383788) (lf 12214255646)) (node (lf 11879653513) (lf 5436465169) (lf 3244303) (lf 117661569302606)) (node (lf 401425) (lf 118761685926086) (lf 3342663) (lf 401425))))) (node (node (node (node (lf 1543626759) (lf 97318323159184) (lf 66526426882133) (lf 3408207)) (node (lf 116560313417877) (lf 101717107875993) (lf 106994141370980030466244642) (lf 3473789)) (node (lf 17044242358287) (lf 15638077641) (lf 202317388120112) (lf 14630469662)) (node (lf 1400875) (lf 114912858284177) (lf 3440927) (lf 128656685744206))) (node (node (lf 1400975) (lf 102266796671155) (lf 50033349713947) (lf 3473755)) (node (lf 14362787991) (lf 103916332548252) (lf 57731273252903) (lf 9664225296)) (node (lf 10625473221738958618640) (lf 15772262603) (lf 134156727763122) (lf 16241279011)) (node (lf 15772016811) (lf 120410953392339) (lf 3326247) (lf 15435874405))) (node (node (lf 25840603750407) (lf 9002857885867424759956) (lf 6241869901) (lf 3342697)) (node (lf 1269787) (lf 1876169) (lf 7047274569) (lf 10201096216)) (node (lf 125356406571176) (lf 15906513101) (lf 66528306077753) (lf 113261912113206)) (node (lf 26941189349391) (lf 14832804051) (lf 3408183) (lf 26941189349391))) (node (node (lf 114910844559497) (lf 100617260679318) (lf 6376054863) (lf 3539315)) (node (lf 103914386186389) (lf 127008023109831) (lf 129758144512202) (lf 113260167282716)) (node (lf 100067236446375) (lf 12322848423038629232654) (lf 3227907) (lf 128655343566906)) (node (lf 3288719405) (lf 52232641470535) (lf 3506497) (lf 3288719405)))) (node (node (node (lf 4764917767) (lf 63225878454323) (lf 14564384981) (lf 3293521)) (node (lf 47832447000599) (lf 172627285393450) (lf 133056612303075) (lf 3408255)) (node (lf 10551960965571011592206) (lf 1663051) (lf 64329148555347) (lf 15704342558)) (node (lf 58827831894059) (lf 941365585509941392) (lf 3178785) (lf 14362124374))) (node (node (lf 1663147) (lf 3825639475) (lf 12765570287405265141786) (lf 3342685)) (node (lf 101715094462613) (lf 21475295280) (lf 1612345298024710182) (lf 9664503824)) (node (lf 10805780625) (lf 15772377291) (lf 2007157) (lf 11677491246)) (node (lf 7315234859) (lf 119861130461395) (lf 3326251) (lf 16241279077))) (node (node (lf 11745239183) (lf 1396146674501828646) (lf 12839352759550854397980) (lf 3539307)) (node (lf 50031738724379) (lf 1630279) (lf 1049465172316979368) (lf 10201374744)) (node (lf 56628540153895) (lf 15906480269) (lf 1693419988130267192) (lf 15369420854)) (node (lf 1360113478899417102) (lf 16443449557) (lf 3522871) (lf 1360113478899417102))) (node (node (lf 7674638256168252850316) (lf 3825655849) (lf 1810649) (lf 3375481)) (node (lf 6936696433977169445004) (lf 1646665) (lf 129207784521898) (lf 15369207836)) (node (lf 3825606697) (lf 936862535504150670) (lf 3350935) (lf 14362001475)) (node (lf 3288719377) (lf 12617996333166656897046) (lf 3195205) (lf 3288719377)))) (node (node (node (lf 110512261243017) (lf 63225878437907) (lf 14564368537) (lf 3408215)) (node (lf 30238650327047) (lf 102816351084699) (lf 893029) (lf 3539327)) (node (lf 2214846493) (lf 12175256455500821782594) (lf 1666395641519816754) (lf 12214255651)) (node (lf 102816082665643) (lf 63228026200147) (lf 3178789) (lf 133055269191766))) (node (node (lf 13758505101) (lf 12685058227) (lf 120960977617098) (lf 3309923)) (node (lf 119309428007061) (lf 581699) (lf 127558852821190) (lf 133050571571216)) (node (lf 811043) (lf 7315497035) (lf 8121131093) (lf 11677769774)) (node (lf 15906218155) (lf 1744981) (lf 3457327) (lf 128658296356966))) (node (node (lf 1187857) (lf 101717107957927) (lf 121510733455517) (lf 3441009)) (node (lf 12550643867) (lf 56630687948871) (lf 58830516477995) (lf 133051108442136)) (node (lf 56628540137479) (lf 52232238784587) (lf 208914994790492) (lf 12214796342)) (node (lf 97318524477583) (lf 9003002018649834406036) (lf 3473723) (lf 97318524477583))) (node (node (lf 3422740499) (lf 66524279136281) (lf 1777873) (lf 3473785)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 893005) (lf 10469965852)) (node (lf 11342766217) (lf 1712209) (lf 3514795) (lf 15704342595)) (node (lf 401453) (lf 119311441748119) (lf 3342661) (lf 401453)))) (node (node (node (lf 1269901) (lf 102816619602099) (lf 52233044189259) (lf 3178841)) (node (lf 84023517546404981246148614) (lf 102816283967642) (lf 1941733) (lf 9663963152)) (node (lf 18143888220177) (lf 129206509478091) (lf 134706483585203) (lf 14630469667)) (node (lf 129205167038635) (lf 63228026183699) (lf 3326245) (lf 126458467762266))) (node (node (lf 43431850270727) (lf 12416622741) (lf 990912328639266970) (lf 3424615)) (node (lf 7969822190145161576596) (lf 630857) (lf 127558852591782) (lf 10200834072)) (node (lf 1876137) (lf 14027432139) (lf 134706416615636) (lf 133052584837166)) (node (lf 15906218125) (lf 7852466261) (lf 3277107) (lf 15704457322))) (node (node (lf 114908697059469) (lf 828762948696850582) (lf 995415378645057692) (lf 3359091)) (node (lf 119859250954395) (lf 98531217785703672605851654) (lf 1630361895557480490) (lf 95667980976156)) (node (lf 100617059377319) (lf 52232104534031) (lf 3129438) (lf 119859250413626)) (node (lf 96768768688270) (lf 48934106587159) (lf 3375425) (lf 96768768688270))) (node (node (lf 5570453523) (lf 8120639529) (lf 1859683) (lf 3375485)) (node (lf 52229017165851) (lf 14564270279) (lf 7315726385) (lf 12482723870)) (node (lf 15637815465) (lf 12396576851988690042896) (lf 3211543) (lf 119860592590926)) (node (lf 97318524526737) (lf 118761685926038) (lf 3162443) (lf 97318524526737))))) (node (node (node (node (lf 2617368583) (lf 1466419) (lf 66526426882121) (lf 3457359)) (node (lf 1237015) (lf 101717040857256) (lf 133606435250403) (lf 3539325)) (node (lf 10551960966121102983190) (lf 14027399305) (lf 202317387923504) (lf 827422)) (node (lf 32438747504683) (lf 14027448465) (lf 3473695) (lf 133054732320846))) (node (node (lf 1663119) (lf 133053122248883) (lf 12765570287955625001034) (lf 3490139)) (node (lf 1253401) (lf 103916332482716) (lf 1612345848116297798) (lf 113259361976336)) (node (lf 88521223381137) (lf 129207314800843) (lf 1099011914909499570) (lf 983075)) (node (lf 15772115115) (lf 133605092925651) (lf 3162411) (lf 15436914790))) (node (node (lf 43432789794823) (lf 1499191) (lf 6241869853) (lf 3359083)) (node (lf 32437673631771) (lf 1745101) (lf 8121032777) (lf 113259898847256)) (node (lf 1368103) (lf 14027432077) (lf 66528305946681) (lf 117659958689846)) (node (lf 26941189316623) (lf 16443416787) (lf 3424567) (lf 26941189316623))) (node (node (lf 6493974569610265067656) (lf 1515577) (lf 6376054815) (lf 3309941)) (node (lf 121508719730843) (lf 117661570236615) (lf 129758144512170) (lf 117658213859356)) (node (lf 126455515512999) (lf 114912858300615) (lf 3260675) (lf 133053390143546)) (node (lf 3288719405) (lf 52232641470487) (lf 3522881) (lf 3288719405)))) (node (node (node (lf 4765048839) (lf 32439284424723) (lf 119311441764505) (lf 3277139)) (node (lf 30238650327059) (lf 172627285393434) (lf 1876069) (lf 3441023)) (node (lf 1318945) (lf 50033081294923) (lf 64329148555315) (lf 16241279006)) (node (lf 10994520702001000833058) (lf 1728595) (lf 3244321) (lf 15369683030))) (node (node (lf 909820593553129612) (lf 7852171315) (lf 121510733439179) (lf 3318163)) (node (lf 119307280507029) (lf 21475295264) (lf 128108608643271) (lf 15369109520)) (node (lf 319523) (lf 1679437) (lf 8121131123) (lf 113261375242286)) (node (lf 7315267629) (lf 133055269994707) (lf 3359023) (lf 16242221170))) (node (node (lf 13892722831) (lf 1396146674501828630) (lf 14832853205) (lf 3285391)) (node (lf 32437673615379) (lf 47834058006599) (lf 128108407095464) (lf 15369175064)) (node (lf 30239724199943) (lf 8707854109071898132620) (lf 1693419988130136120) (lf 126456051843126)) (node (lf 1360113478899384334) (lf 16443482325) (lf 3359035) (lf 1360113478899384334))) (node (node (lf 7674638256168252850312) (lf 3825655833) (lf 14832836769) (lf 3408249)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 1941613) (lf 126454307012636)) (node (lf 7046897705) (lf 114363102478478) (lf 3416479) (lf 14630469699)) (node (lf 401455) (lf 12617996333166656798742) (lf 3227973) (lf 401455)))) (node (node (node (lf 109962438246537) (lf 92484965266054652776169490) (lf 14564270233) (lf 3424599)) (node (lf 47830836371463) (lf 103366643826858) (lf 958565) (lf 83572547584016)) (node (lf 18144022437905) (lf 12175328513094859710530) (lf 1666395641519685682) (lf 12482723875)) (node (lf 11745468587) (lf 63228026216531) (lf 3195173) (lf 14362280022))) (node (node (lf 95118293082253) (lf 12148170901) (lf 990912328639266970) (lf 3342691)) (node (lf 119309428007049) (lf 614467) (lf 127558852821158) (lf 9664659472)) (node (lf 10773348927599370633250) (lf 6241787981) (lf 8121131061) (lf 15369355310)) (node (lf 12685025453) (lf 5973385299) (lf 3506479) (lf 133056342933606))) (node (node (lf 44532435656719) (lf 101717107957911) (lf 121510733389981) (lf 3457393)) (node (lf 14698127515) (lf 47834057990151) (lf 1630362445917470794) (lf 10201530392)) (node (lf 88858040197222780681601030) (lf 52232238784583) (lf 25502318700) (lf 12482797626)) (node (lf 792729753094504590) (lf 1761367) (lf 3506491) (lf 792729753094504590))) (node (node (lf 5570224147) (lf 3825639449) (lf 1777825) (lf 3539321)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 892973) (lf 286750)) (node (lf 15637749927) (lf 5436465229) (lf 3547567) (lf 16241279043)) (node (lf 3288670225) (lf 119311441649815) (lf 3162439) (lf 3288670225)))) (node (node (node (lf 1400973) (lf 133602945179827) (lf 51133398278219) (lf 3342681)) (node (lf 118209782161559) (lf 103916399665309) (lf 2007269) (lf 95667175669776)) (node (lf 2214830105) (lf 13893214411) (lf 133605898215603) (lf 1876003)) (node (lf 15772000427) (lf 102157552558725185994768402) (lf 3162407) (lf 128657491050586))) (node (node (lf 25840603766799) (lf 16443187381) (lf 120410617757850) (lf 3457383)) (node (lf 7969822186296669536392) (lf 11953940565911115726914) (lf 127008761233574) (lf 95667712540696)) (node (lf 1482925) (lf 14832738507) (lf 134706416615604) (lf 11677925422)) (node (lf 8707709976289488486540) (lf 7852499029) (lf 3309875) (lf 16241328242))) (node (node (lf 97316511015049) (lf 101167352135846) (lf 6376087639) (lf 3391859)) (node (lf 1286173) (lf 118211393167559) (lf 130307900334283) (lf 100066027552796)) (node (lf 127005338443943) (lf 12322848423588720623686) (lf 3162371) (lf 12483076154)) (node (lf 96768768655502) (lf 52232775721031) (lf 3408193) (lf 96768768655502))) (node (node (lf 99516339658901) (lf 8120639513) (lf 63229100089443) (lf 3391869)) (node (lf 18144022421519) (lf 15638012103) (lf 7315529777) (lf 548894)) (node (lf 12416524425) (lf 14027448525) (lf 3375389) (lf 13825253454)) (node (lf 97318524493969) (lf 118761685827734) (lf 3293515) (lf 97318524493969))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a3e0c3ab07f5 0x129a3e1c1fb03de 0xff23e2c2b50576 0x12a228ec2610a3a) (w 0xb2a3e3c12f026a 0xbec1b747c98606 0x1f0c28447cb86e6 0x1f3e01f81cc8f9b)) (q (w 0x16023e8c68b0c71 0x1f4e2ee85818d16 0x17722d9c6730b65 0x1f4c15847d58d16) (w 0x1f6606981068faf 0x1443edc38106dd 0x179e2bb85e68fbb 0x162415985750bc9))) (q (q (w 0x1f8633986708fbf 0x19cc32a47e38bc2 0x121c25a46718ce2 0x1f9e34585ae8fcb) (w 0x1d8a3f4c4c30a95 0x15723f5c79d01a6 0x1fbe2ba87ed8d26 0x1fce08587f18b12)) (q (w 0x1fd62bc86890ab9 0x1a2c33647f78cda 0x1fee34586888ff3 0x129c3fec7d10cd9) (w 0x173a3ffc4c30fd2 0x18bc2cd45cf8d16 0x200615f81370be6 0xaca401c7f70a9d)))) (q (q (q (w 0x18fa402c54f0fc6 0x202625688078ae6 0x1fa2405c17304c1 0x1fec336480d8fee) (w 0x2046336854c901f 0x170a2d7c7d50b5d 0xc9c21a47f98ff2 0x20563fb854c9027)) (q (w 0x133a40bc26704c1 0xeac21a481982ee 0x1f2619e87c89037 0x1a2c328481d86e2) (w 0x15742848689103f 0xe1416548218986 0x1f2c17543818702 0x15dc2c5438586e6))) (q (q (w 0x208e0c284e68b17 0x72a412c1a303c1 0x88c130482782a2 0x20ae3f386509053) (w 0xaca416c223052d 0x15dc34a482f83de 0x19642c348318aba 0xb341f548338b6a)) (q (w 0x1be40d186fc906b 0x20e60438260906f 0x20ee256814704c9 0x15c441ec68f0ab9) (w 0x34c084483f8c7a 0x6c10181be9083 0x6fe0128053009e 0x512101c81d06e5))))) (q (q (q (q (w 0x8c21d41bf837e 0x97a40ec32906e6 0x58425e88438302 0x1f3626187cc908b) (w 0x1422423c18d0399 0xe1c1b845498a92 0x16ee33c85ba9093 0x212e09b82190b2a)) (q (w 0x1502426c2710499 0x14dc2ab423f847e 0x7ac2648504909f 0xbec18183fe90a3) (w 0x214e40f86388607 0x19c428248558a06 0x215e27884c30aa2 0x21660ee802709d1))) (q (q (w 0x216e2bc85dd055d 0x1f2242ec5cf0bb9 0x19ac2f747c98786 0x113415f862910bf) (w 0x21860b184b68c53 0x218e15887d30215 0x181a432c5790cf9 0x18c430448678cb2)) (q (w 0x171a2dbc5b70c13 0x1a042ef45718ae2 0x21ae15888698cfe 0x1882436c45f0e09) (w 0x1a042e8486f8d16 0x1d72439c58310e3 0x17d243ac0d501ae 0xe0c16548778ada)))) (q (q (q (w 0x21ee172836a90f3 0x173243cc45110f1 0x15cc2da48319062 0x21fe3f3867c90fb) (w 0x1dea440c37f0595 0x1c0a441c70108ce 0x220c442c46908ca 0x170e34585c29107)) (q (w 0xac2443c7e30a9d 0x170c2ee48898bce 0x2236103828e9117 0x185a2e5c5750b95) (w 0x16162c286178ce6 0x94a447c68b0c25 0x1a422e5c5890b96 0x16d62ae85b50cb2))) (q (q (w 0x15dc2dc4891839e 0x65e0cb81dc8b73 0x224e3a382710f2d 0x19fa44ac16304c9) (w 0x15d42c448978d02 0x16263ea86128aeb 0xafa44cc78f0289 0x15b42ce489b8bd6)) (q (w 0x14c0f0456d826e 0x95401181e08b3b 0x9560ca829b052e 0x148a44ec3290875) (w 0x228624c889f893e 0x228e14c8029052d 0x139a452c1a309d1 0x1a2c30148a7890e)))))) (q (q (q (q (q (w 0x22ae34086229153 0x121c29546158c2a 0x22be4338586915b 0x1cc22d9c5b30b8d) (w 0xdaa2e3c6f908ce 0x22ce1b888b1804e 0x22d638484670f1d 0x22de39784690df1)) (q (w 0x1e2a436c86d0e05 0x21b6436846708c6 0x12f245cc3290869 0x58c0f048bb82c6) (w 0x22fe1cb879c917b 0x157415887d50d11 0x1c4423187a28fab 0x230e26184aa9183))) (q (q (w 0x231638884690f11 0x231e38884670f2d 0x1c323efc7df0215 0x232e38788c988fe) (w 0x1482466c2370109 0x772467c499093e 0x234e02988d18342 0x20ce0e788330215)) (q (w 0x1d8c38580c70ddd 0x1a4e318869291ab 0x123246bc5730cad 0x13ea46cc02b09d2) (w 0x191a46dc49d068a 0x237e33688dd8d16 0x1412470c18d0521 0x19cc33048e39056)))) (q (q (q (w 0x7c01280668cc3 0x191e40f864691cb 0x1774473c68b0cb9 0x4e409f828691d3) (w 0x23b643482ae91d7 0x5443ce48ef8ab2 0x237433e48f18e92 0x194247ac4d711e7)) (q (w 0x1a042e248f791ce 0x219432e48f98cbe 0x23ee336855090cb 0x23f6119823b0531) (w 0x155447fc8970cdd 0x217414749018a9a 0x742482c2af1207 0x19e42af49078b66))) (q (q (w 0x4dc00185951213 0x1c42486c1891217 0x1a0432f490f8a5e 0x244e473866c9223) (w 0x17142a783e1049d 0x197c2bc856f0cda 0x1fe42a7456f8cba 0x145c1f383d9049e)) (q (w 0x51c25643e78ade 0x197c340863a8adf 0x197e13887bc8b8b 0x24560e685af0561) (w 0x9760a3820704b9 0x157e2b0855f0005 0x145a2b0c8970ca5 0x1a042d849178a5e))))) (q (q (q (q (w 0x1b5a48cc5d10b63 0xa4248dc26f04e2 0x63439f491d90ba 0x9c4394491f8ed2) (w 0x248e27884d69243 0x15622bbc5770bb1 0x54425649258a5e 0x122e24c848a924f)) (q (w 0x1722494c5cf0cf9 0xac276492b8ae6 0x9c276492d8052 0x14bc1f3492f804a) (w 0x130c47d43e78422 0x24c6261855091f7 0x178a301c81f0c05 0xacc2b9c6570ae6))) (q (q (w 0x1462499c507103f 0x238c0e649358422 0xabc445824e926f 0x192e32c864a9117) (w 0x6dc0ee49398baa 0x5c40ee493b8366 0x24ae495863e927b 0x192249fc211051d)) (q (w 0x24e426c49418d02 0x15dc14649398522 0x20ae41581cc9287 0x192225cc1470971) (w 0x19e42fe45b18b62 0x17f615f83150bd6 0x156a324c44f10f1 0x1034165487989e2)))) (q (q (q (w 0x251620083fd05be 0x10041fe82fd05d1 0x104416f83fe928f 0x252e1d5843e9293) (w 0x18f24a6c4f10a0d 0x238c0e7494f8ce6 0x202e405816691c7 0x10ea4a8c2e506e5)) (q (w 0x8c1b7495388a2 0x255e22882ca92ab 0xb2a4acc4510869 0xc0c1fe895b8796) (w 0xbf41fe495d8686 0x258619f843892bf 0xffa4b1c13f0409 0x104416547c98f92))) (q (q (w 0x16cc0e54965881a 0x197428945b384a2 0xb2a32ec47f0af2 0x113c4ab4967878a) (w 0x14bc204854e92d3 0x25b61b383fa92d7 0x9424b7c5c30ca1 0x156a495c4ab1256)) (q (w 0x192c26d48f591ea 0x22061c1888092e3 0x13c40e6887f0ab5 0x21f40e6487f831a) (w 0x25d60b9816692e7 0x156a4bbc80b04c9 0x15e62bc89798cfa 0xafc00189090bd5))))))) (q (q (q (q (q (q (w 0x824107890a9213 0x25f6121854092f7 0x9924bfc47d0a45 0x88c14e49818446) (w 0x14dc29a88009307 0x1cbc2328730930b 0x1cc422f8732930f 0x122624c84889313)) (q (w 0xff24c5c2fd05cd 0xf3c290498d8756 0x26461d48439131f 0xdaa481c9030561) (w 0x1cbc4408993864e 0x1cdc243873905aa 0x257c2004995859a 0x1ca401f86a092bf))) (q (q (w 0x78c0ee87c2932f 0x25864b0843e9333 0x122a4cdc2230a55 0x1a042c1499d8966) (w 0x26862978802933f 0x24224d1c8ab0d19 0xbec25e49a5861e 0x121c29049a7860a)) (q (w 0x21ce43982909353 0x26ae21c802b0869 0x1882443c887055d 0x188621385798af2) (w 0x188a4d6c3010031 0x217c3054623933e 0x242242fc37d057e 0x15724cfc3990722)))) (q (q (q (w 0x26c632c89af8d22 0x26ce20b84150595 0x26d618980c90855 0xa5a3f7c7ef0c4d) (w 0x41a4dbc2390486 0x44c35c49b9818e 0xb9420041138d2e 0x24f649e81e09377)) (q (w 0x15724aac02b12a9 0x1f0c158468d8d1a 0x2f40bf8016937b 0xe1c3e182b2937f) (w 0x100c345847b0bba 0x27062ae89a10d12 0xc5c2b585db0c01 0x9fc2a843178006))) (q (q (w 0x1fdc2a849c38d7e 0x1f6a4e2c27f0fef 0x88c29147db8636 0x27261038524938f) (w 0x181a418c831049d 0x14b44e446079362 0x27363f881069397 0x260a4e7c0410fe5)) (q (w 0x5c40b349d1834e 0x1a06340868c93a7 0x27562ab867f8cfe 0x1a4e2ae86930c31) (w 0x1fc43ec49d787de 0x276e33f855493b3 0x1afa2fac5f5057d 0x146c12f49dd817a))))) (q (q (q (q (w 0x67c0b3828909da 0xff404f84fb0272 0xb1c39b853b079a 0x14ee41f84a6833f) (w 0x1be423189df8986 0x25941fd82cd13c3 0x1afa4f1c7390e6e 0x11f44f149e5813e)) (q (w 0xb1c39f819f0a42 0x19b4490854c833f 0x11f425386390d16 0x13ec26181b509da) (w 0x14b41e683fb059a 0x278e39c82c70e6e 0x130c25387fd0aa1 0x21a42ad49e78e72))) (q (q (w 0x1724490824e93d3 0x130c253863f0cb2 0x27ae04387390e52 0x27aa42ac855094d) (w 0x25944a283fb059a 0x1484292847d040e 0x1cdc0cf873f13c6 0x195a0cfc733058e)) (q (w 0x26c628186579362 0xdac1ba873f0986 0x13bc0cf898905d6 0x25941fd419f8e72) (w 0x25e24f1c2c70e6e 0x18623fdc55d0ff6 0x2644eb49eb8c62 0x27b622386dc93af)))) (q (q (q (w 0x11f44efc9df0e71 0x14ea4f8c52113df 0x130c0da84ed08fa 0x1184163873709f6) (w 0x11044bc49f38e5e 0xdec34f812d08f6 0x1a2c328850306ea 0x100c26184a70c72)) (q (w 0x1cfc16a89f28c73 0x1cbc17489e30e62 0x67e39c8733033e 0x157414985770d29) (w 0xa3c494855a8527 0x31410380db0e56 0x10d422083cf0a4a 0x67e277819f087e))) (q (q (w 0x278e1fd832b05d1 0x27524f9c80d0e71 0x148429684ef1312 0xf344f1832d09be) (w 0x67e0cf84df0a42 0x137e3f486710a05 0x1732338c5e7055d 0x9d441849f58bd2)) (q (w 0x4b423d49f7811a 0x2056490881493f3 0x133c25b825b02c9 0x4e427d49fb890e) (w 0x1cdc16383fd13f6 0x121c290852b079a 0xcac17349fb833e 0x6d426784ed096a)))))) (q (q (q (q (q (w 0x27fe24389fd8272 0x13ea500c9f504a5 0x1cdc16389fb13fe 0xba41fd419f833e) (w 0x27fe20183fa93f7 0x1be2501c2eb06d5 0x278439f4a0588c6 0x1ce401284ed08fa)) (q (w 0x27861b5836f059a 0x1502503c08b0df1 0x282e39b8a098472 0x100c16a83fd0e61) (w 0x19b431e8551094e 0x1a3c043868b0ce6 0x24842ae88310d12 0x1be2506c4c30e52))) (q (q (w 0x1764507c28f01a6 0x1cac2ae86950bd2 0x11f439f8a0d0446 0x1ce41038a0b0a42) (w 0xd144f0872f08c2 0x67c39b82cb0682 0x130c29688149417 0x28360b3825e902b)) (q (w 0x8fc2a0813b102a 0x118450585250e7e 0xd141a089e10e5e 0x1cdc0cf82cb0e72) (w 0x97c09d8166902b 0x282e21a873293c3 0xb2c1a48341102a 0x14aa40ac737033e)))) (q (q (q (w 0x121c504c5211412 0x1cdc0cf88151423 0x205604c8106833f 0x195a509c69307d5) (w 0x1f0c37c850508c6 0x1afa50ac36f009e 0x27162018413138a 0x9fc50bc12d0d7d)) (q (w 0x19b428285510f86 0x4ac4f64a198ca2 0x194428287c312f2 0x11ec2ae86890d16) (w 0x28543978461138a 0x1ce426183ab0e66 0x18cc33c85ea92f3 0x14d424289c5857e))) (q (q (w 0x140c3f484a706f2 0x18c4328866d0c82 0xfac30986190d16 0x2152309c2d50986) (w 0x18bc1bd8635090a 0x1afc09685f30d3e 0x1014204847b057e 0xb543098403080e)) (q (w 0x1cc4501872f130e 0xd041a4834512f2 0x1cd4389872d065e 0xe3c27784d10a16) (w 0x1ce439f84c3033e 0x18661958a028c27 0x184c0cf82cb074e 0x223c50c46418e6e))))) (q (q (q (q (w 0xc34310497987d6 0x11f436e84ed088e 0x102435f86390252 0x190439782d512f2) (w 0x130c23d84fb036a 0x1ccc1d389890e62 0xb2c1e183c50752 0x1ce439f86130e6e)) (q (w 0x18e6277819f071e 0x13bc26183751361 0xea41d389890c72 0x67c39b86130596) (w 0x129a309c7390e7e 0x4b434f46398986 0x25e60bc82628c83 0x12da4f6c30d09d9))) (q (q (w 0xa421d4a1582c2 0x17be2f782be9437 0xd2450dca1b09d9 0x1ccc1d482cb0682) (w 0x287e17384b4943b 0x206625a8819097d 0xa442e8c6810ba1 0x1cac37c80d30d03)) (q (w 0x11842768185034e 0xb94165872f0682 0x121c0cf8737074e 0x288e12182989443) (w 0x288420c83ad033d 0x184c39b84871032 0xb1c4fe84fa944b 0x121c40c8a21144a)))) (q (q (q (w 0x1cdc50e86130e6e 0x67e3098487033e 0x2204309c31d1405 0xc844ac49fd8596) (w 0x1332510c733143b 0x34c21544cd82ee 0x17ce2f982be944b 0x1572513c27f0d7d)) (q (w 0x25643994a2988c6 0x196434886f91452 0x11f416684a70c7e 0xc741bf84e506d6) (w 0x154231fc7390986 0x196613a8a29101e 0x279a348c47d0a41 0x282423e873f04fe))) (q (q (w 0x21dc2d2480f8e6e 0x14d41408157057e 0x18f43f485510952 0x1a3c34586730cda) (w 0x1be432c8a290d12 0x130c39a87130e5a 0x1cdc504847d0e7e 0x1ce440782d105b2)) (q (w 0x100c20986bf1442 0x67c31f872f13f6 0x1cfc39b82cb065e 0x1cbc16a853a8503) (w 0x1cfc261845f13fa 0x1cdc504847d0e72 0xb2c51082810e62 0x47c15742818e6e)))))))) (q (q (q (q (q (q (q (w 0x18c4313453b84fe 0x189e06d843e8b4b 0x1392318c099049d 0x9fc443463f93c6) (w 0x2041ea46598812 0x17462e8828e87ab 0x261c407c40d13f5 0x93c1f1855090ef)) (q (w 0x1caa4acc7291242 0x17644ac8223141e 0x1a2c2f4866d0b9a 0x130c2ae86890d2a) (w 0x1736103873913be 0x11f429287310e7e 0xb427245d98a42 0x1552395c4e70bd3))) (q (q (w 0xafc4acc4f5088a 0x1a2c33c867d0bd6 0x121420386890c66 0x1cb42e689f30aba) (w 0x134428587350e26 0x24840a3825e8b9b 0x18f42a684a904ce 0x1a3c34586730cda)) (q (w 0x14ac23e855d0d12 0x1cfc1da84c30b9a 0x1764140852d0e72 0x146c31f45cd8e62) (w 0x146c4f7852a8a37 0x10341fd82cd13e2 0x173439f8281033e 0x248413f89e48a37)))) (q (q (q (w 0x17663f182ae8b9b 0x204c39782d513e1 0xa042f5c739089e 0x1cc428d87330e7e) (w 0xdec320847a8c7b 0x181c1af463f86ea 0x1afc08786588c83 0x19041ba863f08f6)) (q (w 0xc34397873905aa 0x14b41e784351026 0x1ccc39f82810c7a 0x17aa31ec7310a36) (w 0xa04398863d079a 0x17ae28d87330e7e 0x1034227881313f5 0x157442d86888c7b))) (q (q (w 0x1ccc31e85ea8c83 0x204a28dc2810a36 0x19664c485eb889e 0x18f4339ca050e65) (w 0xa0428d88770cb2 0x15744d184288503 0x18f64ef873e8a37 0xd7a32cc3870f99)) (q (w 0x121c2f4468f85aa 0x67c14085e9914e 0x216e17283fa8503 0x42243bc19f0bd1) (w 0x147c39549a38082 0x18f24f1c281033e 0x19624f2c73905aa 0x9c1b8465986ea))))) (q (q (q (q (w 0x194432c8a0313cf 0x1a244ef868b059a 0x2794397855d0e7e 0x11f44c487390e62) (w 0xb2c1e389e30a46 0x6232cc2810e6e 0x127c29e468982ea 0x14fe24f853e8a7b)) (q (w 0x150211fc49f047d 0x126c2674541893e 0x13ee24e84fa899f 0x25f227cc49d09f1) (w 0x4c40c8468b879e 0xc6615b83188323 0x64a18ac2b70629 0x124c26541938262))) (q (q (w 0x14e624b85388997 0x86210dc1330435 0x4cc10b42198266 0x55e0978156842f) (w 0xe7a1d1c2b90745 0xae41d0439f8572 0x63e098818e8743 0x5620adc12f02b5)) (q (w 0xad416e4159825e 0xb6e15a82da85bb 0x1202241c1350905 0x4d42424481826a) (w 0x1f6623187d8890b 0xc5a425c1331095 0x4c44864317856e 0x25f615b89a4921b)))) (q (q (q (w 0xa4cfc2b9133d 0x15ac00145698ad2 0x158e2b180028ad7 0xa2b2c5650005) (w 0x165409b40038ace 0x16562cb81368acf 0x4da2cbc599026d 0x17b415f41378b36)) (q (w 0xafe2f882be8b33 0x18ca2aec6950ab9 0x19e42fb459b8cf2 0x167e33c859e8bdb) (w 0x158a2d3c6790b4d 0x19ec2ca45638cf6 0x166633d85988b2b 0x165a2b2c66b0ac9))) (q (q (w 0x19ac2f745978cd6 0xe32780028bdf 0x164215fc64f057d 0x18bc2ff45918c5e) (w 0x17de317860c8be3 0x15a22ffc62f0c55 0x18bc2f945698c5e 0x164e2ed85928be7)) (q (w 0x17022d6c5db0b59 0x176c2b545c18bb6 0x120e15d84828ad7 0x1212240c2bb0901) (w 0x124424144858576 0x120624884808907 0x1232242c4910909 0x127c345448d8932)))))) (q (q (q (q (q (w 0x183623388148bb7 0x275a315c02911b1 0xea432c462f88ce 0x1cdc14082cb074e) (w 0x101c20285f28c67 0x18d432cc3eb0c9f 0x277c41e84850c2e 0x142c39687350e7e)) (q (w 0x18cc197838f09a2 0x27f439782d50502 0x1ce439b89890e62 0x1f32335c633058e) (w 0x139233cc3750712 0x25f233dc51f064a 0x109c21486dd0196 0x1c4c39a844108b6))) (q (q (w 0x11ec08782ae8197 0x15442a683bd0196 0xb4416c83ff0b9a 0x148c23e89df059a) (w 0x22ac261838f0cf6 0x1f842ae85e70d1a 0x26bc46b8679107a 0x270a065c739140a)) (q (w 0xdaa16cc4030826 0xc744ef868b859a 0x32c291872f08fa 0x20f43f082d90cf6) (w 0x26bc46b86790986 0x2482065ca050e72 0x8fc2a685cd0a3a 0x1f8416c80cb0a5a)))) (q (q (q (w 0x1ce439f84c3107a 0xa04502819f058e 0x32e399866b0c66 0x10b41f8810506c9) (w 0x26bc455861710ce 0x18f216cc68d107a 0x261c19084e508fa 0x1cc44fe84e5132a)) (q (w 0x1cdc06583ab0642 0x18cc1638281033e 0xc4c34740cb90ee 0x18ce27885028503) (w 0x1cfc065873b0986 0x13c450289d48c7b 0x1ccc24485210a5a 0x18f2335c0cb0e76))) (q (q (w 0xdd439c89af11ae 0x102450b87c28c7b 0x11ec46b8a190a0a 0x130c31e89af0fea) (w 0x1cc44c4873f09e2 0x19ac1e283a70786 0xb2c065873b0e72 0x113c4d5463d8e6e)) (q (w 0x1cdc165863d0752 0x19ae13f82ae8c7b 0x177233dc27f0565 0x19f42ac468f8fea) (w 0x141a40ac7f50d2b 0xfd413048778cae 0x26962b485be91b3 0x24842e6814704c5))))) (q (q (q (q (w 0xbbc2a884ab04ce 0x15b41d685f505ea 0x140c28281f503f2 0x19b440385370a6a) (w 0x1fd44d789d50ca2 0x130c389872d0e6a 0x1cfc50484f1140a 0x1ce424487370e66)) (q (w 0xcbc16380cb0e76 0x31c14749c38c7a 0x1a4c50383ec93af 0x19e44c3865693c7) (w 0x7e409b49e586fe 0x14dc282864f03ea 0x1fd44ea86511432 0x27be389872d0e6a))) (q (q (w 0xfaa4f8c31b1405 0x27bc4f5847b0806 0x1cbc4c382d50fda 0x130c39889e513e2) (w 0x1cfc278838f0756 0xcbc4e184511412 0x122439b863d058e 0x18f6065873b0e72)) (q (w 0x263a4e1c9f5049d 0xf1c295498f878a 0x192c4d749e58a46 0x1cca4fec73b1246) (w 0x261c23083a71356 0xe9c4c449878e5e 0xc4c47a49898752 0x113c4c7873308fa)))) (q (q (q (w 0x2752503c4f10882 0x11f4507c5210a5a 0x1cec27889fd1433 0x281c4d587330626) (w 0x1cec39b82cb0e5e 0x11f44fe4a218196 0xb3416c86f89453 0x1cc41898a291032)) (q (w 0xe3c1d483a70e66 0x1cec31e872f0e6e 0x1cdc1658a210196 0x28ae22087fa9443) (w 0xe1c516c7c30a0d 0x2442b54a2f86ea 0x17d437c810b012e 0xdbc4f7803b098e))) (q (q (w 0x1cb439a830d0622 0x15d439f83b50e26 0x1fd43288a2f0fda 0xc34505810f09e2) (w 0x28bc23d8a1913fa 0x216c39887f50ca2 0x282e39d84f11456 0xfbc37c8097133d)) (q (w 0xb34263831107d6 0x10d41b585510e66 0x20f4186866d0c2e 0x9fc23e89fd0fea) (w 0xf3439886bf0a42 0x100c2068475082a 0x1c4c39a8a2b1416 0x282e39d84f10e7e))))))) (q (q (q (q (q (q (w 0x27bc2ab8545055d 0x17742788a290622 0x43c39d87f50cfa 0x1afc09689bc8623) (w 0x206416683eb0812 0x28bc23d810f0622 0x20f42ee86510c2e 0xf0c39987310fea)) (q (w 0xe3c1d483c5074e 0xb2c31e8a211416 0x1cec278873f0e6e 0x281c4c343118196) (w 0x216a4c3c73b0e5e 0x26244c385c7081a 0xb2c31e80cb0622 0xb3440c43118e6e))) (q (q (w 0x27f4304847d06be 0x24224c3c7370fda 0xac24c4c2d7059e 0xe9c42d49ef8ae6) (w 0x282e22389b4940f 0x2062348c38f0d21 0xd7c26b82cd08fa 0x141c32888a911ba)) (q (w 0x22a61ba83890f86 0x282446e847d09ad 0x18842ad838f0cfa 0x288616387370882) (w 0x1b7422385791369 0x9fc1bd89328af3 0x4ac35f869f0f86 0x1be2499c10f0252)))) (q (q (q (w 0x288423d89330af2 0xc4c39f84f11152 0x1cec188863d0e6e 0x111c3fd45798196) (w 0x1a3c15948a98dba 0x1afc3e1827f1267 0x22a44dac1290256 0x28ac23d810f0e7e)) (q (w 0x15e4397837f09e2 0x15e6065873b0622 0x155a303c60706c1 0x107c2ad45618ac2) (w 0x1cbc1b582cd07d6 0x20d2454c30d0626 0x11f45048819071e 0x27ac4548923106b))) (q (q (w 0x1a343f68941112e 0x22a627887370e62 0xc34189887b0e5d 0x28641f988189443) (w 0x13c439b89fd08fa 0x22a439d8a210e76 0xc44163863d08ea 0x32c39d85790806)) (q (w 0x11c1bc899e8af3 0x28662b586109153 0x12f2510c38f0a49 0xb34515c4c1028e) (w 0x28c63e187d4945f 0x25fa519c18b1001 0x13c43fd497f840e 0x205a51ac73b0ff7))))) (q (q (q (q (w 0x13c443b4817840e 0xdd41c487c310ef 0x28de18880cb0e76 0x120c1bc831509ad) (w 0x15b431b86010bea 0x11242a281f50a06 0x155c158827d04f2 0x1cd436e82af0ab6)) (q (w 0x28e627887130e5a 0x7e40fa89850aad 0xb3c26b83530a0e 0xdac40c872f08fa) (w 0x10d41c783eb059a 0x1c4c39687350e6e 0x27f24c2c4f10e7e 0x1cdc4c2830d106a))) (q (q (w 0x1a3444b89410e62 0x1fb44f587f50ca2 0x4a451c48358e76 0x102423d86bf021e) (w 0x177432888350806 0x1a343fa8941112e 0x18f4250850b0e62 0x1ccc228832f058e)) (q (w 0x28dc39f83110af2 0x1be231ec0cb0e76 0x20d613f82af0232 0x10d4504830d1451) (w 0x32c39b863d0756 0x15e43998451058e 0xefc40040cb8622 0x10d418d88b68af3)))) (q (q (q (w 0x19cc22885c70756 0x25f2065c3110196 0x1184214842b073a 0xe76166835e8623) (w 0x14bc31ec4411029 0x1ccc50280cb0e7a 0x261639b82cb089e 0x22c214861507d9)) (q (w 0x1cfa502c3970812 0x13bc3954985930a 0x13c418986209453 0x9c17583708c43) (w 0x140c301835e946f 0xfb42c482b28c07 0x1be4204827f0116 0x4ac09487c30d7e))) (q (q (w 0x27b43014589821e 0x1cac27784fb036a 0x1ce424584c305aa 0xb3432c46038e5e) (w 0x11f424088190c6a 0x1fb448889eb0a26 0x281232cc4a10d1a 0x4b437c86bf0192)) (q (w 0x196433e895893db 0x1cd439b86030fea 0x14bc1cb84d10e5a 0xdd439f80cb0e7a) (w 0xdcc16683f08c07 0x1f7c2ee803b111e 0x1ca449080990566 0x248627784e48cb3)))))) (q (q (q (q (q (w 0x144c2aa830d08fa 0x21bc4738897084e 0xac24acc5dd0bbe 0xe1c34f86f90236) (w 0xe1c3e1868f08f6 0x180e4c2847b0c06 0x111c4f689591379 0x180c08785890dba)) (q (w 0x1cf439f83970a5e 0x21ac2ac45898196 0xfea301c52f088e 0xe761c7841f073a) (w 0x1cac435c4ef0aad 0x27b6289895988fa 0x18244f6839d0ab1 0x1a343f6867d1222))) (q (q (w 0x1cf4297872f0fea 0x261423d83750196 0x28160da84fa873b 0x28ee2728a3989da) (w 0xfec42d83670916 0x173413f89dc947b 0x46c37c45cd84ce 0xf242e6868f0566)) (q (w 0xe1c34f87c3147a 0x1cdc165847b073a 0x32c2c48731130a 0x19ac35f439d8e7e) (w 0x1f0c343812d0bce 0x14bc22386030ab2 0x26d436e4589821e 0x1cfc1ce810f0b12)))) (q (q (q (w 0x1ce21cec0cb0e7a 0xc4c4c345899032 0x180e29789d48b9b 0x13c439f80cb0e7a) (w 0x20e21cec39d0e76 0x9fc4d0466b840e 0x1afc20189e29073 0x10343988397082a)) (q (w 0x32c39e87370596 0xb3c4be439d873a 0x248a4dac2d7130f 0x14bc23f87e911be) (w 0x2776347883491bf 0x28c24f1c3a51355 0x139439d4a31821e 0x10cc2ab84ef09e2))) (q (q (w 0xb3416a85888867 0x10cc21d45898e6e 0x11f42c4835f061a 0x18244d5838f0a26) (w 0x20f43f6867d0cc2 0x1cfc297872f0fea 0x11fc39c443386ea 0x1cec24689fd1032)) (q (w 0x204c186858986ce 0x27f639e8737086a 0x1fd44e086510a91 0x28fe114825e947b) (w 0x5c09d817501b6 0x46c51e4a418186 0xdd4065873d0df2 0x11ec1c387c30d3e))))) (q (q (q (q (w 0xc9c2c44a3d930a 0x162639e8737061a 0x1afc52082671381 0x1be441c811b0cb2) (w 0xf242c4843b147a 0x1a7c3e189fd071e 0x1cdc1658433070e 0x11ec39f80cb0e7a)) (q (w 0x10ce1ce8733130a 0x1afc2c4c12d1461 0x13c44ea465993ba 0x196421949c18e76) (w 0x1cdc16589e30e62 0xe74399873f130a 0x10ce3f889a2873b 0xe7420a89dd0d7d))) (q (q (w 0xe7639f87370596 0xe7433989e30b8d 0xe764c287370596 0x105627b84f51001) (w 0x1fc613f81231265 0x10ea400c3970e61 0x10d24c2c30d018a 0x28ea4fec38f061a)) (q (w 0xe3c1fe4a31864e 0xacc2b985089477 0x32422384288ae7 0x1f0c33d86be947b) (w 0x19ee095810f0252 0x1552520c185114d 0x5b42a64a43912e 0x1552522c4c90a12)))) (q (q (q (w 0xec41fd455589e2 0x292623e8514948f 0xffa525c48709c9 0xccc1af4a4d813e) (w 0xb3425a4a4f866e 0x294e125821694a3 0x155a524c2071491 0x8b409b8a5589ee)) (q (w 0x17cc31a84810a2a 0x2684522854b098e 0x20f43f086610a5e 0x26bc46b868d112e) (w 0x296606b843a94af 0x26aa18cc31906bd 0xcb452c4a5b8756 0xcec19984d694bb))) (q (q (w 0x19162b6864494bf 0xfea530c02300d1 0x14bc2aa4a6385c6 0x299e06b894a94cb) (w 0x29a606d832d0875 0x13ea05fc8cd017d 0x13b40cf81b50582 0x286a0cfc4871496)) (q (w 0xbfc25b4a6b865a 0x8fc4f04a6d897e 0x90c2a04a6f8a82 0xa6c11a822694e3) (w 0x17741594a73853a 0x29de06a829a94eb 0xebc50e4a79834e 0x225c4f64a7b858e))))))))) (q (q (q (q (q (q (q (q (w 0x14bc41e868d0cc2 0x1cfc3988733072e 0x1494062888c94fb 0x9f4156488d8872) (w 0x13f42a64a7f83f2 0x2a0e16a83ea9503 0x2a1639e852f1381 0xe745428a7b14f9)) (q (w 0x268253ec73f0e7a 0x100c20b8a27944e 0xc341ed835e950b 0xe3c1c9843514ae) (w 0x13c427a847d0a26 0x1f0c39c8507096a 0xe2c18282fb0f9a 0x1c4c396873506ea))) (q (q (w 0x182441e86610e62 0x14bc4d788d70fda 0x102441c4a578e7e 0x2a1452b847a9073) (w 0x1cc441c86bf0b12 0x11042ac4a578e7e 0x1a3444b8a57150f 0x29f439f873d0a5e)) (q (w 0x13c41c58a2c94af 0x110439d863f08f6 0x1ccc1cb881513da 0x20e435f858914ae) (w 0x1cf42978a7d150a 0x20f433087310e7e 0x26bc46b868d112e 0x14ee29d86dc8b13)))) (q (q (q (w 0x1a7c36e81211379 0x18fc29d8a168c7f 0x20e6278873a8c7f 0x32c20b88350d7d) (w 0x141c3f28838906b 0xbec3e687c30e72 0x32c1ba838b060a 0x1cfc41a847a9073)) (q (w 0x105241ac55d0bce 0x156429b853514fe 0x67427d49bd8ab6 0x1cd422089bc833b) (w 0x179c39f87130e5a 0xbb434688970aba 0x162450bc0cb13db 0x18fe33d863e945b))) (q (q (w 0x162441c8a2d106a 0x235c2ae85e70e7e 0x14bc40a4589935e 0x67c2178a10906b) (w 0xc1423d419f8e6e 0x6742724a2d8612 0x13d4281419d89da 0xd1423d4a5786ee)) (q (w 0x1afc23e841309ca 0x28741c789dd0a26 0x20f4330852f0642 0x12d423e851293bb) (w 0x1f341fd8739071e 0x11ec1ba838b05f6 0x27741ce8965145a 0x179c33088d70c7e))))) (q (q (q (q (w 0x1cdc2ae883d135e 0x1cfc39e852f0b12 0x100c2098a2693bb 0x14bc4ee89c0944f) (w 0x14bc31e873f0e7a 0xc424eec73f0e7a 0xf41ca8425083e 0xd8c1af84c70a26)) (q (w 0x1394166850908fa 0xcf4523869f0f86 0x1cd41638389068a 0xdd4399873d0e26) (w 0xb0c17d8a46807b 0x1ce42e6873a8623 0xc441ce8679007a 0x235c31f847b06ea))) (q (q (w 0x179c33088ab0c12 0x1a343f689af144e 0x14bc2c4855d107a 0x2774399873f0e7a) (w 0xb0c1718a46807b 0x14bc31e803c8623 0x20e201ec73f0e7a 0x196423d43958cae)) (q (w 0x104439f83950b9b 0xe562c4803d0196 0x1a342f388971379 0x285c1ca45898aba) (w 0xc3421d403d807a 0x18f6111825e872b 0xb2a32bc1850519 0x281232cc45708aa)))) (q (q (q (w 0x19e627284ed0692 0x1c4e2cb85a90321 0x8a239ac165096d 0x1ce613282630466) (w 0xe6e1cd809107e1 0x63a41cc3af0869 0x144a0c7c5670b4e 0x24824eec83d0cc2)) (q (w 0x6441484921861a 0x285e00880c0940b 0x28b616182c70739 0x2a0a4f7c9ef0a11) (w 0x1002349c693072e 0x27142414a7d810e 0x2a161a182ca9507 0x129a544c2230531))) (q (q (w 0x27142424a8b900e 0x2a361d68520938b 0x159a547c1b900d5 0x1a2a548c4850b36) (w 0xfac2138a93861a 0x20e2437c88f10de 0x2a565188679058e 0x280a54bc2e50969)) (q (w 0xdca54cc36b05fa 0xc9c54a4a9b809e 0x2a7632c843a952b 0x2a7e16182df148d) (w 0x13b4550c02506dd 0x255421d4aa38656 0x17e2553c327154b 0x7e42b645998b32)))))) (q (q (q (q (q (w 0x26408545f983ea 0x21be1cb886e9553 0x14e2555c22d1095 0x256a333c5f30cce) (w 0xb345094aad867e 0x2abe195836e9427 0x184a558c31d06d5 0x279c43d46138582)) (q (w 0x2643ec4ab385ca 0x259e19f8966956b 0x85a55bc8350e7d 0x84444542178b7a) (w 0x12d418488188b7b 0x2ae60b881649117 0xfb255dc3450595 0x20042164abd872e))) (q (q (w 0xdbc1b8830d05ca 0x284e1cb8a129003 0xb9421083eb0e61 0x27ac1b88801059a) (w 0xe5c1f544218b4a 0x19f4532873a9003 0x1cc41ce886f063a 0x21241b782e505fa)) (q (w 0x100c39b8a2d1102 0x10843f6486f8e7e 0x32c39e852f13e6 0x28b4440884905fa) (w 0x1cfc39b803d0e5e 0x14bc44344218806 0x1f6c17e839c910f 0x27ca3edc04f1092)))) (q (q (q (w 0x32c39e852f10de 0x1cbc424842105fa 0x13c201873f007a 0x1cdc516888108f6) (w 0x108601e872f0256 0x11ec21087db0e65 0xf43978a2d1102 0x26f2210c12b0e6e)) (q (w 0x27b41ce47db8cfa 0x23ea210c42108b6 0x289c39f486f8fea 0xdac18e848c91f7) (w 0x142c50982c11032 0x48c13f88049427 0x1cc450989b30d7e 0x220420189f311f6))) (q (q (w 0x1cdc01e872f145a 0x2ada402c73f0a5e 0x2204402847b0882 0x1cdc01e872f145a) (w 0x201639987c30d3e 0x1cfc20b87f10d7d 0x11ea47dc0cb0fe3 0x1a7c3e188fb13da)) (q (w 0x1084402873d0196 0x1cbc39b8a2d1102 0x1a3c33d4805807a 0x201639f88050cf7) (w 0x1cec27886030e7d 0x1fc433d847a8c07 0x2a9c301873d0196 0x1f0c39f880508a6))))) (q (q (q (q (w 0x28b444084210d3e 0x108639b803d0e5e 0x1b7439984471029 0x180e39f852f0842) (w 0x19e41ce82e10915 0x2a9c193845106d6 0x1cfc29786031382 0x1cbc51688810a16)) (q (w 0x14ea1cec737007a 0x105c39f86bf0d1e 0xe7439e80cb0842 0x11f44ca89de8a77) (w 0x17320cfc19f1462 0x1cbc516888108ba 0x32c1608737007a 0x108439f839d0e7a))) (q (q (w 0xb7c3e044218a76 0x22040cf8aa68b9b 0x1cfc1608737145a 0x14ec21085cd0e62) (w 0x1cbc1ce873d0196 0x18fc23d419f807a 0x28d42ae84410bce 0x28b4440853b033e)) (q (w 0x1cfc39b803d0e5e 0x67e103825e807b 0xe760a3847d0951 0x133a210c18509b1) (w 0x105229dc30902fa 0x2062301c5370a6a 0x4fc27d463f890e 0x694274467b8a82)))) (q (q (q (w 0x1a7e0d0829a8d1f 0x1d52397c41307fd 0x68c14e473384fe 0x1cfe24384ec8e77) (w 0x1fc626384c90829 0x512402c05306dd 0x15aa40ac2a1053e 0x9e415748fb819e)) (q (w 0xabc1188558932b 0x7940f485669383 0x247648e82b093bf 0xb2a4f6c0d10ad1) (w 0x4da4f9c45b08b2 0x1f720f2c1e503d2 0x8d414e47dd863a 0x1d340a24a138536))) (q (q (w 0x28d60ea8ab8944f 0x2a9e1e683c30a41 0x2a9a55bc1a30535 0x14c1b94aa7890e) (w 0x2afe1e183ac9573 0x2b0649e816903c1 0x255a4cec50b1339 0x18541f549578796)) (q (w 0x5ec4d64615885a 0x77a561c06900da 0x1ff42554ac580a2 0x121c51c44ab8aa2) (w 0x1a4449147fd9496 0x28e60af81d88d23 0x24a6470892910f1 0x10e2563c04f06dd))))))) (q (q (q (q (q (q (w 0x73a1e5c2cb0796 0x13c447a4ac9828e 0x2b3610885149597 0x144a47bc8f70a05) (w 0xd1455145c58b8a 0x2b462778506959f 0x141425481c309b1 0x2b4e46b88070c96)) (q (w 0x20ae4a6818d1055 0xaa256ac64b1245 0x2b660db8ad7846a 0x10fc21d83c51509) (w 0x8e41124a8585f6 0xdc256dc52b0a42 0xeac29547c98f92 0x148411c852a95bb))) (q (q (w 0x89429542398756 0x29ca11cc3ab0472 0xbf41e54adf8342 0xf2e20083fd12c2) (w 0x10fa570c16304c5 0xb45604ae387f2 0x2b961b8836f05ca 0x12d425f817702c9)) (q (w 0x2ba60c681ca95cf 0x13ea575c9190521 0x24641464aed8692 0xc2425e4919839a) (w 0x2bc617284be95df 0x2a161b98a8506dd 0x269a579c2e30595 0x8a41304af5828e)))) (q (q (q (w 0x1ce40b3813b02e6 0x54c0a5890a95ef 0x2be623f851282a7 0xb6a57dc4ef09d1) (w 0x145a2ccc2b50b32 0x16e40e54afd9222 0x2c06108824c95ff 0x126424d8a970f4d)) (q (w 0x25443e489ba9607 0xfcc10147c985ca 0x16bc0e549bb8786 0xaec248890a8b5f) (w 0x2c1e17284bc960b 0xba0e1c1c30519 0x13ea584c1b5037a 0xb8c1ff4b0b8376))) (q (q (w 0x2bee0c28afa961b 0x189c1d783c50875 0xa340a3819e961f 0x67e2dc85770396) (w 0xeba47fc8ff0aad 0x8241464b11878a 0x2c561708aee9627 0x13b258bc2fd05d5)) (q (w 0x24da1a0c4e70682 0x12434d493783de 0xfc3534b198086 0xf258dcb190e02) (w 0xb541b14b1d916e 0x2c861bd8508963f 0x1fca591c5b503a1 0x2641f64b258092))))) (q (q (q (q (w 0x254e1908952964f 0x1d6438080c70dc9 0x139c585829a9653 0x250c2ae4b0b8682) (w 0x2cae3d781449287 0xa6c596c02303b9 0x1c240a28195165f 0x9560db82549663)) (q (w 0x512599c3c50761 0x23fc2a64b358e12 0x148c4f2823e966f 0x2ce653682e6847f) (w 0x12da59dc487097d 0x8ec14b4b3d890e 0x5e40b981d8967f 0x2d0e1e283ac9683))) (q (q (w 0x6560ca893b0535 0x75a59fc233167d 0x120a5a2c17902e6 0x2d262b68b478c6e) (w 0x145a5a5c31306bd 0x14bc3c3451791ce 0x2d3e29787ba969b 0x1e825a8c52f0d69)) (q (w 0x11fc3a74b538a5e 0xc3e187899e96ab 0x13b25abc17303bd 0x14b45104b598346) (w 0xb1424d8a1e9443 0xb04161845c858b 0x2d76278870c96b7 0x7725afc0a107f9)))) (q (q (q (w 0xb2a5b0c1a1009a 0x2cc25b1c3890716 0x6ec0dc8139027e 0x2d9626185049663) (w 0x1d45294b6783de 0xc4c3034a53845a 0x250426c460788c2 0xc4c2154b698d1a)) (q (w 0x2db606c843896d7 0x291a2e2c5c5094d 0x13c44d84b6f85d2 0x2dc60c684d89363) (w 0x2dce18482fd0fc9 0x2b3a5bac1610449 0x1ff41958a4b090e 0x133c39a4b778656))) (q (q (w 0x2dee19683ac96f3 0x28222dbc5b7039d 0x1c2416182e316f6 0xe9c5074b7b890e) (w 0xcb4382846105ce 0xd042778b7b0596 0x121c384802d09ce 0x1ff2507cb770e02)) (q (w 0x8fc28e4b7b858e 0x133c39a821f0a46 0x2c6449b451d8276 0x13040be818300d6) (w 0x148c1128161096e 0xfcc28e8541166a 0xb2c1a28a0907f2 0x7c17386f916f6)))))) (q (q (q (q (q (w 0x1c2449781a5034e 0x6d42778b770e02 0x283c27681851496 0x78c0354345890e) (w 0x16d40e881cb1636 0x24bc0d2801f0df2 0xbec50784ed030a 0xb8c5bb88830602)) (q (w 0x121c1a28a6d028e 0xd16131822483a3 0xb426782c10ff9 0x1f9424384bf02ee) (w 0x2cc4112451d83a2 0x238a2dac13f02c6 0x1ac34d8b1b03e2 0x1f94260892f0656))) (q (q (w 0x13b40e884bf028e 0x121c28e84e709de 0x150429185b50df2 0x133c16183050616) (w 0x7443f284bf02ee 0x13ec0de81b9027e 0x121c28e84e70682 0x1476193836e83a3)) (q (w 0x16d61c3805106dd 0xa96152813f054d 0xa9e23f8809135d 0xe3237cc305099d) (w 0x155a404c2c3058e 0x238e289886590ca 0x283e1fd82ff13f5 0x2b92598c02503b1)))) (q (q (q (w 0x69442c4ae580a6 0x2cc659881de90b3 0x30a5bbc1d10e1d 0x1243a24b7b80fe) (w 0x255e208895696fb 0x13325bfc3f5157d 0x118c51244cd8936 0x2c9e2338b26944b)) (q (w 0x18aa55ec45f1579 0x1184140462b8932 0x28f62318a3c8503 0x282a4d1c4691345) (w 0x118c4204a0b88c2 0xe6e233839a9083 0x2c12554c4671551 0x233c5044b05826a))) (q (q (w 0x199e24b86669413 0x27c2349c4610d25 0x125420a49f18582 0x185622f8614882b) (w 0x180a3f8c4930fe1 0x4bc0a94603892a 0xb6623482d882a7 0x1882400c45f1001)) (q (w 0x15ec025462188c2 0x1504291404b8aca 0xc9c2da456593ca 0x2e0617387e48af7) (w 0x55a5c1c47f0951 0xa941224157801e 0xec0a381de848b 0x2e1e31b8484970b))))) (q (q (q (q (w 0x2e2624c849d0e55 0x18525c5c2e907fd 0x18561b782cd061a 0x133a5c6c0291659) (w 0x122a5c7c4b714da 0x19142654b918a3e 0x139c1a084fa8997 0x1edc26187be8c8b)) (q (w 0x1ed426187bc9727 0x2e5e3d98144972b 0xe1259ccb39097d 0x235c5684b998656) (w 0x2e6e297879495a3 0x149a5cec31309b9 0x68c5974b9f8a5a 0x2e8e04f82609743))) (q (q (w 0x12225d2c223047d 0x88c31e856502c2 0x2ea61cb8512974f 0x1eba5d5c45b12c9) (w 0x5145d6c7b30a5e 0x2ec624c8144975f 0x1d525d9c21d0289 0xac14d4bb58a5e)) (q (w 0x2ee6261854c976f 0x10ea5ddc3ab0a41 0x14943874bbd81b2 0x2f061968626977f) (w 0xa745d982a10535 0x100417e895a9787 0x8c49d495b87fa 0x14125e2c297053a)))) (q (q (q (w 0x27c35d4bc789de 0x19140dc84e69793 0x2f360f8869a9797 0x15625e7c16304bd) (w 0x19f4510c4291442 0x2f463f687f50b4a 0x1c325e9c2d50e01 0x2f5e3878bd583a2)) (q (w 0x10543f884070a95 0x18e41ab850297b3 0x19f434287d111ae 0x2f6e29784c30aae) (w 0x14525eec211049d 0x2d045d8486590ca 0x8444324b3f967e 0x288e51189c690cb))) (q (q (w 0x2f7e014802d1295 0x2f861fd842f06d5 0x2f8e36584630d75 0x2f9636384690d75) (w 0x1d125f3c7810289 0x1ba25f4c78302a2 0x2cc25f5c0d3018e 0x6140ec4bed82d2)) (q (w 0x26404486c897df 0x24ae0a8892a97e3 0x2fce3a0818d0ea1 0x2fd606680d30db1) (w 0x2fde23084630e01 0x1d1a5fcc0c90dc1 0x22e5f886c10116 0x136a5f8c7a70289)))))))) (q (q (q (q (q (q (q (w 0x2bfc2ae4bfb861a 0x1d540a887b895ff 0xf2e1d583ca97fb 0xc2617f83090f81) (w 0x1f042578329141d 0xc241658aad131e 0xeac21c89611296 0x12be44089548613)) (q (w 0x258616a804906c9 0xa72507c09904a1 0x36c0d384ed1722 0x207c5b34b918c4e) (w 0x14b44bf481f83de 0x253c2a6884d0952 0x72a4bfc7e10ae2 0x7bc1584bff830a))) (q (q (w 0x14b452a856c9803 0x11f424285230c6e 0x300e0c8828c94ab 0x14121a6c34d09f5) (w 0x17043344c0589ee 0x170611782190a72 0xd8416a83130f69 0x5443da4c0786c6)) (q (w 0x30260e788470ea2 0x2dc24f4c9e90559 0x5ec1004c0b89e2 0x1c2a606c06d00d2) (w 0x24ca607c6d10232 0x88c292493384e2 0x304e1bd88769823 0x30560de81b900d9)))) (q (q (q (w 0xdd402b806d0d51 0xfc3814c17821e 0x1dec1b783870d52 0x24dc01d87f506ba) (w 0x15921aec30d0986 0x2d9a49bc23f13c2 0xd7626a835d0ca2 0x13bc26984e50f25)) (q (w 0x2132269c30d08fa 0x88c49b49e193ea 0x14dc54849378eb6 0x11042c44a918a5e) (w 0xdd417a810f08f6 0x235c2f385090562 0x306620189af0aba 0x14d417a84f51389))) (q (q (w 0x153428485050a5e 0x17842f187e111ae 0xbd420a49c5855a 0x155c28483bb1837) (w 0x178c44b88d70ab2 0xe244f84c1d8bbe 0x220c08d8a310d52 0xac460fc70310da)) (q (w 0x9f42a38279183a 0x1e343b68c19138a 0x1e4c3cb847d0e36 0x15443f182ac8a8f) (w 0x141427b8a908fc7 0x178c3f088d70fd2 0x301260ec4c30bc2 0x20344d78a9111ae))))) (q (q (q (q (w 0x30741588c1f0986 0x1e342a387e304fa 0x1e4c250847d0e36 0x30622a3c7970986) (w 0x1c6c3c6876d183e 0x27143f14c058f2e 0x1fd460f82ae8fc7 0x153433b866d0bce)) (q (w 0x11f438d878d1522 0x220a4e2c7930f2e 0x1dea60cc86d152a 0x10541c382f106be) (w 0xeec26984ff08f6 0x275443384410806 0x30644d78835101a 0x11f43b68a91025a))) (q (q (w 0x142c13f86c90f26 0x9e42fc8637090a 0x7e40fd86a9138a 0x1e5c25084c303ea) (w 0x134e2a3878d0e36 0x19145e581bb165d 0x2e6a27fc1a309ce 0x1c0a2a3c52d138e)) (q (w 0x3f438149c58202 0x81c597c28f01fb 0x155c2968523183b 0x12bc4414c218562) (w 0x88c1e385651446 0x30843ad899b138e 0x1fd444b82ad1126 0x194432985e70aee)))) (q (q (q (w 0xf1e3c785050cb6 0x12be220840308f5 0xabc2ad8551021e 0x20f42f388970fc2) (w 0x195a611c55d0d1a 0x1a1c32bc1dd0aee 0xcdc3bd8879009e 0x13c32b4c2586ee)) (q (w 0xde4498877b0cee 0x81c61285f305ea 0x14dc29a8523026e 0x1c6c3c6876d0a5a) (w 0x13c4261875b166e 0x308c46988828caf 0x13c426183750cae 0x234e59782ae8caf))) (q (q (w 0x2134597c1471661 0x234c3ad85470e8e 0x15342968523040e 0x179c4fa85770fc2) (w 0x26c4281865b0caa 0x195e27884c30cae 0x2afc1bc89f10ef5 0xcdc23d85f31366)) (q (w 0x14d42ad85210882 0x1a344ea88970a5a 0xdd43c7878d0eda 0x220c19485b49847) (w 0x308e0968c2310da 0xc340ee818509b5 0x30962da805111ba 0x26c428188830ca2)))))) (q (q (q (q (q (w 0x4dc6118c2789e2 0x195c13f82790d92 0x7ec0fa81f90d52 0x1c6c3c683c703c6) (w 0x13c43cb84c30942 0x224c0c689368caf 0x179c46e82ad09b6 0x2d9c1ae865b0ca2)) (q (w 0x11f432b873103de 0x1e5c23f87950942 0x2fea1aec4d309e2 0x1440ee836f030a) (w 0x24de2fc866889a7 0x14e25fdc029136d 0x153249bc231126e 0x6143224c2384fa))) (q (q (w 0x30a6601828d0352 0x15b40d481a50c89 0x1e341568a7f04f2 0x18dc3c9847d0e36) (w 0x30ae3cb835d0902 0x30b623e850b1831 0x8ac52a84c91845 0x1e5429185650a5a)) (q (w 0x30a410387f5185a 0x17842e788970fc2 0x70461585dd0bbe 0x1e4c23e871b0f1a) (w 0xd7424086370b5a 0x17ca52ac75b0f2e 0x141c29a84c7066e 0x13bc2ab855b0a0a)))) (q (q (q (w 0x178c44b88d70e56 0xdbc4414c238bbe 0x1cac497855d11b6 0x61c322819f005a) (w 0x224c13c856d0352 0x308c1568a7f04ce 0x1db43ad8a550e62 0x1e4c23e871b0f1a)) (q (w 0xd7424086370c6a 0x25643c941878f2e 0x1f8a52ac5df112e 0x9340a384b70982) (w 0x148c3a38893040e 0x1db42968b9b0a8e 0x1e5c1ae87910f1a 0x13b23f1c47d030e))) (q (q (w 0x1f8c52a4c2b865a 0x19123f1c5dd0b86 0x9e42b681a9034e 0x11f438d878d04fa) (w 0xd7424086370f26 0x61c3f182ad0f2e 0x15940d389b6830f 0x19123f1c9c70446)) (q (w 0xa341128185027e 0x213a4dbc523040e 0x17e454882791502 0x1e343cb81f503f2) (w 0xd7424086370e36 0x1f842ef8897030e 0x7bc3984a558bc2 0x210c3a34c2d89fe))))) (q (q (q (q (w 0x30a458984b7040e 0x19dc44c857702be 0x139c2a681850332 0x1e4423e84ef09fa) (w 0x120431b85ad0f26 0x210e115873106ba 0x218461482090e8d 0x2cdc34384c10aee)) (q (w 0x2a4413c8843109e 0x1e3453f81f50bf2 0x1e4c3c8847d0e36 0x61c52a87970b5a) (w 0x1cc41ae84810c6e 0x1d6a421c18703de 0x1e4c23e8843185a 0x142c51f4187830e))) (q (q (w 0x295631a84829087 0xcdc1df852f1505 0x21e42ab850505ee 0x2d1a541c4f1129a) (w 0x213c2ab85f90a5e 0x1db42788a831523 0x225c1ae871b0f1a 0x1e5c2f188d70bbe)) (q (w 0x14dc5a44b47830e 0x13c45484b498a5e 0x15dc61087f49523 0x2a0c5cd865b0ca2) (w 0x11f43c6876d0aae 0x61c3cb84f106ba 0x2ba43984a83968e 0x130425b8861028e)))) (q (q (q (w 0x1a142dc88d70a0a 0xab44498a830d0e 0x2d1c1ae879108fa 0x18da541c18709e2) (w 0x213424182090bf2 0x58c3a388931602 0x1a1c4fa8b31028e 0x7bc39887971522)) (q (w 0x1c6c3c68a8303c6 0x1d6c0c3835d0f22 0x73c08187029507 0x21840a387310207) (w 0x235c28284c1096e 0x19f434285b90fea 0x224c2a385570d0e 0x1e4423e82b1055a))) (q (q (w 0x2d1c541879706ba 0x2cc2541c18709e2 0x27141284ae982c6 0x2cdc26084b7028e) (w 0x2ba43a38893055e 0x1a1c33e89f50fea 0x7d454887311692 0x2a0c0f181ef03f2)) (q (w 0x11f438d878d09e2 0x2d1c3cb835d0f22 0xdd42574187830e 0x167c005815886bb) (w 0x1412257c84d049e 0x271625b84c11452 0x2cc2541c1a11789 0x21840b18b8f02fa))))))) (q (q (q (q (q (q (w 0x97c11f8c189523 0xa342548207028e 0x61c2e787d10fea 0x250a5a3c4e7030a) (w 0x2e6c2918207183e 0xac460287e90a5a 0x6145a385dd0cda 0x2a443c884c309ce)) (q (w 0x2f1627f875b0f2e 0xf1c2828b9b0ac1 0x1e442618bc509de 0x1e2a1e3c7971522) (w 0x108c1868441086a 0x2be44918a65071e 0x275446e88e7112e 0x1e545cd86510ca6))) (q (q (w 0x1e4c27886570a0a 0x1e442618187078e 0x2e6a1e3c7971522 0x108e3ad852d136e) (w 0x105427381851625 0x131c26484ef0776 0x15342ab85590a9e 0x173c44b87e10846)) (q (w 0xab42ee85df0bc2 0x1c6c3b684ff0eb6 0x17f2329c7970e8e 0xccc29a8355098e) (w 0x155c4a68505083a 0x225c46b892310f2 0x177c2f188dd0fea 0x107627882ad0bba)))) (q (q (q (w 0x17f6278818f09b1 0x1db4329841d0f25 0x224c3cb81870f1a 0x308c09b43c7878e) (w 0x21442ef8897109e 0x19140d485e311ae 0x27140a381cb030a 0x178c46b8b670f22)) (q (w 0x1cc438d878d0eda 0xec60b46538f2e 0x1e444e28147039e 0x21463cb8b670a0e) (w 0x26de2ab8c211735 0x139c32281bd10a1 0x67c46b81851796 0x1fd44db86870d0a))) (q (q (w 0x28a42e787e70f2e 0x214615682670562 0x1d6c3f18c190fe9 0x1f9c514865310a2) (w 0x3f414846538e62 0x26de2a2855690a3 0x1cac27789c58a0a 0x1774328867d055a)) (q (w 0x194e1e387970ca6 0x4e40a38bff0c89 0x180a514c735096e 0x15342a8850905ea) (w 0x5243c88a290982 0x139c0c281cb02a2 0x1cc438d876d09de 0x235c2f087e10e8e))))) (q (q (q (q (w 0x13045144bc58bc6 0x2f145b385050f22 0xab439885e311ae 0x17741564a298fce) (w 0x194c3cb88931452 0x2b22329c3c70f26 0x1e441be84b700ae 0xcc41aa84c1098e)) (q (w 0xac44a6850516ce 0x4dc2f388d70bee 0x9e413e86870d0a 0x1e343b6841d0aae) (w 0x151c27881870e36 0x302c26c875b0312 0x1f9c46e87f51246 0x15e2788797030e))) (q (q (w 0x141427889b70839 0x15c328867d0313 0x61c3c6876d0f2e 0x194c27883c70e62) (w 0x1e5c449841c80af 0x194c0c3878d0eda 0x544254405780ae 0x20921aac7910986)) (q (w 0x6942ce43c780a6 0x15341dc87f08a8f 0x1f8449285f78aae 0xab42ef85e1112e) (w 0x81c106825f04ce 0x1e545cd85130a2a 0x1c6c3b6848702c6 0x264c4364653830e)))) (q (q (q (w 0xb341ba83570ef6 0x99c60e825e936f 0x196c2f38a29855a 0x51c4db89ef0a12) (w 0x1e4426186390952 0x173c0c387f50ca6 0x194e3cb88e70fa2 0x58c1e3c3c71105)) (q (w 0x12a40a383c693df 0x1fd44f787910986 0x1d6c3cb87d1030e 0xf1e39887930ca6) (w 0x194e3ca8b9b1599 0x225c3f085f70ab1 0x82c15685df0bc2 0x1e545cd85130a2a))) (q (q (w 0x17de0c3871b0eda 0x196c4f7c5e70559 0x18e44db8509159b 0x17dc24387910986) (w 0x239c3e881870fea 0x1d1c02b88930f2e 0xf1e3c98057078e 0x14243bd8379057d)) (q (w 0xe7c3f888130c1e 0x110420d83b90f16 0x235c2ab855909ea 0x1db42ef85e3112e) (w 0xafe1c7871b0f1a 0x99c12f81470205 0x83415f82b1055a 0x144c28a807d040e)))))) (q (q (q (q (w 0x1f9c0c387951736 0x40e3fa879711ce 0x16642a583bb0ab1 0x13d417783570c06) (w 0x1f8446b8b670a12 0x177c2f085e3112e 0x130c38d878d0eda 0x28a415843578f2e)) (q (w 0x3c0a3814b06ae 0x1e4426186390952 0x173c0c38103090e 0x40e3fa87970fa2) (w 0x106e13c827d0829 0x144c1c78bc110d9 0x1e5c0c387951736 0x99c15645998eb6))) (q (q (w 0x52c31e83570bef 0x18e4254800f028e 0x166424387910986 0x1fd43cb81030eb6) (w 0x3e47387d1030e 0x1f410582bf0559 0x1e545cd85130a2a 0xd52081c797030e)) (q (w 0x1e5c4498103090e 0x239c3e881870fea 0xf1c02b800f0e8e 0x1db420e400f8f26) (w 0x40e3cb81870f1a 0x82e45e80531105 0x88c14e80db10d9 0x82c3988c0b0eb6)))) (q (q (q (w 0x13640c281031126 0x23740c384f10fea 0x3c2688489091a 0xc9c441400f80ae) (w 0xee43c589dd1072 0x1e540c383b50886 0xbd42a541038882 0x40c3f885f50a12)) (q (w 0x155c19d84f70ada 0x121c3ca8b9b124a 0x40e38d878d0eda 0x11044de82ed0c31) (w 0x1db430989b308f6 0x1e5c38d878f0f1a 0x10541dd87e88417 0x1dec1bc89bd0c06))) (q (w 0x142428283750416 0x1b2408187910986 0x1e5c53f827f04f2 0x15c38d878d0eda) (w 0x43c33e866d0ca2 0x3c2ee82ad0562 0x578f26 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(7,227063513137200),(30,11677712430),(37,193138595101796551330933891078),(43,117654858416176),(69,963870386016215063),(95,534854176828931903333271257224),(101,133604085973038),(126,963822552831238171),(137,5756068777307792465944),(155,14905419600110310195234),(169,255045873673483133110347685906),(171,10847005300604660940839),(172,10847144907794660253702),(173,10847144912192706764806),(195,14362107990),(196,7708226809830539822984877329367088),(199,247605539200129040543652315170),(200,1342130966160048171),(201,1342130966965354539),(202,842269349196808334),(203,96768768712846),(206,1058470170937868475),(207,130873009199293903900368938),(223,71335036004909221902876815),(225,11584821018158692687911),(232,133606435250206),(242,14905419600110645796898),(257,8412692695292820635790),(267,14757656497436332810258),(268,11289920813158069854226),(269,11289920815357093109778),(284,8966135553749580988598),(287,133605830893746),(290,73751338014049648795418772),(298,6899915550115629490349),(302,828762946816860199),(320,100949254004974105169363023),(329,423370803921633306),(338,12685099164),(339,4243233078744483151910),(354,1040457423172321486),(364,27506272499040244306853919),(365,12027664488512367419398),(366,12027736546106405347334),(385,118211527385238),(388,8966167083895043580058),(391,2028466291749516073564784185065478),(392,8929264583050610270409),(394,1486237360290627659),(395,32039412254177977467813894),(396,6775141880085588885621298107613254),(416,129207784546474),(418,6863017556719449718934),(422,15906209933),(430,87967172075601),(448,1026937277300465809),(450,1035945575932575886),(458,120960977158219),(461,12618090908207934595091),(462,1612413472376422503),(463,12470404365078758055954),(464,12470512451469814947858),(465,12470512453668838203410),(485,8966144560948835467414),(490,73752592536779443454320793),(499,36574249222369283047620663),(522,32946327961798488759795746),(525,36574027811892556764487714),(528,1630397080600928354),(529,6369258515677293494308329921355862),(537,3468343687822224605201),(576,194620672491619),(577,194621209362531),(578,194621209395299),(580,15705358563),(581,16242229475),(582,16242262243),(597,36573843430029008950460454),(599,7890624895218626162051306549002280),(604,1044962122311188519),(613,2434149150677748454006948261855266),(614,128108541313191),(615,15638003880),(617,896331460222980056011221336171),(623,36574286174413574424428624),(636,15906717868),(637,15906472108),(639,129207784399023),(651,1860050425496617010),(653,423388948615282714),(654,1058466322915647630),(668,13724918087124272185396),(669,15638143153),(670,16443654356),(671,16443654324),(672,16443408564),(675,129206509232294),(676,13577348622738778431536),(682,208914994782300),(686,3539038),(687,1751936541212688390),(688,24764121196),(689,1769950939722170374),(690,133605830852786),(691,14315123789751604543522),(692,1823994135250616326),(693,1842008533760098310),(694,15089887040847405711394),(695,1612380482732572742),(696,3449143),(697,468418345470132256),(698,3514655),(699,3547451),(700,19441987909594579362542394847122489378),(701,1058466322848276625),(704,3383583),(706,2810143),(708,36573695815546221785268258),(709,3547423),(712,3318049),(713,3350817),(714,14499591230488700059682),(715,14647165183078376472610),(717,3187043),(718,113811198918822),(719,3186983),(722,3514715),(723,3186987),(726,3350827),(727,1445681871819456550),(728,2973999),(729,16926990832651539952484374),(730,113813010899089),(731,1508732266602610702),(732,3547439),(733,3186995),(734,4243016880121228558358),(736,36272091640008663909163026),(737,3383607),(738,35063091988392191936053318),(739,117659421892654),(741,1292563332980850710),(742,8966104026902922125513),(743,3383611),(744,51681006338074),(748,25300500512),(749,16443482301),(755,3547457),(756,133606502392039),(757,1058466323251216591),(758,3187015),(759,14647165200672710262850),(760,3318091),(761,14942313105852063088706),(762,15052993570294320398402),(763,21476352048),(764,1842027226665984034),(766,60149737274712662657345770250830151714),(767,3318109),(769,36574323072387726801436706),(771,481935193277063182),(772,3514703),(774,10551929453568162258970),(778,4219253764885110406635521900691482),(779,3449175),(784,481935743771099215),(785,2842911),(787,120410617757883),(788,247616118703174372530829410332),(789,133056746512539),(791,396364600662482975),(792,11437373169657520209951),(793,202317321011280),(796,1612355193965133894),(798,1094477526137757862),(799,8966176092744169619654),(800,6308692000),(802,129207784276138),(803,3023211),(804,1026942225773895887),(805,3481963),(807,122408203798455938494070850),(809,916148776979019541474863177783),(811,73450582433776573786939478),(812,1026942225773822109),(814,15237533085669964701778),(815,128649974456375),(816,3449203),(819,297140974714950986839901093940),(821,101167351095319),(824,29058596896),(825,119858445148206),(828,129207784677578),(829,134706080940236),(831,3121246),(832,51681006272538),(836,109962371203209),(837,114363102478407),(838,3407966),(839,129758144315567),(840,13356541721272637874250),(841,4243215057748501389391),(842,27649802332),(847,103366643802266),(892,15638077608),(905,262473513392659557448776220706),(917,15839617250),(919,118210788794518),(921,100059383775257),(922,8560329705972183711912),(924,1089973376687325334),(925,1058448728716075162),(927,1094503917571096746),(992,1094495120471548102),(993,11678122033),(994,196819561537603),(995,196819561537571),(996,8523422700980246069390),(997,113813011112078),(998,13577587343758350671952),(999,11142049619144025038865),(1000,3383655),(1001,2629919),(1002,6308626464),(1003,19260637216),(1004,10551947470165694996502),(1005,1020159310901284993233670651938),(1006,1058459725644292241),(1007,28411823012470417455759374),(1008,3449209),(1009,1094503917235429559),(1010,1094503917638443206),(1012,1693419988130259032),(1013,8486484160886587252763),(1014,3506270),(1015,2842718),(1016,36574027906474746008993826),(1017,423355959239426062),(1018,3383390),(1019,544992735825428536),(1020,3088695),(1021,7181418588),(1022,1094503917571113162),(1023,4464634540025912688710),(1024,12618090910408166268998),(1025,544999332895195192),(1026,114363102478511),(1027,3481959),(1028,117112015798416),(1029,8486326530506415726742),(1030,544999333499224152),(1031,8486470664938361307336),(1032,1855549574715605048),(1033,1058466873409683663),(1034,1026924631440031901),(1035,100615380738099),(1036,1040456873416392902),(1037,1094495670428688586),(1038,120960977592518),(1039,4464598511226074816544),(1040,544992186069549104),(1041,129758144512043),(1042,1058448728514674830),(1043,11142297321521979711530),(1044,1094477526137757846),(1045,3947963552182848315406),(1046,1094478076094898346),(1047,175925618925600),(1048,423369154989801494),(1049,232747236229651964539936358414),(1050,66528171769948),(1051,1058439924568932382),(1052,8929215044004330766538),(1053,108205613165563492789141574),(1054,3440734),(1055,2941022),(1056,10551947470165694996494),(1057,6863017558368784269427),(1058,1040440377856114857),(1059,11142315338119512449038),(1060,113812742217870),(1061,282280554095039643588122443794),(1062,1396182408629731366),(1063,208915330334773),(1064,94908572474101185462485025),(1065,3023207),(1066,3984965150913935835206),(1067,4464594007628595003440),(1068,129758144102575),(1069,1040450275608510671),(1070,2629947),(1071,247613398288011824690650169360),(1072,1044962122311065775),(1073,3468204076233776087054),(1074,4280162598437968633911),(1075,3481935),(1076,3121473),(1077,25503309940),(1078,14631485535),(1079,544992186069614648),(1080,3416379),(1081,157783878352922),(1082,86322065391674),(1083,58830180974640),(1084,25502244956),(1085,1040449725382910154),(1086,3481903),(1087,3948017595378376761358),(1088,125358554357967),(1089,14362984543),(1090,14362075215),(1091,544998782736465952),(1092,29058531360),(1093,1040456873416532166),(1094,94909679945352030904270907),(1095,3383639),(1096,423364756406321166),(1097,117659958689849),(1098,1040432131183337622),(1099,3416445),(1100,963869287847886934),(1101,14315123807345938333762),(1102,120960977592474),(1103,133606032556210),(1104,16309330098),(1105,12617998514),(1106,1062978718233223343),(1107,1094504467595583658),(1108,16617195862012035748447704936427544591),(1109,3416411),(1110,1094503917571162290),(1111,2744607),(1112,114363102445711),(1113,13960339654),(1114,15369683039),(1115,113261375381550),(1116,120960977617103),(1117,1044962120432017583),(1118,1040432130981970062),(1119,8486484121853924925523),(1120,14630715487),(1121,1612355193964904486),(1122,13825409119),(1123,14362280031),(1124,1053905541636317214),(1125,1089999759597133854),(1126,116560246309013),(1127,16309330130),(1128,102816149790862),(1129,792376533715117477120902103090),(1130,1035930179346415643),(1131,3481969),(1132,8006855317920656318642),(1133,15906513068),(1134,3383659),(1135,4464630038625644118090),(1136,1414189110826229786),(1137,522480785942134866),(1138,792727553399988360),(1139,3383667),(1140,3039553),(1141,12416630957),(1142,25568935968),(1143,63777848885280),(1144,8486484158686758821927),(1145,3121515),(1146,486447590205521994),(1147,203966655561808),(1148,3039543),(1149,123615100291544634567647238),(1150,102816753819802),(1151,25300992108),(1152,4464634542775094444088),(1153,265739869027041306),(1154,265743167696142362),(1155,1400645325454360590),(1156,247613398103517356855681761286),(1157,247607957051759260403119570950),(1158,2170465435547780508135207559380998),(1159,7852679198),(1160,3416435),(1161,3088755),(1162,216198623455870990),(1163,1666398390298755122),(1164,2176941007070529142798),(1165,10201014327),(1166,265738769112760346),(1167,837765196256469035),(1168,129207783759947),(1169,199018786078794),(1170,208915330392156),(1171,13208332681418425950255),(1172,481935741623328794),(1173,31435871654542306642878486),(1174,15772434587),(1175,15772434575),(1176,1693419987257720888),(1177,544987235649716256),(1178,13651108582383788974135),(1179,297140974715023048830978760738),(1180,3984978658961421320218),(1181,103915594293390),(1182,96218677321870),(1183,1414193508872806426),(1184,3416427),(1185,51681006338090),(1186,8412683686994054316182),(1187,1035946125889749142),(1188,118211393167510),(1189,1094495120404332698),(1190,202317320814640),(1191,3449191),(1192,1040449725315760270),(1193,129207314784410),(1194,13960339611),(1195,1026942225773961431),(1196,208922980810851),(1197,8412710711340798935190),(1198,8412710711340798976150),(1199,118211594494102),(1200,826975079550868842794516340767),(1201,99517681959056),(1202,125358889951436),(1203,1026942225236975816),(1204,125359158419656),(1205,13872496542212252172313),(1206,7969961829225159319755),(1207,3023159),(1208,1914089222441615402),(1209,1914056233065988110),(1210,126456253759655),(1211,1035928531555958934),(1212,824256049930616982),(1213,2028404386284037923462673126932486),(1214,2028466290842674116885172300431366),(1215,1042418959786412277014991396902),(1216,1094477526070509718),(1217,1094477526070542490),(1218,120960976511003),(1219,16617195862012337906097615151594356742),(1220,2028456387322359838346025126608914),(1221,119311374598343),(1222,1094495120471548054),(1223,133605831188693),(1224,1094498968963555482),(1225,1058466322915647686),(1226,175929981050912),(1227,6715398548333900587023),(1228,93468153200689),(1229,1094498968359362743),(1230,124807925784691),(1231,247615514129579597174357114886),(1232,544998783139381304),(1233,10551893412126692425745),(1234,1382641371768307718),(1235,127007620407462),(1236,1099011915513651410),(1237,14765744338),(1238,109412682498185),(1239,3473502),(1240,58830852178000),(1241,125358889861273),(1242,2028466291749552967052931537059858),(1243,8670933537196320890951),(1244,86441664356061815668711446),(1245,8412692696942356586638),(1246,940931148387020655640126701602),(1247,534850549165912247018506551433),(1248,1711543786435682336),(1249,1950089428668399638),(1250,14021182887209833275440),(1251,1099011914909311159),(1252,134156727762995),(1253,133604756594739),(1254,423355959239458838),(1255,3468343687822224572433),(1256,1094503914618151066),(1257,126455716888743),(1258,7785513054),(1259,1414162721943052317),(1260,3468397745861227175958),(1261,63778922938460),(1262,522480785271013458),(1263,14315123789751940145186),(1264,1950125162796302374),(1265,120960977658069),(1266,133605831123122),(1267,114363102486726),(1268,59379802374192),(1269,3514711),(1270,122407096840658888262115334),(1271,29058596912),(1272,8486488679886492393677),(1273,125359158263965),(1274,3547447),(1275,4464535452035131523097),(1276,990910679237206161),(1277,8486475169637500305608),(1278,120960976576587),(1279,118211594469465),(1280,1950088878576943126),(1281,8486466158589753508040),(1282,94911671576630320288858138),(1283,8966158070098450620623),(1284,133605831114962),(1285,12765628834200219279389),(1286,8486331036855090659496),(1287,11437373169657520111647),(1288,8966176092744169717970),(1289,102816485294234),(1290,1044962122311065769),(1291,65288783422205408773849233),(1292,1526756559844163590),(1293,1058470172011749578),(1294,129207314825421),(1295,8560329705974331457736),(1296,940939010906204986586681794586),(1297,73450582312183786861117594),(1298,12765561280205473407007),(1299,819754099772031030),(1301,127006881423399),(1302,14295613486),(1303,127000640020519),(1304,1058470171944542412),(1305,145657470096019569166547312004427082432546),(1306,100067437764751),(1307,8486466158589753516232),(1308,1040428282691272873),(1309,118761685434451),(1310,1558295504352436253),(1311,8929061902373466046630),(1312,1094504467595583531),(1313,229255959904348),(1314,13873608934620693921833),(1315,8929206035155875692742),(1316,1666456668710273139),(1317,1094504467595583690),(1318,972895730301067417),(1319,12322848430735546228806),(1320,127558852821063),(1321,1378133375638200343),(1322,222109000056931),(1323,202317119479885),(1324,120960977551517),(1325,133605428519127),(1326,129207382007965),(1327,1630361895557636173),(1328,7674566195825435836552),(1329,1040450275608510665),(1330,1711434386572664924),(1331,1094495120404332701),(1332,129207382007995),(1333,129207784669403),(1334,127008761258150),(1335,9039940540592490430638),(1336,16443408573),(1337,1089973926376063130),(1338,226503153811488),(1339,103366643761309),(1340,129205234262173),(1341,1090000317138518221),(1342,118211594469399),(1343,21475827753),(1344,13872496542763484381233),(1345,102816284008621),(1346,8412701699742960402574),(1347,25503178868),(1348,1094478076094898330),(1349,1914087023150121030),(1350,9003105606939157643476),(1351,71636529436903901433528456),(1352,127008761110703),(1353,114363101438023),(1354,8929282601847367581903),(1355,1044962122311327951),(1356,8486479672687237652682),(1357,113813011087505),(1358,8412701696994047139994),(1359,8929206035155875651785),(1360,114363102478507),(1361,129207784571087),(1362,990912328505090250),(1363,1094503917571219669),(1364,10551929453568162258958),(1365,282280554205729115229634494482),(1366,1026942225639629000),(1367,129206576603278),(1368,1058460275534569670),(1369,127008023118031),(1370,86441553801713007995387935),(1371,1058449279075868826),(1372,113813011087535),(1373,1067478470241165512),(1374,12618090910408166268950),(1375,119861331804371),(1376,1035927981598785678),(1377,62871485144761566481203340),(1378,932341891634348177),(1379,114363102478481),(1380,1360178899908419598),(1381,58830449508426),(1382,24763629616),(1383,1067482319471370445),(1384,233662126358576),(1385,128452353312716612721983535),(1386,233653402353738),(1387,103915862720668),(1388,103915862761628),(1389,1094498968359354550),(1390,1094498968963571890),(1391,1089973926376104090),(1392,1040432681274695830),(1393,8080642289268698595479),(1394,968388282986971311),(1395,1040455772025569454),(1396,127005875372207),(1397,166579971375130),(1398,15906611372),(1399,1040450824424702118),(1400,1040455773166624934),(1401,8523422700980582056135),(1402,127007620407335),(1403,8929260061856581927062),(1404,13651113095330943262802),(1405,129206173147179),(1406,1878064824006098994),(1407,423364756406353958),(1408,11437499272096421175334),(1409,125908511481958),(1410,3652689537967054798854),(1411,1044962121573064870),(1412,1067464173972308110),(1413,1058470169796755610),(1414,1040450275608436886),(1415,8929210537655118815386),(1416,133055739773139),(1417,1414162722278776874),(1418,1040450824827379878),(1419,126458401571015),(1420,79170139185167),(1421,113259361722383),(1422,13825851438),(1423,100949106390486919353589774),(1424,1657381842778980369),(1425,423364206314962958),(1426,3468343696068628963350),(1427,12617969311018801094687),(1428,927843788289327131),(1429,1089970077414260850),(1430,96768768688283),(1431,11812593703),(1432,11812593830),(1433,133055739805907),(1434,98967590600734),(1435,544999333834850360),(1436,1040455773099507878),(1437,1094503917571063974),(1438,1094503917638443174),(1439,8375664084311025746090),(1440,101716571013289),(1441,121510666354899),(1442,833262149740863630),(1443,68626182512962874401846726250250027067),(1444,299616854350871959857212489762),(1445,100949253964441708053258310),(1446,1089984367642452046),(1447,1089999760805240938),(1448,1089950282781990928),(1449,1089990964712218714),(1450,8486321992267675230262),(1451,833262699832221838),(1452,1058470170803527855),(1453,121510666248348),(1454,15704367134),(1455,972895731106365592),(1456,102816149790865),(1457,125358554357905),(1458,1657391190574424112),(1459,1657391190574424111),(1460,486447590205538346),(1461,104576031423286146071388186),(1462,990912328639144093),(1463,599232500292505206097327014088),(1464,13355929156955920621615),(1465,1094503917571219657),(1466,8523233530552564129959),(1467,129208119345182),(1468,8523413685532976595112),(1469,65288783476248604570755208),(1470,7600878243190485016591),(1471,119861331779735),(1472,73450914556265487358607560),(1473,13208386729564038815782),(1474,96768767614991),(1475,224308023345251),(1476,1925349),(1477,8486475169637231820950),(1478,11812593819),(1479,127008760987814),(1480,1058472370967756987),(1481,133056342933609),(1482,128658296356969),(1483,98967590600824),(1484,1058472370632253582),(1485,1089988765688963158),(1486,13355924648408021327914),(1487,1094498968359288949),(1488,1058449279075877039),(1489,968375087236792473),(1490,1094498966815842487),(1491,73450877460089516103991465),(1492,13651113095330339184727),(1493,1026942225639727261),(1494,16242221173),(1495,1089970077414260853),(1496,124806650757288),(1497,8412557571359201657000),(1498,100063410806838),(1499,111613048217770),(1500,1693419988130259000),(1501,1099011914909573335),(1502,990912328102273181),(1503,1098993769745629214),(1504,129207314825403),(1505,68915671624569631903293594),(1507,202326045163568),(1508,968374535332282392),(1509,129207784317098),(1510,79168125919262),(1511,1040432681274720431),(1512,8965919312239735300122),(1513,927798153926205470),(1514,133606165790750),(1515,127001244287006),(1516,62476170260688123431504759353724174370),(1517,36574249280924876914024527),(1518,11437499272096421175318),(1519,133605361377451),(1520,66801232180508277658476742),(1521,119856968753176),(1522,113259898986520),(1523,927840490828922958),(1524,8486430115490425069607),(1525,981870484633411611),(1526,1035927981665935528),(1527,96768768655403),(1528,1035926881885814886),(1529,8633913996085943459883),(1530,85768014356507),(1531,13825204315),(1532,6862891406993494630427),(1533,134702725243035),(1534,1035927977906790439),(1536,21475221536),(1537,94911671576630320557309996),(1539,6774904233074746505169469876854798),(1540,747786514375139103323181146126),(1541,1630361895557357615),(1542,62870562861605474578579596),(1543,126454038577185),(1544,1099011913835569335),(1545,481936842477142033),(1546,8744693534779314937998),(1548,1090000317608280159),(1549,269897830263117157667541680162),(1554,124829228619986729459089515),(1555,64684025391506263173300304),(1557,129207784661162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563694,get4 s2563694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2aba081c83f0951 0x13c40c4420b809e 0x19440c3878d0eda 0x15c3cb800f0cfa) (w 0x239c27e8810801f 0x1d1c449865310ca 0x1e5c5cd8795030e 0x13bc5a3866c80af)) (q (w 0x6263cb8b370a9a 0xee420582f10c71 0x20d44ee880d100e 0x17e430f8c19135e) (w 0x130c0c4827f04f2 0x2e6c02b8a910f22 0x61c38d878d0f2a 0x1e5c00781ef0e62))) (q (q (w 0x1f84211854c857f 0xd562ae883d0aee 0x148c2b38207095d 0x15c42a6852d0a6e) (w 0x13bc52043578fc2 0x108c07e85570522 0x17842e98683055e 0x1c6c3c6835506ae)) (q (w 0xee63a384a10eb6 0x15dc44b84230aad 0x21321e3c55d0d1a 0x148c2e982070ae2) (w 0x10763a3852d0846 0x9443818101055d 0x155c34385e713ea 0x12dc0a383c7083a)))) (q (q (q (w 0x224c1dc84c109fa 0x7e40fa8a910e8e 0x1e5c00781ef0e62 0x12a2080c75b057e) (w 0x201c0abc63902ae 0x16a42cf8c030baa 0x148c2cb8567040e 0xee6261852d0a6e)) (q (w 0x28c20abc4c302ad 0x26bc43688830fba 0x159c2cf8157100e 0x91c1dc818904f2) (w 0x7d40c3871b0f1a 0x1aa40f7873103f2 0x1e4c15f800f03f6 0x10720c4c7970986))) (q (q (w 0x214415743b9965e 0x139c2f38577030a 0x2cdc2a684ef0cee 0x62444983550772) (w 0xafc08087910986 0x3c0f7873103c6 0x4063ad87970f26 0x15342d085370b29)) (q (w 0x20f440387e102ae 0x28120c4c4c3135e 0x15dc469884b00f2 0x167c0ab86430bce) (w 0x6242cb85670b52 0x7d40f781f90f2e 0x1e3438d8187001e 0x51c5f78290857f))))) (q (q (q (q (w 0x1f4415784a901fa 0x19dc33685e70aee 0x62415f85370a9a 0x78c0c3871b0f1a) (w 0x7bc39881f903ea 0x6263cb84c3001e 0x26bc441857b10d9 0x159c2cf8157100e)) (q (w 0x122c285818904f2 0x1e341238ae90f22 0x7d40f181870e36 0x1aa40f7873103f2) (w 0x1e5c3c9800f03f6 0x140a0abc1010eb6 0x26f42fa8189866e 0x14d417885f90c06))) (q (q (w 0x18e42a685510a6e 0x201c2f388970fc2 0x1574346883d11ae 0xafe26181f9135e) (w 0x26dc17886030a05 0x1f8446b86391262 0x17742f085e30fa2 0x130c0c3871b0eda)) (q (w 0x51c562877a86ab 0x61c31c84a905a2 0x15dc50243b98986 0x78c30183b90c86) (w 0x7d429b85970b52 0x1e4c1aa82af01fa 0x61c3cb82bf03f2 0x1aa43b6878d0e36)))) (q (q (q (w 0x3c0f7873103f6 0x55444282da878f 0x61c31c84a90772 0xd7449843b98986) (w 0x1944336855b0a06 0xee431d87d1112e 0xd54157810f078e 0x78c29b85f90bf6)) (q (w 0x1aa40f7873103f2 0xafc261874703f6 0x1e4c02b84870f22 0x1d6c0ab88930202) (w 0x1c6c0c3800f0f2e 0x17ea1aac76d0f1a 0x234c1dc82090bf2 0x19b42f385770fa2))) (q (q (w 0xafc1aa854d0cee 0x15c24387910986 0x4040ab87471126 0x1c6c3c6876d0eb6) (w 0x7bc39881e3030e 0x1e4c00781fb0d52 0x2a042ab41018f2e 0x1a3441e88970fc2)) (q (w 0x58c24388931736 0x55e3cb81ef0e62 0x55c3c884c30205 0x7740a380511106) (w 0x40427f81a303b2 0x7bc39881e3030e 0x1e4c00781fb0d52 0x6940ee41018f2e)))))) (q (q (q (q (q (w 0x19f4612877a8207 0x2e6c4ea855717b6 0x61c27886570f2a 0x1aa40f7873103c6) (w 0x4043cb800f03f6 0x1cc4548879102af 0x15e215fc00f03de 0x213c2ab84c70666)) (q (w 0x225c1ab89230ab6 0x26bc346883d0c96 0x144441435589e2 0x193407e867086af) (w 0x7740c284d91272 0x13c402b835506ae 0x61c38d878d0eda 0x1cc40fc81f503c6))) (q (q (w 0x3c0fd86a903de 0xafc44987470f2e 0x17f202bc1570202 0x1a343258897109e) (w 0x234207ec4f1135e 0x1c6c3c680fd06ae 0x4040fc81f5030e 0x1aa402b875b0f2e)) (q (w 0x7bc39881e303f6 0xde46134057801e 0x16d42fa877b098e 0xc3419985f9077e) (w 0x248c427855b0aae 0x26bc346864b112e 0x61c38d878d0eda 0x1aa40f7873103c6)))) (q (q (q (w 0x13c43cb800f03f6 0x212444140fd8202 0x3f41ab81df0966 0x1aa40f7873103c6) (w 0x15c244800f03f6 0x65a007c10109a2 0x14c0ee4057809a 0x4061968b9081fb)) (q (w 0x21b20abc4f116d1 0x2c820c3c883064e 0x27941d6419783f6 0x22ac51042bf8a56) (w 0xdfc4f84355912e 0xd7604a855e86af 0x17420edc18503b5 0x7bc3ea43b98422))) (q (q (w 0x1076067855e878f 0x23c1ae44238ace 0x12be0c6894286bb 0x5445b3896f1099) (w 0x120429885148af3 0x15a2298c635026e 0x22c3814595808a 0x166611f82608b2f)) (q (w 0x13b449780291509 0xa3403c8aaa8b43 0x19ac14745a98522 0x17742c085cf0fb2) (w 0x14622e7c0d30562 0x60450a45d388fe 0x8d411d825e8bab 0x183e02488408bfb))))) (q (q (q (q (w 0x184e0c68aeb108d 0x1b7a30cc52f0de5 0xe5c48b461f84e2 0x86e4d2821a8c9b) (w 0x194e14f82a1144d 0x28f232bc1a114ed 0xae41f846718fde 0x77c01e46c9856a)) (q (w 0x78c01d8147038e 0x4cc03c821a838f 0x1c6e029893c8437 0x249a398c03f10c5) (w 0x9a42b347dd85aa 0x1cc60f687308fcf 0x772408c03f0d31 0x2df437d483f83fa))) (q (q (w 0x246c39986c0909f 0x22c04686ba8e67 0x124085485187ae 0x7fc0ae81de90cb) (w 0x22460a88890910b 0x224e0a882d5054d 0x234635b82710d41 0x1dd2469c2710c81)) (q (w 0x249e15c876f0c42 0x234e37d88d30e21 0x16de0a885b7163d 0x28fa49cc2070ba1) (w 0x714420496f82c2 0x1fb43ea86810aea 0x99c13149a581a6 0xc4c35949b7828e)))) (q (q (q (w 0x1e2c04c874893e3 0x28560688908940b 0x3ba510c0d30e81 0x2040774a298072) (w 0x29de0ba82629483 0x285a48fc91f0f79 0x15f404e4a17850a 0x15f617b8666813b)) (q (w 0x1422333c1ef1265 0x241c1294a818fe2 0x2b160188068920f 0x2d9a575c4fb09d1) (w 0xb542564b3789de 0xa8414f8b34895b 0x2da62788784968f 0x2df6372829f17cd))) (q (q (w 0x1e2230fc61f0de9 0x2e5a5c8c74504e2 0x30a5e2ca2704e2 0xec0364bdb8102) (w 0x2ffe0ba816697df 0x70e10881c31601 0xa1453bca770181 0x305e0ba80c0980b)) (q (w 0x10f618684410879 0x2e0a0d8c1b10289 0x2ee43de4c1982a2 0x211c3c24c1d8f6a) (w 0x2fc5d14c1f8eb2 0x12437e40bf813e 0x20ac37e4c218eb2 0x30960f886a69847))))))) (q (q (q (q (q (q (w 0x309e3d180d30ed1 0x12f2614c79b0289 0x1abc0a24c2d859a 0x30c601f86a2985f) (w 0x156a51fc5fd147d 0x24bc5cc4c3396d2 0x1f8e24387e2986b 0x10ec21f851f0cf1)) (q (w 0x1aac06986a2986f 0x30e60858107007e 0x21ea21bc0d7086d 0x206437c83110652) (w 0xb945818a971116 0x4ec4b746f98942 0x30ee24d84b492df 0x262a61ec2e507fd))) (q (q (w 0x3243ae4c3f87ee 0x2a042834c418dc2 0x2f41e488cc9503 0x233604f8ba307fa) (w 0x1ba25a7c4f1169d 0x276a621c9b90fb2 0x5f425b4c4589e2 0x21f45644c4782c2)) (q (w 0x30453b80169893 0x1b4183801894ef 0x6f41a6406780ce 0xc1e24d8308837b) (w 0x214202bc1fd00ad 0x119458f4309848e 0x21462308b4a869b 0x288a4b0c46512c1)))) (q (q (q (w 0x124c2654a23843a 0x63e098818e8997 0x1cc258fc1351691 0x117c60347318236) (w 0x25ee099897a88bf 0x224a592c4691649 0x4ec5d3446588ca 0x2d2609c8bec9127)) (q (w 0x2daa219c4690865 0x125c58f446188c2 0x2d2e0138b0e963f 0x5125b5ca650d65) (w 0x2f4c38541b5836a 0x45e08b8698974f 0x45a089c1130d75 0x1e72088c1130222))) (q (q (w 0xfbc55e811785aa 0x2fb62788b6497a7 0x1db2603c37b0699 0x33449446c98d92) (w 0x312e0dd86449253 0x85a626c163171d 0x18642ab40038006 0x155c2238618842f)) (q (w 0x2d4e2ab8b530ab6 0xb6a627c5350be9 0x25944fd42db8bf6 0x155a2fdc3ab143a) (w 0x5dc37c4c51882a 0x308a37cca9715e2 0x2f3434d870106f6 0x24a2611cb1b0e1a))))) (q (q (q (q (w 0x1c3436c8705088e 0x298c16549298dfa 0x26ac4c78a0894c7 0x47434d4c538756) (w 0x44608881130db2 0x44e5fa8beb0e09 0x4761b7802d03b9 0x72a62ac04d0205)) (q (w 0x288c2b241cb83de 0x315e11189d10912 0x202e111880b1301 0x13a41b781b911b5) (w 0x694195805303ba 0x31661e785248373 0x316e14e81851229 0xac262ec0d50db1))) (q (q (w 0x179c41745af8b5e 0x31862858af698bf 0x2cc2615c1a51855 0xc9c1c24c6383c6) (w 0xb0c1e18b8a98cb 0x4d428c4b8b8762 0xb45504c678266 0x24bc5e581dc9543)) (q (w 0x174e1cb85d29797 0x1c325c5cb8b128d 0x2f2a634c7010c42 0x1244234bcb834a) (w 0x31b60d5884a98d7 0xe12637c1e31659 0x25da638c02b0046 0x11843804c738a3e)))) (q (q (q (w 0x252c1c24c758e1a 0xa3a63bc32900a6 0x17942eb82af102e 0x205e1d488808bcb) (w 0x31e638684670f25 0x2fdc38284690ef9 0x31ee1938a8497ef 0x171248cc18d1231)) (q (w 0x15021ecc3d907be 0x11a43c043df881a 0x11a43c14c7d8e12 0x4643634c7f8e16) (w 0x1e74231870a9903 0x1c24231879a9907 0x23a64748916990b 0x7bc37e844110fd))) (q (q (w 0xe14233843b0076 0x18f4194800f18e2 0x8fe12b823e90ff 0x59c12d813b0ac9) (w 0x8fe2e3823f10fe 0x8fc12bcc7118ed 0x1bf211fc48918f2 0xec02787c31232)) (q (w 0x171c007838508ce 0x202c4bb82070652 0x8fe11f8c7904ae 0x220a43fc1a10539) (w 0x7bc4f4423f847e 0x11042e38a0d04ce 0x13a427784fb0272 0x9421f843b0a3e)))))) (q (q (q (q (q (w 0x31940298c71186a 0x220c11f8357064e 0x150409f8aea847f 0x10d42278bdf0a4a) (w 0x314c2448a1d065a 0x13a21abc23f0756 0x246616f8c7f166e 0x194448c81e11639)) (q (w 0x96c46286390fa2 0x2f7c166847d06ae 0xb7c63f894b0046 0xcb421a844f0596) (w 0x28744b283fd0f82 0xeac4678c530912 0x22041b5423f847e 0x246620683f706af))) (q (q (w 0x27a62068b7f1411 0xe9c1fc88811165 0x1d745f58902941b 0x240e0f7892908c6) (w 0x14240a582791835 0x230c2ab854d0a96 0x1f8446b87c70f8a 0x17842f187d1112e)) (q (w 0x130c15885dd0bbe 0x1674087867303de 0x52e5fb847b1542 0x235c2848c630f99) (w 0xdd41c3854d0cea 0x23040a584c304fe 0x96c29682cd076a 0x14ac29083fb1412)))) (q (q (q (w 0x2fdc64189e9141a 0x21b404f8be3190a 0xfe41ab414b847e 0x27bc3214357874e) (w 0x7bc13f86390f9b 0x320c0dc86731182 0x9fc2b949e997ee 0xb344f445738986)) (q (w 0xcac48c835707f6 0x52c48cc47d0912 0x27c5f18c8517ee 0xd5a0a5c23f10da) (w 0x263c44083f913ce 0x21b46428bf70296 0x52c4c78a09047e 0x2f8c6428bf71232))) (q (q (w 0x52e11f886d013e 0xb2c18f83f306d5 0x52c6428949074e 0x3d21abc23f10da) (w 0x4a427c81bb0106 0x43c2398903069e 0x6fc602811081eb 0x116c1a482a51206)) (q (w 0x6c02780f508f6 0x202c3398207043e 0x20144bb895506de 0xe9c165831f06ae) (w 0x21b40a58c851292 0x87c1ef40f5847e 0x3d4295852107fa 0x8fc436814b1546))))) (q (q (q (q (w 0x22041d3894481eb 0x27a45f141bf86fe 0x14c63983fd0826 0xcac1b5836f059a) (w 0x6fc07a847d0912 0x8fc436814b190a 0x1c3a07ac23f17ee 0x1c2a0a5c70b11be)) (q (w 0x207a11fc79108ce 0xf9432e42a589e2 0xf643f487ff0cda 0x130c38788cb121e) (w 0x3c1abc8c708ce 0x2a5463c823f01ea 0x220c43680f50916 0xf7e06d8b0e87b3))) (q (q (w 0x27fa1abc35718f1 0x2be42a582cd071e 0x1f4447387e10c72 0x130c23f867d0d06) (w 0x14ae4b6843487cb 0x237c0a584630f41 0x11fc35a414b9906 0x2374339863909a6)) (q (w 0x78c0f781fb0fa2 0x24c442b82cd0cda 0x2f8c186827f06d6 0x320c20184130296) (w 0x1c320a5c4f117ee 0x1aaa32ec79f08c6 0xfe41b9479188c6 0x22040a082048fff)))) (q (q (q (w 0x24f440285b5165a 0x8c01487ff15ee 0x22e421d83a501b6 0x81619483d901ea) (w 0x1ecc3ffc3e514c9 0x1e9c3d787ab175a 0x2554571836a900b 0x81419483d908e2)) (q (w 0x252440282ca9017 0x1104228844f1016 0x8161ec80f5040a 0xfd44b283230869) (w 0x215e23487869017 0x237449188cb08fe 0x237e27885030ca2 0x240e38684690f09))) (q (q (w 0x2be242bc8570e1d 0x194421a88e7071e 0x14bc46f8503061a 0x215c48184f10986) (w 0x2c740f18b2e91bf 0x1f4456982b30952 0x19b433a810f0bce 0xdd42a6847b0cee)) (q (w 0x130c29788df04fe 0x27c4058be5118a 0x11fc2788c7d07b2 0x31fc48180f510ae) (w 0x244c3f44677840a 0x100c462852f15f2 0x130c29785c49017 0x202c1ff82cd118a)))))))) (q (q (q (q (q (q (q (w 0xf6433b8947071e 0x240c07a885708fe 0x1ffa2e2c20518fe 0x110446286778a5e) (w 0x31fc48188570b8a 0x8161ec80f5040a 0x3d4196848b1435 0x8141968679040a)) (q (w 0x2a7a102c0f50916 0x22040a545c58822 0x2fdc1ec80f5081a 0x814460865d190a) (w 0x11ec08782b08297 0x2d9c32d85e703de 0x2d423ffcc830ce6 0x9fc2b9854d0246))) (q (q (w 0xf2405d45738986 0x29dc1428945002e 0x15cc405cbe3013e 0xe1c1bf888108f2) (w 0x19543f087ff06ea 0x320c33981ef16ce 0x1ffe5fb85c5190a 0x78c461885316c9)) (q (w 0x7840ee82cd028e 0x237e0298aa106e2 0x15cc2a681fb16a1 0x1f8440584c304fe) (w 0x220423c85030caa 0x237c1ba838706fe 0x1714642814b0ffe 0x130c07a83d917ee)))) (q (q (q (w 0x19742788c831182 0x118c387414b840a 0x110433b45738f42 0x320c1ec88c10296) (w 0x81432e80f50ae6 0xdfc58484fa8297 0x2a8c497892d09ca 0x8145fb814b0656)) (q (w 0x137a07ac0f50916 0x130c3d58bad09e2 0x135c32385028297 0x13c447b8af8840b) (w 0x7c43c88bcc87b3 0x171656884e889bf 0x10ea323ca0d07f5 0x221a3c8c32301b6))) (q (q (w 0x2a923d0c85704fe 0x220c43687ff8652 0x221e0f781ce9017 0x29b42dc85c7028e) (w 0x156c23e86871522 0xc3401d84f111ea 0x264c1b5837118f2 0x114422782cb05c2)) (q (w 0x22d4436880b0882 0x222a405c0f51106 0x2acc07a488b9876 0x184c3ac48df9016) (w 0x308c2348b29184a 0x2062309cb1b1206 0x23de1d583f3091a 0x244e3ac84690df9))))) (q (q (q (q (w 0x2f9432d827f18bd 0xffc260809f0a0a 0x237c40580f5096a 0x1a24547491983de) (w 0x184c1a7812d09f2 0x10ec06b8023003a 0xb2c3c883230e72 0x22dc48c82e307f2)) (q (w 0xeac1d2848d1522 0x3d408784771356 0x13c44628c7d1016 0x26aa309c8df1206) (w 0x184c23d841111ee 0x237c63e880b01ea 0x23de0f788888c27 0x14bc28988b70cca))) (q (q (w 0xa442b847d117a 0xe3c1d5892d0046 0x43c19684350876 0x246646f880b01ea) (w 0x1a243d080690221 0x1ce406b8023003a 0x254c50e83f50756 0x10444b28be50f22)) (q (w 0x246423d84030826 0x231463e880b0c26 0x7bc282461391be 0x22dc26088d70d13) (w 0x299454884b50d0a 0x3d4481848d09e2 0x1a52342c857118a 0x19e423e851311ce)))) (q (q (q (w 0xe3c217852f0d0a 0xb8c3e083fb10ae 0x114422789650596 0x31f446286130882) (w 0x2fdc46f880b01ea 0x11a434d461391be 0x2bd41c646858d4e 0x244c2dc8791039e)) (q (w 0x2c6c283882b0cb6 0xe9445b8b6303de 0x12344d584f11522 0x31f41ba80f51206) (w 0x1a565fb88830c26 0x13a423e84ef11c5 0x10ec1c78029125a 0x14bc34a832d086a))) (q (q (w 0x296c42b8bf7118a 0x184c2388bf71106 0x1e861d288808d2b 0x235c0e78a2b0a11) (w 0x3d433286630b72 0x1bf2405c61306ea 0x216a3adc75b08ce 0xdfc4408965074a)) (q (w 0x3d42508b030c26 0x19cc3e1880a916f 0x144c4a88ab90076 0x11f4246852f0656) (w 0xb941c386f91182 0x259442d838f0ae6 0x184c1bf84a11606 0x1a5445b80f50d2a)))))) (q (q (q (q (q (w 0x13c42b0894c8f87 0x1a6c0fd837518f2 0x14bc3098695070e 0x231c00784670e1e) (w 0x18ac56886628ac3 0x10ec1c7847d0a26 0x15840c388131462 0x1a6c38781fb0a5e)) (q (w 0xdd400788c708ce 0x184c34a837f070e 0x2cca0c3c7c310da 0x1284581885b0c92) (w 0x1586309846b01ea 0x158443688b50c91 0x61e0c386950c26 0x2c0c4408965140d))) (q (q (w 0x1a541bf80f50942 0x22e207ac1870c26 0x22d444086490752 0x1a540c380f510da) (w 0x17544b740f58c26 0x1bec2348744830f 0x23fc2a7446981ea 0x220c2098be504ea)) (q (w 0x240c278840308d2 0x12e22b0c8c50a5e 0x23b42ab44b98982 0x14bc2b0847b021e) (w 0x13c423488c504e2 0x145a2b0c8571206 0x153c50e866d071e 0x245a28bc40312ca)))) (q (q (q (w 0x17741fe88e7071e 0x43c2de82af010e 0x14bc108851708f6 0x29a4489451784e2) (w 0x23142b085170bab 0x11a442b8c7d1106 0x7ec566894c8a2f 0x1a1446282710ac3)) (q (w 0x240c4d583a516c6 0xdd42348c7d1106 0x23a415646138a2e 0x7ec2ea82710422) (w 0xe3c1d28b630d0a 0x31f444188c51356 0x184c28b846910ae 0xc6e18d89648a2f))) (q (q (w 0x1e9a1f3c27107cd 0x1ffc28b414b8296 0x1bec23387468bab 0x119c387461381ea) (w 0x28c437c814a8d0b 0x100c4b284990f66 0x13c423f82048297 0x1e9c26183d8840b)) (q (w 0x1ebc3d98bad0f56 0x1a561c783a51102 0x28c41d284991101 0x14aa3a3c37f1026) (w 0x1d1c24686f90d2a 0x17541bf83750296 0x14bc342414b8a2e 0xd9c1ef452b9736))))) (q (q (q (q (w 0x1a5619483de8d0b 0x1a1445a83831031 0x145c0a585d5091a 0x8144fe83d88d0b) (w 0xdd41ab84c30f2a 0x31e4463852b0baa 0xf9c38742058296 0x1a14007875b08ce)) (q (w 0x231c3098205047e 0x2bec28342058296 0x198c2dc88d7039a 0x27bc33243578cca) (w 0x1c3c34d851303f6 0x11f4007846704e2 0x8144098a95071e 0x184c1c388c70a56))) (q (q (w 0x52e0a585170baa 0x81635484670d35 0x3d437d84630e91 0x320c1f2855687b3) (w 0x2fdc43686f909e2 0x19742b988c10a5e 0x25921f2c48d0296 0xcac43d43e7863a)) (q (w 0x225c43584e488cf 0x100c1f387e90cde 0x145e5fb8c8510da 0x17563ae84630df9) (w 0x43c13885d90a99 0x122c261851708f6 0x2fdc43684671906 0x15cc460852f07b2)))) (q (q (q (w 0x21b228bc14b07ca 0xd5a2eccc8512ca 0x2544339803b09be 0xe3c289832b1572) (w 0x1be4172885b08fa 0x17645fb857310da 0x9c41ec43578296 0x1aac231869a8cc7)) (q (w 0x19d446b850903f6 0x320c26182710a9a 0xdd41c3837f06ae 0x230429783e50a2e) (w 0x52c1ec857317ee 0x17240c285c48297 0x54426f82510b66 0x52a1abcc8307b2))) (q (q (w 0x9c430943e594b6 0x137e3ff888288c7 0xdd41c385610409 0x31e4463827109be) (w 0x8161f288830c26 0x137a184c3090b2d 0x220c45a8813102e 0x8160a5820507ca)) (q (w 0xf964b2831f10f5 0x28241f988b11375 0x2fdc20683e50912 0x814436814b190a) (w 0x137e572867287cb 0x198c5598c83054a 0x23041f2847b021e 0x19744368bf701ea))))))) (q (q (q (q (q (q (w 0x81c5cf42a5840a 0x1f84138824f0a9a 0x140c32d865513ea 0x122427888c10986) (w 0xe9c043885b1906 0xdfc44081bf12ca 0x2fdc32e82a506ea 0x81443683d9190a)) (q (w 0x11f450442a58296 0x24c433687d10c72 0x9d464182cd07e6 0xf9c5f1887b06d6) (w 0xf642018413081a 0x321415288c10296 0xf96102886d17ee 0x13a433984ef103d))) (q (q (w 0x43c07a8aa115ca 0x320c460847b0cc6 0x2fdc15283e508ce 0xa94195820510da) (w 0x23021f2c20517ee 0x19ca1f3c2050cc6 0xd9c1f383570372 0xe9c04383fb10b6)) (q (w 0xdfc44081bf0bb2 0xa941f28375070e 0x8144368bf7190a 0x9c4462414b8296) (w 0x12e42a6420588d2 0x1a0c4fa87e104a2 0xffc53280870d0e 0x11a40a5844105c6)))) (q (q (q (w 0x31fa152c52f1206 0x81446282a50cee 0x215c220848d1206 0x113c22882cb12ca) (w 0x2492102cc7d0296 0x11f428988e70cfa 0xfec1c7842f0cf2 0x114463e89650882)) (q (w 0x19e2152c14b0a5e 0xa94171848b065a 0x215c1658205118a 0x52c227845118fa) (w 0x1be4233848c840b 0xb2c5188804854b 0x2f8415282df0916 0x113c228844108da))) (q (q (w 0x1532102c14b040a 0x27d4336824f1396 0x11f425386430fa2 0x231450482710986) (w 0x1f0416682e318fe 0x113c23489650596 0x52c228895b010e 0xa9610283ab119e)) (q (w 0x233c4b285cd0595 0x114410282a50756 0x52a102c14b089e 0x118c102c20508e2) (w 0x19bc2788a42854b 0x130c54a854d18f2 0x220c220823f0916 0xd5e102814b0a56))))) (q (q (q (q (w 0x12d427884c11201 0xb844c9848d18f2 0x110429582a506ae 0x22d416588830c92) (w 0x8140a5844f08a2 0x23d21abc205118e 0xc342178a0908fa 0x192422082e106d6)) (q (w 0x114445a82cb1106 0x8142788357089e 0xf8400743e58296 0x171c0a8892b0956) (w 0x220c30982cd04ae 0x8fc26182a506ae 0x2824217836b040a 0x113c63c83e50912))) (q (q (w 0x220c0a588b50c92 0x95e10288c706ae 0xa960a584410ab5 0x13bc1f0caa109d1) (w 0x18e431d8897054a 0x1ff423e82cd047e 0x95c1938a311326 0x52c45a864908a2)) (q (w 0x81446383571106 0x1be433b8c82840b 0x2304220865d091a 0x52c4368bf70ae6) (w 0x122c551423f840a 0x21b45fb823f08ce 0x8143314257840a 0x15343fc8bdc854b)))) (q (q (q (w 0x67426185d5054a 0x21c1b38c830916 0xf144ae83fb10b6 0x95c1bf846b1102) (w 0x21b40a5852f047e 0x23041ec8c8517ee 0x15e20cec2050ae6 0x14b43398523040e)) (q (w 0x130c138890115ca 0x13c45598c830912 0x2fdc0a5844101ea 0x21b40ce88c107b2) (w 0x270a11fc2050cba 0x140c103865b054a 0x320c24484c30a4e 0xf3c043885b09e2))) (q (q (w 0x11ac44081bf074e 0x52c32e823f06ea 0x23041ec8c8517ee 0x8fe102886d033a) (w 0x19e212bc1510ce5 0xa964c78a0912ce 0x5440f787cd0951 0x320c26f82710986)) (q (w 0x3d4152847d090e 0x23041ec8c850296 0x2fdc11f819d10da 0x191c4a440f5840a) (w 0x321407a841105be 0x8145fb886d033a 0x94c0d2825681eb 0x190c27789f509d2)))))) (q (q (q (q (q (w 0x81c261863910aa 0x149464182cd06ce 0x21c23e848707f6 0x6fc15283a7079e) (w 0xdd423583831102 0x23040ce823f01ea 0x32145fb886d0296 0x26aa07ac20507b2)) (q (w 0x21e43b2414b8752 0x8160d08ac0833b 0x21211fc2fb07f5 0x21605d80c1047a) (w 0x1e7a12bc0f50fe9 0x22ac214835790f2 0x234a1b3c0f5112e 0x45434c43d981ea))) (q (q (w 0x22436743e58236 0x31a438243e78e9a 0x118e1c7862088a3 0x1d443da80491121) (w 0xd9a233c0f50e1a 0x1f521b3c0871476 0x3d43f7446981ea 0x1ba2255c46108d7)) (q (w 0x1ae225cc705022a 0x3d43fd44df8232 0x3d449c8bd08a2f 0xd244c7845c8a4f) (w 0x149a295c5e9090e 0x2fd429340cd819a 0x15ce0f184688ac3 0x2c8a2cbc0d30a4d)))) (q (q (q (w 0x1c322d9c0f502a2 0x298a2e2c4410a2e 0x165c2e245c7919e 0xbb44de45978882) (w 0x19fc1ab45c993e6 0x3d4220859706af 0x225c2e486e48b2f 0x157434680cd0bce)) (q (w 0x1c643b5877f0882 0x17263c480f50f02 0x10522b0c4410ac1 0x1dcc39089f305da) (w 0x121431c45cd8f4e 0x26f42b682d10c6e 0x173426187c70f8a 0x13dc24a844114fe))) (q (q (w 0x34c29b853503a2 0x1104293855b0ab2 0x15742f384d10a16 0x20f44a7868d112e) (w 0x165c2e4856101ea 0x149c06987108ac3 0x942293c4410ac2 0xc622b0c273029a)) (q (w 0x4dc3ce85f105a2 0x13bc27b85370bd2 0x156c2ac82bd06f2 0x225c3048a7f137a) (w 0x157434687ed0bce 0x1e643b784d10882 0x1e8c07a877d0e3a 0x137a168c5970a4e))))) (q (q (q (q (w 0xc4c49144df822a 0x1c0408d86a68a4f 0x4f424d87348b2f 0x7bc15645c98932) (w 0x17561718ae68b9b 0x2fd414745d9890e 0x233c23187aa8bd3 0x88c53744638f02)) (q (w 0x11f429345f1938e 0x18ee46e8a090c27 0x674310867d071e 0x19020cec7590eca) (w 0x1ccc320464781ea 0x12462d464181ea 0x30cc2ad80c516ba 0xac42ef889706aa))) (q (q (w 0x1b6232ac0f503de 0x47e26f86bb023e 0x32437286210de1 0x114434688ab0852) (w 0xaa2228c38f01ea 0x228c0b18a830bfa 0x137c32a80ca89bf 0x6745ad86410446)) (q (w 0x159226fc44105a2 0x88c62b89c717f6 0x67426f84890c82 0x137e08f844105a2) (w 0x30ca228c45113f5 0x273232ac0f50cfe 0xd9e07a868d06ce 0xd9c06487fb0de1)))) (q (q (q (w 0x11041b3c0f507b2 0xffc25985988cb7 0x196c111809f04ca 0x104c5ad84510826) (w 0x1104168819d09be 0x4543fd870c833b 0x14b4348445181ea 0x1a3462286211282)) (q (w 0x114437286f10626 0x11040ce845181ea 0x149c4798878833b 0xd9a26fc7590eca) (w 0x11f426f8c1108a2 0xf141e7898f081a 0x6761688441033a 0x27ec1c786710df9))) (q (q (w 0x1b842958b5b08de 0x4221b3c0f505a2 0x162c0f186a317de 0x3242ae87d50866) (w 0x3d437087590dfa 0x11be08a86fc88a3 0x11741a1834b08a2 0x203a1a1c2d10dc2)) (q (w 0xd9c1a1434b878a 0x2d6c0ce852b0696 0xd0c0d384e88687 0xd2c22e8349067e) (w 0x6760ce8b5b0a56 0xd5a1a1c1150e09 0x3d40ce83578882 0x32c1a183c686cf))))))))) (q (q (q (q (q (q (q (q (w 0x11741a4833f114a 0x1ba41b3852b0696 0x2d6c168819d0eba 0x28f438040cb81ea) (w 0x21a4600419d8dca 0xd9e1e28c588687 0x114641680291511 0x11043ac86210ec9)) (q (w 0x116c5d585c688bb 0x18841c784df88b2 0x11043b087590eca 0x1ea42c487bc8a57) (w 0x195431087750e46 0x110424c89f305da 0x195232dc0f5071e 0x205432b465d8882))) (q (q (w 0x198e4f98a6d02be 0x198c332c6210f55 0x171c1c7865b0cba 0x116c22c844108da) (w 0x126432d84de8b8f 0x171c2ea89f289bf 0x110432e866509be 0x116426f8a09071e)) (q (w 0x271c2ed84508b8f 0x32c29584df0b8e 0x39c43f44df85a2 0x1e145b484d88a57) (w 0x175644b855a8b8f 0xd5a1a1c34310f1 0x137e26f835781ea 0x28241c7865708b9)))) (q (q (q (w 0x32c26f8489131e 0x180c3de45db85a2 0x5ac2ad85590e46 0x51444b862105da) (w 0x1a3432a892713e6 0x110414f82a108c6 0x12244c78a09071e 0x2d9c3c1446381ea)) (q (w 0x119a32ac78916d2 0x194432a862103de 0x176c2f8803d0fea 0xe3c22e84630882) (w 0x137c244898f1412 0xd5c07a80cb05a2 0x88c295845086af 0x118e220851688bb))) (q (q (w 0x1d5c3af87170b11 0x27cc17680f50ed2 0xb443b080cb0882 0x2d7c00a80c285a3) (w 0x2ec459f845d0a3e 0x3ac1508b0b053a 0x11cc32b80e7053e 0x116c5c489650596)) (q (w 0xd5c0d180cb08b2 0xd2419f88a4802b 0x5600a82d081cf 0x121c2e485d90549) (w 0x1ac408d870a81d7 0x2ff402488868693 0xab222ec7890e22 0x1fd42ee846784e2))))) (q (q (q (q (w 0x26f226fc0f503de 0x137c3a187150e96 0xf44f982ed0882 0x1fd42ee868d112e) (w 0x117407a80cb002a 0x3ac4d7887d007a 0x117607a8357002a 0x20f4295c27112fd)) (q (w 0x1cdc3d984c302a2 0x3ac22e87a70e9a 0x5607a801506ae 0x543f180d518ad) (w 0x5616883570196 0x3042065cb1b0399 0x20f2075c3c5079e 0x3d449942d181ea))) (q (q (w 0x1b64090869a86af 0x3d428d412187ca 0x541a58b6e88bb 0x16265a687888a37) (w 0x17664f98bab0621 0x99413382071209 0x41a2edc16315c2 0x3d4085410781ea)) (q (w 0xfae07a83ea8217 0x432084c0f50211 0x3d4215410d81ea 0x10a607a84288857) (w 0xfba213c0f5084d 0x3d41f843ef81ea 0xfb607a83ec87e3 0xd82216c0f50859)))) (q (q (q (w 0x3d41b1436181ea 0xd7e07a835e86c7 0x218a1b2c0f506c9 0x3d43f945f181ea) (w 0x196e07a88328cab 0x268232ec0f50fbd 0x3d44dc466381ea 0x19be07a88308ccb)) (q (w 0x200a338c0f513ed 0x3d44ea467381ea 0x157607a855c8ceb 0x1fb233bc0f50d19) (w 0x3d44d7467f81ea 0xc6607a83188d07 0x2732149c0f50525 0x3d4527468581ea))) (q (q (w 0xf607a803c8d0f 0x26c2346c0f51285 0x3d4153469181ea 0x1cde07a89dc854f) (w 0x276a3a3c0f51019 0x3d441a475b81ea 0x174607a85d08f2b 0x304a3e1c0f517a1)) (q (w 0x3d40ab47c581ea 0x12be07a84ae82af 0xf1a3e6c0f510ed 0x3d41aa43c781ea) (w 0x1f4607a8afe86ab 0x16da3eac0f51121 0x3d40e345b781ea 0x1a0607a8680838f)))))) (q (q (q (q (q (w 0x273a398c0f50e61 0x3d44d247df81ea 0x199e07a86668fc7 0x21ba1dcc0f50771) (w 0x3d45e947ed81ea 0x1fce07a8c428fdf 0x1fda3fac0f51871 0x3d436447f781ea)) (q (w 0x1fe607a88208d93 0x21923fdc0f513b1 0x31421640f581ea 0x146e4b4851a9007) (w 0xfba402c1dd0079 0xc2437d480b93d6 0xe3c1f8408b8116 0x20360ef803c8613))) (q (q (w 0x6722c2c58507e1 0x203e3bd877d072e 0x117e189845f0f25 0x204e08387d917f1) (w 0x3ba40bc0410215 0x114c2ec481f8062 0x208616683628bb3 0x78c416cae90079)) (q (w 0x20ce1588c011063 0x76459c81990919 0x1241b1483583fa 0x21560638108907b) (w 0x43442bc58b0ab9 0x16462c8813690c7 0x157412b85e70fb5 0x1ad408d870e8fb7)))) (q (q (q (w 0x21a60278ac490cb 0x1c943bb87ad0fb5 0x1ebc4f982ed0882 0x1c3c08a86f30f7e) (w 0x1bcc08a870e90d7 0x21be12b85dc90db 0x9c0344877855a 0x3dc0db8c0c9107)) (q (w 0x2c4059805f15c2 0x43c23d886d1106 0x1efc138875304ce 0xde43c3488390d6) (w 0x14145a78603063a 0x1d1c12b86510a12 0x21dc13e87250eee 0x130c3d789b30806))) (q (q (w 0x220c3db48918f7e 0x26cc1a788771122 0x1ebc435810f08f6 0x21b601c886c9107) (w 0x21ac23d89b31106 0x26ca441c7af021e 0x1b2436c7af10da 0x220c436834f004e)) (q (w 0x21ac087847b1366 0x119c3a9486d8f5e 0x224644b86769107 0x2bc0588a6101dd) (w 0x5c425e848a8163 0x1c427c864502fa 0x1fc05981bb1656 0x9407780f31316))))) (q (q (q (q (w 0x13e60de8023009e 0x8d42f382611105 0x2cc59580f70aba 0x1a460a8011016e) (w 0x45437980b109f2 0x104c43681bd0e1e 0x21ac3df810f08f6 0x2de12b86508163)) (q (w 0x290227cc4ef0a0e 0x1c3c08a86f30062 0x1f343dd486d821e 0xac315802909da) (w 0x2d8c1ba84f910da 0x2c63d7886b0162 0x13ec0de81bb01ed 0x7bc5c6803c837b))) (q (q (w 0x21b605884f983c6 0x220e07780b300e1 0x11ec4d988b18072 0x2cac02e8b56916b) (w 0x18c01b80c30476 0x2d8c04080ef01e2 0x45437988b508ea 0x7bc01e886d0e1e)) (q (w 0x43c3d780b103c6 0x1c3a01bc86510d6 0xde01b86d50232 0x1f3a02ec18d0525) (w 0x22ac21640b183e2 0x1ebe1cb845c8dab 0x10b23e7c37506bd 0x188c2164865872e)))) (q (q (q (w 0x21b618688648c47 0x1ada45ac1e10079 0x6b414848b786ae 0x10864a084209173) (w 0x422460c25714e9 0x1f543a048c5807e 0x10a2463cc090ec6 0xe5c1f84429872e)) (q (w 0x234e0628684919f 0x1d7246fc2671181 0x215c3f9c7f31026 0x238e33082d09027) (w 0x2dc28448e78a2a 0x23a60fd82b0816f 0x19fa476c2d3094d 0x235c2a448f393d6))) (q (q (w 0x3322a4c6831182 0x238c28c40cd888e 0x23fe108866e91eb 0x20fa480c44706a9) (w 0x23cc1f8483f8332 0x24164fa855c9207 0x1a12489cb690ce9 0xfa41b249198132)) (q (w 0x23021f4c609021a 0x117c1b0492783de 0x24c657e867688bf 0x28542164933872e) (w 0xb3c45584450886 0xb6433b862105ae 0x124439b49398626 0x4d426e4943892e))))))) (q (q (q (q (q (q (w 0xad449c49458262 0x25141cb82d91286 0xb6618986771282 0xfc249cc0490219) (w 0x250e216810d06b6 0x1a0a4a2c8670d05 0x116c514495392e2 0x2576043868492b7)) (q (w 0x19d24b6c64b0d05 0x208425e496f89e2 0x25c60b481d89043 0x12a44bfc8070d05) (w 0x268613886469327 0x4224a9c31312a5 0xc845de49a590ae 0x264e23e8992935f))) (q (q (w 0x26c63828a050219 0xe5c4dcc3130859 0x1c04382870d0e1e 0x272e2dc88c69387) (w 0x242a4e6c8910ab5 0x42414880050316 0x21c433f85750d0a 0x2514140490b8cee)) (q (w 0xde41bb85f48503 0x27560fd8468939f 0x202e16a880b0cfd 0x1d6a4ecc7950ea9) (w 0x22c32e49db8a5e 0xbf4556465d8e66 0xaba4eec36f06e2 0x46c23449e7822a)))) (q (q (q (w 0x2d14011829c93d3 0x45423449ef8342 0x27cc009886893ef 0x1fc4ad89b308f6) (w 0x2d6a434c387028a 0xa7412249fd8652 0x96c57280a4848b 0x109a122c0bd048a)) (q (w 0x21ac25c839708d6 0x8cc5728525001e 0xb40f082450506 0xb2c1e783d1028a) (w 0x27744fe896912ce 0x16d41868441067e 0x916434838700a2 0x26ca19fc8f307d5))) (q (q (w 0x16d4122847b063e 0x111c3784245870e 0x13764b684dc879f 0x1c12434c9b308f5) (w 0x21ae40083ef140a 0x25524b6c2710ed1 0x78c2348245070e 0x1572122c1ff03fa)) (q (w 0x289437049cb9396 0xaba4eec6d90dd2 0x17742fb49fd8972 0x32421545f784ae) (w 0x22ac4fe89dd13ff 0x99c2ae86770bce 0x27fc25c49fd9252 0x162c45587f313ba))))) (q (q (q (q (w 0x2f4043855d0cee 0x6dc5db892913fa 0x11041e88a2d181a 0x4c23d89f30596) (w 0xc7c19580691366 0xe1c013802d0042 0x916194830d048a 0x9161228387158d)) (q (w 0xf21e8c1150de9 0xf1c01e49298e76 0x27fe500855c93fb 0x1452500c18d09b9) (w 0x6143464a078a5e 0xf8e1f188c2941b 0x230a149c2110525 0xedc1d14a1592fe))) (q (q (w 0x14e250dc3ef07e2 0x19f44e68557077e 0x215c420453984ae 0x28a6082828e944b) (w 0x1a14337841d0fcd 0x15742bb897b1452 0xcac0d284ec9453 0x168619385a09457)) (q (w 0x68c0ee81711049 0xa141418c28945b 0x24ae261892a9463 0x196a51dc04906c9) (w 0x7bc406465b807e 0x7bc0654a4383c6 0x1e0c2e9877a8197 0x174e3be87870f0a)))) (q (q (q (w 0xf1a527c1ef1299 0x2d742824a618232 0x299616a88ce94c7 0x22be07a88af1475) (w 0x1232534c0490e15 0x29b657889510656 0x1c3c38588cb11cd 0xce01980669197)) (q (w 0xb2a033c1a309cd 0x239e1c583870f02 0xd8a537c1fd0079 0x23f40a24a7586f6) (w 0xc3449148fd82e6 0xbbc1798502951f 0x2a5604683ee85df 0x2a7e01488bd18e1))) (q (q (w 0xdc21fbc3f7162d 0x1742551c373067a 0x1332552c6850cd6 0xe3c1f544b18962) (w 0x2a844aa829c899b 0x2b460f78876955b 0x1e2426189931749 0x17da4c9c1470f06)) (q (w 0x88c44a803d03de 0x244a2fbc99304b2 0x11440cd81bb114e 0x90c45149938a5a) (w 0x584111899317ce 0x72c2d885c69327 0x111c08a83428b63 0xd0e06d877d0e02)))))) (q (q (q (q (q (w 0x2df42d88185053a 0xd0c37245b18f0a 0x16c40cd82a1053a 0x11f4243878508a2) (w 0x5840a38223138e 0x66e4c98163007a 0x30041588c6f0079 0x45408385810bba)) (q (w 0x31406a86e50e02 0xd0e0438223053a 0x16c608788e50b2d 0x16ba472cc810e01) (w 0x2ffc4e981ef0b62 0xd0c0c281a1007a 0x88c2fb8261028e 0x27b43be419b8336))) (q (q (w 0x1c04051810717be 0x168c04387190ed6 0x1c250858102b6 0x16bc24485dd122a) (w 0xf45d28c0103de 0x5fc4f781a70b62 0x2f9c0b5828502f2 0x8ec1a181850366)) (q (w 0x66c4c0863d1146 0x28a0adc223048e 0x18f45d2848912a2 0x133c25b82ea82ff) (w 0x5fc142809f1762 0x9401683730f96 0x17f431e81b3034e 0x1f345ea417f88a2)))) (q (q (q (w 0x7bc17583e50337 0xdd408f8387013e 0x317448087048687 0x17742ef8581020e) (w 0x21c06280db105e 0xa7401181e1007a 0xd0c31e82670446 0xdcc3e581e1007a)) (q (w 0xa7406a802b0046 0x5fe1118aad02fe 0x17741a1c4f90561 0x26640cd82ea89f3) (w 0x47c1c38ba307ca 0x24042ef419b86ea 0x41c62e87050686 0x88c0cd84f90b02))) (q (q (w 0x36c06a8029018a 0xdcc011802b0f96 0x88c556802b0046 0x66e0bf8259010e) (w 0xe1424483f91335 0x127c0a2434386e6 0x58425985231446 0x9401683730686)) (q (w 0x66c4c189d10366 0x5fe228822302fe 0x6cc47e8bb1113d 0x8ec0b982231306) (w 0x2ec454189748337 0x8c1b98ba50966 0x5cc11d819b0056 0x11440bf826504c2))))) (q (q (q (q (w 0x2a220adc15b0446 0x88c13082650336 0x66e16a84cc82ff 0x28a0d9c49d0369) (w 0xdd41b141b58756 0xd0e1c488e684cb 0x9121c2c12b12b5 0x4e40194245825a)) (q (w 0xf9651b8a028067 0x1c4a1a5c2c30695 0x8c54f44cd8262 0x16be09388b089f3) (w 0x7722d8c3d710d5 0x36c5a545df8346 0x1c4e16683f08bef 0x1bea3b5c0db10fd))) (q (q (w 0xe541b0482f84e2 0x21ae0e38a0e872b 0x21fe3e58abb06dd 0x19ca3e7c30d0f9d) (w 0x45c3c5489f8a5a 0x2cd208bc45f06c6 0x230a22fcc2f0082 0x1c0c388870b174e)) (q (w 0x1c1432687109147 0x239e0ae803c9163 0x156217fc2ff0961 0x251460344b19122) (w 0x2406043865491fb 0x1caa48ac26f0c8d 0x7407b495b89f6 0x9fc3b440dd81ba)))) (q (q (q (w 0x34c3ac49758d86 0x26e24c0c7010efa 0x6644b8499381a6 0x25e60b889788333) (w 0xd824cdc8ab1325 0x7ec2a449b98c12 0x274641787108a93 0x1c424b6c96d0e81)) (q (w 0x15024e9c70b1772 0x9c415743cd879a 0x1a6a511c7a313df 0x22dc3504a3783f6) (w 0x37606e80f0916f 0x10fa541c2d507d5 0x151a54fc43b1622 0x6cc2764aad82c6))) (q (q (w 0x81c44a41b389ca 0x142c23e848b0a32 0x1d3c04c870a89cb 0x2aee1c783ec89db) (w 0xd92533c32d14cd 0xcb440d4ad38076 0x2d94429863895c7 0x27040d7856690a7)) (q (w 0xac4157816d0ab6 0x2b960d584cc9383 0x9fc388428d851a 0x99c5d18aeb8d76) (w 0x7f40ff8b3495e3 0xa7c57bcb6115eb 0x2bee19d862895f3 0x47c32b8af9023d)))))))) (q (q (q (q (q (q (q (w 0x2bf63ca871095f3 0x18843ca838f177d 0x243c4b74aff888e 0x2bde09d8af69613) (w 0x11f4210c4210ced 0x1c3c1108523052e 0x22442ab852d121e 0x1452587c70d16ba)) (q (w 0x1c3c33b8911121e 0xa5c23e82070442 0x70458788370c8a 0x191657a81fd0516) (w 0x17f441bc9d110ed 0x1c120e9c1e303a6 0x1c4457f8b0f81b6 0x1c040e9829d0e1a))) (q (q (w 0x90c11a8709048a 0x40438241d395ea 0x1e5438781d10f86 0x2c3a080c73b018a) (w 0x1cec3888101088e 0x2bd4322823503a6 0x40657c86d916c2 0x40457b8b470cad)) (q (w 0x19164798abc83a7 0x48432bca3708d1 0x1c244f9803d00a2 0x1c3c2318bd495eb) (w 0x2bf257bc44115fa 0x2bfe3878af98882 0x12c2587c4410f29 0x1a0a258c4410a5a)))) (q (q (q (w 0x1bf2545c47d1516 0x2bd41b84b11819a 0x18e425482cd02a2 0x56c261847d0df6) (w 0xd4438882a50dfa 0x25a43828015019a 0x2bdc38589f30db2 0x2bfc3848683100e)) (q (w 0x2bd64618710854b 0xf961528af707c9 0xeb258ec15115e9 0x1bec5888c1101d6) (w 0x1b644b48705163a 0x201c57b870b13e6 0x2bfc25887090d06 0x39c07582ca8963))) (q (q (w 0x39e38480cd0dfa 0xec47e804d0d35 0x22e44bd40eb904a 0x1bf45fa85e90ab6) (w 0x51c0a6815501d6 0xf407386fb15ea 0xf943808ba70962 0x1c1c37f82a50e06)) (q (w 0x1b644b487050882 0x19f457b870b13e6 0x201c2ae857704ae 0x171457f87090d06) (w 0x45437640e788e2 0x219c1b240eb8e12 0xc4c1b042a58d06 0xb5423f863887cb))))) (q (q (q (q (w 0x30411e80ba8963 0x2bd65f58c408b8b 0xfa257bc18d0f09 0x63434043e98aea) (w 0x2c46240873695ff 0x10ca08bc945022d 0x46c35044338236 0x2c8e08d86aa963b)) (q (w 0xf2510ca210e91 0x2e9c4674b299742 0x1e1a467c7050e1e 0x1dee3bd877d1266) (w 0x24ce341864b09ad 0x2742595c2d71435 0x141a597c61f022a 0xfa436a4acd959a))) (q (q (w 0x12418986770cfe 0x1e2c258879c87d3 0x1aea36ac7a30f3e 0x523c5c7110812) (w 0xce426b4b379296 0x103c1fe43318662 0x924156440f874e 0x95c25787d10bba)) (q (w 0x2d543a84249831a 0x13544a787dc8fa3 0x25141b285b305a2 0x3144d247dd85aa) (w 0x2d1e01d89a4968b 0x2d2e2ae858b10a9 0xf258ecb1d0df5 0xe0c23d459d8b3a)))) (q (q (q (w 0xcac55c4b4d882e 0x2a9c5b982ca969f 0x2d4612080f2954f 0x10b25aac0310106) (w 0x81c47a4b5781a6 0x22260f6888891eb 0x2da5b7c3c30175 0x1e325b9c37503de)) (q (w 0x12443cc87ad1752 0x193435b4491892e 0x2c8c382464d8d56 0x2df648789d28f1b) (w 0x1edc3df8bed0f75 0x1b5c08c87108f6f 0x2226444855c96ff 0x2e6e15787d30fb1))) (q (q (w 0x1a3a5b7c3c916dd 0xcac1f0468f8656 0x816029820487c3 0x2bf636c844715f9) (w 0x18242d2883d0339 0x51402b803d0cfe 0x103c25c803715fa 0xe2c1c482cb074a)) (q (w 0x1cbc1668375070e 0xff41c78121142e 0x43c04f88cd0506 0x676075811f0826) (w 0x27c4b48b3307f9 0x104c0ce80eb08f6 0x52466c10f023e 0x25a44b388cd158e)))))) (q (q (q (q (q (w 0xff423d80eb0242 0x47c209819d013e 0xc0404248cd821e 0x11ec1fe83c5119a) (w 0x67404f872f0826 0xba466c11f021e 0x255418f80351542 0x841b7402f809e)) (q (w 0xe1c027824500da 0x3ac090811f021e 0x51c16a8a14806b 0x87c5e7825f0dde) (w 0x15c44281450506 0x48408f80eb009a 0x1b94466800f07a2 0xb544614967806a))) (q (q (w 0x2f3c12f86ef028e 0x155c53f8bd8942b 0x285410389170726 0x22140a2822b0506) (w 0x1b8c36d804d00ae 0xa0e20d85568457 0x201c2f387e10455 0x15741688911112e)) (q (w 0xdc30c86770d06 0xd400786e512ce 0x48408f80eb119a 0x297c314422b87a2) (w 0x1bc423e85550a4e 0x13043778b3d096e 0x15345dc8407080a 0x1f8437186eb0ce6)))) (q (q (q (w 0x17e4156441b85a2 0x101c2a18a570bea 0x14d4292838f164e 0x51c20d852d0a6e) (w 0x179c4fa861704a2 0x19dc2ae82d1112e 0x26437186db0dd6 0x19dc4a08631040e)) (q (w 0x15744fa868311ae 0x8ac2e6803c8837 0x15742f3841b0dbe 0xcb461b441b87a2) (w 0x174437880c517d6 0x97c3708207095e 0x1240e781470c7a 0xaac597822b007a))) (q (q (w 0x1a0c43e841b04ce 0x150e01a86e48837 0x7722aac47f02ad 0x1f34378463d8ae6) (w 0x78c0f788048ce7 0x28560fd88c092cf 0x1f3417683770c51 0x106419189910596)) (q (w 0xac37186eb0dda 0x285c2f486e8942f 0x63401e81dd03c6 0x136c4388027005a) (w 0x11f429182070a6a 0x14b418689411246 0x13c444b85570c32 0x2e3c37741dd8dea))))) (q (q (q (q (w 0x4e401e81650af2 0x884154893b0dbe 0x774370829b1306 0x14b430c8523040e) (w 0x225c491855708fa 0xac18686f51282 0x19dc2788027005a 0x19fc1ba89b882cb)) (q (w 0x47c02489b308f6 0x776376810f0db2 0xac430f822b0db1 0x15e6437822b855a) (w 0x15e401e81dd08d1 0x9c016830d12ce 0x11040b286f1064a 0x1bc419689dc82cb))) (q (q (w 0x19dc455889710f2 0x21da0eec165061a 0x1bcc0ee89830c3e 0x9c0b2879512ce) (w 0x59637a802b005a 0x2134128809512f5 0x2cc437086d9028e 0x7d401e869916c2)) (q (w 0x78c0f781fb03f2 0x15742f389f5055a 0x1b8c37586df0c3e 0xd4c26d41dd8dea) (w 0x230c0c284f10a06 0x1bbc4b386f10986 0x51c0b1804d18aa 0x78c0fd8b310d32)))) (q (q (q (w 0x250412b86510dea 0x8ac34188070cee 0x8ae0ee855d0bce 0x1b9c277841b042d) (w 0x1b6437888cd09d2 0x99c0cf8185031a 0xf1c2f3867d055a 0xf40f7855d04ae)) (q (w 0x5940ee86f50456 0x1ba42218bd8833f 0xf7c30c8b530f2a 0x2334373841b0de6) (w 0xab413c827d0db2 0xf1c2f3866d0cfa 0x1b6c0f7855d04ae 0x5940ee86f50dc6))) (q (q (w 0xf20b2c19f0dc2 0x258a0b2c1650456 0xb54429419f8276 0x1a64090888883bb) (w 0x1b94029804f007a 0x214c377421782ca 0x259c27784b308fa 0x69434785471456)) (q (w 0xb340b286e50dea 0x2a0413c82ac8457 0x194444081ef076a 0x1b6c37682570bba) (w 0xdbc1ba86f50dc6 0x8ac0fd8672864b 0xdbc1ba83870d32 0x85c1b983250dba))))))) (q (q (q (q (w 0x11a210bc1650dca 0xb401389670a86 0x191a0b2c165042e 0x6045c742178c3e) (w 0x60c267422b896e 0x25141b141838616 0x12f426087f68617 0xacc4358aa8864b)) (q (w 0xd4e2f3858b13ea 0xab41efc4fd0aad 0x14c2259c54d0837 0x312c2734531845a) (w 0x5341f187f68a8f 0x27d426182730ac2 0x165452a414d8aba 0x9ce0c68847104e))) (q (q (w 0x166c2ca85b30905 0x79c0f58567026e 0x9ce0c68c0b04e6 0x92c3a587431215) (w 0x7dc116813100ea 0x191c34085d10d0a 0x2a8c16541f788d2 0x8fe11f89fa87c7)) (q (w 0xe9c1728b0307c5 0x14cc58843e390b6 0xc4c2b4897d0c6a 0xec0ea88208ac3) (w 0x4d45ce87228af3 0x19a429c459b8262 0x1a342fc850f0a73 0x192c2788b1309b2)))) (w 0x25bc2ae85770d06 0xb67 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,163425616602537183590800834566),(7,1753174),(10,1094496220117393614),(23,114363102503057),(25,6494033124652429222030),(26,13892812833),(27,16241279009),(30,1425454),(37,193138595101796551330933891078),(43,11745468561),(46,481917599077490714),(51,1062978719843836079),(66,65289816399338940839149704),(69,117659959230487),(78,118477903405421912725274630),(88,1360112928807968785),(91,6979977264),(95,534855084556336815274632355976),(101,1360200346827612202),(102,133596770164765),(110,66498963705999737239085204),(115,14832697374),(117,15369207841),(122,10551893420373096783894),(126,113811266068650),(128,6899870499273800163358),(129,129204428857486),(131,1288047087694594070),(132,1288047087694594062),(133,1288047087694561294),(134,1288046537603203086),(136,85772108693537),(137,119857236893723),(139,70730646931632084994351118),(142,936862533759131790),(143,10470228001),(144,10470162465),(155,14905419600110310195234),(165,133605428519125),(166,13208413748961638539305),(169,255045873673483133110347685906),(171,7181451306),(172,10847144907794660253702),(173,133603213631566),(178,1277980),(191,1094477526070411414),(193,1908873),(195,8929264587446643253417),(196,1657384043480326221),(199,30225285546890752019488808),(200,1342130966160048171),(201,1342130966965354539),(202,842269349196808334),(203,202317119479825),(204,71032878224385271357874344),(205,12618523262569463603279),(206,968388831131959329),(207,12148154512),(216,1026919682966642856),(217,1058470170803470504),(218,1094495120135487639),(220,15772278959),(222,8744747595017273712788),(223,8966144558749409992854),(225,777520040665255826518918438959),(227,3288653839),(229,166029410254886),(232,133606435250206),(233,842269347316768798),(237,792729752825872427),(238,36573991003987097326051376),(242,14905419600110645796898),(251,55010072661427373574668305),(257,8412692695292820635790),(258,1035941726299537583),(261,129206576603281),(267,100066027372572),(268,11289920813158069854226),(269,34456821090472030252523526),(277,127008761127078),(284,8966135553749580988598),(287,8486475169637500330190),(290,1026934526373470353),(292,481917599413043247),(298,6899915550115629490349),(299,413),(302,828762946816860199),(306,1504317179809021966),(313,33069842112323196417248690106801910598542049927186),(320,3948067152569081397327),(321,940871004142955318512032620578),(326,6368939089060275454118814315561000),(329,517946396431958042),(338,43435675926542),(339,517972787932479526),(351,1094498968896454834),(354,1040457423172321486),(360,420),(364,4243233072146943696927),(365,15052930516600733884422),(366,12027736546106405347334),(375,202317387866183),(383,15637995687),(385,118211527385238),(387,1094502817254269082),(388,1540347076876484630),(389,43985767284750),(391,2028466291749516073564784185065478),(392,8929264583050610270409),(394,1486237360290627659),(395,32039412254177977467813894),(396,827043686533867342118183862342),(397,8412701705241391390923),(402,8523287566047618203704),(408,1630361895557537869),(415,48384350765126),(416,129207784546474),(417,116562259484750),(418,6863017556719449718934),(420,126453501706273),(421,1035949424760234190),(422,12322888959833724805134),(425,15975272211790069760031),(426,15385679030045926711322),(427,66524144861216),(430,14351864157160289329175),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(435,133605495578802),(448,1026937277300465809),(450,923324245609709713),(458,100953423491586954449510414),(461,12618090908207934595091),(462,1612413472376422503),(463,12470404365078758055954),(464,12470512451469814947858),(465,12470512453668838203410),(476,63225878470682),(483,385056),(485,8966144560948835467414),(486,16443449524),(487,1053928081825964123),(488,85769960300575),(490,73752592536779443454320793),(492,12214075422),(495,208914994765873),(496,129758144364751),(497,601708682528739386011101020262),(498,12322906976431257542670),(499,1031424380426772503),(500,32342123373969347006685210),(501,1540279456911474758),(502,1540279456911474710),(503,1540279456911376406),(504,1540278906820018198),(507,126458401448087),(519,1094492921246458006),(522,32946327961798488759795746),(525,1711543788046721080),(526,117570471193471488694116358),(528,94015492808802),(529,16616688732437931716369072554770653190),(531,1558296054712647754),(532,12765664863547799822362),(533,1558296054712582170),(534,1558295504352788506),(537,43432789884945),(539,990912328639266973),(542,986403777450582091),(552,133603280773303),(558,50583642456090),(559,6641602578039987363855),(560,12765628834750780792858),(561,1810539),(562,34760565381070958293868591),(563,175929981067312),(564,393248),(565,347),(567,102258473967645),(576,194620672491619),(577,194621209362531),(578,194621209395299),(580,15705358563),(581,16242229475),(582,16242262243),(584,1666464917665529957),(597,481935743771074586),(598,13208332681419566997542),(599,58827831918639),(600,108203325485547936780312655),(601,14021219025409132101688),(604,119857237147681),(613,297137347494716228791800496162),(614,32040223802814887383883816),(615,15638003880),(617,896331460222980056011221336171),(622,58830449360938),(623,8120623151),(626,111834013960417611940257874),(630,1035927976699158551),(636,963884131993116827),(637,15906472108),(639,129207784399023),(651,876636),(653,69521647338553068435914952),(654,1058466322915647630),(659,1630361895557619791),(661,127248408177052279909048358),(664,4505254168113135039341533031769144145050140706),(668,1837534626316124212),(669,15638143153),(670,16443654356),(671,16443654324),(672,16443408564),(673,85767141728284),(675,129207784415402),(676,544984488548237329),(682,63229100089386),(686,432),(687,1751936541212688390),(688,1282431700738410423162823065898940926821285894),(689,1769950939722170374),(690,133605830852786),(691,14315123789751604543522),(692,1823994135250616326),(693,1842008533760098310),(694,15089887040847405711394),(695,1612380482732572742),(696,3449143),(697,1450016),(698,3514655),(699,3547451),(700,827014072463364667529470017615),(701,1058466322848276625),(702,2434178864865653283477311055216692),(704,3383583),(706,1292580927314640918),(708,133054732345422),(709,3547423),(712,10662668463157113323554),(713,3350817),(714,122406174417886809864421391),(715,113259361976353),(716,1094498966547349654),(717,1630431714076123171),(718,113810863341614),(719,3186983),(720,1058471271926030543),(722,3514715),(723,3186987),(724,6368958896100904042723409526079528),(726,3350827),(727,4462667441652123926058495919726737),(728,103371201177185291808202822),(729,297137951883780514665996828706),(730,113813010899089),(731,255041945181199821217651351566),(732,3547439),(733,3186995),(734,4243016880121228558358),(736,36272091640008663909163026),(737,3383607),(738,7969808679346279465096),(739,13356496664934795034666),(740,127008962429102),(741,1292563332980850710),(742,21475295279),(743,55617339620463924637597727),(744,3959832602),(745,7505090787060779112545627602010162),(746,27985281116),(748,8929264588548503953565),(749,69822218379288214656778266),(751,1058448728581857422),(754,15791237168294516752410),(755,3547457),(757,1058466323251216591),(758,3187015),(759,14647165200672710262850),(760,216190376380383246),(761,14942313105852063088706),(762,15052993570294320398402),(763,1089991520709730447),(764,1842027226665984034),(765,601709891971126388097375912136),(766,103916131229862),(767,3318109),(769,36574323072387726801436706),(771,481935193277063182),(772,3514703),(774,10551929453568162258970),(775,86441553765684210439553055),(777,1630427866859266127),(778,4219253764885110406635521900691482),(779,3449175),(783,100066027577372),(784,481935743771099215),(785,1292583126337929242),(787,120410617757883),(788,247616118703174372530829410332),(789,133056746512539),(791,396364600662482975),(792,11437373169657520209951),(793,202317321011280),(796,1612355193965133894),(797,124830556947708862035353679),(798,96218677100576),(799,8966176092744169619654),(800,12215058464),(802,517963990832963606),(803,458784),(804,1026942225773895887),(805,3481963),(806,111833681743350910123655184),(807,122408203798455938494070850),(809,6973711533059362496566),(810,17594266599438),(811,9663938590),(812,1026942225773822109),(813,14508844000472858901004305),(814,64684246648799024910688270),(815,128649974456375),(816,3449203),(817,66528171720760),(818,10551803340134145040406),(819,66524144853024),(821,101167351095319),(823,30790016974870),(824,544983387359035417),(826,950380),(827,416),(828,129207784677578),(829,134706080940236),(831,428),(832,3959767066),(833,424),(834,17594266632214),(835,1504253408134668358),(836,202317388120111),(837,114363102478407),(838,3959832618),(840,7181500496),(841,4243215057748501389391),(842,1089991520709894331),(847,103366643802266),(868,188030850195478),(874,886435798775263908915116195919),(892,1089998118585032911),(905,1540340479806816278),(909,113811198918825),(917,15839617250),(919,118210788794518),(920,25840603807761),(921,12215058489),(922,8560329705972183711912),(923,63779392733266),(924,1089973376687325334),(925,1058448728716075162),(927,1094503917571096746),(931,66528238952536),(941,7785513052),(949,120409074057391),(957,73148055830984780174442546),(965,83568857112606),(966,119856431841313),(968,120960977576123),(970,8121114716),(976,8412701704141611344079),(983,517964540790104090),(987,13577893638018350071856),(992,1094495120471548102),(993,1094472572160663578),(994,58829174079505),(995,196819561537571),(996,8523422700980246069390),(997,113813011112078),(998,7181303856),(999,1504317188130594886),(1000,8634112154473641828406),(1001,2629919),(1002,463901001410535438),(1003,19260637216),(1004,10551947470165694996502),(1005,4464562476382815797282),(1006,32342566095827116572925966),(1007,355801964828868625),(1008,3449209),(1009,409860004838113311),(1010,1094503917638443206),(1011,117269494108169190139822114),(1012,1693419988130259032),(1013,8486484160886587252763),(1014,66527366414392),(1015,846820508149126327687409426454),(1016,36574027906474746008993826),(1017,86446239720617418101612566),(1018,708167595791243854139286085654),(1019,66527433523256),(1020,66527366348848),(1021,409860003831472150),(1022,1094503917571113162),(1023,120960977600719),(1024,12618090910408166268998),(1025,1558330689328922698),(1026,96768432914478),(1027,3481959),(1028,117112015798416),(1029,463919145969901590),(1030,96768164479022),(1031,104580127140965141401460814),(1032,5756032695184325312527),(1033,8043618171432110120982),(1034,1026924631440031901),(1035,10551893412126692392977),(1036,1040456873416392902),(1037,1094495670428688586),(1038,120960977592518),(1039,8117288054694580748433),(1040,100953866267494516076961806),(1041,129758144512043),(1042,1058448728514674830),(1043,11142297321521979711530),(1044,1094477526137757846),(1045,3947963552182848315406),(1046,127005875372078),(1047,100063678767134),(1048,127005874331694),(1049,175937364090912),(1050,599232802376341099175820443793),(1051,12214206494),(1052,8929215044004330766538),(1053,108205613165563492789141574),(1054,12322785372643577421855),(1055,1058442131310518414),(1056,10551947470165694996494),(1057,6863017558368784269427),(1058,1040440377856114857),(1059,11142315338119512449038),(1060,113812742217870),(1061,282280554095039643588122443794),(1063,927841582420713487),(1064,12322906976431257542726),(1066,10551803340134145040398),(1067,287),(1068,129758144102575),(1069,1040450275608510671),(1070,2629947),(1071,247613398288011824690650169360),(1072,1044962122311065775),(1073,17044175241230),(1074,12765664862997775466522),(1075,3481935),(1076,8412706203892477853849),(1078,12766061192959392145434),(1079,321),(1080,3416379),(1081,157783878352922),(1082,86322065391674),(1083,458800),(1084,25502244956),(1085,1040449725382910154),(1086,3481903),(1087,8744783628215493673102),(1088,125358554357967),(1089,36558171682005433899783182154179158156),(1090,824254950418817166),(1091,166029410222094),(1092,3154378769),(1093,127008761389254),(1094,94909679945352030904270907),(1095,3383639),(1096,381),(1097,8966171564952333508777),(1098,1040432131183337622),(1099,3416445),(1100,963869287847886934),(1101,14315123807345938333762),(1102,120960977592474),(1103,134698295296056),(1104,16309330098),(1105,13208904702351903080478),(1106,1062978718233223343),(1107,1094504467595583658),(1108,16617195862012035748447704936427544591),(1109,3416411),(1110,1094503917571162290),(1111,23879015370789649801011222),(1112,13651572462491592441886),(1113,13960339654),(1114,93469629595694),(1115,819734300240117776),(1116,1414190210337841178),(1117,1044962120432017583),(1118,1040432130981970062),(1119,8486484121853924925523),(1120,3758489632),(1121,1612355193964904486),(1122,10551749296938616569873),(1123,747786514375157185341655736334),(1124,1053905541636317214),(1125,8929278100439849910302),(1127,846824135369770964976767582230),(1128,100065222270992),(1129,85214298890262),(1130,1035930179346415643),(1131,3481969),(1132,8006855317920656318642),(1133,15906513068),(1134,3383659),(1135,12415533088),(1136,1414189110826229786),(1137,371),(1138,113259898847265),(1139,100616656707630),(1140,21475098641),(1141,12416630957),(1142,13208337187768711700553),(1143,63777848885280),(1144,8486484158686758821927),(1145,343),(1146,98414009008210),(1147,29058523168),(1148,3039543),(1149,123615100291544634567647238),(1150,463918595676708878),(1151,517946396499173398),(1152,83015275634702),(1153,47834259308566),(1154,311),(1155,16624574905800796888285198),(1156,247613398103517356855681761286),(1157,145657469730894100293893100078064612884498),(1158,2170465435547780508135207559380998),(1159,7852679198),(1160,3416435),(1161,128656685826126),(1162,3691249689),(1163,1666398390298755122),(1164,391843406298734618),(1165,10201014327),(1166,265738769112760346),(1167,1053944579064004651),(1168,129207783759947),(1169,199018786078794),(1170,208915330392156),(1171,3758481440),(1172,1058448728715903022),(1173,36573806387904480635379734),(1174,15772434587),(1175,15772434575),(1176,63779392602162),(1177,59380809351242),(1178,13651108582383788974135),(1179,297140974715023048830978760738),(1180,10551893420373029634070),(1182,96218677321870),(1183,1414193508872806426),(1184,3416427),(1185,57496048109911269118111202800784588822),(1186,335),(1187,1035946125889749142),(1188,118211393167510),(1189,1094495120404332698),(1190,202317320814640),(1191,3449191),(1192,1040449725315760270),(1193,486447589735653418),(1194,13960339611),(1195,1026942225773961431),(1196,208922980810851),(1197,129207784538284),(1198,83015275634714),(1199,118211594494102),(1200,100949106358957323512569887),(1202,125358889951436),(1203,11409670193),(1204,125359158419656),(1205,13872496542212252172313),(1206,102266795671609),(1207,950379),(1208,8486322025807343861928),(1209,1914056233065988110),(1210,102264782405689),(1211,1035928531555958934),(1212,100617193595030),(1214,2028466290842674116885172300431366),(1215,359),(1216,981897980947316763),(1217,1094477526070542490),(1218,120960976511003),(1219,16617195862012337906097615151594356742),(1220,2028456387322359838346025126608914),(1221,119311374598343),(1222,1094495120471548054),(1223,133605831188693),(1224,1094498968963555482),(1225,104576031409769848825667615),(1226,175929981050912),(1227,6715398548333900587023),(1228,93468153200689),(1229,126034464707929516676702239),(1230,124807925784691),(1231,247615514129579597174357114886),(1232,8120623136),(1233,10551893412126692425745),(1234,17594266632206),(1235,127007620407462),(1236,1099011915513651410),(1237,14765744338),(1238,109412682498185),(1239,8670960626971792859293),(1240,86446239846732505211420686),(1241,125358889861273),(1242,2028466291749552967052931537059858),(1243,100615380738087),(1245,8412692696942356586638),(1246,940931148387020655640126701602),(1247,534850549165912247018506551433),(1248,117279825469321911719968800),(1249,856727655831627959765636988954),(1250,14021182887209833275440),(1251,1099011914909311159),(1252,134156727762995),(1253,70730646787499302584705038),(1254,884828),(1255,15052993570294656000066),(1256,12214280222),(1257,1693479911513587742),(1258,262161),(1259,1414162721943052317),(1260,100063276400694),(1261,66528171884636),(1263,14315123789751940145186),(1264,1950125162796302374),(1265,120960977658069),(1266,133605831123122),(1267,175925618794525),(1268,3221479441),(1269,3514711),(1270,122407096840658888262115334),(1271,175929981067296),(1272,8633724794875492786192),(1273,125359158263965),(1274,3547447),(1275,3221479453),(1276,990910679237206161),(1277,8486475169637500305608),(1278,1425440),(1279,30239925518358),(1280,481939041164943407),(1281,8486466158589753508040),(1282,8043744286519219970071),(1283,1666398390298886194),(1284,133605831114962),(1285,12765628834200219279389),(1286,11476099122),(1287,11437373169657520111647),(1288,8966176092744169717970),(1289,102816485294234),(1290,3758358545),(1292,1526756559844163590),(1293,846853145309220564801958363154),(1294,129207314825421),(1295,8560329705974331457736),(1296,8043618185727237677083),(1297,1441271733566234656),(1298,409860003831472142),(1299,819754099772031030),(1300,136123914096138964260731154650880610000902),(1301,129207784562863),(1302,1058448728514699406),(1303,127000640020519),(1304,8043613682685285965914),(1305,145657470096019569166547312004427082432546),(1306,100067437764751),(1307,9664077854),(1308,1040428282691272873),(1309,12322780866295170981919),(1310,1558295504352436253),(1311,8929075414271926919334),(1312,66498779112442267255906444),(1313,11141234737),(1314,13873608934620693921833),(1315,8929206035155875692742),(1316,1666456668710273139),(1317,1094504467595583690),(1318,972895730301067417),(1319,202317320814639),(1320,127558852821063),(1321,1378133375638200343),(1323,202317119479885),(1324,120960977551517),(1325,133605428519127),(1326,129207382007965),(1327,1630361895557636173),(1328,3154370585),(1329,1657453312712507422),(1330,103367400792108542871592982),(1331,1094503916765896861),(1332,1035883994690215951),(1333,129207784669403),(1334,8929264581400738447502),(1335,97318390079534),(1336,16443408573),(1337,1089973926376063130),(1338,1504245710948802574),(1339,534850550051491076043279876240),(1340,129205234262173),(1341,1090000317138518221),(1342,118211594469399),(1343,21475827753),(1345,12618036865563303231567),(1346,8412701699742960402574),(1347,25503178868),(1348,1094478076094898330),(1349,124801549918278),(1350,9003105606939157643476),(1351,199025228603490),(1352,127008761110703),(1353,114363101438023),(1354,12617969311017995788313),(1355,1044962122311327951),(1356,8486479672687237652682),(1357,113813011087505),(1358,8412701696994047139994),(1359,1089991520709853338),(1362,6789226010294664552474),(1363,8966176092744169758924),(1364,10551929453568162258958),(1365,282280554205729115229634494482),(1366,1058472919918108847),(1367,129206576603278),(1368,1058460275534569670),(1369,127008023118031),(1370,86441553801713007995387935),(1371,1058449279075868826),(1372,113813011087535),(1373,1540347076943732758),(1374,12618090910408166268950),(1375,119861331804371),(1376,1035927981598785678),(1377,62871485144761566481203340),(1378,7674566196924947480712),(1380,1360178899908419598),(1381,58830449508426),(1382,59378997067824),(1383,1067482319471370445),(1384,458799),(1385,1504280895925338182),(1386,233653402353738),(1387,103915862720668),(1388,103915862761628),(1389,1094498968359354550),(1390,1094498968963571890),(1391,1089973926376104090),(1392,1040432681274695830),(1393,1094503916833038551),(1394,32040223802816536785543208),(1395,1040455772025569454),(1396,127005875372207),(1397,10201014302),(1398,15906611372),(1399,1040450824424702118),(1400,968374537144442910),(1401,8523422700980582056135),(1402,981886983817388059),(1403,8634004010904221769771),(1404,14832001054),(1405,269901155141203033518137425948),(1407,58827831894042),(1408,11437499272096421175334),(1409,125908511481958),(1410,3652689537967054798854),(1411,1044962121573064870),(1412,7718395934),(1413,1058470169796755610),(1414,1040450275608436886),(1415,14832050291),(1417,1414162722278776874),(1418,1040450824827379878),(1419,126458401571015),(1420,79170139185167),(1421,113259361722383),(1422,100065222246433),(1423,4464639043075850993704),(1424,1657381842778980369),(1425,981863889644036127),(1426,355810211233259542),(1427,12617969311018801094687),(1428,1058449279075876910),(1429,6937420966373134866862590713282567),(1430,96768768688283),(1431,100066027577377),(1432,11812593830),(1434,98967590600734),(1435,8966113033551817031834),(1436,1040455773099507878),(1437,1094503917571063974),(1438,1094503917638443174),(1439,8375664084311025746090),(1440,101716571013289),(1441,121510666354899),(1442,85214298890254),(1443,78617229123610),(1444,1035927981665935533),(1445,265729972281516046),(1446,990905730965176473),(1447,129206509420719),(1448,66497598520821549844570252),(1450,544757696257672149703024877713),(1451,12765556771658043711519),(1452,1058470170803527855),(1453,121510666248348),(1454,15704367134),(1455,972895731106365592),(1456,102816149790865),(1457,125358554357905),(1458,1657391190574424112),(1459,1657391190574424111),(1460,128656685768782),(1461,114856586588201142180347920),(1462,990912328639144093),(1463,7859263322892843270280),(1464,13355929156955920621615),(1465,14026604591),(1466,8523233530552564129959),(1467,129208119345182),(1468,8523413685532976595112),(1469,65288783476248604570755208),(1470,1693479911446478878),(1471,10201530401),(1472,73450914556265487358607560),(1473,13208386729564038815782),(1474,96768767614991),(1475,224308023345251),(1476,1925349),(1477,8929260079450915717270),(1478,11812593819),(1479,127008760987814),(1480,113261912113209),(1481,133056342933609),(1482,128658296356969),(1483,98967590600824),(1484,1058472370632253582),(1485,3357573164581626568726),(1489,968375087236792473),(1491,1035941169831927838),(1493,1026942225639727261),(1494,16242221173),(1495,1089970077414260853),(1496,124806650757288),(1497,8412557571359201657000),(1498,100063410806838),(1500,1693419988130259000),(1501,1099011914909573335),(1504,129207314825403),(1505,68915671624569631903293594),(1506,819754099772031033),(1507,202326045163568),(1508,968374535332282392),(1509,15772434607),(1510,79168125919262),(1511,1040432681274720431),(1515,127001244287006),(1516,62476170260688123431504759353724174370),(1517,65289853400915678606860424),(1518,11437499272096421175318),(1519,133605361377451),(1524,8486430115490425069607),(1528,1035926881885814886),(1529,8633913996085943459883),(1534,1035927977906790439),(1536,21475221536),(1537,94911671576630320557309996),(1538,7969817691493806317718),(1541,1630361895557357615),(1542,62870562861605474578579596),(1543,126454038577185),(1544,1099011913835569335),(1546,8744693534779314937998),(1547,65288783422209257534333078),(1548,108203104088588605979025455),(1550,13873005512194010202168),(1551,747786513489713412628992614414),(1552,927843781712404495),(1555,981886981401468955),(1557,129207784661167),(1558,127558852329543),(1559,810742502202146832),(1560,6862837345655286128655),(1562,1058472371437617359),(1566,1040450275608486038),(1567,119310837670039),(1571,1040455771018895529),(1572,1914121654074990606),(1574,1040455771018879144),(1575,123314898239734150616121410),(1576,940869491805035133013149941794),(1578,129204428857489),(1584,8486340044054076768371),(1586,8671005662968670707854),(1587,203417369329699),(1589,91277847339953085911261215),(1590,2312442299146564760276648040136722),(1592,126458200187035),(1594,104580717400684026562592794),(1597,8670996655768945770638)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x93a29cc5f90a71 0x82415785d101f2 0x15744fa85e704d2 0x275c069844c8bd3) (w 0x14e43168211127e 0xcdc2ae85770bf2 0x141230cc5e9139a 0x1a342d9850f0afa)) (q (w 0x192c46b8b1309b2 0xefc2ae85770d06 0x13c44e6833712de 0x136417b8a3289b3) (w 0x1f34282826d066e 0x179c34188d7055a 0x27344b783bf0aba 0x1be400744d989e2))) (q (q (w 0x14341af83eb0f12 0x142c4f5860909aa 0xd8c00283ee89ab 0x1ec18a839f0ad2) (w 0x135428c8923083e 0xbcc17c84c50f72 0x1ec43bc87270bea 0x192c33f89eb0c12)) (q (w 0xefc33b89110d06 0x180427889cd12de 0x11fc26542f98c22 0x140417c82bd14be) (w 0x17e44e686830c96 0x7d409b84f10a72 0xaf63d881f90e4e 0xaf434886190e21)))) (q (q (q (w 0x142c108893f091a 0x1c9c26c85b30a72 0x15742bb87b10ef2 0x13c44e6896f077e) (w 0x1c4215ec7690f7a 0xaf63b482bd0bd2 0x2c7a17cc11b1429 0x26843a9439f8316)) (q (w 0x13045c9873d10c2 0x12343e6869103de 0x1e1a265c7bf09a2 0x19d42698535139e) (w 0x7ec2fc873d0d6a 0x1ddc39281e303de 0x13561ba84f10f5a 0x179c325899508d2))) (q (q (w 0x1efc2ae86830996 0xe4431044d9806e 0xf1c39e43918886 0x7a413d88c08a03) (w 0x9ee01b850083d3 0x10b2074c0e90185 0x1694068868500ee 0x49c44140778cfe)) (q (w 0x143632a870e8a03 0x143226cc4d90f75 0x9d4128450d8076 0x14e601b84688a1f) (w 0x9ec29c81e30205 0x21c01b84d90a1a 0x9c457487528207 0x9ec234864703c6))))) (q (q (q (q (w 0x10262048a9489b3 0x250a286c1f91095 0x225229cc3990122 0x8c432342338466) (w 0x12f22bec5f912de 0x21422d9c17d02e2 0x13643df45e9928a 0xdc32344d9806e)) (q (w 0x6dc59f461984e2 0x19ce3088a1a8cd3 0x1efa265c0370995 0x135426546198c32) (w 0x169c1038c030997 0x7d4133856704c2 0x1c9423482af14fe 0x15dc13d81c10f5a))) (q (q (w 0x40c341864b0aba 0x177401b87bf132a 0x40e30c875304ae 0x13fc3dd84cb0f6d) (w 0x1efc4ca81030ece 0x1774245803704f6 0x1a0c32582570ca2 0x1514323403789b2)) (q (w 0x2f3c33482968207 0x15e213dc16303b2 0x1d1a265cb210982 0x136636b84d58a5e) (w 0x136401b8a8b1411 0xb341f986d10986 0x100c18e8ab110f6 0x1b5c20686cf12ca)))) (q (q (q (w 0xc7c36344d98d8e 0x1cca18fc6cf12ca 0xfdc461814704c6 0x99c36886d7059a) (w 0x201c18f87ed06d6 0x1b1c44084030d06 0x1b5c368840d0d9e 0xfde0ec803c863f)) (q (w 0x192c445847d1245 0xc3417286d30d06 0x1034440831f10f6 0x220426c86cf0d8e) (w 0xc7e20686cf0d8e 0x135636b84d5006d 0x136641483f51821 0xa3c10388d90a49))) (q (q (w 0x1aec26c86c301a6 0x15dc29682670e66 0x1b2c2ae87470fda 0x104420184d50bf6) (w 0x1b4418f83510d9e 0x17cc29844d58dae 0x155c22184f70fe2 0x1b3436286bd0ab2)) (q (w 0x198412b867d0a5e 0x1366263816f05a2 0xfcc289847d1115 0x13643658a1d071e) (w 0xb4433686610a96 0xdc297866304ae 0x1b3c4b2832f0806 0x1b5c26a84a109a2)))))) (q (q (q (q (q (w 0x18fc1f98a108a63 0x103420886cf0a62 0xeac44643f389aa 0xb34433885089ab) (w 0x14c61bd88190d06 0x1a0c298864b0c25 0xb345698ac28a63 0x192c293847d1116)) (q (w 0xe4341831310ce 0xe3c31d80368af3 0x21e431089db0cfa 0x1a5a2d3c4f1088e) (w 0x169c35c85790a62 0x103436789650822 0x11dc23a831f0dae 0x25ba23bc3f30da6))) (q (q (w 0x11f449945318a5e 0x206c1d5830d1412 0x11dc3658531006e 0x1b5c206846d09e2) (w 0x2d9223bc3f30da6 0x8c429a85f50bf2 0x1fdc3a383790ca2 0x1af4278869104ae)) (q (w 0xcbc20186cd0d8a 0xc7c36986cf12ca 0x1b4436b84c307e6 0x81c5e7423188ee) (w 0xfce0fd89e8863f 0x11a401e81e310b1 0x142223bc6d3078e 0x18a22bcc54d0556)))) (q (q (q (w 0x130c263841b09b2 0xdd45b183b50af2 0x11dc087811508f6 0x11042ab84ef09ea) (w 0x1a5c2ee866d0cfa 0xfcc12b879511ae 0x1b5c298852f0d06 0x1b3c36686c5006e)) (q (w 0x97a23bc6bb0462 0x12a41fd81470a3e 0x1b4431c84c3059a 0x18dc45384e7090a) (w 0x1af42d4856d030a 0x99c369850b0d9a 0x9e44e284ef09ee 0x1b5c15587331236))) (q (q (w 0x12a6341880711ae 0x7bc26ccc550079 0x12a4156856d83c6 0x225c43884770da6) (w 0x15742f38a7f0cee 0x46c34b86d70d86 0x1742254c2310d76 0x2d8c06983a71392)) (q (w 0x110426a847b0d96 0x12a44b788790a5a 0x11dc33b8871112e 0x46c34b86cf021e) (w 0x12a636182310d76 0x313427884870da5 0x235c0f1817d0a0a 0x20cc0b185e31662))))) (q (q (q (q (w 0x12a426ac4c10c82 0x206c36545a788ee 0x1b1c4918527061a 0x2c1c23e88dd0da6) (w 0x58c43085dd167a 0x12a42d386411066 0x25a400a45a788ee 0x58c45d8b0705c6)) (q (w 0x12a436784d50c82 0x263226ac5a708ee 0x183c07a86cb010e 0x6d43ec86ca8b4f) (w 0x1b1c61e885b010e 0xac42ee85810b4e 0x1aec26a86bf03de 0x8c423b84a90d86))) (q (q (w 0x135625483c6836b 0x1a5c1c380510239 0x1aec23483f303c6 0x47626a803d0952) (w 0xde44b785f9189d 0x11a43198a57132a 0x1b1435e86d70986 0x6d436884a90d9a)) (q (w 0x47436386510bba 0x133414844d584ae 0x265453f887103ea 0x1b5c1e3867708d2) (w 0x95c2ee84a90d9a 0x1b4c57186cb01a6 0x1b0c35d847709aa 0x26f41e0893689ab)))) (q (q (q (w 0xabc2ac80c701c6 0xbb422986b90562 0x1354220851b002a 0x17742bf867d023a) (w 0x142c25481b504ae 0x1b1435e86c308ee 0x1aec11886cf0d9a 0x21e45e086d281c7)) (q (w 0x47c0838583112e 0xeac4c68453010e 0x110407186bb0462 0x11741c78b5e823b) (w 0x1b2c00a835102b6 0x11040718231023a 0x11043ca86d6823b 0x47608e81b5806e))) (q (q (w 0xd444a4815b0141 0x1b3c22989f3002a 0x88c3b543c181c6 0x1b1c457803d16be) (w 0xb3416f8087061a 0xeac4c689691296 0x47c06486cb0f82 0x38c35d86cf0d72)) (q (w 0x6d41e08231018a 0x11fc293411d823a 0xf065b0803c836b 0x2a4223bc1e303de) (w 0x11dc3e644a98c26 0x15b423444d581c6 0x1354369810f0aff 0x1fc413c841a8b4f))))))) (q (q (q (q (q (q (w 0x194433e85070a12 0x14bc2ae82570bce 0x8fa20dc6c50d7a 0xdc11183a7115a) (w 0x21da1dac3b50836 0x15b436b83b50e66 0x169c23d838716c6 0x8c436784d50da6)) (q (w 0x14121dac11d01c6 0x178c2ab88d70206 0x11dc081c2b11122 0x43c2bf86d309e2) (w 0x38c1da837508f6 0x38e36b8231023a 0x1aec07183f30d2d 0x47659d803681c7))) (q (q (w 0x13bc4e64231859a 0x8241078272876b 0x12bc2dc864b0422 0xda107c55d0d06) (w 0x1043a2427395ba 0x1043c4441b8d42 0x31c61844778d6e 0x195440886850caa)) (q (w 0x1356106828e895f 0x3a2b6c2d71609 0xac55c457f87fe 0x1f5c30645a785ca) (w 0x13e43cb83d10eaa 0x3142d3871101aa 0x1ef22d3cb2d03c6 0xdc24582a716b2)))) (q (q (q (w 0x2ae40ad8147059a 0x14c015820503c2 0x169e2d387b906a2 0xa6c5cb81b701f9) (w 0x3f62d3871b1426 0x25e45708255172d 0x235c43384ca84ab 0x954043810b0b0e)) (q (w 0x78c01d821d06f6 0x1c4402686b70236 0x78c4f486b6843b 0x1c440f081d9009a) (w 0x191c0f987e684ab 0x1ec43bc835d08d2 0x5ae08d816b0e4e 0x46c0b585cb102d))) (q (q (w 0x1c4414e82070f12 0x2d8435b81470eaa 0x9544c1816902e2 0x181c3d1416981fa) (w 0x464323416b8f7a 0x1a0c32581b482e3 0x6d427f87bc836b 0x122c3d180fd0f12)) (q (w 0x6d60b487b9006e 0xe3c43c843d1245 0x198433e864b0a32 0x11fc16882570d06) (w 0x81c0da8c2b0f7a 0x5a424580370f72 0x18842a9873682d3 0xc4c341864b09ae))))) (q (q (q (q (w 0x5a60b4829c836b 0x284c5168195172d 0x58c11341f38346 0x6dc0dd81d9114e) (w 0x284c14d8169172e 0x2b7a0ddc1a3053a 0x57c0be8b3d043a 0xa740f981bb1472)) (q (w 0x68c07e878902d2 0xd920ddc02302fb 0x46c38841f38626 0x9c313421d8d6e) (w 0x2a4456f42558756 0x15d44d180c5091a 0x8740dd82550cfe 0x13435b87110f12))) (q (q (w 0x10f622089c084ab 0x31412a81a102d1 0x1c4433f85751346 0x13410e86b70f12) (w 0x1d52265c5f704ab 0x1f7c043809902fe 0x9543cb84cb168a 0xec02686b7043a)) (q (w 0x5aa12ac7890e22 0x6ec3c4803b06f6 0x13435b416b84aa 0x46c474416b82d6) (w 0x95c2ee80510d6e 0x23020b5c16b0e22 0x30a0ddc9d1146e 0x6060c184cf0302)))) (q (q (q (w 0x1fda12ac5df0079 0x131c1bc85090556 0x2712265c2570ca2 0xab413c827d082a) (w 0x161e08a81648a13 0x2a641c78ba7067d 0x161c0e88a1d0642 0x3ac4d984750806)) (q (w 0xc8608f8413001e 0xcfe2fa85f90a11 0x131c3fb82ab14c5 0x1774328867d067e) (w 0x25bc12b85350a6e 0x26cc19783210e1a 0x1c1c08f80eb0806 0x161c38886f70dfe))) (q (q (w 0xdd426385028643 0x1104225847b067e 0x1774328867d10f2 0x25bc12b85350a6e) (w 0x1bfc383870d16ba 0x101c26545a78dee 0xe1c00787010997 0xbb44b4847b15c6)) (q (w 0x14dc2bc45cb821e 0x112423d833f06ea 0x172c4de84410896 0x1f842ee86510cfa) (w 0x1c1c08782d104ae 0x1c2c26186f70dfe 0x43c19085a703a2 0x161c388812101d6)))))) (q (q (q (q (q (w 0x56c59741d182ca 0x7bc05b82ad06f2 0x4044de803d098e 0x95c37e85dd0cfa) (w 0x74425c8447019a 0x1c1c37f86f70e22 0x33609081650b0e 0x2692000c0011655)) (q (w 0xac52041018092 0xf20e8c02116c6 0x46c3584321809a 0x1a6c08c869686f3) (w 0x48c08d86ba8897 0xfcc35541238896 0x4bc483444b8e0a 0xc2a2d3c1310266))) (q (q (w 0x14bc39b430b8092 0xa3a2efc3970b97 0xcd43ad45e381a6 0x15ac30083190d0e) (w 0x18241af8363008e 0x13d43ad43198cfe 0x34429c4335888a 0x17ce31c87628a73)) (q (w 0xa322fbc9b506c1 0x17ee0b6821104d2 0x10de1948659086d 0xca43ff87a10869) (w 0x192416f88b28c27 0x27fa309c61312d2 0xa4e14982110392 0xda30cc8a7006d)))) (q (q (q (w 0x142c11443ab8756 0x87e10f80368453 0xda110c221006d 0x148401b45238a46) (w 0x149629280368a43 0xda294c529006d 0x142c29e4487890e 0x1236285848c8a7b)) (q (w 0x89a28fc51f006d 0x142c1d842278a16 0xe9e1d380368763 0xeba1d4c3a9006d) (w 0x142c1d943af8a16 0x88e11180368767 0x18aa29fc50b0a7d 0x252c01b46218a16))) (q (q (w 0x122e285848a8c4f 0xda315c991006d 0x284401b463b9412 0x19a62858a468cb3) (w 0xda347c7e5006d 0x279401b46b5931e 0x1afe52580368d73 0xda188c50b0621)) (q (w 0x142c41c46d78f82 0x1b7654680368db7 0xda371c50b14f5 0x8e401b463f8c7e) (w 0x1b9e28587388473 0xda374c7fd006d 0x2e0401b45658aca 0x1bbe5dd80368dd7))))) (q (q (q (q (w 0x2eba378c50b1759 0x271c01b46f38a16 0x1c6e44980368e1f 0xda392cadb006d) (w 0x1f0c01b473997be 0x1d4e4c680368e7b 0xda183c307006d 0xafc01b43cb8796)) (q (w 0xd561aa8036857f 0xda39fc73f006d 0x142c37c45998b32 0x1d6e4d480368df3) (w 0xda3b3c50b147d 0x142c5c541bf837e 0x61e28581868ed7 0xda34ac50b0d29))) (q (q (w 0x52c01b4015802a 0x1dde40d80368297 0xda228c451006d 0x142c2c4452b8a56) (w 0x1e1e4c180368b13 0xda3cbc50b1069 0x2a2401b47a1967a 0x1ede28589c28f5b)) (q (w 0x174a0adc15b006d 0x5fc01b45d38a16 0x1eee2858a7282ff 0x29b23dfc50b1195) (w 0x228401b47c18a16 0x1f5e2858a9e8f87 0xda3efcae3006d 0x142c3bd47e5966e)))) (q (q (q (w 0x1f9e53380368ef7 0xda3f8c50b119d 0x2a9c01b47fd94b6 0x124628584908fff) (w 0xda1f1c3e3006d 0x142c2ec440f881e 0xd9e1b380368a17 0x203201bc0cd006d)) (q (w 0x5ec2f887310076 0x30c043801702ea 0x33608d8081017a 0x1532255c4470955) (w 0x7f40a245d98a5e 0x1ccc46041fd83fe 0x20462618b828be3 0x1d943b18c190e81))) (q (q (w 0x176108805c9037 0x432414c89f0a49 0xf0c36d4835808e 0xf7c4fb46db886a) (w 0x1d545da854b0df6 0x1b7c12b866d0cfa 0x13dc2b343df8806 0x1c543a585570abe)) (q (w 0x152c0b7867d0e86 0x9e429782570cda 0x24404b84030cc6 0x1b8c4b7875082df) (w 0x1e522d8c00f0b62 0x2af41f683930c52 0xcbc2d882f302de 0x1d2c20989b3001e)))))))) (q (q (q (q (q (q (q (w 0xf7c06f874d0e86 0x152c33f89eb0df6 0x100c29782570cda 0x249457d855682df) (w 0x5bc39942f38a5e 0x5be3aa84030cc6 0x1bea197c3c3075d 0x1bea1efc6c10232)) (q (w 0x11ea2d8c6df022a 0x1a401c89b301d2 0x3a62d8810f0e9a 0x1b8e5b1847517b5) (w 0x16c4087874d01d2 0x43c37185b081d3 0x5bc3f246e38e9a 0x9c01180a501de))) (q (q (w 0x30c05c8031009e 0x20e607485b1021e 0x1d5422087950fc9 0x9c011847b0fcb) (w 0x1b8c08780af014a 0x2be0748839009e 0x13bc23e81dd0e9d 0x2a7400786dd097a)) (q (w 0x150429d834f05ce 0x105c209846d0eaa 0x78c51a816f1366 0xc4013802300e2) (w 0x1fc04086e30e9a 0x16c441c804f0e8a 0x43c05780c101d2 0x5e411d8a26815f)))) (q (q (q (w 0x116c475807101ee 0x16c4087874d16c6 0x26cc05780b5058e 0xe44d940b58e9a) (w 0x2d62d8874d016a 0x16c2074cb6308f5 0x290c15641dd8062 0x8ec06a82a2869f)) (q (w 0x116447580ef01ee 0xa8a22dc5b1021e 0x77422d453b836e 0x276222dc0af015a) (w 0x1f9407746e38882 0x13c0138023014a 0x77405685b1021e 0x2d8c03440ad815e))) (q (q (w 0x43c3a6845b015a 0x5e403840ad83ba 0x2bc3a68b63050e 0x2ec04085c503ba) (w 0x16c405a810f015a 0x11ec0118500815b 0x18402f805b13e6 0x4c2d8810f0e9a)) (q (w 0x8ec143405b815a 0x213c415875080bf 0xac394896709d2 0xe240de8b8d0052) (w 0x43c0368375070e 0x35c55f40618b62 0x104c12182350a4a 0x6dc23d8a2702de))))) (q (q (q (q (w 0x194c3a0806100ca 0x43c02d801101ca 0x16c4056801313e6 0x2cc074405b8e9a) (w 0x18600989f30102 0x27cc01c806310d1 0x16c07740638026 0x27cc030806301ee)) (q (w 0x4c2d8810f0e9a 0x148202dcb1d015a 0x16c1ef40ad871e 0x28b43298ab680b7) (w 0x2ce02d8646815f 0x2d60438c3d0115 0x1d42072c3f30df5 0x19d427784f10e56))) (q (q (w 0xa074c48b176a 0x12042898519045e 0x3421289ed0c6a 0x28941f2836100e6) (w 0x106c40b89a314ea 0x16c3a187150d42 0x19fc30485750e8a 0x245a07bc2d10cc2)) (q (w 0x1cc00684250006 0x2894084836306c2 0x16c3a187150caa 0x19fc30485750e92) (w 0x1d02006c2d10cc2 0x22940c281dd8d02 0x1d4441f84fb09d2 0x15fa117c30d0626)))) (q (q (q (w 0x8bc1af8865059a 0x8be01d8087020a 0x4dc3a881f50f99 0x1d0406289ed015e) (w 0x1ca411787fb0d0a 0x3401d884f008e 0x1d545da8a45132a 0x1d2c1ba80f70712)) (q (w 0x1bec02d87430e2a 0x1d1407484a102de 0x19b432885dd0e92 0x19fc2d2860904ae) (w 0x4ac371847a801b 0xdec07b40af82de 0x2ba07bc7450d42 0x1bec3a480f7001a))) (q (q (w 0x1522006c0e90942 0x1a843aa866306f6 0x11ec094812b0e66 0x114c3a2816f00b6) (w 0x26141b040af801a 0x16c350841b1346 0x15d422987450df6 0x1ccc05940f78c12)) (q (w 0x287c52e848c845f 0x8bc040818113c6 0x3dc0958b630716 0x3a40b7874d0cfe) (w 0x2bc1ba800d08a6 0x17c446f80cc801b 0x1bec02d847903f6 0xe1c350888102de)))))) (q (q (q (q (q (w 0x2be3a6800d0706 0x2d40948b0f1699 0xb841b8803b0caa 0x3a40b786fb00b6) (w 0x2d600680af0eaa 0x4a4360873312d5 0x19b405a89f308f6 0x2acc007875504ae)) (q (w 0x5bc3a6800d015e 0xe4036400d81d2 0x1a840f1872900a2 0x26cc1f98469078e) (w 0x1bec02d874d08ea 0xbb43ed40af8252 0xe1c23d844113e6 0xfcc35040b58252))) (q (q (w 0x1c543a580af016a 0x1d5437d874d0e86 0x212a057c05b0c82 0x6144b340b583ea) (w 0xec066c4690d02 0x1bec02d80d31082 0x35c21c40e98e82 0x34229800f0756)) (q (w 0x9e40fa842281ef 0x2cc23480cd04fa 0x1c543a5803b008e 0x1d0437d805b0e86) (w 0x2be05787450eaa 0x9f413c81f50acd 0x25c20e80b308d2 0x3dc057810b0212)))) (q (q (q (w 0x1c543a580e90e92 0x1d0437d805b0e86 0x1cd2057c8570eaa 0x121c27f40cd89fe) (w 0x157402d88f681d3 0x5be02d82b081ef 0x1340b781a112cd 0x95c2ee80f70e52)) (q (w 0x2be07286a1015e 0x1f52072c03b0fa9 0x2c0437e40f7807e 0x2bcc573416f941e) (w 0x8be17e8aee8303 0x73a11ac29310c5 0xd742b3814903d6 0x1ad431d414981fe))) (q (q (w 0x36c21c41eb8756 0x7ae1d5823903d6 0x90e3a689570ff9 0x199427785d50b05) (w 0x1d0437d86df09d2 0x10c45e087e70e72 0x21c3fe844100b6 0xa1e1d582430ea6)) (q (w 0xa1e143832d0c4d 0x7ac24482e312d1 0x1ff43a682430dae 0x7d428641eb850e) (w 0x11a42e880b304f2 0x2bc36f80c70eaa 0x2443a0805b0e96 0x1cda121c1eb001e))))) (q (q (q (q (w 0x23b2143c393077e 0x8dc11342f785ee 0xb1214cc29901e2 0x9c443b42c58932) (w 0xf7e223842885fb 0x1014203826b18a1 0x1dc438f87471772 0x53433b88970fc2)) (q (w 0x177a0a6c2d1129e 0x106e3d5826b88fe 0x127c387849d00ce 0x128c2a844238932) (w 0x81c131851904ce 0x21c400897702ce 0x1c3c1cb87b30c8a 0x1f8444c8499093e))) (q (q (w 0x2fc416886610c2e 0x10a60a1813d0282 0xdf20c9c1ad0325 0x64c05881cd0092) (w 0x17d42f785ad0c16 0x123c5b287f90672 0x101c135828b0ee2 0xf40f78429080a)) (q (w 0x1a0c46b887d0846 0x1e6c24f84990e1e 0x22645f887b3166a 0x2c609e81430282) (w 0x219418684e90835 0x19dc34088ab030a 0x1d840698bf1093a 0x4f40a181411132)))) (q (q (q (w 0x81c1d685288327 0x1d8406985d10326 0xb2424f84990162 0x5043d98b350f36) (w 0x148a058c143027a 0x127c24c85d1040e 0x14c43d5419381a6 0x1a040c284e7035b)) (q (w 0x12643b080d30326 0x1ecc59a879b093a 0x64e0a1813d0282 0x104c0b3828904c5) (w 0x59e09e814307fa 0x59c04f8a610d9d 0xb24033803d0762 0x4f40a08b35093a))) (q (q (w 0x64c38780b10286 0x1b3a0b3c499093e 0x100c209855104fe 0x11fc31c82cd0cd2) (w 0xb2426181670f56 0x253c3f080b10f66 0x127c0c9870f05a2 0x4f40a08bf10932)) (q (w 0x46c44440b18286 0x51c61641678d5e 0xd0c02481cf107a 0x7bc164837502ce) (w 0x126424d8861007a 0x73c0a384b682cf 0x64e24d84990092 0x3034035812d1359))))))) (q (q (q (q (q (q (w 0x840a0813d0402 0xec01f836f185e 0x12dc25a8147039e 0x219c0b381930f02) (w 0xf40f7868310fa 0x126459a80b110c2 0x5040a1813d0936 0x15c45e28a0e8163)) (q (w 0x5040a1813d05a2 0x4f454b88990e9a 0x51c05881410286 0x59e24c849b096e) (w 0x104c230844108f5 0x9441f38105025a 0x19dc1ba85711156 0x1e6c3d5885105a2))) (q (q (w 0x4f40a1814108be 0x2f145c489450e9a 0x4f40b38781058a 0x12dc0a381410286) (w 0x294424c849b0162 0xf9a096c49b0932 0x2f1412880870e5e 0x1d340a08143027a)) (q (w 0x4f40a18bc482cf 0x7cc3c041938282 0x1e6c3d38b03025a 0x4b45c487aa825b) (w 0x1a0c4a788671186 0x1e3c0b382cd05a2 0x1ecc0c98905141e 0x1532096c0b10e9a)))) (q (q (q (w 0x12ec5f884a50de2 0x50c1cb83f1059a 0x126c0a0813d0932 0x185c3f081470f66) (w 0xb2424f84990dba 0x50444c80990f36 0x64c168813d0286 0x59e09680b10e9a)) (q (w 0xd7417a861d0815 0x19c04487ab0c66 0x1f0c10382250cde 0x2ee401e86f1077a) (w 0x2fc43f681510986 0x4f424c8143096e 0x1c7c24e849b0282 0x1f841eb81470ee2))) (q (q (w 0x1ecc34188d705a2 0x64c09681670e9a 0x71c43140b18162 0x2c4384412d855a) (w 0x59e4d087b28163 0x9fc36782291745 0x1bbc3d9864704ce 0x50c0588499093e)) (q (w 0x8061338aa483e7 0x7bc01e80670359 0x7cc3d9849d08d2 0x1264058849f0dde) (w 0x6b40c98646835b 0x7ce16483ae835b 0x26aa114c45316d9 0x126424f870f03e6))))) (q (q (q (q (w 0x19c28b87aa83e7 0x7cc22083c7007a 0x6b4058849d0932 0x1e02033c1670e9a) (w 0x230c3d582d50af6 0x7ec61787b31022 0x99c4a78843028e 0x2fc432382d108d2)) (q (w 0x2c424d849910c2 0x6b444c81670e9a 0x19c09e81430282 0x14d422641ad93fa) (w 0x145c4b7862d066e 0x1eac4eb85f90c66 0x139c59a82790986 0x21c446b81850f66))) (q (q (w 0x191c33b86830d1a 0x7bc01e886117e2 0x6b43e1820708d2 0x59c3a680670ec2) (w 0x127424d848f0932 0x5040a1813d0e3e 0x3ca033c0b10832 0x38421d86ed0042)) (q (w 0x1744062810f0882 0x1d841518207139a 0x127c24c870f0f86 0x5043d584f100ce) (w 0x2f62070c0b10286 0x19d413e8279080a 0x1dc438f854d0e8e 0x59e26182d10fc2)))) (q (q (q (w 0x1d841038a0d09cd 0x1bc438787c301c2 0x127c24c87b302ce 0x50c0a08899093a) (w 0x18c438440e1827a 0xb442b887c3040e 0x1bcc0a641678e9a 0x1d340c987b302ce)) (q (w 0x50c0a0889901c2 0x283c38440e1827a 0x1d340c984b7028e 0x226407087a710c2) (w 0x50c09e849b0932 0x38616885710282 0x94423d80ff04c9 0x3ac0a382cd08a6))) (q (q (w 0x1e0425b84b5166a 0x43c24d87a71606 0x198c201874d00ce 0x126424f86ef0326) (w 0x50409e80b10f66 0x1f840c98bb90286 0x1a0c43382d10ae2 0x126424f86ef0de6)) (q (w 0x4f405881410286 0x11ea0a6c0e10f66 0x104c2bc816786ea 0x46422986cf0986) (w 0x21845f88b3501d6 0x1bbc37987b3029a 0x1a0c3f088d701c2 0x126c24f849905a2)))))) (q (q (q (q (q (w 0x43c0a08143027a 0x942070c0b100ce 0x2fc40a887d501fe 0xb442b88b350b92) (w 0x7bc033874d0326 0x50c09e80e1007a 0x3ac03340e18282 0xa8c298870e81d7)) (q (w 0x46c617803101e6 0x29743d587b3166a 0x43c24f849901ae 0x50c0a0813d00ce) (w 0x38405880eb08a6 0x2c60f880f680cf 0x1a6c34181ed12e5 0x2f1a070c03b009e))) (q (q (w 0xfc40e784e9094a 0x194430b887d0e1a 0x95c1688683031a 0x9401381ed01c2) (w 0x13c029869b007a 0x1c2c1c780870076 0x28dc3e640e18e06 0x3ae386837106ea)) (q (w 0xd440ad86950765 0xfc416680ea81ef 0x1c0c5cc82d10c2e 0xb344248087071e) (w 0x1c0c168861707e2 0x1bf40708087071e 0x23cc1f640e181ee 0xf45b988b281d7)))) (q (q (q (w 0xdcc30b8712827b 0x14c45e802d05a2 0x5c08780c28283 0x1c440b082590a92) (w 0xe1c25e83c90d36 0x13041ba83831102 0x100c166813d1166 0xb4430b83ed07e2)) (q (w 0x1c0c07080a30282 0x5e0338087071e 0x48c51b8aeb1181 0x27c1fc88b3070e) (w 0xe041b64017802e 0x19c44040c3809e 0x5a09ec36b01c3 0x4820a0c03b1202))) (q (q (w 0x5040a1c10f01de 0xf2454d80230036 0x195209ec13d078a 0x4f41b94141807e) (w 0x1fd40698622827b 0xaca0a6c6ab0d46 0x177448681c504ee 0x7a403b84dd008a)) (q (w 0x56c23f865504ae 0xcac355814d0d66 0x1a9434b86b10652 0x50418683510d5a) (w 0x269c1f14141871e 0x196a0c9c4a10f82 0xa740a641ad83da 0x64c0a3825b035a))))) (q (q (q (q (w 0x504194802d0056 0xdc4091830d071e 0x5c1fa809f027a 0xb431e4141810e) (w 0x27c0918141007a 0x50609e8027027a 0x5060a0804f1091 0xd40c9c4531039)) (q (w 0x8c00d8142835b 0x8401580ee8037 0xe1c00d83728287 0x43c01b814308f6) (w 0x2d0c1d683b30792 0xafa0d6c1ad157e 0x22f40f0825b0912 0xb419581410766))) (q (q (w 0x4a40a141e9804e 0x1e7c470875c83db 0x160c43888ab085a 0x5320f8c7f315ea) (w 0x7c40a181270e62 0xc3419581e9007a 0x28c0d6838f010e 0xeb41e48b43002e)) (q (w 0x1fd20a6c14101ee 0x7a655c803d10ae 0x49c01888d301dd 0x3dc0a6881303d2) (w 0x21c5a183ad0792 0x5c0a080a3035a 0x30e03380c2802f 0x5e00b83290279)))) (q (q (q (w 0x3c166838f1205 0x5e00b83f9010e 0x27e207bc127103d 0xfc40074127870e) (w 0x7bc01f88b6827b 0x5c0524141870e 0x6b633d8522829b 0x1c420f4c30d06e5)) (q (w 0x50432a41f18ff2 0x5061c3803d0376 0xdca0ddc48b125d 0x50400d812103da) (w 0xe1c44084710792 0x5341fc80871166 0x50603380170142 0xe9c24686f91581))) (q (q (w 0x2ae41b8802d1102 0xfe40a08b4f00a6 0x5e0338017029a 0x4f20a0c42f1685) (w 0xe3c04382cd07f2 0x5361d88014827b 0xf424681811395 0x19c165418180ce)) (q (w 0x966033896483e7 0x80a132c0671031 0x19c4d9420380ce 0x9de033865884d7) (w 0x18fa0a2c0670289 0x19c3e4428980ce 0xb160338a848567 0x2d8a164c0671375))))))))) (q (q (q (q (q (q (q (q (w 0x19c32442cb80ce 0xce60338bb285eb 0xf2a1a1c0671785 0x19c54e435d80ce) (w 0x6fe03381be86d7 0x25a218dc0670635 0x19c5d5436d80ce 0xece03389f286fb)) (q (w 0x20521dec0670a35 0x19c12243c580ce 0x6c603381b0848b 0x16821c0c0670701) (w 0x19c43f43cb80ce 0xf9e0338c7a87c7 0x142a1fac0670ffd 0x19c0e8440b80ce))) (q (q (w 0x106e033843683a3 0x7f2211c0670c25 0x19c03041fd80ce 0x18e033806280c3) (w 0x3b2033c06712ad 0x234287442980fe 0x1ec50c83a2811b 0xb544058903076e)) (q (w 0x1ee32a8685008e 0xd8a1d1c52b05a1 0x26436443b78bee 0x280401e442f8eda) (w 0x10c63ab82bb056e 0x10de42d80171879 0x116e15785fb0561 0x117e15c82bb1269)))) (q (q (q (w 0x11d615c82b716ad 0x172a22fc8e308bd 0x11d223cc2b90576 0x1bfa235c6ff08d6) (w 0x117c3ab447588ea 0x123e56a868288bf 0x1de224cc2bb056e 0x179c2e6447988f2)) (q (w 0xaec15a86390c86 0x5cc60b449b84e2 0x2a43d087350d8a 0x15342a784c10806) (w 0x21c10385230a5a 0x121c1238251049a 0x5ce2b887e1021e 0x30412780a90d89))) (q (q (w 0x1d6c291813d040e 0x15342a8852d0806 0x121c3f085710c2e 0x8ac2608183021e) (w 0x5cc0a3811d0f42 0x9c40f782ad0bc2 0x1de424d8773090e 0x1cb433387750e5a)) (q (w 0x2a624c84790ef2 0x1de209ec42f0dfd 0xad4168894f0c72 0x1dba0b9c7730576) (w 0x1cec062842d01b6 0x1dd20c1c2b9056e 0xadc0c1824d891e 0x2a433f85a50576))))) (q (q (q (q (w 0x117c15c82bb11ea 0x1dbc11c813c8307 0x19fc2d289eb08ea 0x60c0748757090e) (w 0x93412380a902e6 0x29aa054c2bb056e 0xed435f40e9890e 0x3a60748441065a)) (q (w 0xaec15b84411595 0x63448e413d8eea 0x36c06b80370eae 0x10c20c1c775018a) (w 0x60c21d802d0f0e 0x2a43a1813d03de 0x3a607487750e5a 0x93209ec037078d))) (q (q (w 0xadc0748a91090e 0x5cc05487430576 0x5ce235875681d3 0x21c455880302fd) (w 0xadc15a89030cee 0x1dbc05487430572 0x121c3ba418381d2 0x192c31c89230ee6)) (q (w 0x3142168625100e 0xadc15a817f0b32 0x1d0c11182b90576 0x3a43b787790152) (w 0x1bfc13f8170831b 0x1db40c6809f0d8a 0x1de405487430306 0x2a6074876f02e6)))) (q (q (q (w 0x3a62ae85e71065 0xb9421b840d0405 0x2a623c80a882e3 0x5ce2438bcb15cd) (w 0x60e14482c304ed 0x6b20c6c2c30511 0x6341d683ff04b6 0x18641a083f50306)) (q (w 0x5ce0b9811d090e 0x133c0c1c2c10dd1 0x1a3c0bb8173005a 0xeb413b411d823a) (w 0x121c1a081f305c6 0xcac3754173823a 0x5de27d8139099e 0xd0439f8619074e))) (q (q (w 0x63624381730586 0x133c12d80cd0e49 0x5dc09c83fd171e 0xfd439f861909f6) (w 0x5cc35c82c30682 0x1afa066c18d090e 0x1ba20b9c0cd005a 0x3340b984e1058e)) (q (w 0x4ec10f873482ef 0x2dd40d9418d890e 0x63624387a1031a 0x133c115813b0689) (w 0x636243818d05fe 0x15942cc813b16f1 0xfe45e581a7031a 0x474243827705ce)))))) (q (q (q (q (q (w 0x5dc066817309c2 0x5cc2708182823b 0x2b3c0f940cd819a 0x5cc066811d090e) (w 0x4ec2a040cd82ee 0x5ce2788420823b 0x11ea0bbc8df04c5 0xd2c21c418388a6)) (q (w 0xb2c23d418d874a 0x2fa20d9c3a5035b 0x284c0a2420394d2 0x68e0d18a2d032a) (w 0x41a0ccc1390331 0x2d541c2424d90e6 0xb94317800e84a3 0xfd45864289859a))) (q (q (w 0xe9c1fe42b583e6 0x33215ac3f5056a 0x121c15a83410e72 0xade5c88926856b) (w 0xae600780870565 0x25f421386871211 0x2a41cb8407080a 0x4d425687208577)) (q (w 0x8043234135825e 0xb9605489888403 0x16a2173c25907f5 0x15dc15882af02da) (w 0x11f457342ff8bce 0x18241db432b859a 0x2321a0c3750cfe 0x1f4c554434582a2)))) (q (q (q (w 0x18c03643ad93de 0x18e1c3824500de 0x2892037c95d04c1 0x2a448643b58076) (w 0x1086054864e87f3 0x15aa217c0a90ad1 0x2a42f744318152 0x11ae054889a88bf)) (q (w 0x157a23ac0a90be9 0x2a42b144798152 0x12660548628891f 0x27b220ac0a90829) (w 0x2a4301449b8152 0x127e05488fa893b 0x2f620a9c0a902a5 0x2a42ca44a38152))) (q (q (w 0x1076054841c894b 0x1f6a10dc0a90435 0x2a448544ad8152 0x12ee0548a28896f) (w 0x273a270c0a910bd 0x2a402544e78152 0xa0e05482828097 0xa27fc0a90ac1)) (q (w 0x2a410740038152 0xcfe054833e841f 0xc62280c0a90a11 0x2a417943198152) (w 0x526054814885e7 0x1e1a03dc0a900f5 0x5345a140a981aa 0xf406b813c829b))))) (q (q (q (q (w 0x1a6209ec3ab09f2 0x222435145099112 0x1a6a284c5091696 0xf401b85091112) (w 0x142e19482c48a13 0x22ca284c0530a11 0x13c284450d85c2 0x10ec229850b0076)) (q (w 0x14261a8815b0652 0x142401183290f95 0x142409e89ab06da 0x142608d86fc827b) (w 0x143e4fe85731719 0x47c1c3824500d9 0x74287810f0242 0x2c2438642458046))) (q (q (w 0xd402989fc8a1f 0x148606386808a37 0x3182294c3290fad 0x4f4194843f002e) (w 0x91428d82c48a57 0x14c16242458652 0xb1612280d70652 0x106c16082df05cd)) (q (w 0x106e06b852a85cf 0x91406b85290279 0xb9c1e180e08a37 0x106c28d843710f6) (w 0x9161948245058a 0x91409e84230d29 0x9164a4836c827b 0x11a415781fb11a1)))) (q (q (q (w 0x1832173c55d0bce 0x2dba20dc0990b0a 0xf0e1e183c9137e 0x146e3a889ef0f79) (w 0x60c08780850221 0xbac58b82c30602 0x294087804f06d2 0x4840c9850b027a)) (q (w 0x1432088c50b009e 0x10ec0c9c36d05ea 0x44621181110652 0x1bec5e687d50e15) (w 0xc04042865c8587 0x11cc45982c303de 0xf409e80a508da 0x444027803b058a))) (q (q (w 0x113c17a836d08a6 0x216285889d0326 0x21421f80170489 0x236a042c329113a) (w 0x1ddc1b38225027e 0x14745cc848b07c6 0x4f419483cb09d2 0x21406d80230052)) (q (w 0x1acc02e86a28223 0x15d408488c5132e 0x42209fc03d0cfe 0x12bc2ba8099132e) (w 0x4fc11c800f0cfe 0x36c06b80c5027a 0xf40888489010a 0x15cc035413f858a))))))) (q (q (q (q (q (q (w 0xe0406182eb0602 0xca411c87250752 0x122409f801d0046 0x4f404280db0222) (w 0x18042798314803b 0x1d042188b7109ba 0x1c543e8875117e6 0x19dc4a080990122)) (q (w 0x2fcc148874080d7 0x36c2ae8577018a 0xf4088813d010a 0xb6c15340c3858a) (w 0x206c0a88431098a 0x4fe02e87630e2e 0x23c09f83b90ec9 0x424002806b0186))) (q (q (w 0xb443428575129e 0x10641a8801d0cfe 0x444162803d018a 0x7609e808501b6) (w 0x1ae3868aff0df9 0x74061c0d7006d 0x31406d811100d6 0x64e162803d010a)) (q (w 0x94a112cc710109 0x1140a8813f0426 0x8d443187630eca 0xb444a7855d13ea) (w 0x79c26a8148808b 0x231c39187a90eca 0x23c04a80ff027e 0x253c11283d7008a)))) (q (q (q (w 0x157416885b90aee 0x1ac00e805b0326 0xf409e83510222 0x21406d80c5058a) (w 0xfc1c386a2803b 0x36c06288630526 0x264162803d06de 0x744a8800f00b6)) (q (w 0x4f404280230652 0x1160618084807f 0x11401f83b90df9 0x21406d80c500b6) (w 0xe3c2f5403f827a 0xf8c4718519008b 0x1c341e584e908fa 0xb1401e805d0422))) (q (q (w 0x4f437d8029018a 0x36c37e80230652 0x2bfc5eb405d810a 0xb1401e86fd00ba) (w 0x21400e80db018a 0xf45f981dc80bb 0x36c06282c51232 0x2544007805d007e)) (q (w 0x2140118329003a 0x11420d408f827a 0xfc1b982cd018a 0xf8c4a8800f00ba) (w 0xca4047802909d2 0x7600e80850046 0x741c389971349 0x8c1b7803f00ba))))) (q (q (q (q (w 0x4f41628085018a 0xeac21c401d8652 0x1164bf8b82807f 0x9c42a78511049d) (w 0x216087846880bb 0x5b4047c1ab1555 0x30e51b82ac812b 0x20ea088c7f10e05)) (q (w 0x15bc0f0413d88fa 0x4fe0d28bcb08fa 0x2b209ec13d0b31 0x2b63f48a830a5a) (w 0x5262e8824b0d09 0x156a0c9c2b3001d 0x121c39241dd9172 0x84e103835483cf))) (q (q (w 0x302112c4410f5d 0x104c0524245814a 0x29603f8b7b0172 0x2b8205cc2d50549) (w 0x21744f742338466 0x11c001424b927e 0x272001c6550ff6 0x1f64023809d891e)) (q (w 0x1304410424f9082 0xa4e33f80b70c12 0xa963ca844702c9 0xa9e11a8c2110c5) (w 0x10b2159c32306d5 0x293c5ca42c386b6 0x122431d40b7816e 0xe45a88384858b)))) (q (q (q (w 0x7840bc81b085b7 0x2c6c0c0417983be 0x27c5a48999007a 0xc0c29d82a3096a) (w 0xe34079830505f6 0x8401382cb00fe 0xe940f6833d005a 0x104c23d89ab0876)) (q (w 0x43c06b803f091a 0x60600e845314ba 0x3bc5aa83c91355 0x35c0c081230062) (w 0x10d20c0c10f08a6 0x1e5419684410366 0x59408a87110a1e 0x104c0908037021e))) (q (q (w 0x6060c081b1823e 0x1a4036817b0031 0xee408c86fc8033 0xe9c1e480ef018a) (w 0x47c087805b16be 0x2dfc298870c80db 0x6f431084eb0232 0x47c08783a70792)) (q (w 0x2b42015c0290056 0x6ce01e811915d6 0xa401589fb117a 0xa8c29d80328057) (w 0xac07980ef0482 0xae08f8031021e 0x1b4015804d0365 0x47c07184590062)))))) (q (q (q (q (q (w 0xe2412c82cb0716 0xce18587848057 0x21d43ac8c210c0d 0x1c32036c0c515fe) (w 0x22f401e806d0066 0x27c1ff82cd05d2 0x2ec008805e80db 0xa9c37e4011817a)) (q (w 0x17a43ac405f8772 0x1ac0198aff10ea 0x17c1d383fb059a 0x292019c05b018a) (w 0x2e3415180650476 0x116404080f700ae 0xcc01e40578596 0x1b4008808700ae))) (q (q (w 0x6f4011802909d2 0x2040e880dd01ee 0xdd40c0810f08b2 0xe2412c82cb0716) (w 0x44c1dc40118056 0xac23786e08057 0x4401b819d00b6 0x33435940118302)) (q (w 0xb3417483b10bd2 0x104c1ba872f07fa 0x2662015c3031012 0x1a0443b803b030a) (w 0xac04388d110c6 0x1e3408d86a301a6 0x442cb81230302 0x21bc0614033848e)))) (q (q (q (w 0x44019805793a2 0x266c51b4033848e 0x13c44288acd0c0a 0x2f5c08d86b280bf) (w 0x17c28486a280cb 0x33453b826700ca 0xb34174838f0762 0x27c18183ff07fa)) (q (w 0x104c404803300b6 0x44091878d0b2e 0x461ba8181021e 0x1aca019c1d70079) (w 0x1a04348818509d2 0x1ac435b80d30986 0x1e341ba811b0d46 0xdfc0de8413086e))) (q (q (w 0x43c1c183b30286 0x48c09080e10102 0x17e0c08011070e 0x17c51b81f10e15) (w 0x48c209843706ea 0xfea008c011070e 0x17e4a482df002e 0x104c035c47b0766)) (q (w 0x1b608781230242 0x17c07383b30b0d 0x104c008810f08f6 0xbc12c806a814b) (w 0x43c03680a5023e 0x9fc331402f8022 0x11ec2318c1c80d7 0x19b403584030156))))) (q (q (q (q (w 0x1b6087852f04ae 0x8c07782db0105 0x96401cc0390032 0x5423d840d0822) (w 0x38c0c0806d0107 0x48c08f810f0022 0x20a036cb7f005e 0x43c008802f0302)) (q (w 0x276a041c123023e 0x11ec395844109de 0x20c245806b0806 0x43c0718b7f00da) (w 0x9c60a406b8022 0x11ec395867912b6 0x78c463832080db 0x2b1401d803100e2))) (q (q (w 0x1b62ae85b900da 0x1c653a89f106c9 0x1c423b804116d5 0xc3451d803c80e3) (w 0x15c03886791796 0x27c036878d0b2e 0xc0430488970ed6 0x19a433f8677059a)) (q (w 0xef41a582c116b6 0x43c209847b0882 0x1ac01780110302 0x104c23d40578916) (w 0xbc0358057002a 0xbe0088181021e 0xc44205858701cd 0x604087847b002a)))) (q (q (q (w 0xbe01784370022 0xdf401c40578826 0xbc12c840d0822 0x4402b811f0246) (w 0xa7c0764011821e 0xf24165402f80fe 0x53201cc47b01de 0xecc229845900be)) (q (w 0x20416540398072 0x1eea02bc0f708f6 0x17c0348015004a 0x15c23883b30026) (w 0xe411483fd013e 0x4408780d50062 0x1fe41a440138826 0x3bc00f8999043a))) (q (q (w 0x38409180810036 0xecc23d8375070e 0x45457c401b821e 0x47c0908165024e) (w 0x10dc02f801b006e 0x47c12881228037 0x104c206846d04b2 0x48200dc10f0036)) (q (w 0x6c06a8955070e 0x32c01e401b8022 0x274200fc1850342 0xa72012c8d10236) (w 0x19bc2dc8207003e 0x16c012801f8aba 0xc0c52680870073 0x48c209801105f6)))))))) (q (q (q (q (q (q (w 0x7ec01540578036 0x9400f8877010e 0x1e342cb812300b6 0x202402b81f30f22) (w 0x7e00884710036 0x51400f809f1809 0xd1c01780f30542 0x11c4404805703e6)) (q (w 0x4406a801b021e 0xe200fc1230826 0x102c3b58087013e 0x7c0c1847b002a) (w 0x6c08781230826 0xf200dc01101aa 0x46413f81d315a2 0x6c00980e316fe))) (q (q (w 0xa9425c40118022 0x59408a87110362 0x1002008c011006e 0xb72009c3ff0592) (w 0x127a00dc46b0bda 0x65401e401f808e 0xbe55e87a28057 0xf201cc1470461)) (q (w 0xb643c440578346 0x17e3d187bd0e22 0xc3c2188b8705ed 0x185c02e83ec80d3) (w 0x1c1202ec7e10ae2 0x1c0c38587010d26 0x56421785a280d7 0x185c02e802e80db)))) (q (q (q (w 0x1760c38c4c805f 0x1c1438683970369 0x116a038c7031192 0x19dc43882570bba) (w 0x11ea040c3c700ff 0x240c20180f9044a 0x19fc4f5810f1002 0xecc23d4083872e)) (q (w 0x2ae05786de814b 0x90a05dc17915c1 0x108431a40cb8132 0x295c23e8485015a) (w 0x39e1558a0e815b 0x2ee0b182330175 0x1a1408480870076 0x177a076c67f0aea))) (q (q (w 0x3be21886370902 0x2b92079c93f0ea9 0x21c2ed40f78e96 0x178c133831e8227) (w 0x1f642c188711736 0x1d12089c0d30226 0x198a08fc78913de 0xdc20a6c76912da)) (q (w 0x44c01e41798c2a 0xec15c41138fc6 0x15d442087d9156a 0x34c3aa80f30bae) (w 0x404076803c81e7 0x34c1dc875481db 0x1e8c4d087488303 0x145423e805c832b))))) (q (q (q (q (w 0x91c5928003007a 0x2252001c0ed01a2 0xf1c01e805d1492 0x14bc4ca8003010e) (w 0x157433b85e71222 0x44c38b87590ed2 0x3b64b686468007 0x6041dc800d0549)) (q (w 0xe00180ed01a6 0x179c07489ef0e91 0xc089c7a30aba 0x3ce07987688007) (w 0x2641f883530c35 0x5c4166800f072e 0x1a8c1c3805106e2 0x25b4333803d05f2))) (q (q (w 0xc07480f30e82 0xdbc436800e81e7 0x28942d2803b02e2 0xb9c1c380d30cfe) (w 0x3ce074800301e6 0x1440b88a050b79 0x199c01e82f90d56 0x1d743d1874904e2)) (q (w 0xe00180e901e6 0x95c2ef867d12b1 0x21c172890281e7 0x17423e84e5050e) (w 0x20020c0c011001e 0x18d4210842f05ae 0x177c19a85390902 0x27ac2d2852f05b2)))) (q (q (q (w 0x1da42ae867f0b16 0x6763af87170eb2 0xc2c0d1c3750105 0x110c0c082e5007a) (w 0x15742c587890a72 0x319c33f85a513d6 0x3c1cb86771222 0x11f42ef41818022)) (q (w 0x101400d41b180ba 0x191408682f10012 0x15742c589391206 0x19fc2d2842d0666) (w 0x3ba004c7af072e 0x3fc04b8091108e 0x6c401e81ef0012 0x124463383330302))) (q (q (w 0x16e42d28911085a 0x157433f86770f5e 0x3c0ce80d3072e 0x6e25080030022) (w 0x11f4518831f0a29 0x3be0b1805d0f2e 0x210c3b3823701b9 0x124564418184be)) (q (w 0x7bc2e682670302 0x1e5422080ef007a 0x179c2dc89110a5e 0x1e34365855d0cee) (w 0x6c3be87a30972 0xc0088119021e 0x67406983b88037 0x23fa077c011001e)))))) (q (q (q (q (w 0x1d743d1818184e2 0x6c02d809901de 0xc008800f0942 0x24442383168037) (w 0x7bc00480ff012e 0x10b40d88333007a 0x19fc3d785b90b4a 0x3c1cb84a10aba)) (q (w 0x13c03140ef8022 0x6c635186c3033b 0x20a01ac035021e 0x3bc35b83870d16) (w 0x10b42488c67061a 0x19fc33b85a51222 0x44007839706a2 0x46400d803501a6))) (q (q (w 0x240a01ac0030236 0x14429787370656 0x1da435186c300c6 0x2f7447c864c81df) (w 0x844008800f004a 0xb8405241b380b6 0x1440bc83710806 0x8d401e81b3070e)) (q (w 0x2642a180ef01a6 0x43c1cb803500b6 0x46408a811b001e 0x6c1a880030022) (w 0x1e340ce86ca806b 0x46400d80350972 0x16fa001c003021e 0x1d0200dc219085e)))) (q (q (q (w 0x120c293403593de 0xc4c03b84310c6e 0x3b451280470a36 0x25042ae85e70b36) (w 0x179c089811f0cee 0x128406680e90aba 0x121c51580a58006 0x3b2077c9fd0006)) (q (w 0x2640c9411381d2 0x28943fd803b010e 0x24425b41798eaa 0x1d2c38a87510ff6) (w 0x34c138827904fa 0x5c61da81708327 0x5c400781930c8d 0x294077811302f2))) (q (w 0x296074819501d2 0xfa451d82d70935 0x120c5488635007a 0x18244a084d708fa) (w 0x19fc33b831309e2 0x1c5c3ac80cd0eca 0xc008800f0942 0xef814a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,1040451373173202975),(4,20106906165921267037176037952750567446),(6,100066095161398),(7,1753174),(8,1761313),(9,968387732626915470),(10,995415378846400626),(11,14161666199),(12,62871522038249713900306572),(13,34456378341592112562323462),(14,1794255),(15,123615579906890551015989263),(18,100065222271009),(21,842268248410013742),(23,127247485812818199500480534),(25,792727004046802990),(26,11806753976768482721824),(27,10469916705),(28,1058472913676066855),(30,1425454),(31,990912328974418034),(34,517972787999858726),(37,23575750736072334194630662),(43,1058448727105191982),(45,12214255649),(46,8523413677836462317683),(47,8634058124472588591191),(48,5903665252851193618569),(49,7637672708778065272974),(50,8634116637182481219617),(51,121510733488343),(52,267897818497450872452845131512372643123698294908403718),(53,69521278372140892583297054),(54,30829305680793253087166470),(55,6789226075715606405146),(56,70730204191705493173559326),(59,409868250168680467),(61,2312449737668424247267662166745110),(63,34760528474056617219178528),(64,4243228573493239406624),(65,62868385780973069826007071),(66,1318960),(69,117659959230487),(70,11437526309087280939033),(71,2312442300053332911963914759372818),(74,282280554205729115229970063378),(78,25993897523210070901538822),(82,1040451373172523039),(84,842273747042017394),(85,12214255644),(86,4193041049794816045676497870112264395883733071),(87,12215099446),(88,463901001343295505),(89,12214272054),(90,282280554095039643588457988114),(91,13577857607012240982063),(92,463918595677175822),(93,1040432130981806222),(95,534855084556336815274632355976),(97,175931524579358),(101,66195551632414177451302935),(102,129208120197234),(110,66498963705999737239085204),(112,14228791503),(113,14429650968),(114,644071375254192175),(115,93694961001327506592374815),(116,15503646752),(117,48384350765078),(118,102266795671584),(119,571994192207911012803864379423),(121,8670514713977793765463),(122,10551893420373096783894),(123,450642212826580781818788012072),(126,932347938948333688),(128,355810211233259546),(129,66527701631008),(131,1288047087694594070),(132,1288047087694594062),(133,1288047087694561294),(134,1288046537603203086),(136,846820508149572248923583791126),(137,127006075732000),(139,70730646931632084994351118),(142,16443408553),(143,1441265142670671904),(144,10470162465),(145,10201727009),(147,990910679170097297),(150,11806168430195803111446),(154,1612415116274950179),(155,14905419600110310195234),(158,108205613165563493527380038),(159,13208927198905268756550),(160,121510397894859),(161,990903529190432916),(162,12081004712),(164,2176972536115204710426),(165,120960977641586),(166,837769593967280186),(169,31133529438104465258635282),(171,7181451306),(172,10847144907794660253702),(173,102816619053134),(178,1277980),(179,120960775880785),(180,8486344543255389225080),(181,102816082419832),(183,93698613726890970654892070),(185,11476492386),(187,824250001340629024),(190,1058448728514576504),(191,842273745968218226),(192,544998780790300694),(193,986407079609893021),(195,8523413677836462268531),(196,1657384043480326221),(198,8486488680436583743642),(199,30225285546890752019488808),(200,1342130966160048171),(203,202317119479825),(204,8671005642625155195053),(205,12618523262569463603279),(206,932333094333259921),(207,12148154512),(209,34759975013199706411245599),(214,990910679505698961),(216,62568774074514735678816272),(220,15772278959),(221,129208052473971),(223,968388832742522994),(225,777520040665255826518918438959),(227,3288653839),(229,166029410254886),(233,842269347316768798),(237,792729752825872427),(238,14020939676883748233242),(242,14905419600110645796898),(243,8671010161618616500338),(244,113812742193227),(245,986406528108871734),(249,14228750536),(251,55010072661427373574668305),(254,98967926202513),(256,824191169549557786),(257,69520835506110756309753871),(258,1035941726299537583),(261,129206576603281),(263,32342455289248690072731679),(265,15385098018414928486426),(267,100066027372572),(269,4206118886174890352646),(271,100617462112370),(272,102816485367922),(273,102816619585650),(275,100067639189619),(276,120410617634973),(277,127008761127078),(279,127008157278374),(284,8338914727845095194738),(287,8486475169637500330190),(290,65289890294415920855195784),(292,481917599413043247),(293,4464630012234143367194),(294,2176904969476343283734),(295,389298149470488493894053819065873750753298),(298,1058448728581586990),(299,413),(302,828762946816860199),(306,127008761249990),(309,14564294809),(313,1017933926738837618),(315,1058472920253874290),(317,69823841746828046554751146),(320,3948067152569081397327),(321,114852417497919350404227106),(324,8523328116583991533599),(326,6368939089060275454118814315561000),(329,8523143403577723453454),(332,544750443698991235197847158899),(338,85770028081243),(345,986401031759044762),(346,1058472920454709362),(347,927841584031326240),(349,31608697296444705490859237808514012121835503763462),(350,128655343681591),(351,1017933376915914866),(353,104575441073425443669098511),(354,1053968770870689906),(357,14228791441),(360,420),(370,247614305093061503704348508178),(375,202317387866183),(377,940871004106133897855464177692),(380,3758350353),(382,8120623152),(383,1072090532096612891803812970528),(387,1049459124130234482),(388,1540347076876484630),(396,2353021984515705045999965473857554),(397,986407629835854027),(400,9731956782),(402,8523287566047618203704),(407,119311374639219),(408,1630361895557537869),(412,842273747646120104),(415,63145794518835846616060725316647551010),(416,4239271222677328702707396220436494),(417,6899906535768945041562),(418,93696215596118192817561625),(422,12322888959833724805134),(423,175933001678904),(427,66524144861216),(430,986406526230118514),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(438,14832853192),(444,1035907085977788447),(456,481935193746874447),(458,100953423491586954449510414),(461,12618090908207934595091),(462,1612413472376422503),(463,299616854535348407794569404456),(464,12470512451469814947858),(465,4464625533376749035558),(468,120410819158130),(469,120410953375858),(470,4464503909244010225678),(471,117661972979827),(472,119860996235379),(473,14832697501),(475,55497297290311987246705503494408912910),(480,102816149545006),(481,64383085321286005657092240),(482,103916399558813),(483,385056),(486,16443449524),(487,1053928081825964123),(488,85769960300575),(490,73752592536779443454320793),(492,12214075422),(495,12765664862997775097882),(496,129758144364751),(498,12322906976431257542670),(499,1058466322848104590),(500,32342123373969347006685210),(501,1540279456911474758),(502,1540279456911474710),(503,1540279456911376406),(504,1540278906820018198),(505,253969),(506,1058472920589369458),(507,96768433111086),(508,264949393471234821048244518918),(516,12618117929805699014681),(519,968391028141899890),(522,4021768550023289962530),(526,14351832620417824284678),(528,14942407690241203429452),(531,1558296054712647754),(532,56826191963904516446953612),(533,1558296054712582170),(534,1558295504352788506),(535,222653386473478),(536,224852409729030),(537,43432789884945),(542,117279825469388432710320160),(549,14630912090),(552,103366643867762),(558,50583642456090),(559,1787984033285242952),(560,12765628834750780792858),(562,34760565381070958293868591),(563,175929981067312),(564,393248),(570,1837523629186318408),(572,213857293451270),(577,194621209362531),(579,129208120270962),(580,15705358563),(581,15436898419),(582,15705333875),(584,1666451723256750181),(588,30226576990133590396829724),(589,14942272545964605792262),(590,4464639046922329718818),(593,7626485627525405692322357379924002),(594,14942074387581001416719),(596,109416309895140940381380687),(597,481935193209544730),(598,544990536667824162),(600,108203325485547936780312655),(601,14021219025409132101688),(603,17780452830676257114353342652107407378),(604,119857237147681),(605,16616546745664767841152858179516882950),(613,544983388969836577),(614,32040223802814887383883816),(615,15638003880),(617,896331460222980056011221336171),(620,129204428611630),(623,8120623151),(624,30226244908204568443682832),(627,1837523629186359375),(630,1035927976699158551),(636,963884131993116827),(637,15906472108),(639,156546838469044241108743050036489664741382),(640,940945662838754743720752840738),(651,876636),(653,1441280535833690144),(655,124808731189362),(656,32438411845661),(657,134155586650226),(658,134154512908402),(659,1630361895557619791),(664,8121114731),(668,856757880895007686586643243027),(670,16443408499),(671,16443146355),(675,129207784415402),(682,63229100089386),(686,432),(691,14315123789751604543522),(694,245138424829987260424484356114),(696,3449143),(697,1450016),(698,3514655),(699,3547451),(700,113652604392412726218588193),(702,15089918592433411866656),(704,3383583),(707,10469253151),(708,113257550340174),(709,3547423),(712,10662668463157113323554),(713,3350817),(715,113259361976353),(718,113810863341614),(719,3186983),(722,3514715),(723,247723820377620494),(727,4462667441652123926058495919726737),(729,127006882013353),(730,113813010899089),(731,255041945181199821217651351566),(732,3547439),(733,3186995),(734,4243016880121228558358),(736,36272091640008663909163026),(737,3383607),(739,13356496664934795034666),(742,21475295279),(743,55617339620463924637597727),(744,3959832602),(745,7505070978810781986970028349177906),(748,1693419988063158328),(753,1414180314733232159),(754,15791237168294516752410),(755,3547457),(761,108207347195519275251580986),(764,1842027226665984034),(766,103916131229862),(767,3318109),(772,3514703),(774,10551929453568162258970),(775,86441553765684210439553055),(783,100066027577372),(784,129757607059571),(787,986406529451376754),(789,1017933926604423282),(791,396364600662482975),(792,11437373169657520209951),(800,12215058464),(802,517963990832963606),(803,458784),(805,3481963),(806,111833681743350910123655184),(810,17594266599438),(811,9663938590),(815,128649974456375),(816,3449203),(817,66528171720760),(818,10551803340134145040406),(820,8043753311868605218931),(821,101167351095319),(823,30790016974870),(824,544983387359035417),(825,1010262439420710375717817466898),(826,950380),(827,416),(828,129207784677578),(831,428),(832,3959767066),(833,424),(834,17594266632214),(835,1504253408134668358),(836,202317388120111),(839,1058473471284658290),(840,7181500496),(841,4243215057748501389391),(847,103366643802266),(860,124259109585010),(874,886435798775263908915116195919),(877,8117553800061971415155),(883,837770147146154099),(892,1040455773166624883),(909,8633918500793740501106),(919,118210788794518),(921,12215058489),(923,63779392733266),(926,801703412009492506),(931,66528238952536),(937,986407080079573106),(949,8486484176836486152307),(955,990912328974811250),(957,65894353303266140340469810),(963,842273747041992818),(965,83568857112606),(966,119856431841313),(970,8121114716),(976,1058473471284396146),(982,846779546565034098),(983,517964540790104090),(987,856725237389638826925274415130),(989,842273197286178931),(991,8634112118189757710366),(994,58829174079505),(995,196819561537571),(998,7181303856),(999,1504317188130594886),(1002,463901001410535438),(1003,986405979695562867),(1004,10551947470165694996502),(1006,32342566095827116572925966),(1007,1058466873409724530),(1011,1058466323385000050),(1012,1693419988130259032),(1013,8486484160886587252763),(1014,66527366414392),(1015,846820508149126327687409426454),(1019,66527433523256),(1020,66527366348848),(1026,96768432914478),(1027,3481959),(1029,463919145969901590),(1030,96768164479022),(1031,104580127140965141401460814),(1041,129758144512043),(1042,1058448728514674830),(1043,11142297321521979711530),(1044,7748434218219788238904),(1046,127005875372078),(1047,100063678767134),(1048,127005874331694),(1050,10551893411576601034759),(1051,12214206494),(1055,1058442131310518414),(1058,1040440377856114857),(1059,11142315338119512449038),(1060,113812742217870),(1061,282280554095039643588122443794),(1066,10551803340134145040398),(1067,287),(1068,129758144102575),(1073,17044175241230),(1074,12765664862997775466522),(1075,3481935),(1080,3416379),(1082,86322065391674),(1083,458800),(1084,25502244956),(1086,3481903),(1090,824254950418817166),(1091,166029410222094),(1095,3383639),(1098,1040432131183337622),(1099,3416445),(1105,13208904702351903080478),(1106,1062978718233223343),(1108,16617195862012035748447704936427544591),(1109,3416411),(1112,13651572462491592441886),(1113,13960339654),(1114,93469629595694),(1116,1414190210337841178),(1118,1040432130981970062),(1119,8486484121853924925523),(1120,3758489632),(1121,1612355193964904486),(1130,1035930179346415643),(1131,3481969),(1133,15906513068),(1138,113259898847265),(1139,100616656707630),(1143,63777848885280),(1144,8486484158686758821927),(1150,463918595676708878),(1151,517946396499173398),(1153,47834259308566),(1154,311),(1159,7852679198),(1160,3416435),(1161,128656685826126),(1162,3691249689),(1163,1666398390298755122),(1164,391843406298734618),(1167,1053944579064004651),(1168,129207783759947),(1169,199018786078794),(1171,3758481440),(1172,1058448728715903022),(1173,36573806387904480635379734),(1174,15772434587),(1176,63779392602162),(1180,10551893420373029634070),(1182,96218677321870),(1184,3416427),(1187,1035946125889749142),(1190,202317320814640),(1191,3449191),(1193,486447589735653418),(1198,83015275634714),(1199,118211594494102),(1200,100949106358957323512569887),(1203,11409670193),(1205,13872496542212252172313),(1206,102266795671609),(1207,950379),(1208,8486322025807343861928),(1209,1914056233065988110),(1210,102264782405689),(1211,1035928531555958934),(1212,100617193595030),(1216,981897980947316763),(1219,16617195862012337906097615151594356742),(1221,119311374598343),(1225,104576031409769848825667615),(1226,175929981050912),(1230,124807925784691),(1231,247615514129579597174357114886),(1232,8120623136),(1239,8670960626971792859293),(1240,86446239846732505211420686),(1243,100615380738087),(1250,14021182887209833275440),(1256,12214280222),(1257,1693479911513587742),(1258,262161),(1259,1414162721943052317),(1261,66528171884636),(1263,14315123789751940145186),(1264,1950125162796302374),(1267,175925618794525),(1269,3514711),(1271,175929981067296),(1274,3547447),(1275,3221479453),(1281,8486466158589753508040),(1282,8043744286519219970071),(1283,1666398390298886194),(1285,12765628834200219279389),(1287,11437373169657520111647),(1289,102816485294234),(1296,8043618185727237677083),(1297,1441271733566234656),(1303,127000640020519),(1307,9664077854),(1308,1040428282691272873),(1310,1558295504352436253),(1313,11141234737),(1318,972895730301067417),(1321,1378133375638200343),(1323,202317119479885),(1324,120960977551517),(1326,129207382007965),(1327,1630361895557636173),(1329,1657453312712507422),(1330,103367400792108542871592982),(1333,129207784669403),(1335,97318390079534),(1336,16443408573),(1340,129205234262173),(1342,118211594469399),(1343,21475827753),(1347,25503178868),(1351,199025228603490),(1352,127008761110703),(1353,114363101438023),(1356,8486479672687237652682),(1364,10551929453568162258958),(1366,1058472919918108847),(1367,129206576603278),(1373,1540347076943732758),(1384,458799),(1387,103915862720668),(1388,103915862761628),(1395,1040455772025569454),(1397,10201014302),(1398,15906611372),(1400,968374537144442910),(1402,981886983817388059),(1403,8634004010904221769771),(1407,58827831894042),(1413,1058470169796755610),(1415,14832050291),(1418,1040450824827379878),(1419,126458401571015),(1420,79170139185167),(1421,113259361722383),(1423,4464639043075850993704),(1425,981863889644036127),(1426,355810211233259542),(1427,12617969311018801094687),(1428,1058449279075876910),(1430,96768768688283),(1436,1040455773099507878),(1440,101716571013289),(1443,78617229123610),(1446,990905730965176473),(1454,15704367134),(1458,1657391190574424112),(1459,1657391190574424111),(1460,128656685768782),(1467,129208119345182),(1470,1693479911446478878),(1471,10201530401),(1474,96768767614991),(1479,127008760987814),(1480,113261912113209),(1482,128658296356969),(1483,98967590600824),(1484,1058472370632253582),(1485,3357573164581626568726),(1489,968375087236792473),(1496,124806650757288),(1500,1693419988130259000),(1508,968374535332282392),(1509,15772434607),(1524,8486430115490425069607),(1534,1035927977906790439),(1536,21475221536),(1541,1630361895557357615),(1543,126454038577185),(1551,747786513489713412628992614414),(1552,927843781712404495),(1555,981886981401468955),(1557,129207784661167),(1562,1058472371437617359),(1567,119310837670039),(1571,1040455771018895529),(1572,1914121654074990606),(1574,1040455771018879144),(1578,129204428857489),(1586,8671005662968670707854),(1589,91277847339953085911261215),(1590,2312442299146564760276648040136722),(1594,104580717400684026562592794)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef41f484a90079 0x5c6008800f0f12 0x1a040c2804d1179 0x25ba0bcc0d300ca) (w 0x149c53f8681073e 0x15742f380d30b2e 0x10a20c9c6771282 0xa401880a30bfa)) (q (w 0x77c45e80bb03fa 0xc6026802982c6 0x43c25081790326 0x19dc4a081710022) (w 0xdc07780d3019a 0xab205dc0a50006 0x24e40e78087136e 0x2bfc0b8c7850092))) (q (q (w 0x162c05d803d03de 0x3342ae85e70b72 0x2ee00180ef01a6 0xc401e81ef18d5) (w 0x3343cf855d0b72 0x2ec3be875d0f1a 0xc01b8011021e 0xc06640bb814a)) (q (w 0x5e623e8b3881df 0x283c18981471246 0x16c3ac896d0eca 0x25042ae89f5001e) (w 0x2ec07780110cee 0x51c1a74193814a 0x44007865f141e 0x1a040f181da832b)))) (q (q (q (w 0x34c2ae85e7055a 0x7bc12441b38076 0x283c0a381b3007a 0xec0ca82bd04e2) (w 0x2640c980d310c6 0x27d42f3800f00b6 0x2ec07780110aba 0x2c7c0b94193814a)) (q (w 0xf40f181f503b2 0x83c1568a7f12de 0x1e8c1388a0f028e 0x1e7c38e87990eba) (w 0x15742f389f50326 0x128405d805b01de 0x2ee0528011001e 0x13820b9c0510051))) (q (q (w 0x22520c9c407080a 0xf41038525002e 0x25bc57f85d10a5a 0x46c3c686b301a6) (w 0x6560ce86d2802f 0xdbc17080210031 0xec00cc84900c6 0x15742dc8195108e)) (q (w 0x5cc1c3803d03de 0x43c07781b1002e 0x46c00180370022 0x5e05d80a50232) (w 0x18a010c1c10095 0x65635186c300a2 0x94069812d141d 0x3c02d80990f1a))))) (q (q (q (q (w 0x442ae89f50bce 0xe1c0288018825b 0xdc0878195025a 0x2ec00b81190236) (w 0xaf2001c003014a 0xc01e81ef08ce 0x3bc02d855d0bce 0x16aa001c0a5002e)) (q (w 0x1d5200bc191085e 0xf200cc7b10102 0x11c25d40a580ba 0x11a432a81f503f2) (w 0x2ee3d887270eaa 0x25c20e827913bd 0x2c9408084690c8e 0x1e84496830681df))) (q (q (w 0x121c15a827304b6 0x64604c85bc825b 0x257200cc0190ed1 0xb8c0b283ff018e) (w 0xc1b6845300ce 0x7e413c84cc8367 0x11a4059868103ea 0x31c12581010e96)) (q (w 0x134452e80b382ca 0xadc03f41b58006 0x6cc0da877f0e8a 0x134407480190226) (w 0x3404c818080ff 0x2e440c8400d8166 0x3c076800d0e8a 0x1344074801900fe)))) (q (q (q (w 0x19e40a08276801b 0x4b45358487089e 0x6600684870006 0x1a1203fc3a903cd) (w 0x2ec4d086df018e 0x2cc4d080ae8167 0x3c06580ed0176 0x3400c84870472)) (q (w 0xe41f840b38006 0x17742e1888f141e 0x2cc3a28b91023e 0x32c03f8277071e) (w 0x121c00c8239001e 0xc00e8003001a 0xfb420282e4801b 0x33c21c838f1206))) (q (q (w 0x27ac2ba8939018a 0xddc1ca40198cfe 0x15d449c8019018a 0x128a00cc67f0c12) (w 0x114c52e4039841a 0xc006811502ca 0x31c0a489e6801b 0x56203fc2570bba)) (q (w 0x18442cf80010b9a 0x7d40fc85f90ace 0x27ac12b85dd10ee 0x4bc0e540018cfe) (w 0x195400f86848167 0x2ee6108886803f 0x3ec0248af70d01 0x15742dc80bb110e)))))) (q (q (q (q (q (w 0x51c0c38b8e8177 0x123402e803d0176 0x4da02ec0e9001a 0x14dc226818b0bfe) (w 0x145c0ab8a5f077e 0x1ab423e8a7f12de 0x19435b86a30d3a 0x43c20c80311522)) (q (w 0x177401b80df0022 0xc633b894104ae 0x13c40f789c510ed 0x19f432887690eca) (w 0x302c3de406584ae 0x5c407c80188197 0x3c4238c1f0f52 0x15d412b85dd0022))) (q (q (w 0x4bc2ae85b90cfe 0x7bc01b84530176 0x1240e485c68033 0x19dc4a080cb0032) (w 0xc401e80bb00ca 0x3a4001805d0236 0x2ec0a38179001a 0x4408d8031007a)) (q (w 0x3400180e900ba 0x3b400cc003003a 0x8b403a84b68063 0x275c332874b0e2a) (w 0x187c0b680c700fe 0x19fc2ba864708d2 0xaf202ec55d0aee 0xc402e80af1342)))) (q (q (q (w 0x3412b85dd0a36 0x120c54740318032 0x7c06286370876 0xc6c3bb401f8d0a) (w 0x2ee13882bc80cb 0x15c40b781471671 0x2ec246800f05a2 0x49a065c01100b6)) (q (w 0x1a8c361814d0806 0x59422980cb11fe 0x46c08a81190176 0x16c008800f0132) (w 0xc00680310032 0x105c43a82b28197 0x1b0c165818304d6 0x44e08784190d46))) (q (q (w 0x3c2cb86ad0001 0x47426740018022 0xb341c784bd0a4a 0x100c117862f164e) (w 0x82400082cb0306 0x81c50781470226 0x19bc4f585710266 0x12840a5867f05a2)) (q (w 0x46408d80990832 0x32c01b84530176 0x43c008800f00b6 0x3400c80030062) (w 0xf32000c003003a 0xe3c26785250276 0x2c541448b27097a 0x15c41038a0f028e))))) (q (q (q (q (w 0x19fc168866f13d6 0x159a001c4030132 0x66069841d0f32 0x230c0a381c702ed) (w 0xb444a78013059a 0x2e8c00740318076 0x1410a80168197 0x275c09881c50356)) (q (w 0x15d4290866510aa 0x5e2ae85770cfe 0xfcc35b83c709b1 0x129a089c46903c6) (w 0x14cc23a84c505de 0x145c4b7857d14be 0x44c3de84f108fe 0x11a446b88070c96))) (q (q (w 0x1ec439387b90d06 0x230c12e89168227 0x29341fe82cd071e 0x4dc210800f013e) (w 0x25d413e84f509ee 0x19d44ca826712da 0x19b44a786610a9a 0xb4426184030bba)) (q (w 0x1c5c3b1874704ae 0x3a08ec52f0ebe 0x38c3f481370842 0x32a096c6bd0da2) (w 0xa342a582070842 0x1c841e384fd026e 0x32a097c1af092a 0x1f1c1dd82070946)))) (q (q (q (w 0xf1c26187e9051a 0x5c0b280af025e 0x15dc168894f0cda 0x9c4133816d0aba) (w 0xcec24a864704f2 0x95c33e85570f2a 0x13c423481130a5e 0x125419d81af025a)) (q (w 0x5b413c827f0aae 0x191c3ca866d0cfa 0x474297825708d2 0x10e200bc0010226) (w 0x14bc39b838f161e 0x41403d40cb818a 0xd4401041058172 0x4fc1c782c28043))) (q (q (w 0x19fc2d2803b128e 0x1842089c2d1129e 0x133208ec3a10862 0x300411681f503f2) (w 0x21c42ee85e30562 0x1f6412685830b02 0x1792096c0d31736 0x4ac06e412f8aea)) (q (w 0x173c37a823b047a 0x2e5c1c78967147a 0x22144a385a5034a 0xec01e883f0bca) (w 0x21c09781090c1e 0x421986b7025a 0x1e8c06987b109a2 0x5c1a880150ed2))))))) (q (q (q (q (q (q (w 0x1d540a4864681bb 0xac403a80948257 0x17742f18291055e 0x34c2c1858110e2) (w 0xec0df8aae812b 0x4b404380950212 0x5c26880dd0f12 0x34c09582470f62)) (q (w 0x23a04ac7690f46 0x1744323816d0122 0x3c23486850d02 0x34c0958247012a) (w 0x5c3d887690f46 0x1341ce81e0811f 0x65c35181a51796 0x253c1e384c3007a))) (q (q (w 0x1d8c12b82d10ca2 0x11ec165844a809b 0x27c20784130252 0x34c323827f0d96) (w 0x2bd41a88015009a 0xf462a86a2809b 0x230449382f903c6 0x256018809f12ea)) (q (w 0xf1c06ec1b90079 0x422026c04d1302 0x15d4043803d0226 0x1d7433f86850202) (w 0x13410083510ec6 0x44e0008017011e 0x19fc2ba80950211 0x80402687630eb2)))) (q (q (q (w 0x23c000804d0226 0x27bc510404d802e 0xd204ac2570bba 0x3da01ac2570bba) (w 0xabc4f7868104fa 0x1344080803508d2 0x25412b85dd132a 0xdba01ac04d011e)) (q (w 0x103c0f9831d037e 0xb7c3a080890d86 0x272009c0870026 0x174413f871500ea) (w 0x47c00982af13de 0x42401d8005006a 0x17742ba80950d0a 0xf5c02682570cfe))) (q (q (w 0x2b2009c08f002e 0x1d8c16a85f30986 0x95c33686510ebe 0xb444a7867f13d6) (w 0x6c1464035801e 0x1ec13e80ef012e 0x11a4157879d0f32 0x4d401a80d3019e)) (q (w 0x253c007801709a2 0x26542ae857705a2 0x400982570bba 0x2e6200dc247011e) (w 0x7e423440358076 0x42c04b849b026e 0x19fc2ba800f006a 0x1c5c3af85dd132a))))) (q (q (q (q (w 0x7d4234404d84ae 0x112a026c75d009a 0x1b2c044c129033a 0x13406982af04fe) (w 0x23c57a801b1302 0x400982570bba 0xb5409f803c8037 0xec168894f0202)) (q (w 0x13633f85750212 0x1d8c02680350eb1 0x3c33f85750212 0x4009801b0402) (w 0x18c40aa821a8037 0x1d044b6860d141e 0xd600b80010ec6 0x1744340809118d9))) (q (q (w 0x9f4510874b0d0a 0xd423482af13de 0x15d42b889950036 0x95c33f82d10bba) (w 0x5c0478013001e 0x7d40fc818e8027 0xf1c2788b6512a6 0x19443b287630ebe)) (q (w 0x1da412b85dd132a 0x134c351401b8eba 0x78c0fd803d06ea 0x130c5b28b670a06) (w 0x1da400d898109e2 0x95c32887650ec6 0x10b4221811c8037 0x1694189846100ee)))) (q (q (q (w 0x19fc2ba8109000a 0xc43ac40778d0a 0x1a14084808700ee 0x19dc2ba89410036) (w 0x1d8c3ae87650cfe 0x4c00087170ed2 0x112a00dc3d7002e 0x4a405e80c100c2)) (q (w 0x1b2c04f8af50826 0x1e8c323826704fe 0x6e00d820101a6 0x11c018c43109cd) (w 0xa0418983910172 0x18606887170ebe 0x1a8c26d830d0b69 0x7d40fc81fb031e))) (q (q (w 0x13c45b38b65007a 0x1d7c32880611302 0x17743b489950eba 0xe44018406184ae) (w 0xc638b875f0502 0x2d9401e81fb0041 0xc43ac84f116ce 0x1a140848091012e)) (q (w 0x1d8c3ae876500c2 0x194400787170ed2 0x8633f857504ae 0x1ec04b81f50031) (w 0x1c743ce846902da 0x95c2ee82af132a 0x2244c0401981a6 0x1e8c13f86cb0032)))))) (q (q (q (q (q (w 0x17741578af501a6 0x2504010820104ae 0x400d800f0cee 0x3b400cc013002e) (w 0x28840698a228037 0x12c12787488043 0x5240998075000a 0x1a142e8810915fe)) (q (w 0x1ccc053802103ee 0x15d41eb801b055e 0x95c2ee851b0cfe 0xd2002c0190026) (w 0x2ba00dc769132a 0x6c02e80210c1a 0x15c428d8005001e 0x19fc16885dd0aea))) (q (q (w 0x16009801904ae 0xd7404f89750c8d 0x10ec23c843c8027 0x1ec1868073012e) (w 0x19f42ee8419020a 0x1d6200cc0c504ae 0x4c0078019003a 0x1d7c00b8005018a)) (q (w 0x4e00087630e2e 0x257c200801d05d1 0x31943ac40198756 0x3c01d8763009a) (w 0x15d408480870032 0x11a200dc6850cfe 0x17744ca84a503ca 0x134c3ac402184ae)))) (q (q (q (w 0x1641ba84e70d46 0x1a4429a81e30bf2 0x13c4261867516ca 0x6c3b28021007a) (w 0x21c00c800f0122 0x265400986850212 0x177432885751282 0x5c12b867f0cee)) (q (w 0x1da438b875f000a 0xb12009c0010ec6 0x6637a8455065a 0x64071827f0c8d) (w 0xd74313803f013e 0x1e2200cc0c50756 0x10ec1868105003a 0x1c9c3dc86f508a6))) (q (q (w 0x6400780c50832 0x2d4146401b818e 0x5b403d80f50f4a 0x15dc33f85750c8e) (w 0xb444a781350aba 0x125c24a85568043 0x84335828c8063 0x15742bb816d048e)) (q (w 0x7a010c64704ce 0x106403d88d508a6 0x7e168894f026a 0x87c2b381a90289) (w 0x98c130841d02ba 0x8400f8087012e 0x106409a80ef007a 0x253c234816d019e))))) (q (q (q (q (w 0x99c33b894105a2 0x19f4018864704f2 0x16bc135401f84ae 0xfcc35382cb08f6) (w 0x114c09484390752 0x74010c6e50d8e 0x78c00d827f003e 0x6400784690c8e)) (q (w 0x5c00080c5018e 0x1f7a00cc013000a 0x1494244852d150e 0x225c147820704e6) (w 0x251a00dc3ab10e2 0x1943c4401f86a2 0x21c3a98067003e 0xeac00d8583020e))) (q (q (w 0x6ac018884a8037 0x19f413c8075003f 0x1a142e8868102da 0x6c23482570c8e) (w 0x8b400f401b848e 0x1a040b6867d0122 0x95c32386850ba2 0x6400d800f08d2)) (q (w 0x5c00082470026 0x660768013800a 0x1fc24487e70c3d 0x6e32381eb0472) (w 0xec3c483e70175 0x1d5404c8aa900f6 0x15d420c87270f72 0x191c00d800f0cfe)))) (q (q (q (w 0x1400080130032 0x27bc0574005802e 0x3140638217000a 0x4c00c82570bba) (w 0x9e403a8c6c800b 0x5242e886810d0a 0x19f401880050256 0x11a412b864702da)) (q (w 0x1600b80130032 0x14e453280970575 0x18242ba869305aa 0x4e33f85a513d6) (w 0x5e3dc8a650f45 0x10143f58a6505e5 0x26043f78017080e 0x19f408a800f01f2))) (q (q (w 0x124433f89eb04ae 0x6600882d10cc2 0x20c1dd80ff0681 0x1ebc53285390d26) (w 0x1ee43d1878905aa 0x27ac2ba800f0e4e 0x1984248867f0b4a 0x3ca00dc01105a2)) (q (w 0x22fc4c987b50a5e 0x169400787630f3a 0x6400d80110cfe 0xa0a00fc001000a) (w 0xfe2038035880a 0x14bc025c7471772 0x19b40078135003e 0xb444a782570cfa)))))))) (q (q (q (q (q (q (q (w 0x1400c801b0022 0x29fc01c401f8002 0x14bc48b84430cea 0x1df438c83970f5e) (w 0x6400d801f0eb2 0x95c33685dd001e 0x1400882d10cc2 0x13d40c940198002)) (q (w 0x14bc2ab87470af2 0x1fac613801f8986 0x19b4328811b001e 0x198424882570cfa) (w 0x14008800105a2 0x280a01cc01906a2 0xe1c220830d169a 0x1e8c35b87af10ca))) (q (q (w 0x1694007810f16fe 0x20a026c0110cfe 0x1e741c388651526 0x7c008800f06f2) (w 0x641a88039009a 0x19f42d286610922 0x19fc16886510cda 0x4008800f04ae)) (q (w 0x267a00cc0050236 0x3fc023880b080e 0x44007842d0172 0xb5423083130d0e) (w 0x230a00fc011001e 0xf6c086899f000e 0x2d92003c3dd080e 0x1fa43f685530556)))) (q (q (q (w 0x44265800e8073 0x9e429b84b2808f 0xaac2a98504809b 0x101c26387f70a96) (w 0x1114221804d067e 0x15dc2f182070e7a 0x1774328866d0cfa 0x1e743f582570aba)) (q (w 0x1d8c3dc87a50e42 0x640008011001e 0x22a41af4059800a 0x17616a842d0172) (w 0x26427785c10aad 0x107c3de890309d2 0xb5402e830d0626 0x15d412b867d0a72))) (q (q (w 0x19fc2d289eb0c12 0x110c22287270f62 0x9ac18e891e80bb 0x18c09380511532) (w 0x110402e8789070e 0x1a0410381850e7a 0x2dfc35b8c270bc6 0x46c007810f0ed2)) (q (w 0x15dc02c8019006e 0x400280110aba 0x2e421283f080bb 0x9e40a9406185aa) (w 0x2d9c0e7887709ee 0x26040ca803d03de 0x34c068875f00c2 0x3c08780f901f6))))) (q (q (q (q (w 0x6401b81190236 0x27ac12b865100b2 0x442ae85b90cfe 0xd32030c05d000a) (w 0x202c07f809700d2 0x16943048135003e 0xe64168894f0cfe 0x178a00fc011001e)) (q (w 0x1c00f40658426 0x1944008800f14ae 0x130c3e3857504ae 0x10ac22e82d1129e) (w 0x1d62003c67f0b4a 0x15dc33b800700ca 0x16402e80610aba 0x1e00080050032))) (q (q (w 0xe4203804d067d 0x3c00384450886 0x19f433686510bba 0x17426187c704ae) (w 0x44168894f00b2 0x95c33e8031000a 0x101c317884a800f 0x12b40ee804d05a6)) (q (w 0xe640d88a7f0bc6 0x19f433685dd08ba 0x1f1c2ae857704ae 0x7e168894f0986) (w 0x138428185530af1 0x11142218039080e 0x46c007810f003e 0x95c33686510232)))) (q (q (q (w 0xc426183510022 0xdc02e8061000e 0x95c33e80590032 0x101424c4007800a) (w 0x11c52b880b095a 0x95c3288011001e 0x13dc0a9401f8986 0xf40f78b67039e)) (q (w 0x7c4c0806300a2 0x43c07c80fb019e 0x15742dc8651022a 0x1d7402687990e3a) (w 0x95c2ee866d0cfa 0xe200fc1190d96 0x295c25684990776 0x95c3368651008e))) (q (q (w 0x21c4bb40398986 0xec028810d1362 0x81c01c877d00c6 0x1e34365801f0ba2) (w 0x1d743d1871d0f32 0x43c33f8575000e 0x46408a80010022 0x1640028019006e)) (q (w 0x1f42188672800f 0x27ac2ba883507e2 0x3e418484388033 0x7e008800f018a) (w 0x1444273896f0631 0x20d41f884310726 0x19fc4f5839b0aea 0xc3436d818280a3)))))) (q (q (q (q (q (w 0x3fc1a680b906ea 0xb5400f85d100a2 0x1da41e8878908a6 0x43c3d887270f72) (w 0x18240038419001e 0x14008867f13d6 0x13dc2b640518002 0x1342ab801f0196)) (q (w 0x1e0c067845314fe 0x1c007876311aa 0x95c33e866d0bba 0x14008867f13d6) (w 0x166028852f0002 0x21c04c813d00b5 0x7c2e882070032 0x1da43c4805105aa))) (q (q (w 0x106400787270f72 0xb444a7867f13d6 0x59422980010022 0x7e0038005022a) (w 0xd3420183750305 0x44007810f1016 0x101c20282f280a3 0x164028877f0e8e)) (q (w 0x106400780f901f6 0x19fc30482570cfa 0x1408a81650022 0x14600f852f000e) (w 0x1a0427788230f69 0x19f43b185570a62 0x14bc000848b04ae 0x1d1a028c051003e)))) (q (q (q (w 0xc401c4035806a 0x19f420c800f026a 0x44168894f04ae 0x40038005022a) (w 0x1052018c051003e 0x19d413c8407080a 0x1c6453f8bb90e8e 0x3c29780510062)) (q (w 0x4412b866d0bba 0x60a018c01f000a 0xea41f682cb0806 0x31407c8439071e) (w 0x114c008800f021e 0x253445c84cc80a3 0xd644b382ad138a 0x43449c80190076))) (q (q (w 0x15dc33f85750ca2 0x19f40268a7f0aba 0x174412b85dd0cda 0xab200cc681030a) (w 0x984425826703ea 0x21c27680990122 0x1442e882070032 0xde43c18a7f009a)) (q (w 0x3c3b187a50e42 0x19f433685dd0832 0x4433f89eb04ae 0x1408a81650002) (w 0x60038031003e 0xe3c0c187cf0869 0x114c1f783f10806 0x10d4201819a8033))))) (q (q (q (q (w 0x2e41ba830d0306 0xb5400c80ff069a 0x1824008800f021e 0x66229867f13d6) (w 0x1665b28a5d16d1 0x1640f180d70041 0x7c01880010032 0x114c12b86510232)) (q (w 0x1c002811502ca 0xc92000c007003a 0x2e141294005828e 0x1e16885710caa) (w 0xf200cc1a50079 0x58c01e401f8342 0xc60ea803c8043 0xf2029c0530079))) (q (q (w 0x7fc01e405982be 0x18649e803c80bb 0x2b9a032c8a50079 0x28e401e40678382) (w 0x1ce596803c80d3 0xf203acb410079 0x216401e4077904a 0x1f6269803c80f7)) (q (w 0xf203fcc4d0079 0x30ac01e40898d3e 0x2465e5803c811f 0xf204ac9710079) (w 0x74c01e409d89f2 0x2d6556803c815b 0xf205cc2050079 0x9ec01e40bb82fa)))) (q (q (q (w 0x3060b4803c817b 0xf2063c16b0079 0x66401e40cb81fa 0x1e003803c819f) (w 0xf2069c1730079 0x4400740298052 0x161668004807b 0x35e123800107b1)) (q (w 0x13424e8189067d 0x19b40fc84ad13a6 0x101c46b88970bba 0x19dc12b8877080a) (w 0x1bdc26187ed0d06 0x2744076c70b0e0e 0x406b803d048e 0x3ce0a388b481df))) (q (q (w 0x3be07780010e21 0x20207bc00d0df9 0x3426886fd0e0e 0x1b40b7408181de) (w 0x27d404d80930992 0x8442ae866f0fee 0x24441ee891680db 0xf433b866f00da)) (q (w 0x84437b8247105e 0x3425087110dfa 0xab2036c08101de 0x179c4fa85770386) (w 0x24e07b80ee8103 0x91c4e880810ab9 0x24c03680ef001a 0x36077800d16ee))))))) (q (q (q (q (q (q (w 0xd8a036c0f304a5 0x243a040c1cf145e 0x4c405940938002 0x1600284088137) (w 0x108423a84c70fed 0x4dc1df8b1f14be 0x12840fa896f0bf2 0xab453f804d10f2)) (q (w 0x1c3437b870701da 0x91c00089d10e22 0x177433b88971282 0x35c01e82570cda) (w 0x1104256400d801a 0x9d4002808c8167 0x19fc4f5855d13ea 0x2360c282fe800b))) (q (q (w 0x195c0f1837500f9 0x11a45ae86911282 0x1c3438586770986 0x1f606e80010e22) (w 0x35e2618a3714c5 0x2c5c17680b308f5 0xe1c027884905d6 0x1c1c12b865101ae)) (q (w 0x4388870b0dee 0x37403e810f0022 0x3400086fa80fb 0x3be24680a48167) (w 0x78c51b804f1019 0x43888b5d0206 0x37403e80b30042 0x37405a805a81bb)))) (q (q (q (w 0x271205ac07d001a 0x34c0618b5d146e 0xdc2f386510cfa 0x1c44077855d04ae) (w 0x16c008810f0002 0x2d403e800d01ba 0xf8205ac3c700fb 0x2d943fc84ef06ea)) (q (w 0x4388870b03de 0x30e03e82570ca2 0x1c2c0f784c314c5 0x30c12b86510e22) (w 0x128a061c00100fa 0x29fc2ab87950886 0x743828093009a 0x95c2ee866d0cfa))) (q (q (w 0x2d401e86f70e22 0x2d600080c316ee 0x298c156854512dd 0x19442ee871103de) (w 0x1f405a870d04ae 0x122c047407d8002 0x1140a386e6811f 0x1c44261808f0e1a)) (q (w 0x11605980010e16 0xb5415d82151161 0x3c451806b0016 0x114382876b0222) (w 0x244445587070dee 0x1a0c40388670cee 0x1c04388867f13d6 0x403e86fd0e16))))) (q (q (q (q (w 0x2f2413f8b7c8017 0x1c34258800f008b 0x19b43808711011e 0x201c000870b04ae) (w 0x2c03e80b30d06 0x1ac022811080d7 0x19b44f5800b010e 0x1f438882570cfe)) (q (w 0x244a005c0b30002 0x1a0c40384b10b12 0x1ae000870a808b 0x11a40fa808d12cd) (w 0x1c1c37e800d0642 0x1e2c3f6408d8aba 0x1a6a047c71115d6 0x130c46b8197011a))) (q (q (w 0x438887010d06 0xf1c035800b00fa 0x3407486fa8017 0x242005c00b0002) (w 0x110c280406b8916 0x225c2ee82ab011b 0x11c07684ad11ae 0xe4341867704ae)) (q (w 0x1c4401e803701be 0x1f438087070dee 0x1ac059c0010e16 0x12c405940b58016) (w 0x2d43868683100e 0x1c040058711007a 0x2ce000870b00fa 0x19f4049803516f9)))) (q (q (q (w 0xf412b80470cda 0x1c0437b800b0e22 0xd6000870b00fa 0x235c44b85dd0119) (w 0x95c0238039095a 0xdc06f86830cee 0x1bdc0058711006a 0x1c2c03e87010e0e)) (q (w 0xd600080b303de 0x16a014c3210051 0x140201cc00d1062 0xe404985130726) (w 0x1bdc01e80a508fa 0x1c44023800d00b6 0x19f432885dd0e02 0x2ddc168866104ae))) (q (q (w 0x2c000807d006a 0x49427b85908073 0x140413f89c50892 0xab42568a7f009a) (w 0x19b433e803903de 0x95c02385dd0ca2 0x1c1c37b800b0e22 0x15403e80010e02)) (q (w 0x3bc0148036809b 0x44006805b021e 0x2d744e2400b8016 0x177400581ef055a) (w 0x19dc12b88d7112e 0x4388804d0d06 0x3124149400b806a 0xd401c8b1b0d06)))))) (q (q (q (q (q (w 0x2c34d837b146e 0x3603e80010e02 0x1a6c00687c50e19 0x1f4380800b146e) (w 0x2e14580018002 0x1ee2006c57300e5 0x197c2ec40298aaa 0x19b43a887bd172a)) (q (w 0x1eec000403584ae 0x7e00f80008073 0x2026c2210001 0x69c0004055853e) (w 0x23606d800080fb 0x2049c0d90001 0x35400040a5852a 0x2d614b80008167))) (q (q (w 0x2061c29b0001 0x88c00040d3853a 0x366150800081ab 0x206dc00b10e9) (w 0x2c2c000406580ca 0x2e0058a5281bb 0x203bc0770001 0xce4000402b8056)) (q (w 0x3b61a1800081d3 0x2077c71b0001 0x22400040f38782 0x3de22880008113) (w 0x207ec7870001 0xf1400041039252 0x41e5948000820b 0x2085c7ad0001)))) (q (q (q (w 0x954000410d82b6 0x44e0bf80008223 0x2056c0ad0001 0x2ec00040b98172) (w 0x2f605e80008177 0x2060c0c10001 0x31c000411b9426 0x32e0658000818f)) (q (w 0x208ec2990001 0x26bc000411f8452 0x2a60548000824f 0x202bc0570001) (w 0x1840a2400194f2 0x4ae4ea86a080c3 0xae08d802b00c1 0x1df2030c2710cdd))) (q (q (w 0xe5c496812d8daa 0x20bc5be412f8916 0x113c1d484388263 0x2b6409c80948267) (w 0x9c21d84530552 0x224069811b0056 0x29c42914089803e 0xd42988028812b)) (q (w 0xd2014c06b030a 0x1ac01480c10a62 0x1c145ae89528053 0x2aa08dc70d0e02) (w 0x4245548a050192 0x19fc2ba800f0caa 0xf640038a7d0157 0x1ec27d82c105d2))))) (q (q (q (q (w 0x33c56b80af0172 0x15c01d80c3040e 0x34c04480910a3e 0x11ea003c029003e) (w 0x2842098129047e 0xf6200ac015128e 0x2bc00a800f075a 0x1c0188ad90b3a)) (q (w 0x15c01d80910a3e 0x30c06980c10112 0x1d12003c029003e 0x2bc3a886df1416) (w 0x177405c89ef0e92 0xf6433f85a504ae 0x7c0608089000e 0x560988710800f))) (q (q (w 0xc60bd817507ed 0x1ee2b9801900e5 0x1e003801f0019 0x16a006c0950169) (w 0x1a6a030c20700c2 0x13b438080ad11fa 0x2e401d80610132 0xf405d80570206)) (q (w 0xda030c00700b6 0x1ac00380918166 0x454056406180c2 0x1ae04981650242) (w 0x1143e683590f05 0x283c0a380351486 0x240c43182710076 0x1edc09780990036)))) (q (q (q (w 0x201c01480c500d6 0x157434185a513ea 0x16c01e80110cfe 0xa603080b9000e) (w 0x1c2c38880ad01ad 0x7c13880c0812b 0x25415f82070c62 0x157412b89f50ca2)) (q (w 0x16c01e80110112 0xa40308489000e 0x81c052806c8113 0x264431803b057e) (w 0x95c4fa8651012a 0x31401b80930aba 0x18424480290112 0x1c008803d00b6))) (q (q (w 0x1c2c0388700800f 0x219418983ce8053 0x6ec07e40618f5e 0x15e00c800700ae) (w 0x122c059803700f5 0x34a02bc057125a 0x14c015406d803e 0x41405f4053803e)) (q (w 0x98c17488e70602 0x38c04f84130e5e 0x30c323826704fe 0x440c6801f0182) (w 0x9c0154071800e 0x1c400f80fd0fae 0x1aa2038c00700a6 0xdec08b407b8c9a))))))))) (q (q (q (q (q (q (q (w 0x27c3b540418082 0x44323827f01c6 0xa92044c0fd0182 0x27e07e88e701da) (w 0x29602e8a6f01d1 0x29404f83210065 0x81c2e9804100f6 0x224014812d01a6)) (q (w 0x1a0c16888070cc2 0x1c400f80fd0182 0xce003805700a6 0x42432b4041811a) (w 0x78c402803b009e 0x31433f857508d2 0x272027c01f0066 0x1c019804f0022))) (q (q (w 0x1bc5788028809f 0x15742f382af04ce 0x1040278033018a 0xca014c00700ae) (w 0x25408a81650166 0x15c12b86510052 0x10648787be8053 0x203c03084ab0f25)) (q (w 0x2cc0b2876b025a 0x3143428087011a 0x1a0c403867f0b4a 0x81c020804f0066) (w 0x6a029c0570052 0xf4035812f122e 0x13c02080530022 0x201c3308029040e)))) (q (q (q (w 0xcc062868305a2 0x1ae4006402980ae 0x1224003802901aa 0x21da003c01f00ae) (w 0x111c477400d804a 0xce00f80388053 0x81c2ae89e10255 0x3cc0a380c700da)) (q (w 0x30c0db83f70056 0xd5c0574041803e 0x51403481e315ae 0x30c036804d0082) (w 0x7c019802b018e 0x262c122402b800e 0x167402e85b30246 0x16403480750062))) (q (q (w 0x4401b80d9028a 0x134061802b021e 0x1c036801f0066 0x243c01486d88057) (w 0x1eba014c9d10e0a 0xaa018c705088e 0x2d1c45a4033811a 0x100420980a08083)) (q (w 0x13ec16383b10cd2 0x267403981b70c42 0x24b401480c50082 0xcc015801f0166) (w 0x13601d80aa8083 0x10402685730221 0xac05980330052 0xa42b981068053))))) (q (q (q (q (w 0x13c422389da8053 0xc448c87510e92 0x1be400780b302ca 0xac06280070196) (w 0xcc014848d003e 0x2cc4fb8164801f 0x42401d880503c6 0x15d400f802b018a)) (q (w 0x2cc36c40318cfe 0x1c3438287010956 0xa4019800f0062 0x12e2007c02b018a) (w 0x2cc0b283df011a 0x19fc2d2803d018a 0xaa007c00f0056 0x2442b9801f00e6))) (q (q (w 0x20b2007c00f0056 0x11ea014c07f188e 0x19446d8aed010a 0x25e42d98c3f004e) (w 0x78c06181b71762 0x16741fb80a5033e 0x123403b8019017a 0x1c00780210052)) (q (w 0x8424680770046 0x66003800f0052 0x6406a801f0179 0x1e003800f0052) (w 0x1c1436c844718e9 0x1ee405886b6801f 0xf1c00340198e22 0x7344138202803f)))) (q (q (q (w 0x21f402d81ef0396 0x1c00e8683003e 0x13b407d80088043 0x209c5fe88f10e16) (w 0x21f40f781cb039a 0x124402d803d0d06 0x1c33b89110022 0x6140038021078e)) (q (w 0x8e24580dc8043 0xec5bf80630031 0x43c00387d516ca 0x9e17e87b88033) (w 0x1c27881ef0032 0x1e2200cc2570ca2 0x640138465008a 0x4540118165006a))) (q (q (w 0xf402d81ef002a 0x8412b866d003e 0x6140694015800e 0x25cc3414019840e) (w 0x8e2b880e68043 0x1a22013cb25000d 0x1e22014c493092a 0x19a004c77d0012)) (q (w 0xb3411380d309c6 0x296408e890300aa 0x24c08f8453071e 0x16c04c810f02ca) (w 0x7c08a8007007a 0x1c26f87a28057 0xd8422081668063 0xbc416b84ff084e)))))) (q (q (q (q (q (w 0xc41cb85391206 0x18242ba810f0092 0x26c33f85a513d6 0x1944014855d0b72) (w 0xbc201800704ae 0xbe01e809905a2 0xbc019cb9115a1 0x128400f805b0056)) (q (w 0xb401c402b800e 0x594049845314b2 0x17a016c01f022a 0x1c015802d09be) (w 0xae00f803d00b6 0x261c1db8337084d 0x592016c2d705ca 0x2e44507402f8126))) (q (q (w 0x218c4fa804917d2 0xf402d80990aba 0x540628007003e 0x11f413240158056) (w 0x165c2c4838b0a26 0xac02483608057 0xb34201818306ea 0xe3c087890307da)) (q (w 0x114c52c830d023e 0x198433f89eb0c12 0x11ea015c03d05a2 0x43c1b08375065e) (w 0x24c201ac30d0022 0x7bc2c480210032 0x182401580ff006a 0x114c1c78a590cfe)))) (q (q (q (w 0x4540178165023e 0x7a00cc007003e 0x11f4503402b8b0e 0x4406982071672) (w 0x73c0c2814701b6 0x16e43d181ef0042 0xd616886610aba 0xb427f83bb084d)) (q (w 0x191448182f105ae 0xe5c33f85a50c12 0xb3c0d183b6805b 0x10b422e84ff0886) (w 0x14e401680f9012e 0x15d42508035072e 0x19fc2d289eb0c12 0x12442ae85b90136))) (q (q (w 0x4401e82d10cc2 0x7c00380190056 0x11f4115825e806b 0x1dec2898147040e) (w 0x1df42c481cf072e 0x16e4008803503de 0xf416886610aba 0x7c00a80070032)) (q (w 0x3fc07d8008802b 0x198424880150092 0x44003801905a2 0x26250801f007a) (w 0x1f5c1d783c90285 0xac049811f08a6 0x5600f8011021e 0x1e8c4b0892116cd))))) (q (q (q (q (w 0xf4008879d0daa 0x3e400d40198916 0xf433f89eb002e 0x25c27f842c802f) (w 0x4c016804701f2 0x641cb8539002e 0x27ac30485750092 0x95c328867f0b4a)) (q (w 0xb443308491129e 0x15742dc809b0022 0x7c0048015007a 0x12c3c44013800e) (w 0x26c00987830b12 0x95c2dc866d0cfa 0x2400f803d0aba 0xec0f44009800e))) (q (q (w 0x19fc2d28863085a 0x5e0f780208027 0x146410380d3030a 0x19c168866108fa) (w 0xb3400980c501f6 0x1c01883971206 0x5401e805b0132 0x82a009c01f0012)) (q (w 0xf5200ccb23070e 0xe1c07081230786 0x20c1d980870806 0xb34170890307d6) (w 0x19fc4f58009021e 0x6e00f803d072e 0x2ec428c82071089 0x5840a2402188fa)))) (q (q (q (w 0x14fc00d8021097e 0x198400080d900aa 0x4c00c839705a2 0xf400480150056) (w 0x14c43cf4001803e 0x15407840138f46 0xecc29e853f07a6 0x2408782e10036)) (q (w 0xe0c459401b803e 0x2cc00d402184ca 0x424680130042 0x6004802b002a) (w 0x4a00dc03f0e8d 0x122c61a40138032 0xb3445940198022 0x7bc05b83750106))) (q (q (w 0x194400480130032 0xf4003800104ae 0x1402000c015003e 0x1b6448785590892) (w 0x15742f381ef0dee 0x1c12b867d0ca2 0x25aa004c0010e22 0x4e38886bb15d6)) (q (w 0x117c27384f50a0d 0xfb200ac5930b1e 0xe4c33189310016 0x16342dd8015080a) (w 0x95c328867f13d6 0xdec04081968017 0x29c00581250086 0x2406f890f0026))))))) (q (q (q (q (q (q (w 0x1c1c3808711008e 0x16e433f860903de 0x95c33686510aba 0x7c01e80070002) (w 0x110c00e87048013 0x9f44e287950946 0x243c38885cd04f2 0x179c0f786f70012)) (q (w 0x19f433686510aba 0xf4003800104ae 0x6c3884009803e 0x24385890f16fa) (w 0xf412b866d0cfa 0x600086f7003e 0x44a004c0a10569 0x3d40848087018a))) (q (q (w 0x124000810d000e 0x215c000810d000e 0x1c01382b68017 0x6b2009c00116ee) (w 0x114c093862b07ea 0x43c01b81230126 0x4c00080cd090e 0x2600080090116)) (q (w 0x2dfc60782d51255 0x16c472808b0e66 0x243208011007a 0x1f42a34009800e) (w 0x4e000848701ee 0x240058aeb0c8d 0x4340248016802b 0x40548185000e)))) (q (q (q (w 0xf401b8c0f011e 0x40048013002a 0xb9424183308013 0x126c1f283650c6a) (w 0x1b2c0a783910626 0x250403c8051141e 0x19bc30489eb13ea 0x157433b87dd10c6)) (q (w 0x46436686d30cfe 0x22c02487330b4e 0xdc02d812311ca 0x43208011007a) (w 0x1aea009c0070012 0x20a200ac6fb122a 0x19fc10389eb1576 0x22c5bf878b0ce2))) (q (q (w 0x9bc00a8011007a 0x400986bb0df6 0x2c57889268027 0x406a80070022) (w 0x28c08940118026 0x40400340158002 0x1b2a00cc001021a 0x45401786d307d2)) (q (w 0x1c00c803d0232 0x540628001021a 0x6600480130022 0x1694059808d001d) (w 0x5406280190cfe 0x2600480130022 0x11ec45982e10765 0xdc01e810f0006))))) (q (q (q (q (w 0x1ccc091838700b6 0x40048351021a 0x24145074003803e 0x1c0018c0f02a2) (w 0x7c399805b007a 0x40048351021a 0x303c48283448007 0xc35d878b000a)) (q (w 0x7c01e805b16fe 0x241a8810d000e 0x115c09340038002 0x403e80a8800b) (w 0x7bc2db83788013 0xb2c34785971632 0x60c18282fb06ea 0x4cc135832703e6))) (q (q (w 0x114c049800514b2 0x16c01e810f000e 0x7c01b80030012 0x137c3dc40058002) (w 0x140668007001f 0x401b800900b6 0x8c3ea4011803e 0x54401e804905a2)) (q (w 0x5626183a28027 0x440a880130f12 0xdc004805b000e 0x16a008c01f0002) (w 0x40668009001e 0x394031400f800e 0x15c450780250556 0x44007815105a2)))) (q (q (q (w 0xf402d8007000a 0x7c01b810f0012 0x52002c0030002 0x2ddc385871102a2) (w 0xdc004805b000a 0x160008007003e 0xc000828501dd 0x2c6c1b085968013)) (q (w 0x60c1ba80e10596 0x1a0c07588670806 0x29641c783a9061a 0x43c01e8453023e) (w 0x1c000801f006e 0x9a40a783f8801f 0x7340e7865f04da 0x177406881ef0b9a))) (q (q (w 0x1944014868310fa 0x14003886304ae 0x7c01e805b0132 0x1e8c13885cc8023) (w 0x3c12b85dd0022 0x7c02d803d0132 0x124019400f800e 0xdc0ce8007001e)) (q (w 0x4001801f021e 0xc0f7800c8007 0x20da001c01f000e 0xe003800303de) (w 0x414085400b8016 0x5c003400d8126 0x2c01b80a9030a 0x408680070092)))))) (q (w 0x3408d40078006 0xdc0548009030a 0x40868351003e 0x380050006) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h30 h31 h32 h55 h56 h59 h61 h62 h67 h69 h73 h79 h95 h96 h97 h112 h123 h125 h126 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563694 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1230 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3670⟩,⟨Z498,Z1414,Z2511,Z3875⟩,⟨Z731,(R u98 Z1829 98),(R u56 Z2878 56),(R Z3969 u79 79)⟩,⟨(R u82 Z1011 82),Z2041,Z3460,Z4107⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1268,Z2283,Z3733⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1534,Z2594,Z3901⟩,⟨(R u32 Z791 32),Z1886,(R (R Z2959 u123 123) u125 125),Z4005⟩,⟨(R u69 Z1063 69),Z2088,Z3500,Z4130⟩⟩,⟨⟨Z309,(R u82 Z1331 82),Z2329,Z3791⟩,⟨Z616,(R u98 Z1735 98),Z2647,Z3923⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),(R (R Z3017 u124 124) u126 126),Z4034⟩,⟨Z1129,(R u34 Z2137 34),Z3561,Z1129⟩⟩,⟨⟨Z386,(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3837⟩,⟨Z675,Z1778,Z2736,Z3945⟩,⟨Z952,(R Z1982 u55 55),Z3318,Z4058⟩,⟨(R (R Z1181 u95 95) u119 119),Z2177,Z3616,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,Z2233,Z3686⟩,⟨Z518,(R (R Z1446 u96 96) u124 124),(R (R Z2537 u81 81) u97 97),Z3880⟩,⟨(R Z748 u31 31),(R u98 Z1839 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R Z3974 u79 79)⟩,⟨Z1027,(R u112 Z2052 112),Z3465,(R Z4112 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1286 u73 73) u81 81),(R Z2299 u61 61),Z3745⟩,⟨Z572,(R (R Z1552 u96 96) u126 126),(R (R Z2616 u55 55) u59 59),Z3907⟩,⟨(R u112 Z816 112),(R u69 Z1893 69),(R Z2963 u125 125),Z4017⟩,⟨Z1076,Z2096,Z3521,Z4143⟩⟩,⟨⟨Z320,Z1343,(R u62 Z2348 62),Z3803⟩,⟨Z622,(R u98 Z1742 98),(R u56 Z2665 56),Z3929⟩,⟨Z922,(R u98 Z1948 98),Z3091,Z4040⟩,⟨Z1141,(R u98 Z2152 98),Z3577,Z1141⟩⟩,⟨⟨Z401,(R u32 Z1395 32),(R u63 Z2402 63),Z3849⟩,⟨Z715,(R (R Z1795 u67 67) u97 97),(R (R Z2750 u119 119) u125 125),Z3951⟩,⟨(R (R Z967 u67 67) u81 81),Z1991,Z3325,(R Z4063 u124 124)⟩,⟨(R u32 Z1187 32),Z2185,Z3620,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z184,Z1248,(R u112 Z2254 112),Z3706⟩,⟨Z525,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨Z778,Z1860,Z2922,(R (R Z3979 u79 79) u124 124)⟩,⟨(R Z1046 u5 5),Z2065,Z3473,Z4118⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1303 18),Z2311,Z3763⟩,⟨Z600,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z2630,Z3912⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1906 34),Z2969,Z4023⟩,⟨(R u82 Z1103 82),(R (R Z2115 u73 73) u97 97),Z3538,(R Z4149 u124 124)⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),(R u112 Z2357 112),Z3826⟩,⟨Z631,Z1752,Z2700,Z3934⟩,⟨Z935,Z1958,(R (R Z3096 u59 59) u64 64),Z4045⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3591,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z405,(R u32 Z1401 32),(R u128 (R u112 Z2475 112) 128),Z3860⟩,⟨Z720,(R u34 Z1801 34),(R u62 (R u56 Z2755 56) 62),Z3956⟩,⟨(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3333,Z4088⟩,⟨(R u56 Z1192 56),(R Z2196 u59 59),Z3637,(R u56 Z1192 56)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1259,Z2276,Z3722⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u32 Z783 32),(R Z1877 u5 5),(R (R Z2938 u59 59) u61 61),Z3993⟩,⟨Z1053,Z2077,Z3491,Z4125⟩⟩,⟨⟨Z288,(R u82 Z1323 82),(R (R Z2325 u111 111) u125 125),Z3784⟩,⟨Z612,(R u34 (R u1 Z1668 1) 34),(R Z2643 u119 119),Z3918⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z2989,Z4028⟩,⟨(R u82 Z1115 82),(R u34 Z2122 34),Z3543,(R Z4156 u124 124)⟩⟩,⟨⟨Z363,Z1375,(R u112 Z2368 112),Z3830⟩,⟨Z654,Z1765,(R (R Z2722 u55 55) u61 61),(R Z3940 u79 79)⟩,⟨Z940,Z1965,(R (R u62 (R (R Z3200 u30 30) u61 61) 62) u64 64),Z4053⟩,⟨(R (R Z1177 u95 95) u119 119),Z2171,Z3596,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1407 32),(R u128 (R u112 Z2481 112) 128),Z3866⟩,⟨Z725,(R u34 Z1813 34),(R (R Z2801 u120 120) u126 126),(R Z3963 u79 79)⟩,⟨(R u82 Z1007 82),(R u56 Z2017 56),Z3341,(R Z4099 u124 124)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2211,Z3644,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1233 u96 96) u120 120),Z2223,Z3680⟩,⟨(R (R Z509 u66 66) u73 73),Z1423,Z2512,Z3876⟩,⟨Z733,(R u98 Z1836 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3970 u79 79)⟩,⟨(R u82 Z1012 82),(R u112 Z2042 112),Z3462,Z4108⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1274,Z2287,Z3735⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R (R Z1548 u96 96) u126 126),Z2597,Z3902⟩,⟨(R u32 Z794 32),(R u69 Z1887 69),(R (R Z2960 u123 123) u125 125),Z4007⟩,⟨Z1064,Z2089,Z3505,(R Z4131 u124 124)⟩⟩,⟨⟨Z310,(R u82 Z1332 82),(R u62 Z2335 62),Z3792⟩,⟨Z617,(R u98 Z1736 98),(R u56 Z2652 56),Z3924⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),Z3085,Z4036⟩,⟨Z1130,(R u98 Z2145 98),Z3572,Z1130⟩⟩,⟨⟨Z392,(R (R Z1392 u95 95) u123 123),(R u63 Z2398 63),Z3839⟩,⟨(R Z694 u30 30),Z1780,Z2745,Z3947⟩,⟨Z961,(R Z1983 u55 55),Z3319,Z4059⟩,⟨Z1182,Z2179,Z3617,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,(R Z2245 u48 48),Z3691⟩,⟨Z519,Z1447,(R (R Z2538 u81 81) u97 97),Z3881⟩,⟨(R Z749 u31 31),(R u98 Z1841 98),Z2912,(R Z3975 u79 79)⟩,⟨Z1032,(R u112 Z2055 112),Z3467,Z4114⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1288,(R Z2300 u61 61),Z3747⟩,⟨Z584,(R u32 Z1623 32),(R (R Z2619 u55 55) u59 59),Z3908⟩,⟨(R u112 Z818 112),(R u69 Z1894 69),(R (R Z2964 u123 123) u125 125),Z4018⟩,⟨(R u18 Z1077 18),Z2102,Z3524,Z4144⟩⟩,⟨⟨(R Z323 u5 5),Z1344,(R u62 Z2349 62),Z3806⟩,⟨Z625,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2671,Z3930⟩,⟨Z924,(R u98 Z1949 98),(R (R Z3092 u59 59) u64 64),Z4042⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3578,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z402,Z1398,(R u112 Z2472 112),Z3854⟩,⟨Z716,(R (R Z1796 u67 67) u97 97),(R Z2751 u125 125),Z3953⟩,⟨Z970,(R (R Z2005 u111 111) u119 119),Z3327,Z4079⟩,⟨(R u56 Z1189 56),(R Z2191 u59 59),Z3632,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨Z185,Z1251,(R u112 Z2256 112),Z3716⟩,⟨Z528,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨Z779,Z1866,(R (R Z2933 u59 59) u61 61),Z3981⟩,⟨(R Z1048 u5 5),Z2067,Z3475,Z4119⟩⟩,⟨⟨(R u69 Z276 69),(R u82 Z1316 82),Z2320,Z3765⟩,⟨Z606,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2636,Z3913⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1910 34),(R u62 Z2971 62),Z4024⟩,⟨(R u82 Z1107 82),(R (R Z2116 u73 73) u97 97),Z3539,(R Z4150 u124 124)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1367 u31 31) u59 59),(R u112 Z2359 112),Z3827⟩,⟨Z634,Z1754,Z2706,Z3935⟩,⟨Z936,Z1959,(R u62 Z3194 62),Z4047⟩,⟨Z1156,(R u98 Z2163 98),Z3593,Z1156⟩⟩,⟨⟨(R u1 Z417 1),Z1403,(R u128 (R u112 Z2477 112) 128),Z3861⟩,⟨Z721,(R u34 Z1802 34),(R u56 Z2756 56),Z3958⟩,⟨(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3335,Z4091⟩,⟨(R u32 Z1196 32),Z2198,Z3639,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1260,Z2277,Z3724⟩,⟨Z532,(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),(R Z3897 u79 79)⟩,⟨(R u32 Z785 32),Z1880,Z2947,Z3995⟩,⟨(R u69 Z1057 69),Z2080,Z3495,Z4126⟩⟩,⟨⟨Z300,(R u82 Z1325 82),(R (R Z2326 u111 111) u125 125),Z3786⟩,⟨Z613,(R u34 (R u1 Z1669 1) 34),(R Z2644 u123 123),(R Z3919 u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z1922 34),Z3001,Z4029⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),Z3553,Z4159⟩⟩,⟨⟨Z380,Z1381,(R u112 Z2370 112),Z3832⟩,⟨(R u69 Z664 69),Z1768,(R (R Z2724 u55 55) u61 61),Z3941⟩,⟨Z941,Z1971,(R (R u62 (R (R Z3201 u30 30) u61 61) 62) u64 64),Z4054⟩,⟨(R Z1178 u119 119),Z2172,Z3613,(R Z1178 u119 119)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1411 32),(R u112 (R Z2483 u111 111) 112),Z3868⟩,⟨Z726,(R u98 Z1826 98),(R (R Z2805 u120 120) u126 126),(R Z3964 u79 79)⟩,⟨(R u82 Z1008 82),(R u56 Z2021 56),Z3385,Z4103⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2217 u111 111) u123 123),Z3651,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1234 u96 96) u120 120),Z2226,Z3682⟩,⟨(R (R Z510 u66 66) u73 73),Z1428,Z2513,Z3877⟩,⟨Z735,(R u98 Z1837 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3971 u79 79)⟩,⟨Z1023,Z2044,Z3463,Z4109⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1282 u73 73) u81 81),Z2294,Z3738⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1549 u96 96) u126 126),Z2604,Z3904⟩,⟨(R Z799 u48 48),(R u69 Z1888 69),(R (R Z2961 u123 123) u125 125),Z4011⟩,⟨(R u69 Z1065 69),Z2091,Z3506,Z4141⟩⟩,⟨⟨Z317,Z1337,(R u62 Z2337 62),Z3800⟩,⟨Z618,(R u98 Z1737 98),(R u56 Z2653 56),Z3926⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1943 98),Z3086,Z4038⟩,⟨Z1132,(R u98 Z2148 98),Z3574,Z1132⟩⟩,⟨⟨Z398,(R (R Z1393 u95 95) u123 123),(R u63 Z2399 63),Z3841⟩,⟨Z703,Z1789,(R (R Z2747 u119 119) u125 125),Z3949⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1984 u55 55),Z3321,Z4060⟩,⟨(R u32 Z1184 32),Z2181,Z3618,(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1242,(R u112 Z2250 112),Z3694⟩,⟨Z522,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3882⟩,⟨(R Z750 u31 31),Z1852,Z2920,(R Z3976 u79 79)⟩,⟨Z1038,(R Z2060 u120 120),Z3469,Z4116⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1290 18),(R Z2302 u61 61),Z3749⟩,⟨Z594,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3910⟩,⟨(R u112 Z821 112),(R u69 Z1898 69),Z2965,Z4020⟩,⟨(R u18 Z1083 18),(R (R Z2112 u73 73) u97 97),Z3525,Z4147⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1363 u31 31) u59 59),(R Z2351 u48 48),Z3809⟩,⟨Z628,Z1746,(R Z2696 u120 120),Z3932⟩,⟨Z926,(R u98 Z1950 98),(R (R Z3093 u59 59) u64 64),Z4043⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3579,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z403,(R u32 Z1399 32),(R u128 (R u112 Z2473 112) 128),Z3858⟩,⟨Z718,Z1799,(R (R Z2752 u119 119) u125 125),Z3954⟩,⟨(R u18 Z981 18),(R Z2006 u111 111),Z3328,Z4081⟩,⟨(R u32 Z1190 32),(R Z2193 u59 59),Z3633,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨Z187,Z1254,(R u112 Z2262 112),Z3718⟩,⟨Z529,Z1490,(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u32 Z780 32),(R Z1874 u5 5),(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨Z1051,Z2070,Z3488,Z4121⟩⟩,⟨⟨(R u69 Z277 69),(R u82 Z1319 82),(R (R Z2323 u111 111) u125 125),Z3773⟩,⟨Z607,(R u34 (R u1 Z1663 1) 34),(R (R Z2641 u119 119) u123 123),Z3915⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1911 34),(R u62 Z2977 62),Z4026⟩,⟨(R u82 Z1109 82),Z2117,Z3540,Z4153⟩⟩,⟨⟨Z353,Z1369,Z2362,Z3828⟩,⟨(R u69 Z652 69),Z1763,Z2719,Z3937⟩,⟨Z937,Z1960,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4048 u124 124)⟩,⟨Z1161,Z2166,Z3594,Z1161⟩⟩,⟨⟨(R u1 Z420 1),Z1404,(R u128 (R u112 Z2478 112) 128),Z3862⟩,⟨Z722,(R u34 Z1810 34),(R u62 (R u56 Z2767 56) 62),(R Z3959 u124 124)⟩,⟨(R u82 Z999 82),Z2011,Z3337,Z4093⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2200,Z3641,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1262,Z2278,Z3725⟩,⟨Z536,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3898⟩,⟨Z788,Z1881,Z2948,Z3997⟩,⟨Z1058,Z2083,Z3496,Z4127⟩⟩,⟨⟨Z307,(R u82 Z1328 82),(R Z2327 u125 125),Z3787⟩,⟨Z614,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3920⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R (R Z3012 u124 124) u126 126),Z4031⟩,⟨(R u82 Z1121 82),(R u34 Z2131 34),Z3559,(R Z4160 u124 124)⟩⟩,⟨⟨Z383,(R Z1388 u95 95),(R Z2380 u126 126),Z3833⟩,⟨(R (R Z667 u73 73) u79 79),Z1769,(R (R Z2726 u55 55) u61 61),Z3943⟩,⟨Z948,Z1973,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4055⟩,⟨(R (R Z1179 u95 95) u119 119),Z2174,Z3614,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1412 32),Z2488,Z3873⟩,⟨Z728,(R u98 Z1827 98),(R u56 Z2872 56),(R Z3965 u79 79)⟩,⟨(R u82 Z1009 82),(R Z2033 u48 48),Z3424,Z4104⟩,⟨Z1211,(R (R Z2219 u111 111) u123 123),Z3661,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1235,Z2231,Z3684⟩,⟨Z512,(R (R Z1442 u96 96) u124 124),Z2525,Z3879⟩,⟨(R Z747 u31 31),(R u98 Z1838 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3973 u79 79)⟩,⟨Z1025,(R u112 Z2046 112),Z3464,Z4111⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R (R Z1285 u73 73) u81 81),(R Z2297 u61 61),Z3739⟩,⟨Z565,(R (R Z1550 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3906⟩,⟨Z814,Z1892,(R Z2962 u123 123),(R Z4013 u124 124)⟩,⟨(R u69 Z1069 69),Z2093,Z3517,Z4142⟩⟩,⟨⟨Z318,Z1341,(R u62 Z2339 62),Z3801⟩,⟨Z621,(R u98 Z1739 98),(R u56 Z2664 56),Z3928⟩,⟨Z917,(R u98 Z1944 98),Z3087,Z4039⟩,⟨Z1135,(R u98 Z2151 98),Z3575,Z1135⟩⟩,⟨⟨Z400,Z1394,(R u63 Z2401 63),Z3848⟩,⟨Z707,(R (R Z1794 u67 67) u97 97),(R (R Z2748 u119 119) u125 125),Z3950⟩,⟨(R (R Z966 u67 67) u81 81),Z1985,Z3323,Z4062⟩,⟨(R u56 Z1186 56),Z2183,Z3619,(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1247,Z2253,Z3703⟩,⟨Z524,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2541,Z3883⟩,⟨Z777,Z1854,Z2921,(R Z3978 u79 79)⟩,⟨(R Z1044 u5 5),Z2064,Z3471,Z4117⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1297 18),Z2307,Z3756⟩,⟨Z595,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z2623,Z3911⟩,⟨(R u18 (R u1 Z833 1) 18),Z1905,(R u62 Z2966 62),Z4022⟩,⟨(R u18 Z1089 18),(R (R Z2114 u73 73) u97 97),Z3536,Z4148⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1364 u31 31) u59 59),(R u112 Z2356 112),Z3823⟩,⟨Z630,Z1751,(R (R Z2699 u120 120) u124 124),Z3933⟩,⟨Z934,Z1955,(R (R Z3094 u59 59) u64 64),Z4044⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3589,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z404,(R u32 Z1400 32),(R u112 Z2474 112),Z3859⟩,⟨Z719,(R u34 Z1800 34),Z2753,Z3955⟩,⟨(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z3331,Z4083⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2195 u59 59),Z3635,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1256,(R u112 Z2267 112),Z3719⟩,⟨Z530,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨Z782,(R Z1875 u5 5),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨(R u69 Z1052 69),Z2076,Z3489,(R Z4122 u124 124)⟩⟩,⟨⟨Z287,(R u82 Z1322 82),(R Z2324 u111 111),Z3774⟩,⟨Z611,(R u34 (R u1 Z1666 1) 34),(R (R Z2642 u119 119) u123 123),(R Z3916 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R u62 Z2978 62),Z4027⟩,⟨(R u82 Z1113 82),(R u34 Z2119 34),Z3542,Z4155⟩⟩,⟨⟨Z362,Z1370,Z2364,Z3829⟩,⟨(R u69 Z653 69),Z1764,(R (R Z2721 u55 55) u61 61),(R Z3938 u124 124)⟩,⟨Z938,Z1963,(R (R u62 (R (R Z3199 u30 30) u61 61) 62) u64 64),Z4051⟩,⟨(R Z1176 u95 95),Z2170,Z3595,(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1406 32),(R u128 (R u112 Z2480 112) 128),Z3864⟩,⟨Z723,(R u34 Z1811 34),(R u62 (R u56 Z2768 56) 62),(R Z3961 u79 79)⟩,⟨(R u82 Z1000 82),(R u56 Z2014 56),Z3339,Z4097⟩,⟨(R u32 Z1199 32),Z2205,Z3642,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1265,Z2281,Z3732⟩,⟨Z548,Z1532,(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨(R u32 Z789 32),(R u69 Z1882 69),Z2958,Z4002⟩,⟨(R u69 Z1059 69),Z2086,Z3498,Z4128⟩⟩,⟨⟨Z308,(R u82 Z1329 82),(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z615,(R u34 (R Z1729 u2 2) 34),(R (R Z2646 u119 119) u123 123),Z3922⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z3013 u124 124) u126 126),(R Z4032 u124 124)⟩,⟨Z1126,(R u34 Z2134 34),Z3560,(R Z4165 u124 124)⟩⟩,⟨⟨Z385,(R (R Z1389 u95 95) u123 123),(R u63 Z2394 63),Z3835⟩,⟨Z671,Z1777,Z2732,Z3944⟩,⟨Z950,(R Z1979 u55 55),Z3317,Z4057⟩,⟨(R (R Z1180 u95 95) u119 119),Z2175,Z3615,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z497,(R u32 Z1413 32),Z2499,Z3874⟩,⟨Z729,(R u98 Z1828 98),(R u56 Z2875 56),(R Z3967 u79 79)⟩,⟨(R u82 Z1010 82),(R u112 Z2039 112),Z3451,Z4106⟩,⟨Z1214,(R (R Z2221 u111 111) u123 123),Z3668,Z1214⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
