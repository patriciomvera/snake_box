import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2084367 : Store4 := (node (node (node (node (node (lf 141841429446666) (lf 133603213631667) (lf 53332555702301) (lf 3277139)) (node (lf 114908697059465) (lf 105565197271196) (lf 108807456308923179341512744) (lf 3441023)) (node (lf 106113677861009) (lf 99740291233316286277107722) (lf 134706483716307) (lf 12885426211)) (node (lf 7315234859) (lf 1089990970752647314) (lf 3482023) (lf 12885729344))) (node (node (lf 13356032135) (lf 16443187381) (lf 1585337444088873040) (lf 3440993)) (node (lf 151738242203669) (lf 811075) (lf 1630362445917470762) (lf 9664503824)) (node (lf 1417379) (lf 14027432139) (lf 136905641320661) (lf 16107462768)) (node (lf 1360113478899417126) (lf 16443416725) (lf 3178789) (lf 15704342595))) (node (node (lf 13624254603) (lf 101717107974297) (lf 8929278099347788546210) (lf 3342697)) (node (lf 7969822190145161560200) (lf 1026937276964864194) (lf 7584194605) (lf 14630977626)) (node (lf 1035927981061849222) (lf 183623408467982) (lf 136905641238713) (lf 131953073193006)) (node (lf 62126769446959) (lf 136903762026649) (lf 3162419) (lf 15369764960))) (node (node (lf 3154255887) (lf 1414162721943142426) (lf 1612345298024710182) (lf 3424627)) (node (lf 120409073868939) (lf 14564270279) (lf 132507057856721) (lf 13087506460)) (node (lf 102816082665643) (lf 123709085524113) (lf 1056833) (lf 105565599039546)) (node (lf 132504104607889) (lf 14698569931) (lf 3547567) (lf 128658296356966)))) (node (node (node (lf 1597575) (lf 8929061901273753084066) (lf 121510733455517) (lf 3473751)) (node (lf 114910844559497) (lf 175930450911288) (lf 132506789404873) (lf 10201726992)) (node (lf 1008911880453062808) (lf 981896882577490058) (lf 134156727894226) (lf 1597603)) (node (lf 11879686315) (lf 6241853525) (lf 3326217) (lf 131954281152576))) (node (node (lf 110511187435657) (lf 101717107957927) (lf 15101206689) (lf 3162467)) (node (lf 117108525703317) (lf 1859779) (lf 130307900137643) (lf 131951059927056)) (node (lf 1876149) (lf 15906513101) (lf 1103514964915290292) (lf 16644333688)) (node (lf 97318524510375) (lf 729159) (lf 3162407) (lf 16241279043))) (node (node (lf 11476885643) (lf 136901614297241) (lf 893029) (lf 3506539)) (node (lf 6107144219) (lf 843847) (lf 130307900154029) (lf 15436284006)) (node (lf 3825606697) (lf 6510223433) (lf 136905573990584) (lf 12886392896)) (node (lf 35737416572945) (lf 136903761928345) (lf 3211577) (lf 133055940280416))) (node (node (lf 385039) (lf 102816283967642) (lf 127558852821190) (lf 3424633)) (node (lf 1279072873654468628) (lf 15638077641) (lf 132506990739664) (lf 15369207836)) (node (lf 129205167038635) (lf 1008921229187940496) (lf 8657969249) (lf 123157785346106)) (node (lf 1080969475564880016) (lf 1810525) (lf 3293509) (lf 131957099724906)))) (node (node (node (lf 1335443) (lf 3825639475) (lf 995415378645057692) (lf 3391835)) (node (lf 7674638256168252850316) (lf 12953526433) (lf 1080992019110461640) (lf 95667175669776)) (node (lf 352291) (lf 6241755211) (lf 2007157) (lf 15033720928)) (node (lf 11879686285) (lf 7852433429) (lf 3244315) (lf 14631329882))) (node (node (lf 1138699) (lf 12349530278) (lf 1859683) (lf 3359079)) (node (lf 101715094446217) (lf 1679555) (lf 129758144315562) (lf 1245219)) (node (lf 1324114368224616482) (lf 8707854109071898132620) (lf 66528306077753) (lf 11677491246)) (node (lf 96768768688270) (lf 6510288981) (lf 3326247) (lf 14630559834))) (node (node (lf 9887797121270329483274) (lf 136902151184537) (lf 1941733) (lf 3375473)) (node (lf 6107389979) (lf 5436416071) (lf 1080994217999302828) (lf 16644243576)) (node (lf 58827026571307) (lf 7583965201) (lf 1711438234930479196) (lf 15033876576)) (node (lf 97318524526737) (lf 1117015867454455960) (lf 3506491) (lf 15704342629))) (node (node (lf 95667176464522) (lf 12550840477) (lf 1908841) (lf 3187075)) (node (lf 8117288054694580748428) (lf 15638012041) (lf 1085497268139327664) (lf 133051376877596)) (node (lf 129204361715851) (lf 7718215763) (lf 3187075) (lf 128655343566906)) (node (lf 1378133375302656034) (lf 53332555816989) (lf 3244363) (lf 136355548954736)))) (node (node (node (lf 11208302727) (lf 1482931) (lf 53332555800657) (lf 3539291)) (node (lf 12013756563) (lf 1597507) (lf 59930565173323) (lf 9664225296)) (node (lf 1400995) (lf 7315529805) (lf 7852679221) (lf 15436374118)) (node (lf 15906218125) (lf 14832836821) (lf 3408159) (lf 1597541))) (node (node (lf 5033287691) (lf 66524816023593) (lf 106994141370980030466244642) (lf 3178857)) (node (lf 972865490711117960) (lf 1876169) (lf 7584194667) (lf 12483493946)) (node (lf 127005875298439) (lf 5033746447) (lf 13872528070710125199416) (lf 11677769774)) (node (lf 35737416622125) (lf 8120901705) (lf 3408175) (lf 131956025983066))) (node (node (lf 95118293082253) (lf 1531963) (lf 57731273252903) (lf 3506545)) (node (lf 102814874558603) (lf 7047159881) (lf 13577380161132188991568) (lf 12215091228)) (node (lf 58827831861259) (lf 132506252353741) (lf 3129472) (lf 15704965226)) (node (lf 132503030849681) (lf 1558296054712647706) (lf 3440961) (lf 16241279077))) (node (node (lf 26939175854093) (lf 105565599989932) (lf 66527500755017) (lf 3416479)) (node (lf 106113677893785) (lf 7181393995) (lf 1666395641519816786) (lf 1490979)) (node (lf 8633913990596238000266) (lf 133605361361107) (lf 3293443) (lf 12885450816)) (node (lf 133602945179827) (lf 6241869853) (lf 3440975) (lf 133602945179827))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 6510321693) (lf 3342675)) (node (lf 114909770817679) (lf 1581121) (lf 108807751456828358694338600) (lf 3473791)) (node (lf 123705863905425) (lf 129207314784459) (lf 134706483716275) (lf 12886237248)) (node (lf 3288702989) (lf 1744981) (lf 3514795) (lf 15369502784))) (node (node (lf 891803995215036551) (lf 1482901) (lf 15101305049) (lf 3490145)) (node (lf 86321931657363) (lf 1630403) (lf 1630362445917274154) (lf 15369109520)) (node (lf 1482915) (lf 14832738507) (lf 136905641320629) (lf 16241279011)) (node (lf 1360113478899417102) (lf 9003002018649834406036) (lf 3195173) (lf 15705071722))) (node (node (lf 10403045515) (lf 136901614297269) (lf 1876069) (lf 3359083)) (node (lf 1269787) (lf 1630279) (lf 110016382146554406048989228) (lf 15033630816)) (node (lf 3288670247) (lf 1712209) (lf 136904835801273) (lf 133052584837166)) (node (lf 62125695688721) (lf 136904298930377) (lf 3277107) (lf 126458870415456))) (node (node (lf 139279) (lf 12550824107) (lf 128108608643239) (lf 3342709)) (node (lf 981870491076804746) (lf 15638012103) (lf 132507057856689) (lf 119857237147676)) (node (lf 96218878664843) (lf 132505178546321) (lf 8658034801) (lf 12482797626)) (node (lf 864788446912544912) (lf 14698569883) (lf 3178821) (lf 131956831289446)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 121510733389981) (lf 3490135)) (node (lf 6493974569610265067656) (lf 175930450911280) (lf 136904835915977) (lf 85771570872336)) (node (lf 1008911880453062800) (lf 1053954476615417994) (lf 134156727894194) (lf 14630469667)) (node (lf 1417387) (lf 7852466261) (lf 3244301) (lf 133053792796736))) (node (node (lf 109960827576454) (lf 101167352135846) (lf 123709890961617) (lf 3260771)) (node (lf 810733705035423890) (lf 696397) (lf 129207851638955) (lf 133050571571216)) (node (lf 125356406571170) (lf 14027432077) (lf 1117027413064843444) (lf 12215238702)) (node (lf 97318524477583) (lf 680007) (lf 3211559) (lf 16241942642))) (node (node (lf 13624369291) (lf 106115288703129) (lf 958565) (lf 3539307)) (node (lf 50031738724379) (lf 126457260597442) (lf 132507057627309) (lf 15704719466)) (node (lf 7046832169) (lf 7583965257) (lf 136904768684216) (lf 1491011)) (node (lf 62126769446953) (lf 1117015867454554312) (lf 3359035) (lf 136354475212896))) (node (node (lf 96216999387275) (lf 12953542837) (lf 127558852821158) (lf 3449251)) (node (lf 1279072873654468620) (lf 14027399305) (lf 132506990739632) (lf 126454307012636)) (node (lf 129204227498123) (lf 1080978823225868432) (lf 8657969217) (lf 12483076154)) (node (lf 1080969475564863632) (lf 53332555817045) (lf 3342661) (lf 133056611369066)))) (node (node (node (lf 1597587) (lf 3825639445) (lf 1843419) (lf 3440987)) (node (lf 7674638256168252850312) (lf 12953460897) (lf 1117020816129425608) (lf 12214992912)) (node (lf 417827) (lf 7315497035) (lf 8121131123) (lf 1876003)) (node (lf 15906250925) (lf 14564368595) (lf 3375389) (lf 15033172035))) (node (node (lf 1006739467) (lf 12282380454) (lf 63229100089443) (lf 3424615)) (node (lf 119307280490633) (lf 1745091) (lf 1062978719843958954) (lf 1335448)) (node (lf 100617059360903) (lf 5436432455) (lf 66528305946681) (lf 13087653934)) (node (lf 96768768655502) (lf 8120901717) (lf 3309867) (lf 15369715802))) (node (node (lf 86321394720907) (lf 864792845495992472) (lf 2007269) (lf 3408241)) (node (lf 10404369013426366930954) (lf 7047028807) (lf 1974385) (lf 10469269532)) (node (lf 58827831877675) (lf 62128917192781) (lf 208915800162412) (lf 1491045)) (node (lf 132503030849709) (lf 9150593986187708924056) (lf 3522875) (lf 15705350250))) (node (node (lf 95667176464518) (lf 12550774941) (lf 66528037642343) (lf 3219847)) (node (lf 221199) (lf 1663051) (lf 1990771) (lf 136349911810076)) (node (lf 129205167022219) (lf 63228026200147) (lf 3195139) (lf 131953878499386)) (node (lf 1378164161628233762) (lf 6241869909) (lf 3342667) (lf 136355683172466)))) (node (node (node (lf 13355786375) (lf 12148170901) (lf 12987084341976316444752) (lf 3318163)) (node (lf 14161240211) (lf 581699) (lf 59930565173291) (lf 13087408144)) (node (lf 1466531) (lf 5436448781) (lf 8121131093) (lf 15704342563)) (node (lf 1433647) (lf 16443449557) (lf 3473695) (lf 1876163))) (node (node (lf 2885902347) (lf 1405158271937314856) (lf 133606435250403) (lf 3211625)) (node (lf 972878685320454292) (lf 1745101) (lf 7315742797) (lf 12886147136)) (node (lf 819750800901554310) (lf 183623811153990) (lf 13872528070710125068344) (lf 15369355310)) (node (lf 35737416622121) (lf 66526963769417) (lf 3457327) (lf 133055537627226))) (node (node (lf 112710479126669) (lf 172627285393450) (lf 1612345848116297798) (lf 3539313)) (node (lf 120407060603019) (lf 5973286921) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 90067113590792198824411146) (lf 123709085556881) (lf 1056889) (lf 16107618416)) (node (lf 106114751766673) (lf 1558296054712582170) (lf 3473729) (lf 16242221170))) (node (node (lf 10035389090457605750792) (lf 105565599989916) (lf 66527500754985) (lf 3359103)) (node (lf 123705863938201) (lf 6107521035) (lf 1666395641519816754) (lf 1491107)) (node (lf 8633913991695749628042) (lf 133604958691475) (lf 3326211) (lf 13087801408)) (node (lf 133603213615283) (lf 6510321749) (lf 3457359) (lf 133603213615283))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 6241820701) (lf 3359063)) (node (lf 114910844559503) (lf 175926222979120) (lf 108807751488355205353373736) (lf 3506559)) (node (lf 123708011454617) (lf 129206375243915) (lf 134706483585203) (lf 1597475)) (node (lf 7315267629) (lf 6241820755) (lf 3547567) (lf 126456722931776))) (node (node (lf 145140367032329) (lf 2007221) (lf 15101305041) (lf 3514795)) (node (lf 117108257235091) (lf 1663171) (lf 1630361895557480490) (lf 126453501706256)) (node (lf 1482925) (lf 15906480331) (lf 134706483601589) (lf 16241680498)) (node (lf 1360113478899384334) (lf 5973368903) (lf 3309861) (lf 16107044931))) (node (node (lf 11476787339) (lf 106115288719513) (lf 827491) (lf 3391851)) (node (lf 1946378251) (lf 598087) (lf 132507057873101) (lf 1245285)) (node (lf 2751782921) (lf 6510223437) (lf 136905574121688) (lf 136351119769646)) (node (lf 35737416605713) (lf 123709622395033) (lf 3309875) (lf 128657893703776))) (node (node (lf 3154255887) (lf 12550824091) (lf 128108608413863) (lf 3252619)) (node (lf 981886983751221386) (lf 13490512009) (lf 132507057660081) (lf 123155772080156)) (node (lf 129204361732267) (lf 132506252353681) (lf 8658034785) (lf 13087752250)) (node (lf 1080969475564880044) (lf 14698504347) (lf 3195205) (lf 133056342933606)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 123709890928797) (lf 3539287)) (node (lf 7674566190327676371080) (lf 1441222253865271344) (lf 136905372803273) (lf 9663963152)) (node (lf 1335331) (lf 1679437) (lf 134156727763122) (lf 14631067738)) (node (lf 15906218155) (lf 5973385237) (lf 3375377) (lf 136352327729216))) (node (node (lf 109961364447366) (lf 101167352135846) (lf 123709622460577) (lf 3309923)) (node (lf 954862087250813074) (lf 11953940565911115726914) (lf 129758144512202) (lf 136349106503696)) (node (lf 1368103) (lf 15906611405) (lf 2039929) (lf 102266258800686)) (node (lf 96218744414351) (lf 188022394601542) (lf 3260711) (lf 16643981379))) (node (node (lf 13624500363) (lf 136902151184565) (lf 1876195) (lf 3178861)) (node (lf 3959644171) (lf 109964519030918) (lf 1080994218402152620) (lf 16107372656)) (node (lf 7046897705) (lf 7584096337) (lf 1121530463204868280) (lf 1597622)) (node (lf 62126769446929) (lf 1008925627771322520) (lf 3391803) (lf 15435874405))) (node (node (lf 96216999387271) (lf 12953542829) (lf 127558852591782) (lf 3506553)) (node (lf 10537361557) (lf 15638143177) (lf 132506990543024) (lf 128653330300956)) (node (lf 102816082649227) (lf 1728595) (lf 8657838145) (lf 15369453626)) (node (lf 1466419) (lf 53332555817037) (lf 3424585) (lf 136355146301546)))) (node (node (node (lf 873787397950750854) (lf 7852204085) (lf 1835226) (lf 3473755)) (node (lf 7674638256168252833928) (lf 106115288670369) (lf 1117024664621449416) (lf 102264245534736)) (node (lf 811043) (lf 5167996941) (lf 66528306159669) (lf 1335397)) (node (lf 1417357) (lf 14832804051) (lf 3490077) (lf 15033983072))) (node (node (lf 1812062219) (lf 1515577) (lf 106993846205060452603936802) (lf 3457383)) (node (lf 119309428007049) (lf 1679561) (lf 129207784521898) (lf 11678187566)) (node (lf 127005875364007) (lf 5436432399) (lf 66527500640313) (lf 119858445107246)) (node (lf 96218677297294) (lf 6510288969) (lf 3326251) (lf 126458467762266))) (node (node (lf 95117487743115) (lf 1116998273120780468) (lf 1892455) (lf 3457393)) (node (lf 102814874558611) (lf 5973352521) (lf 62129722695761) (lf 10940022812)) (node (lf 58827831894059) (lf 62128917192777) (lf 208915800162396) (lf 1876150)) (node (lf 106114751783057) (lf 1794139) (lf 3350935) (lf 16107044965))) (node (node (lf 95667109314694) (lf 12953493661) (lf 62129454243913) (lf 3375485)) (node (lf 19193348110) (lf 6107537483) (lf 64329148555347) (lf 11677319203)) (node (lf 6862972516324592599178) (lf 7718264915) (lf 3227907) (lf 133053390143546)) (node (lf 102816619602099) (lf 51133398294557) (lf 3359055) (lf 102816619602099)))) (node (node (node (lf 11208351879) (lf 16443154611) (lf 1585337444088905816) (lf 3375457)) (node (lf 14161436819) (lf 614467) (lf 59930564976683) (lf 119856431841296)) (node (lf 1859747) (lf 7315628109) (lf 8121131061) (lf 15704809578)) (node (lf 26941189349391) (lf 14564368533) (lf 3490079) (lf 15435874371))) (node (node (lf 5033385995) (lf 1405189058262892584) (lf 8634112179769926238370) (lf 3260777)) (node (lf 972878684850651272) (lf 1876173) (lf 7315742765) (lf 1245251)) (node (lf 1035927981531652258) (lf 183623811153934) (lf 13872528070709319761976) (lf 126455514972206)) (node (lf 62125695688745) (lf 136904298930389) (lf 3506479) (lf 136354072559706))) (node (node (lf 112711552966797) (lf 172627285393434) (lf 1612345848116297766) (lf 3359091)) (node (lf 120409073885339) (lf 99135754527527676485877768) (lf 13577380161132188794928) (lf 105563585773596)) (node (lf 90068884478223274941366282) (lf 132505178579089) (lf 1056881) (lf 16241836146)) (node (lf 132504104607917) (lf 1558295504352788506) (lf 3506497) (lf 16643981413))) (node (node (lf 79724190736521) (lf 105565599924380) (lf 66528037642313) (lf 3383707)) (node (lf 123705863938193) (lf 7181262859) (lf 1666395641519685682) (lf 12482723875)) (node (lf 1417261) (lf 133605361344659) (lf 3350935) (lf 119859653066816)) (node (lf 133602810945683) (lf 53332555767837) (lf 3490127) (lf 133602810945683))))) (node (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 123709890978005) (lf 3424599)) (node (lf 97316510998665) (lf 1441222253865271344) (lf 136905372803303) (lf 3539327)) (node (lf 123708011454609) (lf 129207314768011) (lf 133605898215603) (lf 1335363)) (node (lf 7315234829) (lf 7852433491) (lf 3383707) (lf 128655746220096))) (node (node (lf 84122371432583) (lf 16443154581) (lf 15101272273) (lf 3539297)) (node (lf 99516339658901) (lf 1728707) (lf 130307900334283) (lf 128652524994576)) (node (lf 1876141) (lf 14832771277) (lf 136905641074869) (lf 16643981347)) (node (lf 1360112928808026126) (lf 729171) (lf 3326245) (lf 16107724912))) (node (node (lf 13624270987) (lf 136902151184567) (lf 860261) (lf 3457387)) (node (lf 3959660571) (lf 6912811079) (lf 132507057873069) (lf 1876120)) (node (lf 7046766631) (lf 7583965261) (lf 136905574121656) (lf 12483739706)) (node (lf 62126769446957) (lf 136904298930329) (lf 3178809) (lf 131956428636256))) (node (node (lf 122891) (lf 102816351084699) (lf 127008828350631) (lf 3375481)) (node (lf 1286173) (lf 14564335817) (lf 132506789224625) (lf 10469810204)) (node (lf 102815948431499) (lf 1080987069898653896) (lf 8658034753) (lf 119859250413626)) (node (lf 1080961229026328720) (lf 990912328639266970) (lf 3260741) (lf 136354877866086)))) (node (node (node (lf 1597579) (lf 1482805) (lf 123709890863261) (lf 3359067)) (node (lf 7674638247921714299016) (lf 12953526449) (lf 9150666052579048063176) (lf 10939924496)) (node (lf 319523) (lf 5436448843) (lf 133605831098546) (lf 15033172003)) (node (lf 1450157) (lf 7852499029) (lf 3227925) (lf 14630469699))) (node (node (lf 109961364504713) (lf 12349530290) (lf 1013430876934635680) (lf 3342691)) (node (lf 954862087519248530) (lf 1646787) (lf 129758144512170) (lf 10470227996)) (node (lf 1324083581899038754) (lf 15906480269) (lf 66528306077785) (lf 105564793733166)) (node (lf 96768768688294) (lf 1777753) (lf 3309863) (lf 16644595832))) (node (node (lf 7453250302387237781643) (lf 136901614280857) (lf 1908965) (lf 3285391)) (node (lf 6107127819) (lf 1646665) (lf 1067481769849749676) (lf 16241590386)) (node (lf 1400875) (lf 6510223377) (lf 7852630109) (lf 14631223386)) (node (lf 106114751783085) (lf 1117015867454554264) (lf 3473723) (lf 15436914790))) (node (node (lf 79174434898054) (lf 12953542813) (lf 127008761233574) (lf 3539321)) (node (lf 14832345229) (lf 14564270217) (lf 132506722107568) (lf 131951865233436)) (node (lf 129205167055019) (lf 6107603027) (lf 3162371) (lf 126456320278586)) (node (lf 63225878454323) (lf 6510321755) (lf 3162443) (lf 133057014022256)))) (node (node (node (lf 9597689991) (lf 12416622771) (lf 1843297) (lf 3490139)) (node (lf 12013707411) (lf 106115221553312) (lf 1925227) (lf 105562780467216)) (node (lf 1368227) (lf 6241787981) (lf 7852679253) (lf 15435874339)) (node (lf 1941677) (lf 16443416787) (lf 3359007) (lf 1876035))) (node (node (lf 2885804043) (lf 66524816023605) (lf 106994141352965631956762658) (lf 3506535)) (node (lf 828750302635262088) (lf 1745097) (lf 1941613) (lf 1491096)) (node (lf 127005338427527) (lf 5436399631) (lf 13872528070710125199448) (lf 123156980039726)) (node (lf 1450033) (lf 8120967257) (lf 3359023) (lf 128657491050586))) (node (node (lf 112711552835723) (lf 1116998273120764056) (lf 57731273482311) (lf 3482023)) (node (lf 120407060603027) (lf 7047094345) (lf 62129722499121) (lf 95667980976156)) (node (lf 58827026554891) (lf 62128917192721) (lf 208915800096860) (lf 15436529766)) (node (lf 132504104607919) (lf 1558296054712647754) (lf 3375425) (lf 16108003440))) (node (node (lf 1187857) (lf 12953428125) (lf 62129454243881) (lf 3391869)) (node (lf 88521223381137) (lf 7181279307) (lf 64329148424243) (lf 11678277678)) (node (lf 8633859947400709554314) (lf 12470512453668838203458) (lf 3260675) (lf 136351925076026)) (node (lf 100617462112403) (lf 6241869901) (lf 3408207) (lf 100617462112403)))) (node (node (node (lf 13355835527) (lf 1515701) (lf 1585337444088905808) (lf 3408225)) (node (lf 945853788618653843) (lf 680003) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 10773348927599370633250) (lf 7315496973) (lf 112434528969722038816768052) (lf 16107044899)) (node (lf 26941189316623) (lf 16443482325) (lf 3522847) (lf 15436636262))) (node (node (lf 11476770955) (lf 106115288719541) (lf 8929260084949279064226) (lf 3309929)) (node (lf 972878685320454280) (lf 1876181) (lf 7584194637) (lf 1597592)) (node (lf 1035923583015338118) (lf 183623811121166) (lf 136905641238745) (lf 128654538260526)) (node (lf 35737416622097) (lf 123709622493337) (lf 3522863) (lf 15033213024))) (node (node (lf 1171471) (lf 172627285327898) (lf 1612345848116068390) (lf 3391859)) (node (lf 120409073868947) (lf 14027399367) (lf 13577380161131920359472) (lf 10469531676)) (node (lf 90068884532266470469812234) (lf 132506252353737) (lf 1056865) (lf 16644489336)) (node (lf 132503030833297) (lf 14832853203) (lf 3522881) (lf 16644874360))) (node (node (lf 88520417992841) (lf 102266662387868) (lf 66528037642281) (lf 3408255)) (node (lf 123708011454621) (lf 58829979607051) (lf 1666395090623021106) (lf 12483584058)) (node (lf 3288703019) (lf 981901281160872082) (lf 3449251) (lf 123158187999296)) (node (lf 102816619585683) (lf 6510321741) (lf 3162451) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd634f81c30e6d 0x1fde0e181cd0e5d 0x1fdc34881c10d2d 0x1fe61a6833a8fef) (w 0x18c23fdc7f709bd 0x19f42cb47fd8cfa 0x1f2a3ffc5d70b2f 0x175a400c7c308e6)) (q (w 0x16142ef48038cfa 0x201633586688bbf 0x10ec23448078bb2 0x202e33e85b69013) (w 0x1084334866b0c41 0x11cc29b46698a76 0x203e2cb861c901b 0x20462c3867b0ab1))) (q (q (w 0x1872409c67d0ccd 0x19f433d48158cfa 0x20662ac861d102f 0x1ff4333481b8842) (w 0x1ff6239880d08b6 0x18d22e5c67d0b95 0x207e230881d8b02 0x156440bc8170ccd)) (q (w 0x16de40185b69043 0x1942411c235045d 0x137c33d88258cfa 0xcc416048278ab2) (w 0x167e2c2859e9053 0x8c2415c16f0369 0x202c328482d8266 0x20c60e0828c905f)))) (q (q (q (w 0x160c419c6850ab1 0xb0c1d648358b3a 0x11840968232906f 0xa9415484ac9073) (w 0x20f606880f49077 0x68a41fc4730ff5 0x14d426f484182aa 0x46c10280149087)) (q (w 0x168433885c0908b 0x14aa0f9c11f03e6 0x11fc26d45c18442 0x20943184847837a) (w 0x6c402384b09093 0x212e0b281d3098e 0x175a426c217040d 0x3ec3bf484f8b96))) (q (q (w 0x19942c7485181f2 0x4d4235458b8b16 0x214e1e3854a8b1f 0x187a42ac3c70181) (w 0x19d242bc6770cf2 0x189431145878b0e 0x17ea42dc5dd10b3 0xcfc341885d8cae)) (q (w 0xf1c2a6485f8ab2 0x113c22987df04a2 0x17f631285fc8a9b 0x36c00a45bd8b7a) (w 0x19f4307486181ae 0x1742432c61d10c7 0x19e42e648678b06 0x185a435c59910d3))))) (q (q (q (q (w 0x21843b3486790ce 0x52430c7650dfe 0x364386c7910e1a 0x218643080dd01aa) (w 0x52436c8630ce9 0x52381c77b0e06 0x52388c7110f2a 0x9fa37fc7650dfe)) (q (w 0x914437c297031e 0xab42be85ea90e3 0x1a042ac48738b4e 0x21de09a81ae90eb) (w 0x14ea43cc5810b75 0x19ac3034807900e 0x181633e860490f7 0x1bee3a686fb0029))) (q (q (w 0x15642dd86570d05 0x16142df45bb834a 0x21f643d85f88b7f 0x8ca43fc1630361) (w 0xedc3af4881826a 0x181430e48838ea2 0x221e33c8676910b 0x168a2c1c5830b39)) (q (w 0x222608f85c90ce6 0xab2445c1cf0255 0x15f42d3488d8bc6 0x84c2f5857d823e) (w 0x148c0954213855a 0x223e229850a8b4f 0x6ba448c85b0515 0x5bc258489382de)))) (q (q (q (w 0x225e21d84ae912b 0x187444cc67d0be9 0x184244ec33f1137 0x156c3c6489f8cf2) (w 0x18cc22f48a18ac2 0x215612888549147 0x1f2a2bfc57f1145 0x1f2a451c55f0ab6)) (q (w 0x1e32452c5630ad2 0x1f2a453c77f0aca 0x229e453856d0ace 0x4aa454c81d0c11) (w 0x22ae0c78549044a 0x8b2456c55d0d99 0x22ac457c1170236 0xa5c29683c70a9a))) (q (q (w 0x8b22a6c245020a 0x19ac2fc48ab8432 0x4d4455888a9163 0x4d4236488b915e) (w 0x22be09a81b49157 0x156414588030cf5 0x1df41ba878a9007 0xa8c154846e9167)) (q (w 0x22de239845e916b 0x8f63ee88890479 0x222637b87330029 0x2ba45cc4330f89) (w 0x102c07840af8436 0x113422985088437 0x22f60b681b09177 0x124a09fc117027d)))))) (q (q (q (q (q (w 0x22fe27684eb05d2 0x1674460c6250d09 0x1f1c2b287f08b3b 0x114c2a348a5914a) (w 0x7fc11748c3889e 0xb9c17684ee918b 0x23262c08654918f 0x12c2465c3b70e89)) (q (w 0x1342466c18b032e 0x190a467c4510652 0x55412f46438cfa 0x234e0df828c91a3) (w 0x22a330c66b0cc1 0x13aa46ac03f008a 0x161c32e48d7896e 0x197610f827e8b0f))) (q (q (w 0x4aa46cc451099d 0x19c42b748db8312 0x47c00085a111bb 0x5460a8815711bf) (w 0xaa32fc6790cbd 0x16dc14548e185de 0x15bc00045b78346 0x221c329456f8ae2)) (q (w 0x194e28984fc8ae3 0x16e2471c18902f1 0x97a2dcc5cd0cf2 0x45c09e484f909e) (w 0x1ddc0aa8744827b 0x16162c285d291cb 0x12b2473c4b70aad 0x113421f48e98862)))) (q (q (q (w 0x12dc257443f823a 0x12dc2a948eb829e 0x13b4174836891db 0x11c25a48ef89d6) (w 0x20942fa48f1808a 0x19542c085da904b 0x23ce32b86468b03 0x23d60c5818f0361)) (q (w 0x96a322c6790c89 0x122427448f78b0a 0x20be41781a291f3 0x17fa47dc4b709d1) (w 0x23f62f185ff8ce2 0x17ba47fc47108b5 0x6fc35445ef8ce2 0x66c0e089018e82))) (q (q (w 0x24063fb89009207 0x1942482c4b90aad 0x12e426e49078c0a 0x242e33586329213) (w 0x13a2409c8130be9 0xf0c160490d8926 0x152c1108528921f 0x85c12949118a8a)) (q (w 0x245624885449227 0x68a48bc8f30945 0x233a2e7c5cf10f2 0x4fc1194919832e) (w 0x1afc35980149237 0x247610f82968d67 0xab400088dd0bc5 0x237613784108bc7))))) (q (q (q (q (w 0x244248fc35f0581 0x8ca490c54508a6 0x80413449238402 0x21ce439811e924b) (w 0x10f2493c18f052d 0xb84166443d889a 0x24ae448841c9253 0x19621abc3570841)) (q (w 0xe7c284492d8c4a 0xc7c0c38872925f 0x155c11b82390722 0xa2407480eb0aaa) (w 0x61e2eb85930cea 0x8ba18fc2010a1d 0x19e42cc493183ee 0x21ae43580f49267))) (q (q (w 0x205c29d493584ba 0x24de28988178ab2 0x19fa49cc8190839 0x15641eb893b913e) (w 0xbd417d85e2927b 0x159c0648186927f 0xba416f846c9283 0x251621d85089287)) (q (w 0xa224a3c5610511 0x133a403c567100e 0x12e424f44cf865a 0x252e24384ee9293) (w 0x1842442c8850841 0xdbc2f149339266 0x116c23b812e929b 0x1a0c2ac494f88c2)))) (q (q (q (w 0x18d44a9c65712a3 0x186c2d7894f0c6b 0xbec16480010af2 0xf141df82c092ab) (w 0x256623884ee92af 0xef4487495b836e 0x247e1ac891e921f 0x257617c80c907b5)) (q (w 0x13bc2748193099d 0x191c32b8614899f 0x3d440784208c8f 0xb2407c063069e) (w 0x257e04a8091002e 0x14ea4b0c3ef07b5 0x219420e4963846a 0x167407a486587b2))) (q (q (w 0x2596034859d8ab2 0x142a496c92d0c45 0xd5426c49678402 0xd3420f435588ea) (w 0x8a42a5852a88eb 0x1424287821d0276 0xadc171837f08d6 0x24a621d82cd1252)) (q (w 0x4ac4b4c4c70929 0x25a24b5c5250a42 0x7e4114812b0a92 0x25ac284850b0726) (w 0x1ccc1bf49698582 0x143c10e852a92db 0x122c4b6896f8a12 0x11bc09d8969056e))))))) (q (q (q (q (q (q (w 0x1ccc39d86f708d2 0xc1c18289290876 0x1cec37b84b5095e 0x24a6005843b0e66) (w 0x25a6210889b0675 0xd044b6c9530bf5 0xd44277874092e3 0x131c09549738686)) (q (w 0x152448a821712eb 0x25e61a684d892ef 0x4aa4bdc053009d 0x24a4284816b0a4a) (w 0x5ae39d86f70876 0x10524bec3490841 0x25dc487839907ce 0x1cec37b85210a1a))) (q (q (w 0xe660b587330576 0x24e24bfc3d50829 0x11ec097498187d2 0x16bc21c845b08c2) (w 0x42bc861b0c5a 0x1564340866b0c66 0x13cc39c86f50e62 0x1d141648031092e)) (q (w 0xe660b5873d0732 0x25dc23dc3c10d69 0x1cec37b85210a1a 0x1494466812a9307) (w 0x15e430d85ae930b 0x116c0008147025e 0x1a04335863308c2 0xc437a87310ab2)))) (q (q (q (w 0xb2402484b50862 0xe661cc816b0e7a 0x25dc487855f0e6d 0x156c3a285210a1a) (w 0x1bdc0b58399130f 0x5ae15d87330e76 0x19e41ccc67f0ab1 0x154c4c5c6771313)) (q (w 0x14843a2855b131b 0x5ac25385090a22 0x2304305416b896e 0x100c49c48c18ab2) (w 0x21140c68174931f 0x261a4c8c50f096a 0xaec399873b0dee 0x1cac101891a930f))) (q (q (w 0x5ac00a89910876 0x1caa4c8c6f70e66 0x143c37b80150406 0x5ac4c88733094e) (w 0x19dc33c867e82d7 0x264e4c585509323 0x1d022f5c5eb0559 0x199c406899592ea)) (q (w 0x14942ac867b0cfa 0x265e39d86f70a22 0x265622d84731329 0x261639d86f71309) (w 0x143421881f91329 0x19ac31989850a12 0x1cec37b85590d02 0x260c3a282c90e56))))) (q (q (q (q (w 0x1ccc18449838e7a 0x265c3a249858576 0x1cdc46585090a42 0x142429089850826) (w 0xc39e8983094e 0x84235498382d6 0x14244b58469130b 0x261c4c1496b8876)) (q (w 0x1cec37b816b12d6 0x25ae31a845a82d7 0x261e3a0898388e6 0x12d24bac9751229) (w 0x212422d4995831a 0x11cc1a6884989b2 0x182e312860a932f 0x26462ac89910aad))) (q (q (w 0x156413085850d0d 0x189c2ef894684c3 0x266e10b85489333 0x267626c892d0835) (w 0x1cda4cfc26702e9 0x1d0448a8569121e 0x152a4d0c7330e76 0x264a4d1c471075e)) (q (w 0x26962ae85090a22 0x11c42a382170255 0x1bdc48a83af133a 0x19524d3c7410e76) (w 0x254e26c865592a6 0xd344d3874508e6 0x1d042ae89a50a06 0x132425b83ef0e7a)))) (q (q (q (w 0x1ccc0b582c1098a 0x187c23a49a58e76 0x14442a886770cf2 0x12dc1f789a50a1a) (w 0xb0426287410aba 0x19de39d873302d6 0x20324d2c3c70d69 0x34413049a79042)) (q (w 0x53c39582010e5a 0x24524d4c1ed096a 0x1d124d5c73b134a 0x10c428189ab1306) (w 0x1cf43a0855d1352 0x169c2e0822e9307 0xb244c1850d0e56 0xc9437b86770e6e))) (q (q (w 0xb04262873d0992 0x19de39d873302d6 0x143c25a8049133d 0x1a04485845a9307) (w 0x151c4cfc55908e2 0x24541e6872b0492 0x1d042ae873b0a06 0x14324d4c4310e7a)) (q (w 0x1d144d489ab8b4e 0xb244c18431132e 0x1cd41f384130e6e 0xc9425b86f70cee) (w 0x1d042ae84c9065a 0x5ac16084c50e7a 0x4aa33bc73b0e66 0x10ec284850f043a)))))) (q (q (q (q (q (w 0x5ac16084c90cee 0x5ae399873b0dee 0xeb233bc3971229 0xd3416484d9120e) (w 0x1d1446584730ad2 0x260e16483ac920f 0x22161a688850759 0x15622d3c5a71229)) (q (w 0x19da342c6850aba 0x14f233bc2c1121e 0x40c35a49a99042 0xebc2d388ca935b) (w 0x1bdc26482c9110a 0x1cf40b5836d0e76 0x241a2d3c7410ad2 0xb041c98397122a))) (q (q (w 0x12dc399873b0b4e 0x1d0439e816b06da 0x2216239845a8b4f 0x245428587450862) (w 0x154c1d68511075e 0x19ac33a86070c66 0x156433d86810cfa 0x1cec15d837f013a)) (q (w 0x5ac1b684b70e66 0x1cdc16484130e82 0x1a42483c73d0b4e 0xd0c4b9842f0206) (w 0x17d4179833a92e7 0x1944218867d096a 0x1ad44b984d91092 0x1cec2688193031a)))) (q (q (q (w 0x1d0423982c9096e 0xe4c1ca8745091e 0x1cec48382c10cee 0x169c39b816b0e66) (w 0x123e3a0855d0e7a 0x11c4285843112d5 0xeb22d3c54512ee 0x3cc1ee45f59182)) (q (w 0x212649f86778682 0x19e432b86110bf6 0x1564483c67f0d06 0x169c3a285f50772) (w 0x1bdc37a87310592 0xe4c1c1836d0e72 0xb041bc8735072e 0x1cec399848f098a))) (q (q (w 0x25d22d3c73d02d6 0x1d143978549049a 0xe5c2d3855b0ac2 0x123c26282c10726) (w 0x5ac399873b0dee 0x169e17984b4891f 0x148c16084c90255 0x5d425a45f5872e)) (q (w 0x148c0fc850a92e7 0x2742fa850a92eb 0xc49449778876 0x13440c684b50612) (w 0xf544bb837f0576 0x1ccc0b5848f0876 0x142a494c6f70e76 0x17d409589778432))))) (q (q (q (q (w 0x1ccc0b5848f0876 0xb0426486f70e76 0x1cec494873506f2 0xb322fac16b0e66) (w 0x24a6234846b0042 0x125423449af88e2 0x26ce068825e9363 0x97c2e6c9890b99)) (q (w 0x1ccc24a89289313 0x1cec247843b0bea 0x26d624385448beb 0x11ba4b9c30912e5) (w 0x25cc00182cd0276 0x10ec09581f903f6 0xb041bc83970a16 0x1bdc2fa84c7098a))) (q (q (w 0x10ec0b587330e76 0x206420d416b891e 0x17d61248230891f 0x19ec33e861d083d) (w 0x26de1f789738ab2 0x15524dcc3af1271 0x10e44a749bb8a22 0x17a430d862d0b5e)) (q (w 0x106c1da83b1055a 0x19f4335861d0c66 0x1bd4398867b0d02 0x253e1a682c90e72) (w 0x1a424dec4910a95 0x18c34849bf81fa 0x1cb406883da9383 0x270e256831f05e6)))) (q (q (q (w 0x116c26a89550675 0x1cc42a889c30862 0x19d439582c90dea 0x19e4308867b0cfa) (w 0x1a0433586330cfe 0x135634186570bf6 0xd0c1a889bf085d 0xbcc4748954937f)) (q (w 0xfe436b89bf0676 0x245428884d507d2 0x1a0c32b85fb134a 0x1cc4164897f0ab2) (w 0x1d042ae873b0dea 0x26aa26ac73d02d6 0x97a4aac20102d2 0xfa42e983e70186))) (q (q (w 0x1564343894f0bc2 0x53c39589550e5a 0x104c18187370962 0x13cc37b84d50e6a) (w 0x1ccc160830d092e 0x5ac3a0855d0e76 0x17a415644d58e7a 0x116c30d82c70ba7)) (q (w 0x142408f84310b4a 0x144428d851d0292 0x1964406853d09be 0x188c312866d0c6e) (w 0x158c4ce841b0982 0x1422163c34d08e6 0x203422d85110862 0x19f433586670c66)))))))) (q (q (q (q (q (q (q (w 0x11cc2b1867b0d02 0x25aa2f0c5630ab2 0x208429b46238592 0x18b421c896a8c6f) (w 0xecc15685e90c36 0x1cc416485e10772 0x125c27987390dea 0x1d142398563061a)) (q (w 0xb0426a873d0e82 0x121226ac73b0e66 0x178622d8461028e 0xfbc2f4c55f1271) (w 0xcf444d841e8cb3 0x1a44179834f00c6 0x4ac0c481df0962 0x19b639d86f709da))) (q (q (w 0x19b4291899b0a19 0x19641d789b70686 0x5ac26a83ef0abe 0x864286466d8e6e) (w 0x77409585230cf7 0x12bc29188da9043 0x18cc22d84310a12 0x15842ac86810cd6)) (q (w 0xb2423888210e5e 0x19b41ac84e909da 0xb0439e816b0dee 0x19b626a873b0e66) (w 0x1cdc3a28565136d 0x19b44868343123e 0x135439d873302d6 0x236e4cf84e88cdb)))) (q (q (q (w 0x17ec32b859b01e9 0x30c031833f129f 0xc9c1ae83e70d22 0xb242af88db0686) (w 0x12b421884130e6e 0x23f415648db8606 0x19b446d873491fb 0x1ccc39d82c109aa)) (q (w 0x1cba26ac73d02d6 0x189430b466d8516 0x25c13b80aa8c2f 0x13b409584250746) (w 0x1524410821704a2 0x158439b872f121e 0x1ccc39d86f70abe 0x2684290850d0576))) (q (q (w 0x1512410c5210576 0x2084164847b133e 0x5ac29085090862 0x1d02410c4d50e7a) (w 0x261c39e48db934e 0x236e46d873c92ab 0x204e3fc88131019 0x261a4b5c4bf1339)) (q (w 0x10724bfc73d0592 0x13418449879332 0x9724ccc4af095a 0xd344b545cd8b9a) (w 0x1ff2163c473058e 0xb2416389970a9e 0x1ff64588632858f 0x1a442fd8063067d))))) (q (q (q (q (w 0x24341b286570686 0x17ee2ac89550d06 0x195e3a2855b0e76 0x1bd439882c70e81) (w 0x1424218855b0e72 0x205431846838e7a 0x13ac238845b0842 0x7e439546318e7a)) (q (w 0xda431881df0256 0x232c341890d0686 0x1bdc16486570e6e 0x156c39e82bb0e76) (w 0x1424218850d0e8a 0x195e0b584d51042 0x266416484310bf5 0x1d14399873b0826))) (q (q (w 0xbcc25645fb8e7a 0xb2416388130862 0x12b41798968858f 0x18c40ef812a8d07) (w 0xd0c1b486830862 0xb241638741121a 0x1ce437b86f50e62 0x1cdc465873d0e76)) (q (w 0x195c28885250bf6 0x135415d87450ab6 0x26da163c82102d6 0xf6226ac741069a) (w 0x13aa292c5591276 0xb2419d45fb88e2 0x195e16487f88c63 0x134131818b02e9)))) (q (q (q (w 0x225c21d850f095a 0xb1e37b816b058e 0xf62341c48709d1 0x19fc33c86110192) (w 0x8bc39546118ab2 0x19f433a85548cf3 0x324307c3d90c1e 0x3d233fc6d70cfb)) (q (w 0x141c4cc46f780c6 0x205612385489027 0xb1c399816b1025 0xeb416c845a9027) (w 0x1a0433586070c66 0x10c41648559120e 0xe0c1cb88130a16 0x1ce437a87310582))) (q (q (w 0xb1c1b687330e76 0x10fa303c7350e7a 0x25c057443f8552 0x10f608e843c815f) (w 0x4ea106c11b0419 0xa9c1bf413b822e 0x14a6229852886ff 0xb2a220c11d0881)) (q (w 0xa8c16642cb8546 0x82e08d820a859b 0x5e20bac11902e9 0x4640bb41798232) (w 0xc26152830882ef 0x5021c0c2a70701 0x46c1044141822e 0x81e08d82068413)))))) (q (q (q (q (q (w 0x14aa2e0c4530b81 0x4640bd452b88a6 0xc2e152830a82f7 0x1252319c44f0921) (w 0x11442684495889e 0x133622884cc89a3 0x2132249c44f0925 0xa0c48046818236)) (q (w 0x208608c88e29027 0x20320aec11102b9 0x111c240480d8ac6 0x21362b684208903) (w 0x57a180c29d0601 0x111c241415f8222 0x121622384848907 0x7c228fc44b0a3d))) (q (q (w 0x43c09741f18226 0x130e22484c2825f 0x56a1bbc29f06ed 0x43c098415b8222) (w 0x10de08a84368263 0x10e221ac1150869 0x41442a4439822a 0x211e2b1884690ab)) (q (w 0x7ca1abc56906ad 0xa3c44541138226 0x8f6393823c83e7 0x24fa0a8c11102a1) (w 0x15b4495488b853a 0x238e14f894c9163 0x2480c5611005 0x15ec00045798af2)))) (q (q (q (w 0x15ce2b980008af7 0x22bac5750001 0x168408f40018aee 0x16862d1811e8aef) (w 0xab208fc5a5023d 0x179c15645a38bca 0xb762f682dc855b 0xb722acc6870ab1)) (q (w 0x18942ca42dd8cd6 0x169633886288b2b 0x15ca2d4c6710b51 0x19cc2d045738ce6) (w 0x168e33985a28b43 0x18aa2bac6650ae9 0x193c2d645e58c9e 0x179e327863c8b5b))) (q (q (w 0xab2000c64f0001 0x186c2bc42ad8c9e 0x174e30d85d28af3 0x16c22c4c5d50b11) (w 0x17542da45b18baa 0x15ee2ea857a8b6b 0x5208bc1170029 0x47400a41238246)) (q (w 0x4360868014823b 0x5208cc1190029 0x48400a411b8236 0x175638380148243) (w 0x522f6c7150029 0x1c9400a461b8e32 0x18a639080148c4b 0x52315c6d50029))))) (q (q (q (q (w 0x1c7400a463d8e52 0x5634780148c9f 0x4aa003c0070255 0x44095400d801a) (w 0x4ae384812a8023 0x10d221bc2a1086d 0xa8421c44358542 0x10de22284368873)) (q (w 0x10e221ac4450869 0xaa421e4439888a 0x110622684408ccb 0x43208ec2a90239) (w 0xa642ea410d8e0a 0x17b63cc85ec8bab 0x186a095c79b0255 0x1eac312461b8f3e))) (q (q (w 0x18a63d386288c4b 0x18f2315c6e10c55 0x1e8c327463d8f5e 0x5634d80148c9f) (w 0x20fa335c561050d 0x22a422d46718ac6 0x1a1e12886b48ce7 0x1d14397868f8a92)) (q (w 0x181c36ac55b0ac2 0xb041cb83790726 0x181e39d8733058e 0x1b861dc83b30ba5) (w 0x217433b4707875a 0x19de1cc8951113e 0x27409f82330e55 0xb1c384c37f000a)))) (q (q (q (w 0x181e20986070576 0x4238ac09d06fd 0x4ec11782210316 0x274166850b08de) (w 0xc2415d837f000a 0x225c256804d0826 0x5ac16386070876 0xbe431846078e76)) (q (w 0x1c664a8885d0c63 0x4fa38ec0cb04b9 0x1c08d47218032 0x3ec35a4725801a) (w 0x1e6e17c83dc8e53 0x1c54285483f81a2 0x22a644f83988e2b 0x13b2483c2f91279))) (q (q (w 0x262c2aa490d865a 0x5da49dc3e91257 0x26c0bbc2690316 0x20442eb493d8016) (w 0x25362ef828a927f 0x13724aac65509b9 0x24f41bf49698b02 0x25ae2ad8744927b)) (q (w 0x3d24cbc1050d69 0x4b4118499b9266 0xd642ae8740933b 0x2686370811e933f) (w 0x24ba43ec87d0681 0xe5c2874395872a 0x26b434843978a16 0xd0c031892f885e))))))) (q (q (q (q (q (q (w 0x142431883410736 0x19dc4a8836d10ba 0x26ae16482f9072a 0xfa4207895d0dad) (w 0x1ad24e1c4130e6a 0x1cac09687450bea 0xb5416b845f0a6e 0xd04288806711c6)) (q (w 0x217440e85090c62 0x20444a8836d0cce 0x26ac160830d0cee 0x10f437a87390e76) (w 0x1cf416482f90e66 0x181c39f84130e6a 0x2716290896a9357 0x271428483930da9))) (q (q (w 0x1ccc21e873b0582 0x270236ac9ab0c0e 0x13b4397834103c2 0x18543a0856110ba) (w 0xbe419689c30aba 0x181c39f84130e6a 0x1b544cf873d0592 0x14b44b749c59356)) (q (w 0xd024e3c2bb0e76 0x1b5c03180c9129e 0x272608380ff0d22 0x27244e5c9a5085d) (w 0x271c3a285610e5e 0x1cd417c8733087a 0xb24303873f0826 0x26ac36a899f0e7a)))) (q (q (q (w 0x1b5415d8709138a 0x185c4ae46d58826 0x64c46c47099066 0x25424d5c4e909de) (w 0x1cfc3a0894911e6 0xb1418e85e2938b 0x127c25283d7006e 0x23cc30b833d0676)) (q (w 0x1ce44a8883310ba 0x271e17c86f50e62 0xa2a4e4c7f709b9 0x21b41ed49cd8fee) (w 0x21b61fc80cb0aae 0x10c419d82c31361 0x1cec41989c50bfa 0x274629089b4939f))) (q (q (w 0xcf24e9c2c50bc5 0x27561a183651382 0x10c44ae86471291 0xfa420683950dae) (w 0x11c44a9464785f2 0x12e44e785210a8a 0x24ba4e7c73f0e82 0x191c4e7834306a2)) (q (w 0x1cec16086d50e82 0x104c39a82f90e66 0x1b5a323c6070e7e 0x24be1f4840d0e12) (w 0x1b5a4e7c3f912b9 0x10bc4e789d78e52 0x20cc44f85fd13aa 0xb04323892f0732))))) (q (q (q (q (w 0x1cd417c87330e76 0x191e303873f0826 0x1ad2497c0d104b9 0xb0432383bf877e) (w 0x1b5a323c73b0e66 0x22a44e149cf937e 0x1c261fc87089387 0x13644d7c431135d)) (q (w 0x226432286511292 0x10ba4ecc4b90bee 0x18c348835b01fa 0x1b5c4df89d9067a) (w 0x1b5439989c30e12 0x181c39f82f90c8e 0x270e4e1873e93b3 0x270c217870913ad))) (q (q (w 0x191c4ec874106b2 0x14324e1c6070e7e 0x4e411849d78a56 0x276e2bd862e93b3) (w 0xa2a4eec96d0679 0x24fc146496992d2 0x20de1b6883693bf 0x26c41b682c30ced)) (q (w 0x1cec4e2843112de 0x1b544d2873f05f2 0x270c30386470576 0x21ae435825e93c3) (w 0x3400880071111 0x278e1b6850c9113 0x34412e83dd03da 0x9bc13a872d0a56)))) (q (q (q (w 0x26941cc8869113e 0x270c38486d705f2 0x181c39f86470576 0x279e112852a93cb) (w 0xf54100893d0a1a 0x83c11c8112927b 0x1434288852b0a76 0xf740f6815306da)) (q (w 0x1cb4068825d04be 0x227c333872b127a 0x1d141cc881110d2 0x1cbc39f84f30e72) (w 0x127c4a6864a927b 0x24a40db84b70862 0x24f4243894b09d2 0xd6417c89e50e5e))) (q (q (w 0x1ccc4e183af13c2 0x1cfc32382bb0daa 0x253c19e46478c0e 0x24f625c89908c97) (w 0x133a4a7c73f0e82 0xbe443644cf890e 0x208e0f6882290db 0x25524e1c645093d)) (q (w 0x104c39a49558972 0x25a2323c64713c3 0xef44e849698972 0x156c3a0874513cb) (w 0x1ccc39d82c10aba 0x1d124f4c6d50c8e 0x15743a0855b099e 0x267c36a86070e76)))))) (q (q (q (q (q (w 0x191a267c64713d2 0x265c4e546078ab6 0x181c3a285610e5e 0x133c32389e9133e) (w 0x181e25b8998899f 0xa22323c4b70aa1 0x266439f499f8bbe 0x154421886069397)) (q (w 0x218c330867509f2 0x1842303c3d90c26 0x270c2fb461186ea 0x10cc25c863105f2) (w 0x1cd439989990e7e 0x1b5c1f486108bef 0xb042038735081a 0x133c3a187330e76))) (q (q (w 0x184649f8946880f 0x184e39d824d1111 0x155438e84f707b1 0x1ffe3ff828889ef) (w 0x218e26c88250675 0x1d0c4e1c5131255 0x169c43149e9899e 0x266425b84d1031a)) (q (w 0x1cf421f84730592 0x1c1a2d3c7410e66 0x10d44d8862d0586 0x197c30584f90862) (w 0x169c22a83991066 0x1b5c394842f0686 0x144c4f483f907ee 0x101c39887390e76)))) (q (q (q (w 0xdd424b83d50e8a 0x14922d3c4cf0e86 0xee41d6452586ea 0x160c07a83391116) (w 0x227c1ee88330c16 0x1b5c06483398732 0x23b44cc47078e52 0xf5439984f90862)) (q (w 0x27ae0c684d093d3 0x26c439e49ed896a 0x19dc21982c313df 0xd0c1ba82f9138e) (w 0x1cec1608383085e 0x110439f8743080e 0x169e2d38733099e 0x1c1a4f8c89f07b9))) (q (q (w 0x1bd439c85a706ea 0x1ccc39d82c10706 0x169e26787430e8a 0xb024f9c01d022d) (w 0x169c399873b077e 0x17de2fb873c8b4f 0x272a4fac2c51115 0x275425b84310932)) (q (w 0x197c2fe855309f2 0x20441cc88330cea 0xdd41ea85130e66 0x18fa24cc4cf0e86) (w 0x126421749cb8ba6 0x12663a285a7080e 0x14da2d3c57b0c81 0x1262320c4f9135e))))) (q (q (q (q (w 0x1ccc39d82c1077e 0x1bd439c8706877f 0x3242ce449986ea 0x10d24d7c0630e0f) (w 0xe0c24c49f793b6 0x1d0c399873b0582 0xefe3a283bf099e 0x1cec16182c913dd)) (q (w 0xefe1df89e08933 0x27524f7c8350ded 0x1bda4eac8330bfa 0x1a4436b89f9818e) (w 0x12624fdc10701fe 0x12fc43944998862 0x63c0f348738982 0x144434749fd852e))) (q (q (w 0x21d4218866109f2 0x1a3e39989191332 0x121c4ffc6870a95 0x280e164885e9403) (w 0x1a440318a010e7a 0x10bc1a1868f06ca 0x1d0c209873506ea 0xefc1de8407099e)) (q (w 0x1a3e399873b0582 0x14442a482350511 0x175c33a866113d2 0x1cbc1ba881110ea) (w 0x104c39a868f1403 0xefc1de84cf0e86 0x1a3e399873b0582 0x11c4502c4b909b1)))) (q (q (q (w 0x1d04161873d08d2 0x275433b84330ca2 0x110417c89c71022 0x1cd41ba868f0e7e) (w 0x1d0c21784130686 0xef42038383099e 0x1ccc39d82c1077e 0x1a3e2c2871c880f)) (q (w 0x152438ec235128d 0x265c50049c78a22 0x1cec16083bf077a 0x1d0c39a84070e66) (w 0xd1c3fd49d5899e 0x121c44680fd0e82 0x24a42b786d708e2 0xf7439e80cf0192))) (q (q (w 0x185c16482c5132e 0x204441986770ca2 0x1cfc22082f906ea 0x1bd4398873913aa) (w 0x1ccc39d82c10706 0x1d0c39a8407077e 0x15221dfc413099e 0x101e2aa82350a22)) (q (w 0x13de1fc80cb09ed 0x1606146858109bd 0x183a3fdc2c908b5 0x103c36b80c90a26) (w 0x1d0c1ba83bf07d2 0xfe41ec460f899e 0x126419f49d58192 0x20cc33085fd09f2))))))))) (q (q (q (q (q (q (q (q (w 0x1a44031851310ea 0x10bc1a1835b06b2 0x1d141df83750c1e 0x19fa24cc4cf0e86) (w 0x183e36b851307f2 0xce444f83f507b1 0x1ca436b80c90732 0x1d1437a873906ea)) (q (w 0x1cd424c84cf0e86 0x198440286408673 0xfd639988db10ea 0x131427484710c6d) (w 0x190439e44998a26 0x19dc33088050592 0x126439f82f910ea 0x1ccc213837507ea))) (q (q (w 0x1d0c28983af077e 0xce439a8745099e 0xfd602f83408673 0x123a24cc73b1111) (w 0x534240448f869a 0x18de40b84818a6e 0x19b2320c2890e5d 0x13b434881b703c2)) (q (w 0xf5a336c343069e 0xbcc1eb467f86da 0x10ec1b68889895a 0xaec1e548db858e) (w 0x281e49c87369403 0x14e2504c1df0931 0x282e23f84df0292 0x1552506c37509f1)))) (q (q (q (w 0x11c447d4a0f8a26 0x2846465893891f7 0x13aa509c2b51331 0x236a50ac4ed05d2) (w 0xf54399843b1426 0x12dc1c3855091b7 0x284e21d896e870f 0x284250bc43b0959)) (q (w 0x5140974a1187de 0xd2423c82dd08be 0x1cc439c85ad055a 0x144c2a941459216) (w 0xffc0a2860106ee 0xe141cc8887096e 0xb2443a887b075a 0xc5c188833a85bb))) (q (q (w 0x13ac50483688b5b 0xe42bd4a0989d2 0xd0c50cc33f0676 0xb2437a873109d2) (w 0x14dc23884790bd6 0x51430083770a26 0xeb41c282dd0b5a 0x20cc43d88050bfa)) (q (w 0x1cc439c82c910ea 0x5164658a110e8a 0x26ac50988371011 0xb7615a82b70912) (w 0xccc23cc3770759 0xb740b5873f093e 0x1cf439d8743086e 0x24da16ec343096e))))) (q (q (q (q (w 0x17fc16e85130902 0x174c446863b0c5a 0xd241a283fb0b46 0x28443a287310e72) (w 0x21ec0a284d31196 0xe643228875100a 0xddc50c8602828b 0x122440442dd875a)) (q (w 0x514210437782d6 0x51641988591196 0xccc1bb849f0e7d 0x17fc21b84790586) (w 0xd242e9888d0c5a 0x12dc39e87310e72 0xb1416e43778e86 0x177c33644818692))) (q (q (w 0x20cc42c84210ab2 0x11e20a2c1451196 0xde416345a391fa 0x18ee39d87330582) (w 0x1d04336c34d1035 0x5164658145106f 0x8d427e81ed0cf1 0x131418184ac8cf3)) (q (w 0x28460f0829691fb 0xcfc19d80390601 0x28761a684209437 0x18ea0a2c1451271) (w 0x267c3134a1f8606 0x284c15b82c6933f 0x62c0ba4a218e76 0x51646581449447)))) (q (q (q (w 0xcf2465c0670af5 0xad42684a2585e6 0x285c25a816b031a 0xb8c2354a278876) (w 0x17041174a2988de 0x28b603385e29457 0x9a4517c2190415 0x28ce051809e9463)) (q (w 0x1cda1e2c3c50d69 0x205a51ac1450826 0x222c1ee46798cf2 0x181c1f98399113e) (w 0xce415a82cf01a2 0x144c37a87390e66 0x51439b873506ea 0x181e3a18a350e8a))) (q (q (w 0x28d439a8375107d 0x181c39f8399113e 0x19aa303c72d0e86 0x8ba41fc1cb0472) (w 0x4409d850b0442 0xdfc01084c7013a 0x122451488091332 0x1cec399843b1442)) (q (w 0x61a51bc2b7056a 0x27ec36b872f07f2 0x1cc439c842f0e52 0x51439b87450dea) (w 0xbec471418781a2 0xfa41ed83d905ea 0x167c44f83c5030e 0x3442ac83991022)))))) (q (q (q (q (q (w 0xb3c39686f50e72 0x1ccc48f8a350e6a 0x181c26782b70e76 0x25ba0c3c1450e6e) (w 0xbcc33f49fb86da 0x1b8233fca271442 0xdb41d683d705ea 0x10c421c862d12de)) (q (w 0x19fc39e897f0592 0x1cc439c873b092e 0x133c15b84f30e8a 0x1cd40a287370c0e) (w 0x227c43a887b146a 0x61c4a781870732 0xc24005837e8cff 0x10e44bf8a271442))) (q (q (w 0xad42798745092e 0x174c3168187056e 0xfdc398873907e6 0xb3c51a87350cfe) (w 0x51439b8607099e 0xf7421889fa8cff 0x1cfc06882f91292 0xe6444f86450cfe)) (q (w 0x28d439a81870e82 0x1cb430384cf056e 0x61e0a287370e76 0x183a19cc4130671) (w 0x51439b87450e52 0x24ec217460786ea 0xce41af83c50c0e 0x1d0c28984130e6a)))) (q (q (q (w 0x181e0a287370e8a 0x1552307c36d0759 0xfe44a045338a66 0x1cbc35a80fb0dae) (w 0x1bd43988739132e 0x804515850c8cff 0x24ee1d6872b06da 0x13a24a0c88b07ad)) (q (w 0x116c238852f0c8e 0x25041b6896f0862 0x10bc1f4893b0766 0x227c44383c50cfe) (w 0xe64408887b1216 0x1cec39e82c910ea 0x61c3a286f50e72 0x133c1af82cf056e))) (q (q (w 0x1cdc20987350c0e 0x28dc4d5452f828a 0xd7c209852f0912 0x1cdc30384cf056a) (w 0xebc33c452f828a 0x181e28988750cc2 0x19e625c83611391 0x265c4d689cd0e5d)) (q (w 0x1cdc1e284ce8cff 0x12e439f493b828a 0x25fe404873c929f 0x1cf426e8809129d) (w 0xba416f86710fee 0x19c6267834306c2 0x21cc11c81cb050d 0x155c2aa851d0a36))))) (q (q (q (q (w 0x253e0b484d08a37 0x10bc39f83430cf1 0x144c1ba83c513d2 0x221c43a86610e82) (w 0xad44a888c90732 0x19c449d842e8cf3 0x23243a286790e86 0xce4297874112a2)) (q (w 0x51439b84130e6a 0x19c41f4851a8ce3 0x1bd439887390e5e 0x221c2ac85df0e8a) (w 0xb3c29787410732 0x19c60a287370672 0xb7c48c84690bed 0x10c4217834305d2))) (q (q (w 0x144c1ba84f90c0e 0x1cd443a86610e82 0x25fc39f45f7856a 0xcf419f82f90592) (w 0xba416f869100c6 0x10bc303c34306c2 0x1d142fb8743078a 0xce429788330bfa)) (q (w 0x51439b84130e6a 0x104c0c3867111ba 0x1cdc19c82b7056a 0x15642ef867f028a) (w 0x51439b852f0e82 0x12d44a784ac828b 0xd1c25f84d8830f 0xad424489aa8673)))) (q (q (q (w 0xf16100822c868f 0x107a297c607099d 0x52c24145f78806 0x6dc46b460789ba) (w 0x102c20482c08ce3 0x12d419689ea8cf3 0x17bc446467f895a 0xb2418888d79436)) (q (w 0xe241a68657076a 0x120e4e5848291bb 0x52c16c83fb07fe 0x136426e841f0842) (w 0x254441988c910b2 0x107c42b85569277 0x8409d494f8806 0x8324bfc46b08d2))) (q (q (w 0x26b61198231042e 0x8d44e4c3af0a91 0xa324e5c2891272 0x123416049cd846a) (w 0xd241a28a2c93d3 0xeb419d834106e2 0xebc21049eb8592 0x286c1d284f893f7)) (q (w 0x22342d285ef086a 0x107c1d883b50a9e 0x217442c84bf109a 0x2544419893b0cc2) (w 0x12622f7c34d10ea 0xadc15d8a09098e 0x121c4da89110a4e 0x181c19c4a218e76))))))) (q (q (q (q (q (q (w 0xec420d4607897e 0x181c4464a2b87f6 0xb142bc856f0c7e 0xbcc19e87f900ce) (w 0x14b437a87310e72 0x24ea303c34d08aa 0x1cc439c84ad096e 0xe9c27c4a358a5a)) (q (w 0x1984210841f0a9e 0x1364419885910ea 0x27fa51bc9511192 0x28d42188a3708e2) (w 0x232442c8a2b0c0e 0x2544419872f10ba 0x28843a0834d0bde 0x1cdc29687310e72))) (q (q (w 0x1d0c0a28455092e 0x11a417089288bdf 0x181e2ef89cc85c3 0x27361e483c10581) (w 0x151c117821d0a51 0x11ec35a872b0492 0xebc41b8145090e 0xa5a23dc7370bde)) (q (w 0xec451645ef84a2 0xd2416489eb0682 0x17cc1804837868a 0x3d401e89eb8af6) (w 0x1ce41a28837066a 0xcd624b86f50e62 0x17c450d83ff083d 0xcd419f80670aea)))) (q (q (q (w 0xb2424b86f50e62 0x21ec42e858310b2 0x1cf443a89511066 0xcd639b874308f6) (w 0x244223dc39f1221 0x13a22f8c2b7091a 0x122c4884837898a 0x2886128854a93ff)) (q (w 0x28d624385f11251 0x14b439887391275 0x52c2414a3788aa 0xd3425c8a369473) (w 0x1cec3998a350e82 0x121c1704a35828a 0x110451a8145146f 0x24ea51ac73f0e66))) (q (q (w 0x28d43a0834d0972 0x14b4398873908aa 0x282249dc73f028a 0xaec293851111da) (w 0x1cec2f889110a8a 0x28d423887fa946b 0x204433a8433028a 0x24ec39e88751216)) (q (w 0x28d639f87430e6e 0x56c28c81ef09f5 0x1bd439c85b50afa 0xfec28b855082b7) (w 0x5fc23b815b0bd6 0xd5425084d909ba 0xd3425c82fd05ee 0x1cc439c8741138a))))) (q (q (q (q (w 0x204433a86510866 0xe6432288750cc2 0xb242f0415b8e7e 0xfec2e9863f08ef) (w 0x108449c8349068a 0x242c408861d0866 0x134c51a83af10ea 0x1ce449d873d02b6)) (q (w 0x1d0c0a2852d0e62 0xcd40adc73f0e6e 0x16d61288640866b 0x16be09785790b5d) (w 0x190615b82e91221 0xcd249dc59f0ded 0x135c2ab433593c2 0x1a44083872f1202))) (q (q (w 0x28d6408867506a2 0x286c033857b0be5 0x13e251dc2c9067e 0x282251ec8750cc2) (w 0x144429382bb0c8e 0x1cec24389b51222 0x28260ff82328c8f 0x1cec2f8898b0c8d)) (q (w 0x51419a873707de 0x262e12185488c8f 0x135251fc2250a51 0x135619a87370c8e) (w 0x1ccc15d88e71331 0xcd4408867507aa 0x1cbc203828c8c8f 0x131427681b703c2)))) (q (q (q (w 0x1cec39986470582 0x19d42eb834307de 0x1a441a687411022 0xcd40a289b7069e) (w 0x26dc1a687410be2 0x51439d84d5087e 0x1d02203c737066a 0x6240f144d588ea)) (q (w 0x1b5c4cb80fd095e 0x13b41f483f9085e 0x10fc41986171112 0x13141ac8911090e) (w 0x1cec2f883bf0576 0x1d0c1ba8145080e 0xaec1df4647866a 0xb1450c4691856e))) (q (q (w 0x239e316862f0ba6 0xcec0a182fb0b5d 0x239c21a82c908be 0x137c26c854f09f2) (w 0xfcc1fc86d7137e 0x1bd4398873907d2 0x10ba0a1c33906ea 0xcb419484d9146a)) (q (w 0x16be4088651096e 0x1bd439c834b1281 0x71c46f48e786ea 0x1cbc47384df0396) (w 0x145c28c85490d0e 0x12b421884f90a22 0xf437a87310e72 0xdd41eb82f307b2)))))) (q (q (q (q (q (w 0x185c4ff83bf0b5e 0x21d448586610286 0x204432888330bfa 0x1a4439d891108e2) (w 0x101c0a286470e82 0x16be3a18335092e 0x136428b834b1115 0x12dc256434b8aa2)) (q (w 0xbcc2d7843f0696 0x242c330814307ae 0x194433a85fd0c2e 0x11c4408883310ea) (w 0x1cec32389110e82 0x51424b86f50e72 0x1d0c1ba84070d22 0x56e0ad8143866a))) (q (q (w 0xd2e1f483f9139d 0xd2c48384f50aa1 0x2714328867509b2 0xcd417c87431022) (w 0x1cfc3a084b902b6 0x244423884870286 0x56c34881450e76 0x116c23889208697)) (q (w 0x10cc43a890b0592 0x1cfc3a1834b0e7a 0x56c34881450286 0x56e1d786588287) (w 0x13ba19ac3350286 0xcd439b434b8686 0x101e1ba8982866b 0x1cda27ac8330c16)))) (q (q (q (w 0x20da2d7c3af0cb2 0x269419a4647923e 0x21d20a1c143028a 0x10ec17043358cc2) (w 0x148c4c546878e66 0x122c50f8a26906f 0x25061be850e91cf 0x182440e88e908b5)) (q (w 0x285c39e82c9075a 0x5ac31d836d0606 0x28120b5c735058e 0x183c284463b869a) (w 0x121c39e843d0592 0x1944305863b0e82 0x5ac39f88111066 0x1ccc23882ed0a7e))) (q (q (w 0x16bc1d78737028a 0xfec16e416b8286 0x20cc24785fd0c16 0x1ad221ec34d0592) (w 0xeb41b682c70792 0x1cf416488c1075e 0x5ac0a181450d0e 0xffc2408a388c1f)) (q (w 0x10f42478a2b09ba 0x18741a684b90c76 0x182c2fe88110ca2 0xe1c1d644819066) (w 0xddc24f83fb0666 0xd0c1a284e9096e 0x1cf4170843113f6 0x1cfc1d784f30e66))))) (q (q (q (q (w 0xdde51582dc8667 0xd1450383fb0b45 0xccc16483770692 0x182c32284810e82) (w 0xe6430e86750bfa 0x183c39f88111066 0x1cc439c85af02d6 0x50c279852d0dea)) (q (w 0x5ae1d78737028a 0x136439f84b711b5 0x194430b834d0c76 0x121c40888330e82) (w 0xfbc0a1814508e2 0x140444443338e6e 0x174a163c2c706da 0xf5c1da83b105ea))) (q (q (w 0x1424316836d075a 0x10c427984970872 0xd1401a85e286ef 0x25841a0836f0692) (w 0xfbc17c89070c62 0xb2441986170bfa 0x135424682c6806b 0xddc2888551096e)) (q (w 0xb2422d80350e7e 0x19d430586171216 0x20cc43a873d0c3a 0x1ce423883331022) (w 0x5140a186f50e62 0x51201ac73707de 0xd44dd816b0a8a 0x1cdc1f788110cea)))) (q (q (q (w 0xb1e2da86b4806b 0x5ac0a28549046a 0x19d42eb89bb0667 0x237421e43779022) (w 0x18ec39f88e70e7a 0x1bd4398873909a6 0x2044328873709e6 0x5141bb88330bfa)) (q (w 0x11c40a180350e6a 0xcc41ae89c0870f 0x17419d833f05e6 0x132c39b84030dae) (w 0x148416085230932 0x121c39e82c90666 0x20cc2fe837707d2 0x12340a188110bae))) (q (q (w 0x1cec0a283870e82 0x10642d1405d8e66 0x1cf4164805d0692 0x1ce41c38741090e) (w 0x20cc30584f30e62 0xddc39b83ff07f6 0xd60a18035028a 0x8d440885d7058d)) (q (w 0x5140b580350a96 0xe415589ea806b 0x18143fc833f05ba 0xd3420d861d1132) (w 0x5ae02c808a80bb 0x10c4155c7150a11 0x21d448582c908b6 0x1cf4238869107aa)))))))) (q (q (q (q (q (q (q (w 0x50c01a84cf0916 0xb1e01a89e1028a 0xb1c16ec5111255 0xcce100822e858f) (w 0xf0c16382dd0a89 0x51401a8143099e 0x10bc4b6852e858f 0xfa40a283c30e52)) (q (w 0xd426783f90dae 0x104c16387350286 0x13141604035806a 0x5160c681748287) (w 0x4fa163c5270a91 0x77c27642dd890e 0x9244bf4377898e 0x3142bd43878a96))) (q (q (w 0x72c2be443d81ea 0x30c07a41c7838e 0x120629085088397 0xaa267c2b51401) (w 0x65c27644d58032 0x9a22d1c1dd0a5f 0x266c1ec4205840a 0x16d62e181f08b5f)) (q (w 0x1082307c487070d 0x24b426f4631876e 0x1a461ba83ac8d0f 0x97a36bc513100d) (w 0x7b411646f590ce 0x3244cd895c8e2b 0x1cce14a854a8e53 0x1d1239ac55f0069)))) (q (q (q (w 0x1cd439b855b134a 0x157401a4735806a 0x139c2f786b48e73 0x1d0439a8997085e) (w 0x1cdc2b0872f0e72 0x13aa35ac0350abe 0x1cf60ee873b832e 0x28fa39fc54b0c26)) (q (w 0x184a1cfc549073e 0x1b54212839f0b46 0x1cfc243848d0d6a 0x157c2b087370e5e) (w 0x1ce43a08735006a 0x14a201ac03512d6 0x1ad62a386138736 0x151a36ac2f30cad))) (q (q (w 0x10ec4d84735844a 0xc6c1c682128e6f 0x3ac07481490306 0x84e20189868307) (w 0x12d21c6c4031161 0x53c0d847398876 0x1d0617c83da8e7f 0x21ca3a2c34f083d)) (q (w 0x15ea433c47d08fe 0x8dc1444889819a 0xa2410a85549163 0x6e40dd85769183) (w 0x213e427828a91b7 0xb0246ec0cf0af1 0x47a473c40f081a 0x9a2474c1b90376))))) (q (q (q (q (w 0x3437d492b8432 0x1a4a496c7550022 0x1c4964961869e 0xe6c1c98508925b) (w 0x25ae03681b28727 0x6c24c3c43108d1 0x10ec1c9498b83b2 0x26660e981b0932f)) (q (w 0x20860d988210369 0x191e1de8647121d 0x12924cdc1d90365 0x21f420349a585f2) (w 0xc9418444078592 0xcf24dbc4b5095e 0xadc1e849bf9136 0x1d5449643cf879e))) (q (q (w 0x24b62b6883287a3 0x270613b827507a1 0x271650b843b13d9 0xb844e7c2ed0581) (w 0x25024cbc43b132e 0x27863a686fb108a 0x7ee0fd85230a15 0x27ae136826b07a1)) (q (w 0x68a4f6c18f09d9 0x92c1e849fb8386 0x280606480f493ff 0x1512502c12d0349) (w 0x18cc488447b88f6 0x281e2df8a049223 0x20ba50fc1d3117d 0xda2417c90902aa)))) (q (q (q (w 0x8741034a278642 0x154a51ac50f0a12 0x5b451844bd897a 0x25a60e689689473) (w 0x6d2520c1350461 0x13aa521c119022e 0x4ec2374a45831a 0x16e62dc825a948f)) (q (w 0x51625a81450959 0x1f7a524c1c30d29 0x16fc0d04a4b9186 0x293e0cb84d0949b) (w 0x11ba2dcc5b9034d 0x13fa528c01d003e 0x4b438a4a538cbe 0x16140d0825b0e2b))) (q (q (w 0x121c23541a18b7e 0x25661a1895894ab 0x15120a1c8c70285 0x10cc27d48ff91fe) (w 0x296624684e894af 0x1a0409489cf0a8d 0xc9425a49cf840e 0xb2419f4a5b895e)) (q (w 0x297e1a884de94bb 0x1a7a530c2ed0c65 0x26fc2104a6386a2 0x12ca4dfc569069a) (w 0xc0c39284c902d2 0xb02259c217057a 0x27434084b30eaa 0xffc46b44b3854e)))))) (q (q (q (q (q (w 0x15a41a6805d1456 0x1d2c3a9875b0ea2 0x181442e861d0df2 0xebc16483ad0c12) (w 0x104c25982cf0eae 0xdb4279849707aa 0x142453085470726 0x15a450e405d8a16)) (q (w 0xe4c02e82aa8967 0x1dcc06386ee80bb 0x298606386e4943b 0x114426482190e49) (w 0xaac1f08a17138a 0x142c284809d054e 0x1c9202ec05d0726 0x12d40fd816908a2))) (q (q (w 0x23f41f089cf095a 0xa9c1c9805d0556 0x1762858509013a 0x291a0fdc4c7095d) (w 0x13261848003059a 0x5a44e7c197095d 0x85c392868114cb 0x1742a2844f0a92)) (q (w 0x142c28482a7013a 0x299e2ae84d880bb 0x3d2534c34d0679 0x15a44bc4a6b8b3e) (w 0x296c52784ae92f3 0x17e62bf85f8949f 0x16ca47bc8f70ab1 0x7543c54a6d8af2)))) (q (q (q (w 0x1c3124a6f8d56 0x1a538c7db001a 0x73c3924a73839e 0x6bc0c5817894eb) (w 0x3400386fe94ef 0x45c0d74a798eda 0x4ac00680070232 0x6bc02189f294f7)) (q (w 0x4453c49f38362 0x29ee0088a7a94f3 0x1c00680110e05 0x4cc1194a7d8f06) (w 0x142c1cb85c094ff 0x236619488d89503 0x9a2541c4eb09de 0x28a41664a858316))) (q (q (w 0x2a2621d846e950f 0x2082545c2c90f09 0x8ca546c1b502ca 0xaec1b44a8f822e) (w 0x2a4e48f84ee9523 0x2a562be862f086d 0xcf254bc2f90675 0xd3c2104a9985f2)) (q (w 0xfbc20186e29537 0x2a7e28987ba953b 0x26da550c4330ead 0x5bc25a4aa382de) (w 0x278e28889e2954b 0x2a9e136826b14f5 0x2aa615a82b70821 0x4c00288451501))))) (q (q (q (q (w 0x2aa42174aab8016 0x2ab6209837e9553 0x2abe52881370365 0x2ac61ad83610581) (w 0x1242559c16503f5 0x12462a3854905da 0x14a41cd82b71379 0x15742a949bd8922)) (q (w 0x2a4615b8a90956b 0x6ba4c3c2c3130d 0x5e255bc18d0326 0x10fa55cc1b3008a) (w 0xb6c0124abb8a06 0x961a7807b0842 0x6c203dc48709d5 0xd8c16042db80be))) (q (q (w 0x1ff63fe845a957b 0x254e2ae84b912a5 0xbb62a182ed0929 0xdfa55fc1550941) (w 0x692560c2cd000a 0x8c410345bd8b7a 0x28a4114854a9587 0x12241604ac58916)) (q (w 0x49413e4ac7898a 0x15843bf427b84f6 0x91c116427d8abe 0x10cc40f89509593) (w 0x2b2e1748494903f 0x292a566c2470a95 0x1b0a567c7c1076e 0x832568c6d1076e)))) (q (q (q (w 0x2b4e10e8505013a 0xdaa56ac2c908bd 0x8b256bc2b70576 0xbc40474ad9843a) (w 0x2b7632884d895b7 0x6ba2c3c5870aa5 0x50a56fc1b3008a 0x152c54185470736)) (q (w 0x113c1e685448287 0xe6e15c8453057e 0x111c14d82c50905 0x2b860ee83d08907) (w 0xb02571c34d0eb5 0x76c1e84ae58a4e 0x30605380c095cf 0x302574c06901e9))) (q (q (w 0x1102060c9cd049e 0x9144ff44418552 0x2bae2b0828a93ff 0x1c92484c55d1211) (w 0x156c50747258022 0x24162ae8904941f 0x17c2576c1651331 0x156c45845f18572)) (q (w 0x11d62b484749163 0x25ba563c451158d 0x15a431d496f9176 0x25a62b589688c77) (w 0x120a248c8c30921 0x158c4d344838592 0x30609480c0934f 0x123a49bc55b126d))))))) (q (q (q (q (q (q (w 0x158c505448f8ad2 0x112622488729417 0x2302433c44710cd 0xc03948738ac2) (w 0x134184407180e2 0x1c92039c4ad095e 0x15a41aa47258256 0x23062af8a2a86ab)) (q (w 0x213a19cc55d0671 0x49c50f484f8ac2 0x28ae0058a38943f 0x20ba4a7c55f129d) (w 0x19419f482f8aba 0x29e251cc2c9069e 0x14ac285476d8eda 0x25943964a79872e))) (q (q (w 0x2bbe09989ac8e5b 0x202421d89850599 0x2bc61948368930b 0x502579c43308b9) (w 0x1a2a232c02108ca 0x6340bc4af5869e 0x1c0a57bc1af15be 0xc2257cc00f0026)) (q (w 0x8641174afb8642 0x2bfe228807295fb 0x2c0e2268b01857a 0x4fa582c23f0931) (w 0x13aa583c20d000a 0x22fa584c44f08a2 0x1bc0d94b0b826a 0x4d42484b0d95be)))) (q (q (q (w 0x2c4604d850e961f 0x80c53e81630241 0x45a57ccaf903f2 0x8c2589c00d0256) (w 0x1244f94b15961e 0x11ac5148494962f 0x16842e4823a9633 0x172616488b68b43)) (q (w 0x12bc256804d02e9 0x2c7624385469637 0x2c7e2a3821d045d 0x2c862578a5b09a1) (w 0x2c8e3f084730fd9 0x34592c0111485 0x29ce0e7812b14e6 0x1c00680110c79))) (q (q (w 0x2a1c2374b278fbe 0x2ca60b281ae950f 0x2a0204fc36d013d 0x144c3ed4b2b8402) (w 0x144c5384b2d8fbe 0x1c00680110c7a 0x4408e4b2d965a 0x2cbe2268007001a)) (q (w 0x45a598c1f50e49 0x144c3f74b338022 0x1bcc1fc87bc966b 0x2ce6289875e966f) (w 0xac40c34b3b8eba 0x242259ec2a9054a 0x2cc22b8c9050ae2 0x2d061348b3f84e6))))) (q (q (q (q (w 0x8c25a1cb31045d 0xb9c2a54b45803a 0x7d42944b4785d2 0x10c47a4b498402) (w 0x63c56f4b4b84d2 0x2c840c984ae969b 0x2d463288908969f 0x15524e1c55b1385)) (q (w 0x185c33a83d913c6 0x23b24f1c8331022 0x1ad456648ed8cea 0x2b3606f89f28d6b) (w 0x152a5a9c2c908c1 0x14da5aac5470c26 0x156c22488670772 0x2d6609a8a8696af))) (q (q (w 0x2cba2c3c58709f5 0x2cba5adc547049a 0x175c28d4b5d8486 0x146e1cc8811110e) (w 0x1b1c00680110d65 0x13f25afc6c7000e 0x1c3274335866a 0x13f63e98011001a)) (q (w 0x18c5b0c8351079 0x44003811896c7 0x8bc10f812b16cb 0x2da606386e296cf) (w 0x1ed25b5c0f5107a 0xd741604b6d8866 0x2da60688b6896df 0x29ea5b8c48712fd)))) (q (q (q (w 0x5543ac4b739612 0x1c3884b758e8e 0x206a5bbc00d0022 0x5e40d84b798aca) (w 0x1d625bdc003003a 0x3400a4b7d9532 0x2dde3e08b7696ff 0x3400880070c35)) (q (w 0x445384b818f9e 0x173e2e7825e9707 0x392526ca4d0ab1 0x25425c2c00f0026) (w 0x1a41a04b878aba 0x6ba5c5c2c91713 0x7041454b8d831e 0x2e4603481a4971f))) (q (q (w 0x130a5c9c32f09a1 0x14444e444c3863a 0xaa4e4c555083a 0x15125cac2eb0102) (w 0x1f825cbc453089e 0xcfc19e82c905f2 0x240c3fb87889733 0x240e25c8abe8fef)) (q (w 0x25ba5cdc00b040d 0x2e7615482a70566 0x19f61fc85610cf9 0x95a5cfc2010a19) (w 0x1bd41ed4ba1824a 0x2e8e09a8ab68deb 0x198a5d2c3fb0ba5 0xd344844663838e)))))) (q (q (q (q (q (w 0x17aa5d3c8110ca2 0x147a5d4c3ff07f6 0x12d228fc2150cc6 0xeec4be4663860e) (w 0x2e961ff8ba492fb 0x1476289851d1529 0x2a5623482df1251 0x11725a5c16d1695)) (q (w 0x5c40d8445d8c6a 0xb325d5c8f10c6b 0x2eb6514846f14a2 0x128245ec06b1179) (w 0x15ec5d444a191e6 0x2ec609981b2975f 0x204433a85331271 0xa244be857d1752))) (q (q (w 0x175c408861d1162 0x3342b745339022 0x2ed60db89009767 0x18425dbc3c70a91) (w 0x2b1c2764bb98ac2 0x1ec0c68a82958f 0x12e42508b869507 0x2eee1b284ec8943)) (q (w 0x2ef626283030961 0xdfa5dfc1cd14bd 0x247a5e0c50f072e 0x17c39f4bc393ca) (w 0x2f1609681ae8e7f 0x25ca5e3c55d0ab1 0x9342a44bc98806 0x22242f54bcb8a46)))) (q (q (q (w 0xe4416a85e2979b 0x107c2aa831b0066 0x3ac07480f5083a 0x16542c188590cea) (w 0x100c12e85d10b96 0x184218dc55f018e 0xbac2774391846a 0x6447045cb85e2)) (q (w 0x87c11180bb016e 0x23862b688028ba3 0x18425e7c01d0281 0x27342a54bd18ada) (w 0x2f562468a9297a7 0x27ba5ebc1b713bd 0x24ec3134bd9818e 0x704480493b883e))) (q (q (w 0x2f762df8b9097b7 0x272e2ac85df1395 0x136a5efc32d0581 0xeec20d44db8972) (w 0x23de0aa88f697c3 0x23da5f1c5a50869 0x250c47c4be583da 0x10d428a84fa91f3)) (q (w 0x24a5f3c62d023e 0x2741034be98202 0x2fb601c83dc97d7 0x2fbe2df8069034d) (w 0x2a1a5f8c251176d 0x7642764bf38876 0x2fde0b284b097eb 0x2fe60c481930961))))) (q (q (q (q (w 0x13b427784cb13d1 0x2af61ae8abc93d3 0x28141184bfb93d2 0x2ff614585d71016) (w 0x272a5ffc1f9045d 0x2424ddc56d1376 0x1a45fe4c0180b2 0x19d44dd4c038ada)) (q (w 0x8744de49bb9022 0x10cc27f44918922 0x301e0968af6980b 0x20c253bcadf14ed) (w 0x134511493f927e 0x4b422f4a23895a 0x12241b184ee9813 0x267e11a899e86c7))) (q (q (w 0x1292605c473104d 0x8b2606c3990c8a 0x20f2607c219043e 0x5542e74c1180d2) (w 0x304e05382788b9f 0x174610c85d10455 0x8ba0a1c14309d5 0x144c3784c15848e)) (q (w 0x30661a7881a982f 0x9c460dc27307a1 0x306613e8c18983b 0x306260fc0dd0829) (w 0x22442104c219106 0x2a6a448c1bf069e 0x2a6e14685dd10b2 0x308e0b680d91681)))) (q (w 0x30960f181891681 0x309e4168c230c79 0xd4614c1bf1005 0x1e341db8acf184e) (w 0x30844628c19076e 0x567c27d0216 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220456510832650),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,657604719695413264),(18,7140081699660586134022927570575374),(26,1425454),(46,9187577560622870315190),(56,11678122127),(57,1062978719844090060),(61,1121528814205984944),(79,801725406000603219),(87,116560246309013),(96,616555801939071663091001532552),(134,80273610948643),(137,4206308037359240052776),(139,873790146729820294),(140,873792345753075846),(141,873796743799586950),(142,124804368777350),(143,14905419600110310195234),(144,873793445264703622),(145,873797843311214726),(149,13087703212),(151,161631296618535),(152,161635054714919),(157,100067236438150),(158,126456052433063),(159,126455515504774),(160,126456052375686),(161,616566985905067335888789700780),(162,8670987639222433071242),(168,32342455320772238196957224),(173,14563418203),(174,10994736874783114616842),(175,10994736881380184383498),(181,53199119357155448965939336),(186,837765199746654346),(187,8633918497494601515146),(188,1053944578930204810),(189,1053944579064422538),(193,3166841946426044148032764345832170247262806042),(195,8855495625551522644155),(208,130873009199293903900368938),(227,123616834470152191827386402),(229,19194404878),(248,168229171789875),(249,8523422688884007772335),(253,1085496717980573866),(258,1094477525197996179),(259,837769598330101906),(260,1089973376620331187),(261,1089971177462849682),(262,1089973376486105234),(265,4722803380416374308893),(269,66196252509633430609363084),(286,9150125523854793474088),(304,576493191252230170),(317,12886425756),(318,15033958529),(341,1099011914909565140),(342,14794739153262386675778),(355,1121515068766748853),(357,15436677319),(358,13423403142),(365,96768768688143),(366,9187564044322335940742),(368,1044962122311344322),(374,131957033476281),(384,12175328519691929477130),(388,119860459298954),(389,128656552321162),(397,30226724455986043375861789),(399,1094498968359362743),(409,133603213639863),(410,576524531696025650),(412,202317723664461),(419,1085496168560591049),(421,132506721845329),(426,13577312604388663763017),(427,1585329197751664657),(433,1085494517279621265),(443,1085496716772614289),(447,119860996235410),(448,133055538421906),(451,75264192600716640590872729),(454,436897546729029661),(456,12416188481),(457,133605831155925),(458,133605831188693),(459,133605831123122),(460,3408000),(461,136904567423128),(463,1121529362955043000),(479,8301953677456122576942),(482,1094477526137757862),(487,136354476007576),(488,12215287980),(506,183628039012422),(515,4243215057748501282830),(538,194620672491619),(539,194621209362531),(540,194621209395299),(542,15090724718074006839310),(543,16242229475),(544,16242262243),(548,279807395206457740615961870370),(558,576517933821083686),(562,128106460790951),(570,193521630584924),(571,891425031574052344718624047176),(572,103375628089504463544025158),(573,9187568547375831818456),(576,1121529913046376658),(577,4427691501835755511848),(578,13282196226605859799080),(583,62128917282904),(584,75264561576132711256883379),(585,136355080093896),(586,136355549880520),(588,98967724851246),(592,62129588420650),(601,193521630584920),(606,1711438234930470957),(609,13429734148749317087276),(612,571996610502353175626967859374),(614,131957302050988),(615,136354476007629),(616,131957301805228),(618,109962371137673),(621,13577380161132121882672),(634,576523981134979160),(635,940939013525417476616874319901),(638,128654941454442),(653,2596448044912765043590542414848034),(654,299616854350871959857212489762),(655,19940793260981850140194676532354359330),(658,576523980396781594),(660,134706416484532),(661,136355885252788),(663,132505111232685),(665,2596448040983645332281115260813346),(678,1121520015226888345),(684,3539072),(695,213859441065994),(696,508965587939622960),(697,216058464321546),(698,218257487577098),(699,14315123789751604543522),(700,222655534088202),(701,224854557343754),(702,15089887040847405711394),(703,1896072624640409638),(704,38689795660247138023440432),(705,3514655),(706,3547451),(707,4722888963655587348530),(708,3350793),(709,2269453),(711,1044962122311065775),(714,3514653),(715,3383583),(718,8590147598),(719,3547423),(720,30225506930340933205819426),(721,132505111371949),(722,3187043),(723,198466278277130),(724,3186983),(726,183624683593798),(727,414381199000289294),(728,3350823),(730,219906218295347),(731,4722659243236857823246),(732,2176941006520437751822),(733,576487143736918030),(734,1508732266602610702),(735,3547439),(736,136355885252793),(740,1612355194636263462),(741,132504641470601),(742,70372704010266),(743,3947868970543292301326),(744,6789226077373464780944),(745,14942313105852063088706),(746,80273610948675),(751,3547457),(752,7302553858654636807934968194465862),(753,30226244885683271100547082),(754,3285347),(755,3285353),(756,6510313560),(757,15052993570294320398402),(758,80273610948709),(759,1121502421899804825),(760,1121529364297220297),(762,136901479940249),(763,1585337444088807453),(764,1508763056686546982),(765,132506990280809),(766,3514703),(767,3187027),(770,3383639),(771,1950160352067461168),(773,3514711),(775,75264524642109967362801817),(776,8590467128),(777,134706416525492),(779,3514715),(781,1035908187906162790),(785,70375724343394),(786,1089951383434608754),(788,1080944184179867760),(789,702641815480746012),(792,1585337445699559504),(793,131957033582792),(794,1058442681200525451),(795,7627077366491404415415201427030088),(797,1657386792460812385),(798,1116972981198831736),(800,9187568545176003158217),(801,3383659),(802,3416427),(803,616566986015765833424005963970),(805,43985431379982),(807,1053922586415644778),(809,1666398390298755122),(810,3022976),(811,1504264404861722698),(812,6510305368),(814,102266997932188),(815,3416435),(816,3449203),(817,1058470171944239243),(818,15705358563),(820,38690090862204860297248824),(821,175926222979120),(822,70376328274008),(824,132506721296433),(825,1544791853705740358),(827,576510785586020422),(828,8412710713539151020189),(829,134156727763125),(830,522467590057500701),(831,1080993118353596618),(832,837771247731761298),(833,1121528814205984976),(834,3506289),(835,13023977838920633810992),(839,1950108670390321181),(840,1540294300586934342),(857,83572682735750),(858,75264561540083570320007348),(874,1504313883556110433),(875,544998782736539704),(880,14942407690241203339330),(890,3394610777814538207258),(891,19193348113),(893,100065357152390),(895,837749804301860922),(897,864771402066083904),(899,70374851321870),(900,70375925571613),(902,981864992377716826),(904,1008886590141939808),(906,101167351095335),(908,576519583088468048),(910,21476352065),(912,126455515504777),(914,125356406628524),(916,481935743770664974),(918,837765196792938522),(921,9187523502581115920545),(922,136904768422069),(923,614091710584585833374241325254),(924,1094503917571096746),(925,132506721845421),(926,132506721984685),(927,96768767647759),(928,1558304301117038618),(930,1585337444088905745),(950,102266662387770),(973,1558304301049856026),(1018,8264925050529462878257),(1019,8855301942176215605295),(1020,1504264404458881094),(1021,196819561537634),(1022,1508763056686776390),(1023,157788509052984),(1024,9150621011627119288416),(1025,8590467120),(1026,3449209),(1027,544999332492353592),(1028,1094503917638443206),(1029,3383599),(1030,13872496542763753201752),(1031,576514084523163665),(1032,3383424),(1033,1080959577744744497),(1034,1121530462130938039),(1035,576527280542253112),(1036,2891904),(1037,70375254458448),(1038,3481959),(1039,4722884455657577693222),(1040,8633913992245169733770),(1041,12281389107),(1042,3023183),(1043,576522881690370096),(1044,4787213233618450788608549353701516),(1045,1058448728514674830),(1046,101167352111239),(1047,34156102367665457033764878),(1048,11806492730053185962031),(1049,3506304),(1050,2351232),(1051,1121529912375042229),(1052,13208693013371295645766),(1053,15839617219),(1054,157236270161934),(1055,1441218408795873321),(1056,11142315338119512449038),(1057,911162559004888571988586995760),(1058,8965991420966902775942),(1059,13577348635934796931113),(1060,57495885390120745179905880672369655842),(1061,1085496714558021771),(1062,1585320401054597185),(1063,292766414593671194),(1064,725165861937872960),(1065,1121523865665077401),(1066,9187491964736656015496),(1067,3121505),(1068,3514721),(1069,2892097),(1070,3481935),(1071,70374113460238),(1072,707150362641645626),(1073,38689795678274731679236166),(1074,38689205310399632647012378),(1075,299615645683329272013247643682),(1076,3416379),(1077,32438411804686),(1078,4722852930459380703261),(1079,7121280983149728497820),(1080,58337533809458976226771097),(1081,1711543786435780661),(1082,3440768),(1083,1040432131049119914),(1084,3481903),(1085,3449175),(1086,188571210792974),(1087,792729753295634571),(1088,127005875388591),(1089,136354475720793),(1090,13208413754460270772294),(1091,3416445),(1092,1842008535437951003),(1093,3689758688492523159586),(1094,14315123807345938333762),(1095,133606032556210),(1096,4722803380416374235153),(1097,1058448728581857446),(1098,1062978718233223343),(1099,1094504467595583658),(1100,3383631),(1101,2892111),(1102,194069171585038),(1103,3416411),(1104,16644571265),(1105,16644833409),(1106,136355549806721),(1107,136354475802753),(1108,2842752),(1109,1044962120432017583),(1110,16107372673),(1111,1040432130981970062),(1112,175929981149237),(1113,1089990969476669504),(1114,15503745190),(1115,13208413754460270542886),(1116,8634085096041432768608),(1117,16309330130),(1118,842269899086766219),(1119,9150670557827942875312),(1120,193520556744784),(1121,16711983288),(1122,102816686727315),(1123,132505715417264),(1124,3481969),(1125,224854557343759),(1126,15772237997),(1127,131957301846188),(1128,1414189110826229786),(1129,11806492703664302841873),(1130,6494024117452704669832),(1131,55497419007053436558229601451265015874),(1132,130307833077932),(1133,117269494144196338226946082),(1134,1824007881293578267),(1135,30225580694794831592177674),(1136,6510092336),(1137,30226503171627699851771914),(1138,9150422825756194070571),(1139,8412728729037172129949),(1140,122105197422654854925770786),(1141,129207783759915),(1142,226515301171316),(1143,8892393616199057277072),(1144,129207784038539),(1145,3481963),(1146,11745468558),(1147,576519580135342127),(1148,1085497268072161446),(1149,132505110683753),(1150,1085496717980950733),(1151,108208048433055081740124230),(1152,532528),(1153,13355951674954057474095),(1154,208914793455708),(1155,576519582350270546),(1156,1657386792460615728),(1157,3449191),(1158,1085489020191482032),(1159,9187505493132019597506),(1160,616567288431679170618536394952),(1161,864792845495984280),(1162,75264635363109006095352008),(1163,1914089222441615402),(1164,16108069073),(1165,1035928531555958918),(1166,106115020226720),(1167,8892357587952331268290),(1168,1121529363693240532),(1169,133603213631654),(1170,1094477526070542490),(1171,106115221528736),(1172,1044962122311205058),(1173,102816485294234),(1174,28723388481),(1175,172629432950834),(1176,101167352160403),(1177,2842911),(1178,32438948675598),(1179,66528171720760),(1180,70375254491224),(1181,4722803382616403951633),(1182,70376328355932),(1183,576522879072927791),(1184,1094498968963268755),(1185,127007620407462),(1186,1099011915513651410),(1187,21475369016),(1188,1630365194696540234),(1189,1121528813870252208),(1190,238052857880624),(1191,59380138115101),(1192,3473536),(1193,62129588469840),(1194,576522881891696688),(1195,8412728726838417309849),(1196,132502963167313),(1197,132505110650929),(1198,1558304301117038621),(1199,62871522110311706454532236),(1200,100065222598737),(1201,13872784779737511657560),(1202,8590319642),(1203,1099011914909311159),(1204,508965587134193681),(1205,792729752825897095),(1206,2744448),(1207,1117026313418997970),(1208,70373710807054),(1209,70375254491216),(1210,1121529913046130869),(1211,134156727894197),(1212,1657386792527921249),(1213,61057026490673648194666635),(1214,1585337445699559497),(1215,1044962122311057582),(1216,121504625598552),(1217,188023401283666),(1218,1094503917638443208),(1219,127558851780679),(1220,70372703944730),(1221,1085463728873414798),(1222,8590884972),(1223,70375254458397),(1224,8590819420),(1225,70376529690716),(1226,1067482319471329453),(1227,73450914551760238665105602),(1228,1085463729074946190),(1229,1085463728604979342),(1230,12349530151),(1231,194076218490945),(1232,2454419176951112886143465881403426),(1233,136901546549337),(1234,1630361895557619754),(1235,544999334170386520),(1236,576527279736946744),(1237,1085496168627699916),(1238,1089973376687325330),(1239,70374851321873),(1240,74962256293719262832951494),(1241,172629432950826),(1242,1121530463808970968),(1243,1058470171877130378),(1244,119305602343004),(1245,1121466682469744705),(1246,75264561576132711256883380),(1247,508960090112999438),(1248,12953501853),(1249,8121114716),(1250,8966198612941531087050),(1251,1441288784452689985),(1252,114860940492715133997162588),(1253,9187577497391689596993),(1254,9187505488733100589209),(1255,129207784284330),(1256,9187573055923462799573),(1257,30226244885682721344733194),(1258,190221619183645),(1259,9150679551831715512498),(1260,127005942538375),(1261,195167743393802),(1262,70374113493006),(1263,70373106712624),(1264,73450582456301174027010182),(1265,8965919330931432972314),(1266,9187573055923462873301),(1267,16645005524),(1268,616566985757421333402327842989),(1269,12953542838),(1270,132506990543021),(1271,8590147601),(1272,1878051077896093722),(1273,7158129430352400441490),(1274,3689758688492523151394),(1275,3911169165218671771658),(1276,157234122432529),(1277,11142342353119804006414),(1278,8855306451275415290000),(1279,106115288629401),(1280,157236269916174),(1281,70375657046030),(1282,1360178899908419598),(1283,1950150451093954574),(1284,102816619479187),(1285,113652604392412726822567977),(1286,1666395641519816795),(1287,208915330392156),(1288,1085473625417711761),(1289,74962366992199753001500882),(1290,132506990485680),(1291,1094504467595583690),(1292,15090940898555118239778),(1293,100957481266341228285886534),(1294,1080966175620202523),(1295,9150670557827942441133),(1296,1121523865061171353),(1297,8707921672960638042283),(1298,183632065593358),(1299,1008921229120831632),(1300,127008761258150),(1301,8929066404873044705419),(1302,30226244885683271100547087),(1303,133053122240658),(1304,8929066404872709161106),(1305,7748434238013682426003),(1306,8966135548799832473746),(1307,9187564043226314383554),(1308,1504258906900520977),(1309,826975986577288458441941598242),(1310,576524531696156754),(1311,16443654356),(1312,127005942538415),(1313,7158124910807975280774),(1314,1085495065357689003),(1315,8523413684433464967302),(1316,6862837375892594237487),(1317,15369437304),(1318,576487143736950822),(1319,131957167767722),(1320,127008760782983),(1321,1878064273109434418),(1322,1121528813870399654),(1323,13651113095330943262770),(1324,1121528814205796553),(1325,129207784546474),(1326,183625354706958),(1327,13577380161131920097297),(1328,1008892084880891931),(1329,1008885488952279121),(1330,129207784399021),(1331,1657386792527921232),(1332,1504264404458881038),(1333,29058351118),(1334,164381417816074),(1335,8929021365024385925136),(1336,1089970077414080626),(1337,8412584591307564245134),(1338,564559297937638673671957897362),(1339,1053944579198673062),(1340,1117026313418735794),(1341,1026919682899566764),(1342,105565197271104),(1343,100617260753031),(1344,1117026313418776754),(1345,75264524655624065786445995),(1346,102816283992218),(1347,127008760971398),(1348,1094503917571063974),(1349,126456722677824),(1350,6862977020473640075402),(1351,7158160957197448724614),(1352,123159598211216),(1353,72846340947976033335263408),(1354,1044962122311278786),(1355,1504261105521393734),(1356,1504261105521393678),(1357,38689205292370938338607121),(1358,119857237205085),(1359,1089990964712218714),(1360,1035927977571737699),(1361,8670987648018593210506),(1362,1058470170803527855),(1363,1026926830463353007),(1364,68010121106630910653235356),(1365,9150679559526753443987),(1366,123709286932626),(1367,1040455770549117063),(1368,8412728724089973784721),(1369,1085496717980590253),(1370,208914994831468),(1371,130303873360038),(1372,70729023428980979902275750),(1373,134705611301043),(1374,8892357580805304238225),(1375,13355929156955920621615),(1376,981901281160921287),(1377,6863017556719449718930),(1378,75264155684704996470218931),(1379,596758131924678838390158278832),(1380,1121502422369714342),(1381,136355549880529),(1382,66195846802871445708161179),(1383,5030592236878553368038692671463441),(1384,136354475475033),(1385,134704335896755),(1386,196819561537574),(1387,131955691233424),(1388,1103483076057931942),(1389,70427603743407104456769676),(1390,15200693639618629533776),(1391,96768768655499),(1392,1085473625283657905),(1393,131953609941073),(1394,75264672202539662455619765),(1395,869294795721678993),(1396,19193520154),(1397,21475369008),(1398,1085496714558021774),(1399,8929061901823173083271),(1400,1067476271016509584),(1401,13208386729564038815782),(1402,702640713217220636),(1403,8744810635517526139046),(1404,601696894284350887331099623488),(1405,119860794843274),(1406,12349530293),(1407,1058471821681836236),(1408,129207986045146),(1409,15772459226),(1410,7121276478999942758446),(1411,73148498426727470214791335),(1412,16175112368),(1413,614091105974070521880817033383),(1414,792729752825888902),(1415,75264635363083714307678375),(1416,1094498966211616915),(1417,8412526040113690591366),(1418,9187577558970179969199),(1419,7158129430351393734795),(1420,1117024664487215270),(1421,8707921672960638042284),(1422,1121530463808970936),(1423,1121523862913605813),(1424,1080993118353195178),(1425,9150639029324163661929),(1426,564559297458000805906732892294),(1427,136351522848888),(1428,1058442681200779430),(1429,9150679559526753444023),(1430,1117025760575848565),(1431,15235186860),(1432,1026923531660058796),(1433,68915929865476964399267974),(1434,1090003059340124272),(1435,1117012564825276509),(1436,136351656616051),(1437,136355683680373),(1438,131957167513787),(1439,1026923531660058781),(1440,8412557571358597554330),(1441,1026923531727200428),(1442,101167351849095),(1443,136903225057464),(1444,1103498469489172659),(1445,842270998598623371),(1446,96218878623883),(1447,1080993118353236138),(1448,1855545176064917552),(1449,196819494387750),(1450,1121529363692978356),(1451,62476170260689333168981113226119151650),(1452,1040455771018879110),(1453,9187577554575019221164),(1454,1121521114201645228),(1455,12081004696),(1456,70374851567630),(1457,70374851567633),(1458,8412589094906856038538),(1459,8412539554211443335306),(1460,119857236893723),(1461,1288149350664855566),(1462,8486484121854260568154),(1463,72846193301957052722593937),(1464,9187564043226314096814),(1465,1085466478055383212),(1466,1053944579600277547),(1467,123157383315552),(1468,66526963761232),(1469,70729023428980979902242951),(1470,12323478983612450865166),(1471,68915413320599808318160912),(1472,126455918198886),(1473,1089996466230231154),(1474,119859855179931),(1475,3473521),(1476,183623408468015),(1477,183625354657839),(1478,96218878656678),(1479,1441222257086570543),(1480,166029477404710),(1481,131957301543053),(1482,114908562792582),(1483,16711983320),(1484,12323479010000729931790),(1485,837769598330101899),(1486,16644989123),(1487,1099011913835569335),(1488,1116998273120706712),(1489,1067480117562171565),(1490,14942313113000029519938),(1491,576522881891835952),(1492,15052993577442286829634),(1493,1058470169058599051),(1494,127008760971407),(1495,30226724577590381214187530),(1496,824255500577259655),(1497,1751936542890541083),(1498,1450049),(1499,1121530462734844057),(1500,532536),(1501,1085497267669303441),(1502,1085496717511073962),(1503,13577380161131920236561),(1504,1094498968896159890),(1505,616567590700032066023480500418),(1506,96768768688167),(1507,3539057),(1508,70375254392861),(1509,1121529912375124149),(1510,247613398103517356857359613979),(1511,126456052375695),(1512,6510092344),(1513,75264192587193745604542617),(1514,616566985757479882396976824496),(1515,97315369525304),(1516,70372703838225),(1517,7583834159),(1518,238047489024038),(1519,8744783633163631526082),(1520,106390195037559124419805257),(1521,213862125977699),(1522,806214709224628271),(1523,549957784193497929607120731413282958934050),(1524,62871263855890825760325768),(1525,950361788171845811),(1526,12765556771654822125579),(1527,238047421874214),(1528,1121530462734917785),(1529,1094503917570801798),(1530,1085497266528444561),(1531,1062978718233125037),(1532,129206173704365),(1533,616566985757421325704538464401),(1534,55617339787100409385312270),(1535,133603012305077),(1536,62870636653085369849487502),(1537,6789226031187600212015),(1538,13651108587333000773682),(1539,8744810635517526138919),(1540,1612380482799722566),(1541,4722911480553876881456),(1542,576519582752784426),(1543,12282405030),(1544,157236270161967),(1545,7084387488403696066709),(1546,136902151168178),(1547,1089956879851757596),(1549,102816552485021),(1550,12550848669),(1551,123157852954779),(1553,8412557571358933098635),(1554,4624864815131700815233228263866512),(1556,70373106638865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084367,get4 s2084367 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084367 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a8c4168c230029 0x2d040c68b42802b 0xd0c1a686a909da 0x37435188190842) (w 0x231400a4c19882a 0x105406e8c24802b 0x1a8c0858c19002a 0x2b3c35683b70d26)) (q (w 0x87c12a401584fa 0x1f6a567c01504ab 0x4ac5978a431556 0x19a2521cb670dae) (w 0x248c0b08b2d069e 0x5b45214669835e 0x4cc1348273035a 0x307c11a86690452))) (q (q (w 0x29c40e987ee835b 0x9a2334ca091246 0x8a409981a910c2 0xd5c28983ef0cd2) (w 0x201442c853b083a 0x6dc14685d90bba 0x6b60d6823504b2 0x6b401a81bf1535)) (q (w 0x6b6085823504fa 0x44003800d151d 0x6b21abcb310256 0x9cc59341ad876e) (w 0x29f20d6c10b035a 0x90408581ad04e6 0x42a0d6c015159e 0x6b4351835704e6)))) (q (q (q (w 0x5600a8acf0482 0x9f41db898f0db1 0x9a40c58280835b 0x3dc0d6875e8a77) (w 0xedc4c741ad802a 0x15e2334c78d0dba 0x1a4504c0f5018a 0x8dc313811f0b3e)) (q (w 0x84c20e81bb0372 0x1d2c36c8403071a 0x290e1db87530df2 0x34e2ba859101a5) (w 0x1b8a2baca430ebd 0x2cc4134865901c2 0x5b403581b103a2 0x18922c8c6e90c56))) (q (q (w 0x23d2521c3c515be 0x804538862500d6 0x259c3124a718a76 0x5bc0b682250cca) (w 0x259e53881f504d2 0x17c11782670361 0x4d44b380c301ea 0x167c4438a0f1486)) (q (w 0x10740db86270c3e 0x9f42c88403071a 0x99e1db882d118a 0x1ac0d881d11685) (w 0x99c3ef863d02da 0x14ca133c8c5105a 0x1bc40be86d70472 0x9f411782011662))))) (q (q (q (q (w 0x1ba436986e70dbe 0xedc13e898f076e 0x25f41a4889c8a67 0x221c4394591858a) (w 0x189c30f823d0bbe 0x84c20e81bb0372 0x1bcc2018035071a 0x6e4439823c871b)) (q (w 0x18442eb86750376 0xd413e88111202 0x14cc379840304ce 0x9f40d6866901ee) (w 0x1bc20d6c01501ee 0x84c29d8201126e 0x19c1a48bae84cf 0x3d44cf841d0842))) (q (q (w 0x95412082670186 0x1ffc36f86e70da6 0xedc11a827d0426 0x84c4c786dc8427) (w 0x1e32109c3b704fa 0x6b411a82130c22 0x5613e801501ee 0x6b6138827316ed)) (q (w 0xa2c18e81851341 0x175c45886750aa6 0x42c00a81ac8427 0x1f1c2fd8536835b) (w 0x101425b8b570426 0x15542a98239036e 0x19d44a388b10516 0x144c40885d70cce)))) (q (q (q (w 0x9f411782010f92 0x1b943c9870f0f7e 0x1dfc13e83910efe 0x6b407b87510427) (w 0x272200ac0150f96 0x165c30e8599110e 0x9562c1892c835b 0x4b40cf81b30069)) (q (w 0xa320cfc1b700be 0x230c59f42678392 0x1016124822f0492 0xd22fdcc1d002a) (w 0x21cc474461f91ea 0x156440188870bbe 0x100c4dd46698732 0x17244ec6d90daf))) (q (q (w 0x2272282c5050a0e 0x259e2fd801504fa 0x267e0cb818f00f5 0x230c09a898b0921) (w 0x272612483329343 0xe8408d80270179 0x23142a48b490566 0x92411742b38492)) (q (w 0x5b44d081b49487 0x20b431589a180d6 0x69a538c249118a 0x34c547c12d0076) (w 0xd403480f50462 0x15642c185bf14e2 0x100c36f86d31066 0x42c20a83d51376)))))) (q (q (q (q (q (w 0x2724124827d04b2 0x77c5fd49c99486 0x17ec4e4896694e3 0xec42f14967802a) (w 0x259c3a449c9868a 0x54202810a9537 0x26e41594aab9536 0x24e41a489c88567)) (q (w 0x1e04159803112e6 0x1b7420187790e02 0x2aac124822f01ee 0x5413e89671536) (w 0x42a4b3c7510567 0x126c27d45fb8bf6 0x23a40af82150aa6 0x3140d385790b66))) (q (q (w 0x8c44a380f5025a 0x160c2df86610372 0x21d440185d70cea 0x1a440888330ab2) (w 0x1e4c38787bf04b2 0x57e10087c903da 0xd441689a10e21 0x924462820102be)) (q (w 0x92413e815f845e 0x17ec3bf80f70dca 0x564b380150566 0x187436c89610bed) (w 0xedc35642b39022 0x18c22d9c745083a 0x16cc20186f315ea 0x24e22fbc8190b67)))) (q (q (q (w 0x3e415945fb876e 0x1d162af82b38202 0x17da4b3c2f10055 0xd3435445f79146) (w 0x9b459849a1869e 0x2726112800c9373 0x9144dcc8c31371 0x2aae1d4833e9537)) (q (w 0x2b3e419881b0bfa 0x1d141228a9b045d 0xdd44ea4a9b802a 0x3e454d85f6967f) (w 0x184a2fbc0150202 0x9ac5bb4a9b844a 0x17dc60cc26d175f 0x9b45a14015802a))) (q (q (w 0x307e03480348bef 0x234a5a1c8c31685 0x308e4088c218bae 0x6c2612c55d0f8d) (w 0x30ae0b08c2783a2 0x7ea56dcb4715b5 0x6ec0984c2d82d2 0xec5c581a3034e)) (q (w 0x17ac06985b1007a 0xfec1ff834901ea 0x206c2c185fd0b7e 0x1a441985591272) (w 0x4ac0068b648b63 0x185c1d383d896cb 0x4400680e2985f 0x30c60e0875a81c7))))) (q (q (q (q (w 0x2532619c1df0e49 0x23744744c35837e 0x30de120835691bb 0x30be49c8c2f1065) (w 0x2e0a61bcc37045d 0xea42104b838fb6 0x2d942574c39867e 0x95407a4c3b965e)) (q (w 0xff421e85ea84ab 0x206c49c859f068a 0x1a412a4c3d8ab2 0x268c2104c3f8186) (w 0x1774464885909be 0x7041a6828b0bb6 0x8b608b822c8bb7 0x2b3a4d1c007001a))) (q (q (w 0xcfa620c789069a 0x1a1c23a4c4380d2 0x6b407a4687869a 0x1a1e0e08686988b) (w 0x311e37780c90f71 0x20c623a885b1061 0x216e3928b6504d1 0x38e5b280e304d1)) (q (w 0x312620083fd0bd5 0x8c2625c0c912c9 0xd142e94a07940e 0x30de5988c36989b) (w 0x313e34981bf1201 0x31460348961159d 0x952629cc4f0069 0x1d1c36c8069018e)))) (q (q (q (w 0x1d4407b8255806a 0x2b3a629c01518a6 0x1d2262ac34f00ca 0x281c2ac4c5398a6) (w 0x315e1a78ace940f 0x5401a8c550d29 0x30f41d885ea98ab 0x3141a483450af6)) (q (w 0x1d8c37e872d159e 0x31601a80690ed6 0x213420e83491891 0x10f62c18859087a) (w 0x1b6a396c12d15a9 0x315407b80c5818a 0x7b42e64c3d802a 0x1a41248bfc98ab))) (q (q (w 0xd245e680f498b3 0x2b3c2c183fb07fe 0x1ea4ddc8331376 0x1a844dd4af195e2) (w 0x6fc5e6c6990d1a 0x26ea62cc06918b2 0x31c36f86e70da6 0x1a4419858301ea)) (q (w 0xd462c80f718b7 0x281a61ecc3d18a6 0x167262cc69f037e 0x3dc372859d818e) (w 0xd40348c5918bb 0x30f43b48c530492 0x67441e4c3d802a 0x20cc48089890b06))))))) (q (q (q (q (q (q (w 0x167c5044c5381a2 0x224644886949413 0x312420e8a090c4d 0xa2411b88e90afa) (w 0x177414581b90376 0x224407b86db087a 0x1dac1db80690b22 0x15f63bb86fd0ec6)) (q (w 0x8dc07a8bb311b5 0x22462ac86110b3e 0x1a6434686a10d5a 0x15f40348803037e) (w 0x282600a8035187a 0xa2411e821104b9 0x16642cb88690bae 0x97637980c701ea))) (q (q (w 0x1b7c37386d31121 0x15642cf80f5018e 0x112c223853698b3 0x1a462c825c98bf) (w 0x3dc40181b90376 0x5401a857d1412 0x317434f425d987a 0x1da40348803037e)) (q (w 0x9f400a803504ba 0x1dfc62b869684bb 0x3dc2ce86dc8afb 0x1d8401a80690afa) (w 0x97613e801504ba 0x15f609682350461 0x21e42eb81a5051a 0x152a146c59b0b2e)))) (q (q (q (w 0x15b45fe4a09890e 0x11a25fec061037e 0x2cba61ec2a90546 0x77c6004c57849e) (w 0xf244c286129803 0x31662438b1d0a96 0x2fc05b839d015d 0x38e39280e2873b)) (q (w 0x216a62ec2730019 0x216e46180dd04e6 0x165c07a803b01a5 0x15b42db828b0bae) (w 0x216e138885a8b6f 0x216e42d821f1835 0x1be43a588830b61 0xd412c856d0ea6))) (q (q (w 0x105442d80e707aa 0x216e1db89368b63 0x9cc5988b090fad 0x8bc60181b70382) (w 0x31861a18ace9837 0xedc5958b2d100d 0x8d41398b27165e 0x101413880351836)) (q (w 0x445bf45b18b62 0x15b444e4807800e 0x874392489d8b62 0xd42b685749657) (w 0xe722bac89d0b62 0xe7611782310032 0x227650a8a2709d9 0x2dfe3778c6109d9))))) (q (q (q (q (w 0x65c0c7856d0dae 0x7d42b682810bb6 0xd41248069045e 0xd2140c5750b62) (w 0x313433446d7987e 0x100c1da83b1159e 0x1f7439386f3071a 0x1a42b685330f5a)) (q (w 0x16c42ba8281006a 0x1772140c56d0722 0xebc05f438d887a 0xa45728548887b) (w 0x1d1a060c0c1139a 0x12342a5453381a2 0xa2a2bac9cd0582 0x16c62b685df1862))) (q (q (w 0x2541a1843d1099 0x11c414443d804e 0x19a604a80910052 0xebc0278081017d) (w 0x2d1c1b3884d0642 0x10f409086690686 0x62c05485b10c4e 0x1640788197031e)) (q (w 0x273401480be887b 0x2fea2d8c40b0cf2 0x3c421e818f0152 0x10f602c84150b62) (w 0x63c33c8adb0a95 0x1d410d80f1139a 0x10f4002800b0146 0x213221ec059082a)))) (q (q (q (w 0x226442c833f0752 0x2542eb85dd0686 0x3c40c780b10512 0x2c611a80590ada) (w 0x1f5438f87a51375 0x19a62b685b18ee6 0xfa4204883114e2 0x15b421e82350162)) (q (w 0xd43aa841500d2 0x3c00986fa8163 0x304c078443d8012 0x30606082789053) (w 0x1a1a418c82900b6 0x15d42a5866908e2 0xfa42058409139a 0x19a6034856d1062))) (q (q (w 0x2c4334824f07a1 0x97462787550dae 0xa0421e8415006a 0x10f605480ba8163) (w 0x92446189cd0aea 0x1a1e0f184ec8cd3 0x30612488c30181 0x102436bc0a901e1)) (q (w 0x20c605380b68813 0x3d24d1c7251345 0xa362b680c3051a 0x15b433487f7140d) (w 0x2ff45e686948cd3 0x92401a80690ada 0x9c5a2808a94e3 0x35c1468121036e)))))) (q (q (q (q (q (w 0x16c2146c05901b6 0x10240c785db17f6 0x924461856d051a 0xa3602c803500d2) (w 0x1c143cc89bb0dfd 0x2400780130532 0xa6601a80690ada 0xa3614c828d14e1)) (q (w 0x8c400380191061 0xd403486688b63 0x8b2334c2490532 0x36c06b822d8236) (w 0x1a1c3fb8c028e0b 0x102c414832f0656 0x16c438280350cd2 0x92414c88c3051a))) (q (q (w 0x16c20588288657 0x16c4382832b0182 0x9244618299051a 0xa0412e80b1082a) (w 0x2c414082548163 0x9565fe86948183 0x1a2c06384031889 0xd4034825517fa)) (q (w 0xb7411842558ada 0x230c5fd83c10a96 0x8744e5428d8492 0x6dc146876d045e) (w 0x100c2ed8c030ee6 0xa6401a856d0db6 0xd412a8c5b0492 0x9241ce82490ada)))) (q (q (q (w 0xa0412e80b10182 0x1a42b688908163 0x1be43a5875f11c2 0x30601a87470ea6) (w 0x2ea212ac8e50fd9 0xe34145428d9112 0x15b403483b70b6e 0xa6637e87630ed6)) (q (w 0x3d41188a8f0af1 0x14da16ec5bf0b3e 0x13bc2e98471071e 0x10744268343068a) (w 0x23a416e86270cde 0x16441db8235046e 0xb760db856d00d2 0x216429e89591099))) (q (q (w 0xa242ec85dd100a 0x6dc0e0877305ba 0x1dac3bb83b70532 0xf542b686fd0ec6) (w 0x3d414688728533 0x160c2ef8675047a 0x156440886110692 0x1eb42b68acf125a)) (q (w 0x6e403487270fba 0xa6447080350376 0xa741a0423d806a 0x96c08888910536) (w 0x8d41178c5f03da 0x18442fe85850cce 0x15b449685591022 0x8f44708069076e))))) (q (q (q (q (w 0x2c406084150532 0x281a058c0350502 0x1a42ac80c18c0e 0xa060588750847b) (w 0x1a7c202815f0dc9 0x9f401a82491852 0x57e05887cb0502 0x2e2c46d85a90261)) (q (w 0xec01e88b1034e 0x1c3c3df80e701a6 0x1a41ea82590f26 0x8f410980350376) (w 0x177c2df875101ea 0x20cc2ac85830bfa 0x159c01a841500d2 0x8ba069c0b102be))) (q (q (w 0x158462940e78482 0x57e0db82848263 0x21cc2a988f70985 0x19342bb82150422) (w 0x19d414480f51766 0x6e40dd85830bbe 0x20cc2ac881117b6 0x1c3c3df827d047a)) (q (w 0x1da43a880690f26 0x2c601a80b101a6 0x23dc069c715034d 0x6e62ac85bf02aa) (w 0x183a069c0d304b5 0xb2444241bb85c2 0x8f61a48be08427 0x93c140c5230a91)))) (q (q (q (w 0xa361db853c850b 0x152201bc0370af1 0x443154299844a 0x10f216ec00d000e) (w 0xd2440d432b8782 0x44314432f876a 0x3c21c6c00d000e 0x2bf21cec279032a)) (q (w 0x288c25744058482 0x142c04e8680887b 0x2fac28544c38a12 0x148c58e456d8a12) (w 0x6ee24381ba8b23 0x241c20d834511c5 0x2c43a4423d847a 0xbcc1f483e68837))) (q (q (w 0xe1e17083868b53 0x1cda2d8c36d07cd 0x169c24245b7856a 0x116c17e8349028e) (w 0xb245c58a5d103e 0x254440e885d0866 0x1de438084d3028f 0x1cbc034852d0efe)) (q (w 0xd3452e44858162 0x254442e84850f12 0x2c4397877f00d2 0x169e034872e890b) (w 0x1e1c0dc83330ec1 0x12143c585a70e5e 0x1e1c3c2841b0492 0xdc42f144858162)))))))) (q (q (q (q (q (q (q (w 0xbf417b83490bb3 0xedc5c58a5d075a 0x21ec4a8885d0592 0x1e042edc06910ea) (w 0x177639787790e02 0x1d8428889630371 0xeb41b6831f0a12 0x204443a866710f6)) (q (w 0x1e2c2d383b70592 0x106c332877f0bba 0x1cbc3c384850f1a 0x29f2242c0b10f0a) (w 0x13144e68575058e 0xd342568789098e 0x1e0c5c5833f05e6 0x1dfc4b682c90ef6))) (q (q (w 0x2c420d872f0492 0x2c424287850b4e 0xc40a24575887e 0x17ac263857b186e) (w 0xd241b884ad0f12 0xeb4179834d068a 0x217443d8b8b067e 0x1e043c1895110ea)) (q (w 0xb2439787790e02 0x1e1439783b700d2 0x15d43c6843f0f16 0x2c4242841b0efe) (w 0x15d60fc80e686e3 0xd343c4837714fa 0x28e452e86970686 0x1e14397895110ba)))) (q (q (q (w 0x12141b880690efe 0x9f4058872f0836 0x69c24e8a6886e3 0x4b42df885d12f2) (w 0x2544328878908e2 0x6ec1c38a870ab2 0x1dec39784411022 0x140c11744858f0e)) (q (w 0xdc43bd8b1d0376 0x169e058841b0492 0x1dec1c3847112a5 0xbdc2414387869a) (w 0x29a419f88c10c76 0x190c2fe88590ca2 0x20bc48181bd0c92 0x59c4e441bd869a))) (q (q (w 0x118c070854704d2 0x80446283c50e06 0xe1c21881bd0ec2 0x1a424285a70f12) (w 0x1cbc3bf8783082a 0xdc412489d90a5a 0x9f405887870836 0x2c741128c58837b)) (q (w 0x1cbc0348c410492 0xdc405881bd0efe 0x2de20dec27d0836 0x52c0a84387876e) (w 0x4b403481a7034a 0x145429e847108d6 0x156440b86670b7e 0x1e043c584411022))))) (q (q (q (q (w 0x11aa0a8c7870ef2 0x14f428584710452 0x204440b86670a22 0xd345bc43c5846a) (w 0x11a417280be8907 0x11c4170c2e11252 0x1e2c22085130a6e 0x38413442e58ef6)) (q (w 0x80446287030316 0x2ffc53e81b90ec2 0x276420a806905ca 0xedc1b8841b04ba) (w 0x1e3440886670efe 0x1e1c0de88a70e5e 0x55c11e42e58162 0xedc17c83ef094a))) (q (q (w 0xe6432288110c3a 0x2afc338878882af 0x2a1211ec9031082 0x1d841008b9f07c6) (w 0x55c3be8069047a 0xf1428884710862 0x54440b853d14fa 0x16fc17282350482)) (q (w 0xe642ac86670c8a 0x1c043c083b71022 0x229c1b8841b0efe 0x1e1c39781bd0f1a) (w 0xbfc1ee41518162 0x10c41704157819e 0x11c411781ed09f6 0x199c33085130a6e)))) (q (q (q (w 0x1dec12e881110ea 0x1e341db878b114e 0xdc4058877f037a 0x8d449b423d8836) (w 0x1dfc1db823d04bb 0x6f4058878b0f1a 0x143c101811a847b 0x53c39c83e1060e)) (q (w 0x16fc20a8069034e 0x229c3bd872f0ab2 0x2a1c09680b1037a 0x8f421d841b13b2) (w 0xedc1e2837102a2 0x1e34453841b0efe 0x8f421d80b1037a 0x2d92058c15106e2))) (q (q (w 0x176c3af41518312 0x1d5c3a986f90e96 0x6f63a8875d0eb2 0x10cc4818069028d) (w 0x1d1c37c874b0eb2 0x1d7429683990c8a 0x28fa0a3c757037a 0x8f651085470782)) (q (w 0x242c3ac84330ff5 0x11c43ae875710ea 0x100c2aa423d847a 0x8f43af86d90a26) (w 0x51c13788110cea 0x51e3ae80350162 0x2c40a382510379 0x1d420a3c751006a)))))) (q (q (q (q (q (w 0x51e0a381bd8abe 0x1db211ec0c701e9 0x3e413a8297031e 0xd0c5f4896085c3) (w 0x2eb4161801b067e 0x6dc096846f150e 0x55403481a3034e 0x16fc42e87590e8e)) (q (w 0xd4058855912a2 0x1a00dc1470882 0x4b42358a87089e 0x2c9a172c1b7034a) (w 0xa5c2f7823510b6 0x1a4136826b05ca 0x16fc00a80b1006a 0x51c220801b0ab2))) (q (q (w 0x157c00dc7510eba 0x15740dd87c685cb 0x110417287951146 0x2f0200dc01b028e) (w 0x8f20a3c7250022 0x6ee3b886ed00d2 0x1d7c1db896116f1 0xbfe063886a85cb)) (q (w 0x25da1b8c7251781 0x2cba1e2cae10a46 0x7741e286650b22 0x1db21e2c2510bde) (w 0x142a1f7ca7917ca 0x13f220dc219044a 0xb921f7c41b07de 0x6c1e2829703c2)))) (q (q (q (w 0x114c392446b8162 0x12165978a810986 0x1bcc261c0c711a1 0x6ec146850b8eee) (w 0x156433388690b3e 0x13ac23888110732 0x12140ee8277032e 0xf1423582350496)) (q (w 0xacc00d80350162 0x18a2146c55f0162 0x44003800d174e 0x6dc12888c309fa) (w 0xa342f78275031e 0x21c19842b38162 0xf841ef80b70112 0x143415489cd082a))) (q (q (w 0x88c20d89fd0a92 0xacc13f85230432 0x63c26688c30036 0xa3405882510bde) (w 0x9dc59783ee810f 0xa5c13b84848447 0x9d411142b384ea 0x120c50e42238162)) (q (w 0xedc06281551312 0x21a42cf81bb0a16 0x157c01a83990ab2 0x21c00d80350446) (w 0x1fa2043c28d0abe 0x1f82111c77302aa 0x1274238845908da 0xb0c11184dd09be))))) (q (q (q (q (w 0x68c096833d067e 0x19442df885d034a 0x1a4408855912a2 0x2c43a280868347) (w 0x113c1b489aa810f 0x2c2146c2b9057a 0x2422043c08713d6 0x31c4c443c58cb6)) (q (w 0x17bc15988a30dca 0x31c2e743ef8ed2 0x1a7c13a80650dca 0x6dc0ee81e116ee) (w 0x11663b4815507de 0x3e4372806905fd 0x10c425042ff82aa 0x194417446b8836))) (q (q (w 0x2dda241c69f14c6 0x6dc235848303b6 0xbfc22c87c707de 0xd4058876902aa) (w 0x6e04387c50036 0x6c0438c190161 0xedc063880e8037 0x1dc43f686a70dda)) (q (w 0x268a043c7ed0aca 0x31217fc12b0022 0x2842062c0350372 0x100c0d641b98202) (w 0x21e37681bb010e 0x3e404380690189 0x6c12281b9052e 0x3162af80350162)))) (q (q (q (w 0xa3417f82930ba1 0x91406281dd0372 0xf12062c0b10036 0x5543eb81a1069a) (w 0x9d417082ff09fa 0x40414b81b7031e 0x2bf413f41ad848a 0x40414b818f035a)) (q (w 0x2c400d8245006a 0x6dc0d141ad818a 0x91401a80f9052e 0x34a0d1c9a10abe) (w 0x21e42cc886902aa 0x5542dc40d38b36 0x6ec52487728377 0x8bc11881ed025a))) (q (q (w 0x2d443b9429380d2 0x4b40d281bb1016 0xa4c117823103da 0x157c04380691342) (w 0x2c400d82450346 0x21e01a80c5035a 0x914062c015052d 0x77413582fe8347)) (q (w 0x9140dc828d0346 0x6b604380b10036 0x1f5c201834d0ae1 0x6dc17f84fd0dd2) (w 0x404135829704da 0x79a0ddc24504de 0x6b40d181bb04da 0x21e058801b010e))))))) (q (q (q (q (q (q (w 0x6b607c89f90dc9 0x173c5bb827514c1 0x6b414b818f036e 0x6e434f806501a6) (w 0x7745d741bb848a 0xd40dd87690346 0x6b20d1c7c50162 0x40434f806901a6)) (q (w 0x2f1a069c245052e 0x6dc0aa82450342 0x2c43e2876901a6 0xd400d81a30f8e) (w 0x31405840d3810e 0x27f40ed8bae818b 0x31400a80b1048a 0x91404381a301a6))) (q (q (w 0x10f200ac0b10036 0x6e4628401b88a2 0x1d442af80b1006a 0x3160348ace810f) (w 0x2d92069c83516d5 0x2cbc21e8b2108a2 0x2b8c2af80c48343 0x21e3a88087006a)) (q (w 0x316263889d1199 0x23b20d1c14f04bd 0xacc61d8b2d1022 0x6b6125825104ee) (w 0xbcc0ddc06913b9 0x19741bb88cd0686 0x4040f08b09035a 0x6b412882e4835b)))) (q (q (q (w 0x21c01a82511146 0x1f220d6c0b1002a 0x14e41798513142e 0x199c1a18471067a) (w 0x13b427588bf10ba 0x77426389511022 0x1f043e58b7700d2 0xd400a88a3035a)) (q (w 0x21c1258251046a 0xa41b341ad8162 0xa36048808b0642 0x10fc1f082b713ad) (w 0xc84236830906ce 0x7c10380951596 0x1d4002801d002e 0x233421e828d008e))) (q (q (w 0x4040d08197032a 0x9440d6824b002a 0x6ea146c0b1010e 0xa4e45281bb9342) (w 0x1da43728bd90d3d 0x9dc46682f30526 0xa3445280350342 0x9440d6824b002a)) (q (w 0xd2146c0b1010e 0x298c4ee41bb8376 0x1a445281bb0f8e 0x2b9c0f38bf905e6) (w 0x6b401a82510496 0x5414680b1010e 0x6b613580e2810f 0x6ee5978b0101c5))))) (q (q (q (q (w 0x21e05889eb010d 0x2cbc4db8b0116c9 0xa36201847483cf 0x31658480c505fd) (w 0x63c597801b0e49 0x6e41178219018a 0x2c400a8087048a 0x91457e81a08037)) (q (w 0x6c0588015010e 0x91457e40c5831e 0x1a54063868a8527 0x192a159ca1d0386) (w 0x16f419e42e180d2 0x8c409682e10566 0xa4c0d088cd05e6 0x1a407c801b1342))) (q (q (w 0xd406282970202 0x2c400a8087048a 0x1fd42ae8a0681f3 0x1a400d80f90f8e) (w 0x91406282970202 0x6e01a80b1010e 0x11442578263045d 0x9ac13682ff165e)) (q (w 0x21c12280150036 0x9dc17f40158162 0xdc200dc24504ea 0x1c32043c011165e) (w 0x2c6008800d000e 0x1f8a062c7d70719 0x1ecc05840f98592 0x68635188068163)))) (q (q (q (w 0xa4e39c818d142d 0x1aba159c41715a1 0x66c00a82e18806 0x1a22172c41d082e) (w 0x1b321b3c0f500c2 0x2dfa146c6af051a 0x13b41a1841f0806 0x54034828d09a6)) (q (w 0x1ae2146c4170336 0x2ba41b8c6af018e 0x5414686270b3e 0x63c13b84170336) (w 0x230c57e82ff032e 0x5415982e4851b 0xace40c84170336 0x9dc15942e584ea))) (q (q (w 0x5414682e516be 0x2d7a146c4170336 0x54146826b04da 0x2d7a146c4170336) (w 0x105c0cd801504ee 0xa3411f82470566 0x66c00a86bb051b 0x9cc36e42b3882e)) (q (w 0x3d4499874085cb 0xf165258724871b 0xfbe13b82751705 0x2c4a047c195011d) (w 0xf4a22cc27704ea 0x142c3f643d38576 0x120e1a687ee88d7 0x832242c34f0d55)))))) (q (q (q (q (q (w 0x8fc57e449d8432 0x91c46185f68943 0x142e33687d6899b 0x2cca28ac1730969) (w 0x14e6006812b000e 0x83229ec4731351 0x153c56e4571843a 0x11cc4d3848f1022)) (q (w 0x45c564448f869a 0x3243b345998022 0x297a2dcc6db0b4f 0x230c4de45bd8caa) (w 0x8bc58382308b9f 0x1fa459a8a568ba3 0x18450345db8fde 0x17de06a86b28bbb))) (q (q (w 0x27ea16ec6e905b9 0xac05f460780ca 0x244175802c8c1f 0x14f4314408b8116) (w 0x1ef2175c61b0c7a 0x1ddc37987f309ee 0x14f600b8b9489ef 0x1fda0ccc1991725)) (q (w 0x15ac5df46438336 0x192e1218b1e8c93 0x1902326cb09117d 0x87c57e46418572) (w 0x147608a851c8cb7 0x2f52334c18b16cd 0x49c4f4466f856e 0x1a060938bfa8ce3)))) (q (q (q (w 0x1242343c2470d69 0x2c240a144919186 0x1a8e2b2897c8287 0x1472173c2e70c81) (w 0xabc337451d8896 0x19be2ae89548c83 0x2972340c1df0d01 0x176c3f146b5869e)) (q (w 0x6345b245db8fe2 0x1d1614686c28e2b 0x20cc2c1837106cd 0xdc6153850886cf) (w 0x1d8e3b383f90db5 0x2c9a3ccc24513f9 0x2d7a3fac27504ee 0x1fd437947f784d6))) (q (q (w 0x1c00685988feb 0x14b4135812b078a 0x16660c782471186 0x8c4003801108b1) (w 0x63c4618afd04fe 0x116612382970b32 0x29722ccc34314b9 0xd4441747fb86a2)) (q (w 0x20a61228b5e900f 0x340088117150d 0x2cbc417c12b000e 0x21060ff811a9063) (w 0x1da242dc1351631 0x42da486b876e 0x16d652080348003 0x305a2e5c5cb0055))))) (q (q (q (q (w 0x2a7c2ab855307f2 0x11340f948918aa6 0x24745b941f390b6 0x29da44ec03503ae) (w 0x161a0f9c1f3026a 0x1aa22c3c5130866 0x5940d848a78dee 0x11262248ab4917f)) (q (w 0x18603081c3100d 0x1bc43ba84c30fd5 0x201e28c81f08987 0xa5a460c1b71409) (w 0x10cc10948d1848a 0x238e55c81ae91c3 0x239659383b716ed 0x23b63f883b70f8d))) (q (q (w 0x18d2484c0630d59 0x3dc05b463580d6 0x5c433149338146 0x5bc0ff82688cc7) (w 0x1e1c3cd877c92ab 0xde01b811e92c3 0x17324a0c2031281 0x258e5e888239046)) (q (w 0x6fc61182350bb9 0x25de035898a8bbb 0x46a4bcc3751809 0x5bc13484b5054a) (w 0x8e4133495592aa 0x25f64c586aa84cf 0x287a4c5c15904bd 0x4fc11849a3898e)))) (q (q (q (w 0x26ee1ba8bec9357 0x26924dec0991621 0xa45b749c98866 0x1ac46a84090122) (w 0x764007897700a6 0x23560b682688813 0x13a24e5c12d15bd 0x1d6a4ebc44f08a2)) (q (w 0x128a4eec6930c92 0x4c51a44a38972 0x27da4f4c2a9054e 0x2bdc27649f78542) (w 0x12e42ae886c93f3 0x1e2436e877d0f0e 0x27ee031868a90db 0x28162ad855d0fe1))) (q (q (w 0x1a5a1ecc0d107b1 0x1bd2503c03503b2 0x24f237ac2f90196 0x31544f1493d8aba) (w 0x288e2268afe942f 0x24ea51cc5231369 0xc9c486493b869e 0x24361918bf9064f)) (q (w 0x285a524c20f0a55 0x2e5c48a40cb8196 0x15742b08788922b 0x29860e68900942f) (w 0x1cfa534c2f91291 0x15da39fc25f036e 0x7742784a71846e 0x2a3e2b2828c94ef))))))))) (q (q (q (q (q (q (q (q (w 0xd024e3c9c70aa9 0x1e1c34b82f900ca 0x2ad62b0877c953f 0x2ae625c855d1325) (w 0x27ca4b5c13712d5 0x2afe06c80d50232 0x36606c80d50239 0xa32564c55f1849)) (q (w 0x76c071428d8abe 0x2b3e10f822e81c7 0x1c221abc3571662 0x4143674adb8ac2) (w 0x1b3a56ec5610f16 0x91c3ae4ae3878e 0x1e2c571842f073e 0x1e2a56ecadd0ac2))) (q (q (w 0xd21f7c3ef0ac2 0x9341634ae38362 0x10fc25787ea858f 0x62c1fc80c9071a) (w 0x2e0c3dd899f032e 0x247c1de82c70826 0xfbc37887ab0fb6 0x18c2b0878b15ba)) (q (w 0xe3656e83650d56 0x244a1b8c2a906e1 0x121c58e8b5b16ba 0xfbe26584c50cca) (w 0xf1c3f5c5610d75 0xcc401f84b09227 0x1c4011811d060a 0x1c940fc81fd027a)))) (q (q (q (w 0x7840eb81dd005e 0x1a0c33282cb1226 0x247c48783ef09da 0xf0c45d850d0a12) (w 0x1ada011c371078e 0xeb2017c3c7182a 0x158454587850ce6 0x19943238471005e)) (q (w 0xbe2268431075e 0x121c2658b5b0fd5 0x247c487802f0d06 0xdc41e3844d0a0e) (w 0xaaa011c02306da 0x1d22011c0230826 0x15843c2402f8ac2 0xaa4226891e807f))) (q (q (w 0x7862b08782827b 0x29da165c5610ef5 0x148c5af43058996 0x247c48787eb060a) (w 0x14fc22983c70d7e 0x148c0f340238046 0x1cc155800f098e 0x104c1ac813d123e)) (q (w 0x1c92182cb97085e 0x1cc2878523098e 0xaa415382b106e2 0x190424687328563) (w 0xa0461d43c3972e 0x131427681dd052a 0x104c15883c30582 0xa065cb83050852))))) (q (q (q (q (w 0x51a158c1dd0ce1 0x2cba0a3c2ab0a46 0xac40a386651472 0xa5a158c91f0826) (w 0x774214873d0a82 0xdc4291812b0b46 0x8c1408b970562 0x2e5c165891e8503)) (q (w 0x21a158c2810046 0x12340c985450a46 0xc165cb864114b2 0x13a42658b2f028d) (w 0x2e5c20983050582 0x140c117802e86e3 0x51c0c786708787 0x148c1b885410786))) (q (q (w 0xa0416582b10826 0xd021b8c023172e 0x1ada1e1c2c90ffa 0x30ec1f7cb5d049e) (w 0xbcc03483c28a7f 0x14fc0e98bf9006a 0x10c433284c509da 0x1524155803f08e2)) (q (w 0xb041b889b50a8a 0xb2c2098b97060a 0x8e01182810562 0xf0c29f884b183d) (w 0x10c417984a70612 0x131c5fc84ec8503 0xac41f78b2e8563 0x1faa140c6650502)))) (q (q (q (w 0xa44017c02f0492 0xef42908549085e 0x205435b42918046 0x8c1de852117e2) (w 0x14841de8549005e 0x1522011c38d0046 0x10441ca85210502 0x1994486853e8503)) (q (w 0xcb415d85490556 0x1e1c4ae86dc86e3 0x148c1b843c38ac2 0xc8c48684ad165e) (w 0x158454f4323865a 0x1a040e9885d006a 0x19941e181470c2a 0xb2455a81e10596))) (q (q (w 0xaec1938323007e 0xfc0f083e90502 0x13a42908bde807f 0x121c01f41478a8a) (w 0xc14473814708e2 0xe3420984250846 0xfe0f082cb0046 0x1994263842509d9)) (q (w 0x21c0ee89e5072a 0xe3401f8b971796 0x9dc20841478046 0x21c0ee8327028e) (w 0x8c01f8bcb172e 0x1b6a0a3c413071a 0x7863b387710e52 0x8e0118423028d)))))) (q (q (q (q (q (w 0x29720a3c1411619 0x1384039428180be 0x93453d42cb86b2 0x13ac21f82ca860b) (w 0x1ed2165c4ed00f6 0x1832191cb9914ba 0x414360432d94d6 0x275437543718826)) (q (w 0x18621c6c3750592 0x8bc4ea81ed0d1e 0x1adc35c82470d5e 0x41407f837106ea) (w 0x13344f543718046 0x1574062437186e2 0xfbe03187fa8787 0x20f2208c22104a5))) (q (q (w 0x8d42da44a78ffe 0x152229fcb8f0512 0x11022dac24315b2 0x25ac0d78a8702ca) (w 0xc7426e460d83a2 0xd4c30e8651083e 0xd4e0e78b28863b 0xcf45d4803d0af5)) (q (w 0x3745a04619883e 0x19ce24287c88c8f 0x1a0e34181931295 0x2e0a347c4c700f5) (w 0x146a394c2970496 0x2c58b451b8ac2 0x3c405980948e67 0xbbc01640b380b6)))) (q (q (q (w 0xbbe2b38610805b 0x1cf60818957085d 0x2d2a3f5c06b1855 0x11ba3fecb4d0452) (w 0xacc3bf47ff826a 0x22ee3fc87888567 0xb2a486c0df0829 0x2f3c0d742cb8826)) (q (w 0x255e00a83cc9227 0x11a616184691515 0x281a4aec37507b9 0xbcc2038b8b00c6) (w 0x1e1c26282cb095a 0x217440e845b0866 0x2a2c21f83ad0c12 0x243c14883750f0a))) (q (q (w 0x1e0c450803f090e 0x11c4209877d0ef6 0x9f42138423075e 0x65404a4291942e) (w 0x29c2944407831e 0x152442880bb0656 0xa4420b802f0d76 0x228450b803f09e6)) (q (w 0x26743a4429184fa 0x185440e802f08be 0x2a2c14886dd13aa 0xfc24383750f0a) (w 0x1df42388a171142 0x151a148c27d0826 0x13cc017854b1536 0x9f450b88a1007e))))) (q (q (q (q (w 0x2c92017c5610522 0x2bb401fc00d000e 0x74c522899884fb 0x108e10f8b648523) (w 0x30f2304c24f16c9 0x60412f4615890e 0x1dee229891e8303 0x121c428cc3d1251)) (q (w 0x12b419080729143 0xb3400f882a8643 0x2d92233c46705be 0x239c217492982ca) (w 0x16404a8029016a 0x28f44c38690816b 0x137c23885310a6a 0x20cc4a8860b1192))) (q (q (w 0x17045cf453586ea 0x277c46488428b83 0xfe4065484392a2 0x23d420d800c8197) (w 0x10ec39c89b7008e 0x309a4c3c16f0826 0x29cc0d94a0782ca 0x17f41d58340942f)) (q (w 0xfcc0ab85e2948b 0x241c162889f07ee 0x55e17c86770732 0x273a33dc2250cf5) (w 0x1c2427e4a5982ca 0x9bc05881bb05ba 0xdd43ed41bb8826 0x288c3e982ab02ae)))) (q (q (q (w 0xafc22187130f2e 0x55a15fc453057a 0x4342f685d506ea 0x2e0c59082dd8c9e) (w 0x2d94008800d000e 0x157459782bf010e 0x28f215fc0b1018a 0x1292384c44b088a)) (q (w 0x55a511c111022a 0xdd433b87090536 0xbe41cc86451446 0x1c2613a86d882af) (w 0x1c22511c1050d5d 0x1c261ba89d50942 0x249a535c2c308d9 0x200a539c415020a))) (q (q (w 0x118c0d74a77805e 0x9c0494a9b89ce 0x245c4a84a9f80da 0x2ad60178832922f) (w 0x28c0784ad98b06 0x1cd610f873495bb 0x10462a284110a95 0x263625c855d1319)) (q (w 0x82a489c9130361 0x15ac49f409d813a 0x2c743098a088417 0x245e17c89168c27) (w 0x1d22572c02f0c21 0x22cc4b049dd93ba 0x1d641ba879a9167 0xa243be479b8e9e))))))) (q (q (q (q (q (q (w 0xed42f54961805e 0x157c5e44ae78762 0x7140e48a7095d3 0xba538c28b0512) (w 0x10ec4db4927924e 0x2cc456780c495db 0xe441174acf8fae 0x9b43c4802f04ca)) (q (w 0x12442ed4391959e 0xa2411a822f03da 0x21d42ac86610bbe 0xe44492843f095e) (w 0x65c0c5802f0f12 0xe4609a8acf04da 0x124601782471409 0x29ea2edc3910461))) (q (q (w 0x7d40ff8a7504da 0x1e2253ac7a70fae 0x8d453a8acf95ca 0x294445745db8bb6) (w 0xe442ed823294eb 0x6d403581ea8723 0xe622edc16d15be 0x1a443a74af7805e)) (q (w 0x2bfe09685ba8d23 0x2c063dc80d10ee5 0x1fca583c0390add 0x15742ad87ef0046) (w 0x226e44d8420961b 0x1fe05e807f0175 0x2c2588c04715f5 0x10cc22e4b138482)))) (q (q (q (w 0x2c7e0e98724962f 0xc82592c1f5035e 0x22e43e14b2d919e 0x2cce61680069173) (w 0x1eda592c16d1649 0x1bb25a5c7bb14ae 0x2d2c06486f114ae 0x268453187c694af)) (q (w 0x1b2c0e084da9343 0x5cc52744db8d9a 0xc02a808a94c7 0x8c4309813e80ab) (w 0xd9430882b28117 0x1c94619819709da 0x91c01a802f046a 0x8040fa80030116))) (q (q (w 0x2144eb461380e2 0x184e03886131612 0xbc5848bd70f05 0xe8c2a0873a9697) (w 0x243c20984250702 0x1cee0078359123e 0x289c02b8265009d 0x1cec084805506d2)) (q (w 0x59c30982e7031e 0x2d2c62e80ab0e4a 0x9240ff8235048e 0x7d410080030116) (w 0x13c0c7852e809f 0x8d41238b4b0e4a 0x8040fa80030116 0x275c2138368809f))))) (q (q (q (q (w 0x15615c82bd172e 0x2bc2a480b70799 0x15e0858a911692 0x3d452b8b990f69) (w 0x20cc2cf865f0bfa 0x1524288855915ee 0x15c1ac890f0826 0x17c24684ed0686)) (q (w 0x2d5401781970b96 0x9b40e9884b1332 0xd5c62e81350452 0x5b44bb8055164a) (w 0x7d410081ed009e 0x173a027c00f0006 0x1565a687fd026a 0x230c34382290bb5))) (q (q (w 0x80402a8357089e 0x24fc3c1405583ea 0x124406287250932 0x7d41188235048e) (w 0x15c1148b4280af 0x542098c4680af 0x30407a84db0382 0x167c01a802f00d2)) (q (w 0x55c209877c8117 0x22c3c587870566 0x11c440885590ca2 0x8045aa8035005e) (w 0x118c531826d03ea 0x804114813f16aa 0x15c139800303ea 0x1aea02ac04f00aa)))) (q (q (q (w 0x15e40885d70512 0x9241238491046a 0x13e02780550462 0x15646182490735) (w 0x5401a88a30e89 0x2ae5848aa68117 0x161a045c08b03ae 0x2c843e784fd0972)) (q (w 0x2e0c59783c510b6 0x8041c881ed0e4a 0x1d1401a40af83ea 0x22c0578109802a) (w 0x22e451826d04c6 0x22a057c16f095d 0x22e13681f51052 0x14b41238a4b1661))) (q (q (w 0x22e117826d0116 0x1b1a085c1d71611 0x5b60458167848a 0x2c120fac28f154d) (w 0x8fc5bb8b27151e 0x22c0b681f504da 0xf7c155408b899a 0x23420b6c3950a12)) (q (w 0x1ab40ea86d10202 0x1fd420180c71276 0x7d6451808b0eee 0x20d2132c8a30bf6) (w 0x17c11e428f8abe 0xd3c57442bd91ea 0xaf435c81010d2a 0x2bd215ec1cf052e)))))) (q (q (q (q (q (w 0x187430c86af0202 0x2544408832f10ba 0x1b7c36986e701ea 0x157c0e78297057a) (w 0xaf613b88f500be 0xcbe147808b048e 0x285c0d8818d1615 0x91413b82e086d3)) (q (w 0x22c1478265057a 0x17c2cc4265865e 0x13b434287c6851f 0x166c2c1885d051e) (w 0x1b943e1805f047a 0x9dc520819711ea 0x9943b481cf048e 0x17c2ce428f8116))) (q (q (w 0x1da413b86e511ea 0x99414788a50116 0x1b9400d86c2857b 0x1da44198583047a) (w 0x4941b4401b8116 0x6a045c1cf024e 0x17c13281271146 0x6e14782bd0116)) (q (w 0x22e00d84a116ed 0x6c123805505fd 0x123c5c040558942 0x1540fa885b11ca) (w 0x22740628569165e 0x22c00d84a10336 0x91c52582fe83eb 0xa5453d42658a5a)))) (q (q (q (w 0x42c285428f85fe 0x6c45188e5051e 0x1540fa84a10116 0x6c00a86c28037) (w 0x15600d8035051a 0x24ba045cc55045d 0x10fc58d410b83da 0x6e00d810883eb)) (q (w 0x13640e084b90f0d 0x15a084c02f09be 0xf041294057805e 0x1a0429089d1163a) (w 0x2f0c3414253824a 0xd4419f428d824e 0xa560318692851f 0x214a15ec2430b21))) (q (q (w 0x294454642e18492 0xcbe09a8a870006 0xda608381d5052d 0x248a1cac55b164d) (w 0x2cbc447439b803a 0x804492818b0846 0xa9c18f43c5843e 0x8ba1efc119023a)) (q (w 0x1df21e2c201078a 0x1e1c3c2878b12f2 0x123e1db841c8847 0xba248c4510e29) (w 0xdc4017449980aa 0x133615c864086e3 0x2e3a26dc2411261 0x3c399450b8ad6))))) (q (q (q (q (w 0xace24c82b28b0f 0x1bd2146c6150519 0x15a418e449987f2 0x99e2b38266863b) (w 0x11ea2b3c197015d 0x30f454a447b972e 0xfe095803e8b23 0x94a253c561094d)) (q (w 0x157c4c742538c2a 0x16062b585808b33 0x14fa2cdc5631815 0x3dc059453f8ad6) (w 0x15ae14f85d88167 0x22422cecb971221 0x3dc20445cb8ab6 0x2d609380b48813))) (q (q (w 0x19b22b0c5611321 0x185451b45698ad2 0x102606d84088bb3 0x50a05ac0f70169) (w 0x94c46c4143890e 0x2352129c07b1296 0x228c00d40e181c2 0x176e57e886e8037)) (q (w 0x288a2fdc4130035 0x1a244f780c901fe 0x41c08285fb0d82 0x156c36846138036) (w 0x6c320c1050c33 0x12841ca46138c26 0x1a445f80348cdb 0x18c0d0468780be)))) (q (q (q (w 0xd447a84a10deb 0x29ea250c05f00d2 0xda447a891d02ce 0x128400d805f03aa) (w 0x1b2a0b3cc1f0c26 0x1b0417982f9119a 0xd0c30c896d067a 0x9b443782450b46)) (q (w 0x59c2fd812504ee 0x6dc57f44a18c26 0x197413f8297181e 0x184c250889d02ce) (w 0x6ea30cc4a10fee 0x2bfc60741bb84d6 0xa5c0db81bb04fe 0x59c00d8619048a))) (q (q (w 0x6ee30984a1113a 0x6ee0dd84a10cd9 0x22740aa83951311 0x128430981bb04ea) (w 0x79c581800c82ab 0x6ec13a85fb0c33 0x3440aa465d8942 0x2c43b6865d09fa)) (q (w 0x12842fd81bb04ea 0xafa0aac1bb04de 0x9ac13681550bf6 0x1abc38488708377) (w 0x227c1ba89d50c26 0x6ec0aa8a050732 0x55430989fc8943 0x9d413b82be8cbb)))))))) (q (q (q (q (q (q (q (w 0x17ec0aa84a10cdb 0x197412285fb0d82 0x197412286cf0336 0x10ec47544a18336) (w 0x1b2c36484dd0c0e 0x1842cd88c910f2 0x1ae41a881c3170e 0x281434486d10d9a)) (q (w 0x70e3fd87b480c3 0x554309879900c1 0x186250819b0376 0x12860aa85fb0cd9) (w 0x70e34e81c30f71 0x1bbc34587fb0dd5 0x254442e81c30e0e 0x303c1a982be8b37))) (q (q (w 0x12842cd81f3026a 0x59c2fd8061006a 0x1860aa8a050376 0x29642e584b90d95) (w 0x227c434843f09ee 0x7ce5028399110e 0x2c4418482b512bd 0x7cc53c8665119a)) (q (w 0x1ac09a82290d9a 0x9140c588f5035e 0x128448e827f032a 0x55400d81d506d2) (w 0x184c03085fb0376 0x5c023807483e7 0xcf41a184070122 0x76c0ca88cd05e6)))) (q (q (q (w 0x6ec30985da80eb 0x5c0168aa886a7 0xd0c203809112be 0x76c03a8323032a) (w 0xd4c11f8245057e 0x6c0aa81670bf6 0x6e0f9861300c2 0x184c48e88c1181d)) (q (w 0x32c376402d82ce 0x240a048c7b70ee2 0x263442387630a3a 0x11ac04884b9120a) (w 0x9140be80750d9a 0x1154016886f057e 0x232443c885d0036 0x25444348645110e))) (q (q (w 0x55450281670732 0xd430980610bf6 0x6e25081bb03e6 0x130c289898d0d95) (w 0xafc12280750d9a 0x217427b802d10de 0x21a444f888710f2 0x128400d839912a2)) (q (w 0x281403081f3006a 0x5540b386130bf6 0x2da42d3401b8376 0x186132801a805b) (w 0x303c1128b0f183d 0x2b242a686cc80eb 0x182048c01b0aba 0x91c14b818f00ea))))) (q (q (q (q (w 0x2c3c01a85bb0036 0x184607812d044a 0x91c14b81b7031e 0x288a03ac0910036) (w 0x6c123808b018e 0x1ae403a809101fe 0x18203ac01b0a9a 0x1d4048c26b04da)) (q (w 0x5560b489b680eb 0x59e1a684b9129d 0x1fea0ddcae90d5d 0x25b419141db92da) (w 0x1d603a805483e7 0x29720a1c99f0285 0x205211fc2c90bf2 0x13b4216891f0a42))) (q (q (w 0x8641068061032e 0x24402a852d1496 0x91c03a81d7052e 0x3c005822f0036) (w 0x2d1402a836900de 0x2842030c01b048e 0x116400d4091820e 0x1d40308998848b)) (q (w 0xd9c01a40618316 0x2442a6827f00c2 0x91407f8371048e 0x6c10c807500aa) (w 0x6c12389b880ab 0x18540a1405580aa 0x91c02a822e80c3 0x30c2e6401b8036)))) (q (q (q (w 0x243c05680f10eca 0x10b41de83c70856 0x1560938125005e 0x1d63b288f70f45) (w 0x2aec29081fb123e 0xbc1ac80550a92 0x6540c5899f024e 0x65c0c784ed03da)) (q (w 0xbc03a405584f6 0xd400d822f03da 0x200c0df868880eb 0xacc00a8075157a) (w 0xbc55d852103f6 0x63c276818b024e 0xd41018055032e 0x267c11781250ba2))) (q (q (w 0xe4c4ab40758036 0x96c0ce833c8123 0x177c2c2889915d6 0x1dbc21086270c3a) (w 0x12c417986230f86 0xacc04884310cca 0xd400d8343005e 0x11c40f6818b075e)) (q (w 0x1540cb818f09da 0x4942e880350406 0x152400d899f045e 0x117202ac48d00ea) (w 0x1d63e187c91172 0x4b400d802f0376 0x9cc19980150462 0x17f41914091933e)))))) (q (q (q (q (q (w 0xefc07fc069156a 0x2ccc04883590826 0x8c4199813f087e 0xbc276834300aa) (w 0x63c09381250036 0x1234238899f032e 0x65c0c784ea80ab 0x29743e1405580aa)) (q (w 0xbc419881b0bfa 0xebc1a1899f0036 0x65c0c784ed084e 0x8fc30d409180be) (w 0x62c0488998827f 0x2af4037409180aa 0x4b409f41438026 0x14841a1805f0286))) (q (q (w 0x8ba09fc1330a92 0xc9c20a83e715a6 0x161c02382c1123e 0x1524290813f001e) (w 0x28544cf81270122 0x11c40c58999035e 0x65c02a84ed09d6 0x1892048c333031e)) (q (w 0x13c30d864f162e 0xbc057822f03fe 0x6bc099812d0036 0x15427584710316) (w 0x24421f8197031e 0x3c40dd40af933e 0x1d405b897307d2 0xbc03783650106)))) (q (q (q (w 0x11c429e8195133e 0x63c276834309d6 0x4cc0968999032e 0x63c02a818b035e) (w 0x83404b80990016 0x24411780af024a 0x24421f84af0036 0x1564cf818b032e)) (q (w 0x186203ac0690645 0x2e6c53c40839566 0x216c0b2856715da 0x20e21d80830c32) (w 0x74c2768afb0961 0x24626381651096 0x6c2057c4d100e5 0x2bb205bc8f1169e))) (q (q (w 0x594489413f82ca 0x3d20cac6190287 0x26da0cecb6b0b72 0x10c07240b7816e) (w 0x20840b181b48087 0x7ee4de80428377 0x8fe002800b00dd 0x1b62056c39d015a)) (q (w 0x15a43f842458192 0x74431a42478f96 0x9961d7856884b7 0x1df434b8b630ec1) (w 0xbc5b1427b805e 0x12b424884b4857f 0x13fc0f68880864f 0xd4e2798431087e))))) (q (q (q (q (w 0x90426d882d0459 0xd664e68a20845b 0xc9a1b3c90f0a95 0x25d402e43698876) (w 0x11c460443938a46 0xc4414e88d6877b 0xe4c19343bf8676 0xeb41648756880f)) (q (w 0x60e16a81828857 0x5aa216c5111571 0x2eda0b5c06d004e 0x277c3c544598492) (w 0x11ae5b485b888bb 0x177c069873f0515 0x28f2069c5590b0a 0x22a445944a18862))) (q (q (w 0x84c3de44c3805e 0x1a457144d18f6a 0x2ac439e44f780be 0x15361b2873c8a3b) (w 0x20cc2c186f70d25 0x169e21a8a3c8b37 0x160c3b7883d0f69 0x18c017883303b6)) (q (w 0x1ee45b186a883b7 0x3c22dcc02f0ee6 0x25e1068099012e 0x1df2299c5330e9d) (w 0x1bba2ddc6dd1896 0x172e01787b91896 0x1eda28ec51d0d99 0x1eec2e8c4d116da)))) (q (q (q (w 0x91612280f48bb7 0x1aa22fcc0690e9e 0x27c228ec7a70a3a 0xbe457b8ab5148a) (w 0x2340f445fb80d2 0x55c3f4408d8322 0x7043f781918f72 0x9244ec41e9805e)) (q (w 0x13b454d84ae8c0f 0x101401f461389d6 0x31c069440591ea 0x1e3401786f30eee) (w 0xbc4b140d38036 0x104c3e5801b0f1a 0x1bcc3bb80c701a6 0x1ddc11e8c1f0ebe))) (q (q (w 0xed462440d38de6 0x17c2311c41f109a 0xc6424f45f189e6 0xca44a54319861e) (w 0x2a843ac465d80f6 0x1c2648980148cdb 0x1c560178a8b12e1 0x1df4068802f0b99)) (q (w 0x248c119876103da 0x3d2399c749003a 0x260a39dc05f15b2 0x17cc573830110fa) (w 0x1cfc1a28a028e7f 0x248c3b08889019a 0x1de43c0802f0e92 0x226c52e473f8e02))))))) (q (q (q (q (w 0x540368697069e 0x1cec39f83a70d76 0xbc24b805f082e 0x1ccc545878507aa) (w 0x1cee00e801f1512 0x1ccc39d84130efd 0x1cee2bd8ae68e67 0x1c5239fc3c50e91)) (q (w 0x1c563be878705f2 0xdcc4d2803b0bc5 0x1d041a0831905a2 0xbe454c89070866) (w 0x185c4a888f310ba 0x9c05c43199066 0x1d0661a86a486e7 0x11143d88a0d0fb1))) (q (q (w 0xedc1d6444b8896 0x1f9c31887c28e8b 0x113c59882328c63 0x6c1188ba10f33) (w 0x1fd640989de8f9f 0xf123fbc00515dd 0x80418f8bc10136 0x177c14485ba8ff7)) (q (w 0x2d5a144c02f0ab2 0x15822ddc553107e 0x135e480897309ae 0x112611b82390891) (w 0x1304433821117cd 0x11f45d285530972 0x1b9c4d38537029a 0xfec28986df0da6)))) (w 0x198440886750cce 0x2b0c56310ea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2435231455098773454858),(3,125356406571143),(6,125356406571147),(8,125356406571155),(10,15033811097),(13,1581239),(17,1121528813466951794),(18,7140081699660586134022927570575374),(22,981886983817371675),(23,1572993),(26,1425454),(27,247607957051759262052789796879),(31,1026919682832433294),(33,981886983751221391),(39,1121499123834839179),(42,1121528810715930797),(43,12886147128),(46,9187577560622870315190),(48,1121528813870055600),(56,11678122127),(57,1062978719844090060),(58,12323479010009252757551),(61,1121528814205984944),(63,7969822186296535294095),(65,74962366992199752330150063),(67,1094500068407804076),(69,828762945340530714),(70,4868293345967713892567445568340104),(71,7674638263315078430856),(72,1085496717443719341),(75,599229476797202399425694245004),(78,1089987120515678387),(79,801725406000603219),(85,1085473625619169455),(86,299483711326997360121702036198902188867727),(87,8855495625552462184620),(88,119858848432218),(89,4462667441652123926058495919726737),(90,4564057202517696902927929792733329),(91,8855495625552461947050),(96,130872972058111075510771726),(98,131953476337776),(101,1094445084302598173),(105,1288165845353332856),(108,1022419930287661190),(112,986391134678147211),(113,564566551492587887194153386129),(115,100617462104217),(124,131956831289415),(127,8634112174270018355247),(132,111229809345525637985206319),(133,172635338793019),(134,80273610948643),(137,4206308037359240052776),(139,873790146729820294),(140,873792345753075846),(141,873796743799586950),(142,124804368777350),(143,14905419600110310195234),(144,873793445264703622),(145,873797843311214726),(149,13087703212),(151,161631296618535),(152,50032141623343),(157,100067236438150),(158,1085492319867273425),(159,73450914551754738288140426),(160,126456052375686),(161,8671005642625155195053),(162,8670987639222433071242),(163,8486322025807343648902),(168,125356406612139),(170,8670987648018593194122),(171,70376462573659),(173,14563418203),(174,10994736874783114616842),(175,175933739245624),(179,62129588412445),(181,435807790716356108556700885127),(182,134156727894237),(186,837765199746654346),(187,8633918497494601515146),(188,1053944578930204810),(189,1053944579064422538),(192,1414190210337841178),(193,386577386038335467288934402468910880497690),(195,8855495625551522644155),(200,8855491117548747776112),(202,71032878386518156813664431),(204,16108069005),(206,1288149352678916110),(207,3288653839),(208,98967590404112),(209,172634801659930),(214,8412697188445745152156),(220,1085473625417654417),(221,8633913992245639692430),(222,15033876609),(225,100954161410924687399796750),(227,123616834470152191827386402),(229,19194404878),(237,8486484164190759952401),(240,70730204065627242857185294),(243,1058465771280498826),(244,599235523197359047573974163503),(248,168229171789875),(249,8634112174265723387918),(250,73148720008360224731021484),(253,8966135553197878763663),(258,1094477525197996179),(259,837769598330101906),(260,1089973376620331187),(261,62126769504303),(262,1089973376486105234),(265,1612355194636263522),(269,66196252509633430609363084),(273,8855491099955487432747),(278,7158160958848662446218),(286,157234122432526),(287,9866182799),(290,1288129559455817742),(291,1117024664016584792),(297,5050921703014773378821449644900497),(298,9150639005139001606187),(301,1058442131310518411),(302,101712946683992),(304,576493191252230170),(306,14563549281),(307,1441218405574451217),(317,981890284366463040),(318,72846451628423431014703246),(320,183628039250000),(322,1121529912375025817),(324,981890282352476207),(326,9187573055923462873261),(327,1504264402646474766),(328,1085495065290580110),(329,1094503917571096749),(330,12214992911),(332,136903694680245),(341,1099011914909565140),(342,14794739153262386675778),(344,1085496716772851885),(345,1008911881928704047),(350,9187573055923462529205),(351,105559223656465),(355,1121515068766822581),(357,75264561580639609889235120),(358,13423403142),(365,96768768688143),(366,70727547518295754356449371),(368,1121523865665069209),(370,864793944402690076),(371,136905439715529),(373,5030631862443092946351995080081464),(374,131957033476281),(375,8120705080),(383,1026921882392625324),(384,12175328519691929477130),(386,75264044855604722401665196),(388,119860459298954),(389,128656552321162),(396,21269980674613375845249318367881609230),(397,30226724455986043375861789),(398,1855545175393804336),(399,1094498968359362743),(400,1062978719844090065),(401,12323479010009252757518),(403,129207784521908),(405,9187437916593795080345),(406,23018553358),(407,8523413677836462317741),(409,133603213639863),(410,576524531696025650),(412,202317723664461),(419,1085496168560591049),(421,132506721845329),(425,13651613032277540233298),(426,13577312604388663763017),(427,125356876423340),(428,75264192587193745604616345),(433,1085494517279621265),(435,75264192587205291147804856),(436,1094503917571096756),(440,1121528813467213953),(441,7969714099905478402183),(443,1085496716772614289),(447,119860996235410),(448,133055538421906),(451,8120967248),(454,12766182812690930163783),(456,1080966727188471920),(457,1121529913650462901),(458,136351522848897),(459,133605831123122),(460,3408000),(461,1094477526070321287),(462,544751652587908354480348020884),(463,1121529362955043000),(478,1612416770911297606),(479,6774587281134563412350251209130054),(481,131953476337793),(482,133603213631642),(487,136354476007576),(488,12215287980),(489,9150593986187239162008),(492,1558296054712647739),(495,73449143448125039587704966),(503,183626025984017),(506,183628039012422),(514,1026921332099719310),(515,1121529913650462922),(516,596756015787733446905841197195),(520,9187523502581048852632),(525,16309305525),(529,916148777717380262760439873586),(533,1540357528612438098),(534,134697758580828),(538,194620672491619),(539,194621209362531),(540,194621209395299),(542,1062978719843827886),(543,16242229475),(544,16242262243),(548,63140784258581790183041769876125851682),(549,203425893269605),(556,1121530462734835865),(558,8929088893180273164336),(562,128106460790951),(563,71032915320553545561235631),(564,1044959371249377344),(565,119859250954267),(570,193521630584924),(571,891425031574052344718624047176),(572,103375628089504463544025158),(573,1121529363693281496),(576,1121529913046376658),(577,1090003058870198353),(578,1089950282312065105),(583,1585337445699559516),(584,15906275499),(585,136355080093896),(586,136355549880520),(588,481935191867473949),(590,133053390676114),(592,1022387491942850642),(593,1630365194696343594),(595,409863304178499598),(601,193521630584920),(606,1711438234930470957),(609,8929278093847880531994),(612,571996610502353175626967859374),(614,1121528813467541680),(615,136354476007629),(616,108208011476517639720550490),(618,109962371137673),(619,576522881220706369),(621,100617461899411),(634,576523981134979160),(635,11812552719),(638,128654941454442),(642,9187573052623585460403),(645,175929444278319),(650,1058470170803527819),(653,299615645351229325294250237986),(654,594280135930726307463781285904),(655,19940793260981850140194676532354359330),(658,576523980396781594),(660,134706416484532),(661,136355885252788),(663,132505111232685),(665,119859251167259),(666,4685553567667842228718465995710512),(668,125356406571175),(669,7084391996402779259034),(670,14026924169),(671,1441278886633414721),(678,596756016009297063614862270609),(684,3539072),(688,3164355514419954363143840971825180),(691,1058470169796796589),(692,7584096344),(693,34760307036575886028849162),(694,9003105606937009897652),(695,213859441065994),(696,1103514962096447634),(697,216058464321546),(698,133602945179801),(699,14315123789751604543522),(700,222655534088202),(701,224854557343754),(702,12281389095),(703,1896072624640409638),(704,4169432579004432842800),(705,3514655),(706,3547451),(707,96768768565387),(708,3350793),(709,2269453),(711,1044962122311065775),(712,127558852821201),(714,3514653),(715,3383583),(716,6510280733),(717,100065222852634),(718,75264561576132710451806408),(719,3547423),(720,30225506930340933205819426),(721,132505111371949),(722,3187043),(723,106994657924858337414660178),(724,986403777450582091),(726,183624683593798),(727,414381199000289294),(728,990912328102002771),(729,12987624806370683912289),(730,1121515066753458342),(731,614091710584585833374241366214),(732,8855419045664951238768),(733,4237653425572383767783290242352663811863248930),(734,576522881690107921),(735,3547439),(736,74962366888605413948203191),(740,1612355194636263462),(741,8855419045662937710639),(742,70372704010266),(743,9187568551774012244148),(744,886440030163260558101455970394),(745,14942313105852063088706),(746,80273610948675),(748,1121528813870399705),(749,886440030458426484283300257882),(750,824229104915439633),(751,3547457),(752,7302553858654636807934968194465862),(753,30226244885683271100547082),(754,3285347),(755,3285353),(756,6510313560),(757,15052993570294320398402),(758,80273610948709),(759,1121502421899804825),(760,1121528812863561843),(762,136901479940249),(763,6899789433931222302854),(764,1288149352410480687),(765,864749958434512922),(766,3514703),(767,3187027),(770,3383639),(771,1121523313090437255),(772,9187505471138766872729),(773,3514711),(774,8929264559408224190609),(775,65289373785569761890009222),(776,8590467128),(777,72846488553457116522078378),(778,136905372786883),(779,3514715),(780,129207247470764),(781,1035908187906162790),(783,11610996782),(785,8276094666766854454060031758835741),(786,1089951383434608754),(788,1080944184179867760),(789,702641815480746012),(792,106394622747098995500040272),(793,131957033582792),(794,1058442681200550027),(795,7627077366491404415415201427030088),(797,1657386792460812385),(798,1116972981198831736),(800,1117016415599337601),(801,1080969473349263407),(802,3416427),(803,8412701688746569187485),(804,1657386792259166225),(805,136904768413877),(806,1117025214578606256),(807,1053922586415644778),(809,1666398390298755122),(810,3022976),(811,1504264404861722698),(812,6510305368),(813,1499317),(814,1121528813870227632),(815,3416435),(816,3449203),(817,1058470171944280203),(818,15705358563),(820,1026921332301193354),(821,175926222979120),(822,1053968768856645731),(823,62129588273200),(824,75264524556531677361733805),(825,1089994264790581329),(827,576510785586020422),(828,8412710713539151020189),(829,16309174453),(830,522467590057500701),(831,1080993118353596618),(832,9187564032778806075537),(833,1121528813870252205),(834,3506289),(835,129204428840975),(839,9187564045425672847533),(840,12618554831199376441414),(849,193522167455817),(857,83572682735750),(858,1504258906900275214),(874,1504313883556110433),(875,66498779112442267255906444),(880,14942407690241203339330),(890,98967590404111),(891,19193348113),(893,100065357152390),(895,837749804301860922),(897,864771402066083904),(898,66195846789364493908664454),(899,70374851321870),(900,8486511180290295414937),(902,981864992377716826),(904,1008886590141939808),(906,8634112174270018224142),(908,576519583088468048),(910,21476352065),(912,126455515504777),(914,125356406628524),(916,73147133322625620112515186),(918,196823789404263),(921,8966176071297988091968),(922,16712007861),(923,614091710584585833374241325254),(924,1094503917571096746),(925,30226724559578181727961098),(926,564568668108990981562980049041),(927,1094480275117916224),(928,130874706124146236486852655),(930,1540297599524421702),(945,981886983817895994),(950,102266662387770),(957,9039990087337163497666),(972,1049441529796853926),(973,12766200861178796597274),(999,9150634502089734406296),(1013,842269349196734603),(1018,8855220860889174908984),(1019,1089973376687399047),(1020,1504264404458881094),(1021,1094498968896233655),(1023,1040455772025577647),(1024,9150621011627119288416),(1025,8590467120),(1026,3449209),(1027,1378165815123591219),(1028,1094503917638443206),(1029,3383599),(1030,13872496542763753201752),(1031,576514084523163665),(1032,3383424),(1033,1080959577744744497),(1035,576527280542253112),(1036,2891904),(1037,70375254458448),(1038,3481959),(1039,4722884455657577693222),(1040,8633913992245169733770),(1041,824229104512868378),(1042,3023183),(1043,576522881690370096),(1045,1058448728514674830),(1046,101167352111239),(1047,1040456873416229036),(1048,127008895303852),(1049,3506304),(1050,2351232),(1051,1121529912375042229),(1052,13208693013371295645766),(1053,15839617219),(1054,157236270161934),(1056,7158178974346951868550),(1057,38690090848689662831632432),(1058,8965991420966902775942),(1060,57495885390120745179905880672369655842),(1061,1085496714558021771),(1062,1585320401054597185),(1063,292766414593671194),(1064,127558852821192),(1066,9187491964736656015496),(1067,3121505),(1068,3514721),(1069,9150666051479267631279),(1070,3481935),(1071,70374113460238),(1072,707150362641645626),(1073,38689795678274731679236166),(1074,38689205310399632647012378),(1076,3416379),(1077,1008908579233275962),(1078,72544183234994528905068603),(1081,1711543786435780661),(1082,3440768),(1083,1040432131049119914),(1084,3481903),(1085,3449175),(1087,792729753295634571),(1088,127005875388591),(1089,136354475720793),(1090,13208413754460270772294),(1091,3416445),(1092,1842008535437951003),(1093,3689758688492523159586),(1094,14315123807345938333762),(1097,1058448728581857446),(1098,1062978718233223343),(1099,1094504467595583658),(1103,3416411),(1104,1121528813870399688),(1105,16644833409),(1107,1288161444487888922),(1109,1044962120432017583),(1110,16107372673),(1111,1040432130981970062),(1112,175929981149237),(1114,15503745190),(1115,13208413754460270542886),(1116,8634112177563386011744),(1117,100954161239721376408453184),(1118,842269899086766219),(1122,102816686727315),(1123,132505715417264),(1124,3481969),(1125,224854557343759),(1127,131957301846188),(1129,11806492703664302841873),(1131,55497419007053436558229601451265015874),(1133,117269494144196338226946082),(1134,2028466285401991316189842206113819),(1135,30225580694794831592177674),(1136,13208413755560453562471),(1137,8633913992795529773222),(1138,1117015864971198553),(1139,8412728729037172129949),(1140,122105197422654854925770786),(1142,1117024664016519257),(1143,8892393616199057277072),(1144,129207784038539),(1145,3481963),(1146,11745468558),(1147,576519580135342127),(1148,1085497268072161446),(1149,132505110683753),(1150,1085496717980950733),(1151,108208048433055081740124230),(1152,532528),(1154,208914793455708),(1156,136349106503695),(1157,3449191),(1158,123157852938387),(1161,1035927981665935530),(1162,9187577558973267247304),(1163,576520133112717354),(1164,16108069073),(1165,1035928531555958918),(1166,106115020226720),(1167,8892357587952331268290),(1168,1121529363693240532),(1169,133603213631654),(1170,1094477526070542490),(1171,101166680899713),(1172,1058471268838662315),(1173,102816485294234),(1174,28723388481),(1175,172629432950834),(1177,6789108968389117878408),(1178,32438948675598),(1179,66528171720760),(1180,70375254491224),(1182,7584178268),(1183,576522879072927791),(1184,1094498968963309715),(1185,127007620407462),(1186,1099011915513651410),(1187,21475369016),(1188,1630365194696540234),(1189,1121528813870252208),(1190,238052857880624),(1192,3473536),(1193,62129588469840),(1194,581900129672843494267743715462),(1196,132502963167313),(1197,132505110650929),(1198,1558308699096301594),(1200,1441271740411625528),(1202,8590319642),(1203,128102769434758),(1204,508965587134193681),(1205,1040428282691068039),(1206,2744448),(1207,1117026313418997970),(1208,70373710807054),(1209,70375254491216),(1210,1121529913046130869),(1211,1085463728873414795),(1213,61057026490673648194666635),(1214,73148904205551995882192912),(1215,1044962122311057582),(1216,121504625598552),(1217,188023401283666),(1218,1094503917638443208),(1219,73450914551760239201837231),(1220,70372703944730),(1221,1414189110826057739),(1222,7785554027),(1225,70376529690716),(1226,1067482319471329453),(1227,73450914551760238665105602),(1228,1085463729074946190),(1229,1085463728604979342),(1230,12349530151),(1231,136905372786861),(1232,131956428898385),(1233,9150670557278186627245),(1236,576527279736946744),(1237,1035929081647317126),(1238,1089973376687325330),(1239,70374851321873),(1240,74962256293719262832951494),(1241,172629432950826),(1242,1121530463808970968),(1243,1058470171877130378),(1245,12765664862993681342475),(1247,508960090112999438),(1248,12953501853),(1249,8121114716),(1250,8966198612941531087050),(1251,114859759901112008771862593),(1252,13355960682153648021546),(1253,96768768434215),(1254,9187505488733100589209),(1255,129207784284330),(1257,30226244885682721344733194),(1258,190221619183645),(1260,127005942538375),(1261,195167743393802),(1262,13577884607726130167912),(1263,70373106712624),(1264,73450582456301174027010182),(1265,8965919330931432972314),(1266,9187573055923462873301),(1267,16645005524),(1268,133603750527158),(1269,12953542838),(1270,132506990543021),(1271,8590147601),(1273,7158129430352400441490),(1274,3689758688492523151394),(1275,477437642238345226),(1276,72846414644858892733243558),(1277,85771570872335),(1279,106115288629401),(1280,157236269916174),(1281,70375657046030),(1283,1058442131310518414),(1284,1121528813870317752),(1285,113652604392412726822567977),(1287,208915330392156),(1289,74962366992199753001500882),(1290,132506990485680),(1292,15090940898555118239778),(1293,100957481266341228285886534),(1294,1080966175620202523),(1295,9150670557827942441133),(1296,1121523865061171353),(1298,183632065593358),(1299,1008921229120831632),(1300,127008761258150),(1301,8929066404873044705419),(1302,30226244885683271100547087),(1303,133053122240658),(1304,8929066404872709161106),(1305,7748434238013682426003),(1306,8966135548799832473746),(1308,9187573055923462799541),(1309,826975986577288458441941598242),(1310,576524531696156754),(1311,16443654356),(1312,127005942538415),(1313,136901480038553),(1315,8523413684433464967302),(1316,136355885252661),(1317,15369437304),(1318,576487143736950822),(1319,131957167767722),(1320,127008760782983),(1321,1878064273109434418),(1322,1121528813870399654),(1324,129207784300717),(1325,129207784546474),(1326,183625354706958),(1327,13577380161131920097297),(1328,7583834129),(1329,1080993118353318027),(1330,129207784399021),(1331,1657386792527921232),(1332,1630365194696540251),(1333,127558852329543),(1334,164381417816074),(1335,8929021365024385925136),(1336,960738189273935737060197679121),(1337,981890833988296857),(1338,8523413676186657964167),(1339,12885434416),(1340,1117026313418735794),(1341,1026919682899566764),(1342,105565197271104),(1343,100617260753031),(1344,1117026313418776754),(1345,75264524655624065786445995),(1346,102816283992218),(1347,127008760971398),(1348,1094503917571063974),(1349,126456722677824),(1350,6862977020473640075402),(1352,123159598211216),(1353,72846340947976033335263408),(1355,1504261105521393734),(1356,1504261105521393678),(1358,119857237205085),(1359,62870636662092568835793031),(1361,8670987648018593210506),(1362,1058470170803527855),(1363,1026926830463353007),(1365,183624415182862),(1366,123709286932626),(1367,1040455770549117063),(1368,8412728724089973784721),(1369,1085496717980590253),(1370,3506368),(1371,130303873360038),(1375,58639802126322834567553158),(1376,981901281160921287),(1377,6863017556719449718930),(1378,75264155684704996470218931),(1379,596758131924678838390158278832),(1381,136355549880529),(1382,66195846802871445708161179),(1383,131954281152568),(1384,136354475475033),(1386,196819561537574),(1387,131955691233424),(1389,58829979525149),(1390,66496823744058005826723980),(1391,96768768655499),(1392,1085473625283657905),(1394,12885434424),(1395,15052993577442018426946),(1396,6510215197),(1397,21475369008),(1400,616566985868155841590272065680),(1401,13208386729564038815782),(1402,702640713217220636),(1403,3408064),(1404,601696894284350887331099623488),(1405,119860794843274),(1408,1080983769819512859),(1409,15772459226),(1411,1751941491162628111),(1412,16175112368),(1414,133056007512178),(1417,8043613682685285965914),(1418,9187577558970179969199),(1420,1117024664487215270),(1422,1121530463808970936),(1423,8892357563211104788655),(1425,9150639029324163661929),(1426,596756014607177867081553330315),(1427,136351522848888),(1428,1058442681200779430),(1429,134705476690092),(1430,8855495625552462225580),(1431,15235186860),(1432,1026923531660058796),(1434,1090003059340124272),(1435,1117012564825276509),(1436,136351656616051),(1437,136355683680373),(1438,131957167513787),(1439,190223229870109),(1440,8412557571358597554330),(1442,101167351849095),(1443,136903225057464),(1446,96218878623883),(1449,196819494387750),(1451,62476170260689333168981113226119151650),(1452,1040455771018879110),(1454,1121521114201645228),(1455,12081004696),(1456,70374851567630),(1457,70374851567633),(1458,125356406571179),(1464,9187564043226314096814),(1466,1053944579600277547),(1467,123157383315552),(1468,66526963761232),(1469,70729023428980979902242951),(1470,12323478983612450865166),(1472,126455918198886),(1473,133052987965554),(1474,119859855179931),(1475,3473521),(1476,183623408468015),(1477,183625354657839),(1478,96218878656678),(1480,166029477404710),(1483,16711983320),(1486,16644989123),(1489,1067480117562171565),(1490,14942313113000029519938),(1492,15052993577442286829634),(1493,1058470169058599051),(1494,127008760971407),(1496,824255500577259655),(1497,1751936542890541083),(1498,1450049),(1499,1121530462734844057),(1500,532536),(1501,1085497267669303441),(1502,1085496717511073962),(1504,1094498968896159890),(1506,96768768688167),(1513,75264192587193745604542617),(1515,97315369525304),(1517,7583834159),(1518,238047489024038),(1521,213862125977699),(1527,238047421874214),(1528,1121530462734917785),(1529,1094503917570801798),(1530,1085497266528444561),(1531,1062978718233125037),(1532,129206173704365),(1535,133603012305077),(1536,72845455256526777952116878),(1539,8744810635517526138919),(1542,576519582752784426),(1543,12282405030),(1544,157236270161967),(1550,12550848669),(1552,15200693613226860339217),(1557,842269349196734606),(1558,1085496717980688557),(1559,576514084792131610),(1562,1950129011758063633),(1563,1026923531660001433),(1564,12988012100542320476174),(1565,1062978719977996460),(1566,15571148995),(1569,183623811121199),(1578,98414881103898),(1579,1121521114201555097),(1582,1026923531458551947),(1583,1693423836756484184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084367 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112436e801b0db1 0x204433a85610776 0x144c2b186df0da6 0x24dc37943bb87f6) (w 0x1b9437983bb076e 0xeec4e186f28777 0x11261fb85ea8777 0x19dc16189b10719)) (q (w 0x12b403982f3056a 0x1b8c1ba8a3d0862 0x185c26986e90826 0x12dc37985631066) (w 0x19d44c685530dda 0x144c1dd85631022 0x279409e438d8de6 0x14e45978a548777))) (q (q (w 0x18b428b85a6895b 0xbec17c85791116 0x15860fc8bc08a2f 0xcfa2b1c34311f5) (w 0x6ae02f81ab14d6 0x13da2d3c82514bd 0x1b7e3378a99036e 0x523fec16f149d)) (q (w 0x2c343e448158826 0x6c3ae48258abe 0x20fe572878a9053 0x20fa145c28b0f15) (w 0x237407a48479052 0x20543dd8069129a 0x1d0c3ec87a90e46 0x160c2ac86cf0f16)))) (q (q (q (w 0x214e414802f1066 0x20a43c587f3046e 0x15343f74867908e 0x2f6c1f486ab0576) (w 0x83c4398c350a52 0x8d44338853176e 0x156444385d7108e 0x1eac3ed83991022)) (q (w 0x20a43c5802f0e86 0x153636780150d9e 0x2ba430885950305 0x60e20188330b32) (w 0xa2a2cac24f17a5 0x572145c1b703ae 0x57612f818114da 0x39a0c0c28b0a99))) (q (q (w 0x30dc5c1877518aa 0x2e0a12fc8250fb6 0x1bc43ba827304e2 0x104c3dd80c901a2) (w 0x13dc0d187748517 0x1d7412f81d11856 0x3d4355805f0d9e 0x21a42c1828b0dee)) (q (w 0x153441283991066 0x157c4c487748347 0x1d7212fc1a30f92 0x97c0b086cf186e) (w 0x97e2a687db029e 0xea450c85ad15cd 0x12cc23a895110ba 0x1f643d48723069a))))) (q (q (q (q (w 0x17c4be428b8abe 0x20d42a680f50dee 0x1f242af88188e47 0xa2c3f747438346) (w 0x97c3a1855f0e46 0x3c212fc1a30f92 0x1fc03e83af1302 0x97c061855f1266)) (q (w 0x28c07b81a30f92 0x1534036806b0c4a 0x15343ed840480fb 0x20fa03ec07d0eba) (w 0x1f411a80f70e52 0x8b43ae407d8d56 0x31c3ba88bd1706 0x1eac355807d0de2))) (q (q (w 0x30e203ec25f0a9a 0x187442e848500c6 0x1f242af881112a2 0x1f603e80770346) (w 0x152c510823508b9 0x29bc031802480ff 0x1fc3f9884308fe 0x11c416c85eb0b12)) (q (w 0x1f643d4831d09be 0x18742c681b70a9a 0xe241d788110ca2 0x1f242af89731036) (w 0x6043f740258346 0x1f440885d7004a 0x960d187c90abe 0x120a03fc1a30ce5)))) (q (q (q (w 0x1f42a6807f03b2 0x1b3c01281a30f92 0x11c427787ee804b 0x297422f8343069a) (w 0x1d7409a87e50592 0x21d44a8890b10ba 0x62c02f81af025a 0x157c2a688f5031e)) (q (w 0x9601281a30f92 0x1f634184870b21 0x71c4c682150c21 0x6062438a8280ff) (w 0x252a0d1c063094d 0x63c59842158b22 0x5bc09a81af0f06 0x6aa12fc8810036))) (q (q (w 0x25b414741ab88e2 0x21740d584de8517 0xd4440889510ca2 0x22bc0e88697036e) (w 0x2c7c0a88a7d0f12 0x22043c1802f03ee 0x220424e801b0e5e 0x6ae00d872f04be)) (q (w 0x29040d782171251 0x220409a87830356 0x2be20d5c01b0e5e 0x4d400d81af155e) (w 0x29f40c9889684bf 0x10ec0fc825f02a2 0x6ac440801b0f06 0x1cba0d5c01b0e5e)))))) (q (q (q (q (q (w 0x1104528801b16b2 0x2c4d642d98356 0x6ac09a82d91042 0x2204131801b0e5e) (w 0xa3a16cc01b0e5e 0x29d45ac428f8b4e 0x1cbc16c81ab0882 0xbdc2f542d98036)) (q (w 0x303444483b90766 0x53c21882611352 0x85c58f81af04be 0x248c440876103da) (w 0x1c043c1802f08e2 0x6ac3c387810ef2 0x1e34397813505b2 0x3212fc2350036))) (q (q (w 0x1bc56f81d3181e 0x1e0c12f88ab003e 0x97e00d872f026a 0x74c146894315e1) (w 0x97c15e84ad0d06 0x1cbc09a87831482 0x29ea12fc01b05b2 0x4d43c181af0316)) (q (w 0x16f215ec01b0e5e 0x1a5c3c4802f08e2 0x22ac161828a863b 0x1cbc01781b7063a) (w 0x6c34b825f0f12 0x4941cd817884bf 0x6bc56f82bd0e06 0xb6411f81ab04be)))) (q (q (q (w 0x6ae00d872f026a 0x22bc0c48c0f14f9 0x1cbc09a81ab0366 0x18c34b41898036) (w 0x303a0c4c01b0312 0x74453e81ab826a 0x97e0c4801b0e5e 0xb6438182031101)) (q (w 0x97c4b5813515be 0x62600d872f0312 0x2a5a12fc5131319 0x10cc534428b92da) (w 0x10ec47e8996857b 0xe265448024863b 0xfb61f583ed1119 0x101615482a51549))) (q (q (w 0xe7a22ec5650841 0xbc128802309e6 0xe7e2af87c5078e 0x29cc48f82c709f9) (w 0x9441e3839f085e 0x1f141b88413005e 0xb1e3e987a30abe 0xbc1cfc01b0d6d)) (q (w 0xf42163c7e9058e 0x936017801b049a 0xbc23fc01b13d5 0x6c2ae875a8907) (w 0x120c5ba4485805e 0x2e22241c02f0036 0x228a24ec29b053a 0x1d7a26fc02f0c82))))) (q (q (q (q (w 0x6c0de454d8ab6 0x114c59541bd805e 0x137e1b884de88a7 0x1536017801b0a99) (w 0x1d3a2adca810049 0x270420986d90932 0x120c00d854d058e 0xb1e01781bd09a6)) (q (w 0x9dc3b1806503c1 0xb1c34a84130eda 0xa5c0de802f043e 0x11fc0de84df005e) (w 0x93414b4065805e 0x6f40178107072a 0xbc083891c83c3 0x7840cb8bba820f))) (q (q (w 0x1960de8065020e 0x9d43a384990db1 0x2b84209874f04d6 0x6f424180650eb2) (w 0x92032c02f0036 0x19424241078a1e 0x78661e879e80cb 0x7760ee84c70595)) (q (w 0x1cd424384e303e9 0x77430c891d04d6 0x104c01780650336 0x22b4011c02309e6) (w 0x1941b888ac80cb 0x77611283c280cb 0x2fc2032c0650a99 0x944493802303ba)))) (q (q (q (w 0xbc03281050a9a 0xbf42524023837a 0x29e4012406582b2 0x7d61cb802483bb) (w 0xa5c182899f1225 0x75c58481bd06e2 0xbc01180350036 0xc12126c4850a9a)) (q (w 0x9342a682970316 0xd401781d71612 0xdc40de40238046 0x8e242854d0046) (w 0x1d7a017c1b7035d 0xbc40141bd924a 0x8c00d878d0266 0xbe00281bd145e))) (q (q (w 0x1fc418c8b1f05b5 0x1f743d682bd0a9e 0x198427d87df0e4e 0xbe424f81ed10ea) (w 0x8c4a888f30866 0x18f40ff875e849b 0x9f43fe402f805e 0x1f7c12687ed11e2)) (q (w 0x24ac21f87bd0f5e 0xbc0de87e7004a 0x24142d48948849b 0x200c0a588de858f) (w 0x4b453d8af302fa 0xb1c3f88b25163e 0x13fc27d836d0a32 0x242c330867511e6))))))) (q (q (q (q (q (q (w 0x10cc43a881112a2 0x1e3412686630fda 0xc44958a2b0036 0x1f743d681ed005e) (w 0x943f387df0e4e 0x9a401181bd087e 0x52e01189ee805f 0x63c0d781350ebd)) (q (w 0x5bc495802f164e 0x6f61028024805f 0x81601188030f11 0x9363418a390959) (w 0x10bc1f4842d02d9 0x10c40a786df0686 0x217425c8a69122e 0xb1e011895111e6))) (q (q (w 0x1d843a4820113c5 0x8c1fc80c90196 0x30ba16dc4130efa 0xc6601183f10192) (w 0x160c57388cb01e9 0x25cc4198939068a 0x1e043bc87010046 0xe5639f876086e3)) (q (w 0xdc61b880c3018e 0x11e21e1cc2b186d 0x6243018ae71516 0x1a403387490af6) (w 0xff43c087790e02 0x8c43a887b0802 0x8f4061839487e3 0x20cc2c183f101ea)))) (q (q (q (w 0xc641b8802309e6 0x1b7416d877f0dba 0x2842c5805085b7 0xdbc0c2803300f2) (w 0x3ac074855710e6 0x175c1fc89d51006 0x227c40886750b26 0x20cc2c18a010732)) (q (w 0x1d9a019c0230192 0x1a7404580350786 0x1bdc3a7805f00d2 0x8c419858301ea) (w 0xb41e2874e80a3 0x14436040798186 0x1b6c411861080a3 0x1abc01a868b0786))) (q (q (w 0x17ec37b86d900be 0x8c419858301ea 0x160c1e282448143 0xf6a074c0231066) (w 0xfe4064803305ea 0xe6444f86ed0f6e 0x1ecc02841858046 0x251c11a807900a3)) (q (w 0x20442eb841315b6 0x3cc07440798046 0x1b8c05080c308d6 0xb6c0c280790dd2) (w 0xc541ed40798826 0xcc2c9889f01d6 0xfe406488110732 0x8d402840338046))))) (q (q (q (q (w 0x8c20982db0c22 0x14ec10f833280a3 0xb43a780a18402 0xb6c01980510186) (w 0x28436c402d8826 0x14620980c308d6 0xd42ba8a07010d 0x1a436c86af0d16)) (q (w 0x14407a86f700be 0x2c0c01688330b06 0xb6011841300f2 0x6c2028c02312c9) (w 0x23c44d8807309c6 0x48c15b82bb02e2 0x20c10e81fd0556 0x2fcc232843b1606))) (q (q (w 0x2860b280b68107 0x10ec58185b7015d 0x106c6168086815f 0x7542f740e98876) (w 0x42417c87e881d7 0x15141b6847107ba 0x2e1455885210746 0xd0c5cb827301da)) (q (w 0x227c0618365084a 0x204432885ef15ee 0x30ea076c023078e 0xa404a80590332) (w 0x2e5c33f82a911ce 0x21a014c3c7085e 0xa145cb80290562 0xaa42034029878e)))) (q (q (q (w 0xda448a85211562 0x6161b08365172e 0x104558804b0dad 0x1061ad82a50612) (w 0x3b43be893f0f71 0x63c47a802b006a 0xe7405c86650776 0x1e413980a90ada)) (q (w 0x15245f88235010e 0x1094290828508b2 0xc2098429084e 0xcaa015c023056e) (w 0x20442eb8287046a 0x161c01a84c303d2 0x14c05480f10186 0x17bc1b28413084a))) (q (q (w 0x1d2025c0230852 0x17f408484710b22 0x204441985cb0ca2 0x8c22084130686) (w 0x2edc293803e80a7 0xd40d881630c12 0x10a42f7804b00a6 0x109c5cb8ab106ca)) (q (w 0x149c5db4075801e 0x74401f40ed849e 0x29cc071827e82c7 0xd94209805304a2) (w 0x2e5c0428163006a 0x63c0f240e3884e 0x58c07180a910aa 0x109c5cb8089010a)))))) (q (q (q (q (q (w 0xd2042c0ed06ca 0x12c03a805300d6 0xd9455880850bde 0x109c5cb800f0852) (w 0x1a430f86f48097 0x17f41a1832300be 0x1d601184131066 0x29ea044c53d0171)) (q (w 0x228403a40e391ea 0x2b5c07682b70882 0x38c07f803482c7 0x279403c80a90112) (w 0x2e5c1a1841302c6 0x17bc2138ad701da 0x1d043c240798852 0x20cc2ac85fd14ba))) (q (q (w 0xd403d80690046 0x1e430c8091098e 0x10a41a184130bde 0x3fa03ccad701da) (w 0x104c1a1843f0642 0xb3409d846c80f7 0x11045fc83090006 0xd40f1807b1142)) (q (w 0x1ee27384e50826 0x22403d8999007d 0x28842a285210742 0x1e4273815105c2) (w 0xadc15d80ed15ae 0x1e62138b970852 0xc840f087190c9d 0x2400780130f22)))) (q (q (q (w 0x247c09e84e709ca 0x109c5cb83430826 0x8c2cd407b8046 0x38e0c781ea8113) (w 0x3fe03c807b04a2 0x29cc51f8225010d 0x2e5c2098bb701c6 0x3fc03c807b084e)) (q (w 0x109c4ec860e80f7 0x18cc071c2e90852 0x3fe17082e90492 0x20ec3d187190f3d) (w 0x247c0b1c4e10f22 0xb8412480ff01c6 0x109c5cb83430826 0x58a071c02300f2))) (q (q (w 0xd0c209891f090e 0x3fe0118427172e 0x17bc0b1c65513b9 0x3fc238842900f6) (w 0x1e407184270a96 0x8c0b141998046 0x248423880ff02c7 0x1ec2f78079084e)) (q (w 0x58a0f0c0e30852 0x1d1a0b1c28d08e2 0x31743a78749094e 0xb4209805f00de) (w 0x78e209808711ea 0x4ec23689430599 0x1a442f413b83c6 0xb0c00f81b3006a))))) (q (q (q (q (w 0x1d220f1c02308da 0x69440586931842 0x4dc01a80690c86 0x58c09d81e3025a) (w 0x104c0f08087051a 0x17bc2138b970686 0x8d4071842900f6 0x4ee0118199049e)) (q (w 0x140b08aad1469 0x1a401a81471226 0x199441985fd0646 0x1d220a3c0230826) (w 0x104c0a381950fea 0x1d3448f41478046 0xd0c2098087028e 0x51e11a8427172e))) (q (q (w 0xb9c49080ff0b39 0x664127813b028e 0x1e403d85ef01c6 0x50203cc429084e) (w 0x17c191407b86e6 0x38e20981950366 0x104c30c81970641 0x21407180348277)) (q (w 0x1ec09d832300d2 0x3b421f84290686 0xd842ce89150742 0xd9441985fd084e) (w 0x1ee011841300f2 0x1ea071c6330a95 0xd9421380e30492 0x258203dc07906c2)))) (q (q (q (w 0x204451e85d706ea 0x16442188023004a 0x1ec20985110a82 0xd2071c251046a) (w 0x21b43b040ed8512 0x2040768a071772 0x4454280b9073a 0xe8c1c0809d0136)) (q (w 0x2e5c214842501c6 0x109c209807906ca 0x924128824f046a 0x1e4419382dc8103) (w 0x240078013054a 0x27601184130552 0xd453d8aaf0241 0x1104025808500a6))) (q (q (w 0x20405280a904a2 0x1ec127809d0582 0x109c5cb8365004a 0x12e03c836106b6) (w 0x2bec26481930c69 0xd6c1b083270642 0x3b2029c4130c32 0x186402984630c1a)) (q (w 0x2a41d085450096 0x94404e82c10102 0x104c11a8249049e 0x1e41ad8361172e) (w 0x12e213807b004a 0x10a429483a10175 0x14e213804b176e 0x20ec3c881570f45)))))))) (q (q (q (q (q (q (q (w 0x49429388cf1562 0x940258bb700a6 0xd942138b970826 0x1e8a025c02300f2) (w 0x1e440c28053858e 0x1484558851d054a 0x10a42128413176e 0xd941ad8077172e)) (q (w 0x109c025828500f2 0x1474029879080f7 0x109c21284131562 0xd941ad80770852) (w 0x10c01580e480a7 0xe8c078837b04e6 0x61402985210152 0x21c016804100b2))) (q (q (w 0x12c142807b04a2 0x10a4212841300f2 0x1adc015c427172e 0x10e01188268083) (w 0x12e139826d0059 0x1d2029c01b0081 0xac02b40758596 0x13f202bc053046a)) (q (w 0x104c30c80b102ae 0x8c41940778046 0x1ee011819080f3 0x3fc293852100e9) (w 0x138450483650a92 0x15c213854b09ce 0x7a4112832680eb 0x104c19e81a505e6)))) (q (q (q (w 0x16fc41985fd00d2 0xc82040c0230ab2 0x1e2426c8109096e 0xd440886510102) (w 0x4b4319813508c6 0x2d1c2a483430462 0x109c02b854b08e2 0x104011841300ea)) (q (w 0x10c0e086ba8083 0x20623880350d9a 0x63c11280430189 0xd0c0208297036e) (w 0x152c23885490852 0x10603a842700ae 0x118c0fd8ab10159 0x21dc0d781b113d2))) (q (q (w 0x63c139818b0102 0xd0c2098633010e 0xac5cb8429084a 0x148c03a8b470a96) (w 0x109c02b85490a42 0xae0208053005a 0x1063b082bf0d2d 0x1ee43b981a30d51)) (q (w 0x2ffc530869280a7 0x15e20985b904f6 0x76c3c3843b0b21 0x109c2098697058e) (w 0x87c02b40758852 0x2e7413c8129123e 0x1d43be40578056 0x29843dc40758826))))) (q (q (q (q (w 0x1dc2040c77d0d3a 0x2d840ed843b0cde 0x16e40e6802300c6 0x21620980810686) (w 0x1a9203ac0750f11 0x1a9c485843b0426 0x1ab435482c710ea 0x10c40408075010a)) (q (w 0x14ac48f82ab1596 0x2e7402b8125024e 0x104c0158429084e 0xfcc2dd40578046) (w 0x175c333867503de 0x34440883350a4a 0x1a3434a86990a26 0xdd435686970d52))) (q (q (w 0x14d43bb40758046 0x7340ed8b6113be 0x18c209802b0686 0x20403a85b90046) (w 0x204020802b0826 0x1d92020c413004a 0x104c3c8869b16c6 0x49c03b40758046)) (q (w 0x1d448f80818252 0x15c012804100eb 0x2e743bd82aa8083 0x104c09e8075004a) (w 0x10ec3ab40578056 0x1a4c14a8b7d07de 0x20cc2fe874f0eb6 0xaac02b801b0686)))) (q (q (q (w 0x104c015804113ce 0x2cec51e40758046 0x94218874f06ea 0x10400d841300ea) (w 0x2df203ac0230056 0xc84042c74f052a 0x17f402b891900ea 0xd0c020801b1066)) (q (w 0x29c2020c0230826 0x1c2c40885d71766 0x3443de87b10f1e 0x6c13d80230296) (w 0x2e426a823280af 0x10a421380758152 0x1a242e681ed056e 0x10402b869d01a2))) (q (q (w 0x27601184130056 0x1a5c04e80330d15 0xac00d80570d3a 0x27d419e40338826) (w 0x2762fe833f00af 0x1bf434a883300c6 0xd0c01987670ed6 0x8c02083830826)) (q (w 0x8c299859a8067 0xce01980418826 0x55c052c2c70049 0x2a60118429084e) (w 0x272056c0231405 0x1d3448f88330706 0x8c1a186f90ea6 0x104c581869300c6)))))) (q (q (q (q (q (w 0x104c14980ae813b 0xeac1798517004a 0xcfc19e82c3058a 0x1d4c3a588330bfa) (w 0x2b404e87570df2 0xd0c015869300c6 0x17f4042409d8046 0xd0c209809d1066)) (q (w 0x216209874f0046 0x1bca04ec2730065 0x2b601186ad135e 0x144c33e838d0ddd) (w 0x128461640ad815a 0x2c6011867d0dda 0x1bcc59b80c90b5d 0x2b405885131212))) (q (q (w 0xac2098033013a 0x8c012815706ea 0x21461b8032813b 0x2060128081013a) (w 0x109c1af8075123d 0xb40158b9d0852 0x1fec22682010036 0x1d604280330826)) (q (w 0x3541998aad0b81 0xb403a8ad7078a 0x21400d80330056 0x47c01e857880eb) (w 0x72445886f7067a 0x175c2c185fd038a 0x18c40888331006 0x1e3c385869d0046)))) (q (q (q (w 0xd0c04087bd0f62 0x20601580750826 0xca417484e106d5 0x10c419f832108d2) (w 0xd0c4198a3d0bfa 0x144c209877d06ea 0x21400d802b0f1a 0x18c0ab87870046)) (q (w 0x9404086970efa 0x21400d841300ea 0x6c35d40758046 0x11b423384408103) (w 0xac49187cf0b1e 0x1d404281350066 0x17f452e86c88067 0x1d41a180331066))) (q (q (w 0x1772019c02300c6 0xcc01a409d8046 0x1d40428081013a 0x10e2019c0750d12) (w 0x13dc0a7891713b6 0x8c150811500ce 0xc844ca8b2c80eb 0x104c19e81f305e6)) (q (w 0x8c01983650686 0x1f8c38c87e88103 0x6dc0e884dd165a 0x19441a1841300ea) (w 0x20403480351022 0xcc1b288330bfa 0xb1c3f140758046 0x10a421383430e32))))) (q (q (q (q (w 0x216011803306ca 0x1d204ecb230fd1 0x27403ac321096e 0x104c2388591010a) (w 0x13cc01983650056 0x13cc2098074815b 0x242c0cf845e80eb 0x1f8443a80430592)) (q (w 0x21403a81f30fd2 0xcc1b283430826 0x164203ac023015a 0xac03a80ad892a) (w 0x1d6019836506c2 0xd941b0802b0929 0xbcc19340b18066 0x2cb425b812510c6))) (q (q (w 0x11cc4a987b70642 0x2c42c887b50592 0x104c03a87bd0f72 0xcc1b2802b0686) (w 0x13dc51240758046 0x4940c68193064e 0xd0c2098321165a 0x1f8205cc03306ca)) (q (w 0x128a05dc09d15aa 0x67c02140e385f2 0x176c071809d0176 0x242c01583430102) (w 0x1ec4a888f310ea 0x9441985fd0172 0x8c209803306ca 0xac0a780ad013b)))) (q (q (q (w 0x2ee019836106ca 0xd941b0802b0159 0x126c59140ad8066 0x13dc0db84dd0086) (w 0x2ec0568081013a 0x19442fe80b900f6 0x1d401288111066 0xd9401583430826)) (q (w 0x28f2021c0230066 0x1d601183750a26 0x24bc3b887fb0eb1 0x941cb81ed0f6e) (w 0x1e8c3e98ab100ea 0xcc01587b70fda 0x104c2ac85850086 0x1d401240818046))) (q (q (w 0x2b2c2c880850fce 0xd9401583430e32 0x2e404080430066 0x164426840818046) (w 0x242c04087b90162 0xd94015841310ea 0x25b401180430066 0xc4c4c940438046)) (q (w 0x15ec2f98a1b0b5a 0x17f419d833f0072 0x154a01cc0231066 0xe9449b821116ae) (w 0x28f427d8a0b0072 0x134421d80250a26 0x199c33a890b0cc2 0x1ee440888750ca2))))))) (q (q (q (q (q (q (w 0x10c43de878f0e16 0x11341548ab10706 0xac01983650086 0x8c24b84130686) (w 0x33c17d83dc8103 0xfdc25f8556810b 0xcf4033857b0bd6 0x1f8c38b87cd1116)) (q (w 0x19d42fe80250876 0x10c4408883300ea 0x8c16282c90536 0x15ec22483d6813b) (w 0x20cc30b80851116 0x1f9c21d802506ea 0xb1404e87dd0e4e 0x276011829b0592))) (q (q (w 0x2b601589b30eed 0x26cc3b988850edd 0x2b403a80250876 0x21d42ac890b0b0a) (w 0x12c40a788950862 0x310c01a8a07119e 0xcec179833f00be 0x2ac41c18081013a)) (q (w 0xd94021844d0552 0x8c1a1802b0066 0x1a402b8c428103 0x20cc2fe808080af) (w 0x9c459740818046 0x110400d802d0096 0x2a43ac409d8086 0x29fc16640a98102)))) (q (q (q (w 0x15c24a80351156 0x2e1c2e6885d03da 0x1c6c3e8877101a2 0x27416380230706) (w 0xd8421484270152 0xd9422682a91562 0x11041a1802b0066 0x15e02180810cca)) (q (w 0x127c17e82f70bc5 0x254c25c88f308fa 0x1e3c38587b712a2 0x10c402b87bd0f62) (w 0x11341548ab10706 0xd0c01580330086 0xae01180810826 0x127c19e84bb1459))) (q (q (w 0xbe42fe88f3058a 0x1fa441989510516 0x1ee43d2871f0faa 0x2ac41c184310056) (w 0xd94021844d0552 0x20420983430066 0x74c594402b8046 0x10e035897a8067)) (q (w 0x83202bc43b0725 0x7e4012408189e6 0x2a60fe8024813b 0x92056c5230049) (w 0x143401240b18a12 0x2ee21d80248173 0x1102071c8450049 0x140c01240e589e6))))) (q (q (q (q (w 0x3c6283802481db 0x108207fc5010049 0x8c20e41098046 0x4ee0118536823f) (w 0x9209ec3790049 0x8c2a8414786fa 0x616011855682c7 0x107a0c7c0230aa5)) (q (w 0x8c2aa41918046 0x65610080248327 0x920ccc4f30411 0x80c012419f8a42) (w 0x716279843e8347 0x920edc4f31241 0x25bc01241e1863e 0x796011880e83c7))) (q (q (w 0x21920f9c9230049 0x284c01241f98046 0x7f6404802483f7 0x2042100c0230ced) (w 0x8c40b42038046 0x83601186368413 0x21d2108c0230ab1 0x8c1cc42138046)) (q (w 0x9160118950844b 0x92130c02304c1 0x20dc012427f8556 0xa2601184f4850f) (w 0x26b2145c7370049 0x174012428d89e6 0xa4e011881a80bb 0x92155c9c50049)))) (q (q (q (w 0x13cc23d42bf93c2 0xb1e011881e858b 0x28f2165c4f30b9d 0x261401242dd8046) (w 0xba6011897285cf 0x9217ac4f31669 0x8c4c942f7973a 0xc4e51a802485f7)) (q (w 0x25c218ac0230b99 0x8c47b43198046 0xc864ba8024863f 0x92191cbc10049) (w 0x8c52643298e72 0xcce0118c5e8657 0x26221adc02311a5 0x8c2d9435f8046))) (q (q (w 0xdae20d802486c3 0xbaa1b7c9450049 0x250401242eb8046 0xdce51c802486e3) (w 0x32a1bcc9e90049 0x92065c0250046 0x8c4a6437b8a0a 0xe06492802486fb)) (q (w 0x277a043c0870049 0x8c060438d8046 0xe56279860c8183 0x29c21cbc9870049) (w 0x8c0ab43998046 0xe76011870682af 0x921d0c0231819 0x8c24743a38cf6)))))) (q (q (q (q (q (w 0x94e1298024874b 0x921ddc4f30845 0x8c045416d82da 0xf0e1ef80248117) (w 0x28c21e2c3c50049 0x8c19a43db89e6 0xe6e1cd8024866b 0x921eec0230979)) (q (w 0x4fc01243df8902 0xfc627984c2827f 0x921b4c3690049 0x13cc0f443938726) (w 0xff60118b6083d3 0x25a200c0230c45 0x8c5eb409789e6 0x106e2b08024880f))) (q (q (w 0x18c220ec9970049 0x8c26b441f8046 0x108e279844a8843 0x15c2212c4f30fed) (w 0x8c0c1442789e6 0x10a63fd80248307 0x1fa216c7330049 0x8c147407f8046)) (q (w 0xb6627982d8851f 0x9221dc023138d 0x8c4b6431d863a 0x93612680248047) (w 0x92142c2850049 0xb6c012443f8aea 0x20e041802485b7 0x92057c0af0049)))) (q (q (q (w 0xb401240e981d2 0xa60148024805b 0x92025c04b0049 0x3dc10d402580ae) (w 0x86e400864880af 0x19d2030c1d700c1 0x1444220c1930406 0x112e0e8800c8893)) (q (w 0x1d42232c60b00f1 0x1d42233c75b0ad2 0xebc2cc426584ca 0xad41e944698db2) (w 0x11ee101861c87a7 0x1d4223ec3c70d6d 0x11f436c83af0b32 0xfe4209874e8903))) (q (q (w 0x80c33a86d9141e 0x11a43a884810ebe 0x11a6209869087f3 0xf745f144818c16) (w 0x7bc11d85a10b8e 0xeac164865305ba 0xa0c13787470902 0x19d403c86f90ea6)) (q (w 0x4ec0a682130cc2 0x24dc28982030cce 0x10d211dc3f9075e 0x16942b78bb31316) (w 0x15dc260820c8507 0x63e0c782830c72 0x179c21a825f0419 0x63c0f885c30bca))))) (q (q (q (q (w 0xb4c32982dd08ae 0x1d2c37c87530756 0x161410986610cea 0x199c09d814d0422) (w 0x24dc11b85130406 0x8ec3a48469075e 0x63e1d780790c16 0x63e0c7847d0ebd)) (q (w 0x56e0c7815b0ea1 0x15bc06789bb01e9 0x2de42f482d107da 0x7c603c86170b06) (w 0x1cf20adc15b0e9d 0x32c3a3423b8056 0x167c10840cb8db2 0xa0e1e3828484bf))) (q (q (w 0xd7a058c36d0161 0x24bc068811302fe 0x8e460e87471202 0x1d7c3a988b11772) (w 0x80c2eb82110b0a 0x1d22089c4130e9e 0xf42089c1131382 0x104211cc74d016a)) (q (w 0x252169c3d104ee 0x8e416940ef81de 0x1514056854b0056 0xbc407742d38226) (w 0x3f421788e705a6 0x3be3aa874d0056 0x1524169c2350719 0x7443a483d1015a)))) (q (q (q (w 0x44c07781b703aa 0x64a077c11308fa 0x8e435b42dd910e 0x122c2a2854b015a) (w 0x3f423e842f11ce 0x44c3aa874d0056 0x1adc17980288473 0x2942fe8b890eb2)) (q (w 0x8e43ab86850592 0x10bc47384cd0eb6 0x3f43a6875508fa 0x44c209874f0056) (w 0x1d22014c0ef0e56 0xff41be874704de 0x1a401481b70422 0x104c3a780ef0e56))) (q (q (w 0x122c0e281868053 0x1d7a052c2c50be2 0xbcc3a380a51386 0x103c30b83d707b2) (w 0x1d6403c83e911ce 0x63c0ab8375085e 0xac209874f0052 0x10407e874d0eaa)) (q (w 0x1ff44bf4029983a 0x2961ba83348083 0x244a077c9670179 0x324028411382c2) (w 0x77c02c80948193 0x17f42d688d6812b 0xec41da807905d2 0xf543a587530526))))))))) (q (q (q (q (q (q (q (q (w 0xf420c3c497069a 0x11e20efc37300fa 0x15ec2ff8067065a 0x8e62f5888d1112) (w 0x1a8c084831707f6 0x1d2c37c8753074a 0xadc173426f87aa 0x144409d81e308e2)) (q (w 0x20141d6836d06de 0x9bc30e86210c0a 0xc740ef875f1106 0x105c3aa874d0176) (w 0x1a8c1a2823883bf 0x1d4c3af8883070e 0x105c1ea874b0df2 0x23fa0f1c07910b2))) (q (q (w 0xf041ef819f0862 0x1adc1c1813d03c6 0xcfa11cc2131216 0x9be1a1835d052a) (w 0x10c422d847109d2 0x260a162c8fd098a 0x220c0f183a5070a 0x216430584170ebe)) (q (w 0x1c743a441e380f2 0x1d544e683590a96 0xb040f1848d0e9a 0x177c4858239058a) (w 0x1e410882130bfa 0x1d5c35b87550e9a 0x1d1c0c3875b03be 0x61c2098750830f)))) (q (q (q (w 0xcdc0ae8a66830f 0x31c11e805100ce 0x1d442cf80290db2 0x15a410888c910d2) (w 0x1d2c37c8b87044a 0xea424b875b0e8e 0xb243ab81fd08e2 0x291a0aec1870586)) (q (w 0xc4c22980051566 0xb0409e81f506de 0x7f40ae88fd0912 0xb0c16487570176) (w 0x4f63aa874d030e 0x174c0aec63f0419 0xfec402813b05ae 0x17a41098293062e))) (q (q (w 0x11545b8875f1672 0x1d441d7874b0ea6 0x61e072875b031e 0xebc0efc3430525) (w 0x1ada0f1c18f0ea2 0x8363a68755139a 0x1d4c5d28b3902b9 0xd240aec75f0e96)) (q (w 0x84c149820d100a 0x1d4422a83af0bd2 0x1a4211cc4d3031e 0x83443d875f03e2) (w 0x1d4c1d7874f0426 0x63c3a8874b0df2 0x231c24984ee83e3 0x1d6c349823903b2))))) (q (q (q (q (w 0x7c440a8569069e 0x78c3a883af0526 0x78e0c7820d079e 0xf4a0f8c5df0a15) (w 0x8360f1818f002a 0x19b211cc18f04c9 0x78c21888fd030e 0x63c3a886590e9e)) (q (w 0x99611c875b075e 0x14b40c384770ead 0x994109890b041a 0x8e41a48ba50c7e) (w 0xebc2f487530526 0x61e3a5818f0ea2 0x61c18184c50661 0x1d6c1a7869300b6))) (q (q (w 0x1d3c1f483430472 0xebc32c85e90526 0x78c0c7875107f2 0x8360ec865c830f) (w 0xd341a7875b0d26 0x63c3a883af0526 0x133a11cc18703c6 0x1a4a132c1e3031e)) (q (w 0xd3c192875b17ea 0x3741b683e70ad2 0x21ec1a1815b0856 0x17a4109829307d2) (w 0xfe41d782650472 0x61c0f1818f0ea2 0x35c06d86fa82b7 0x76407b80b3153e)))) (q (q (q (w 0x15a41a7875b0d26 0xa4c1a185e907d2 0xf340c383f9075e 0x1d440f182bb056a) (w 0x2c1c4ae40b3831e 0xfac06882d1111a 0x2cc3a7869107fa 0x894149887b113e)) (q (w 0x1d4c1d785e90426 0x63c3a8874b0df2 0x56c3a381e3061a 0x56e10c81988167) (w 0x61e15c844f10a1 0x6bc5d6816501c9 0x63e09a8a7b0366 0xb020c3c44d030d))) (q (q (w 0x6661e586150cba 0x63a0f1c2b30311 0x2a440cc418f830e 0x12b20ccc8c71296) (w 0x74c50489b50442 0x90c5ae882e8433 0x17642f84187830e 0x1b5419342399142)) (q (w 0x13c41b281a084cb 0x49c09481b7037e 0x7043eb8451089e 0xace11a866a8343) (w 0x22a15cc1b71611 0x684480408b846a 0x4b42e48a4a8343 0x242c15c82310fae)))))) (q (q (q (q (q (w 0x2ee41098901046a 0x113c226858f1702 0x4a40938a7d0eaa 0xae40d080348573) (w 0x686093812914fa 0x4a40938a7714f9 0xb0e11a8bb88573 0x5436342c5845e)) (q (w 0x6dc15c42d18342 0xd545d442b99612 0x1c4c22184b900fe 0x29f40d087c10f2e) (w 0xae43eb81270252 0x1fc13287d280ff 0x29f4226842115d6 0x1a142fe81a10f82))) (q (q (w 0x4a409382b90fae 0x2e0410185d70ca2 0x1d5203fc129024e 0x113c22682d10b1e) (w 0x6c3aa407f80fe 0x9dc53d407f80fe 0x1fc160412780fe 0x68603f81fa8253)) (q (w 0x32008c07f0021 0x1fc003400d80fe 0x7ee03f8678800f 0xa2a132c07f1399) (w 0x1fc392428b80fe 0xb0603f8a928573 0x2cc2168c07f14f5 0x1fc5a042d780fe)))) (q (q (q (w 0xc3603f8aa685e3 0x30da18bc07f0cd1 0x1fc5b2431d80fe 0xbfe03f82fe864b) (w 0x3172196c07f0811 0x1fc473433180fe 0x9f603f827c86ab 0xd5a1acc07f0c11)) (q (w 0x1fc01f435780fe 0x21e03f8086807f 0x8ea182c07f0609 0x1fc323423b80fe) (w 0xd9603f839686bb 0x5420d6c07f0359 0x1fc29c415180fe 0xd9e03f836686e7))) (q (q (w 0x10721bec07f163d 0x1fc2ca438380fe 0x3a603f80e8870b 0x9321cbc07f1061) (w 0x1fc225424d80fe 0x66603f81988783 0x1d4203fc07f0431 0xe3c28f42198036)) (q (w 0x263449e8bb91202 0xf2e0a383a2871f 0xf3603c85fd0939 0x17f40a783f50361) (w 0xa7414d80790742 0x9d409343cf8542 0x8043c7412783ae 0x1a3c18243d38826))))) (q (q (q (q (w 0x127a182c1d700c2 0x23cc22d833b0ac6 0x84c122890b10ba 0xf76150829d0536) (w 0xa7c14e829b0401 0xa6c01187f887d7 0xa6c3a243ed853a 0xfb43c943f5853e)) (q (w 0x2fda1f6c7a50826 0x2cbc25a43f9898e 0x10261fc832507f2 0x260a208c8150d79) (w 0x941d7879d08ca 0x10763a5829f050e 0x290c41681a30ba9 0x102418386bd0492))) (q (q (w 0xfb43a58411083a 0x74c0c38a408813 0x10441ee83cf0f3a 0x10243d083ed0e96) (w 0x1e4c23283f4830f 0x61c3d643cf8826 0xfac3c74187879e 0x294c1124187830e)) (q (w 0x61e0c3829f0542 0x20e21e7c4531485 0x61c10981ed1216 0x1d2c150829b0f3a) (w 0x1e944cd8698830f 0xd043fc834f00be 0x8c14e829b0676 0x1cc43a581350f26)))) (q (q (q (w 0x302011c187079a 0xa6c1e941878382 0x8e011829f053a 0x10144aa80df022d) (w 0x81a14dc1330cc6 0x81e10e84530096 0xa2c18480e90289 0x81c13f82b70576)) (q (w 0x4dc09c80bb0646 0xa2e00180050712 0xa2c02e82070645 0xe2409c80050176) (w 0xc8c1bd8082840f 0x20e1bc80bb0626 0x940fa8ac7015d 0x26dc30c81a90152))) (q (q (w 0xde4041800b027e 0x2ec523802b06ca 0x96103838903fa 0x5144db84a90879) (w 0x1344e740838852 0x2c20d832706e6 0x9409a80bb0106 0xd9c0d040258712)) (q (w 0x296c0948a290452 0x93402040838176 0xdfc04183130342 0xb8c184800b0646) (w 0xe0c194812905be 0x9415180bb14b6 0xc2400182cc8083 0xadc0128a5b0652))))))) (q (q (q (q (q (q (w 0x2b0a020c0bb0082 0x41c00280210a82 0x2b0416682e70096 0x2ec1c9808704fe) (w 0x2b040d0404b804a 0x1cc15a804b8096 0x1ca041c0250176 0x1ce05d80830576)) (q (w 0x138c07481b30289 0xb9c0018a510042 0xaac15b8025059a 0x10403984a90576) (w 0x12c01240218176 0x2c0ba404b8042 0x114c4bf83230852 0xaac160827f0352))) (q (q (w 0x2ec15a8a2905c6 0x63425480250546 0x12c010804100e6 0x14441f484408043) (w 0x17c47a402582da 0x167c35b823d13fe 0x31c028872b0422 0x10600d87470db2)) (q (w 0x12e03380cf01e9 0x37406a80d90645 0x9c41398007032a 0x20e169823080e7) (w 0x1dca054c1cd0719 0x149c09440af8722 0x23d4495803e819f 0x2ed427740d982de)))) (q (q (q (w 0x1a7c53087c681bb 0x8c435b40e98efe 0x58e42b8162827f 0x8ca0b6c1cd051d) (w 0xecc424417585ae 0x68601183750772 0x21744808a8b1175 0x2fe40e982f3048a)) (q (w 0x1c5a0a1c143036e 0x43e087811516a6 0x19c455b826f11dd 0x1d6c09681d30d02) (w 0x67c238863b08be 0x2ee411a85490a96 0x1d343ab87590592 0x242c20b8015075e))) (q (q (w 0x91442e88c90426 0x105c00a81430e92 0x50e14283d0822b 0x114a08ac3af022a) (w 0x1741f0810714b2 0x21a02ec0bb06d2 0x2e20d4c27104e6 0x7140d18129033e)) (q (w 0x4cc08b864d142a 0x24418183e1026a 0xfe4559803303a6 0xce263883b1096) (w 0x1b9434f80c70295 0x34a0a5c4130ed2 0xe1c0a5419f84be 0x22c5dc419f833e))))) (q (q (q (q (w 0x1a4c00d86970117 0x2bd41a78695018e 0x27ea0cfc14b033e 0x290c14a41cd8806) (w 0x1a8418d823d03da 0x2bd41a786950d1a 0x1cec08441f58046 0x1b6c36980f5019a)) (q (w 0x73420183ff0dce 0x67c0a581f50322 0x11ec01182110b3e 0x18c11e86b88297) (w 0x1a2412f814b0d5e 0x404075419f8296 0x736063808a81d7 0x6dc0a784f70479))) (q (q (w 0x1e4480835f0b06 0x55c3da40c7818e 0x8c4e941f58fc2 0x1b2407d842e83fb) (w 0xfdc0fe83ad075e 0x1f3438b83e907e6 0x275437580850c16 0x79a103c0790c2e)) (q (w 0xbcc532851504e2 0x81c1ec83d70ede 0x1e430b89d50dd6 0x7143da802b06ea) (w 0x140cd891a83cf 0x281c45342078132 0x175c2cb823d00be 0x8d41108373128e)))) (q (q (q (w 0x6c3c4822f0466 0x88410380348443 0x30c1b886650172 0x37c3b9809b0132) (w 0x8f204cc0d70dde 0x7bc0bf8149006e 0xd7c56782050b06 0x1f5438f8079062a)) (q (w 0xde01186ef0ee6 0x37c061801b0132 0x1d6a04cc75b01ae 0x26402880c70312) (w 0x37c06b87730dde 0xe440bb40998186 0x68c22480b88137 0x12943f440df828e))) (q (q (w 0xfa41f382f30956 0x91433a88f30326 0x6f40a784310406 0x2e42888099020e) (w 0x4c002800b01c6 0xe943f84149828e 0x5de1f484130f8e 0xf9c1f480df0eb5)) (q (w 0x2640a783a105e6 0x1fa40a381070862 0x26840e884f681bf 0x7f419d8341018a) (w 0x12941118159006a 0xffc1fd83e705e6 0x1c7c056844107d2 0x104c3e380990faa)))))) (q (q (q (q (q (w 0x144421881490ee6 0x23cc03c85fd0172 0x51c08387e9048a 0x29242bb40df81be) (w 0xaec0ac81530ade 0x2c179830b094a 0x54e011824511e6 0x5340a9817707cd)) (q (w 0x1fc4476813b0412 0x1f5438f87e901be 0x5243b984130132 0x187405c85110862) (w 0x51c08382030cce 0x8d4115875a81bf 0x5263f888ed0412 0x178431f8ba50325))) (q (q (w 0x52429680390692 0x1f8c07c8461025a 0x207406f84970176 0x144410182450cea) (w 0x1c7c08380b90862 0x1f1c0a383d50faa 0x1d6a01cc0230826 0x2c5201cc0390346)) (q (w 0x2a3205cc8150492 0x63c09a81d1047e 0x3dc04b40df8016 0x1bbc4d083e900b2) (w 0x23b40e683870bd2 0x1b3405c80c50fe2 0x21040fb87890ee6 0x104c3e3875b0036)))) (q (q (q (w 0x1400580130072 0x3e60ad8038812f 0x26e00581ff0135 0x1d6a01bca1d006d) (w 0x5a413441498cb6 0x31604c8149018a 0x264062809b0eb5 0x26c420875a8137)) (q (w 0x26e0058013000a 0x13ec2198a590fd1 0x1f8c0e282250cbe 0x1b3440a845301be) (w 0x144410e81ed0072 0x25e04d80f9012e 0xdc19a80a3013d 0x25c01c809b0132))) (q (q (w 0x92417787f0806f 0x6c1178789046a 0xe63ad86cd012e 0x25e354806307f9) (w 0x2c0400d808b0f11 0x9a204cc7730072 0x26406a81ff062e 0x175c38e400b8016)) (q (w 0x2e005875a8133 0xbd436684590fe1 0x1ee41ba867d0a22 0x6c3c480390dde) (w 0x1d6a04fc00b0eb6 0x27c005802d0036 0x27e01186e08017 0x15ea051c0230af1))))) (q (q (q (q (w 0x8c15640c58046 0x37e011888c81ab 0x15ca07cc0230add 0x8c50c41498046) (w 0x54e0118a3a829b 0x2ea20acc0231749 0x8c28d415b8046 0x5fe0118ae682ef)) (q (w 0x20c9c0230801 0x8c0c140018046 0x1ce03983808047 0x238a0c1c01b03c5) (w 0x4e414641e396f6 0x1d244b4869283df 0x29020fbc75b0eb2 0x81640a81ff8492))) (q (q (w 0x231408b804f01c1 0x2054124882d0462 0x5bc0ec8912840f 0x3e406f42098ffa) (w 0x5342d6817e843b 0x1e1c06885fa8443 0xe34111c7610efa 0x2d403681b7006a)) (q (w 0x1ab205ac2350012 0x192434686a102ee 0x1ee20bbc2030ca2 0x6240bb877307fa) (w 0xfa405a80710336 0xbb424a842f059e 0x11c402f802b0826 0x95c07d801f08da)))) (q (q (q (w 0xb45a28233042e 0x6c002801d051a 0x1c40e989f8816b 0x95c07d80b5012a) (w 0x8cc10b80170056 0x74146802d168a 0xe8204ac01b000a 0x20f434a40b585f2)) (q (w 0x16042eb83510b2e 0x53c0d781b70cd6 0x62402986c1016a 0x3f403886cb0336) (w 0x9242458355085e 0x11c404a84870a86 0x24218866508da 0x7c02f84130056))) (q (q (w 0xa340168b45046a 0x1c600d8005003a 0x1c42378bb90e29 0x8d400f805f0826) (w 0x7e00d801d168a 0x7c21682c31689 0x6c002801d051a 0x2d14119821704f2)) (q (w 0x2ec200fc01b003a 0xe34038c035036e 0x74404640958416 0x9040818093000e) (w 0x9e015801b004e 0x6c36680950d75 0x1e241f78696811b 0x29fc40940958f0a)))))))) (q (q (q (q (q (q (w 0x1a74497866b03da 0x80c2eb80a90d2a 0x254029822510d2 0x6c11a808d004e) (w 0x104c03c85fd003e 0x204c0818092804f 0x1c8403481a5036e 0x20b401a8231025a)) (q (w 0x24bc36040538056 0x21e400f80530d72 0x104c1128869048a 0x14e013822f03da) (w 0x1e243c6899d116d 0x9c0298a8b0f0a 0x9e00d8245103a 0x88c029c1ef0041))) (q (q (w 0x104c002801b0312 0x42c119408d804e 0x24e11288690272 0x1d40104095804e) (w 0x104c58c88210862 0x1d40f8803480eb 0x2543b987770422 0x9c09c801f0006)) (q (w 0x175c29f4075811a 0x104c03a87b90406 0x1ae2013c08d004e 0xc410827d045a) (w 0x4e4013801f0012 0xd6c34a40758126 0x8d412083971802 0x1b6c35c80fb13b2)))) (q (q (q (w 0x175c03a80350192 0x6c04987610406 0x1d6013801f0056 0x7b4046c31f0f6d) (w 0x140f782330042 0x25620987670272 0x25401a80531041 0x14001813900ea)) (q (w 0x6ca029c01f0826 0x6c3be8133176a 0x7b4158808c80eb 0x23611882331626) (w 0x4b40d2895b08bd 0x1a417986c1011a 0x207403a80351716 0x1e412285fd10f2))) (q (q (w 0x2e4203ac7b50592 0x344028408d836e 0xac00f802700ea 0x9ea054c41300a6) (w 0x266c0a781b7109e 0xd409981b50366 0x6c03a80d10152 0x9c00f84130056)) (q (w 0x236c038402780a6 0x22c402580f91202 0x1e42c182030bae 0x1bf43b387610eee) (w 0x104c00d80270ed6 0x3ec05f4027803e 0x20b42138721005a 0x11641e3822f0462))))) (q (q (q (q (w 0x1400d82490c0e 0x4c434e4005804e 0x1ee2013c1bf0d2a 0xac0988bdb00ea) (w 0x1420986b9003e 0x27401f4053806a 0x4cc54684250466 0x24c35c40718006)) (q (w 0x1c401a8053012a 0x1435d8005003e 0x7b405240058036 0x1e3411981f30a26) (w 0x6c3be86bb0c0e 0x7e09c80050826 0x13fc393815713ed 0x185c3308513010a))) (q (q (w 0xdd403c8213014a 0x13e440384fe80a7 0x28c31785c5086a 0x55c04286b1018a) (w 0x198403c861706ea 0x26411840718426 0x7e00f81390406 0x4b40a78bef0421)) (q (w 0x6c0f9802d00e6 0xd5c0024073800a 0x7b404183ba80eb 0x84c330801b0466) (w 0x20e00f841300e6 0x20a042c02b0a5d 0xeec03a808503d2 0x198411981ed0036)))) (q (q (q (w 0x7c20980730426 0x8d40f683bb02be 0x175c00d82310466 0x1cc10986610406) (w 0x232041c01f0826 0x842042c2110b7e 0xac047408d97ba 0x23c2978642811f)) (q (w 0x1c8400e8085011a 0xac00d8083025a 0x55403a801f0336 0x14209800300ea) (w 0x7600f8073038a 0x2d140db82b30e29 0x5840da81af00be 0x7401a81330036))) (q (q (w 0x7c00282030bae 0x4cc0ba40738826 0x14039801d006a 0x1d6036899a80e7) (w 0x2a8c41581c50735 0x7401a813300e6 0xc2098005003e 0x260c28880b0800b)) (q (w 0x5242d5401d901a 0x10c0f5401f825e 0x15da021c17117f2 0x2cbc193407381f2) (w 0x2160a2817a8107 0xa8c08e874d0ffe 0x1afa046c119054a 0x47415187ff102a)))))) (q (q (q (q (w 0x1ebc289867c811f 0x70419540938c2a 0x24e1ba80930c52 0x18ac049808f0f21) (w 0x6c38183c3029e 0x11bc046812d006a 0x46408e82a30ffe 0x4640c5812b04e2)) (q (w 0x41a046c6fb011a 0x46408e82a704c6 0x24e00a86b2811f 0x1e8c0b4831d0d7d) (w 0x24c209870d02ae 0x47415280850df6 0x23c04240938232 0x24c08e8119054a))) (q (q (w 0x1bfc068835e810b 0x27243d1816f0127 0x4640a7824511e6 0x1c34046861b010a) (w 0x53c0478092812b 0x6ca047c0950e1a 0x24e00d81d50282 0x43431580231201)) (q (w 0x23c20987110bda 0xed41a2821c8047 0xfa408f82e90762 0x2164011886107ce) (w 0xa9c2f6810d00f2 0x1c4412c83d5054a 0x23c03387030826 0x17c04980f30232)))) (w 0x23404280630d36 0x238232 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,261237369112641546),(2,15100993671),(3,12081004679),(5,131956496031856),(6,12081004683),(8,12081004691),(10,15033811097),(13,1581239),(14,931034281038656337069954883672),(15,207187575709122570),(16,1058472921126355058),(17,6899852479377263607823),(18,15168413810),(19,8043618164837255094319),(20,15100985501),(21,1843409),(22,123707944304754),(23,9150643509288452178040),(25,1085496715094909101),(26,1425454),(27,594277414629845288768240484402),(28,131956093378672),(31,98967791960206),(32,106115355844764),(33,4868360197752703267972972536873099),(37,19193880587),(39,1121499123834839179),(40,385050),(41,1116955936352329778),(42,1121528810715930797),(43,542279700448223087761007190156),(46,616565172479403886803623993458),(48,9187564043224099520687),(50,1630361895557357579),(56,684610372124762170),(57,3689583026114474033162),(58,1085463728604979335),(59,123707139129459),(60,428),(61,1080992568060043376),(62,1121528813870399661),(63,9187564043225642967215),(64,837768498751094899),(65,129206173728940),(66,783720353205665926),(67,119858848432242),(68,12214992922),(69,100609676501018),(70,1040425531965784198),(71,981878736809967750),(72,1085496717443719341),(75,1080943082923057211),(77,1080984319642722416),(78,100617462112370),(79,1824024376250146892),(80,8855495625552461947053),(81,27179368458),(82,63779392675890),(85,1085473625619169455),(86,136905640812658),(87,1080964527627829306),(89,14564114547),(91,8855495625552461947050),(92,9187577558972528779417),(93,129208120270962),(96,15975704562301630013454),(98,27447803914),(99,4362559517),(101,837769596718956635),(103,9187582042779671871669),(105,1288165845353332856),(106,1805998431794724936),(108,1058448728514576526),(110,132506722107457),(111,1747451636638908488),(112,986391134678147211),(113,7158178972145177116786),(114,15705333875),(115,100617462104217),(116,1080987068757311584),(117,1121502421832638609),(118,134705409581170),(119,70427898814738445961920646),(120,124808731189362),(124,26105626634),(127,134705409843314),(131,124258908258418),(132,193520556769360),(135,24026857507),(137,8486344547104082747565),(138,616563659883116681634249449561),(139,873790146729820294),(140,873792345753075846),(141,873796743799586950),(142,124804368777350),(144,873793445264703622),(145,873797843311214726),(147,132504104591517),(148,116561924391106),(157,1693419988130267224),(158,1058466321439047794),(159,12349391000),(160,126456052375686),(161,9187451426293970837618),(163,120410684416114),(165,986390583445758096),(166,1842155871405654050),(168,12081045675),(169,100949217111485407524651042),(171,7718395995),(172,1824012831176761416),(173,1837523630058872904),(174,62478746290117686690466504409036292168),(177,194071587815516),(179,62129588412445),(181,435807790716356108556700885127),(182,4169432573506874384398),(188,1053944578930204810),(191,1837523630058840140),(192,9187564044875917033643),(193,127008626892864),(194,25502253148),(195,15975704588691049930766),(199,8523220019753480740979),(200,193520556802128),(201,123323420558933361764605981),(202,102816619585650),(204,75264524642108867918299280),(206,1288149352678916110),(207,120409006768272),(208,7018540703383969845598863781052450),(209,100617327632498),(212,119859318071410),(213,127005875413167),(214,981890834189615260),(220,1085473625417654417),(221,8633913992245639692430),(222,842266599142613106),(225,100954161410924687399796750),(226,15436898419),(227,123616834470152191827386402),(229,19194404878),(230,100609676501021),(237,1121523865061326963),(238,1117016964482875506),(239,14026547288),(240,1017928977057505394),(241,8633913992795529773191),(242,53332219740177),(243,8671005666267473272934),(244,594281949061075158250400653359),(250,1053968771272564838),(251,8855491103258720731216),(252,3579082731499056414746),(253,995415927595483293),(254,3689727158896816308234),(255,1121523313090617497),(256,50033282596934),(257,413),(258,1121523315506602137),(259,9187464943690929594521),(260,71032878422549702745907345),(262,9187564043224904753297),(264,432),(265,420),(266,9187564043776405815472),(268,15033966688),(269,911198830801367131686361899025),(272,826974172967211623360617824290),(273,8634058116780435963951),(274,416),(278,7158160958848662446218),(284,1121528813870399603),(285,8302025737250526142609),(287,9866182799),(290,424),(291,1117024664016584792),(297,5050916749138885196864423306862706),(298,9150639005139001606187),(301,1058442131310518411),(302,101712946683992),(303,287),(304,32438948806682),(306,1121515617918664857),(307,1441218405574451217),(317,981890284366463040),(318,8892389096105144869006),(320,183628039250000),(321,1121520014421336178),(322,1121515066619011186),(323,1121515066753458290),(324,63228831555672),(328,1085495065290580110),(329,6510280784),(330,12214992911),(332,136903694680245),(333,71032730817071915745009831),(348,12081062060),(350,13355960685452451438683),(351,68312389324404028293038194),(354,12282380353),(355,517972787932479526),(357,9187559539074112323699),(360,98967859093676),(364,1040432126954569774),(365,105563586183232),(366,27985346652),(368,1121523865665069209),(370,864793944402690076),(372,6510313552),(373,614090803520885369427733446712),(376,842273747042017434),(379,16644595826),(381,7785513052),(383,101167352152236),(384,12175328519691929477130),(386,9187564045425672986799),(390,106115422879919),(394,3959832602),(396,4966629390),(398,102816619528345),(400,1121520564311597170),(402,12081004715),(403,129207784521908),(406,72845861093901949281116299),(407,8523413677836462317741),(408,102816418078859),(409,206716307021912),(412,202317723664461),(419,1085496168560591049),(421,132506721845329),(425,13651613032277540233298),(426,1013431425616593053),(427,12550856876),(428,1121498023584948377),(430,986391135013650589),(432,1585403418746421345),(433,1085494517279621265),(437,15168086130),(439,1099007517198532722),(440,1017933924591100018),(441,12081004711),(443,1085496716772614289),(444,107214867447922),(446,1085466478256726191),(448,842273747041992818),(449,8671010165468115255410),(450,9187523495984113295513),(451,8120967248),(455,36271980955053269495324706),(456,1080966727188471920),(458,8523183987107499745395),(459,15503622316),(460,117277610963816738915106833),(462,6107144206),(463,1581208),(464,58830449360938),(465,14094344306),(478,1612416770911297606),(479,6774587281134563412350251209130054),(480,810745251450986635),(481,56524034345510701504708722),(482,102816619380850),(485,120408671150194),(487,1121531009671987353),(488,12215287980),(493,6899902032168378056819),(495,1121520566325100658),(503,183626025984017),(504,8634058116775671234586),(510,6107389966),(514,129205704024239),(515,11878801464),(527,12987624847057982636112),(529,203424281813093),(530,837770147750010995),(533,1540357528612438098),(539,194621209362531),(540,194621209395299),(541,14020966784803711713345),(543,100617461899378),(556,1121530462734835865),(558,1585333595798175824),(563,131956429209688),(565,119859250954267),(570,193521630584924),(572,103375628089504463544025158),(573,353),(575,1581243),(584,15906275499),(585,136355080093896),(601,193521630584920),(621,100617461899411),(671,1441278886633414721),(685,1117016964818419826),(691,1058470169796796589),(692,7584096344),(693,34760307036575886028849162),(702,12281389095),(703,1896072624640409638),(705,3514655),(719,3547423),(721,132505111371949),(726,183624683593798),(728,990912328102002771),(730,1121515066753458342),(735,3547439),(741,8855419045662937710639),(744,886440030163260558101455970394),(751,3547457),(756,6510313560),(762,136901479940249),(763,6899789433931222302854),(764,1288149352410480687),(766,3514703),(767,3187027),(773,3514711),(777,72846488553457116522078378),(779,3514715),(780,129207247470764),(781,1035908187906162790),(788,1080944184179867760),(793,131957033582792),(794,1058442681200550027),(802,3416427),(805,136904768413877),(806,1117025214578606256),(811,1504264404861722698),(812,6510305368),(813,1499317),(815,3416435),(817,1058470171944280203),(818,15705358563),(822,1053968768856645731),(833,1121528813870252205),(835,129204428840975),(839,9187564045425672847533),(849,193522167455817),(858,1504258906900275214),(891,19193348113),(893,100065357152390),(895,837749804301860922),(898,66195846789364493908664454),(900,8486511180290295414937),(902,981864992377716826),(904,1008886590141939808),(906,8634112174270018224142),(918,196823789404263),(950,102266662387770),(972,1049441529796853926),(973,12766200861178796597274),(1013,842269349196734603),(1022,1080993118353318063),(1024,9150621011627119288416),(1040,8633913992245169733770),(1046,101167352111239),(1056,7158178974346951868550),(1062,1585320401054597185),(1068,3514721),(1069,9150666051479267631279),(1070,3481935),(1076,3416379),(1077,1008908579233275962),(1085,3449175),(1087,792729753295634571),(1088,127005875388591),(1089,136354475720793),(1090,13208413754460270772294),(1093,3689758688492523159586),(1097,1058448728581857446),(1112,175929981149237),(1114,15503745190),(1115,13208413754460270542886),(1116,8634112177563386011744),(1118,842269899086766219),(1133,117269494144196338226946082),(1136,13208413755560453562471),(1138,1117015864971198553),(1140,122105197422654854925770786),(1142,1117024664016519257),(1143,8892393616199057277072),(1148,1085497268072161446),(1150,1085496717980950733),(1152,532528),(1156,136349106503695),(1157,3449191),(1158,123157852938387),(1161,1035927981665935530),(1165,1035928531555958918),(1166,106115020226720),(1174,28723388481),(1175,172629432950834),(1178,32438948675598),(1187,21475369016),(1196,132502963167313),(1204,508965587134193681),(1205,1040428282691068039),(1211,1085463728873414795),(1217,188023401283666),(1228,1085463729074946190),(1229,1085463728604979342),(1232,131956428898385),(1233,9150670557278186627245),(1237,1035929081647317126),(1242,1121530463808970968),(1247,508960090112999438),(1248,12953501853),(1253,96768768434215),(1258,190221619183645),(1270,132506990543021),(1273,7158129430352400441490),(1276,72846414644858892733243558),(1283,1058442131310518414),(1284,1121528813870317752),(1295,9150670557827942441133),(1299,1008921229120831632),(1305,7748434238013682426003),(1312,127005942538415),(1313,136901480038553),(1324,129207784300717),(1326,183625354706958),(1329,1080993118353318027),(1343,100617260753031),(1346,102816283992218),(1347,127008760971398),(1358,119857237205085),(1362,1058470170803527855),(1365,183624415182862),(1369,1085496717980590253),(1370,3506368),(1371,130303873360038),(1375,58639802126322834567553158),(1378,75264155684704996470218931),(1382,66195846802871445708161179),(1384,136354475475033),(1390,66496823744058005826723980),(1391,96768768655499),(1396,6510215197),(1403,3408064),(1408,1080983769819512859),(1417,8043613682685285965914),(1418,9187577558970179969199),(1422,1121530463808970936),(1427,136351522848888),(1431,15235186860),(1438,131957167513787),(1439,190223229870109),(1446,96218878623883),(1455,12081004696),(1467,123157383315552),(1468,66526963761232),(1472,126455918198886),(1477,183625354657839),(1478,96218878656678),(1489,1067480117562171565),(1493,1058470169058599051),(1498,1450049),(1500,532536),(1502,1085496717511073962),(1506,96768768688167),(1539,8744810635517526138919),(1543,12282405030),(1544,157236270161967),(1557,842269349196734606),(1579,1121521114201555097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084367 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12441db84eb05d5 0x5443d78493046a 0x1afc521822f01ce 0x53c130874d03da) (w 0x23437f8119055e 0xb1a011c02301e6 0x104c3ca4093825a 0x4640478023012b)) (q (w 0x80c33a81848047 0xfa40e583e68133 0x76427684b70132 0xd341a787a70d36) (w 0xa941538a5d0686 0x186c03c85fd0b06 0x23408c80850046 0xc62011c119012a))) (q (q (w 0x8c04740858592 0xcf418882e8811b 0x23e03c85fd068a 0x2563be80d10ec1) (w 0x1dfa04cc0d10115 0x9b40d640a99202 0x47408d81dc8163 0x2fe2b486cc816b)) (q (w 0xe82064c57f0425 0x76a073c03b007a 0x53207ec5450a4e 0x13c42041038752) (w 0xcc42fb8a84809f 0x90c14c410b96be 0x56c20c8102821b 0x17f42eb86750876)))) (q (q (q (w 0x6c35d80790406 0xed435886c5075e 0x46635b8ad10d86 0x1ae436080990d75) (w 0xe7c35b81190826 0x600080a4823f 0x4ae00d808b0d75 0x144c02588b10001)) (q (w 0x1ac436886c10d76 0x175c03c85830036 0x104c08f82590406 0x4aa000c6b70232) (w 0x13c085412b81a2 0x1abc09586b9021a 0x1afc360837513aa 0xebc00280790c2e))) (q (q (w 0x600081190826 0x1ada027c21f0531 0x6a401640018002 0x104c08f80010036) (w 0xe5a000c6b70232 0xc52085c27704ea 0x7b40ca86b901a2 0x43635b8235045e)) (q (w 0x97411781ed00a5 0x14e36880010512 0x1adc029810d1771 0x372029c6bb0d82) (w 0x199c1a1813b08e2 0x1b3406ec20316f2 0x1b4400085130ad2 0xf84193410d8d86))))) (q (q (q (q (w 0x32208cc0bb06de 0x14c408c86c90592 0x15a436680dd0a22 0x4fc117812d013a) (w 0x1b0c3688001046a 0x2ee420986b7021a 0x14e1cf86bb00a6 0x1b2c20981570d81)) (q (w 0x32635d810d00a6 0x7f421b80e701e9 0x180423c82c9066e 0xfec0ac80d50c5a) (w 0xd141a485830c16 0x196414980790bd2 0x1b2c35886c50002 0xf12029c0530192))) (q (q (w 0x1409586b9157e 0x6dc46d80350d6e 0x12c45880f91202 0x1e410185830bae) (w 0x1b0c209802d0d82 0x1afc35886c500a6 0xe7c06486bb0da2 0x14e56281288097)) (q (w 0x2e32064c0290059 0x14c02e40d582c2 0xf841c183df020e 0x2ec19382a50606) (w 0x1761de864a80a7 0xd2423c85ff01bd 0x21ec42e85ad07f6 0x84c12285e90526)))) (q (q (q (w 0x4360ea830c81cf 0x121c025864b0d6d 0x12c00085690d9a 0x2d7c0ef86828233) (w 0x46405f804b0002 0x212025c6c30002 0x15ac03380f5007a 0x21742d683491306)) (q (w 0x17a4149859f10f6 0xb241088213048a 0x402586c900cf 0x2fe36186b10d8a) (w 0x1b0c00086590d81 0x1b1400080e681eb 0xb241ea80bf0d86 0x12e07a804b0d92))) (q (q (w 0xa2435b812b00e1 0x12c20986c10002 0x6a409586b88003 0x1b04000802d0d6e) (w 0x61cf804b0826 0xd4c42d837d031d 0x541d381ab1102 0x89432f88830002)) (q (w 0x63c11a84068097 0x540c18a410356 0x134c0ae40718002 0x17a43af84670d46) (w 0x80c333861d08aa 0x12c038875100e2 0x121c03f82148097 0x2fc3478c56817f)))))) (q (q (q (q (q (w 0x3d6000807f1412 0x1d6c1a683bf08e9 0x3d63a9849701ea 0xd3408cc22108e9) (w 0x3d407280bf0eb6 0xed41d487530df2 0x17f4101861d0762 0x1d441ea83af00f2)) (q (w 0x12c0388015082a 0x1fc1a540bf8002 0x1d44233884d090e 0x400a87490166) (w 0x1c4101861d0096 0x3e41cc404b817e 0x33431385df00e3 0x1a4c1a781e508ba))) (q (q (w 0x1db203fc6f90ea6 0x198c000822d063a 0x36411f83da817f 0x3d60b78aa507ca) (w 0x1d9208fc1c50e8e 0x47c05fc0bf080a 0x8b413e411f838a 0x8c25a412b8002)) (q (w 0x4ac011c013054a 0x4ae331842500de 0x1d5c441875300cd 0x4be109890b021e) (w 0x268c08f82590256 0x5402581c5082a 0x242452e411f8002 0x1e41c385fd0fce)))) (q (q (q (w 0x47e025811f1342 0x543b480bf01e9 0x1d4205fc4150002 0x268c05f82590256) (w 0x10540e28001002a 0x5b205fc04b023e 0x18c05f87c71002 0x1dfc3e1869f0592)) (q (w 0x19a05fc04b023e 0x1ddc435876b0dfa 0xa6c489411f8ede 0x4c60ec816f1126) (w 0xb4209cc11f0ed1 0x8c09dc001045a 0x4ba09fc663084a 0x4c409f81458096))) (q (q (w 0x105405f81d91346 0x400a804b038a 0x268c098813f0ea2 0x12c0e2841503b2) (w 0x2fe05f8001002a 0x4c600085670639 0x71400080150272 0x17c4df809a8273)) (q (w 0xbc06c83db076e 0x5bc55282f307ca 0x7140008015023e 0x12c05f8139082a) (w 0xbe02581390ea2 0xd3416485ad02a5 0x23b43f3809b88ea 0xe431440d9876e))))) (q (q (q (q (w 0x43c06c85688073 0x84c48580790bfa 0x105401c83d5023f 0x2adc0b284ae8273) (w 0xb2445b812d0022 0x1e543e18711045a 0x109401c81390f96 0x71420a8663092e)) (q (w 0x84c4858001002a 0x1f8c3ea80668023 0x17f4087811f01b2 0x1d44109890b00f2) (w 0x964101861d0022 0x125c02580bf005e 0x4fa008c41507aa 0xbe0ec8ab30262))) (q (q (w 0xe142a4848d019d 0x81c10480f48073 0x2fe0e28001080a 0x1ad2017c02f0255) (w 0x17f43ab8693052a 0xd6401c40cf80f2 0x54132870905a2 0x2401140398002)) (q (w 0x76406780a88047 0x2fc0178039036e 0x8c0088ab311fa 0x105400080150cc6) (w 0xb2a017c04b038a 0xe60008249045a 0x1d5c087809b0eb5 0x1e42fe82030c3a)))) (q (q (q (w 0x125c02582131216 0x8c017803907aa 0x71420a86630022 0x1d4400080150096) (w 0x198c01180110072 0x71420a8001002a 0xd82008c04b005e 0x8b4593402f88f6)) (q (w 0x12d201cc0010f5e 0x2400982a5011a 0x1bac19686a48013 0x2e040e6834f045a) (w 0x1e7c3c2876f083e 0x1ab2009c001002a 0x34c19689090d6a 0x303a046c0010072))) (q (q (w 0xccc03340938126 0x199c087808d076e 0x1e42fe85830406 0x5400982131216) (w 0x1054101861d0002 0x2aac14940138096 0xcb4352834f00c6 0x1dbc30d81cd0dd6)) (q (w 0x1e42fe80010f0a 0x152c1de85b4811b 0x303a054c0010492 0x176109890b00ba) (w 0xbfc26d808d0592 0x5421280130492 0x4e02584150002 0x1e141db851301b9))))))) (q (q (q (q (q (q (w 0x117a05fc04b0fce 0x34e1648a5d12b2 0x4b44cc805f017e 0x17f450f8ab7031a) (w 0x12c109890b00f2 0x400a801303a6 0x41248054817f 0xa42009c013017e)) (q (w 0x34c22f805f08e2 0x2dda02ac1d30592 0x2adc27540bf981e 0x11c409680bf03a6) (w 0x22e4164845b058e 0x242c00987c50f86 0x54008804b0426 0x34c0fa40138002))) (q (q (w 0x84c48580790bfa 0x6bc09681b100be 0x541ab816103a6 0x81c50f40bf8002) (w 0x1e7a06cc001032e 0x4b405f80d900aa 0xd5c0e98161035e 0x1e410985fd1216)) (q (w 0x12c0098001002a 0x2fe0a280138022 0x152c4cd822701dd 0xd6400681410a92) (w 0x400a83af017e 0x11400180130096 0x10ac1f485b0808b 0x12402680450bd2)))) (q (q (q (w 0x12c03c860b0026 0x3bc2a54045882a 0x2fc006824f014e 0x25dc0cf8003075e) (w 0x10540008015008a 0x11c0a081b4801b 0x10ac1f4836d07ce 0x67c06d800d0bd2)) (q (w 0x54001804512ee 0x1e430580130002 0x2082001c4150096 0x6d2006c14100de) (w 0x5e05e80170032 0x3648981d90019 0x4bc12780b3002d 0x764003819f014e))) (q (q (w 0xc0bc8913001a 0x4c0008015082a 0x152001c0110096 0x84c48580790bfa) (w 0x4b414081b2801b 0x1e42fe8757001a 0x1c240c684ed0686 0x400a800303a6)) (q (w 0x4c3a880130096 0x360278b808007 0xf4422d847101f9 0x84c48583a90cda) (w 0xebc097800d075e 0x1d4c37c8066801b 0x12c0068757002f 0x44a006c0130022))))) (q (q (q (q (w 0x400a800d03a6 0xe02580030026 0xe00180130ea1 0x240410781c702b5) (w 0x1c5c3f18b8108ea 0x80c30e87850f9a 0x1fb404988e4801b 0x92402e82fe8027)) (q (w 0xed400683a90026 0x12c0088003076e 0x15a43f1400d8002 0x242c08780668027) (w 0x80c33383330426 0xf3c05c40198026 0x10540068019048e 0x36000804b0006))) (q (q (w 0x1f9c022c2490595 0x462024c1250002 0x1c9c3ee834d0752 0x17f4101861d11da) (w 0x1cb2026c3b700f2 0x9242a5823108e2 0xedc024804d809a 0x84c4858001075e)) (q (w 0xda024c04b0006 0x14440f680810966 0x91c1248b151486 0x80c30e80490032) (w 0x540258003082a 0x3600681250002 0x1bac1a681030325 0x1e143e687170026)))) (q (q (q (w 0x1e42fe82030c3a 0x41d7804c8033 0x642b482131216 0xe441ab816106ba) (w 0x400a8415001a 0x17d2006c04b0006 0x238416387cb025a 0x84c48580010592)) (q (w 0x343e287c30f8e 0x36008804b0006 0x116c07c844701bd 0x26c2d682fd0866) (w 0x43c23a82c90cae 0xec41da87570eb6 0x1e42fe82030c3a 0x84c485841507aa))) (q (q (w 0x46025800d0006 0xc00880170025 0x343a8800d0096 0x360d583968007) (w 0x25c05740118066 0xd4c54340178f72 0x89432f8005026a 0x175c29f80168033)) (q (w 0x2c4c52040178406 0x641ba8017072a 0x66c09a82d90022 0x4600184130002) (w 0x1a413d80270181 0xc7426389ec802f 0x84401580170002 0xc00880350826)))))) (q (q (q (q (q (w 0xddc32d83968033 0x6600180190056 0x2c04314817305e1 0x2e06185cb0016) (w 0x2541ce82e50639 0x1a400581870efa 0xd4002800100a2 0x6420982110022)) (q (w 0x5c401c400b8006 0xbcc05481a1096a 0xdd41448201075e 0x84c48586170bfa) (w 0x4603c82c91566 0x1c3448081b71755 0x403b84db0022 0x89432f8423000a))) (q (q (w 0x1df200ccab30826 0x43c00c80770022 0x108c109890b03ce 0x2acc20982250cbe) (w 0x46001800b038a 0x29416a838b1115 0xc3c2f983010512 0x2e2c52e803d018a)) (q (w 0x1a448d81ed021e 0x125c00281e700a2 0x84c48580790bfa 0x104c112865f0846) (w 0x4401a800b0006 0x2411680768023 0x405b80a102e2 0x61c04a40098826)))) (q (q (q (w 0x298c42040199602 0x1a448d8019167a 0x2401a821100a2 0x104c00581c50022) (w 0xc72004c003000a 0x23a2005c001032e 0x25445880118146 0xec276800b04aa)) (q (w 0x6940d381b70222 0x175c01a805100d2 0x108c10885bf0406 0x4b409a82250cbe) (w 0x104c0158a870472 0x240728003000a 0x55c04c87708017 0xb1c2be8946804f))) (q (q (w 0x80c2eb80270f6e 0x2541f840278592 0x104c00481f5004e 0x2f1402a40278006) (w 0x9c18e816103a6 0x17f400481f50002 0x2c109890b00f2 0x1e6201bc0030826)) (q (w 0x9c0698197025a 0x3040db84ed09de 0xdc01a80690e2a 0x84410985fd1216) (w 0xac00581f500f2 0x2e00480030826 0x7a43be81570f0d 0x8442df8069034a))))) (q (q (q (q (w 0x2a1c0968135006a 0x2407280050826 0x9c01bc0030016 0x275413986ec804f) (w 0x174201cc375057a 0x40928039008a 0x418e841300f6 0x1e4109890b0c2e)) (q (w 0x2c0fa82250c8a 0xc2098009006e 0xa42fc4009804e 0x2cfc36c400b8826) (w 0x1e430b80290e9e 0xc0048413004f 0x65c0b286128007 0x40dc824b05a2))) (q (q (w 0x2a740fc400983ae 0x6c1ba87511106 0x52c3a7846b0006 0xc140eb8009061a) (w 0xc00d8001024e 0xa644184668013 0x6c000814b01d6 0xdcc54340378006)) (q (w 0x9ac5974007800e 0x42c01b87fd04da 0x260018009082a 0x6c48e81d50111) (w 0x11ac0018001020a 0x97c0ce40398826 0xe41cb81cf0d0e 0x24001810b0826)))) (q (q (q (w 0xe420980b08073 0x2600180090216 0x42201cc26d0005 0x168c23d83431106) (w 0x6e4075824b05a2 0x86400d80010296 0x2ac00181d70216 0xa01dc00303ae)) (q (w 0xe4003803d84d6 0x1054085803b006e 0x1e004800301ca 0xc20980390359) (w 0xec235879a8077 0x104c08580790c2e 0xc00d8009000e 0x6c12f800a800f))) (q (q (w 0x1c0018015006a 0x62c16840078002 0x540eb801b0e12 0x75c080891d0002) (w 0x1052004c001002a 0xc0938009033e 0x260008015000e 0x2ddc16881d5019d)) (q (w 0x105401b827504ee 0x5400380030036 0xf42003c0090002 0x1c01e801b0072) (w 0x6c01340078006 0xe00384130006 0x412780ad1639 0x74c27640078006)))))))) (q (q (q (q (q (q (q (w 0x9d413b80868013 0x2684149400b8006 0x1d1c06386d8804f 0x6ac01bc00305b6) (w 0x220201cc001002a 0x2b7c01dc1210346 0xc0ec807505a2 0xea01ec135116a)) (q (w 0x2cbc0e88adf12d6 0x4d445a803d10b6 0x5401b803b8006 0xe420a80010296) (w 0x7fc0018252806f 0xf6000801503a2 0x1b643ac81670eb5 0xdc02981ff007a))) (q (q (w 0x52c00a8039072e 0xde20a80030002 0x1da400180c705b5 0xdaa01bc0370dca) (w 0x1d7a01cc0030176 0x1d243a3888300fe 0x400a81ab008b 0x78c1e581228093)) (q (w 0x1054024832d03b2 0x6ac1bc8037024a 0xa40018001002a 0x400a81ab0072) (w 0x15c1f183a28073 0xebc132802700b6 0x105401c8285000e 0x6ac1bc8037014e)))) (q (q (q (w 0x1d440018001002a 0x1e00080150356 0x5400180bb14b1 0x1dda013c3970002) (w 0xf9c0618387126a 0x1bc53f81ed01e2 0x2b7c2058343144e 0x74c47784ed11f2)) (q (w 0x2e8c20a832f0006 0x5409a81bb00be 0x25a435640398002 0x26841c387f10fda) (w 0x540c1803b0072 0x1c01383970002 0xd0c1a34039806e 0x1261f481fb0322))) (q (q (w 0x12409080d715b9 0x3dc02c832d12d6 0xdc03c804510b2 0x74c20a800306f2) (w 0xe40148001002a 0xe60038027072e 0x22c40e4806500e5 0xcbc34f84311202)) (q (w 0x5f400080150076 0x1c3c3bf87c5072e 0x177c3e587690f7e 0x9c11286450422) (w 0xe43a88039000e 0x10541028000804f 0xfa40b180488073 0x3fc037804707ce))))) (q (q (q (q (w 0x26d44f981370a22 0x60411f84b7156e 0x74c14884eb0332 0x400a807d090e) (w 0x7da022c003082a 0x5402980451342 0xc01c83790002 0x10540038397006e)) (q (w 0xe3c3ad4037804e 0x1d243a986f90eb2 0x14c2968037007a 0xc01c8001002a) (w 0x10540138007072e 0x1e01380390ea2 0xae404183e1020d 0x4ea013c003165e))) (q (q (w 0xde4d181d90c6a 0xbdc1168bb50c69 0xe600080150006 0x1b405a81a30589) (w 0xe40138a0704b6 0x400a814b05b6 0xe600182f7082a 0x17f41d48909067d)) (q (w 0xf603c8293070e 0x9c4d180e91342 0x1c00080150cb6 0x10c31a4045882a) (w 0x8b44168705060e 0x105400080150482 0x68c06b8a328087 0x96c0b580b5028e)))) (q (q (q (w 0xdc021802703a2 0x5401c804501ee 0xbdc00384150002 0xc09e40398006) (w 0x18ca01cc4150072 0x9940b88547177a 0xa1c11680ad0792 0x92420a80150006)) (q (w 0x68c11740438002 0x20b4001825b0242 0xaa40078022808b 0x2e40768662801f) (w 0x9c0d18033022e 0x3c0018a430462 0x54124882d082a 0xe400380430002))) (q (q (w 0x105409e8415001e 0xedc073400f8006 0x1a9435086ad0592 0xf41ea8003069e) (w 0x232011c007082a 0xd0c00989f90266 0x2e0420f83b703a2 0xdc400080150fce)) (q (w 0x1e442c80030cca 0x4e0038415001e 0xb443268c0700a9 0xe3c3f6402783b2) (w 0xedc47687dd0f1a 0x242c0098027021e 0x10fc03c85fd0426 0x1c00780230006)))))) (q (q (q (q (q (w 0x39a01cc001002a 0x9c01c82470666 0x1e42fe83d50592 0x84c48582030cce) (w 0xc21f8013082a 0x400a8007001e 0x7c02a40138046 0x1bdc13387c7019a)) (q (w 0x400a819b0436 0x160c38787c30f96 0x8442ef80790bfa 0x84c48582030ca2) (w 0x4844e588b6803f 0x9c0e8816b0f8e 0x2ddc00f869f01ee 0x1b942fe890b087e))) (q (q (w 0x73416480790426 0x1e543b487c30f96 0x400a80130efe 0x1c007866506e2) (w 0x39a009c4150006 0x1d5c3a988830592 0x7e20a83d50006 0x4c3a88013000e)) (q (w 0xf0443f803e8027 0xe3c3f1402380d6 0x1f343c287e1011a 0x3c33283710a5a) (w 0x20b420a8003000e 0x400a80130492 0x152c1d780e6804f 0x118422f844508e2)))) (q (q (q (w 0x9c1648231025a 0x412483d5021e 0x1054109890b0006 0x1f1a013c013000e) (w 0xfbc5bb812d00aa 0x1a7c2fe890b0462 0x1c4401180790426 0xdc441680270f86)) (q (w 0x5400182490642 0x105400786650002 0x39a007c013000e 0x45421583ab0ea6) (w 0x182c1ea80030002 0x1054007802780f2 0x3c3a88013000e 0x7841f18380800f))) (q (q (w 0x3e001811d0786 0x29fc007890d0789 0x54001819501c2 0xc92007c4150002) (w 0x24340de80d50746 0xafc37d8463028e 0x76445e896b09de 0xa4c1a1834f0d26)) (q (w 0x5400188830052 0x1c00784150002 0x4e003800f0ea2 0x1b456680e31509) (w 0x5843f58c2b03a2 0x105400080150006 0xc0a180008053 0x17f4081817e8073))))) (q (q (q (q (w 0xd3c496808f0526 0x1be43a98693052a 0x9941068466807b 0xf40148039075e) (w 0x400a87490e9a 0x1d440098007001e 0x7a009c007001e 0x1d440098007001e)) (q (w 0x105200fc007001e 0x1c0078013004e 0x1c0078751003e 0x4040208296800f) (w 0x400a814b03aa 0x52007c007082a 0x4e0038001021a 0x1c085800f005e))) (q (q (w 0x1b6200fc0070432 0x1844d0821915d2 0x42c00f825101d6 0x1c00d8001002a) (w 0x1c00d89c0802b 0x33c10c400f801e 0x6c00a800f0026 0x2d340374007800e)) (q (w 0x104c010800d0376 0x4d400380050006 0x322006c1ab0076 0x3600680070006) (w 0x1c20980170421 0xd54265823a801f 0x640db836309da 0xac02880f30182)))) (q (q (q (w 0x3c10882f7005a 0x104c001843f072e 0x40068035000e 0x1c2098222801f) (w 0x3401a800f0027 0xc00384130042 0x3600180070192 0x151428882dd15ed)) (q (w 0x103c15481290916 0x10bc1f48025081a 0x3ec015800d078e 0x1c0008003005a) (w 0x24421f8082801b 0xfbc1a0877305e6 0x1dbc34a82c900c6 0x1e42fe80030002))) (q (q (w 0x1a72007c0070826 0x1c2c3d887bd00e2 0x3c04580d1019a 0x3410885df04f6) (w 0x18b2007c0070826 0x10c421c801d013e 0xb2423988850672 0x1dac3bb876f015e)) (q (w 0x8b41b940158006 0x8d431a8231008a 0x44808947036e 0x10fc5038618802f) (w 0x5c3be83fd00be 0x242c0078037002a 0x182c2ef86510cce 0x1e410882030426))))))) (q (q (q (q (w 0xbdc209800d0002 0x3e24b8003000e 0x3e406088b111b5 0x1bf43b0877700d2) (w 0x5610885df0ed6 0x1ec43de82370021 0x24bc4a389010e16 0x1df2008c2110bbe)) (q (w 0xc400a80111822 0x246c0f681a30236 0x2ad457b858310d2 0x104c006800f006a) (w 0x1c002800305ee 0x68c011811a801f 0x1a540838017813a 0x214100806306da))) (q (q (w 0x1dbc3b882c905f2 0x1420980030ece 0x70a00cc0070cca 0x3cc09687b501a6) (w 0x6dc11a823101a2 0x9ec48089470116 0x84c48582110bbe 0x760038413001a)) (q (w 0x1c0028003002d 0xc2ad822e802f 0x6400b801c803f 0x5e00680790bfa) (w 0xd400980110029 0x104c57b8869002e 0xbdc08d803103da 0x7c0d18007000a)))) (q (q (q (w 0xc006800f0cca 0x3e00380030192 0xcc05080ed045d 0x104c0018283010e) (w 0x4124800708b2 0x344d54011801e 0x41248007000a 0x243194005801e)) (q (w 0xbec00b84b7055e 0x340028011045e 0xfa42098283010e 0x3ec01583c7085e) (w 0x9241708003005a 0x3c00084590a22 0x1c00180c9000e 0xc065874e8003))) (q (w 0x1c20980010036 0x400384130016 0x104c00181a88003 0x1c0168001000e) (w 0x847f0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h11 h15 h16 h31 h39 h43 h55 h59 h61 h62 h79 h84 h94 h95 h107 h119 h123 h125 h126 h128
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u12 := (R u43 (R u15 (R u11 Z519 11) 15) 43)
  have u9 := (R u43 (R u15 (R u11 Z525 11) 15) 43)
  have u3 := (R u43 (R u15 (R u11 Z530 11) 15) 43)
  have u27 := (R u43 (R u15 (R u11 Z531 11) 15) 43)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2084367 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z1274,Z2344,Z3703⟩,⟨Z386,(R (R u94 Z1552 94) u126 126),Z2670,Z3883⟩,⟨Z820,Z1877,Z2946,Z3987⟩,⟨(R u18 Z1083 18),(R Z2116 u107 107),Z3335,Z4071⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1329 82),(R (R Z2460 u16 16) u47 47),Z3760⟩,⟨(R (R (R Z483 u2 2) u9 9) u12 12),(R u34 (R u1 Z1669 1) 34),(R (R Z2722 u55 55) u61 61),Z3910⟩,⟨(R u82 Z902 82),(R u98 Z1932 98),Z2994,Z4010⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2163 98),Z3488,Z4093⟩⟩,⟨⟨(R u65 Z227 65),Z1423,Z2539,Z3800⟩,⟨Z617,(R u98 (R Z1745 u66 66) 98),(R u62 Z2768 62),(R Z3930 u12 12)⟩,⟨(R Z967 u84 84),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3112,Z4030⟩,⟨Z1191,Z2265,Z3553,Z4134⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1473 u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨Z664,(R u98 Z1827 98),Z2897,Z3948⟩,⟨Z1051,Z2055,(R u63 (R u62 Z3268 62) 63),Z4050⟩,⟨Z1228,(R u111 Z2313 111),Z3620,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1283,Z2362,Z3721⟩,⟨Z398,(R (R (R Z1629 u16 16) u30 30) u31 31),Z2679,(R Z3895 u12 12)⟩,⟨(R Z826 u79 79),(R Z1900 u103 103),(R (R Z2959 u123 123) u125 125),Z3992⟩,⟨(R u82 Z1103 82),(R u34 Z2128 34),Z3359,Z4075⟩⟩,⟨⟨Z185,Z1369,(R u111 Z2470 111),Z3765⟩,⟨Z498,(R u98 (R u65 Z1695 65) 98),Z2736,Z3914⟩,⟨(R u82 Z914 82),(R u98 Z1943 98),(R Z3016 u126 126),Z4014⟩,⟨Z1156,(R u43 (R u11 Z2179 11) 43),Z3498,Z4097⟩⟩,⟨⟨(R u65 Z237 65),Z1430,(R u34 (R u18 Z2560 18) 34),Z3808⟩,⟨(R u15 Z622 15),(R u43 (R u39 Z1763 39) 43),Z2789,(R Z3934 u12 12)⟩,⟨(R u18 Z981 18),(R u39 Z2016 39),(R (R Z3120 u123 123) u128 128),(R Z4035 u27 27)⟩,⟨Z1199,Z2269,Z3582,Z4138⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1499 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3860⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),Z3954⟩,⟨Z1058,(R Z2059 u103 103),(R u63 Z3272 63),Z4056⟩,⟨(R Z1233 u84 84),Z2329,Z3639,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1290 18),(R Z2380 u126 126),Z3735⟩,⟨Z403,(R u94 Z1644 94),(R Z2696 u84 84),Z3900⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2965,Z4000⟩,⟨(R u82 Z1114 82),(R u34 Z2137 34),Z3445,Z4084⟩⟩,⟨⟨Z194,(R (R (R Z1392 u75 75) u95 95) u123 123),Z2488,Z3784⟩,⟨Z605,(R u98 Z1731 98),(R (R Z2750 u119 119) u125 125),(R Z3920 u12 12)⟩,⟨(R (R Z941 u3 3) u27 27),Z1955,Z3086,Z4020⟩,⟨(R (R Z1179 u95 95) u119 119),(R u43 Z2224 43),Z3506,Z4125⟩⟩,⟨⟨(R Z270 u2 2),Z1439,(R u98 (R u82 Z2586 82) 98),Z3826⟩,⟨(R u15 Z634 15),(R u34 Z1800 34),(R Z2805 u126 126),(R Z3938 u12 12)⟩,⟨Z1027,(R u39 Z2021 39),(R u62 (R Z3198 u61 61) 62),(R Z4041 u27 27)⟩,⟨Z1211,(R Z2274 u107 107),Z3595,Z4143⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u94 Z1532 94),Z2647,Z3866⟩,⟨Z719,(R u98 Z1841 98),(R Z2911 u128 128),Z3958⟩,⟨Z1065,(R u43 Z2067 43),Z3318,Z4060⟩,⟨(R (R Z1256 u9 9) u27 27),Z2333,Z3665,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 (R u82 Z1319 82) 94),Z2446,Z3741⟩,⟨(R u65 Z449 65),Z1659,Z2706,Z3904⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1917 34),(R u62 Z2972 62),Z4006⟩,⟨(R u82 Z1121 82),(R u98 Z2154 98),Z3462,Z4089⟩⟩,⟨⟨(R u1 Z207 1),Z1412,Z2513,Z3793⟩,⟨(R Z613 u75 75),(R u98 Z1737 98),(R u62 Z2755 62),(R Z3924 u12 12)⟩,⟨Z963,(R u39 Z1971 39),(R Z3093 u59 59),Z4026⟩,⟨Z1184,(R u43 Z2231 43),Z3538,Z4129⟩⟩,⟨⟨Z287,Z1447,Z2604,Z3831⟩,⟨Z652,(R u34 Z1813 34),(R Z2880 u55 55),(R Z3944 u27 27)⟩,⟨Z1043,Z2051,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4045 u27 27)⟩,⟨Z1218,(R (R Z2299 u47 47) u61 61),Z3616,Z4147⟩⟩,⟨⟨Z356,(R (R u94 Z1548 94) u126 126),Z2655,Z3875⟩,⟨Z815,(R u39 Z1866 39),(R (R Z2933 u59 59) u61 61),(R Z3983 u27 27)⟩,⟨Z1074,Z2096,Z3325,Z4065⟩,⟨Z1265,(R u62 Z2339 62),Z3683,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R u62 Z2345 62),Z3706⟩,⟨Z388,Z1606,Z2671,Z3884⟩,⟨Z821,Z1886,Z2947,Z3988⟩,⟨(R u18 Z1088 18),Z2117,Z3337,Z4072⟩⟩,⟨⟨(R Z139 u75 75),(R u94 (R u82 Z1331 82) 94),(R u111 Z2462 111),Z3762⟩,⟨Z486,(R u98 (R u65 Z1689 65) 98),(R (R Z2724 u55 55) u61 61),Z3911⟩,⟨(R u82 Z903 82),(R u98 Z1936 98),Z2995,Z4011⟩,⟨(R (R Z1153 u31 31) u55 55),Z2166,Z3489,Z4094⟩⟩,⟨⟨(R u65 Z231 65),Z1424,Z2541,Z3801⟩,⟨Z618,Z1746,Z2776,(R Z3931 u12 12)⟩,⟨(R u18 Z971 18),Z2011,Z3117,Z4031⟩,⟨Z1192,Z2266,Z3559,Z4135⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u94 Z1478 94),Z2624,Z3849⟩,⟨(R Z666 u79 79),(R u98 Z1828 98),Z2898,Z3951⟩,⟨Z1052,Z2056,(R u63 Z3269 63),Z4051⟩,⟨(R Z1229 u84 84),(R u111 Z2315 111),Z3632,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,Z2364,Z3722⟩,⟨Z400,(R (R (R Z1630 u16 16) u30 30) u31 31),Z2681,Z3896⟩,⟨(R Z827 u79 79),(R Z1901 u103 103),(R (R Z2960 u123 123) u125 125),Z3997⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u34 Z2131 34),Z3375,Z4076⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R Z1388 u75 75) u95 95),Z2472,Z3771⟩,⟨(R Z506 u66 66),(R u34 Z1723 34),Z2745,Z3915⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u98 Z1944 98),(R Z3017 u126 126),(R Z4017 u27 27)⟩,⟨Z1161,(R u43 (R u11 Z2185 11) 43),Z3500,Z4098⟩⟩,⟨⟨(R u65 Z238 65),Z1432,(R u34 (R u18 Z2561 18) 34),Z3809⟩,⟨Z628,(R (R Z1793 u103 103) u107 107),Z2795,(R Z3935 u12 12)⟩,⟨(R u18 Z983 18),(R u39 Z2017 39),(R (R Z3122 u123 123) u128 128),(R Z4036 u27 27)⟩,⟨Z1200,(R Z2270 u107 107),Z3589,Z4139⟩⟩,⟨⟨Z329,(R u94 Z1527 94),(R (R Z2642 u119 119) u123 123),Z3861⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),Z3955⟩,⟨Z1059,(R Z2060 u103 103),(R u63 Z3273 63),Z4057⟩,⟨(R Z1234 u84 84),Z2330,Z3641,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1302 18),(R u127 (R u111 Z2411 111) 127),Z3737⟩,⟨Z404,(R u94 Z1646 94),(R Z2697 u84 84),(R Z3901 u27 27)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),(R u62 Z2966 62),Z4002⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3451,Z4085⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z1393 u75 75) u95 95) u123 123),Z2499,Z3787⟩,⟨Z606,(R u98 Z1732 98),(R Z2751 u125 125),(R Z3921 u12 12)⟩,⟨Z960,(R u39 Z1959 39),Z3087,Z4021⟩,⟨(R (R Z1180 u95 95) u119 119),(R u43 Z2226 43),Z3524,Z4126⟩⟩,⟨⟨Z275,(R Z1441 u84 84),(R u98 (R u82 Z2587 82) 98),Z3827⟩,⟨(R Z643 u9 9),(R u34 Z1802 34),Z2859,Z3941⟩,⟨Z1032,Z2025,(R u62 (R (R Z3199 u30 30) u61 61) 62),(R Z4042 u27 27)⟩,⟨Z1212,Z2275,Z3596,Z4144⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u94 Z1534 94),Z2652,Z3868⟩,⟨(R u15 (R u11 Z735 11) 15),Z1852,Z2912,Z3959⟩,⟨Z1069,Z2070,Z3319,Z4061⟩,⟨(R (R Z1259 u9 9) u27 27),(R u62 Z2335 62),Z3670,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1322 82),(R Z2456 u47 47),Z3756⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1663 1) 34),Z2707,Z3905⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1918 34),(R u62 Z2977 62),Z4007⟩,⟨Z1129,(R u98 Z2157 98),Z3464,Z4090⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1415 u12 12) u27 27),Z2525,Z3794⟩,⟨(R Z614 u75 75),(R u98 Z1739 98),(R u62 Z2761 62),(R Z3925 u12 12)⟩,⟨(R Z964 u84 84),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3094 u59 59),Z4027⟩,⟨Z1187,Z2240,Z3540,Z4130⟩⟩,⟨⟨Z288,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨Z653,(R u34 Z1814 34),(R Z2881 u55 55),Z3945⟩,⟨Z1044,Z2052,(R u63 (R u62 Z3265 62) 63),(R Z4046 u27 27)⟩,⟨Z1222,(R (R Z2300 u47 47) u61 61),Z3617,Z4148⟩⟩,⟨⟨(R Z378 u16 16),(R (R u94 Z1549 94) u126 126),Z2656,Z3880⟩,⟨Z816,(R u39 Z1867 39),(R (R Z2934 u59 59) u61 61),(R Z3984 u27 27)⟩,⟨Z1075,Z2100,Z3327,Z4066⟩,⟨Z1268,(R u62 Z2341 62),Z3684,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,(R u62 Z2348 62),Z3716⟩,⟨Z389,(R (R (R Z1627 u16 16) u30 30) u31 31),Z2673,Z3885⟩,⟨Z822,Z1888,Z2948,Z3990⟩,⟨(R u18 Z1089 18),(R u34 Z2122 34),Z3339,Z4073⟩⟩,⟨⟨(R (R (R Z165 u2 2) u3 3) u12 12),(R u94 (R u82 Z1332 82) 94),(R u111 Z2463 111),Z3763⟩,⟨Z489,(R u98 (R u65 Z1692 65) 98),(R (R Z2726 u55 55) u61 61),Z3912⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3001,Z4012⟩,⟨(R (R Z1154 u31 31) u55 55),(R u43 Z2172 43),Z3495,Z4095⟩⟩,⟨⟨(R u65 Z232 65),Z1426,(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨(R u15 Z620 15),(R u43 (R u39 Z1751 39) 43),Z2782,(R Z3932 u12 12)⟩,⟨(R u18 Z973 18),(R u39 Z2013 39),(R (R Z3118 u123 123) u128 128),Z4032⟩,⟨Z1196,Z2267,Z3560,Z4136⟩⟩,⟨⟨(R u39 Z310 39),(R u94 Z1479 94),Z2630,Z3854⟩,⟨(R Z670 u79 79),(R u98 Z1829 98),Z2901,Z3952⟩,⟨Z1053,Z2057,(R u63 Z3270 63),Z4052⟩,⟨(R Z1230 u84 84),(R u111 Z2317 111),Z3633,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,Z2368,Z3724⟩,⟨Z401,(R (R Z1631 u16 16) u31 31),Z2690,Z3898⟩,⟨Z830,Z1905,(R (R Z2961 u123 123) u125 125),Z3998⟩,⟨(R u82 Z1109 82),(R u34 Z2132 34),Z3392,Z4077⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1389 u95 95) u123 123),Z2479,Z3773⟩,⟨(R Z509 u66 66),(R u34 (R Z1729 u2 2) 34),(R (R Z2747 u119 119) u125 125),Z3916⟩,⟨Z917,(R u98 Z1948 98),Z3071,Z4018⟩,⟨Z1167,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3503,Z4099⟩⟩,⟨⟨(R u65 Z239 65),Z1433,(R u98 (R u82 Z2577 82) 98),Z3810⟩,⟨(R u15 Z632 15),(R (R Z1794 u103 103) u107 107),(R Z2801 u126 126),(R Z3936 u12 12)⟩,⟨(R u18 Z985 18),(R u39 Z2019 39),(R Z3123 u128 128),(R Z4037 u27 27)⟩,⟨Z1202,(R Z2271 u107 107),Z3591,Z4141⟩⟩,⟨⟨Z332,(R u94 Z1528 94),(R (R Z2645 u119 119) u123 123),Z3863⟩,⟨(R u94 Z703 94),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),Z3956⟩,⟨Z1063,Z2064,(R u63 Z3274 63),Z4058⟩,⟨Z1235,Z2331,Z3654,Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1303 18),(R u111 (R (R (R Z2430 u79 79) u103 103) u107 107) 111),Z3738⟩,⟨Z405,Z1649,(R Z2699 u84 84),Z3902⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1912 34),Z2969,Z4003⟩,⟨(R u94 (R u82 Z1119 82) 94),(R u98 Z2148 98),Z3456,Z4086⟩⟩,⟨⟨(R u1 Z205 1),Z1394,Z2511,Z3789⟩,⟨Z611,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),(R Z3922 u12 12)⟩,⟨Z961,(R u39 Z1962 39),Z3091,Z4024⟩,⟨(R (R Z1181 u95 95) u119 119),(R u43 Z2228 43),Z3525,Z4127⟩⟩,⟨⟨Z276,(R Z1442 u84 84),Z2594,Z3829⟩,⟨Z650,(R u34 Z1810 34),Z2871,Z3942⟩,⟨Z1038,Z2028,(R u62 (R (R Z3200 u30 30) u61 61) 62),(R Z4043 u27 27)⟩,⟨Z1216,Z2276,Z3613,Z4145⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u94 Z1538 94),Z2653,Z3873⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1854 39),Z2920,Z3981⟩,⟨Z1070,(R u43 Z2076 43),Z3321,Z4062⟩,⟨Z1262,Z2336,Z3680,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1323 82),(R (R Z2458 u16 16) u47 47),Z3758⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1666 1) 34),Z2710,Z3908⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),(R u62 Z2978 62),Z4008⟩,⟨Z1132,(R u98 Z2158 98),Z3465,Z4091⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1418 u12 12) u27 27),Z2537,Z3797⟩,⟨(R Z615 u75 75),(R u98 Z1740 98),(R u62 Z2762 62),(R Z3926 u12 12)⟩,⟨(R Z965 u84 84),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3096 u59 59),Z4028⟩,⟨Z1189,Z2261,Z3542,Z4131⟩⟩,⟨⟨Z293,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨Z654,Z1824,(R Z2883 u55 55),Z3946⟩,⟨Z1046,Z2053,(R u63 (R u62 Z3266 62) 63),(R Z4047 u27 27)⟩,⟨Z1223,(R (R Z2302 u47 47) u61 61),Z3618,Z4149⟩⟩,⟨⟨Z380,(R (R u94 Z1550 94) u126 126),Z2664,Z3881⟩,⟨Z818,(R u39 Z1868 39),(R (R Z2935 u59 59) u61 61),Z3985⟩,⟨Z1076,Z2109,Z3328,Z4069⟩,⟨Z1271,Z2342,Z3686,Z1271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1282,Z2356,Z3719⟩,⟨Z391,(R (R Z1628 u30 30) u31 31),Z2678,Z3886⟩,⟨Z823,Z1898,Z2958,Z3991⟩,⟨(R u18 Z1095 18),(R u34 Z2125 34),Z3341,Z4074⟩⟩,⟨⟨Z172,(R u82 Z1334 82),(R u111 Z2466 111),Z3764⟩,⟨Z497,(R u98 (R u65 Z1694 65) 98),Z2732,Z3913⟩,⟨(R u82 Z912 82),(R u98 Z1942 98),Z3007,Z4013⟩,⟨(R (R Z1155 u31 31) u55 55),(R u43 (R u11 Z2174 11) 43),Z3496,Z4096⟩⟩,⟨⟨(R u65 Z233 65),Z1427,(R u34 (R u18 Z2557 18) 34),Z3806⟩,⟨(R u15 Z621 15),(R u39 Z1752 39),Z2783,(R Z3933 u12 12)⟩,⟨(R u18 Z974 18),(R u39 Z2014 39),(R (R Z3119 u123 123) u128 128),(R Z4034 u27 27)⟩,⟨Z1197,Z2268,Z3581,Z4137⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1490,Z2636,Z3858⟩,⟨Z671,(R u98 Z1836 98),Z2904,Z3953⟩,⟨Z1057,(R Z2058 u103 103),(R u63 Z3271 63),Z4055⟩,⟨(R Z1231 u84 84),(R Z2327 u125 125),Z3637,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1288,Z2370,Z3733⟩,⟨Z402,(R u94 Z1643 94),Z2694,Z3899⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u34 Z2134 34),Z3415,Z4083⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2487 u128 128),Z3774⟩,⟨(R Z510 u66 66),(R u98 Z1730 98),(R (R Z2748 u119 119) u125 125),(R Z3918 u12 12)⟩,⟨(R (R Z938 u3 3) u27 27),(R u98 Z1950 98),Z3085,Z4019⟩,⟨(R (R Z1177 u95 95) u119 119),Z2223,Z3505,Z4100⟩⟩,⟨⟨Z244,Z1436,(R u98 (R u82 Z2583 82) 98),Z3823⟩,⟨(R u15 Z633 15),Z1799,(R Z2804 u126 126),(R Z3937 u12 12)⟩,⟨Z1023,(R u39 Z2020 39),(R u62 Z3194 62),(R Z4040 u27 27)⟩,⟨Z1210,(R Z2272 u107 107),Z3594,Z4142⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u94 Z1529 94),(R (R Z2646 u119 119) u123 123),Z3864⟩,⟨(R u94 Z717 94),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),Z3957⟩,⟨Z1064,(R u43 Z2065 43),Z3317,Z4059⟩,⟨Z1242,(R u62 Z2332 62),Z3661,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1316 82),Z2435,Z3739⟩,⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),Z2700,Z3903⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),(R u62 Z2971 62),Z4005⟩,⟨(R u94 (R u82 Z1120 82) 94),(R u98 Z2151 98),Z3460,Z4088⟩⟩,⟨⟨(R u1 Z206 1),Z1407,Z2512,Z3791⟩,⟨(R Z612 u75 75),(R u98 Z1736 98),Z2753,(R (R Z3923 u12 12) u27 27)⟩,⟨Z962,(R u39 Z1965 39),(R Z3092 u59 59),Z4025⟩,⟨Z1182,(R u43 Z2229 43),Z3536,Z4128⟩⟩,⟨⟨Z283,(R Z1446 u84 84),Z2597,Z3830⟩,⟨Z651,(R u34 Z1811 34),Z2875,Z3943⟩,⟨Z1039,Z2031,(R u62 (R (R Z3201 u30 30) u61 61) 62),(R Z4044 u27 27)⟩,⟨Z1217,(R (R Z2297 u47 47) u61 61),Z3614,Z4146⟩⟩,⟨⟨Z353,(R u94 Z1540 94),Z2654,Z3874⟩,⟨Z814,(R u39 Z1855 39),Z2922,Z3982⟩,⟨Z1072,(R Z2089 u9 9),Z3323,Z4063⟩,⟨Z1264,(R u62 Z2337 62),Z3682,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u94 (R u82 Z1325 82) 94),(R (R Z2459 u16 16) u47 47),Z3759⟩,⟨(R Z455 u75 75),(R u34 (R u1 Z1668 1) 34),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1924 34),Z2989,Z4009⟩,⟨Z1135,(R u98 Z2160 98),Z3467,Z4092⟩⟩,⟨⟨(R u65 Z226 65),Z1421,Z2538,Z3799⟩,⟨(R Z616 u75 75),(R u98 Z1742 98),(R u62 Z2767 62),(R Z3927 u12 12)⟩,⟨(R Z966 u84 84),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3111,Z4029⟩,⟨Z1190,Z2262,Z3543,Z4133⟩⟩,⟨⟨Z300,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z663,(R u98 Z1826 98),(R Z2884 u55 55),Z3947⟩,⟨Z1048,Z2054,(R u63 (R u62 Z3267 62) 63),(R Z4048 u27 27)⟩,⟨Z1224,(R u111 Z2303 111),Z3619,Z4150⟩⟩,⟨⟨Z384,(R (R u94 Z1551 94) u126 126),Z2665,Z3882⟩,⟨Z819,Z1872,(R (R Z2938 u59 59) u61 61),Z3986⟩,⟨(R u18 Z1077 18),(R Z2112 u107 107),Z3333,Z4070⟩,⟨Z1273,(R u62 Z2343 62),Z3697,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
