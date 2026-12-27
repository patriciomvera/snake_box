import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2084043 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1450033) (lf 66526426882073) (lf 136349643374616)) (node (lf 79174434898054) (lf 101167352135846) (lf 57181517660230) (lf 79174434898054)) (node (lf 118209782145171) (lf 491568) (lf 132507057856689) (lf 118209782145171)) (node (lf 123156108116112) (lf 7583965261) (lf 139104597278908) (lf 123156108116112))) (node (node (lf 13355835527) (lf 131953275027600) (lf 136904298930389) (lf 123157516910646)) (node (lf 114910844559497) (lf 8120639513) (lf 66528037642281) (lf 114910844559497)) (node (lf 101715094446217) (lf 1646665) (lf 134156727894226) (lf 101715094446217)) (node (lf 3825541159) (lf 1080987069898621072) (lf 3326245) (lf 3825541159))) (node (node (lf 5033287691) (lf 133602945163411) (lf 123709890928797) (lf 1835104)) (node (lf 10403111059) (lf 103916399648923) (lf 129758144512170) (lf 10403111059)) (node (lf 3959644171) (lf 7181279307) (lf 139104933028021) (lf 3959644171)) (node (lf 837765199746654346) (lf 14564368595) (lf 3342675) (lf 837765199746654346))) (node (node (lf 112711552835723) (lf 12685090997) (lf 6510313552) (lf 136355548954736)) (node (lf 1237015) (lf 95509714816837451367415836) (lf 139104127639725) (lf 1237015)) (node (lf 121506572181645) (lf 13758980237) (lf 136905641107641) (lf 121506572181645)) (node (lf 12684992653) (lf 14564384979) (lf 117657408552976) (lf 12684992653)))) (node (node (node (lf 9799024774) (lf 7583703087) (lf 53332287234073) (lf 117658213859356)) (node (lf 360314359609671692) (lf 1515577) (lf 128108608643271) (lf 360314359609671692)) (node (lf 963870386017198226) (lf 1745097) (lf 132506990543024) (lf 963870386017198226)) (node (lf 1474732) (lf 7583965201) (lf 3227907) (lf 1474732))) (node (node (lf 7305658333200028598407) (lf 32439284424723) (lf 136904298930329) (lf 117660227125306)) (node (lf 7674638256168252850312) (lf 136901614280857) (lf 136905372803273) (lf 7674638256168252850312)) (node (lf 119309428007049) (lf 7047159881) (lf 2007157) (lf 119309428007049)) (node (lf 58827831894059) (lf 1522263958689046546) (lf 3162419) (lf 58827831894059))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 139103053717661) (lf 1982578)) (node (lf 14161240211) (lf 103366643761306) (lf 1941613) (lf 14161240211)) (node (lf 85772310036618) (lf 13691871370) (lf 1117027414004367540) (lf 85772310036618)) (node (lf 3288703019) (lf 14832836821) (lf 3318163) (lf 3288703019))) (node (node (lf 112711552966797) (lf 16443220149) (lf 15101304993) (lf 112711552966797)) (node (lf 5838675991) (lf 139100906021037) (lf 132507057627309) (lf 5838675991)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 136905573990584) (lf 8117414157133615939724)) (node (lf 1433647) (lf 14430134471) (lf 131951059927056) (lf 1433647)))) (node (node (node (lf 2617434119) (lf 7583703057) (lf 136903762043093) (lf 136349911810076)) (node (lf 114908697059465) (lf 3825655849) (lf 127558852821190) (lf 114908697059465)) (node (lf 48932092846103) (lf 5839069255) (lf 63779392733266) (lf 48932092846103)) (node (lf 127005875364007) (lf 132506252353737) (lf 3178773) (lf 127005875364007))) (node (node (lf 110511187370119) (lf 11289920815357093109778) (lf 68725987057749) (lf 128655343566906)) (node (lf 1812127763) (lf 1531963) (lf 136355549880520) (lf 1812127763)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 68727597867061) (lf 7969822186296669536392)) (node (lf 129204361732267) (lf 133605092909203) (lf 3178821) (lf 129204361732267))) (node (node (lf 13624270987) (lf 4094107701) (lf 1135030266232471708) (lf 128657893703776)) (node (lf 86321931657363) (lf 4094124077) (lf 68727060930637) (lf 86321931657363)) (node (lf 1286173) (lf 6241755211) (lf 66528305946681) (lf 1286173)) (node (lf 7315365933) (lf 16443416725) (lf 3252619) (lf 7315365933))) (node (node (lf 139279) (lf 31339772698647) (lf 1013430876934635680) (lf 139279)) (node (lf 5838659591) (lf 851282596235411612) (lf 1080994218401956012) (lf 5838659591)) (node (lf 213014) (lf 5436432399) (lf 68727329235005) (lf 213014)) (node (lf 26391433494542) (lf 1777753) (lf 100065759117336) (lf 26391433494542)))) (node (node (node (lf 11208302727) (lf 132503030849681) (lf 123709622509721) (lf 136351119769646)) (node (lf 114909770817677) (lf 3825639449) (lf 1908841) (lf 114909770817677)) (node (lf 101715094462613) (lf 118210990497927) (lf 134706483716307) (lf 101715094462613)) (node (lf 126456052433063) (lf 1080987069898653896) (lf 3195173) (lf 126456052433063))) (node (node (lf 1138699) (lf 133603213615283) (lf 68725718556701) (lf 1753174)) (node (lf 10134659219) (lf 32989308665882) (lf 59380809154602) (lf 10134659219)) (node (lf 1946378259) (lf 15638143177) (lf 139104664576213) (lf 1946378259)) (node (lf 102816082649227) (lf 1744981) (lf 3342661) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 12416622771) (lf 1843297) (lf 138553498501216)) (node (lf 117108525703317) (lf 4094074909) (lf 139104396091627) (lf 117108525703317)) (node (lf 121506840682651) (lf 6241755149) (lf 66528238829624) (lf 121506840682651)) (node (lf 15906218155) (lf 48384350765126) (lf 85771570872336) (lf 15906218155))) (node (node (lf 122887) (lf 30239925518358) (lf 133606435250403) (lf 122887)) (node (lf 118207768879251) (lf 1135011022027194524) (lf 62129655578672) (lf 118207768879251)) (node (lf 123705863938201) (lf 5369282574) (lf 68726725247036) (lf 123705863938201)) (node (lf 96768768688294) (lf 53332287348809) (lf 123155503644696) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 3288719405) (lf 66526963769429) (lf 138548666662936)) (node (lf 95667176464522) (lf 101167352135830) (lf 57181517660198) (lf 95667176464522)) (node (lf 118209782145159) (lf 458800) (lf 132506789224625) (lf 118209782145159)) (node (lf 123156108083344) (lf 6510223433) (lf 139104060407996) (lf 123156108083344))) (node (node (lf 11208417415) (lf 131953275011216) (lf 123709622493337) (lf 131953610063926)) (node (lf 6493974569610265067656) (lf 101717107974297) (lf 136905372803303) (lf 6493974569610265067656)) (node (lf 119307280490633) (lf 5436416071) (lf 134156727894194) (lf 119307280490633)) (node (lf 3825606697) (lf 1728595) (lf 3244331) (lf 3825606697))) (node (node (lf 2885902347) (lf 133603213598867) (lf 139103322218701) (lf 1884262)) (node (lf 12013723795) (lf 102816351084699) (lf 129758144315562) (lf 12013723795)) (node (lf 10404224881745549475850) (lf 7181262859) (lf 136905641074869) (lf 10404224881745549475850)) (node (lf 1053937981860438154) (lf 14832804051) (lf 3178841) (lf 1053937981860438154))) (node (node (lf 95118293082253) (lf 12416622741) (lf 6510280784) (lf 138554572243056)) (node (lf 1677910035) (lf 103916399665309) (lf 130307900154029) (lf 1677910035)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 136904835801273) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 119311441748119) (lf 1179664) (lf 15906349229)))) (node (node (node (lf 1006706695) (lf 3288702993) (lf 66526963769369) (lf 1277980)) (node (lf 360314359609671688) (lf 3825655861) (lf 128108608643239) (lf 360314359609671688)) (node (lf 963870386017198214) (lf 1745101) (lf 132506722107568) (lf 963870386017198214)) (node (lf 1368103) (lf 132506252353741) (lf 3293443) (lf 1368103))) (node (node (lf 1122313) (lf 63225878470707) (lf 136903761928345) (lf 1523770)) (node (lf 7674638256168252833928) (lf 101717040857240) (lf 136355549880550) (lf 7674638256168252833928)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 68727597867123) (lf 6789122479188201341064)) (node (lf 10994736874783114616842) (lf 1522279351851835410) (lf 3309875) (lf 10994736874783114616842))) (node (node (lf 13624254603) (lf 1482805) (lf 139103053652125) (lf 2031736)) (node (lf 14161436819) (lf 102816283967642) (lf 68727060930667) (lf 14161436819)) (node (lf 102265051635858) (lf 15705137290) (lf 1135041812513849524) (lf 102265051635858)) (node (lf 4094009387) (lf 16443449557) (lf 3309923) (lf 4094009387))) (node (node (lf 918828891648401546) (lf 16443154581) (lf 15101272273) (lf 918828891648401546)) (node (lf 3691175955) (lf 139100906021021) (lf 139104127393965) (lf 3691175955)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 136904768684216) (lf 8117414155484147122316)) (node (lf 26941189316623) (lf 14430134423) (lf 136349106503696) (lf 26941189316623)))) (node (node (node (lf 4764917767) (lf 91882494582086001678942224) (lf 119311441764505) (lf 138548935098396)) (node (lf 114909770817679) (lf 3825655833) (lf 127558852821158) (lf 114909770817679)) (node (lf 252215324504653832) (lf 6912925767) (lf 63779392733234) (lf 252215324504653832)) (node (lf 127005338427527) (lf 123709085524113) (lf 3277079) (lf 127005338427527))) (node (node (lf 110511187435657) (lf 102816619602099) (lf 68725987057741) (lf 131953878499386)) (node (lf 3422740499) (lf 33539064487963) (lf 1925227) (lf 3422740499)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 139104933028083) (lf 7969822190145161576584)) (node (lf 102815948431499) (lf 117661972979858) (lf 3195205) (lf 102815948431499))) (node (node (lf 11476885643) (lf 7852204085) (lf 1135030266232406172) (lf 131956428636256)) (node (lf 99516071190675) (lf 4094124061) (lf 68727060930605) (lf 99516071190675)) (node (lf 33537051025421) (lf 7315497035) (lf 66527500640313) (lf 33537051025421)) (node (lf 11879686315) (lf 9003002018649834406036) (lf 3187075) (lf 11879686315))) (node (node (lf 3154239499) (lf 30790016974886) (lf 1859683) (lf 3154239499)) (node (lf 5838921751) (lf 1135011022429913260) (lf 1135037413930401964) (lf 5838921751)) (node (lf 213006) (lf 5033746447) (lf 68727262249052) (lf 213006)) (node (lf 25841342136334) (lf 53332287348821) (lf 102264782405656) (lf 25841342136334)))) (node (node (node (lf 13355786375) (lf 132503030833297) (lf 136903762043081) (lf 102266795671606)) (node (lf 114910844559501) (lf 8120639541) (lf 66528037642343) (lf 114910844559501)) (node (lf 101715631349911) (lf 127008023044231) (lf 134706483716275) (lf 101715631349911)) (node (lf 126455515504774) (lf 1008921229187940496) (lf 3227941) (lf 126455515504774))) (node (node (lf 1812045835) (lf 133602810945683) (lf 68725718491165) (lf 128657222615126)) (node (lf 10403094675) (lf 32989308600346) (lf 130307900334251) (lf 10403094675)) (node (lf 1946378251) (lf 15638012041) (lf 139104664576181) (lf 1946378251)) (node (lf 129205167055019) (lf 5973385299) (lf 3342663) (lf 129205167055019))) (node (node (lf 86321394720907) (lf 12685058227) (lf 53332555800657) (lf 136354877866086)) (node (lf 810733705035423890) (lf 8389107765) (lf 132507057873101) (lf 810733705035423890)) (node (lf 86322065875085) (lf 14027432139) (lf 66527433523256) (lf 86322065875085)) (node (lf 12685025453) (lf 48384350765078) (lf 95667175669776) (lf 12685025453))) (node (node (lf 385039) (lf 101717107957927) (lf 15705358563) (lf 385039)) (node (lf 100615582834823) (lf 4094107697) (lf 62129655382064) (lf 100615582834823)) (node (lf 123705863938193) (lf 4966629390) (lf 139104664395965) (lf 123705863938193)) (node (lf 96768768688270) (lf 53332287348761) (lf 126454038577176) (lf 96768768688270))))) (node (node (node (node (lf 1204359) (lf 3288719401) (lf 53332287332377) (lf 100066027552796)) (node (lf 95667176464518) (lf 101167352037526) (lf 57181517430822) (lf 95667176464518)) (node (lf 819738705199775878) (lf 178126521466952) (lf 132506990739664) (lf 819738705199775878)) (node (lf 160532187676712) (lf 7584096337) (lf 3162371) (lf 160532187676712))) (node (node (lf 13355901063) (lf 1466419) (lf 136904298930377) (lf 136351656640566)) (node (lf 7674638247921714299016) (lf 136901614297269) (lf 132506789404873) (lf 7674638247921714299016)) (node (lf 119309428007061) (lf 5973286983) (lf 134156727763122) (lf 119309428007061)) (node (lf 3288670217) (lf 63227757764691) (lf 3309867) (lf 3288670217))) (node (node (lf 5033385995) (lf 837769598330101906) (lf 123709890863261) (lf 1917034)) (node (lf 14161207443) (lf 103366643826858) (lf 1062978719843958954) (lf 14161207443)) (node (lf 102814874558611) (lf 1486246156249423882) (lf 139104664330421) (lf 102814874558611)) (node (lf 1053944578930204810) (lf 16443416787) (lf 3211609) (lf 1053944578930204810))) (node (node (lf 112710479126669) (lf 16443187381) (lf 15101305049) (lf 138555109113976)) (node (lf 1677910023) (lf 139100906021045) (lf 139104396091597) (lf 1677910023)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 136905574121688) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 14564384967) (lf 123154966773776) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 3288670225) (lf 103972048106303450790821912) (lf 123155772080156)) (node (lf 114908697059469) (lf 31339772813337) (lf 128108608413863) (lf 114908697059469)) (node (lf 963870385950048390) (lf 14228750536) (lf 1085497268139327664) (lf 963870385950048390)) (node (lf 56628540203047) (lf 123709085556881) (lf 3326211) (lf 56628540203047))) (node (node (lf 84122371432583) (lf 63225610002451) (lf 8265118743802991411352) (lf 123157785346106)) (node (lf 1204243) (lf 136351858475188) (lf 131957033582792) (lf 1204243)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 66528306159701) (lf 7969714099905612644488)) (node (lf 102816082665643) (lf 133605092925651) (lf 3277117) (lf 102816082665643))) (node (node (lf 10403045515) (lf 3825639475) (lf 1135030266232471756) (lf 2064508)) (node (lf 7748434236364146507923) (lf 1548349) (lf 62129722712141) (lf 7748434236364146507923)) (node (lf 102265051635850) (lf 1679437) (lf 1135043461982617780) (lf 102265051635850)) (node (lf 4094042157) (lf 16443482325) (lf 3244397) (lf 4094042157))) (node (node (lf 1171471) (lf 1499191) (lf 15101272225) (lf 1171471)) (node (lf 5838659603) (lf 139100905971869) (lf 1135039063399416012) (lf 5838659603)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 2072701) (lf 8117414157133615890572)) (node (lf 216198623455920142) (lf 14430036119) (lf 138548129792016) (lf 216198623455920142)))) (node (node (node (lf 9597689991) (lf 97318524526737) (lf 123709622509769) (lf 1425454)) (node (lf 97316510998665) (lf 8120639543) (lf 127558852591782) (lf 97316510998665)) (node (lf 396347555212083220) (lf 12027736550504451858438) (lf 63779392602162) (lf 396347555212083220)) (node (lf 127005875298439) (lf 132505178546321) (lf 3244315) (lf 127005875298439))) (node (node (lf 109960827576454) (lf 100617462112403) (lf 53332555702301) (lf 136351925076026)) (node (lf 3422773267) (lf 33539064422427) (lf 59380809351242) (lf 3422773267)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 136905641320661) (lf 7969822190145161560200)) (node (lf 129205167038635) (lf 133055135768722) (lf 3227973) (lf 129205167038635))) (node (node (lf 13624369291) (lf 4094074901) (lf 1843415) (lf 133055940280416)) (node (lf 117108257235091) (lf 8389107771) (lf 68726792233005) (lf 117108257235091)) (node (lf 51131384569883) (lf 6241787981) (lf 66528238960728) (lf 51131384569883)) (node (lf 12684992683) (lf 1761367) (lf 3219847) (lf 12684992683))) (node (node (lf 122891) (lf 30790016974870) (lf 63229100089443) (lf 122891)) (node (lf 84023517546404981246148614) (lf 1135011022429913244) (lf 1135039063399170220) (lf 84023517546404981246148614)) (node (lf 180238) (lf 5369315398) (lf 68727262249020) (lf 180238)) (node (lf 97318524510375) (lf 66526426882133) (lf 117657945423896) (lf 97318524510375)))) (node (node (node (lf 10134610055) (lf 97318457409680) (lf 119311441666201) (lf 117659958689846)) (node (lf 97317584773257) (lf 3825541145) (lf 66527500754985) (lf 97317584773257)) (node (lf 101715631349909) (lf 117661167575174) (lf 134706483585203) (lf 101715631349909)) (node (lf 126456052375686) (lf 1080978823225868432) (lf 3260709) (lf 126456052375686))) (node (node (lf 1812062219) (lf 102816619585683) (lf 12839492372788570325020) (lf 131955757547606)) (node (lf 12013707411) (lf 32438948806682) (lf 130307900137643) (lf 12013707411)) (node (lf 3959660571) (lf 8560262142083443769480) (lf 134706483601589) (lf 3959660571)) (node (lf 129204361715851) (lf 6241820755) (lf 3162443) (lf 129204361715851))) (node (node (lf 95117487743115) (lf 12148170901) (lf 53332488683600) (lf 131957099724906)) (node (lf 954862087250813074) (lf 8389107757) (lf 132507057873069) (lf 954862087250813074)) (node (lf 103914654638221) (lf 14832738507) (lf 136905641238745) (lf 103914654638221)) (node (lf 11879686285) (lf 48384350666774) (lf 100065222246416) (lf 11879686285))) (node (node (lf 96216999387275) (lf 101717107957911) (lf 16242229475) (lf 96216999387275)) (node (lf 118207768879239) (lf 4026990640) (lf 62129386946608) (lf 118207768879239)) (node (lf 123705863905425) (lf 1712209) (lf 139104597410012) (lf 123705863905425)) (node (lf 96768768655502) (lf 66526426882121) (lf 128653061865496) (lf 96768768655502))))) (node (node (node (node (lf 1204363) (lf 3288719377) (lf 66526963769417) (lf 102265050841116)) (node (lf 95667109314694) (lf 100617260679318) (lf 56631426072614) (lf 95667109314694)) (node (lf 963853893275631750) (lf 1679561) (lf 132506990739632) (lf 963853893275631750)) (node (lf 1482925) (lf 6510223377) (lf 3187075) (lf 1482925))) (node (node (lf 13356032135) (lf 32439284441139) (lf 123709622395033) (lf 138550679928886)) (node (lf 7674638256168252850316) (lf 136901614297241) (lf 136904835915977) (lf 7674638256168252850316)) (node (lf 101715631349897) (lf 5973352521) (lf 133605831098546) (lf 101715631349897)) (node (lf 1400875) (lf 63227757748243) (lf 3211569) (lf 1400875))) (node (node (lf 9597722763) (lf 1089971177462849682) (lf 139103322218653) (lf 1966192)) (node (lf 12013756563) (lf 103366643826842) (lf 129207784521898) (lf 12013756563)) (node (lf 102814874558603) (lf 129206375243915) (lf 1135043461982863540) (lf 102814874558603)) (node (lf 1417261) (lf 14295916693) (lf 3244381) (lf 1417261))) (node (node (lf 112711552868493) (lf 12685058197) (lf 15101305041) (lf 112711552868493)) (node (lf 3691192343) (lf 103916399599773) (lf 139104396091565) (lf 3691192343)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 136905574121656) (lf 8117414157133615939732)) (node (lf 8707709976289488486540) (lf 14564384919) (lf 126453501706256) (lf 8707709976289488486540)))) (node (node (node (lf 4764852231) (lf 7583703081) (lf 123709622509781) (lf 131951865233436)) (node (lf 88520417992841) (lf 66524279136309) (lf 127008828350631) (lf 88520417992841)) (node (lf 1253401) (lf 1630279) (lf 1990771) (lf 1253401)) (node (lf 100617059360903) (lf 132505178579089) (lf 3350935) (lf 100617059360903))) (node (node (lf 110510650499207) (lf 11289920813158069854226) (lf 1810525) (lf 126456320278586)) (node (lf 1812111379) (lf 136351858458776) (lf 136355080093896) (lf 1812111379)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 68727597867093) (lf 7969822190145161576596)) (node (lf 96218878664843) (lf 133604958691475) (lf 3350935) (lf 96218878664843))) (node (node (lf 11476787339) (lf 4094074931) (lf 1008927826794610844) (lf 126458870415456)) (node (lf 10182981059645553156114) (lf 4094124085) (lf 68726792478797) (lf 10182981059645553156114)) (node (lf 102264984453258) (lf 5436448843) (lf 2039929) (lf 102264984453258)) (node (lf 7315267629) (lf 14832803989) (lf 3285391) (lf 7315267629))) (node (node (lf 3154255887) (lf 31339772796951) (lf 15101206689) (lf 3154255887)) (node (lf 3691175943) (lf 139100905906333) (lf 1135039063399415980) (lf 3691175943)) (node (lf 1812127759) (lf 8707854109071898132620) (lf 68727329366077) (lf 1812127759)) (node (lf 26391433527310) (lf 972895731106496662) (lf 85772107743256) (lf 26391433527310)))) (node (node (node (lf 10134560903) (lf 132503030849709) (lf 136904298930391) (lf 131953073193006)) (node (lf 114908697043081) (lf 66524279136281) (lf 127008761233574) (lf 114908697043081)) (node (lf 396347555212083208) (lf 127008023060679) (lf 63228495937586) (lf 396347555212083208)) (node (lf 100067236438150) (lf 132506252353681) (lf 3178789) (lf 100067236438150))) (node (node (lf 109961364447366) (lf 133602945179827) (lf 68725987057693) (lf 138550948364346)) (node (lf 5570256915) (lf 32989308665898) (lf 59380809351210) (lf 5570256915)) (node (lf 1269787) (lf 14027399305) (lf 136905641320629) (lf 1269787)) (node (lf 129204227498123) (lf 133055269986450) (lf 3293509) (lf 129204227498123))) (node (node (lf 13624500363) (lf 7852236853) (lf 1835222) (lf 136354475212896)) (node (lf 99516339658901) (lf 68723570860061) (lf 13429788191944845393964) (lf 99516339658901)) (node (lf 88521223397525) (lf 7315628109) (lf 66528238960696) (lf 88521223397525)) (node (lf 11611234445) (lf 48934106587207) (lf 83572547584016) (lf 11611234445))) (node (node (lf 3154239495) (lf 30790016876566) (lf 194621209395299) (lf 3154239495)) (node (lf 100615582834835) (lf 1135011022429847708) (lf 62129655578704) (lf 100615582834835)) (node (lf 88521223381137) (lf 5369315342) (lf 68727262117948) (lf 88521223381137)) (node (lf 792729753094504590) (lf 48934106603545) (lf 1245208) (lf 792729753094504590)))) (node (node (node (lf 11208351879) (lf 131953275027628) (lf 136903762043033) (lf 1490998)) (node (lf 114909770817673) (lf 8120639529) (lf 66528037642313) (lf 114909770817673)) (node (lf 119307817394325) (lf 126457260597382) (lf 133605898215603) (lf 119307817394325)) (node (lf 3288670247) (lf 1080987069898653840) (lf 3309861) (lf 3288670247))) (node (node (lf 2885804043) (lf 133603213631667) (lf 139103322218709) (lf 138552827412566)) (node (lf 14161191059) (lf 103916399648939) (lf 129758144512202) (lf 14161191059)) (node (lf 3959644179) (lf 1663051) (lf 139104933028053) (lf 3959644179)) (node (lf 129205167022219) (lf 6241853525) (lf 3342667) (lf 129205167022219))) (node (node (lf 95118293049483) (lf 16443154611) (lf 6510313560) (lf 136355146301546)) (node (lf 954862087519248530) (lf 8389107741) (lf 139104127639757) (lf 954862087519248530)) (node (lf 121508719763613) (lf 15906480331) (lf 136905641238713) (lf 121508719763613)) (node (lf 15906250925) (lf 47834259308566) (lf 102264245534736) (lf 15906250925))) (node (node (lf 96216999387271) (lf 100617327796375) (lf 16242262243) (lf 96216999387271)) (node (lf 118209782161559) (lf 491576) (lf 132507057856721) (lf 118209782161559)) (node (lf 123156108116120) (lf 6510223437) (lf 139104597409980) (lf 123156108116120)) (node (lf 96218677297294) (lf 48934106505241) (lf 131951596797976) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176e10882090bb5 0x7ba333c3330619 0x126c32b466980de 0x102c2fd466b8c9e) (w 0x102c2ff466d8936 0xb1a337c6610ca6 0x84418146718182 0x19d623c84908ce7)) (q (w 0x155233bc41d0619 0xa842ac46798936 0x16dc2e4859e8cf7 0xa0a33ec305030a) (w 0xd6c333467f8512 0x1a0e1b7830c8d03 0x135c2da85d10b99 0x6ec0ff44d7860a))) (q (q (w 0x1a160d382c88b9b 0x1a1e07d818f0509 0xc0a344c23f0589 0xb4c305468b8412) (w 0x3dc141468d85fe 0x1a4607082828d1f 0x13f2349c1a903dd 0x90c00446958aa6)) (q (w 0x16a62e985a88d2f 0x153234cc29504e5 0x6401b469b84ca 0x9c18b819a8d3b) (w 0x1a86195831e8d3f 0x132c32382170a0d 0x14426146a38992 0x85c26e86a583f6)))) (q (q (q (w 0x96412246a78362 0x7540ec857e8d53 0x1ab616a82fe8d57 0x15aa357c41f0ad5) (w 0x14cc29246b18852 0x110c21f830c8d67 0x19de20986768d6b 0x52a35bc19103f1)) (q (w 0x4320a5c14d000e 0x6bc0fd414d8182 0x1aee0c882868d73 0x195a35ec41f0ad1) (w 0xa0a35fc621052a 0x16c418246c1854e 0x6142c785a08d87 0x168602681fe8b1f))) (q (q (w 0xb12362c5330ad1 0x7e2363c2c700a6 0x6ec26146c98376 0x1b3629985228d97) (w 0x1592367c4790981 0x6440ff46d18a66 0xb5416986128da7 0x1b5616f83008c27)) (q (w 0xb2236bc1b903fd 0x19422d0c1b90b42 0x97406f465188ea 0x112c177816a8db3) (w 0x141c19a84ae8db7 0x8f414146dd8a12 0xce428546df81ee 0x130c23f46e18666))))) (q (q (q (q (w 0x78c26146e380aa 0xd9427a46e583aa 0x1ba610383028dcf 0x1bae12c8261058d) (w 0x165c376c5d30b09 0x1562377c1850002 0x102c2ac452d8a5a 0x1bce0d481f28de3)) (q (w 0x16162c385850001 0xbfa2c3c1d30389 0xa5430046f5859a 0x6a430c46018526) (w 0xb3434246198c6a 0x1bde0c681f28d0b 0x1bc237cc52b0aed 0x15426346fb852e))) (q (q (w 0x14426346fd80a6 0xa5418146ff809e 0x1c0e1e6844e8e03 0x1c1629482cd0b01) (w 0x7ea383c3cb0a91 0xae2384c1d503b6 0x1294282470b8456 0x1c3e0c682728e1b)) (q (w 0x16f2388c3cd0b05 0x81c2f445bd8ba6 0x7a410485d38c2e 0x174e2ed85d28c2f) (w 0x88a2edc4cb09f5 0x12bc2824713830e 0x103c20a830c8e2b 0x1056212830c881f)))) (q (q (q (w 0x152a212c3c30619 0x1c5e2b2856b04ca 0x159238cc2590555 0x66c143471b895a) (w 0x437685b08e3b 0x8a437745b1860a 0x9a42a64227844e 0xe4418642298af6)) (q (w 0x15ee23985228723 0xb2a376c23f050d 0xc2c229471f847e 0xf34290445188a2) (w 0x1c86074817088a7 0xa0a391c23f0a4d 0x14ac2ac4725846a 0xcd419584948e4f))) (q (q (w 0x1cae23c85208e53 0x13ca396c2df05fd 0xcc401b472f86d2 0x128c285401b8036) (w 0x109c211830c8e63 0x80424c850a8847 0xa84181855b084f 0x105621084148e67)) (q (w 0x1cba1c8c38b0721 0x1cbe285850503be 0x2439ac1af0311 0x9a416247378326) (w 0x1c40b9473984be 0x1cf609e81708e77 0x2ac0538015006d 0x1d0603d81728e7f)))))) (q (q (q (q (q (w 0x13da3a1c23f0a45 0x1c40ba4745870a 0x1d2607981708e8f 0x117a3a5c38308c5) (w 0x1b40ba474d8816 0x1d4618983dc8e9f 0x1c823a9c31f07dd 0x16e41824755826e)) (q (w 0x1d5e09b81708b73 0x9d23acc49b0901 0x3cc0ba475b81ce 0x1d7e14b875a8ebb) (w 0x13ea3b0c0f304e9 0x8c0cd4763870a 0xf623b2c2810506 0x31414143d98626))) (q (q (w 0x125c01282868ecf 0x14dc11b85228ed3 0xd24001831c8ed7 0x16d62da83048edb) (w 0x1dbe24980270639 0x12c424847718922 0x1dd613482c68ee7 0x15f23bbc4a30ac9)) (q (w 0xfc422f47798a66 0x1df61c284608ef7 0x14923bfc5290aed 0xc123c0c537046e) (w 0x97c2a645b78b6e 0x12023c1c5210a4e 0x1e1624d84818626 0xdda3c3c2a105fd)))) (q (q (q (w 0x134427b478980e2 0x12fc02b83488f17 0x7540e0478d8982 0xb5415b478f857e) (w 0x1e4e25185048f23 0xa023cac30f06f1 0xd223cbc2830046 0x2f436c479980aa)) (q (w 0x8a61e682288db3 0x236dc0690db5 0x1634000458b8b16 0x62c480008b1b) (w 0x6122c4c5970309 0x166c0c245978b32 0x166e2ce81848b33 0xc120c2c59f0309))) (q (q (w 0x17542cb43058b66 0xc162ea83048b2f 0x1662000c5d10001 0x17442da45998ba2) (w 0x166e2e7859a8b3b 0x16da2c5c5c90b15 0x16bc2c6459f8b92 0x16be02986e28b1b)) (q (w 0xfd61fe83f50b3d 0x66a2cfc27d0d51 0xb4c17f45b38032 0x16de1b485088b6b) (w 0x17261d980cb0a45 0x5222e7c1d505f1 0x7540e145d180a6 0x16aa2eac2cb058e))))) (q (q (q (q (w 0x4f415c46e38b16 0x1e7627287148f37 0x149a229c3c308a5 0x13ca3cfc523078a) (w 0x1416282850b03be 0x1e862c081e309e1 0x5d407880ed0b19 0x1e9616e858e8f47)) (q (w 0xeca3d3c5350eed 0x3a43a347a9818a 0x1eb62a685248f57 0xc0a3d7c6c70385) (w 0x1ece28487b18402 0x15623dac2af0505 0xe241bb4297852e 0x8942bd47b780e2))) (q (q (w 0x1ee624582808af7 0x19fa397c4a30e5d 0x804180467f844a 0x108621087a68f77) (w 0x5c23dec4c909ed 0x76427a47bf81c2 0x7c00447c1898e 0x1a4611286908f87)) (q (w 0x19f23dfc7bf0505 0x13da268c4d309a2 0x1e842be44d38996 0x1dc23e2c53f0f43) (w 0x14a42b447c78946 0xc023e4c5770512 0x2ec06e47cb85aa 0xc523e6c16d02d2)))) (q (q (q (w 0x112c18647cf801e 0x1f4e2c187d18892 0x155a3eac1db0b05 0x1f5e25084fd0346) (w 0x1f6618b84a50921 0x12423edc25f058d 0xcd428347dd862e 0x1f3c1ba47df8a12)) (q (w 0x11e43c147cf86ee 0x1f8e23c84be8fc3 0x14823f2c38508c5 0x148a3f3c539075a) (w 0xd441ba47e98a76 0x76c28347eb86aa 0x16742e3843c8fdb 0xdd40208344887b))) (q (q (w 0xcbc249459d86f2 0x1a6c3b245c7892e 0x1f8c1ae878c8fdf 0x146c2bf47f188f2) (w 0xb2412d82468fe7 0x51c16447f58596 0x1fe62a885768fef 0x134414f820f05f9)) (q (w 0x15e42bb85310a5e 0xe061c0878a8a5f 0x141618384a50a09 0x37a298c23f0501) (w 0x2e609981350172 0x1c162ac870505fd 0x6aa3c5c28905fd 0x11823fdc5990b46))))))) (q (q (q (q (q (q (w 0x9c0cb47fd886e 0x9223ffc4930922 0x2006143828504b2 0x117c14483f10ad1) (w 0xa24181480385fe 0x201e254830c900b 0x202620d84110619 0x1dc23eec4a70fb9)) (q (w 0x199a405c491065a 0x1c5a333c3c906c6 0x622406c3090952 0x1b942c1480f84c2) (w 0xb942c0481189c2 0x31c12348138a82 0x205e16288158592 0x206618483350e2d))) (q (q (w 0x1cc240dc23d050d 0x12341f7481d86fa 0x15ac2b48285078a 0x15a240fc2a701fe) (w 0x8cc1634821854a 0xbbc2c1482385c6 0xe14269482589c2 0x20a61be850a904f)) (q (w 0x2082415c37d0a11 0x6d416248218a6e 0x1e2c141482d847e 0x20c60f18580905f) (w 0x1492419c23f058d 0xbfa41ac5370472 0x18c051483785b6 0x20ee26e81889073)))) (q (q (q (w 0x1de42bf82eb089d 0x139c2bf483d8a66 0x17262e48520907f 0x702420c23f0ec9) (w 0x165c2d3484383b2 0xf1418642138426 0x169e251819a8b2f 0x211626e821b0a11)) (q (w 0x1dd23e2c7c50619 0x3840ba477584be 0x2126184844e908f 0x1482425c13702e5) (w 0x213e1d6884d8a6a 0x1092428c23b0a49 0xf041da442586ba 0x124419c877290a7))) (q (q (w 0x215e34b82c690ab 0x160242cc5410ad1 0x77c2bf485b8a82 0x217e1e5854a90bb) (w 0x1dca430c3390961 0x1afc2ab486388f2 0x219e0dc82c890cb 0x1892434c2d30601)) (q (w 0x6ec165486b8542 0x21be23c84c690db 0x1892438c1a703f5 0x128426848738816) (w 0x5042c644a1893e 0xa6c41b4875827e 0xbfc1298576906f 0x8142c4425385b6))))) (q (q (q (q (w 0x110418648778406 0xa6417f4879888a 0x8140c2487b859e 0x96c165487d8406) (w 0xf04290487f8592 0x1fc0fe48818796 0x221623c88809107 0xeca443c21703f5)) (q (w 0x96c2c048898782 0x7f42c381fe9117 0x1ea61e087a88b0f 0x2236260835f0691) (w 0x90c163488f898e 0x5a405d816c9123 0x2ac19d873e8177 0x76c0ef85829127))) (q (q (w 0x1f8c23c87c0912b 0x8e429b85228f83 0xb2406382c4912f 0x226e0ed85089133) (w 0x5940b381e100d5 0x227e0c581f0913b 0x1c5a450c1831139 0x85c36e48a3895a)) (q (w 0x229e1ad839a914b 0x76c17cc25b05f1 0x22ae06180089153 0x149c290825f0489) (w 0x22be0e586ee915b 0x1f2a458c1b90fe9 0x64414248b38422 0x22de0ec8506916b)))) (q (q (q (w 0x12fa45cc197092d 0x113a421c4c71086 0x22ee2c0857f06d2 0x125a45ec1e309e9) (w 0x19ea45fc01f0042 0x13ac2c148c18802 0x2316246819a9187 0x144a463c1e70311)) (q (w 0x14cc3a148c988ea 0x131415f82449197 0x15f42bf835d04b6 0x20242e444c589be) (w 0x148c29080cb098a 0x15fa262c8810a66 0x9640c484e105d2 0x32c26285690d52))) (q (q (w 0x131629985230a42 0xd7e260835f098d 0xde2466c3e10b91 0xe2427e48cf8626) (w 0x234e03d817491a3 0x82418048d581ce 0x23661c485e491af 0x52246dc06d02e5)) (q (w 0x233429048dd82da 0x137426048cd9102 0x131c3cc82c891bf 0x6d41af84c103c6) (w 0x15a435482590312 0x148446685230196 0xc18e88b88f33 0x1d0430a48cd8692)))))) (q (q (q (q (q (w 0x1852471c13711c3 0x38446948e591a6 0x23a61c2837691cf 0xd7c26088bd0591) (w 0x7e402687c2917b 0xb2444c87c383f6 0x1522476c1ad11d7 0x23be2c1857f079a)) (q (w 0x1a6a478c2170f85 0x13ca479c5230f3e 0xd96283850b06ca 0xb1a47ac38708c1) (w 0xab247bc2cb03aa 0xc7247cc25904f6 0x11e424b48fb8b8e 0x23fe23c849291fb))) (q (q (w 0x1492480c2610589 0xf0c1d949038192 0x1c463888548920b 0x161a418c8310af9) (w 0x2292483c1ff0362 0x1384260490989ce 0xb22486c1b11217 0x2402487c1ad0e12)) (q (w 0x1c442a3490184b2 0x192c20585f68a8f 0x24461c8850a8e23 0x1932489c18f050d) (w 0x15fa48ac60b086e 0x13640e149178a66 0x246e1b484f09233 0x190248ec1bb111d)))) (q (q (q (w 0x240c4484915922a 0x15fc48d85809123 0x246e22a83b29207 0x247e45f819303f9) (w 0x24861c683930619 0x248e00e802303f9 0xa1414089259156 0x24a60d888de924f)) (q (w 0x159c2b483390959 0x24b6256856a9257 0x24ac2a583cb0612 0xe7c18383a08797) (w 0xe86185839a873f 0x9a439c8053058d 0x77c0fc492b84be 0x146c23e492f83b2))) (q (q (w 0xc241c885049263 0x24ce25185068a0b 0x160249ac3950619 0x2024444493785da) (w 0x21862b188609273 0x24ee19c832d0ce9 0x24f618e80050765 0xc3249fc2850489)) (q (w 0x16224a0c4db094a 0x129c18645a98b52 0x251602a814e9287 0xbd617a818705ed) (w 0x92217bc475090d 0x121e12f851d0196 0x251e184830b0739 0xa0a4a4c25f0501))))) (q (q (q (q (w 0xcec052494b890e 0x253e02781f8929b 0xa1414080c30491 0x1a960de86a492a3) (w 0x1aa4a7c94f03f9 0x5b42c1804906da 0x5c01a495382ce 0xc1c185842c92ab)) (q (w 0xf8e1f187a892af 0x207a3d4c1031225 0xc042481f8822 0x1408540838106) (w 0x90c44840858212 0x42e00388b08213 0x148a448c1d909e1 0x2002458c79f0a9a))) (q (q (w 0x11e43b74913831e 0x11d4241476f8cea 0x9c246819c92b3 0x25761c385d892b7) (w 0x7e44a781d90389 0x13ce18384f292bf 0xa0a4b0c35b0691 0x140cd496384b6)) (q (w 0x13cc25749658492 0x259e064852689e7 0x12c24b4c0530f85 0x7024b5c4930b8e) (w 0x25b626084bf00ae 0x13d24b7c3d101b9 0x125a4b8c4c106be 0x6ec47548fb91f6)))) (q (q (q (w 0x25d619d803692e7 0x160a4bbc0ff0505 0x151c41f497989ce 0x764162497b89ce) (w 0x103e222840e92fb 0x16b24bfc2330311 0x1540a445ad8b36 0x155a4c0c8990592)) (q (w 0x4e42c649838936 0x3942c649858276 0x25fc17382c8930f 0x262e10c81fa9313) (w 0xa124c4c9890595 0x8c141498d804a 0xa0a4c7c23f0a62 0x12524c8c02312fe))) (q (q (w 0xa124c9c47b0636 0x15aa4cac01f003a 0x152a4cbc3350666 0x1c224ccc23f0466) (w 0x7fa4cdc2cb009a 0x266c162499d831e 0x267e0ed894e9337 0xa0c4d0c0c10595)) (q (w 0x77c26049a3847a 0x13cc1b249a592e2 0x269e080828289e7 0x15524d4c1910501) (w 0xff626884a107fa 0x622250c22b04e9 0xa940c444d19202 0x26b617282c69357)))))))) (q (q (q (q (q (q (q (w 0xa024d7c2ab0ad1 0x4f430549b1846a 0x159a4d9c173027b 0x11d432149b58a66) (w 0x240ce894e936f 0x3cc07385f49373 0x59c024806a8beb 0x7140fd49bb82da)) (q (w 0x18a24dec003003e 0x1872314c5f301d2 0x17d62fa85f101d2 0x18bc037818d03e1) (w 0x81c180461d8bbe 0xc4c03d837a937f 0x270e07982769383 0x1a6424185290af5))) (q (q (w 0x8e43f4457b8aae 0x242e0da890a8fd3 0xbfa4e2c1db03f1 0x10c0d549c78526) (w 0x13d20d5c2b70572 0x3f400449c986da 0x19c400449cb81f2 0xa0c01182691256)) (q (w 0x273612f82650502 0x18324e7c07b03e1 0x24401a49d18e5a 0x11c46349d3866e) (w 0x1c12248c7809e 0x275e10f80a693ab 0xaba4ecc23f0a49 0x64449749db830e)))) (q (q (q (w 0x277e03785e093bb 0x12e23d2c2db0f49 0x8540c449e1834e 0x10cc21885b893c7) (w 0x1d2e203874a8863 0x27960ca80fb0509 0x266a4f3c50f12a1 0x514004499b8372)) (q (w 0x155c2b784f893d3 0x135e1ab84d689f3 0x1bfc2b7c1bd03f5 0x27b645f88fa93d7) (w 0x117a4f7c18f03f9 0x163c21887f98ff2 0x163e41b82ff0e96 0x16123fcc7f905fd))) (q (q (w 0x8043e549f18282 0x27d6251856693e7 0x14224fbc4290ad1 0xe5c28449f99282) (w 0x27f610b818893f7 0x7242cc85a30355 0xa2c16a87910f96 0x166611586ad0522)) (q (w 0x5c22d1c42f08e1 0x23423c8c2b904de 0x1e7c1d948d18422 0x10841c849ff8a4e) (w 0x21c603688709403 0x7e2501c06d03f9 0x3bc2c24a058316 0xb5e16b879a940f))))) (q (q (q (q (w 0x1f423cdc2ef0311 0x282627385830fbe 0x282e19d83370a15 0x4cc09a80d10219) (w 0x283e00f819c941b 0x14fc508c92108e1 0x14cc2c04a138852 0x1dc0778174942b)) (q (w 0x21dc09f81410b0a 0x1de17f83010f22 0xbfa3c8c2d50f15 0x7ba03bc0770516) (w 0x8243e54a1780f6 0x1b841b4830c9433 0x9c40ba46e18a12 0x7cc0b782789437))) (q (q (w 0x27c609f89f0943b 0x3ac5034a1f8b12 0x28860d482b6940f 0x1422511c0cb0489) (w 0xf243704a2589b2 0x289e23c88fa8dc3 0xc1618285c50819 0x17160e981df0985)) (q (w 0x142428584e9100d 0x24d61c78934900f 0x86c0c44a29900e 0x1dfe3bf88029457) (w 0x22d4140894f1249 0x9842bf48038322 0x253c493492584ca 0x28b623a8516924f)))) (q (q (q (w 0x1f42517c0f70011 0x1b144da8a150672 0x28c623f89ec936b 0x1212386c3950e19) (w 0xe542854a338316 0x1c343e94395894a 0x129c215856a8e1b 0x444f8442b854e)) (q (w 0x1ec0f9817302ea 0x96c13082808fa7 0x19a61038668946b 0x8c251bc29505fd) (w 0xe1c23146e38dc6 0x28ee00c81309473 0x7ba51ec3d508ad 0x1d72342c3010d0a))) (q (q (w 0x62c0f64a3f80de 0x3841648285034e 0x5cc0ba82cd026e 0x63c49341ed8602) (w 0x1fde0dc87f69483 0xb2a521c1d702d5 0x7f22e7c2c70b9e 0x16540a14a458e9e)) (q (w 0x69c0f940018002 0x4dc3a041438316 0x291e0ec82c88b2b 0x1afc3964a4983c6) (w 0x185235fc6590c1a 0x1b40c581eb03fa 0x2d437141eb8402 0x1b8e52182c8816b)))))) (q (q (q (q (q (w 0xd7a170c5ad05c1 0x138c26145ad88f2 0x292e01980a49487 0x16223bdc77b0ad1) (w 0x7ac13c4a4d8516 0x293e487861484f3 0x294603a80790001 0x6ec16482f90595)) (q (w 0x147428f879885f3 0x78c0ed893294a7 0x28a610d8a2894ab 0x1d5a521c1b51485) (w 0xe142f44a5781c2 0x24ac0c44a59870e 0x297603d861494b7 0xb1a52fc29504e9))) (q (q (w 0x7ea530c15f02b2 0x29960d68a63842a 0x7ca4a6c9971299 0x21ac2f84a6780f6) (w 0x6d446f46018c02 0x29a607488d290d7 0x5644098a15048d 0x15a2535c2eb028a)) (q (w 0x1aa536c5410552 0x3440e1816b09be 0x160c12381d9000e 0x29b40c4406b942a) (w 0x1e5c363800894df 0x29ce174818894e3 0x13942c14a758d8e 0x14fc25487d1061a)))) (q (q (q (w 0x62253bc5690ad6 0x29ee1748a7985ca 0x81c0f682890dd1 0x62253fc06f14fb) (w 0xba44be4a818546 0xb944e6857e92fb 0x2a1654082829507 0xb1a543c2df0ff1)) (q (w 0x76440a406b80d6 0x1ebc1624815830e 0x291e1748a468f5f 0x20a2544c2e912f1) (w 0x8243b148298932 0x8fc52388ee8ec7 0x23be17482c70312 0xde2523c2a30312))) (q (q (w 0x1b543074a8b80f6 0x80436ac77d0cc6 0x22e451484ad129a 0x61c123851b0a6a) (w 0x185c0f742478ad2 0x1e541f7494d8c2a 0xc2c2a5851d1396 0x12a4284837d0736)) (q (w 0x18540d3807b129a 0x1abc2b48457083e 0x6cc0ec8457083e 0xb9c16482c703a6) (w 0x1e560c088e3030e 0x1b624a6c77d0c8d 0xfb41234a8d87a2 0x24c09880fd01f2))))) (q (q (q (q (w 0x86c284809f0132 0x15a454686af129a 0x24543208177083e 0x173c524817708ae) (w 0x61c471879502ee 0x27e52c84608133 0x1f7c28483630735 0x74c0eb816b013e)) (q (w 0xb9c4718a490592 0x5cc09b86e2848f 0x1ec1738247085e 0x1ba42f242478c2a) (w 0x4741448615048e 0x198a123c1810132 0x522307c60f05be 0x226405286e3809a))) (q (q (w 0x183c28481d903ca 0x1184166820106fa 0x1e5617f868b0606 0x118430782011055) (w 0x292417f868b0606 0x1e5648a86150f2a 0x5dc3ca89d10cb1 0x2641448127048e)) (q (w 0x62417187da8133 0x185403d8173026e 0x622123c41f0ad2 0x115c12387958552) (w 0x286c0f842478132 0x6023edc2070dd2 0x3243a94247848e 0x20ae0a4800501f2)))) (q (q (q (w 0x20ac4e8c7750311 0x253425484a314b6 0x1e5420f86af0ad2 0x5dc3208457122a) (w 0x178a04cc099048e 0x187a123c461070e 0x178c103864b0e02 0x286e03d87da9057)) (q (w 0x182c52dc2950e59 0x2a1c3124a8f8c96 0x24543268a8f0c0a 0x26441581770d7e) (w 0x1cc42f340998c2a 0x7bc0f98201031a 0x5cc09b82c9034e 0x1afe3ed846106fa))) (q (q (w 0x27a415c8f50bb9 0xb8235fc6150d7e 0x1afc41541cb8396 0xb22170c61500f6) (w 0x622035c2eb00d6 0x160c0358a6b12fa 0x60417582e1085e 0x26422b841f14da)) (q (w 0xb863ed85e280d7 0x7bc14f829b0395 0x189410386e90602 0x5442b682e10bba) (w 0x1854158818100f6 0x1792035c09900d6 0x1ac31086151436 0x1df40aa817280d7))))))) (q (q (q (q (q (q (w 0x556104807b0602 0x29ba0e5c81512f9 0x72c2c142e1883e 0xa24362877d085e) (w 0x113a0e5c41f0d16 0x14fc35fc509071e 0x2a2441f84e70436 0x20540e58646902b)) (q (w 0x29b453981cb85c2 0x19040bb8457083e 0xb6616c82fe85c3 0x1a2c14a81550c21) (w 0xf3435f41558c3e 0x1afe41f84e71512 0x160c2bf838f0e05 0x1afa1c7c4d9144a))) (q (q (w 0x22640a446bf8436 0x1622381c1c30592 0x1c0c01c858505b2 0x89413a80eb01de) (w 0x80c102838f0f5e 0x192c14a83030402 0x187c35f86150c16 0x55630a81550c8e)) (q (w 0xb663258a370c3d 0x19040aac155059a 0x264035817705c2 0x28ec0cd406b8c2a) (w 0xa1420f881f01b2 0x178204cc2a701fe 0x2644cc42e194fe 0x25dc20f81810ad2)))) (q (q (q (w 0x1ac1538a3d05c2 0x29dc25642e18c2a 0xed41f7869f091a 0x8fc142809905d6) (w 0x107c07f86af0302 0x1b7c170845712ee 0xfba04cc06b054e 0x207c170c48d076a)) (q (w 0x2a34098802d0336 0x1abc11f8569050a 0x115c4bb841f01fe 0xa9c36f809902ee) (w 0xa240f6409980d6 0xa120f6c07b0606 0x50c376438f91ce 0x29f42f1469f8d12))) (q (q (w 0x1a7a381c61500f6 0x1c0c035469f81fe 0x1ebe166878a8e07 0x1a7e11f869f12ee) (w 0x20563058a870c99 0x196430682df0df1 0x192c34f88150caa 0x2a1234fc91500f6)) (q (w 0x205635f86f992fe 0x191c40a82e90df1 0x185407f81ed0412 0x26430a869f03db) (w 0x1c0c0bb806b08ae 0x266177897880d7 0x1a7e0b989f110ed 0x1c0e0b982b503dd))))) (q (q (q (q (w 0x205610387cb0c99 0x1ec2f187db0c3d 0xfbc01388c48fb7 0x1abc2b48285090e) (w 0x1f6c07f82a712ee 0x10f23edc615083e 0xa24142481f8806 0xd6440f482b8316)) (q (w 0x2243a5846108c6 0x192c40a856d070e 0x20ac1814359840e 0xd642f1481583e2) (w 0x185403d862b0fb6 0x115c0c0815100d6 0x1ec4d943598c82 0x185440fc62b0fb7))) (q (q (w 0xd640bb806b1133 0xd66251856a80d7 0x18e447ac0f30c3d 0xa140a182c892f3) (w 0x6cc1644143826e 0x286e0a389e89333 0x52251dc06302d1 0x183a51ec003000a)) (q (w 0x1302307c2ff0d16 0x58a535ca49036a 0x29be17382c903ae 0x6224ccc2e71331) (w 0x140a74a7384be 0xbbc51d4a778006 0x29f601a81349477 0x592347c0c70d1d)))) (q (q (q (w 0x112c4614a7f81b2 0xbb40b34a8785de 0x186432f4a8f81ae 0x5cc09b86848c33) (w 0x1a1630a807b0cbf 0xddc0c683230629 0x69c02281f306f6 0x1e9416480010b76)) (q (w 0xac41ea82cd05be 0x10c0004315826e 0x9bc1388437143a 0x5cc18a82ff0efe) (w 0xac40ba80eb01de 0x20741bb426f80f6 0x40c680450c86 0x72c0d3815103e6))) (q (q (w 0x4dc30f82b10592 0x3bc326817314f6 0x178c0ba826f01d6 0x1ec22b861f0c8e) (w 0x81c10482010c2a 0x72e30a8685040a 0xd241f78003063d 0xf44170819a84df)) (q (w 0x4cc0978019047e 0xa0c36f86af0ad2 0x72c07f82a7050a 0x192c22b806b083e) (w 0xb8650486be8397 0x190c01c89190e19 0x7cc0a8818d0002 0x19340d382e102aa)))))) (q (q (q (q (q (w 0x5cc09b83150592 0x234c16680eb01de 0x185403d82b105fe 0x191c10385e30c3e) (w 0x1c0410082050412 0x153c30a861f052a 0x166a0aac4570396 0x291c2c9864d05b6)) (q (w 0x62c008828501ea 0x2c416481a703e6 0x80c1028173026e 0x1ec087865f11a6) (w 0x3fc2a782cd04da 0x5ca07ac61507aa 0x3fc17f82890286 0x193417581ec8287))) (q (q (w 0x80c10285e30b1e 0x3d40a1865f137e 0x72c0aa861500f6 0x8fc54240f588ae) (w 0x1c0c077869e8287 0x1854167807b11a6 0x18ac30a80770c56 0x23141f740778c3e)) (q (w 0xa1409984870032 0xa9c35789770ad2 0x192c20f807701fe 0xa8c11b897680ef) (w 0x115c035807682ab 0xad43e9406b81ea 0x1ec381887702e6 0xd3c1a24077859e)))) (q (q (q (w 0x6a4009837b06f2 0x16f43e989f10282 0xc0414d887702e6 0x1dc03d82ff11a6) (w 0x3d403586150c56 0x1ae10487008027 0x1de14180f713fd 0x130a009c0130c81)) (q (w 0x6d427080f58692 0x20b40a141cb950e 0xaa429b85688287 0xfe01f858a83db) (w 0x59215ac2e30311 0x258a16dc2f303c2 0x7544b642e18546 0x32c35443158982))) (q (q (w 0x148a1bdc5210a46 0xb1221bc5211446 0xc1c431458f8fe6 0xe961d285b08b27) (w 0x23922cdc201139d 0x90400445bd81c2 0x1a160d382bc8cbf 0x4b234fc1d30311)) (q (w 0x9a429146a98046 0xf8409746bf84b6 0x2541b7470387d6 0x1e5c51740958142) (w 0x14ec481470d8506 0x1b1c0a4477f830e 0xa9442c47a5858e 0x21bc0ec87e28fa7))))) (q (q (q (q (w 0x180c1fd863e8fe7 0x11841c2866e8c7f 0x2922337c45908be 0xf3c06e481d9096) (w 0x1bb2425c16302d2 0x1c4451c48c5803a 0xd8c22649198bc6 0x404081800892db)) (q (w 0x199416b8610943b 0x10c0b942d78c6a 0x240a039c07303e6 0x97c124461190ba) (w 0x1c9607b872490bb 0x2542481c0270335 0x182a4a8c76512ca 0xfec304473d8e7a))) (q (q (w 0xd409943fb8bde 0x29c19b803692cb 0x544e943378146 0x27260f289c893a7) (w 0x19c20a3c1471331 0x61c47746718186 0x72e0a381ca91df 0x25ea4b1c26112c5)) (q (w 0xccc40c497b830e 0x20661778a088667 0x6221d0c3090741 0xc3c19e499983b2) (w 0x288e0e981c29413 0xf74517c3130c85 0x2a161c488ce948f 0x22548c1e312e1)))) (q (q (q (w 0x6444b54a93847a 0x13ce27986dc952b 0x7ea505ca0b0069 0x6b40c44a978362) (w 0x2a6e12089a69533 0xcda2b7c07d0add 0x5fa54ec1fb03ae 0x2a7e05480a500b6)) (q (w 0x576054815d0149 0x1e1a550c19b0dd9 0x29ec3444aa385aa 0x2a4c1634aa58372) (w 0x2aa61d68524954f 0x211a0b1c17702c5 0x3401f4aab80da 0xa7c0e48173030a))) (q (q (w 0x21a417f82bb0536 0x19fa006c2d302e2 0x5c417f82b901c2 0xa7e0c0812c807f) (w 0xa0a33fc79d0619 0x1374452479d8546 0x219e4338aa6955b 0x222a3b3c0cb0ecd)) (q (w 0xcc4098488b84be 0x31c4b3432d865a 0x2abe229844c92cf 0x7fa1d2c3a70749) (w 0xb7c3034ab19532 0x2aa629c8aa88c0f 0x904559c3b10a4d 0x2ade4ed8284956b))))))))) (q (q (q (q (q (q (q (q (w 0x18aa55cc32f063d 0x1c642914abb9166 0x234431147198ad2 0x128c4054abd8bba) (w 0x2afe4af85089017 0x5d4560c0710bc5 0x1ab2562c0e11587 0x6a43344ac7852a)) (q (w 0x11320d4c6450bc6 0x1dda334c3070612 0xda45574ac98a6e 0x91a557c7f108f2) (w 0x1f2417f4247885e 0x16de1b185b69597 0xb543fc8acb0c95 0x2b3622a842f0c82))) (q (q (w 0x25b639787a712d9 0x1c561b183690e29 0x2b3e1ae85c50b6d 0x2b4600280c30ea5) (w 0x167a566cacd0c99 0xa9c4bb459f8186 0xd8c1b5889295a7 0x1594244852095ab)) (q (w 0x192c55185f695af 0x2b6656684170832 0x10bc56dc45f0c81 0x2b3456fc3f115bb) (w 0x191a56ccad915c3 0x184c3c34ae3870a 0x106420786650c06 0x2b8456c8acd082e)))) (q (q (q (w 0x106609e873a881f 0x1904332c71108bd 0x2b364a686408f0f 0x21c615d820110e1) (w 0x15fa56cc21903f9 0x146c4ee86ab138a 0x64454a8189050e 0x1154009815501fe)) (q (w 0x34407c812c938b 0x5c405982b895c3 0x182c09e82d3001a 0x16c004400d8c96) (w 0x206455f80ab137a 0xcc10c817715c2 0x1c4432385e30026 0x117c1be8385070e))) (q (q (w 0x115432082b108c2 0x103c217800d0fa2 0x26f626c87de9033 0x11e41b487e7089d) (w 0x115432047f18fe2 0x2126183884895c3 0x26f2572c29b0b11 0xe142f186470432)) (q (w 0x1e1c2308013070e 0x112c224830d08b2 0x103c2178ae1001a 0x1f6c30a44599032) (w 0x18362da860c8fb7 0x167e1f5859f0d65 0x76c35581f90025 0x22ec13082f10556))))) (q (q (q (q (w 0x122c24483ef0786 0xfba40cc45506f6 0x2b5404f4ad795ae 0x113c45d82f103b6) (w 0xa9c0bf8ad70786 0x128c30688191042 0xa242998565085e 0x115415886c50b3e)) (q (w 0x6240ed85b685e3 0x148c22788bb04b2 0xbc423d871b0fce 0x115429986c51092) (w 0x1854345864685e3 0x1aac30881f91033 0x9ec12c818905de 0x129c23d852306f6))) (q (q (w 0xac417887d10952 0x14cc2b286c50512 0x9ba178c40f08b2 0x624372835d084a) (w 0x1c6c26c8917124a 0x14cc36288490fe2 0x12a4566426f88aa 0x167c178826f0fa2)) (q (w 0x14cc362856508aa 0x103c158842f08b2 0xbc6300830284df 0x3422586770f0d) (w 0x9bc207842f08ca 0x3420b8ade801b 0x8fc3f7400d84de 0x180417f426f8e86)))) (q (q (q (w 0x103e22a845086f7 0x1bda20bca5b0c3d 0x8e454c442580f6 0x57c53082c908a3) (w 0x1fdc42b415982b2 0xbc610082f082bf 0x11461648451058d 0xad222cc1931105)) (q (w 0x286c0af84d985ce 0x91e12386408b3f 0x91c10c84590b3d 0x103c00684550c56) (w 0x167e2828878848f 0x1aae397866712d9 0x1bb22eac6970ba9 0x27a237bc1950206))) (q (q (w 0x1cbe344883300a6 0x101c1bf82530cf9 0x118410282030806 0x192c30f870108be) (w 0x1cbc16687f88407 0x18ac32582030dee 0x167c32086ab0c2a 0x103c006842f0c9a)) (q (w 0x1fc0534203848e 0x1fdc0bb80090432 0x1fe41c382cd0bc6 0x1e1c1b1836b08c2) (w 0x10bc22a844d0c82 0x16a2102c64b0c9a 0x15dc118849d03a2 0x14a412585570ae6)))))) (q (q (q (q (q (w 0x89405985231162 0xa540c6869904ee 0x81430a826f0c3e 0x10bc3c1864b0762) (w 0x18ac32684530a1e 0x27f42db40b38c86 0x3ac077800083a3 0x1ec03988d302e6)) (q (w 0x1432039c151031a 0xb9c2af82c503a6 0x8fc3a181891082 0x74430a80730c3e) (w 0x1154226836306d2 0x18ac32180b3112e 0x34101847b08a6 0x185c50b40b3881e))) (q (q (w 0x80e1f586ec83a3 0x81618d8193092d 0x57e3fb89e902bd 0x2b32118c1470311) (w 0x2ce059842f08aa 0x23aa123c1b90011 0x9be17f8201059a 0x101e1b4835d0d95)) (q (w 0x195a24ecaad0311 0xa542bd450d8efa 0x17c4439845e8af7 0x1df4310459f8c42) (w 0xf344ec45a98c46 0x275c0e846ab8786 0x2a84376801f0d97 0x290c26183eb034e)))) (q (q (q (w 0x103c53086150e2a 0xdac1b483630cd2 0x1fbc4ec844d06ba 0x8fc0598aaf0d56) (w 0x6244788a6e86d7 0x20d4292824302b2 0x11341e183cf079a 0x26ba0acc1bb080e)) (q (w 0x1fbe1e183cd106a 0x113440483cd0e35 0x26ac42047f18cd2 0x17da41ac407159e) (w 0x8e424e80130eb6 0xf0c1e68525044a 0x19a430f8715089a 0x1154320894d155e))) (q (q (w 0x18ac059842f052a 0xf0e325861f001a 0x18ac20380730c29 0x1fbc0ac801280e7) (w 0x1cc22688090fe2 0x103c22a8aaf0c86 0x187c006862b0166 0x20d432340738786)) (q (w 0x1904217836b0efa 0x11542268407155e 0x3431580730d56 0x126c2bd40738166) (w 0x36006862a8167 0x5661b183690f65 0xbfc166883f0311 0x113c1e68aa90472))))) (q (q (q (q (w 0x1cc325829502b2 0x10bc5668455001a 0x2ca0acc61f08aa 0x9bc18140b3831a) (w 0x195c0358652831b 0x9be286866080d7 0x2ce32780b30ca5 0x6240d6892f0b1d)) (q (w 0x8144c984a50efe 0xdae175815f0326 0x80410383950bc5 0x1aa1e1c6010606) (w 0x4c2cf83c30cde 0x622035c36b0c2a 0x2b3423d87e91212 0x1cc22387d100d6))) (q (q (w 0x1ae217800d02b2 0x4c30f88d50bed 0x111c035836b8c2a 0x622035c07302b2) (w 0xbac0dd82c50472 0x11e43f481888787 0xbc617889bc879b 0x16a4137866f0165)) (q (w 0x185400983cd05e2 0x10bc03581cb0786 0x56400687d1088e 0x12ec492406b80e6) (w 0xf243f740b38fd2 0x72e04f864082b3 0x14cc0ac8a7b1175 0x77c475415988aa)))) (q (q (q (w 0x62417481ad122e 0x56420f8a6d0026 0x1cc035800d08aa 0x9be1f086b282b3) (w 0x11ec38c88eb0025 0x129c25486111122 0x14cc17588090aca 0x138425d84d085e3)) (q (w 0x111c4da82f1098a 0x20f417587d10896 0x5642258449088e 0x1ae039800d00d6) (w 0x8a441985d10d11 0x1a220accab50e86 0x622114c83300a6 0xbc610b89a9124a))) (q (q (w 0x29d41578a9b0011 0x1bdc17880131506 0x1aac11f85b70cfe 0xbc61b4836308aa) (w 0x6445528a1d0dd9 0xf0e11f8a7486c7 0x5221e4c23f0f69 0xf0c2ea83c90202)) (q (w 0x1bdc4e283631506 0x1aac22a844f06d2 0xd8c23d815886c7 0x1154424844f05e2) (w 0x1ac00686ab00e6 0x70c00989da82b3 0x1a2411487a9131e 0x56422382eb0e5e))))))) (q (q (q (q (q (q (w 0x1ac039800d047e 0xbc6174882c82b3 0x113c1b48a830311 0x1cc03582f10d56) (w 0x2cc157436388aa 0x1a24081898f0286 0x341b182eb0e5e 0x2ce035807302b2)) (q (w 0x1bdc0048a7b0451 0x50e29989d90762 0x26ac36283e30505 0x27640a1847b05e2) (w 0x3429988cb047e 0x36039806b0166 0xa1c3d481010011 0x25fc480828280d7))) (q (q (w 0x744ce40738312 0x4064cf85a08167 0x186a0a1c1fb0c29 0x9c4c641598c3a) (w 0x172429b81888453 0x13742e2850885d7 0x8400a833c85e3 0x253c04081fc86c7)) (q (w 0x13fc3c64369833a 0x11b42b443c38716 0x7e450781fa8793 0x6ec4c084c6879b) (w 0x101420485b887c7 0x103e13282aa880f 0xa2410088030c29 0x112618088d705fe)))) (q (q (q (w 0x113615289490ad1 0x7e447d81b108fd 0x269a227c21508b2 0x18c0bf4235846a) (w 0x12a42cb446d814a 0x7e224ec56b0ad2 0xd6c1cc44c58362 0x1436071858c89ff)) (q (w 0xef61de80b70b61 0x10c00881a1115d 0x5cc0f881ef0162 0x226a008c25102ea) (w 0x11b405441a189ce 0x1e4c0ef873083df 0xc0c008830084a3 0x45405781708023))) (q (q (w 0xb5429740af81c6 0x27240f1816c88db 0x1c4b4452f89ea 0x59409180aa8af7) (w 0x163e21184708247 0x204384459782fa 0x16a603e8a648b3f 0x266a2d8c23d1341)) (q (w 0x175608085d184f6 0xa14141818f1525 0x186e0c884968c23 0x18763c684430b05) (w 0xf8e48e87f707c5 0x1602334c1950ed1 0x15062a0856904c2 0x19fe0ed81e10155))))) (q (q (q (q (w 0xd22355c8130311 0x22dc443435d86ba 0x7540c446b3842e 0x1c562b482610def) (w 0x18aa38cc2651291 0x271c2fc473d8e7a 0xd6c3c647698c42 0x85c476477f897e)) (q (w 0x1dc419584908f27 0x4a443c84708f67 0x1ed603180ab0066 0x62234ac6950605) (w 0xf8c02887090d7e 0x6ec23c886f111e 0x1f460d88a6287c7 0x299a3f4c2e91185))) (q (q (w 0x259c4ff47ef8316 0x1fde01780aa8fe3 0x1492409c8eb11c1 0x7e241ac26904b6) (w 0x5ca41ec5030916 0xb4054483f93be 0x21e42cb484980fe 0x29c054836d0066)) (q (w 0x56c00e812c90af 0x21ce01680ab0152 0x15a2441c07b0021 0x4c2164891900a) (w 0x1594207856a885b 0x225e0f58276881f 0x8e435f87f1058d 0x78c0ef89728d7f)))) (q (q (q (w 0x226e0dd818c8fe3 0xd62457c49b09a5 0x242fc9f510be 0xfe42dc40018076) (w 0x954377403b87e6 0x4540d2800b039a 0x5d408b8303015e 0x82c1068ae48017)) (q (w 0x223a057c30105fe 0x2c17f411588f2 0xf7208bc03d0017 0x1a34315425592f2) (w 0xfe627386dc87e7 0xeaa15ec22b0579 0xeae1ee83df0776 0x5ca1ddc1970929))) (q (q (w 0xa2c14882d1143e 0x5d4181830101de 0xae416785888d1b 0x2932377c16f140e) (w 0x1bbc0b8827513e2 0xa4403a8079044e 0xc04181868d05a2 0xa461e3816a844f)) (q (w 0xb22018c0310261 0x31c371468d8292 0x4c4047812e8dc7 0x22de02889608ddf) (w 0x7e2333c6670dc1 0x2ca370c23313fa 0x2a4c1198a410d3e 0x1dfa059c5bd04fa)))))) (q (q (q (q (q (w 0x194432746e78dce 0x21ae43581888ca3 0x22ee05281d70385 0x1b823f4c4430fd1) (w 0x232432246e18372 0x1d442f048c38c92 0x9fc0ff48c98bce 0x3843a780b30372)) (q (w 0xf161e283b48167 0x2ce47380b30c29 0x15a2465c1b303cd 0x13fa1e2c853078a) (w 0x1bf445e44ff866a 0x17419b41bf837e 0x217c0cd405d8006 0xc3c58853850a))) (q (q (w 0xb3411f82330166 0x13e027804d0592 0x141a42fc2011105 0xedc1e9855f103a) (w 0x105422a846700f6 0x232a40ec38b0722 0x13a403080590582 0x5fc02e839b114e)) (q (w 0x13c199885f103a 0x8c406d81890366 0x214c153823d0c2a 0x8cc11f80b30006) (w 0x14242ca8a48809f 0x18540c4804f10be 0x1184320404f8466 0x190a06dc37d122a)))) (q (q (q (w 0x10542b485291186 0x292428480db0716 0x9ec47882170d4e 0x1b8403982310322) (w 0x8fc112804f0372 0x13e0598233047a 0x4042ea81910795 0x8cc11f81b900e6)) (q (w 0x82440a40db8166 0x1854323807b0583 0x13e02780db0166 0x172206dc1bb0981) (w 0x8dc3ce439b88a6 0xdf42848a588bab 0x207610484fc8dc3 0x1852429c60f0c29))) (q (q (w 0x2804128485f842a 0x22f61c48378914f 0x622461c17b0151 0x8dc14048cb8dd6) (w 0x1ac615386b091d7 0x23ec00188bf120d 0x1a4415c48f18322 0x2cc142469182e2)) (q (w 0x231600f88c49203 0x16c62d881d50ce1 0x20cc38f81d51195 0x2338c23f0506) (w 0x22405880f102a6 0x639d80710e8e 0x1482044c9010501 0x341cd41538a66))))) (q (q (q (q (w 0x1c9615187248737 0x2b4206dc7f101b5 0x5dc43940cb8196 0x9561ea82548fe3) (w 0x2a72419c17d1425 0x5dc42b4873842a 0x1ed60bb87b490af 0xa2465c1810269)) (q (w 0x29ec2c049018106 0x24964cc85829213 0x1a7a4a4c2011405 0x5dc051816d01ae) (w 0x19433b812c92d3 0xb14163896902b6 0x1b42f18177005a 0x56e07e81730e76))) (q (q (w 0x1b403d8a970c29 0xde4517863892db 0x191c542864292e7 0x18aa4c6c6390bc6) (w 0x6d4447498f827a 0x18fc3fe83fa9327 0x14d41c843fb88c6 0x14241c584150ad2)) (q (w 0x177a3fec1e303b6 0x59409b82b9137e 0x4c3b282250306 0xc342db899d8c2a) (w 0x14d400980dd126a 0x76c28481e1059a 0x9043fe82f503c6 0x29543b2818712a2)))) (q (q (q (w 0x22041f0842c8b6f 0x118c327442d8a42 0x1a0420886390902 0x10b4239847b0986) (w 0x172216c3f106fa 0x7542164481809a 0x78c0ed85090932 0x29540c389510ffa)) (q (w 0x10b625485b70ad2 0x193c32a86510905 0xfbc565863e8b6f 0x24541e2845d07e2) (w 0x62c2db823d0166 0x210416680130112 0x2954044890305ce 0x117603d89728167))) (q (q (w 0x2cc22a863f8c2a 0x10b4420847d10d6 0x76c0c3850906fa 0x126452a876503c6) (w 0x2cc0f187ec8167 0x1b1433387788167 0x61c05982e912a2 0x2ce0f18a5503b6)) (q (w 0x18e423188cf0c9d 0x130c23d852107c2 0xdf40ea8a550d02 0x11ac283855d07e2) (w 0x10b60f181db0a12 0xe84292807d0cbd 0x1424235842d0782 0x76c283855d00da)))))))) (q (q (q (q (q (q (q (w 0x221c0fc818f03c6 0xe860ed80b303aa 0x149a1e0c9350101 0x14d41e0442d84fe) (w 0xfba328c18f0ad2 0xfac4a5442d885a 0x11ec22b8569085a 0x1a8432886a70722)) (q (w 0x29541d085690a6a 0x75444381f9031e 0x76c0f180b30a12 0x268c4cd80088743) (w 0x7e40c783a1047e 0xe8605981db03aa 0x2cc0ea8aab110d 0xa0c0278610885b))) (q (q (w 0x10b605982e9085a 0xfbc0b2853f07f5 0x11841f8842f0ad2 0x24c2db812b08c6) (w 0xc7c04083971452 0x274c3ef81e114aa 0x14241be85070932 0x62c44381e303b6)) (q (w 0x2cc0ea81f9031e 0x31c3b3800703b6 0x10b40c38249017a 0x130442383a10506) (w 0x221c03683a108fa 0x295405981d503c6 0x26cc31540b38f5e 0x10b6445818887f7)))) (q (q (q (w 0x7ec4a081df134a 0x240de86ff0d9e 0xeb429182050cea 0x1cac23c83b107d2) (w 0x25044b845b7801a 0x2433a81bd0d9e 0x14ec3f083b107d2 0x11e410281870a7a)) (q (w 0x194649481888c23 0x243408a89d51161 0x62454a81b101b6 0x130a06dc4790ca2) (w 0x85c284865592c2 0x197e26e81b10d4e 0x1e32333c1bf1239 0x26940fd46a189ea))) (q (q (w 0x1a7c28446a78dfe 0x1d961af84db0efe 0x1e323d7c37d1515 0x1fb618587df9076) (w 0x7bc30b807b1029 0x91400986150036 0x1c37f81bf01b6 0xe641f6834903be)) (q (w 0x1fb43b987c109ea 0x1f9c427879f0612 0xe66185878d08aa 0xc7c0fd85bd07dd) (w 0x76444780030dfe 0xeb43f384f503be 0xc241cc830b0f1a 0x39c30f43999102))))) (q (q (q (q (w 0x1bf416440e78bee 0x20ec1cc44f5911e 0x187a1ccc30b0f1a 0x16f62fb864b0df6) (w 0x18842fc875f0cad 0x2ac22dec5bd0bf3 0x3f41f78021004e 0x192c52f861e81fb)) (q (w 0x3f418f83ef01c2 0x16f422a82250026 0x11544278225115a 0x32c1d685210a52) (w 0x3f644083090f3e 0x192c2fb87110cf5 0x9c00185868cf7 0x3fc1f7831f0042))) (q (q (w 0x8fc320867b0026 0x2204184845501fa 0x1484294879f109e 0x25aa07ec399075a) (w 0x644004894f13fa 0x4c102884f156a 0x1bba33dc0fd08aa 0x1bee2c38081055a)) (q (w 0x19343fc86130c0d 0x245416bc2d70c0f 0x4c4097803502ee 0x1c06186fb11f2) (w 0x4c102867b115a 0x1e7c11288810612 0x14841e88455109e 0x3f43f38399075a)))) (q (q (q (w 0x16f611285bc8733 0x53c0a5804902d9 0xb6e16d81668cf7 0x19342fb8aa30c55) (w 0x1f9c1cc864b0df7 0xe6622a8641109e 0x8942d0818b0d31 0x15dc11889148b43)) (q (w 0x192c30f85a1059a 0x213c10286970c9a 0xeb4290852908aa 0x1e7c1cc823f01fa) (w 0x8fc2de40fd8fce 0x14a41cc80fd0026 0xeb43cf884f0a42 0x24543c340fd88aa))) (q (q (w 0xe6622a86970462 0x6222d0ca890311 0x21541f745bd9216 0x1e84186851d062e) (w 0x1f94311475f801a 0x17dc325840b052e 0x1dcc1f485210a52 0x8fc082875f060e)) (q (w 0x342de85a10486 0xfba14bc39901fa 0x15a21ccc5210aba 0xaac1cc83e10a3a) (w 0x90c11f81050922 0x191c48a877c820b 0x54c20784a30abb 0x8c408283e507d2)))))) (q (q (q (q (q (w 0x8fc22a82970d2e 0x54e01a829e820b 0xfb41188a8d0b52 0x115400984910d2e) (w 0xa5e0c4841f0fba 0x16a454680351195 0x240c480130462 0x90c29082970abe)) (q (w 0x1154082841f0fba 0x16a436c8152852f 0xa5c1f586970462 0x3f43ee841f0312) (w 0x54e22a81050026 0xba42c181df11d9 0x60447c87030f06 0x8c408085a90db2))) (q (q (w 0x115400980fd001a 0x54c08286970312 0x5aa082c4550c82 0x187a0a9c06305ce) (w 0x18542fb823f11aa 0x115408282050026 0x19344138646820b 0x160a14bc6450932)) (q (w 0xa5a14fc2e912fa 0x149c1f484910946 0x45214bc00d053e 0x19022d0c6fd036a) (w 0xa7c2a685a1052e 0x414291818911ee 0x41607e800d08aa 0x8540ef839f06dd)))) (q (q (q (w 0x22e40d780490f86 0x12653b8945029e 0xa5e2ef87cb0bd9 0x80410a8a590f12) (w 0x168619f805103f6 0x29642dec4f70c8d 0x1f41cf836f0992 0x18445c85a100b2)) (q (w 0x12440c484990006 0x1914379862a80b3 0x164004406180f6 0x12436682050e6e) (w 0xfac291855f0506 0x128c07e87dd061a 0xfa424b84910312 0x3408285270762))) (q (q (w 0x18430a404988aa 0xfa424b818b0092 0x285a024c1050a4e 0x22fc00c81ef0ba6) (w 0x74c00480130c2a 0xd6c1a381a70362 0xc3402487f30b5a 0x62425180fd0fba)) (q (w 0xec41f484970922 0x115432084550a4e 0xa0c00982ae8093 0x133433e40598d76) (w 0x1f5c3a2828f0806 0x191c2ab8555070a 0x1914030c64b0c3e 0x81624c8321094a))))) (q (q (q (q (w 0xab40c0870306f5 0x160c16681a1126a 0x1dcc54384eb01be 0x19040e38205061a) (w 0x11541f484910312 0x16622a83eb00b2 0x36c27083150b05 0x62402488b100b2)) (q (w 0x149c29183b10a52 0x12608280fd001a 0x78c02cc16b103d 0x1bf40db804b0d9e) (w 0x2940c142058fe6 0xa3e0b5816d009a 0x1854006859502d5 0x177a156c89900be))) (q (q (w 0x191c28489350352 0x78c1808209040e 0x81415682cd03b6 0x65400480fd01ba) (w 0x64400986150312 0xfa41d88245092e 0x115400681050092 0x25ac13f875e840b)) (q (w 0xab627384eb09c2 0x7540ed86b71131 0x14cc156858305de 0xfb414242ad801a) (w 0xd1e24984970abe 0xfb61f2848d0ad5 0xfb41ccc3990921 0x14841a3827f04f6)))) (q (q (q (w 0x15341568188868f 0x12408280fd068e 0x2262156c2050a42 0x160c0ea81db03f2) (w 0xc340c486db09d6 0x259c07e800d0b8e 0x41415688ad017a 0x1c221a3c2050092)) (q (w 0x6240cb81a10782 0x1f6418684e50b06 0x204377837a8343 0xf9416688f90e12) (w 0xc1c27587730b06 0x6240cb890d0ebe 0x3429983470342 0x1c002852101fa))) (q (q (w 0xab445680c3017a 0x6860248105040a 0xbfa1a3c2b70c55 0x167a1e0c62b0c26) (w 0x1a416d816b02ee 0x65c00682ab0782 0x6c408a41978512 0x65e0cb83ec87cb)) (q (w 0xd1c1f6c6130c55 0x7e404981a702ca 0x204033821506de 0xd2c006892f0b0e) (w 0x76c3d7815c80cf 0x1a40b2816b0306 0x18540438037103e 0x3422a80670026))))))) (q (q (q (q (q (q (w 0xdc0f781d080cf 0x74c0098615010e 0x4541f284ff034e 0x124c25180670fe6) (w 0xc341cc830f032e 0x6843c187dd0312 0x1c4b380bd0186 0x81415688ad000a)) (q (w 0x11540828049044a 0x26cc0ac403781fa 0x3740b5861700f6 0x6fc37e86ff153e) (w 0x26640f2888f000e 0xcec3c681e303be 0x4c2568307132e 0x109431040498c2a))) (q (q (w 0x1240c440678c9e 0x115401b80fd001a 0xf32024c7990abe 0x2692043c1890362) (w 0x2acc06f40938d3e 0x22cc2f240c3951a 0x5dc32c86530c5a 0x24e0498086820b)) (q (w 0x12fa024c0370092 0x149a0acc36d06c2 0x1182065c3b10196 0xdc049415d922a) (w 0x191c03d88e88127 0x19c421833f0c2a 0xdc0d381b5036e 0x65e0c4861508aa)))) (q (q (q (w 0x65c1af8809081d 0x115402480930026 0x5ac48a866e8093 0x37403386a102b2) (w 0x18540d381b50586 0x199c447878f0026 0x1e0c21b83b1037e 0x3402488b10a9a)) (q (w 0x12622a803701fa 0x6fc44781b50311 0x5ac0bf86ca8127 0xbcc0ac86fd0dfe) (w 0x3437386a10382 0x115400980dd0c2a 0x3f40248ab50126 0x1cfc0e84197834e))) (q (q (w 0x1dfc3c6817f060e 0x75c0ec814f02d6 0x65c0e981d5036e 0x37430a800d034e) (w 0x2ad404984550026 0x191a024c0fd0092 0x130426486410ec6 0x12622a86150092)) (q (w 0x223a049c6fd029d 0x6860d881978d4e 0xfea024c0490312 0x90c29341bf80da) (w 0x1d943ef41ef8762 0x80c39140498092 0x81646b86468407 0xcac14782ad859a))))) (q (q (q (q (w 0xa3e004831f00be 0x1a4156c2ad02d5 0xa3c53b8319061a 0x37422a8037001a) (w 0x6e00d8ab501fa 0x253c0fe80210011 0xf041f7801b0c2a 0x1e0c0c48561054e)) (q (w 0x80c55a80fd0a42 0xfea00dc2850512 0x53c036807f1142 0x11544a781fd0012) (w 0xc1c06e8819001a 0xdc07e871b054e 0xf841428289156a 0xa1c101801b090e))) (q (q (w 0xc6619e8682851f 0x75c00a8347873e 0xd2c004807f038a 0x253c0fe81f912be) (w 0xa3c15784ab0026 0x115400d83e107d2 0x12401b80fd001a 0x6e1428203156a)) (q (w 0xabc36e895f0025 0xd860b583fa851f 0x53c03681d503ae 0xdb64a781fd03f2) (w 0x60c03d82db07f5 0x19ea1ccc00d08aa 0x1ec1fd82db0dea 0xdb430a8a290306)))) (q (q (q (w 0x62414782a701ba 0xdc07e800d0036 0x80c55a84550092 0xfea00dc2850512) (w 0x18540c1807b02da 0x85c0ee81db0436 0x4c06e800d08aa 0x53a147c455042e)) (q (w 0x1ec400d436d809a 0x239200dc2850512 0x53c029836d03fe 0x53c44e405382d6) (w 0x18c02f80690306 0x22ac3a78a9e884b 0x12b40fc8335133a 0xb341d081db03aa))) (q (q (w 0x3422a842500a6 0x3740708203006e 0x15ac4ba8189156a 0x1e0c1f3852704fa) (w 0x40c07f80fd07d6 0x6bc0ff401b8036 0xfec03680538b0e 0x62400d81039132)) (q (w 0x149a00dc0490406 0xc02101c27f07d6 0x7ec31582010c26 0x9f40d7800884fb) (w 0x1b40c48a5d031e 0x9f600d8ab507f6 0x193432188af0c8d 0x221c52c864b0c8a)))))) (q (q (q (q (q (w 0x19040fd8189042a 0x121e2a885748743 0xe1c16a846305fe 0x18ac0c485e30d46) (w 0x1324243448d8c96 0xb54452846305fe 0x6242f184ab070e 0x1914246864b0c56)) (q (w 0x1cd41d0807d0c9a 0x2413d86bd0c82 0x2ad402480370a46 0x6c22a8013031e) (w 0x147455c83ee8743 0xa9c569841f0d5e 0x4c0c783a10a9a 0x80c01b80fd08aa))) (q (q (w 0xdb438443a18036 0x53a243c16d05b6 0x1c240fd816b035e 0x124603e8008891b) (w 0x124421282150919 0x10940c784870306 0xe6451482ac890f 0x121c30a819b14ee)) (q (w 0xdc0068189084a 0x37413e801b08aa 0xab655a80fd0742 0x76c0f186dd0409) (w 0x66c53b816b059a 0x62421284870c2a 0x9f41d080dd055a 0xdc07e800d08aa)))) (q (q (q (w 0x1852102c01b156a 0x1a240c781a714ce 0x62c11882e70012 0x266c0cd427d8312) (w 0x62413e8149147a 0x80c102823f0ce2 0x6e01b8ab50036 0x20241f7851d1121)) (q (w 0x12ac1f0833c840b 0xdbc18682050f06 0x7740ef82c5073e 0x6b453287930402) (w 0x1c24006845511da 0x77c10a834684fb 0x118430642ad83ba 0xe7c4b489150c56))) (q (q (w 0x7640eb831906fa 0x103c38482ad079a 0x1154359856b0512 0x29640ae4347801a) (w 0x374320848d0733 0x75c0528455001a 0xd1c2568335079a 0x153400288ad07c2)) (q (w 0xd2c011827d086e 0x1240cc80270006 0x67400c801f01fa 0xc121d0c0370036) (w 0x118c1df864d0866 0x30c0828a5908c2 0xc608780310266 0xf340eb80a50742))))) (q (q (q (q (w 0x11542af854f07aa 0xd1c25683350642 0x153400288ad07c2 0xd2c011827d086e) (w 0x6400f80270006 0x12400d8199033a 0xc2061c0fd006e 0x1445683e107aa)) (q (w 0x6c21b854d0a9e 0xc622a832101fa 0x374320816b0731 0x30c0ee82150062) (w 0x29dc0068455095a 0x22b41f083470abe 0x9f421b854d000a 0x6401380030696))) (q (q (w 0x1c2407e80490046 0x6c0cc819d003e 0x12340ae4031806e 0x115400680dd0c82) (w 0xdf444381d7000a 0x15340188217100e 0xc1a5827d086e 0x8c00c801f004e)) (q (w 0xdc0248199033a 0xc12061c0fd0036 0x190c0aec485064a 0x12642308463077e) (w 0x30c08783058c82 0x1274403834d06fa 0xd1c2af8031042e 0x22b42a683e10a9e)))) (q (q (q (w 0x9c1a5827d086e 0x140118019003e 0x62c0cc819d0006 0xdc07e845507aa) (w 0xc12018c01b0092 0x134c32340c38a9e 0x12432684990c8a 0x18ac13886ac8333)) (q (w 0x9c632681750c3e 0x1b403d80530c29 0xd3413880c284fb 0x664254830d04fa) (w 0x12401b845507aa 0x6c21b854d0062 0x39c0ba40c381fa 0x124061810f04fa))) (q (q (w 0x1902061c01b0062 0x11541f8819988c6 0x20400388ac84e3 0xe7c19e836307d2) (w 0x49e22a812702ee 0xd2a13ec96706d9 0x1fc248405180a2 0x1a4065836f073e)) (w 0x1a60068455060e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3210093790334648975377),(5,396347555212083210),(6,16309264599),(8,3221610510),(9,15033811097),(13,9298253512118308888756),(24,76171292771273186215305383),(27,1094501718212403380),(29,1837521980254511180),(31,100609340956698),(36,9298253517066849673396),(39,9298280512273448853643),(40,15705137295),(41,8633913992245639692430),(44,66497856892330522419757103),(46,53199119357152700186869899),(48,5030631847934876166703939207102508),(51,8486511180284925698090),(52,22199232527651686007599599033418559303695320981647),(53,7932924208295196278922),(57,842273747176341654),(59,73450582433781526690152601),(65,11678122127),(66,117659959230615),(67,8671005642625423638703),(68,102816686727334),(73,1058470169729523858),(74,71334740848004539675189385),(76,1139543211641249949),(79,131951059804252),(87,213313376452625),(89,1121528811051475117),(90,34456525915544701768908806),(92,534854176828936409132123234440),(93,8117414157133615882380),(97,5111768929407581530897960989466704),(109,9150679564477508518063),(115,12215058455),(122,1062978718367301770),(126,1094498968695120052),(128,842269349196906635),(129,1053944578997272732),(130,623994323613987639373434396768),(132,1099011912359174291),(133,8929066404873044705419),(138,1094503917570834570),(139,3246879173397098709007),(145,36558171682005433899783182154179158156),(147,181856112821915675197768622174465369685076574018412687),(158,10469466139),(161,96768432914478),(163,102815948316811),(165,12483526811),(166,963870386218524806),(169,66497819940297229514997905),(170,1094492919233421465),(172,129207784546445),(173,4462662483846673612684796093325338),(174,2434146675099495572848423263846424),(175,8965964399368870273158),(177,56825306493165181198278796),(194,222104838832168),(198,102816082640952),(203,9298240006267967234218),(204,15033106512),(208,9298240006267967234221),(212,128652524609583),(213,90068884541281916531621932),(223,12483526799),(229,131956428898396),(232,131951059394602),(245,3288653839),(246,1121529912375025817),(247,1094498968694907027),(257,8966135551548410093719),(258,616567589740679760504882905136),(265,33851841631294956146851856),(275,3959873584),(276,109413756493959),(280,102816418078859),(282,968375087236817043),(291,842269349062525062),(296,1121528813870252205),(297,8389361717),(298,100061464420422),(311,9335174031209475530930),(312,14564384848),(316,247725470584586255),(318,1094498966748487823),(327,4929222285773876527853753047818386),(328,66498779342142890883367052),(331,1135009370342817808),(335,1139531664554606765),(342,2676405243083023954823005506253636070834282632),(346,103916399591581),(350,517946396431958042),(352,824241202764570638),(363,76171477058537497052282930),(364,16644489276),(365,623988277582909994478114914452),(368,851280947034923158),(373,9187573047675984707756),(376,1085496716772851885),(378,138551150198940),(379,517972787932479526),(380,76170997447705630625464474),(394,8707921672960839467182),(396,39216931939441972540383522010923368584),(406,7416487435122425118868),(409,1135044011537080521),(411,53198639705774138227523718),(428,1121528813870317752),(430,14832722058),(431,129207784546474),(432,66497856892330522419757070),(434,9298244509318241452204),(436,8486322025807343648902),(437,15033876654),(438,102264984453263),(445,136351656902716),(448,68727060889677),(455,101167352037423),(456,132506252378321),(458,1085494517279621265),(461,134156727894237),(463,131956429430928),(466,34759827421229969580310534),(469,12470512452018630737938),(477,8560329690579020923014),(478,28110587807869520008265734),(480,138550948626488),(481,8892389117548709028049),(482,1121529362283692178),(484,1121530462734844065),(485,76171514204273412018733236),(486,1035927981665935530),(492,56630755123282),(497,1094503917570973871),(498,8966176092740612628618),(502,138550948626493),(505,12483526712),(506,1824024375511933004),(508,9335169526511208628397),(509,12483526670),(510,2535600817008984088945030200721448),(515,1837521980254421017),(519,1121523865061081240),(522,136904298930380),(523,100063947726877),(524,10469466129),(528,9187573055923462873301),(529,123709622419609),(531,132505110650929),(533,1121523314298642585),(534,139102986330284),(536,1837537373954220104),(539,9003105606937009897652),(542,4575211411229903487004),(548,127005874855996),(550,1121515066753458342),(551,73148535446313658018480273),(552,1094478076094832794),(553,133605831188693),(556,1040428282691068039),(558,126458199146543),(566,4612231016110881308731),(576,53199119357154349924098187),(584,788210208870621318),(592,517946396499173398),(610,1058442681200779430),(616,102816753746090),(617,563012083009781840),(619,37480722275694266527842348),(620,12685107357),(633,76171477306278366437310636),(634,1058470169864003754),(636,37783396483986936012668976),(642,9298244509318174744777),(646,1841985993033465862),(662,544998782736703544),(663,623994324093756131316914692244),(664,1094477526137757862),(672,1139547609688113333),(675,9150688575525389566132),(686,1135039062526361697),(695,1058442681200550027),(701,96768768565387),(706,213856219643910),(707,8633913992245169733770),(708,213308745809960),(709,222652312666118),(710,224851335921670),(711,8302025739450220544153),(713,74962367014719950362878150),(715,8302025739450220486801),(716,4612203990662611656750),(717,11878653990),(718,1486246156517867590),(721,1013428677374115933),(723,9187564044322335940742),(724,842269349196734603),(727,1090000867430719627),(728,842273747243294867),(729,126455515504777),(730,3959881757),(731,9003105611887832391855),(732,224306009833544),(734,131948643942480),(738,129206173704365),(739,127008761258150),(740,1099011914909532372),(742,1058448728514674830),(743,9298001285247925452954),(744,56524108186546137139044491),(745,131953073455153),(746,1094475326912929942),(749,563012083009585200),(762,117659959230487),(764,9150593966942228054066),(768,136351656902713),(771,9297996768450332860508),(775,1135039057962139695),(776,614092315158176105130213417135),(779,131951059410991),(780,9150639005139001606187),(781,1040455772025577647),(782,9335115480016877265084),(788,963872585039691799),(799,126458199916624),(808,1085496717980631215),(810,1062978718702846090),(815,132506923163821),(818,136349643186268),(819,9298240006267967332527),(820,1040455771018903687),(821,9150621011627119288416),(822,69518842983037269615321177),(823,1117024659184558172),(824,1094477526070411414),(825,7583760401),(826,1094503917638443206),(827,119311441690777),(828,544999334170386520),(829,66497856892333821424468114),(830,3099395317540793450536),(831,7674696810111240904840),(832,119311240405195),(834,94012204007450),(835,828762948495417479),(836,1094478076094898346),(837,7583760431),(838,6936818038314068230282),(839,828762947153240211),(840,828762940777127962),(841,481917598943272974),(842,544997683292143664),(844,66524144877606),(845,1135043461982617785),(846,109962371203209),(847,12081045675),(848,9298240006267967471788),(850,1062978716488294539),(852,65288156192370657376403591),(853,1139547609687875756),(854,8389091384),(855,1121523864993988761),(856,1121523865665069209),(857,1085495065290580110),(858,139103322218696),(859,1040432131049119914),(860,792729753295634571),(861,1040432131183337622),(862,1121530462063755417),(863,1094498968627798197),(864,1121496924475826326),(865,213310893555784),(866,1139547611231617208),(867,103366643826827),(868,1058448728581857446),(871,1094504467595583658),(872,1139547611231748312),(873,1040432130981970062),(874,9298239962828600213552),(875,842269348726947979),(876,116560246309013),(878,1117025214578606256),(879,842274297670213779),(880,1062946278747152465),(881,98416760938639),(882,129206173802669),(883,9298240006267967512748),(884,3758481425),(885,102816753819802),(886,1094477526070509718),(887,65288783350142316842197135),(888,544999333096259609),(890,1548344),(891,12685050027),(892,842273747176202390),(893,138550948593785),(894,129207784136843),(895,129207784038539),(896,8120623152),(897,7933050312382290796692),(898,1139531660124684344),(899,1117027414004408500),(900,103915594293390),(901,517946946456313882),(902,828762948696744074),(903,463901551636135983),(904,136349643186265),(905,131953543487632),(906,1121530462130905259),(907,9298280542513307254996),(908,134702456807590),(909,9187577558973267247304),(910,8486326530506415587462),(911,1094477526070542490),(912,5838684185),(913,1094498968359362743),(914,100617461899411),(915,563016481593032760),(916,127007620407462),(917,1099011915513651410),(918,8389066781),(919,8965964399369407144070),(920,1121528813870252208),(921,1085481867526471705),(924,134702725243050),(925,213009),(926,12483526678),(927,62871522110311706454532236),(928,385050),(929,1099011914909311159),(930,62129655578721),(931,180241),(932,5838921754),(933,8120967241),(934,66526963793945),(936,56630755123222),(937,69521204589670402100478086),(938,10402586649),(939,1269782),(940,544997684231815238),(941,30790016974873),(942,5838921742),(944,47832514355250),(947,116010826260627),(948,1008906382290452540),(949,1121529913046130869),(950,963882484068057287),(951,8966176093294126874824),(952,1044962122311319752),(953,9150666051479267770566),(954,134702725243034),(955,1121530463808970968),(956,1139547611231781084),(957,1121530459982667868),(958,7584096348),(959,129758144512209),(960,1121529911972389045),(962,544997684231815255),(963,136354475475036),(965,1515580),(966,129758144512204),(968,12416163899),(970,136901614207129),(971,101167352135815),(972,9187577560622870315190),(973,139100905963677),(974,824258249557745814),(975,133605831123122),(977,224855966466058),(978,846779546229506194),(979,9187573055923462799573),(980,968374537145409671),(981,5838675985),(982,76171477315273469722001586),(984,1450040),(985,1044962122311319761),(986,557135888647129120346935074961),(987,7583907857),(988,8597223194669492920498),(989,1450044),(990,130299712045136),(991,101167352135706),(992,76171292834334579537576138),(993,792729753094414482),(994,76473745650166570851860680),(995,9187564043226314358984),(996,9187451394952519974969),(997,8389091376),(998,544757697290793403921059741836),(999,12027736550504988753992),(1000,1058442131310518414),(1001,1139547609419407541),(1002,1139540462862213293),(1003,544999334170198057),(1005,11678220347),(1008,76171477315286115515269330),(1009,1094504467595583690),(1010,7584096344),(1012,1139534414541709485),(1013,6241755206),(1015,11207565354),(1016,534852967607865303783185719431),(1018,8929066404872709161106),(1019,62871559003799853403832455),(1021,32038452888361113923944458),(1023,1044962122311057582),(1024,8929061901822569136274),(1025,1040432681274704047),(1026,1515568),(1027,9187564032779745624237),(1028,136903762043084),(1029,9187564043226314383574),(1030,9298280542513911234761),(1031,12685090988),(1032,1139539913106604205),(1033,846779546095403034),(1034,824241198402494478),(1035,8929070911221921120426),(1036,16107552824),(1037,842273746773524627),(1038,62129386946607),(1039,12483526703),(1040,1121529912375042229),(1041,842273747780214938),(1042,1139539913106366621),(1044,132502963167313),(1045,100615380738087),(1046,8966176069101918019757),(1047,100617260548156),(1048,139104597278893),(1049,76473745672679621185970321),(1050,133604757184693),(1051,8389599285),(1052,53199119357155448965939336),(1054,72846377854976078946623658),(1055,963849490866233370),(1056,8966153550553824026798),(1057,8670987639222433071242),(1058,1085496716772614289),(1059,1237006),(1060,62870636662092568835793031),(1061,465519862336850895076083253388),(1062,1121529913046376658),(1064,1099011913835520147),(1065,1135039059170918456),(1067,586851588373261827712784408718),(1068,1139547609419415733),(1069,1139547609687883957),(1070,1103514962096447634),(1071,97318390079534),(1072,131957033476281),(1073,74962367014719950362837190),(1074,74961665777173691131297888),(1075,6936818045462168944774),(1076,3959816221),(1077,1085496717980688564),(1078,1058448728716075162),(1079,1094503917571096746),(1080,6456630674214866862095),(1081,52896887902249042893193350),(1082,224854087524358),(1083,213308745850927),(1084,123709890822301),(1085,3959857177),(1086,222104838873135),(1087,102816485294234),(1089,393263),(1090,1094503917571219669),(1091,1085463729074946190),(1092,119311374639250),(1093,139102986346675),(1094,1058470170870497418),(1095,129207784259722),(1097,70427603630808318149271692),(1098,139102986313901),(1099,252231818991026191),(1100,12483674268),(1101,129205167054904),(1103,91812442529806),(1105,623997044361407791259610415304),(1106,9150670557827942441133),(1107,9187573055923462873261),(1108,1135011021960126620),(1109,98416425255046),(1110,8966135548799832473746),(1113,68727060520977),(1114,1040432681274695830),(1115,14027415695),(1116,8523413684433464967302),(1117,4746598883509989897574609851596936),(1118,62127104729102),(1119,127008760782983),(1120,66528238821401),(1121,68009751991577410062631048),(1122,1094477526070321287),(1123,8707709978488712847499),(1124,8486466123397393989648),(1126,571996610354779223037291446446),(1127,56630687957006),(1128,7584153617),(1129,385046),(1132,1008885488952279121),(1133,1171482),(1134,544750442702745451429784289418),(1135,1085496717980573866),(1136,1425434),(1137,1425563),(1138,1425430),(1139,1237039),(1140,62128917135374),(1141,1094475876803190950),(1142,846779546095444141),(1143,9335169496821240537242),(1144,69823804974938738677637293),(1145,9298276039463032791218),(1146,12214525975),(1147,102816283992218),(1148,136351858450599),(1149,1040455773099180166),(1150,1094503917571063974),(1151,1094503917638443174),(1152,59848248285541806252294279),(1154,121510397894802),(1155,6862977020473640075402),(1156,139104597278907),(1158,1139539913509036205),(1159,842269349196808334),(1160,1085495068646342832),(1161,73146875099735434166681735),(1162,138553498763357),(1163,1139547611231781052),(1164,136349643571297),(1165,123709286932626),(1166,1058470169796796554),(1167,1040455770549117063),(1168,123709286916241),(1169,96768768532615),(1170,1139531664621732011),(1171,828762948562706598),(1172,1085496717980590253),(1173,134702725243019),(1174,9187559539076259971256),(1175,130303873360038),(1176,134705611301043),(1177,1121528814205984944),(1179,1139544860908757149),(1180,1121515618388508818),(1181,1094503917571219657),(1182,963886882651439303),(1183,56221839824645732097507474),(1185,1121524415823773900),(1187,131955691233424),(1188,96218407903247),(1190,16106922076),(1191,96768768655499),(1193,626464157735231702525732356240),(1194,109961297395849),(1195,1008925627905581208),(1196,517972787999858726),(1197,128106460790951),(1198,702640713217220636),(1199,8744810635517526139046),(1200,14027415690),(1201,103916131229846),(1202,534850550051387489403358281862),(1203,133605830647955),(1205,1117024664487215270),(1206,129204428840975),(1207,1103480874954039442),(1209,126458199146510),(1211,968375087236792473),(1212,14362787863),(1213,9335169527061702738093),(1215,102816619585708),(1216,914334090999971996),(1217,544999334170386488),(1218,224852074258438),(1219,1841985993033531402),(1220,842273747042017434),(1221,1085463728873414798),(1222,1080990368768589838),(1223,12483526683),(1224,6899911046515666509959),(1225,1058470169796780170),(1226,101167351849095),(1227,136903225057464),(1228,15906275499),(1234,9298240006267967250602),(1236,1040432681274720431),(1237,136901614297260),(1238,1139513522210095258),(1240,828762948898177171),(1241,10469466126),(1243,126451555590243),(1244,8486322025807343665286),(1245,544755279439118145865691332752),(1248,56630687907887),(1249,47832514355238),(1251,4026982425),(1252,138554573168781),(1253,118207768879242),(1254,134702725259445),(1255,3221610534),(1256,134702725169306),(1257,14026924169),(1260,1099011913835569335),(1261,136351858401432),(1262,1067480117562171565),(1264,94015492808778),(1265,98967926202513),(1266,1040432681274515591),(1267,6863017558368784269427),(1269,1058470169058599051),(1270,1040455773099180175),(1271,824255500577259655),(1272,213858971246598),(1273,11879292987),(1275,1121530462734844057),(1276,72846451650961772264423600),(1277,1085497267669303441),(1279,1094498968627724434),(1280,9187573055923462873297),(1282,96768768688167),(1284,8560262142083443261511),(1285,1085464276884332678),(1286,4381530368342877992108297727049862),(1288,8302025743848803926161),(1290,1139547611231649980),(1292,68727060521007),(1294,118209782145162),(1295,2176950012070290743302),(1296,481918149437308975),(1297,1053939631262097546),(1298,1139543212648169648),(1299,8966176092743229816966),(1300,1121528812594897041),(1301,132503232192657),(1302,517972787932577842),(1304,8929278100996183343247),(1305,91816201084998),(1306,103916131229862),(1307,8120664119),(1308,6510280721),(1309,76472675437228434505547921),(1311,47832447180817),(1313,1058458625931436205),(1314,96768768655382),(1315,126449743486998),(1316,130304678666394),(1317,62871559003796005113151628),(1319,842268248410013742),(1320,261224173362364431),(1321,9187573052623585460403),(1322,1121528813870096557),(1323,1269911),(1324,131951059804241),(1326,1425423),(1330,842269349196734606),(1331,3154460710),(1332,5838856217),(1333,1058470169796780186),(1334,1139547609419391129),(1335,6899861494274374975636),(1336,6936818046012461826194),(1337,16443138220),(1339,12483518599),(1340,139100906021036),(1341,16980091067),(1342,534850550051387489403224064134),(1343,66498779112442267255906444),(1344,101717107900569),(1346,508963388580306958),(1347,139101979648157),(1349,5369282607),(1351,76472675473257231524511897),(1352,76171182140359338062487722),(1357,1094492919300546707),(1363,6936818045460759527558),(1365,1237135),(1366,9150670557278186627245),(1368,842272098110193806),(1369,1094498968694833299),(1370,1094498968694874259),(1371,9150409314410643521686),(1372,128108541304966),(1373,102262970916881),(1374,1080963975791575094),(1375,72846414644858892733243558),(1376,1179663),(1377,1179670),(1378,1237136),(1379,68727597391927),(1380,9187573055923462799541),(1385,1121514516997619865),(1388,1085463728604979342),(1389,15033139288),(1390,15034196056),(1392,1761376),(1393,16106922065)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084043,get4 s2084043 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084043 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcf44dc807f073d 0x34445683e9055a 0xc3409382db0242 0x107c01b800d00d2) (w 0x14c028827d125e 0x12401884550026 0x6c21b854d0abe 0x14614483c101fa)) (q (w 0x1a601880490205 0x32e00280070101 0x40e0c182db01ba 0xec40b580bd0a4d) (w 0x1fc0fc849103aa 0x9f4006821500c6 0x1abc52c80c2824f 0x85c0b48051020a))) (q (q (w 0x10dc2a681dd03b6 0x9f409381030036 0x1a4024803100a6 0x14622a800d01fa) (w 0xdf455f8a590209 0x5ac08e86af0186 0x7e40ea81d702d2 0x9f4093810300a2)) (q (w 0x124006845500a6 0x6c21b854d0062 0x2aca028c06901fa 0x30a081c0dd017a) (w 0x76c0f1840f0dc2 0x259c456867b07c2 0x340c1864105b6 0x1a400d84370a9a)))) (q (q (q (w 0x115402880130206 0x9c4207406981fa 0x190432383850186 0x14400980691452) (w 0x3f422a84370a9a 0x54c0bf40518036 0x14400684550306 0xc32034c0fd0206)) (q (w 0x14241b78a590fee 0x19c1a5846106fa 0x74c0eb81b30012 0x11441648615034e) (w 0x11843b44067922a 0xdf42848ae28187 0x22a43b480c3020b 0x29bc48a8067059a))) (q (q (w 0x115447b8a4900d2 0x6c0248037001a 0x3f4081805103de 0x18540d681fe80cf) (w 0xc40b9806d00f6 0x19e033813700a2 0x19dc18c82050955 0x84162839f06de)) (q (w 0x85c040801d002a 0x8040ee81db042a 0x6b41a583cd03fe 0x19c009892f0202) (w 0x3422a803100a2 0x6c024803701fa 0x139c3ea401b8312 0x10dc299818907f2))))) (q (q (q (q (w 0xc600d8037001a 0x139c14787790db9 0x6c01b80fd001a 0xc60188189156a) (w 0x28543bc81e30311 0x22640df81fa8093 0x14617781db03aa 0x66c0818a7700b1)) (q (w 0x11540fd80130c2a 0x7944cc803701fa 0x624028858303be 0xd8202cc01b001a) (w 0x160c0f280fd0206 0x6c006818900a2 0x1a52033c27d00da 0x178c1c287e50422))) (q (q (w 0x5dc32086470c96 0xfec22a800d02d2 0x794036827d00ce 0x1240c480510b06) (w 0x19e006801b0062 0x7ec02c8013156d 0x77c4cc845500ce 0x1240c480510b06)) (q (w 0x239202cc01b001a 0x164070820312be 0x624028858303be 0x155a028c01b001a) (w 0x191c32585590cda 0xdc29486010c82 0x115400d84370a66 0x219202cc0510062)))) (q (q (q (w 0x19e32986570cd6 0x13f40e7806109ad 0x1863be83850e8a 0xde432d81eb02b9) (w 0xd5c03083250e96 0xefc1c2874509fa 0x192a030c77d0fca 0x1863f280610aa6)) (q (w 0x18431182950cc1 0x192c4c1864280c3 0x43c03380610c8e 0x14a42b683d500b2) (w 0x14421b8533006e 0xc601884550036 0x1463c684e10311 0xd7c26f86f70b05))) (q (q (w 0x6c018800d00a2 0x6c00680488063 0x146009837a8093 0x1662fd870f0be1) (w 0x1643ad86f10c49 0x160429485f90c02 0x8fc0c482e90c2a 0xa7c0c44059844a)) (q (w 0xf3202cc01300b2 0x6b411f858303be 0x1640c4829f05d2 0xdc00d80310092) (w 0x178a00dc00d08aa 0x23b40c482150e76 0x238416481370312 0x118a018c2c9026e)))))) (q (q (q (q (q (w 0x6b41b540378e22 0x8fc0c484550062 0x1da43bd866e8063 0x12622a89150556) (w 0x7c00485a90395 0x124009870903f2 0xafc166823f0486 0x146c48489151152)) (q (w 0x62401882e7001a 0x142024c01b08aa 0x24cc2848507107a 0xb3411f847b0092) (w 0x24240f188a9057e 0xc4173800d0a36 0x12622a801b0312 0x12b2028c6dd0cdd))) (q (q (w 0x104420d86810a12 0x1da402885690ace 0x1b9404380130556 0x78c48a804908f2) (w 0xc416682e71152 0x115428d823f1212 0xc600d8189001a 0x62401888e311ed)) (q (w 0x14646d87088093 0x4dc02481ad058a 0xc60c4803111ee 0x1261f084130f59) (w 0x1de202cc479010d 0x1c22030ca1503c6 0xfba033c2ef037e 0x19dc0fd848f1556)))) (q (q (q (w 0x13ac4cc892f0a32 0x4c03385830b02 0x62423d803108aa 0x3444a800d0036) (w 0x176c32240678312 0x19043268a590c8e 0x1a61008217042a 0x191c4998a370c95)) (q (w 0x18ac2f188b305aa 0x22061c64d0c3e 0x18c05d81690af6 0x41423040fd82ee) (w 0x3f448a80690c82 0x1a423d80c308b2 0x64c07e83fa8203 0x340348101125e))) (q (q (w 0x1b422a801308f6 0x18ac563864a81fb 0x15ac081c64d0c3e 0x5ac0b4811d023e) (w 0x3f406587c307f6 0x24bc0fd848b00da 0x34080899903ca 0x4c033806908f6)) (q (w 0x115400d81890062 0x4643e182da81fb 0x14641f780f90236 0x3420f86af0aca) (w 0x115400980310036 0x7e4245848f0206 0x1a407e81d505ea 0x6c0c4847b00ce))))) (q (q (q (q (w 0x19e22a80130062 0x191c1bb88e911b1 0x3f4038829681fb 0x76c2e28583067e) (w 0x197c100821503be 0x1154009806700b2 0xc400d8189001a 0x187c16a89c680b3)) (q (w 0x164326862b0bee 0x102c38240678062 0x18430085f70c96 0x3402c80670312) (w 0x239202cc4550c82 0x13840ef847b1006 0x160c177873c80cf 0x146c14180e100ce))) (q (q (w 0x3403089db1062 0x25b442f85e280cf 0x3f60b9873b00f6 0x16942d5822f0355) (w 0x3942c2858b10ee 0x71c100896d02ea 0x21ec09f81410966 0x18ac07e87cb05aa)) (q (w 0x9b428785f70c9a 0x249a07ec47b00ce 0x11540c880690f22 0x28a420887a68203) (w 0x185450c81a90c8e 0x11e4315864b0202 0x19c07e86fb0c9a 0xfbc092836080cf)))) (q (q (q (w 0x240eb81d50636 0x15f4034894f03f2 0x147c120806d06da 0x1aec45a80530a36) (w 0x3423c89dd0322 0x1a607f84550026 0x153402483090ea5 0xec4120852515a6)) (q (w 0x164033806901fe 0x12600d81890062 0xde207ec0ff105d 0xfbc320830f14b2) (w 0x138c33b80fd0a3e 0x12400484910d4a 0x7e40fd818f00da 0x11ec0d8865f01fe))) (q (q (w 0x164033801300d2 0xc422a801b0312 0xc431582d50f76 0x3f610a856e8093) (w 0x19fa024c0490c99 0x2040668121023a 0x1c2435288b70012 0x160c14187a903b6)) (q (w 0x138428d85190296 0x1244188811104a 0x4c07f806908f6 0x624018805900ce) (w 0x6e00d800d08aa 0x34445826f0a81 0x4243d240318036 0x16604a86768093))))))) (q (q (q (q (q (q (w 0x80430588690c55 0x984133870280cf 0x222c2c0852500d3 0x16204ac01b001a) (w 0x4bc09584ef0696 0x24ac39c89cb0376 0x34132826b0a76 0x4c10c801b030e)) (q (w 0x1a43d2405988aa 0x8e402c85250762 0x4c202cc01b00ce 0x1572033c3e107d6) (w 0x3441a80698b02 0x33622a8ae10036 0x334033826700d1 0x1154570801b001a))) (q (q (w 0x19c130806880cf 0x1154570801b001a 0x14ec48a86d480cf 0x86402c809d00ce) (w 0x11540098ae10036 0xf9c09a40598402 0xfac09940678256 0x9ac12e852507c2)) (q (w 0x177a033c01b00ce 0x11841c3895d10d2 0x115448a8ae100d3 0x1c0c13387a4819b) (w 0x8e429281018762 0x80400d8095019a 0x40e22a80590302 0x14097841d0069)))) (q (q (q (w 0x97c49587a51396 0x1a4082c26904d6 0x19c081853b122a 0x6041008ae10036) (w 0x1e92034c45500b2 0x25429280cd0762 0x1a4132826104b2 0x6c10080590302)) (q (w 0x984024405988aa 0x402024c23904ca 0x1a600d80490472 0x19c03481050a49) (w 0x12600d82390092 0x248c034ca0b013d 0x9ac22f83f1025e 0x1640098ae10036))) (q (q (w 0x11540c08067122a 0x1a60348ae0813f 0x6600c801503f9 0x282c2db84ef0185) (w 0x19c04f801906d2 0x164009801b030e 0x12622a81810092 0xfac096801900d1)) (q (w 0x964131852507c2 0x6c48a804904ca 0x11540c080590026 0x12429d80948093) (w 0x12600d84550302 0x69c315813d0575 0xf841f586ef03f6 0xb34172826104ce))))) (q (q (q (q (w 0x3444585810a4a 0x16422a80130036 0xd944a640678092 0x1164004894f0916) (w 0x1a648a818708f6 0xf3425d86dd1299 0x1640098ae10b6e 0x25622a8067122a)) (q (w 0x27e00d83b110a1 0x2b8400d809500d1 0x12402c84550026 0xb5a034c09f00ce) (w 0x1a429182250472 0x19c48a8ae10036 0xaa435e406788aa 0x192a033c01b00ce))) (q (q (w 0x123c0fe40698c0e 0x3e423d83ef0dde 0x1a43d283b103de 0x99412f804900b2) (w 0x117c1f8826904d6 0x14ec0098537122a 0x2b8422a801b00ce 0xb40ce81fc80d3)) (q (w 0x15bc4e581310dde 0x117c1f880690c22 0x994135853b122a 0x16402480670a6e) (w 0x1154570801b0026 0x115448a87870093 0x14ec37a858080b3 0x6c006860100b2)))) (q (q (q (w 0x1e2c2b440498092 0x6c29b852507c2 0x9643bd40598092 0x6c29b8ae100b2) (w 0x11540248031122a 0xfb411c87a480b3 0x27c0188059059a 0xc600d80490a6e)) (q (w 0x17da024c53b126d 0xb5416c86bd138e 0x12430f864d0c56 0x8e412f800d0062) (w 0x59a02cc01b04b2 0x56c07340678cf6 0x1ccc331406982e2 0x1a400440958c06))) (q (q (w 0xb1c09b81450d8e 0x6c018805905c6 0x1af42fb4059801a 0xb644e382890a6e) (w 0x193431582d50d5a 0xc400680490c3e 0x1992018c0590036 0x6c1f0882102aa)) (q (w 0x252024cae10062 0x116c1c285590ae2 0x192c17f803706fa 0x160414481550092) (w 0xfac141826504c2 0xf84410800d046e 0xde57080310036 0x1cf402d875702d5)))))) (q (q (q (q (q (w 0x29c40708a1d1232 0x9941358a9b0506 0xdc41a85250f02 0x2b84018823702aa) (w 0x131a006c00d0036 0x2200dc4bf1332 0xc615187250d0e 0x6a01bc4150ad5)) (q (w 0x1dac3cc404988f2 0x126451940598a6e 0x118c1c1843080d3 0x73c2c4409588be) (w 0xbfc0d1857904a6 0x7243fd409f8602 0x30e15c82b70086 0x18aa066c2a713ed))) (q (q (w 0x250a07cc61f044e 0x2254080c443087e 0x416434860a8207 0x15fc40b855f0111) (w 0x120c0c581050c56 0x12640e981870402 0x111c0ed81df122e 0x1914081864308ea)) (q (w 0x245c3244103912a 0x40e08181db03be 0x1872082c4550c71 0x40c35a84a708fa) (w 0x22540ed81df122e 0x17dc3aa82c88207 0x1ac40ed81d30c56 0x11d43ac41038206)))) (q (q (q (w 0xe3427841098626 0x11c42be8831072e 0x62208cc17d1066 0x1064315411b9062) (w 0x1f140c487e9150e 0x12cc08c85e314da 0x62444a88068233 0x47608d853f0722)) (q (w 0x47e408833f0f6d 0x2a144bc842b0c85 0x464038863902ea 0x474323811f0c8a) (w 0x29b408d88330bc6 0x466536818908aa 0x2822000c0010601 0x22c45e84990056))) (q (q (w 0xae108838911a2 0xe2410888690001 0x40c403408b8c72 0x19c453d86f912f6) (w 0x5cc0708979026e 0x111c1fd89b302ea 0x115431c8467087e 0x1b6406987a48207)) (q (w 0x191a05cc0b9026a 0x1154038808b0206 0x18aa045c4470c16 0xa2416682d30172) (w 0x2e630583030602 0x4cc37c82a711dd 0x5cc0708979026e 0x11a422a83fb02ea))))) (q (q (q (q (w 0x178c019844708ca 0x2e2069c6b50116 0x34c03680a90402 0x1ad404585e30066) (w 0x11a4233843f088e 0x1b8c162408b88ca 0xac2ef40b98592 0x34e223873c8057)) (q (w 0x243c17481ad0171 0x18540b88137131e 0x6242fb80e911a6 0x111c04584550c72) (w 0x18a42da85ee8173 0x40e31c817101d2 0x5c408dc0e90bed 0x180413a861e823b))) (q (q (w 0x1bac42c411f844a 0x5c409b89ad023e 0x47431c411f8bea 0x47c11989ad026e) (w 0x2e4045846508aa 0x40e4c781028173 0x1154069811b0c71 0x18e2045c0b90116)) (q (w 0x21c418040b98e42 0x182c3ed82d31366 0x192a069c98f0c56 0x50a08ec6430f0a) (w 0x165a08fc06d00f6 0x1cec2ee41219242 0x59a092c17101e6 0x624176858104d6)))) (q (q (q (w 0x1d1c2f1817b1476 0x5c4069808b026e 0x46e22a86390236 0x622093c2930bed) (w 0x152406c816d03ca 0x254c03281208257 0x46c0bc808b02da 0x227c24a414381a6)) (q (w 0x185c1be833512e6 0x1854238832b00f6 0x1f0c211830d0242 0x7940ec81690176) (w 0x115404c8a8703be 0x160c069811b02f2 0x26604585810a72 0x622090c61703e1))) (q (q (w 0x160c2c0812b0132 0x34c08d81790116 0x50a04cc0d30f36 0xbb406b85810a8a) (w 0x34c08d808b030e 0x264214811881a7 0x26608d808b01a6 0x34e04c808b0d55)) (q (w 0x62208cc6170021 0x1d2430f411b84ca 0x1c340a1c6390257 0xb1c36381370236) (w 0x115404585810132 0x17da08dc08b085a 0x14a431c864b1182 0x34c08d808b0b02)))))))) (q (q (q (q (q (q (q (w 0x34e04c8a7908aa 0x13d208dc97911a5 0x18e20a2c2c50a36 0x4dc4094125824a) (w 0x160c52481df03b2 0x22c04c80d305d2 0x18e408486428117 0x191a04cc64b0c8a)) (q (w 0xa9c4f240d38412 0x7840eb86888213 0x1c2417081888297 0x556287880c82a7) (w 0x56e50a880f0d89 0x57631884750c5d 0xc320adc06102b5 0x1aa20bfc8851276))) (q (q (w 0x1bc0084181805a 0x1c842fe4011840e 0x288c45d406f8c76 0x4600885e68307) (w 0xc0a0d4c97f050d 0x18a40b841ab8ba6 0x6fe39085fe8367 0x244a0d9c2b90365)) (q (w 0x31433841c9800a 0x8fc39189ff0192 0x6b410b81f88397 0x16bc07a41eb831e) (w 0x3d626e8675036a 0x25aa0f7c2110001 0x3ec0e442038326 0x84654884c0840b)))) (q (q (q (w 0x287a117c23713fd 0x824441423990f6 0x48e0bb81228487 0x94e011801d0b99) (w 0x101a133c2590d75 0x95c33e426d8a1a 0x155c0e683270806 0x1c0212bc2ff0ab6)) (q (w 0xf32137c295112e 0x14d449042718a02 0x2407b89da84fb 0x295417941c5838a) (w 0x56c08086d0851f 0xb543e486ac8203 0x1e42c2809e82b7 0x23f4324429782ea))) (q (q (w 0xab6200864a853f 0x269215bc5270c91 0x11e425642b988f2 0xafe40488588577) (w 0x1922169c0711509 0x2b240c442d7801a 0x299437c425184a2 0x1a4430a862b05b3)) (q (w 0x25e4036807b0bc6 0x5c40b9873b01c2 0x16e418883aa85c3 0xa5c4c284390b82) (w 0x4ec16f816f00f2 0x19c44bc413b8272 0x263c09d817501c2 0x17da09dc50f026e))))) (q (q (q (q (w 0xa5e31c872105c2 0x4ec21d84cf0af1 0xb7c3968289052e 0x22c00686390c9a) (w 0x23aa09dc6450c16 0x1b4c0fe869f054a 0x1b403d86150322 0xb8e11f87be85c3)) (q (w 0xa5e17f8289052d 0x1bac42042e5801a 0x1c7c11f81bb0b9e 0x4dc4c78417047f) (w 0x4ec16f864b05ca 0x29ca172c60b0116 0x33436086150fa2 0x17bc036807b0bb2))) (q (q (w 0x38407481730e76 0xa5a174c60902e2 0x4ec00682e905be 0x340a1429785ca) (w 0x29ac17c88e48287 0x27dc0f685cf1262 0x22c14481270852 0x50c09b898f05fe)) (q (w 0x4ec16f861f12f2 0xbe20a1c00d05ca 0x263c0368615121e 0x5c40ba88d3026e) (w 0x22c0a1860501e6 0x193400686390276 0x8fc4c741438116 0x50c09d808b026e)))) (q (q (q (w 0x1a2402884d0847f 0x50c11f813b0376 0x50c11f82e311c2 0xfb401f863680a3) (w 0x50c045829700a2 0x8dc3344051847e 0x6444788a270312 0x72c4c787410c2a)) (q (w 0x4ec0288479001a 0xc2c280878c8287 0x23fc52983b30406 0x247c0c989ff115a) (w 0x80e23c800d000a 0x1dcc3c6850103f5 0xc2418581bd0dfe 0x97c11d85c90012))) (q (q (w 0x289c4ad847901b6 0x68453940db801a 0x11e406d87990946 0x19444cc8196847f) (w 0xc243c685c904be 0x11e411f876f060e 0xc1c350423f801a 0x22c006876f1222)) (q (w 0x164c350429788f2 0xf0c4fc42df88f2 0xbac14b895b05be 0x1c08a83e503ea) (w 0x289c11f879f13fe 0x263c3a086150406 0x45623c808b001a 0x11e400686bf10d5)))))) (q (q (q (q (q (w 0x1854006811a8407 0x1440a1811507c6 0x9f438d400d8276 0x1261c983970092) (w 0x12c490805514fd 0x2062028c38d0692 0x19c23d8a010e12 0x4ec0a380d9086e)) (q (w 0x3342b482890312 0x11ac233853503da 0x117208ac00708de 0x191c40e84990f66) (w 0x50e23f837d08aa 0x1e544fb85430311 0x50c30a81fb035e 0x27da0a3c921072e))) (q (q (w 0x50a0d7c2a90a86 0x8fe4f18615072e 0x8fa10fc1db043d 0x1f430a423f835e) (w 0x248411f81470286 0x2b044b94147872e 0x5b213ec37d08aa 0xa5e0fd870903ae)) (q (w 0x4d400e82a70219 0x43606589d3025a 0x18fc14bc2970311 0x9f2171c0d9021a) (w 0xc2422a847f0f8e 0xb8c09d42e5928e 0xdf422a82e50842 0x11ac4a381af08ce)))) (q (q (q (w 0x233c008413b88de 0x1854499807b0c72 0x4ec0c4865f09ba 0x251c0d7837d08aa) (w 0xdf422a845c8023 0xb8e18e83ba8277 0x11fc2e283490006 0x185410e813b0f8e)) (q (w 0x62210ec4550a06 0xf44086821d110e 0x1a7c35885650a6a 0x6bc4a380110a06) (w 0x11bc22a83090616 0x1154092401188d6 0x76c0b4810d826e 0x7b4006818903ba))) (q (q (w 0x119c04586b10e2e 0x496008846b08de 0x149411287610c3d 0x87648d84550c72) (w 0x76c08682c901f1 0x804154869f0446 0x14a07cc0110722 0x4361b688ad0916)) (q (w 0x146c0c988bf03fd 0x246c08682c502be 0x171400680bb02d2 0x88c34f854b03b6) (w 0x119c04582210e26 0xd9c1ad84ad08de 0xe444fb8335073a 0x3e607c81250022))))) (q (q (q (q (w 0x26a42a5851b0c35 0x27941108713063a 0x12b407c80cd054e 0x22c1c88125066a) (w 0x1ee207cc01108aa 0x9fc24b410d8a36 0x3dc48d810d0a4e 0x11544f2831d12ca)) (q (w 0x12b419a846f08d6 0x334008808b0a96 0x4363588335054e 0x97c135879714f9) (w 0x4941c8810c824b 0x1ac406682a7066a 0x436008846b08de 0x496070892311c9))) (q (q (w 0x185403d875d1579 0x3e409281330032 0x15ac1c8849908de 0x1154086863908d6) (w 0xd450640198022 0x434237800d0032 0x66235899708aa 0x9ac09789550269)) (q (w 0x27dc4cb80190a96 0x44237846b0116 0x49614481aa8033 0x247c0c984c508fd) (w 0xaa407c8189024a 0x49600883910032 0x57e0c589c31579 0x88622a8639129e)))) (q (q (q (w 0x884040815f03f9 0x4620afc4550c72 0x4940af861500f6 0x22c38b84990722) (w 0x43407c801108d6 0x17a208cc0190512 0x185c27e8abd147e 0x7f2092c4550c72)) (q (w 0x49430a821d0196 0x12642af85c90916 0x229c144837d08aa 0x18e44e1861e8197) (w 0x1254092c18b08aa 0x57e22a8307063a 0x57c18681250e51 0x7f45458614824b))) (q (q (w 0x57e24a830f0042 0x64c30a807b0241 0x32c092815f0316 0xdf408c8189114e) (w 0xa2408680f90022 0x22b2065c0190552 0xf3400281ad1236 0x25cc03d861506d2)) (q (w 0x6aa08cc45508f6 0x6241c88119010e 0x228a043c28906fa 0x32c04383330722) (w 0x3e408680190552 0x46235808b0022 0x1854476829707d9 0xc0c17f80d3059a))))))) (q (q (q (q (q (q (w 0x6623784670116 0x25ca043c1810339 0x11540fe80cb80da 0xdf422a80ca81f3) (w 0x78c4c083f28197 0x1dfc00d89990a5e 0x11bc233808b0312 0x1852086c397071a)) (q (w 0x25cc03d823f01f2 0xdf41448087021a 0xf440d7847d08de 0x11ac1c988a30e36) (w 0x11540458011072e 0xe5c235892d054e 0xb8a043c0110726 0x1154048802d0fa2))) (q (q (w 0xb2c1f940f98726 0x534455808d02ca 0x6c4491856f0fa2 0x3844698615042a) (w 0x11fc0c480f9025a 0x11bc233855f0f66 0xa2423580870022 0x3e622a82a70552)) (q (w 0x4b405080910031 0xf4c1db80c50312 0xe5c237846701f2 0xaa4144846b0022) (w 0x247c004401988aa 0x51c11f81430c2a 0xc3400c80d508fe 0xe4c1c68397010e)))) (q (q (q (w 0x77c2b740a18022 0x6c3bf8961119a 0x6241c6839308aa 0x122c2278852818b) (w 0x15940508189018a 0xc3400c80d907a2 0x22c14482a70552 0xe5c1c6839308aa)) (q (w 0x6623580870022 0x3840c487d111c9 0xf4409a8091025e 0x11ac4fb808b0a96) (w 0x21e23780110032 0x30447b81650e79 0x51c45581890012 0x3840168097010e))) (q (q (w 0x152c1e8812f026a 0x4423784670116 0x21e235801913ee 0x27dc04385431241) (w 0x53a00cc0110032 0xebc173836d022a 0x3641e9816502da 0x18c02489210a6a)) (q (w 0x7b40c4800d00a2 0x11bc23380110032 0x66155801188d6 0x1854028c81d0c8d) (w 0x76c38a86b7010f 0x11ac2b2849906fa 0x18cc17086928123 0x80430a84fd0cba))))) (q (q (q (q (w 0x53c53b805d10e6 0x24405d816906da 0x44237846706fa 0x12641cb83930e36) (w 0x34031846b0aca 0x27641e3816c8123 0x34031809105ce 0x119c29a81890032)) (q (w 0xcda00cc92108de 0x15c29a871b0572 0x22dc025830d0006 0xe3400c804912c2) (w 0x11bc04583970726 0x53a00cc01108d6 0x2ec0f38169036e 0x75c02f86548093))) (q (q (w 0x2cc006882d0092 0x251c28184dd0556 0x64008846f08ce 0x12623581890aca) (w 0x1242e483910575 0x11ac22a8565066a 0x258402a81688093 0x11bc23385c503ba)) (q (w 0x15402f81688123 0x794261405592c2 0x3402a87cd03ae 0xdda02ac46f08ce) (w 0x2584352861500f6 0x76c37281e3067e 0x3202ac37d00aa 0x6d40a2805f85ce)))) (q (q (q (w 0x14d400880548143 0x1f32024c0490312 0x52c23d8a01128e 0x115400682ab0396) (w 0x64008846f08ce 0x1560c4805f0092 0x19c09b82cd0365 0x89412083c705b6)) (q (w 0x108423d879f0a42 0x11bc23389470a6a 0x15404580490032 0x44155800d08aa) (w 0x178c55d86468093 0x1241c8805f8c9a 0x6602a808b0032 0x1261c8808b00bd))) (q (q (w 0x251c235877704f9 0x1acc52e40558092 0x11541be80cb12e6 0x141c04883f280bf) (w 0x1ecc147847f09ba 0x22c02a855f00be 0x251c22a80190512 0x11fa024c1890092)) (q (w 0x1c742d387b301ea 0x16c418e88f71036 0xccc22a8005047a 0x11fa02ac38b0116) (w 0x11743e3893309ba 0x214c17387cc80bf 0x119c4a3839d06ce 0x22c199801108de)))))) (q (q (q (q (q (w 0x13c1e888dc8167 0x140c16482c50aca 0xe4434f81dd03b6 0x1854059805500be) (w 0x11bc233837d08aa 0x13e045833308d6 0x221c0fc85d10101 0x1560d681eb042e)) (q (w 0x290c0c88a310da5 0x251c1ce88a306b6 0x11ac22a81ad00aa 0x624027808b0666) (w 0xa2400880490556 0x22dc02e40498032 0x1264028404f92c2 0x1adc3d980518c2a))) (q (q (w 0xaac1be84550196 0x1560ea81db072e 0x5c40082e710a5 0x28c38480050d3a) (w 0x7840ed8055066e 0xaac144846f0116 0x21ca02ac39708fe 0xb1440f405d93de)) (q (w 0x9ec051883903ae 0x11bc02e86150d3a 0xa1c1618a7680bf 0x5a40f38337002e) (w 0x11bc23380631072 0x11bc02e805f10a6 0xe3404584ed0512 0x22c429405d872e)))) (q (q (q (w 0x17c0d6810280bf 0x19a438d405f88aa 0xdb416183d10012 0x1f3405d816902da) (w 0x23446381e700be 0x11ac237846700ba 0x13b423f82ab0512 0x12402a8397071a)) (q (w 0x4400c808b0666 0x13f40df863c80bb 0x4dc1e885650932 0x11543e6816902da) (w 0x11bc235846706fa 0x26c10a88530022 0xa2402a805d0402 0xe5c04580190666))) (q (q (w 0x214a02ac0110092 0x22c10a81db0122 0xa24429405d872e 0x79c26485bc80bf) (w 0x53c2b281b50932 0x5a40b6848107a2 0x22c02f80630176 0x1b941cb846706fa)) (q (w 0xa2402e804f1242 0x11ac02a846f0022 0x6c435b405f8092 0x13c00d847d00be) (w 0x11bc155805500ba 0x12400c82890022 0x9dc30f40198312 0x80448f88fb0316))))) (q (q (q (q (w 0x11fc043864709fa 0x22024c4550bea 0x23404b80c90052 0x59c245848900b6) (w 0x34291852502da 0x1cf2014c46f08ce 0xedc0648167058e 0x1c6c014892107a6)) (q (w 0x9642378467072e 0x17d4042826104c6 0xcd40088455054a 0x11ac00c82650aca) (w 0x18542458a448053 0x34024860f0dce 0xe7438d836702da 0x119c1be808b0e26))) (q (q (w 0x98c0c3828908de 0x115415285f504c2 0x159419a84990022 0xa4235801904ca) (w 0x141b486148093 0xf4c00683b70276 0x1ddc1c885031376 0x159401480490716)) (q (w 0x9941318261054a 0x119c22a8019030e 0x9f200cc46f08d6 0x642358359072e) (w 0x1ec06981f08053 0x12b4024c1910c2a 0x15ac4cb80890316 0x13e014846b0032)))) (q (q (q (w 0x11542fa811f02e9 0x4dc09540558402 0x6245398269058e 0x1540d684550c72) (w 0xdf427e82090c2a 0x15ac24c85690022 0x191c027846b0032 0x8e4318404f8052)) (q (w 0x134c0fe848b0efe 0x1934256806d00f2 0x265c074872102ea 0x132410084550c72) (w 0x13f410784f7039e 0x642b584990052 0x17dc045837d08d6 0x11ac00c856b00a2))) (q (q (w 0xa4027864706fa 0x2b1414140118022 0x3c44f880ae8033 0xb5439d864b1586) (w 0x4432685e30c72 0xa6315808b08aa 0x162a027c75d0c3d 0x1cec1bb8185008a)) (q (w 0x83407680f1106e 0x1c400081750416 0x22c325864d0bc6 0x4401482b106fa) (w 0x17da000c4550c72 0x18e4014c5e30f56 0xe4c00884b080a3 0x1dfa02ac001072e))))))))) (q (q (q (q (q (q (q (q (w 0x126c26986450f7a 0x191c02a87b30c86 0x22c22a864b0c9a 0x41cb801106fa) (w 0x16e08e863880ab 0x16743f583530ae5 0x10403c858d0b7e 0x15d2020c37506f2)) (q (w 0x9341fe84fb05f6 0xe9c02083d70e4e 0x14ac28885130fae 0x191c02d84790c92) (w 0x11cc31c864b0c9a 0xe5c02a89210772 0x11541be80110002 0x1e8a020c4b30116))) (q (q (w 0xd040d385b9023e 0x12d425b82010686 0x134c26585db093e 0xee4239864b0c8a) (w 0x4400080551242 0x191c082804106fa 0x22c3268001072e 0x1f8429e872a8003)) (q (w 0x8ac14580c28023 0x1b3c32440418346 0x16e23c805880ab 0x192202ec50f0491) (w 0x8ec324405f846e 0x21e2908648810b 0x11fa046c4790c91 0x146c32440918a1e)))) (q (q (q (w 0x28e28783b48137 0x1922059c3ad0c91 0xec432440bb875e 0x30e29a86488183) (w 0x11f2062c2410c91 0x143c38340c98a1e 0x35637686488197 0x192207ac7810c91)) (q (w 0x108432440f98fc2 0x41633a86488207 0x1922086c4530c91 0x1f8c32441158f3e) (w 0x4762e486488233 0x1922090c8210c91 0x143c400412590c6 0x4d63cc86488257))) (q (q (w 0x42a09dc7c10c91 0x143c2a3410b8a1e 0x51628783ca8287 0x19220a3c8f30c91) (w 0x1d0c324414b8ede 0x53e3448648829b 0x19220afc5310c91 0x27fc3244165915a)) (q (w 0x5b6437864882cf 0x192203bc0770c91 0x1cbc324418192ce 0x6be22886488347) (w 0x113a0d9ca530c91 0xf8c32441b58a1e 0x6fe1cd8648836f 0x1fd20e7c50f0789))))) (q (q (q (q (w 0x231432441d58a1e 0x77e426864883bb 0x1922030c0610c91 0x16432441e787ca) (w 0x7ae117864880b3 0x7220bfc17f0c91 0x143c10241c98a1e 0x826287885c840b)) (q (w 0x19220e5c1cb0c91 0x94432441018202 0x7b60f686488417 0x1922106c5d50c91) (w 0x36c324420f85c2 0x87616f864881b7 0x1922101c2030c91 0x284324400d801a))) (q (q (w 0x4600886488143 0x12da02dc05b0c91 0x26dc25b422188ea 0x8be00085968447) (w 0x36606c81611421 0x21e403280970b1d 0x36409640338066 0x7b2032c0650846)) (q (w 0xe8c04340978852 0x4b633387fe81b3 0x58610d80630155 0x24205fc0bf056d) (w 0x7b600488fb037a 0x27b2016c02d0265 0x7e40fe81bb0122 0x1f1c4058154846f)))) (q (q (q (w 0x8ee1f6830082ab 0x13a436e84db09e5 0x2644044423d8dba 0x1d8211fc187054a) (w 0xa4c4e387210566 0xc0c4a481748483 0x29cc05082448493 0x80c421424584be)) (q (w 0xc2418581250692 0xb5c0b38245023a 0xa7c0c98195011a 0x59a092c003000a) (w 0x49409a8455048a 0xa7c0ca8005011a 0x59c0d980da824b 0x87206dc08d02ca))) (q (q (w 0x21402d811513f2 0x79c447818903ea 0x22c0db80db000e 0x23445c82d70002) (w 0x16e092829f020a 0x3140c080bf02d5 0x12f40048159062a 0x210c447834906ba)) (q (w 0xa42042c2d70396 0x25ba05fc91b120a 0x36e0b4816b02f2 0x43443c84a70a99) (w 0x84405f808701b6 0x624025805711be 0x1c37e81eb0036 0xb5c045800d010a)))))) (q (q (q (q (q (w 0x6440928105011a 0x3e2025c29f00b6 0x9ec539803709c2 0xd7c18685c700aa) (w 0x82c096405b811a 0x16c0b2808b01f2 0x47400381670766 0xcac19783170692)) (q (w 0xd7c0bf816d061a 0x3202dc04b011a 0x5344e4809302d6 0x84405d81b3078e) (w 0x40c0ef80c30202 0x4541af817f00aa 0x156046805b021a 0x1db2042c4b10295))) (q (q (w 0x12c1af816d0166 0x21e046805b0612 0x4404688df0311 0x212008c055010e) (w 0x16c184801105ae 0x24fa008c08b00aa 0x1401380250abe 0xc740a580a1056e)) (q (w 0x11540c4811d127a 0x96025808d00b2 0x24f418d80c10011 0x1e34183802501f2) (w 0x15c045804b011a 0x1e3202ac0110232 0x15604680550616 0x140410181fd1085)))) (q (q (q (w 0x52c00188bf004e 0xc2402582d7063a 0x12f4045830b0276 0x9e046801100aa) (w 0x9407c82d71279 0x96013808b0096 0x59c0e580070381 0x4740fa8a730ffe)) (q (w 0xcbc18b813b1222 0x12c04683070b8e 0x1540ec84bd0116 0x1e01280270022) (w 0x278a008c0e3130d 0x6ba012c11f10fe 0x87c39f4027856a 0x3740ab81328097))) (q (q (w 0xb5c22b405581be 0x16626c814e80af 0x80402dc8050509 0x1ec30a818f03ee) (w 0x622042c17300da 0x21e0dd890f10fe 0x622046c3bd07b5 0xb344764093847e)) (q (w 0x1ab417f82010c56 0x13640d140a18606 0x247437e810a8167 0x2fe4d889e68177) (w 0x1d240368137010d 0x1a4c32e40878eba 0xcc03240c18c2a 0x1960a8898e8067))))) (q (q (q (q (w 0x4aa03bc2d700ed 0x1d9c44440c3832a 0x36e09080f5054a 0x59a06ec1a714cd) (w 0x37e0c5827f05ee 0x18d2060c0c10c65 0x193417e82d509f2 0x1ed403f82010182)) (q (w 0x17aa03fc06d0512 0x234432685df08da 0xc84217807f0c8e 0x22c43084b108e2) (w 0x8424a84990002 0xa1c12c82af02f2 0x7c095800d132a 0x2afa03fc005003a))) (q (q (w 0x1fc0b08083042e 0x5400082af02f2 0x344ca828704b2 0x1400e801f0256) (w 0x11c40bd802880ff 0x158c15384a710f2 0x423d849500fe 0x265401084550c72)) (q (w 0x7400f812b001a 0x19fc4254029800a 0x14403fc06302f6 0x177a028c4550002) (w 0x193432382d50ce6 0x1a6c0df40c185fe 0x19fc0b18169079e 0x229406040e380c6)))) (q (q (q (w 0xa9c0718083125e 0xa424b805102f2 0x8453b808b0002 0xa1c12c8289002a) (w 0x7c095800d132a 0x1712014c005003a 0x1ed433f816906ba 0x5e4000800300c6)) (q (w 0x20c32f80c080a3 0x22c15780510107 0x964144801514ee 0xa40068995050e) (w 0x1400e801f0256 0xa9c03f808280a3 0x4045802900a2 0x964144801514ee))) (q (q (w 0x4ac0068995050e 0x624002801d003e 0x744ca828704b2 0x8044f74015803e) (w 0x191c34583030c2a 0xa600a8289003b 0x8042e9817d0151 0x62c2d9807b03e2)) (q (w 0x1a1c07d8615050a 0xa8432540518002 0x54028801d0bee 0xb54224401d8052) (w 0x22c326862b0c8e 0x2884322401d803a 0xa1c00382250053 0x29a42fb80fb0186))))))) (q (q (q (q (q (q (w 0x65422a8639000a 0x18ac045864d05aa 0x1c442380c280a3 0x2b642c385e3000e) (w 0xc0ca80510c2a 0x20e00e8015000a 0x2a60c789f303f9 0x2a0411282f10051)) (q (w 0x1212014c285050e 0xa40c581f1084e 0x29a419f85f701f6 0x2a430a89c100f6) (w 0x193432182d50626 0x18e400a801d0053 0x22c041800108aa 0x5e4099401d8c56))) (q (q (w 0x1a1c10485b3001a 0x3ec2148797050a 0x141538109019a 0x81c2f14083803a) (w 0x286401486468153 0x17ca014c0010c9a 0x5401440c194d2 0x18e4041808b0182)) (q (w 0x622014c61508aa 0x241c0e4828700be 0xa2041c003031e 0x54041861500a2) (w 0x14602886148107 0x119412e80670e79 0x1c6422687970792 0x241c0c489ab146a)))) (q (q (q (w 0x54002800300a2 0x20c01180e1003a 0x974033823a80a3 0x11341e4879708ca) (w 0x1451a8719054a 0x8040c4801d0116 0x5400189071246 0x20c02880290046)) (q (w 0xbc025884a802b 0x140bd807f00c6 0x1264249401d830e 0x894289855708e6) (w 0x192c14382890a56 0x17dc08480fb13ca 0x22c326863914d2 0x125a011c19508aa))) (q (q (w 0x22d411482530122 0x8dc1008805032a 0x5422a80230c2a 0x1ec44914023832a) (w 0x6540af828901aa 0x6aa014c023002a 0x288c0c189db0e62 0x3ec14480290386)) (q (w 0x340038059002e 0x8c06a815f03ba 0x540008003032a 0x1640c580dc802f) (w 0x239c00a80d5001a 0x239c0d480148047 0xc44781a70fde 0xa600b80230192))))) (q (q (q (q (w 0xc01481c300e5 0xa647381e9002a 0x2402017c8e700b5 0x524197833b0fe2) (w 0x8f452484af0846 0x1400185090a16 0xba025c0010116 0x7a400a804b01a6)) (q (w 0x239c014828513b6 0xa1414487b1002e 0x784346402f91ce 0x1400180a51186) (w 0x4c2025c0150002 0xce447c806f00aa 0xb1409b89590612 0x78c5248499095e))) (q (q (w 0x12c30b85090a16 0x273c03d81f3034e 0x62c2d9801f0b36 0x40028643005e) (w 0x115447381e9002a 0xa40c380170046 0x5400180291326 0xa600b80230192)) (q (w 0xc2d9801f0305 0xb0c00e8852805f 0xa141438289054e 0x76428481d1005e) (w 0x404581a71446 0x24c4c988e703d2 0x5c01180c90052 0x52200ec003002a)))) (q (q (q (w 0x29240f2889302f6 0xc10d85090a16 0x212001c001000a 0x7a44298989026e) (w 0x175c07485e0800b 0x234c00280030dd2 0x22c1428289054e 0xa4049845511ce)) (q (w 0x20fa001c01d002a 0x126409b84850626 0x185c284850b1492 0x7c2cd89cf0096) (w 0x74001818b0b66 0x7a401480930c86 0x5c00a84550002 0x265410088048007))) (q (q (w 0x63c0d681ff03f2 0x1600a80030c2a 0x28d41438a57058d 0x140c7818912fe) (w 0xe0018615002a 0x1632686ad0c55 0x19e41ec852901b1 0x216c22582be802b)) (q (w 0x122c364401785da 0x76c164401d8176 0x272c377401f83a6 0xa613388b48047) (w 0x6b40dc897f00d5 0x682017c6b70322 0x208c118404b921a 0x43c093861e80a3)))))) (q (q (q (q (q (w 0x18540c5824880ab 0x39c30f88d304ee 0x44a02ac10f00aa 0x8e42c881a5019e) (w 0x19443d813f13e2 0x7340c788670c56 0xbfc1248405059a 0x16609b800b0606)) (q (w 0x27c04a84090861 0x294400b82d10c9a 0x1d42c685850c16 0x6e4012405b80f2) (w 0x8d4004805b00ca 0x162c0c281c70312 0xa243a385e3026e 0xa84325829d0532))) (q (q (w 0x5d403a807900b2 0x234c30a818f02e2 0x144315405b80aa 0x4e409f80090c16) (w 0x4dc0c7805b015a 0x154469861502e2 0x279c1f3844c80a3 0x144044828500b7)) (q (w 0x16414482a10c96 0x5c430a807500f2 0x15c02a88d302ea 0xdfc21e405188aa) (w 0x118c3a580598a5a 0x18ac03282d50e9a 0x1bac17f864b0e22 0x4dc0878289054a)))) (q (q (q (w 0x1d2c393805880d7 0x1c44150874d08c6 0x193202cc10f0c96 0x15a400b83f1012a) (w 0x263c032887500b2 0xa0c1198a730c56 0x15c02a818700d6 0x14407280e108aa)) (q (w 0xddc1a88460802f 0x2924049405986fe 0x2a9c1be8ae30a12 0x18ac1bb8201059a) (w 0x504022830305fe 0x1c4413681110072 0x5bc09b80e5021e 0x18ac43a809480cb))) (q (q (w 0x6242738a490c9a 0xdf42f18a2b0a12 0x1f942318a390c8e 0x5bc00b805900ca) (w 0x1440728055026e 0x1961118644802f 0x28940c881a70992 0x2b6410c898b0a12)) (q (w 0x254323837d0c9a 0x2492035c7e508c6 0x10cc08f864d0fa6 0x118410082cd085e) (w 0x4441bf830305fe 0x1ac1f8871104da 0x1b403a86150022 0x1cec0b987410bc6))))) (q (q (q (q (w 0x43c02880e5002e 0x4622a805700aa 0x64445a808900b5 0x4c153845500ae) (w 0x5e00885f708aa 0x2ae41f78767039d 0xa9c34386af083e 0x5c2fb801301fe)) (q (w 0x5e008845500ae 0x15bc4c7868502b9 0x2740bb82d903f6 0x4bc0988035011e) (w 0x28c0048309078e 0x1a1c1d187670a2e 0x24118805c806b 0xcb405e86d904ba))) (q (q (w 0xd41f7831f0612 0x15c4bb8687044a 0xd607f84550026 0x47c028cae306f1) (w 0x63202ac7b10a16 0x15202dc6f9035a 0x2942f14055861e 0x142c028806d00e2)) (q (w 0x62402a81d303ae 0x2ae418f832b0662 0x14618782a30512 0x7240c780211561) (w 0x86151801300a2 0x28b2028c28900b5 0x190c31586450566 0x193202ac17305fe)))) (q (q (q (w 0x26640a1857f0142 0x154036811f02a6 0x15c0c487b10746 0x27ac44640558026) (w 0x1ec402a801b0362 0x841f780510312 0x32401a82890546 0x1154009801700ae)) (q (w 0x31c0b1401b81fe 0x4ac04083ed01a2 0x50c2bf81d7040a 0x1adc01781fd129e) (w 0xc0c17f8201059a 0x22d4144819100ae 0xa435d818913ba 0x6c22a801301fe))) (q (q (w 0x1a3c004401b802e 0x48c424807d0252 0x18c10a80a70156 0x20c448a85e302ee) (w 0x32c0c4842f0026 0x178c0bb80668043 0x96c12e888b122a 0x84392879d0466)) (q (w 0x117c1be8387085e 0x3fc00d83f108c6 0x17dc00b845500ae 0x67c12b40178022) (w 0x142c112849904e6 0x1c041668201058e 0x6e1be8295146e 0x7f40c5829504ed)))))))) (q (q (q (q (q (w 0x182c0bb8a8f13c6 0x103421984350c9a 0xefc21785c30d86 0x5dc4e5802c8043) (w 0x182c08582470512 0x4e431581d504ea 0x16144f880ad045a 0x1e40b785e30042)) (q (w 0x4c036807100ea 0x15c00880170bee 0x4dc1f8845507aa 0x16e4022858c8043) (w 0x1641bb80ef01d6 0x118c1df802102ea 0x9e4113402188c2 0x274435e402d8456))) (q (q (w 0xb4315890f0f2a 0x192c1bc806d02de 0x4dc010874b064a 0x15c00885f70026) (w 0x2452010c46308aa 0x9ac536812f02ee 0x1e5422a86bd0312 0xbe22a801314ca)) (q (w 0x69c32282210f9d 0x63444d835106ae 0x192c3a582950b72 0x442fb8013005e) (w 0xefc22a83d500ae 0x16ec23183f108c2 0x14a42c0864c805f 0x1c2c28a82cd0ae2)))) (q (q (q (w 0xea4017862b0456 0x115402b83d50bc6 0x118c23083bf085e 0x5c407580e10e76) (w 0x16342e0817300da 0x5cc07780eb00ea 0x5c30f802102e2 0xbe00b861e8043)) (q (w 0x9c405d81a700c9 0x192a01ac4c90192 0x178c10c87310036 0x278408f401b86fa) (w 0x6c09b817306e2 0xdfc01a801d0c8a 0x86428484c90a16 0x2b8c1be83870bc6))) (q (q (w 0xaf40d3811e8037 0x67c109401d82e6 0x1c0434c82cf05a2 0x35c0114035946e) (w 0x7643ca81fd129e 0x1cc4138819d1332 0xd4424864b083e 0x8ac00e813d02ee)) (q (w 0x1424285801b0c56 0xbc57185e30432 0x841be8385070e 0x5c2fb801303d2) (w 0x190422a80570022 0xc8c231401188aa 0x10cc218803b07ba 0xa944e685688027))))) (q (q (q (w 0x6e0088638802f 0x293a00ec01108ad 0x5d4469813700da 0xab431c402182e2) (w 0x15d2011c5f70022 0x1b0c2c484d505ba 0x1e4002829d0b0a 0x19343908175007a)) (q (w 0x3840838017015a 0x15a42948a730506 0x440c3824b054a 0xc011808b07e2) (w 0x6c1fb83ff003a 0x56c0bd85a2800b 0x1cf4038862b0bc6 0x193400080e902ea))) (w 0x74011808b07e2 0x178036 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1843409),(1,15100993671),(2,824258247812390937),(3,129208120254578),(5,396347555212083210),(6,15100772466),(8,215),(9,15053106167432971214870),(10,68308773433764872922529879),(11,102264782659609),(12,101167352135824),(13,86),(14,224),(15,102816216883354),(16,12550774806),(17,16644243545),(18,6899870506970986455055),(19,6899870508070699483250),(20,1040432131384664214),(21,534852968530333105807858024462),(22,517946396431794191),(24,824258249356419210),(25,68007981018575742337949837),(27,1121523865665241272),(31,100609340956698),(32,284758247783732283462862118958),(36,1080990916444217382),(37,1080993118353219757),(39,12214525966),(41,8633913992245639692430),(47,100617462112370),(48,1139547609687761010),(52,128104312660038),(59,8338757084265414074482),(67,1058448728514027575),(68,102816686727334),(69,2072801),(70,1886481996883460382346883071295494),(72,15705333875),(75,1121520014421336178),(76,9150639029330941730929),(77,134705409581170),(84,9664077871),(87,213313376452625),(89,842273746169413746),(90,34456525915544701768908806),(92,14361509913),(95,6863017558367844589683),(98,100617327632498),(100,15436898419),(102,1121530462734835865),(109,1121513967241830514),(111,4584354464076609798583454612119622),(122,1121511768218574962),(126,1058442131310518411),(139,3246879173397098709007),(141,14362787887),(144,1121515066753458290),(147,10201014327),(162,76171514195260712118812787),(163,9298276030114432434290),(170,76171514199764864320847987),(173,1121515062860415035),(177,56825306493165181198278796),(203,9298240006267967234218),(204,15033106512),(212,842273747176308886),(215,846779546028163186),(218,69823362077433436214272115),(226,5030616993865876554747850454548614),(246,571992982138325702268129689715),(247,508954592017858577),(262,824258247879999602),(263,1121523313090117647),(279,1013430876128878737),(288,47832715681817),(289,925743),(292,96218407960598),(298,100061464420422),(311,66524144648207),(352,824241202764570638),(361,62129319895057),(379,517972787932479526),(448,68727060889677),(455,101167352037423),(458,1085494517279621265),(466,34759827421229969580310534),(506,1824024375511933004),(533,1121523314298642585),(548,127005874855996),(550,1121515066753458342),(556,1040428282691068039),(592,517946396499173398),(617,563012083009781840),(642,9298244509318174744777),(695,1058442681200550027),(706,213856219643910),(709,222652312666118),(710,224851335921670),(716,4612203990662611656750),(762,117659959230487),(780,9150639005139001606187),(815,132506923163821),(835,828762948495417479),(854,8389091384),(857,1085495065290580110),(859,1040432131049119914),(860,792729753295634571),(861,1040432131183337622),(873,1040432130981970062),(875,842269348726947979),(879,842274297670213779),(885,102816753819802),(892,842273747176202390),(894,129207784136843),(902,828762948696744074),(910,8486326530506415587462),(914,100617461899411),(926,12483526678),(928,385050),(931,180241),(932,5838921754),(936,56630755123222),(940,544997684231815238),(942,5838921742),(944,47832514355250),(947,116010826260627),(952,1044962122311319752),(954,134702725243034),(997,8389091376),(1034,824241198402494478),(1044,132502963167313),(1045,100615380738087),(1051,8389599285),(1058,1085496716772614289),(1067,586851588373261827712784408718),(1078,1058448728716075162),(1081,52896887902249042893193350),(1083,213308745850927),(1084,123709890822301),(1086,222104838873135),(1114,1040432681274695830),(1124,8486466123397393989648),(1127,56630687957006),(1129,385046),(1138,1425430),(1146,12214525975),(1149,1040455773099180166),(1166,1058470169796796554),(1171,828762948562706598),(1172,1085496717980590253),(1180,1121515618388508818),(1191,96768768655499),(1195,1008925627905581208),(1201,103916131229846),(1215,102816619585708),(1222,1080990368768589838),(1223,12483526683),(1248,56630687907887),(1265,98967926202513),(1266,1040432681274515591),(1269,1058470169058599051),(1277,1085497267669303441),(1282,96768768688167),(1315,126449743486998),(1316,130304678666394),(1317,62871559003796005113151628),(1332,5838856217),(1344,101717107900569),(1366,9150670557278186627245),(1377,1179670),(1388,1085463728604979342),(1389,15033139288),(1390,15034196056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084043 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3a4017c0210311 0x17dc00d8005002e 0x1bac3ba8568800b 0xee00880b8806b) (w 0xec09b8035005d 0x17d401183f1002e 0x162fb8011000a 0x2a00bc01f0a11)) (q (w 0x5c401e864b0542 0x6c00280e902ea 0x9c17381ae803f 0x7e00f85f68047) (w 0x3c01e83550119 0x5c40ba845f0646 0x9e0cc864107ba 0x6440f68089017d))) (q (q (w 0x291c14486150da6 0xf4036800b14d2 0x9c0b881750006 0x1400d80e90022) (w 0x5d409381168017 0x3a4005861f02e2 0x24e2005c0050036 0x3d415289570ece)) (q (w 0x9e00f80110242 0x4a017cadd00c1 0x2b6c32686410b1a 0x5c41ed80b7007a) (w 0xbc0ba83dd001e 0x7c00280270312 0x4e00880da801f 0x1854464817b10e5)))) (q (q (q (w 0x1b403d8071041e 0x624001800502ea 0x3400f80110026 0x2c00d80e9001e) (w 0xa4c05a8274801f 0x5d401e80790482 0x4e30f80e902e2 0x5c40ba828d022d)) (q (w 0x6c07480050026 0x16005800f0c3e 0x2e124818b04ed 0x22002c0050bed) (w 0x1b414486d70dbe 0x3e00281750492 0x279445a80f703d9 0x92403682890da6))) (q (q (w 0x644002801102ea 0x128417d80408027 0xc40c4401f8f96 0x1132017c005004f) (w 0x14153856b00d2 0x233c41484848063 0x126435940358626 0xc4c01a848500da)) (q (w 0xb40ba403b842e 0xbdc0c58ad8805b 0xa40708012807b 0x7ba014c65f0312) (w 0x11242f182d50712 0x2a0445a40418c8e 0x10400981b501c2 0x644014801b0c9a))))) (q (q (q (q (w 0x7404580050022 0x38405488148027 0x5a014c07b11a6 0x4dc07086f909ba) (w 0x5e002874111a6 0x10600980290c29 0x35c019896302c5 0x5c09b898f01c2)) (q (w 0x5f430a874111a6 0x1400088450312 0x5e00e80130082 0x384019c2c10c8d) (w 0x10630a88d300f6 0x27aa009c0170026 0x18ac00487cb0402 0x140c487250c9a))) (q (q (w 0x5e49480030116 0x24744bf86fd10d9 0x4c0648929002e 0x16fc1a24017803a) (w 0x233c022858d069e 0x2c400d89c101e2 0x190c3a088d300f6 0x5c30a80130966)) (q (w 0x12c0de8026802f 0x1040458005032e 0x7400980c9002e 0x1452486f88027) (w 0x1062c5887c802f 0x186432680f1106e 0x10c28480170c72 0x7c40f980e10402)))) (q (q (q (w 0x1ec46981370162 0x64430a80110e82 0x4447d81550316 0x74001808b0002) (w 0x178a00bc0130122 0x1d1c322806d007a 0x1ab201ec31302ea 0x191431582f71056)) (q (w 0x4c321864d0626 0xea021c01d0116 0x1be40d68217140a 0x6c01e80e10086) (w 0x5c0098643000a 0x29240c581a88077 0x142400d8043006a 0x4dc07088150402))) (q (q (w 0x18543a0807b11a6 0x400b86430076 0x62c0244017803a 0x244001801111f6) (w 0x6e00e80170026 0xfc415380310289 0x10c07087510132 0x18e43238313000a)) (q (w 0x22c008801b0c86 0xc600b8013003a 0x191407b80df001d 0x1400880210df2) (w 0x512007c3130122 0x140c38099054e 0x8604580110c8e 0x8437c80e1001d)))))) (q (q (q (q (q (w 0x190c31c8003000a 0x4c008801b002e 0x1852007c031003a 0x5c323800f0486) (w 0x86442b89fa801f 0x1934036801f0bbe 0x5d439e87470c3e 0x740458001000a)) (q (w 0x18e447a81e9001e 0x187a009c011001e 0x3c31c8013010e 0x13a009c4b30022) (w 0x46c30a401780f6 0x6e008800f0026 0x189c079826f0eb9 0x187a00fc0110c72))) (q (q (w 0x7c2958557052a 0x74045800f0c96 0x14140aa87710932 0x44045801b0122) (w 0x4408d401b803a 0x190c47a803c803f 0x18e400f86150026 0x4e00d8011001e)) (q (w 0x187c04385990c55 0x185404584b30c9a 0x3c0088639003e 0x22c326401b803a) (w 0xb43154021803a 0x3c31c861f01e6 0xca41d2402d8022 0xd0412a83df09a6)))) (q (q (q (w 0x69c25c837306e2 0x19142f184cb004a 0x1d403c8137005a 0x3cc3ae87490e8e) (w 0x191c00f86150c3e 0x3c31c80130036 0xa02007c0210022 0x140c882a300be)) (q (w 0x3c0114013801e 0x71406286ba8037 0x249c35b84590012 0x6440c48215129e) (w 0x15bc017401f801e 0x1c32011caad0432 0x3c07e8009018a 0x622012c0050d0e))) (q (q (w 0xb603e89e30d72 0xaa017c0130311 0x119443c86470f96 0x80410b81db02d2) (w 0x204023804d129e 0x1934017805300da 0x1400681790002 0xc007808b000e)) (q (w 0x4c00f8191003a 0x1e007801d000e 0x3cc00582950c95 0x2e30f80110c72) (w 0x13a41174007800e 0x8041ca850910f2 0x1d040b788150066 0x624014800d0002))))) (q (q (q (q (w 0x3c46980e1041a 0x140038615003a 0x18e40038615002e 0xacc05a40078022) (w 0x1d8403a8079049e 0x19342bb875d0e92 0xdc2b282890a52 0xc3421584a70c3e)) (q (w 0x11c42178441088a 0x18e400080070852 0x340bc808b0022 0x1e00e8005001e) (w 0x38432f820d0311 0x177c16987470c66 0x18e400780050c5e 0x161405740138022))) (q (q (w 0x50432585e301e2 0xb5401f8ac3027e 0x1c31c864d0026 0x4e00e808b0022) (w 0x11dc00a83f50b95 0x126c3ac838108e6 0x18bc31b86470626 0x18e4045800f0c6a)) (q (w 0x9a00ac01d0022 0x804144856f004a 0x8400287cb0d5a 0x1c0098023002a) (w 0x20dc43b40138966 0x18d403d8585102a 0x192c14d8040802b 0x5600a86ad0f96)))) (q (q (q (w 0x31400480390042 0x38407680f10e3a 0x18e4009861511a6 0xc0078011000e) (w 0xb40044013803a 0x263200bc05f018a 0x5bc0c58643006a 0xfc1008289050a)) (q (w 0xb543e586ad01c2 0x4400386391586 0xc0078016803f 0x51c03b4017803a) (w 0x74045800f000a 0x18ac00b801e8047 0x3b40788014802f 0x5c30a88d301c2))) (q (q (w 0xe400886390042 0x31400e80030012 0x1c009847b0046 0x2c4724009801e) (w 0x187c008863901e6 0x9400c40098012 0x62432f804b0136 0x74066800f012e)) (q (w 0x2e0048005054e 0x1c30a819b071d 0x14153801d0006 0x5c03b40138012) (w 0x4c005847b0c9a 0xa9c007808b000e 0x1e00e8009000a 0x177c03182151495))))))) (q (q (w 0x1c4326815b0c2a 0x22c0ba806d00f6 0x21e421780970312 0x4004842908e2) (w 0x3cc006800502f2 0x1c30f80110c72 0x2ca000c01d001e 0xe00e800f0006)) (q (w 0x3cc0b881370035 0x4400186390c3e 0x3c00e800d0002 0x1854001811a800b) (w 0x340008011000a 0xf003a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h39 h45 h55 h59 h61 h64 h79 h84 h95 h96 h97 h103 h109 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u32 := (R (R (R Z4069 u45 45) u96 96) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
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
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2084043 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1182,Z2233,Z3938⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1389 u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),(R (R Z348 u79 79) u103 103)⟩,⟨Z554,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2898,Z554⟩,⟨(R (R Z827 u79 79) u96 96),(R u39 Z2014 39),(R (R Z3226 u125 125) u128 128),(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1233 u84 84) u96 96),Z2261,Z4041⟩,⟨Z398,(R u32 Z1413 32),Z2665,Z398⟩,⟨Z605,Z1799,(R (R Z2959 u123 123) u125 125),Z605⟩,⟨(R u18 Z972 18),(R Z2062 u103 103),Z3496,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1277,Z2368,(R (R Z4124 u45 45) u109 109)⟩,⟨(R u65 Z443 65),Z1479,(R (R Z2748 u119 119) u125 125),(R u65 Z443 65)⟩,⟨(R u15 Z632 15),(R u39 Z1855 39),Z3004,(R u15 Z632 15)⟩,⟨(R Z1070 u81 81),(R u98 Z2145 98),Z3706,(R Z1070 u81 81)⟩⟩,⟨⟨Z283,(R u82 Z1325 82),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4163⟩,⟨Z512,Z1525,Z2788,Z512⟩,⟨Z715,(R u98 Z1938 98),Z3113,Z715⟩,⟨(R u82 Z1119 82),(R u111 Z2197 111),Z3907,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1191 32),Z2241,Z3950⟩,⟨(R (R Z377 u16 16) u136 136),Z1394,Z2623,(R (R Z377 u16 16) u136 136)⟩,⟨(R Z561 u79 79),(R u98 Z1736 98),(R (R Z2909 u119 119) u128 128),(R Z561 u79 79)⟩,⟨(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114),(R u39 Z2021 39),Z3321,(R (R (R u82 (R (R Z916 u66 66) u81 81) 82) u84 84) u114 114)⟩⟩,⟨⟨Z139,Z1247,Z2268,Z4054⟩,⟨Z404,Z1436,Z2690,Z404⟩,⟨Z611,(R u34 Z1813 34),Z2965,Z611⟩,⟨Z1038,(R (R Z2086 u33 33) u45 45),Z3553,Z1038⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),Z2374,(R (R Z4130 u45 45) u109 109)⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2753,(R u65 Z450 65)⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z3015 u114 114),(R (R Z666 u79 79) u109 109)⟩,⟨(R u18 Z1077 18),(R u98 Z2154 98),Z3756,(R u18 Z1077 18)⟩⟩,⟨⟨Z293,(R u82 Z1332 82),(R u111 Z2465 111),Z293⟩,⟨(R u15 Z519 15),Z1535,Z2795,(R u15 Z519 15)⟩,⟨Z721,(R u98 Z1948 98),(R (R Z3120 u123 123) u128 128),Z721⟩,⟨Z1129,(R u111 Z2207 111),Z3914,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1202 32),Z2252,Z3959⟩,⟨Z386,(R u32 Z1399 32),(R (R Z2641 u119 119) u123 123),Z386⟩,⟨Z575,(R u39 Z1751 39),(R (R (R Z2933 u59 59) u61 61) u185 185),Z575⟩,⟨Z961,Z2054,Z3412,Z961⟩⟩,⟨⟨Z176,(R Z1260 u17 17),Z2341,Z4060⟩,⟨(R u1 Z417 1),Z1447,(R (R Z2699 u84 84) u114 114),(R u1 Z417 1)⟩,⟨Z615,(R u98 Z1829 98),Z2978,Z615⟩,⟨Z1053,Z2106,Z3632,Z1053⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1299 18),(R Z2378 u109 109),Z4136⟩,⟨Z486,(R u32 Z1502 32),Z2767,Z486⟩,⟨Z671,(R u34 Z1910 34),Z3087,Z671⟩,⟨(R u18 Z1094 18),(R u98 Z2163 98),Z3854,(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1349,(R Z2487 u128 128),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z530 15),(R Z1547 u96 96),(R Z2802 u114 114),(R u15 Z530 15)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1962 39),Z3196,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2223,Z3923,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1218,Z2256,Z4032⟩,⟨Z394,(R u32 Z1406 32),Z2647,Z394⟩,⟨Z594,Z1781,Z2946,Z594⟩,⟨(R (R Z965 u81 81) u84 84),(R Z2058 u103 103),Z3489,(R (R Z965 u81 81) u84 84)⟩⟩,⟨⟨Z194,Z1268,Z2348,(R (R Z4114 u45 45) u109 109)⟩,⟨(R u65 Z434 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2724 u55 55) u61 61) u181 181),(R u65 Z434 65)⟩,⟨(R u15 Z619 15),(R u98 Z1839 98),Z2997,(R u15 Z619 15)⟩,⟨Z1063,Z2117,Z3641,Z1063⟩⟩,⟨⟨Z244,(R u82 Z1316 82),Z2435,Z4140⟩,⟨Z498,(R u32 Z1512 32),Z2781,Z498⟩,⟨Z701,(R u34 Z1923 34),(R (R (R Z3094 u59 59) u64 64) u188 188),Z701⟩,⟨(R u82 Z1109 82),(R (R (R Z2191 u47 47) u59 59) u171 171),Z3896,(R u82 Z1109 82)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2525,(R u39 (R u15 Z318 15) 39)⟩,⟨Z542,(R Z1552 u96 96),(R (R (R Z2881 u55 55) u64 64) u184 184),Z542⟩,⟨Z816,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),(R (R (R Z3201 u61 61) u64 64) u190 190),Z816⟩,⟨(R (R Z1177 u95 95) u119 119),Z2228,Z3931,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1184 32),Z2235,Z3939⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1390 u95 95) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R Z350 u79 79) u103 103)⟩,⟨Z558,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2904,Z558⟩,⟨(R (R Z828 u79 79) u96 96),(R u39 Z2016 39),(R (R Z3227 u125 125) u128 128),(R (R Z828 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1234 u84 84) u96 96),Z2262,Z4046⟩,⟨Z400,Z1423,Z2678,Z400⟩,⟨Z606,(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),Z606⟩,⟨(R u18 Z981 18),Z2064,Z3521,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1280,Z2369,(R (R Z4127 u45 45) u109 109)⟩,⟨(R u65 Z446 65),Z1490,(R (R Z2750 u119 119) u125 125),(R u65 Z446 65)⟩,⟨(R Z643 u45 45),(R u39 Z1868 39),Z3007,(R Z643 u45 45)⟩,⟨(R Z1072 u81 81),(R u98 Z2148 98),Z3725,(R Z1072 u81 81)⟩⟩,⟨⟨Z287,(R u82 Z1328 82),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4164⟩,⟨(R u15 Z513 15),Z1532,Z2789,(R u15 Z513 15)⟩,⟨Z718,(R u98 Z1942 98),Z3117,Z718⟩,⟨(R u82 Z1120 82),Z2200,(R (R Z3908 u45 45) u109 109),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1196 32),Z2242,(R (R Z3951 u45 45) u109 109)⟩,⟨(R (R Z378 u16 16) u136 136),(R u32 Z1395 32),Z2624,(R (R Z378 u16 16) u136 136)⟩,⟨(R Z563 u79 79),(R u98 Z1739 98),(R (R Z2910 u119 119) u128 128),(R Z563 u79 79)⟩,⟨Z917,Z2051,Z3325,Z917⟩⟩,⟨⟨Z141,Z1248,Z2269,(R (R Z4055 u45 45) u109 109)⟩,⟨Z405,(R (R Z1441 u84 84) u96 96),(R (R Z2695 u84 84) u114 114),Z405⟩,⟨Z612,(R u98 Z1826 98),Z2966,Z612⟩,⟨(R Z1046 u17 17),(R (R Z2089 u33 33) u45 45),Z3560,(R Z1046 u17 17)⟩⟩,⟨⟨(R u65 Z227 65),Z1288,Z2375,(R (R Z4131 u45 45) u109 109)⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),Z2755,(R u65 Z452 65)⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1904 u97 97) u103 103) u109 109),(R Z3016 u114 114),(R (R Z667 u79 79) u109 109)⟩,⟨(R u18 Z1081 18),(R u98 Z2157 98),Z3773,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1334 82),(R u111 Z2466 111),(R Z296 u66 66)⟩,⟨(R u15 Z524 15),Z1536,Z2799,(R u15 Z524 15)⟩,⟨Z722,(R u98 Z1949 98),(R (R Z3122 u123 123) u128 128),Z722⟩,⟨Z1135,(R u111 Z2209 111),Z3916,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1205,Z2253,Z3960⟩,⟨Z388,(R u32 Z1400 32),(R (R Z2642 u119 119) u123 123),Z388⟩,⟨(R (R Z586 u16 16) u140 140),(R u39 Z1763 39),(R (R (R Z2934 u59 59) u61 61) u185 185),(R (R Z586 u16 16) u140 140)⟩,⟨Z962,Z2055,Z3427,Z962⟩⟩,⟨⟨Z185,Z1262,Z2343,Z4061⟩,⟨(R u1 Z420 1),Z1453,Z2700,(R u1 Z420 1)⟩,⟨Z616,(R u98 Z1836 98),Z2992,Z616⟩,⟨Z1057,(R (R Z2112 u97 97) u109 109),Z3633,Z1057⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R Z2379 u109 109),Z4137⟩,⟨Z488,(R u32 Z1503 32),Z2768,Z488⟩,⟨Z679,(R u34 Z1911 34),Z3091,Z679⟩,⟨(R u82 Z1103 82),Z2166,Z3866,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2488,(R u15 Z314 15)⟩,⟨(R u15 Z531 15),(R Z1548 u96 96),(R Z2804 u114 114),(R u15 Z531 15)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u39 Z1971 39),(R (R (R Z3198 u61 61) u64 64) u190 190),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2224,Z3924,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1224,Z2257,Z4034⟩,⟨Z395,(R u32 Z1407 32),Z2652,Z395⟩,⟨Z597,Z1792,Z2947,Z597⟩,⟨(R (R Z966 u81 81) u84 84),(R Z2059 u103 103),Z3491,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z199 1),Z1271,Z2349,Z4119⟩,⟨(R u65 Z437 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2733,(R u65 Z437 65)⟩,⟨(R u15 Z620 15),(R u98 Z1841 98),Z2998,(R u15 Z620 15)⟩,⟨Z1064,(R u34 Z2119 34),Z3651,Z1064⟩⟩,⟨⟨Z275,(R u82 Z1319 82),Z2446,Z4156⟩,⟨(R Z506 u66 66),(R u32 Z1513 32),Z2782,(R Z506 u66 66)⟩,⟨Z702,(R u98 Z1932 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z702⟩,⟨(R u82 Z1113 82),(R (R (R Z2193 u47 47) u59 59) u171 171),Z3900,(R u82 Z1113 82)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1369,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u39 (R u15 Z320 15) 39)⟩,⟨Z546,(R u32 Z1617 32),(R (R (R Z2883 u55 55) u64 64) u184 184),Z546⟩,⟨Z818,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3222,Z818⟩,⟨(R (R Z1179 u95 95) u119 119),Z2230,Z3934,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),Z2236,Z3944⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1392 u95 95) u123 123),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z351 u79 79) u103 103)⟩,⟨(R Z559 u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2906 u119 119) u128 128),(R Z559 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z2019 39),Z3317,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2266,Z4048⟩,⟨Z402,Z1424,Z2679,Z402⟩,⟨Z607,(R u34 Z1801 34),(R (R Z2961 u123 123) u125 125),Z607⟩,⟨(R u18 Z982 18),Z2067,Z3524,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1282 u81 81),Z2370,(R (R Z4128 u45 45) u109 109)⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),(R u65 Z447 65)⟩,⟨Z650,(R (R Z1877 u33 33) u45 45),Z3010,Z650⟩,⟨(R Z1074 u81 81),(R u98 Z2151 98),Z3726,(R Z1074 u81 81)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),(R u111 Z2462 111),Z4167⟩,⟨(R u15 Z517 15),Z1533,Z2793,(R u15 Z517 15)⟩,⟨Z719,(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z719⟩,⟨(R u82 Z1121 82),(R u111 Z2201 111),Z3909,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1199 32),Z2247,Z3952⟩,⟨Z383,Z1397,Z2630,Z383⟩,⟨(R Z564 u79 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2911 u128 128),(R Z564 u79 79)⟩,⟨Z935,Z2052,Z3327,Z935⟩⟩,⟨⟨Z172,Z1251,Z2271,Z4056⟩,⟨Z406,(R (R Z1442 u84 84) u96 96),(R (R Z2696 u84 84) u114 114),Z406⟩,⟨Z613,(R u98 Z1827 98),Z2968,Z613⟩,⟨Z1051,Z2093,Z3602,Z1051⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1290 18),(R Z2376 u109 109),(R (R Z4132 u45 45) u109 109)⟩,⟨Z455,Z1500,Z2756,Z455⟩,⟨(R (R Z668 u79 79) u109 109),Z1905,(R Z3017 u114 114),(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z1087 18),(R u98 Z2160 98),Z3813,(R u18 Z1087 18)⟩⟩,⟨⟨Z300,Z1341,(R u111 Z2468 111),Z300⟩,⟨(R u15 Z525 15),Z1545,(R Z2800 u114 114),(R u15 Z525 15)⟩,⟨Z723,(R u98 Z1950 98),Z3177,Z723⟩,⟨(R (R Z1150 u31 31) u151 151),(R u111 Z2214 111),Z3917,(R (R Z1150 u31 31) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1211,Z2254,(R (R Z4024 u45 45) u109 109)⟩,⟨Z391,(R u32 Z1401 32),(R (R Z2645 u119 119) u123 123),Z391⟩,⟨(R (R Z588 u16 16) u140 140),(R Z1770 u33 33),(R (R (R Z2935 u59 59) u61 61) u185 185),(R (R Z588 u16 16) u140 140)⟩,⟨Z963,Z2056,Z3445,Z963⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1264,Z2344,Z4063⟩,⟨(R u1 Z423 1),Z1455,(R (R (R Z2721 u55 55) u61 61) u181 181),(R u1 Z423 1)⟩,⟨Z617,(R u98 Z1837 98),Z2994,Z617⟩,⟨Z1058,(R (R Z2115 u97 97) u109 109),Z3635,Z1058⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1305 18),(R u127 (R u111 Z2414 111) 127),Z4138⟩,⟨Z489,(R u32 Z1504 32),Z2773,Z489⟩,⟨Z681,(R u34 Z1916 34),(R (R (R Z3092 u59 59) u64 64) u188 188),Z681⟩,⟨(R u82 Z1107 82),Z2170,Z3868,(R u82 Z1107 82)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2499,(R u39 (R u15 Z315 15) 39)⟩,⟨Z536,(R Z1549 u96 96),(R Z2805 u114 114),Z536⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),(R (R (R Z3199 u61 61) u64 64) u190 190),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1156,Z2226,Z3929,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1229 u84 84) u96 96),Z2258,Z4039⟩,⟨Z396,(R u32 Z1411 32),Z2656,Z396⟩,⟨Z603,(R (R Z1794 u97 97) u103 103),Z2948,Z603⟩,⟨(R (R Z967 u81 81) u84 84),(R Z2060 u103 103),Z3493,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨(R u1 Z205 1),Z1273,(R Z2354 u45 45),Z4120⟩,⟨(R u65 Z440 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2736,(R u65 Z440 65)⟩,⟨(R u15 Z621 15),Z1850,Z3001,(R u15 Z621 15)⟩,⟨Z1065,(R u34 Z2122 34),Z3661,Z1065⟩⟩,⟨⟨Z276,(R u82 Z1322 82),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4158⟩,⟨(R Z509 u66 66),(R u32 Z1515 32),Z2783,(R Z509 u66 66)⟩,⟨Z711,(R u98 Z1936 98),Z3111,Z711⟩,⟨(R u82 Z1114 82),(R (R (R Z2195 u47 47) u59 59) u171 171),Z3901,(R u82 Z1114 82)⟩⟩,⟨⟨Z329,Z1370,(R (R (R Z2538 u81 81) u97 97) u114 114),Z329⟩,⟨Z547,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R Z2884 u55 55) u64 64) u184 184),Z547⟩,⟨Z821,Z2011,(R (R Z3224 u125 125) u128 128),Z821⟩,⟨(R (R Z1180 u95 95) u119 119),Z2231,Z3935,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1190 32),Z2240,Z3945⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z560 u79 79),(R u98 Z1735 98),(R (R Z2907 u119 119) u128 128),(R Z560 u79 79)⟩,⟨(R u82 Z910 82),(R u39 Z2020 39),Z3318,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1236,Z2267,Z4049⟩,⟨Z403,Z1430,Z2681,Z403⟩,⟨Z608,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z608⟩,⟨Z1023,Z2080,Z3546,Z1023⟩⟩,⟨⟨(R u65 Z221 65),(R Z1285 u81 81),Z2371,(R (R Z4129 u45 45) u109 109)⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R u65 Z449 65)⟩,⟨Z652,Z1888,(R Z3013 u114 114),Z652⟩,⟨Z1076,(R u98 Z2152 98),Z3745,Z1076⟩⟩,⟨⟨Z289,(R u82 Z1331 82),(R u111 Z2463 111),Z289⟩,⟨(R u15 Z518 15),Z1534,Z2794,(R u15 Z518 15)⟩,⟨Z720,(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),Z720⟩,⟨Z1126,(R u111 Z2203 111),Z3912,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u32 Z1200 32),Z2250,Z3957⟩,⟨Z384,Z1398,Z2636,Z384⟩,⟨Z565,Z1746,Z2912,Z565⟩,⟨Z960,Z2053,Z3328,Z960⟩⟩,⟨⟨Z174,(R Z1259 u17 17),Z2329,Z4059⟩,⟨(R u1 Z411 1),(R (R Z1446 u84 84) u96 96),(R (R Z2697 u84 84) u114 114),(R u1 Z411 1)⟩,⟨Z614,(R u98 Z1828 98),Z2977,Z614⟩,⟨Z1052,Z2100,Z3613,Z1052⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1293 18),(R Z2377 u109 109),Z4135⟩,⟨(R Z484 u2 2),(R u32 Z1501 32),Z2761,(R Z484 u2 2)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1906 34),Z3071,(R (R Z670 u79 79) u109 109)⟩,⟨(R u18 Z1089 18),(R u98 Z2161 98),Z3823,(R u18 Z1089 18)⟩⟩,⟨⟨(R u15 Z308 15),Z1344,(R u111 Z2470 111),(R u15 Z308 15)⟩,⟨(R u15 Z529 15),Z1546,(R Z2801 u114 114),(R u15 Z529 15)⟩,⟨(R u15 Z735 15),Z1955,Z3195,(R u15 Z735 15)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R Z2220 u123 123),Z3918,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1212,Z2255,Z4030⟩,⟨Z392,Z1404,(R (R Z2646 u119 119) u123 123),Z392⟩,⟨(R (R Z590 u16 16) u140 140),Z1780,(R (R (R Z2938 u59 59) u61 61) u185 185),(R (R Z590 u16 16) u140 140)⟩,⟨(R (R Z964 u81 81) u84 84),Z2057,Z3488,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),Z1265,Z2345,Z4064⟩,⟨(R u1 Z424 1),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2722 u55 55) u61 61) u181 181),(R u1 Z424 1)⟩,⟨Z618,(R u98 Z1838 98),Z2995,Z618⟩,⟨Z1059,(R (R Z2116 u97 97) u109 109),Z3639,Z1059⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1306 18),(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z4139⟩,⟨Z497,Z1510,(R Z2778 u50 50),Z497⟩,⟨Z698,(R u34 Z1922 34),(R (R (R Z3093 u59 59) u64 64) u188 188),Z698⟩,⟨(R u82 Z1108 82),Z2172,Z3895,(R u82 Z1108 82)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u15 Z317 15)⟩,⟨Z541,(R Z1550 u96 96),(R (R (R Z2880 u55 55) u64 64) u184 184),Z541⟩,⟨Z814,(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R (R (R Z3200 u61 61) u64 64) u190 190),Z814⟩,⟨(R Z1176 u95 95),Z2227,(R (R Z3930 u45 45) u109 109),(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1230 u84 84) u96 96),Z2259,(R (R Z4040 u45 45) u109 109)⟩,⟨Z397,(R u32 Z1412 32),Z2664,Z397⟩,⟨Z604,(R (R Z1795 u97 97) u103 103),Z2958,Z604⟩,⟨(R u18 Z971 18),(R Z2061 u103 103),Z3495,(R u18 Z971 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1274,Z2367,Z4123⟩,⟨(R u65 Z441 65),Z1478,(R (R Z2747 u119 119) u125 125),(R u65 Z441 65)⟩,⟨(R u15 Z630 15),Z1852,Z3003,(R u15 Z630 15)⟩,⟨Z1069,(R u34 Z2128 34),Z3670,Z1069⟩⟩,⟨⟨Z281,(R u82 Z1323 82),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4160⟩,⟨(R Z510 u66 66),(R u32 Z1516 32),Z2787,(R Z510 u66 66)⟩,⟨Z713,(R u98 Z1937 98),Z3112,Z713⟩,⟨(R u82 Z1115 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3902,(R u82 Z1115 82)⟩⟩,⟨⟨Z332,Z1381,(R (R (R Z2539 u81 81) u97 97) u114 114),Z332⟩,⟨Z548,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2897,Z548⟩,⟨(R (R Z826 u79 79) u96 96),(R u39 Z2013 39),(R (R Z3225 u125 125) u128 128),(R (R Z826 u79 79) u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2232,Z3936,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
