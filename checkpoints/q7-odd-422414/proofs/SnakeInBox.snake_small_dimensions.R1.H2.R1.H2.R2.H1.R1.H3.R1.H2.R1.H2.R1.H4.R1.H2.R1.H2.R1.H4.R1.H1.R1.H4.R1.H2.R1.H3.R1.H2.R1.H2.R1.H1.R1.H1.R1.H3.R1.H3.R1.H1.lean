import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 9664225296) (lf 548875) (lf 548875)) (lf 15637881001) (lf 44535523139599) (lf 62129722499121)) (node (node (lf 96217938911371) (lf 12214255651) (lf 96217938911371) (lf 96217938911371)) (lf 133603213615283) (lf 133605361361107) (lf 1056863)) (node (node (lf 17044376608787) (lf 15704342595) (lf 17044376608787) (lf 17044376608787)) (lf 1414163272303001642) (lf 12765570287955625001034) (lf 3391803)) (node (lf 2214846481) (lf 127008023060679) (lf 128108608413863) (lf 3309923))) (node (node (node (lf 2617434119) (lf 12214255640) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 113813011087502) (lf 64329148424243)) (node (node (lf 3422724115) (lf 16107044899) (lf 3422724115) (lf 3422724115)) (lf 93091568025198314593337364) (lf 7852466261) (lf 3350935)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 4094124061) (lf 53332555767837) (lf 3260741)) (node (lf 319523) (lf 7047159881) (lf 108807751456828358694338600) (lf 3457387))) (node (node (node (lf 92368641532038) (lf 11678220316) (lf 92368641532038) (lf 92368641532038)) (lf 11745452175) (lf 114912858316945) (lf 66528306159669)) (node (node (lf 46732801122323) (lf 16107552880) (lf 46732801122323) (lf 46732801122323)) (lf 1396146674501828630) (lf 12617996333166656897094) (lf 3293467)) (node (node (lf 103914386186389) (lf 133055940280416) (lf 103914386186389) (lf 103914386186389)) (lf 102266796621982) (lf 53332555800609) (lf 3490127)) (node (lf 1482925) (lf 99740291179273090748661770) (lf 1630362445917470794) (lf 3424627))) (node (node (node (lf 13624500363) (lf 11678236702) (lf 13624500363) (lf 13624500363)) (lf 132503030800529) (lf 8855446076609772716176) (lf 13872528070710125199448)) (node (node (lf 47830836371463) (lf 113262180548666) (lf 47830836371463) (lf 47830836371463)) (lf 66524279136281) (lf 66526963769431) (lf 3309863)) (node (node (lf 88521357615255) (lf 136355683172466) (lf 88521357615255) (lf 88521357615255)) (lf 1745097) (lf 128658297348258) (lf 3359067)) (node (lf 1384489) (lf 1679437) (lf 13429720636300764741676) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 58827831861259) (lf 100948774286038799349235726) (lf 13577380161132188794928)) (node (node (lf 113811198697607) (lf 13825064995) (lf 113811198697607) (lf 113811198697607)) (lf 133603213598867) (lf 120410953375891) (lf 1056889)) (node (node (lf 50029725442067) (lf 117661569302606) (lf 50029725442067) (lf 50029725442067)) (lf 12685107379) (lf 120410684874907) (lf 3277117)) (node (lf 53328528777241) (lf 127007486173319) (lf 1044962122311188646) (lf 3457383))) (node (node (node (lf 10134560903) (lf 14362001432) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 53331750412361) (lf 1666395641519685682)) (node (node (lf 3422773267) (lf 16643981347) (lf 3422773267) (lf 3422773267)) (lf 16443154611) (lf 16443416787) (lf 3514795)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 12685107381) (lf 6510338139) (lf 3211591)) (node (lf 1368227) (lf 15638012103) (lf 132506789404841) (lf 3244397))) (node (node (node (lf 2885804043) (lf 113260167282716) (lf 2885804043) (lf 2885804043)) (lf 3288702993) (lf 132506252353743) (lf 16712114419)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 12416639127) (lf 12617996332616565440534) (lf 3473695)) (node (node (lf 846764701413228692) (lf 16107044965) (lf 846764701413228692) (lf 846764701413228692)) (lf 1441184869865881632) (lf 106390194929471084095471648) (lf 3244369)) (node (lf 56628540137479) (lf 113813212455051) (lf 130307900334283) (lf 3178869))) (node (node (node (lf 1171471) (lf 113260301500446) (lf 1171471) (lf 1171471)) (lf 32439284441139) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 118209782145171) (lf 12483076154) (lf 118209782145171) (lf 118209782145171)) (lf 8120639513) (lf 66526963769429) (lf 3211569)) (node (lf 10671579287) (lf 47834058006599) (lf 860261) (lf 3539291)) (node (lf 7046766631) (lf 6241787981) (lf 132507057873069) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 129204361715851) (lf 114912858300615) (lf 132507057660081)) (node (node (lf 1187857) (lf 14630469667) (lf 1187857) (lf 1187857)) (lf 3825639475) (lf 981902380739747986) (lf 3162371)) (node (node (lf 50029859659795) (lf 126457662455886) (lf 50029859659795) (lf 50029859659795)) (lf 12550824107) (lf 14698496154) (lf 3440961)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 1908841) (lf 3211625))) (node (node (node (lf 13355835527) (lf 15435874328) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 62127843434513) (lf 134706483585203)) (node (node (lf 14161191059) (lf 1425475) (lf 14161191059) (lf 14161191059)) (lf 16443220149) (lf 1761367) (lf 3244303)) (node (node (lf 120409073868947) (lf 128657491050586) (lf 120409073868947) (lf 120409073868947)) (lf 12684992669) (lf 6376087639) (lf 3162443)) (node (lf 434217) (lf 50033081294923) (lf 136905372803241) (lf 3375473))) (node (node (node (lf 9597722763) (lf 10469810204) (lf 9597722763) (lf 9597722763)) (lf 7583703081) (lf 123709085556881) (lf 16443662517)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 12282290327) (lf 14430126230) (lf 3195173)) (node (node (lf 18144022454295) (lf 131956831289446) (lf 18144022454295) (lf 18144022454295)) (lf 581699) (lf 15101198496) (lf 3342675)) (node (lf 127005875314855) (lf 129207314800843) (lf 129758144512170) (lf 3252619))) (node (node (node (lf 43432789794827) (lf 10604027934) (lf 43432789794827) (lf 43432789794827)) (lf 63225475784723) (lf 63227757748243) (lf 16712007864)) (node (node (lf 819742003734659206) (lf 133053390143546) (lf 819742003734659206) (lf 819742003734659206)) (lf 136351858475188) (lf 66526963769369) (lf 3391797)) (node (lf 1318945) (lf 47834057990151) (lf 57731273482311) (lf 3318163)) (node (lf 7046897705) (lf 15906480331) (lf 16175177933) (lf 9663873040)))) (node (node (node (node (lf 2617319431) (lf 10603446296) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 114363102478534) (lf 132506722107568)) (node (node (lf 7674566190327676371080) (lf 15435874339) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 5973385299) (lf 3260675)) (node (node (lf 50031738707987) (lf 136353267253326) (lf 50031738707987) (lf 50031738707987)) (lf 846779546229620890) (lf 53332555817037) (lf 3547567)) (node (lf 123705863954577) (lf 7047028807) (lf 66527500754985) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 16643981336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 62128917192721) (lf 134156727763122)) (node (node (lf 12013756563) (lf 15033811040) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 52232775720983) (lf 3375385)) (node (node (lf 8043618172539944263818) (lf 15033213024) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 1532063) (lf 6376054815) (lf 3359055)) (node (lf 1417379) (lf 50033081278475) (lf 1117020816129196200) (lf 3506545))) (node (node (node (lf 11476787339) (lf 133051376877596) (lf 11476787339) (lf 11476787339)) (lf 97318524493969) (lf 132505178546321) (lf 1117027414004367540)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 3825655849) (lf 53332287348821) (lf 3326245)) (node (node (lf 10551960966121102983190) (lf 133056611369066) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 630857) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 127005875298439) (lf 1053962173398221003) (lf 1941613) (lf 3473785))) (node (node (node (lf 87420906365063) (lf 133051511095326) (lf 87420906365063) (lf 87420906365063)) (lf 63225878437907) (lf 102158438020455122562727954) (lf 1999036)) (node (node (lf 84626873552489231146975240) (lf 14630469699) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 33539064487963) (lf 51133398278219) (lf 3473719)) (node (lf 53328528793629) (lf 98531217821732469624815622) (lf 1612345848116068390) (lf 3490145)) (node (lf 15637749927) (lf 15906480269) (lf 1080994218401956012) (lf 10939924496))))) (node (node (node (node (node (lf 286739) (lf 113259361976336) (lf 286739) (lf 286739)) (lf 8560118009301034123400) (lf 44535523106831) (lf 62129454063665)) (node (node (lf 113810124955787) (lf 12215148598) (lf 113810124955787) (lf 113810124955787)) (lf 133602810945683) (lf 120410819158163) (lf 25636634718)) (node (node (lf 17044376608779) (lf 16107044931) (lf 17044376608779) (lf 17044376608779)) (lf 1414163272303001626) (lf 12765570287955625000986) (lf 3440955)) (node (lf 53328528793617) (lf 118210990497927) (lf 127008828350631) (lf 3342691))) (node (node (node (lf 4764917767) (lf 12482723864) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1712209) (lf 63228563054643)) (node (node (lf 1812127763) (lf 16107462768) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 7852499029) (lf 3416479)) (node (node (lf 120407194837147) (lf 128657222615126) (lf 120407194837147) (lf 120407194837147)) (lf 4094074909) (lf 53332555702301) (lf 3293509)) (node (lf 352291) (lf 7047028745) (lf 108807751488355205353373736) (lf 3506539))) (node (node (node (lf 109960827576454) (lf 100066027552796) (lf 109960827576454) (lf 109960827576454)) (lf 11745419407) (lf 123709085573321) (lf 66528305913909)) (node (node (lf 10182981059645553156114) (lf 16241770610) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501730326) (lf 103366625961301253300994070) (lf 3359007)) (node (node (lf 103914386186381) (lf 136354475212896) (lf 103914386186381) (lf 103914386186381)) (lf 4094107697) (lf 53332555735073) (lf 3539279)) (node (lf 98967590600866) (lf 99740291233316286277107722) (lf 1630362445917470762) (lf 3473779))) (node (node (node (lf 7453250302387237781643) (lf 100066161770526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 797232803100295312) (lf 1728595) (lf 13872528070710125199416)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 3825639449) (lf 53332287348761) (lf 3162411)) (node (lf 10805829787) (lf 1745101) (lf 133056343859362) (lf 3391835)) (node (lf 3288670247) (lf 5436448843) (lf 13429734148748914294828) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 9664503824) (lf 1335431) (lf 1335431)) (lf 10994520700901422022666) (lf 12322848423588720623630) (lf 13577380161131920359472)) (node (node (lf 113811198828687) (lf 13825761358) (lf 113811198828687) (lf 113811198828687)) (lf 6863008549520194945170) (lf 133605092909203) (lf 8657969249)) (node (node (lf 32437539397643) (lf 119860592590926) (lf 32437539397643) (lf 32437539397643)) (lf 12685107371) (lf 14698561738) (lf 3350935)) (node (lf 2214830097) (lf 127008023044231) (lf 1044962122311188646) (lf 3506535))) (node (node (node (lf 11208302727) (lf 14630469656) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 62127843434569) (lf 1666395090623021106)) (node (node (lf 5570256915) (lf 16644333688) (lf 5570256915) (lf 5570256915)) (lf 12685090997) (lf 14295916693) (lf 3547567)) (node (node (lf 120407194820755) (lf 123159932829786) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 6510338135) (lf 3293511)) (node (lf 1400995) (lf 15638077641) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 7583703085) (lf 123709085573265) (lf 136905641320661)) (node (node (lf 17044108140563) (lf 113261912113206) (lf 17044108140563) (lf 17044108140563)) (lf 101717107859607) (lf 118211661586583) (lf 3490079)) (node (node (lf 846763051944411276) (lf 16241279077) (lf 846763051944411276) (lf 846763051944411276)) (lf 1441222253529727008) (lf 106390194929471083827036192) (lf 3162451)) (node (lf 10846928731713944436742) (lf 129207314784459) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 17043571204107) (lf 117658348077086) (lf 17043571204107) (lf 17043571204107)) (lf 63225610018867) (lf 63227623530515) (lf 16712106216)) (node (node (lf 118208171532423) (lf 126456320278586) (lf 118208171532423) (lf 118208171532423)) (lf 136901614297269) (lf 53332287332377) (lf 3162419)) (node (lf 10671579279) (lf 56630151028807) (lf 893029) (lf 3178845)) (node (lf 3825606697) (lf 7315529805) (lf 15906726093) (lf 3473791)))) (node (node (node (node (lf 89070240874630) (lf 133050571571216) (lf 89070240874630) (lf 89070240874630)) (lf 129205167022219) (lf 114912858300559) (lf 132506990739664)) (node (node (lf 26939175854089) (lf 14631067738) (lf 26939175854089) (lf 26939175854089)) (lf 4094074931) (lf 1089988771796639890) (lf 3187075)) (node (node (lf 32437673615371) (lf 128656685744206) (lf 32437673615371) (lf 32437673615371)) (lf 12550824091) (lf 120410617757850) (lf 3473729)) (node (lf 6509830169) (lf 1646665) (lf 66528037642343) (lf 3228009))) (node (node (node (lf 11208417415) (lf 15704342552) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 62128917192781) (lf 133605898215603)) (node (node (lf 10403111059) (lf 13825851470) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 52232775721043) (lf 3178773)) (node (node (lf 120409073868939) (lf 131956025983066) (lf 120409073868939) (lf 120409073868939)) (lf 851282596235411612) (lf 6376087631) (lf 3195211)) (node (lf 434221) (lf 58829174317131) (lf 132506789159081) (lf 3441009))) (node (node (node (lf 10403029131) (lf 126454307012636) (lf 10403029131) (lf 10403029131)) (lf 7583703057) (lf 132505178579089) (lf 16712114389)) (node (node (lf 47830836387863) (lf 12214640694) (lf 47830836387863) (lf 47830836387863)) (lf 828762948696850582) (lf 118211594469526) (lf 3227941)) (node (node (lf 18144022421519) (lf 133056342933606) (lf 18144022421519) (lf 18144022421519)) (lf 614467) (lf 15101198496) (lf 3359063)) (node (lf 127004935774343) (lf 120410416439435) (lf 129758144315562) (lf 3375481))) (node (node (node (lf 43432789794823) (lf 126454441230366) (lf 43432789794823) (lf 43432789794823)) (lf 32439284424723) (lf 63228026183699) (lf 136905574121656)) (node (node (lf 963870386419851410) (lf 136351925076026) (lf 963870386419851410) (lf 963870386419851410)) (lf 136351858475176) (lf 66526426767385) (lf 3359031)) (node (lf 18144022470681) (lf 56630151012359) (lf 57731273482279) (lf 3375457)) (node (lf 11879653543) (lf 13758980237) (lf 16175177901) (lf 85771570872336)))) (node (node (node (node (lf 1543626759) (lf 286744) (lf 1543626759) (lf 1543626759)) (lf 3288703019) (lf 936862535504150670) (lf 1990771)) (node (node (lf 7674638256168252850316) (lf 15436374118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074901) (lf 6241820755) (lf 3285391)) (node (node (lf 50031738707979) (lf 119861129461846) (lf 50031738707979) (lf 50031738707979)) (lf 1548349) (lf 53332555816989) (lf 3178821)) (node (lf 123705863938193) (lf 5973352521) (lf 66528037642313) (lf 3359083))) (node (node (node (lf 40133852274697) (lf 86871887822876) (lf 40133852274697) (lf 40133852274697)) (lf 11879702695) (lf 101553901283135817486237712) (lf 133605831098546)) (node (node (lf 14161240211) (lf 1425509) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 48934106488855) (lf 3490073)) (node (node (lf 8043618172539877081226) (lf 126458870415456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1499311) (lf 6375989279) (lf 3408207)) (node (lf 1482915) (lf 58829174300683) (lf 1117024664621220008) (lf 3539313))) (node (node (node (lf 13624270987) (lf 136349911810076) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 132506252353681) (lf 2039929)) (node (node (lf 47830836371475) (lf 133053121708086) (lf 47830836371475) (lf 47830836371475)) (lf 3825655833) (lf 66526426882133) (lf 3162407)) (node (node (lf 10551960966121102983182) (lf 136355146301546) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 696393) (lf 106994141352965631956762658) (lf 3490135)) (node (lf 6715398561535624495238) (lf 981897982156300426) (lf 62129722712141) (lf 3506553))) (node (node (node (lf 113809185431687) (lf 136350046027806) (lf 113809185431687) (lf 113809185431687)) (lf 92484965266054652776169490) (lf 120410953392339) (lf 1933500)) (node (node (lf 84628054252200188107210772) (lf 15033172035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064422427) (lf 51133398278171) (lf 3506487)) (node (lf 18144022437905) (lf 118211393167559) (lf 1612345298024710182) (lf 3514795)) (node (lf 12416589993) (lf 1062963875027697804) (lf 1974385) (lf 11678122000))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117657408552976) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 43435743043599) (lf 13577380161132188991568)) (node (node (lf 113811198697611) (lf 12482723875) (lf 113811198697611) (lf 113811198697611)) (lf 133603213631667) (lf 133604958691475) (lf 8658034801)) (node (node (lf 32437673631771) (lf 16241279043) (lf 32437673631771) (lf 32437673631771)) (lf 1414163272302936090) (lf 12765570287955624935450) (lf 3506491)) (node (lf 6509830175) (lf 127008023109831) (lf 127558852821190) (lf 3359079))) (node (node (node (lf 4765048839) (lf 548888) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 53331750412365) (lf 1666395641519816786)) (node (node (lf 3422740499) (lf 16241279011) (lf 3422740499) (lf 3422740499)) (lf 12685058227) (lf 6241820693) (lf 3449251)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 4094009373) (lf 12839352759550854397980) (lf 3342661)) (node (lf 417827) (lf 99135754527527676485877768) (lf 136905372803303) (lf 3539307))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (lf 792729753094504590) (lf 132505178595529) (lf 13724904574675183108148)) (node (node (lf 117108525670547) (lf 16644423800) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 12617996333166656897046) (lf 3408159)) (node (node (lf 103914654638229) (lf 15435874405) (lf 103914654638229) (lf 103914654638229)) (lf 4094042145) (lf 106390194929471084095537232) (lf 3178833)) (node (lf 1368103) (lf 120410416455883) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 95118293049483) (lf 102265185058846) (lf 95118293049483) (lf 95118293049483)) (lf 1080961228892078224) (lf 50033618231379) (lf 13872528070710125068344)) (node (node (lf 84023517546404981246148614) (lf 119859250413626) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8120639541) (lf 66526426882121) (lf 3244331)) (node (lf 10805829783) (lf 14228750536) (lf 133056612294818) (lf 3440987)) (node (lf 3825541159) (lf 6241755211) (lf 16175177963) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 126453501706256) (lf 1204363) (lf 1204363)) (lf 10994736873683535806474) (lf 12322848423588720590862) (lf 132507057856721)) (node (node (lf 6420178585566483398790) (lf 14362001443) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8929061900174174208146) (lf 133605361344659) (lf 1056881)) (node (node (lf 50031738724379) (lf 123159127523406) (lf 50031738724379) (lf 50031738724379)) (lf 12685107355) (lf 120410617757850) (lf 3375425)) (node (lf 6509830173) (lf 963883583378350214) (lf 127558852591782) (lf 3539303))) (node (node (node (lf 10134610055) (lf 15033171992) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 62128917192783) (lf 134706483716307)) (node (node (lf 5570453523) (lf 12215238710) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 16443416725) (lf 3383707)) (node (node (lf 120407194820747) (lf 14630559834) (lf 120407194820747) (lf 120407194820747)) (lf 12685107357) (lf 6510338127) (lf 3342663)) (node (lf 1466531) (lf 1044949476249747592) (lf 136904835915945) (lf 3342701))) (node (node (node (lf 2885902347) (lf 119857237147676) (lf 2885902347) (lf 2885902347)) (lf 62125695672337) (lf 132505178595473) (lf 136905641320629)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 12282388647) (lf 14430126278) (lf 3522847)) (node (node (lf 846764701413179532) (lf 16643981413) (lf 846764701413179532) (lf 846764701413179532)) (lf 1441222253529661472) (lf 1843408) (lf 3277139)) (node (lf 10847144904496058220550) (lf 120410282221707) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 17043571204103) (lf 119857371365406) (lf 17043571204103) (lf 17043571204103)) (lf 32439150206995) (lf 63228026216531) (lf 136905574121656)) (node (node (lf 118209782210711) (lf 128655343566906) (lf 118209782210711) (lf 118209782210711)) (lf 136901614297257) (lf 66526963769417) (lf 3277107)) (node (lf 10671546511) (lf 56630687899719) (lf 958565) (lf 3244381)) (node (lf 3288670217) (lf 7315628109) (lf 15906726061) (lf 3506559)))) (node (node (node (node (lf 1105927) (lf 136349106503696) (lf 1105927) (lf 1105927)) (lf 6862972516324592599178) (lf 114912858267791) (lf 132506990739632)) (node (node (lf 88520417992841) (lf 15033172003) (lf 88520417992841) (lf 88520417992841)) (lf 7852171315) (lf 1089990970819895442) (lf 3195139)) (node (node (lf 50029859659787) (lf 131955220676686) (lf 50029859659787) (lf 50029859659787)) (lf 12550758555) (lf 120410617757850) (lf 3506497)) (node (lf 6509830161) (lf 5436416071) (lf 62129454243913) (lf 3260777))) (node (node (node (lf 13355901063) (lf 16107044888) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 62128917192777) (lf 134156727894226)) (node (node (lf 12013723795) (lf 14362722390) (lf 12013723795) (lf 12013723795)) (lf 31339772796967) (lf 48934106587207) (lf 3277077)) (node (node (lf 6862900449933387776138) (lf 133055537627226) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 1532087) (lf 6376087583) (lf 3244363)) (node (lf 10773348927599370633250) (lf 58829979623499) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 11476770955) (lf 128653330300956) (lf 11476770955) (lf 11476770955)) (lf 11216124826914660876304) (lf 132506252353737) (lf 16712114357)) (node (node (lf 30238247673863) (lf 126456051843126) (lf 30238247673863) (lf 30238247673863)) (lf 1515577) (lf 14430027926) (lf 3260709)) (node (node (lf 17044242358287) (lf 136354877866086) (lf 17044242358287) (lf 17044242358287)) (lf 680003) (lf 1859683) (lf 3408215)) (node (lf 127005875364007) (lf 129206509461643) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 9961593089371192508422) (lf 128653464518686) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 63225878470707) (lf 102157552558725185994768402) (lf 1999084)) (node (node (lf 963870386419851398) (lf 13825065027) (lf 963870386419851398) (lf 963870386419851398)) (lf 136351858458792) (lf 103972048106303450790821912) (lf 3408183)) (node (lf 18144022470673) (lf 98530627489893313900199942) (lf 1612345848116297798) (lf 3440993)) (node (lf 12416524455) (lf 15906513101) (lf 132507057627309) (lf 86871082516496)))) (node (node (node (node (lf 2617368583) (lf 1335320) (lf 2617368583) (lf 2617368583)) (lf 4094009387) (lf 114363102478478) (lf 64329148555347)) (node (node (lf 1204243) (lf 15704342563) (lf 1204243) (lf 1204243)) (lf 7852236853) (lf 7852433491) (lf 3293443)) (node (node (lf 85231410240267290920763402) (lf 123159664394326) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4094124085) (lf 51133398294557) (lf 3195205)) (node (lf 88521290514576) (lf 7047094345) (lf 66528037642281) (lf 3391851))) (node (node (node (lf 92918464454791) (lf 10469269532) (lf 92918464454791) (lf 92918464454791)) (lf 11879702671) (lf 123709085573325) (lf 2007157)) (node (node (lf 14161436819) (lf 15436464230) (lf 14161436819) (lf 14161436819)) (lf 11437233557518980268054) (lf 52232641470487) (lf 3522841)) (node (node (lf 1286173) (lf 128657893703776) (lf 1286173) (lf 1286173)) (lf 1499295) (lf 1843297) (lf 3440975)) (node (lf 1417385) (lf 58829979607051) (lf 1925227) (lf 3359091))) (node (node (node (lf 11476885643) (lf 10603487262) (lf 11476885643) (lf 11476885643)) (lf 132503030849681) (lf 8265082710607389065360) (lf 66528306077785)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 8120639543) (lf 48934106603545) (lf 3211559)) (node (node (lf 10551960966121102950414) (lf 133057014022256) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 11953940565911115726914) (lf 106994141370980030466244642) (lf 3539287)) (node (lf 8486322021408760414342) (lf 1053955576194228362) (lf 62129722712109) (lf 3187075))) (node (node (node (lf 113810124972175) (lf 1425443) (lf 113810124972175) (lf 113810124972175)) (lf 92487031319405306755432466) (lf 133605092925651) (lf 16376496316)) (node (node (lf 84628054252200188107210760) (lf 827459) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 32439015923739) (lf 51133398212635) (lf 3522871)) (node (lf 2214846489) (lf 127007486189767) (lf 128108608643271) (lf 3539297)) (node (lf 11879653513) (lf 1695823) (lf 62129722695761) (lf 100065222246416))))) (node (node (node (node (node (lf 1138823) (lf 119856431841296) (lf 1138823) (lf 1138823)) (lf 58827831877675) (lf 12322848423588720623686) (lf 13577380161132188991536)) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (lf 133602945163411) (lf 133605361377491) (lf 8658034785)) (node (node (lf 50029859676187) (lf 16643981379) (lf 50029859676187) (lf 50029859676187)) (lf 1414162721943142426) (lf 12765570287405265141786) (lf 3522875)) (node (lf 2214830105) (lf 118211393151111) (lf 127558852821158) (lf 3424615))) (node (node (node (lf 9597689991) (lf 13825064984) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 62127843434573) (lf 1666395641519816754)) (node (node (lf 5570224147) (lf 16241680498) (lf 5570224147) (lf 5570224147)) (lf 12148170901) (lf 7852433429) (lf 3482023)) (node (node (lf 120407060603019) (lf 133055269191766) (lf 120407060603019) (lf 120407060603019)) (lf 11658617006051033448476) (lf 12839366271999003951132) (lf 3162439)) (node (lf 811043) (lf 14027399367) (lf 132506789404873) (lf 3178861))) (node (node (node (lf 1812062219) (lf 10469531676) (lf 1812062219) (lf 1812062219)) (lf 1450033) (lf 114912858284177) (lf 13724918087123332661300)) (node (node (lf 116560313360530) (lf 102266795671606) (lf 116560313360530) (lf 116560313360530)) (lf 12416639143) (lf 12617996333166656798742) (lf 3440927)) (node (node (lf 720662262378037388) (lf 15704342629) (lf 720662262378037388) (lf 720662262378037388)) (lf 3825606689) (lf 106390194929471084095537184) (lf 3211601)) (node (lf 56628540153895) (lf 129206509478091) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 918828891648401546) (lf 10603749406) (lf 918828891648401546) (lf 918828891648401546)) (lf 1466419) (lf 63227757764691) (lf 13872528070709319761976)) (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 8120639529) (lf 66526426882073) (lf 3309867)) (node (lf 10805829775) (lf 1630279) (lf 827491) (lf 3490139)) (node (lf 2751782921) (lf 7315497035) (lf 132507057873101) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 128652524994576) (lf 1335435) (lf 1335435)) (lf 129204361732267) (lf 12322848423038629232654) (lf 132507057856689)) (node (node (lf 7600770206283894702214) (lf 14362632278) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1482805) (lf 1089990970954121427) (lf 1056865)) (node (node (lf 32437673615379) (lf 13825253454) (lf 32437673615379) (lf 32437673615379)) (lf 103916399648939) (lf 14698561690) (lf 3408193)) (node (lf 2214797329) (lf 1035941177416278150) (lf 127008761233574) (lf 3178857))) (node (node (node (lf 11208351879) (lf 827416) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 53331750412305) (lf 134706483716275)) (node (node (lf 12013707411) (lf 12483674170) (lf 12013707411) (lf 12013707411)) (lf 12685058197) (lf 134154714497172) (lf 3211535)) (node (node (lf 120409073901723) (lf 126458467762266) (lf 120409073901723) (lf 120409073901723)) (lf 12685058205) (lf 6510338079) (lf 3424585)) (node (lf 1859747) (lf 1663051) (lf 136905372803273) (lf 3285391))) (node (node (node (lf 5033385995) (lf 123155772080156) (lf 5033385995) (lf 5033385995)) (lf 3288670225) (lf 132506252353741) (lf 16443662549)) (node (node (lf 17044108140551) (lf 119858981978166) (lf 17044108140551) (lf 17044108140551)) (lf 12282388631) (lf 118211594469526) (lf 3178789)) (node (node (lf 1302559) (lf 128658296356966) (lf 1302559) (lf 1302559)) (lf 1441222253261226016) (lf 1843360) (lf 3293523)) (node (lf 127005338443943) (lf 129206375243915) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (lf 63225878454323) (lf 50033618214931) (lf 16712106168)) (node (node (lf 118209782145159) (lf 131953878499386) (lf 118209782145159) (lf 118209782145159)) (lf 101717040857256) (lf 53332287234073) (lf 3309875)) (node (lf 720663361889681550) (lf 56630687948871) (lf 1892455) (lf 3342685)) (node (lf 7046832169) (lf 14027432139) (lf 130307900154029) (lf 3539327)))) (node (node (node (node (lf 1006706695) (lf 10469212184) (lf 1006706695) (lf 1006706695)) (lf 8633913990596238000266) (lf 113813078204559) (lf 132506990543024)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094107701) (lf 1744981) (lf 3227907)) (node (node (lf 50031738740763) (lf 133054732320846) (lf 50031738740763) (lf 50031738740763)) (lf 102816351084699) (lf 53332555817045) (lf 3522881)) (node (lf 123705863954589) (lf 5973286983) (lf 66527500755017) (lf 3309929))) (node (node (node (lf 13356032135) (lf 16241279000) (lf 13356032135) (lf 13356032135)) (lf 11879702699) (lf 53331750363153) (lf 134156727894194)) (node (node (lf 14161207443) (lf 14631157850) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 48934106587159) (lf 3211543)) (node (node (lf 8043618172539944263826) (lf 136354072559706) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 1532079) (lf 6376054863) (lf 3342667)) (node (lf 1384611) (lf 58829979639883) (lf 1080992019110232232) (lf 3482023))) (node (node (node (lf 10403045515) (lf 131951865233436) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 123709085524113) (lf 16443416757)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 3825655861) (lf 118211594469526) (lf 3309861)) (node (node (lf 10551681742394114621454) (lf 131957099724906) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 811075) (lf 63229100089443) (lf 3424599)) (node (lf 127005338427527) (lf 129207314768011) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 113809185431691) (lf 131951999451166) (lf 113809185431691) (lf 113809185431691)) (lf 63225610002451) (lf 102158438002440724053245970) (lf 16376496316)) (node (node (lf 31338296188951) (lf 14362001475) (lf 31338296188951) (lf 31338296188951)) (lf 33539064487979) (lf 1794139) (lf 3424567)) (node (lf 2214846493) (lf 98531217785703672605851654) (lf 1612345848116297766) (lf 3473761)) (node (lf 11342766217) (lf 14027432077) (lf 15906480301) (lf 9663963152)))) (node (node (node (node (lf 4764852231) (lf 1425432) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 114363102445710) (lf 64329148555315)) (node (node (lf 1812111379) (lf 15704809578) (lf 1812111379) (lf 1812111379)) (lf 7852171285) (lf 6241853525) (lf 3326211)) (node (node (lf 85232590957988797898440714) (lf 14362124374) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4094124077) (lf 51133398229021) (lf 3227973)) (node (lf 123156108132496) (lf 5436416009) (lf 108807456308923179341512744) (lf 3441003))) (node (node (node (lf 110510650499207) (lf 10940022812) (lf 110510650499207) (lf 110510650499207)) (lf 11745452199) (lf 132505178595533) (lf 66528306159701)) (node (node (lf 7748434236364146507923) (lf 15704899690) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828646) (lf 47834326425623) (lf 3244315)) (node (node (lf 103914654638235) (lf 131956428636256) (lf 103914654638235) (lf 103914654638235)) (lf 1433759) (lf 53332555800657) (lf 3457359)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 59930565173291) (lf 3391859))) (node (node (node (lf 13624369291) (lf 10940039198) (lf 13624369291) (lf 13624369291)) (lf 132503030833297) (lf 8855378520966094717072) (lf 66527500640313)) (node (node (lf 30238650327047) (lf 12482797626) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136297) (lf 53332287348809) (lf 3260711)) (node (node (lf 10551960965571011592206) (lf 136355548954736) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1679561) (lf 133606435250403) (lf 3211609)) (node (lf 8486322024707295297670) (lf 1053962173263995018) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 113811198713999) (lf 1425571) (lf 113811198713999) (lf 113811198713999)) (lf 133602945179827) (lf 118211795902611) (lf 16376496316)) (node (node (lf 1269787) (lf 15435874371) (lf 1269787) (lf 1269787)) (lf 11584825526706189451290) (lf 50033349713947) (lf 3359035)) (node (lf 53328528793625) (lf 113812943986823) (lf 128108608643239) (lf 3162467)) (node (lf 15637815465) (lf 44535523139655) (lf 62129722695729) (lf 102264245534736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17824b1c4870999 0x94c3fd49658ad6 0x182c11185e092cf 0x14b420349698c0a) (w 0x15ac4b4496b885a 0xd441ab857492d3 0x6840d3857692db 0x10841d3841c92df)) (q (w 0x25ce1b384cc92e3 0x1e124bac9670c15 0x1f9436149778fca 0x5644bcc70d0d87) (w 0x24ec2c9894292f7 0x25fe3f2870c92fb 0x257c49f84f11069 0x260e08b81589303))) (q (q (w 0x21ec4798529030a 0x1aac38b4985926e 0xd3c35487148e2f 0x1f5c3ea49878d96) (w 0xd3a4c5c7111313 0x45c473498d84a6 0x26462af8584931f 0x1f563ea87d70ee9)) (q (w 0x265633289938a96 0x265e0c2852f0a95 0x23aa4ccc5930cc1 0x1dca4cdc92f022e) (w 0x267e0ae899d8d86 0x268635687e30d05 0x1f8a4d1c7e50fa5 0x1a0c3b989a58fca)))) (q (q (q (w 0x1f4a4d4c54b134f 0x26642ba89ab92ee 0x1f9437f49ad8b26 0x21dc21c87f48dff) (w 0x26c60ca854a935f 0x15ec4d9c6a70f11 0x26964d287d2936b 0x26e64cc89b78d06)) (q (w 0x20a24d1c9a30de5 0xf4428549bb89e2 0x26fe0fc85ba937b 0x1ec24e0c02d083d) (w 0x111c1b249c38fca 0x1aac36649c58882 0x27263e887a8938f 0x272e0da85e10da6))) (q (q (w 0xd742f089c90e3d 0x2726273882c8bc3 0x1fba4e6c7ed0d05 0x1b3636686830d56) (w 0x215a4e7c3670841 0xc8442649d18642 0x45c0ad49d38696 0x14424ebc18513ab)) (q (w 0x164c4ba49d980ae 0x14a4297886c92eb 0x24ac29a886e93b7 0x60440449db93b6) (w 0x197c30549dd830a 0x1ec41a7854b13bf 0x4a4f0c70d0ee6 0x107a144c1ad0512))))) (q (q (q (q (w 0x1f7437549e38896 0x279616e82be8dd7 0x279e1d485810b71 0x1e124f4c3a709a9) (w 0x5723c2c6051386 0xa2a4e1c17f01a2 0x1bfc38649eb8546 0x27be2f2861293db)) (q (w 0x19aa4f8c5e50b9d 0x223c00949f38b5e 0x27de3bd877893eb 0x21ba4fcc7b70e7d) (w 0x1a3c41649fb8d1e 0x1d063bd874093fb 0x21b2352c6a50ded 0x1f943b046f78a62))) (q (q (w 0x1c124ffc7730ec3 0x1f843804a018d52 0x1d9a501c6c50e03 0x1a3c4734a019402) (w 0x281e347892a940b 0x4a449c8930025 0x221c0094a09912e 0xd743508724910f)) (q (w 0xe1420c4a0b8db2 0x283e3f48682941b 0x2472508c3c50a21 0x22e2509c52d0a6e) (w 0x22d250ac90d0116 0x285429589090116 0x4e40068136942b 0x4e621e8364826f)))) (q (q (q (w 0x285e43485391211 0x285c29d853710d5 0x1bce3f286f2942f 0x1c3250cc98b0cc9) (w 0x28761618a1b8de6 0x1bea50fc2670605 0x1b2c1618a218d52 0x28963eb87569447)) (q (w 0x28a62638a278d8e 0x1b1a515c7e50ea5 0x220c0094a2d8d4a 0x233427088dc9107) (w 0x28ac3b94a2f91a2 0x1aa635486ca9463 0x250a365c97f0ea5 0x1bb2519c8d105ba))) (q (q (w 0x1a6e36a827d0d36 0xd72447c88f0385 0x1a8436c4a358e36 0x2dc28746a1836a) (w 0x28de324866e8db3 0x28e629c852b10dd 0x22ca51dc48909a1 0x184a040c0830102)) (q (w 0x192431b4a3d8be2 0x29062af85d0947f 0x1dcc39cc7e50e71 0x29163f087629487) (w 0x1a2443d47558eaa 0xd94227854c948f 0x19bc33886530b5e 0x292e34489289493)))))) (q (q (q (q (q (w 0x1b22526c6490cd5 0x29462068a4f93f2 0x294e342868b1285 0x250a52ac5f10c2d) (w 0x163252bc68f0d12 0x296e0e78a598b52 0x297643085391169 0x218252fc7d70e79)) (q (w 0x21aa530c8b30a76 0x14d448d46f78dee 0x142a37bc6f70a72 0x25fc3f14a6387a6) (w 0x214a4bfc683069a 0x23c2532c8eb0642 0x24da42cc8590642 0x15e2533c87b0a6a))) (q (q (w 0x14ec48c4a698b26 0x14e44944a6b90f6 0x261c0ae4a6d90f6 0x29c643f801294df) (w 0x21aa445c88b0025 0x28e651c891d0a5e 0x29ce49d852f10e5 0x21e453ac55710e9)) (q (w 0x29e62ab893c94ef 0x29ee53b852f1282 0x225e44b852f10bd 0x29f642781071255) (w 0x29fe0f981f90c31 0x185c30a83ab0b71 0x1fb63bd87ec9503 0x257a541c6cd02b9)))) (q (q (q (w 0x294e529893f0d0e 0x2312542c6a70f69 0x174a543c8b509c2 0x1182544c2290466) (w 0x1e6a545c36106c6 0x6fc178479b8fca 0x1f5c3e042f185e6 0xf7a381c70305e7)) (q (w 0x2a3620f842107de 0x107a547c7e50f79 0x7ec1314a91870e 0x2a4e23d836484c7) (w 0x2a563df87e10de9 0x199a54bc3870841 0x39c0094a998fa6 0x27b41814a9b81d6))) (q (q (w 0x1f743484a9d8696 0x6d400286cf153f 0x2a8e31f86649543 0x1efa552c4f10cc9) (w 0x12e41604aa78fc2 0x1a8c3e986f50cca 0x1a043de87bf0d5a 0xb044d186648d47)) (q (w 0x1a8c31484bd0966 0xb744ad44b38d02 0x1a4c3488004897b 0x1a4e1d383908d23) (w 0x1072351c035083d 0x20e2349c4210d26 0x22b2356c2db05ba 0xd9c26747bd85ba))))) (q (q (q (q (w 0x268e17088188f7f 0x1c1a554c44506c9 0xb8455246ab8d56 0x158e0d78562954b) (w 0x2aae02e805f0bad 0x1082556c573057d 0x2a543144aaf87a2 0x185c1d5845c9563)) (q (w 0xb741a74ab38c2a 0x2a662c98a98956b 0x1c4a55bc5e50ba1 0x14bc43446a78d4e) (w 0x14ec4374ab98a5a 0xf4455ccab9121a 0x18f433a4abb93b6 0x1a041908a9c957b))) (q (q (w 0x1a9e35387b4953b 0xc6c33c4abf869e 0x179433a4ac18c7a 0x2a7613a8a9c9587) (w 0x2b1640c852f1059 0x2b1e468852f10c5 0x1892564c2750c55 0x225c0094acb8cba)) (q (w 0x2b3650d82c0912f 0x176455e4acf8696 0x14bc4304ad18c4a 0x18f433c4ad39172) (w 0x2b5e098850e95ab 0x2b6649e852f10e9 0x19d23d0c7b70f41 0xc0a56dc67b0562)))) (q (q (q (w 0x176433a4add84ea 0x1e763f0879c95bf 0x107a570c4a90925 0x18442fc4ae3888a) (w 0xc6c2ec867a95cb 0x1f043eb879e95cf 0x184a3e0c6250b82 0x17642e04ae98b4e)) (q (w 0x2bb62ec861295d7 0x1d2a577c2470c31 0x2bc638d874b8fba 0x1532398c7dd0e61) (w 0x22c5384af38892 0x1a044c64087810e 0x2bd63298678931b 0x1ec257bc9671181))) (q (q (w 0x1f5c3c34af99456 0x2bf61c2842095f7 0xd9257fc0570839 0x6742a74b0186f6) (w 0x2c161bd84189607 0x1532583c0b309a1 0x7041324b098756 0x185c0ff85b89617)) (q (w 0xe1c26b45b98c26 0xfbc1d38364961b 0x1992587c54d09aa 0x10442664b1189ce) (w 0x2b4656885c09627 0x19aa58ac1650a9d 0x2c662c88b178c7a 0xb5458dc5910ce1))))))) (q (q (q (q (q (q (w 0x2c7e15182ee963b 0x19ac33782010b6d 0x2c8e3d085c49643 0x106209cc4430271) (w 0x20740094b258892 0x1454f871a903b 0x9cc550471b86ba 0x6dc0094a9f84d2)) (q (w 0x2c9e22a8364836f 0x19ea505ca0b0369 0x14dc4014b298636 0x14dc45a4b2b900a) (w 0x14dc48a4b2d9166 0x1aac1814b2f924a 0x22d429888b69663 0x22cc29688b89667))) (q (q (w 0x2cde21c854a966b 0x13423dcc77b0f71 0xf2c2884b39890e 0x2cf6240850e9677) (w 0x19ba59fc3d10831 0xd3a100c66b0402 0x6d25a0c2c11436 0x17242fc469b8d36)) (q (w 0x19d431a83f10466 0x26742a34b438cf2 0x2d1e243850a968b 0x2d2629c80d302b1) (w 0x1b122c1c5830ac5 0x26943324b4b8fc2 0x269c2a349a58d06 0x2d3e52287e6969b)))) (q (q (q (w 0x1c6a5a8c6830a02 0x16325a9c3b10772 0x18d25aac3ab074e 0x280c1824b578abe) (w 0x19e411986749407 0x142c02f83dc96b3 0x28b40ae4b5b8a1e 0x8cc0e14b5d8582)) (q (w 0x19bc10086750556 0x1a2450c834a96bf 0x153c0cd845e9433 0x2d861b183610a9a) (w 0x2d8e2e382fd0c55 0x19825b2c4cb095d 0x161431a85910c7a 0x102c521854496cf))) (q (q (w 0x169430c4a43885a 0x131c518854a96d3 0x1d8e5a5876296d7 0x2d2e23784650e35) (w 0x1edc5b6c7eb0d05 0x18623c4c78916df 0x199c1238b718b22 0x2c9a5b9c2e9069e)) (q (w 0x41c2824b27889e 0x1dec4e64b75876e 0x26742a54b778ece 0x1bc217815b16f3) (w 0x2df6082815896f7 0x164c27889930ccd 0x34c2718a2896ff 0x11ec1ed4b819692))))) (q (q (q (q (w 0xe1426b4b8386ca 0x2bfe02f8afe970b 0x27fe28189ff0a8d 0x1cda5c3cb49103d) (w 0x141e0869f0e16 0x207c17486668e6f 0x2e2e2f585ce9713 0x1ee43bc4b8d878e)) (q (w 0x65459b89750ef3 0x18123dcc7fb0872 0x22da2cac595086a 0x5fc40f4b8f890e) (w 0xb04510875a9723 0x2e4e51682c09443 0x17a40e14b9582b2 0x80459082a3172f))) (q (q (w 0x35c40f4b998cde 0x1a142f288c09737 0x2de65bc8158973b 0x5625cfc42d0c09) (w 0x2e860718a299452 0x152a5d1c4290a95 0x1f941ae8773086e 0x1a0c5a687e30a32)) (q (w 0x1434f870b0e4a 0x21f445880e101b6 0x64440f44379176 0x1fb43ad4ba58ff6) (w 0x1b344c147ed8d06 0x1f9e3f38682974f 0x2ea64308ba7115d 0x146c5d5c32d1081)))) (q (q (q (w 0x21825d7c679175b 0x13c440f4bb19722 0x1c96392835c9767 0x207a07bc0f7103d) (w 0x139c40f4bb58326 0x2ee63278634976f 0xb3c2684bbb8abe 0x5fc5d44bbd8c72)) (q (w 0x5625dfc8610a6a 0x2efc40f4bc18d9a 0x164c3c48574977f 0x193c5de47899182) (w 0x8045cb8b20977b 0x2f0e4f5866e972f 0x2d45e18281172d 0xa06325863909a2))) (q (q (w 0x199a5cbc4230a99 0x23042c985751356 0x17943de89ab917a 0x15225e1c4cd06ce) (w 0x2ecc5e14bc58846 0x231432786350aaa 0x2f0e5de887f0502 0x23042c987850ae9)) (q (w 0x20c20e84230892 0x2d41b3801301e2 0x2f0c45c84d1099a 0x193c31a86390aaa) (w 0x21fc5de8281118a 0x19aa140c8bd0bb2 0x192c59087858c1a 0x2efa5dec3910832)))))) (q (q (q (q (q (w 0x2efe43080e30512 0x1dc3fd81831351 0x2efe2118861177e 0x70c02182f10405) (w 0xa0c2f4860d0c22 0x20c03e801308c2 0x21fc45681df177e 0x10e543853d116a)) (q (w 0x1fec0c184371751 0x114040807710c2 0x10c14382850026 0x125c1b1887f0c72) (w 0x2a1c32788b507fa 0x2ef41c884190842 0x2065b787b48087 0x23042c981df8c0a))) (q (q (w 0x231402188b9164a 0xe4420c8423177a 0x22f42ec82811666 0x138c40f4043916e) (w 0x192c5cc86388503 0x1dec3ad428590fe 0x84e1098288886f 0x17943adc7891179)) (q (w 0x14cc32786350aaa 0x22d414288c506de 0x10c459838f099a 0x1fba021c8bd116e) (w 0x1a0c18382858d56 0x10e28580428f13 0x2182592c9b91181 0x17245dc4b6f8672)))) (q (q (q (w 0x1bf2021c0431733 0xb043f786fd8e32 0xd42684ba98d06 0x64c5a64035899a) (w 0x10740188418977b 0x2efe4d385448063 0x10825e1c2811169 0x2c341c38bc7805a)) (q (w 0x1fbc08b8b309793 0xa2c19e868310c2 0xc6c18482a5115e 0x2cc6133887f0cf2) (w 0x10c32786390012 0x22dc02180351666 0x1512021cb990a16 0x8523bcc6050ef2))) (q (q (w 0x2eec0214317862e 0x157c2f28b208087 0x2e74462864b0c6a 0xe3c26640438086) (w 0xc41c84b99806a 0x26740ad4bbb8832 0x45c21c81830a92 0x20c03b88610ff6)) (q (w 0x107401880690026 0x2676457852910fe 0x8525e5c2ed0ce1 0x21825e6c0590426) (w 0xc5a5e7c841032e 0x17ac1b2431780ba 0x2c82021c04317a3 0x2f561b28bd38952))))) (q (q (q (q (w 0x13025ebc0430bd6 0x10b41b7860515f2 0x3dc2a54af98d16 0x1d643bb8667098a) (w 0x18143da87b70fb2 0x22cc5dd84230eef 0x11f445a8a8715f2 0x23142c985eb06ca)) (q (w 0x1764460868b17ae 0x14a445e804308c6 0x10a3ecc5e51172 0xa643224bd397a6) (w 0xd9c2ae89ad1356 0x1dc420f87810f9a 0xd743fd872300f6 0x108c21a84390866))) (q (q (w 0x22f445d887d1162 0x4c3bb88c10d16 0x164c57c88b307aa 0x1a2c5e988c5150e) (w 0x16f430d887f1182 0x125c29484630bb2 0xd9423e88b5090a 0x179445e804307e2)) (q (w 0x5623bbc8b90fb2 0x12045e847d981c6 0x10c3bb89ab916e 0x26b61fa854c8eef) (w 0x130257cc47d06ca 0x1e142a647ed8fda 0x2f5c2f383650952 0x207a5e9c7770086)))) (q (q (q (w 0x15343bb4bd785d2 0x164c21181de97b3 0x2ccc5ec85d91182 0x17ac1b2848108fa) (w 0x2f4c4628b9d0086 0x2edc26041df917a 0x1a0c3f487d70eae 0x22d457988b306de)) (q (w 0xd94240847d1666 0x23145ce81df0bce 0x10c231877717a6 0x1dc43e641df917a) (w 0x1d5e1ae86450e46 0x19c23bbc5930ae9 0x2f4e2d6858703ea 0x2d7e3248b5f0cf1))) (q (q (w 0x17bc2eb83170a21 0x157c240836507e2 0x17be43f8b5e862f 0x2efa38fc71f06b9) (w 0x84c1454bbf885a 0xf541c64bd983a2 0x16142c380370026 0x6f411585bb0bae)) (q (w 0x9fc1c481da97b7 0x16ec0e185850b0e 0x161c1c48bd884ff 0x2f660df855f0b0a) (w 0x1f9421187730a89 0x13041098753133a 0x7e42c783670712 0x230443f827f17b2)))))))) (q (q (q (q (q (q (q (w 0x84e2af85d70a52 0x16142c380370719 0x1de45eec591133b 0x163a3bcc8b3085a) (w 0x4c0e98bdf8712 0x9fc1098be187aa 0x230423185d90ef2 0x18dc54388b50a52)) (q (w 0x121423e8bdb0952 0x157c2f7804317a2 0x152a109c87f03be 0x108c0a3877302e2) (w 0x107402e80550fca 0x13045e680130ea6 0x7e42c783670712 0x2f842af85d717b2))) (q (q (w 0x130213fc55f04fe 0x1ed41b387b70eb2 0x16ec0fc86050b1e 0x22cc216899d0b22) (w 0x84c28d884104fe 0x22d4543863717b6 0x121423e84ab0952 0x118c2ec887f17a2)) (q (w 0x23040ef855f0086 0x163a109c5290bde 0x2f7213fc585137e 0x18f400986610062) (w 0xc5c288863700ba 0x175c1fa848d090e 0x157c240836507e2 0x13043a987e50fa6)))) (q (q (q (w 0x121c45a8a870a56 0x118c43f8213116e 0x9fc1b388c50086 0x84e0ef855f0bde) (w 0x18da18bcaf90085 0x2f4424284a91662 0xc5c27b8b330086 0x77c2af82131172)) (q (w 0x19aa021c0431356 0xbc20f41df8b4a 0x10e2f280428427 0x10c5ce8b5f1189) (w 0x192433a404390fe 0x21fc54d8bb0862f 0x1d6602183168ea7 0x22dc3bcc3cb0a15))) (q (q (w 0x26ae09c854c8f6b 0x4e44dfc3c71775 0x45c2824a9b86ca 0x1e1c4b9857496bf) (w 0x2e7634187e90fae 0x18d2391c72306b9 0x15d45d8c63d0aaa 0x1f5c3e987871332)) (q (w 0x1a143f187e90fca 0x1fa634286830b26 0x26dc3334bcd918a 0x173c2aa8b9c936f) (w 0x14a41b28043078e 0x1fa445e4b9d9172 0x2e623f4c8c10a52 0x23142c98685173a))))) (q (q (q (q (w 0x2e7645e88c10eb2 0x107418580510429 0x10f42e98a8907f6 0x2e7433d8b99078e) (w 0x1461b2804310fe 0xf1c5dd84410f71 0x1fa21fdc8bd0d0a 0x2a1c1fd88b306de)) (q (w 0x22dc46288c1117a 0xfee3bc8b33116a 0x22d44628bb71799 0x22e454d88b306de) (w 0x14445a8b3307f6 0xd9445e8779116e 0x1782028c8c10eb2 0x1f5433043fb8446))) (q (q (w 0x1f565de881e8f73 0x15d42bd81e90b45 0x2a6e22785b88fd3 0xcf43de81950695) (w 0x1c1c182811710c2 0x1fbc3f287190e1a 0xc6c45786830fc6 0x1fec102830b0d0e)) (q (w 0x174c45c8b350cf6 0x10fc1f78b2708a6 0x10c18b88c50b72 0x22ba028c05106ca) (w 0xc2e08b81071756 0x1ed2383caf106b9 0x22b2028c36500a2 0x1d9a3dac8af066a)))) (q (q (q (w 0x2dbc45747678ef6 0xa16142868295e3 0x22f25b7c0e30581 0x193c0284b25964a) (w 0x2e76021867480a3 0x434578405180a2 0xa141814af1820e 0x173c03083da850b)) (q (w 0x297c3c34bbd8ba2 0x297e32786748f0f 0x2d3e3418b4f0a05 0x101a5cdcb9b1159) (w 0xdbc4b54bcd86de 0xc3c114821497a3 0x18ec2e780610cf6 0x10c0288a410abe))) (q (q (w 0x1644330405190fe 0xc3e462899d150e 0x184a43fc3850999 0x1bc5414bd98b4a) (w 0x2f86037815a97b7 0x1f8c3f287b112e9 0x153421184510d06 0xd9c20647e38a66)) (q (w 0x3243db84d50e7e 0x1bc3418a830fd6 0x1ede18288ae8e7f 0x1f960378a5102b5) (w 0x1fae18b86851189 0x2946211844b12e9 0xa322b0c1af0ac1 0x6a40ed428d835a)))))) (q (q (q (q (q (w 0x15960d7856483b7 0x85a10ac1ab0429 0x6a40ee42178356 0xa2e0d6828a83bb) (w 0x21a4f5c1ad13d5 0x68c10640838106 0x8363428998810f 0x19122cfc5690b3d)) (q (w 0x1a3c4cb46458ada 0xde61a88378932f 0xf021e1c3530785 0xd4c1df43c186a6) (w 0x16862b485a0877f 0x191a2d1c5690b45 0x69413e46478ada 0x9ee0d2827a84fb))) (q (q (w 0x178a0e5c1a10395 0xd5423c45e38ad6 0x11d61aa847488f3 0x82a23bc35508ed) (w 0x6840e6420b8346 0xdde1a88376839b 0x156a1bac35106e9 0x69c2ac455b834e)) (q (w 0x15760d3855c8ab3 0x28e24ccc52f1385 0x1a1c55249c3942a 0x260e29a8982942b) (w 0x275a552c68b166d 0x1a2c52149d78a5e 0x1cde1a987369487 0x2d4a59bc52b16d5)))) (q (q (q (w 0x14ec5bd4b5386a6 0x2dee2978b8096d7 0x2de25a5c3551695 0x14a44ff4b798a5e) (w 0x1f9629d87e493ff 0x27825bfc68716fd 0x1a7400249e18d12 0x1a7e34f80048d3b)) (q (w 0x1234ac6950009 0x1a6400246978d2e 0x1a6636781b4800b 0x6d2367c6d10369) (w 0x1b540da46d18da6 0x6d636b81b48da7 0xd72150c6f10541 0x1c841ae46d58e3a))) (q (q (w 0xe9639783a486bb 0xa82341c7ef0d05 0x1f5c1d242a18fc2 0x1aee3bd86ba874b) (w 0x1dfa35ec7190d79 0x1f7439346d78fba 0x1b6e3ee86da8de3 0x1cca371c7dd0dc5)) (q (w 0x1f7c34a47198fbe 0x1b3e3ef86ce8d2b 0x1e4a36ac7df0da9 0x1f4434b471d8fa2) (w 0x1b463e886d08d2f 0x1b7a38fc7d10e3d 0x1ebc3ca46df8f5e 0x163d780048e43))))) (q (q (q (q (w 0xd72369c7af0da5 0x1dc4360435d8f5e 0x1c9e3b8872a8d83 0x1a72395c7710e9d) (w 0x1dc4391469d8ee2 0x1a7e385869e8e47 0x4a0d4c1a90025 0x6bc00941bb8376)) (q (w 0x6ae0d58012835f 0x4a0d6c1ad0025 0x217c00941b98372 0x1cbe44d80128e17) (w 0x4a399c8a70025 0x20fc009474f9146 0x1dee45580128ee3 0x4a3bfc89f0025))) (q (q (w 0x2c0e140138ff2 0x3e00781c28017 0x156a008c0110385 0xd5c2ac41c386ae) (w 0x156e1ab855c8ab3 0x15620e1c5670385 0x159c2ad45598ace 0x15760fc89e68ab7)) (q (w 0x2b923c9ca131385 0x14e43ec479587ea 0x1f462968a428f5f 0x2daa3ebc68512e9) (w 0x5fc5bd47d98306 0xd9425486748fbb 0x15323efc04300a2 0x18b42e787e187de)))) (q (q (q (w 0x139426d87228fdf 0x22b2272c4c109b7 0x10c3f747f985a6 0x29c23efc0510fbe) (w 0x2e723f7c41d00b2 0xd9c20c47df8fbe 0x217e3168674907f 0x2f3244dc6891189)) (q (w 0x2b7c302489f876e 0x23045ea88c50b26 0x229e38083029147 0x108c224889f1165) (w 0x25d62b086349157 0x270e1b2864f0fbe 0x228a4f3c3430cc5 0x2db44fc8a851156))) (q (q (w 0x22d425487df117e 0x108c45e836508fa 0x22ae3c286749147 0x228c34488c517aa) (w 0x2ccc25488b70a9a 0x228e1b289c308fa 0xd9445184811771 0x6b2451c7df0ac2)) (q (w 0xd2a4e1c00f0016 0x2f431b4a138642 0x17c433a4a438922 0x124457c867495cb) (w 0x18d431b8363017a 0x2be645187df0ac2 0x10f446087e31165 0x22f4462854d089e))))))) (q (q (q (q (q (q (w 0x17c42dc47e39146 0x1f8e3f188b696d7 0x2dee2cb85991415 0x1f8e57c86490fc5) (w 0x18225c0c9a10e19 0x1712040c9670102 0x1a9c30442fb85f6 0xcf44564b9d869a)) (q (w 0x34c06b8bcd90c2 0x17c454d4bd5898a 0x228c46286851182 0x1a743774a9b8c92) (w 0x2be454d87e28ddf 0xf261e48a708fc7 0x144254dc7e10a15 0x1f944304af9879a))) (q (q (w 0x22cc07f836f02c6 0xfbc21e87fb0a22 0x15340b8842308a2 0x121c45a88bd0a9e) (w 0x1f8e45187e31536 0xfd422787eb1181 0x228e45386c48fd7 0x18ea453c1070f5d)) (q (w 0x56a54dc6370952 0x18225f1c40f149e 0x56c4304be584a6 0x2fa602d83de97cf) (w 0x82a5f5c41f0832 0x2bac33a4bed8232 0xedc2aa8b6d0f42 0xff45ad88b70c9e)))) (q (q (q (w 0x2bae3ef8365117e 0x18e425780af1661 0x4fc09a4b3186ca 0x11241458551067a) (w 0x2e433c8b43054a 0x142c2878a630626 0x22cc31c8b31116e 0x2ee41b2864f15d6)) (q (w 0x2fb4348431386ca 0xfb43918a350dce 0x1241b88369043e 0x17042e385010a0e) (w 0x1e843b3840b080e 0x22ec5b689cd13f2 0x2bae1db887d1162 0x19e4598c2330bf1))) (q (q (w 0x2f3a5f6c6751773 0x11c34e81090222 0x101c283878106e2 0x27e43b381c30816) (w 0x22c45b689cd15d6 0x186c45983b710fa 0x22d424b856f117e 0x4262a7854d0846)) (q (w 0x22dc0848af317d9 0x118c240847d0952 0x1f7c3f183650626 0x11f45ad88b68213) (w 0xc4e4598b2d0a66 0x2ccc52e81630a1d 0x11f45994bcf90fe 0x2f3c2a74bef8902))))) (q (q (q (q (w 0x4241898bef179f 0x4261b287e30fbe 0x108c22589670c11 0x2fbe1b3827e8627) (w 0x1c6a5f8c64b03bd 0x17025f9c37106d2 0x118c5c24bf58aaa 0x2fe65c0834e97ef)) (q (w 0x2fee40f896705d2 0x15425eec55517b9 0x28344594bfd8336 0x1d425ffc3af076e) (w 0x2c5384c018d3e 0x25fa601c00f0022 0xc6c2a7817112ce 0xfd4227867b1182))) (q (q (w 0x30162a6810908a2 0x1702603c1071691 0x2bdc4bf4c098f3a 0x30361f8867a9817) (w 0x303e07480ef14e1 0x2302608c38b14e1 0x118c2874c138c26 0x22ba60bc0ff182b)) (q (w 0xfbc2854c19866a 0x30763668b489837 0x20c073848b09ad 0x218421e8385083e) (w 0x2ccc29985351166 0x121c59640e7916e 0x307e1f7843d0a16 0x1074285848d0105)))) (q (q (q (w 0x308652e8b2d078a 0x29c4075838b09ad 0xf341e28a610256 0x3084243850f0a16) (w 0x42460280e7183e 0x1f7c5f640e78fc6 0x226a084c3650c9e 0x39c1b2810917e2)) (q (w 0x11242a841098fc6 0x2fc634680e68fbf 0x2fc446085a51479 0x1fac3f18689118a) (w 0x2d4a073c0e70212 0xd9c203410988e6 0x1fae38b834a8fc7 0x34c28187550989))) (q (q (w 0xd2a51ec46d09ce 0x1d9c3c54bf197ae 0x30165c0834a8f17 0x16c0038391083d) (w 0x30865dd83df183f 0x34c26286cb069d 0x207c43084e705d2 0x5c40cd819712ce)) (q (w 0x1e041b384e48d97 0x18942aa855904fe 0x1f9c4e68aa7086e 0x41c51e44e58ade) (w 0x28f60cc8861103e 0xd3c1908c190f79 0x259c3b48717069a 0x5c451e8af10a06)))))) (q (q (q (q (q (w 0x230423686cb1082 0x30723b4c0e71186 0x664430881f020e 0x1eba51ec17108be) (w 0x22b43de8861130e 0x5c419a833912ce 0x3840358736930f 0x30665be815b01b6)) (q (w 0x141c60c82751799 0x1b0c37f87610606 0x259c190834d0e1a 0x1fec5788987115e) (w 0x147c51e83fd0896 0x5c436588410ed2 0x230443e854d0a9e 0x39c461846d0b7a))) (q (q (w 0x210425681488ed3 0x3fc18581070cf2 0x1da63b488c4895b 0xc6c4c3c4a90cf1) (w 0x1c34064834b09a2 0x41c4d082e91782 0x21040cc8861103e 0x15341b28b6108be)) (q (w 0x2e525e6c54f02e2 0x5644304b9584ea 0x2f342258bfa9833 0x23142a6854f02e2) (w 0x1da63b488b51182 0x302a5fdc38504fd 0x112c1898c0b95ce 0x11b43658841147a)))) (q (q (q (w 0x26843d881711182 0x1352365c0e71186 0x2fec45e4a3d8192 0x22d45e6844b0fae) (w 0x23042a684230d96 0x153c4d087b10aca 0x1b2e0738769118a 0x1ec41a68ae70625)) (q (w 0x112c4b389a10e1a 0x288613a8a208ed3 0x2b9e20580470a0d 0x15545e6c63d0c49) (w 0x308e391879697f7 0x2f763128bdd0cc1 0x309633c831b1809 0x1992613c5e51779))) (q (q (w 0x1c5c3e9834b1582 0x2f54614c75d1456 0x11b45db881f05d2 0xec46114bd582e2) (w 0x27e433184090b3e 0x93c36386c91312 0x21840378a6f02ba 0xd9c064856f162a)) (q (w 0x22ec26684d11732 0x17ec1b284971162 0x1fec2118af31166 0x672615c54d08b6) (w 0x12bc33c8b15028a 0x5c42688c2b0c7a 0x153422d881f05d2 0x39c4618bd5116a))))) (q (q (q (q (w 0x1bc0ae414586ca 0x1ae458a86c310c2 0x22cc26880c901fa 0x153422d87fb15e6) (w 0x1b3c3c8859e9857 0x30be2548c24985b 0x207c1748171028a 0x30bc615414586ca)) (q (w 0xba40a2803b09e6 0x153422d87fb103e 0x230c1b28bd5116a 0x309201dc17101ce) (w 0x153a0a2c81f05d2 0xee46286cb0076 0x29c2279c05b14e1 0x1b2e26880350166))) (q (q (w 0x2f56285850f00be 0x30ae1b28c2588f6 0x143c2318c290989 0x34c1748c1d01fe) (w 0x117c0cc8861103e 0x30ac45a8bb702e2 0x23025dbc54f0a9a 0x15345db81710ed2)) (q (w 0xc453847698a9e 0x23125dbc50915fe 0x1da601d88b70ed2 0x19ec60ec13f0339) (w 0x116c2a781630bca 0x2bcc2878b5b0a9a 0x30a425481449853 0x1da42a7817106ca)))) (q (q (q (w 0xee01d88b7118a 0x29444b382e9157d 0x15340b88199103e 0x230429a88610a9e) (w 0x51629988b315e6 0x22f41c28b1509a9 0x14cc4598b33028a 0x51645b853510c2)) (q (w 0x22f23b4cc251659 0x1c4c5428a51179e 0x1fec40f82e9131a 0x1da4579844b1182) (w 0x15342a78171028a 0x2a1456f83128ed3 0x2304174898d0e26 0x664579881f0ff6))) (q (q (w 0x12a423d8a5d165a 0x153c2a681710ed2 0x23141b2803b028a 0x4b40958a708077) (w 0xc4e1558c02828b 0x19bc33a86790bda 0xec3b4c6530402 0x1e145984a5186ca)) (q (w 0x153432986750cf2 0xee52883650076 0x294634f872d06ed 0x143a55fc65317d9) (w 0x3fc2884adf81fe 0x30a63298674979f 0x118c615c3af0a15 0x1d042648407185f))))))))) (q (q (q (q (q (q (q (q (w 0x30c650789cd144a 0x182a619c46309a1 0x19ea353c34f0d4e 0xac432c4c358562) (w 0x30e61798764986f 0x262433085910c25 0x26245ee47658eca 0x2f765928a0f05e6)) (q (w 0x19ea3b2c7650a01 0x2cc261bc675186e 0x193c33a86790086 0x2d2a598c8c306ca) (w 0x25ac20583710092 0x22ec1db8aeb0b8e 0x1f9c3ce842d10fa 0xc3a575c9cd0e82))) (q (q (w 0x70c57588bf0abe 0x166c28b87230f02 0x26244fb86610a8a 0x22ec45a8a0f139a) (w 0x10b446188c51162 0xde261dc56f1166 0x166c00f86d50e52 0x1d04330896b0816)) (q (w 0x10b450789cd1312 0x230445888bb0a2e 0x2314592856f07c2 0x30f645b83b70962) (w 0x1d441bc835b08ed 0x11c055869f0e5a 0x25ac2808505003e 0x1f443b987390ec2)))) (q (q (q (w 0x22c41db8c3d0a8a 0x2cc4460842d10fa 0x2314592856f116e 0xf3c60847d18962) (w 0x157c24585cf04fe 0x1f4445f804300a2 0x230c4628b251876 0x22dc59883e11182)) (q (w 0x1a420547d19166 0x91c57b83b70136 0x17ac1fa8609117e 0x1ec433a85d907f2) (w 0x10b44e689a10e82 0x118c266409b9182 0x30ee28083671823 0x18f404d4c3d92d6))) (q (q (w 0x22dc4598b310fa2 0x114c5d2834c8137 0x1f4630a8613048e 0x1c5c2f8867b0636) (w 0xdb42604b318d06 0x1b5c23187230386 0xb9434c8635036a 0x17142e082070aaa)) (q (w 0x19d45d785d9115e 0x21f445888bb0a32 0x15bc2cf4ba59186 0x1b5431a87910ac2) (w 0x14041ce842508c6 0x125c3278ba50a8a 0x16440f88b3106ca 0x29143ce89f70cc2))))) (q (q (q (q (w 0x27344d28a251312 0x22fc1db8a0f0fce 0x22dc45988b11176 0x1742598c5fb1186) (w 0x18b45d68331042a 0x146c33a867b1082 0xebc1f78764974b 0x144021885e8ecb)) (q (w 0xf3c5d2876490bf 0x118c42f8bbd0b9e 0x2314598804300a2 0xf3e45a88c3116e) (w 0xc0c260811917e5 0x2a6c31a826708c6 0x17041b282090aaa 0x17c4457831b0b8a))) (q (q (w 0x19d45d786790bb2 0x22c445d85190946 0x1d961db863d10fa 0x217e2e0821f0bc5) (w 0x15543d48b318b8e 0x10a421286350e3e 0x14042a2846308ca 0x29143ce89f70eca)) (q (w 0x1f9c4e686ab144a 0x22ec1db8683141e 0x119631e85fb1162 0x18f42328ac3117d) (w 0x22dc45988b5079e 0x2f5c4d243cf9186 0x1fec4fb89b08ecb 0x184c3e884530e2a)))) (q (q (q (w 0x300c2d486130846 0x19ec328831b0662 0x146c42085f10cea 0x64c17487ea8e2b) (w 0x15542e0881f0f4a 0x19e431a85d90636 0xd94327847d0cea 0x30ec20347a58e2a)) (q (w 0x15143b987390ec2 0x16a41168c028e73 0x1ce421186130c2e 0x1c1c23b47398cee) (w 0x2ac21484250e0f 0x27dc28085050a8a 0x17642e087a30ece 0x26c63b288c48fa3))) (q (q (w 0xedc23e87a512e9 0x2b0c2f888bf06ca 0xa9439c49758cea 0x15841db87d10cee) (w 0x18d431c88bf0aaa 0xd9424b847d00a2 0x26c431e897515ca 0x22ec04d83cf0962)) (q (w 0x22dc45988c51162 0x2eb433d409b9186 0x1ce655e8bdc879f 0x134051c0a30d3d) (w 0x1f461db85c50a0e 0x2945a98ae70d3d 0x17643e885590c56 0x1c8c39287810e72)))))) (q (q (q (q (q (w 0xda41b885190a2e 0x1304262854506de 0x29143ce874113ee 0x1f9c4e68a2505e6) (w 0x22ec460842d141e 0x11b4459887d1162 0x1f443924739916a 0x14041b483710a32)) (q (w 0x29143ce84c1098a 0xedc50787e7144a 0x17941b288bf092e 0x22c445d85d90be2) (w 0x2af43b247d190fa 0x231423687d10ecb 0x2d423e8c8b91166 0xffc2a24975876e))) (q (q (w 0x29144fb84c10a02 0x283c3f389cd144a 0x22d43e887389363 0xde239cc8c51172) (w 0x102c4b587d1803e 0x86c1824ae7885a 0x19e40da88af0636 0x22ec31e8641175e)) (q (w 0x13e43124b5190fa 0xedc27e855916a2 0x1c8c394878115ce 0x164c2ce859b0daa) (w 0x22c445d86050c12 0x1aac21685170a32 0x1d0450782f30d06 0x2d464d087b1139a)))) (q (q (q (w 0x23145a885d90ec9 0x7142c34ba58962 0x9d433389e50b22 0xce445687bd115e) (w 0x1c6a5d6c861067a 0x10a40248bdd80e6 0x16141b38407081e 0x11cc30e86610b22)) (q (w 0x22f45d684ad0a0e 0x17042e283650aae 0x22c445d85d90be2 0x16f42b283b710fa) (w 0x1d9446244ad8c36 0x179425688be8ecb 0x29143ce87410eca 0x1f9c4e686fd1312))) (q (q (w 0x14644628683141e 0x22e45d288c10a2e 0x167a256c7391166 0x2694330873983e2) (w 0x283c4c485570c3a 0x1c7c3c887a91662 0xedc4ba84690daa 0x2e223b2c7e70f3a)) (q (w 0x22fc2f286130b22 0x108c21484250eca 0x27344c489f70a8a 0x230445888bb141e) (w 0x22b23b2c8c5177e 0x2e9619e88af04ea 0x22cc45c84ad0ec9 0x1d962ab85c0895b))))) (q (q (q (q (w 0x26a4d8c46d1361 0x26e45b88b9095a 0x231433d831b17e1 0x101c2ab87d0895b) (w 0x22fc1db85c10816 0x17645a888c10bca 0x1c5c3ce8741095a 0x231434187e7139a)) (q (w 0x150429f86d50e52 0x13b445888bb0a32 0x12b646284e909c2 0x11c00f869f0e59) (w 0x25ac2058ae708e6 0x2d4621685010a0a 0x18125d6c30b0cf5 0x1704573896b0ae2))) (q (q (w 0x26843ce87410f62 0x26a5f8c7e7139a 0x26e46288b91766 0x151a5f9c6a10f59) (w 0x97c6014c3b8326 0x2d8c2834c3f84c2 0x101c39487d09883 0x13b429f86d50816)) (q (w 0x31160c9834a9887 0x310a623cbb3177d 0x18944d2846d09f2 0x6d42ac864105ca) (w 0x166c12587230f02 0x181430485930b3a 0xbcc4e68741085a 0x14645b68a85141e)))) (q (q (q (w 0xff404d4c438a2e 0x152a624c4f70a7a 0x2312625c1711766 0x12b62568c47988e) (w 0x186c61b85d91885 0x27dc6258c4906c2 0x2314623842d139a 0x310e45d88b110fa)) (q (w 0x182c32081e30369 0x164c2ab820d0aee 0x10b45f88ae70bba 0x2a14507898915f6) (w 0x11c0514ae796da 0x2b9c23684c50a0e 0xedc4b5840b003e 0x1c9439484ad1886))) (q (q (w 0x146428b86d50e46 0x312c6248393188e 0x1d0421b876713ee 0x22c445d842d139a) (w 0x1252051c8c510fa 0x12b626a84cd016e 0xe04573c5a70b09 0x310e5d988c497e3)) (q (w 0x12b2576c59115d9 0x2dca623c3610702 0x207c0c9854b0846 0x262446289cd13ee) (w 0x23043418a0f0e2e 0x1612051cc430146 0x31362af8c498702 0x2fc2627c3b7117d))))))) (q (q (q (q (q (q (w 0xe9c3094c518abe 0xeac30a4c538752 0x31440214c558c2e 0x102c3e8840698a3) (w 0x315e62187d48fa3 0xdc4263801b081d 0x316e4c888be98b3 0x10a62ec55f0b9d)) (q (w 0x1f441db88bf189a 0x16442cd86d50e52 0x22c445d85d90c0a 0x25aa626c8bd0962) (w 0x2ef41d7835f17de 0x313c1fe855f0b9e 0x231445e8c4d0fa2 0x230421684b109ee))) (q (q (w 0x22c445d86d50e52 0x199c14c864497df 0x2fbc2c9820d189b 0x26c1c9835d0f96) (w 0x1d044fb8a851896 0x283c4e68b6d1312 0x22c445d88c1085a 0x13dc29e88c507fa)) (q (w 0x230c62b85170a32 0x18d204dcc430146 0x2fc43d24bef88fa 0x22fc1db85c10aaa) (w 0x16323d2c5d918a2 0x1ef41c08c4b83a2 0x300c4d283650b52 0xcc4197863d0c9e)))) (q (q (q (w 0x1e743d2867b0cea 0x1c5428d88410fce 0x310c05188c3118a 0x2fba3d2cc570136) (w 0x31343304bef8c9e 0x191414e834a989b 0x2f5c3418717134a 0x31342b884070a86)) (q (w 0xd941c9835d0f96 0x15841db85c117de 0x17642f285f1117e 0x146446188b11176) (w 0x1e7450789890a2e 0x22f44e687410fce 0x26945eb88c4989f 0x1e9462786750c7a))) (q (q (w 0x28c62b88c50136 0x13e44b5409b9886 0x2bac62d47a58982 0x1e0446188bd0386) (w 0xdbc45888bb0e46 0xd743e58c4d0b22 0x1d043d2836706d2 0x283c4e68a251312)) (q (w 0x145c28c88b11176 0xe4c232830e95d7 0x15540e187810e46 0x179445f83b70b82) (w 0xff445888bb0bb2 0x22f446185170a32 0x26c45a8aeb1182 0x23140518c571886))))) (q (q (q (q (w 0x1f9c3ce8a0f1312 0x1ef46298c4a861f 0x300c4d283650b52 0xcc4197863d0c9e) (w 0x2104187867b0cea 0x22f446187150a36 0x26c45a8aeb1182 0x23140518c571886)) (q (w 0x17942e288be861f 0xc6c3db44658bb2 0x124232867b079e 0x101c20784291696) (w 0x130427c84fb18b2 0x1aac512879d0e82 0x1a0c50787e7139a 0x2bac460830f06de))) (q (q (w 0x21f445d809b116a 0x28c62b8519118a 0x2ed42a5409b9886 0xc3e32886368147) (w 0x1ede2f285f116b5 0xae40e54aeb87fa 0x15e433381e7002e 0x10a42cb83a5081a)) (q (w 0x22c445d86df06ba 0x22da0f3c98915f6 0x2894260846315d6 0x101a15cc36f141e) (w 0x11721d2c3e907ca 0xd8c3098615187e 0x19842c88c3706c2 0x19ec33a863d0562)))) (q (q (q (w 0x6c34f46df918a 0x2bae20684070096 0x11e45ebc61b0dbd 0xae41d281e70e9a) (w 0x1304263849b014e 0x273451289890e82 0x23141fe836f141e 0x2a1c45a809b0a7a)) (q (w 0x7c432289a483cf 0x1f34626859f0362 0x262436a87230f22 0x2fd42c241b1941e) (w 0x13042d3836707fe 0x6c424b849b06ca 0x22f42fd88b11176 0x1f9c3ce8a0f144a))) (q (q (w 0xc9417381b48573 0x300c1a6834f051e 0x21f445d824704c2 0xc0430f85c2864b) (w 0xd3417382550436 0x19e418d8329115e 0x19843338c030c7a 0xc9430c85910b52)) (q (w 0x1c8c374876d0a4a 0x22c445d86d50e3e 0x1612192c7fb0bf6 0xd9426085a706ce) (w 0x159419284970936 0x17c445f82b90c36 0x1c5c45e85f30bca 0x262451286830d56)))))) (q (q (q (q (q (w 0x17643f3879d141e 0x109421785430846 0x22d404d88c50852 0x2baa15cc1e7150e) (w 0xda426084c708e2 0x14943b6876f0e3e 0x27344fb80a2864b 0x1f242c88c4c8147)) (q (w 0x22f40e186d70b0a 0x48c0b745438aaa 0x1d422cfc15310c2 0x131c053847915d6) (w 0x30ac2e0461f8982 0x118c5b3855f117e 0x1f9c3ce8a0f1312 0x2fd61b388c3116e))) (q (q (w 0x28e54382b90145 0xae621483690c3d 0x3240b880690b3d 0x17ec45d81b08b3f) (w 0x28944e687410572 0x6c6458887d141e 0x167c2a18bf50989 0x21042a5840b06ce)) (q (w 0xfb41f483e5074a 0x22f445b81b10a46 0x1d045078989144a 0xff45eb89cd13ee) (w 0x22d404d853d118a 0x283c4c481e7150e 0x7cc60141b18146 0x1854198832f0b1a)))) (q (q (q (w 0x198433d83670b22 0x126c25188410982 0x262405181b10a42 0x22d44628a0f144a) (w 0x28e0f388bd150e 0x6c609383d70a21 0x79e1b2848100a1 0x1ce633087390cc9)) (q (w 0x18225ebc6d50f22 0x2fd61f68347868e 0x22c445d818d064a 0xc9261fc42d10fa) (w 0x21f445888bb031a 0x312e1978c02864b 0x18f455e86790bda 0xb04456858d03a2))) (q (q (w 0xd9c2cf84c50c42 0xf941d288410816 0x199c2c883250a46 0x1bf445b8c3f134a) (w 0x283c4c48a250d06 0x152c5b68a850e82 0x313e21689cd13ee 0x164426280f70ccd)) (q (w 0xd9c5b3858508c6 0x313c461861f0abe 0x2624512887d1162 0x27dc2a58741141e) (w 0x28c460842d139a 0x26c46288b5150e 0x167c30e84c481ef 0xf94420840b0b82))))) (q (q (q (q (w 0x2694192852307da 0x283c51288b7187e 0x2a143a087e70f3a 0x27344fb854b16da) (w 0x1db42924325885a 0x150c2e04b678e3e 0x6345b383ed07ca 0x187c1b388b11176)) (q (w 0x3dc45f83250572 0x289443e88b1117a 0x1f9c3ce8a0f1312 0x27344fb854b0e82) (w 0x2a1c05188c1085a 0x3de04d88c5116a 0x1d6c260861d0c3d 0x3dc2b7836f041a))) (q (q (w 0x26c462887d1162 0x28942168a87116a 0x27343a08a0f1312 0x144207bc0a31182) (w 0x265c0ec8861028a 0x102c1d7858d0f7a 0x19841b3859f0b22 0x13042628b25134a)) (q (w 0x148424d84a31082 0x1d044fb854b01ee 0x283c4e68a251312 0x2a1c05188c1085a) (w 0x26c45b88c5116a 0x189405684748147 0xf2c2e740ad8c4e 0x12c1e140f78bce)))) (q (q (q (w 0x262106c40d080e 0x2e442a5409987e6 0xe0c01f80388573 0x21840a280eb00f2) (w 0x1fec2bd815b038a 0x152c21783ff0802 0xebc28880ff176a 0x2fc445e85570b82)) (q (w 0x15945ad847b06ca 0x17642f285f1117e 0x28c29e83fd0dbe 0x262457d8683138e) (w 0x27dc3f3879d141e 0x186c04d88b7139a 0x6345fa8b66807f 0x22ec4d286610b36))) (q (q (w 0x2a1450789891162 0x27344fb854b16da 0x164c39387d080f3 0x2d9c1f2824b036a) (w 0x18242ce859b031a 0x190455e85d90c0a 0x21f445888bb00f2 0x152c5b68a850e82)) (q (w 0x1e64e689f7085a 0x2a8c61b85d9068d 0x10b42a58079092e 0x231430d803f1182) (w 0x283c4c480a30962 0x2db454289cd13ee 0x121c5ea403f8136 0xfc45b88c300f3)))))))) (q (q (q (q (q (q (q (w 0x29c201fc09b0146 0xfb41fd409b8912 0x164c051c6050c16 0xfb41f285c0864b) (w 0x23145d9803e868f 0xf0e38e87a8807f 0x1f521f9c6a10f31 0xe04266403f807e)) (q (w 0x164462443fb80a2 0x17642f5860506ca 0x30ac4b543ff8b9e 0xfa2a1c4cd06ce) (w 0x175a01fc8c51766 0x161a2cdc51100ba 0x19ea2cec58f0752 0x1c438d459f861a))) (q (q (w 0x187e1c584d48c3b 0x124a36fc70d069d 0x1de438ec5110176 0xd32393c3630796) (w 0x1f4619e886102ee 0xea5eac5bf0601 0x2fd62a68455089e 0x30ae1b083a70959)) (q (w 0x18a2619c0c91865 0xebc2884c3f88c6 0xfc2a788b8989f 0x22e44d68c3698a3) (w 0x30da62dc363007e 0x316c01d4c5f8be2 0x20262dc03f1172 0x1534460842308ae)))) (q (q (q (w 0x22e461b85d917ea 0x316e62d8361007e 0x3405d83dd0a21 0xd2a630cb5b0926) (w 0x31964d28c639582 0x182a39fc73f10c1 0x2fd445c4c6784a6 0x302c0404c69807e)) (q (w 0x39c2a6842308ae 0x2304628817118b6 0xfe01f88b918d2 0x2d32073c2810a95) (w 0x21a605cbb50502 0x187a368c6d10dca 0x3ac26a4c5181d6 0x2e0c538838318b7))) (q (q (w 0x269c2a44b8387ae 0x31ae0fd867098d3 0x185432a822d1806 0x179456185a50cf6) (w 0x18a42d58b1698db 0x143c59d846306ca 0xc0c1908840962f 0x1da458b80ff0246)) (q (w 0x283c3f382f30e02 0xcf445788ad04ea 0x2c5e01f88610672 0xd9462a82470699) (w 0x173c329831b0796 0x31be2f28ac30cf6 0x31c610687311469 0x2f4426f836f07ca))))) (q (q (q (q (w 0x2e0a639c49f085a 0x143c2888b3b0912 0x9d419083029707 0xce419e88af115a) (w 0x31de13c862898eb 0x12c39a863d0d2e 0x25ac206820d1642 0x135423183670706)) (q (w 0x3ac01a8523115e 0x48c00a8841025e 0x31cc45a8b83028a 0x230421685490a96) (w 0x27e44fb871718de 0x2db44e6868305e6 0x2c5c45e8563141e 0xff443e88b11176))) (q (q (w 0x16f445b88611186 0x2eac10a4b17807e 0x17441eb8229031a 0x2eae2f2867b0b9e) (w 0x2c5e45c8bb5162d 0x76a611cc230b41 0xcf453f8c79806e 0x31ee2d285870b0a)) (q (w 0x118c31e8ae516b5 0x2e92572c62b0c4e 0xebc5684ba58672 0x2b46287851108c6) (w 0x283c1798ba515c9 0x230463d88bd0aae 0x22fc1fe8423085a 0x31e42c24ae5807e)))) (q (q (q (w 0x2f543134c798b0e 0x19d433d863d0636 0x169446086050bb2 0x2f4c4578c790b22) (w 0x2f5619c833d174a 0x2f52505c3a11415 0x2db41798701150a 0xfc4618a0f0fce)) (q (w 0x48c63a884097ab 0x1c043ce8ad101fe 0x155c50787e705e6 0x230c5728bd5117a) (w 0x22e445b88bf0aca 0x1352572cb1710c2 0xb1c63c4b178702 0x2f562c38bd30ce2))) (q (q (w 0x31ee23880db0991 0xd9263ec5e70b9d 0x109430e4c7f8b5e 0x101c20784670852) (w 0xdbc62c8c7b0982 0x152c63985488c3b 0xdbc618840d02a6 0x27dc5b689f90b7a)) (q (w 0x8520a9c42d139a 0x16ac2c24c3180ba 0x31262d58c4898b3 0x29c41c084890999) (w 0x31ce1e583d706ca 0x103c26c807117b9 0x10a41b78c7b0c3a 0xc54618461d884a)))))) (q (q (q (q (q (w 0x2f762f38612862b 0x300a618c1050609 0x2fec3354c8183f6 0xd9425a85ab17aa) (w 0x2fee1d783cb080e 0xae238ec71d0a15 0x230c45a871d17f6 0x16ac019858c8573)) (q (w 0x31cc1b2861f0716 0x2a241894bfb8796 0x18f433c866f0402 0x2fec1ff85550c4a) (w 0x230c15c854308c6 0x31b4460842d0ed2 0x17b4544867a8573 0x2a144fb82b88627))) (q (q (w 0x2db44e682f313f2 0x31ba15cc03f141e 0x2f3433543ff9756 0x13ac05185910ae2) (w 0x118c3a9854b0a92 0xdac26684d5103e 0xebc1eb840706ce 0x10b42de88b11176)) (q (w 0xc4c18a85d68ea7 0xe844b48594862b 0x1cd4398871f0f4e 0x13541b383a5041a) (w 0x5642a480c9093e 0x3fc5c8842d0a96 0x54c45a87530a22 0xbcc2de88b11176)))) (q (q (q (w 0x2db454289f9141e 0x23044e689f70d52 0x22dc341871707fe 0xae445e8563007e) (w 0x22dc57288b91186 0x26e04d84cc82a7 0x143a106c1ef1845 0x12a45ad42b9824a)) (q (w 0x1cc62d28bd487ff 0x10dc3a0861d080d 0x3fc5c3461d86de 0x118c30e83af0a26) (w 0x1644335863d0c4a 0x22c445d836f0aea 0x15d230ec6a910fa 0x118c1b386251632))) (q (q (w 0x2f0406484d109aa 0x187445a8ad101fe 0xbcc57d89cd007e 0x155c3f3879d141e) (w 0x1cc430ec8bd1722 0x2ca41a54753807e 0x152c5e188b892d3 0x15943a988c1085a)) (q (w 0x1dcc46188b715ca 0x22e40a988bf1342 0x210461888ae9633 0x300c2df83310656) (w 0x18f432a831b0c4a 0x18142ec86750cf6 0x76a5c3c5910b5a 0x162c01981f50596))))) (q (q (q (q (w 0x2e1c5ea4bab89aa 0x1ec458c854308c6 0xbcc4e687411342 0x10b43f38701141e) (w 0x22fc2b287531182 0x230c45b8ae502a6 0x2b945c8803f1172 0x22e4461861d1172)) (q (w 0x22dc0a988bf15ca 0x143c1e686ca82a7 0xbac33645438a16 0x126c392461d8caa) (w 0x2b961e58b8a8ea7 0x17b458cc32b0cf5 0x19541948678970f 0x2e4601980f08653))) (q (q (w 0x14425fdc3af0e39 0xd845fd4315862a 0x1c9c1b7803b080e 0x1b8c1054bfb916a) (w 0x1752618c6991847 0xccc30f82290ac6 0x1c9c097814502c2 0x195439f813f0796)) (q (w 0x2cec33a867b0ff6 0x5c439385eb08a2 0xfc2a684230a9e 0xbba637c153116e) (w 0x2184338833d03ea 0x22f4037865516aa 0x17645fd840b0cea 0xebc4e680810e82)))) (q (q (q (w 0x2fd446084230e3a 0x115c3fd83ab06c2 0xfc2a68c6f0076 0x2e0a040c153116e) (w 0x2044f4873f02c2 0x31bc01d84570ff6 0x108c2a7817107fa 0x2060a988b70a9a)) (q (w 0x144438e81630e7d 0xd8c22883ef0ff6 0x1534211854f02e2 0x189239fc153116e) (w 0x155c5c1ca0f05e6 0x19c431e8bab117a 0xe9c2318c610cd6 0xec5ad83610756))) (q (q (w 0x20445f85650e7e 0xfc46183fd0a9a 0x29ba040c8b702a6 0x16442c2415380de) (w 0x10b457584c88e7f 0x77c5a988c106e2 0x1894315863d0152 0x11b443e856f0ab2)) (q (w 0xec439187810e4a 0x19ba537c8b11176 0x2f4c6014bab85d6 0x17b4198867a97f7) (w 0x19ac2ac8bcc98df 0x28c39185910f02 0x39c2a087a506d2 0x22c445d85190a2e))))))) (q (q (q (q (q (w 0x10b4236856f0b7a 0x29ba073cc6d1182 0x140c28084df09b2 0x1d9c17980e71362) (w 0x1dcc3d88741086e 0x11b44d089cd141e 0x16f44618081007e 0x31b401f40e79172)) (q (w 0x300c2aa8bd28a83 0x1e9631e86550c4a 0x26c633c82011895 0xd9438685eb12d1) (w 0x16340c983811342 0x19c416a81f5103e 0x26c432a8c030b5a 0x146c3b4884118de))) (q (q (w 0x29be5da854892d3 0x25a4625c9a10ee6 0xfc04080e7116a 0x22e42a088c1085a) (w 0x18741768c0281cf 0x17b430285910ce2 0x31ac30a45418bb2 0x189a4b4c5e50b62)) (q (w 0xd2c0da8293155a 0xb5440f81930496 0x22b439185910ce2 0x15042ca86090c0a) (w 0x21f445888bb0bb2 0x15064b488c103c2 0x13f437180870609 0x25944b587a70772)))) (q (q (q (w 0x1644051860506d6 0xd3416a824b0ce2 0x146445888bb0696 0xc6c5da842d0a2e) (w 0x15041e7867b115e 0x300c4b488c1085a 0x31bc4d8863d0caa 0x146428b851b1082)) (q (w 0x1c3401f88b90b7a 0x27343a089a10f62 0x1c0450782f30d4a 0x22f446180810fce) (w 0x195460140a381ce 0xfbc30b8ac3044e 0x25a42e78bbd0ba2 0x10b453745418bca))) (q (q (w 0x150446089a10ee6 0x28c1fe84f70ac6 0xfc45c80e70102 0xd841b1803a8147) (w 0x8a42aa85d081cf 0x19d431e87a50c4a 0x150601d85eb0cf6 0x18942f685551779)) (q (w 0x16ac335863d0f4a 0x283c179854106be 0xfc05184f707fa 0x150604088c308da) (w 0x195433782eb1735 0xec2da8c028b2b 0x1fe2371c5eb0bda 0x19a431482670576))))) (q (q (w 0x19d40e280c90c7a 0x15e423685950dc6 0xbb45cd45798b22 0x4341d785068dc7) (w 0x8a442088af0baa 0x17b433d8c6f170e 0x165433886e31806 0xbcc264857908da)) (w 0x283c21b876715f6 0x22f42b1836f139a 0x230c040846d0a82 0x2a0c03f0146))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(24,114363102478471),(26,14430126215),(29,1013422079767593088),(31,1116988373690204239),(33,1094505017351143598),(40,1094503916161794222),(60,133605361377454),(64,8929007828385638596687),(65,113810124980367),(67,1342130966025822218),(76,62871706699349633019265160),(77,8080642287067997487238),(81,73148683065301691192295503),(86,916177787583101432530488442964),(115,123709353738368),(123,1085496717980950733),(132,19109680905699008494701080303833989126),(155,981886983952629915),(156,123709286916303),(162,986383986577334406),(169,2596381185873150654672487250575377),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,129207314391179),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,194621209362531),(229,1324087979945549830),(230,1324114368224616454),(237,819750800968704134),(238,1035927981128999046),(239,136905574195431),(243,8966176086145489240238),(256,16712106153),(261,1342104577746755594),(262,2434149150677748508063339809095729),(265,936862535235461255),(266,837765199746654346),(267,1053944578930204810),(305,833263249520951440),(317,11289668611578937106450),(318,11289920815357093109778),(319,9150666051479267770566),(320,95664021905495),(322,4722789854223926706202),(324,1094477525801844870),(325,837769598330101906),(326,1089973376486105234),(336,126034796609696959604080660),(348,120410617389203),(376,16644513974),(377,3449203),(381,109411771653769707727052827),(389,851275993191800859),(391,133605830860978),(393,15772237997),(394,1058470171944501422),(395,16712098028),(402,4103511361208363789542352484517682080536657986),(404,16711639221),(419,1630361895557636173),(430,14794739153262386675778),(442,12027664488512367419398),(443,12027736546106405347334),(444,12027736550504451858438),(466,12322848430735546228806),(479,12175256455500821782538),(480,12175328513094859710474),(481,2990441),(484,7637875396051473678470),(487,8707705471585248583771),(505,13318999609771288756258),(509,8966176092743297286318),(511,9039958558841304105164),(539,3514711),(562,13356528207179717099562),(570,12470404365078758055954),(571,12470512451469814947858),(572,12470512453668838203410),(598,1089990971021230278),(601,299616552599009877521965965362),(606,1117021357562339383),(621,122408203798455938494070850),(626,1520415186962817106571511853606216649854713179204422828098),(633,914326391666892934),(672,73148682840096418774573135),(673,986406529988665518),(684,194620672491619),(685,194621209395299),(686,136355079839911),(688,15705358563),(689,16242229475),(690,16242262243),(705,133056142303399),(717,1058470171944501387),(718,127008761258150),(719,15839223963),(720,13282196222757367775272),(721,13282196226605859799080),(732,9150670557827942711496),(752,269902968788159846498022473772),(753,1639371844329504812),(759,16712097966),(782,136904768413877),(783,127008022642823),(802,1675403390463148084),(803,1675405039931916340),(833,28992077918),(840,14351864145614343323654),(841,8486466158039661658246),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,936862532081139847),(850,3449143),(851,38689795660247137419395104),(852,3514655),(853,3547451),(854,16643465271),(861,3514649),(862,3547417),(864,3318043),(865,3383583),(869,968389380283785354),(870,19261292638),(871,14499591230488700059682),(872,262473513392650549699564290058),(873,14794739135668052885538),(874,14499591248083033849922),(875,3187043),(876,120406859243667),(877,3186983),(879,1855553418979311648),(885,3186995),(887,11326598117525976858630),(888,3187015),(889,3383607),(891,119861130018911),(894,3547447),(895,3383611),(896,3416379),(897,3039547),(899,2312442308819152052944432278290450),(901,711649014735487006),(906,330794508326269433529710176075979223162968),(907,3547457),(908,3219787),(909,2028448957264014187361744988487686),(910,1089991520709935306),(911,14647165200672710262850),(912,3285353),(913,14942313105852063088706),(914,15052993570294320398402),(915,1090000317138518221),(917,3318099),(919,1035908187906162790),(920,1121528813870399662),(921,1089951383434608754),(923,262466865186225991416331452422),(924,7627077366491404415415201427030088),(927,127008761233513),(928,3514703),(933,3187027),(935,1080944184179867760),(937,123314123368387317909225538),(938,2842967),(939,289712427268365160154757873716),(940,1121529913650249902),(941,594280738511653838059383537734),(944,3383643),(945,2842911),(946,13355960682703672369226),(947,3514715),(948,136904969986222),(952,702641815480746012),(955,13208413754460270772294),(956,129207314825421),(957,1116972981198831736),(959,1053922586415644778),(962,1121530463809020113),(963,2941263),(964,4722789853673566847002),(965,2941275),(969,123159664779359),(970,1067481768574460076),(973,3383659),(974,3416427),(976,3481963),(983,10551929453568162258970),(986,11677417526),(987,1085497817022742734),(988,13023977843319485825112),(990,100067236061241),(991,118211594076231),(992,35063092006408789468790858),(1000,96720817861198019605954589),(1002,6420043451735850319960),(1003,111227595520068409375907920),(1004,38689205292378633242099729),(1006,3579060201952221806617),(1007,132506252337312),(1008,15101173963),(1009,12323321309246243070026),(1010,24181431293125797785845777),(1011,27918336094),(1012,7302553858654636807934968194465862),(1013,1950129011422593056),(1014,4722789869618968805446),(1015,62871780481830026556358790),(1038,80273610948632),(1055,114363102478407),(1068,1089973374874959933),(1071,901329760518984575619112189995),(1087,127008023134415),(1089,819735405792378934),(1091,837749804301860922),(1093,927821796849270862),(1095,963869287847886934),(1097,981864992377716826),(1099,8264852994036614611039),(1101,16644423809),(1103,826976288808761382545797021775),(1105,1292566082363998234),(1107,86441553801710807428620317),(1109,136905574195409),(1201,133605361377478),(1202,1639370194860736556),(1203,95667176218673),(1204,136905372819625),(1205,12322934001327489499206),(1206,196819561537603),(1207,196819561537571),(1208,113813011112078),(1209,14430126151),(1210,38689574254288856049926223),(1211,3383655),(1212,2629919),(1213,11843233051280771596310),(1214,9150621011627119288416),(1215,576512433376854048),(1216,1117024664016519257),(1217,10551947470165694996502),(1218,708176663915671796788658708502),(1219,14295916732),(1220,3449209),(1221,3088705),(1222,11806425166162566578193),(1223,8264979067335235330075),(1224,1094503917638443206),(1225,113945981302062516168949792),(1226,2596448045819348736853068325781536),(1227,1585320401054597151),(1228,10551974489564368805902),(1229,8486484160886587252763),(1230,8560329705974331457736),(1231,13023824671998182866958),(1232,27717009502),(1233,711635265403674654),(1234,4722911482202540408888),(1235,23690477662),(1236,4722803383716452892704),(1237,15101231311),(1238,15906644173),(1239,8855148803293056737310),(1240,1121530459312193693),(1241,3481959),(1242,1914086473058533414),(1243,4722911475605470642232),(1244,38690090862213657397018712),(1245,963836847221055574),(1246,129207314825423),(1247,71032878368518053767520456),(1248,936862535235330183),(1249,810746350761476242),(1250,116562259992721),(1251,3547423),(1252,1008872843427651671),(1253,269902968788123804504984715298),(1254,28723642462),(1255,113813010628679),(1256,1080949679992578107),(1257,792347517355773034457127649312),(1258,86441664500191847218667534),(1259,10551974509357457203214),(1260,120410080403595),(1261,123159933337695),(1262,123154966257695),(1263,911162559004888571988586995760),(1264,1020099166546597750554042433568),(1265,1013423728900579470),(1266,1396182408629731366),(1267,113643749955257345633656881),(1268,118211527385238),(1269,837771247731761298),(1270,2629947),(1271,132506923630800),(1272,132506923581642),(1273,136905574195401),(1274,963850593868234838),(1275,3514721),(1276,3481935),(1277,123155906568222),(1278,15033442328),(1279,316941969902793790644325449754),(1280,2842939),(1281,1292566082363932698),(1282,123157785616442),(1283,123159933100122),(1284,1008886590141939808),(1285,17448145906016103238116823905534804002),(1286,1040449725382910154),(1287,28186771550),(1288,120410416455834),(1289,11806492700365767835677),(1290,13872496542762679066649),(1291,117661569892447),(1292,4464634531777025081376),(1293,2629943),(1294,1445686270402805782),(1295,1414228693312036890),(1296,12654984380961251581974),(1297,1292563883072208918),(1298,3449175),(1299,2810143),(1300,232759326963731751916523438102),(1301,3383639),(1302,2547999),(1303,9150593984536427307062),(1304,2892119),(1305,1117015865104793657),(1306,14315123807345938333762),(1307,16712097976),(1308,123159664902239),(1309,120410952876179),(1310,14430027799),(1311,136905506963634),(1312,1094504467595583658),(1313,73753441132045579415355603),(1314,3416411),(1315,136350046101534),(1316,136905372737720),(1317,136353804197974),(1318,16712098024),(1319,2744607),(1320,2068998919981883390543564107759622),(1321,136355549806721),(1322,132505111470256),(1323,16644833409),(1324,1085494517078237350),(1325,1085494517078286505),(1326,117659422408799),(1327,16309387477),(1328,113261375897695),(1329,120410617798795),(1330,1035930179346415677),(1331,1117012564959494239),(1332,13208413754460270542886),(1333,1117005967889727583),(1334,1117010365936238687),(1335,106391892169539103224463440),(1336,95667310641286),(1337,1035951070201561183),(1338,8633787858466026315806),(1339,8929278060856559296542),(1340,8634085096041432768608),(1341,73148646171804746002489439),(1342,8265123215508995563547),(1343,132505111175335),(1344,9150670557827942449320),(1345,4722789838828884639758),(1346,3481969),(1347,1117010367009792089),(1348,129206173802669),(1349,1080987070167130256),(1350,8634058125027579117706),(1351,3383667),(1352,968388282986643591),(1353,986406530055766216),(1354,3039543),(1355,968387732895285383),(1356,124524082331787358871683128),(1357,133605831123122),(1358,284754923200821343185275166746),(1359,16616688732438838669006218255830958086),(1360,2028404384168011861222355525255174),(1361,113643749955256794804297784),(1362,106389641527148872540094481),(1363,3416435),(1364,1085484072456282316),(1365,129207784136843),(1367,1058466322848465038),(1368,1400683263504826418),(1369,72846488503903778604712080),(1370,11806492734450561318944),(1371,132506923581610),(1372,123159128031327),(1373,1058469071358771295),(1374,1933429),(1375,1121528264315805900),(1376,958525),(1377,16376537323),(1378,123155906289688),(1379,1008906382693097526),(1380,13651108582383788974135),(1381,111830102944390724457275474),(1382,1445686270402904086),(1383,38687840089188797795008534),(1384,111838994743435552883564642),(1385,123156980547679),(1386,1540213),(1387,120410617634963),(1388,1053965468711075935),(1389,1933493),(1390,11585073225236054728730),(1391,14698561563),(1392,1103514963975757970),(1393,1085481323140268174),(1394,129207784661197),(1395,1085494518957547718),(1396,1085497268072218825),(1397,67963555842068352477073370509482319890),(1398,132505110683753),(1399,132506722107441),(1400,95663618760731),(1401,16175079631),(1402,16711852220),(1403,131953073455153),(1404,120410281820299),(1405,3449191),(1406,1040449725315760270),(1407,114363102093451),(1408,968390482010407111),(1409,123705662603408),(1410,968388282987135177),(1411,118211594117267),(1412,15638208713),(1413,1080963428250878096),(1414,968389382498336903),(1415,1013428127887089814),(1416,113643749955257344492765209),(1417,968389382633021643),(1418,15100797079),(1419,127008023060630),(1420,15839223981),(1421,16711614569),(1422,16710967353),(1423,101717040849064),(1424,1121530463741853896),(1425,1914089222441615402),(1426,594280738511653838060591497304),(1427,132506252378321),(1428,1933373),(1429,963883579619401744),(1430,117661570023519),(1431,1080981572138434655),(1432,110025605532102609328504906),(1433,119861130149983),(1434,123159128162399),(1435,316941969755201819257287737366),(1436,133605361377430),(1437,129207314784410),(1438,133605361361050),(1439,1058466322915647686),(1440,38687692510729859577937942),(1441,1099011915849023691),(1442,86745150360733360006561824),(1443,133605361377482),(1444,10551929440923711389721),(1445,2028466291749516060052333485178886),(1446,4722803383716721393696),(1447,4722789871818260496410),(1448,2121223767536190012285094666074478974222569455955999211554),(1449,2028466290842674116885172300431366),(1450,127007620407462),(1451,1099011915513651410),(1452,1999021),(1453,1053962723422486732),(1454,232749654376493142173167042574),(1455,104575551798932479471476767),(1456,1080987619922919581),(1457,7505387856700126030729720984199195),(1458,9002979499001490104468),(1459,247616118703174372530829410332),(1460,1121528813870252208),(1461,9150670554527931408584),(1462,28455207006),(1463,11437373169657520209951),(1464,132505111232617),(1465,7626978365443625776623451535310873),(1466,856686849419560108616812060701),(1467,23287824478),(1468,316941969755170267668999782422),(1469,20106703344301110340738612848971055138),(1470,86441664356061815668711446),(1471,2454451367624149564049094705676313),(1472,21542994014),(1473,4722888963654916227154),(1474,1040449725517127830),(1476,13872735240141610483800),(1477,129207784546506),(1478,129207784562893),(1479,1094492921112412250),(1480,819746952006787218),(1481,1292563883072307222),(1482,2332709854981049872613224501952534),(1483,1843281),(1484,1035946125889749192),(1486,38689795678261536197312544),(1487,111225898279994892219064399),(1488,232759326963731764560974307354),(1489,871548476862227118711013711904),(1490,95668182868019),(1491,38689094625413994817773590),(1492,4722789852024635015190),(1493,136905573720245),(1494,1062945175678214171),(1495,9002853376764601409627),(1496,133604756594787),(1497,95665632583769),(1498,11677736993),(1499,66196474086762586370695314),(1500,1099010266380452044),(1501,8486466158589753508040),(1502,8707921672962785788108),(1503,38689795628729639025442895),(1504,4722789838828884672534),(1505,117659421909081),(1506,106393183441624262893076512),(1507,932356186828890247),(1508,968389382498762887),(1509,136904768413865),(1510,1666466560019808338),(1511,14698496027),(1512,100949475365906288218857546),(1513,136904701657257),(1514,1121523866068074670),(1515,4192714342002547144192284552566689011404963906),(1516,1121528814205984976),(1517,38689094571355955815170065),(1518,1085496718383513805),(1519,1040455772629418119),(1520,86441664446133808216096785),(1521,232756606401022273084432007182),(1522,13577380161132188794897),(1523,86444616281004057234194446),(1524,1053962173263995023),(1525,8634058125577939419334),(1526,134156526633164),(1527,133605831139541),(1528,1085494518957662409),(1529,13466573562360965169186),(1530,132506252066944),(1531,1040449725315334227),(1532,576512433108418592),(1533,9187519004478174249132),(1534,123709018054801),(1535,69823399119540917132550219),(1536,12507189738243388162054),(1537,98967724851368),(1538,576512433376919584),(1539,86441553801698162977775641),(1540,1878060425422848074),(1541,6420043451735850319959),(1542,13758980284),(1543,968374536876777610),(1544,14430027859),(1545,1062977069368328304),(1546,14698102867),(1547,14697521179),(1548,86444616281004057234194454),(1549,120410617815245),(1550,851268850863530128),(1551,69521130771167260804972683),(1552,579425459663930110651060027592),(1553,1751932143837470730),(1554,120410953392302),(1555,8892389113699881304268),(1556,16712040661),(1557,1089990971021205705),(1558,2271889873848535090615370251567138),(1559,14697521227),(1560,247605539200120032794440384522),(1561,14429085719),(1562,16443605173),(1563,136355684122836),(1564,3039579),(1565,106390194929471084095537177),(1566,57495885674853603787220624468131569738),(1567,1666447868389384242),(1568,503678057627796674783938580335646133010491),(1569,136351119581273),(1570,11806492721256757395481),(1571,1089998118048161993),(1572,1121523315976626377),(1573,6420043451735850319952),(1574,931043344366741608341088960596),(1575,14698102859),(1576,127008022716551),(1577,132506990485703),(1578,132506990485680),(1579,9150368757270354575452),(1580,1121523315976511686),(1581,118210788843655),(1582,1094504467595583690),(1583,1117025764669817037),(1584,73148646149317541506957516),(1585,1441222257354932256),(1586,96718788480640441486082080),(1587,13577380161131920359441),(1588,4722803383716721328160),(1591,15772000413),(1592,3724368744495445259213762556098501381221564482),(1594,11585338992043653046298),(1595,13651113095329265180691),(1596,8560329705972183711912),(1597,103367400751573946060759059),(1598,1085496717980836042),(1599,1121528814004502732),(1600,833264898989736108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fec4d087b118cd 0x23042a6842308a2 0x16441d48bf50076 0x39c04084f7095a) (w 0x15e62a088b50146 0xd2a2cacb2713dd 0x153c33d81710636 0x175616a803b0bd6)) (q (w 0x1c342ea8c2b0a99 0x19c404084f71342 0x15e401f8541116a 0xcc460140a38146) (w 0x210433d8541865e 0xe5c5a845798a36 0x15e44ba8bbf08da 0x10b44b586050bb2))) (q (q (w 0x15bc2d285ad1182 0xedc01f887d1162 0x26843d885911172 0x22fc4e687670e82) (w 0x175646180810146 0x310410484730d3d 0x145c1e78725115e 0x21f445888bb0a32)) (q (w 0x1b8e2e085d90b8e 0x22d43718c1112e9 0xd9c1b7837306d6 0x175445e85570aea) (w 0x1d9c57d82f30f3a 0x230c4e68a0f0fce 0x20405188bf076e 0x2fea2eac5911172)))) (q (q (q (w 0xe6410647a58be6 0x10b44b586090c0a 0x22ec2ec87a51182 0x8362b7865b1162) (w 0x184c2c284230fc5 0x15e40fa858a8f4b 0x1e94460896b06ce 0x19ac3388655041a)) (q (w 0x207a2bcc5170a32 0xb5431382f7188a 0x22bc33586710c7a 0x17042e385d9079e) (w 0x1e742bc88bd0aae 0x1c343d8874105e6 0x26844e68a0f0fce 0x22fc1db85651186))) (q (q (w 0xfc45c80810146 0x1e9446045798baa 0xd941f0820d187a 0x11b423488b5188e) (w 0x25d43d887410ece 0x230c27b89a1139a 0x28c45f83b70aca 0x194c2bc88b90102)) (q (w 0xfc2ea866b0caa 0xc2c578811c841b 0x82c37383190d82 0x189c13382fd115e) (w 0x87c026866b0c7a 0x17042e380ff040a 0xbcc3ce84730a0a 0x283c3f389750ece))))) (q (q (q (q (w 0x83445e8557139a 0x230c01f85d50af2 0x20405188bf076e 0xdbc25688b4823b) (w 0x11444b3420d86ce 0xec5cb860b0a9a 0x23044d087b1023a 0xfc2c885a50b56)) (q (w 0xfc051856517aa 0x1fa41e185e28633 0xe741f585fd043e 0x101c2ba85c10b8e) (w 0x1f9c3a08afb0f3a 0x155c10689cd141e 0x4740738319117a 0x22ec05188bf076e))) (q (q (w 0x20427b803f0cb6 0x11a408440819186 0x3240768c188147 0x21042a086788213) (w 0x31bc420411d8a36 0x150433f420d8a36 0xf0e55387e68633 0x26843b98c3b1171)) (q (w 0x2c9c5ee4579903e 0x175621186168b17 0x1d62360c64d1755 0x176433b47598b56) (w 0x15040c688408f4b 0x1fe606881588fc7 0x29ba556c3f10a15 0x17a46404af18846)))) (q (q (q (w 0x1e925a8c6130c32 0x1ec42a486050fc6 0x17c418b47a58ee6 0x2e1e24087e386ca) (w 0xfe01f85ef0101 0x3122040ca430c69 0x1c07845ef8abe 0x20fe1d7883e9487)) (q (w 0x16125cdc0590429 0x108c41f4bab870a 0x1d9c2a284c10a02 0x26844e68773086e) (w 0x1516236803f1166 0x2efe034808317cd 0x2f9a5eec3c50e39 0x118c28a80ff028a))) (q (q (w 0xc41b380690982 0x8525f3c419083a 0x155c2ba4bf58456 0x28345fdc367117a) (w 0x2fec2664c198832 0x1ba25fdc46310fe 0x135212ac2550d9e 0x2c82374c3871382)) (q (w 0x30ee1b289c18ca6 0x158c2e785eb0bca 0x30f620c8a0d06f6 0xdec633c76906c9) (w 0xf1c2808463099a 0x1402635cc3d075e 0x2fee60c83af17f6 0xd3c5a682211415)))))) (q (q (q (q (q (w 0x22b413581850696 0x13445d282c910c2 0x7a4231846907c2 0x15ec312862706ca) (w 0x12b42ab836706f6 0x18f432982d5117a 0x164433586711756 0x31ac45f856517f6)) (q (w 0x22cc43e88b11176 0x268438684f7007e 0xbcc57d89cd0ece 0x27020f4c8c3141e) (w 0x72445649c186c2 0x2e9603b84209417 0x312a5fdc4a906c9 0x7a645c81e90846))) (q (q (w 0x312e1c287690959 0x12b41b284111715 0x1dc5384b8b9856 0xa543234c2b80f6) (w 0xd92635c6250c56 0xa042a24c6d8ca6 0x156463545459186 0xd7439187cb0f02)) (q (w 0x7a42a288b498e7 0x267c2a441e99172 0x5b43fd88610306 0x108421180691856) (w 0xfc45983d10832 0x2f1460c45458192 0x1dcc57d8193078a 0x283c40f83650b22)))) (q (q (q (w 0x15946248bab1342 0x11ec26a8545117e 0x22d443f83850912 0x151601f88b31186) (w 0x76a4cfc4a91379 0x2afc1b242c7858e 0x2f761b18bdc978b 0x2f542d585a5178a)) (q (w 0x302c2a24bd58aca 0x15160f488b71172 0x26a18ac3d10629 0x30642ba83d306ce) (w 0xd9204dc6e90aae 0x118c266837b0a86 0x19ac31e86530c4a 0x22fc2ab809b0b22))) (q (q (w 0xbcc53784231186 0x2684507877315f6 0xfc45988b5062a 0x30a41b2409b916e) (w 0x158c605809a8a87 0x22e40f48545117a 0x1ba4279841e8137 0x21820f4c385141a)) (q (w 0x8c1bb44f382ba 0x13522a2c4c50982 0x21fc1c281e9016e 0x3240b684f283d3) (w 0x17ac61b44f380d2 0xdec2564a6f86ca 0x16420e4c0b86c2 0x32061ea85d71833))))) (q (q (q (q (w 0x12b423f8c2b1515 0x31f2641c38510fe 0x1ba45384c7d878e 0x2ec5db4c859902) (w 0xf444de8511176f 0x13045df89ce990f 0x144423180ff0176 0x19824e7c3d1137a)) (q (w 0x32262c8860d157a 0x170a645cbb30fa9 0x6d42ee86070436 0x199c2bb872303ca) (w 0x10d4219863f0c82 0x22ec4608b250b26 0x1ec42ab887d1162 0x283c57d89a10fa6))) (q (q (w 0x323645e87e70f3a 0x22e2647c6d50e51 0x1a8204dc09b18ae 0x15da62bc24b04a2) (w 0xb02648c599038e 0x38c0ae4c938c42 0x325e1bd8050992b 0x317264cc37d00a1)) (q (w 0x2fbc0218365078e 0x14022f7c55f0bde 0x107c5ff84f317ee 0x1dcc3b0877d138e) (w 0xfd45d64bf7870a 0x20c4f4846110c2 0xebc21084f31856 0x271c5fb85010a06)))) (q (q (q (w 0xe143b987610efa 0x21fc231848b171e 0x2eda230c8b9176a 0x2ee418b44f387ea) (w 0x32125c7c649078a 0x264413f848b0756 0xfee1c2855f07f6 0xdf44c883ab0831)) (q (w 0x157c1e88ae503ce 0x2c945d8875a83cf 0x2bc657881e8975b 0x30ac53883d50839) (w 0x2ee632586349763 0xd025fbcc970999 0x1f431c8289050e 0x1fec2318c2b00f6))) (q (q (w 0x1e943b384390a02 0xfc45989a1139a 0xebc1e883d5116e 0xea41d58419083e) (w 0xfc45987591642 0x164410088c11172 0x231404d86490cd6 0x22cc2308af08513)) (q (w 0x22fc04d88b9007e 0x15e445c8bc30512 0x2e3c28088b688c3 0x1fec615841b075e) (w 0x27343d287670872 0x230401f88b31342 0x18dc05e84630c92 0x15841d483ab0c6a))))))) (q (q (q (q (q (q (w 0x164414484611642 0x2314324866b0402 0x15e45d9809b1172 0x10fc55442899172) (w 0x10fc37487ee88c3 0x11f402183650ba6 0x2c12021cbf70916 0xd7c4df4501888a)) (q (w 0x19c43268b508af3 0xf54021464d8cd6 0x1ba43268a710b5e 0x11f42308bf70916) (w 0x7ec30c404397ee 0x19243c283168c9b 0x185c11686768eb3 0xa8c2f88c030f4b))) (q (q (w 0x15845f7863706ca 0x77c100866f0086 0x1d64324866b0b5e 0x22e446287d51786) (w 0xfc45982890136 0x28345f4841e8087 0x38c4c1409b870a 0x7a423e84608513)) (q (w 0xdec5f5475990fe 0xa2a3f7c35f0fab 0x38c3da49bf854a 0x56c0ae88b7022e) (w 0x107c20c806907a2 0x10c64588b89553 0x194414186388087 0x29fc0178c0314e2)))) (q (q (q (w 0x169c309858d0be6 0x9ee376827a95e3 0x2eaa376c7230f99 0xe742ba4b058b4a) (w 0x2e3e1c4842096a3 0x1dcc4e38a2b139d 0x108c45c854b0efa 0x273e01f88b3190e)) (q (w 0x2f5a582cb051885 0x152c5d9c661073a 0x143a5ebc7730fa6 0x56c53880ff0906) (w 0x169c034802f06ca 0x2fa62c2841f0b1e 0xae25ffc2090b8d 0x84c2c642b9891a))) (q (q (w 0xd941c484450b4e 0xf4c1e2848114e2 0x1082109c5110a1e 0x7a41c283d51906) (w 0x564185867c9907 0x9fc06484a90b92 0x302c26a8035095a 0x1df44e38c4b0842)) (q (w 0xfc45988b7070a 0x2a2c24a8bc88617 0x29c41858c2b0826 0xfc45981e91906) (w 0xf546288a708617 0xc2c43080830842 0xc2e01f88b3070a 0x104e4ea89990f69))))) (q (q (q (q (w 0xe1426a80b710fd 0x22cc45a830b0f6b 0x1b34209430b807e 0x1f40348861103e) (w 0x2a9421187fb083e 0xe14460830b0a96 0x22dc01f88b3116a 0x303404d430b9172)) (q (w 0x15042a58423141a 0x16144d081f90ee6 0x210418585650b1e 0x10c45c88b70a36) (w 0x22d401f88b3070a 0xc2e0f9858c8137 0x19ec2a085a90c2a 0x12a443f4bc98bca))) (q (q (w 0x18341b2867f181b 0x7e42a081e9087e 0x15942c7858517e2 0x146c420809b1792) (w 0xe1445c8043116e 0x26e45a803f1166 0x2a465d88c2b1521 0x1f44308413103d)) (q (w 0x164c5c4407d80d2 0xdec1b28769118a 0x1f420e841f078e 0x1f4c45e803f1166) (w 0x152c21189cd0d52 0x26843b98aa50ff6 0x15d2209c8b91182 0x1b8c2fe8577004a)))) (q (q (q (w 0x323463584f90b82 0x27343b388bd0aae 0x2bec3f38aa70f3a 0x10d439187cd141e) (w 0x145c45888bb1182 0x2e2602188b90a32 0x152c5c48413117d 0x22d445c89a10ee6)) (q (w 0x17441ea82148827 0x179410683cf0b9e 0x11cc012869e9713 0x8242bb85750f5a) (w 0x22bc2c885e31882 0x171c1e78613043e 0x2fac1d785f10b82 0x146443e88b10832))) (q (q (w 0x22fc2ab85fb116e 0x2d9409080be9763 0x31431e8267011a 0x1894315800d08fe) (w 0x13e4048841d177e 0xd9421d83af09fa 0x17642f887470b82 0x16441ce86130daa)) (q (w 0xd9c1bd83870aea 0x2bec2a584231762 0x1aa43b3879d154e 0x27343f38a0f0ee6) (w 0x2e2445f85571342 0x22f42b184130bf6 0x146445888bb0136 0x210445a88c30a2e)))))) (q (q (q (q (q (w 0x10c45c88b70a36 0x310a046c03f1166 0x22e41c284ad0ed2 0x14fc27683248137) (w 0x2e2c1e38c3c817f 0x23143b48c0b06ca 0x23044d087b1017e 0x26c45e85631712)) (q (w 0x145c45888bb0b7a 0x22cc02188b9116e 0xb2c337409b807e 0x9fc0fc803303b6) (w 0x2c1425684d50952 0x21fc623858f0b0a 0x42450540bf870a 0x13e427d84d10dc6))) (q (q (w 0x19ac31e862508c6 0x15ec46285910742 0x10c45c875b0aea 0x27343b386a90aae) (w 0x2bec3f38aa70f3a 0x31aa062c8bd141e 0x942bb85931822 0x1c8c37887cd06ea)) (q (w 0x3141b38397146a 0x146445888bb1182 0x22d445c80430a2e 0x1f9c5538557007e) (w 0x31645e8a0f15f6 0x194c10087850631 0x10fc22283651886 0x22dc28d88411762)))) (q (q (q (w 0x189427c8b308213 0x1e5c3d587e90cba 0xd9c2ba83a10e46 0x2bec06285fb0212) (w 0x283c3b3879d154e 0x22f42ab89cd0fce 0x26c45f8565017e 0x22c445d88b5011a)) (q (w 0x145c28c803f1166 0x22e402188b71186 0x300c0fb858c811b 0xd9432a85ab075a) (w 0x210410687691362 0x1f4c330409b8a36 0x151408e8a2b0c7a 0x1614378859103f2))) (q (q (w 0xe4c2e48a350b1e 0x22c445d8a6f186e 0x230c23685170a32 0x139205fc8c50ade) (w 0xd8413f85c9157a 0x146445888bb017e 0x23423688b90086 0xfc2de88b71186)) (q (w 0xf1c04d80bf918a 0x22dc01f88b30832 0x152a04dc8b90086 0x2e6c2e940c58f72) (w 0x319a084c20d079e 0x22e421081090bd6 0x4241f78c668213 0x22ec32d8c730726))))) (q (q (q (q (w 0x10c28b85191162 0xfc45985bd1172 0x1bc42a241098ade 0x2fc2104121946a) (w 0x22cc5378a8b00fa 0x15bc51581210726 0xfc02185190a2e 0x2a3c08488bb1162)) (q (w 0x11b43be89c70ee6 0x152c46188b7011a 0x26e45c809b0846 0x1fb205fc31b0699) (w 0x11b404d810986ce 0x26e45b88c3011a 0x18a20fbc4370f89 0x91c05f42cb8c7a))) (q (q (w 0x1f1c30a8717079f 0x18f42a086250b52 0x179456185550cf6 0x146c420809b1712) (w 0x23423688b90086 0xfc45988b71186 0xd9c03e841e8137 0x2a9426084230ff6)) (q (w 0x1dcc35484370a96 0x2e2446089a1139a 0xfc459809b0ac6 0x23423688b90086) (w 0x48204dc8b71186 0x1dcc21b854b086a 0x22ec46089a1139a 0x76a209c03f1162)))) (q (q (q (w 0x7cc1178c030c3a 0x152c21186190c26 0xe242608a250eea 0x16942c2858706ce) (w 0x13961b18c5e88ff 0x47405f85a915dd 0x1c5c5eb863d0cf2 0xd9c260875d1456)) (q (w 0x22c445d84e517d6 0x104c23f88c50bf6 0x10c28c85170ade 0x22dc236809b0aca) (w 0x22cc45c808d1186 0x183418c4747807e 0x1ef42c7858503a2 0xe6433386610c7a))) (q (q (w 0x2624260812106ce 0x152c3b987751456 0x15bc45888bb0846 0xc66459847f118a) (w 0x19ec32b85f31805 0x169c2a0811d06ca 0x11fe28d88410b52 0x15bc20983190e8d)) (q (w 0x210428b8519007e 0x11b445c80430a36 0x159445b88c3011a 0xef434f43198136) (w 0xdb405287250dc6 0x1314260862b0046 0x10dc3b3879d154e 0x22f42ab89cd0fce)))))))) (q (q (q (q (q (q (q (w 0x22ec04d88bf0632 0x145c28c887d1162 0x23423688b90086 0x23414088b71186) (w 0xb430f40239172 0x1444210805714e2 0xe144de83d10912 0x1082046c03f1166)) (q (w 0xf145088a7100ae 0x1ed426a83650066 0x163c0f483ab184a 0xe1404685651756) (w 0x23601f88b30046 0x273c38e8769150d 0xfc45988b907a2 0x26e04688b50046))) (q (q (w 0xb1a0f4c37d18b1 0x19b41c4841114fe 0x169432985850b0e 0xa060f48bc506ca) (w 0x22bc10483210609 0x22b407083350d3e 0x31d443087af02b2 0xfa421a872516ce)) (q (w 0x1dcc35487010a96 0x23044d089cd0fce 0x22e443e88b11176 0x119c04d88bf09ee) (w 0x230c04688b508e2 0x10c231850f01fe 0x188418142c78046 0xc84291870117ae)))) (q (q (q (w 0x22bc42086c50d86 0x218419a812502b6 0xbc0b581db14e2 0x22e445888bb00d2) (w 0x23445a84670ade 0x143c07f8a631186 0x142c1e28281118a 0xb1c2fd804308c6)) (q (w 0x16142c781f90046 0x26c2b2803f1166 0x108c4c98c888633 0x22e42c28319083e) (w 0x142c1e28281118a 0xb1c04d856508c6 0xc6601f88b30046 0xa4410d82091541))) (q (q (w 0xd2c181830503d6 0x5640708321069a 0x1df438b89c70d56 0x104e43e88b11176) (w 0xc0c16a86211431 0x1bfc1a0832105a6 0xb4c1a046e3915e 0x1b8c3e9866705aa)) (q (w 0x3fc46185910aba 0x15941e28281118a 0x4c40a2850b0136 0x49442080b90166) (w 0x298c18c838914e2 0xfc45984630a1e 0x18845d9455d8046 0x1c4437f89890606))))) (q (q (q (q (w 0x91c19087d10e1a 0x22ec2ae861918f2 0x2314233856f1162 0x17ec2b283c50502) (w 0x104c2a58523058e 0x4944208131115e 0x5144308a6314e2 0x142c18c84110712)) (q (w 0x10c231850f01fe 0x230c04d88bf08e2 0x22cc011808d116a 0x161a098c8b9007e) (w 0x104409885a914fe 0x26c2b282c70632 0xfc45984630a16 0x4ac43041318046))) (q (q (w 0x1a407f8bbf02b6 0x17e41198ad4828b 0xd843e98c370cc2 0x16142c8827f1342) (w 0xe541f48120858f 0x1dcc24b84c10a96 0x1b1c3618365144a 0x21841638be90b4e)) (q (w 0xbc46281db067a 0x163c2c2828103f2 0x10c45c88b11176 0x159404688b50ade) (w 0xf4c20f81310136 0xfc4598419078a 0x23445a81090046 0x108c4d4402f8262)))) (q (q (q (w 0xbe45c802f0213 0x26c0178bd5150d 0x22cc01188b9011a 0x17f4609402f807e) (w 0x17641b385750b22 0x5142e08423083e 0x1aa43ce8afb0a96 0x27343f38a0f0ee6)) (q (w 0xebc45f85571342 0x22e4285850f137a 0x22f4011803f1166 0x2eda046c8c3005e) (w 0x2a9c2a58ad10846 0x26843f387730f3a 0x22e418a88bf0aae 0x158c01f88b30046))) (q (q (w 0x234461802f117a 0xfc18a88b2811b 0x26e01785630046 0x2edc57f86cb1785) (w 0xa0653186ca8263 0x19d4163c3f506c9 0x1894210863d074e 0x309414084630a12)) (q (w 0x218425b8bc08503 0x2d9c3e68c7518d6 0x22d427084df0e46 0x22c445d81310502) (w 0x23424f84f71172 0x51407f83470e02 0x2a9c2ab879d15a2 0x273435480430fce)))))) (q (q (q (q (q (w 0xbc45e809b117e 0xfc45980231186 0xbe2f783fa8047 0x1f42318c99083d) (w 0x108c21a87fb0242 0x1aa421b854b154a 0x22ec4d089cd0ee6 0x15bc28b85191162)) (q (w 0x8c2af8b891182 0xfc45988b90086 0x157c5c4802f116a 0x22dc021803f1166) (w 0x2b0a017c0231172 0x10e44608b890c5a 0x2fdc2458a910ff6 0x2eb4462408d8846))) (q (q (w 0x107c5a183670c92 0x2a943fd807d083a 0x8c01f88b31182 0x26e45c854b0846) (w 0x19ec30985b30a81 0x8c028809b0bca 0x108c021851b1082 0x51a028c8b90a96)) (q (w 0x5ac0b380830162 0x1f41ea886100ce 0xd9c20f84191552 0x15e402884630982) (w 0x152c211808d116a 0x27343b986a9086e 0x210401f88b31342 0x22e4021820d0a36)))) (q (q (q (w 0xbe45b802f0046 0x176430080bf0cf5 0x10740e183af0b82 0x1fec51a807d0dae) (w 0x152c5528423086a 0x1aa44fb870d0f3a 0x23044e689a10fce 0xfc45988b11176)) (q (w 0x145c28c80230c36 0x14645f88b90086 0x14401f87591165 0x22dc011802f0ade) (w 0x13ec50f8638811b 0x1bfc51584c108c6 0xc6c05f88af0e1a 0xd943278679175e))) (q (q (w 0x18641b3837d048e 0x11fc01f88b317d6 0xbc2b780510e2a 0x22e402188b70046) (w 0x1a42090c08d116a 0x275407080db00d6 0x1a6419e88611306 0x19b446282e50f7a)) (q (w 0x22ec1a5824905aa 0x22bc4e3887d1162 0x2ebc18d80bf03c2 0x193c38b8679023a) (w 0x152c3fd83650efa 0x484211844d088a 0x1c5423f808d116a 0xfc459856f00a2))))) (q (q (q (q (w 0x22e402188b70046 0xf241b24051805e 0x2fbc245837b070e 0x10741b384c1116a) (w 0x118c3fd807d083e 0x8c460809b154a 0x152c211803f1166 0xc5c2dc407d9172)) (q (w 0x1fbc046c3650be2 0xf7a04dc56117de 0x2eec0468c1f06c6 0x87435040bf8136) (w 0x26940f0834d052e 0x300c27c85c5048e 0x17642f98619118a 0x18f432486510982))) (q (q (w 0x1c941b38c530752 0xd841c98beb0102 0x26c45a80bf06be 0x1e742a5842300fa) (w 0x1aa421b89f70e1a 0x15844e689a10fce 0x21f445888bb00a2 0x1464011803f1166)) (q (w 0x22fc45c80430a2e 0x2312017c8b7005e 0x14631e8649164a 0x310c32482010239) (w 0x22e402188b70046 0x180c1a7402f805e 0x2624386854b0cce 0x273450789a113ee)))) (q (q (q (w 0xbc03c802280fb 0x28442798aac80f3 0x19e411985f90103 0x79c32483170137) (w 0x79c04d8674817f 0x28445db850a8137 0x1b340a2411d878a 0x1fec615848d0a1e)) (q (w 0xdf420f89a7154a 0x8c45c811d06ca 0x42401f88b3005e 0x22e4460809b0c9e) (w 0xfc459802f0046 0xe240ec8a588137 0xa94538828b1806 0x143c31c830d0172))) (q (q (w 0x11145db412194c6 0x120424683650426 0x19e42f985f10242 0x18b457841218cea) (w 0x106420f858507a6 0x4741b2837d0b4e 0x48432784610c9e 0xfc459802f0136)) (q (w 0x77c05f409b8046 0x22cc04d8a870c92 0xbc01188b9007e 0x1c341e7409b80f2) (w 0x300c2d989a10c32 0x18dc24082a506ca 0x22cc04085f90c6a 0x19d433c8233007e))))))) (q (q (q (q (q (q (w 0x273c2b088b90212 0xbc03c88b50046 0x26c02840818136 0x1302028c0230102) (w 0x81c2b886a10ea6 0x184c2ec84650b82 0x19841d783e90b22 0xb9c1728be70a96)) (q (w 0x10dc4fb89890f3a 0x283c3f389a50d52 0x22ec19a88af139a 0x22cc45c887d1162) (w 0x22d44e788bf007e 0x18f445e802f00f2 0x2341c98649118a 0x26c02880810c9e))) (q (q (w 0x2692017c0430046 0x231431e802f0f7a 0x118401180810c92 0x22cc040864f00a2) (w 0x107a011c023007e 0x2f0c011402f86fe 0x22e45da88b900f2 0x10e23684c48047)) (q (w 0x29c2028c46d0981 0x268454c407987a6 0x22cc07389aa8103 0x19ba011c023007e) (w 0x195433c403f8caa 0x26e0688b5c811b 0x2fe011868d1181 0x19da084c6510cf1)))) (q (q (q (w 0x183433a411d8ca2 0x1e8a090cb270ca6 0x48433541318e82 0xc12090cb270ca6) (w 0x1a3c01141458d56 0x1a3c2a688b8828f 0x51c45c41678046 0x51c09080be828f)) (q (w 0x8e011889b02ce 0x9fa05fc10d0a05 0x28cc33141478abe 0xcc05b81a882cf) (w 0x70e0c7882082d7 0x122426b84170a29 0x79e17488dc83b3 0x1082106c55f0bad))) (q (q (w 0x84e58683870a12 0x1a7a140c38709a9 0x1a7218ac10f0226 0xd2a18cc111022a) (w 0x29521e4c31d05c6 0x3c44143cf88a6 0x8ec2c643fb8022 0x105e11e86168827)) (q (w 0x19ea1fdc00b07f5 0xcfc4314465865a 0x135e069882088ff 0x1082279c33f1159) (w 0xa9433c44fb810a 0x150602587368a2b 0x142a2aec61b0b05 0x19e22bcc5110176))))) (q (q (q (q (w 0x17642ea4583865e 0x22e045841e8bab 0x17be28387550981 0x27322fec6ed1899) (w 0x8bc33d46cb8d1e 0x7e40ee46e3845a 0x1c5611686168ddb 0x1cde083853502b5)) (q (w 0x2b4a3a3c37d06c9 0x2245694753866e 0x173c4f482c68eab 0x1d542104759967e) (w 0x1d5651c8ab9070e 0x142a3adc2470489 0x276c3b4c36508f6 0x11ec55c8b131472))) (q (q (w 0x111c4ed8a3906ca 0x276a220cab90882 0x1dc20e47758a16 0x106a3cbc4411572) (w 0x1dd23d5c38700f6 0x1dd651c89db0912 0x1eac3ba8797112d 0x1dd62208ab91472)) (q (w 0x1ee1c3807b083d 0x225a3cbc4cd1471 0x1eae51c80e901de 0x28e455c837b0f2d) (w 0x1e745538ad08f73 0x122403d88968f7b 0xf4c2208a390f72 0x11063ba8ab913b6)))) (q (q (q (w 0x1ee6563833b15a5 0x1e5c1c38b07112d 0xd9423d87978a1e 0xf4c1e28a390882) (w 0x110655c89db0eea 0x225c1b283f51901 0x173c51c838706f6 0x225a3bacabb1572)) (q (w 0x1d64210802d00b2 0x11ec2b185d70eea 0x2aec4de8489090e 0x1664ed8ab91472) (w 0x1d543acc9d9112d 0x276c2448ab90842 0x2a5416147c59472 0x19c431e82d50c4a))) (q (q (w 0x77412247d18cd6 0x77619981bd045a 0x30dc33d833b0caa 0x2b4c57f83f50cea) (w 0x17402b8133024e 0xdec44b83650a22 0x15bc55c87c5070e 0x28e423d84870912)) (q (w 0xb6c4c647c593b6 0x1eac56387bd0e1e 0x107c22289e910ee 0x29ec43c8ad90112) (w 0x14242b78059090e 0xf4c44b8ac50322 0x11ec1b2837b0912 0x276c55c87c5078a)))))) (q (q (q (q (q (w 0x21bc22087f51472 0x298c3cb405995a6 0x6464ed8ab91472 0x214569405980b2) (w 0xe142108755112e 0x122455c805910e6 0x11064ed8a390322 0x15941b2816b0b39)) (q (w 0x110455d83c507a6 0x644243847b09aa 0x164439838513b6 0x135202cca391572) (w 0x142a220c4cd02d6 0x95c540470f878a 0x3444164755837a 0x108401687588f2f))) (q (q (w 0x64424487bd89aa 0x1f1655c8a3913b6 0x1aac18182750f71 0x18f418d86250f8e) (w 0x250423186750cf6 0x28e44ed8191090e 0x4cc47380590a5e 0x1dd453d851101fe)) (q (w 0xe1c5398563112e 0x2ae41fa87c5070a 0x11ec1b284870912 0x14bc4ed8a390322) (w 0x1d6420e477580b2 0x122455c87750dd2 0x1d6651c89db0322 0x2ae43ac837b0f79)))) (q (q (q (w 0x276c51c81910912 0xb8433889428eb3 0x1f1c37e82c105aa 0x1d4c47382750c56) (w 0x324562894108c6 0xeac26a87ab158e 0x11045aa8a7314f6 0x11ec1e2836506f6)) (q (w 0x1642978ab907a6 0x28e44ed8191090e 0x225c37487591576 0x122455c875907a6) (w 0x16651c89db0322 0x2b3a0c8c3ef08b9 0xc843a9c68105b6 0x1dd616d8b408eb3))) (q (q (w 0x6b23d5ca1d069d 0xaa414547b9816a 0x1f1631d86350f7b 0xc8416d8a1d0695) (w 0x121c31d47ed8d02 0x18d4154863a8fdf 0xa2c31d47fb890e 0x1dd23fdc4870ff6)) (q (w 0xcfc02c47758d02 0x163c0fc81da9083 0x210445b487d8b0a 0x226e16d882a912f) (w 0xd323f6c1870fd9 0x20b2457c3210316 0x63c4c648bb830e 0x225c29488b8917b))))) (q (q (q (q (w 0xf4428848979082 0x230642088b8917f 0x173a4c9c4890a1d 0x22ca4d3c5d717ea) (w 0x26c6460852d1082 0x163a4e7c05b0a21 0x20c02c49d9870a 0x5b60b680588107)) (q (w 0x225c09581d90f25 0x20c0b680591362 0xb6c40e40839362 0x5b40c68a9c82db) (w 0x1dc40d787fb0e66 0x22ca0b6c883110e 0x14b4420816d0426 0x3fc19c833d1182))) (q (q (w 0x225c0b7812d0246 0x210445a80590106 0x22d20b6c8c10a56 0x766460852b1082) (w 0x29c41e9812d0a21 0x121c28740eb81d6 0x76407588b28427 0x225c420805902da)) (q (w 0x5ba075c8c10a5a 0x20c075812b0db2 0x21f2041c89700b2 0x155c31240eb870a) (w 0x5be381862882db 0x14ae041816300b1 0x166041816500b1 0x20e1a88c8f06e9)))) (q (q (q (w 0xafa3b8caa70c51 0x122403c479384ea 0xa0445b850f0a22 0x210402c88b90a52) (w 0x19c44aa40598a56 0x135203cc2d505c2 0x159c550452b870a 0xea426a489786ae)) (q (w 0x210402c8b349173 0x80415582ee80b3 0x27a43ea48418cde 0x2a9c31547d586be) (w 0x16602c81d89183 0xd920ecc37f15c5 0x16942c3437f967a 0x276e2118b709363))) (q (q (w 0x1d62505c54f00b1 0x155c4984a1984ea 0xe461d48390943b 0x263250fc6530cdd) (w 0xcfc5994a2b8e2e 0x155c3134a398dee 0x29662d7861294ab 0x19da538c3090cf1)) (q (w 0xa8c4e185ed0656 0x2f4337820113d6 0x29ce32486370c6a 0x29ee2e883f10bad) (w 0x2122543c0e30989 0x2a464708869020a 0x23bc43b810510ad 0x2a962f485d09533))))))))) (q (q (q (q (q (q (q (q (w 0x2e7a554c0e316b9 0x1a743734ab98d16 0x2c3994abb8416 0x2c4434ac5801e) (w 0x1c2a563c011001e 0x2b3e008800b001e 0x163a1c6c59d0719 0x157c2c34ad38abe)) (q (w 0x2b8e2f9875495b3 0x2bbe10785ed0ba1 0x2bc649b84f11055 0x2c16473851b1089) (w 0x101a586c5e50c29 0x122c2684b25876e 0x2cce2ab88d49663 0xee61dc83b11695))) (q (q (w 0x2cd6268803501e1 0xd9259fc18f1031 0x2a925a0c45108ae 0x13c440c4b43841e) (w 0x2d9621685489697 0x1a625b8c5930c0d 0x30342304b898de2 0x179461a8ac29717)) (q (w 0x2e7e2d286149737 0x19ea38ac5f30e29 0x8b462a4bad8be6 0x143a5d7c5f3175a) (w 0x23c1ed8009026a 0x2a242bf824500b6 0xcc41958229154a 0x113c33d822d0c2a)))) (q (q (q (w 0x2c9c32987550952 0x23e2f988610cea 0xedc4e687410815 0x110443547558a66) (w 0x914031836708da 0x1d9c03484070a0e 0xedc4e687550e82 0x4dc1ec8533021a)) (q (w 0x23c43a8b5b10da 0x12a43298879148e 0x2c9c22786750c9e 0x20ec11882290846) (w 0x21a419588650662 0x17cc33d822d10c2 0x23e16d881880c7 0x1c5c1a5833b10c6))) (q (q (w 0x164437868f0d06 0x62c18d886100c6 0x19ec198883b0fea 0x138406240638be6) (w 0x2a0431e8b8b10d6 0x108c2a1867510f6 0x11244378059087e 0x21bc34786150b22)) (q (w 0x1fd40c580630892 0xcc441d822d037a 0x18e2f98baf0cf6 0x31209bc05f0269) (w 0x21ec30a85911696 0x1a3c2a186750c7a 0x114c02c886f031a 0x8b441d806308b6))))) (q (q (q (q (w 0x108c5d7867b0662 0xbcc31540638be6 0x8c62d8864c8317 0x6721ecc1931031) (w 0x2a2633c864d865a 0x189a552cb270a99 0x133443543c38786 0xe9c2718b8308c6)) (q (w 0x21cc1b289a914ee 0x18642c385f10846 0x21bc34781930c2a 0x159440c8aa500b2) (w 0x194c0fa81fb10f2 0x804338863d0c92 0xca456785b112d2 0x9d453b83c29717))) (q (q (w 0xbb42c3886310e6 0x25a4338856503ea 0x192443c863d0b62 0x1643478b8b10ca) (w 0x8021e1c2010a7a 0x21bc5528b8b8ca6 0xaac33c43c38786 0x19da5d8c655175f)) (q (w 0x2ec43374bb38bca 0xf0c5678bb58caa 0x2ede32a86748787 0xd925ddc3b70a09) (w 0x1e1c2ba4bbf88b2 0x12b4004838e8f0f 0x62440c438f892a 0x16b42c341899076)))) (q (q (q (w 0x2f26114867a9787 0x185a5eac55f17dd 0xb4426a406380c6 0x2f5e1e8841c85a3) (w 0x2f9e225807f0839 0x2db25f4c67110f5 0x208a4dac557136a 0x16ea5fac8f309ce)) (q (w 0x13844e44bf78756 0x20e427189429393 0x26ec48e49c99392 0x18c405e828c9377) (w 0xd8c22f428d8552 0x26ec494463186c2 0xea45cc49bb9392 0x138c4a043a9899a))) (q (q (w 0x4e420e4c0d906e 0xfe61fc80669823 0x18d405a82cf0f79 0x1ef654d847d09a2) (w 0x1fe2609c0d71031 0x65443747f982e6 0x19ea4eec9dd0fea 0x10b44654c1f8bd6)) (q (w 0x8142e94c2591b2 0x30d608288429857 0xd9226bc4d71199 0x12c451c46578cae) (w 0x1e561178794987b 0x270a5afc53516bd 0x111452c49c38022 0x2a1e29c8a8694b3)))))) (q (q (q (q (q (w 0x2dd2021c5310085 0x14cc44f4b758a66 0x2f8629d8be0913f 0x31ea4eac53513a9) (w 0x5cc6034c418a72 0x310e29c8c94980f 0x225a365c52f0d95 0x1a2c5b24897834e)) (q (w 0x31163478c4496cb 0x2aea383c3550e0d 0x61c50c4abb8346 0x1d660c387589433) (w 0x17ba4dcc6851371 0x15a45bd45ef8a62 0x31634380c496f7 0x3d25b9c68916e5))) (q (q (w 0x142079c0f30012 0x14b45b240518a62 0x25d6299897481eb 0x25fa192c6850649) (w 0x1ac403a4b658642 0x2409a46b18d2e 0x3444114009800e 0x313619d88c71897)) (q (w 0x1bb262cc5570aed 0x85a01bc0370b02 0x317e2e580610456 0x10741b383af0bdd) (w 0x161c2ce85ba8bdf 0x173c03082148b3b 0x1b740e545bb8ba2 0xfce1f985a098cf)))) (q (q (q (w 0x16864a9859312c1 0x1dea639c3330cf1 0x31d6005800f0022 0x24721c6c38d0b1d) (w 0x31ee4a0892b0086 0x18a640c3b70b8d 0x12a426840638be6 0x321623686249907)) (q (w 0x2c0078011035d 0x322600881a8990f 0x322e4098431122d 0x198a384c6d30e11) (w 0x2245c74c8d8b26 0x323e2438034971f 0x40608181010d3d 0x1442081c0cf0d3d))) (q (q (w 0x315c39241298252 0x325e1d58670992b 0xe3264ccaa70c4d 0xdbc43441d183a2) (w 0x327613a82c09937 0x327e17582ed190d 0x1eaa650c33f103d 0x4440e47ab8d02)) (q (w 0xc1a651c00b001e 0x142c07f846302de 0x2c3bf416f8a22 0x6aa652c011001e) (w 0x222a653c0110016 0x32a6008800f0016 0x2754655c1051099 0x169463c4cad82b6))))) (q (q (q (q (w 0x32be324866c98f3 0x32c648683b71255 0x20a2655c1171955 0x31a2659c0e301a2) (w 0x2c5044cb58d0e 0x19a65bc00f0022 0x14e0a6814900a6 0x20ea0a6c6871351)) (q (w 0x21a265cc10d022e 0x211265dc5330a6a 0x32cc26b4cbd820e 0x32fe068883089af) (w 0x3c008800b0e5d 0x2b160088ac49983 0x258a661c44d0c31 0x14ec5f14963874e))) (q (q (w 0x33161d3854c97c7 0x1fe2663c0e30585 0x5f44164cc9820a 0xb6c0be834a9997) (w 0x79414c81b4999b 0x195452b4ccf8ada 0x31ee21b8c7a99a3 0x102c1b783b7129d)) (q (w 0x1a244af4cd3881a 0xb745fc4cd58d1a 0x335e1b7840c97f3 0x2e5646684d71729) (w 0x2e8a66cc3d70bad 0x75c5ef4ba389da 0x336e01081cc97bf 0x20a266ec4d710d5)))) (q (q (q (w 0x1fc5eb4cdf82fa 0x338e034841e99c3 0x339634c86db0399 0x170a2f0c3ed0bc1) (w 0xf442bc4ce78f42 0x33ae1e9816a99d3 0x1a42676c3d10061 0x16943364cef8226)) (q (w 0x2f0e0e78bc28cdb 0x1a0a5c0cb811999 0x6146024145828a 0xf1c2e94cf18a5e) (w 0x11d43154cf38bce 0x285c1e886f699eb 0x18ec54d849099ef 0x33ee06f869099f3))) (q (q (w 0x71467ec2050489 0xaf4180806919ff 0x1b0c37986ff02ba 0xcc444742bd8e1a) (w 0x16a45864d01865e 0x32bc5fc89289a07 0x1a3c68081ff03f6 0x10cc64a4d05848e)) (q (w 0x247402c8d04992b 0x192450a89289a0b 0x341433c8d078c7a 0x1a3c1a787111312) (w 0x341612382db123a 0x192449489bb1349 0x2ea24ddc0590c7a 0x3112684cbc105f2))))))) (q (q (q (q (q (q (w 0x16448e8cc912f2 0x33f24bcc32105b6 0x17044914c4580d2 0x17642aa83af0b92) (w 0x45c288891a9a17 0x4244474d0d81fe 0x4e401741099a02 0xf4c240836513ea)) (q (w 0x223e288850f1422 0xc1430385bf0ab5 0x248418f85930eee 0xd9c1c486990f02) (w 0x1b401c86910d3a 0x49c0ab89f500d6 0xae450b888f01fe 0x246c13482731342))) (q (q (w 0x25dc54289830582 0x1c4c36186f30dfe 0x1a34494834f0e1a 0x7f44928caf100a) (w 0x96c0ff81fb04b2 0x3414371810903c2 0x23dc123823b047a 0x186c435888d123e)) (q (w 0x19d201cc8cd05b6 0x341c0fec6371a16 0x1e6c4c481591a1a 0x16438687110d86) (w 0x26ec33c4259923a 0x1a3c12c8ccd0636 0x20a416d84d7123a 0x4fc2a74259919a)))) (q (q (q (w 0x21ac4c1891b0a22 0x16fe4d58a1684d3 0x9a40fe864f1342 0x333438686c30f36) (w 0x964466882909ae 0x8020fec31b10d6 0x1a2449482698c92 0x2e020fecd0103fa)) (q (w 0x20a416d84d71a12 0x24a434485bf119a 0x7f433c86490c9e 0x7f6471886b04b2) (w 0x1abc03a80911605 0xc1413980490d2a 0x14ec3ac87ab003a 0x1b0c37f87f902ae))) (q (q (w 0x223447b83490e1a 0x25e416d81050642 0x966435884b1052 0x1fb40348cff0609) (w 0x1b0c37f87f902ae 0x1582139c1050642 0x192451f8ac303be 0x1a243468929124a)) (q (w 0x91c139870d199a 0x212c414832104b2 0x238c0fe84d710d6 0x191a12cc86b119a) (w 0x1b6c34c4273893a 0x8d611a83f88b7f 0x99c13a8259124d 0xd2212cc8cd11c6))))) (q (q (q (q (w 0x21ac26b8247159a 0xfe6466882905b6 0x1d4c16d82bd1999 0xaf641488cd09ae) (w 0xc5c2f982010211 0x3e2084c9290c92 0x24c0368897053e 0x18a43158805049e)) (q (w 0x249c2a784630336 0x44c48d821b0a1e 0xd2408480ff021e 0x1c340ac89830602) (w 0x1aec3548701154e 0x249437d86f50de6 0x1a341608b5d123a 0xfe415e868f0d12))) (q (q (w 0x21ac26b875305b6 0x3322049c829119a 0x24c42581051146 0x20a443584d70ea6) (w 0x18f461f4093919a 0x246c33c850f01f3 0x1bd407f8117154e 0x1dd44938c9d172a)) (q (w 0x135c07982470072 0x233441482db10d6 0x24c190884b0636 0x26ec0cd82348073) (w 0x2bc34481490296 0x1f14494800d0172 0x19ec3178649051a 0x20a416d81fd0cf2)))) (q (q (q (w 0xc84425831b119a 0x2be47182590126 0x912084cadf1729 0x1a4102892103ae) (w 0x55c18389f50aae 0xf4407f81251246 0x285c287850b07a6 0x42443589831236)) (q (w 0x18f4313862908c6 0x2a9c4c1891b0cf2 0x1bec37a86a90e02 0xe40578927193a) (w 0x24c18d83211096 0x238c41484d705b6 0x337c12c886b119a 0x18f4561403990d6))) (q (q (w 0x2be32486788127 0x2b7201cc33f0071 0x3232084c70d0dfe 0x1b345f041498d0a) (w 0x15ec1cc85a282af 0x116c2a841fd8aee 0x9660878cee846b 0x36467d428d8d32)) (q (w 0x1a6436b8558853f 0xd263958474857b 0x11821fcc5f106c9 0x9cc31545a38ca6) (w 0x1f3c2ac82738c4e 0x18be34c86a10dae 0x22d2366c55f14e5 0x190431340398072)))))) (q (q (q (q (q (w 0x1b5e3c081b50ab2 0xa2a37fc3631789 0x193c33c4753817a 0x1e6e2f286168eb3) (w 0x2ff23d5c1710a9d 0x112430c47ed88b6 0xf442cd89a690d7 0x1b543af84f4911b)) (q (w 0x89c11785d289eb 0x18642fa8c7e8ebf 0x114c5df45f58c2e 0x22d22fac5f5111f) (w 0x19da451c0390676 0x18aa4bcc2ad0556 0x3dc2a149bb8aae 0x26240498662959b))) (q (q (w 0x2e061a58adf8e22 0x2ba25cac2291759 0x12843224ae988b2 0x178a322c6630cce) (w 0xf9c2f14bbf97e6 0x169c22c861887cf 0x114e229854297e7 0x155c3f3879d0b8d)) (q (w 0x31fe208827e987f 0xd92657c44b17f9 0x279c5b845b38b66 0x285a4f3c6890b26) (w 0x27044d54cc9867a 0x33be0cb854e99bf 0x9f267dc2dd1085 0x1bc62146ef8dde)))) (q (q (q (w 0x1a5c35f811e99ff 0xfec2d888d8823f 0xd441aa84c88d7f 0x69405486ee9a03) (w 0x3416127834e8ddf 0x2e4c3d74d0785b2 0x1c241934b9381c6 0x1a62384c293064f)) (q (w 0x1cc08f4d0985ae 0x18cc5394d0b80e2 0xd942da86708c67 0x8cc1168b9e8b6b) (w 0x34362d6858c94e7 0x11342d882610c31 0x1ab40f388209a1f 0x12c426b8c1283cf))) (q (q (w 0x329e0078ca69827 0x229e453851b1689 0x12de3b384b70a05 0x1425a2c72906ed) (w 0x12dc5e04d1186ce 0x1ff225bcb4d139a 0x174a689c81505ba 0x41c4994d1587ae)) (q (w 0x1a443d34d1790ae 0x346e4968b669a33 0x148629185210e49 0x12da291c68f1239) (w 0x15a433044b7822e 0xb74602491d8ada 0x19c268ec87b10c6 0x38c4674d1f8b4a))))) (q (q (q (q (w 0x1aa439b4d219236 0x29141f185048e6f 0xf8e28c87e718d2 0x1862691c117118d) (w 0x1adc0724d258b52 0x1ade19087f281cb 0x349e1a8835317c5 0x140a694c2750509)) (q (w 0x199a051c5050146 0x34ae34782dd09c2 0x1a722bdc36f0af5 0x33ec42d4d2d8092) (w 0x232c16e891899f7 0xfec16e8c749a5f 0xcc41978ac69a63 0x2c008874e9a67))) (q (q (w 0x11b43154d35801e 0x6345b24d3784ea 0x46c34e4b658d1e 0x1cfc55c411b8232) (w 0x27042da473f86ce 0x144e23185128b6b 0x2dd269cc4670e35 0xef42834b758a36)) (q (w 0x89c6534d3b822a 0x211269ec1ff044f 0x23ca5bac8ed16ea 0x34fe47588ef191a) (w 0x2df267cc9c319f1 0x5e44534d4182f2 0xf660c283d8914f 0x33e60088c8719f1)))) (q (q (q (w 0x44007800b1125 0x5fc0bc88169a87 0x13c448c41898312 0x13c44794d45904e) (w 0x270c51f4d479046 0x17f625185fc9a93 0x260a6a5c5e50b75 0x26a26a6c043144e)) (q (w 0xfc430b4d4f885a 0x196032814a9aa3 0x28325d2c3d51749 0x2fdc43f8c4719d6) (w 0x16741c28bab04fe 0x21fc25484ac8b3b 0x2c6444ceb870a 0x17dc1ff4c89801e))) (q (q (w 0xffe33c867b0cb2 0x1962582cb0511c9 0x10d42fe46599906 0x2d344dc87d30866) (w 0x17f62c989a1029a 0x175a641c10711c9 0x138c4924d538356 0x138c4714d55906a)) (q (w 0x6846674d579046 0x304e1598c12999f 0x335a699c32d1a65 0x14cc5924cd78a6e) (w 0x14be2978d40964b 0x2e8a69dc5351a75 0x1a145b8452d8a5a 0xfce2b483f296e3)))))))) (q (q (q (q (q (q (q (w 0x2aa25d1c1a31861 0x15ac2f04aa98a72 0x2e8629c8ba08bc3 0x346a294c529114d) (w 0x15ac5df48a791f2 0x26563438994977f 0x33c2298c53119a5 0x69454f4c318d1e)) (q (w 0x55e29d8156953f 0x2eea296c6870a59 0x193c5f64bbb8a66 0x2fe63448bf899a7) (w 0x2eb22fac25f0be9 0x14cc0514cf18662 0x346e2178cd68147 0x21ca6a0c22b194d))) (q (q (w 0x27e466b4c9b9936 0x356e5fa88e29ab3 0x5ce43b817310ad 0x24ba6aecd0111ed) (w 0x239a6afc853021a 0x9ea6b0c8e309c2 0x5cc41a427b800a 0x15dc012808282e7)) (q (w 0x35961b38a3c9ac7 0x8e62e982390839 0x16726b3c4871731 0x2eac4ec852b03f2) (w 0x2eae08283028b3b 0x257c49284e1127d 0x35ae6b088f29ad3 0x28ea6b6c51b126d)))) (q (q (q (w 0x10b466b4a3b81d2 0x35c60c988229adf 0x35ce1bd8a1106c9 0x336240ec0b31039) (w 0x11f431c4cd98422 0x35de19d80229aeb 0x35e60c68193102d 0x34b26bdc1850e15)) (q (w 0x52a696c1b50036 0xc7c35042a7854e 0x35fe0398b529afb 0x18aa6c0c33b1189) (w 0x30626c1c1a5034e 0x11b44dd4c1980c2 0x36162548ac29377 0xd92682c2e71a09))) (q (q (w 0x2e5455b4b6b96d6 0x2ada6a5cd4b172b 0x16e26c3c1af0356 0x2fac20c835f07e2) (w 0x26843868c649b13 0xaa6154851498cb 0xcca029c19f00a5 0x2ec31d419f8556)) (q (w 0x64c3f840b98172 0x11c469c4515832a 0x153457a81389a73 0x363624081389b17) (w 0x162639cb5918e5 0x26b433d4d8f99be 0x242a6c8c05906ca 0x32ee65d886d0a76))))) (q (q (q (q (w 0x364e21e8cd30271 0xcf452ec33b14b9 0x365407782809b2b 0x365e19d8a609b2b) (w 0x14ec4884d959b2a 0x5f44134d9990e6 0x21dc29d89149b37 0x365619e8d949b3b)) (q (w 0x367e40c853b104d 0x3686497853510e5 0x222e385853b1115 0x21da6d1c3d70a15) (w 0x21826d2c9330a6a 0x35d2430c8b70a6a 0x14d440c4d758c9e 0xba43534da79056))) (q (q (w 0x2c826d4c6810b26 0x153402c464b8c96 0x218619d88609b57 0xd2c4c686b70ffd) (w 0x27d429c870a8d6f 0x248429c8872931b 0x249429c887693eb 0x298c5708bec9b5b)) (q (w 0x3437b8a1717ba 0x303e19d8c0e9b5f 0x297460782f505a5 0x6dc0d681bb0352) (w 0x36544458cdf1b2a 0x218452e8a3b00b2 0xbd6589850a85a7 0x14d443a4b1388f6)))) (q (q (q (w 0x15c6084c0f9262 0xf4c531851108f6 0x8cc1ff4c1180b2 0x11ec61b85f90382) (w 0xcc403243ff96b6 0x674063800f024e 0x196006861d1796 0x29741698c111b2d)) (q (w 0x17e61e6850a85a7 0x244a52ec53b122d 0x21e2608c8750a76 0x11ec5cc4a5d94ba) (w 0xb4e16988609b63 0x21e2430c2e91b4d 0x24626d3c9350a6a 0x1ada494c9290a6e))) (q (q (w 0xcf416946b78d02 0xb4c579805885a7 0x36d60968af89b67 0x2c9a664cdb31991) (w 0x33246d98cbb1b62 0x1641698dab08aa 0x2bfc28842d3867a 0x6bc4ec4aff87a6)) (q (w 0x16c1c287b50882 0x14ec432405b883e 0x17e45ad4cc991c2 0x22cc29988b68bf3) (w 0x200c29d87f48a67 0x368e6d18b5a916f 0xd9423d8a3b1116 0x11542278a171976)))))) (q (q (q (q (q (w 0x36ac6ca80590892 0x36de23d81389b67 0x238e471853910c9 0x36ac09c847b10fd) (w 0x36e66cb82d300b2 0x2e762ec831b1739 0xcec33a867912ce 0x36942a78ceb02e2)) (q (w 0x108c16986811b72 0x36ac6cb844b1b66 0x10442bc4db980b2 0x2f146d7827f131a) (w 0xb4c6d98d950aca 0x36ac6cb843d0886 0x9fe6dc86f700b2 0x267c33c8b9d0ce9))) (q (q (w 0x14e43fa8b3f04fe 0x4e419d89671146 0x36e437b8dad066a 0x112c6d984230d02) (w 0x9fe02c8dab1b2e 0x259e09c847d10fd 0x1646d58d9705a6 0x26f466942d384fe)) (q (w 0xb4c37b81390902 0x36cc6cb843d04fe 0x9fe19e8dab00b2 0x9fc431853b1195) (w 0x14ee60d8b5a85a7 0x16461b89ad07fd 0x18a43818adc87ff 0x19ec07f863d0636)))) (q (q (q (w 0xfbc4d685110cea 0x9d402c8c4906ca 0xc6c07f8adc967f 0xd7c1f78d910a22) (w 0x32416a8c9c973b 0x2e741b289e9192e 0x18ac3e386fd0d56 0xffc59f8d990aae)) (q (w 0x30441698a5d04ea 0x11ec59384630aca 0x36ac02c8a170a76 0x26b42cf8510967f) (w 0x164624836507de 0x19346c8459f942e 0x36ac2a78b4106be 0x28ac3e34b9d80b2))) (q (q (w 0x19ac16a863d02da 0x2e741b283ab192e 0xffc0b8859f1b32 0x297459f8cc90a9e) (w 0x367423185651822 0x11ec5a088b7164e 0x1646d58a170a76 0x368c059888a8b3f)) (q (w 0xd4268888b8a1e 0x1642278b2708f6 0x1de44454a2b942e 0x1de650b803509a2) (w 0xfbc4d68c2b02dd 0xb846cf416f80b2 0x94c3ba488b85a6 0x19040d382bc8eeb))))) (q (q (q (q (w 0x7bc12685690b26 0x182430286290c56 0x1be437a8a85154e 0x17644f480c9193a) (w 0x29ac61b8a6f1116 0x285c2de84230d02 0x9d402c8b41116e 0x5ba126ca5d05a6)) (q (w 0x5be02c89ad157a 0xb5464e863d1561 0xeac64b80c90cd6 0x9340b7836513d2) (w 0x36741698a5d04ea 0x1de423d84631456 0x5be50b859f1b56 0x5bc664833714c1))) (q (q (w 0x93659383fe82df 0x1c5c4c48c630cc5 0xaf634087bb0f66 0x9fc43185391199) (w 0x5bc17a8daa85a7 0x5bc02c8dab1b6e 0x110c63f850a87ff 0x1646d584490aca)) (q (w 0x14e43fa459f82de 0x94c35346f9900a 0x304c3ba88188f67 0x21e413a853902e2) (w 0x9fc01c88e30a72 0x112c37c8dad05a6 0xffc6d584490a9e 0xaf237cc16f00b2)))) (q (q (q (w 0x164c19b87d705ba 0x12a437c859f13ea 0x10f4225842317da 0x29b409c8dad05a6) (w 0x36ac224854f02e2 0x167e0b7805907fe 0x9d456e87030c55 0x14e455588790aaa)) (q (w 0x9fc01c88e3026a 0x4fc18680ff05a6 0x144423186790636 0x26f44cf82d38af2) (w 0x4e42a7859f19ee 0x1640b78dab07fe 0x33dc16989bc861b 0xc345058bc50ca6))) (q (q (w 0x110c21e83ff0272 0x1640b78dab0892 0xb4e01680f082df 0xe1426a87b504fe) (w 0xc3657e86f71976 0xffe40385350fe9 0x1ed44ec8b9109a9 0x1bdc65d827f070a)) (q (w 0x1a9c3ad8af68a6b 0x3c40168afd0b9a 0x19ac16a85910afe 0x1ed429a84d50cde) (w 0x9fc340838519d6 0x32ec6d281710dee 0x25dc4b987768a73 0x18f425486630fa6))))))) (q (w 0x218409c868117da 0x369c6078557087a 0x1bdc2ce8da10b26 0x11246d28a670aca) (w 0x5bc65d80591b56 0x167c29a8d8e8b3f 0x32ec2b28dab0892 0x29ac16f00b2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(4,837756402579759239),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(17,1425502),(23,936862535436583047),(24,114363102478471),(26,14430126215),(27,128106460790951),(28,117660227911766),(29,1013422079767593088),(31,16711614645),(33,12618090910408166268950),(40,12618090910408166268998),(41,554658799753401186965372698768),(44,1835103),(45,69823399119559065517736070),(49,1085464278830661662),(50,5050894461684005219645872028123275),(60,8560325134194445836313),(61,968388282986668167),(62,316949224232501754411876810784),(64,38690090848697360352739384),(65,247614002861602096447494873094),(67,1342130966025822218),(69,936862535235526815),(70,16711647413),(71,86865244250142),(73,16175161461),(76,62871706699349633019265160),(77,232749654376493142173167067150),(81,57491443542417847953778846112267059206),(86,916177787583101432530488442964),(87,16712097980),(92,133605830647955),(95,104575551798932480008347677),(98,299616552193190518950048956448),(114,118477903405421912725274630),(115,123709353738368),(117,69823804979453883109982342),(121,117659959279767),(122,12987016787981905813536),(123,1085496717980950733),(124,1666466566462398514),(128,123615100178952994481725446),(129,1012654900665982928595003260938),(132,11843327642267988451354),(141,122407096840672632358789126),(142,133606502006965),(143,1825580289944514897476308764278790),(144,136905372737745),(148,120410080764061),(152,2974031),(155,7490215850328657715346),(156,123709286916303),(162,4722789854223926640666),(163,74962367014719950362837190),(164,13872496542763753201720),(166,4464548966684519170080),(169,2596381185873150654672487250575377),(171,4722722284834474115089),(179,7626800096939074717809861051875424),(181,116009685147786),(182,13651113095330943262802),(183,133055605096543),(185,1080950782457413665),(196,86871888371745),(197,1896078671618916402),(200,8265082710607321956496),(207,851282596570955932),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,129207314391179),(218,14905419600110310195234),(219,92918531571846),(220,95117554827398),(221,99515601338502),(225,100059182276625),(229,1324087979945549830),(230,1324114368224616454),(232,69823804974949733793865862),(236,1085481323139809415),(237,819750800968704134),(238,38219138714800128892264596842663231622),(239,136905574195431),(243,16644489273),(244,1121523315976560841),(251,3039575),(254,891425031574052344718489354278),(256,16712106153),(261,1342104577746755594),(262,1094503917571096746),(265,133605361377434),(266,837765199746654346),(267,1053944578930204810),(275,98967926169768),(280,1121528812326559913),(282,132506251952273),(284,71335294263840300300902575),(294,41210976791880424307814200414297505887),(298,277328793864097631546246447120),(300,117570471193471488694116358),(305,833263249520951440),(308,16712097961),(313,112443752355270242096021554),(317,1338782651207984607975840436797446),(318,11289920815357093109778),(319,1499231),(320,118211392749703),(322,4722789854223926706202),(324,86441553801713007995387935),(325,837769598330101906),(326,16616688732437931716369072554770653190),(335,117570471175457090184601610),(336,126034796609696959604080660),(339,6936791021664173506700),(340,1482931),(348,133605360902291),(350,13614242119133541367840),(355,130306356682952),(357,1666466560019677234),(360,118210789040295),(361,819742003734659215),(376,16644513974),(377,3449203),(378,986406529988698319),(381,109411771653769707727052827),(389,1044962120431968425),(390,69823509831548705099202655),(391,133605830860978),(393,15772237997),(394,123615100291544634567647238),(395,16712098028),(396,122407096840658888262115334),(402,500915750973232424705161973518060919259202),(403,247606446115881701997610811420),(404,16711639221),(419,1630361895557636173),(420,14942268070955837972498),(430,14794739153262386675778),(442,12027664488512367419398),(443,12027736546106405347334),(444,12027736550504451858438),(447,1094495119666118810),(454,8523413693231168536710),(455,599232500292500700848365093064),(456,1049465171377447046),(466,12322848430735546228806),(468,1049465171444646094),(476,2028466291749516073564784185065478),(479,12175256455500821782538),(480,12175328513094859710474),(481,1121528809910419486),(484,11806492700365566509081),(487,132504909906065),(492,10603995169),(497,38689205319406831163146266),(499,1639371844329496620),(505,297137347494716228791800496162),(508,132507057684680),(509,819754099772031030),(511,981871589849817104),(521,1044962120431968431),(523,1085497266528444559),(539,3514711),(544,118210788909194),(553,9187564045973952462993),(560,132505379938511),(562,15839223965),(570,12470404365078758055954),(571,12470512451469814947858),(572,12470512453668838203410),(575,100067302621214),(598,1089990971021230278),(601,299616552599009877521965965362),(603,2596388618048186549767325564010527),(606,1117021357562339383),(619,117659958239255),(621,122408203798455938494070850),(626,136355684163789),(633,12215115830),(634,2434136767347830231678982132613144),(637,932356186829086859),(640,1085485721589465289),(649,120410080493651),(650,9664471073),(656,123314123386407213708361757),(657,123159664664662),(660,316941969865886791146456473629),(661,127008023109782),(662,12987052816778052313120),(663,10551974491763392094230),(664,827014676888993628745944915982),(665,119860593279071),(666,133056611729503),(668,338961451468487409833051067969540809547856),(669,1053962723422511310),(672,262466865186225991416331493382),(673,136905037021384),(674,6937391252185562137352696987500616),(684,194620672491619),(685,194621209395299),(686,124807925784691),(688,15705358563),(689,16242229475),(690,16242262243),(700,14698496147),(701,13208332681419566997542),(705,16376045725),(709,8892389116998885998797),(714,1085496718383653076),(717,1058470171944501387),(718,74962330121229603585056975),(720,9150675058121249792105),(721,1121531013564604623),(729,1085495617529675945),(730,9187559539075454533801),(732,9150670557827942711496),(733,8707921672960638042284),(735,10884029392041627942946),(746,132502963200081),(752,32947139713123221101887532),(753,1639371844329504812),(759,4219253764885110406635521900691482),(762,1121528812594897041),(764,1053962723422486667),(766,174244678749431240544524034151255879729184),(782,136904768413877),(783,127008022642823),(791,503637843795665278203456558679590902759458),(792,1080981022584717456),(793,9187573052623585460403),(802,931043344366741608341088698420),(803,1675405039931916340),(805,9187573055373639852232),(806,851283144716042384),(811,134703866249397),(812,9150688575523980214422),(822,1121530463808970936),(833,28992077918),(840,14351864145614343323654),(841,8486466158039661658246),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,2312442300355490579888528234397714),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(849,936862532081139847),(850,3449143),(851,38689795660247137419395104),(852,3514655),(853,3547451),(854,16643465271),(856,193138594659002634868287946758),(859,792337845949288187664567566368),(861,3514649),(862,3547417),(863,75264229273503114548084790),(864,136905506611381),(865,3383583),(869,28723388447),(870,1121529913650503862),(871,14499591230488700059682),(872,262473513392650549699564290058),(873,14794739135668052885538),(874,14499591248083033849922),(875,549957784193497929607120731413282958934050),(876,120406859243667),(877,3186983),(879,1855553418979311648),(881,1450157),(884,118211460325511),(885,3186995),(886,1049465169229701254),(887,282270278373146871828672757766),(888,3187015),(889,3383607),(891,119861130018911),(894,3547447),(895,1121528264315805896),(896,3416379),(899,282280555275775397087943393298),(900,247606446115877198397983440924),(901,711649014735487006),(903,120410617798861),(906,132505111339181),(907,3547457),(908,3219787),(909,2028448957264014187361744988487686),(910,1089991520709935306),(911,14647165200672710262850),(912,3285353),(913,14942313105852063088706),(914,15052993570294320398402),(915,1090000317138518221),(917,3318099),(919,1035908187906162790),(920,1121528813870399662),(921,1089951383434608754),(923,15827716260403152658446),(924,7627077366491404415415201427030088),(927,911193692718559914615343013959),(928,3514703),(931,1040448076048335047),(933,3187027),(935,1080944184179867760),(937,950361788171845811),(938,4722848418062922276878),(939,289712427268365160154757873716),(940,16309199036),(943,129206173704365),(944,3383643),(945,2842911),(946,13355960682703672369226),(947,3514715),(948,986406529585987784),(952,1878064824006098994),(955,13208413754460270772294),(956,8670956118424430035039),(957,1116972981198831736),(959,1053922586415644778),(962,1121530463809020113),(963,1508763056686776390),(964,4722789853673566847002),(965,2941275),(969,11437499272096421175334),(970,130307833077937),(971,1008859096780365847),(973,132506923434160),(974,3416427),(976,3481963),(978,1099010816068944045),(981,1843233),(983,10551929453568162258970),(985,38689795660247137419264017),(987,1085497817022742734),(988,98416425255046),(990,1094498968695120058),(991,118211594076231),(992,35063092006408789468790858),(994,8966135548799832473746),(1000,616564261504849560192244039702),(1002,8634058129426230091926),(1004,38689205292378633242099729),(1006,3579060201952221806617),(1007,132506252337312),(1008,15101173963),(1009,1121529914053001416),(1010,24181431293125797785845777),(1011,27918336094),(1012,7302553858654636807934968194465862),(1013,1950129011422593056),(1014,132506251927697),(1015,1094498968963571890),(1020,86441664338046867269173273),(1021,73450582456316567458594962),(1038,698140964632444952),(1055,114363101438023),(1056,136905573769398),(1068,1089973374874959933),(1071,901329760518984575619112189995),(1072,981871588306313273),(1077,1085495068646301872),(1086,8523413684433464967302),(1087,127008023134415),(1089,819735405792378934),(1091,837749804301860922),(1094,8670987648569691291822),(1095,132505379938449),(1097,981864992377716826),(1099,29922832695026112912244742),(1101,119852807692343),(1103,100949254004974105169363023),(1105,14362820694),(1107,65889888668765151050661916),(1109,136905574195409),(1111,11806492700365230940177),(1116,128107534688406),(1117,123151745032221),(1118,11806425166162566520849),(1119,129207314800794),(1120,1878064273109434418),(1166,1693423836756484184),(1172,1117010369157464159),(1201,1094495120404390089),(1202,1639370194860736556),(1203,8966158075046252912847),(1204,136905372819625),(1205,12322934001327489499206),(1206,196819561537603),(1207,196819561537571),(1208,113813011112078),(1210,4722848418613416312911),(1212,15839207605),(1213,11843233051280771596310),(1214,9150621011627119288416),(1215,576512433376854048),(1216,1117024664016519257),(1217,10551947470165694996502),(1218,708176663915671796788658708502),(1219,14295916732),(1220,3449209),(1221,3088705),(1222,7895918112562423578719),(1223,8264979067335235330075),(1224,1094503917638443206),(1225,120410952908947),(1226,299616551934922587820161171488),(1227,1585320401054597151),(1228,10551974489564368805902),(1229,8486484160886587252763),(1230,8560329705974331457736),(1231,1103511116020621519),(1232,27717009502),(1233,711635265403674654),(1234,4722911482202540408888),(1235,8670987639222433071242),(1236,4722803383716452892704),(1237,15101231311),(1238,15906644173),(1239,8855148803293056737310),(1240,1121528813870399654),(1241,3481959),(1242,38689869460746878073749542),(1243,4722911475605470642232),(1244,4464634545523806421080),(1245,111829881547431942942285874),(1246,129207314825423),(1247,851282596369686674),(1248,136905305669845),(1249,98968060395688),(1250,116562259992721),(1251,3547423),(1252,136354474958935),(1253,269902968788123804504984715298),(1254,28723642462),(1255,120406859178123),(1256,1080949679992578107),(1257,792347517355773034457127649312),(1258,10551947470165694996494),(1259,10551974509357457203214),(1260,1040455773166624934),(1261,132502963167313),(1262,123155906691105),(1263,911162559004888571988586995760),(1264,1020099166546597750554042433568),(1265,1013423728900579470),(1266,1396182408629731366),(1267,931042135182645058132356423741),(1268,118211527385238),(1269,837771247731761298),(1270,2629947),(1271,132506923630800),(1272,132506923581642),(1273,136905574195401),(1275,3514721),(1276,3481935),(1277,123155906568222),(1278,15033442328),(1279,316941969902793790644325449754),(1280,2842939),(1281,1292566082363932698),(1282,123157785616442),(1283,123159933100122),(1284,1008886590141939808),(1285,1310815),(1286,1040449725382910154),(1287,28186771550),(1288,120410416455834),(1289,11806492700365767835677),(1290,13872496542762679066649),(1291,117661569892447),(1292,34760122461037210118594582),(1293,2629943),(1294,8634058074443668545626),(1295,16711852216),(1296,12654984380961251581974),(1297,1292563883072208918),(1298,3449175),(1299,2810143),(1300,232759326963731751916523438102),(1302,2547999),(1303,9150593984536427307062),(1304,2892119),(1305,1117015865104793657),(1306,14315123807345938333762),(1307,16712097976),(1308,14631485535),(1309,120410953146515),(1310,14430027799),(1311,136905506963634),(1312,1094504467595583658),(1313,819742003734659211),(1314,3416411),(1315,136350046101534),(1316,136905372737720),(1317,136353804197974),(1318,16712098024),(1319,2744607),(1320,2068998919981883390543564107759622),(1321,136355549806721),(1322,13651113095330943262770),(1323,16644833409),(1324,1121528814205788361),(1325,1085494517078286505),(1327,16309387477),(1329,120410617798795),(1330,1035930179346415677),(1331,1117012564959494239),(1332,13208413754460270542886),(1335,1117025764267163848),(1336,16376094899),(1337,1121528813870096557),(1338,8633787858466026315806),(1339,8929278060856559296542),(1340,8634085096041432768608),(1341,129207784546474),(1342,8265123215508995563547),(1343,132505111175335),(1344,9150670557827942449320),(1345,4722789838828884639758),(1346,3481969),(1347,12617969311018801094687),(1348,1098981124221419664),(1349,1080987070167130256),(1350,8634058125027579117706),(1351,3383667),(1352,7600896314770914394139),(1353,986406530055766216),(1354,3039543),(1355,968387732895285383),(1356,8855274911783164182555),(1357,133605831123122),(1358,284754923200821343185275166746),(1359,2028404386284037923462673126735878),(1360,2028404384168011861222355525255174),(1361,113643749955256794804297784),(1362,16175079636),(1363,3416435),(1364,26296202859679909463449614),(1365,129207784136843),(1366,130306826453197),(1367,1058466322848465038),(1369,72846488503903778604712080),(1370,11806492734450561318944),(1371,132506923581610),(1372,13577312604388730871887),(1373,19949416044135956002979846),(1374,1933429),(1375,1121528264315805900),(1376,958525),(1377,16376537323),(1378,1089970077414260850),(1379,837768498281513018),(1380,13651108582383788974135),(1381,111830102944390724457275474),(1382,75264524664632913973436616),(1383,810742502202261534),(1384,111838994743435552883564642),(1385,1094503917571063974),(1386,1540213),(1387,120410617634963),(1388,1094503917638443174),(1389,1933493),(1390,11585073225236054728730),(1391,97025189413133808571318328),(1392,1103514963975757970),(1393,1117025214175502509),(1394,129207784661197),(1395,1085494518957547718),(1396,1085497268072161425),(1397,67963555842068352477073370509482319890),(1398,132505110683753),(1399,129207784300717),(1400,1117012560865607769),(1401,16175079631),(1402,16711852220),(1404,120410281820299),(1405,3449191),(1406,1040449725315760270),(1407,120410483581067),(1408,968390482010407111),(1409,123705662603408),(1410,8265123232005697019962),(1411,118211594117267),(1412,15638208713),(1413,1080963428250878096),(1414,132506923630768),(1415,1013428127887089814),(1416,113643749955257344492765209),(1417,986406530190024911),(1418,15100797079),(1419,127008023060630),(1420,15839223981),(1421,16711614569),(1422,16710967353),(1423,101717040849064),(1424,1121530463741853896),(1425,1914089222441615402),(1426,12322906976431257542726),(1427,132506252378321),(1428,1933373),(1429,963883579619401744),(1430,117661570023519),(1431,1080981572138434655),(1432,133605092409491),(1433,8486321992267675230262),(1434,968389380820680850),(1435,316941969755201819257287737366),(1436,133605361377430),(1437,129207314784410),(1438,133605361361050),(1440,123709286916241),(1441,1085496717980590253),(1442,14462706763836066160646),(1443,133605361377482),(1444,10551929440923711389721),(1445,711635268088307742),(1446,4722803383716721393696),(1447,4722789871818260496410),(1448,13208332681419164295238),(1449,2028466290842674116885172300431366),(1450,127007620407462),(1451,1099011915513651410),(1452,1999021),(1453,1053962723422486732),(1454,232749654376493142173167042574),(1455,12765561280205473407007),(1456,1080987619922919581),(1457,7505387856700126030729720984199195),(1458,436900844861259805),(1459,247616118703174372530829410332),(1460,1121528813870252208),(1461,9150670554528199868616),(1462,28455207006),(1463,11437373169657520209951),(1464,13577348635934797389872),(1465,931027632500442595834974175257),(1466,7018293135022669957784852675117087),(1467,23287824478),(1468,316941969755170267668999782422),(1469,2454431560583041301546289728946210),(1470,86441664356061815668711446),(1471,2454451367624149564049094705676313),(1472,596758128050367127568580542496),(1473,4722888963654916227154),(1474,1040449725517127830),(1475,9187573055922657452232),(1476,12064621012759039246370),(1477,16711852201),(1478,129207784562893),(1479,1040445326933483655),(1481,26296202859679909463449626),(1482,132506923581613),(1483,1843281),(1484,1035946125889749192),(1485,16175161525),(1487,1121528814205984944),(1488,26599578080272879938953242),(1489,30225285546889652440727562),(1490,1058459725174284427),(1491,38689094625413994817773590),(1492,4722789852024635015190),(1493,11584825526706189361181),(1494,16174776493),(1495,16376078517),(1496,16711622837),(1497,134156593750204),(1498,2039989),(1499,16712040629),(1500,1121529913046376658),(1501,12765628834750780792858),(1502,8707921672962785788108),(1503,33853944681719847509622818),(1504,4722789838828884672534),(1505,1121523315976298665),(1506,1121528264315732168),(1507,932356186828890247),(1508,15839109291),(1509,136904768413865),(1510,1666466560019808338),(1511,14698496027),(1512,100949475365906288218857546),(1513,136904701657257),(1514,1094503917571203285),(1515,1058466322915647630),(1516,1121528814205984976),(1517,38689094571355955815170065),(1518,1089991520709894349),(1519,1040455772629491847),(1520,10551893412126692425745),(1521,23879015370781403396653070),(1522,13577380161132188794897),(1523,1013423729169260689),(1524,1044936279223894046),(1525,8634058125577939419334),(1526,134156526633164),(1527,133605831139541),(1528,1085494518957662409),(1529,1085494517279621265),(1530,1116994968142667834),(1531,1117024664621293736),(1532,544987235649716256),(1533,134704336044232),(1534,123709018054801),(1535,13355924648406880313355),(1536,12507189738243388162054),(1537,98967724851368),(1538,576512433376919584),(1539,10551947485558790660121),(1540,1878060425422848074),(1541,1089990971021189321),(1542,1089994262777110615),(1545,86867257516055),(1546,14698102867),(1547,14697521179),(1548,114363102224523),(1550,851268850863530128),(1551,15772262588),(1552,579425459663930110651060027592),(1553,1751932143837470730),(1554,8855364996965891448886),(1555,8892389113699881304268),(1556,16712040661),(1558,2271889873848535090615370251567138),(1559,14697521227),(1560,53330340937759),(1561,14429085719),(1562,6715317436811363737627),(1563,136355684122836),(1564,3039579),(1565,1121528264047296712),(1566,14630510679),(1567,38689869460746878073782314),(1568,12618090908207934595091),(1569,10551929453568162258958),(1570,792729752825061391),(1571,1089998118048161993),(1572,1121523315976626377),(1573,837701420219359255),(1574,837765741850910743),(1575,14698102859),(1576,127008022716551),(1577,132506990485703),(1578,132506990485680),(1579,15089945614031377539106),(1580,13208386729564038815782),(1581,118210788843655),(1582,1094504467595583690),(1583,130305752514731),(1584,73148646149317541506957516),(1586,4722911470107509588000),(1587,1765440743427858438),(1588,4722803383716721328160),(1589,112443752355270242096283730),(1590,136905641001160),(1591,15772000413),(1592,3724368744495445259213762556098501381221564482),(1593,134152902312092),(1594,1116991675178483832),(1595,13651113095329265180691),(1596,75264524642109965081100456),(1597,1062225701984066208323351543830),(1598,1085496717980852429),(1600,13355924648408021327914),(1601,8043618117555973234715),(1602,13651113095330339184727),(1603,124806650757288),(1604,98967590600871),(1605,8929151952371149840465),(1606,113643749955257346237980728),(1607,133605361377415),(1608,13208413748962376736809),(1609,93696068076206599713513494),(1610,18777373921608059924081185396179214370),(1611,136903225057464),(1612,1878064824006230066),(1613,8486430102296889712670),(1614,11437499272096421175318),(1615,1121521114201645228),(1616,1302552),(1617,98967590600728),(1618,1053941280395296874),(1619,98967590625448),(1620,927840490828922958),(1621,981870484633411611),(1622,708167594684214036332414230542),(1623,123708950945937),(1624,8265123242997524987979),(1625,117651435413527),(1626,4464548966684787605536),(1627,1008905284121591904),(1628,711654509138894875),(1629,119860593147999),(1630,6862891406993494630427),(1631,1035883993079472151),(1632,1035926881885814886),(1633,1085495067438088337),(1634,15101141191),(1635,11437373169657520111647),(1637,123151745032223),(1638,11806492700915456532505),(1639,1819518574713471015),(1640,134705208270977),(1641,1094506666551582924),(1642,16644964481),(1643,12322888959833724805134),(1644,1058470171944280203),(1645,1324114368224616471),(1646,963870386419318807),(1647,1121528264047468751),(1648,8670956117324985655441),(1649,114363102445583),(1650,252569993078367505851036745734),(1651,1914089222441812010),(1652,129207314800787),(1653,9039994594235728453839),(1654,1058466322915647623),(1655,15100797085),(1656,16174653597),(1657,1085496716705767594),(1658,7505328435577908255056601729613842),(1659,1058463573800632415),(1660,8966099522201434030248),(1661,1116992773615460380),(1662,792729752825872427),(1663,86441406191729420733243409),(1664,1540282755446235158),(1665,1085496718316142761),(1666,11806492734449621663761),(1667,11806492698165737947153),(1668,117269494108169190139822114),(1669,14955417426364607916704153666395979791),(1670,1121523314097201318),(1671,1121528812259319953),(1672,12618469225971206258775),(1673,1116992772810154000),(1674,1062978719373934731),(1675,8855419025868774957083),(1676,13466420430076284846086),(1677,100949106403997718168084494),(1678,614073271440088721703009779742),(1679,136905372786872),(1680,8043744286519219970071),(1681,6863008500583537827867),(1682,1085494517749383337),(1683,2914887322415409610766),(1684,38689869402176441069002778),(1685,13872496536165609562167),(1686,16616688715104353277841031299877453839),(1687,1117005969499996217),(1688,9150404814659709632569),(1689,103915124400186),(1690,1080962878159519856),(1691,111829881506892948957519927),(1692,19109680895795185690677187267669344262),(1693,12765628834200420605963),(1694,128105185681579),(1695,7626800101776549144912080545464376),(1696,130304208887976),(1697,981883686357368922),(1698,1117005963795832910),(1699,1116994968679555130),(1700,9187573047673702678696),(1701,1085496717980680366),(1702,284753715345052498618726211606),(1703,38689795628729638756933664),(1704,1085481873164558512),(1705,8670987639219748421766),(1706,1080981565830078553),(1707,963872581348958266),(1708,15680196381248863199246),(1709,1117010367815032890),(1710,1540348726613663766),(1711,8486484144393913065499),(1712,8265105217604838694970),(1713,487301631484064890391735115939970007236679),(1714,14428987415),(1715,8966153568148090634440),(1716,9150666047630171045977),(1717,9150593984536695742522),(1718,9150566911255912357917),(1719,100949475365906288218857486),(1720,102261091418145),(1721,8080642294766793973914),(1722,133605092925618),(1723,1499230),(1724,10469777441),(1725,5829828728713110102049),(1726,123616354679162591376637986),(1727,16617195854583186365523331486006263823),(1728,16644497528),(1729,203417369329699),(1730,132506923475155),(1731,1085496712611577990),(1732,614091105900292572028834799814),(1733,136904298848444),(1734,8966131050149685371087),(1735,1121528264047321183),(1737,8966198612391372660943),(1741,113254932422687),(1744,1035947771666677855),(1745,986403780941152395),(1746,1080983767940464735),(1748,299615645461923304932227940377),(1749,1704031),(1752,8486488680436583743688),(1754,120410281861259),(1755,8302021239699354034383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33ac33a85c90619 0x14d46d584490b3a 0x5bc65d80590dee 0x176415e8604861b) (w 0x5c421186810b9e 0x164c2b1854f10c2 0x3694533830d1b42 0x16429a8dab0892)) (q (w 0x1eea15ec16f1976 0x176418d86050fd6 0x133425486750cf2 0xaf420881710d02) (w 0x21841868da10b26 0x369409c842314ce 0x1bdc6d5854f0892 0xaf60b78cbb00b2))) (q (q (w 0x153c15e85391b1d 0x36ac21184490896 0x1640b78cbb0a6a 0x15e4018898c82df) (w 0x153215eca1715fe 0x5bc24380590a76 0xc3417a854c861b 0xbd602c816f090e)) (q (w 0x364a186cc1319b9 0x285c29acdab0892 0xbd60b7805905ea 0x5bc24389bd0ef1) (w 0x363415e453985ea 0x14e450b8cf7137a 0xaf60b7805905ea 0x21fc325886114cd)))) (q (q (q (w 0x110c37b813908fa 0x5bc65d8dab0892 0xffa17ac2bd00b2 0x32ec02c8dab0896) (w 0x5c43d943ff857a 0xffc02c86810a9e 0x192c533859305ea 0x369423e887f1b42)) (q (w 0x108c22484430272 0xaf437b8cbb1b56 0x76a0b7c05902de 0xeb453f823b0056) (w 0xae2d386190b1a 0x258442d8a9d11e5 0x214c54e88ea83b7 0x5bc0cb817112a6))) (q (q (w 0xcfc29942bd80b2 0x13440b0850e85eb 0x12045ad43ff82de 0xce401c453386c6) (w 0xbd617a816e8a73 0x21222cfc2531b51 0x245a325c84b0a6e 0x5ba37bc9270a6e)) (q (w 0x14dc46546f98672 0x20a2381c27f119a 0x316a3adc8270a6e 0x18da3bac16f070e) (w 0x1de63378201163e 0x14dc06b8a1911c1 0x14de381827f0072 0x108c2cf47b38672))))) (q (q (q (q (w 0x2c54268459f9b56 0x1eee628816e8f6b 0x1c343a88a8f19e9 0xd2c47c88910d3e) (w 0x33406a810d0216 0x9d450c8a9d0642 0x2ba06acc3d0d02 0x19fa085c6491082)) (q (w 0x2c9c32988410f0a 0x1f5e02c8dab04fe 0x1fae02c89671b55 0x35229ac53500b1) (w 0x215c47780d58aae 0x257446c895712a2 0x36ac17a844904fe 0x1640b7819702e2))) (q (q (w 0x23ac08682bc900b 0x5bc0cb892f10a6 0x35447942bd80b2 0x16842c9895b10b6) (w 0x1640b7819702e2 0x1ffa2d0c2bd100a 0x203c40987f301aa 0xaf42d086a704a6)) (q (w 0xbd422584230d02 0x5bc0cb81711b56 0x1ff206ac80500b2 0x35446e88d50b3e) (w 0xbd4225827f100a 0x3560b88dab00b2 0x20dc40b810d1539 0x354411882b1042)))) (q (q (q (w 0x15942ce84970df2 0x79c17a84490a6a 0x5bc0cb817104fe 0x36ac09c80591b56) (w 0x1642a7805905ea 0xcfc07540d59472 0x5bc13f87eb0aca 0x5ba15ec2f50eea)) (q (w 0xaf459084a90f6a 0x16409c84490886 0x3566d582f501aa 0x28e215ec3df0841) (w 0xe9c26640d581aa 0x121c23d824c8b3f 0x3546d580590a76 0x10f45898364849b))) (q (q (w 0x16866d580590886 0x5ba126c24d01aa 0x19c2353c059162a 0x6e417787bb0b6e) (w 0x19d41588333037a 0xfd46da812f0cf6 0x27a45878bc50a22 0x14ec31884890d4e)) (q (w 0x153c0cb81990fae 0x9fc02c824d0b42 0x93606a8dab02de 0x65c32587b30eb5) (w 0x2c9c29986f70a9e 0x3546d5816f00b2 0x2c4429c453b849a 0x18242ec86750c7a)))))) (q (q (q (q (q (w 0x1c443898989150a 0x1ab459588bd04a6 0x9fc34081990eb6 0x24a4381842302de) (w 0x36ac02c853b165e 0x14e602c854f049a 0x236429dc2e11069 0x9fc6d580590892)) (q (w 0x9d409788ee8b43 0x18f425484b30a1e 0x14d45f685a112ba 0x24944af88d906ca) (w 0x93406a816f04fe 0x14e42218449087a 0x3272259cdab00b2 0x208441b88230972))) (q (q (w 0x9fc3408b110cca 0x12e40ed88dc8973 0x1c3438886f31312 0x4bc0f386b70072) (w 0x143c0b8819701fe 0x14d431e84a90a9e 0x112c2598bed0272 0x16429c843d0892)) (q (w 0x3546d5816f04fe 0x42c37b40d5849a 0x9fc0cb864b0a6e 0x1d6c02c80d502de) (w 0x76e02c854f049a 0x10f422484431789 0x35602c80d51b56 0x35606a86f903b5)))) (q (q (q (w 0x76e32585370ded 0x9360b78cef00b1 0xd9458783f50b9d 0x35402c855f08fa) (w 0x3566d589e909a2 0xbd46d589631acd 0x143c0b480d484ff 0xbd40b7848704fe)) (q (w 0x3560b7833f165a 0xffc288847b161d 0x5bc505816302ca 0x76c3ad416380b2) (w 0x9340b7833902c6 0xea06ac0d505ea 0x10f40b78681067e 0x36ac02c80d50886))) (q (q (w 0x1665bb8bba8077 0x140a06ac03b1a39 0x54a0b1c03b022e 0x1ffc12980d105b6) (w 0xec0b8819b1046 0x24340ca880282a7 0x5be0c2886c82d3 0x21320edc17f1069)) (q (w 0x205a126c86d02ee 0x64c419427f82fa 0xffe01d8b4c85eb 0x25ea259c2e9104d) (w 0x12e601d8ccd01a2 0x1454416818f1011 0x14d63b18bba8a2b 0x332a0b7c16f1255))))) (q (q (q (q (w 0x16449e4537830a 0x2f2a02cc03b121a 0x94c40745398b62 0x192e0be87f08b43) (w 0x5dc13f46818302 0x242c216893284ff 0x1ade34489188d4f 0x268237bc689126d)) (q (w 0x5dc43746f98076 0x18ea0c4c189109e 0x1c0e26887c5016a 0xf661ec8ccb10dd) (w 0x1c4e01d8a2302b1 0x31523adc25d17e5 0x10b443b47758bca 0xb9434c47b390d2))) (q (q (w 0x1eee65c83028f6b 0x30123ebc03b12fd 0x61c41d47eb8076 0x56a13fc27f1032) (w 0x2b1a29ac03b0a6a 0x1efa12fc25f04c2 0x35c447347bf88c6 0x200e0e78d0c8fe7)) (q (w 0x20161c581d70b1d 0x74e1c581d30b19 0x2fe2414c0d11069 0xcdc459484b8076) (w 0x35e445d884e90c3 0x250c0c2887a9117 0x22ee01d8b4e916f 0x352245ec5e50cf5)))) (q (q (q (w 0x16c430948cd990e 0x24a60e2824491c7 0x574161824700d2 0x1c5c4e386fd069e) (w 0xec0ac49638076 0x57601d815c82b3 0x152a260c03b0981 0xec2a3454b8076)) (q (w 0x56e01d815a8a8f 0x14120afc03b02bd 0xec28145058076 0x152601d85488a07) (w 0x1322263c03b098d 0xec26244c98076 0x141e01d8506898b 0x2782261c03b0985))) (q (q (w 0xec20549678076 0x103601d840c8817 0x101a204c03b0811 0xec20744078076) (w 0x25ce01d8a82881f 0x2df24bbc03b16b9 0xec5bf497b8076 0x263601d8ba892ff)) (q (w 0x1a0a4d0c03b1349 0xec50746838076 0x1f9e01d87e6934b 0x2db24e6c03b1399) (w 0xec57549e18076 0x1e2601d878893eb 0xe92505c03b1781 0xec63843a58076))))))) (q (q (q (q (q (q (w 0x8e01d8022941f 0x26a22a2c03b0a89 0xec05f49a98076 0x26d601d89b4817f) (w 0x31250bc03b1705 0xec4ca40c58076 0x286601d8c68932b 0x1fe24dcc03b1371)) (q (w 0xec65647f98076 0xa1601d82849447 0x32d20a6c03b0299 0xec61f4a2b8076) (w 0x12de01d84b69473 0x5121f1c03b07c5 0xec68041458076 0x298601d8bda94bb))) (q (q (w 0x26a533c03b16c9 0xec694409b8076 0x17f601d85fc94d7 0x26da040c03b0101) (w 0xec6ae49b78076 0x29fe01d8d7694db 0x1f2541c03b1a9d 0xec514407d8076)) (q (w 0x2a7601d8ba69453 0x273201dc03b18c9 0x194c45547378e6e 0x486090854c9563) (w 0x218a575c437098d 0x1f8a186c4d7061a 0x103a3f1c64913e6 0x185a3c3c36f0f0e)))) (q (q (q (w 0x8a2f4c5e90ebe 0x289c264475f867e 0x21cc55488d493e7 0x18345de4aa99242) (w 0x260c65e4af7889e 0x1bc0ae4aff82b2 0x159422089d89627 0x21e2220c38507a2)) (q (w 0xf4c2204b1f867e 0x2cae4e38b128883 0x141a596cd650819 0x13bc3924b2f9866) (w 0xab417744eb89d6 0x2cfe19d88da89df 0x2d3633d89ad08bd 0x1822399c3d30e65))) (q (q (w 0x1dcc3d8854907da 0x13c441b44338866 0x16bc5fd4b4f92c2 0x15225aec6710cde) (w 0x10325b2c4250a32 0x4140ad4b6d949e 0x2df6065869e96ef 0x152a5bfc25d1025)) (q (w 0x1c6a5c1c6c30ee6 0x1c6a5c8c49b0156 0x2e12252c4a5013e 0x16bc30c4b858912) (w 0x2e9e32981de973b 0x8be5ec822f16d1 0x5621f9c1f107e5 0x27e06580fb013e))))) (q (q (q (q (w 0x2c7a5d4c9c70d05 0x2f06461883702fa 0x14425edc6890075 0x30e4283412f825e) (w 0x11b445d4bf38c56 0x114e22c845297f3 0x113c2c585a916d5 0x16522c5c35f06c6)) (q (w 0x11b428345b38b66 0x7de0fb84c897f7 0x8a602c3c310f5 0x1d8c2834c0f84b6) (w 0x304668c85e28ec7 0x306e3a189c702b5 0x2db60378b6d1625 0x32da615c33d0339))) (q (q (w 0x33443718c398d1e 0x2924338866f0b62 0x30fe5798a56987b 0x17cc3358cd11871) (w 0x296652c85af18b7 0xd942f889791871 0x30f457981fb14b2 0x184c33487a5187e)) (q (w 0x7ec52c83650be2 0x30fc61e846115e6 0x185c2d783f883f7 0x30fc23081fb0c32) (w 0x1a3c346893e83f7 0x7ec3d2c9ab07f3 0x2106420867883f7 0x194c295866f0592)))) (q (q (q (w 0x19d2164ccd51382 0xaac61c89798be6 0x194c337820115e6 0x19e40fd82c9187e) (w 0x7ec1648c3f0ca6 0xb2634488f283f7 0x256c4b0876512a9 0x30f634489608ecb)) (q (w 0x24ea61fcc3f19a9 0x1a344ae4c638d1e 0x31a62a683f898cb 0x31c60ce833d05dd) (w 0x150a63fc68f1279 0x1e1461f8445087e 0x111421f83650ca6 0x16bc6104cad987e))) (q (q (w 0x185c5b486190be2 0xaac61c4c218f36 0x19a433b4cb58e2a 0x19aa33bcc210c1e) (w 0x316c3094cbb99a2 0x8c40fd8cb50cee 0x19de5798c3f195a 0x234262dc68f1281)) (q (w 0x183c3384cbd8d1e 0x2b6c38a8c388c1f 0x16c42a68cc98cf6 0x308433b860f0c26) (w 0x183e61f81fb195a 0x31a233bc68d1a69 0x30ac2a74c218c1e 0x2102615c60f07f2)))))) (q (q (q (q (q (w 0xd9461f88418ca6 0xfe46108443087a 0x9d44774c698c1e 0x332e1d78bfa995b) (w 0x2e4a615cc2b18d1 0x2f12634c275022e 0x2104175867718de 0x194c61582010cde)) (q (w 0x110c21e8365187e 0x183e30783f91842 0x11b46328b5719a5 0xaac33b484188c6) (w 0x19da610c3130cf2 0x2d641558c3915e6 0x194c33c82010cde 0x296411886709857))) (q (q (w 0x1c741e283650b5e 0x30ac57984610fc6 0x5723d2cc2b0f4a 0x1e943074a59861a) (w 0x256a0fdc1fb187e 0x8c465a460f8d12 0x1a2441c47a594ae 0x289e51384c49857)) (q (w 0x215a61fc68d11dd 0x1a344994cb58d1a 0x33ae346887699bb 0x249267ac68d1069) (w 0x1e943374cf78d1a 0x17cc61c8cd10cf2 0x295c1fc8d0f1992 0xfe23d2c1fb0a9a)))) (q (q (q (w 0x1e940fd844d0896 0x7ec347890c83f7 0x11cc13c8bf28f4b 0x8241038c1097e7) (w 0x46608c8bf29823 0x27aa5f9c64918c1 0xa8c05e8c3905da 0x2f652b8a3f0c6a)) (q (w 0x30f2151c68f1011 0x1a2446e49eb8242 0x34063448954987b 0x2542686c33b11b1) (w 0x2d042a84d0f8d1a 0x7ec34689148aa3 0x34760cd854e9a33 0x27e426283b90815))) (q (q (w 0x1b241b88369144a 0x1bc0ae8b6d0d8e 0x1db429385028773 0xec45a9871f0222) (w 0xec652289f90816 0x30fc33c82750595 0xfe42a78129027e 0xb12094c50b08c6)) (q (w 0xcf467542cb84ea 0x12d426e83b08a07 0x2c4c1dc86c50d92 0x674069806f027a) (w 0x240c450868f19d6 0x5c42a684231292 0x33d466e83f90a9e 0x1a34408836906e2))))) (q (q (q (q (w 0x30844ab43698ebe 0x291428383af076e 0x301c33782010d8a 0x32d468b86531082) (w 0x34742288b4119d6 0xdbc68783690332 0x153c2a6868d19aa 0xda667a8cdd07f2)) (q (w 0x210406989f3180d 0x33ac65a86531382 0x66468e84511682 0xfe42a7854d19aa) (w 0xec60698b6c86e3 0xec41dcc75f19d5 0x1a341b483711022 0x153c0b8854d0846))) (q (q (w 0xda667a8cdd07f2 0x52c08b832d187d 0x1d7c675819d0fca 0xc5c24a80b10176) (w 0x134422f89ad07ee 0x5c42118cd513d2 0xda44928cdd0a9e 0x7ec318868d1022)) (q (w 0x33aa058c3f90a9a 0x2c40648b6d162a 0x5c42a684231022 0x2c634683f90a9e) (w 0xca433c832b0ced 0x17b433b40bb99aa 0x19e433a8bc50556 0x194c337820119aa)))) (q (q (q (w 0x335422b84511682 0x19da1b8c3f90a9a 0x42c36082ed0466 0x12b451b8317015e) (w 0xdc431880b106ce 0x33540fd8369124a 0x2c61fc854d0d1a 0x1d3c5ac866900c9)) (q (w 0x3b417580ef0cee 0x153c2a68b4119aa 0x1f94281406587f2 0x2c3c1b3851101fe) (w 0x108c51d806509aa 0x2d04408854f02e2 0x2c41fc868d0a9a 0x19666a8bb105de))) (q (q (w 0xfbc6308c6f18e1 0x2d6432480650e3a 0x33540fd8bb10cee 0x15345a080b10a9e) (w 0x31443a7406587f2 0x1c74198819d1b6a 0x26b41f7867b0af2 0x195422f85b70cee)) (q (w 0x28dc3378671192e 0x153c66a81fb00ca 0xfe42a68b410162 0x27a45a640658d1a) (w 0x144409781610666 0xfe42a7854d03f6 0x42c58a8b0e8217 0x6f40df854f033a)))))))) (q (q (q (q (q (q (q (w 0x42e1fc854d1682 0x102c0648b2b0e85 0x4be03783af161e 0x2a9c077812911b1) (w 0x6dc1b386c509aa 0x3fc09387e517c2 0x33ac09785110af2 0x5c4211810b032e)) (q (w 0x2d0440880b10a9e 0x319434683f90a9a 0x335403282010c92 0xdbc5b683b881df) (w 0x23642c680d71a1e 0xeac64b8bcb03ea 0x1c741f78365074e 0x192467a80ef19ee))) (q (q (w 0x2d0440880650402 0x1534211868d19aa 0x2c41fc854f02e2 0x80405d819e80cb) (w 0x194c33c8b590cde 0x33540fd806516c2 0xea4335406587f2 0x1f0205dc1df0163)) (q (w 0x19ac631863d0aae 0x17641b0849317e2 0x29342b28c5b18fe 0xf7400683af14ae) (w 0x3be0fd85e50be2 0x42e33d822d0c29 0x194c094c38f091d 0x2f451b412f8cea)))) (q (q (q (w 0xdcc08d40bd94ae 0x15d44b7896d0a0e 0x191c57d87670f9a 0x17043e0879f0f46) (w 0x281405e8c5b0aae 0x125c329828f0652 0xd9461c8c630ac2 0x16442d785b10b4a)) (q (w 0xedc52b865b00ca 0x8b433d411b98fe 0xfbc4718cc882c3 0x295c0fd85cf184e) (w 0x15d43c5850685d7 0x1d941db86f685db 0x18342c4879d16b6 0xd9c36284a90bb2))) (q (q (w 0x2db458986790cf6 0x116c0ce8815065a 0x7ec2a68aa50846 0x153c0b8875f148e) (w 0x183c0328a5709ca 0xb2416181c50aca 0x295c03289eb193a 0x30f461580d103ce)) (q (w 0x1932196c75f148e 0x17942a6867b08b6 0x27ac64e82c9065a 0x30ac0688a570a9e) (w 0x30f40f3875f148e 0x35d4552432d80ca 0xda4344832c86d3 0x19452b82c104ce))))) (q (q (q (q (w 0x30f461580d103ce 0x1532196c75f148e 0x2c4c40a836988b6 0x19452b854f02e2) (w 0x291c61e8c2b01a2 0x1bec35486890ebe 0x3614266432d865a 0xedc1b3860f06e3)) (q (w 0x1b244fc840b081a 0x2a940b88a4713aa 0x1d7c19a82c90846 0x295c196854d0a9e) (w 0x1a2440a42c980ca 0x1edc09f867a865b 0xb2437b847b0a1e 0x116c0ce832d00de))) (q (q (w 0x291c0fd854d154a 0x19452b854f0ebe 0x3fc60d840a8593 0xe3e285850f075e) (w 0x12a433c845b1839 0x291c0b88423071e 0x295c2a78b270ebe 0x267468043b180ca)) (q (w 0x1e745538ad10aae 0x14441d7840b0e76 0x1594307860d0762 0x1204561867513d6) (w 0x291c0fd838f0952 0x108c16481710ebe 0x194593854f08aa 0x34c61543b194ae)))) (q (q (q (w 0x27aa1dcc17102ba 0x297c31e8555190a 0x183c2f28ac3184e 0x2a9c4fc840b076e) (w 0x1bdc1dc86c50d92 0x108c2278b270762 0x153c3af8a4703f6 0xb24525806514ae)) (q (w 0xcb2164ca570a9a 0x291c164806f06d2 0xb263af806514ae 0x1322196c0650242) (w 0x2914512850702aa 0xdbc44f873b0e7a 0x155c1764369876e 0x2f408b8c5b08da))) (q (q (w 0xedc3298329140a 0x15841b783651872 0x16c42f985f118fe 0x1e6c63185910b5e) (w 0x1945b486190c2e 0xbb63af89fb0592 0x118c236863518b5 0x318c63f856106d2)) (q (w 0x223c3298ba71586 0xa8c12e82ed0846 0x27ec503806f0046 0xb243af8065065a) (w 0xcb6558888e85db 0x46a1b4c0650592 0x17642f985f108c6 0x186430b879b0752)))))) (q (q (q (q (q (w 0xb2403281fb16d2 0x8c151825d06d2 0x27ec503852300de 0x484176875f00ca) (w 0x1e1208dc2c900ca 0x2ebc5ae42ed8ca6 0x1edc1b28c390952 0x185c2d785b10be6)) (q (w 0x9741e781fb0c32 0x27ec011806f0546 0x1d7c164811b0242 0x1bc151832d00ca) (w 0x1d7c164812113f6 0x1b8c3ba411b80ca 0x1f8c30e8c611872 0x7ec1af83610b5e))) (q (q (w 0xa8e03282c90a72 0x187461c85f30215 0x42e03282c90a72 0x142c0ef864915c1) (w 0x335c1d78c630af2 0x310c36489f90816 0x1942118a7f197a 0x1d7c4fd811b0592)) (q (w 0x17c45f9432d8962 0x2e9c2d28bd913de 0x30bc207435f83be 0x1b2451289f90992) (w 0xda662180e30d8e 0x143c1d780ff17c5 0x179456643b18a16 0x271c07f815a8773)))) (q (q (q (w 0x15d41d7878d0a22 0xee463f85570f0e 0xec45c38c5b0ac6 0x32f4151810b0b22) (w 0xd7c631836f06d2 0x1940fd84b1065a 0x1d7c4fd811b0592 0xd9c1d7840e8217)) (q (w 0x32407f84d50a22 0x271c4fc815d02b6 0x30e2151c7c70f86 0x31fa196cb590402) (w 0x1cc4631855713e2 0x155413a8a05066e 0xb2403286250c52 0x19bc155832c86bf))) (q (q (w 0x155c63f432d8cf2 0x1cc461c8c6312d2 0xb2403283370656 0x30cc31443698aaa) (w 0x2cd21eec9770763 0xda4312846315ae 0xb541ee8275140a 0x27ec1518a7f197a)) (q (w 0x195431e811b0ebe 0x148c196864918b6 0x31fa1b4c2c90216 0x158c1dc846302da) (w 0x347c2d783a918c6 0xa8c03281fb0ce2 0x18f408d875f13f6 0x148c196864918b6))))) (q (q (q (q (w 0xd7a0b6c2c90216 0x1edc1b2846301de 0x19a41b4867b0be2 0x194c3248c5b02da) (w 0x32f4151832d0c7a 0x7ec085852314fe 0x27ec08d82c900ca 0x5f44fe40ef8ebe)) (q (w 0x1d7c077810b93f6 0x3be16480650242 0x1b2456189f90a61 0x2a9462184230ca6) (w 0x24bc49088d50a9a 0x14e4077811b18c6 0x1943af81bd0786 0x46c52c416d8592))) (q (q (w 0x1d7c0de83c30a72 0x31fa151c2c900ca 0x15344f78a07076e 0x27e466b840f0846) (w 0x46c1b782a30d92 0xb2403285b101de 0x194c22d8a888547 0x228c552854d0a9e)) (q (w 0xb24032875f0a46 0x2f4c4b48564865b 0x5b21afc5b1149a 0xb241af832d0546) (w 0x293c207416d80ca 0x31fc06883b702ba 0x27f41b38a07197a 0x80432984ad154a)))) (q (q (q (w 0x3bc08d816d12d2 0x1d7c0de83c30a72 0xb2403285b1149a 0x5b43af810a82db) (w 0x5b60b681710a9e 0x42a151ccf11871 0x3022085c75f0f56 0x316c2ec86c50aae)) (q (w 0x2bc33f83b713aa 0xca41978c7f140a 0x318c61c8cd11736 0xb2403285a519e2) (w 0x27ec085816d0236 0xcb60778a070ebe 0x1941968cbb0545 0x3042151c16d0592))) (q (q (w 0x17042e3834712de 0x1e7457d83730232 0x349c29a8be30aae 0x45c62d86c50d8e) (w 0x28141db80bd1446 0x2e6c1948c7f0ac2 0x46c2fd81c119a2 0x281c3af89fb0216)) (q (w 0x318c2c882a301de 0x2f616480650b4a 0x1e1c291812f1731 0xbac63f83b70aae) (w 0x17cc18b8c5b0ac6 0x169463180bd1872 0x1940fd85910b5e 0x281c0b6811b0592))))))) (q (q (q (q (q (q (w 0x1a3c53e40bd81de 0x11b425685228233 0x281c5f183670a0e 0xb2405e8a4d18b6) (w 0x4640ad86c5148a 0x42c08d80ef0546 0x31fa08cc75f13f6 0x4641d783b70626)) (q (w 0x281c164866b0ca6 0x26a077c0bd01de 0x32f450282d504ea 0x1874194867313fa) (w 0x316c0778c3919a2 0x46c16480bd149a 0x1d7c4fd810b02da 0x3be6148aa4817b))) (q (q (w 0x42e08b876313a9 0x19416481210179 0x2f6211840a80cb 0x56c36489f90a9a) (w 0x3bc3d24119876e 0x19468c81fb0d6e 0x153455286530f0a 0x34643d281fb0d6e)) (q (w 0x29cc33d406580ca 0x19541af8ca90be6 0x7a41b240ef83be 0x8bc5ec8c870be2) (w 0xd7c32a80ef08c2 0x1b7a077c1df174e 0x4c0ca811b8df2 0x2bcc65b8c0304ba)))) (q (q (q (w 0x1954008800f0016 0x91c2f982d50462 0x186430986710cd6 0x20fc2e0412180ca) (w 0x1f9c57d879d0aea 0x28fc5628557134a 0x321c4e18ca51982 0x1942ec85f30bca)) (q (w 0x4be09085b10b22 0xf0a0b6c54f196d 0xd9c1a7808b0302 0x15dc2ba8627056a) (w 0x26943868afb05e6 0x18f419d86bf0df2 0x155c2c880650cde 0x300c4e18a3f158a))) (q (q (w 0x321c55b800b0efe 0x16c40078011194e 0x6540b6408b8bf6 0x22c16a811b02e2) (w 0x3304601825d0026 0x194008800f0016 0x185c12381210b62 0x1c5433d4011825e)) (q (w 0x465da812f0022 0x12ba045c46d0991 0x48615781bb0906 0x1faa008c0ef0021) (w 0xc6c4ee812f80ca 0x5b6008844d0892 0x5b416a8a1f08c1 0x284c427416d8022))))) (q (q (q (q (w 0x11820ddc06511ce 0x440b6867b05da 0x442d188aa82db 0x173c1f78bbc8023) (w 0x4419d88b28383 0x12fc269890883f7 0x15d44c683670192 0x19ac337859105aa)) (q (w 0x18f423189a515f6 0x244413a86270c56 0x7ec46589a505e6 0x8c6032801101de) (w 0x245c118886111c1 0x19243bc42318022 0x155c11841fb83f6 0x16f42b081fb122e))) (q (q (w 0x7ee07780111222 0x440fd8ac31225 0x91c0b487d68463 0x238c5868595111e) (w 0xc6c1148ca90b62 0x8c432a86530cf6 0x244c2f28065156e 0x158a0b4c01103f6)) (q (w 0x244c2f28169062e 0x46077801103f6 0x1612077c17d0971 0x27820b4c99d074e) (w 0x2a144ef41fb950a 0x2d22118c9e10236 0x10dc26442a382fa 0xb263b887e6855f)))) (q (q (q (w 0xbae0d181a70b8d 0x141c0af84050991 0xca6226861685db 0x2782196c3370045) (w 0x15f433543699646 0x19ac27786708787 0xfde3d089e087bb 0x107420f83c50e8d)) (q (w 0x10e42a443f9938a 0x1146149869a880b 0x279a22ac42d0a95 0x22d222bc63d0bb2) (w 0x30b201cc039066e 0xad40fe448f83de 0x12d63a089cc8927 0xda225cc8bd0ac9))) (q (q (w 0xcac5d64369876e 0x13761db8506897f 0x233c46588d708da 0x140e03289d289df) (w 0x29c24c804b0e35 0x1d9c1f180bf16be 0x2734354815b0036 0xffc1cd81051416)) (q (w 0x81c55040bf9432 0x56c18280490036 0x1c044e686a91416 0x137c392439b8fce) (w 0x1f4c5b9452389b2 0x109c39245278e1a 0x1943eb44278856 0x2732298c3210857)))))) (q (q (q (q (q (w 0x2a8229ac36f15d6 0x7b400b82210536 0x3f41a7809f01f6 0x93c3da409f82ba) (w 0x7b61a6834b0492 0x4de28581370a1d 0x7d404a80270081 0x19c41d6858d083e)) (q (w 0x9e2d5837d0aa6 0xd2a020c1771425 0x1943f34095813e 0x5de1fb85c6813f) (w 0x1442638d2110d9 0xeb616e88f28537 0x140a1fbc0650235 0x310a126c8e5049a))) (q (q (w 0x140e46d88791782 0x14e6499811711dd 0x154e0de85f31501 0x131a2c2c2750f11) (w 0x165627380d71442 0xd4c1ab85c11201 0x16c618e8c568b47 0xb745e08b4f00f9)) (q (w 0x19419d88db12c2 0x1836225854c8b6f 0x16de30685b71281 0x21fc52284630a0d) (w 0x24d44c181170d8a 0x14ac1d784410192 0x23c403f8bc115fa 0x110619f8879066e)))) (q (q (q (w 0x2cba306c9c11389 0x30ea307c983022e 0x2f043078935078a 0xdec20e83af0bf6) (w 0x29144e38631883e 0x110430687e70d06 0x19403f85fb0b6e 0xcfc43c833711e2)) (q (w 0x8ac2e582168883 0x1bb4115c2451832 0x107c30c8617070a 0x113412e807b083a) (w 0xcec19b844112ba 0x16de011844180fe 0x271c3188b1f1185 0x1a2c3f38683148a))) (q (q (w 0xe14478854d1282 0x212c59f460d883e 0x18344b082531186 0x16de5e085b71026) (w 0x3fc49a8c150991 0x21e43d7828901c6 0x2f0419d833f11b6 0x8c306c41f06ce)) (q (w 0x28942db892711e2 0x18c634189c7134a 0x131c264849908f1 0x19a616d88368c9b) (w 0x174633d82290ba1 0xcec46d80e312e5 0x2502339c0691186 0x108c2168c8b17fa))))) (q (q (q (q (w 0x216433d85d90c12 0x1be43eb87b10636 0x19de0328bc1122e 0x182421186730c61) (w 0x1ec418d867b0bb2 0x21e45e086f90fae 0x18c633b80650ebe 0x44c19d829f11b5)) (q (w 0x1a44b9815b1186 0x108c0f885b70d32 0x19ec2ec86090c0e 0x271c18d831f063a) (w 0x1a0c08d87d70f62 0x22944a589050df2 0x23c43af88791782 0x18c4493867700ca))) (q (q (w 0x18c6334834e8b6f 0x112c4a08c0d132d 0x1fc493860d0846 0x11063af88790882) (w 0x2a7c34c82d716dd 0x1ebc038807304b2 0x22944a589050a06 0x236c3af88791782)) (q (w 0x1a6414f898c8a07 0x19a41a5831d05f2 0x22944a589050226 0x1c343af88791782) (w 0x6d2306c0650df2 0x1a741818673863a 0x36406f8071153e 0x1aac4e38a0b02b6)))) (q (q (q (w 0x183433bc0650d06 0x271c21b8441122e 0x1be434189cd0ee6 0x2f04452894b120a) (w 0x236c032875f10f2 0x92c46188130676 0x23c42db825104a6 0x107c01b822a8883)) (q (w 0x1fc6618329083a 0xde226833b04ba 0x8a115cba913a9 0xca6220895d006e) (w 0xb6418f828d02b5 0x1f5c4e380df05ae 0x19434189730236 0x144424487328b6f))) (q (q (w 0x24d407f850f0502 0x38c4ea815b124e 0x1a0c4b989c70192 0x1943af88791782) (w 0xc0c18e86988c1b 0x3422346c155053e 0x1a34505898d04b2 0x19434186ab153e)) (q (w 0x92418f87d68d1b 0x1be43868d070d1a 0x1834035806d00ca 0x2f04452894b120a) (w 0xcec46d875f10f2 0xca440988f10046 0x183607f88be8653 0x1a6e1ea82110bad))))))))) (q (q (q (q (q (q (q (q (w 0x258235bc31b1179 0x19a45cf834b15be 0x164445e85630636 0x9042f28b0d156e) (w 0x236c0328bc1047a 0x2f845bf423d8676 0x143c2c880ff161a 0x2b0c31e84a90cc6)) (q (w 0x1b0c3af88791782 0x1afe38889890e1a 0x183e144860f124d 0x2e9c4b086bf126a) (w 0x1d7c43c8bc10cd2 0x158c19d88db00ca 0x17942e983af156e 0x19a638687610d86))) (q (q (w 0xd941f78bd9186d 0x158c2f285d30cd2 0x169c2094669956e 0x104e2f28c530eea) (w 0x2f0458682470c61 0x91c55a463180ca 0x15fc2d2824512c2 0x158c20986690c62)) (q (w 0x236c0328bc1156e 0xee40e044138676 0x1dd42f28b9f0ac6 0xb745c043b98f36) (w 0x22f418d83b912c2 0x104c11b8b0d0b22 0x236c48b80651782 0x8c4ae823d0676)))) (q (q (q (w 0xee623d8b5a847b 0x19dc4938117126a 0x22944a589050a06 0x245c3af88791782) (w 0x19434186fd138e 0x24d2209c36311b6 0xda42e280ff189e 0x88410d8223060a)) (q (w 0x1f9c3ce86830d56 0x249c4c384d086d3 0xd2c66380c90636 0x104c0f181eb0586) (w 0x1d7c43c8bc106d2 0x1be43868959122e 0x236c03286830dfa 0x1c4039868c8827))) (q (q (w 0xd3c2db831f05b2 0x19437c870d069a 0x6cc110839a8a07 0x56406c85030cee) (w 0x6ce0328683138e 0x245c46d84130a05 0x22945e0875f10f2 0x204a209c9051296)) (q (w 0x1a0c4e38be1079e 0x21e4281824700ca 0x252c4528bc10ebe 0xfbc6a8457f920a) (w 0x3fc08b89350a22 0x21e428182470afe 0x252c4528bc10ebe 0xedc307457f920a))))) (q (q (q (q (w 0x16de3af88791782 0x7ac15f82f70695 0x2582307c06503c6 0x18c616a82dd16ba) (w 0x2dec0d983b305f5 0xec33184e90b32 0xc743f3879d0fa6 0xd2c18d86790c7a)) (q (w 0xee03286f90e1a 0x186422c80c700a5 0xec4b085af0caa 0xc6c42c8cf10cf2) (w 0x12244a986310696 0x25045ad8c6117e2 0x1c342b28aa506d2 0x24d462a85d90df2))) (q (q (w 0x15fc20983650b6e 0x236c281824712ba 0x1d7c43c88c30676 0x24144a588a51782) (w 0x1a0c4e389cd0ece 0x110411e895900ca 0xee4788329122e 0x262029c3d10b35)) (q (w 0x2cc36c409987de 0x6ce0688a9c818f 0x115211ec3d112e1 0x5f404d42fb9a8e) (w 0x26ec484432985b6 0x242c48b89131222 0xece53c893a86d3 0x26945128c150989)))) (q (q (q (w 0x22e1b7808a8827 0x2732220ca551261 0x355449f445980ca 0x166e57584588aff) (w 0x27a2dbc4a90929 0x21e44398a771932 0x19a619d88dc8c63 0x19de21083ef083d)) (q (w 0x130235fc07f083d 0x13842a346c188c6 0x1b7e12e86188db3 0xee2371c47b0a1d) (w 0x20ca1dccb410896 0x192431a46ed85b6 0x9e22180268c6b 0x1012324c36319a5))) (q (q (w 0x1a2c22a44058d16 0x17e653185f888ab 0x10ca37bca631b45 0x1a2468244338d16) (w 0x1b460d186d08d13 0x1652247c569091d 0x17c433d459585c2 0x48615881208e37)) (q (w 0xa6a158c3551721 0xd5469c429b8962 0x1f6347807c8e3b 0xd32347c1a31821) (w 0x1a14040473180ca 0x1a163458a828103 0x218a345c44915ed 0x364c2a647339346)))))) (q (q (q (q (q (w 0x271403d473b95e6 0x25c4163841c8e7b 0x147c28e8722858f 0x1d0e6558c828a3b) (w 0x184a02bc057139d 0x179c0e086171a7a 0x344467474794f6 0xba447947659056)) (q (w 0x45c470476d9046 0x13723b8c8691216 0x6cc4734779822e 0x21bc49588d1105a) (w 0x60c2178a188f0b 0x250c4be81668f0f 0x21ea0b3ca53127e 0xeb4463478b8e66))) (q (q (w 0x236416e895e875b 0x2fe28d80be8f1b 0x25fa3a3c747184d 0xe9c22e479f85d2) (w 0x185430c85f1111e 0x1e8e342895e88bb 0x8ce0578233062d 0x4c62e081310815)) (q (w 0x232c47081b3104d 0x1fd23d2c8691216 0x56a3dac87704a6 0x19442c147c19706) (w 0x1f0e1b784c08ca3 0xe9c1b2864f14e1 0x175a3e3c54d099a 0x30623f1c5cf1a82)))) (q (q (q (w 0x280418347e58892 0x1f9e23682750a0e 0x18ea409c42d11dd 0x143c3dc80b3035e) (w 0x121c01a83d709a2 0xd4c5074837968e 0x1b4241fc40707ca 0xc0c180804d0436)) (q (w 0x20ec19087ba8607 0x210638d83648f77 0x6f41d58c6d17ed 0x235c55a895a90b3) (w 0xdbc2ab877690c3 0x41c65c884490f3 0x212244fccab11ca 0x2f843fe48a58642))) (q (q (w 0x273407186a91196 0x139c29348ab9416 0x179452f85b28a4f 0x22ce69188ce8b67) (w 0x2f9245ac25b1a05 0x21e449748db8862 0x21e649b89311236 0x16e374805b1419)) (q (w 0x250a471cd630ae9 0x14823d1c9190f46 0x23c62a4899709be 0x15da482c2e9102d) (w 0x17420f8c1f103ca 0xfd45b445d18bda 0xaac4664909973e 0x9a60578a3704d2))))) (q (q (q (q (w 0x23aa155c55f0171 0x235a466c8ed0aae 0x13844d449179666 0x23445c9886e9237) (w 0x1bc6ac86c89243 0x1a0a493cb13085e 0xe7c252493580ca 0x254e3a0840e9283)) (q (w 0x8a4acc1e70585 0x1aa422c495d8112 0x8cc134415f82be 0x258608b850684d3) (w 0x7ec305496988da 0x25b6123811a83f7 0x24b44a58c85123d 0x21d248fc56d0ace))) (q (q (w 0x252e439886d1376 0x25de4e689a918f5 0x3622351c02d0d45 0x30642e9497d88c2) (w 0x6fc58543d587aa 0x25fe2d28a4c837f 0x261e6448c871361 0x276407580330501)) (q (w 0x185c11c821481d7 0x33cc1e385e70bd2 0x167c5cc4239887e 0xa2c4df82a6878f) (w 0xf0e1e184cc854f 0x22722cfc42315d9 0x17a60d181a71902 0x2316462833f10f5)))) (q (q (q (w 0x5740ac806d04b1 0xa361e4828c80db 0x1be201dc3370075 0x268e386899d80ca) (w 0x44450580a70a0d 0x272a4dfc9cd0ece 0xbe416043eb87d6 0x1a0c37e80d11416)) (q (w 0xee01d88c29387 0xbb623780db05d9 0x1a1421684bb0819 0x8bc2d2816888df) (w 0x13ae5be84ea9187 0xc2a4e5c39d091d 0xbe44c641ff83fe 0xc2e0328a0b0fd6))) (q (q (w 0x139e17484e717b5 0x2c4a4e6c33b03cd 0xebc5b149cf82f6 0x274e28784630a22) (w 0x1c7c138846b0c55 0x2efc3d387a90d22 0x186c53742718bc6 0x178e53f81e688d7)) (q (w 0x1faa3d4cd1d0fe1 0x18f44dc49df83ce 0x279e22481c09373 0x1534552847d078d) (w 0xe1402d43c795e6 0x12d4592405b8892 0x2d4167828a870b 0x11f415484d10f8e))))))) (q (q (q (q (q (q (w 0x1534552844f1aea 0x205c2328822816b 0x4c408381170bb2 0x20cc2ab83b70232) (w 0x153c0b8882b184e 0xd8c05a85630076 0x206403788310846 0x209c2a6845b0fe2)) (q (w 0xe3a08ccaa515e6 0x2064037811908f6 0x209c211854f02e2 0x153422d87f115e6) (w 0xd846d84119954a 0x2e62098caa515e6 0xa2e5528af306c2 0x1a242e0821f04e1))) (q (q (w 0xdac1b9851f0092 0x1d5438b82f30f42 0x26944f0838512ea 0xedc2ab81770d06) (w 0x14743e68c6a84e3 0x25d413882f306d6 0xa2c23189a5070a 0x20ac61388330aae)) (q (w 0x33bc40b80650262 0x108c22d87f10232 0x125c579854d104e 0x20c42b18aa506c6) (w 0x17ec41788251036 0x2d401d854f02e2 0x7144ac88208233 0x13542c780c901da)))) (q (q (q (w 0x159434183670dfa 0x3b603285bd070a 0x2e6c56181650cb1 0x328a076c0ed1066) (w 0x20cc5cd8c6f116a 0x67403787550046 0x2a945d380ed1032 0x16c41380b50a9e)) (q (w 0x16e04880650232 0x1bdc26880351039 0x2a94227847b0dc6 0x16c41540358a9a) (w 0x153422d87f10846 0x2b046464035806a 0x19401a88350fd6 0x3474082881680b7))) (q (q (w 0xd0c5cb860a8123 0x20e42f1805a816b 0xd405a883480b7 0x24453540b580ca) (w 0x29fc12988210fe2 0x19c42c880b5069a 0x206401a883505aa 0x1be43d8870d1942)) (q (w 0x94c3d4409180ca 0x20d4020811b102e 0x328440c8065006a 0x2d404885e2816b) (w 0x1eac03286f90e1a 0x1ea2048c8230076 0x328440c827f0302 0x3b61348090816b))))) (q (q (q (q (w 0x192208cc06513bd 0x94c425411b97aa 0x208408d8b410fe2 0x24405a854d0676) (w 0x3b441c8035106a 0x2d402d4035903e 0x3b401a88310fa6 0x1b441824035933a)) (q (w 0xd6196803480b7 0x2460378b2d1625 0x28d205acad30075 0xea076c5170a32) (w 0xae401d40af815e 0x4c63f7803a8237 0x9d42c28c170591 0x1ff403788ca82cb))) (q (q (w 0x2054037891884e3 0x20d406b88d88517 0xb3e343854a8573 0xea1a6c0d10069) (w 0x2c9c30b438f8c76 0x11960718038889f 0x30141a6c34d1965 0x2314082885a896b)) (q (w 0x1c7c5a883848a3b 0x82c55d86e506e6 0x269457d83b702ee 0x2cc401d420b80ca) (w 0x18ee3da83f68a3f 0x5cc3eb46838f16 0x1a1e03288ef13a2 0x1fd20fdc06503f5)))) (q (q (q (w 0x60440c464b8c96 0xbb20c7c64b031e 0x1ddc47542ed8222 0xb5c181464b91de) (w 0xea181c1eb04ea 0x2d2c43d46e59482 0x121e243803a8def 0xea141c2830075)) (q (w 0x18e401d46378c6e 0x157e2af803a8c73 0xea2b2c61b0ac9 0x1941a7462d8c5a) (w 0x125630d8494869f 0x151a2a5c0650a95 0x193c01d454780ca 0x199603286648c9f))) (q (q (w 0x1982333c0650ccd 0x194331466180ca 0x11f623e803a8cc7 0xea240c4810075) (w 0x123401d4485890a 0x122e245803a891b 0x1812304c0650c11 0x194303460580ca)) (q (w 0x152603285488c0f 0xd2a143c2870075 0x194305434b80ca 0x1be603289728c17) (w 0x2a8a2b1c61b0ac5 0x19459b475580ca 0xffe03283fe8f53 0x1f623dacb3d0075)))))) (q (q (q (q (q (w 0x1944c647c780ca 0xc5e18b803a8faf 0xea3ecc06516f1 0x1944ff47eb94be) (w 0x1926324803a8fdf 0x12b23fac61b186d 0x2fbc01d44ad8c36 0x207e4c8803a903b)) (q (w 0x1ce24acc0651341 0x1944d2473980ca 0x25d603289e092e7 0xea3c4c0650f11) (w 0x194505498d9536 0x39e03280e69323 0x311a4d0cc5d0075 0x186c63049a58c36))) (q (q (w 0x278630d8c0a93bf 0x1392393c61b0e4d 0x51c01d44e58c36 0xf2603283c8828f) (w 0x26a23fdc7fb0075 0xdfc01d49a980ca 0x22be03288ae86ff 0x285a4dac0651369)) (q (w 0x28fc01d49eb80ca 0x27ee647803a93df 0xea4fec0651431 0xc3c01d47bd8f7a) (w 0x27fe0328b10861f 0xa123e2c7c50075 0x194666428580ca 0x84e109803a9403)))) (q (q (q (w 0xea502ca370075 0x19432246cd8d9a 0x281e30d8bdc8c8b 0x55a106c20d0075) (w 0x19451c415780ca 0x35603280d49417 0x14a225bc065096d 0x19448e452980ca)) (q (w 0xf8e03283e2923b 0x341a0a2c0650289 0x1945304a0d80ca 0x285e0328d3e941f) (w 0x17f250cc06514d5 0x186c2ce45fd80ca 0x196630d86588b3b 0x26da50fcb570075))) (q (q (w 0x19454e49b780ca 0x2e605c803a9443 0xea077c06501dd 0x14cc01d47038e06) (w 0x288e5a3803a8a67 0x22ea4b1c06512c5 0x18cc01d48bb80ca 0x54e03281528c67)) (q (w 0x2fe251bc06516c9 0x33e401d4a3980ca 0x4a630d81289477 0xea31ac6350075) (w 0x1940204a3f949a 0x161603285848083 0x6ca1cdc0650735 0x19450941b380ca))))) (q (q (q (q (w 0x25603280949427 0xbea520cad90075 0x19411842fb80ca 0x7b603281ec8463) (w 0x1cda29ac0650a69 0x1940bb473780ca 0x2fe03280be82ef 0x1b6225cc61b0971)) (q (w 0x19420946d980ca 0x1cee39d803a8827 0x18c21b4c61b06d1 0x19416446318c36) (w 0x16de30d85b68593 0x1f02523cbb90075 0x8cc01d47c180ca 0x22ae03288aa8467))) (q (q (w 0xea41bc8370075 0x194401d45b38b66 0x236e03288da8ca3 0x1e92115c0650455) (w 0x19447847a580ca 0x1e16032878491e3 0x25b2430c06510c1 0x1d6401d496d80ca)) (q (w 0xaae155803a8eb3 0x1e1a02cc06500b1 0x186c48f478780ca 0x9a6134803a923f) (w 0xa32525cb390075 0x25fc01d428d80ca 0x19430d897692ff 0x25de03289c28c37)))) (q (q (q (w 0x246a4dfc065137d 0xf1c01d491b80ca 0xe160328384878f 0xea032c06502c9) (w 0x86c398403b823a 0xadc34c831f05fe 0x1aac38b82d905ae 0x5964e888ee823b)) (q (w 0x320217fcd6d1285 0xb6c41149c38aae 0x29360f383f693a3 0x19ec33c85f10cad) (w 0x25d42ab8ce68caf 0x24ac2708936949f 0x2956231877894a7 0x295e47689b511d5))) (q (q (w 0x21dc43789af0c11 0x29662c98c58935f 0x238252fc4351929 0x298647788e70d0a) (w 0xb6c531c2750fad 0x2362535c83511b2 0xc6c2154a6f8d0a 0xf601e809694e3)) (q (w 0x10c04bca2512e5 0x29e60258bfa94ef 0x121c1f7883716b5 0x61c42148379446) (w 0x34744684a7d9042 0x64e53e88210326 0x64e0c981c30ff9 0x1be20e1c25d1739)))))))) (q (q (q (q (q (q (q (w 0x94c1fb4a7d80d2 0x11fe23f88ac9503 0x1ec416a8b1b0c15 0x94c4ce8a4d07ee) (w 0x34742a687fd0846 0x242456c19311b2 0x1aa43a0854d0846 0x9c437c8459061a)) (q (w 0x218c0c98af31196 0x22b468e84f30ffa 0x22b616a83f689e7 0x3fc3d7875f00c5) (w 0x288c01c85150a22 0x2c9c230888f0322 0x8b462a82b30e2a 0x271c2f987eb0cf6))) (q (q (w 0xad43134191926a 0x23b44668c59025e 0x25cc1798afb11d6 0x18a407f8512949b) (w 0x2932289c2751432 0x17d41f785130a2a 0x25cc179863d0e2a 0x2a942d785430b22)) (q (w 0x29cc1148563156e 0x12fc2f9867b0636 0x18545ac86530322 0xfbe2f9867b045a) (w 0x5c40c6854f11cd 0x63642283ad025e 0x32740a8833f00c5 0xc6c50c822d025e)))) (q (q (q (w 0x64449a86fd175a 0x33ec08288c480c7 0x2864011806305ba 0x2eb4198831b0566) (w 0x198a031c19107de 0x18c0c641518c7a 0xcc4195831b0566 0x222a031c3ef175a)) (q (w 0x2eb40b8854f0662 0x2e7c12b8c78831b 0x314c5734191837a 0xfbe4d989748657) (w 0x239c6b0852910c9 0xacc01c884511ca 0x331c3c988648a27 0x14a6190812e8a2b))) (q (q (w 0x43450983210211 0x426498885511da 0x1f2c3cc849304e5 0xb5c16c86d30d42) (w 0x124c594812e8927 0x17ec47488850b5f 0x2bec0c685f30432 0x17d6196897305e6)) (q (w 0x17cc2fa8b191199 0x17d62b18b950cb6 0xeb438ac31b025d 0x1e662f98bad1632) (w 0x23aa445c2db1061 0xacc3cc85f5097e 0xc8450c44bf831a 0x124a2facd5f10a6))))) (q (q (q (q (w 0x8144968ab7143a 0xc0416e810d0346 0x17ec1908a1315ba 0x9d42b1818d0432) (w 0x2bec49a86ab0e2e 0x12fc2fa897305e6 0x2152086c06319e2 0x2adc16e84930aae)) (q (w 0x2eb418d8229025e 0x17d4086883d10a2 0x12fc4b98afb05e6 0x63410c85fb0ac6) (w 0x2e7a086c06319e2 0x4bc2158cfb048e 0x6ee51981ba8433 0x2b7428e82dd025d))) (q (q (w 0x6345d6831b14e6 0x24d4355810d19e2 0x64453984b88453 0x2af433141918be6) (w 0xeb41a587111312 0x12e630a859111e6 0x12fe331898b0695 0xc6c11682290971)) (q (w 0x4340c88bad1632 0x4360c685f30566 0x8620c8c2dd097d 0xacc4fe819105fe) (w 0x1644678818d00c6 0x154c30b84230c2a 0x6444a142198be6 0x17cc30a85910432)))) (q (q (q (w 0x5840868233031a 0x18f44bc41618be6 0x8b4227416182c2 0x5842f987eb0cf6) (w 0x4362f98b29021a 0x5861608cdb057d 0x231c467822b10c5 0x28240c18012831b)) (q (w 0x60e513815c8027 0x2e63fd80b90425 0x27ec44180b31495 0x121c511850f00be) (w 0x1fac195836480bf 0x2ce2af80f70bca 0x135a10cc5e5062d 0x128c4f5422980be))) (q (q (w 0x11b42a2422d88ce 0x232c53788d0857f 0x137c5a942ff8326 0x113e17989728657) (w 0x12e64738d5714c1 0x347c0ef82ad130d 0x12e20efc25b04ae 0x138c17f42ad8fe6)) (q (w 0xf7225cc8d11042 0xb741a5435f86be 0x135e2118604897f 0x138e16e84e100f9) (w 0x182228eca5f13f9 0x28222a2c43904a6 0x1de4ee80771af6 0x154e4c181170ec5)))))) (q (q (q (q (q (w 0x239a2facce30df1 0x1162388c92b0aa6 0xebc2a942af855e 0x3ce53f80f28aa7) (w 0x29fc05b873d01e1 0x19d239ec0f308fa 0x18b631685c98b92 0x1d8e0f3896d0489)) (q (w 0x329c18782a50075 0x1d8c62f82370406 0x28fc178862d15de 0xcc014873d13ba) (w 0x19dc1b283ab0842 0x1ba423e84cb005a 0x3c4011833701e6 0x2a2a01dc0b714fe))) (q (q (w 0x29fc07886e91586 0xec25680b70b6e 0x2762101c0f30996 0x26a2178c9c10b92) (w 0x218a2e4c92b15e2 0x351c0f38a21193a 0x1bf401180c9066e 0x17262e489a9126a)) (q (w 0x1724437832d0e21 0x113421083af05e2 0x3c403d802d0846 0x16dc53f84630192) (w 0x132c01d84ad016e 0xf640b5820301e6 0x3cc2658203174a 0x15e02b8aae8077)))) (q (q (q (w 0x15c0d581af0bad 0xec55783d1005a 0xee07984cb016e 0x1c2c5048d7b02b9) (w 0x2dc0648069005a 0x1164354842100af 0x8a03dc0f30996 0x3cc265807b09f6)) (q (w 0xa54054827a80f7 0x27ac3158b63008e 0x245c00a86f91322 0x2324441819311ae) (w 0x1e744b982f31102 0xcdc46f4203813e 0x170410f8abb04f7 0x148420242f18b8e))) (q (q (w 0x255c49e811f0d3e 0x9d41788901101e 0x18ac2b681a504ee 0xbcc4ce877313d6) (w 0x47e04f879d12e6 0x19c447682d50615 0x20cc278895b066e 0x233403c8c9c834b)) (q (w 0x6942ab8831066e 0x11c08f83b30a96 0x544ee86f91322 0x1bf44ce87730192) (w 0x1e62b289d9126a 0x6dc0dc82650489 0xeac10180790356 0x15c011841f0846))))) (q (q (q (q (w 0x118c06484590d52 0xebc27b84cb016e 0x11ec1e283650726 0x1ec1e9816b13b2) (w 0x121c53f803b0aca 0x4c53e407981e6 0x1e423086a3083e 0x11ec26580b70192)) (q (w 0x4e079807b07a6 0x11643548057083d 0x11ec2658013138a 0x4e079807b07a6) (w 0x15e4f5863d17d9 0x21cc0168a7503b2 0x5ac4ec80130e16 0x1ec1e283d306ca))) (q (q (w 0x118c243847b0aca 0x4e01d80f3016e 0x2dc385802d1519 0xec07980130996) (w 0x1e605b8a7f1486 0x1ee53f80b71485 0x155c4b982750315 0x47e3bf872f110e)) (q (w 0x2dc1ef8bc701e1 0x4c26584ad06c6 0x290c53f803b01e6 0x2a320c5ca7f016e) (w 0x3244ee86f900d2 0x1e401d80130996 0x17d20d2c0f300f6 0x271403c84cb0192)))) (q (q (q (w 0x3cc0c5847d034a 0x26401480f080f3 0x29fc05b841b07be 0xec03d80130996) (w 0x62c23e81a5138a 0x4e03c817101e6 0x2dc009802d00ed 0x36dc20f401380f2)) (q (w 0x107c21e82bc8053 0x29fc05b82d30052 0xa600980f30996 0x2dc0168a7f01e1) (w 0x1eac5388678805b 0x52a01dc245048e 0x5c40ce81e70e2a 0xec10780670a9e))) (q (q (w 0x110c224844b1642 0xee09c84a90956 0x7fc177866f17ed 0x27642e68245037e) (w 0xcdc09d803b0b1a 0x112c33b8421155e 0x107c09c84a90892 0x5ac014802d0046)) (q (w 0x3cc2658a7f016e 0x2dc53f8a430026 0x152c51884c28027 0x4e3af80128053) (w 0x12640558c0108f1 0x1cc1b78535055e 0xb637c8991008e 0xfa407d894101f9))))))) (q (q (q (q (w 0x21fc009852a8077 0x101c2ea85a280cf 0x116404f87410f3a 0x1de2de835306a2) (w 0x219c22c806f12a5 0x20041a98351067e 0x219a03bc07704ba 0x1dc01140798672)) (q (w 0x35c412407791ea 0x26647b8a6d00f7 0x280415182f916dd 0x271c37e882505b6) (w 0x38c52e875d0e2e 0x237c3af88670157 0x19c47b40b7865a 0x219a03bc077016e))) (q (q (w 0x5fc41240b7867e 0x27e45cb840881e3 0x200403789cf0d92 0xd44412834d0fda) (w 0xb5c02d40f386a6 0x283402083210492 0x1b0c380870d115e 0x237c0828b770d8a)) (q (w 0x23f40378175066e 0x9743cd40018002 0x211c000880108b6 0x603b890101e6) (w 0x16e2f281df173d 0x642079c6b7097d 0x22f42c8831b0126 0x1b92049c5e50c2a)))) (q (q (q (w 0x2a3c04982371592 0x16c48380f30e1a 0xd5c19b88df0bca 0x16e03b890106aa) (w 0x4ee1aa83571591 0x447d80f100b5 0x19c05588f68003 0x613d800111ea)) (q (w 0x16e1aa835312c1 0x22c2055c44f0275 0x1e603c80018002 0x1e42af810d0b75) (w 0x219c03b8901067e 0x1dc48085e50002 0xce446f40778156 0x6000886700ee))) (q (q (w 0x200203bc4871379 0xd4415740798dbe 0x23dc03d88f706aa 0x1bc211807880f7) (w 0x1dc47a840f080e 0x11643b3805b11f2 0xd4c1a8897513f2 0xcdc46f833f10ce)) (w 0x15d203bc59100f6 0xd5c1a8807707de 0x2da03bc00111fe 0x5b80b6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,132506653843511),(2,14794586003383372562438),(4,837756402579759239),(5,98967590600839),(7,98967590600843),(8,16712081486),(9,14161666199),(17,174),(19,1121523315909451977),(20,240186967199498103152342990870),(21,8892371089404626256054),(22,18943588250979731433760804757630607382),(23,936862535436583047),(24,114363102478471),(26,15101255704),(27,1085481322133446801),(28,14362787926),(29,209530010150096005081521412084636491548285924710367238),(30,53198971783196262018416775),(31,16711614645),(32,1441184320109928477),(33,12618090910408166268950),(40,12618090910408166268998),(41,1058470171944542347),(43,8855491109851293827154),(44,70730425516595134570651674),(45,1558341684445077563),(47,986406528108871734),(49,132505849405495),(50,8080196385067437056042),(51,15503909071),(54,7890565457472423925014783756255249),(59,8892389085655354335287),(62,4464621025927824343072),(64,544997684231733304),(65,247614002861602096447494873094),(67,1342130966025822218),(69,103367400792108542871592982),(70,16711647413),(71,86865244250142),(72,827030392371196752716760342545),(73,8892389086205579812896),(74,29233222134314316329596796922178171858345584148490),(75,343),(76,188030850195511),(77,16926990841650492131713038),(79,416),(81,57491443542417847953778846112267059206),(85,63226415374391),(86,916177787583101432530488442964),(87,16711647346),(88,9187577553474702426318),(89,1085496718316494962),(90,1058472919313989746),(92,8338914727845095194738),(93,9187577559522016379086),(94,1504317179809054734),(95,2028481148238286038349670804348957),(98,36574286156395326617550880),(99,14698078355),(106,9150404802557564420126),(114,118477903405421912725274630),(115,15101239470),(117,8523413693780991590574),(118,117269494288334069109948482),(119,270246216292581401),(121,11807001703885046210592),(122,12987016787981905813536),(123,1085496717980950733),(124,1666466566462398514),(128,123615100178952994481725446),(129,1012654900665982928595003260938),(132,4746623645332425819207001845456928),(133,27506087995559712257204238),(134,16174653495),(140,136351656149024),(141,120407060537458),(142,71952335094390630085134960507564015639),(143,4746653355892999837050313785360439),(144,8080633274921410183302),(148,69521278363136448215449715),(151,4026990624),(152,1017933926738837618),(155,8080619762471717273746),(156,123709286916303),(162,32989308600346),(163,74962256311735308865028210),(164,13872496542763753201720),(166,544988887132012576),(168,1693488158186733624),(169,4564002723181297032928555589623839),(171,355801964828901393),(172,1288047087694594070),(173,1288047087694594062),(174,1288047087694561294),(175,17044175241230),(176,93702598165047054264844328),(177,12765561280206010277919),(178,1080966175620202557),(179,931005871798895180185370263648),(180,8560329705974331482318),(181,116009685147786),(182,1121528812259229774),(183,1008926173902356513),(185,1080950782457413665),(187,58830449360938),(193,26599578134303431016497166),(196,123155906789409),(198,65893320177534707198853134),(199,10604380193),(201,12214255649),(207,851282596570955932),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(216,129207314391179),(217,3357573164031870754841),(218,14905419600110310195234),(221,792356586808438597562869219360),(223,131953543487632),(224,8707921672962785812686),(225,9187564030580252598417),(229,1324087979945549830),(230,1324114368224616454),(232,69823804974949733793865862),(233,1044962121572753543),(237,1080925489729904671),(238,38219138714800128892264596842663231622),(239,1121528813869998255),(243,16644489273),(244,1121523315976560841),(246,960738189015586722443776229393),(248,1612345298024603689),(251,1670883296013762582),(253,62129386946608),(254,891425031574052344718489354278),(256,16712106153),(261,9774940824157369249809953751065190916739494461450),(262,1058472919582457970),(265,120410952908914),(266,837765199746654346),(267,1053944578930204810),(268,136905372819570),(275,98967926169768),(276,8080493622092751953943),(277,409860003831472142),(278,517967839459205205),(279,1121528813870252205),(280,4464621021529240895520),(281,16711524466),(282,132506251952273),(284,8892389103253648261258),(286,1058466322848489614),(294,96722109187342873920225336),(298,277328793864097631546246447120),(300,117570471193471488694116358),(303,8892168412026620747834),(305,833263249520951440),(308,2039922),(312,7600878292668978028559),(313,112443752355270242096021554),(317,11744600122),(318,11289920815357093109778),(319,10604478497),(320,118211392749703),(321,99517816004722),(322,32989308665882),(323,100617327632498),(324,86441553801713007995387935),(325,9150512881256066441231),(326,3568255355678995814374085643310471410817900550),(333,846816880043695580120248672326),(335,117570471175457090184601610),(336,126034796609696959604080660),(337,1288077324264357913),(339,56221766033153742198685836),(340,1482931),(341,1058472916428152946),(342,8855446079358685888570),(343,47834259308566),(344,2028471242300489109506482273075206),(348,1080963973643952151),(351,6937391256114866212516770131591240),(355,1067469673812541582),(356,63779392602162),(357,11437499272096353927190),(359,12987052816778656350240),(360,118210789040295),(373,199018785882147),(374,856757880895007686586643243027),(377,3449203),(378,128649974784033),(381,871584747920421576047277326368),(383,8855446074959027961910),(385,6368961373795883989433495803322417),(389,2176968032515577339926),(390,117659959279639),(391,124256962101362),(393,15772237997),(394,123615100291544634567647238),(395,16712040562),(396,122407096840658888262115334),(402,500915750973232424705161973518060919259202),(403,247606446115881701997610811420),(404,247725469376651278),(405,136129065503743931046839593349617379590150),(406,187),(419,1630361895557636173),(420,14942268070955837972498),(421,175925887434784),(422,123698749366295),(423,175925618933792),(430,14794739153262386675778),(431,1121528813937549494),(436,7505070978810781986970028349177906),(440,1085496717242704070),(442,12027664488512367419398),(443,12027736546106405347334),(444,12027736550504451858438),(447,986400482003206258),(450,481935193277063238),(454,8523413693231168536710),(455,124258908258418),(456,1049465171377447046),(461,1193225992035504769351963476334033625973735442),(466,1504253408134668358),(468,1049465171444646094),(470,1116994974383554617),(472,13651558952244345192471),(473,8634112177563386011744),(476,70730462468695505940086929),(479,12175256455500821782538),(480,12175328513094859710474),(481,9187577554025263587538),(483,1085493969134739570),(484,1441184319908610073),(487,132504909906065),(490,1062978718636040331),(492,15033679905),(494,136904768405672),(497,436899196801646618),(499,1639371844329496620),(501,269902968788146322503121567778),(503,359),(505,297137347494716231541116469282),(507,3758489632),(508,8523382166934332252302),(509,819754099772031030),(511,53332488683552),(514,12987016787981905428497),(515,1504246261309063238),(517,1504246261309063182),(518,1504246261309030414),(521,986372986695770134),(523,1085497266528444559),(531,123314603015258981840576578),(533,4026925088),(537,15200626076826045120544),(539,3514711),(544,916146359274931756155043266610),(552,2312442301262406305528384630046738),(553,1121528814205804689),(554,12987016787981637378080),(555,931042139757982528365619109949),(556,428),(558,72846340929954487597588656),(560,132505379938511),(562,963870379506655255),(565,1117021914432864371),(567,826978101976098343806891646990),(570,12470404365078758055954),(571,12470512451469814947858),(574,118211795902578),(575,12214255646),(576,120410819158130),(578,117112149532786),(579,120410953375858),(581,118211661160562),(582,120410684416114),(583,277330306866150144393750085666),(585,4126125166018348756271647798104106132606124066),(586,981901281160478835),(594,16617236399593237087901235419493253126),(598,981902930495455347),(601,113257818472505),(602,72846082441320582454108183),(603,29319845736439718850330655),(604,8855446074959027953718),(606,1117021357562339383),(607,1441218405239021600),(608,1540279456911474758),(610,1540279456911474710),(611,1540279456911376406),(612,1540278906820018198),(619,1657439569421631592),(621,122408203798455938494070850),(622,12765628834200420999194),(625,4464621025927757226016),(626,136355616759923),(627,66526292213785),(629,136129065463146919049809389030130734678022),(631,7018293144695921571928420030791706),(633,123707273224246),(634,2434136767347830231678982132613144),(637,932356186829086859),(640,1085485721589465289),(641,2028436574840827119644608366379039),(642,1558296054712582170),(643,1558295504352788506),(649,4543799557759496850596632258363447),(650,767579045237236939775961128998),(654,18777373921610477886373849802238869536),(655,118207567519858),(656,123314123386407213708361757),(657,123314123386405015691821122),(659,124528251687765581783891993),(660,32439351377949),(661,127008023109782),(662,12987052816778052313120),(663,10551974491763392094230),(664,32438814507037),(665,1053962723623813234),(666,463919145969901590),(667,15032655903),(668,8855419042361449373723),(669,1080930438539059255),(672,262466865186225991416331493382),(673,136905037021384),(674,1657386792527863825),(675,1585320401323098144),(676,1585320401323032608),(677,1585320401054597152),(680,123709286514833),(681,61356343022191452939870230),(684,194620672491619),(685,194621209395299),(686,124807925784691),(687,129208120270962),(688,15705358563),(689,15436898419),(690,15705333875),(700,14698496147),(701,13208332681419566997542),(703,1080987070233444441),(705,16376045725),(706,517946396431958042),(709,9150670557277851328681),(714,36574249186331140179812377),(717,48384350666774),(718,74962256293718162583183475),(719,132498466873425),(720,1053921485226065969),(721,199027308986435),(727,33801217517914162091059664019925704617703873200160),(728,123616834470149993273892898),(729,8892389113149185663090),(730,9187559539075454533801),(731,1103501769634365555),(732,9150670557827942711496),(735,10884029392041627942946),(744,15772434605),(752,32947139713123221101887532),(753,2031673),(756,1630431714076123171),(759,4219253764885110406635521900691482),(764,128657559011467),(766,2454453846526764071806047716130848),(770,1657386792527921232),(771,1657386792527921200),(772,1657386792527724592),(773,1657386792259289136),(774,129207314800667),(775,792375319070627035314632597536),(781,554663031952743786333545431062),(782,136904768413877),(783,127008022642823),(791,503637843795665278203456558679590902759458),(792,70730646661362233630933022),(793,9187537010630480781426),(794,136904365981810),(795,134155586650226),(796,134154512908402),(797,8855148803290304872478),(802,113652751966364216383176756),(803,1675405039931916340),(804,131957100552306),(805,886437612163849164542370693178),(806,846853145309220564801958363154),(807,16443416690),(808,12147990642),(811,132504574460085),(812,9150688560678224183411),(816,1693419988130267224),(817,1693419988130267192),(818,1693419988130136120),(819,1693419987324829752),(820,136351186878518),(822,1121530463808970936),(825,122105197404644304371384354),(832,9663946783),(833,74962256073004392680521758),(834,508960090113040416),(835,8855274911783164182576),(836,1441218403963764753),(837,72846451650959024357851345),(838,1115127104275570395223909618900013957127421958),(839,2271899778879121177442568313651206),(840,14351864145614343323654),(841,8486466158039661658246),(842,14499438098204019736582),(843,14647012050793696149510),(844,14315123789751604543522),(845,1058470171138973835),(846,14942159955973048975366),(847,15089733908562725388294),(848,15089887040847405711394),(850,3449143),(851,8855419053355559501905),(852,3514655),(853,3547451),(854,16643465271),(856,193138594659002634868287946758),(859,16175161405),(861,3514649),(862,3547417),(863,936862535235526801),(864,1540347076943732806),(865,3383583),(869,28723388447),(870,1121525515335155826),(871,14499591230488700059682),(872,32040223802813787805122570),(873,14794739135668052885538),(874,14499591248083033849922),(875,549957784193497929607120731413282958934050),(876,12987052816778924843040),(877,3186983),(881,120410953392282),(882,1062978720179241074),(885,3186995),(886,128649974456375),(887,282270278373146871828672757766),(888,3187015),(889,3383607),(891,1116979575516766238),(892,17594266599438),(894,3547447),(895,1121528264315805896),(896,3416379),(897,8338896710697806643314),(899,282280555275775397087943393298),(900,247606446115877198397983440924),(903,120410617798861),(905,16926990787607296603275286),(907,3547457),(908,3219787),(909,16174915772),(910,2332724718724998253256490438705158),(911,14647165200672710262850),(912,3285353),(913,14942313105852063088706),(914,15052993570294320398402),(915,1058466323318284403),(917,3318099),(920,175925887369248),(921,819742001720664094),(923,409845160357371918),(924,931039717331005828323848421448),(925,128657961640050),(927,911193692718559914615343013959),(928,3514703),(929,8043618171432042995739),(931,8892389113699881304244),(933,3187027),(935,1080944184179867760),(937,950361788171845811),(938,13872496542212319518776),(939,289712427268365160154757873716),(940,14295728242),(941,1085494517279613073),(943,159),(944,3383643),(946,981884780364947479),(947,3514715),(948,986406529585987784),(950,136351924568121),(952,8043708259925788049435),(954,132506923376816),(955,13208413754460270772294),(956,104576031409769848825667615),(957,1116972981198831736),(962,67707889516604968001077280),(963,436899746691670033),(964,32438948806682),(965,1116992773749678110),(966,1117024661197946937),(969,11437499272096421175334),(970,130307833077937),(971,1008859096780365847),(973,132506923434160),(974,3416427),(975,36574175471427284195606553),(976,3481963),(977,74962256262181963698995232),(978,65894058065325255209631776),(980,29319698144468883111936022),(981,1843233),(983,10551929453568162258970),(985,8855364983771751915550),(986,120410818691186),(987,1085497817022742734),(988,98416425255046),(989,94906506713487256041439262),(990,1017931727581429874),(991,118207566995527),(992,29319698112917294823981070),(993,12618036865563303231567),(994,8338874179505261527154),(995,3579064710499651502097),(1000,616564261504849560192244039702),(1002,8634058129426230091926),(1003,30790016974870),(1004,29319698112917294823981078),(1006,3579060201952221806617),(1007,132506252337312),(1008,15101173963),(1009,1058470170803470504),(1010,1085491219147350155),(1011,284753715308100463677694885914),(1012,7302553858654636807934968194465862),(1013,15839436914),(1015,29319845736440270149648410),(1018,136355281272947),(1020,10551785325185745502233),(1025,1121523314097250473),(1026,1040455773166362759),(1033,8855274878243026100282),(1038,124259244089458),(1039,1058473471284658290),(1044,1080925486911315991),(1051,986406529921564786),(1055,55497419007054343473973257905663180870),(1056,132505379864764),(1061,66524144861216),(1068,9039985588135381270701),(1071,901329760518984575619112189995),(1072,96723216208173269390852128),(1077,1085495068646301872),(1084,59487983428382150590640564383324520527),(1086,8523413684433464967302),(1089,819735405792378934),(1091,837749804301860922),(1093,126450682765367),(1094,8670987648569691291822),(1095,132505379938449),(1097,981864992377716826),(1099,29922832695026112912244742),(1101,119852807692343),(1103,8043618172539943247899),(1105,14362820694),(1106,927827290380279867),(1107,65889888668765151050661916),(1109,62266394973562410019053594),(1110,12415533088),(1113,8043618185727237677083),(1114,1085496718316134569),(1115,1117015863494377505),(1116,128107534688406),(1117,50583642456090),(1118,16175161532),(1119,129207314800794),(1120,1878064273109434418),(1121,75264524642109967228846253),(1122,16643981342),(1126,8634112156672665083962),(1133,1657386792527716369),(1137,59485062437019639940397353020015870024),(1144,67797767440828522424378892325744795677),(1154,85770027606044),(1156,1121528813870227632),(1163,8634112154473641828406),(1165,544988887064903712),(1166,206716307021912),(1167,1666451723256750181),(1168,4543710409148386094868209466605594),(1171,255044967754003262176997064721),(1172,792729753094307879),(1178,432),(1189,7505070978810781734718419558088734),(1193,1932087675817869326),(1196,66528238829624),(1198,13892706439),(1201,1072108970797892674968132771862),(1202,1639370194860736556),(1203,124523824041332732282142752),(1204,104576326557677776622018591),(1205,12322934001327489499206),(1207,196819561537571),(1208,113813011112078),(1209,420),(1210,424),(1211,18438295717155610491609113),(1213,10551803340134145040406),(1214,614091105900292572029103235270),(1215,136905372786802),(1216,1117024664016519257),(1217,10551947470165694996502),(1218,708176663915671796788658708502),(1219,9187564043223227007144),(1220,3449209),(1222,124259109585010),(1223,8264979067335235330075),(1224,17594266632214),(1225,120410952908947),(1226,36574286124865180886564896),(1227,1585320401054597151),(1228,10551974489564368805902),(1229,8486484160886587252763),(1230,413),(1231,1103511116020621519),(1232,1062978720179503218),(1233,321),(1234,1040451375120064627),(1235,8670987639222433071242),(1236,53332220182560),(1237,15101231311),(1238,15906644173),(1239,911196412728069753011326812190),(1240,1121528813870399654),(1241,3481959),(1242,517972787932479526),(1243,66527433523256),(1244,1103448436743397464),(1245,111829881547431942942285874),(1247,409868250168680467),(1248,136905305669845),(1249,109412029908202684592807978),(1250,116562259992721),(1251,3547423),(1252,136354474958935),(1253,277330306866190676790396420130),(1254,16644431929),(1256,102258474164279),(1257,7505387888133931411227947395670043),(1258,10551947470165694996494),(1259,10551974509357457203214),(1260,1040455773166624934),(1261,132502963167313),(1263,70730241085246973819846771),(1264,981902930159935603),(1265,1013423728900579470),(1266,1396182408629731366),(1267,72846488553454371031695569),(1268,118211527385238),(1269,63779392733266),(1270,2629947),(1271,136904365719666),(1272,132506923581642),(1273,1292580927314640918),(1274,8296332496021207130562548075782162),(1275,3514721),(1276,3481935),(1278,53332488618016),(1279,13872496542762007986201),(1281,1292566082363932698),(1282,16711614578),(1283,986405980031524979),(1285,517972787932512298),(1286,1441182120080048145),(1287,355801964828868625),(1288,120410416455834),(1289,1441184320109936669),(1290,13872496542762679066649),(1291,931005871798895159290219675704),(1292,517946946456313882),(1293,2629943),(1295,1099007517198532722),(1296,409860003831472150),(1298,3449175),(1300,26599578080260235488083990),(1301,544988887400448032),(1302,2547999),(1303,9150593984536427307062),(1305,1117015865104793657),(1306,14315123807345938333762),(1307,12986944727088460570656),(1308,517964540790104090),(1309,8043744285425212391538),(1310,14430027799),(1311,16712007794),(1312,1058473471284396146),(1314,3416411),(1315,1121520566325100658),(1316,136905372737720),(1317,120410952876146),(1319,517973337956999210),(1320,2068998919981883390543564107759622),(1321,9150593986729276547159),(1322,104579868404599722252656671),(1323,70730646787462470421659686),(1324,108203325485551235583762470),(1325,1085494517078286505),(1327,2292159902540046377448017102250018),(1328,72543814246066556087255072),(1329,517946396499173398),(1330,1035930179346415677),(1331,53330273763357),(1332,13208413754460270542886),(1333,8855256873742201479190),(1336,12683968544),(1338,8633787858466026315806),(1339,517963990832963606),(1340,104576326557677773400432651),(1341,129207784546474),(1343,183),(1344,62126165327889),(1347,12617969311018801094687),(1350,8634058125027579117706),(1352,7600896314770914394139),(1353,986406530055766216),(1354,3039543),(1355,968387732895285383),(1356,8855274911783164182555),(1362,16175079636),(1363,3416435),(1364,4665484102188652763256395961466894),(1365,129207784136843),(1366,130306826453197),(1367,1058466322848465038),(1369,72846488503903778604712080),(1371,132506923581610),(1372,13577312604388730871887),(1375,1121528264315805900),(1377,16376537323),(1379,837768498281513018),(1381,111830102944390724457275474),(1383,810742502202261534),(1386,1540213),(1389,1933493),(1390,11585073225236054728730),(1393,1117025214175502509),(1394,129207784661197),(1396,1085497268072161425),(1399,129207784300717),(1400,1117012560865607769),(1401,16175079631),(1402,16711852220),(1404,120410281820299),(1405,3449191),(1406,1040449725315760270),(1407,86445058993852977741291542),(1408,968390482010407111),(1409,123705662603408),(1410,8265123232005697019962),(1411,118211594117267),(1412,15638208713),(1414,132506923630768),(1415,1013428127887089814),(1419,127008023060630),(1422,16710967353),(1424,1121530463741853896),(1428,1933373),(1437,129207314784410),(1440,123709286916241),(1441,1085496717980590253),(1442,14462706763836066160646),(1444,10551929440923711389721),(1449,2028466290842674116885172300431366),(1450,127007620407462),(1452,1999021),(1453,1053962723422486732),(1454,1121528812528042168),(1455,12765561280205473407007),(1456,1080987619922919581),(1457,7505387856700126030729720984199195),(1459,247616118703174372530829410332),(1460,1121528813870252208),(1461,9150670554528199868616),(1463,11437373169657520209951),(1464,13577348635934797389872),(1466,7018293135022669957784852675117087),(1467,10551803340134145040398),(1474,8523382168583599734931),(1476,12064621012759039246370),(1477,16711852201),(1478,129207784562893),(1479,1040445326933483655),(1481,26296202859679909463449626),(1483,1843281),(1484,1035946125889749192),(1485,16175161525),(1488,26599578080272879938953242),(1489,30225285546889652440727562),(1491,136905372786901),(1493,11584825526706189361181),(1494,16174776493),(1497,134156593750204),(1498,2039989),(1499,16712040629),(1501,12765628834750780792858),(1503,33853944681719847509622818),(1505,1121523315976298665),(1506,1121528264315732168),(1508,15839109291),(1510,1666466560019808338),(1511,14698496027),(1512,100949475365906288218857546),(1513,136904701657257),(1515,1058466322915647630),(1517,66526359519264),(1519,1040455772629491847),(1520,10551893412126692425745),(1523,1013423729169260689),(1524,1044936279223894046),(1525,8634058125577939419334),(1526,134156526633164),(1528,1085494518957662409),(1530,1116994968142667834),(1531,1117024664621293736),(1533,12765664862997775466522),(1535,13355924648406880313355),(1538,1085462078800461854),(1543,16174686377),(1545,86867257516055),(1547,14697521179),(1550,851268850863530128),(1551,15772262588),(1553,1751932143837470730),(1554,8855364996965891448886),(1560,53330340937759),(1562,6715317436811363737627),(1565,1121528264047296712),(1568,12618090908207934595091),(1569,10551929453568162258958),(1570,792729752825061391),(1572,1121523315976626377),(1573,837701420219359255),(1574,837765741850910743),(1579,15089945614031377539106),(1580,13208386729564038815782),(1587,1765440743427858438),(1588,284753715308032908034016804895),(1589,112443752355270242096283730),(1591,15772000413),(1593,134152902312092),(1594,1116991675178483832),(1595,13651113095329265180691),(1596,75264524642109965081100456),(1598,1085496717980852429),(1600,13355924648408021327914),(1603,124806650757288),(1604,98967590600871),(1608,13208413748962376736809),(1609,93696068076206599713513494),(1611,136903225057464),(1613,8486430102296889712670),(1614,11437499272096421175318),(1615,1121521114201645228),(1619,98967590625448),(1620,927840490828922958),(1622,8855274888140710928435),(1623,123708950945937),(1624,8265123242997524987979),(1627,1008905284121591904),(1631,1035883993079472151),(1634,15101141191),(1637,12766061192959392145434),(1639,1819518574713471015),(1644,1058470171944280203),(1647,1121528264047468751),(1648,8670956117324985655441),(1650,252569993078367505851036745734),(1652,129207314800787),(1654,1058466322915647623),(1655,15100797085),(1656,16174653597),(1661,1116992773615460380),(1662,792729752825872427),(1663,86441406191729420733243409),(1665,1085496718316142761),(1669,14955417426364607916704153666395979791),(1670,131953140301878),(1672,12618469225971206258775),(1673,1116992772810154000),(1674,1062978719373934731),(1677,100949106403997718168084494),(1678,15100780689),(1679,136905372786872),(1680,8043744286519219970071),(1682,1085494517749383337),(1685,13872496536165609562167),(1686,16616688715104353277841031299877453839),(1687,1117005969499996217),(1688,9150404814659709632569),(1689,103915124400186),(1691,111829881506892948957519927),(1693,12765628834200420605963),(1697,981883686357368922),(1698,1117005963795832910),(1699,1116994968679555130),(1701,1085496717980680366),(1702,284753715345052498618726211606),(1705,8670987639219748421766),(1707,963872581348958266),(1709,1117010367815032890),(1716,9150666047630171045977),(1717,9150593984536695742522),(1719,100949475365906288218857486),(1721,8080642294766793973914),(1726,123616354679162591376637986),(1727,16617195854583186365523331486006263823),(1728,16644497528),(1729,203417369329699),(1731,1085496712611577990),(1733,136904298848444),(1741,113254932422687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de13d80ab00ed 0x54203cc0ab11bd 0x1dc458407b8b22 0x2de16d882480ef) (w 0x15d4203859f0b81 0x25d457d89f90f42 0xd5c1a9835112e6 0x1dc480800111fe)) (q (w 0x2dc0ca834e81e3 0x185412389350e2e 0x112447d844d1002 0x2bec2ba85910c26) (w 0x17042ec835112e6 0x24041ab89750f42 0xd4c00088ff00ee 0x2092000c0f111ea))) (q (q (w 0xcdc458407782fa 0x164451f407980f2 0x2bec3bb8575120e 0x2ac1ab835112e6) (w 0x237c000890311fe 0x12fa000c8b1066e 0xcfc43380771652 0xc5c48340779162)) (q (w 0x1e842d185d900ee 0x1de49a89750e2e 0x16c47c80b90131 0x157c22c8767086e) (w 0x403c833711be 0x1e403b82b31162 0x157c19b80b88003 0x453f88c880b7)))) (q (q (q (w 0x1de18d80ae8003 0x27a03cc3611549 0xc845d540999182 0x18cc34581468157) (w 0x157c1b0898d0a9a 0x75c01140b7903e 0x2c241b240f1816a 0xcdc11f87bd14f6)) (q (w 0x157c43e881f016a 0x1214523413b81e2 0x107c09c868b17ee 0x51e0fc81a907b6) (w 0x343e280b70921 0x90c1068a7b028e 0x207c05a8337047e 0x4ec078855f10fa))) (q (q (w 0x157c166838e816f 0xb344c6413b816a 0x51e05b80b50abe 0x4ec0a382d10921) (w 0x4ee00680b7016a 0x269c10a85cb1791 0x2dc0ea855f066a 0x6a20a3c13b016a)) (q (w 0xf6a0a5c98d050e 0x51c1068a7b1356 0x3c405b813b0296 0xd9205bc55f016a) (w 0x157c53d80f1998a 0x2d84199413b816e 0xaa42a683090822 0x2adc2f6864f0cf2))))) (q (q (q (q (w 0x1b94106813b131a 0x31ca09dc0b70abe 0x117c1b28d1d0c9e 0x51e2a682a9074e) (w 0x12140d5821101cd 0xdf41b2864f143e 0x4ec18881470712 0x39e05b85eb0bca)) (q (w 0x17ac073898d01e1 0x70205bc0b70abe 0x2dc3f5854d0272 0x16ac1ee40b78abe) (w 0x1c408a815a81cf 0x4065810281e3 0x4e65a0854c8207 0xfda09dc88f0c2d))) (q (q (w 0x18aa0a3c2530302 0x123a0a5c5750f7e 0x54633386650c82 0x4d20bac4250a91) (w 0x2d020c0c5110af2 0x342a6813708f6 0x62e40e8364826f 0x5620c8c48b0355)) (q (w 0xac426241959406 0x65608b8194834b 0x6a600083450a39 0x92c12883270a36) (w 0x146428b87568357 0x61c50941b78002 0x1ee03d8636830f 0x6420dccb1706c9)))) (q (q (q (w 0x29ec03084d10c3e 0x20740dc85eb1342 0x11f426840618abe 0x44400f8a508323) (w 0x264415784df008e 0x42368a770df2 0x15d41cb86608373 0x15ec44c41c18b2e)) (q (w 0xb3a0eac1a1034e 0xa7c07641d789c2 0xffc354842901e2 0x76600084591352) (w 0x14fc07683970709 0x2e6c3a341f98002 0xb04516815883ff 0xcc1c580b48407))) (q (q (w 0x16b40e940338c3e 0x74e0b2812e816b 0x85643b816501dd 0x86c0f58d2d16ed) (w 0x74c34386a904de 0x11644c88285028a 0x23bc43b89491142 0x40b9816510ae)) (q (w 0x1aa43fc883482e7 0x4ac43b80ff08b2 0x29fc46c812510ae 0x12340e9c50f0257) (w 0x166c20189a8847f 0x34c37c857f0487 0x24fc0c28925106a 0x333c0e4869c8493)))))) (q (q (q (q (q (w 0x40718b6f058a 0x5ce54c817284cb 0x15fa13dc58912a1 0x20d40bd81831356) (w 0xeac13d417b924a 0xb1420f8557038a 0x2a9c35283670c56 0x38c04f8973055e)) (q (w 0x21dc244892508c6 0x22fc2b28957067e 0xd94686823f0256 0x23ba0c1c483078a) (w 0x236413dc275066e 0x8fc03481830676 0x1442154c12b0a22 0x8fa0c1c12b0306))) (q (q (w 0x60e686818304f6 0xaa4241846302f5 0x38c0c1807f1022 0xcfc43b833b11b2) (w 0x74c0118489124a 0x60e54c821482f7 0xca210ac55712ad 0x153c0cd881100de)) (q (w 0x60c46c8275122a 0x5ec53f88d9106a 0x21dc11f832d11de 0x21dc12489148307) (w 0xdbc1d289fc8493 0x1b8429181cd084a 0x1cc121869d0d3e 0x1d044c886f90226)))) (q (q (q (w 0x92213dc00108b2 0x74a0c1c17b0306 0x60e19e81830912 0x29ac15c89931249) (w 0xcb4477812b0306 0xb6c0c3412b847e 0x61e18d80ee8307 0x23bc29c897701dd)) (q (w 0x29fc46c82db065a 0x4ac2a78171106a 0x80a077c75f10ee 0x74e477853904ea) (w 0x8fe1db885f1901 0x3a624580e909a1 0x1f743338399036d 0x25244af82e913fe))) (q (q (w 0x1dcc2a386c71312 0x61449282a30d86 0x27bc64f8a048493 0x23bc1e482490466) (w 0xa8c361870d066a 0x20d407489250afe 0x4ac4998287030a 0x3bc49f875f10ee)) (q (w 0x151c14a81b681d3 0xe544c487730cca 0x1f645c986c70d86 0x61407187af1742) (w 0x257c46c89490f1a 0xa541ce81b68467 0x1dcc33286670a8e 0x80c36386c31312))))) (q (q (q (q (w 0x10ea0dbc1590fb2 0xa7c3a480f100d6 0x428b80ed0e3e 0x257c41481b68493) (w 0x4ac49980ef127e 0x23643af88771292 0x257c46c853b01d2 0x1d7c43b81db01d2)) (q (w 0x3bc4c080ef127e 0x20d40c380ae81df 0x21dc07488d901de 0x426d40af8ebe) (w 0x3be000869681d3 0x1a72002c0010009 0x434f41878002 0xa1e000832483b7))) (q (q (w 0xd72151c00116cd 0x439142a98002 0xaf60008a348573 0x1b52166c0010e49) (w 0x434842d18002 0xbbe000869485a7 0xc62178c00113e9 0x418a43098002)) (q (w 0x40600081008623 0x96214fc001053d 0x42f042598002 0xc660008520862b) (w 0x342a192c0010ddd 0x42fe43298002 0xce6000868e866b 0xe6a19ec0010949)))) (q (q (q (w 0x4346433f8002 0x2560008094868b 0x13d21a8c0010a05 0x429143538002) (w 0xd5e000842686ab 0x1ac205fc001017d 0x452f435d8002 0xe3e00088f08713)) (q (w 0x1b2146c0010519 0x4105406d8002 0x3b600080ec8417 0xb21ccc00109d5) (w 0x401d402d8002 0xee042874e8003 0x1d0a01bc337006d 0x53c44f439b827a))) (q (q (w 0x2fe0bc80be874f 0x19ea0bcc1050289 0x11ec1638adb03ba 0x17409383370a16) (w 0x1c1e98afd14fe 0x94c68941dd810a 0x1c5c19bc42b0696 0x77428843c9926a)) (q (w 0x2f9c58141dd87a6 0xf7e093812d07a6 0x100e07189f30f5d 0xc5a0b6c3fd02d9) (w 0x5b45e283f5140e 0xf4c042841d12e2 0x21ba1fac12d03ba 0x272401484099452))))))) (q (q (q (q (q (q (w 0xd9c2858463061a 0x21420e842309f6 0x4b413f80ff07a6 0xe41fa83df024e) (w 0x1022014ca7f03ba 0x2f9c18689c90f52 0x18443358c73037e 0x15741638245133e)) (q (w 0x14c2e9820d0afa 0x13ec1b3827f0052 0x1a4c01c841d0846 0x17407f83d3010a) (w 0x1c0968133024e 0xf4c28881dd14fe 0x234420287fc800f 0x1c011402991b2))) (q (q (w 0x1c6748d52800f 0x14e2bc8007035e 0xe9426f84d90545 0x25d44fc89fd132e) (w 0xaf2042c99d0ee6 0x1d5413b812d85a6 0xfbc62c41338582 0x179c1ea8238837f)) (q (w 0xe941aa41dd887e 0x37606e84bb05e2 0x8361ca83e90561 0x8e616e8c930cc9) (w 0xca2121c2430df1 0xac6045836f1882 0xa82163c3bb17fd 0xb9432180c104da)))) (q (q (q (w 0xbbc16886cf063a 0x20d2060c1cb0dba 0xc7434c82d3019a 0x336450894911de) (w 0x9b614282b71321 0xc7c4d982f30925 0x25d44b983f70aae 0x25244ab884b0856)) (q (w 0x3440e942a19142 0x12436842b785b6 0x1614115831f05e3 0xb5c16c8275050a) (w 0xade15b88348777 0x1bf4104860f0689 0x24d42c2822b0e1a 0x25244a882a1133a))) (q (q (w 0xcf21e9c9571142 0x152c1cf80170a32 0x27dc07e80fb0a8e 0x80c02386fb0d76) (w 0x3440bf809b0582 0x5c08a80008137 0x5644cc85470a96 0x1aec35489f701fa)) (q (w 0x1fba000c0d102fe 0x9f408a85190c42 0x1ad437582d30552 0x28425380c30d66) (w 0x3f407d83a30032 0xc9200bc29502fe 0x7428c839d0266 0x26642a3854b022a))))) (q (q (q (q (w 0x1af4361877d02b2 0xb0c14a80170d72 0x1f6c37d8a150cce 0x5fc068809b0002) (w 0xb4c34c400189e2 0x33b41e88052802f 0x34dc23681f68033 0x1f1204dc5550abe)) (q (w 0x61443240a18abe 0x3ee64387e28187 0x3f61b7895308b1 0x2362099c2111a29) (w 0x16445f4417f995a 0xfdc0fd896705aa 0xe841f94185933a 0x1cc41a78455052e))) (q (q (w 0x80a0fbc70d0ee6 0x9f6170821181a2 0x1241ae4295904e 0x232c13a8294852f) (w 0x9d413e42959232 0x2b744f684be84fb 0xb341de81da8553 0xf8c282801b08e6)) (q (w 0x41c39b89911176 0x209a083c4590ece 0xb8646582c38366 0x2382192c32f0cad) (w 0x315c16642c38586 0x102c1f289fc865f 0xcf622c8741084a 0x28a130c2611a49)))) (q (q (q (w 0x7da051c15b00e6 0xe7e3058609044a 0x191c171829d0695 0x56c12480a285c7) (w 0xb4c07640a39322 0x101c205801f072e 0x926078811109fa 0xaf2072c2ef01c9)) (q (w 0x3c414f81d909d2 0x28a1d1c4590d52 0x1aa42128429085a 0x952051c4590ece) (w 0x279418e831f03c6 0x239a1eac4bf1096 0x34740c740c38186 0x1d7c0c7c3d904fe))) (q (q (w 0x1224092850c84ff 0xf7e4e2841c824b 0x8a1f7c2510d31 0xb5433843f380fe) (w 0x288451b83a287eb 0x2642204c99d0ee6 0x1d0428c82490746 0x11642768a2b0d52)) (q (w 0x22744898685085a 0xbd64ab82f5128e 0x26da207c0730621 0x12fa20dc9a913b6) (w 0x18f438b86790636 0x109e2a589950efa 0x2b43c985730ab1 0x1e0c18c8519064e)))))) (q (q (q (q (q (w 0x6d4350872b0572 0x9ac1d882c0887b 0x2b5433181ef087a 0x26743e98947113a) (w 0x24d437e809f154e 0x138449184e909da 0x255a1d8c2210636 0x198c2c886030c32)) (q (w 0x27f456a8423048e 0x2184097831b0762 0x26743e9870d0566 0x4444c843b18cb6) (w 0x7400f89b4887f 0xd661ac83be8887 0x136026804f02ed 0x1cc21dfc8030045))) (q (q (w 0x157c0ff444f863e 0x6dc4c4891c88ab 0x6de4c181170d8e 0x1a9451282390989) (w 0x82416942399312 0x11c1f481a488f3 0xffc21b8395003e 0x11642cd89910df2)) (q (w 0x2244496861b1256 0x222410641a594ee 0x90c1ff89a9121e 0x264437c8047003e) (w 0x131c22c8437098a 0x116429a8437121a 0x2444121893a841b 0x45404a420d841a)))) (q (q (q (w 0x271c35e82db1692 0x231c44288e90e2e 0x34c0218d4d0eba 0x1aa438680948087) (w 0x1bec37981130d76 0xb6c13a8c9d0406 0x224449688cf11ca 0x3b2021c0d30086)) (q (w 0x1441ca82bf0de2 0x11641ff89a9086e 0x83464d859a80a3 0x34e69d82d2812b) (w 0x1c40ad804f01f9 0xe9421487c30e3a 0x3844e38a2513f2 0x25cc4ba83ff1352))) (q (q (w 0x13e1b78535126a 0x73407ec1870dc1 0x9d423688e4822b 0xffe4c7892a857f) (w 0xf8c5fd854102b5 0x10a622c87670d52 0x3274181c3430605 0x1c4089815e88fb)) (q (w 0xb7c0e686dd05de 0x1bf413a8c9d058a 0xc7c0f6415f926a 0x3840c382d3036a) (w 0x1c5c4e3868902ba 0xb3c08781130efa 0x9c43fe842f0f8e 0x736465888111a6))))) (q (q (q (q (w 0xb2a167cb9b159d 0x33fc40642cb81c6 0x9c468d42df91aa 0x202c13d44838ffa) (w 0x38c1658927038e 0x2bec0ea82df0906 0x43c35487410dfa 0x22ac22c893512e6)) (q (w 0x38c23e835085bf 0x24e448688e711a2 0x1bf404f8701112a 0x1f443b4483926a) (w 0x1012242c87b0f16 0x1016169835d01da 0x76a246c0e31a99 0xf8c1aa80db01c2))) (q (q (w 0x232a028c0510372 0x234c0718881009e 0x1a144a8448f81c6 0x38406944919222) (w 0x11b425b80ed01b6 0x261443d895b1152 0x137c2708d6b14a6 0xb540a340d39146)) (q (w 0x1266247809481db 0x25604a848f0921 0x7c1cb82ef1689 0x8aa247ca77055e) (w 0x231c459805114f2 0x360c22c876711a2 0x146236809f154e 0x38c3d781b907fd)))) (q (q (q (w 0x2a9c48f8d8300a2 0x11b422c809f0d52 0x28bc17f40518072 0x2e005838c8923) (w 0x210a1c6c7af09dd 0x220446888c7017e 0x26440718d2111a6 0x2372252c3a71146)) (q (w 0x129e46a88d3066a 0x237209dc25d0275 0x228c4638a2f039a 0x8a60718228839b) (w 0x2532255c5bf02c1 0x2fc46744bb923a 0x234c44088c71086 0x27f42008504817f))) (q (q (w 0x21441ea885a8803 0x2c1428d8275107a 0x24d437e87170802 0x213419082a88987) (w 0x2fc26188e5126e 0x56c5f0833b0376 0x8c52286a90e2e 0x17ec04f8459126a)) (q (w 0x130e1d3814f0312 0x215205fc0bf11a1 0x145c28d84770ef2 0x14200874d160a) (w 0x17a40ad80f10376 0x29143ce86a90e2e 0x24d407180df01b2 0x6244c8809f08b2)))))))) (q (q (q (q (q (q (q (w 0x1605f83a7029e 0x264425280c900c1 0xc8425f44c5874e 0x239449b884d0e2e) (w 0x2fc2628005126a 0x29fc261814f0312 0x13a4039812c800b 0x91c1d1841b0df2)) (q (w 0xeb447983f70a5a 0x22cc51b88e9110a 0x27dc1ff81170222 0x2fe22c86a901e2) (w 0x22d46788adb190d 0xe8a096c5e503fe 0x23a447988c70a5a 0x62622c89f7146e))) (q (q (w 0x256c0ec829f03f1 0x1aa4078894d11ba 0x295426844c388b2 0x8fc4a344c591ae) (w 0xe8c263c7a70ace 0x130c29684c5053e 0x27dc51b84010312 0x1164354815b01e2)) (q (w 0xe8e2f489910192 0x250c468827507a9 0x228c1d1893911ce 0x2f84096838d0bd2) (w 0x29141fe85fb017e 0x1164354809f0f3a 0xcec49a86fd0e2e 0x10bc0484005800a)))) (q (q (q (w 0x9d453183d51a42 0x239449b88cf05ba 0x14448892d1256 0x1d0435485fb0676) (w 0x24d437e871708b2 0x239a002c02304fe 0x26fc169412d8312 0x234c46b82bd076e)) (q (w 0x62622c86a901e2 0x624204829f098d 0x100426185170a5a 0x3c42f489f7146e) (w 0x1aa40ad80731322 0x1d6442043a388b2 0x202425f875b0636 0x4b41d1894311a2))) (q (q (w 0xcec05f899117c2 0x11643548a450bf6 0x1e742f489350e2e 0xff40028455013e) (w 0x210222ac5370046 0x34843ac84d50702 0x12fc185831b0192 0x24d438b88cf05ba)) (q (w 0x131e49b88e514fe 0x1422a814f02de 0x5be19d88c6800b 0x34743ff445581e6) (w 0x2bfa265c34d141e 0xcec46384cb069a 0x1401184590d52 0x5c411a86808997))))) (q (q (q (q (w 0x19e43278aa4846b 0x79c02044db8636 0x13be27984eb9086 0x8c19d84f1869a) (w 0x24d438b84cb1442 0x160028235000a 0xc2a0bec17d1055 0xcec46782dd0eca)) (q (w 0x239449b817d0046 0x44114005800a 0x38c03088a28003 0x3cc465417d8192) (w 0x2bcc02842359232 0x142b7823500ce 0x8d653f89350e2e 0xc7c0f182090689))) (q (q (w 0x212c2c2879301be 0x34bc510822b0552 0x1dc448c89131196 0x53c487888911c2) (w 0x142265c9350dfa 0x2bcc27ac56f00ce 0x1453f82350996 0x13ee03388a2846b)) (q (w 0x108c5128d110831 0x42c3e086c7075e 0x42e236811713aa 0x2482021c0431045) (w 0x28bc270827505ba 0x13f62f7841e8833 0x7b4344831f0ce5 0x1c5c281c2d3030e)))) (q (q (q (w 0x75c3fe877d00d6 0x1a427e8423089a 0x220406d80e10216 0x12346a688d111a6) (w 0x11b408b814f0832 0x33c43288c868217 0x27a41c0802a8833 0x38c3ac88411146)) (q (w 0x4bc185831b0192 0x8d453f88cb1a5e 0x2b1a015c00511c2 0xaa246ccf10ca2) (w 0x108c21344fd80ce 0x21ac30c88e71ad6 0x23cc24685a904b6 0x6743ef4427918e))) (q (q (w 0xdc2138513091b 0x29fc1a088c7075a 0x8d40a788f309fa 0xa0c18744278056) (w 0x1a6c5ef8a3b1b0e 0x19c2af88b51686 0x107c2f884168507 0x96c692430f97d6)) (q (w 0xdc24684a484b7 0x53c53f834100ce 0x33c451d40378056 0xdf412d8037064a) (w 0xd041418067061e 0x8d40158a7f029e 0x10dc51786c0806f 0xa9c38280e30c72)))))) (q (q (q (q (q (w 0x1541828195001a 0x914102821700ba 0x73c52d8367082a 0x19d451d831b0f2a) (w 0x12941928cf10eb2 0x112422284610c9e 0x228c2138117006e 0x53c1a0828300ce)) (q (w 0x3611a802b14fe 0x20aa015c0e31441 0xe740a840378a4e 0x24ac5298d2b03ae) (w 0x15649b82dd1122 0xc7c02a8449006d 0x1c343e984bf069e 0x2dbc37d86f313ee))) (q (q (w 0x17ec2b780671146 0x24dc16e80051216 0x239453f88cf04ea 0x342634037801a) (w 0x1f7c1ec400d806e 0x53c0028d9b02e2 0x2bc43424005801a 0x3648589331256)) (q (w 0x4bc3eb826b0355 0x23bc274884b025a 0x23cc46383ad11ce 0x23a44428a6111c2) (w 0x94414f8698806f 0x288418f831d0092 0xa143c483510456 0x22a446e895f04ea)))) (q (q (q (w 0x76202ac117129a 0x23620a8c40909da 0x6560028171856e 0x15a432e8c7716a5) (w 0x25ac6c183151572 0x13441b38463070a 0x324451824b09aa 0x1d043d88aa700e6)) (q (w 0x246c27684e90462 0x27c1158a2113fa 0x10b43428459133a 0xa540028055032a) (w 0x1453f8037022e 0x1c4128834483af 0xc7c06f822b1096 0x24fc13a82a90406))) (q (q (w 0x28cc44a89391286 0x45c0eb890d11a2 0x3453f8005006e 0x347457f400d800a) (w 0x51c35487ff069a 0x231c1d688ef08b2 0x288438b84f0806f 0x3453f8037126a)) (q (w 0x1d9464e400d800a 0x1bf453f88cf05ba 0x344728937126a 0x94c21c8966801b) (w 0x75e0338d6a806f 0x216a101c4e109f5 0x65211ac8151a3a 0x1f4473419594fe))))) (q (q (q (q (w 0x13d2141c8f3075a 0xa5653f800d07fa 0x13ea153c1d70505 0x24cc49588cf09c6) (w 0x340028295126e 0x32bc1d3429594fe 0xd9c451846d0806 0x112c03f841f00ce)) (q (w 0xeb401181470ffe 0x29fc14a8195118e 0x13cc42142b7801a 0xc8403388a30512) (w 0xc1649a83c9138e 0x19c20e8ccb1145 0x1164115876700d2 0xadc182844b022e))) (q (q (w 0xa5453f800d032a 0xade0a38932832b 0x228c1b385951055 0x201c03f806713c6) (w 0x233c16e8023056e 0xa540ca88e5126e 0x9fc002800d14fe 0x288407184fa801b)) (q (w 0x6560a88a2080ff 0x245449f8a7f11b2 0x24cc4a488a111de 0x236214ac00512be) (w 0xa5453f8a21069a 0xa5600288ef1266 0x7de21681f70c15 0x6aa15bc5b10599)))) (q (q (q (w 0x4bc3eb84e90526 0x23a4342812d1096 0x239c46388f3110a 0x5f42614305875a) (w 0xbd2187c8a911ba 0x17a423181890ef2 0x246c451806109a2 0x3d424f830f0a5a)) (q (w 0x45c216868507c6 0x2884064822b00e6 0x11643b3899d0ee6 0xc7c18e83ee8313) (w 0x234409783f7053e 0x62444a89391466 0x288404f80710f3a 0xa5453f83050456))) (q (q (w 0xd720c4c005001a 0x1c1c3b389131a76 0x51c00d817d01b2 0x8ac51083e308b2) (w 0x13a44708889121e 0x34bc271807d09da 0x1dc448c890d1196 0xa5453f814f0312)) (q (w 0xd9c1d24189801a 0x32419084d5114e 0x1d0427684e91146 0x138c4fe830b025e) (w 0xb7447284590d0a 0x24ac46786a705eb 0x29fc0c4890b126e 0x201a0c4c295000a))))))) (q (q (q (q (q (q (w 0x37c07e43059a3a 0x26fc22887d702c2 0x12fc1db824b04a2 0x231c1d688ed1096) (w 0x1bf438b88e911e6 0x17a449a89c701e2 0x235a07ec09f0f3a 0x38c277430f869a)) (q (w 0x126c0ed875108ee 0xedc3bc8bbb137e 0x8ac5108073061e 0x3c42f480fd022e) (w 0x1d9c49a89c70e2e 0x3f604f879d08b2 0xb740a383050499 0x1c5c0a78937119e))) (q (q (w 0x62414a8a7f126a 0x93407e87a4849b 0xa540c480b714fe 0x3f6006856f029e) (w 0x140c4c2a711dd 0x3405b8a7f01fa 0x6dc0308d68849b 0x1e343e2817d0026)) (q (w 0x257c057893f11b2 0x2dc53f80fd000a 0x93408b800d0abe 0x23740be8a20836f) (w 0xa56126800d14fe 0xc164688a2f00f9 0x99c520898900f5 0xa245c981c50d8e)))) (q (q (q (w 0x157c182817d0e26 0x19c2f188a3022e 0x2dc12681b7052a 0x1ee53f80fd001a) (w 0x26fc451845116dd 0x1ffc5f383af00ce 0x8c37e824b04a2 0x24d4425812f028e)) (q (w 0x231c1d688ef054e 0x14474888511e6 0x2de53f80fd001a 0x19c4518d690465) (w 0x3f40068005127e 0x1605b811714fe 0xcfa006c07f11b9 0x10d406d82cd1afa))) (q (q (w 0x246c51083e30a2e 0x234c44088d7096e 0xb7451982e505ce 0xac18241b7822e) (w 0x3403388a3036e 0x1ec53f80fd000a 0x22401d4005816e 0xc8406d833e8057)) (q (w 0x13cc46b88431442 0xb9417388d31102 0x210a01dc11705ba 0xec03f84f30a52) (w 0x1400680671146 0x29fc07e807b016e 0x3627188a2800b 0xc2c064852b1a41))))) (q (q (q (q (w 0x239449b88cf05ba 0x9fc07e8a7f000a 0x2b0c254850e800b 0xee272877506ca) (w 0x95c1fb8b9b1a61 0x2acc1238a7f116a 0x53c1a084e50bca 0x61c373407b94fe)) (q (w 0x1d04048407f810e 0x22649a8459138e 0x1b8436b8a9502c1 0x12240d88882816f) (w 0x2b1a07ec61f09a2 0x18c5cd825f1a06 0x1ec53f8005118e 0x8c45a8c74836f))) (q (q (w 0x312031c8dd00c6 0x15f426688d1145e 0xfec211859115de 0x97445a879b161a) (w 0x3fc03182a90046 0x18f4254831b0a1e 0xd945618b9b0cf6 0x6dc27285e515d2)) (q (w 0x18e0028a7f00f6 0xb0405b80a70691 0x197421e82930c52 0x92c12883151572) (w 0x13a43d886fd154e 0x246c425812f09da 0x267449a809f1456 0x23cc44288e90506)))) (q (q (q (w 0xeb446388e7085a 0x1427b856f14fe 0x18c47788e10b7a 0x2de3d881f680f7) (w 0xc0c317831d025d 0x92c12886ab154e 0x9d41a88935013e 0x253445488dd12be)) (q (w 0x1e0c2ac8098818b 0x118c3a780150622 0x3fc54c850f0362 0x4ac45085bd029e) (w 0x26413e88348133 0x314002817f11b2 0x1b3a04cc56f0b7a 0x1b4439480651102))) (q (q (w 0xe94038807306f2 0x10418e82a3067a 0x15a432f865d025e 0x92c12883151572) (w 0x8c438687b10e82 0x116448d84ed09d2 0x10b434289fd133a 0x15bc53f80c50132)) (q (w 0x18c00285bd09ee 0x12cc03e409980f6 0x26448c89151a8a 0x944255409980c6) (w 0xd440dbc31f063a 0x23445198275097e 0x24d438686fd14fe 0x24e44a1890d133a)))))) (q (q (q (q (q (w 0x1ec04c893f112a 0x12031c56f00c6 0x266031807b8166 0xcec02d8d6b1351) (w 0x264477842d0046 0x16e031800511ce 0xd120fbc4e10485 0x92c128807100e6)) (q (w 0x2da119c3510df2 0x257a05bc70d089e 0x253445488dd0466 0x2e4451822903ee) (w 0x157c002809914fe 0x8ca0fbc05b00c6 0x24fc53f88d102fa 0x7dc44a89390132))) (q (q (w 0x84a02dc06300b6 0xcc09887b91556 0x32019c55f00c2 0x245453f88cb0172) (w 0x16c48c890d00f6 0x3600280630abe 0xf440118b8f00a5 0x16e071823880a7)) (q (w 0x3600280530019 0x143a030c5e50fe9 0x1534254845b183a 0x17940308ac30cf6) (w 0x53c002800d0a9e 0x246406288f280c7 0xf5c0b58b5480f7 0x14442878b0f08d6)))) (q (q (q (w 0x1ffa04cc54d0dc6 0x3fc0a7813702ae 0x4d42848b06818b 0x54c04c80c50302) (w 0x23bc463814f0a9e 0x18c002800d11c2 0xc8408c40c594fe 0x9f401a41379086)) (q (w 0x13ca0abc13702a7 0x26407f815702a6 0x1ec002800d018a 0x15bc2de8a7f00c6) (w 0x3165fa8bda8133 0x3120a9c2770651 0x13cc09b40c5875a 0x38c16e830a82af))) (q (q (w 0x228c062815702d7 0x18c2b7807b0132 0x18e00685bd14fe 0x2203dc0050166) (w 0xdfc22f81d11a3a 0x15340b483ab17ee 0x1ec019855f15ca 0x18c0a78005001a)) (q (w 0x120415580a08013 0xeac0b440338f6a 0x157c57283650a9a 0x157c00480b90066) (w 0x14c002800d00c6 0x1cc0af4009800a 0x9fc004400d821e 0x23bc2168a2a8013))))) (q (q (q (q (w 0xce47088f311ce 0x216c424800d1085 0x14bc4c886f91b06 0x135426680c908c6) (w 0x25cc17984590d52 0x143c57c8a92801b 0x2aa031c77b024e 0x23cc46e885b04ea)) (q (w 0x13945498b5a80f7 0x22204cc56517e2 0x26400240a1885e 0xc6c08c40998012) (w 0x2d6c4ef84a90cf2 0x1453f809909ca 0xe0403140998012 0x201426884d50912))) (q (q (w 0x8cc06480e31146 0x23744af802300f6 0x2534454891911e6 0x18e49a86ab0aca) (w 0x2ce18c832318ad 0x238447382fb11dd 0x12aa0afc99d0ee6 0x1e4c18f831d03c6)) (q (w 0x1e340bf884b097e 0x1c34450894911b2 0x5f64b986a5133a 0x2ae41478569065d) (w 0x73c2ec85f7001e 0x9146c183650fea 0x142c02e846308f6 0xebc03481810a22)))) (q (q (q (w 0xe044b5840d074a 0x15bc0a7800d06ce 0xbcc22c87410f62 0x3d424f842d12e6) (w 0x1a14123899d0ee6 0xfb439f83a4801b 0x15a42b58ab880bb 0x3409e82a2839f)) (q (w 0x1dcc07a849f09ee 0x26743d881cf0d0a 0x259c451802300ba 0x3d4342842d09c2) (w 0x1dcc2b280050a5a 0x11643a0899d0f62 0x362b7800902fa 0x30c41a78275036d))) (q (q (w 0x243c4448d2f1196 0x1a944ce870d001a 0x362b7817d12e6 0x9d402ec1b7097d) (w 0x24e44688a331096 0x57c0be800d112a 0x25cc38686a500c6 0x15bc04c8a7f133a)) (q (w 0x298a006c009000a 0x32031ca3301c6 0xa7a006c14f07b2 0xaf45bb897b00e2) (w 0x2e143bd415f8546 0x3ac1628bdf0192 0x237400389d9038a 0x5f6103830081d7))))))))) (q (q (q (q (q (q (q (q (w 0x7416c8345063e 0x1ebc6218b6f0226 0x1aac07588a30596 0x24d413a86a90d4a) (w 0x29fc46e845912e6 0x253445488f312b6 0x3ae0048565000a 0x26dc11086411395)) (q (w 0x26a442584bf12b2 0x239c0eb88c7075a 0x1ce20dbc56f110a 0x18f43c883250726) (w 0x19e436788431a62 0xc6c18f8321175a 0xb9c44084bb0bf6 0x2f7c09041d185ca))) (q (q (w 0x169c69883650cae 0x91c30b86190be6 0x15bc12d81d10856 0x26743e980070aca) (w 0x108c0118bdb09ca 0x228c270805b1236 0x2342090c97300ce 0x19c451812100c6)) (q (w 0x24d438b8a7f036e 0x2400285fb01d6 0x119c2604063801a 0x12ec20f82a306ce) (w 0x13842198423086a 0x1f4c3b9891b0db2 0x3ae22c8437133a 0x118c26f83770991)))) (q (q (q (w 0xc4428784130e5a 0x1ebc621801d01fe 0x250c46e80e30596 0x116421b86a91152) (w 0x3aa090c9730d4a 0xfe424b838914ce 0x1f4c27084bb09ee 0x1ff41f9891b133a)) (q (w 0x2364182803705ca 0x25cc270805b1102 0x9d45b7405b933a 0x48402d88d11466) (w 0x25cc3528a7f0312 0x15bc031859d1146 0xff40048565000a 0x360a783d9001a))) (q (q (w 0x414190826d0081 0x185a020c99d0e1a 0x91c24387b7106e 0x2534454835100b7) (w 0xf3c1bf40639232 0x3fc14580230eb6 0x18c45187af1886 0x11641a886a9048e)) (q (w 0x22a44a6800d000a 0x2374479814f116e 0x228a031c91914fe 0x8cc06480e31496) (w 0x1448c806312be 0x22dc454894d001a 0x29fc46e88f3029e 0xd0452d841880c7))))) (q (q (q (q (w 0x48602088dc81d7 0x1d4426f83770c99 0x43c18884130e5a 0x38c3d7801501fe) (w 0x10dc08d88a30ef6 0x216c22c80670d52 0x18c1fe80070242 0x23cc4a18a7f11ba)) (q (w 0x15bc0a788a9116e 0x18e002800d09ee 0x17e40d681af0261 0x212a090c4870236) (w 0xe2c075405b80b6 0x17a075c0b90242 0x37c0ae405b80b6 0x1d6c1e783648243))) (q (q (w 0xb7417281cd04ba 0x228c270853317b6 0x18c0048a7f00b6 0x53c1a08005001a) (w 0x3ac451405b94fe 0xc2c02080e3109e 0x16c47388d11466 0x340048005029e)) (q (w 0x351c141405b94fe 0x3ae02d8a7f11de 0xb7418580c91495 0x5ac248413180be) (w 0x1407581311146 0x16c53f8063001a 0x61c2aa82c681d7 0x1e7418e81b50172)))) (q (q (q (w 0x94406f80d91146 0x5ac04f812f0496 0x28cc49f83510466 0x225449c890d11a2) (w 0x16c075893d11ce 0x18c0068009000a 0x104a006c53714fe 0xc3402dc99101fe)) (q (w 0x53c03388a309c2 0x29fc0068063000a 0x19c0b588a281d7 0x3407588e711a2) (w 0x3629b806314fe 0x18e37c840f1321 0x18c06f80d903b5 0x46653f811881d7))) (q (q (w 0x2644442815311c1 0x4f453187d70df2 0x4c627981e7069a 0x1ffc2a689ad0771) (w 0x238406288db1146 0x1aac03d899d0f62 0x17640b28a7f126a 0x26408c831b0cf6)) (q (w 0x54e002800d0012 0x21440c4c34d0465 0x22941908137107a 0x26408c816502a6) (w 0x13dc098800d14fe 0x26653f800d000a 0x3400485331549 0x1ffa002c0050132)))))) (q (q (q (q (q (w 0x23bc0a381198272 0x4c60068a7f075a 0x33ec09bc34d0615 0x267438684eb0082) (w 0x13cc0f381368273 0x3432481310272 0x24002809914fe 0xa44052833e800b)) (q (w 0x3457980048133 0x29fc06288f28263 0x14098859d1146 0xcda062c0090aca) (w 0x1534190870d0896 0x13cc42188d9133a 0x38c0f3830a826f 0x167445180c5026e))) (q (q (w 0x29fc00285650262 0x2439d800d0012 0xd72002c005001a 0x12062c0470152) (w 0x239a002c00d0f56 0x3647288e116ea 0x231a02cc0591255 0x22cc1d1413194fe)) (q (w 0x29fc46788d11196 0x27c3b3879d0262 0x142b181ff08b2 0xcec6a541378bf6) (w 0xc840bc41398ac6 0x143c07f814482a7 0x2b0c33d84a90636 0x2adc102816f00c2)))) (q (q (q (w 0x142b185e51a96 0xbf419f416f826e 0x17646188a4f05ce 0x18f433c86750636) (w 0x18ac312827904de 0x235c48b8b5b08c6 0x234446988dd1102 0xbcc0988a7f11aa)) (q (w 0x4dc272816f12e6 0x268c0794137800a 0x5e609b88f302df 0x5e4561863d00c9) (w 0x158c55b81ff040a 0x652032c137000a 0x22940d1884d10a2 0x1ec56e85850082))) (q (q (w 0xacc1d3800d0376 0x11643b3899d0e1a 0x1c22006c9350d56 0x270c64887d70436) (w 0x2334096884b097e 0x23cc47683ad11d6 0x2394474888511c2 0x2bec4ce870d0566)) (q (w 0x1404f879d12e6 0xe8a006c00d027a 0x1ee22c8767022e 0x1bc3c3833d02bd) (w 0x11041ea852d0c7e 0x22444968937125e 0x1dcc38682b300f6 0x1a9422c86a9133a))))) (q (q (q (q (w 0x1be13a897305e6 0xf5203dc4cb1215 0x225449c894317c2 0x9d403d806f07fe) (w 0x267438682b3001a 0x25cc35284590d52 0x1be002809f0f3a 0x1a8415c831902e9)) (q (w 0x189a096c323036a 0x57e19386410526 0x324411084e9025a 0x212c25f852d17b6) (w 0x239c1d688eb119a 0x23a444288e111e6 0x26743b9870d0566 0x5d64b982f315f6))) (q (q (w 0x12fc25e855712a9 0x18f433c831b025e 0x2d6c231862b0c52 0x25cc179899d0e1a) (w 0x1bc272817504ea 0x17ec002813700ca 0xe9c582850480cb 0x4f4000413791ca)) (q (w 0x3cc3868761026e 0x239c09c88c7075a 0x2394474888511e6 0x158c4f883d1075e) (w 0xdc2000c065000a 0x27842dc83650822 0x31f42f289f107a2 0x42c45141378ac6)))) (q (q (q (w 0xf4446e88cf026e 0x42e09c856313e2 0x134c1b084110b71 0x141c064846300c2) (w 0x1c14354876702b2 0x45c3f383071146 0x17941d78ab7040a 0x18613a856313e2)) (q (w 0x18449b82370125 0x27c41e880010216 0x142b18d4b156e 0x41c422400180ca) (w 0x239c44288e9160a 0x4f40af406191ca 0x106c27484ed00c2 0x324425f82470442))) (q (q (w 0x29fc46383ad1096 0x23b4473888511d2 0x24d438b88cd11d6 0x25cc1798afb11e6) (w 0x1da2030c0050002 0x17041d780938a02 0xc6c6b5867b0bb2 0x231c1d684bf17b6)) (q (w 0x1e7403084e514fe 0x233449a809f0e2e 0x19400288f311da 0x26fc19c40618002) (w 0x8ac00d81770b82 0x12c41a941079442 0x15d406983990742 0x11841b389a9092e))))))) (q (q (q (q (q (q (w 0xef420e84210846 0x2bec3ce8107075e 0x1a400d86a90ece 0x155c4b9809f07c6) (w 0x45c1158a2108b2 0x22a449b895512b6 0x17ec002814f129a 0x2d7c1f6810681a7)) (q (w 0x1b6c15e410b8b82 0x15d434485970396 0xd9c4048497136a 0x1074210844d08c2) (w 0x1e7408583af076a 0x1c5c034801b15f6 0x28844b9809f0ece 0x24ec22c89350456))) (q (q (w 0x24ac49e89391286 0x2b2a085c5fb0766 0x28ac0a6857509f2 0x1074210842306ce) (w 0xbcc3ce8107075e 0x25cc04f83e315f6 0x235c48b818d00d2 0x29fc46a88cf1166)) (q (w 0x140a7810b01a6 0x18400080650bf6 0x1a467e8022820f 0x45c115810b8b0a) (w 0x155c32e814a826f 0xec409b892f0882 0x279420d88a3038a 0xbcc12380c901c6)))) (q (q (q (w 0x212c18586a515f6 0x34c16e827512e6 0x41c0008065000a 0x1a241ae40d380c2) (w 0x81c104870d068a 0x16144ce844301b2 0x250c49d822b1442 0xffc49e88951272)) (q (w 0x1408380d31256 0x184000806507fa 0xd9c1ac87e881a7 0x3bc210878f0e6a) (w 0x36c034804b05a6 0x2f3c4c8815b01c2 0x17ec1d780931146 0x22a44a684f707fa))) (q (q (w 0x25cc57d84590d52 0x17642d788dc81df 0x5dc2e08d81040e 0x2bec179879d01de) (w 0x256c2ab8973013e 0x144a688a912aa 0x235a077c4e50bf6 0x118c5b1410794fe)) (q (w 0x32453f8917099e 0x35cc20f806902ba 0x1aa407f86e308c2 0x4de4b982f308b2) (w 0x176433a8adb0cb1 0x32453f89170b82 0xdda09bc1371322 0x81c260835b1416))))) (q (q (q (q (w 0x1a6439684630a4a 0x964188850f0ed6 0x4e627b80ff020a 0x2efc34c84790b89) (w 0x36c09c833f063e 0x16c17282e701c2 0x1b641f484bb17b6 0x4dc451891b09c2)) (q (w 0x1dcc1fe85fb05d6 0x116421b899d0fa6 0x29fc441405b820e 0x246c21180310af2) (w 0x16c1d780931146 0x225a018c00709ca 0xebc2e085c50412 0x36445185d90126))) (q (q (w 0x840f1867b0762 0xc7c5ed830b16de 0xb744f2831b063a 0xc413a884b097e) (w 0x27c38686a50f3a 0x1394002899d12e6 0x403080d301de 0x3fc4e9403180ca)) (q (w 0x91c494802280b7 0x4344258793042e 0x1a453f88d11466 0xbcc3ce805b02b6) (w 0x25cc04f86a90d4a 0xc41d9893d08b2 0x184069800701de 0x600280650002)))) (q (q (q (w 0x285c27486410355 0xeb4141884b097e 0x1f4c53f8031918e 0x23bc472899d0e1a) (w 0x23a444288f311ce 0x2372030c001000a 0x10b4143406594fe 0x236407a852d09d2)) (q (w 0x235446588d305fe 0x403280230676 0x144ce87b10ee6 0x24dc02a89188127) (w 0x9640e7869880ab 0x34e0a787710a72 0x34c0ad8c450b09 0x7140d0802103c6))) (q (q (w 0x91c185831d063e 0x212c16e84bf13ca 0xacc13a802300aa 0x1ec438680010126) (w 0x1a9422c86a9133a 0x183c368409392e6 0x161442586410436 0x8c19d88d102ce)) (q (w 0x24e44a1890d01e2 0x4049892b07fe 0x1aa44ce87d30e1a 0x144b986a508b2) (w 0x34e06d84288127 0x364024831f00fd 0x29fc46e85851432 0x261408b822b0036)))))) (q (q (q (q (q (w 0x1aa40a788a9126e 0x70447140ef88b2 0x1e2428b86230c42 0x12c0248b5f0a0e) (w 0x11643b3899d0fa6 0xf02083c97315f6 0x1d44df86af0e32 0x6c069810706ba)) (q (w 0x8ac51083e3006e 0x233c45988d90b26 0x267446a88d31102 0x24b434c40d3800a) (w 0x56a083c11704b2 0x840f181070216 0xc7418f81c50342 0x12fc4f282470616))) (q (q (w 0x34c13a884b05ba 0x267438680ef14fe 0x25cc35284590d52 0xf942a0402187fa) (w 0x6c51c896901b6 0x92c12882f081a7 0x59c42585850c82 0x24fc1158a7f11a2)) (q (w 0x24ac1ff89391286 0x26743e980930042 0x1842de8001000a 0x964038815a8043) (w 0x4bc18e8699053e 0xc0c125825101be 0xcec46e83510466 0x22a44a689190046)))) (q (q (q (w 0x1164354895f11e6 0x19a2030c9350d56 0x175c5e782050b0a 0x23cc030888d07a2) (w 0x208a030c5bd0ac6 0x23ac470842d0f3e 0x4010806111de 0x108c67040ef800a)) (q (w 0x1ec401b86050ffe 0xf442e785d9133a 0x23ac2c980ef111a 0x84030856311de) (w 0x332077c0050002 0x37c0e38be10226 0xc2c3c983d5063e 0x23643c6817f097e))) (q (q (w 0x22844a4895114fe 0x1aa44ce870d122a 0x144b986a508b2 0x37c18e8ce48217) (w 0x12fc4f2824b04a2 0x235413a884b0466 0x1c3448889451132 0x4de4b986a5133a)) (q (w 0x3d429684e9050d 0x4e60e7842d0d0a 0x13b40d48389050d 0x12fc03e831d09d2) (w 0x243c4658d2f1096 0x4dc2c9896f0272 0x16f408580230676 0x1c34000802100c2))))) (q (q (q (q (w 0x2bec4ce87b10ee6 0x42e00280ef12e6 0xd9c4518d690d81 0x1d3c5578a970a16) (w 0xf44003817b0056 0x158c19d888c8057 0x23543068584829b 0x1814211801882bb)) (q (w 0x5340ae85930033 0x175c2ec82050056 0x42c44683d10b9e 0x267422c87b1086e) (w 0x84030856301de 0x1812015c0050002 0x19f462b85d906ae 0x18f4320863f0636))) (q (q (w 0x23440b3884b097e 0x225448680230676 0x18449d85931272 0x1c34000893f0042) (w 0xac4ce87d30f62 0x176400c40ef800a 0x1ec407783d10b9e 0x24ec49f899d0b26)) (q (w 0x142b180610056 0x23ca00cc0210002 0x34463402180aa 0x1bc46c400d8032) (w 0x18a015c0190002 0xaf416680c1053e 0xb1c2ba834706e6 0x155c0d0824b04a2)))) (q (q (q (w 0x296411884e90b26 0x10b434280f5026e 0x34049802b039e 0x29fc03d80210a5a) (w 0x2bec4ce87b10ee6 0x6404f879d12e6 0x2392006c0050002 0x221447988ef0062)) (q (w 0x26743e9870d11d2 0xd7450683448043 0x3642c282070412 0x237408b822b01be) (w 0x22a449b895b130a 0x2674386814f129a 0xd72015c4590d52 0x108402283af137e))) (q (q (w 0xc603483fd151a 0x6343bb844306ce 0x235444088cf122e 0x25cc57d814f11ae) (w 0x840158171006e 0x267400683fd14fe 0x15600080050032 0x16140ad820906b9)) (q (w 0x37c06c83b1020e 0x94403e831d0342 0x12fc4f282c10496 0x15413a884b05ba) (w 0x840158171006e 0x1c3400683fd14fe 0x1a9422c86a9133a 0x14000801912e6)))))))) (q (q (q (q (w 0xb4c23482bc801b 0x1de41b58347137e 0x243402c8cb1058e 0x24f449584590ece) (w 0x51a010c939112a 0x8c018833b1466 0x29641b380250042 0x24ec49f87770456)) (q (w 0x24f447388951286 0x341d9892b07fe 0x27c3ce897315f6 0x3600280010032) (w 0x13a4125812d0545 0xd1c42584bf1922 0xcc4638a610a5a 0x23bc47588cd11c2))) (q (q (w 0x23a444288f311da 0x2bec4ce87730e1a 0x3ac3b7402192e6 0x10416383470a4a) (w 0x23742ab80f5093e 0x256c4af89190f46 0x26743b988a912aa 0x37c18f80cc8057)) (q (w 0xc2c0978c91058e 0x255c3c688d90aae 0x25cc57d891512a2 0xc6002809f0f3a) (w 0x92c12880250181 0x7ec3bb82c7068e 0x2964296842d01ea 0x235c46588d3122e)))) (q (q (q (w 0x25bc3ce899d0ee6 0xce4b98afb0b26 0x3241d885570295 0xb0402ac07d1146) (w 0xcc13a82dd09c6 0xac01881370b26 0x2bec3528a7f0042 0x27c3ce897305e6)) (q (w 0x13dc00280010032 0x2e241ba4021801a 0x13b4012824b053a 0x212c25f84e3142e) (w 0xa0c3258a591922 0x23ac46688c7075a 0x221447988ed11de 0x26743e9870d11d2))) (q (q (w 0x2fb2015c97315f6 0x18f4231850b078a 0x155c13a86270c56 0xbcc4aa895b11ba) (w 0xb7402e403192e6 0x226446a82751096 0x26743868951128a 0x228a019c9730d4a)) (q (w 0xc2c5b780c90502 0x1e340bf88d90e9e 0x1c4b986a502f6 0x13b41a3808280b3) (w 0x26a448d8a2b092e 0x1761fe8423138a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,74962293155659115665817631),(2,136354945515551),(3,14698537099),(4,1117021915707818015),(5,571996610354788217590283305126),(6,74961665939339011776839711),(7,98967590600843),(8,16712081486),(9,14161666199),(11,247603725516224686323537100806),(12,74962071794730231151198239),(16,614085966932343326711203758111),(17,174),(19,1121523315909451977),(20,871582331471045670604538036256),(21,2765619114574625756046342437660649235625230368),(22,2312449737668424247267662166745110),(23,936862535436583047),(24,41210936227062728161711825510596501563),(25,594280738806770214743078035488),(26,15101255704),(27,15200662114420499152913),(28,14362787926),(29,74962293205216857603391603),(30,53198971783196262018416775),(31,16711614645),(32,265742616732360733),(33,4422025862301046253849943757553695),(38,58830448975883),(39,19109741775214669350266416369177460767),(40,304929226564942226107159912208006857883679),(41,129208120205519),(42,18582415845475674485025527593550159970454980270291584291176471),(43,8855491109851293827154),(44,337599989267804769829600439960999404240927),(45,916185044938048404438043287579),(46,4036719391389504333114480054645585119480643590),(47,986406528108871734),(49,123615579906890551083130902),(50,16643981366),(51,15503909071),(54,963203790936997240536834424849),(59,16711041085),(60,16175079625),(63,32038157726939636452900870),(64,544997684231733304),(66,16617317563898506783108653452416507932),(67,1342130966025822218),(68,7932460283098153869329),(69,103367400792108542871592982),(70,16711647413),(71,86865244250142),(72,827030392371196752716760342545),(74,2676402520823804549384600295711803846171033631),(75,343),(76,1193225991038563485151610531389329626622017559),(77,4766938253766190357717882698653718),(79,416),(80,7932536844291819167761),(81,156546506101198065766588267816342144671770),(85,1414162721943052317),(86,916177787583101432530488442964),(87,1080944732324888602),(88,9187577553474702426318),(89,2292159902540378378306198247325725),(90,1121523315238051975),(91,68457675951880885720917219554778955808),(92,8338914727845095194738),(93,9187577559522016379086),(94,1504317179809054734),(95,337600155522743525643207075318131165749275),(97,1008908581716049953),(98,23575935203518019092471814),(99,14698078355),(102,39880612679050762345827399152898752518),(105,3858185466848698294028083097479201133080797199),(106,9150404802557564420126),(110,454633859523945113938808465196839636058135),(114,212942008510136900825406062598),(115,1121523314298634408),(116,14942407690241203429452),(117,1012658830597341971164761939978),(118,101712409124881),(120,10551947481160811274251),(121,11807001703885046210592),(122,12987016787981905813536),(123,1085496717980950733),(124,1666466566462398514),(125,1058456975187476648),(126,581901642010853752308191379510),(128,15089589791726120427526),(129,15089589791725851959306),(131,4421711386238358975924283461820422),(132,4746623645332425819207001845456928),(134,16174653495),(138,30829084315358019092299782),(140,1013426476873629712),(141,120407060537458),(142,71952335094390630085134960507564015639),(143,4746653355892999837050313785360439),(144,10551785325735635435527),(146,986406529451401363),(148,69521278363136448215449715),(149,131956093378672),(151,4026990624),(152,12482723894),(153,1062978719373975691),(156,7464798280505647108667500210544672),(157,1085497266796880017),(162,32989308600346),(163,62126165319697),(164,13872496542763753201720),(165,7505377983404543734616880419979314),(168,164713282907300588284508478824441612328983),(169,32438411845661),(171,9150598470535613956128),(172,1288047087694594070),(173,1288047087694594062),(176,93702598165047054264844328),(177,12765561280206010277919),(178,1080966175620202557),(180,8560329705974331482318),(181,4464503911444576993311),(182,136905372590238),(183,1085496710933176352),(184,594277112177160043023170797599),(185,72542412077327681185513490),(187,58830449360938),(190,11585037196439035723821),(192,8080583733674698309770),(193,1441184320042803225),(194,47756739275831658301095966),(195,1823976541990764550),(196,4563821965496564683002251084824607),(197,1017931726977564786),(198,65893320177534707198853134),(199,1294369),(200,118211795402866),(201,12214255649),(202,20106601917395091343323788918999220255),(207,851282596570955932),(210,4543799557756877097648252462030870),(213,18777373921610175654896431445544673314),(215,124804368777350),(216,129207314391179),(217,3357573164031870754841),(218,14905419600110310195234),(220,19109721485375612037220243545558081558),(223,517972787999858726),(225,9187564030580252598417),(231,1657386792058101839),(233,39881261899389527615064919489227513878),(234,1612415116274950179),(236,16617317566374689056132723329823137815),(237,1841990940500246534),(238,1085496716705767610),(239,1121528813869998255),(244,1121523315976560841),(246,960738189015586722443776229393),(248,1612345298024603689),(252,960673812940915499691307376719),(253,62129386946608),(254,891425031574052344718489354278),(255,1085496717980942542),(256,16712106153),(257,8523328109439380889689),(261,1193230081073897613502191620003070664092303370),(262,569520125517628268653828104214),(264,16926990841650492131721241),(265,120410952908914),(266,8855491060922825105507),(267,1053944578930204810),(268,136905372819570),(275,98967926169768),(276,8080493622094966546455),(277,409860003831472142),(278,517967839459205205),(279,1121528813870252205),(281,2292159897098957734867316498489366),(282,1117016410699300880),(286,1058466322848489614),(287,901329760518984575620118863948),(292,30512035821975053840924863109280808301809214152731),(298,277328793864097631546246447120),(300,14351832620417824284678),(304,1085494517749325969),(305,833263249520951440),(306,421969577030705656456758333513648002187274),(308,2039922),(312,7600878292668978028559),(313,112443752355270242096021554),(317,1115169303941853391809273635642691675551350802),(319,33),(320,118211392749703),(322,32989308665882),(325,9150512881256066441231),(326,435578046205519662110949182453532078579718),(331,23575640055607891937320966),(333,846816880043695580120248672326),(335,14351814606019314769930),(336,4868357695575536308212293714706464),(337,30226576990133590396829724),(342,8855446079358685888570),(343,47834259308566),(344,3813583975953095399874167421898407295639011343),(347,2292159898610742275260147975987234),(348,1824012830304206920),(350,1747451636638908488),(351,65893319875754501448589363),(353,62266542308819273186017311),(355,13355924648407215857675),(356,63779392602162),(357,93695994163116321102151711),(358,1837523629186318408),(359,8892389084009711517726),(360,1769969634775760968),(367,313094008879909957326146492674090331275295),(368,62266394734866683778039839),(369,112441907680863969712799769),(373,199018785882147),(374,856757880895007686586643243027),(375,1769933346462318598),(376,32040223802813787805122575),(377,3449203),(378,296757130960411705244610188353827802185759),(383,8855446074959027961910),(385,777461105199692869254003482673),(388,14942272545964605792262),(389,2176968032515577339926),(390,117659959279639),(392,15089702383366206349318),(393,15772237997),(394,4021867640762111950892),(395,16712040562),(403,247606446115881701997610811420),(404,1825612476385536330874805383479311),(405,136129065503743931046839593349617379590150),(406,187),(410,299615948062349129859136684064),(414,436892599731879950),(415,145657469609199642671983077534381105168402),(418,136122750940485778154724214206602305159174),(419,1630361895557636173),(421,175925887434784),(422,123698749366295),(423,175925618933792),(424,247611886318976968973818789919),(425,297135835857889432578000748568),(426,15052993577442018517068),(427,15053052125886106181711),(430,23575307942155871548686342),(431,1121528813937549494),(436,7505070978810781986970028349177906),(442,12027664488512367419398),(454,470998320466051795553780915749505871372314),(455,8276094658304262991257186722897949),(456,1049465171377447046),(460,16617317561419300461217300369379508230),(461,981886975428763675),(463,4594454426482128090202614201080814515964362784),(466,1504253408134668358),(467,981886983817388059),(468,1049465171444646094),(470,1116994974383554617),(473,8634112177563386011744),(477,19109802622441665846501988808920391706),(479,136904701427881),(481,9187577554025263587538),(483,1085493969134739570),(487,132504909906065),(489,21925134060230659347520825251581982248843505516550),(492,15033679905),(494,136904768405672),(495,954876934013198478),(497,436899196801646618),(499,1639371844329496620),(501,269902968788146322503121567778),(505,13892722831),(506,16712007737),(507,3758489632),(509,819754099772031030),(511,8265123232001669980187),(512,856683827031219585549185794063),(514,32154296149512646684405254918499236385674999447558),(515,1504246261309063238),(517,1504246261309063182),(521,986372986695770134),(533,4026925088),(537,15200626076826045120544),(539,3514711),(543,409845160357314579),(544,916146359274931756155043266610),(545,517972787932028935),(553,1121528814205804689),(554,792354471594082637732783800352),(555,931042139757982528365619109949),(556,428),(558,72846340929954487597588656),(560,132505379938511),(562,963870379506655255),(567,826978101976098343806891646990),(570,12470404365078758055954),(574,6369444173131509922946491580030998),(575,12214255646),(576,120410819158130),(577,37222562518924701667596430007632920607),(578,614090801750051959004069101598),(579,120410953375858),(581,118211661160562),(583,156546838286492651155526655015544204419082),(584,74962256262186367517638710),(585,4126125166018348756271647798104106132606124066),(586,981901281160478835),(588,2564890625063095503373131948253274828727123999),(595,5030607089134016699139895255810080),(597,51509653890049997393332488773183012898),(598,981902930495455347),(602,72846082441320582454108183),(603,29319845736439718850330655),(604,8855446074959027953718),(605,206724829847640),(606,1117021357562339383),(607,1441218405239021600),(608,1540279456911474758),(610,57493857433914094545907935961623740447),(619,1657439569421631592),(621,132506251575357),(622,12765628834200420999194),(625,4464621025927757226016),(627,66526292213785),(631,96723216167640869590450207),(633,123707273224246),(641,53171574250564517535711672885842100230),(643,1558295504352788506),(650,767579045237236939775961128998),(655,118207567519858),(664,32438814507037),(667,15032655903),(668,8855419042361449373723),(673,136905037021384),(674,1657386792527863825),(677,1585320401054597152),(680,123709286514833),(681,61356343022191452939870230),(685,194621209395299),(688,15705358563),(689,15436898419),(690,15705333875),(700,14698496147),(705,16376045725),(706,517946396431958042),(709,9150670557277851328681),(720,1053921485226065969),(729,8892389113149185663090),(730,9187559539075454533801),(731,1103501769634365555),(744,15772434605),(753,2031673),(756,1630431714076123171),(770,1657386792527921232),(771,1657386792527921200),(772,1657386792527724592),(773,1657386792259289136),(774,129207314800667),(782,136904768413877),(791,503637843795665278203456558679590902759458),(792,70730646661362233630933022),(794,136904365981810),(797,8855148803290304872478),(802,113652751966364216383176756),(803,1675405039931916340),(804,131957100552306),(807,16443416690),(808,12147990642),(817,1693419988130267192),(822,1121530463808970936),(833,74962256073004392680521758),(834,508960090113040416),(844,14315123789751604543522),(848,15089887040847405711394),(850,3449143),(851,8855419053355559501905),(852,3514655),(853,3547451),(854,16643465271),(859,16175161405),(863,936862535235526801),(869,28723388447),(870,1121525515335155826),(871,14499591230488700059682),(873,14794739135668052885538),(876,12987052816778924843040),(881,120410953392282),(886,128649974456375),(888,3187015),(889,3383607),(891,1116979575516766238),(892,17594266599438),(894,3547447),(895,1121528264315805896),(896,3416379),(897,8338896710697806643314),(903,120410617798861),(909,16174915772),(910,2332724718724998253256490438705158),(912,3285353),(915,1058466323318284403),(921,819742001720664094),(928,3514703),(933,3187027),(935,1080944184179867760),(937,950361788171845811),(940,14295728242),(943,159),(946,981884780364947479),(947,3514715),(950,136351924568121),(954,132506923376816),(955,13208413754460270772294),(956,104576031409769848825667615),(957,1116972981198831736),(962,67707889516604968001077280),(964,32438948806682),(965,1116992773749678110),(966,1117024661197946937),(969,11437499272096421175334),(971,1008859096780365847),(973,132506923434160),(974,3416427),(981,1843233),(983,10551929453568162258970),(985,8855364983771751915550),(989,94906506713487256041439262),(993,12618036865563303231567),(994,8338874179505261527154),(1000,616564261504849560192244039702),(1002,8634058129426230091926),(1003,30790016974870),(1008,15101173963),(1009,1058470170803470504),(1010,1085491219147350155),(1020,10551785325185745502233),(1026,1040455773166362759),(1033,8855274878243026100282),(1038,124259244089458),(1055,55497419007054343473973257905663180870),(1061,66524144861216),(1068,9039985588135381270701),(1072,96723216208173269390852128),(1084,59487983428382150590640564383324520527),(1089,819735405792378934),(1091,837749804301860922),(1093,126450682765367),(1095,132505379938449),(1097,981864992377716826),(1099,29922832695026112912244742),(1101,119852807692343),(1105,14362820694),(1110,12415533088),(1113,8043618185727237677083),(1114,1085496718316134569),(1116,128107534688406),(1118,16175161532),(1119,129207314800794),(1121,75264524642109967228846253),(1122,16643981342),(1126,8634112156672665083962),(1154,85770027606044),(1156,1121528813870227632),(1163,8634112154473641828406),(1165,544988887064903712),(1167,1666451723256750181),(1178,432),(1189,7505070978810781734718419558088734),(1196,66528238829624),(1198,13892706439),(1201,1072108970797892674968132771862),(1202,1639370194860736556),(1204,104576326557677776622018591),(1207,196819561537571),(1208,113813011112078),(1209,420),(1211,18438295717155610491609113),(1213,10551803340134145040406),(1214,614091105900292572029103235270),(1215,136905372786802),(1217,10551947470165694996502),(1219,9187564043223227007144),(1224,17594266632214),(1229,8486484160886587252763),(1230,413),(1234,1040451375120064627),(1236,53332220182560),(1239,911196412728069753011326812190),(1240,1121528813870399654),(1242,517972787932479526),(1244,1103448436743397464),(1245,111829881547431942942285874),(1248,136905305669845),(1249,109412029908202684592807978),(1251,3547423),(1254,16644431929),(1256,102258474164279),(1259,10551974509357457203214),(1264,981902930159935603),(1265,1013423728900579470),(1266,1396182408629731366),(1267,72846488553454371031695569),(1269,63779392733266),(1271,136904365719666),(1275,3514721),(1278,53332488618016),(1282,16711614578),(1283,986405980031524979),(1287,355801964828868625),(1288,120410416455834),(1289,1441184320109936669),(1291,931005871798895159290219675704),(1292,517946946456313882),(1293,2629943),(1296,409860003831472150),(1305,1117015865104793657),(1307,12986944727088460570656),(1310,14430027799),(1316,136905372737720),(1317,120410952876146),(1323,70730646787462470421659686),(1324,108203325485551235583762470),(1328,72543814246066556087255072),(1330,1035930179346415677),(1332,13208413754460270542886),(1336,12683968544),(1338,8633787858466026315806),(1341,129207784546474),(1343,183),(1344,62126165327889),(1347,12617969311018801094687),(1352,7600896314770914394139),(1362,16175079636),(1363,3416435),(1364,4665484102188652763256395961466894),(1366,130306826453197),(1369,72846488503903778604712080),(1371,132506923581610),(1372,13577312604388730871887),(1375,1121528264315805900),(1377,16376537323),(1379,837768498281513018),(1383,810742502202261534),(1386,1540213),(1389,1933493),(1390,11585073225236054728730),(1393,1117025214175502509),(1394,129207784661197),(1399,129207784300717),(1401,16175079631),(1402,16711852220),(1404,120410281820299),(1405,3449191),(1408,968390482010407111),(1414,132506923630768),(1419,127008023060630),(1422,16710967353),(1424,1121530463741853896),(1437,129207314784410),(1449,2028466290842674116885172300431366),(1450,127007620407462),(1452,1999021),(1454,1121528812528042168),(1457,7505387856700126030729720984199195),(1460,1121528813870252208),(1461,9150670554528199868616),(1463,11437373169657520209951),(1464,13577348635934797389872),(1467,10551803340134145040398),(1477,16711852201),(1478,129207784562893),(1481,26296202859679909463449626),(1483,1843281),(1484,1035946125889749192),(1489,30225285546889652440727562),(1491,136905372786901),(1497,134156593750204),(1498,2039989),(1499,16712040629),(1501,12765628834750780792858),(1505,1121523315976298665),(1506,1121528264315732168),(1510,1666466560019808338),(1511,14698496027),(1512,100949475365906288218857546),(1513,136904701657257),(1515,1058466322915647630),(1517,66526359519264),(1520,10551893412126692425745),(1523,1013423729169260689),(1526,134156526633164),(1528,1085494518957662409),(1533,12765664862997775466522),(1538,1085462078800461854),(1543,16174686377),(1545,86867257516055),(1547,14697521179),(1551,15772262588),(1553,1751932143837470730),(1554,8855364996965891448886),(1560,53330340937759),(1562,6715317436811363737627),(1565,1121528264047296712),(1568,12618090908207934595091),(1569,10551929453568162258958),(1572,1121523315976626377),(1573,837701420219359255),(1574,837765741850910743),(1579,15089945614031377539106),(1587,1765440743427858438),(1588,284753715308032908034016804895),(1589,112443752355270242096283730),(1591,15772000413),(1596,75264524642109965081100456),(1603,124806650757288),(1604,98967590600871),(1608,13208413748962376736809),(1611,136903225057464),(1614,11437499272096421175318),(1619,98967590625448),(1620,927840490828922958),(1623,123708950945937),(1627,1008905284121591904),(1631,1035883993079472151),(1644,1058470171944280203),(1647,1121528264047468751),(1655,15100797085),(1661,1116992773615460380),(1678,15100780689),(1679,136905372786872),(1687,1117005969499996217),(1689,103915124400186),(1693,12765628834200420605963),(1697,981883686357368922),(1699,1116994968679555130),(1701,1085496717980680366),(1707,963872581348958266),(1709,1117010367815032890),(1717,9150593984536695742522),(1719,100949475365906288218857486),(1727,16617195854583186365523331486006263823),(1729,203417369329699),(1733,136904298848444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9402e86bf0045 0x245c52c877706ce 0x1e7446b88d30ffa 0xcc4ce8037013e) (w 0x176002897315f6 0xb7427180550615 0x1642c9805d04ea 0x29fc01580310066)) (q (w 0xbcc57d802107fa 0x14000801912e6 0x1ebc4514021801a 0x8c19d84d511a2) (w 0x1ddc4c883670192 0x250c49d893f00b6 0x841d9893d11ce 0x2bec179879d001a))) (q (q (w 0x11644b9809f0d52 0x600280010032 0x2462006c2590d31 0x2bcc2a6828b017a) (w 0x54c3a0885b1a3a 0x173c10283af08b2 0x662b185e5156e 0xbdc2e183e702ed)) (q (w 0x1a843d687cf04e6 0x25cc179831d063e 0x45c28789368043 0x9e4137833f01fe) (w 0x25344f5862708c6 0xae4b982f31152 0xc610382230b85 0x7bc02ac1e3037d)))) (q (q (q (w 0x155c09783f70042 0x27c3ce85e300b3 0x42fd801912b6 0x144aa88a9129a) (w 0x2e5c304401991e6 0xc6c1a1867b0bb2 0x10ac181806480b7 0x1ec4479894d00b6)) (q (w 0x16f449a86ab133a 0x51c509823480b7 0x267438688f300b6 0x6c025818680b7) (w 0xbdc4c8815b02ee 0x1f3c139827905f2 0xc7418f86a1036a 0x25cc17984590d52))) (q (q (w 0xebc5e789368097 0x128c19f8b6302c6 0x9cc17182790c42 0xa6462b87cf1072) (w 0x7c4025842b0056 0x267438688a9129a 0xbcc57d84590ece 0x12a015c55712e6)) (q (w 0xac09783f704a2 0x1e7402d895b0aae 0x23cc00c895f013e 0x144a688a912aa) (w 0x1c3422a40198002 0xec4f3402b933a 0x51412380ff0f36 0x2adc10285e50856))))) (q (q (q (q (w 0x352c01588bd0636 0xae00080050ac6 0xa340c3806b02b5 0x95403680cf0196) (w 0x327201dc1b50d32 0xac00c405b869a 0x2a443f282168057 0x1fe412a8a0f12c6)) (q (w 0xcec4638c91069a 0x17ec0a788450646 0x2bec22c86a9126a 0x208c44288e912e6) (w 0x1763b683f70442 0xd3419382930fad 0x4f419d88c71922 0x25cc57d8ae300ba))) (q (q (w 0x2334475888511d2 0x8c3b683f70442 0x1863b6812e80bb 0xac000801900ba) (w 0xcec410405d800a 0x19616e82e90046 0x205c01d859900a9 0x2154429883d10a2)) (q (w 0x1b619d84f280ab 0x1c342fd805b00aa 0x1a9422c86a9133a 0x19401183f712e6) (w 0x4190831d063e 0x174002802b0032 0x2ac13c833e80ab 0x20cc417881b020a)))) (q (q (q (w 0xb9449a86ab120a 0x19609782e705d2 0x194011806d0001 0x1c3402e8055097e) (w 0xae0158019133a 0x2dc4305822507d5 0x164c17282e70686 0x17656a8a1680ab)) (q (w 0x172032c31b00aa 0xac030831b0eda 0x176002899d0fa6 0x20bc40d80551061) (w 0x1562de82e9106a 0x51c036cd1d1019 0xea037c95110a6 0x22844a488350b32))) (q (q (w 0x19e431e81490cc6 0x26743e9870d00de 0xc8418d84590d52 0x1541fb831f063a) (w 0x2dda02ac99d0f62 0x1164354815305e2 0x1ee2ec84d680df 0x1fc40378d1d1209)) (q (w 0x20d441782530496 0x1f617382e905ca 0x12400d827900fd 0x2ddc05581a30436) (w 0x1164354815312f6 0x10aa041c9350d56 0x16f402a812f00fa 0x4002802b0032)))))) (q (q (q (q (q (w 0x3a44dc405580ba 0x6d42ec85db0cfe 0x206c4188b711146 0x20cc41a8035105e) (w 0x1ec417482e70686 0xc7c18e831b133a 0x960128c6680fb 0x29642ab86cf0aea)) (q (w 0x20f4428859304a2 0x24e0b28a6510aa 0x3474408824f0075 0xee4508949106a) (w 0x18f42a6807b0cfd 0x51c03685930292 0x1c3402d80930076 0x1aa44ce87d30f62))) (q (q (w 0x25cc57d86a508b2 0xc7c18e83210636 0x1dda01dc07d07ee 0x296401886cf004a) (w 0x20bc40d88310aae 0xba41738833106a 0x4bc21584bf05ca 0x402e80550076)) (q (w 0x2674386802b0032 0x27c3ce897315f6 0x9bc19f4001800a 0x664c88285014a) (w 0x267438680f30261 0x14e46a38334804b 0x23ac47988e9004a 0xae2c585b2804b)))) (q (q (q (w 0xac29c806500c1 0x239c3288c6f158e 0x23a41d385bd004a 0x1ec447588f3110a) (w 0x2fa012c99d0fa6 0x14f447288e114fe 0xd9400987d48057 0x35ac38d87590e06)) (q (w 0xeb425f8bdb0636 0x40158a7f118e 0x15844ce870d11e6 0x3d2015c53d000a) (w 0x6aa01dc42d0492 0x212c25f8a17053a 0x13a453f88c7075a 0x23a40158539066a))) (q (q (w 0x239447588f3110a 0x944ce87d30e1a 0x356a012c0050002 0x23cc3b68bdb078e) (w 0x19ec22b86788057 0x14e403080558636 0x1f4c01288e70056 0x23cc475899d0f62)) (q (w 0x22ca012c001000a 0x71c4f2402b94fe 0xc7417c80df020e 0xb7425f830b0442) (w 0x1c3408b88911096 0xac4b986a5133a 0xae08b8937125e 0x9202dc19b0aa1))))) (q (q (q (q (w 0x208a012c0050056 0x143c24388a309ce 0x107a015c8f30002 0x1a41b3891908c2) (w 0x38c621802d055e 0x13dc011833b11ba 0x116435489551152 0xd74129843280bb)) (q (w 0x23745438c4306aa 0x5418880230676 0x2f4448c80070ef6 0x22a44a6810f0226) (w 0x1d04354899d075e 0x51a00ac459086e 0x16c40a8023139a 0x1744af80151286))) (q (q (w 0x46c23184811146 0x2f3c42d850f0426 0x5608280ff12aa 0xbe410981551551) (w 0x235416e84bf0616 0x267438680ff029e 0x2e4079856080bb 0x7b421d406180be)) (q (w 0x1f0c260831f06da 0x96423187450d32 0xb94173850f1102 0x12ec1f480e301c2) (w 0x246c36c841317b6 0x17403088a309c2 0x1dcc38680ff14fe 0x116421b899d0fa6)))) (q (q (q (w 0x38c185405d8bf6 0x19667d884300c3 0x186519806111a1 0x228c011833b154a) (w 0x17428784870902 0x5407f8001000a 0x401280ff0056 0x129c3c6405d800a)) (q (w 0x128c4ac80230676 0x118c26083950546 0x104c1f480e30a1e 0x138448d86d90976) (w 0x41427b82131146 0x10dc4ce87d30ee6 0x3fc015801508b2 0x1740028001004a))) (q (q (w 0x1840b584f280bb 0x121c4518a7f00ca 0x54082805d0a1e 0x401280ff0056) (w 0x31340114015800a 0x562012c0151322 0x1f3c322402b9896 0xdec5b5405d8d42)) (q (w 0x158440e846112fa 0x944125834480c3 0x472032c35100e2 0x24d40a3806b053e) (w 0x6cc41c406d9322 0x9449b8a7f11ba 0x9c4327813a80f7 0x17940798ac30682))))))) (q (q (q (q (q (q (w 0x22e422e407d829e 0x1c6c26a8aa506ca 0x212c25f82470636 0x232a049c99d0e1a) (w 0x29646788d709ba 0x20743e284630126 0x1c3428f807d0ac2 0x56c0648767133a)) (q (w 0xc344c884590d52 0x453f8991029e 0x6441b2407d800a 0x18426a81dd06f6) (w 0x1ae035850280c3 0x32403e80610619 0x140a78a7f1322 0x54446c40618002))) (q (q (w 0x1f645089491266 0x226446a8195125d 0x1dcc03e8139039e 0xada049c99d0f62) (w 0x4bc1fb84e909da 0x243c444833507c6 0x2454488890b1a5e 0x24fa049c9910126)) (q (w 0x2342055c8d9069a 0x15441840b989de 0x3443e987b10156 0x267438684bf1322) (w 0x1564ce870d0172 0x1f43bc842d05e9 0xd1203ec4590ece 0x243c44482511a76)))) (q (q (q (w 0x88403e89151216 0x118c052884b097e 0x2674386851f0f8a 0x56c00d80c90ece) (w 0x15844c884590d52 0x1ebc248407d8b7a 0x14f4049807d1146 0x29fc22c86a900aa)) (q (w 0x1ec0308001000a 0xd7202ac015004a 0x1d3c06c804500d6 0x22844a488d9015e) (w 0x2352035c01b07fa 0x2e340c5407d997e 0x1ac03e87770aaa 0x1354140836706f6))) (q (q (w 0x25cc57d899d0e1a 0x32422c86a902b6 0xa0403540939322 0x34ec449406b8192) (w 0x1abc2ad8075008a 0xb44231848b0f02 0x13a427684d10572 0x1f43bb8567066a)) (q (w 0x13541b2836707c2 0x1d9c1fe82810faa 0x6c4b98afb08b2 0x1ac4ce80370192) (w 0x40498561103a 0x154012807b00c2 0x56c4ce870d1322 0x1453f84590d52))))) (q (q (q (q (w 0x129c46c4037802a 0xdc45187af09c2 0x5403d80610002 0x1453f84590d52) (w 0x11603e8990806f 0x1e2203ac15711a1 0x1b415d835d0092 0x1ddc2b3807501b2)) (q (w 0xff426a836714d2 0x164c4b7801b0192 0x1164354815b00d6 0x2bec4c8899d0e1a) (w 0xdc186804512e6 0x18402a8a7f1322 0x540008005029e 0xc32012c07b004a))) (q (q (w 0x4012814f1496 0x5453f89910192 0x1be405483288003 0x14dc00040158fae) (w 0x10aa000c0010f56 0x9658682470d6e 0xd9201bc0010b4a 0x95c0114045974e)) (q (w 0x17c40f98bb71912 0x26c462480451212 0x77c13140558002 0x5a44618b691a3e) (w 0x159402a80618b4a 0x31e202ac001006e 0x9844c3825d0c3a 0x1ae2d2822f16d2)))) (q (q (q (w 0x1ae0358ba7111d 0x401b856500aa 0x28a01bc00112fe 0x14e448a88a11292) (w 0x10b416140558d4e 0x309202ac6a700aa 0x15601b805514fe 0x8cc115801b00c9)) (q (w 0x24fc53f807591a2 0x225449c890d1256 0x15601b805511ce 0x24344958075127d) (w 0x1ee47388951272 0x1aa43a082490055 0x231c530845913fa 0xae474888511ca))) (q (q (w 0x1f63b7833d0a49 0x8cc075849f02aa 0x224449689a913fa 0xe6c4598113022e) (w 0x2b6c1078ca68127 0x1de4122806511ae 0x176423185811b06 0x91c30284d109aa)) (q (w 0xbcc03480730192 0x28840fd87b10ece 0x267422c89730456 0x1ec2051c5ad0b22) (w 0x28c052c1cf133a 0x233c3b282328147 0xac05280a31122 0x29fc01540a394fe)))))) (q (q (q (q (q (w 0x134404e85b68057 0xe6425880c901ca 0x1cc2318d8300ca 0x3240ad84d100e2) (w 0x26a44c886a905e6 0x24c052845912e6 0x194c1b283e10056 0x5c44d280a30cd6)) (q (w 0xdc000805514fe 0x242c17088e08057 0x24aa015ca7f0056 0x225449c890d00ea) (w 0xac1a0407591ce 0x29fc0a7817100ea 0xec3d7402b806e 0x221447288ef118e))) (q (q (w 0x25a46bf822a80eb 0x1aa4467888105da 0x28e22c8767086e 0x28c3d780930a71) (w 0x1aa44ce877300ea 0x137c26c84590e82 0x14448540759352 0x28c03a807a8147)) (q (w 0x228c4b982f3123e 0x15bc02a8a7f0056 0x9441a7402b806e 0x15640988e0806f) (w 0x48201bc2d9006d 0xac134407580e6 0x308c3d3407b8002 0x3c42e0823f043e)))) (q (q (q (w 0x1aa40bb879d146e 0x11641db809f0ee6 0x238446688ed133a 0x7c401080188147) (w 0x155c57d879d00b2 0x22244898973013e 0x432d8911121e 0x2a62ab804a8043)) (q (w 0x4a2055c56303fd 0x13441a989c10726 0x264445180c901a2 0x28dc07a87af093e) (w 0x23bc4638a610076 0x23a444288e511c2 0x1aa44ce87730cb6 0x2d4a01dc4590e82))) (q (q (w 0x101c6c1809d0726 0xd9c23184950252 0x2944e084d509a2 0x100428b8171085a) (w 0xbcc22c87670e82 0x408b80ab12e6 0x2884115801b0192 0xc7c0248016813b)) (q (w 0x2b742c280d9063a 0x245444488cb006e 0x45c00d809d121e 0x26743868a210456) (w 0x27605589350d56 0x1d4032809302b5 0x1a9c48588cf1266 0x11643548891125a))))) (q (q (q (q (w 0x360c19588ca8127 0x2fec04a84d901b6 0x228c48f846d01c6 0x8ac08b809d0036) (w 0x2ac01d80931442 0x11644b9876705e6 0x29fc03d8001029e 0x239204ec00104d2)) (q (w 0x762051c5fb0146 0x9cc043856703f2 0xc7418f87cf0dce 0x364075829f030e) (w 0x100413a858515ba 0x8426280f10bd2 0xe34064801b1146 0x196c08b8a210456))) (q (q (w 0xbcc22c87670d52 0x1e7449a86ab12e6 0x28c2fd8001013e 0x21e23180ba8043) (w 0x21c451847104c9 0xc4220862b0c7a 0xd4413a8557058e 0x24b448588cf1262)) (q (w 0x28c010892f1122 0x1e744b982f30d4a 0x192010c001013e 0x2b7418f83d3014a) (w 0x11643b384c50bd2 0x32408b89350d56 0x21e1158a210036 0x244c01b80a915b9)))) (q (q (q (w 0x243c48a88891196 0xe3445180871222 0x2674386865b022e 0x1aac22c87670d52) (w 0x8401d8093126a 0x1ec000809f0f3a 0x4134809d14fe 0x860a78a7f0f0a)) (q (w 0x942b2806b00c1 0x17dc654403b8b4a 0x2be2030c08d0cf6 0xd54027406b824e) (w 0x1d0423786f8809f 0x2524027407b88b2 0x56c03d80e10622 0x1164354833d0df2))) (q (q (w 0x4f4212808480f7 0x53c4a48173009e 0x116421b836f1882 0x73c1c78084809f) (w 0x1ec43b9804f085a 0x1c40ed836f133a 0xdbc620807b00e6 0x31aa027c459086e)) (q (w 0x8343e4846309b2 0x3fc0aa82590a1e 0x25cc179888911c2 0x5600a899080e7) (w 0x11203dc5a506bd 0x26c45f8823b1212 0x16941a080250aca 0x401d8001029e)))))))) (q (q (q (q (q (q (q (w 0x1794229879a804b 0x19c45ae83a88077 0x223c0e18364808b 0xb54097831b15ea) (w 0x11612e83cf008a 0x238405087ff0046 0x17945728ab2810b 0x1640188492810f)) (q (w 0x21c40780938aae 0x202c3fb8351048e 0x17ec05087fd101a 0x25cc1798afb0ac6) (w 0x8c32d80450022 0x10941c74045810a 0x1c415881db0e3a 0x1d426f8c41055e))) (q (q (w 0xdbc0718c430f5e 0x23ac47088c70932 0x1dcc0a788e9110a 0x116421b86a9133a) (w 0x16458e8574810b 0x234c46b891706de 0x2bec0ea865b11aa 0x159c139408792e6)) (q (w 0x79416b87cf04f6 0xb2c5b78063021e 0x1aa413a80e30f5e 0x25cc17986a508b2) (w 0x97401d8087013b 0x17ec32d81d505be 0x44011897315f6 0x1e7402288a3010a)))) (q (q (q (w 0x8453f8025013e 0xe7c21540258002 0x1f4201dc99d0f62 0x133406481c508c6) (w 0x16ac1c08b170b1a 0x804699819e808b 0x194c57a85ed0cde 0x329a043c3650a86)) (q (w 0x4fc4438241007a 0x15e418981350286 0x307c0998adb0ba6 0x21c2f583cb1676) (w 0xf62aa8565008a 0x221a043cae5010d 0x143c2888489079a 0x9ac16b81608143))) (q (q (w 0xa7c17786990dba 0x56c4c8807101b2 0x21c5e280a101fe 0x92c01e88051892) (w 0xdc03a803b048e 0x1c3435486a50046 0x267422c89730ffe 0x231c47780550112)) (q (w 0x196c474888511c2 0x53c010802514fe 0x67a01dc0010ade 0x12bc2f6866f0282) (w 0x194c57a86e308f6 0x312401ec3650a86 0x2d4643405595ca 0x31bc0638071835e))))) (q (q (q (q (w 0x20c42180fd0362 0x20e5da85650b7a 0xc6c1988c350031 0xfec5e285f70cf6) (w 0x1545e18c4911ae 0x9440118bb50106 0x234c44088d9016e 0x26742b7865b1196)) (q (w 0x118c1e140838002 0x1554313862b0c7a 0x215c035874e8113 0xc440ad406b8256) (w 0x1164354807500ca 0xc23a8d828143 0x1dac3b780a10e96 0x1a1407a849f0a4a))) (q (q (w 0x2f141f0806b014a 0x12c427b88051892 0x224020899d0ee6 0x8c4b982f304ea) (w 0x2f1419880608007 0x1865e18c491952 0x8c03086550b05 0x22402a80031092)) (q (w 0xbcc041804104ea 0x9453f803b12e6 0x228a001c0010042 0x7408a403b8972) (w 0xc2c08781a103ca 0x1ebc02382ad0596 0x1a9401d80e31886 0x228c22c89730d52)))) (q (q (q (w 0x9453f856f0006 0x2ae42b880ac8007 0x315c18a83a50ea2 0x284c18e831f0546) (w 0xb5431e812f07ee 0xd942da82010726 0x16f45778ae507f6 0x1ec4386856309ee)) (q (w 0x25cc17984590e82 0x220446988d50962 0x236407a8bb51382 0x2f3201dc99d0ee6) (w 0x2e64030cb2108c6 0xd4c081806280d7 0xb1c0358393059a 0xec46b8917068e))) (q (q (w 0x236407a8023093e 0x234c463888105fe 0x26743b9865b1196 0xee258897305e6) (w 0x208c05980d10029 0x16d416a812f07ee 0x2bbc5728393158e 0x221447484f7010e)) (q (w 0x1dcc47780f5176a 0x1fe200ac001133a 0xb3415183530202 0x23341a3806b0726) (w 0x8c24f801511da 0x2984477807501ea 0x196c474888511c2 0x1aa44ce877309ee)))))) (q (q (q (q (q (w 0x12c44b982f308b2 0x158c04f879d0076 0x8453f80250006 0xe0c51e40158002) (w 0x4ac1a8874f08fa 0x1aac4b986a51292 0xcf41514063926a 0x1a1407a8065093e)) (q (w 0x1dcc27b8063014a 0x1aa403a8041133a 0x15da031c39308b2 0x69c44c8793163a) (w 0x25cc57d86a50342 0x2b94031803c80d7 0x18e2de800119b2 0x194050849f00f9))) (q (q (w 0x1dcc052868501ea 0x1aa403a8041133a 0x24c150406588b2 0x25444a4895700fb) (w 0x196c011806300ca 0x25cc1798afb09ee 0x42b1809f0f3a 0x4bc4bb882680c7)) (q (w 0x2ed465485b505aa 0x1044248c6f15ca 0x2fb455686748083 0x189c315863d08c6) (w 0x104489855700cb 0x9d403580631222 0xbcc012803b002a 0x8404f879d12e6)))) (q (q (q (w 0x4001856314fe 0x232c440804e802b 0x177c303403b91aa 0x15cc44b835508fa) (w 0x244448789150aae 0xb5c0ed809d00e6 0x43c0d081e5003a 0x1ebc165830b008e)) (q (w 0x21401d80e31886 0x1aac00a88a3012a 0x24d43d886a90d4a 0xc4ce845912e6) (w 0x13dc000865b029e 0xe0128a7f0042 0x9a200ac4891105 0xb201dc0010006))) (q (q (w 0x220402f88a30452 0xb627b88d51196 0xb140f281a10229 0x13e13a8c9d021e) (w 0x68c024821d00fd 0x6c50c858501b2 0x17e1b384d48037 0x295a031c31b0289)) (q (w 0x22c470405f80be 0x1ce04b88eb11ca 0x3d41b781cf107d 0x1fe26f84d9085a) (w 0x1c72041c6f70d09 0x228c6b784df0886 0x18ac31e84630162 0x29d416383470c4e))))) (q (q (q (q (w 0x21dc13a868501ea 0x2174432886910e6 0x11644fb874110e2 0x27c3ce897305e6) (w 0x18f453a8626810b 0x27840338b2110e6 0x18d2044c97305e6 0x52a049c9ef0ea6)) (q (w 0x29d413a8c9d0192 0xbcc57d89350dfa 0x83c011409592e6 0x2761208022812f) (w 0x8a050cbe70045 0x4cc01140a392c6 0x8e45a8022814b 0x202005cc870015))) (q (q (w 0xacc3c588770dee 0x4437887b10e6 0x1c341ec80f28153 0x443d80a9133a) (w 0xc7402e40a98ebe 0x4bc3e982510496 0x17616e899d1096 0x18ec1908d1d1075)) (q (w 0x5bc056c12f0157 0x219405482b30f16 0x1d7c05487ab0002 0x2a400088c48153) (w 0x6e00d815a8153 0x19c433780f90751 0x8f404e85d6815f 0x27041b289e107a2)))) (q (q (q (w 0x31204ec563171a 0x1ebc6218b6f0392 0x219447588ef028e 0x68449a86fd138e) (w 0x2d66098c9c8167 0x24d437e85150166 0x7c20240b387fa 0x137c088846d055e)) (q (w 0x11c45f81a511ca 0x1ebc62180e301fe 0x23a443288e711de 0x271c4ce8773110a) (w 0xacc01c83fd126a 0xd542ef8544803f 0x247c0d281070a72 0x22fc188835d07fe))) (q (q (w 0x11c08781a1003a 0x310c07182cb01fe 0xacc01c83fd0f5e 0x15c45eb829a816f) (w 0x26bc303842307e6 0xd5413989650a96 0x1b4c35087cb0f5a 0xc0c219842b063e)) (q (w 0x21c4437887310ee 0x7c13a80b710ba 0xe405982d905ae 0x196c2de82b3013a) (w 0x1dcc04f8aa70e02 0x1bf44e3899d0f62 0x2a422c8437126a 0x1de03b812e803f))))))) (q (q (q (q (q (q (w 0x7c03b82d51409 0xc473401f8152 0x1e5c119407790ca 0xc0208939127e) (w 0x2a403585630042 0x134407c82008083 0x11f45da80c9159e 0x21bc43b87b3030a)) (q (w 0x1c042de804110e2 0x24d437e809f154e 0x9d42b185d10152 0x120a020c01f00ee) (w 0x374045406b8006 0x1ecc34280f500fe 0x21bc439887710d2 0xe4035885d10e2))) (q (q (w 0x1dcc2de82b30082 0x10dc3a0899d0f62 0x2a4134801f08b2 0x30ea00fc75f07b2) (w 0x159c313404193c2 0x1d7c059407f8ada 0x27401c89d10167 0x362a05cc2b30152)) (q (w 0x2cc181842b0636 0x24d4355827500fe 0xe405c897305e6 0x2a42de82b3013a) (w 0x10c404840b3803e 0x23bc47088650232 0x2c8445c866a8123 0x134423182c90c7a)))) (q (q (q (w 0x2bc16a8c9d0192 0x1d7c4e0809104ea 0x24d437e89c7003e 0x25cc17984590e82) (w 0xaba05cc0b30152 0x38c3d78073182e 0x23841b78935138e 0x1d7c432407391d6)) (q (w 0xe405980730177 0x2d2059c2b30172 0x3205ac9350dfa 0xb2c3d7801d0342) (w 0x10ac18f88191886 0x2d416d82d70606 0x24d435586fd138e 0x25cc179827500fe))) (q (q (w 0x2cc3af80b505b2 0x16f415980b90072 0x2a4134801f0f56 0x1a6412c801a801b) (w 0xc2c110831d01be 0x24d44e38c3107ee 0x9d44b982f300fe 0x208c16d81468037)) (q (w 0x1eba00fccaf0ffe 0x4405440b38c1a 0x84205ac3fd001a 0x9443240b985b6) (w 0x19545d9402591ce 0xc0460782270636 0x2adc2a182050eea 0x1aac05ec0f70bca))))) (q (q (q (q (w 0x9413a8563126a 0xf6400680b50152 0x158c05a800d03fe 0x2a400682190ebe) (w 0xd2c50d8b6e804b 0x2f605e81fe817f 0x158c0ff8079010d 0x2a401280b5001a)) (q (w 0x9413a80bc804b 0x2d405489350d56 0x2a410c800d0ac6 0x1384242400d801a) (w 0x21ba012c87b10de 0x21bc37b8079890a 0x1d7c00680090566 0x219405580d4810f))) (q (q (w 0x24159887b0e66 0x21e043875f001a 0xc740f181a10955 0x4bc1fb8793063e) (w 0xbcc03f89350dfa 0x21a054c27512e6 0x8c167408784fe 0x21c0068009021a)) (q (w 0x1aa405940098ebe 0x16f415986cb00d6 0x154043c03900d7 0x2ae1598009001a) (w 0x2ac059c0a910c9 0xa055c00d0ade 0x350a05ac00d00ce 0x10a05ecac718d2)))) (q (q (q (w 0x18ba021c0391aae 0x1c344968891006e 0x1bcc18f8117154e 0x327405f8b930dea) (w 0x2f4147804304ea 0x2d401c80e303a6 0x196c2b785bd0566 0x1744006800917a6)) (q (w 0x342b780ab0166 0xe403588188157 0xacc004800d00aa 0x14405b88e480d7) (w 0xff43d886fd05e6 0x267449a89730d52 0x15bc15986cb0056 0x11b42a940b3801a))) (q (q (w 0xfc5638d4301f6 0xacc05a803901c6 0x1744006800917a6 0xb6c035881905aa) (w 0x11401e403f8156 0x1c201ec00d0012 0x2b6c0c081250626 0xf42f583cb014a)) (q (w 0xf62aa8009001a 0xfc01e82b3010d 0x23c2b780a8808b 0x34022806b90ca) (w 0x34033802a808b 0x1c65c583648057 0x264438680370a71 0xe4071899d0166)))))) (q (q (q (q (q (w 0xac14780878566 0xb5c051408f808a 0xe40718935010e 0x11401580970566) (w 0x10e1598042810f 0xc7c18e8aa70c5d 0x2fc37a892d1122 0x10c13a8c9d0136)) (q (w 0x38c32d856f0b7a 0x784159802b0072 0x3400483bf06ce 0x21c64385ad07ea) (w 0xfc004800d011e 0xae006806b008a 0x2f4c2e88bb5196d 0x243201fc00d0012))) (q (q (w 0xe4071823300a6 0xacc006803f007a 0x21bc49c889511ce 0x20b201fc02b127e) (w 0x239c13a83ff0172 0xae015886f007e 0x17940118bb7130d 0x34004802b021a)) (q (w 0xae4d280708047 0xf62011c75f0045 0xafc4f5403f8ebe 0x10e4b982f30c4e) (w 0x2a011c03f0045 0x2ed464487e307a2 0x2e02a85d117a6 0x163c1ed84110a99)))) (q (q (q (w 0x2ed40078c890fc6 0x2f4c653400f97a6 0x3c2f58a7b15b6 0xd92005c5d10016) (w 0x15340fa865316aa 0x3e2d686710402 0x307c01e81230665 0x321c00787271676)) (q (w 0x340118bb50016 0x39c1b2400f8012 0x2d6418986530796 0x34004800f037a) (w 0x2ed4643400f8566 0xe431e8042807b 0x2c2aa802b0402 0x2400782b30046))) (q (q (w 0xb54097400f801a 0x307c18d85ad0ce2 0x8c005803d001e 0x2e13f800d0012) (w 0x2d642a6885907b9 0x8c005810d037a 0xc4a007c2b30012 0x8c005800f0fc2)) (q (w 0x3e06180768017 0xacc00686cd0011 0x164c04a40098016 0x1e2c01288770072) (w 0x443d887310ca 0x192005c0090566 0x364b982f314ea 0x24437808510e9))))) (q (q (q (q (w 0x4c26640238016 0x1332009c281070e 0x963878abf1602 0x242318489023d) (w 0x2c0048013004a 0xb5c5d1402b800e 0x170410285dd0146 0x11c28883af02ee)) (q (w 0x38c62187af01fe 0x23b44778865006e 0x267438688e9119a 0x27c3ce8935138e) (w 0xacc01580390012 0xb545b7863a807b 0x24d437e8447192e 0xbe4ae802e808b))) (q (q (w 0xb5420f83910ce1 0xe46218b6f00d2 0x3443940558566 0xd94022802f00aa) (w 0x1bf44e38a07157e 0xe40058009126a 0xf413a82b30056 0xc1d98064801b)) (q (w 0x9d44b982f30046 0x360068009001e 0x11a409781ab07ed 0x189c4f582b504d6) (w 0x2c841b3863d136a 0x1044f08363095a 0x23a4442897305e6 0x2447688cd11d6)))) (q (q (q (w 0x191a007c8e511de 0x128422183090f9a 0x310c3d7826b150e 0xe44dd846d0086) (w 0x24d44e382b3001e 0x25cc1798459086e 0x233447588850cb6 0x2194472800911da)) (q (w 0x3e006800b11ce 0x6c49881170775 0xbcc13a807f113a 0x45c44d402b92e6) (w 0x155c0258019025e 0xbcc13a807f0cb6 0x2674386803712e6 0x36406f8296807b))) (q (q (w 0x260c4eb858500da 0x271c01e892f1336 0xbcc13a807f126a 0x1c3401b802b12e6) (w 0x1612020c009133a 0x360c175889109fe 0xdc01580410346 0x25cc179899d0e1a)) (q (w 0xae004809f0f3a 0x14e402c83431431 0x22844a889570542 0x9d403f809f0f3a) (w 0x106004897305e6 0x225449d803d1279 0x2402083fd0056 0x22401c402b8cb6))))))))) (q (q (q (q (q (q (q (w 0x2c159802b1296 0xbcc0078275001a 0x8a005c00912e6 0xf64006800b0042) (w 0x3601989548017 0x155c007c88b0151 0x92c18e80168047 0x4bc0d081c9014e)) (q (w 0x1bf43c98c9d07ee 0xbcc13a807f126a 0x2674386803712e6 0x228403e89508057) (w 0x1fc04f879d15f6 0xce4b982f304ea 0x15a005c75f0015 0x1062878a1108c6))) (q (q (w 0xe406482bb00bd 0x271c15987af1322 0x2ec021c009126a 0x2334032804101fe) (w 0x106004897305e6 0x1cc01c89c10121 0x271c15988650002 0x11622c8741126a)) (q (w 0x208c3ff82db1501 0x153c02080450332 0x2020c8ef0016 0x2c004887519be) (w 0x15601180458ebe 0x15e43a81891225 0xbcc13a807f0046 0x17e00481a712e6)))) (q (q (q (w 0x2152035c21512a1 0x65c01188330306 0x19402a806b00be 0xbcc4ce870d0a9e) (w 0x9d4005800912e6 0x2bc23240238082 0x244400682d50466 0x1ac2ab80a910e6)) (q (w 0x9d403f82b3034e 0x2c82020c97305e6 0x26ec31e803913c2 0x7c1d340558c4e) (w 0xacc00080550086 0x2334475897305e6 0x2394477800911da 0x7e00580230176))) (q (q (w 0x102c3008a710cfd 0x11cc31e820b0092 0x1d043158627093a 0x270c4b982f308b2) (w 0x17042ed85dd0bb2 0x10e04f879d076e 0x141c205849b06ad 0x1a8402680491776)) (q (w 0x1774021826b1746 0x23844e183b70b82 0x11643b38741003e 0x23a4442809f0f3a) (w 0x239447688cd11d6 0x1c3447780370046 0x1eea00fc009133a 0x4341886d195e))))) (q (q (q (q (w 0xf401940438566 0x196c02a889110da 0x3c02285570086 0x24d435582b30ebe) (w 0x2c004897305e6 0xf600f82750046 0x10e44e805712ad 0xacc000878b0159)) (q (w 0x38c0ea8232808b 0xacc01c83691296 0xbcc13a807f15f6 0x196c058803312e6) (w 0x189c231863d008a 0x1fc02180410c56 0xf44b982f304ea 0x240058023003e))) (q (q (w 0x42468e85a08083 0x1c3415984bd10c2 0x422021c009133a 0x240578cef05aa) (w 0x22c06b8832808b 0x24c402180450072 0x10dc1598913129e 0x25cc179827508b2)) (q (w 0xb1c1ba40438012 0x20401581c9072e 0x9cc16e8a590eee 0x1a6436986f10f96) (w 0x1fc04f879d15f6 0x18ac4ce870d006e 0x9d44b982f30aae 0x2222022c31f063a)))) (q (q (q (w 0x1260d188911386 0x267438684bf1189 0x26ec43c8368809b 0x12402680450962) (w 0xbcc57d82b3001a 0x2404f879d12e6 0x226c015400d84ea 0xe41b489bb058e)) (q (w 0x189c231863d0162 0xbcc15985570c56 0x9d404f879d12e6 0xf4021800d001e) (w 0x240058023003e 0x332005c041029e 0x27941638c9d0392 0xc464882dd097e))) (q (q (w 0xa8448a803300d6 0x1c34005895112ae 0x2bec49a86fd133a 0x2404f879d12e6) (w 0x9fc01e801f04ea 0x44c00e804e8017 0xb2c0718c430f5e 0x2c00280ba801b)) (q (w 0x2c0338076800b 0x281c5e2400f8ebe 0x6e400fc8e5003b 0x1dc07183fd03d2) (w 0x15bc004856510ca 0xe447388850016 0x14007875f0566 0x2437f8090801f)))))) (q (q (q (q (q (w 0x159462480670ebe 0x11643a08935138e 0x3c002800b0012 0x11b421f848e801f) (w 0x15941fe81e9003e 0x5a00fc8850ade 0xfdc13b826b0496 0x1d441182db16de)) (q (w 0x1ebc023801f11c2 0x271c00580e31886 0x23a444289350dfa 0x267438688ef006e) (w 0x2ec15980390012 0x2a2002c005001e 0x20b2007c56f0d5a 0x19c40c82db0006))) (q (q (w 0x142b780a905b6 0x3440c40178016 0xacc00b800d8072 0xb6c49a86fd138e) (w 0x2c002856f0152 0xd400640178ebe 0x24d437e89c70566 0x14054801705b6)) (q (w 0x9fc3af800b0ade 0x24c152808c800b 0x405d400b93de 0x5e0028269001b) (w 0x2174438859300b9 0x43af887310f6 0x21da00fc005002e 0x7c011c0010ebe)))) (q (q (q (w 0x20c434401f84fe 0x21bc03c887b0406 0x1d7c159801f0002 0x9a200fc03f0046) (w 0x20ea00fc01f000a 0x1a0c06a805b0642 0x192400b80010ebe 0x7c1598009000a)) (q (w 0x7c3d5800504d2 0xc6c56a8630800b 0x4004804d001e 0x1d7c13f800d04ea) (w 0x21ec37b8bda801b 0x4159886f0f16 0x352007c03f0ebe 0x3c006800109b6))) (q (q (w 0x9fc3af80050566 0x21940b6803a801b 0x1d7c473800d000a 0x16400d893c801f) (w 0x1e4c05481a1038e 0x27c3ce89350dfa 0x25cc179827500fe 0x43460286ed002f)) (q (w 0x17ec006865b001e 0x124a00dc009000a 0x1aac2ab804b02fa 0x9d403f8afb126a) (w 0x7e16c897305e6 0x434602888b002d 0x17ec006865b001e 0x7f2011c009000a))))) (q (q (q (q (w 0x9cc0d087cb0e42 0x6c0118557003e 0x301400b82d705b2 0x196c08685fb0012) (w 0x144b982f315f6 0x1d7c0078275001a 0x2415985610016 0xb543364017801a)) (q (w 0x261c0e286550f26 0x4342b28bd30b0e 0x2400b897f0b4a 0x1400789350dfa) (w 0x2bd4552400f801a 0x34007812f0636 0x12d200bc9d1000a 0x196c002810d0ebe))) (q (q (w 0x24d437e8c9d001e 0x1200bc017001a 0x5c16a800f1492 0xacc2b0800b001a) (w 0xacc03d800d0012 0x1613f800d000a 0x260028a7f10c5 0x3e3af800d8002)) (q (w 0x22fc57a80ff00c5 0x15143fe83f307be 0x173c2eb85d9040a 0xe200bc8d907a2) (w 0x26440ad809d01a6 0x1ec400b88b3119e 0x1b2c4ce86a90ece 0x231c44088d110c6)))) (q (q (q (w 0x158c00783fd000a 0x5e3af8a7f0b7a 0x9641a3822d0579 0x1be40ad802901c2) (w 0x9200dc06907e6 0x1e0038013002a 0x15d433885ff1159 0x25cc57d83670722)) (q (w 0x325c07687fc8027 0x4c20f4015888e 0x1e744b883af0b82 0x54017801b013e) (w 0xe450383650726 0x220446389c1000e 0x245c46b88d911a6 0x235422c89f70d52))) (q (q (w 0x5c04f879d000a 0x76c3e74007801e 0x36c28b8d3b18d6 0x25cc17984b708da) (w 0x18426840139442 0x324009803913c2 0x63446784431442 0x2204463865b000e)) (q (w 0x1d9c48b88d711a2 0x25cc17988d508b2 0x144318017001e 0x3c1348a7f0ebe) (w 0x15940f4801c800f 0x233a009c06700a6 0x218c033801300a2 0x15bc00783fd000a))))))) (q (q (q (q (w 0x9a43af8a7f000e 0x29fc0c94007801e 0x1e0028007001f 0x1ba009c005001d) (w 0x4bc10d82510522 0xc840a9842b050a 0x231c2de8015820a 0x13cc42188d911a6)) (q (w 0x1423f8005000e 0x140078a7f002f 0x17042ff85748037 0xfcc4f183af06ce) (w 0x1e7412987fd0142 0x25cc04f853115f6 0x13cc42188d50aae 0x15840058000803b))) (q (q (w 0x231c46c88d7003a 0x11fc00280070036 0x2e0098a7f000a 0x231c21582510031) (w 0x4e00288d31102 0x2f141f880a10339 0x4c013854f062e 0x2c4318001020a)) (q (w 0x13cc421832111b2 0x5c46b88c7000e 0x3c53f875f000a 0xff40084007800a) (w 0x1400388630002 0x2342000ca7f0ebe 0x400288630076 0x262003c75f14fe)))) (q (q (q (w 0x2644142812f04a2 0x5408283210a62 0x236427988631086 0x14463888111a6) (w 0x3c3af8a7f000e 0xc0164007800a 0x1453f802111a2 0x2f8412a40038002)) (q (w 0x271c10d81eb0522 0x54c097842b050a 0x210c0828321126a 0x231c44088d31196) (w 0x1c2fd8001000a 0x29fc001800509e6 0x29fc03d40018012 0x63c0068001000e))) (w 0x32d0ebe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h76 h95 h96 h97 h108 h110 h114 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3904,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z1011 82),Z1962,Z2875⟩,⟨⟨Z340,Z3983,Z340,Z340⟩,Z1268,Z2096,(R u63 Z3235 63)⟩,⟨⟨Z619,Z4093,Z619,Z619⟩,(R (R Z1469 u31 31) u61 61),(R Z2297 u61 61),Z3591⟩,⟨(R u32 Z785 32),Z1780,Z2630,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3923 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1087 18),(R (R Z2010 u111 111) u119 119),Z2922⟩,⟨⟨(R u1 Z414 1),Z4009,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1311,(R u34 Z2131 34),Z3328⟩,⟨⟨Z645,Z4118,Z645,Z645⟩,(R u32 Z1503 32),Z2342,Z3637⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z2671,Z3806⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z3943 u23 23),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u95 Z1169 95),Z2041,Z2969⟩,⟨⟨Z469,(R Z4030 u23 23),Z469,Z469⟩,(R (R Z1364 u31 31) u59 59),(R Z2191 u59 59),Z3447⟩,⟨⟨Z703,Z4138,Z703,Z703⟩,(R (R u95 Z1600 95) u96 96),Z2448,Z3686⟩,⟨(R u82 Z910 82),Z1875,(R (R Z2721 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3963 u23 23),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1227,Z2063,(R Z3092 u59 59)⟩,⟨⟨Z530,Z4053,Z530,Z530⟩,Z1404,Z2229,Z3505⟩,⟨⟨Z751,Z4165,Z751,Z751⟩,(R u98 Z1736 98),(R (R Z2537 u97 97) u114 114),Z3733⟩,⟨Z970,Z1905,(R Z2778 u62 62),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1043,Z1980,(R Z2883 u55 55)⟩,⟨⟨Z345,Z3993,Z345,Z345⟩,Z1280,Z2103,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z625,Z4103,Z625,Z625⟩,(R u95 Z1474 95),Z2320,Z3602⟩,⟨Z790,Z1791,(R Z2643 u119 119),Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3929 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),Z2016,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4013,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1323 82),(R u98 Z2151 98),Z3337⟩,⟨⟨Z654,Z4122,Z654,Z654⟩,(R u126 Z1533 126),(R u63 Z2385 63),Z3644⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2680,Z3813⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3949,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1196 32),Z2045,(R u126 Z2992 126)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u95 Z1373 95),(R Z2196 u59 59),Z3464⟩,⟨⟨(R Z720 u110 110),Z4145,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u32 (R Z1627 u31 31) 32),Z2459,Z3691⟩,⟨Z937,Z1882,Z2732,Z3842⟩⟩,⟨⟨⟨Z300,Z3969,Z300,Z300⟩,Z1236,Z2070,Z3112⟩,⟨⟨Z554,Z4057,Z554,Z554⟩,(R u32 Z1413 32),Z2235,Z3546⟩,⟨(R u95 Z762 95),Z1751,(R u34 (R u18 Z2557 18) 34),Z3741⟩,⟨(R u18 Z974 18),(R u34 Z1916 34),Z2783,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1065,Z1985,Z2901⟩,⟨⟨Z353,Z3997,Z353,Z353⟩,(R u18 Z1290 18),(R Z2112 u97 97),Z3317⟩,⟨⟨Z631,Z4108,Z631,Z631⟩,(R u95 Z1484 95),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3616⟩,⟨Z795,(R Z1796 u97 97),Z2647,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3934 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),Z2021,Z2948⟩,⟨⟨(R u65 Z441 65),(R Z4020 u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1332 82),Z2170,Z3385⟩,⟨⟨Z663,Z4128,Z663,Z663⟩,(R u126 Z1546 126),(R u63 Z2394 63),Z3661⟩,⟨(R u18 Z891 18),Z1854,Z2691,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3953,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1200 32),Z2052,(R u126 Z2998 126)⟩,⟨⟨Z518,Z4041,Z518,Z518⟩,(R u95 Z1384 95),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3489⟩,⟨⟨Z725,Z4154,Z725,Z725⟩,(R u34 (R u1 Z1663 1) 34),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3706⟩,⟨Z952,Z1892,(R (R Z2748 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨Z315,Z3973,Z315,Z315⟩,Z1245,Z2080,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z559 u76 76),Z4062,(R Z559 u76 76),(R Z559 u76 76)⟩,(R (R Z1443 u76 76) u96 96),Z2242,Z3564⟩,⟨Z777,Z1764,Z2597,Z3756⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R u126 Z2793 126),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3919 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,(R (R Z2005 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z401,Z4005,Z401,Z401⟩,(R u18 Z1303 18),(R u34 Z2119 34),Z3323⟩,⟨⟨Z637,Z4112,Z637,Z637⟩,(R Z1498 u125 125),Z2331,Z3620⟩,⟨Z812,(R u34 Z1802 34),Z2656,Z3800⟩⟩,⟨⟨⟨Z139,(R Z3938 u76 76),Z139,Z139⟩,Z1158,Z2031,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),(R Z4025 u23 23),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,Z2177,Z3432⟩,⟨⟨Z668,Z4133,Z668,Z668⟩,(R u127 (R u95 Z1595 95) 127),(R u63 Z2401 63),Z3680⟩,⟨(R u82 Z902 82),Z1867,(R Z2697 u114 114),Z3831⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3958,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1214,Z2056,(R Z3015 u114 114)⟩,⟨⟨Z524,Z4046,Z524,Z524⟩,(R u32 Z1399 32),Z2224,Z3496⟩,⟨⟨(R Z747 u31 31),Z4159,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u34 Z1719 34),Z2511,Z3721⟩,⟨Z963,(R Z1899 u97 97),Z2753,Z3862⟩⟩,⟨⟨⟨Z331,Z3978,Z331,Z331⟩,Z1254,Z2089,(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z586,Z4083,Z586,Z586⟩,Z1453,Z2281,Z3577⟩,⟨Z781,Z1770,(R (R Z2619 u55 55) u59 59),Z3762⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R Z2802 u114 114),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1021,Z1965,Z2878⟩,⟨⟨Z341,Z3984,Z341,Z341⟩,Z1271,Z2097,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z620,Z4095,Z620,Z620⟩,(R (R Z1470 u31 31) u61 61),(R Z2299 u61 61),Z3593⟩,⟨Z786,Z1781,Z2636,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3924 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),Z2011,Z2932⟩,⟨⟨(R u1 Z417 1),Z4010,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),(R u34 Z2134 34),Z3331⟩,⟨⟨Z648,Z4119,Z648,Z648⟩,(R u32 Z1512 32),Z2344,Z3639⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1815 34),Z2673,Z3808⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3944,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u95 Z1172 95),Z2042,Z2981⟩,⟨⟨(R Z484 u2 2),(R Z4031 u23 23),(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1366 u31 31) u59 59),Z2192,Z3460⟩,⟨⟨Z705,Z4139,Z705,Z705⟩,(R u32 Z1617 32),Z2450,Z3688⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1877,(R (R Z2722 u55 55) u61 61),Z3839⟩⟩,⟨⟨⟨Z244,Z3964,Z244,Z244⟩,(R Z1229 u96 96),Z2064,(R Z3093 u59 59)⟩,⟨⟨Z531,Z4054,Z531,Z531⟩,(R u32 Z1406 32),Z2230,Z3517⟩,⟨(R u95 Z753 95),(R u98 Z1739 98),(R (R Z2538 u97 97) u114 114),Z3735⟩,⟨(R u18 Z971 18),(R u34 Z1906 34),(R Z2779 u62 62),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1044 u23 23),(R Z1982 u55 55),(R Z2884 u55 55)⟩,⟨⟨Z346,Z3994,Z346,Z346⟩,Z1282,Z2106,(R u63 Z3272 63)⟩,⟨⟨Z626,Z4104,Z626,Z626⟩,(R u95 Z1475 95),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3613⟩,⟨(R u32 Z791 32),Z1792,(R Z2644 u123 123),Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3930 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2017,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z424 1),Z4014,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1325 82),(R u98 Z2152 98),Z3339⟩,⟨⟨Z657,Z4124,Z657,Z657⟩,(R u126 Z1535 126),(R u63 Z2388 63),Z3649⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1837 98),Z2681,Z3816⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1197 32),Z2046,Z2994⟩,⟨⟨Z513,Z4038,Z513,Z513⟩,Z1375,Z2211,Z3465⟩,⟨⟨(R Z722 u110 110),Z4147,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u32 (R Z1629 u31 31) 32),Z2460,Z3697⟩,⟨(R Z938 u23 23),Z1886,Z2736,Z3847⟩⟩,⟨⟨⟨Z302,Z3970,Z302,Z302⟩,Z1239,Z2074,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z556,Z4059,Z556,Z556⟩,Z1424,Z2236,Z3553⟩,⟨(R u95 Z764 95),Z1752,(R u34 (R u18 Z2560 18) 34),Z3742⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),(R u126 Z2787 126),Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3915,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1069,Z1988,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z359,Z3998,Z359,Z359⟩,(R u18 Z1293 18),(R Z2114 u97 97),Z3318⟩,⟨⟨Z632,Z4109,Z632,Z632⟩,(R u95 Z1485 95),(R (R Z2327 u110 110) u125 125),Z3617⟩,⟨(R u32 Z796 32),Z1799,Z2652,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3935 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),Z2025,Z2958⟩,⟨⟨(R u65 Z443 65),(R Z4022 u23 23),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,Z2171,Z3412⟩,⟨⟨Z664,Z4129,Z664,Z664⟩,(R Z1547 u96 96),(R u63 Z2396 63),Z3663⟩,⟨(R u18 Z894 18),Z1855,Z2692,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3955,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1202 32),Z2053,(R u126 Z3003 126)⟩,⟨⟨Z519,Z4042,Z519,Z519⟩,(R Z1391 u123 123),(R (R Z2220 u108 108) u123 123),Z3491⟩,⟨⟨Z729,Z4155,Z729,Z729⟩,(R u34 (R u1 Z1666 1) 34),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3716⟩,⟨Z953,Z1893,(R (R Z2750 u119 119) u125 125),Z3858⟩⟩,⟨⟨⟨Z318,Z3975,Z318,Z318⟩,Z1247,Z2083,(R (R Z3123 u108 108) u128 128)⟩,⟨⟨(R Z561 u76 76),Z4063,(R Z561 u76 76),(R Z561 u76 76)⟩,(R (R Z1445 u76 76) u96 96),Z2243,Z3572⟩,⟨Z778,Z1765,Z2598,Z3758⟩,⟨(R u82 Z997 82),(R u98 Z1938 98),(R u126 Z2794 126),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3920 u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1077 18),(R Z2006 u111 111),Z2912⟩,⟨⟨Z403,Z4006,Z403,Z403⟩,(R u18 Z1305 18),(R u34 Z2122 34),Z3324⟩,⟨⟨Z638,Z4114,Z638,Z638⟩,Z1500,Z2333,Z3632⟩,⟨Z818,(R u34 Z1810 34),Z2664,Z3801⟩⟩,⟨⟨⟨Z159,Z3940,Z159,Z159⟩,(R u95 Z1160 95),Z2034,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),(R Z4026 u23 23),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,Z2179,Z3437⟩,⟨⟨Z670,Z4135,Z670,Z670⟩,(R u127 (R u95 Z1597 95) 127),(R u63 Z2402 63),Z3682⟩,⟨(R u82 Z903 82),Z1868,(R Z2699 u114 114),Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3959,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2057,Z3071⟩,⟨⟨Z525,Z4047,Z525,Z525⟩,(R u32 Z1400 32),Z2226,Z3498⟩,⟨⟨(R Z748 u31 31),Z4160,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u34 Z1720 34),Z2512,Z3722⟩,⟨Z964,(R Z1900 u97 97),Z2756,Z3863⟩⟩,⟨⟨⟨Z333,Z3979,Z333,Z333⟩,Z1256,Z2091,(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z588,Z4085,Z588,Z588⟩,Z1455,Z2283,Z3578⟩,⟨Z782,Z1777,(R (R Z2620 u55 55) u59 59),Z3763⟩,⟨(R u82 Z1007 82),(R Z1955 u110 110),Z2859,(R Z3900 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3907,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z1971,(R Z2880 u55 55)⟩,⟨⟨Z342,Z3985,Z342,Z342⟩,Z1274,Z2100,(R u63 Z3269 63)⟩,⟨⟨Z621,Z4097,Z621,Z621⟩,(R (R Z1471 u31 31) u61 61),(R Z2300 u61 61),Z3595⟩,⟨(R u32 Z787 32),Z1789,(R (R Z2641 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3926 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),Z2013,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4011,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1319 82),(R u34 Z2135 34),Z3333⟩,⟨⟨Z651,Z4120,Z651,Z651⟩,(R u32 Z1514 32),(R Z2354 u62 62),Z3641⟩,⟨(R u18 (R u1 Z838 1) 18),Z1824,Z2678,Z3809⟩⟩,⟨⟨⟨Z194,Z3945,Z194,Z194⟩,(R Z1178 u119 119),Z2043,(R Z2990 u62 62)⟩,⟨⟨Z492,(R Z4032 u23 23),Z492,Z492⟩,(R (R Z1367 u31 31) u59 59),(R Z2193 u59 59),Z3462⟩,⟨⟨Z709,Z4141,Z709,Z709⟩,(R u32 Z1620 32),Z2456,Z3689⟩,⟨Z917,Z1880,(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨Z281,Z3965,Z281,Z281⟩,(R Z1234 u96 96),Z2065,(R Z3094 u59 59)⟩,⟨⟨Z536,Z4055,Z536,Z536⟩,(R u32 Z1407 32),Z2231,Z3521⟩,⟨(R u95 Z756 95),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2539 u97 97) u114 114),Z3737⟩,⟨(R u18 Z972 18),(R u34 Z1910 34),(R u126 Z2781 126),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3912,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1046 u23 23),(R Z1983 u55 55),Z2897⟩,⟨⟨Z347,Z3995,Z347,Z347⟩,Z1286,Z2109,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z628,Z4105,Z628,Z628⟩,(R u95 Z1476 95),(R (R Z2324 u110 110) u111 111),Z3614⟩,⟨(R u32 Z793 32),(R Z1794 u97 97),(R (R Z2645 u119 119) u123 123),Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3931 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1113 82),Z2019,Z2946⟩,⟨⟨(R u1 Z426 1),(R Z4017 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),(R u98 Z2163 98),Z3341⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,(R u126 Z1536 126),(R u63 Z2390 63),Z3651⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1850 u108 108),Z2682,Z3817⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3951,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1198,Z2047,Z2995⟩,⟨⟨Z515,Z4039,Z515,Z515⟩,(R u95 Z1378 95),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3467⟩,⟨⟨(R Z723 u110 110),Z4149,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u32 (R Z1630 u31 31) 32),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3703⟩,⟨(R Z940 u23 23),Z1887,Z2745,Z3848⟩⟩,⟨⟨⟨Z305,Z3971,Z305,Z305⟩,Z1241,Z2076,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z557,Z4060,Z557,Z557⟩,Z1429,Z2240,Z3559⟩,⟨(R u95 Z767 95),Z1754,(R u34 (R u18 Z2561 18) 34),Z3745⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),(R u126 Z2788 126),Z3885⟩⟩⟩,⟨⟨⟨⟨Z88,Z3916,Z88,Z88⟩,Z1070,Z1991,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z384,Z3999,Z384,Z384⟩,(R u18 Z1297 18),(R Z2115 u97 97),Z3319⟩,⟨⟨Z633,Z4110,Z633,Z633⟩,(R u95 Z1487 95),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨(R u32 Z797 32),(R u34 Z1800 34),Z2653,Z3797⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3936 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2028,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z446 65),(R Z4023 u23 23),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1343,Z2172,Z3417⟩,⟨⟨Z665,Z4130,Z665,Z665⟩,(R u127 (R u95 Z1592 95) 127),(R u63 Z2398 63),Z3665⟩,⟨(R u18 (R Z900 u2 2) 18),Z1860,Z2693,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3956,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1205 u23 23),Z2054,(R u126 Z3004 126)⟩,⟨⟨Z520,Z4044,Z520,Z520⟩,Z1394,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3493⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,(R u34 (R u1 Z1668 1) 34),Z2488,Z3718⟩,⟨Z961,Z1894,(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3976,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1248,Z2086,(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R Z563 u76 76),Z4079,(R Z563 u76 76),(R Z563 u76 76)⟩,(R (R Z1446 u76 76) u96 96),Z2247,Z3574⟩,⟨Z779,Z1768,(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2795,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3921 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1081 18),(R (R Z2008 u111 111) u119 119),Z2920⟩,⟨⟨Z406,Z4007,Z406,Z406⟩,(R u18 Z1306 18),(R u34 Z2125 34),Z3325⟩,⟨⟨Z639,Z4115,Z639,Z639⟩,(R u32 Z1501 32),Z2336,Z3633⟩,⟨(R (R Z824 u76 76) u96 96),(R u34 Z1811 34),Z2665,Z3803⟩⟩,⟨⟨⟨Z173,Z3941,Z173,Z173⟩,(R u95 Z1163 95),Z2039,Z2965⟩,⟨⟨(R u65 Z452 65),(R Z4028 u23 23),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1362 u31 31),Z2183,Z3439⟩,⟨⟨Z671,Z4136,Z671,Z671⟩,(R u127 (R u95 Z1598 95) 127),Z2435,Z3683⟩,⟨(R u82 Z906 82),Z1872,Z2700,Z3833⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3961,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1218,Z2059,Z3085⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,(R u32 Z1401 32),Z2227,Z3500⟩,⟨⟨(R Z749 u31 31),Z4162,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u34 (R Z1729 u2 2) 34),Z2513,Z3724⟩,⟨Z967,(R Z1901 u97 97),Z2757,Z3866⟩⟩,⟨⟨⟨Z335,(R Z3981 u23 23),Z335,Z335⟩,Z1260,Z2093,(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,Z1464,Z2285,Z3579⟩,⟨(R u32 Z783 32),Z1778,Z2623,Z3764⟩,⟨(R u82 Z1008 82),Z1958,Z2871,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3908,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1032,(R Z1979 u55 55),(R Z2881 u55 55)⟩,⟨⟨Z344,Z3986,Z344,Z344⟩,Z1277,Z2102,(R u63 Z3270 63)⟩,⟨⟨Z622,Z4099,Z622,Z622⟩,(R (R Z1473 u31 31) u61 61),(R Z2302 u61 61),Z3596⟩,⟨(R u32 Z789 32),Z1790,(R (R Z2642 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3928 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),Z2014,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4012,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1322 82),(R u34 Z2137 34),Z3335⟩,⟨⟨Z653,Z4121,Z653,Z653⟩,(R Z1525 u62 62),(R Z2355 u62 62),Z3642⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),Z2679,Z3810⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3947,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1182,Z2044,(R Z2991 u62 62)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4034,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u95 Z1372 95),(R Z2195 u59 59),Z3463⟩,⟨⟨(R Z719 u110 110),Z4143,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u32 Z1623 32),Z2458,Z3690⟩,⟨Z926,Z1881,(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3967,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1235,Z2067,(R Z3096 u59 59)⟩,⟨⟨Z551,Z4056,Z551,Z551⟩,(R u32 Z1412 32),Z2233,Z3524⟩,⟨(R u95 Z758 95),Z1746,(R u34 (R u18 Z2551 18) 34),Z3739⟩,⟨(R u18 Z973 18),(R u34 Z1911 34),Z2782,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3913,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1053,(R Z1984 u55 55),Z2898⟩,⟨⟨Z348,Z3996,Z348,Z348⟩,Z1288,(R Z2111 u97 97),(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z630,Z4106,Z630,Z630⟩,Z1478,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3615⟩,⟨(R u32 Z794 32),(R Z1795 u97 97),(R (R Z2646 u119 119) u123 123),Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3932 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),Z2020,Z2947⟩,⟨⟨(R u65 Z440 65),(R Z4018 u23 23),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1331 82),(R (R Z2166 u108 108) u110 110),Z3384⟩,⟨⟨Z660,Z4127,Z660,Z660⟩,(R u126 Z1545 126),(R u63 Z2392 63),Z3654⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z2690,Z3823⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3952,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u32 Z1199 32),Z2051,(R u126 Z2997 126)⟩,⟨⟨Z517,Z4040,Z517,Z517⟩,(R u95 Z1379 95),(R (R Z2218 u108 108) u111 111),Z3488⟩,⟨⟨Z724,Z4153,Z724,Z724⟩,(R u32 (R Z1631 u31 31) 32),(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3704⟩,⟨Z950,Z1888,(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨Z309,Z3972,Z309,Z309⟩,Z1242,Z2077,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z558,Z4061,Z558,Z558⟩,(R (R Z1441 u76 76) u96 96),Z2241,Z3560⟩,⟨(R Z772 u111 111),Z1763,Z2594,Z3749⟩,⟨(R u18 Z983 18),(R u98 Z1932 98),Z2789,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3918 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1074,Z1997,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,(R u18 Z1299 18),Z2117,Z3321⟩,⟨⟨Z634,Z4111,Z634,Z634⟩,Z1490,Z2330,Z3619⟩,⟨Z807,(R u34 Z1801 34),Z2655,Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3937 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u95 Z1157 95),Z2029,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),(R Z4024 u23 23),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,Z2174,Z3424⟩,⟨⟨Z667,Z4131,Z667,Z667⟩,(R u127 (R u95 Z1594 95) 127),(R u63 Z2399 63),Z3670⟩,⟨(R u82 Z901 82),Z1866,(R Z2696 u114 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3957,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,Z2055,(R u126 Z3010 126)⟩,⟨⟨Z522,Z4045,Z522,Z522⟩,(R u32 Z1395 32),(R (R Z2222 u111 111) u123 123),Z3495⟩,⟨⟨(R Z745 u31 31),Z4158,(R Z745 u31 31),(R Z745 u31 31)⟩,(R u34 (R u1 Z1669 1) 34),Z2499,Z3719⟩,⟨Z962,Z1898,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z330,Z3977,Z330,Z330⟩,Z1251,Z2088,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z571,Z4081,Z571,Z571⟩,Z1452,Z2276,Z3575⟩,⟨(R u32 Z780 32),Z1769,(R (R Z2616 u55 55) u59 59),Z3761⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),(R u126 Z2799 126),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3922 u23 23) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R (R Z2009 u111 111) u119 119),Z2921⟩,⟨⟨(R u1 Z411 1),Z4008,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1308 18),(R u34 Z2128 34),Z3327⟩,⟨⟨Z643,Z4116,Z643,Z643⟩,(R u32 Z1502 32),Z2338,Z3635⟩,⟨(R (R Z828 u76 76) u96 96),(R u34 Z1812 34),Z2670,Z3805⟩⟩,⟨⟨⟨Z174,Z3942,Z174,Z174⟩,(R u95 Z1166 95),Z2040,Z2968⟩,⟨⟨Z455,(R Z4029 u23 23),Z455,Z455⟩,(R (R Z1363 u31 31) u59 59),Z2185,Z3445⟩,⟨⟨Z700,Z4137,Z700,Z700⟩,(R u127 (R u95 Z1599 95) 127),Z2446,Z3684⟩,⟨(R u82 Z907 82),Z1874,Z2707,Z3835⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3962,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1224,Z2060,Z3091⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,Z1403,Z2228,Z3503⟩,⟨⟨(R Z750 u31 31),Z4163,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u98 Z1735 98),Z2525,Z3726⟩,⟨Z969,(R Z1903 u97 97),Z2769,Z3868⟩⟩,⟨⟨⟨Z336,(R Z3982 u23 23),Z336,Z336⟩,Z1265,Z2094,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z618,Z4091,Z618,Z618⟩,(R Z1468 u31 31),Z2294,Z3589⟩,⟨Z784,Z1779,Z2624,Z3765⟩,⟨(R u82 Z1009 82),Z1959,Z2872,Z3902⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
