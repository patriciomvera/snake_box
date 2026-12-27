import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2076017 : Store4 := (node (node (node (node (node (lf 548871) (lf 1450033) (lf 121510263619740) (lf 3211631)) (node (lf 11745222795) (lf 1414163272303001626) (lf 876647) (lf 95667980976156)) (node (lf 119307817394325) (lf 14564270279) (lf 1711436585126035516) (lf 136351656640566)) (node (lf 811043) (lf 5973385299) (lf 3506487) (lf 136355683172466))) (node (node (lf 9597689991) (lf 133602945163411) (lf 958565) (lf 3506553)) (node (lf 3422724115) (lf 68723570860085) (lf 1666395641519816754) (lf 12214255646)) (node (lf 50031738740763) (lf 6241755211) (lf 3350935) (lf 786496)) (node (lf 100617059360903) (lf 16443482325) (lf 3522881) (lf 100617059360903))) (node (node (lf 1006739467) (lf 31339772796967) (lf 16712016103) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 1441187618913452080) (lf 68727597867093) (lf 524323)) (node (lf 121508719763613) (lf 14027415751) (lf 3490073) (lf 786518)) (node (lf 90068884478223274941366282) (lf 48934106505241) (lf 3277139) (lf 90068884478223274941366282))) (node (node (lf 7453250302387237781643) (lf 66524816023607) (lf 13355929156955920744490) (lf 95667712540696)) (node (lf 47830836371475) (lf 56630687899719) (lf 1693419988130267192) (lf 11677769774)) (node (lf 18144022437905) (lf 1712329) (lf 3309861) (lf 15704342624)) (node (lf 3288719403) (lf 1558295504352788506) (lf 3375457) (lf 3288719403)))) (node (node (node (lf 1204363) (lf 11879702673) (lf 1585320401323098144) (lf 3391859)) (node (lf 44533509398543) (lf 103916399648923) (lf 15906709713) (lf 10469531676)) (node (lf 7969822186296669536392) (lf 15638143177) (lf 139104597410012) (lf 12482953274)) (node (lf 1368103) (lf 7852466261) (lf 3391803) (lf 1368103))) (node (node (lf 11208351879) (lf 133053122240658) (lf 7047274535) (lf 3375485)) (node (lf 5570224147) (lf 35738221912093) (lf 134706483716275) (lf 704542)) (node (lf 85772310036618) (lf 5436448781) (lf 3547567) (lf 16241279040)) (node (lf 1450151) (lf 1540279456911474758) (lf 3227973) (lf 1450151))) (node (node (lf 5033287691) (lf 1396146674501730326) (lf 16712016103) (lf 9664380944)) (node (lf 117108525703317) (lf 581699) (lf 112434676557187076642734132) (lf 15435874339)) (node (lf 8117414157133615939724) (lf 14027382927) (lf 3391773) (lf 16241279062)) (node (lf 129205167022219) (lf 66526963769369) (lf 3424599) (lf 129205167022219))) (node (node (lf 1171471) (lf 66524816023577) (lf 129207851638955) (lf 10201096216)) (node (lf 100615582834835) (lf 15503777927) (lf 136905641238745) (lf 136351119769646)) (node (lf 53328528793617) (lf 14027399313) (lf 3244331) (lf 15435874405)) (node (lf 3154468903) (lf 68725987057755) (lf 3514795) (lf 3154468903)))) (node (node (node (lf 2617319431) (lf 1466419) (lf 106993846205060452603936802) (lf 3178869)) (node (lf 82209907429036952849055752) (lf 103366643826842) (lf 15839592656) (lf 10469810204)) (node (lf 17044376608779) (lf 58829979607051) (lf 3162371) (lf 126456320278586)) (node (lf 10847144907794593103878) (lf 7852433429) (lf 3522875) (lf 10847144907794593103878))) (node (node (lf 13356032135) (lf 7852171315) (lf 128108608643271) (lf 3506557)) (node (lf 10403094675) (lf 68723570745373) (lf 134156727894194) (lf 15435874334)) (node (lf 51131384569883) (lf 15906480331) (lf 3211535) (lf 737347)) (node (lf 1515697) (lf 1777753) (lf 3162439) (lf 1515697))) (node (node (lf 11476770955) (lf 101167352135846) (lf 16712016073) (lf 126453501706256)) (node (lf 17044108140563) (lf 696387) (lf 139104933028053) (lf 16912449571)) (node (lf 1288047087694594070) (lf 1630351) (lf 3440927) (lf 827482)) (node (lf 3288703019) (lf 119311240331416) (lf 3359067) (lf 3288703019))) (node (node (lf 25840603750411) (lf 136901614297241) (lf 129207784521898) (lf 10201374744)) (node (lf 100065759912070) (lf 7047028807) (lf 136905573990584) (lf 12214362166)) (node (lf 53330676293657) (lf 50033618214931) (lf 3457327) (lf 16912449637)) (node (lf 97318524510375) (lf 53332555767837) (lf 3342691) (lf 97318524510375)))) (node (node (node (lf 4764852231) (lf 92487031301390908245950482) (lf 16242262243) (lf 3375481)) (node (lf 7674638256168252850312) (lf 35738222026805) (lf 15570960560) (lf 136349911810076)) (node (lf 32437673615379) (lf 15772246155) (lf 3260675) (lf 138550948364346)) (node (lf 15503581351) (lf 14295916693) (lf 3375425) (lf 15503581351))) (node (node (lf 84122371432583) (lf 4094074901) (lf 127558852591782) (lf 85771570872336)) (node (lf 14161207443) (lf 16912982172) (lf 68727597867123) (lf 16912449566)) (node (lf 103914654638235) (lf 14027432077) (lf 3178773) (lf 16241279043)) (node (lf 1908873) (lf 53332287348809) (lf 3342667) (lf 1908873))) (node (node (lf 13624270987) (lf 1515577) (lf 7315742763) (lf 138548129792016)) (node (lf 47830836387863) (lf 1745097) (lf 138554908754132) (lf 11677491246)) (node (lf 1318945) (lf 53331750363153) (lf 3178789) (lf 16643981402)) (node (lf 7315267629) (lf 1558296054712647754) (lf 3539291) (lf 7315267629))) (node (node (lf 9731956875) (lf 33539064487979) (lf 15906726093) (lf 136349643374616)) (node (lf 84628054252200188107210760) (lf 7047159881) (lf 68727329235005) (lf 12214640694)) (node (lf 10805772432) (lf 102158438020455122562727954) (lf 3309875) (lf 138553901154406)) (node (lf 96768768688294) (lf 105181121517887267174711324) (lf 3309929) (lf 96768768688294))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737416622125) (lf 138553297895580) (lf 3285391)) (node (lf 11745222791) (lf 1414163272302936090) (lf 876591) (lf 100066027552796)) (node (lf 119309428072601) (lf 15638012103) (lf 139104664527069) (lf 138550679928886)) (node (lf 434221) (lf 6241820755) (lf 3522871) (lf 138554706460786))) (node (node (lf 10134560903) (lf 133603213598867) (lf 1892455) (lf 3539321)) (node (lf 5570207763) (lf 68723570860077) (lf 1666395641519685682) (lf 12482723870)) (node (lf 85232590957988797898440714) (lf 7315497035) (lf 3449251) (lf 827456)) (node (lf 127005875364007) (lf 16443416725) (lf 3547567) (lf 127005875364007))) (node (node (lf 1812045835) (lf 31339772796951) (lf 15638257865) (lf 102264245534736)) (node (lf 10182981059645284720658) (lf 1441187618913452064) (lf 68727597867061) (lf 704547)) (node (lf 6936696433977169445004) (lf 1712331) (lf 3522841) (lf 827478)) (node (lf 102816082649227) (lf 66526426882073) (lf 3342675) (lf 102816082649227))) (node (node (lf 86321394720907) (lf 66524279136281) (lf 130307900334283) (lf 100065759117336)) (node (lf 30238650327047) (lf 56630687883271) (lf 1693419988130136120) (lf 126455514972206)) (node (lf 35736342749209) (lf 14027399313) (lf 3326245) (lf 16241279072)) (node (lf 26941189316623) (lf 1810525) (lf 3408225) (lf 26941189316623)))) (node (node (node (lf 9799024774) (lf 1450159) (lf 1585320401323032608) (lf 3424627)) (node (lf 82208726765350394861289480) (lf 103916399583387) (lf 15906709681) (lf 10469687324)) (node (lf 7969822190145161576584) (lf 15638012041) (lf 139104597409980) (lf 12482986042)) (node (lf 30239724199943) (lf 5973385237) (lf 3440955) (lf 30239724199943))) (node (node (lf 13355835527) (lf 133053390676114) (lf 6913024071) (lf 3391869)) (node (lf 3422773267) (lf 68723839311917) (lf 134706483585203) (lf 737310)) (node (lf 102264984453258) (lf 7315628109) (lf 3178761) (lf 16643981376)) (node (lf 1515687) (lf 1540279456911474710) (lf 3260741) (lf 1515687))) (node (node (lf 5033385995) (lf 1396146124410372118) (lf 16712016073) (lf 9664413712)) (node (lf 116558434312338) (lf 614467) (lf 139104933028083) (lf 15704342563)) (node (lf 8117414155484147122316) (lf 1712271) (lf 3490077) (lf 16643981398)) (node (lf 102266259726474) (lf 136903762026649) (lf 3473751) (lf 102266259726474))) (node (node (lf 17043571204107) (lf 11511308765289750364184) (lf 129758144512202) (lf 10201251864)) (node (lf 100615582834823) (lf 126457260597382) (lf 136905641107641) (lf 138550143057966)) (node (lf 53330676293663) (lf 1728595) (lf 3309867) (lf 15704342629)) (node (lf 3154468879) (lf 53332555816989) (lf 3539297) (lf 3154468879)))) (node (node (node (lf 4764803079) (lf 63225878470707) (lf 133606435250403) (lf 3309941)) (node (lf 6493974569610265067656) (lf 103366643761306) (lf 15839592624) (lf 126454307012636)) (node (lf 32437673631771) (lf 12175328511995280900106) (lf 3187075) (lf 128655343566906)) (node (lf 10847144912192639614982) (lf 14564368595) (lf 3277117) (lf 10847144912192639614982))) (node (node (lf 7305658333200028598407) (lf 4094107701) (lf 128108608643239) (lf 3539325)) (node (lf 12013707411) (lf 95509714816837451367415836) (lf 134156727763122) (lf 15704342558)) (node (lf 85837127663781805736280084) (lf 13758980237) (lf 3244303) (lf 786499)) (node (lf 1908913) (lf 53332287348821) (lf 3211591) (lf 1908913))) (node (node (lf 13624254603) (lf 101167352135830) (lf 1925227) (lf 128652524994576)) (node (lf 47830433718291) (lf 630857) (lf 1135043461982863572) (lf 100067235512366)) (node (lf 1288047087694594062) (lf 114362766901390) (lf 3473695) (lf 15435874394)) (node (lf 4094009387) (lf 51133398278219) (lf 3391835) (lf 4094009387))) (node (node (lf 25840603750407) (lf 16711622809) (lf 1941613) (lf 126454038577176)) (node (lf 100065692762246) (lf 5973352521) (lf 136904768684216) (lf 12214517814)) (node (lf 53330676293649) (lf 63227757748243) (lf 3522863) (lf 128658296356966)) (node (lf 97318524510351) (lf 68725987057741) (lf 3457383) (lf 97318524510351)))) (node (node (node (lf 2617434119) (lf 92487031319405306755432466) (lf 827491) (lf 3408249)) (node (lf 1204243) (lf 35738222026797) (lf 1990771) (lf 138548935098396)) (node (lf 50029859659795) (lf 128656552321162) (lf 3285391) (lf 548928)) (node (lf 12282290311) (lf 14832836821) (lf 3408193) (lf 12282290311))) (node (node (lf 10268778631) (lf 7852236853) (lf 127008761233574) (lf 9663922192)) (node (lf 12013756563) (lf 35738222010417) (lf 66528306159701) (lf 11677319203)) (node (lf 121506840682651) (lf 15906611405) (lf 3277077) (lf 16643981379)) (node (lf 1044936280432230536) (lf 66526963769431) (lf 3211601) (lf 1044936280432230536))) (node (node (lf 11476885643) (lf 35737953558581) (lf 7181459531) (lf 85772107743256)) (node (lf 47830433718279) (lf 1745101) (lf 138555110105300) (lf 11677646894)) (node (lf 18144022470681) (lf 1513254010118275088) (lf 3195173) (lf 16912449626)) (node (lf 4094009357) (lf 12765561280206010400794) (lf 3244381) (lf 4094009357))) (node (node (lf 96216999387271) (lf 33539064487963) (lf 139104127639757) (lf 138548666662936)) (node (lf 84628054252200188107194376) (lf 5973286921) (lf 1711436585663037532) (lf 126456051843126)) (node (lf 319523) (lf 133604958691475) (lf 3359031) (lf 133056611369066)) (node (lf 96768768688270) (lf 139103053717661) (lf 3457387) (lf 96768768688270))))) (node (node (node (node (lf 1138823) (lf 35737416622097) (lf 138553297830044) (lf 3482023)) (node (lf 1187857) (lf 1414162721943142426) (lf 843823) (lf 102265050841116)) (node (lf 6789122479188201341064) (lf 14564335817) (lf 139104664527037) (lf 12482773050)) (node (lf 827437) (lf 7852433491) (lf 3211577) (lf 138555109113976))) (node (node (lf 11208302727) (lf 102266796662930) (lf 7047274595) (lf 3187075)) (node (lf 1812127763) (lf 68723570860061) (lf 1666395090623021106) (lf 524318)) (node (lf 102814874558611) (lf 6241787981) (lf 3482023) (lf 15435874368)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 3178821) (lf 127005338427527))) (node (node (lf 1812062219) (lf 1396146674501828646) (lf 1908967) (lf 9664200720)) (node (lf 10182981059645553156114) (lf 1441187618913386528) (lf 112434528969722038816768052) (lf 737315)) (node (lf 8117288054694580748428) (lf 14027415695) (lf 3244315) (lf 15435874390)) (node (lf 129205167055019) (lf 66526963769429) (lf 3359063) (lf 129205167055019))) (node (node (lf 112710479093899) (lf 35737953542169) (lf 130307900334251) (lf 102264782405656)) (node (lf 47830836371463) (lf 12027736542807803314182) (lf 1693419987324829752) (lf 128654538260526)) (node (lf 53328528793625) (lf 1712273) (lf 3162407) (lf 16643981408)) (node (lf 3288719399) (lf 53332555817045) (lf 3440993) (lf 3288719399)))) (node (node (node (lf 1105927) (lf 11879702673) (lf 1585320401054597152) (lf 3506547)) (node (lf 82209907429036952849072140) (lf 102816351084699) (lf 15906513073) (lf 10469720092)) (node (lf 1269787) (lf 1663051) (lf 139104597278908) (lf 12483035194)) (node (lf 56628540203047) (lf 7852499029) (lf 3473723) (lf 56628540203047))) (node (node (lf 11208417415) (lf 3825639475) (lf 6912794663) (lf 3416479)) (node (lf 5570256915) (lf 68723839311901) (lf 133605898215603) (lf 786462)) (node (lf 1286173) (lf 6241755149) (lf 3260681) (lf 16912449600)) (node (lf 1368201) (lf 1540279456911376406) (lf 3293509) (lf 1368201))) (node (node (lf 5033517067) (lf 101717107957911) (lf 2040041) (lf 9664462864)) (node (lf 116558702747794) (lf 680003) (lf 136905641320661) (lf 16241279011)) (node (lf 8117414157133615890572) (lf 1663175) (lf 3359007) (lf 16912449622)) (node (lf 128654538793098) (lf 136903761928345) (lf 3490135) (lf 128654538793098))) (node (node (lf 17043571204103) (lf 12416639129) (lf 129758144512170) (lf 10201284632)) (node (lf 83573018345606) (lf 1646665) (lf 136905574121688) (lf 102266795671606)) (node (lf 35736342732817) (lf 50033618231379) (lf 3326251) (lf 16241279077)) (node (lf 3154436111) (lf 68725718605853) (lf 3162467) (lf 3154436111)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 15705358563) (lf 3342709)) (node (lf 7674566190327676371080) (lf 102816283967642) (lf 129757943038128) (lf 128653330300956)) (node (lf 50029859676187) (lf 15772262603) (lf 3195139) (lf 133053390143546)) (node (lf 12282355879) (lf 14832804051) (lf 3309885) (lf 12282355879))) (node (node (lf 1188989885118226438) (lf 3825639445) (lf 127558852821190) (lf 3383707)) (node (lf 10403111059) (lf 139100906021021) (lf 133605831098546) (lf 16241279006)) (node (lf 85837127663781805736280076) (lf 14832771277) (lf 3375377) (lf 15435874371)) (node (lf 1515657) (lf 66526426882133) (lf 3342663) (lf 1515657))) (node (node (lf 10403045515) (lf 101167352037526) (lf 7315742819) (lf 133050571571216)) (node (lf 17044108140551) (lf 11953940565911115726914) (lf 138555110105330) (lf 102266258800686)) (node (lf 1288047087694561294) (lf 1712209) (lf 3490079) (lf 15704342618)) (node (lf 4094042157) (lf 51133398278171) (lf 3440987) (lf 4094042157))) (node (node (lf 9961448974183116652550) (lf 136351858475160) (lf 13429720636300764741676) (lf 128653061865496)) (node (lf 1253401) (lf 7047094345) (lf 1121530463204868280) (lf 12214550582)) (node (lf 88521223381137) (lf 102157552558725185994768402) (lf 3162419) (lf 133056342933606)) (node (lf 97318524477583) (lf 53332555702301) (lf 3178857) (lf 97318524477583)))) (node (node (node (lf 4764917767) (lf 102816619585683) (lf 860261) (lf 3424633)) (node (lf 1543675923) (lf 35738222026781) (lf 64329148424243) (lf 286750)) (node (lf 32437673615371) (lf 1679437) (lf 3293443) (lf 704576)) (node (lf 15503646887) (lf 16443449557) (lf 3440961) (lf 15503646887))) (node (node (lf 10268844169) (lf 7852171285) (lf 1908841) (lf 9663963152)) (node (lf 14161240211) (lf 35738221944865) (lf 68727329415253) (lf 12214255651)) (node (lf 103914386186381) (lf 14832738445) (lf 3375385) (lf 16912449603)) (node (lf 1400875) (lf 53332287348761) (lf 3244369) (lf 1400875))) (node (node (lf 13624369291) (lf 66524279136309) (lf 7181459499) (lf 10200793112)) (node (lf 47832447000599) (lf 14228750536) (lf 2039929) (lf 11677679662)) (node (lf 35736342749213) (lf 1712333) (lf 3227941) (lf 827488)) (node (lf 7315365933) (lf 1558296054712647706) (lf 3342685) (lf 7315365933))) (node (node (lf 9731956871) (lf 11584825526706189451290) (lf 16980484301) (lf 10469228572)) (node (lf 119307280507029) (lf 7047028745) (lf 1711436585663037500) (lf 128655075131446)) (node (lf 352291) (lf 14228807826) (lf 3408183) (lf 136355146301546)) (node (lf 96768768655502) (lf 139103053652125) (lf 3244397) (lf 96768768655502))))) (node (node (node (node (lf 1204359) (lf 35737416605713) (lf 1585320401323098192) (lf 3359091)) (node (lf 44531361898509) (lf 103916399648939) (lf 201217742258222) (lf 10469507100)) (node (lf 7969822190145161576596) (lf 15638077641) (lf 139104127525053) (lf 12482797626)) (node (lf 1315106070263595042) (lf 6241853525) (lf 3359035) (lf 1315106070263595042))) (node (node (lf 10134610055) (lf 133053390700723) (lf 7047274567) (lf 3219847)) (node (lf 3422740499) (lf 68723839311925) (lf 134706483716307) (lf 548894)) (node (lf 102814874558603) (lf 7315529805) (lf 3514795) (lf 15704342592)) (node (lf 127005875298439) (lf 48934106587159) (lf 3195205) (lf 127005875298439))) (node (node (lf 2885804043) (lf 1396146674501828630) (lf 136904835915977) (lf 9664225296)) (node (lf 86321931657363) (lf 1441187618644951072) (lf 112434676543674628493180980) (lf 786467)) (node (lf 8117414157133615939732) (lf 1712327) (lf 3326235) (lf 15704342614)) (node (lf 129204361715851) (lf 66526963769417) (lf 3408215) (lf 129204361715851))) (node (node (lf 112159850864778) (lf 66524816023605) (lf 130307900137643) (lf 10201071640)) (node (lf 47832447049751) (lf 15503794375) (lf 13872496542763149099064) (lf 133052584837166)) (node (lf 35736342749201) (lf 14027432081) (lf 3309863) (lf 16912449632)) (node (lf 3288719375) (lf 53332555817037) (lf 3490145) (lf 3288719375)))) (node (node (node (lf 1006706695) (lf 1450129) (lf 1859683) (lf 3539315)) (node (lf 82209907429036952849072136) (lf 103366643826858) (lf 15638077617) (lf 10469769244)) (node (lf 17044376608787) (lf 50032947060747) (lf 139104060407996) (lf 12483076154)) (node (lf 10846928735012479320070) (lf 6241820693) (lf 3506491) (lf 10846928735012479320070))) (node (node (lf 13355901063) (lf 4094074931) (lf 13208337187768711561254) (lf 3441021)) (node (lf 5570453523) (lf 68723570810909) (lf 134156727894226) (lf 827422)) (node (lf 33537319477275) (lf 14832738507) (lf 3293449) (lf 704579)) (node (lf 1908903) (lf 1540278906820018198) (lf 3342661) (lf 1908903))) (node (node (lf 10403029131) (lf 100617327796375) (lf 1908937) (lf 9664503824)) (node (lf 1237015) (lf 811075) (lf 139104664576213) (lf 16643981347)) (node (lf 17044242358287) (lf 1663119) (lf 3408159) (lf 786522)) (node (lf 128655344099466) (lf 136354006204616) (lf 3539287) (lf 128655344099466))) (node (node (lf 25840603766799) (lf 16711622839) (lf 129758144315562) (lf 10201333784)) (node (lf 100065759912082) (lf 5436416071) (lf 136905574121656) (lf 12214337590)) (node (lf 53330676293661) (lf 63228026216531) (lf 3440943) (lf 16643981413)) (node (lf 11142049619144025096206) (lf 68725987057749) (lf 3195235) (lf 11142049619144025096206)))) (node (node (node (lf 2617368583) (lf 92484965266054652776169490) (lf 16242229475) (lf 3252619)) (node (lf 7674638256168252850316) (lf 1548349) (lf 15839396016) (lf 133051376877596)) (node (lf 50031738724379) (lf 129206375243915) (lf 3227907) (lf 136351925076026)) (node (lf 11745419399) (lf 16443416787) (lf 3350935) (lf 11745419399))) (node (node (lf 1188989885655097350) (lf 7852204085) (lf 127558852821158) (lf 83572547584016)) (node (lf 12013723795) (lf 16912982202) (lf 2007157) (lf 16643981342)) (node (lf 88521223397525) (lf 15906513101) (lf 3457297) (lf 15704342595)) (node (lf 1908921) (lf 48934106603545) (lf 3162443) (lf 1908921))) (node (node (lf 11476787339) (lf 100617260679318) (lf 7315742795) (lf 136349106503696)) (node (lf 30238650343447) (lf 1679561) (lf 136355885498580) (lf 11677466670)) (node (lf 1288046537603203086) (lf 53331750395921) (lf 3522847) (lf 16241279066)) (node (lf 3288702989) (lf 51133398212635) (lf 3490139) (lf 3288702989))) (node (node (lf 96216999387275) (lf 1531963) (lf 16980484331) (lf 133051108442136)) (node (lf 84628054252200188107210772) (lf 5436416009) (lf 2072701) (lf 12214599734)) (node (lf 10805805200) (lf 102158438002440724053245970) (lf 3277107) (lf 136354877866086)) (node (lf 792729753094504590) (lf 68725987057693) (lf 3211625) (lf 792729753094504590)))) (node (node (node (lf 4765048839) (lf 133603213631667) (lf 893029) (lf 3449251)) (node (lf 1812111379) (lf 68723839311931) (lf 1666395641519816786) (lf 11677319198)) (node (lf 50029859659787) (lf 5436448843) (lf 3326211) (lf 737344)) (node (lf 15503515783) (lf 14564368533) (lf 3506497) (lf 15503515783))) (node (node (lf 1138699) (lf 1499191) (lf 1621353597059760200) (lf 95667175669776)) (node (lf 14161436819) (lf 35737953509409) (lf 68727329415221) (lf 12482723875)) (node (lf 121506840682645) (lf 15906480269) (lf 3424537) (lf 737366)) (node (lf 58827831894059) (lf 66526426882121) (lf 3162451) (lf 58827831894059))) (node (node (lf 13624500363) (lf 35737953558553) (lf 7181262891) (lf 10200834072)) (node (lf 30238650327059) (lf 1630279) (lf 1693419988130267224) (lf 11677728814)) (node (lf 53328528793629) (lf 14027432081) (lf 3260709) (lf 15435874400)) (node (lf 1433647) (lf 1558296054712582170) (lf 3318163) (lf 1433647))) (node (node (lf 11745239183) (lf 1414163272303001642) (lf 138554371817676) (lf 10469269532)) (node (lf 119307817394327) (lf 14027399367) (lf 1711436585662906428) (lf 133053121708086)) (node (lf 417827) (lf 16242073746) (lf 3424567) (lf 138554169589866)) (node (lf 96218677297294) (lf 138553297895628) (lf 3309933) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15323c3c30505b9 0x1e2e2cc87898c6a 0x187c2b7478d82a2 0x1e3e09081508adf) (w 0x1d6435b871702d6 0x168629485a08f23 0x155416385270b3d 0x1e5608682908f27)) (q (w 0x16743cbc61f0c39 0x1e6e16384e10f33 0x10d23cec1210e19 0x187c2f2479f8826) (w 0x10343d1c61d0f43 0x5ac20647a589c6 0x1ea63c485e08f4f 0x17823d5c6350c31))) (q (q (w 0x18d42c347ad8c6a 0x16b42ef85608b0f 0x1ec616a87af830e 0x17ca3d9c1730819) (w 0x6ac12945f38a4a 0x88400547b584ae 0x1eae3d5857a8f6f 0xd8e1af836305b9)) (q (w 0x54c3dcc5290aad 0x7140ff47bb8242 0x1efe10f82528f7b 0x1f0607581a104a9) (w 0x1e3a3e1c4a708d5 0x1f1e0b587c581ce 0x1f2634f81c50d45 0x94a3e5c0e904a5)))) (q (q (q (w 0x4840a947cd819e 0x19323e8c16b0f9f 0x2a3e9c16b02ce 0x18942ba47d58446) (w 0x61c10c85590aeb 0x1f6613082448faf 0x13f23edc29f0581 0xb72150c4c30542)) (q (w 0x16423747dd86ba 0xa5c3ca405983f6 0x59406b81548f2b 0x1f862c385988fbf) (w 0x11dc24847e384fe 0x1f9e0d184368fcb 0x1b5c37787250882 0x1fae23b846a8fd3))) (q (q (w 0x1fb6162878b02a9 0x1fbe315862d0bc5 0x179a3f8c2b50521 0x1fd62cf87f38bd2) (w 0x148c2bf47f78816 0x1fe63d4840a8a47 0x1fee315862d0b35 0x49c00547fd858a)) (q (w 0x18d42e847ff824a 0x163a400c5e10ba3 0x18b42c448038a4e 0x175a402c54f0b13) (w 0xad43b348039006 0x1ffc38548078e1a 0x202e2e886289013 0xb12406c7f70589))))) (q (q (q (q (w 0x14942b8480f8fea 0x15c631a857a8a4b 0x1662408c79909c5 0x205612488138ae2) (w 0x160240bc2110501 0x155412488198a4e 0x207630f85c89037 0x20861d6881f8aa2)) (q (w 0x1864411c6350b89 0x209e2918550904b 0x1d2a2b9c5290ae5 0x20a638e86f304c2) (w 0x1c02415c1a304ad 0x20b637b86f30776 0x18aa417c8230bc1 0x149c2aa48318c5a))) (q (q (w 0x1c8413087648a4f 0x146c2bb48338dee 0xb5228dc55f0436 0x121421f48358b4a) (w 0x61c2908562906f 0xb5411a87ae8a43 0x70c04081fe846b 0x1ebe2e283ac8ac7)) (q (w 0x13ca41cc4cb09e1 0x16c147483b835e 0x70c005483d8522 0x11ba420c6df107f) (w 0x16242be4843838a 0x211e26584b0908b 0x174a424c41308d9 0x21362e3884b8c5a)))) (q (q (q (w 0x104c25a484f87ba 0x214e220877890a3 0x13b242ac36f07b9 0x11043a248578996) (w 0x664222843890b3 0x15be2b7857e90b7 0x1a7c36d882102a9 0x21760d184388aff)) (q (w 0x1d4a42fc1a303fd 0x1a6a430c77506de 0x1a4a431c29f053a 0x1c52432c711053a) (w 0x2a433c697053a 0x5522b1c6a30ac6 0x4543a747938f26 0x70c0fd48698d1e))) (q (q (w 0x6bc24c486b8102 0x3a410e825290db 0xc14184849890df 0x1b6c1dd86e890e3) (w 0x1b7c241876090e7 0x1d9c1f6874e90eb 0x81416348778d1e 0x182e30f860a90f3)) (q (w 0x124a303c6350c0d 0xcdc23f487b88e6 0x6dc43ec4990926 0x22063fd82c290ff) (w 0x18b42be488389fe 0x20c430d457d8c12 0x221e2cc82c2910b 0x912444c7e10501)))))) (q (q (q (q (q (w 0x1894288456f8ade 0x61c00185591117 0x223e21e84e0911b 0x138a25dc4bb09c5) (w 0x12e435b48918792 0x225614b82909127 0x125a304c62d0c11 0x224c35c48978402)) (q (w 0x144c28880029127 0x9243d584e48a27 0x226e0e781fe9133 0xa442cc82970585) (w 0x97c1308678913b 0x1f863f08282913f 0x228636982610dad 0xa12451c36105b9))) (q (q (w 0x14a42c848a58426 0x164625c84fe8a53 0x13ea448c2631121 0x98416348a787ee) (w 0x22ae23b846c9153 0x1432456c1c503f5 0x1422457c4b7052e 0x98435248b188ee)) (q (w 0x22d640982469167 0x22de1f184b70a19 0x17ea422c84504fd 0x6a40fd45fb8c0a) (w 0x22ee22184909173 0x143a45ec4730921 0x18942df48bf8742 0x12dc27145bf8b4a)))) (q (q (q (w 0x16de31285b69183 0x922461c43d09c9 0x98c39548c58312 0x23261738434918f) (w 0x232e24881b3092d 0x225a466c30105b9 0xe5416e48cf88e6 0x234e26c84ec91a3)) (q (w 0x12e446ac3c309c5 0xc44585a491af 0x87c12b488b85aa 0x236e10f829491b3) (w 0x102246ec39d0a11 0xb6c20248df901e 0x87c3da44038806 0x23861d084ae880b))) (q (q (w 0x238e27681b709e1 0x2396369806f0c81 0x61a473c50d0dd5 0x207c1d5451b8a36) (w 0x23ae3d4840891d3 0x3640a848ed82a2 0x23c6152828291df 0x153a479c21f0969)) (q (w 0x20140a948f58c5a 0x23de14f81670502 0xa0a47cc413095d 0x209c0aa48fb900a) (w 0xab416148fd848e 0x204640882c291ff 0x137a480c33b08fd 0x10d4257843d096e))))) (q (q (q (q (w 0x241622084989207 0x241e1d6882f0819 0xd6a2e9c8f50ba5 0x14442dd800300da) (w 0x16942d386250c4e 0x144618f804905aa 0x16961b8836d1115 0x1394100843d0931)) (q (w 0x242613488f5858e 0x542485c7a90819 0xef4410490d8226 0xf7a487c8ef01b2) (w 0x22e40ff491187d2 0xf7440084089173 0x147c2cb85b89227 0x1b5248ac0030626))) (q (q (w 0x87c2584917843e 0x246e18c84709233 0x724112491d8826 0x24209891d096a) (w 0x247e0b586d6923b 0x1b5240cc8190b99 0x84412349218522 0x209e41382469247)) (q (w 0x11dc375492582a2 0x17243d08408924f 0x1e8603483528b93 0x1b6c483857f06aa) (w 0x1ee4477457f8dbe 0x1a0420681150bd6 0x1841a9806306aa 0x59436e86db00f2)))) (q (q (q (w 0x92a494c69f0dbe 0x17a42c0892b885a 0x24be07385e7125b 0x249e20483e9124d) (w 0x19840b2857f125e 0x84447183b10796 0x1b7437184cd0966 0x1b6c34f80e70dbe)) (q (w 0x1e41b283529263 0xeac40f81549267 0xd4c2d28069126b 0x1b5249bc35506ae) (w 0x12d43c78465052a 0x24bc2d182110aae 0x18fc49b840d0bd6 0x15fc17082e31266))) (q (q (w 0xfc37086bb0db2 0x39c36f86dd0dc6 0x21cc48f86db0d3e 0xbac36f869f1262) (w 0x1032498c91d0da6 0x19840b2890f125e 0x84447183b10796 0x24e637184cd0966)) (q (w 0x247c485c90b02a1 0x39c36f893910e6 0xd4c1aa86db0d3e 0x43448e86d305d6) (w 0x54248ec93100aa 0x24c607388219042 0x236a49cc1650d3d 0x111421b493b8392))))))) (q (q (q (q (q (q (w 0x104c49fc19d127b 0xb8417189369283 0x243c485863f05c3 0x198406c892902ca) (w 0x119447183b10796 0x1aec36c84cd095e 0x1b74371803f0dc2 0xa12171c6df0d3e)) (q (w 0x140410c82a30382 0x17a42c786310542 0x1bac1f484090bce 0x177c2b5857908ee) (w 0x39407080030a3a 0x11cc22986bb0db2 0xb8448549298242 0x24cc31f89290afe))) (q (q (w 0xfc37086bb0db2 0x1a7c09086df0dc6 0x21cc48f82e18dba 0x1b7c09082e30dd2) (w 0x8fc24d86dd0d3e 0xbac49d86d50db6 0x242a171c91d1282 0xf2c330893901b2)) (q (w 0x43426688e30762 0xb8436a457f8d3e 0x13ec25b84b3043e 0x17a4375863107d2) (w 0x126c20685e708ee 0x1b7c36e823f08e6 0x1ba4439891f06aa 0x1a7c36f83550afe)))) (q (q (q (w 0xb8c02a86db06a6 0xc6448e894105d6 0x243c496855485c3 0x1a7c090816511de) (w 0x37436f86e30422 0x12cc47183cb0cc2 0x1b6c26684af0826 0x12cc3ea86d50dba)) (q (w 0xa52171c2e1099a 0x15563ea84b508ca 0x153431a85e1124d 0x21cc48f854d8f1e) (w 0x1b7434f86df01ce 0x155436a857f8db6 0x18b42f184088aab 0x13ec340862b02be))) (q (q (w 0x1b5443983e90ffe 0x15fc36e869f0dbe 0x12dc26786eb08e6 0x2c2aa80bb0966) (w 0x1262171c2e305c2 0xd5412885558352 0x137c2038259087a 0x18b430d85e309c6)) (q (w 0x1b741f484fb0c56 0x1bac36f86e910e6 0x12cc25b84cd099e 0x11cc17186d30442) (w 0x1b52170c2e10016 0x1a02171c69f0a9a 0xfac375854d856a 0x18d43d7491d87d2))))) (q (q (q (q (w 0x239a3d7c5e1125e 0x1024473c3e9123a 0xb8c10f86d30f5e 0x1b7434f80d902ca) (w 0x1b7c33086e30422 0x238c1d883cb0736 0x249e26684b30db6 0x5ac494c2591021)) (q (w 0xa5c0cd86d704a2 0x1194259828f096e 0x24b634f88f3043e 0xeb433080cf020d) (w 0x964213815902ca 0x171c26f84e30812 0x18ac316861b0bc6 0xe8c37583e909f6))) (q (q (w 0x41e25b839d099e 0x186e0cd826d04a9 0xb8c06780d90cc2 0x1b74496891f0d3e) (w 0xf8c47342e38d3e 0x39c3d784088c57 0x844315891f0f5f 0x15fc36a81070966)) (q (w 0x1b7c43982e30da6 0x11cc36d86dd0d3e 0xb52083c6e90dc6 0x249c08342e38b5e) (w 0x67c49e410785c2 0xb8408384130aff 0x10243d6857a820f 0x35c0b282e1848e)))) (q (q (q (w 0x16be3fd85008af7 0x1b5c450816b05c1 0xd54205462b8da6 0x1fee24484ec8f5b) (w 0x241a473c1690f5d 0x1732493c0dd02e2 0x7243ea45cd8bd2 0x17ac2d088fe925b)) (q (w 0x18ae073862a925f 0xa022c1c5a30b05 0x160c1254933854a 0x24e61758352926f) (w 0xb724a1c3b10811 0x41e083894588f2 0x43409781470d01 0x542097c159052e))) (q (q (w 0x1014369494781ce 0x16b42ef86129293 0x9524a5c2d5098e 0xe4c471494d8362) (w 0x41c23c82dd072e 0x33c0738948929f 0x1b5431a85c50756 0x244c20481210bc2)) (q (w 0x247c1f4894f10e6 0x1b741b5869f0dbe 0x41c36d84770dd6 0x10dc0d584f2820f) (w 0x67421b45c58892 0xb524a4c4490c6b 0x247c34f45a98b52 0x2546174843a929f)))))) (q (q (q (q (q (w 0x14224a9c44109d9 0x48414249558996 0x5cc31f49578daa 0x256e25b84fe92b3) (w 0xb524aec12107bd 0x95436945ad8b5a 0x12cc143850a92bf 0x258e1ae88ca92c3)) (q (w 0x1efa4b2c44d0921 0x153436a496784e2 0x258a2a6c121022a 0xb524b1c2dd020e) (w 0xb1436b45bf8b7e 0x175e2f485d692d3 0x87c2ab878f0da9 0x1ebc2f586d30b46))) (q (q (w 0x198406c81650812 0x238c10883b10796 0x12cc37183e90d3e 0x1b7c36d8963099a) (w 0x25541cd88e28aaf 0x133408385570dd6 0x39c123455792c6 0x155e2ab86dc92d7)) (q (w 0x10221d2c0c90749 0x4bc27f492f925e 0x175431784091222 0x255a097c3e90bca) (w 0xfa447386d3043e 0x9f436a462f8422 0x142c4b082970a9a 0x17a42c7862f0dd6)))) (q (q (q (w 0x6f40b4840d0bce 0xd0c1b2846f0c7e 0x1b7c43988cb06aa 0x12cc10886dd0d3e) (w 0x1b6c08385570dc6 0x6a412888a084fb 0x137c12c843d0926 0x12a42f4862109c6)) (q (w 0xd0c203846b0bce 0x1b741f488cb06aa 0x133c37586df10e6 0x155c374827d096e) (w 0x124a13ec10712c6 0xc5416e4557887a 0x18be21e84de8bcf 0x2282473c3550819))) (q (q (w 0x240c27182e90f6e 0x21cc097861f0c3a 0x1ba425784b7096a 0xe8426686eb0dba) (w 0x212402f84cf0746 0x104c235830d095e 0x179c36f827d020e 0x41c13e841308d6)) (q (w 0x9f62208490825f 0x1876129802d04a1 0x702066c0b30199 0x107421f417d82fa) (w 0x10fe21084c68383 0x1322189c2cb0625 0x108426244c78842 0x86e0bf821a898b))))) (q (q (q (q (w 0x85a10cc17f0431 0x5ec0c7421782fe 0x11d620f8474831f 0xdd21bcc2cd06f1) (w 0xb341bb4375859a 0x64e0bd819286ef 0xb920c8c17b0321 0x60420842e58592)) (q (w 0x104620e88368303 0x1f5a264c0eb0c35 0xb2c48a461b82fe 0x169616685a48f6f) (w 0xa3ebc3bd124d 0x147c001451d8a3a 0x145628a80028a3f 0xa28bc5170005))) (q (q (w 0x15640c340038a32 0x15662ad81868a33 0x61a2adc55d030d 0x15840c3455d8abe) (w 0x157e2d382d4830f 0x121a16ac5ab05a9 0x18b42a444878c02 0x14fe30f853e8a93)) (q (w 0x150229bc6050a6d 0x17a42a545418bd2 0x150e2d185428a97 0x16c22b0c6250bd9) (w 0x18942b245a38c4a 0x169e31385ee8acb 0x156228ac6270a29 0x189c2af45598c4e)))) (q (q (q (w 0x145e30b85168abf 0x16a22adc6170ab5 0x180c29645a98c2e 0xe30180028a5b) (w 0xb522aec6030ab9 0x177c29742d58c06 0x14762ef851c8a5f 0x151a2d5c5df0b59)) (q (w 0x165c2b645478b2e 0x147e2cb851e8adb 0x60620d82cf0301 0x16aa20dc165121d) (w 0x1b921dac3bf076a 0x45c49945978902 0x16c628e85788b5b 0x177e27188250755))) (q (q (w 0x61a2f4c4810dc5 0x1e5c27245ed876a 0x180608a89468bdf 0x2382301c47d1195) (w 0xe5c25a4605872a 0x11fc24846178962 0x18962e983e08c3f 0x55407280e10a3d)) (q (w 0x18b615585208c4f 0xb1241bc4cd12a5 0x2fc1be48e18b5e 0x243e14b85009207) (w 0x139248ac2010589 0x80421e82c70f32 0x12ca493c4970922 0x804470493386d6)))))))) (q (q (q (q (q (q (q (w 0x1104248849908e6 0x255e073879291c3 0x177a4b0c5a10585 0x174c1ee45df81ba) (w 0x25b6239849692c7 0x12741ee496f8a02 0xb0a4b8c4ff0b5a 0x1ff427f49738f16)) (q (w 0x25d615a850c8ffb 0x2a4bbc0dd0755 0x8443e649798052 0x177e13185de92f7) (w 0x17e24bec4b7093d 0x3641d5497f8b56 0xb0c45784e29303 0x173c41185a10c32))) (q (q (w 0x11d42d585fe915f 0x7024c2c1dd1307 0x127a4c3c5590bee 0x262e1d489898856) (w 0x1e243cb85991211 0x4340a8498d8aa2 0x264625b84f0931f 0x25c61f6811712e1)) (q (w 0x264e08a83ed07b9 0x11aa4cac4d70a11 0x2564162432f865e 0x124c248820106ce) (w 0x18fc3f987b292b3 0x12444ac83670b3e 0x1b5c222849106aa 0xf8c23e850f052e)))) (q (q (q (w 0x1ece0b788de86cf 0x125c34082010dae 0x142c19a83fd052e 0xdda4acc47d0a12) (w 0xcd445843778b7e 0x143a2dfc4a71196 0x10da48ec3e3123a 0xff416e49978312)) (q (w 0x266e287899987f6 0x267608a854d0d02 0xdac235830d07b1 0x23724cfc12f0826) (w 0x5c416148dd8736 0x13fc0ee84749343 0x17f423a49a389f6 0x17f621e88bc88eb))) (q (q (w 0xf724d2c4df09f6 0x12424d3c10d06d6 0xc1c24949a9888a 0xaac0c34307892e) (w 0x26b616386d69357 0x10fa4d7c41308d5 0x10fe26f84e5046e 0xde24d8c19d04a9)) (q (w 0x26ce1d483ad0152 0x85a4dac1c109bd 0x17dc4da42438486 0x176c1fc49b78abe) (w 0x76416245a98b52 0x10222edc2ab09fa 0x10224dcc4ff0fde 0x26f616189bb8fea))))) (q (q (q (q (w 0x268a4dfc9610bd5 0x94a2ffc5ab0bfe 0x159c0c849a384da 0x10ec18184369383) (w 0x270628e89c08607 0x12423d9c29d0f65 0x1f0c45849c386aa 0x15940c747c388ee)) (q (w 0x27161148294831f 0x1f923fcc7f902a1 0xb1a4e3c3050612 0x49c14949c98b32) (w 0x10d24e6c1c91397 0xa5c27f49cf85be 0xb5c221861e93a3 0x20c43cb89a493a7))) (q (q (w 0x27560c0849e934b 0x1efa4ebc21f04a1 0x80443d47bf84b2 0x168441882c50a02) (w 0xd5420585eb0bc6 0x12dc277487b91c2 0x15a62b4817c91c3 0x142243dc44110f5)) (q (w 0x8ac12b49d988fa 0x27761d884f093b7 0xb724efc47908d5 0x111c21a49e18896) (w 0xf341e582dc888f 0x254c1d088d293c7 0x9644d648d38882 0xe6c19a8786935b)))) (q (q (q (w 0x279614f82c28f0f 0x8a24f3c29f0589 0x27a614782930176 0x27ae0b280d9120d) (w 0x25f24f6c21d04ad 0x9bc279497d8302 0x124c0d884f293df 0x1f924f8c477089a)) (q (w 0xa7c46f49f3887a 0x27de1aa849893eb 0x274a4fcc29f10f5 0x1fd420649d3860a) (w 0x258614b896093f7 0xa424fec0d702a1 0xd5445e49ff843e 0x1784314840709f6))) (q (q (w 0x6c424c440787d2 0x12bc48184b0917b 0x25c615289709207 0x1b9424084410dc5) (w 0x280e23e89e29403 0x1edc2da82d305c9 0x7402580a50a3e 0xeac1d483d907ba)) (q (w 0x20d42db8312814b 0x16de20b846a85a7 0x25f2502c4d105b9 0x108c24389530b4e) (w 0xdbc2f0860712fb 0x1b5c31682c2940f 0x12dc25f84f104b2 0x1b6437085ff05c6)))))) (q (q (q (q (q (w 0x12dc47145ff8d76 0x17fc1938a0989f6 0x25da2ffc4530816 0x4443134977877a) (w 0x741724a0b82a6 0x292506c3ab0752 0x18bc20340a586de 0x178c4d285e4880f)) (q (w 0xf3a4d2c4090c5f 0x283e23b89c711ba 0x262a203c619080d 0x12e420388230c0e) (w 0x169c4ea498b86de 0x262c20384870c0e 0x16da243c36f0972 0x277a2d3c30d0846))) (q (q (w 0x1e8c204498b862a 0x27562af85b28f47 0x5524efc49d048d 0xc342db4a1181ce) (w 0x2942d383d88b6f 0x1744411845306de 0x267e083899e8b4f 0x1312509c22d0c35)) (q (w 0x12ca50ac5ab0c26 0x10e250bc78f122e 0xe2450a4a19887a 0x8ee28084fb0476) (w 0xb7c12c88c50871 0x37426683ad09de 0x286e36d866107a2 0x228a4e8c4b713a1)))) (q (q (q (w 0x112c30f48a386ba 0x1f3a50ec2dd06c2 0x22f42794a1f91d6 0xb72511c4411443) (w 0x289623b89c711ba 0x289e4588395025d 0x255451384150c09 0x254c1ae87fb05ba)) (q (w 0x1fee26584ed0896 0x289e16b82db079d 0x15dc14282a10431 0xf7c001845f08ae) (w 0x1f3c09080e500d6 0x28a64a386d28543 0x1e3c15080a91225 0x1b4a054c7c50242))) (q (q (w 0x110c46442a1922e 0xb7c1d648c98826 0x208c2e880a4922f 0x85a052c4090bc2) (w 0x12fc00184a50aee 0x13ec00e842b01ce 0x20c41d483ab08e6 0x178c41186070b4e)) (q (w 0x46c08f81210bc2 0xdbc4898409014a 0x11cc504421788a6 0x20c41ec830d08d6) (w 0x12fe2f085e30ba2 0x38408f831f0f6d 0x5540a983d901ca 0x17fa504c7890ba2))))) (q (q (q (q (w 0x14422ffc5990c52 0x28241ec83dd0236 0x102c2ff85118ba2 0x1b845118417097e) (w 0x85c1d883b90766 0xdbc22986d90d76 0x1b7437586e70db6 0x105c25f45ff8d3e)) (q (w 0x17fc1aa840b140e 0x1b6422982170762 0x1bac34f86df0d76 0x1b6c36e86e706de) (w 0x1b8c4e783a88bff 0x17842408a011046 0x273e372836f0812 0xec4503c5c50bd1))) (q (q (w 0x17fc3728419139e 0x1b6c36e86e70dbe 0xf6422d849e8bff 0x101c24385d10c0e) (w 0x17fc37488730972 0x1b9c1b786eb0dbe 0x1b7c48f86db0dba 0x23244cf44078d3e)) (q (w 0x17fe45e84ee890f 0x124423984fb096e 0x20c409783610896 0x259c33048c98bc6) (w 0x39c06c86d50da6 0x244c1d58121019e 0x178441188c906d6 0x17124b3c6eb0812)))) (q (q (q (w 0xc8c487499f8826 0x12b416986d50522 0x12fc086811f0242 0x20c41b583d907ba) (w 0x17842f188c90ba2 0x12b622986d90dc2 0x129c25fc98b05b9 0x16644d684f1099a)) (q (w 0xdac24b82010a22 0x2884225812f020e 0xecc256840b06aa 0x114c4b383b10772) (w 0x1bac35d86d90dc2 0x133450b86d2820f 0x19841e88a1b01b2 0x238427d44ad8db6))) (q (q (w 0x12441008473135a 0xf2c50e835d120a 0xe4c25645118dd6 0x16844e9851107a2) (w 0x208c2f585830f72 0x10242f188310bc2 0x1b9424086e31402 0x1a7c36e8407020e)) (q (w 0x2872256c6df0db6 0x20dc288ca2306ba 0x1b9424086e3095a 0x1a7c36e8407020e) (w 0x1442256c6df0db6 0x120427686e3099a 0x12b41d886e51402 0x1b7434f86db020e))))))) (q (q (q (q (q (q (w 0x15a2083c6df080e 0x39402481d30a2e 0x1e3c1ef82850502 0x87c36a87cf0242) (w 0x12cc10887af0da6 0x4bc1b0862f096e 0x1aec36c836b06e2 0x114c2f585290f72)) (q (w 0x17842e884870dc6 0x1efc27244ad8812 0x39c21386d50da6 0xeac1d48121019e) (w 0x121c37184ad1226 0x1e5c2f085d11046 0x1b4a243c4090bca 0x48436a821f0c56))) (q (q (w 0x274425944ad8422 0x48436a84ad0522 0x2a436a4511821a 0x14cc2598075043e) (w 0x39427d8517096e 0x54418884570da6 0x14441ef894702a6 0x1aec36c836b06e2)) (q (w 0x17ac29487b90936 0x178c41885e10ba2 0x87c44a40a98812 0x115c36a86d30a02) (w 0xf64086812101ce 0x1b9405489130756 0x208c2e88831090e 0x21cc20485e10bc6)))) (q (q (q (w 0x1b6c36f81070dd2 0x101c36e86eb0d3e 0x2a634f86df123e 0x41e20485a70bc1) (w 0x181c1ec897d0b6d 0x101e22986e70ba2 0x26b44c58a0509e1 0x11042258201082e)) (q (w 0x102c1aa87e5092e 0x11dc20385990bc2 0x11dc08383b110e6 0x1b9c1b786bb0db2) (w 0x84425241078db6 0x1b541ec829108b6 0x153409085d10c0e 0x102448985e1021a))) (q (q (w 0x121e2d58612880f 0x101c1d88a0710e5 0xdbc08386e50832 0x1b7434f86db0dce) (w 0x8841be812e820f 0x13c412989c711ba 0x1b4c33080cf04e2 0x15344a388ef02a2)) (q (w 0x1b7436d84cb0a16 0x113c3f2440788ee 0x16fc468451186c2 0xf6c186846b0f86) (w 0x1444097899d06d6 0x1a7c20485e10ba2 0x1b7c08384770dba 0x16644d643db8152))))) (q (q (q (q (w 0x125c27887890402 0x21cc3fd84cb080e 0x1a7c23b83db0762 0xf6e36f80a9020e) (w 0x3642bd878f0541 0x24cc1d542a18422 0x278c33080d90542 0x13b4277895904b2)) (q (w 0x178450087b91046 0xa8626584090bd6 0xa841d88a0109d9 0xa1436a42a18996) (w 0xf7c369845f043e 0x101e10884ad128e 0x4342a681211241 0x12cc12c88c088bf))) (q (q (w 0x1b4c067836b04a6 0x117c4a3815107ba 0x14a42e88797080e 0x17ac2f085e50f72) (w 0xa8437488730812 0x1b7c08383db0dca 0x2a436e869f0db6 0x2a636f869f123e)) (q (w 0x26da083c1cb08e1 0x186420684df05ea 0x69c4a842a18bc2 0x101e174843887b7) (w 0xfa436e445f834e 0x12b605486df0dd6 0x10e22b4c2970589 0xc640e5457b8352)))) (q (q (q (w 0x24742d3c46b08da 0x16fe20b85b788ee 0x184e41a85a31419 0x1832315c29712d1) (w 0x12dc251462f8b9a 0x1684100862a8d77 0x127c222860f0926 0x22c4207850f096e)) (q (w 0x2a41f185b708ee 0x1b9c36d836f0dbe 0x12b42df84ad0dba 0x16fe36e86df0152) (w 0x179420683550aa9 0x10dc16f83a9103a 0x265236ac441086a 0x10ea3d7c2db08fa))) (q (q (w 0xbc427288a1033a 0x1e5c1d4861305be 0x10342f085e51046 0x108c36c86e106aa) (w 0x10da178c6d50dd2 0x111424c86138352 0x2a41f283e705e2 0x1b9c36d836f0dbe)) (q (w 0x17a42df84190dba 0x13ca178c5bf0dca 0x12b22dfc44904e6 0x165c05486df0b6e) (w 0x19842df86e3082e 0xbc41d88873077a 0xbc636f86dd0db6 0x4ba223c2e7088d)))))) (q (q (q (q (q (w 0x16dc45884a70a22 0x12b417886dd07c6 0xb72097c6df0152 0x33c4af44a78c06) (w 0x6a40d88151128e 0x14461f1850d0a9a 0x133c16e82e70af5 0x144622284990a22)) (q (w 0x14342a6819d1451 0xd1c16e8439099e 0x1b6c1f1851106c2 0x1ba2288c4450d3e) (w 0x143425b84cb0542 0xd5424c82010c56 0x1e242cc85e1081a 0x108c1b384450a22))) (q (q (w 0xbc41f186d90dc2 0x2a41f283e7095a 0x4bc37285e90dbe 0x132c47140a98dba) (w 0xbc42568873025f 0x2a605483b10dbe 0xeaa150c3551215 0xdbc1d442f186de)) (q (w 0x1b7c4a780a886cf 0x12b625c88108153 0x24d2288c7d50521 0xeba2a6c0d906de) (w 0xa0a2cbc3d9109a 0x1e1c27645b79006 0x35c47e45e98a12 0x142427484908c07)))) (q (q (q (w 0x258c4a3462b88fa 0x1b561ce84d88cc3 0xccc03346e189de 0xb405c800a8667) (w 0x1b9625c87fc8dc7 0xa4a3e1c82d0811 0xfa44fa47fb8392 0x20de10088de8ffb)) (q (w 0x75c194838b0469 0x24ba11ac1350266 0xfdc46f438b87ee 0x9a438048a1855a) (w 0x23460e282949193 0x23861f487f713cd 0x7f2487c41308e1 0x6f40fd491d841a))) (q (q (w 0x30a490c283123f 0x26f2061c5130a72 0x147a497c3c904d2 0xb0a4a7c119023a) (w 0x13fa4acc267054e 0x8de15382c3046e 0x279a4afc2030a31 0x14723f0c29f0fc2)) (q (w 0x1bba4b3c11b023e 0xfac3d9496982d6 0xa6413282c28f67 0x25f6101818684cb) (w 0x1b4a4cac3e90de9 0x1bf443884830416 0x1c0c18283090fca 0x155421c4995932a))))) (q (q (q (q (w 0xc24182899d8df6 0xc343d049ad8602 0xa4c086891102a6 0x1bb43dc85d1038a) (w 0xa5c14f85eb0bc2 0x1bbc0b588df0812 0x126435086f50402 0x1bf436987e50e06)) (q (w 0x26544d68481090a 0xc1418083090762 0x12044ce47a18dee 0x120437d84450dfa) (w 0xfa44d249958dfa 0x111421a499d8972 0x26744b486a0934b 0x1bcc4b48216933b))) (q (q (w 0x1bc437b83e90d42 0x1bfc4ca83b10d7a 0xcbc45849ad8dea 0xcbe22084e9082e) (w 0x1f9423b8a25141e 0x26b64ca89ad0e06 0x1f9423b832f1449 0xe741c984ae865f)) (q (w 0x271e0d781f8936f 0xe4c25784691171 0xd3c18a82dd073a 0x1bec24286d30f42) (w 0xfa450f86ec88d3 0x289425987030faa 0xec416d839d0726 0x125c0f9846e939f)))) (q (q (q (w 0x20c4e782dd08f2 0x11a41a980690102 0x1b4c35086f712d2 0x26543d086fb090a) (w 0x12fa234c9ad0dea 0x11a44e7c413136e 0x11a64ca87a1135a 0x220a4cac3e90149)) (q (w 0x1ec0fe49ad84b2 0x274e10681fa93a3 0x22c437989950e05 0x1bc41b2864102d2) (w 0x265621184530d7a 0x7ea4fac41708e1 0x28060e28843091a 0xa8c108817d0509))) (q (q (w 0x1bfc2b585010966 0x1edc1b7851d0646 0xf74035806d01c2 0x4843e7878f12ba) (w 0x17444188a010dda 0x17842f187b90a52 0x5a41f4840d0bd6 0xd9445886410e06)) (q (w 0x1af437884850da6 0x26da151c45306aa 0x265437f43238826 0x1bcc15186fb0646) (w 0xe741c983430696 0x1a8423487870762 0x1e843ee42a38dee 0x1e3a151c2a308d2))))))))) (q (q (q (q (q (q (q (q (w 0x1bd2234c36f11d2 0x216c36942a38546 0x1bf424086fb0906 0x123c0fe42a38546) (w 0x20c005448f8866 0x123c21c456b8102 0x1f762f087a6891f 0x11f437787e10e05)) (q (w 0x110448284910402 0x23a63d082dd079e 0x267421889b70dfd 0xa8c1d887030c3e) (w 0x103c230499585b6 0x102437f83d3136e 0x17343f983a906ce 0xa0c2c6858f0bf6))) (q (q (w 0x23742868473052e 0xe741e58701132a 0x106c33188e90736 0x70c37e86ed0242) (w 0x25a445c81bd038e 0x24e437a82df0762 0x20400287a1068e 0x1bdc35082a30de6)) (q (w 0x1eba1e9c2a3069a 0xfa43818a25065e 0x1bc437f80a507c6 0x273c37e83b10d7a) (w 0x1bd435086f712d2 0x1bcc24186fd0f42 0xf4c36984850df6 0x10340b986ee865f)))) (q (q (q (w 0x1bfc1b388230bc2 0xa8c16f83b10646 0x190416e86f50df6 0xd541b2835d0dee) (w 0x121437e86f3065e 0x1e841e986d30906 0x1f842538702865f 0x1bbc3e986f50242)) (q (w 0x1bb40de8201041a 0x210c23784970d42 0x1214369835d08f2 0xf4e18a82db0df6) (w 0xd7423c84310921 0xdbc42744619316 0x11841e944a786ce 0x1e9a1e9c2a30f42))) (q (q (w 0xfa410b4461905e 0x1af437886f712d2 0x1bcc37f86f50762 0x85c5128702842f) (w 0x102210bc6a107a6 0x186a2c6c3e912d2 0x244c28081d9015e 0x48414f89e70502)) (q (w 0xb12057c3e9046e 0x7fa2fdc501119e 0xa3c3ea802b0062 0x17ec3768297038a) (w 0x1be44b486ef015e 0x16841f4849b0546 0x178c41885eb0a52 0x1bba015c3b10b1a))))) (q (q (q (q (w 0x19043768169015e 0xd041a483651402 0x168429488310056 0x1be42c685eb0bc6) (w 0x126c19782a30762 0x12143698a250e06 0x1bd410b83230df6 0x1a841e987a105ba)) (q (w 0x9f41e7402b8dee 0xe6c3c382dd0676 0x1bf424086fb0f42 0x111424c40af8056) (w 0x1bec1628201042f 0xf3e01586fd0902 0x84411182810dd9 0x102437f83d50966))) (q (q (w 0x208c3f983670752 0xf3c2cc859f0b0e 0x1bcc16f83b10dee 0x120437d82e90016) (w 0xcbc151802b0dfa 0xb741c9839d0dea 0x143423f432f8f42 0x1e8416e839d015e)) (q (w 0xcbc14b89a90056 0x1bf424086fb0dde 0x5ac37b40af8056 0x289c35086ef015e) (w 0xa8e1a382a2815f 0x1104197c20b0931 0xa8c05784810df6 0xac37e84830da6)))) (q (q (q (w 0x2be1f484fa8057 0x12b2151c199086d 0xf8c20443cf853e 0x102440083d887a7) (w 0xf8442683a88b1b 0x121e243843e8bf7 0x7f230dc2230521 0x2c40a646d380fe)) (q (w 0x6640fc47a18292 0xa4c05d828e8f5f 0x213e2f084089003 0x54a467c4410871) (w 0x84c25048dd822a 0x127c2be824891d3 0x13b427984b704b2 0x10f40c488988afb))) (q (q (w 0x2a44cc4350876 0x89425a4969816e 0x26760e189c4932b 0x10ea4e2c1a304a9) (w 0xd943254a01835e 0x5b41624a07840a 0xd94326416d853a 0xcec2004a09840a)) (q (w 0x12c4144850d0a16 0x285e239846e941f 0x286e2cc85710489 0x13f250ec20513cd) (w 0x110421b4885910a 0x288e1ce84ee943f 0x289e21b85c50356 0x1ec2514c25f0e3d)))))) (q (q (q (q (q (w 0x21c44a24a2b8556 0x28b62258490928b 0x26dc517c4cb1205 0xeaa518c4cb11c6) (w 0x5a43224a3381ce 0x240a0b4c7210d4a 0x23f251ac8e3136e 0x1544bc4a3781ce)) (q (w 0x244a4bcc1fb03f2 0x20044bc4a3986de 0xe8426b49798526 0x138251dc50f0a16) (w 0x185c26d4885910a 0x1e8c2714a3d8962 0x29061748032947f 0x10da521c4130875))) (q (q (w 0x6ac0fc4a458826 0xe541be4a478362 0x135445f84d6872b 0xfa41f5869a89af) (w 0x292623b8492917f 0x1d6a525c3e90e05 0x22fe45f868d07ee 0x19a2e4c5c905e1)) (q (w 0x50e0a18147067a 0x24ca19ec1c508e1 0x22fc43b4933896e 0x29360e28a4690ef) (w 0x293e30d80bd0965 0x29460fc81c510f9 0x2742529c1a503f9 0x27460e1800b032e)))) (q (q (q (w 0x1ec52ac0770015 0x7da4e8c9d103f6 0x7de104819700f6 0x7f250dca1b0581) (w 0x25a452bc027005a 0x296e12a825114b3 0xe844cc83350801 0x2a40d186b08803)) (q (w 0x124a52ec4830902 0x15c0e74a5f8362 0x6ac5238a6183fa 0x29c1214a638362) (w 0x185c16e422d845a 0x142c200850e8487 0x299622084928803 0x297a533c4810d61))) (q (q (w 0x113447184f30a06 0x1e1c22688bc94bf 0x13bc281849094d3 0x113452f878714d2) (w 0x297e24086b28a07 0x27dc2064a699492 0x5c4161859f0fe6 0x6c414b86a50cba)) (q (w 0x13bc286825904e6 0x10324fbc3b1089a 0x270e2cf87f31386 0x270c16282010925) (w 0xa5c15a867d02de 0x21c416e49c38a1e 0x82c241869e94d7 0x11dc23e86b314d6))))) (q (q (q (q (w 0x27dc26883b11386 0x1ab4352844d0a06 0x6c445184988d3f 0x1a7c47184f309a2) (w 0x10dc533469f889a 0x1acc20c81ab1387 0x132c22689f109e6 0x1ac40d88a6893ef)) (q (w 0x11344fb895309ea 0x27de4588a5e89eb 0x27da533c4770a15 0x13a622086b109d2) (w 0x11f435288970f65 0xe6c355867d05ba 0x1ab427489990f0e 0xec434f86a30896))) (q (q (w 0x15544e1444b89ea 0x1acc2ff84cb0832 0x203c20644e98fca 0x100414b86ad02e6) (w 0x155618283550762 0x1a9234fc4830d65 0x83c246863b0aaa 0x13ba2aac4e90402)) (q (w 0x17ac2d082c304b2 0xa5c3528171081a 0x197435684d10a1a 0x124c23e89e305ba) (w 0xc141aa83b10aaa 0x140c22584f509d2 0x13a622086b08897 0x102427ac3e90d55)))) (q (q (q (w 0xc24180879e8a07 0x89400481068603 0x273a083c19d0332 0x133425f455585ce) (w 0xb9c2aa89530826 0x11ec26d8902897f 0x104c16d8315135e 0x19f40ac814489b7)) (q (w 0x14a42f085ad0812 0xeec1d485cf1046 0x11dc35c86ad07d2 0x24b402d80510d46) (w 0x2c18c89af08e2 0xdac1cc837b0d56 0x185c10886050d52 0x41c21b437b8826))) (q (q (w 0x104c238892d088a 0x82c2228494820f 0x1a9224ac4670396 0x10dc2c181890fb2) (w 0x11cc27d84450c66 0x1ab41f4849508da 0x88435083190422 0xd0418c800b0faa)) (q (w 0x133c35586b9020e 0x185c1bd84af096e 0x12fc35b84db05ba 0xb7c20982e905ce) (w 0xdee1e185de820f 0x280224ac3e30a1d 0x41e083879f0826 0x1ada25fc05d0255))))))) (q (q (q (q (q (q (w 0x136e1d883bb09e6 0x1b7a2aac36f0b2d 0xf0c33745ad90e6 0xef43b245df8776) (w 0x19aa407c5df0cf2 0x8aa439c7410792 0x1d2a255c4ab017e 0x1d8a407c80f10e6)) (q (w 0x7e244bc677077a 0x2dc115405780ae 0x1624e1c25504a2 0x15c0fe4059838e) (w 0x273e19f806680af 0x1ac44fbc1070d69 0x13bc1ce89449403 0x12924a2c4f310fa))) (q (q (w 0x18be1b782f10c5e 0x29a60d981af03f9 0x27f2535c44d10f9 0x13cc407415b82b6) (w 0x66420a49fd8762 0xa4c0e1896894db 0x15b42dc4a6f8522 0x18ec0b986ac8adb)) (q (w 0x5bc40641738fa6 0xb6c1e845b9853a 0x14c19947d385ae 0x5a60b981688667) (w 0x28b22efc5df10e5 0xb341bb480d86c2 0x21ce2108a1486ef 0xb4a4f5c3bd13d5)))) (q (q (q (w 0x5bc45042d38596 0x3bc00380f09143 0x3c61118a4e81df 0x24ba4cec0091339) (w 0x14cc03a492f82e2 0x1fcc20445338a2e 0x293e53081f8942b 0x1a4538c18903f9)) (q (w 0x10f416f885c94e7 0x1816302890290bb 0x21244d7805f0395 0x72e040800a80bf) (w 0x1d8c3a782f10e81 0x29d625c874c9093 0xcfc30f4a778e92 0x7144bc4a798922))) (q (q (w 0x1e8e3d184e494f7 0x202e4c9880b09fd 0xa42060c36b0181 0x11942494a7d816a) (w 0x2a0610f8a3c94ff 0x28f4541c19d0829 0x164a542c21f13ae 0x12e438045938aba)) (q (w 0x1740944a878dfe 0xbc2544c8010526 0x43c28f4a8b81b2 0x1f0400541118222) (w 0x256c2784a8d90de 0x87c1474a8f9062 0x2a4e01782549523 0x87c4eb802d04a5))))) (q (q (q (q (w 0x2a5625b850a805b 0xbc254bc297051d 0x3ac0844a998786 0xa401382549537) (w 0x2a7e10f84d8953b 0x942550ca9d14d1 0x208c1784aa38346 0x2a9e1fb86ac954b)) (q (w 0x24ce1ee893309fd 0x2aa635a81070d65 0x91a555c6d509e5 0x289c4664aad8426) (w 0x1ec2466c4410b8a 0xcb40ed82fb0766 0x23c16287a70816 0x14dc2cc85e1011a))) (q (q (w 0x952047c5530f12 0x289e13682fb832a 0x2abe24284830ee5 0x1f3c558c1130d19) (w 0x132c2774ab382a6 0x2ac60908ab0956b 0x2ade07380d70cd5 0x5340a3804f00cd)) (q (w 0x45c090867c9573 0x2aee08a8684822f 0x199435180d90e11 0x198c06c86f2957b) (w 0xd9424c4ab7956e 0x5a410282c4957f 0x922560c7210c9a 0x58c1614ac381ce)))) (q (q (q (w 0x66c12a4ac584be 0xa0c0f48248958f 0x153c2a885890a46 0x2b2e242875e9593) (w 0x2b3613e847913c5 0x2b3e102806f0f25 0x134e26988a30fc9 0x13fc20484b713b9)) (q (w 0x16be2d787da93bb 0xfb615683ed1015 0xf7a405c21f0965 0x4c44645b78b6e) (w 0x150c41180f9075a 0x102414d85eb0bc2 0x14fc2f24ad1925e 0x31419280f7081a))) (q (q (w 0x144c2ee853907f2 0x47408c8121129e 0x1e2429e43f98226 0x4c00c80f902aa) (w 0xeac1d6838307f2 0x2b441f1875b115e 0x1d4439886c501b2 0x58c08c811d0242)) (q (w 0xde44a785c287f3 0x5541d583ad0032 0xb0c2cc87891046 0xfe41f7829f095a) (w 0x47408c816315a2 0x48436287310ea2 0x14fc07b411981b2 0x994408859d047a)))))) (q (q (q (q (q (w 0x1d3c06c81190532 0x177c0b181210e7e 0x205c12b411981ea 0x1e242c38151019e) (w 0xa6413285990356 0x95e07a827502c6 0x14e417b80c501f5 0x11c28f851305c6)) (q (w 0x1fcc0a98283081a 0xf943c485870a7e 0x16742cf83eb07ce 0x58c161892f0b32) (w 0x1ec213ac0d501a2 0x143425b84e705ea 0x10341f183e707ca 0x167c3cb87f30812))) (q (q (w 0x14321fcc2590b3a 0x139e12c83e31182 0x34406a80491119 0x17440a8815312ba) (w 0x10242f585e10f72 0x1c436d45dd82c6 0x1a428c81fd0a26 0x54c0d580d101aa)) (q (w 0x139c31187b902a2 0xfe416382010bba 0xa5c14f829b0e9a 0x1d0c397816304b2) (w 0x9d43c640d58d86 0x1d0439f80d50586 0x58c39787430d86 0x46412b80f50bbe)))) (q (q (q (w 0x242a06ac4dd04b2 0xb5401a86c706ae 0x31429d852d0aba 0x28c166829d0536) (w 0x10741c882fd0026 0x3dc1d583ad0586 0x166427284e301f2 0x1e243cb853f103a)) (q (w 0x35406c88ef0aa2 0x9642ef811904ae 0xd60b180f509ba 0x1b6a051c19703f9) (w 0xfac39f40d58906 0x54a0cbc40b0233 0x16aa12bc12100de 0x9a44d0427587de))) (q (q (w 0x139e153862c87f3 0xb02296c4850db5 0xb8a2eec4e50f32 0x9d2316c3f307de) (w 0x3ac12a427587e6 0x126c4e14799834e 0x25460d289509183 0xa8a568c45509f9)) (q (w 0x4940054ad3888a 0x2b5e250874895ab 0x23a63a48a7711d1 0x22120c8c5650321) (w 0x1d1215ec2bd057e 0x12043a242bf890a 0x226a56cc7470acb 0x12043a34adb8106))))) (q (q (q (q (w 0x2a740d081fc95bb 0x1d14209893c95bf 0x260a49ec189031a 0xe0418f82f303b2) (w 0xf7420584090a02 0x161c2eb87f30c52 0x1f8414185b70b1e 0x5ac14f83e90242)) (q (w 0x1cbc570c73f0b6f 0x2b8e0de871d0e86 0xa0c572c1210e7d 0x11042774ae78b0e) (w 0x20a4573888695d3 0x552443c71d02d6 0x253c0718249002e 0x1e242b885870506))) (q (q (w 0x220c1e385990c5a 0x1d2c41488110586 0x1bcc36187430e5e 0x2bae38e816b053e) (w 0x11d2576c199143d 0x2b8c3a044758ab6 0xa7c4434ae38d52 0x21f2443c71d037a)) (q (w 0x82c577c42310b2 0x114c27b888715e3 0x114c20a86a90e82 0x221e3848ae30962) (w 0x13dc5758af10ac9 0x1d0425b8453037a 0x1c243548ae3110e 0x23a453b8ad0910f)))) (q (q (q (w 0x1c7414f84f70e96 0x7c421b4ad18de6 0x12043a2885915de 0x18a4568845309ee) (w 0x9fc2c585870c16 0x221c3a484190426 0x1bcc0de8ae308a6 0x7c6384871d053e)) (q (w 0xc3439f81211221 0x221e1f4873e8b17 0x11bc2398ad18a02 0x166c2e888310b16) (w 0xa7c0b582c30b32 0x20a43548ae38e82 0xc542374aeb8e3a 0x2782577c479062b))) (q (q (w 0x278c27884f3099a 0x96412f866b15de 0x2bac3a386a915c6 0x27863a3871d0de6) (w 0x163c2eb858b0e81 0x11c439f81210502 0x1d24109829f082e 0x6044a785f095c7)) (q (w 0x2ab414088e90036 0x15c42c386070fb2 0xa7c27b86c30e5e 0x260a00dc7490426) (w 0x7641c382f90656 0x138c270859109fa 0x166430c86290fb6 0x1d2c4148a770036)))))))) (q (q (q (q (q (q (q (w 0xa7c27b87430e5e 0x6e37987490e3a 0x5ac17cc88710f5 0x108c00d8741053e) (w 0x1bcc3a3871d15c6 0x2b9a1c3c9e10d52 0xa7c568829f08b2 0x5ac161859b1062)) (q (w 0x11663a0871d053e 0xbe22f8c16b0e81 0x11642cc47db853e 0x1c742f8829f0586) (w 0x1334451832e88b3 0x9644148ae910b2 0x1aa4240874508b2 0x12f41ba4459870e))) (q (q (w 0x253c25084a50b86 0x37c071845d0242 0x181c556827f0502 0xb0c2cc85710b0e) (w 0x1d021bac213053e 0x17c41ba882905f2 0x1c7414f86c30e5e 0x11642b286f30e92)) (q (w 0x1aa438481f1070e 0xbe61f4887a83e3 0x185c1be437582d6 0x6241254387896a) (w 0xdde179837688b3 0xdda22ec1c708e1 0x1024205831f0702 0x212c2f0891107ba)))) (q (q (q (w 0x2c2a787890136 0x1a404080830f9e 0xdde1f481210e86 0x12f6418884b1265) (w 0x54c1418069123d 0x23a603481fc8acb 0x159248fca610f5d 0x1eda499c7b90a52)) (q (w 0x38c024831f08ae 0x2444205850101be 0x1fcc314878f0f9e 0x163c2c385270bae) (w 0x1cfc1f481210502 0x7c410886f30d86 0x1d04384871d053e 0x97c45a8ac483e3))) (q (q (w 0x22d6379866b156e 0x1aa40f885f10e39 0x2786071851283e3 0x27400a82f31115) (w 0x13fc19480410722 0x54c0a884090816 0x1fcc31481350266 0x163c2c3854b0a4e)) (q (w 0xa9408983f70502 0x1e242c38564802b 0xca62228a48854b 0x159628783071331) (w 0x293c24081990e89 0x1594530c4770e8e 0x7f41a8843a8acb 0x142426788a295a3))))) (q (q (q (q (w 0x298424b83071332 0x7c43a6820b15c7 0x77c042807495cf 0x4d404385b880eb) (w 0xa74162859b0a92 0x1d432487410232 0x38c02385150a62 0x24340a9828301be)) (q (w 0xb142cc87890b0e 0x44c14e86c30e5e 0x1a2c38e86f30402 0x1d638486a915ce) (w 0x125a043c2a50b31 0x278c23b88b1066a 0x211c22084f1082a 0x9644148ab50996))) (q (q (w 0x46404382c28233 0x44c14e81f10e9a 0x1d438e87090d16 0x1cfa03ac6a915ce) (w 0xb1c2cc87890f1e 0x1aa4379820104be 0x7c4571874c810f 0x19ac3548ab7010e)) (q (w 0x466384871d00ea 0x56c3c485991589 0x464345829d0226 0x1bcc38480750cd6) (w 0x2b7203ac6a90e3a 0x6640d787451492 0xcd61c284c68233 0x1422152cae50549)))) (q (q (q (w 0x1134249438594c2 0x20a41c285650a0a 0x1c2415285990586 0xa9638e81f10e9a) (w 0x143c0f88a610e99 0xa5c0f8874d070b 0x278c27944c7854a 0x9cc23e8515889a)) (q (w 0x1aa410584c68a63 0x159648a871c898f 0x14262848a0309e1 0x7c43a6811903f9) (w 0x16642b2815300d2 0xa042c785270b0e 0x44c37987490426 0x1c2438e868b053a))) (q (q (w 0x1d435484c70233 0x20a42658508898f 0x161c2cc82c304b2 0x1a2c08c81130502) (w 0x1d34384820b054a 0x844354871d03e2 0x5d44e74119898e 0x2ec05981470296)) (q (w 0x12a425589950012 0x1a2c113850d0a1e 0x131c08c8297053a 0x1c740f8874d0e12) (w 0x84c03a87488233 0x1d637987090422 0x21a0a3c8b50d51 0x1c7433586a9156e)))))) (q (q (q (q (q (w 0x4640a38297070a 0x1c740f8874d0e12 0xc7c445408780ea 0x37c07180490702) (w 0x25741ee84090816 0x175c3f9878f0f9e 0x484140858f0a4e 0x266439f82ed0e82)) (q (w 0x1aa436187430e5e 0x44c444411987c6 0x38c0208512828f 0x44c486815301be) (w 0x149c09a81d70a32 0x96c140858f0a96 0x1d0c39782c50586 0xf8c38e86f30d86))) (q (q (w 0x46434581470226 0x257208cc6a90de6 0x11c02482851006 0x54c06f80e30a26) (w 0x1cbc28c812102a2 0x1ec2023c6c30e86 0x10242058381063e 0x212c2f0895d07ba)) (q (w 0x484023854f0f12 0x266439f82ed0e82 0xa6c14e82990d16 0x1b0c3a1872f0232) (w 0xf8c354871d0de6 0x1d343848075010e 0x1c7435485f103e2 0x126265850c808f)))) (q (q (q (w 0x2b8203ac7ad092d 0x162c2098471037a 0x17443a387450036 0xb0c2cc8483090a) (w 0xa7c3a1872f1052 0x1d1200dc71d02d6 0x9f2043c4850fb6 0x13f43d3847306aa)) (q (w 0x2ba427984b70762 0x254a08cc74510b2 0x1e9c0a3c4b70762 0x1264239835509fa) (w 0x75e3a2885914ca 0x1d1442c894514c9 0x5ac043801a83e3 0x1d3438e86db0e82))) (q (q (w 0x6e02387090d52 0x104c3cf898b1199 0x89e21e8abe810f 0x223a122c8450489) (w 0x1eec39f42a58f2e 0x7ba176c58b0bb2 0x1d1c379893d0ade 0x2afa1c0c2110906)) (q (w 0x37c4f0438590b2 0x14642b081808957 0x1426023852c898f 0x1d1c296c47700bd) (w 0x6c02386db0906 0x286c0f082448a97 0x152c3a48213048b 0x11c36d86f30e12))))) (q (q (q (q (w 0x152e2a587448acb 0x7940f487e30581 0x152c3a482130adf 0x1b6c37987090aca) (w 0x1c744148745008e 0x134445145658a12 0x11dc13e85e90b73 0x12922f4c74510b2)) (q (w 0x18540c084a1066a 0x96c28c85210ac2 0x120c2f48746866b 0x6c02386db0bd3) (w 0x1eb62098a308be3 0x142628485f10ac9 0x11c36d84850a95 0x266422184d28a97))) (q (q (w 0x11dc287850b07f6 0x152c221c4830e8e 0x11c36d84850e8a 0xa7434582970036) (w 0x134e38e87090a12 0x17a2284c4830e8d 0x1b6c269854b890a 0x147200dc01b008e)) (q (w 0x892023c07300e2 0x133c28640bf817e 0x134e23b8496844b 0x12f22b2cab70d51) (w 0x1f822f4c3e90242 0x217c0fe8201037a 0x6f445c45f18346 0x1c243a1872f0b6e)))) (q (q (q (w 0x126c1bb84530e82 0x1eee384874102d6 0x1d1c24085f10e89 0x1cfc09083770f76) (w 0x1aa40b5849b0e12 0x243a1bbc01b0e82 0x1d1c0de81eb05da 0x2b8424287450906)) (q (w 0x1c243a1872f0906 0x1aa41bb86db02d6 0x24ca176c74d0e82 0x164437286330402) (w 0x5ac14f83e90242 0x1d2438487410e7e 0x78437243778e96 0x5ac14f83e90b6e))) (q (q (w 0x8408445f18906 0x1b6c2f8873e8043 0x1d043a1872f06ee 0x1aa43a4874b0e12) (w 0x17a2176c74d05da 0x1d21bbc121102e 0x6fc13f407588e6 0x21cc0c182311306)) (q (w 0x140427f83270712 0x166c17985871062 0xb1447087fd0b32 0x14020c1c3e9053e) (w 0x20c43f9807580ea 0x284a0dfc59b0b3e 0xe26141827f0156 0x13403680a70f6d))))))) (q (q (q (q (q (w 0x25742808281064e 0x23842db87cf0f1e 0x20c439f83e90242 0x166c3c485870ba2) (w 0x83416286490b32 0x1b0c3a1872f0402 0x1c243a6829f0e82 0x285c28040a788a6)) (q (w 0x6f42ec86330b16 0xfa409085b71266 0x1d043a1872f0e7e 0x1d340538453053e) (w 0x462053c6db0e12 0x167c41887f30902 0x804162826f0b36 0x1c243a6829f0e82))) (q (q (w 0x75a2c5c01b05da 0x167c41887f30902 0x75e14f87410b36 0xb0c12c848103e1) (w 0x29c3a3858b03ae 0xbb4384874d053e 0x15c52c40a78d52 0x75e0d189c504a2)) (q (w 0xbb42c5c26f0035 0x4622f8c71d0bd3 0x20c43f985f1090a 0x804162859b0b3e) (w 0x1c243a6829f0e82 0x1aa438e80a705da 0x17a424281f08233 0x1c7405382ed0232)))) (q (q (q (w 0x4660b586a8814f 0x29e3a0871d014e 0x19aa176c0cf144d 0x6c384826d006a) (w 0xa0201ac6a90e96 0x1e242c3878f12f6 0x17a609082c50b32 0x82c0ca805914b5)) (q (w 0x75a02cc01b08ee 0x12043a285f18416 0xd402c86e58e8e 0x15c52d40358036) (w 0x125c183840080b3 0x29c01a871c8f6f 0x82c2268a48806b 0xd42c5801b0dca))) (q (q (w 0x3a40054035814e 0x12418489988b17 0x1b6a184c839156a 0xf8c4584035806a) (w 0x1fcc270840b096e 0xb0c2ce859f0f2e 0xd5421e8401052e 0x6c42698a49060e)) (q (w 0x138612c874b08ee 0x1d0231ac1b70c69 0xafc01a44e189c2 0x1eee1b488ba8dcb) (w 0x6c27081a91385 0x1b9419481df0a5a 0x138638e80a7006a 0x1422372c3d30a1d))))) (q (q (q (q (w 0xd42a5803509c2 0x1eec4cd4035814e 0x1d0408c8034814f 0xe1432440358e3a) (w 0x13862a586da870b 0x95a3ddc1951385 0x124a3edc3e911d6 0x1f6437f47e3928a)) (q (w 0x98416147fd8e52 0x205e10288de9007 0x21f2422c2610d05 0x211e0fd81c514d2) (w 0x1b42d8c5b10435 0x92c17880450236 0x39c4a38a1104ba 0x1a9438f86ef1586))) (q (q (w 0x160c3dc86c10e36 0x9762f088230bd6 0x1e14444c3e90eb1 0xb0c27c84e2911f) (w 0x20c44b748b58c32 0x14744d584090bc6 0x55404d811f01ca 0x1bd4350800b02a6)) (q (w 0x1ee437c86bd0de2 0x10242f585a112b2 0x29ec53c814a8137 0x15ac14b843d018e) (w 0x26c13082c309ca 0x20c1a5886b00d2 0x17943cb85eb0b42 0x2844377409b8812)))) (q (q (q (w 0x17ac3dc809b0d4a 0x227204dc0690812 0x284451b87890422 0x1bd4355889d84c2) (w 0x1a404d83e90e3e 0x10f453d887c8137 0x98416184e5052e 0x1c0c44e86b8919b)) (q (w 0x26e034809b0e5a 0x1e242f088890811 0x1e1438086b71422 0x22761f488ea9113) (w 0x4942b548e19422 0x26e03488890136 0x140414b89cf0295 0x2c063849708e6))) (q (q (w 0x21ac1a5808307d2 0x81c0c3456b8eb2 0x245616182c504b6 0x102c316827509ce) (w 0x28443c485e10b32 0x20c56a856a9267 0x28442a7883110d6 0xeec41687850d6e)) (w 0x56442380690136 0x2844281409b82ee 0x16642cf87890fe6 0xa07))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(10,20771215915279992755492794126762762269),(13,12483739734),(16,65288783350142316842180743),(21,14564114486),(22,1094477526137757831),(26,1523798),(35,122406174417886809864421391),(36,1139547611231649980),(43,96768768655499),(44,828762948562706598),(47,8966180598543021457582),(58,940940821822832013522380488736),(67,1121529913650512103),(71,214768032062890090241803503869556212477074084810858510),(77,2810231491680407232133699030215291365141258327),(81,96768768458887),(82,156547503123621811077211596800598703620128),(83,9335115477815303315601),(84,1425454),(87,14020088509751603503195),(95,116010960470195),(96,6567734527056520831059),(97,1703885830509216127492984450138118),(102,116560246309013),(106,11677818966),(119,12215058583),(120,1099011912359174291),(131,133606435250206),(136,123615100178952994481725446),(139,85768014356507),(140,53332085841953),(151,139104933011672),(161,56825417187140972093505674),(163,136904700764249),(173,10551785325185745502233),(180,1179681),(182,11806208973588706598929),(185,9664208929),(190,10994736874783114616842),(192,194620672491619),(193,1393959929387813417891734286796725465397977120),(195,1819509228529090594),(199,1751929944948400134),(200,1751956333227466758),(201,1324114369164140550),(203,12986944724339748241437),(223,97022790840991222942105632),(224,197919140266056),(229,96217066496134),(235,1040432681274704047),(248,9298280510623711019094),(251,96218677125255),(267,15503851696),(268,11289920813158069854226),(269,11289920815357093109778),(274,1139544311153205436),(275,11812348009),(278,1378133375638200343),(282,212523165492200682788326650029407069528578917757329434),(283,114859759342597481028821024),(285,517249969341432039186687935647780430217282),(289,1094498967956816050),(290,160950341171361687691292172326),(299,86441553675605619815735313),(302,58655877012165366581012924392037154833),(306,11806208973589042167833),(314,122408351372412926619615298),(318,136905037242576),(336,63169953139549035506647062),(337,127558852821167),(338,1896143544348737592),(350,309521584107519482296655028257),(351,15435743279),(361,32040223946946570214768650),(362,14794739153262386675778),(368,240188176162094098593387642902),(369,15052993570294320398402),(370,1468229558448218118),(374,100617059246103),(376,12618090910408166268950),(380,616563959642325039357987618848),(381,101167352111254),(384,1094503917571219657),(385,127008761258150),(387,15839338672),(388,9335174031207529119901),(393,1486246156249423882),(394,129758144340138),(401,1094503917571219669),(404,139103993389232),(407,15570960559),(409,13624279181),(410,33798608172834084806772845579824859166915435003938),(414,1058470170803527855),(433,14228791441),(435,12618090910408166268998),(442,616563959642325039357987618847),(443,8458542304514273450104985848602655),(444,12470512453668838203410),(445,4464634531228745654297),(448,4929076197964259311402549520973838),(450,1121493071084306448),(451,133605830836370),(452,6368958896100940945220406138470442),(453,37782510927659966457446429),(458,14832787602),(466,73752592536779443454320793),(474,122408203798455938494070850),(487,309521584070535900715809177632),(489,1585388571379564576),(493,127008761110663),(502,37783211917454912755327005),(508,11806461196059701379097),(512,1139540462124204220),(513,16913244316),(514,133603213631638),(515,127558852329607),(520,197919140020271),(525,3579060201952221806617),(543,931043344219167655751412547668),(545,626472622208483092661764014127),(547,136904701657289),(549,16980582430),(556,1396207697397170198),(558,1058470170803429515),(559,127558852468871),(560,12654903332112488210463),(564,284753715345052498618726211606),(570,32947139744644019104612386),(579,511805285337479959051515661745160391819330),(583,69823841845915484492710030),(586,139104060145757),(595,34760011924706101771681818),(597,117570471175457090184601610),(598,309521584070535900715876286496),(605,13872496542212319518776),(606,1032515441575152628765896966170),(607,111612913737874),(610,13724918087124272185396),(611,32040297805993101930889250),(612,12282175623),(617,139103993200816),(619,1117027414004564156),(621,8560117965864955469854),(624,139104932446294),(627,15089999657227778498594),(628,136904834859038),(634,68725987057694),(641,794795287732141808546255994894),(644,15704178735),(648,8965964399367460831366),(649,14351864145614343323654),(650,136902889373849),(651,14647012050793696149510),(652,1747451634491162658),(653,282280554242613596177798807570),(654,14942159955973048975366),(655,15089733908562725388294),(656,1842027226665943074),(657,3449143),(658,3481903),(659,3514655),(660,3547451),(662,9335147005214604083374),(663,3318025),(664,139104932962457),(665,163421989087055435124835434502),(667,3481873),(671,3449113),(672,3514649),(673,3547417),(675,3350811),(676,3416349),(677,139104931725359),(678,284753715345052483775252078606),(682,34760011924705551143452694),(683,15839133801),(684,1769969632628015138),(685,1787984031137497122),(686,1805998429646979106),(687,14499591248083033849922),(688,3187043),(689,6457108103609828458526),(690,100065759379479),(692,1441255788969852960),(694,2711851),(695,19647258443769736931434535),(696,3383607),(697,3547439),(698,3186995),(701,127558852591793),(702,5050894460773731803735194545209366),(703,15503999111),(705,3547447),(707,3383611),(708,3416379),(709,824242854582894726),(710,29319845736440270149992480),(712,14020088512500852293692),(713,1427696060947857442),(715,27808651550416138681237526),(720,3547457),(721,3187015),(722,2028466291749516060052333485178886),(723,1062978719843827886),(724,2515266406971510306941989988876316),(725,14942313105852063088706),(726,136351119515694),(727,309517654212968340240143417392),(728,2312358120432819174024336059219974),(731,20771337617174625256993328191460687903),(732,139104933028049),(735,136904701575321),(738,136904701657304),(740,284755528881373903497283764246),(742,3514711),(744,3383643),(745,2842911),(747,3514715),(749,114859759342610675168288800),(750,36573843362462369485094960),(751,10201538649),(755,129206845006024),(756,3732416480631746550397719739105311),(758,2454419176951518759556780883542050),(759,1896081970556502072),(760,127005942538415),(761,3481959),(765,27506309415048039130251290),(766,13959536745),(767,136905574121680),(768,86441553801710807428620317),(769,16926990841650492131713038),(770,134156727894237),(771,3383667),(772,3416435),(773,3449203),(777,127558852821169),(779,133605831123122),(781,1094478076094660755),(782,101167352135815),(783,1135035764528775372),(786,1292583126337929242),(787,8296213655892576140887563882840074),(789,9335174018565091754189),(790,123315045737123898500644930),(791,34760233285634986286137366),(794,127008761127095),(816,227808473501008997628787286042),(847,15703859230),(861,1666466560019677234),(873,96768768655505),(874,138554908754137),(880,9298280542513307263160),(881,116009685147786),(882,106394807241541537069989920),(963,14832836817),(964,3383583),(965,2629919),(966,1445673074652561430),(967,10551947470165694996502),(968,86447346525242053827764246),(969,19647110820264355939139598),(970,102816283074587),(971,3449209),(972,1040432681274515591),(973,36574286156377732283760672),(974,837722313356206107),(975,1094503917638443206),(976,8117414157133615882380),(977,36573843403009611417452576),(978,36574286124865180886564896),(979,12986944725439260139551),(980,2892063),(981,3088695),(982,1139547611231772903),(983,127005405601962),(984,247613398103517356856889933858),(985,29319808829428677921341469),(986,12282380438),(987,139104060145840),(988,3547423),(989,1089973376754573487),(990,1058448728514674830),(991,1094477526070378553),(992,828762948495417479),(993,106394622530856391981580320),(994,86441553801713007995387935),(995,708131022280062442320593084447),(996,1058439924568932382),(997,828762948696744083),(998,101167352135703),(999,10551947470165694996494),(1000,86441775180659589822799886),(1001,14564303000),(1002,1094477525801844870),(1003,29319661219450040407744537),(1004,11437526296992653131814),(1005,2535541388330389455694742132350993),(1006,15200554014284406333471),(1007,10551974489564368805902),(1008,37781330205425513064038426),(1009,1135044010865787056),(1010,139103993397456),(1011,1044962122311065775),(1012,9187496418302530863150),(1013,139103993348298),(1014,19647258394216945615552526),(1015,3121505),(1016,1139513522008596634),(1017,3514721),(1018,2892097),(1019,1445708812874547232),(1020,29319845686869884500394006),(1021,1058449279075696779),(1022,93700680063987096748441638),(1023,102814874558598),(1024,103366643761299),(1025,11806461178467179749408),(1026,2580767),(1027,851266649558089786),(1028,707150362641645626),(1029,1099011913835569335),(1030,16712040649),(1031,16644243545),(1032,36574286084320138514333728),(1033,2629943),(1034,1445686270402805782),(1035,240188176162134633738611720209),(1036,2810167),(1037,1292563883072208918),(1038,3449175),(1039,2810143),(1040,26599578080260235488083990),(1041,3383639),(1042,3088727),(1043,1292563883072307222),(1044,136351656362041),(1045,1040432131183337622),(1046,136351656386614),(1047,2892119),(1048,3416445),(1049,136351656443961),(1050,14315123807345938333762),(1051,53498546600677189226037280),(1052,1139547611231617208),(1053,136903694680231),(1054,103366643826827),(1055,842269349062525062),(1056,6899852479376994861102),(1057,1062978718233223343),(1058,6715317470896962609180),(1059,1135009922247155854),(1060,1540364119910842390),(1061,3416411),(1062,2842967),(1063,1855536378965327904),(1064,1094503917571162290),(1065,1135044010932404326),(1066,12765664863547799822362),(1067,1139547611231748312),(1068,136904834859094),(1069,15503769775),(1070,1040432130981437511),(1071,1040432130981970062),(1072,1089997560506671187),(1073,1134992872366907451),(1074,8486340029205837258813),(1075,8929061886975671803965),(1076,85768349671451),(1077,102816149790859),(1078,13960085671),(1079,842274297670213779),(1080,14564270256),(1081,297140974714950986839901093940),(1082,15704899680),(1083,16912711773),(1084,11806208971939372072977),(1085,616563959642325039907743432736),(1086,138554170474672),(1087,138554170089648),(1088,1715907196183052320),(1089,37783211921949166198521888),(1090,37783396497499936803749944),(1091,68725987057750),(1092,5111781293390258943391923236503566),(1093,2028448957264014187361744988487686),(1094,247607957051759257103510880262),(1095,1135043453593067613),(1096,13872496542762679066649),(1097,1135043453391888414),(1098,102816283836477),(1099,1089954680358510679),(1100,571996609764109550677930729494),(1101,8633913992245169733770),(1102,10588994101595125514272),(1103,1116976274834137143),(1104,4612122915974116933661),(1105,1736913),(1106,11585073224686030372890),(1107,14020088509751603503133),(1108,11806461178466844147744),(1109,139103993348266),(1110,1058448728581857422),(1111,849303339624973870246088081440),(1112,139104597401820),(1113,66524279136286),(1114,8357145076113027251948350610014240),(1115,139100838338653),(1116,11745443982),(1117,129757875929289),(1118,15570960569),(1119,138548934877277),(1120,837770698042949747),(1121,1693481561116835896),(1122,1396207697464320022),(1123,1116927895785627673),(1124,9150404751430072582169),(1125,1933520),(1126,511837854080553108577938209370730016464928),(1127,136904701427878),(1128,1058448728716075162),(1129,9298280542513240187096),(1130,13872496542762007986201),(1131,113643639274792352479641625),(1132,1094477526070509718),(1133,1094477526070542490),(1134,10551947455322220896270),(1135,29319845722916825407553568),(1136,2535541388330389581799929745235982),(1137,16712106200),(1138,6715398548333900587023),(1139,1585381974309797920),(1140,96768768655375),(1141,1292586425544015904),(1142,29319845722898681519357974),(1143,10551929440923711389721),(1144,11585118260681431556122),(1145,1094498968359362743),(1146,931027631282565655659077369888),(1147,309504657042854804172140847118),(1148,1099011915513651410),(1149,1292566082363932698),(1150,16926990841650492131688462),(1151,11806479192865420607517),(1152,138554371817693),(1153,134156727894228),(1154,136904701509808),(1155,29319698144468883111936022),(1156,931027631282565655659077173273),(1157,29319698112917294823981078),(1158,10551803340134145040406),(1159,1094503917571096746),(1160,12765709902292852490266),(1161,29319845736440270149648410),(1162,8194885791725961331992153062375441),(1163,1540340479873966102),(1164,1099011914909311159),(1165,129207784259723),(1166,96218408689806),(1167,8634116660276386717862),(1168,94907170881870340119027738),(1169,1396214294534086678),(1170,16926990841650492131721238),(1171,71334297747781722267123744),(1172,55917283791708376690819104),(1173,11437445235497895346198),(1174,8966176068551625236614),(1175,4464548965583463874585),(1176,26599578080272879938953242),(1177,93545240256115678594438766042168089456201226023739406),(1178,26599578134303431016497166),(1179,1950088878576943126),(1180,8486439133692984148102),(1181,8966176068551893532811),(1183,15503999159),(1184,133606435250359),(1185,1585386372356341792),(1187,10551929453568162258970),(1188,136904701657271),(1189,2515308503280075497729613917339700),(1190,100617193570454),(1191,123615100291544634567647238),(1192,127008761045127),(1193,136905574113496),(1194,1139547611231781084),(1195,215421213946507966181938552846),(1196,11806479223652350337056),(1197,1711502556964552764),(1199,117269494144196338226946082),(1200,1950162546862784544),(1201,1292583676697788442),(1202,16712040656),(1203,122407096840658888262115334),(1204,98416425255046),(1205,11437373169657520209951),(1206,13960085613),(1207,14020462341507164897340),(1208,940939013525403965817992208413),(1209,1292568831210225696),(1210,1139544860908806301),(1211,12618009843415447429145),(1212,846779546095444138),(1214,122105197422654854925770786),(1215,13318999627365622546498),(1216,12617969311018800898073),(1217,269902968788159846498022473772),(1218,269902968788159846498022473789),(1219,31738066351074601230237730),(1220,13651113095330674655303),(1221,15772434637),(1222,86748101947868244244430873),(1223,1288114707726852118),(1224,136903694680181),(1225,12765709898993713274909),(1227,127558852821031),(1228,139103053611165),(1230,8929066404873044705419),(1231,1121529913650503896),(1232,11806353092076122865689),(1233,100617260572822),(1234,15503999174),(1235,1558361479949549659),(1236,15839584464),(1237,122106119917491674992246818),(1238,55917431365663165390487584),(1239,1094504467595583690),(1240,127005942538390),(1241,846853145309220565352855535686),(1242,113652309244507546731610184),(1243,133605831155925),(1244,37783211944482009621430304),(1245,1445708812874612768),(1246,29319845722916825407619104),(1247,1589806406616678432),(1248,252559716987517331320455905286),(1249,1089973376754573478),(1251,128104917229738),(1252,1855518784363036704),(1253,846779545692643467),(1254,1058449279075721355),(1256,842269899086774417),(1257,96218677125262),(1258,12064621030353373036610),(1259,1094477526137757862),(1260,139104597278925),(1261,8929061901822569136274),(1262,7708187234437712904646561622360096),(1263,93696068076206599713513494),(1265,136903761952921),(1266,11806479192865622130720),(1267,11806479192865622065184),(1268,1089974476467519658),(1269,3579060207452397232153),(1270,842273746773524627),(1271,136904768684215),(1272,139104932946136),(1273,139103993200745),(1274,1090000317876617386),(1275,129208119345182),(1276,616563959642325039907743424544),(1277,1445708812606111776),(1278,127555698098265),(1279,1094478076094898330),(1280,129200267509790),(1282,1139547611365736648),(1283,941301804506161199),(1284,941305103041044527),(1285,8296213655892576140887563882962958),(1286,103375185313602399407587400),(1287,626471413319534461378024931483),(1288,10551929453568162258958),(1290,1932097572630626336),(1292,127006881923177),(1294,96718677547955175890878481),(1295,136904701657254),(1296,136904768684240),(1297,1121523865128444088),(1298,139103993274572),(1299,100617059246230),(1300,49481848905753),(1301,20771215883096574528309364107185127458),(1302,136905037054153),(1303,1139547611231699156),(1305,12617969311018801094687),(1306,136905574211810),(1307,26296202859679909463449614),(1308,284755528881373903497283764250),(1309,1139547061408858300),(1310,1135043461848514738),(1311,36574286124867380446691360),(1312,8523143442064859005063),(1313,1094503917571063974),(1314,1094503917638443174),(1315,12416573610),(1316,139103993397424),(1317,9297978721614351261750),(1318,129205167136943),(1319,1053944579198673062),(1320,9298203951079313760422),(1321,1040428282691043463),(1322,788210208870621318),(1323,96768768532615),(1326,100616521998366),(1327,15704317982),(1329,128655344214191),(1330,136905037242544),(1331,139104597401788),(1332,15637799054),(1333,138555177124016),(1334,128658095595687),(1335,6936818041062713122950),(1336,96768768458791),(1337,96768767614991),(1338,1134973634403524694),(1339,1135040155125456982),(1340,1135035764528775309),(1342,846779546229465235),(1343,1058473471016042667),(1344,9298276039463032807607),(1345,128658095661223),(1346,76171477315285562806436023),(1347,9150675031733708955702),(1348,914334090999971996),(1349,103367400738063698075312153),(1350,6899911046515867721866),(1351,126039704146252481790967868),(1352,1094478076094898346),(1353,896317493198766215),(1354,139104060145781),(1355,102816283967549),(1356,103367622207080622914215958),(1357,65288783485251954930679943),(1358,101167351849095),(1359,9298262511619103187123),(1360,1049439880529436807),(1361,1040432681274720431),(1362,15237528568874922598422),(1363,68725718106141),(1364,127001244287006),(1365,9298280544163245916344),(1366,11437499272096421175318),(1367,15705358383),(1368,85765866643483),(1369,10552240204141474078734),(1370,1139547611231748280),(1371,100065758928919),(1372,66498447197151379519078544),(1373,6862891406993494630427),(1374,102264782405655),(1375,15570698385),(1376,1441231052038701103),(1377,11437373169657520111647),(1378,11806208974138932191257),(1379,101167351906439),(1380,710595718614070529746301829142),(1381,15435825199),(1382,9187537021627946107033),(1383,19647110815760756311769105),(1384,1040455770549117094),(1385,15503999151),(1386,842259452384067718),(1387,13651680549433143640114),(1388,15705358422),(1389,8633913992245169700999),(1391,828762948562706567),(1396,136905574113464),(1398,136904701657263),(1399,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076017,get4 s2076017 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076017 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7a2b5c2051151 0x140c2b586a511c2 0x104c2bf892c9153 0x1bec14982910dfe) (w 0x121414b86fd014a 0x1bd41f488170906 0x238637786f10d7a 0x1a941f489bb0ad5)) (q (w 0x22a6454806f0d56 0x4340a9889d0de9 0x22a435088e100de 0x9840378956913b) (w 0x1c0c35c88e1840a 0x222244ec89d0e5a 0x227644e86b700de 0x1fb41ab825b1455))) (q (q (w 0x24f607389330f26 0x1e1435b820500de 0x1cec3b786cf0e56 0xeec1dc83b3105a) (w 0x56404d80a9113a 0x25161b784a28137 0x28cc2a380ad0245 0x1aac171806b128e)) (q (w 0xfcc1f483590e62 0x1024206841d071a 0x1e5c3f984e509c6 0x167c28187891046) (w 0x98416385990b3a 0x255e21689c08a07 0xeb4035806d0236 0x1ee44118a11128e)))) (q (q (q (w 0x10242f585e104ba 0x1a9438f80e707d2 0x140e28186c10e36 0x28cc20483d50eb5) (w 0x1e2441187f3128e 0x98416385990b3e 0x257639687030d72 0x47c08d80e51119)) (q (w 0xa9c3dc815302aa 0x102440b85eb0556 0x1bd440bc06f07d2 0x1af437886ef0d42) (w 0x82c05488a90df2 0x61a4bdc20112ba 0x1ee44a3899592ce 0x17ac15582a71337))) (q (q (w 0x1d641f4840911be 0x1c0435b888900da 0x1dbc367872b0f0a 0x25ee100897b0e76) (w 0x251c11b82ab1329 0x16843dc8831058a 0x19824ddc5eb0bc6 0xb8c2d2851f0236)) (q (w 0xfa44dd840b06ae 0x24f4035806d0eb2 0x1b3c39587850d6e 0xecc416873b0ede) (w 0x8044bd83bb0772 0x55204dc1590136 0x2a8424c42ed85da 0x178420683550016))))) (q (q (q (q (w 0x21bc43582ed0f12 0x19860c481ee85db 0x33c1498255037a 0x54c0aa8297021a) (w 0x16842b987b9058a 0x7424282e49383 0x12e427c89b30fda 0x10f42e085b309be)) (q (w 0x1cc424c82d50abe 0xfa41aa83590ea2 0x102420683f307de 0x27042e785eb0c46) (w 0x7617680a9040a 0x28022e0c86b1519 0x120c24286b3014a 0xfa42e080a91367))) (q (q (w 0x170634e86a70d56 0x21ac0fe81a10015 0x1a403780a9138b 0x7643785c1003a) (w 0x94c052821f0e51 0x2a40678483090a 0x1c6c36082ed02aa 0xfa420485eb0f72)) (q (w 0x271436b45c18e3e 0x21bc2e0806900de 0x270200ec01d0d4a 0xbb617680a9040a) (w 0x1a403789c50dd1 0xfa420485eb05da 0x1cac35b886f0eb2 0x65402b401d803a)))) (q (q (q (w 0xbb656f800b00af 0x8b4506842b0949 0x15d41b782f106ce 0xf9441a84870b46) (w 0x126421e875b09ca 0x10341aa8359064a 0x17ac30786230812 0x1bc10289c10b9e)) (q (w 0x1e1435c82ed0152 0x7439e87710e5a 0x272a00ec86f04ee 0x3ac005422d8386) (w 0x33c03487ec8b83 0xa5c0d48a2703fe 0x26aa374c1c3045a 0x1e242cc82c512b2))) (q (q (w 0x1324005803f0c4e 0x1b143ac862d04ea 0x80443787510e62 0x10341ac89c587d2) (w 0x1bc4e085eb0812 0x26ca4e5c0a90402 0x1a9c34e86ab07d2 0x82c05489cb1367)) (q (w 0x33c17849cb803a 0x6a44eb82550f06 0x1bc4e085cf0eb6 0x2a410089cb0d72) (w 0x1f324e5c01d0416 0x1ee43948155043e 0x120c24285eb014a 0x1b0438f83e90812)))))) (q (q (q (q (q (w 0x1cb403786a50e36 0x82c05489cb0d4a 0x65402c401d803a 0x120c02582d280b3) (w 0x8ec1b783d907ba 0xd541ab849708e6 0xee43ac83e90816 0xeec3b7873b0766)) (q (w 0xb4e31985eb0bb2 0x2a4102806f1382 0x272e1dd86b700b2 0x21bc3e086e90015) (w 0x8dc13546e98402 0x189c3c48599058e 0x1614264800b007e 0x102c1ab855f05c6))) (q (q (w 0x21bc11f80f5138a 0x17ac367876f0e76 0x1bc10089c10c66 0x9ae39586e90152) (w 0x1e1435b85859396 0xeec1dc83b30e56 0x5640bb809b003a 0xb0c27c84088c4f)) (q (w 0x16642f089c589c6 0x272e2a887890f2e 0x1fcc2cc86191389 0x2b0a4e2c5810ae2) (w 0x86a4e7ca1114e6 0x15dc25688110986 0x2ac1488003052e 0x43402280170422)))) (q (q (q (w 0x28444a38ac3048e 0x272c4e2863b01ce 0x56413b864104c2 0x191432c863d0c8e) (w 0x104c1c340038776 0x19440528655043e 0xfa424184850ca6 0x15de31e86470c96)) (q (w 0xbb6176863f8c7e 0x5dc17686e90c7d 0x21bc32281590c76 0x195c1dd800305db) (w 0x61a313c6270cb2 0x20c42cc85ab046e 0x153c3c48357040e 0xfa45088933127a))) (q (q (w 0x1dbc39d87590c7f 0xc32b46e98d9e 0x7fa04dc09b0007 0x9b404d49338106) (w 0x111455f409b8c4e 0x1bf424086fb0c4f 0xab425686b4927b 0x273c4e8867d0c36)) (q (w 0x24f413089cb138a 0x8241dd8293038a 0x20040fb8a5493a3 0x82449e81c503f6) (w 0x251c1c5867c83ef 0x4340fb82611396 0xb0a0fbc3bb13a2 0x16644a384090262))))) (q (q (q (q (w 0x16042b885270fe6 0x1e5c46181ba8263 0x273c56185510312 0x1a6c35c82610262) (w 0xf415c81f70e06 0xa420fbc3bb0412 0x166447a42098572 0x15443c483550f2e)) (q (w 0x1d6a47ac1511216 0x39c47a893d822a 0x1c0c34d86b904c2 0x2786300875893a3) (w 0x1e2441885e100e9 0x1adc0ac89e10a9e 0x1e140ba869907ee 0x1a643808785055a))) (q (q (w 0x56404d817503ee 0x1c7a03ac09b041a 0x10242f587b90c02 0x1a1c37783bb07ee) (w 0x7de352872d0e56 0x178c418836512dd 0xab445084090402 0x25be1dd868307ee)) (q (w 0x280628b85450245 0x271456181ed02a9 0x25bc13080e71396 0x9841c5496f8776) (w 0xeec4b786a10cfa 0x27461dd89d112df 0x28444a3810f008d 0x96c2f5897d0f72)))) (q (q (q (w 0xfdc450838b0812 0x16ac1938500821f 0x23fc501c25b12fa 0x16642f082c50816) (w 0x27842a787891062 0xab408783b90766 0x1a6438086b707ee 0x1cec3b786cf0f0a)) (q (w 0x7dc03a80a913a2 0x1d604d817502b2 0x43e0e1807713a5 0x284e3e0886f0016) (w 0x70c03b819503fd 0x33c4c740778016 0x1de3e08076931f 0xa4c0e484830d29))) (q (q (w 0x285e26482b90016 0x285a50dc21f0411 0x1a5a50bc0a910de 0x94c10f868d1472) (w 0x17ac3dc8151019e 0xeec08688770812 0x285e509867d142e 0x132415c87fb0015)) (q (w 0x21bc10f877b0ff7 0x14744be4a2b8412 0x87c366876d0e72 0x1cc06780e104a6) (w 0x26cc0a9815100e2 0x16442418a2b021a 0x17ac2f187b91062 0x22841c5840904ce))))))) (q (q (q (q (q (q (w 0x2a450b83f7055a 0x202a50bc3bb1426 0xae41494a2b86d6 0x2a52ac1c91463) (w 0x1fec3bf4a598992 0x284c054886f0906 0x28e43c147fb942e 0x33c129821f0eb6)) (q (w 0x10242f587b902a2 0x1ae43fd810d10ee 0x1df23fdc3bb142e 0x12143bb4a178906) (w 0x3ac12a81a714b7 0x2c52a8a1694c3 0x284c054886f14c2 0x285e0ac81750ff6))) (q (q (w 0x5443ac84bd0a9d 0x43410f8253019e 0x29ce240877c94c3 0xb1453dc1e702a5) (w 0x264c2ec85a10f72 0x29843c0875906de 0xfdc1568a17021a 0x1fec3c286990d6e)) (q (w 0x5d40ac8a130152 0x115421284c69427 0x128426f82b1055e 0x1ca425c8591114e) (w 0x1b043918211043e 0x178c41885e10c0e 0xfdc20485e50f2e 0x94c4c78208898f)))) (q (q (q (w 0x10242f587b9098e 0x1cb434383f70776 0x284c35284c78e56 0x26c0ba815900ea) (w 0x1a040d889ce80eb 0x272c4e2896f0d06 0x9641dd838b0cfa 0x264c38f468184da)) (q (w 0x12e4394880b06d6 0x17443cb84e3096e 0xfdc20485e10bca 0x1a04352868703ee) (w 0x8220fbc3bb04b2 0x91c08686818422 0x39c09888f5114f 0x1a6c39683bb04b2))) (q (q (w 0x25bc136870292df 0x1c020fbc1f70d72 0x16643c4826d13c2 0x1e1434c86b711fe) (w 0x1d412c81f70e56 0x1d60ac809b02ea 0x208c259836b1465 0x20443b18599096e)) (q (w 0xa4414b84ad0586 0xaac446409b8d5a 0xb0c4ac80ad03ef 0x17342cc89471466) (w 0x15c4035806d0a4e 0x8441238a370b02 0x1ccc363875d0136 0x7f204dc6ad01ce))))) (q (q (q (q (w 0x6242d6896f8416 0x2844561806900de 0xb0c2cc87890ae2 0x1d3a2d6c291052e) (w 0xb0c4ac82ab132a 0x1b42938599128e 0x91c51b85810ae2 0x39c39986c70eba)) (q (w 0x16b404d498f8d5a 0x1d9c4c782110d5a 0x20c0fe409b8eca 0xb1c0c480a90402) (w 0x148c2cc8ac30ad6 0x251c00585510f12 0x26c0868127024a 0x1ab43b286f71066))) (q (q (w 0x724557409b8e42 0x9440058841033a 0xa5413684c910de 0x128c1b7874e8b5b) (w 0xda4cac607131f 0x10c045808d05ee 0x55407280e10a3a 0x2102021c52f02a6)) (q (w 0x1bc054808d8f82 0xaec14981870086 0x16444e5c2970556 0x3d44ca85350c52) (w 0x84439986c70eba 0x87c3b184b9043a 0x18624e7c2670b5a 0x80402c4a17932a)))) (q (q (q (w 0x1c8456082c50152 0x14d44e58a618b32 0x1b1c3ae80f5132a 0x12e410e82110e66) (w 0x1ab42d6821f0ec6 0x1d9439082670c9a 0x60422988749397 0x14643af85610fce)) (q (w 0x1284155840f084a 0x153c3c4860914c2 0x137c133843d1396 0x1b1c3ae8a1709c6) (w 0x87c3b184b90422 0x6063b287210b5a 0xb1419581d90bd9 0x16644ac862909fa))) (q (q (w 0x1b401b80908657 0xed40218325065a 0xaac15d81870a5e 0x1d7407a89cf0656) (w 0x14d41df87330d8e 0x12e44ca859912b2 0x16b4108821f0ec6 0x2a404682928087)) (q (w 0x10c1618879052e 0x87410889950b32 0x16b410f87630972 0x153c304898e8087) (w 0x12e413681810086 0x16b4108821f0ec6 0x1ab4326876502b2 0x49452c408d8e42)))))) (q (q (q (q (q (w 0x26c0468091824e 0x1d4326876702b2 0x229c4a3408d82ee 0x23fc2cc87890ae2) (w 0x1ab437b883301ce 0xcb63b387210d1e 0x11cc195855709bd 0xb1427f84fd0402)) (q (w 0x26542cc86190c52 0x84410f87630972 0x1b1c3ae82090657 0x1c8434782ad0e66) (w 0x12f43b143b58ece 0x20c443b874f0b22 0x94c06781510a9e 0x1d74195810d0ece))) (q (q (w 0x1a3c15687330d8e 0x104061432b8ece 0x4d409984c30982 0x166c2a482ad1106) (w 0x1b1c07a887711fe 0x1a3c3b3810d0e66 0x5440a980e501c2 0x96447f85990f12)) (q (w 0xcb41da810d0656 0x2340ba868f0d5a 0x1d439087650ece 0x29a4054404182b2) (w 0x284403ac1e700d2 0x13bc1d8802b11be 0x1134279408d89e2 0x1024099c3b10187)))) (q (q (q (w 0x13fc31887f3026b 0x170a046c08d096e 0x2b41bc81230a8e 0xb94055892a8657) (w 0x20d42a385a30246 0x20c427e841f05c6 0x21cc03a82c50b36 0xee4164801909e6)) (q (w 0xcac51983af0762 0x96c5088947008a 0xfbc1f486f501ce 0x15c4411808d07e6) (w 0x224325437989ba 0x22620686f51422 0xb1404683e90266 0xde61bc85990bc2))) (q (q (w 0x17842a7883113b9 0x25b427e43b58f12 0xb341778873077f 0x103451983ad06aa) (w 0x39c1f783f30402 0xb2416683ae884b 0x61c22086c88987 0x130c4c182750902)) (q (w 0x12dc27e841f03b2 0xec41dc84f109e6 0x1bd4073825b084a 0xed41f983ef07d2) (w 0x20742cc85e1058a 0x153c2a887891062 0x92a13ac4dd06f2 0x151428b817f02f6))))) (q (q (q (q (w 0x11400c83730246 0x251c51984c3075a 0x208c37a80e71422 0x22416241238ae2) (w 0x4cc09185990bc2 0x22613a808d07d2 0x168c00f842d05c9 0x108424e88350496)) (q (w 0xeb41aa82ef077e 0xfbc1f9840d1466 0x48e07384c30402 0x148422a817f0941) (w 0x107c0ec862d1306 0xee427884b709fa 0x96c26181230762 0xfa416286f501ce))) (q (q (w 0x16642f083f307de 0x18244188523103a 0x153c2a88789076a 0x2802044c2750112) (w 0x1140bd80170156 0x251c56182470986 0xfa437a80e71422 0x1e242b88823011a)) (q (w 0x22604482c30b32 0x6240f181fd0151 0x16c2091c20100d2 0x192a055c17f0156) (w 0xa5c04441e380de 0x9d609682770522 0x4b4044c2770111 0xd4a1b9c15902ea)))) (q (q (q (w 0x1a44118379922e 0xefe16287ed0b32 0x102212c08314a5 0xfbc195437386e6) (w 0xeac204849b07aa 0x251c1d886d5008a 0x17343f984ef09e6 0x28dc2c080750a4e)) (q (w 0x1d607382bb048e 0xb942d987510ab1 0x1034177801f085a 0x5ec06183b1075a) (w 0x148c40e85e10496 0x56450885510f12 0xce4248432b81ce 0x4040a58067067e))) (q (q (w 0x2a40e18a6909e6 0x5d4195806903c6 0x213a195c2930422 0xfbe06187890762) (w 0xce41bc45179422 0xccc02880671046 0x404204814b0bc2 0x145c03480c30762)) (q (w 0x5d40ac832b07d2 0xaac07382930082 0x5d413a8297054e 0x9d61b981590082) (w 0x9d4195c02b0185 0xd5c17142758082 0x102c1b9c3b90766 0x10341ac862c86f3)))))))) (q (q (q (q (q (q (q (w 0x14841d8852f8812 0x192c3a886c50186 0x14d41f481348a6b 0x4b404482ab054e) (w 0x207426187890bc2 0x39c08689470aa2 0x7940fc80a88113 0x13ea09ac1890402)) (q (w 0x18b4171840b064e 0x14bc29ac3b90766 0x192c3a886c50a42 0x151e22b89828a8b) (w 0xc7c1dc83b3083e 0x2444204840b09f6 0x155e2ed854507d2 0x5640444559896e))) (q (q (w 0xdb42a3408982ea 0x20c448883dd09f6 0x153c1ab83591096 0x15861f481510ff2) (w 0xed22d8c4850151 0xfa40a885610556 0x33c01d81088ac3 0xac27884b70ac2)) (q (w 0x1bc4320800b0dea 0x49409b80890df2 0x56413a810d024e 0x2a201dc04102ea) (w 0x82c05140898d3e 0x2a413ac083026f 0x16ce06183b11366 0x56409381250016)))) (q (q (q (w 0x176e24180a88b87 0x2c496822d0111 0x1f8a044c2930b66 0xa5c22684db106e) (w 0x1aac1f482290112 0x16ce22684ee8113 0x52c03382db09b2 0x6e60dc81088bdb)) (q (w 0x1f8a316c3b109b6 0x2a410081f9035e 0xa1c31689b311be 0x2dc11185ed052e) (w 0xfa40448009018e 0x80453540898d56 0x26cc1f487c911be 0x17b606183b10d56))) (q (q (w 0x22414a8291052e 0x1040ac85c304ee 0x251a01dc03b02ea 0x155a044c0e7104e) (w 0x130c11b836f10e6 0x20742cc85e107ba 0x1e241ab884b1062 0x251c3fc854f0aa2)) (q (w 0xfa41d983b901ce 0x104139803a8aaf 0x164e2c982b28077 0x10b42e1c9d505c9) (w 0xeb418e835907ca 0xec44f1890b0812 0x16ac2bc821a8c5b 0xd641f2837104b6))))) (q (q (q (q (w 0x28cc18e8ac30496 0x18b4178890b0812 0x9dc06183b113c6 0x3407387710e7a) (w 0x17842a8881d0a46 0x1c0c08689470f12 0x81c1178592863b 0x96404482c70586)) (q (w 0x1d6c3c48599063a 0x49c09289470016 0x4b40ac8277021a 0x5d432c86d10ee2) (w 0xb12103c7030d72 0x148c2cc824b026a 0x1baa09ac5510f12 0xc76034806f1172))) (q (q (w 0xa5c18e81351421 0xc7610880e70526 0x102400f83d50c59 0x17841258a33075a) (w 0x15443c48523103a 0x29e22bcc3b101ce 0x1bc37581c514d2 0xce42bc8a1100d2)) (q (w 0x4040a5805100ce 0x1dc439e81590186 0x84435c81750cb2 0x19640ac831d050e) (w 0x16aa080c6b902ea 0x10341b682ef06ae 0x178451983ad122a 0x15443c4881d0b32)))) (q (q (q (w 0xf54204431d81ce 0x167c41187f31466 0x1b44b389150b32 0x4cc18e8a11128e) (w 0x1d6c0808291052e 0x1b443b8873d02b2 0x1c0c35c81750cb2 0x9cc020803b040e)) (q (w 0x12143a9403b8082 0x1db443985608203 0xdbc1d383b906ae 0x102420582cb06da) (w 0x1784153891107ba 0x153c3c483b51096 0x2a2103c3e909ba 0x54403780cf05f6))) (q (q (w 0x2a217dc10d02a6 0xc76100820510d6 0x9522b0c0811171 0x13c427780ff035e) (w 0x1440a5457984e2 0x1b5406140518526 0x18b6138821f0af2 0x94c12880ff1075)) (q (w 0x104138862d0dd7 0x1de201dc03b0c5b 0x2a40d38827890a 0x2c07587c104aa) (w 0x20de138886f024e 0x33241dc06f0fd9 0x213e2788109099a 0x4a2435c0e70d05)))))) (q (q (q (q (q (w 0xf442748738176 0xac3dc8946909f 0x229e1d884090bd6 0x21dc1148159109e) (w 0x2ec439800501e6 0x10401d8177021a 0x21ce15c828e909f 0x2c401e88a70211)) (q (w 0x43443b8129016a 0xed404648a780b6 0x213c4538872811b 0x213e01d817702b2) (w 0x16ee2af85bb06b5 0x264a453c85309e5 0x1e242e88151074e 0x1bd41c588ff0b32))) (q (q (w 0x115c23a49158d06 0xc7c261867f0476 0xaac15383b91222 0xb0c20486910d1a) (w 0x20742cc85e111fe 0x15443c4884b1062 0x39c4a387f90a9e 0x1a3248bc877122a)) (q (w 0x212c2cc88ff10aa 0x245c4a3854f0f12 0x213a42ac877122a 0x274a427c04104e6) (w 0x2a4359807f0f92 0x21ec35884850902 0x19f413b8aa7055a 0x213c495c6b9122f)))) (q (q (q (w 0xec020815902ee 0x107c2908534909f 0x20c41da84fb0556 0xec427884b70a9e) (w 0x25b63c485e10812 0x824108824b02f6 0x96c291881d0986 0x13744a388550aa2)) (q (w 0x2a242ac87701ce 0x144c023800d107e 0x1a443448519030e 0x145c15582a70cfe) (w 0x46c1118a31011a 0x263e104868d023e 0x263c4e5c2ad0119 0x1a4a42ac85510ee))) (q (q (w 0x14d24c7c48510f6 0x1fcc31484ff09ce 0x14d6251860d0c0e 0xec427884b70d02) (w 0x1a5c346836f0b92 0x272c34486910cfe 0x1a0643b885501ce 0x10401d884f02b2)) (q (w 0x18c41d38a1490ab 0x13c425b84ff07da 0x1bd408a81510056 0x1a0c1fb82ad076a) (w 0x1040ac8855074f 0xfb602082730076 0x18c6242887b0d61 0x9dc03f85ed1171))))) (q (q (q (q (w 0xab40bb86310152 0x13ca2f6c1590cfa 0x10242ac2dd08a2 0x9cc1f6803b0bda) (w 0xfdc33e45ed8082 0xfb601d83ed0bda 0x5643ad83ef0c01 0xfbe43b86b90d36)) (q (w 0x84435c893d0111 0x5641f782590412 0x23ac50843ef8d36 0xfb41f787028bdb) (w 0xfb601d8041109e 0x1754278860b0d75 0xdbc48983dd0762 0x1a34108869707df))) (q (q (w 0xa5c156828f1522 0x19fc4c785328c17 0x2a3c2cd45338d12 0x79c45082c50762) (w 0x3844e980a90a66 0xed40a8815301ca 0xfc02a805b0c16 0x21408688770252)) (q (w 0x5dc48b827110de 0x1f0441f453382b2 0x4cc052460b90de 0x19fc34484850906) (w 0x182c054821f0d2e 0xa4c148868d04e2 0x28c2099c297055a 0x9c44c780a90c16)))) (q (q (q (w 0x3fc061460b8266 0x1a5e13880a9144e 0xe8c00580391535 0x9c443784f1153e) (w 0x2c0d387528d77 0x237c12a81e711ba 0x56435d83b101fe 0x1aee242827110de)) (q (w 0x1aec52a887b0ee5 0x5dc34b84850906 0x5641388877076a 0x8240ac86970c62) (w 0x21dc099860b10ee 0x214a099c53302b2 0x2a41d884f3090a 0x4a41b7810f1226))) (q (q (w 0x87c3c1810d0eb6 0x2a087c27110de 0x94c14780eb00b6 0x21dc087453390de) (w 0x14cc1458872821f 0x5640bb810f04e2 0x4541f7410f8266 0x84434d875b0517)) (q (w 0x56435c887707df 0x286c3c1820904e2 0xec1f68133021e 0x11cc465403b8082) (w 0xd541ac836f0476 0x1fe41ee8409063e 0x212c41885e107be 0x1c7c2a7878907d2))))))) (q (q (q (q (q (q (w 0x1c8c26e810d02a2 0x1bc28b410f8e36 0x1bbc32282750152 0x14ce2ed872687db) (w 0xfb4005892d045a 0x39c322810f0526 0x1b5a1f6c2230dde 0x2844034806f1172)) (q (w 0xfb414b8287076a 0x6e21f6c6ef0c8a 0x136411480c9016e 0x17241d884f109e6) (w 0x1cb438f83ed0e52 0x9cc37786a501ce 0xfb61f4871e8373 0x14ba0dcc72d0372))) (q (q (w 0x12dc1d884ff0fde 0x46c27784f30a3e 0x1b436b871f14d2 0x251c034806f00d6) (w 0x1b0439183b50a2e 0xfb413986ef0e36 0x43c0dc8291052e 0x1a9432286ef01ce)) (q (w 0x43e0ac81750e5a 0xee43d841b982ee 0xac4157836d063e 0xed44c983df0812) (w 0x1e2412c884b0bc2 0x18043fc80890a9e 0x1c7c07383f7022a 0x1b0439181590422)))) (q (q (q (w 0xabe39686870e36 0x8ec25e81dd0a8d 0xdbc18f83b90e52 0x264c1ef840906da) (w 0x1e2442588310bc2 0x45430087f90a9e 0x39c1fb871b0e46 0x13740ac82af0e3e)) (q (w 0x43c352872d0d0e 0x43e01d80410dde 0x8ee086896305f5 0x2c27f829700a1) (w 0x32430384c90c52 0x15e425b8a9f0946 0x87c394836f0476 0x21bc39681590422))) (q (q (w 0x9c4375405184e2 0x1cb41f480508193 0x5dc352871f0192 0xec322810f0082) (w 0x1ca4145871e80a3 0x9c40ac8211043e 0x5d434383f70d4a 0x2a5c1da423b8e5a)) (q (w 0x434005815100b6 0x94c10480cf01d6 0x9c443781590476 0x5d434383f70d4a) (w 0x43c028823b8e5a 0x13ea01dc0410076 0x1314187831108ea 0xdc41b6836f0a26))))) (q (q (q (q (w 0x14628c83dd07be 0x12143af82e91485 0x1d8a087c6df10ea 0x13e4499810f128a) (w 0x92c30a818900a2 0x20c429184e70556 0x4d4006884b0c12 0x1d3c2a7855104b6)) (q (w 0xa340a880890016 0x1d740868127024a 0x1ab407387330d8e 0x148c22c40518422) (w 0x1bc5088551021e 0x21d2087c0e70dbe 0x1bc3f68297139a 0x70c2b0428b8dbe))) (q (q (w 0xa2e18e828b055f 0xa2c0058275021d 0x84407381590446 0x128c25b8ae8821f) (w 0x96424286090ebe 0x1bc50888fd0a9e 0x1a445c428b81ce 0x200414b81351422)) (q (w 0x9f43af42b181ce 0x19c19c8481067e 0xa1c0e2814b0ec2 0x1bdc11480c70562) (w 0xa2c054899d0422 0x1d3c087876306de 0x1bdc356864d02b2 0x13740ac80510422)))) (q (q (q (w 0xba446740518dee 0x12140f7875f0312 0x101a087c20500de 0x12043af8441034a) (w 0x43c05481c50ec2 0xa3c2a981bd0a4a 0x49409c81510016 0x43e0ac810d024e)) (q (w 0x21f2158c2051075 0x12043af84410416 0x2a417dc1c50ec2 0xa5414882970562) (w 0x1443568159021e 0x104356817701ce 0x193437b87670e42 0x84422c40518076))) (q (q (w 0x1d7c4ad8ae8821f 0x153c24282591062 0x1d3c43486010112 0xc3e347876710ee) (w 0x12f44c9836f0ec5 0x844188c54f1096 0x1d3c434830f0c02 0xc3e347876710ee)) (q (w 0xf7c28084570ec1 0x4d44258831038a 0x1d3c43486010a9e 0x1d9c34782ad10ee) (w 0xab418780a901ce 0x4d60ac87670d1e 0x1d3c43483110c01 0x844347876710ee)))))) (q (q (q (q (q (w 0x1a3c1568159026a 0x5d435681358ece 0x1c8402086f700a2 0x2ba43af403b8076) (w 0xdbc2518485096e 0x183c108821f0ec6 0x94c09385c08083 0x1d3a028c86f0b5a)) (q (w 0x81403789c10082 0xb140f388dc8623 0x10418ec5a10f72 0x2a2020c74f055a) (w 0x21bc3b3804100ee 0x21dc27f404184e2 0x13c42a784b71062 0x33c07f810d02a2))) (q (q (w 0x56402082530412 0x1a3c15686ad04e2 0x1063b3872102ea 0x284201dc62d0075) (w 0x12a421b407780d2 0x1bc31c420995d2 0x237219cc6011422 0x239437a84090f52)) (q (w 0x195a1dac82d0d06 0xa1c48d43ed8776 0x45451c43f7882e 0x18e432586550776) (w 0x24ec54244078cae 0x45447644598016 0x8262208208897b 0xcaa27cc413143d)))) (q (q (q (w 0x151e037832b8a2e 0x2b40bd89bb1401 0x28cc03a824b0986 0x1ee401580e7128e) (w 0x178441185eb0b06 0x107c03ac3b10812 0x178c41884ff09f6 0x13bc1d884b70812)) (q (w 0x1b40358a6909e6 0x151c054832b00d2 0xaa195c21104ee 0x255a2d6c3b10bda) (w 0x1b403580ad02f6 0x92c51984c3075a 0x160c4118a11128e 0x39c2f585e10f72))) (q (q (w 0x17b61d8802b0812 0x182e27883a109b1 0xcae09683e30655 0x2c279800d00e9) (w 0x193c13b81c314d2 0x1cc4b3400d811a 0x11400680a903c6 0x61c4b68069128e)) (q (w 0x23428b82ab054e 0x18f432382110446 0x14d2006c6410c9e 0x17241b783b11322) (w 0x84400686550c96 0x193c31e8647025a 0xcac1f1864101ce 0x70c09b800a801b))))) (q (q (q (q (w 0x151c28b80a900d2 0x182a03ac7030446 0xf8c3c185c90762 0x1964073875b00ea) (w 0x5640dc800d0e06 0x50409d829307c6 0x82006c03b02ee 0x1f54105884714ae)) (q (w 0xf8c05485ed0386 0x4ec149813f0422 0x5640bb803b0282 0x104c22289968043) (w 0x148c3bb877d0496 0x154413084850906 0x840378a11146e 0x39c0ac800d0422))) (q (q (w 0x1d60918a108043 0x140c2f5825d0f72 0x1cac1dd84091152 0xf8c0ac82770042) (w 0x340bb812d0076 0x211c04187d48043 0x25ec44e80a90386 0xa4c0ac8021105a)) (q (w 0xec0bb81410276 0xd5c4454021801a 0x155c205811b011b 0x1dbc36787591376) (w 0xeec1dc83b30e76 0x1ac423820112f6 0xec1f1806900da 0xecc374406b82b2)))) (q (q (q (w 0x28dc13088890772 0x1c7a035c15900d6 0x1cac39483bb0b92 0x2224273837880db) (w 0x178439d876f0d9e 0x284451b878904c2 0x1ac054806f0562 0xf8c0ac80e700da)) (q (w 0x115437e406b8076 0x20c40e284a109f6 0x17842f180a90c0e 0x20b45438409113a) (w 0x564010806b0dfe 0x4ec149821107c6 0x3401d81770282 0xeec13082e08043))) (q (q (w 0x1cb4381878501ce 0x4de1dd875880d7 0x84035413f8812 0xec1f18211001a) (w 0xe006800302b2 0xec00181750805 0x1ac41058a648007 0x1f2435989010902)) (q (w 0x136c4d9400d8152 0x3424286b10882 0x4ec14986b904ee 0x5640bb800d8282) (w 0x840ba892a8043 0xc352803b02b2 0x80446680a88043 0x5d4163863b1152))))))))) (q (q (q (q (q (q (q (q (w 0x179433e85a10f2e 0x984204838b0bd6 0x1a8401086b70776 0x56400186b90d4a) (w 0xa42001c03b07c6 0x100c010c1410276 0xe01d800300d7 0x1bc1f641b984e6)) (q (w 0x7f43f980a90812 0x28dc12380690b02 0x2944054425d81ce 0x974320882d113a) (w 0xec1f1815902ea 0x6c40d5821104b2 0x100c00181b9036e 0x1e5c46641b98076))) (q (q (w 0x2a42f585e50b42 0x1adc1dd88a90812 0x5d431d82730362 0x1a9435c83e302b2) (w 0x1ac0dc86a10806 0x2a7a001c03b0006 0xc2bc81b98742 0xeec00e425d8076)) (q (w 0xecc2c2865685c3 0xbb2195c3bb0772 0x5d40018159003a 0xeec195872a85db) (w 0x564001817505da 0x196417087848657 0xc0ac832b05c3 0xc12e826d02ea)))) (q (q (q (w 0xc099823a84bb 0xfbc3c1423b82ee 0x87c1f181590476 0xec12e800304e2) (w 0x56450984c68477 0x8ec12e81770006 0xec035800304da 0x9c400681328477)) (q (w 0xc35286b902b2 0x19f2006c23b0076 0x138c156825905da 0x179441887970b22) (w 0x224c1dd84090bc6 0x87c35a800d0d6e 0x1ae400183e302b2 0x1ac01d823b0d4a))) (q (q (w 0xe6c26c40038076 0x1d7c27c88d315d2 0x92c0c4818d10ea 0x1bc50885510a46) (w 0xbec07382110dbe 0x5d409d82930c9a 0xc35681590282 0x4d4390400d8076)) (q (w 0x32099c0030d5a 0x2102006c13304e6 0x95414980a90342 0x3fc0a0813b0622) (w 0x10427881770c9a 0x1bdc10e81b904e2 0x1c843568159001a 0x1932006c03b0006))))) (q (q (q (q (w 0x564196809b02ea 0x27343b040418006 0x128426484550016 0x18a42a784fb0c12) (w 0x1ab40c089950086 0x19343b284b90e42 0x5040ba813b04da 0x1d8c20183e302b2)) (q (w 0x34020821f043a 0xec00187670422 0x1722001c03b00d6 0x83c24c400d87d2) (w 0x198a01dc365089a 0x199a020c89f1192 0x1e8a021c89f118e 0x37432e406b87d2))) (q (q (w 0x1104279409b956e 0xb1c0f381548267 0x10242f585a10f72 0x13cc1ce8a9e826b) (w 0xb1a0a0c44115d2 0x25340fe418183ce 0x110404341b9832a 0x1c7c0068728810f)) (q (w 0x4ec02482288477 0x30a12ec2b5024a 0x4bc11442ed84e6 0x19a17dc0030176) (w 0x31c0e6814b08f6 0x12428782290012 0x52e1d882ec8093 0x8a406680b70211)))) (q (q (q (w 0x9cc471883909a2 0x10c4507432b807a 0x129c35a84cb156a 0x24c433e86ab07d6) (w 0x24e41a982df0056 0x1403c89e306be 0x2a241e683cb0206 0x97417d812902ee)) (q (w 0x43414682890176 0x12212ec00302b2 0xa4c17683cd1332 0xc52024c2b502ea) (w 0x112420a89e308f6 0xf2c2658ab51206 0xbee01d81768513 0x52c12e80030092))) (q (q (w 0x18041f588ea8093 0x1d8c1b7828a84bb 0x1bc51b82590612 0x56415a81750c9a) (w 0xa2e37b82110006 0xec442484491569 0x92c0c6875f0656 0x154412c8523103a)) (q (w 0x1a3c43486010112 0x1bdc073828b02ee 0x84402486ad0e9e 0x12600180a902b2) (w 0x11ec4f1827310a9 0x143c28684d1039a 0xad4010828f107a 0xc562f3846a8517)))))) (q (q (q (q (q (w 0xc024828b05f5 0x30e13880c28093 0x1932145c48509d1 0x2aba17dc7210622) (w 0x26c40d781a91492 0x2a406180ff04aa 0x126024800304e2 0x2a061c28b09e5)) (q (w 0x6a4104428b907a 0x216457484f30daa 0x2b5a0f8c74503e2 0x103c25484b70c0e) (w 0x21e42e289530b32 0x1d140f882590206 0x2a41088159090a 0x2a40ba86490a96))) (q (q (w 0x12141ba87448207 0x82634582ad0e82 0x1c7439f86a90e9a 0x1c7405481030a96) (w 0x149433041038092 0x54c17485530872 0x43409281bd0016 0xa5c148828f107a)) (q (w 0x121442c874510f6 0x5d4324820500de 0x1cfc1f486a902b2 0x1cfc38e87410412) (w 0x124054874d0d52 0x12602484e10206 0x78c09881750d19 0x9840738a37048e)))) (q (q (q (w 0x1d6437a871f0776 0x28da081c1590d56 0x1ddc328826100de 0xc461a189268413) (w 0xeec1308477135e 0x2662195c6570ca6 0x11dc1aa850f1176 0x1dbc367877d011e)) (q (w 0x554130825b0e76 0xcac102806f0f26 0x39c24284830412 0xcae23b84948413) (w 0x195432983bb0b92 0x2a54251432d8cae 0x1e04304847706de 0x554130854f0efa))) (q (q (w 0xcb4102806f0f26 0xad407384830412 0xc540cf83028413 0x28ec30d84130016) (w 0x2734287813b07f6 0x120c37d86fd08ee 0x56410482b5090a 0x170a09dc2110152)) (q (w 0x6341b6835706b2 0xeac1d6840d0316 0x148c40e85e10496 0x39c50885510f12) (w 0x191437783bb00de 0x4ec391871b0e56 0x4ee10880a902b2 0x67e27188b70811))))) (q (q (q (q (w 0x16742cf87970fe6 0xeec130856b0607 0x1a9435086b70c76 0x5640ba82b50276) (w 0x12410881030006 0x98434c413b8152 0x149c2cc8601058e 0x7b412585810ae2)) (q (w 0x1e0218ac0e703ce 0xf7c1b7830d135e 0xfac08a832d87ba 0x1a643bb884b08ee) (w 0x2844130854f0efa 0x12142418315146e 0x11dc4d743158422 0xc3437d86fd0ffa))) (q (q (w 0x121424181ed06de 0x17ac2c183dd07be 0xd7e20485e10ba2 0xb1413382a9030d) (w 0x1ee41af88dc86eb 0xfac08a84090bd6 0xc5441687010d06 0xeec12e43158422)) (q (w 0x1cac34386ef06bf 0x8041134315862a 0x16843cb82c709ca 0xfac20485eb0bca) (w 0x1adc33e83bb04c2 0x5dc18a86a50d42 0x2a40ac81030276 0x40e10880030092)))) (q (q (q (w 0x4ee24184770ea9 0x16844e0825910f1 0x4ec0544227840a 0xde623b877c862b) (w 0x11dc329439b8906 0x157c1668a0c879b 0x10742fa85f70b46 0x143425b84df136a)) (q (w 0xf8c1f383e506b2 0x17ac31184090f4e 0xf3403782270b9e 0xfb61dd84850906) (w 0x28ec05483150736 0x11dc39343ef856a 0x11dc35944038906 0x100c1f784318906))) (q (q (w 0x5640ba82b51476 0xd944d443ef8152 0x121409d875308ab 0x128618c846e88f7) (w 0x292251c47b0151 0x1cdc36584a787d6 0x11dc263c77b0d2a 0x1dda26dc3790776)) (q (w 0xc6452c445588aa 0x11541dd84c708de 0x120c26d8a3b050e 0x128c10e821f090a) (w 0x5dc00180a902b2 0xc081821f07de 0x11dc0e641038092 0xad4287828f107a))))))) (q (q (q (q (q (q (w 0xd9449341cd8042 0xeec251c26107df 0x1d6437a871f0276 0x153c425832c89d3) (w 0x1df44f083eb022a 0x1adc34c83790eee 0xfac09a432d8e02 0x1bf434a80e704c2)) (q (w 0x10c423b84f98776 0x13e435945038906 0x128e25186fa89f3 0x104c4d7834d1349) (w 0x1bfc2538682869b 0x9841a686bd0de2 0x140c27c89270946 0x1214241832d0776))) (q (q (w 0x1b2251c0a906ca 0x1c9c07383eb069a 0x1a1c37784030e4a 0x120c27484a30d4a) (w 0xb1a036c0a9090a 0x1d62d087b900ea 0xeb427282df1431 0x1d4c03a85cf0c46)) (q (w 0x4c45618189031a 0x1a3407383bb04c2 0x1aac3ac86f50e3e 0x734036817680eb) (w 0x40c001804902b2 0xad418a850e8263 0x724236418d8042 0x94430e84330016)))) (q (q (q (w 0x1f941f7825910de 0x4ec3a9875506ca 0x12820e6c4850906 0x7340bb43158392) (w 0x1d6438f83bb031a 0xc02480a902b2 0x10c20c6c1310206 0x100c1cd81cd87da)) (q (w 0x5d401082b50a1e 0x2a21f6c0a902b2 0x121422a44a18736 0x268a250c0a90942) (w 0x17ac3dc8151019e 0x1a541f581150812 0x120c2188477094f 0xfac25e44f98152))) (q (q (w 0x13e61dd84f8897b 0x129e0548483094d 0x268c281c0eb0b15 0x129e25383150a2f) (w 0x143c25b83e3147d 0xeec25345358a16 0x151e10784d2894f 0x120c359855f86ca)) (q (w 0x128427c84a70af3 0xfb40bb80a902b2 0x1240818131031a 0x79416341038006) (w 0x148c2cc81319586 0x1a3c30085510f12 0x39c567864d02ea 0x1c840ac86f71066))))) (q (q (q (q (w 0xfb623b8874831b 0x142250c21f1476 0x201c028c4a104da 0x21d2250c4f704ee) (w 0x63425081770abe 0xc08186ad0e9e 0x232001c0490152 0x102c08f83c5078e)) (q (w 0x1e243f981530812 0x16642cf80e301be 0x236037856b159e 0x23fc081c20f037d) (w 0x19240ba868b055a 0x5643798829011a 0x1c7436187430e5e 0x6fe3a683e90e96))) (q (q (w 0x12dc53b84131231 0x13ec15589828943 0x1d143a384a109fe 0x1d0c39784850906) (w 0xf141e383570e9a 0x17ac31984090816 0x1d341f4806f044e 0x13fc18e8632894f)) (q (w 0x120c3a287470942 0x5d434582ad090a 0xfa40df84a70c92 0x1d2c38e81590e9a) (w 0x47c1e3888a837f 0x1e5c25b815309c6 0x38c06f850d0f12 0x16741f183e707ca)))) (q (q (q (w 0x23456782b50b32 0x19240bb806f0ad6 0x1b0c3a1872f02b2 0x37e354871d0e82) (w 0xc76241855f0e8d 0x1d2c379882901be 0x1d0439f86a9037e 0x37e05480490006)) (q (w 0x110c287821f0041 0x120c3a2874708ee 0x6fc0bb82b5090a 0xc3a0873f0d52) (w 0xc7406f80a90092 0x1d0439f86a9037e 0xe05480490006 0x2b1a010c44f0931))) (q (q (w 0x2a024c27101d6 0xfa432540df8336 0x13d435c41778cb2 0x128602a8128837f) (w 0xfa4046c2610119 0xfd41f882e289eb 0x87c2098a3c87e3 0x83c436825487eb)) (q (w 0x16dc32c44f984da 0x7ac323864f0c86 0x157e241806f03c6 0x161614f80e70561) (w 0x1c2c37a864b0eb6 0x16462d682ec8b17 0xfa43bc80870efd 0x120c242858b0b22)))))) (q (q (q (q (q (w 0x1f6a2d1c0a90abe 0x1bfc3c181210aae 0x170e2c587150caa 0x1104567825909e5) (w 0x1bb4388864301ce 0x4844b187ce8bcf 0x17b624285ad0bce 0xac4304829b0669)) (q (w 0x39c109854f159e 0x1c6436887030f9e 0x17b40bb83e90ee2 0x157c2d185c306de) (w 0x120c242858b09ba 0x161438643358152 0x16163b386f70c9a 0xc0548159066a))) (q (q (w 0xd5412d808e8b47 0x2844102827d159e 0x78c09d875301ce 0x1d4436287310c96) (w 0x22922e1c4850dea 0x1eb42a786550b12 0x1944329878f0242 0x1bc0f580e70c86)) (q (w 0x17b6241848511ca 0xec438a881d05e1 0x28442f387ad0aa2 0x1bb4388871301ce) (w 0x2a42f685908bcf 0x2abc4f189528b23 0xf8c4aa88b108fa 0x164605484cb0b22)))) (q (q (q (w 0x96c3f28355011d 0x1dec10288790882 0x1b3439c876d0eea 0x1e242cc86550dfe) (w 0x92c0f482848beb 0xbb20f4c0e70426 0x17d40f485f78056 0x15442c485230b22)) (q (w 0x179c09087cf0a9e 0x121424185c30bda 0x10022c8c0350152 0xa5c3af827d101a) (w 0x39c158848507da 0x5642c886f70c9a 0xc01a85a30152 0x6fc14f86308b47))) (q (q (w 0x1a8c2f3c44b0d72 0x2a40ac85a30d5a 0x27e43a945a38006 0x2a4242870b0eb6) (w 0x1c44156887a8bdb 0xb12305c7190d0a 0x16242cc828303c2 0x16da316c54f0f12)) (q (w 0x1be4378870303d6 0x484316894702a6 0x120c2f6860b10c6 0xc3a330c0a9090a) (w 0x1d9c37b868f055a 0xd405488770cc2 0x198623b827c861f 0x1c44389869786ca))))) (q (q (q (q (w 0x1d4c1b2827c8d77 0x219a36fc4850276 0x21940f486950f5a 0x18b42c48523053a) (w 0x12143e2854f0aa2 0x1bf2374c1210906 0x1b7c37486fb0d2e 0x2a424284830d76)) (q (w 0x1ae2187c035061e 0xa741f586310896 0x1ab4355867d0d46 0x5642d18175061e) (w 0xac2187c0030152 0x23fa2d1c0e7052e 0xeec45446318f16 0x1bb438b86430e32))) (q (q (w 0x19642b587848d77 0x1e242cc862d053e 0x39c2c5878f0242 0x1ae41dd89b28dd3) (w 0x20b43ed46eb8d6e 0x162c37486410e06 0x162e01a86bb0dd6 0xd42c585850d59)) (q (w 0x162e1308ace8b0b 0x1a8c38b88e10c85 0x162c32546bb8dda 0xd343c0458b8eb2) (w 0x12141cd87770efa 0x984098434d8906 0x162409081e9069a 0x16642a885230a9e)))) (q (q (q (w 0x39c2c587c50f12 0xd361aa89268263 0x167c21887f3081a 0x18ec1dd82610ad6) (w 0x1ec2098c1310d6e 0xa6c1f383e506b2 0xb1420487a70532 0x95c3c485990bc2)) (q (w 0x1a84320882d040a 0x1be435e86f10dea 0x6343a746e98262 0x161435d86e90d5a) (w 0xd418780a902b2 0xd7c342418d8006 0x1b443147a38e2e 0x1e8c09087c50c5a))) (q (q (w 0x2b22036c0a900ea 0x1d3c43487c5053a 0x1b4419870d0d1e 0x29ea036c0a901ce) (w 0x1ecc14e87a38c5a 0x20b434186f50242 0x2a403686f70dda 0x9844de406d806a)) (q (w 0xa741f587ad8776 0x1ab435086a30d56 0xd4036867d0d6e 0xc3c0c6817500db) (w 0x1ca20c6c00302b2 0x1c94393830f810e 0x148c242848303d2 0x1f142a785510b12)))))))) (q (q (q (q (w 0x1bbc38f86a50242 0x17c39447b382b2 0x100c0f487250e4e 0x162429184850906) (w 0x1f14396854f0aa2 0x1c7c45486a50242 0x1cac1dd87050152 0x1bbc05481590f66)) (q (w 0x1c8401a86450e0a 0x1ca202fc003031a 0xec43928727133e 0x974242848303d2) (w 0x1544291854f0b12 0x1bbc38f8113128e 0x97438f47b38d4a 0x1a1c3d9872b0776))) (q (q (w 0x17c0ba86a50dde 0x5640c687210e0a 0x17e00180350152 0x110427980ff1361) (w 0x63613884850e22 0x110457485b90fc9 0x121424187110e26 0x17c0c680a88f67)) (q (w 0x1214305418d8006 0x121422087528c17 0x48431687ce8f83 0x1214429829f0f82) (w 0x1fbe4c589e28f93 0x1dfa3fec4830eaa 0x23dc0bb48078fde 0x1e242f08409100e)))) (q (w 0x12a43fe81210f9e 0xf2c12984d90422 0x13cc27783b101fe 0x9c40ac855f0f92) (w 0x3e4c0a90906 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,102816015458457),(6,309519770017737215563647942678),(10,20771215915279992755492794126762762269),(13,12483739734),(14,343045835717441516694462399482777986924561),(16,13960290480),(21,14564114486),(22,1094477526137757831),(26,1523798),(29,2039953),(32,1116992773347090489),(33,136349642858551),(35,122406174417886809864421391),(36,136901479833735),(40,5132063704809771594300542982234208),(43,100617126535307),(44,101167352119471),(47,100067236389017),(53,309521583664748077786442694688),(54,614074481251559251543666991136),(58,614073271366162131622511894560),(59,10552181672741024563231),(67,136905507037415),(68,26296202859679909463449626),(70,11053721301619726183210795354219865268137601785873),(71,214768032062890090241803503869556212477074084810858510),(72,842273746169585817),(77,819738700904062999),(81,96768768458887),(82,156547503123621811077211596800598703620128),(83,9335115477815303315601),(84,1425454),(85,282270278373146871828672757766),(87,14020088509751603503195),(95,116010960470195),(96,6567734527056520831059),(97,1121515066819469342),(100,1121496924475891865),(102,116560246309013),(106,11677818966),(111,100616522317962),(119,12215058583),(120,1099011912359174291),(128,15435776047),(129,97021647142858652949905440),(131,133606435250206),(135,1396214301983170582),(136,123615100178952994481725446),(139,85768014356507),(140,53332085841953),(145,3288653839),(151,139104933011672),(152,42041865760835721070189446368644685856),(153,136904701575352),(154,1967621539120206901572308702584854),(155,1116946039942357079),(157,139104126451759),(159,106394622148047674742071328),(160,76171514154704675972505779),(161,56825417187140972093505674),(163,136904700764249),(165,16711360601),(173,10551785325185745502233),(180,1179681),(182,11806208973588706598929),(185,9664208929),(187,1134986277444886544),(190,10994736874783114616842),(192,11806208971939372072975),(193,1393959929387813417891734286796725465397977120),(195,1819509228529090594),(198,1121491975532650554),(199,1751929944948400134),(200,1751956333227466758),(201,1324114369164140550),(203,12986944724339748241437),(207,7627057597232179598503592690384928),(220,100617059221646),(223,138544975421470),(224,197919140266056),(229,96217066496134),(230,23112637534524342613922756106083364027620970061856),(235,1040432681274704047),(241,648567827518971919),(244,6369444173130808762021906334605338),(248,9298280510623912345686),(251,20771215838527408162140296918876635142),(259,26218462391824194116772591911749268162369934278673),(260,189339731454007866724775831885711806506977733390893087),(267,15503851696),(268,11289920813158069854226),(269,11289920815357093109778),(274,1139544311153205436),(275,8782746403266620561577615816794126),(278,846779546028187787),(282,212523165492200682788326650029407069528578917757329434),(283,114859759342597481028821024),(285,599200761525051725112798347286),(289,1094498967956816050),(290,160950341171361687691292172326),(299,86441553675605619815735313),(302,240187873930778806523334483997),(306,11806208973589042167833),(309,12454916287373606468792605399887529069493887421345535537438737),(314,1433735),(318,136905037242576),(324,76473745663668021468938393),(325,846779546229424262),(336,63169953139549035506647062),(337,127558852821167),(338,1896143544348737592),(343,12550791307),(344,19647258389713345988182033),(350,309521584107519482296655028257),(351,15435743279),(361,71783342245759839090456752598058008593),(362,14794739153262386675778),(368,343045835717441516694462611171752354177056),(369,15052993570294320398402),(370,1468229558448218118),(374,16711876761),(376,12618090910408166268950),(380,616563959642325039357987618848),(381,338952311890072689249079565120262564479007),(384,1094503917571219657),(385,794833976715825522382461141024),(387,15839338672),(388,9335174031207529119901),(391,1121525515334598720),(392,71334113280340985171607584),(393,1486246156249423882),(394,129758144192651),(398,139097952403503),(401,1094503917571219669),(404,139103993389232),(405,139103993036893),(406,344406965083643878845541934146982460973088),(407,15570960559),(409,13624279181),(410,2810232847160554501939649069505153598295900191),(412,5801155427461321985286155127750687),(414,1058470170803527855),(422,71331087865690260811218976),(431,299610809315886946104511815709),(433,14228791441),(435,12618090910408166268998),(441,1010189298781429888547734175761),(442,67132504457823135167063773071087501341),(443,8458542304514273450104985848602655),(444,1139547061072363626),(445,4464634531228745654297),(448,4929076197964259311402549520973838),(450,1121493071084306448),(451,133605830836370),(452,6368958896100940945220406138470442),(453,37782510927659966457446429),(458,14832787602),(461,1139547061072363567),(466,73752592536779443454320793),(467,338951813388942585613969875524962543206431),(474,41209759698730543755411676444498329631),(479,34564025155051493782075139429155201046),(486,1139541007517171728),(487,309521584070535900715809177632),(489,1585388571379564576),(493,127008761110663),(502,139104127139936),(503,71331973458028434863620128),(504,123314123386407213708361757),(506,76171477315286115515064503),(507,73148683092331539253846155),(508,11806461196059701379097),(512,1139540462124204220),(513,139104126238767),(514,133603213631638),(515,41210976598737292929888115818592722960),(520,197919140020271),(525,3579060201952221806617),(530,127005405601927),(536,139104126099486),(543,931043344219167655751412547668),(545,626472622208483092661764014127),(547,136904701657289),(549,16980582430),(554,1117022459691728998),(556,5111781311828849948086294111469702),(558,1058470170803429515),(559,127558852468871),(560,12654903332112488210463),(564,284753715345052498618726211606),(570,32947139744644019104612386),(573,139097952436271),(579,511805285337479959051515661745160391819330),(583,69823841845915484492710030),(586,139104060145757),(592,85772310036623),(593,344406965083688455568727407884993806475296),(595,2810148456633860193134037408248683272341807121),(597,117570471175457090184601610),(598,309521584070535900715876286496),(605,13872496542212319518776),(606,29319808829410534100279318),(607,111612913737874),(609,188022327369750),(610,13724918087124272185396),(611,40213893342610292201050490906226647072),(612,12282175623),(617,139103993200816),(619,1117027414004564156),(621,344406966300789012231338767720013768613920),(624,139104932446294),(627,15089999657227778498594),(628,5132063702994832951020655477121056),(634,11419330872861255654853329821421858999441291468817),(636,936849338075889809),(641,100615582834826),(644,15704178735),(648,8965964399367460831366),(649,14351864145614343323654),(650,136902889373849),(651,100617260572810),(652,1747451634491162658),(653,282280554242613596177798807570),(654,14942159955973048975366),(655,15089733908562725388294),(656,1842027226665943074),(657,3449143),(658,3481903),(659,3514655),(660,3547451),(662,9335147005214604083374),(663,8276094665860160089353457924046865),(664,139104932962457),(665,15704899648),(666,626468993438280442822187745312),(667,3481873),(671,3449113),(672,3514649),(673,3547417),(674,4237620729222082590808693960461634363992670240),(675,139103993200785),(676,3416349),(677,139104931725359),(678,284753715345052483775252078606),(682,34760011924705551143452694),(683,13154908695904689285198517600047065258824632057873),(684,284381915453586273115894354248816093917975115947311130),(685,1787984031137497122),(686,1805998429646979106),(687,623978000163542916935270522895),(688,11745443979),(689,6457108103609828458526),(690,100065759379479),(692,1441255788969852960),(693,96718529974000387191210001),(694,2711851),(695,19647258443769736931434535),(696,3383607),(697,3547439),(698,3186995),(699,254561619508853917268165880032996651958288),(700,139097952083998),(701,127558852591793),(702,5050894460773731803735194545209366),(703,15503999111),(705,3547447),(706,623996740063656295279324684320),(707,3383611),(708,3416379),(709,5030394135640157720440648115675158),(710,29319845736440270149992480),(712,344407131318337379578908316484553916284959),(713,307039355139028688265558638620),(715,27808651550416138681237526),(720,3547457),(721,467967631384774815498836893713),(722,2028466291749516060052333485178886),(723,1062978719843827886),(724,2515266406971510306941989988876316),(725,14942313105852063088706),(726,537320986753730234229943689230),(727,309517654212968340240143417392),(728,1425511),(729,16712106168),(731,20771337617174625256993328191460687903),(732,139104933028049),(733,30226244908203468663570448),(735,136904701575321),(736,824242854582960266),(737,344407131237113634447169371830201406980127),(738,136904701657304),(740,284755528881373903497283764246),(742,3514711),(744,3383643),(745,2842911),(747,3514715),(749,1425515),(750,36573843362462369485094960),(751,10201538649),(755,75259211232127380304953374),(756,3732416480631746550397719739105311),(758,5111783770481255582129262065885216),(759,1896081970556502072),(760,127005942538415),(761,3481959),(762,14413776656281203295162246958747775247524361553578989050912782),(763,136901412724790),(765,27506309415048039130251290),(766,13959536745),(767,136905574121680),(768,86441553801710807428620317),(769,16926990841650492131713038),(770,134156727894237),(771,3383667),(772,3416435),(773,41875732647777005562614635268080525344),(777,127558852821169),(779,133605831123122),(781,1094478076094660755),(782,101167352135815),(783,1135035764528775372),(786,1292583126337929242),(787,15503589521),(789,9335174018565091754189),(790,86742825904327641916506138),(791,34760233285634986286137366),(792,10588994084000590200861),(794,127008761127095),(799,766322608178144250065939670140614936123505058641409613838),(816,1139547610694869200),(832,188591533959583534422745192472613929654299446359621663),(843,1139547610694869137),(847,15703859230),(861,5030498150411666273208942194974752),(873,96768768655505),(874,138554908754137),(879,1139547604653916207),(880,9298280542513307263160),(881,116009685147786),(882,106394807241541537069989920),(884,42041865854933369303292783118577426464),(885,76171476657679193709215774),(963,14832836817),(964,3383583),(965,2629919),(966,1445673074652561430),(967,10551947470165694996502),(968,86447346525242053827764246),(969,19647110820264355939139598),(970,102816283074587),(971,3449209),(972,1040432681274515591),(973,36574286156377732283760672),(974,837722313356206107),(975,1094503917638443206),(976,8117414157133615882380),(977,160950341171330158094645977114),(978,36574286124865180886564896),(979,12986944725439260139551),(980,2892063),(981,3088695),(982,299610809352780439751368302624),(983,127005405601962),(984,247613398103517356856889933858),(985,9335173999871178260527),(986,12282380438),(987,139104060145840),(988,3547423),(989,1089973376754573487),(990,1058448728514674830),(991,1094477526070378553),(992,136904834760751),(993,106394622530856391981580320),(994,86441553801713007995387935),(995,708131022280062442320593084447),(996,2810232847160574784351670905067874810713301023),(997,828762948696744083),(998,101167352135703),(999,10551947470165694996494),(1000,86441775180659589822799886),(1001,14564303000),(1002,1094477525801844870),(1003,29319661219450040407744537),(1004,11437526296992653131814),(1005,2535541388330389455694742132350993),(1006,15200554014284406333471),(1007,10551974489564368805902),(1008,37781330205425513064038426),(1009,1135044010865787056),(1010,139103993397456),(1011,1044962122311065775),(1012,9187496418302530863150),(1013,139103993348298),(1014,19647258394216945615552526),(1015,1121525514999898265),(1016,1139513522008596634),(1017,3514721),(1018,2892097),(1019,1445708812874547232),(1020,29319845686869884500394006),(1021,2810148456801271348098243458774872843102986272),(1023,102814874558598),(1024,103366643761299),(1025,11806461178467179749408),(1026,2580767),(1028,707150362641645626),(1029,1099011913835569335),(1031,16644243545),(1032,36574286084320138514333728),(1033,2629943),(1034,1445686270402805782),(1035,11419096710952285698467008421210187532004543946769),(1036,2810167),(1037,1292563883072208918),(1038,3449175),(1039,2810143),(1040,26599578080260235488083990),(1041,3383639),(1042,3088727),(1043,138553901154351),(1044,136351656362041),(1045,1040432131183337622),(1046,136351656386614),(1047,2892119),(1048,3416445),(1049,136351656443961),(1050,14315123807345938333762),(1051,623997042332009197836531081340),(1052,1139547611231617208),(1055,842269349062525062),(1057,1062978718233223343),(1058,6715317470896962609180),(1060,1540364119910842390),(1061,3416411),(1062,2842967),(1064,1094503917571162290),(1065,1135044010932404326),(1067,1139547611231748312),(1068,136904834859094),(1069,15503769775),(1070,1040432130981437511),(1071,1040432130981970062),(1072,1089997560506671187),(1073,1134992872366907451),(1074,8486340029205837258813),(1075,8929061886975671803965),(1076,85768349671451),(1077,6715317452202982998039),(1079,842274297670213779),(1080,14564270256),(1082,15704899680),(1083,16912711773),(1084,11806208971939372072977),(1085,616563959642325039907743432736),(1086,138554170474672),(1087,138554170089648),(1088,1715907196183052320),(1089,37783211921949166198521888),(1090,37783396497499936803749944),(1091,68725987057750),(1093,2028448957264014187361744988487686),(1094,247607957051759257103510880262),(1095,1135043453593067613),(1096,13872496542762679066649),(1097,1135043453391888414),(1098,102816283836477),(1099,1089954680358510679),(1100,571996609764109550677930729494),(1101,8633913992245169733770),(1104,4612122915974116933661),(1105,1736913),(1107,9298280528216434114662),(1109,139103993348266),(1110,1058448728581857422),(1111,849303339624973870246088081440),(1112,139104597401820),(1113,66524279136286),(1114,8357145076113027251948350610014240),(1116,11745443982),(1117,129757875929289),(1118,15570960569),(1119,138548934877277),(1120,837770698042949747),(1121,1693481561116835896),(1122,1396207697464320022),(1125,1933520),(1127,136904701427878),(1128,1058448728716075162),(1130,13872496542762007986201),(1131,113643639274792352479641625),(1132,1094477526070509718),(1133,1094477526070542490),(1134,10551947455322220896270),(1135,29319845722916825407553568),(1137,16712106200),(1138,6715398548333900587023),(1139,1585381974309797920),(1140,96768768655375),(1143,10551929440923711389721),(1144,11585118260681431556122),(1145,1094498968359362743),(1146,2454411749008239845541545320333334),(1148,1099011915513651410),(1149,1292566082363932698),(1151,11806479192865420607517),(1153,134156727894228),(1154,136904701509808),(1155,29319698144468883111936022),(1156,931027631282565655659077173273),(1157,29319698112917294823981078),(1158,10551803340134145040406),(1159,1094503917571096746),(1160,12765709902292852490266),(1161,29319845736440270149648410),(1162,247751485599902394381473410793774451515418),(1166,96218408689806),(1167,8634116660276386717862),(1168,94907170881870340119027738),(1169,1396214294534086678),(1170,16926990841650492131721238),(1171,71334297747781722267123744),(1172,55917283791708376690819104),(1174,8966176068551625236614),(1175,4464548965583463874585),(1176,26599578080272879938953242),(1177,96218677297287),(1178,26599578134303431016497166),(1179,1950088878576943126),(1180,8486439133692984148102),(1181,8966176068551893532811),(1183,15503999159),(1184,133606435250359),(1185,1585386372356341792),(1186,13651113095329869389874),(1187,10551929453568162258970),(1188,136904701657271),(1189,2515308503280075497729613917339700),(1190,100617193570454),(1191,123615100291544634567647238),(1192,127008761045127),(1196,11806479223652350337056),(1198,5111617867775685782271660938100768),(1199,117269494144196338226946082),(1200,1950162546862784544),(1201,1292583676697788442),(1202,16712040656),(1203,122407096840658888262115334),(1204,98416425255046),(1205,11437373169657520209951),(1206,3200495887801377119961682754070249650040094752),(1207,11745411214),(1208,940939013525403965817992208413),(1209,1292568831210225696),(1210,1139544860908806301),(1211,12618009843415447429145),(1212,846779546095444138),(1214,122105197422654854925770786),(1215,13318999627365622546498),(1216,12617969311018800898073),(1217,269902968788159846498022473772),(1218,269902968788159846498022473789),(1219,31738066351074601230237730),(1220,13651113095330674655303),(1221,15772434637),(1222,86748101947868244244430873),(1228,139103053611165),(1229,4828247463550381470641513939828489875959832582),(1231,1121529913650503896),(1232,11806353092076122865689),(1235,1558361479949549659),(1237,122106119917491674992246818),(1238,55917431365663165390487584),(1240,127005942538390),(1241,37782510927672060481372190),(1243,133605831155925),(1244,37783211944482009621430304),(1245,264157379021342216462800895761574168494240968395186182),(1246,29319845722916825407619104),(1247,1589806406616678432),(1249,1089973376754573478),(1250,770036487831918451533405421600),(1251,128104917229738),(1252,1855518784363036704),(1254,1058449279075721355),(1256,41874373652053834883035719709359464480),(1257,96218677125262),(1259,1094477526137757862),(1260,139104597278925),(1261,8929061901822569136274),(1263,93696068076206599713513494),(1265,136903761952921),(1266,11806479192865622130720),(1267,11806479192865622065184),(1268,1089974476467519658),(1269,3579060207452397232153),(1270,842273746773524627),(1271,136904768684215),(1272,139104932946136),(1273,139103993200745),(1274,1090000317876617386),(1275,129208119345182),(1277,1445708812606111776),(1278,127555698098265),(1279,1094478076094898330),(1280,1825580289944514897476308764278790),(1281,2329486767356351424437063343924869841002446768916767563810),(1282,1139547611365736648),(1283,941301804506161199),(1284,941305103041044527),(1285,8296213655892576140887563882962958),(1288,10551929453568162258958),(1294,96718677547955175890878481),(1295,136904701657254),(1296,136904768684240),(1297,1121523865128444088),(1298,139103993274572),(1299,100617059246230),(1300,49481848905753),(1301,1099011912292032595),(1302,136905037054153),(1303,1139547611231699156),(1305,12617969311018801094687),(1306,136905574211810),(1307,26296202859679909463449614),(1309,1139547061408858300),(1310,1135043461848514738),(1311,36574286124867380446691360),(1312,8523143442064859005063),(1313,1094503917571063974),(1314,1094503917638443174),(1315,12416573610),(1316,139103993397424),(1317,9297978721614351261750),(1318,129205167136943),(1319,1053944579198673062),(1322,9298217461876853522571),(1323,96768768532615),(1325,136354877866031),(1326,100616521998366),(1327,15704317982),(1329,128655344214191),(1330,136905037242544),(1331,139104597401788),(1332,15637799054),(1333,138555177124016),(1334,128658095595687),(1335,6936818041062713122950),(1336,96768768458791),(1337,136355146301543),(1338,1134973634403524694),(1339,1135040155125456982),(1342,846779546229465235),(1343,1058473471016042667),(1344,9298276039463032807607),(1345,128658095661223),(1349,103367400738063698075312153),(1352,1094478076094898346),(1353,896317493198766215),(1356,103367622207080622914215958),(1358,101167351849095),(1361,1040432681274720431),(1362,15237528568874922598422),(1364,127001244287006),(1365,9298280544163245916344),(1366,11437499272096421175318),(1367,15705358383),(1368,85765866643483),(1369,10552240204141474078734),(1370,1139547611231748280),(1371,100065758928919),(1372,66498447197151379519078544),(1373,6862891406993494630427),(1374,102264782405655),(1375,15570698385),(1376,1441231052038701103),(1377,11437373169657520111647),(1378,11806208974138932191257),(1380,710595718614070529746301829142),(1381,15435825199),(1382,9187537021627946107033),(1383,19647110815760756311769105),(1384,1040455770549117094),(1385,15503999151),(1386,842259452384067718),(1388,15705358422),(1389,8633913992245169700999),(1391,828762948562706567),(1396,136905574113464),(1398,136904701657263),(1399,15772262570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076017 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ba422085b90921 0x1ff632883cd0b73 0x9e44a284410ee9 0x154c304852503de) (w 0x1f3c2f481890a9e 0x20e43e084b71386 0x121413884f309e2 0x12140ce875284f3)) (q (w 0xf8c31589e2900f 0x17843d3840906aa 0x95440387cf0f12 0x1bc13c83b101fe) (w 0x120c3e487fd040a 0x9c40548159090a 0x63402f8003006a 0x9e6316815281ff))) (q (q (w 0x17b42f481210f45 0x17b6054887710c6 0xa7443286970d29 0x18ac3d185e88c57) (w 0x120c2f686df0242 0x5d4315c0a9090a 0x9c4001815901fe 0x179a07fc18d00be)) (q (w 0x2aa4358469782b2 0x63407f86968dbf 0x241456540ff8152 0xa7c2f482011412) (w 0x1d3c13881590ece 0xfb42dc875e831b 0x2a40c685b9890a 0x3fc386805f04e2)))) (q (q (q (w 0x3fe07f86ad0006 0x22820c6c3bb102d 0x5d434288dd03ce 0x17ac3dc818d0c86) (w 0x1afc0ac83e90812 0x1a5e1dd870f0e0e 0x14b40ce826d1385 0x1c4c34b87190f47)) (q (w 0x2a424284830e22 0xc01a87170e16 0x1ec234bc0ff00be 0xd641ab840907ca) (w 0x1f3c3c4808f0bc2 0x1e143ad86590776 0xa6c39e87710da2 0x192a3e4c29f0532))) (q (q (w 0x191c32786590b6e 0x193e241820503c2 0x1d6c4a783bb0a5d 0x192c3a886c50e62) (w 0x1fcc3e881530eb2 0x3942cc859f0f12 0x193c3e487ed058a 0x20c44b8452f8abe)) (q (w 0x60c34c85870ba2 0x1cec3b787590f0a 0xb141dd85990b36 0x60e43188bf11be) (w 0x79c5598ab10c59 0x14bc0ba88630306 0x6744e1455f82b2 0x1d4c3d187548c9f))))) (q (q (q (q (w 0x193a3e4c483090a 0x194c32888078a5a 0x1ddc403877c901b 0x1ec2403c483090a) (w 0x11dc39b86cb0ed6 0xf9c1f283590a1e 0xeec20487a707c6 0x95c3c485e1100e)) (q (w 0xa5c14c829b101a 0x2a424184850bd2 0x249c1aa87a68533 0x95c32b83cd0776) (w 0x16642cf87890fe6 0x120c14c8259058e 0xd543ee42998152 0x1f3c1dd84970f12))) (q (q (w 0x8140f38657079a 0x5643e482990402 0x3fc34b855f00be 0xc0548483006a) (w 0x1f7622287e48f63 0xf8c052480786ca 0xeec23b88670a1e 0x19fc34c86950a5a)) (q (w 0xa5c14e88650d12 0x161c0f58282901b 0xb1431685990fa2 0x121423d8121101a) (w 0x125a40bc0a90906 0x20ee100813b140e 0x20ec090880d0c59 0x5d440b81e71566)))) (q (q (q (w 0x56424284830f62 0xd407f86970abe 0x1f822afc0030152 0x18b43e781e703d6) (w 0x272234bc29f0242 0x95c327878904b2 0x1c3405481590c9a 0x20360d987e48f63)) (q (w 0x1d3c3d88365092e 0x12143af852d07da 0x1ec600180a910ea 0x205e1008a0909a5) (w 0x1d9c05488750f62 0x157c386874f0d2e 0x17c00180a902b2 0x1ec626986948abf))) (q (q (w 0x1086210841d09bd 0x12dc14b89290c9d 0x2941f188b10a1e 0x1ac435981070d6a) (w 0x1aac24284830862 0x1adc1dd86a70d3a 0x2a40ac86eb107b 0x3fc02f8003006a)) (q (w 0x3fe2af86ad0abe 0xa144f181bd15dd 0x324220821109e6 0x1c9c13884850e4a) (w 0x153c2c481210906 0x19140ac871f04ae 0x1f9400a872c8abf 0x3241b284410422)))))) (q (q (q (q (q (w 0x121424187250e4e 0x5642af81750d0e 0x2a438d86c10e46 0x3fc382872100be) (w 0x1f7439340158006 0x121424183550e4a 0x1e2439685e1081a 0x56432282570fb6)) (q (w 0x23c4396405f8e42 0x1ca43e7852d03d6 0x1c9439387b90a52 0x121424185eb06de) (w 0x1a1c1f584091226 0x1c7c090805f02ea 0xeec38280a902b2 0xc01a80150e56))) (q (q (w 0x3fc35280ff0e42 0x2ba425b85448007 0xa9c12c88310bc2 0x1e4c2a787890556) (w 0x39c508875b0562 0x1cc40b586f50b86 0x814242875303c6 0x2b3200ac0a90c96)) (q (w 0x17ac1d887a706aa 0x54138822709e6 0x192c3e087530eaa 0x12140b5873f03c6) (w 0x196200ac0a90906 0x8cc3fe8ae90ab2 0x178456182c504b2 0x212c41885230b32)))) (q (q (q (w 0x251c2a785510f12 0x17e328864702d6 0x92c16282111129 0x15443c485230b32) (w 0x31c04382288193 0x3fe4e682910286 0xad432c817710f5 0x4340a1c0ff052e)) (q (w 0x1924328865300be 0x239403781e703da 0x2a4241848502d6 0x78e1f4896c80bf) (w 0x10242d68557114d 0x54c3c485e109ba 0x1e7c3c1422982d6 0xec449882f105be))) (q (q (w 0x1de4429877f09e6 0x2074073822907d2 0x95e0b581530aa2 0x1d3427983e91285) (w 0x1e242f0825710b2 0xbc212bc16b02a6 0xc2407385f50296 0x120c24282570a96)) (q (w 0x21e412c8551103a 0x2a40a987890b32 0xac099425782d6 0x21e412c82570df6) (w 0x1e242cc80a9090a 0x95e14b816b02a6 0xdbc17883b10af9 0x10e432a840f0312))))) (q (q (q (q (w 0x2c1748087086a 0x11044e680ff024a 0x1944329864101ce 0x121414b82570c92) (w 0x207400a80a90906 0x5ac02f81530aa2 0x96c0f1865881ff 0x191c31e86410ffa)) (q (w 0xb0c10282590c92 0x1e242cc80ff058a 0x120c242816b02a6 0x3fe02f80150152) (w 0x23c0458359006d 0x14ac159818503b6 0x259c28981e30b2a 0x14dc0bd818b0986))) (q (q (w 0x15442a980c9103a 0x43413b80e71422 0x964102811b023e 0xde0b588790466) (w 0x96401b854b03e1 0x2a4242816b10f2 0xde08682970522 0x28442a5827303e1)) (q (w 0xa4401b85990f12 0x12140b580f5052e 0x1d3201bc10d0152 0x39c2a5874505f2) (w 0x12140b580370fda 0x194a01bc0a9040a 0x17dc01b86510286 0x5ac02f80ff021a)))) (q (q (q (w 0x2a42418485025a 0xec42bb4037802a 0x1ff4220865909e6 0xa2a02fc6490ca2) (w 0xa42045c21f005a 0x121441b87790282 0x1664162829704e2 0x5ac03781530f12)) (q (w 0xf7207fc0a9040a 0x1dcc4308477092a 0xd54298827c8287 0x110427983b10f4e) (w 0x121410380ff0286 0x89c2f585d90906 0x1e242cc82c5052e 0x8140b5806f02a6))) (q (q (w 0x13ca07fc0a904e2 0x152c42c81438dc2 0xb1414b808b01fe 0x5ac0a987890b32) (w 0x9c44378015090a 0x3fe054806f040a 0x1dcc0c2c9cd0015 0xa440a084c90317)) (q (w 0x21bc0548483090a 0x87c1fb414184e2 0x26c412987730016 0xa5c3f684c9019e) (w 0x1dea0edc86f02d6 0x152a0f1c00b139a 0x2ba425b81e3128a 0x50410884c90316))))))) (q (q (q (q (q (q (w 0x4340ed808b0522 0x1bc113860f01fe 0x9c4437805f040a 0x12142418015006e) (w 0xde0b580a90006 0x3fe39f80e70de9 0x5060b586f50b16 0x10241dd85571059)) (q (w 0x25720edc16b07d2 0x76a0f1c7850776 0x76e0b581530f52 0xecc39d876f0c7d) (w 0x5ec1dd882d0772 0x14942f081ef0812 0x8140b585530f12 0x1c020bdc3e900de))) (q (q (w 0x1be435e86f1031a 0xa4c0de817b1422 0x5040b581db021a 0xcac204417b80de) (w 0x7ba0edc82d0dfa 0x1b3c2c9824103a6 0x76c2b582090ede 0x178443c82c50466)) (q (w 0x154c3c485250b32 0x504241812d04ee 0x8140bd81e300de 0x64c0f741f182d6) (w 0x259c2b981bd0ace 0x43407285eb0526 0x55435e86f103b6 0x78c0f88a1102a6)))) (q (q (q (w 0x120c242816b02f6 0x5ee03782050282 0x1d340c9c4770a1d 0x1d1c04683e307d2) (w 0x1d0c36186f30e96 0x120c0b5817b0e5e 0xfa43e1417b8282 0x1d320edc1e301ce)) (q (w 0x1b0c379874b09ea 0x1fcc0ed872f0e86 0xad415882c50b3e 0x5ac102817b052e) (w 0xf34287417b8282 0x4d41f18177056a 0x195c07383bb04c2 0x5ac0bd86490c82))) (q (q (w 0x9b400e417b8906 0x760b587590776 0xecc16981b104d5 0xfa420483bb0772) (w 0x2a403782270bd6 0x9b417041db82d6 0x760b5801d03b6 0x76e09f813b0929)) (q (w 0x133c4cc88a31175 0x1ddc285850f1476 0x1b920f1c2b506f2 0x76c0f183bb039a) (w 0x120c242801d056a 0x2a403782270bd6 0x2504221401d82d6 0x1d2c3a384a7056a))))) (q (q (q (q (w 0x5ac00e873f0e8a 0xdc0bd8483090a 0xfd432a401d8152 0x191c3258177014a) (w 0xeec32986510c7a 0x22c32a41778cae 0xf8c12c80a510de 0xad41e6850f0a6a)) (q (w 0x18f432b83bb02ee 0x74324864b0c8e 0x2a4242848302f6 0x1a0200ec03702d6) (w 0x214c1d38229021a 0x5ac45f85ad09e6 0x1c0c08a8914806f 0x96456780e70d06))) (q (q (w 0x1214037816b006e 0xf8c0c98694806f 0xec401585ad04ba 0x1a0c3c488dc82ef) (w 0x2b3c43c80e70b32 0x5da0bdc06f02d6 0xdc176802b0b46 0x1bc0b58483002a)) (q (w 0x195201bc01d0152 0x1944329836f133e 0x212c242848307ba 0xfac12e854f0762) (w 0x190431c8339022a 0x5ac05480370c96 0x13843a64037803a 0x1e242cc82c5055a)))) (q (q (q (w 0x1a2c102806f11ba 0x2a401b86490e7e 0xed201bc01d02d6 0xdca0bbc68307d6) (w 0xaa4047825d0a42 0x1cec3b786cf0d32 0xce4130825b0562 0x8140b5817b01ce)) (q (w 0xfac046408f80de 0x1d0c361874b0d16 0x2360b5808f0e5e 0x5ee32b835f0c71) (w 0x5040bb808d0c92 0x740b580a9006e 0xab43448982806f 0x13ec27f841f03ba))) (q (q (w 0x13cc2788853096e 0xec41dc83b306ae 0x23645f84090816 0xd5434986610d29) (w 0xec420487a707d6 0x1214241808d05da 0x236138816b0152 0x89c31985eb002a)) (q (w 0x560b580a900de 0x1a2c1f5814b0811 0x89c2f580150e7e 0x560b580a900de) (w 0x1664162829703b5 0xd641f88a0b0f12 0x4fc1dd88770f4e 0x1b14398868d0eb2)))))) (q (q (q (q (q (w 0x1bc102816b0ea2 0x20343d8413f8152 0x6343d3869b06aa 0x19fc34c86950776) (w 0x120c0b586890d22 0x1df420988f28283 0xdbc1dd87810eee 0xfac1ee840906d6)) (q (w 0x12142418141022a 0x1bc11385eb0bb2 0x17ac09f80a902d6 0x5ac054806f044e) (w 0x16ac1ba8878827f 0xf1c1e283570b32 0x2374204840b0f12 0x1cfc3a5868b07d6))) (q (q (w 0x4fc39787430d86 0x1bc11385eb002a 0x560b580a9040a 0x21bc242848300bd) (w 0x1efc163405f84e2 0xfac0b581e7080e 0x1ee446e864b0c72 0x12f42f580cf0b42)) (q (w 0x17c32b83bb0812 0x1924325863907d6 0xdc0b580a9002a 0xc9c4c24015803a) (w 0x2aa00ec4fb09fe 0xb141258555054e 0x16842c182e5063e 0x147c31985b505c6)))) (q (q (q (w 0xb342cb4037803a 0x24da02fc2c90596 0x7401b863302fe 0xc7c2d2403780be) (w 0x92c1ee83df02fe 0x3244258523021a 0x2b0a064c54f0aa2 0x1e4c2a881e50a46)) (q (w 0x5ac073813f9422 0x6364098ac28283 0x2b0a0c9c03b0029 0xeec130875b138a) (w 0x5ac054875909d2 0xdac47c8780839b 0xc7c17285970aaa 0x147c25b88350b6a))) (q (q (w 0x251c08d80370a26 0x1df44dd840b0192 0xecc3b786cf0eee 0x9dc0b583bb0772) (w 0xde07383e900be 0xaac3b786cf1335 0x237c130825b0bd6 0x17c01b81350812)) (q (w 0x1cc073816b07d2 0x634163403780e2 0xad4053405f82d6 0x1df43c280c988ee) (w 0xdc02f82610eee 0x120c0f381ed039a 0x1fb20c6c0a9090a 0xf620edc16b1406))))) (q (q (q (q (w 0xb8c262831f06de 0x740ed84e70c2a 0x212c07383e90816 0x1e242f0854f1062) (w 0x96c130816b1422 0x29a0edc3b30772 0x12143bb82b50736 0xfa40ed840883bb)) (q (w 0x1b3c3ac81dd0f0a 0x120c0a082610ede 0x5ac50887890bc2 0x28442a8881d0986) (w 0x5ac05480e7031a 0x61c4b38150831b 0x99c2f582ab0f72 0xfa409a840911be))) (q (q (w 0x11c0c341dd82d6 0x237c07082a70556 0x32438183e903ba 0x120c0f386fb0dfa) (w 0x1af437c816b090a 0x2a403986f50de2 0x257c4d588de808f 0x46c07285130a3a)) (q (w 0x25640a98155023e 0x10242f585a10f72 0x1bf20c3c16b07d2 0x121424186fb0192) (w 0x1c0402381870e06 0x1af437886f5105a 0x54054818d0df2 0xc7c41a40478326)))) (q (q (q (w 0x53c25583c51222 0x102c124840905e6 0xfa42b885d10fe6 0xb1c3a685990b3e) (w 0x5ac0f381ed063a 0x1c436187430e5e 0xe020a7c73f0193 0xa4c1488a77037a)) (q (w 0x54c205810d003a 0x167c3c488310fe6 0x5ac16385990b36 0x1d3424187430e5e) (w 0x189a00ec3c5078e 0x63624287450402 0xb1c00e82970205 0xfa40c6874d02d6))) (q (q (w 0xb1a00ec73f0e9a 0x10242f585a1031a 0xc743a683e9003a 0x1bcc0a7873f02d6) (w 0x2a4023874b1052 0x1e1200ec193002a 0x17c01b82610946 0x121424181e703da)) (q (w 0x1e1201bc16b0152 0x1a64196825d03b6 0x98439d876f0d9e 0x121424180370282) (w 0xde0b580a900ea 0xdc38084a313a1 0xde0b580a900ea 0xc7446e86310e99)))))))) (q (q (q (q (q (q (q (w 0x20a4345816b0192 0xdc39f86f30e96 0x540548193003a 0x72418c8060803b) (w 0x9b4016800a806f 0x1162023c127024a 0x11c13684c910de 0x20243cc8752808f)) (q (w 0x1cd41dd80a480c3 0x3263bb87750d92 0x324081c7990015 0xfa408187788193) (w 0x18603080c98192 0x3ac03e81a71481 0x9b403041038072 0x121413b8127024a))) (q (q (w 0x1e401b40618906 0x1d4c3cc800b00c6 0x25201bc86f0eaa 0x1e401ec365007a) (w 0x21bc01b80c900c6 0x120c242806104da 0x83c3134037808e 0x121401b874500c3)) (q (w 0x11dc20c893e806f 0x8742648a3b0316 0xad40488291043e 0x2a42428483006e) (w 0x13c01e403782d6 0x9b4437812900f2 0x740c980370006 0x2a01ec003002a)))) (q (q (q (w 0x74264804f90de 0x1d1c3fd877c8123 0xdc0b5809114aa 0xc00a801d0326) (w 0x9b40548483007a 0xe7c0664091803a 0x187404ac10b020a 0x2a0a064c03901d6)) (q (w 0x87c4eb83871276 0x1d541dd84c6819b 0x136c09d410b8efa 0x13c066810b062a) (w 0x21bc2428483063a 0xdc0b580a90192 0x64c01e809104da 0x5600e80150006))) (q (q (w 0x187412a80250129 0x5ac19a401d81d6 0x14003812a804b 0xd401d8024806f) (w 0xec2c84025802a 0x96012801502d6 0x24e201ec2b70291 0x9c428a404f80aa)) (q (w 0x94425489c28123 0x2ba448281a91292 0x4ac25f804e812b 0x2ec3e5404f806e) (w 0xd7404a89388193 0x12fc01b809105ae 0x9c4064812b00aa 0xf204ac025002a))))) (q (q (q (q (w 0xd74465833b067e 0x5400180950122 0x1144502403d804a 0x9c44f184f309e2) (w 0x20e40d789c28123 0x33c150409589e6 0x8ac0ce82531272 0x2541d882891386)) (q (w 0x16c25f8037021a 0x9c4064812b00aa 0x8ac0d78ab480ab 0x51407e825304aa) (w 0x254264800b00ca 0x412032c3fd04e2 0x31c0748255035a 0xb5c02a806580ca))) (q (q (w 0xf4138816b0122 0xf601280150006 0x182a02ac27100c9 0x2a42f688bf02d6) (w 0x1a32032c27102d6 0x16642f0808d02da 0x2acc2a787891062 0x1ecc3fe820500de)) (q (w 0x5ac05484850906 0x18ac3d9408d84e2 0x9c4046816b0152 0xd401e802500ca) (w 0x98409a4025802a 0x1c5c07383e90776 0x5ac37687190e16 0x19634b8784807b)))) (q (q (q (w 0x17c046c1cd04c2 0x1bd202fc16b0152 0x1be437887030b6e 0x120c0f681eb00be) (w 0xa7c3c2405f8152 0x39c0a087ed04c2 0x1a5c37a409582d6 0x252064c16b0e06)) (q (w 0x17e05480c900be 0x79c0f2808d0281 0x2a401e80c900be 0x5ac054858502d6) (w 0x11dc1f7403d806a 0xeec13084830e26 0x5ac35d86ed0e2e 0xe6c053877680bf))) (q (q (w 0x502046c48504c2 0x166414b808d0302 0x5ac3e287890c5a 0x201c37e408d8242) (w 0x120c274808d0df6 0xd402f86e9090a 0xf60b580a9007a 0x1d40bb808f02f5)) (q (w 0xd40b580a900da 0x3840fb403d807a 0x16840ee88df12b2 0x17ac039807103ce) (w 0xfa41dd8409030e 0x1c3c38c870b0e2e 0x17e0b586bf0e0e 0x1960b580650eb1)))))) (q (q (q (q (q (w 0x84406380e90181 0x9fc00583ab021a 0xc642c388230fc2 0x1fb41df859903d6) (w 0x1d5414f89e70206 0x12140b5875b0ea6 0xf9c1ad406d8906 0xeb420485bd05de)) (q (w 0x20742f0829b0ab6 0x15443c4862d04ce 0x242c368877111ea 0x1b409086970f1e) (w 0x1b61dd808502d6 0x1b4038c0cf09f1 0x1941b2816b0306 0xe2424e827e80db))) (q (q (w 0x139426f83ab0576 0x16243cb881d0842 0x5ac0aa854f0aa2 0x5ac13c40738776) (w 0x10f4038807280eb 0x80c0f381e1157e 0xd94032806d0402 0x5ac054805f0a5e)) (q (w 0x1e8c389405f847e 0x115414c40658e22 0x12141cd875902d6 0xa643e4406d8152) (w 0xb1a039c16b0152 0xf9c2dd408d8606 0xeb4204838305de 0x178421084c30756)))) (q (q (q (w 0x15443c48797103a 0x4841dd878f1216 0x21423d836500e2 0x1b4054816b00e6) (w 0x1214241805f00ca 0xd4012803d0152 0x29c34c406d802a 0x12141cd87770cae)) (q (w 0x1c41dd819e80e3 0xa7415d87970bc2 0x1d42a88789052e 0x79c41d81210fa2) (w 0x17c032806d040a 0x5ac05484850906 0x54012803d006a 0x965558ae8802b))) (q (q (w 0xec3268acf04b2 0x142a01ec4410152 0xfb42dc85bf09d6 0x21d43af8087007a) (w 0x1d9414b80a9090a 0x543a086f701ce 0x962208024807b 0x17e24285b90ebe)) (q (w 0x17a032c06f044d 0x22c054801504e2 0xa5c01e827110de 0x5ca01ec0150eca) (w 0x543b2803d0076 0xac401d864c807b 0xf43b280e70152 0x17e00a87410dee))))) (q (q (q (q (w 0x193417d87cd0561 0xf43a080a90076 0x17c00a876504e2 0x5cc01d8764807b) (w 0x1d7a01ec015007a 0x193402fc48500c2 0x1bdc41980e7159e 0x1b626e80150152)) (q (w 0x12e424f840f127d 0x1d9c023876306de 0x194307874f09ba 0x1443a084850ebe) (w 0x26c2023c0a909ba 0xa5c15880cf04da 0x2a4242875f008e 0x14618a800a808f))) (q (q (w 0x1d9c437801d07da 0x2b0443c82ad04b2 0x1a3c46e87890b32 0x19340378875008e) (w 0x1b43a780a90006 0x7600a8741007a 0x7401ec05f0151 0xf40b9401d802a)) (q (w 0x7600a801d007b 0x7a43af852d0ec5 0x1d3c090848510ea 0x148c34b87670e1a) (w 0x11e2a785510b12 0x1d3c09080a9128e 0x1d0437b801d0e1a 0x20541604065802a)))) (q (q (q (w 0x2b240ab81e703da 0x2a414f803b1066 0x5437b874f0242 0xfb4053875e80db) (w 0x5cc0368767090a 0x2a437b80e700ca 0x5400e870d0e82 0x1c634b874e80db)) (q (w 0x1543d0819d009d 0x143c19b833f1386 0xc2404882d707fa 0x14b426b404f84e2) (w 0x21d41f6875f0a16 0x1d9c0278055890a 0x1c34054800300e2 0xf40368015003a))) (q (q (w 0x11c3004003802a 0x1c343a787410152 0xc347815d003a 0x9c42dc4047802a) (w 0x1c43b380550152 0x1a3c0ae80470dee 0x7438680a90006 0x17c0b94003802a)) (q (w 0x11e00a80a900ca 0x1d3c43a88170bd1 0x2a4038876704da 0xa5c00a801d0e1a) (w 0x5401e80470006 0x5a40a589b28007 0x5600180a90d72 0x5400ec20f157d))))))) (q (q (q (q (q (q (w 0x2a424286b10882 0x1840b940158006 0x121435880150dd6 0xf600180a90d52) (w 0x1ac2023c4850d61 0x13e2428431014e 0x1560b781730cfa 0x1adc1dd8261011a)) (q (w 0x181202fc6a90896 0x196285850d08ca 0x1a84001805f0151 0x61202fc03d0006) (w 0xec4450867d0092 0x1ae4138886f0186 0x18435840498d3e 0x1ae44d98173090a))) (q (q (w 0x12435486b70776 0x87c0e485168093 0x10c451d406d9522 0x12434f844b00da) (w 0x17c35180030152 0x5435440498006 0x224c15e40158006 0x125c21e86b508e6)) (q (w 0x1bac1b28abf020e 0x18ec10084850d62 0x17e35b86b9040a 0x2a434f86a9002a) (w 0xda420040158006 0x1a7c00a84d308ee 0x12410282010c76 0x1de200ac0030152)))) (q (q (q (w 0x211434c404987d2 0x1adc1dd88de80db 0x19f4225816f07d6 0xa5c00186ab0d52) (w 0xeec4de4071856a 0x8142bc863a80e7 0x1a8c00180a900e2 0x5601e80150006)) (q (w 0x179c220801d02e5 0x17f200ec4850d62 0x5cc2ee85af06ca 0x1acc37583e900be) (w 0x1ae414f84830d56 0x1adc13086b70776 0x1a8413b8035003a 0x13c0b48130803b))) (q (q (w 0x13e13b80350d42 0x12dc3f983d30a19 0xa7416188110b3e 0xeec027867d02de) (w 0x7422586b704c2 0xd400180a90d42 0x9f200ec01504ee 0x15441e404f88f2)) (q (w 0xd400180a90896 0xf400e801504ee 0x84c2b78244803b 0x15e40b9405584c2) (w 0x1ad402a86a1107a 0x1ac435986b7020e 0x9dc24284830896 0xd400180a9052e))))) (q (q (q (q (w 0xf400e801504ee 0x12bc05f84b0802b 0xc00a86ac803b 0x1c9424286d68007) (w 0x43c25a40158006 0xc299403d8876 0x1bc030864480ab 0x171202fc6d70d4a)) (q (w 0x1ee40ab40718fde 0x21601d816880eb 0x21e352871d1422 0x207424f81470755) (w 0x21c2a785510c12 0x1c7c1b78071081e 0x17c377871d01ce 0xc00a80550d4a))) (q (q (w 0xc00a8055061e 0x21e030816880e3 0x173c3dc808b9422 0x1bbc073871f05e2) (w 0xeec00a86a500be 0x1c8438e80710e56 0x22c38e408d8006 0xf2045c6ef0d4a)) (q (w 0xeac1d6836b05be 0x22c2a88523103a 0xeec04687290826 0x39c02f80710e56) (w 0x1bbc39080550e3a 0xf600a80030d4a 0x13a02fc15f0d0d 0x13cc1e589e31146)))) (q (q (q (w 0xf402a82710882 0x21bc028404f802a 0x1b5c3cc84030c9e 0x21c052405184da) (w 0x1ca4028872d07d2 0x114c211871b0d82 0x15438e83bb0e3e 0x13c395803d002a)) (q (w 0x1544a080030e42 0x2432001c03d002a 0x57c12e401582be 0x5ac0b28666807b) (w 0x5ac0b8865c809f 0xca40d889c280a3 0x143c15a852d033a 0x26641b088ba80ab))) (q (q (w 0x100c392872700aa 0x12f434384850906 0x1c7402780d9077a 0xc38f86a50cce) (w 0x2ad44e1405583be 0x2512038c19d0892 0xf243c24087896e 0xef43a6408b8cf6)) (q (w 0x2504392408d8cf6 0x8ec24184850e4e 0x199c39683bd01b2 0xc02a86a5009e) (w 0xf4202ac71d03be 0x2ad441c89b708a2 0x246037854c811f 0x236204ac4770b4d)))))) (q (q (q (q (q (w 0x193c20b40a7804e 0x1c64090875a817f 0x192c09086428183 0x30e0aa815100de) (w 0x1c2a063c44510f9 0x1a32064c685022a 0x10da066c90d0f1e 0x40e0ce80fd8366)) (q (w 0x26a083c3190015 0x2dc53e409b847e 0x42e20f8474816f 0x2b3a087c1670561) (w 0x9bc038412782ce 0x4ae210848680e3 0xe2a098c15f0979 0xd9c397413582de))) (q (q (w 0x243209dc2c90e72 0x874005414181b2 0x1c241dd870c828f 0x52e52e86b28293) (w 0x53e3bd84810ee9 0x57e3b383bb0e99 0x59e38984810e21 0x5b63a984810ea9)) (q (w 0xa020b9c06f0ca5 0x52438b41138226 0x154421385ee82ef 0x13c02886a482f7) (w 0x6161f4892e8307 0xa420c3c3eb0b91 0x17c352418b828e 0x5bc0b5867c80bf)))) (q (q (q (w 0x5ac358405f80be 0x14a4490416f8e4a 0x64e2408726831b 0x1b720cfcaaf0151) (w 0x64c39241cd890a 0x7360e687528327 0x7e202bc20b00ad 0x1dd20edc20b032a)) (q (w 0x228c01041dd890a 0x297c358402185ba 0x7a60bc8ab883c7 0x7ae05d80bd0969) (w 0x7f20f7c1a115b5 0x220427e41f18362 0x26e04d856483ef 0x1bba103c4830ea9))) (q (q (w 0x4841ee40438086 0x83e3c785d30413 0x1c9a113c29f125d 0x1c7a114c76102d6) (w 0x1aca119c6ab02d6 0x35c3c6423b8452 0x8cc3a74241958a 0x91622689ee8467)) (q (w 0x153c12bc58906ed 0x1a3c0ae86ac84b7 0x54202fc05f0e42 0x11dc183425d9036) (w 0xa744b9890c84d7 0x45e08b828084f3 0x144213fc041058d 0x16c56a4289845a))))) (q (q (q (q (w 0x233a145ca9113fe 0x2b5414442998332 0xa5c4bc422d845a 0xa2616382c30402) (w 0xaa64ff805b1521 0xac60ca8a4704a9 0x26e55b809b0d41 0xeba159c0311525)) (q (w 0x1e3c55d42bb903e 0x25842f542bd82a2 0xb4e03181448583 0x3b216bc16b0e51) (w 0x222a170c0050012 0x222a056c383015a 0x21e2172c38f013e 0x27c0a842f993f6))) (q (q (w 0x1dea04fc0d101ee 0x288c16e40d18906 0x112421b84470356 0xc0e1f483d885f7) (w 0x1c7a183c1a10f79 0x24cc0e5430985e2 0x87405a82948397 0x2352187c21d04a6)) (q (w 0xc5654c84b9104a 0x28aa18ec82f0759 0x68c21d4327896e 0x15602a87208657) (w 0xbb2196c44d0bfd 0x244337433593c6 0x10e02080428673 0x215c2e289f10831)))) (q (q (q (w 0x1134510433b889a 0x228c26888e2867f 0x1d7c240876086b7 0x33415e870a86bf) (w 0xaf61ad833e819b 0x9021adc4770801 0x9bc02c424182c6 0xa260e2828886d3)) (q (w 0x5f21b9c3c31301 0x13419083130ada 0xa0410483e103a6 0x183429485d7050a) (w 0x13609084a50c1e 0x1e540bec16311dd 0x58c2d087b90586 0x8261b2849683a7))) (q (q (w 0xa161aa840b0e81 0xc4e0e2820b0f5d 0xe603d80390131 0x1ee38e81190e81) (w 0x2b6204cc3e90811 0x8141c24119838a 0xec447342058402 0x1ec2658857065a)) (q (w 0x66407e87ae86eb 0xdde24d89f481fb 0xa3a1bcc34f08e1 0x1f6400582110386) (w 0x7fa1c0c189034a 0x71445541cb8396 0xe145698ad8870b 0xd1c24c438b8036))))))))) (q (q (q (q (q (q (q (q (w 0x2bb43a5438f835e 0xa5c41488848737 0x6c21e848b12f2 0x22b21cfc47309ba) (w 0x11b4238848d068a 0xe040e543a7838a 0x20c427e82971002 0xb1c2cc859b0ae2)) (q (w 0x1ec100871d1052 0x11b423984dd0de6 0x12621c0c01b038a 0x11b41c0839f074e) (w 0x31a1c0c01b038a 0xe6c53b83810416 0x6a063c38b0e9a 0xd1423843818232))) (q (q (w 0x7ec24c887d068b 0x1cfa1c0c381138e 0x2be4188741015e 0x714236859b08e6) (w 0xe041008ad9058e 0x1ec26e871d1052 0x31c1c5874d0036 0x29ac1a284988703)) (q (w 0x46608c89c703f6 0x31c1c5801b0416 0x6a1a2c3810e96 0x1d3425c874b0232) (w 0xe2c06383450416 0xc4c20b40c78e92 0x31e00d80c70832 0x1244100843d0f35)))) (q (q (q (w 0x1e1c19d4119892e 0x1f9423b850f1476 0xcee20c8417088a 0x167c3f981970e81) (w 0xa5c15a82c50d16 0x11143f283550676 0x1c7420b841900f6 0x6c20b83290402)) (q (w 0x29dc0fb43458832 0x7de3a6807b04c2 0x18cc2d082050589 0x221c3a0420580f6) (w 0x7dc3a582050a02 0x1d3420b842308e6 0x920fbc2970e3a 0x1d2c53282058362))) (q (q (w 0x21dc1d285de8703 0x181c24f836b1146 0x220c1d8859907c6 0x135425681190586) (w 0xe0426e826114ee 0x1d2403d829703ee 0x1d3420b840f0db6 0xc2ef41f78e3a)) (q (w 0x31c03d87410f4a 0x29dc38e86f304c2 0x27a21c0c355068a 0x29dc1c0811908ca) (w 0x1c7420c807b04c2 0x1bcc063834503ee 0x27a400d43818036 0x11940d88a648717))))) (q (q (q (q (w 0x31c0fb84190716 0xe043a580250de6 0x1672012c417068a 0xbec27641f7854a) (w 0x13ec25b84b90e96 0x943a484730912 0x1b6c242874506ba 0x178c418874d018e)) (q (w 0x1d041aa807b0816 0xa94443874c854b 0x1d1c1a1846b08ee 0x31c36d87410906) (w 0x2bc2cd42a5804a 0x1d2c53b8829058e 0x2be38e874d00f6 0x1f9405782fb0b89))) (q (q (w 0x120c3a287471316 0x12642398201090a 0x9406386db0922 0x11dc2844025854a) (w 0x92152c6db015f 0x31c36d82bf088a 0x28e04180a2804b 0x82c4bc81c30016)) (q (w 0x11f401040c781e2 0x82c3db820b099e 0x8600d8025018e 0x9643a089bf06e9) (w 0x1c7403d844d156a 0x5540718110818f 0x1ec0cb40e382a6 0xb74143861681e3)))) (q (q (q (w 0x85c22789c7082a 0x3c43a041978932 0x1a2c012819706aa 0x1fcc00d820b056a) (w 0xa5c41482c30b3e 0x22c44ec871d00f6 0x3c614b8025018e 0xf8c2838285092d)) (q (w 0xb0c2cf87f301e2 0x9403d80c71052 0x31e10582970e3a 0x20a424981f70585) (w 0x12dc26585050e96 0x8414b820b018e 0x8638e802500f6 0x1ec28288a30231))) (q (q (w 0x1fdc2b540c7896e 0xd541b186490e82 0x1ec287811907c6 0x1d2c41480c7054a) (w 0x1bcc25b84cb099e 0x8436d871d004a 0x1b6c057850a818f 0xc497866a815f)) (q (w 0x3c614b83e30e82 0x1b6c07888b10a11 0x1d02078c71d015e 0x3c43a5844d06ea) (w 0x1ec161859f0fe6 0x9438e80af052e 0x20a42268ab480f7 0x94063807b04b2)))))) (q (q (q (q (q (w 0x111415f40218042 0x114c2228ad880f7 0x71410589c6815f 0x1ec05480af0e8e) (w 0x82c06a407b8036 0x104c30940af8e8e 0x2bc03d80250e8a 0x2be10586db090a)) (q (w 0x1e7c20982ff0485 0x126424983370a12 0xd044968470818f 0x21f43cf84130afe) (w 0x1d1424c801b018e 0x8403d80af090a 0xd2c24c4025804a 0x1ec43e81c503f6))) (q (q (w 0x9436d80af0042 0x1864484401b8036 0xef420640218b32 0x103441782f0804b) (w 0x120437e407b877a 0x75411c888c815f 0xb1c04f80f7001e 0x31e161815501f2)) (q (w 0x1aaa06ac78d0585 0x3c61b383ad01fe 0x46638b82610e09 0x65e395815d0d31) (w 0x2ab2027c04f0e41 0x8e61d681f79032 0x4ca121ca250579 0x98433b878113c6)))) (q (q (q (w 0x1d22142c25904be 0xc6422e42a581ce 0xbfe40684d285f7 0x7140fd81a90f79) (w 0x2ee05d84a08633 0xd4a1a0c82312ed 0xaec508434588ce 0x82c56f436381ce)) (q (w 0x13a1bac24d028e 0x60c33786ad02c6 0x262c1218778809f 0x2abc10f8417090a) (w 0x60e226814282c7 0x87c126816309ee 0x93c46783750152 0x18da0a3c147005e))) (q (q (w 0xc2438e4163877a 0x76a1bac7290613 0x287c0a3819f0386 0x67e127821f0832) (w 0x105c18b8a250265 0x724455847708de 0x9340a3821f033e 0x51e126821f0306)) (q (w 0x19420c1c1bf0d59 0x43e39286b1021e 0x1cfc33680d902a9 0x201408b419f8d56) (w 0x1a3c356874f0282 0x45e386866f0e82 0x33c161878d0d6d 0x275c46c825904de))))) (q (q (q (q (w 0x6fe43883d08283 0xef40edc0dd0759 0x51e0a38254849f 0xc6018802f11b1) (w 0x2a014c029014d 0x235433340a7816e 0x1e5c2cc82c30e56 0xdca05bc5510f12)) (q (w 0xeec2044317864e 0x51e0a382508703 0x51a1c5c44d0931 0x1caa1cdc19b04de) (w 0x1c7413780b7062e 0x20742cc82c30cce 0x9640a885510f12 0x1d603a85ce816f))) (q (q (w 0x261a053c2a9014d 0xb3405642a9883a 0x28040228a10815b 0xe7e2248414862f) (w 0x28fa1d2c8af0755 0x22cc35043a78776 0x1a9403986ac8767 0x8bc0ea859280e7)) (q (w 0x48e0918ac283ab 0x146a117c20111d1 0x8dc2ae43b58142 0x5be0b7875e8773) (w 0x96e14f825b0fa1 0x1e1433d88910e05 0xad411643bf8ece 0x2acc0648152878b)))) (q (q (q (w 0xf2e0d4894c878f 0x1bb21d9c3b30d6d 0x5e40a641198232 0x9844f240cb8196) (w 0xf3614f8240829b 0xf4e20a8a6d123d 0x1c621e6c3cd0e41 0xab64318685055a)) (q (w 0x12621ecc0210cf5 0x1cb20fac1f50866 0xf761f183e91162 0xf7e37d80e70d61) (w 0x25921c5c20b0715 0x207c06643ed88f2 0x76428c43ef8756 0xfd61628501046e))) (q (q (w 0xfde32e82690d6d 0x143a11ac2f30469 0xbce4cc82dd08fa 0xdea02cc20b00b1) (w 0x2ec147437b86de 0x2ac406440bb8526 0xa3e40f83728193 0x21aa1fec96302a1)) (q (w 0x55e1e3815702ba 0x19b21e3c3c30041 0x6dc21c44019452 0x101e0ce81468807) (w 0x100e0ce840313ad 0x1972219c3190151 0x102221ac6b70786 0xb14161840b046a))))))) (q (q (q (q (q (q (w 0x1e242a485990bc2 0xeaa21bc29d0a9e 0x110e411857113be 0x111e53283371209) (w 0xb92112c3fb0449 0x1f5446843fb85ee 0xc8c18082dc889f 0xc8e0d0891c8603)) (q (w 0x8ae0a3822b04a1 0x25ba1f0c12107c1 0x2c228c1a10106 0x115402a80a888ab) (w 0xc1e041830688ab 0x68404181f10059 0x1acc0be867488b3 0xeec1d4445d8e8e))) (q (q (w 0xf6c201841888cf 0x100e0548aaf05d2 0x5b456c8aa50b31 0x9341638387029e) (w 0x1c067805904b2 0x6e440784150402 0x6e626481a103fa 0x6e41ed84590831)) (q (w 0x11541cd84030106 0x6e60b48005000e 0x117a126c1b704a9 0xce435643db888a) (w 0x19343a787630e82 0x1aa40c180728673 0xa5c15a8141016e 0x2a44086812904b2)))) (q (q (q (w 0x1ed40678a7f11b6 0x87c1c380050336 0xb400181b1000e 0x11540b481b9060e) (w 0x19ca039c005000e 0x1d143ba86b10122 0x203c24286510ea6 0xb40db80728123)) (q (w 0xc1ed839b0122 0x5a40dc83070152 0xd4c231849080e7 0x6dc1b2803100fa) (w 0xb410f8387082a 0x1ca018c073000e 0x2a2c35b409186ca 0x1d2c3c087590cf2))) (q (q (w 0x5062428672816f 0x11e1b78373008d 0x77402388230041 0x13c4078101057e) (w 0x1400384550282 0xc4054809114b6 0xc8c03980610006 0x117a010c07300fa)) (q (w 0xe6c01040318882 0xab446f81168043 0xc4388404790ee 0x1e2c3c74073890a) (w 0x304477407d93ca 0x1d4a048c67b0d72 0x1c11541018d2e 0xffc0658046822f))))) (q (q (q (q (w 0x13341988201056e 0xccc1d881bb156a 0x914226832d1196 0x95401181170076) (w 0x2a7410883530336 0x1154010861d0566 0x13240278005000e 0x11e08086b08047)) (q (w 0x502011c26f0045 0x32e5658035077a 0x19441218a1d0ef1 0xd740398485155e) (w 0x10342f585a106ca 0x2a402780cb1596 0x1c22a84c908a2 0xd540188021000a))) (q (q (w 0x140f740238046 0x1ce4a3867c8063 0x2842065c30b0871 0x168445a41018246) (w 0x279208bc5cf1046 0x70c42f41238fea 0x1ae1e4806a8283 0x1d220dcc2b51521)) (q (w 0x27406241bb912e 0xbf426080f901f6 0x138c29d88ff0552 0x8dc1dc826900d6) (w 0x134c48287830f02 0x1db436682010406 0x168421187570dce 0x178c41885eb0a86)))) (q (q (q (w 0x5c420485e50f2e 0x13ec3c1409d8e52 0x2ba43f28473096e 0x9a43c0844104fa) (w 0x20c404e82c704b2 0x10242f585e30b42 0x1e0a04ec72902e2 0x1d5c04e83e90a8e)) (q (w 0xd940ee86e701a2 0x27633b81bb0dce 0x2ba409987e50da9 0x96413487810882) (w 0x1dd4241877b0e52 0x812068c6e7090a 0x3ee48284410fca 0x13941c6897f0821))) (q (q (w 0x102407d878109c6 0x16742cf87970fe6 0xd640dd80d110f2 0x1db439c835506ae) (w 0x1954394867702e2 0x1dd4241877b013a 0xbe2068c6e7090a 0x6ee0b882690792)) (q (w 0x1e0c20583e90ead 0x2ba41ce81328387 0x17ac2d0887904b2 0x228c1ae82430386) (w 0x3440dd878101f6 0x120c242877b0eea 0x1ca433b81710dce 0xc3b1809d0caa)))))) (q (q (q (q (q (w 0x3461628728813b 0x2b4a07dc2630491 0x6ee04e81c50832 0x76a068c20101a1) (w 0x54c35a41c38786 0x111c3c041db80d2 0x75c37f828504c2 0x7be152815083bb)) (q (w 0xc7c0ec84570215 0xfa411b840b0a02 0x166431487571222 0x163c2c385d70fe6) (w 0x1ca43f0829f0506 0x2922085c6cd0ec6 0x7740a74203835e 0x9640ed81fd0406))) (q (q (w 0x149c394809d0586 0x163c2c3859901a2 0x34608587830506 0x68c37f81ef0d69) (w 0x134c527814f03bb 0xeec3a441ef813a 0x80e1d882bd0f02 0x1032102c26b06b5)) (q (w 0x7740fe42038406 0x7bc102814f03b6 0x80c3b141db813a 0x6bc52741dd86aa) (w 0x77426981ef8932 0x2740ed87890bc2 0x82c04e41db852e 0x9dc06881db03bb)))) (q (q (q (w 0x1bfa068c10b0f06 0x96404e82851546 0x7140dd814e8217 0xcf40a741bb813a) (w 0x7ec3d7834f082e 0x48438a809d0376 0x7ea0ddc1dd0eae 0x34438a41db86f2)) (q (w 0x76c068c1bd038a 0x53c3b182d703ba 0x53e0dd809d082e 0xb5c0dd80d10139) (w 0xd2c0fa40d18ec6 0x3440fd81f903b6 0x4aa068c14f013a 0x2641f283e705de))) (q (q (w 0xeec1c088211216 0x241424c8781087a 0x1ca20dec2d70e72 0x8440de835d0216) (w 0x1e5c29185e10496 0x251c12e85510f12 0x6240d186ff01ce 0xb5c068841915a2)) (q (w 0x2743b187570e92 0x1ad40ee814f0376 0x34610284d2813b 0x1f9a085c1b30af5) (w 0x2a8a0a7c1a3049a 0x8740e541bb948e 0x7140dd81c50346 0xdd40908074837b))))) (q (q (q (q (w 0xef439040758e3e 0x1d20edc71d0397 0x6f438281db10a2 0x199c35280b9019e) (w 0x6ec0e3800b01d2 0x68c0f880691056 0x1c22a40759546 0x1c7a002c075000a)) (q (w 0x270c31a840f0c5e 0x1410881bd0346 0x1a9438e80d9013a 0x1b5a002c71d0396) (w 0x9b40eb40758416 0x1b5c002866700ea 0x6cc0db81d6800b 0x1b5c00281a3148a))) (q (q (w 0x10640d18ad0800b 0x1b5c0f986d7000a 0x108c11f87e880eb 0x20820d9c0050832) (w 0x1c840b481210776 0x83438e871f0d4a 0x276c06781b30e56 0x1d40fe889b0012)) (q (w 0xcac16f81a30e0a 0x1d636b80050832 0x934537810314ad 0x68c03a8287051a) (w 0x1b5c00284190fce 0x1d431a8aa280eb 0x1d636b80050832 0x1d4002841901f9)))) (q (q (q (w 0x21741d640058dae 0x9bc39583c309ca 0x5542a88797103a 0x3a412c866702c2) (w 0x20ac551871d019e 0x204352800b0442 0x191400286d70106 0x1636b81a312de)) (q (w 0x68c0fe81b10be1 0x1636b800500d2 0x1b4c002820d0dad 0x1636b81a3000a) (w 0x27203ac31702a1 0xf9c41a40819486 0x14433740fd87ca 0x2720d9c6670207))) (q (q (w 0xf0c3ac41bb84ae 0xeb41d7836f0cda 0x19bc06e8848837b 0x72e5398776838f) (w 0x166439585691001 0x1a410081530f12 0x203a0a9c1ff03f2 0x291c0d683b10212)) (q (w 0x54c1588701007a 0x2d4086874b0eca 0x1a6435b81970162 0x1ada058c759024a) (w 0x7e205ac06902aa 0x39c3a541098416 0x5840828678824b 0x160429380b502b2)))))))) (q (q (q (q (q (q (w 0x25a405981250496 0x1adc52382950422 0x6b40c4807f0cae 0x22e4041800b0162) (w 0x4240ca87010ac2 0x216c3bb40b1838a 0x2c43be83510902 0x1cac17686668163)) (q (w 0x2ce1d883bb077a 0x2cc343803d0e3d 0x2d6390871d0dde 0x199a059c0b30e39) (w 0x4c406780d9144e 0x154054871f0166 0x1c8438e8687016a 0x1fc00140b38d4a))) (q (q (w 0xdcc19388d4816b 0x87c0e985cf0c46 0x9b402c4105813a 0x426258809c80b3) (w 0x272092c4b30139 0x126c26c41538826 0x65e3ea809c82c3 0x2720d6c49b0831)) (q (w 0x133c04e41db8996 0x7c624d837e83bb 0x2720f9c21f0139 0x88c04e41f5899a) (w 0x7fe110809c83f7 0x272101c49b082d 0x1e7c04e420591b2 0x88630b809c843f)))) (q (q (q (w 0x272111c9030139 0x28d404e422b936e 0x92e30d809c846f 0x272126ca810139) (w 0xb404e4257947a 0x9ae548809c805b 0x27213ec80b0139 0x243c04e4283956a)) (q (w 0x7600e809c850b 0x4ea032c0650139 0x23c04e413b8936 0x2fe24d80be811f) (w 0x272143c49b0f75 0x8b404e41eb83d6 0xa2e145809c845b 0x272146c8db0139))) (q (q (w 0x215c04e4295945e 0xaa6522809c854b 0xcea156c9ff0139 0x126c0a142b18936) (w 0xace202809c8287 0x272053c0a70139 0xf1404e40298052 0x4be097809c856f)) (q (w 0x27212dc25b0139 0x6e404e4225844a 0xafe180809c8373 0x2da16bc49b0671) (w 0x113c04e40b78936 0x71e24d81c6813b 0x1d9a0e8c1d10589 0x6342f5408b8116))))) (q (q (q (q (w 0x63646f84090402 0xd9a09bc1370e9d 0xfac1dd8381105e 0x23bc1b7828e85f3) (w 0x52401e86a2851f 0x6c342870b0e1a 0x2d448e4149847e 0x18c00543018006)) (q (w 0xe61068039012e 0x181c161827b0949 0x17ac2f0845b0b42 0xe0448980a50b1a) (w 0x12031c3bb06de 0x58c326400580aa 0x17241f183a4812f 0x1fcc20481c682c7))) (q (q (w 0x223c3b243078b9a 0x140c01184348617 0x60c11343178016 0x1a8c1d282278d72) (w 0x8c01086b707ee 0x3b432e8051062e 0x1a941b580cf05c2 0x2e41ca86ad0d52)) (q (w 0xc02b8502862f 0x20942724317862e 0x484312431f8756 0x22c441343238f1e) (w 0x12145578711008e 0x5141f740478152 0x24740338179101e 0x9c01b8047006a)))) (q (q (q (w 0x33c07680230042 0x1154371831706d6 0xe5c1cc82db072a 0x2e42e080b906fa) (w 0x1c4c090890a806f 0x176c43a880f0eaa 0xc418d835306aa 0xdf40f882db0102)) (q (w 0x3ac00580210046 0x33c01b800b004e 0x9e37183170172 0x2e401385c1009d) (w 0x14c02e8144804f 0xb8402b8002806f 0x12140874027804e 0x2a42ed8172808f))) (q (q (w 0x1760ba82d280a7 0x334146883f0005 0x19e0a8810d00ba 0xd4066c1410005) (w 0x217c2ed822881d7 0xdc02e805b050a 0x1ee4033815900be 0x3ac03c83af0b9e)) (q (w 0xe5416f836b00f2 0xb6417581f10732 0xaec061403786fa 0xdac02b80350152) (w 0x33202bc16905be 0xbac01b805706a2 0xc5c067837d05b2 0x9c05c802f01da)))))) (q (q (q (q (w 0x2e4013802f0016 0xbe0af8784804f 0x295a01bc7910e55 0x3cc07780030416) (w 0xeaa013c0b9004e 0x1004567405788c2 0x16e37a864b0e3e 0x17637a83230dd9)) (q (w 0x492033c0dd01f5 0x1dc0fe4079896e 0x200c2cc820b0f12 0x8440c48291052e) (w 0x8b203bc96b1586 0xb1c14b8201084a 0x1dc2b885990586 0x574073827880ef))) (q (q (w 0x3dc1fd80f88173 0x121436f40c3864a 0x25aa066c0a90bb6 0x97c562817d04f6) (w 0x127c13a82b681d7 0x1a243048975096e 0x171c2ed87070e7a 0xc8c1f183e907d6)) (q (w 0x39c2cb816b0986 0x1a9c39887330e5e 0xb3c16582c90e36 0x97c0c040f3859a) (w 0xc334871b0152 0x1f1403487070632 0x1cdc16682c906c6 0x1ee42d0873101e6)))) (q (q (q (w 0x1cbc07384c30b9e 0x3cc0b5871a81e7 0x1ebc53f82a281e7 0x3cc39940fb888a) (w 0x80414b80d081e7 0x34613082c71006 0x43e16682cb07c1 0xc0a079c0f30d4d)) (q (w 0x1cda0a0c2cd0596 0x208c1e341458902 0x57e08786a682bb 0x119a0b9c4850db1) (w 0x1cda0bac2cd0592 0x82c1b441798bb6 0x176a0bec0f30de2 0x10e439b834912de))) (q (w 0x24fc222819d02a6 0x5d20c0c0f30de2 0x24fa0cec141109a 0x60445e41f182a6) (w 0x6042f885da8303 0x3cc37881f10e6e 0x181888a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(2,15503646784),(6,309519770017737215563647942678),(10,10551974491763392094230),(13,1491030),(14,1099002566376079474),(16,12550856839),(17,16711606407),(18,12986944724889504055321),(19,1728663),(20,842273745229897842),(21,14564114486),(22,842274297670066290),(23,138555109113945),(24,1053944579668435079),(26,1523798),(27,10552654605132086648854),(28,515035952750991587235421364366),(29,2039953),(30,29319808829440772280672285),(32,1116992773347090489),(33,136351656902713),(35,1035907083159330838),(36,9298194897145512566875),(38,2332739577330310856679650824142879),(39,1245217),(40,83569393803297),(41,1053937979980242959),(42,12281446447),(43,240186967199498103152007438358),(44,12282355865),(45,450656118794091419007405252630),(46,460568703764553252039676911638),(47,1277985),(48,1892497),(49,11053888564015193289144804968908823925210013253664),(50,9335151508811345649778),(51,11437526309087280939033),(53,309521583664748077784295014425),(54,9150404801458388541468),(56,1139547610426065079),(57,86443951878440389670305818),(58,26125345419253054536899987026500122338348176130054),(59,21102515246864719562694331669827983698804108165151),(60,115460667252850),(61,284755528844462396549617623062),(62,309512515282083774287235506198),(64,1058472919313989746),(66,2039841),(67,13651694059681800183858),(68,26296202859679909463449626),(69,1135043455740772441),(70,1134990677303369817),(71,9335174021861411586162),(72,86447494099212237502341152),(74,1139539913509126318),(75,684626314170916880),(76,12987070831177367224352),(77,12215058455),(78,71031291772857637833588850),(79,708186330525489717430808944659),(81,11812593799),(82,156547503123621811077211596800598703620128),(83,6936818045460558168178),(84,1425454),(85,282270278373146871828672757766),(86,2028471242300489109506482273075206),(87,128655075106870),(88,1116995523670302840),(89,1278016),(90,10268844175),(91,12618689922695858905176),(92,26296534919090934823247901),(93,846779545692635279),(95,1022419382344015987),(96,1135009369000501275),(97,209530010150096005081521412084636491548285924710367238),(99,239478555724302879372056982676053456799775627191435274),(100,102265050619931),(101,1040442028130091145),(102,11677876254),(104,96723400680084068257685536),(106,19647258430245742634549270),(111,100616522317962),(113,8296213649545309759541139105619982),(117,6491138682434297600114784385359897),(119,12215058583),(120,12618392664777339625542),(121,548919),(125,129208119853231),(126,117269494288334069109948482),(127,100061598179351),(128,767609265763023917067901599775),(129,83567246057496),(130,3793263718511453111298992850067481),(131,129206240559238),(132,134155586650226),(133,15503769777),(135,1558295503346032671),(136,123615100178952994481725446),(137,11584825526706189361181),(139,849264650346164774728439889952),(140,1116994974383554617),(145,13023964301730452537376),(146,134154512908402),(147,2398328957001978265617),(149,62476231120297846563851675032787419202),(151,139104932790386),(152,3579078226246335963158),(153,136904701575352),(154,4612122915974116999197),(155,136345482371159),(157,1540294300586934339),(159,1764730584649793254458840997609486),(160,1558314197057232963),(161,1135044010865786995),(162,15704318019),(163,1121499123901980838),(164,837755300718526519),(165,128655142739998),(166,96718677800160054364004384),(167,1040455771018879126),(169,129208120270962),(171,5801229715350872471176704960970766),(173,10551785325185745502233),(174,103673063422472502934503449),(175,190221619060795),(176,138554908508275),(177,2821208983389333620091991247896895687502331926),(179,128658297012282),(180,1179681),(182,15705358426),(183,15435874337),(185,11677786179),(186,1540297599524462659),(187,136351924822074),(188,15704899651),(189,10588976090494949449784),(190,16711540803),(192,15503081539),(193,16912195614),(194,37783396411922195417628697),(195,284755528844466903997535723542),(197,6936818045460759527558),(198,29079742750146929419105613692732178458),(199,1751929944948400134),(200,1751956333227466758),(201,15705358400),(203,842271545871089778),(206,4612231007314721300547),(207,1288113062351732750),(214,15705333875),(217,10200817688),(220,9334894775044075135090),(221,1032479775902164654429017956383),(222,103372307846721725492936726),(223,119311240134808),(224,197919140266056),(225,12618117929805699014681),(227,103368765905215941753102391),(229,136355147202680),(230,15436464218),(232,11806208974138261200928),(233,1072112597870639041122626953241),(234,307039355139028687716138369052),(235,1040432681274704047),(237,139104933027954),(238,139104664330354),(241,15705358366),(244,66498447197149729916092560),(245,124255217016946),(247,1053956674497675439),(248,129208119910514),(249,102816619585650),(250,136905641074802),(251,12654984380961251581974),(253,102816350888050),(255,100617327632498),(257,15436898419),(258,842273746773524594),(259,15704211503),(260,15839133841),(263,27808651527885493341773846),(267,15503851696),(268,11289920813158069854226),(269,11289920815357093109778),(271,1058473471284658290),(272,124259109585010),(273,134155586928754),(274,1139527816330846322),(275,76166791184672377660489753),(277,124259378307186),(279,96218407903247),(281,737313),(282,25942769225122153660669548427196984680334556897306),(283,136905574072434),(284,284752808613717738307371589654),(285,15704342561),(288,2398346975798534291481),(289,139104932946124),(290,16711876791),(293,846779544618819698),(294,9298276030114566692978),(295,12618009843414642122777),(299,1135043460707270770),(301,309519467786282299260091490318),(302,16926990787607296603275286),(306,11806208973589042167833),(309,846779546565165170),(314,1433735),(318,1098993770350174322),(319,96723215973969593341706272),(321,1139547610493157490),(323,837770698043023475),(324,96722736381154319414001696),(325,6936818045460960821362),(326,842273747041992818),(327,299616249482075199291347124249),(330,1139547610090733682),(332,136904701427887),(336,63169953139549035506647062),(338,1139547610493419634),(340,1058473471284396146),(342,846779546565034098),(343,12550791307),(344,139103456166003),(345,102816619348082),(347,9334894770645156020338),(349,1292580927314640918),(350,16980582616),(351,1058472920589369458),(352,1589874576673144864),(362,14794739153262386675778),(363,45944494325615876601405472),(369,15052993570294320398402),(370,16617236399593237087901235419493253126),(374,16711876761),(376,12618090910408166268950),(377,1139527267380592797),(380,299616249703454172813558284317),(381,129207784300683),(383,16980467920),(384,11141324945),(387,1062198497131167148275352920096),(388,1540294300385411094),(389,138555109081181),(391,842274297670353043),(392,71334113280340985171607584),(393,129208119943343),(394,309521584070549423609117614102),(396,129205167054990),(398,1589819052812451862),(399,36573843362474465589395478),(401,27506087995559712257204246),(404,139103993389232),(405,1040455772025577647),(406,16712106192),(407,15570960559),(410,16711778457),(414,1058470170803527855),(415,16711876816),(416,15237447501882203758617),(418,8744815151213257777294),(422,71331087865690260811218976),(429,1139539912368390332),(431,15705358432),(435,12618090910408166268998),(436,136901480022191),(443,1058472369826644083),(445,36574286205931623916429337),(448,12987052816778924843040),(450,1139539913509134511),(452,6368958896100940945220406138470442),(453,16711811247),(455,13356105895),(461,136901748514951),(463,136904903041251),(466,42041297796418856933272514776873041942),(467,36574286124867380379582496),(473,136351656124446),(474,282280554242613596177798807573),(479,113648325319781065383968884),(483,124527033810824856198184985),(485,12282372246),(486,37782473903561930608689177),(487,309521584070535900715809177632),(489,1053967119858139311),(492,8356976741354039034996821630394400),(494,9003069507215249072192),(495,1035927976699158551),(502,136904969945293),(504,123314123386407213708361757),(506,64475265903537215234865257122017591328),(508,11806461196059701379097),(510,27808651527870649867649046),(512,83568923975735),(515,1121523313359126711),(525,3579060201952221806617),(528,206716307021912),(536,139104126099486),(537,129205166784558),(539,390660774542806199975480254115423709274138),(543,931043344219167655751412547668),(545,1022573837773095336522956595222),(549,16980582430),(558,10552591536044666003482),(559,127558852468871),(564,284753715345052498618726211606),(583,69823841845915484492710030),(605,13872496542212319518776),(617,139103993200816),(641,100615582834826),(649,14351864145614343323654),(652,1747451634491162658),(656,1842027226665943074),(657,3449143),(659,3514655),(660,3547451),(671,3449113),(672,3514649),(673,3547417),(676,3416349),(678,284753715345052483775252078606),(682,34760011924705551143452694),(689,6457108103609828458526),(696,3383607),(698,3186995),(705,3547447),(708,3416379),(710,29319845736440270149992480),(720,3547457),(724,2515266406971510306941989988876316),(725,14942313105852063088706),(728,1425511),(729,16712106168),(740,284755528881373903497283764246),(742,3514711),(744,3383643),(749,1425515),(756,3732416480631746550397719739105311),(760,127005942538415),(761,3481959),(765,27506309415048039130251290),(768,86441553801710807428620317),(769,16926990841650492131713038),(771,3383667),(772,3416435),(783,1135035764528775372),(816,1139547610694869200),(964,3383583),(965,2629919),(967,10551947470165694996502),(971,3449209),(974,837722313356206107),(978,36574286124865180886564896),(980,2892063),(981,3088695),(982,299610809352780439751368302624),(988,3547423),(994,86441553801713007995387935),(995,708131022280062442320593084447),(1001,14564303000),(1003,29319661219450040407744537),(1007,10551974489564368805902),(1009,1135044010865787056),(1010,139103993397456),(1013,139103993348298),(1016,1139513522008596634),(1017,3514721),(1020,29319845686869884500394006),(1023,102814874558598),(1025,11806461178467179749408),(1026,2580767),(1031,16644243545),(1038,3449175),(1040,26599578080260235488083990),(1041,3383639),(1045,1040432131183337622),(1046,136351656386614),(1048,3416445),(1049,136351656443961),(1050,14315123807345938333762),(1057,1062978718233223343),(1061,3416411),(1065,1135044010932404326),(1069,15503769775),(1076,85768349671451),(1080,14564270256),(1082,15704899680),(1083,16912711773),(1086,138554170474672),(1087,138554170089648),(1095,1135043453593067613),(1096,13872496542762679066649),(1097,1135043453391888414),(1100,571996609764109550677930729494),(1105,1736913),(1111,849303339624973870246088081440),(1120,837770698042949747),(1121,1693481561116835896),(1122,1396207697464320022),(1125,1933520),(1130,13872496542762007986201),(1131,113643639274792352479641625),(1137,16712106200),(1143,10551929440923711389721),(1149,1292566082363932698),(1154,136904701509808),(1155,29319698144468883111936022),(1156,931027631282565655659077173273),(1157,29319698112917294823981078),(1160,12765709902292852490266),(1161,29319845736440270149648410),(1169,1396214294534086678),(1170,16926990841650492131721238),(1171,71334297747781722267123744),(1175,4464548965583463874585),(1176,26599578080272879938953242),(1178,26599578134303431016497166),(1183,15503999159),(1187,10551929453568162258970),(1189,2515308503280075497729613917339700),(1192,127008761045127),(1196,11806479223652350337056),(1199,117269494144196338226946082),(1203,122407096840658888262115334),(1205,11437373169657520209951),(1207,11745411214),(1210,1139544860908806301),(1211,12618009843415447429145),(1214,122105197422654854925770786),(1220,13651113095330674655303),(1221,15772434637),(1222,86748101947868244244430873),(1232,11806353092076122865689),(1235,1558361479949549659),(1238,55917431365663165390487584),(1240,127005942538390),(1244,37783211944482009621430304),(1254,1058449279075721355),(1257,96218677125262),(1263,93696068076206599713513494),(1265,136903761952921),(1266,11806479192865622130720),(1267,11806479192865622065184),(1269,3579060207452397232153),(1270,842273746773524627),(1271,136904768684215),(1273,139103993200745),(1275,129208119345182),(1278,127555698098265),(1280,1825580289944514897476308764278790),(1288,10551929453568162258958),(1298,139103993274572),(1299,100617059246230),(1302,136905037054153),(1305,12617969311018801094687),(1307,26296202859679909463449614),(1311,36574286124867380446691360),(1315,12416573610),(1316,139103993397424),(1317,9297978721614351261750),(1318,129205167136943),(1319,1053944579198673062),(1329,128655344214191),(1331,139104597401788),(1332,15637799054),(1336,96768768458791),(1338,1134973634403524694),(1361,1040432681274720431),(1366,11437499272096421175318),(1367,15705358383),(1371,100065758928919),(1374,102264782405655),(1377,11437373169657520111647),(1385,15503999151),(1388,15705358422),(1396,136905574113464),(1398,136904701657263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076017 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10bc21f818f0c21 0x172c41185f30c32 0xb3c16483bb02ea 0x607982d10002) (w 0x10f4000844d0e75 0x627b81810e6a 0x10540c7c22b0445 0x7f615281db144a)) (q (w 0x29220a2c1450e69 0x60400081450416 0x639981df0e5e 0x1ccc0ce817d0e75) (w 0x1cbc000873d0e62 0x60c0873502e6 0x1cec33482710265 0xea40ba83b1077a))) (q (q (w 0x1bc416682c90e5e 0xa74089413381e6 0xec4122873a8227 0x1cc4397813b02ea) (w 0x3cc37880010e66 0x57c14487068277 0x5ac129873104b2 0x1bc4399871b0d4e)) (q (w 0x1824252821101e6 0x173c2e385a11096 0x416682cf0276 0x121436c84810e6e) (w 0xe1439e413b8e6a 0xc8c2aa83e90e0e 0x4ec06787310e5e 0x120424287370db2)))) (q (q (q (w 0x5ac16682cb0592 0x1cd4399871b0d4e 0x4ca09dc0010406 0x43c0a2c5d5103a) (w 0x1cc409d87330d4e 0xd54330410f8e0e 0xb24001866913d6 0x77c09d86a70e66)) (q (w 0x5ce4e6818a82bf 0x1a242fd82b5021a 0x57c39d82f90776 0x5ac16682cb0592) (w 0x1cc4399871b0d4e 0x1cbc07986f10042 0x502087c001021e 0x1cc4087873d028a))) (q (q (w 0x77c0bc813b0e66 0x18342e68132821f 0xb341678211094a 0x609d87330002) (w 0x1ee4163822f02a9 0x173c09941418b42 0x2a8c06782590282 0x1a9c0b580011056)) (q (w 0x1bc40d187330e36 0x4ec08786d901e6 0x3ce0f581288003 0x1cb409581db0e55) (w 0x109c1b683e707ba 0xeac204809905de 0xef441083091216 0x1e5c40e85e10e3a))))) (q (q (q (q (w 0x1e3c0c985510f12 0x4392871f0242 0x11141a88438821f 0x6644b741298332) (w 0x112413781428267 0x24c06780468277 0x6d40548153040a 0x291c126819b0362)) (q (w 0xa5c014802d0736 0x117c20a402984d6 0xe6c014824d036e 0x4e409e87ff005a) (w 0x37a014c26b0372 0x23ec0a840478392 0x6a41a382168127 0x81c22682a9043e))) (q (q (w 0xed206fc6dd039a 0x1d6c14f82a70556 0x7f44d080f7048e 0xa642d085430b06) (w 0x37420682df0bd6 0x19b420083bd0fae 0xd5419b874f066a 0xda41c584930dea)) (q (w 0x113438f80df0416 0x8cc39f87510d8a 0x29a414187e281bf 0xe2a09cc00304e6) (w 0x82c00181390696 0x95404d41398006 0x484049413d819e 0x23c1cf82828127)))) (q (q (q (w 0x10e41a3832c811f 0x23c0d581b703b6 0x8ac14a408f8272 0x5140478414828b) (w 0x4bc3e98a25025e 0x25ac358408f8272 0x2a4108802b090a 0x11941c981f9024a)) (q (w 0xafc438849307a2 0x6c09c87d3046e 0x6c40d581b704b2 0xeb2015c57109d6) (w 0xb7c411801b0136 0x4e401584150872 0x63c0d581b70762 0x6c443f402b89d6))) (q (q (w 0xd54196412f811e 0x16c20a2c767081a 0x1d7c4f2870d149a 0x37c0a280990e42) (w 0xafc12c808f010a 0xac2cc85e1025e 0x4e43e983b109d6 0x4be1828a2c8057)) (q (w 0x7d427d83d108e6 0x178c41885b3096e 0xac1d883e90132 0x21606f80850272) (w 0x2a4226820b0fc5 0x5163af80df890a 0x11fc0fa812f07a1 0x4be22482bf09de)))))) (q (q (q (q (q (w 0xac3e98085028a 0x4ba042c139011e 0x4e4047802b0fa6 0x4bc06f8778825f) (w 0xae047802b010a 0x6bc27781f5037d 0x7fc07683cb04aa 0xac011813904de)) (q (w 0x6bc0d487e2810b 0x9bc047808504a2 0x228c19f402b8056 0xae01588e303ea) (w 0x41f383e51295 0xcf41a78318810b 0xbd411e8084811f 0x102420684e501ee))) (q (q (w 0x1dc43b3808b077e 0x6a045c4dd01ea 0xb1c2cc85711586 0x39c09f81ed03ce) (w 0x244422b845c81bf 0x17442f587b9021a 0x9640a040ed8bc2 0x2af435181a30be2)) (q (w 0x9f207ac7130bb6 0x12dc07a82ad134e 0x140427d8297053e 0x20c42f085d10bd6) (w 0x9c13e412f8bc6 0xa5c27f8027896e 0x20c407682ad0566 0x14028812f0bc6)))) (q (q (q (w 0x78405440ed87d2 0x8040ec81d70712 0xa7c4f289e704b2 0x4bc20f80ed01ea) (w 0x1402883e9047e 0x3b62f585290b42 0x102407ac02b101d 0xfa4002805101da)) (q (w 0x27bc0d7814680a3 0x1a418c40ed84de 0x25f4054412f9422 0xfd209cc2c70512) (w 0x1ea41c0413f853e 0x57e3d584e2828b 0x5600a88050225 0x212089c20114e1))) (q (q (w 0x138c20480990462 0x1e2417787970bc2 0x24c448580890aa2 0x2120b5c0e7128e) (w 0x102404c823105ea 0x1e5c2f084e309ca 0x242c49285510f12 0x42d4417582a2)) (q (w 0x5f600082d482f3 0x20d20c0c0010b55 0x4171418b8002 0x6660008512831f) (w 0x2920cdc00112cd 0x409540a58002 0x44600081108257 0x28020cec00107e1))))) (q (q (q (q (w 0x405541ab8002 0x6be00082e48157 0x31a071c00101c5 0x411a40c78002) (w 0x6de0008436836b 0x3f203ac00100e9 0x403140fd8002 0x600080c280c7)) (q (w 0xd2014c0290519 0x1ffc01a40c384ee 0x55e06481568373 0x251a0dfc1c70e81) (w 0x20e3c0e70576 0x6640c541c984c6 0x62e12384bb042a 0x7cc01680a704a5))) (q (q (w 0x9844ef84e2805b 0x75e429861e839b 0x16843968171058d 0x2ba41b382590b9e) (w 0xafc1ce867b0eb6 0x8043b383b113c6 0xb9c16e82df120a 0x75c482810b067e)) (q (w 0x4c03a41718846 0x173407c809f075a 0x25ac2c085410a4e 0x3c0d5401381ae) (w 0x1d602280f9013e 0xbdc00783e7035d 0x3e407b8409081a 0x1142c085410fe6)))) (q (q (q (w 0x5943018247124a 0x47c000409f81ae 0x1f7c204840d001e 0x149c3f980f902a2) (w 0x3e06b81650a82 0x47c1f3849d1225 0x15d40cc817d0436 0xe4406285390a76)) (q (w 0x3dc17e80110142 0x286118816501f2 0xf9c17a818b0155 0x1024206811f002e) (w 0x1e242f581510fbe 0x8c4050853d0a86 0x160444884e50492 0x35c04f800f0c42))) (q (q (w 0x60a00bc3c902ca 0x2302050c3e30a1e 0x28415a81b10352 0x1aac1f5867d0306) (w 0xd544c640a18d5a 0x1c413784068157 0x8401840718276 0xbbc00c80ac8063)) (q (w 0x39c11c8a33081a 0x17340448a37008a 0x84c4b585810fe6 0x160c4918124808b) (w 0x10241d385eb096e 0x3f421481908113 0xe0427282f70022 0x178430c80f900ce))))))) (q (q (q (q (q (q (w 0x173c41185430b06 0x98c06e81c3120e 0x143414b88028023 0x1e942f584b70b42) (w 0xaf44074067881a 0x236337808d0762 0x31640783b10489 0x35e40783b111c5)) (q (w 0x7a44fe82971359 0x199c407803b089a 0xe841d182db096e 0x45432d80d702c2) (w 0xfa404d84f707fa 0x19b4335836f011a 0x6cc062866f0cba 0x3b401a408d81ea))) (q (q (w 0x203c1d883bd0036 0x99429040c5811a 0x1e241908599031e 0x364191878f041e) (w 0x16640e8809281af 0x1e3c06b87890536 0x1d743638721009e 0xedc1e086ad01b2)) (q (w 0x1d04046874f06de 0xec40764093818a 0x314049870d101e 0x21fc093843281af) (w 0x27f404b834b0362 0xaf4226803b067e 0x36440783b104be 0x1bdc3a0808d0d5a)))) (q (q (q (w 0x314049870d01ae 0xee07a80c50e42 0x1360e3842b0099 0x1d62046c32502f1) (w 0x24fc56c409385e2 0x6e415a82b102e6 0xfa451f4097806a 0x1a2a062c74d14ea)) (q (w 0x1aa40108131012e 0x35e39f8741006a 0x6b43a3814f0bb5 0xa5c25b8a6715b2) (w 0x1a2c1f5892f147e 0x35c01080cf012e 0x9a401a873f018a 0x25e3a587410e3a))) (q (q (w 0x1fc44ba8211010d 0x4341f1830b0d32 0x18242e48187006e 0x171c06c87b911de) (w 0x1d6405b86b70b9e 0x21e01d80970eca 0x31a062c36f02c5 0x35e2d087b90a86)) (q (w 0x9448585eb023a 0xb7c19585da81db 0x11dc1d681ad0eaa 0xd541e389271046) (w 0x1d44355870b01da 0x1413480c50d8a 0x43e087870481eb 0x11dc1a641278d4a))))) (q (q (q (q (w 0x1aac385816d01da 0x9a406286c50ea2 0xf6207ac0f5024e 0x1ec18a882306aa) (w 0x4ee134803b05e2 0x4ec38583cf0eb5 0x43a0a7c03b04d2 0x3d40a786a5000a)) (q (w 0x28419440f58076 0x52c21d40a188ee 0xea416f80a1035a 0x108c03183e3115e) (w 0x1aac1b786a50d3a 0x1fac23b831080c7 0x1a94031820303c6 0x18c1e786b880c7))) (q (q (w 0x36455e86a504d2 0xec04b808701ea 0x249c1a3810a80c7 0x6f2050c32908ee) (w 0xcac0a082df0b9e 0x6b43aa85db0346 0x16c207ac03b0142 0x80c0b68753070a)) (q (w 0x9a406286ab01ea 0x80c1c240f58076 0x15400281930152 0x21c01d809701ea) (w 0x1d447740f580c6 0x188c3dc8543033e 0x1aac3ad88d7026a 0xec134813b0d8a)))) (q (q (q (w 0x1c7c006872c80eb 0xec04b80f500ea 0x3d60318277010e 0x52c2ed89ed0ac5) (w 0x42e01082770d66 0x249c10183430fd5 0x28fa050c4770142 0x42c05088930306)) (q (w 0x33c06c86a504d2 0x21c01d809701ea 0x35c2e7406380c6 0xa3c13483ab023e) (w 0x1ab4390836f01b2 0x18c363875d0e9e 0x18e01d8097010e 0x1fc41088043013d))) (q (q (w 0x251c3c7810d0e2e 0x17243dc86990616 0x1adc06e85cf007a 0x1dbc3678701016e) (w 0x18c00d803b0eb2 0xd1c0ae80f0810f 0x6b40b6889905be 0x6c06286f50142)) (q (w 0x53c13b8074812f 0x6c01d8041012e 0x1afc00b40758136 0xf5c090841d00ba) (w 0x17240c3828f063e 0xc94022405d86de 0x16043f98307004a 0x1d4437a870b155a)))))) (q (q (q (q (q (w 0xbc2022c05d0d8a 0x1a8435586a303ee 0x61c00b4045808a 0x1c7c36086ef0e46) (w 0x1dc400b405d8d4a 0x9dc02e40978da2 0x26c03a8043008a 0x21c031801b0076)) (q (w 0x1ee40638720808b 0x110c2e785990a7a 0x26c13181bf023e 0x1d9437b828f06f6) (w 0x1b1c3ae874f0d5a 0x18c00d803b008a 0xad41454045809e 0x18e091809880bb))) (q (q (w 0x864140829b0a41 0xdc41928575031e 0x99420480fd06da 0x16642f082ef0756) (w 0x106c4858589103a 0x4842a785510f12 0x1dbc11f8717006e 0x1d6406c872b0d9e)) (q (w 0x9c4dc40378d6e 0x1e1444782b3052e 0xdc010805d0516 0x1adc06c81310d32) (w 0x49a013c7590e96 0xd400286a501b2 0x1e3c05580ec806f 0x176c06686cb0ed6)))) (q (q (q (w 0x298c2f8407584d2 0x1c4c06c8074810f 0xec04385db019a 0x2de0f8809f806a) (w 0x7c43aa80870bb5 0x16841fc40b7816e 0xd6c01282970bd6 0x11dc493835506c2)) (q (w 0xa844c6402584d2 0x3c63c7812101af 0x940f1816701b2 0x940b640f5806a) (w 0xec01a80b701ea 0x1e5c1a38908816f 0x17ac2f2821f0b42 0x9a40358099087a))) (q (q (w 0x30406b809081eb 0xec4fb80d901ea 0x109c18e4091806a 0x1c6403580990183) (w 0x3c411340d78e22 0x35e134803501ae 0xd406c82271579 0x35c048809e81fb)) (q (w 0x9c01b80b701fa 0x2048c03b008a 0x4740cf83ad0032 0x3544c688230a7e) (w 0xd542cc859d125e 0x1d6c07689e5053e 0x1b143a886ab0e16 0x9a405b80fd0122))))) (q (q (q (q (w 0xec0138035006e 0xdac13e4001808a 0x45451f8913096e 0xa5c0c2403787d6) (w 0x1a2c02e828b0e9a 0x1cfc3548269006e 0x9a408240378e3a 0x24bc14b80a68123)) (q (w 0x19f401283eb0216 0x27e048802100ba 0x4d414b828b0cf9 0x27c0c186b9125e) (w 0xdc13480910d56 0x7140c940378042 0x2cc00280a90052 0x9c000803700aa))) (q (q (w 0x21a000c03b008a 0x230c10f400583e6 0x20842a882df0f2e 0x1ab406c81210f1e) (w 0x1c843b282690e82 0x5ec41040278e9e 0x1ab406c81210f1e 0x21d2014c7410ebe)) (q (w 0x1c340148027010e 0x1d9413480450076 0x9e000874f0e42 0x11401380910d59) (w 0x439087650e82 0x54c44c4001809e 0x10b40408776804f 0x24c412e82df0312)))) (q (q (q (w 0xa63ac86b70242 0x9fc0c48201149d 0x3c090859f04ba 0xa43be85db0d6e) (w 0x1b3c380871701ba 0x11401d87590ede 0xa600080410036 0x1a8c01bc12d002d)) (q (w 0x1bb435f870f0292 0x9407886b880ab 0x20600d805500c6 0x93c29f801f0391) (w 0x1674497811d0492 0xa7c4a385711046 0x1d6c4c683c713ca 0x1c2c076802506aa))) (q (q (w 0x1b143a886ab0dea 0x6c014809b0102 0x20600080410076 0x77c00882df10b5) (w 0x1d435086af03c6 0x6c014805501e2 0x11404080410076 0x24ba008c0010136)) (q (w 0x7c13d853f0392 0x924123824f0b3a 0x15c4411811d01d6 0xd544c683c7128e) (w 0x1aac37a870b01da 0x26c00886c50ea2 0x4020801b0076 0xdac1a040118052)))))))) (q (q (q (q (q (q (q (w 0xa620480890bc2 0x4ac2fc84270381 0x2641b683e70302 0x178417783ab0812) (w 0x106c4858797103a 0x1e3c09085510f12 0x1be437a86ed0d42 0x1e5c210407584c6)) (q (w 0x1e3c090855102ea 0x29241a58a688103 0xbdc042408989a6 0x26421088d5047a) (w 0x186407b80f90812 0x173c41185430bc2 0x21606e824f120e 0x1bbc02a80810d49))) (q (q (w 0x1cac38f801b00ea 0x4022803b0136 0x79405440118022 0x160413f82890492) (w 0x1c0435b800f0b3e 0x1043ac876f0d9e 0x26406086fa80ab 0x9438180f500d6)) (q (w 0x22a03ac01b0dea 0x1e5c29f87f30132 0x5a045c59d0b3e 0x121409887690d92) (w 0x22a00bc0a9019a 0x9c00b8289004a 0x9dc00d808505be 0x22441b58078802f)))) (q (q (q (w 0x74c2e7862312ee 0x1d6c09a80130422 0x5c36286ab004a 0xec04d805500ea) (w 0x4413b801b008a 0x2a2009c0010082 0x44c1244017811e 0x2c42cf858104fe)) (q (w 0x1df435b85db001e 0x1d643b786cf0e02 0x3e04d80410076 0xba401980cb05e5) (w 0xadc1128083034a 0x80443e4025856a 0x22c035827f087a 0x1a0c37d80250e06))) (q (q (w 0x1bf409884810bb6 0x10401d86f50d42 0x3c077809b008a 0x9e00080110026) (w 0xce4c6802500e5 0xcc4a384310151 0xd541ea898d124e 0xfac1f18067074a)) (q (w 0x25c35c40338036 0x78c4c6894680ab 0xe94019835507aa 0xfa41f5805500ce) (w 0x6c01483e304ee 0x38c00c81108067 0x2634177815b033a 0x941aa824f0d1a))))) (q (q (q (q (w 0x1b141f18067115e 0x2ac4a340558ea2 0x21dc03b810d1216 0x1d540b685db00aa) (w 0x9c01480330d56 0xec04d80ef001e 0x104008801b008a 0x1bba007c0130002)) (q (w 0x1a92009c00f0002 0x1b0439180b3006e 0x1cac009827704c6 0x3c38f800f0022) (w 0x228c1128766801f 0x26341e6868f052e 0x1e3c09080b90482 0x1d3c38687210d5a))) (q (q (w 0x6c37b826301ba 0x54c06f80168023 0x1e2c09740138036 0x1d7c24280a90512) (w 0x1bdc00d86ad0026 0x123c44c40138e42 0x263416f81890696 0x21a4300893104ba)) (q (w 0x374131874f0d1e 0x123c4c640178d5a 0x254404182e9034a 0x1dc08687ff128e) (w 0xd7c39086ad002e 0x98c008801310ea 0xec00787650dee 0x13c000801b008a)))) (q (q (q (w 0xad401081728003 0x5443c7810d0cca 0xbc402085cf0f72 0x196c3358679018a) (w 0x3e000803b0262 0xdb41f389f30255 0xbbc1aa83ab0812 0x242c3cb881d0bc2)) (q (w 0x4842a887891042 0x172008c4f70f1e 0x12dc0af40138042 0xa4c1088065048e) (w 0x10c0ba810d0fe2 0x199415a80130cc6 0x19e4338800f0022 0x4c432d86670cd6))) (q (q (w 0x3e000803b0cda 0xa5c12c802d0081 0x6640cd83f50272 0x47c08d80190cca) (w 0x5440aa878f075a 0x1ee4411883112b2 0x17ac2f085e30b42 0x19ec1f480990b92)) (q (w 0x197c338803b001e 0x19b4333866b0cf2 0xa1c04a400f8002 0x11c1bb4011817e) (w 0x8410e89b1020e 0x96409e82530022 0xec050809b019e 0x4600086670cf2)))))) (q (q (q (q (q (w 0x17a40ca895f0151 0x197c33885190536 0x19ca00bc1f30cca 0x2c0d381a10b62) (w 0x7fc00b8199007e 0x964133813d04a6 0x26c06786790cbe 0x19ac32e80e501c2)) (q (w 0xb041ad40178002 0x249c1aa8361081a 0xec008801708ee 0x4600086670cf2) (w 0x12e4052898906cd 0x181c41183e906de 0x199200cc0990bc2 0x6400b80630566))) (q (q (w 0x33c04d80110cf6 0xec3378103001e 0x114c33c866b0cbe 0x4336865d0cce) (w 0x20740e683aa801f 0x19ca008c7970a46 0x19d424085db15a6 0x5e000800f035a)) (q (w 0x4e0078013010d 0x3bc04080250cc9 0x196c00986630086 0x5c33c803b0262) (w 0x19b433381030cde 0x120433985db0cba 0x4e000800f0cea 0x33c04d80051055)))) (q (q (q (w 0x12042ed86730026 0x5c000800f0cea 0x10c080827e800b 0x160c33980510cc6) (w 0x17ac24085a10f72 0xec336865d0132 0x199c00786750cd6 0x4002867b002e)) (q (w 0x40d980010cde 0x1c2c00687188003 0xdbc1f4820e800b 0x2abc04a8142801b) (w 0xa1c03880a9089a 0x3e000826f017e 0x3e007802b0001 0x97c477811f018d))) (q (q (w 0x1c3c2d087b90a86 0x173c37687050d7e 0x4e06c82f108d2 0x15042938599018d) (w 0x24942c08571023a 0x1c2c12f8213155a 0x1b143a8871f0dea 0x502009c0d90026)) (q (w 0x4c0154017918a 0x401d8035001e 0x4e0388000801f 0x71417d830f0015) (w 0x9bc3a284850152 0x51a010c02315b2 0x8e000826f032a 0x1d4c12180490b91))))) (q (q (q (q (w 0x2abc242898b0ebe 0x36401180258152 0x80c000803b0042 0x2bb2010c00f0026) (w 0x3c0008313035a 0x1f941f681708047 0x15341aa83e900a6 0xb5c02d807b0b92)) (q (w 0x8c054844100c2 0x2adc00d80010076 0xd541c540238042 0x23c0b6835f00f6) (w 0x2adc00d800f0002 0x9401182030042 0x401d80230406 0xac0108ab70036))) (q (q (w 0x754123400f8002 0x160c16182c7155a 0x61c2e783e90b42 0x26c12f89770b92) (w 0x1ab41b780130d42 0x1abc34e86a50d56 0x4e007803b0d52 0xcf40cc813f0d45)) (q (w 0xc3402585a11062 0x17ac2f180d301b6 0x2642e4858d1226 0x2a422586b90306) (w 0x1ac41b781e3090a 0x1aa4357869d0d4a 0x4c10186ab0d5a 0xac00780010076)))) (q (q (q (w 0x1c32007c04f0002 0xe2c0544005800a 0x15c49a806f06aa 0x1c4030809b0c6e) (w 0x197433580010076 0x19bc336836f001e 0x3c33581b30cce 0x48419e86648027)) (q (w 0x862c68913061a 0x262c1f482430cf5 0x120405486750042 0x19743378001090a) (w 0xec335866d06de 0x6cc00986730406 0x6000802b001e 0x342007c79d0e9d))) (q (q (w 0x140c51340138b32 0x9b446040218002 0x31400240238002 0x1c1408c86ed01ce) (w 0x6c38581770e2e 0x20740088092800b 0x2b4a008c81d0612 0x3443ad4025835a)) (q (w 0x1d6438f859d029a 0x30c07384690022 0xc10580fa8023 0x400180250002) (w 0x274c1c78344804b 0x8341b283010412 0x9e000800300fe 0x8400d402982d2))))))) (q (q (q (q (q (w 0x8e0ca80228043 0x2016c0590001 0xb40014033866a 0xd0c17f40378002) (w 0xee01282030fd6 0x32002c0050d45 0xeec01786b701ce 0x292c489400d905a)) (q (w 0x1ae201fc1210022 0xfc34e86b70032 0x36229836f001a 0x1aac09b80110de9) (w 0xbec0108005001a 0x400180250406 0x132002c03b006e 0xcc002400d8426))) (q (q (w 0x1601282031316 0x1c3437b836f0019 0x1d3c356800f0ebe 0x8422981df000a) (w 0xc012820305f6 0xc04780370002 0x1601282030002 0x3600080230005)) (q (w 0x289c07482af0015 0x3400080030062 0x82c0f7400d800a 0xf7c07380ae801f) (w 0xbb40e5401183c6 0xd7c00083b10776 0x3400d8025000a 0xd54534832e8033)))) (q (q (q (w 0x6449a805700d2 0x5b40f1801106de 0x3400d835f0326 0x1401280010006) (w 0xe400481ce800b 0x2600089d306ca 0x5ba006c0290009 0x94006823b0902)) (q (w 0x1f1438c4005800a 0x55a006c75b0e06 0xfac0c681b700d2 0x1af4341882d053a) (w 0xd400080030df2 0xeec04040118192 0x66073806d0d32 0x1fe40bf876f0369))) (q (q (w 0xf400a8261058a 0x6405c829d07d6 0x153c3c485490b32 0x1400880e7128e) (w 0x2e2008c0c9006a 0x1bd4346875904c2 0x20cc05c868e802b 0xd400a80110dee)) (q (w 0x1bb40a487168023 0xac05980370022 0x160c00b4011800a 0x5e14f81ba802b) (w 0x96c14f80690319 0xc00287850616 0x3200cc1210002 0x17ac2f187b9002e))))) (q (q (q (q (w 0x5d2006c035000a 0x1c0c3b880e704c2 0x5143e240178132 0x1cb4377872b07d2) (w 0x8609481328037 0x1f1c14f81bb0a9d 0x8e002882d005e 0x3401180170031)) (q (w 0x6c0908035000a 0x84001400d806a 0x7c05640178002 0x28cc124840d05de) (w 0x4742b887f3075a 0x16642cf811707e6 0xa7c0a687ad01aa 0xf541c0401984c2))) (q (q (w 0x542e785eb1466 0x4640bb80e702d6 0x1bb4382870f0e2e 0x400180050e1a) (w 0x774451401b806a 0x2241e9800f003a 0x34007c0050416 0xdc00d80010006)) (q (w 0x1e240098766801b 0xd7c07387c500fa 0x1c8437b88330eca 0xdc01a801b001a) (w 0xe0c046400d802e 0x28cc206838105de 0x542e785eb075a 0x1d6409b82610032)))) (q (q (q (w 0x1d3c37a80ff0e16 0x3438f86c50ea2 0x4b401a80010006 0x1401580370022) (w 0xc0138008801b 0x2d402f81590002 0x34000800982d2 0x18c00786b8801b)) (q (w 0x4001802d0766 0xeec35186ab0d4a 0x3435680350d6e 0x1401580010012) (w 0x2f428281248013 0x2740cb88430572 0x20c1a780bb0016 0x1420a81c50632))) (q (q (w 0x141412b400d855e 0x88408488a31196 0x28c00581fb0496 0x3cc00282af0416) (w 0xc00282af001a 0xac00b80090002 0x1ffc04e400d800a 0x3e20a83190106)) (q (w 0x2415782750015 0x95a005c0010006 0x2c00381fb056e 0x1401582af001e) (w 0xc0048017001a 0x2 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h84 h90 h95 h96 h97 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076017 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1182,(R (R Z2377 u109 109) u112 112),Z3820⟩,⟨(R u103 Z342 103),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2817 55) 63),Z3943⟩,⟨Z604,(R u98 Z1827 98),(R (R Z3201 u61 61) u64 64),Z4048⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z2119 34),Z3578,Z4165⟩⟩,⟨⟨(R u65 Z115 65),Z1277,(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R u1 Z414 1),Z1507,(R (R Z2934 u59 59) u61 61),(R Z3964 u79 79)⟩,⟨Z634,(R u34 Z1910 34),Z3328,(R (R Z4070 u96 96) u112 112)⟩,⟨Z960,(R u98 Z2160 98),Z3619,Z960⟩⟩,⟨⟨(R u1 Z195 1),Z1343,(R u120 Z2678 120),Z3901⟩,⟨Z455,(R (R Z1628 u31 31) u64 64),Z2977,(R Z3987 u96 96)⟩,⟨Z713,(R u103 Z1985 103),Z3437,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1046,Z2232,Z3703,Z1046⟩⟩,⟨⟨Z244,Z1401,(R Z2725 u61 61),Z3922⟩,⟨Z525,Z1754,(R (R Z3093 u59 59) u64 64),Z4026⟩,⟨Z782,(R u120 (R u103 Z2043 103) 120),Z3495,(R Z4136 u112 112)⟩,⟨(R u55 Z1133 55),(R (R Z2302 u47 47) u61 61),Z3758,(R u55 Z1133 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1214 84),(R (R Z2458 u47 47) u64 64),Z3835⟩,⟨Z363,Z1479,(R u120 Z2897 120),Z3947⟩,⟨Z615,(R u98 Z1839 98),(R (R Z3224 u125 125) u128 128),(R Z4054 u107 107)⟩,⟨Z917,(R u34 Z2131 34),Z3591,Z917⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1285 u81 81) u90 90),(R u55 Z2601 55),Z3873⟩,⟨(R u1 Z421 1),Z1514,Z2947,(R (R Z3970 u79 79) u107 107)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1918 34),Z3339,(R Z4076 u96 96)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2191 u47 47) u59 59),Z3635,(R u84 (R u82 Z997 82) 84)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1366 u31 31) u59 59),(R u84 Z2682 84),(R Z3907 u107 107)⟩,⟨Z498,(R u34 (R u1 Z1663 1) 34),Z2991,Z4005⟩,⟨Z721,(R u103 Z1991 103),Z3452,(R Z4121 u107 107)⟩,⟨Z1069,Z2242,Z3719,Z1069⟩⟩,⟨⟨Z300,Z1413,Z2745,Z3926⟩,⟨Z541,(R u103 Z1791 103),Z3111,Z4032⟩,⟨Z786,(R u120 Z2056 120),Z3521,Z4141⟩,⟨(R u55 Z1142 55),Z2332,Z3763,(R u55 Z1142 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1235,Z2511,Z3842⟩,⟨Z379,(R (R Z1496 u95 95) u125 125),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3953⟩,⟨Z620,Z1872,Z3317,Z4059⟩,⟨(R Z940 u20 20),(R u34 Z2137 34),Z3596,(R Z940 u20 20)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2623,Z3878⟩,⟨(R u65 Z437 65),Z1520,(R (R Z2960 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z681,(R u98 Z1937 98),Z3384,(R Z4083 u109 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2223,Z3642,(R u84 (R u82 Z1007 82) 84)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),(R u84 Z2693 84),Z3912⟩,⟨Z513,(R u34 Z1716 34),Z3003,Z4015⟩,⟨(R (R Z747 u31 31) u47 47),(R u111 (R u103 Z2002 103) 111),Z3463,(R Z4125 u109 109)⟩,⟨(R u18 Z1077 18),(R (R Z2271 u107 107) u112 112),Z3733,(R u18 Z1077 18)⟩⟩,⟨⟨Z314,Z1430,(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨(R (R Z563 u79 79) u107 107),(R u34 Z1802 34),(R (R Z3120 u123 123) u128 128),Z4036⟩,⟨Z796,Z2077,Z3540,Z4151⟩,⟨Z1156,Z2342,Z3774,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1259,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨Z404,Z1501,(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3959⟩,⟨Z630,(R u103 Z1894 103),Z3323,Z4064⟩,⟨(R u84 Z950 84),(R u98 Z2152 98),Z3614,(R u84 Z950 84)⟩⟩,⟨⟨Z172,(R u18 Z1305 18),(R (R Z2645 u119 119) u123 123),Z3896⟩,⟨(R u65 Z447 65),(R (R (R Z1552 u86 86) u90 90) u96 96),Z2966,(R Z3980 u79 79)⟩,⟨Z700,(R u98 Z1944 98),Z3412,Z4097⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2228,Z3670,(R u84 (R u82 Z1012 82) 84)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R u55 Z2704 55),Z3917⟩,⟨Z519,(R u98 Z1736 98),(R (R Z3016 u90 90) u114 114),Z4020⟩,⟨Z777,Z2029,Z3488,(R Z4131 u109 109)⟩,⟨(R u18 Z1089 18),(R (R Z2297 u47 47) u61 61),Z3741,(R u18 Z1089 18)⟩⟩,⟨⟨(R u103 Z330 103),Z1452,(R u120 Z2782 120),Z3938⟩,⟨Z590,(R u34 Z1813 34),Z3196,Z4042⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2089,Z3560,Z4157⟩,⟨(R (R Z1177 u95 95) u119 119),Z2354,Z3799,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1184,(R (R Z2378 u109 109) u112 112),Z3823⟩,⟨(R u103 Z345 103),(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2821 55) 63),Z3944⟩,⟨Z610,(R u98 Z1828 98),Z3220,Z4049⟩,⟨(R u18 Z894 18),(R u34 Z2122 34),Z3579,Z4166⟩⟩,⟨⟨(R u65 Z116 65),Z1280,Z2594,Z3864⟩,⟨(R u1 Z415 1),Z1509,(R (R Z2935 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨Z643,(R u34 Z1911 34),Z3333,(R Z4071 u96 96)⟩,⟨Z961,(R u98 Z2163 98),Z3620,Z961⟩⟩,⟨⟨(R u1 Z199 1),Z1344,(R u120 Z2679 120),Z3902⟩,⟨(R Z483 u2 2),(R (R Z1629 u31 31) u64 64),Z2978,(R Z3995 u107 107)⟩,⟨Z718,(R u111 (R u103 Z1986 103) 111),Z3439,(R Z4116 u107 107)⟩,⟨Z1063,Z2233,Z3706,Z1063⟩⟩,⟨⟨Z275,Z1404,Z2732,Z3923⟩,⟨Z529,Z1766,(R (R Z3094 u59 59) u64 64),Z4028⟩,⟨Z783,(R u103 Z2044 103),Z3496,(R Z4138 u112 112)⟩,⟨Z1135,Z2329,Z3759,Z1135⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u120 (R u84 Z1215 84) 120),(R (R Z2459 u47 47) u64 64),Z3837⟩,⟨Z374,Z1481,(R u120 Z2898 120),(R Z3950 u107 107)⟩,⟨Z616,(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),(R Z4055 u109 109)⟩,⟨Z934,(R u34 Z2132 34),Z3593,Z934⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1286 u81 81) u90 90),(R u55 Z2606 55),Z3874⟩,⟨(R u1 Z423 1),Z1515,Z2948,(R (R Z3971 u79 79) u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1922 34),Z3351,(R Z4077 u96 96)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2193 u47 47) u59 59),Z3637,(R u84 (R u82 Z998 82) 84)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1367 u31 31) u59 59),(R u120 Z2690 120),(R Z3908 u109 109)⟩,⟨(R (R Z509 u66 66) u90 90),(R u34 (R u1 Z1666 1) 34),Z2992,Z4007⟩,⟨Z722,(R u111 (R u103 Z1993 103) 111),Z3456,(R Z4122 u107 107)⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3721,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z302,(R Z1418 u20 20),(R (R Z2747 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z546,(R (R Z1796 u97 97) u107 107),Z3113,Z4033⟩,⟨Z787,Z2064,Z3524,Z4143⟩,⟨(R u55 Z1145 55),Z2333,Z3764,(R u55 Z1145 55)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1248,Z2525,Z3848⟩,⟨Z400,(R (R Z1497 u95 95) u125 125),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3955⟩,⟨Z621,(R Z1875 u39 39),Z3318,Z4060⟩,⟨(R Z941 u20 20),(R u98 Z2145 98),Z3602,(R Z941 u20 20)⟩⟩,⟨⟨Z139,(R u18 Z1299 18),Z2624,Z3879⟩,⟨(R u65 Z440 65),Z1525,(R (R Z2961 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨Z694,(R u98 Z1938 98),Z3385,(R Z4085 u112 112)⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2224,Z3644,(R u84 (R u82 Z1009 82) 84)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),Z2700,Z3913⟩,⟨Z516,(R u34 Z1719 34),(R Z3012 u114 114),Z4017⟩,⟨(R (R Z748 u31 31) u47 47),(R (R u103 Z2007 103) u119 119),Z3464,(R Z4127 u109 109)⟩,⟨(R u18 Z1081 18),Z2281,Z3735,(R u18 Z1081 18)⟩⟩,⟨⟨Z317,(R u84 Z1440 84),Z2753,Z3934⟩,⟨(R (R Z564 u79 79) u107 107),(R u34 Z1810 34),(R (R Z3122 u123 123) u128 128),(R Z4039 u107 107)⟩,⟨Z797,Z2080,Z3543,Z4153⟩,⟨Z1158,Z2343,Z3789,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1260,(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z406,Z1502,Z2912,Z3960⟩,⟨Z631,(R (R Z1903 u97 97) u109 109),Z3324,(R Z4065 u96 96)⟩,⟨(R u84 Z951 84),(R u98 Z2154 98),Z3615,(R u84 Z951 84)⟩⟩,⟨⟨(R u84 Z175 84),(R u18 Z1306 18),(R (R Z2646 u119 119) u123 123),(R Z3897 u79 79)⟩,⟨(R u65 Z449 65),Z1617,Z2968,Z3981⟩,⟨Z701,(R u98 Z1948 98),Z3417,Z4099⟩,⟨(R u84 Z1021 84),Z2229,Z3690,(R u84 Z1021 84)⟩⟩,⟨⟨(R u65 Z237 65),Z1395,(R u55 Z2712 55),Z3918⟩,⟨Z521,(R u98 Z1739 98),(R (R Z3017 u90 90) u114 114),(R Z4023 u107 107)⟩,⟨Z778,(R (R Z2034 u39 39) u56 56),Z3489,(R Z4132 u109 109)⟩,⟨(R u18 Z1093 18),(R Z2298 u47 47),Z3745,(R u18 Z1093 18)⟩⟩,⟨⟨Z332,Z1453,Z2787,Z3939⟩,⟨Z591,(R u34 Z1814 34),(R (R Z3198 u61 61) u64 64),Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),Z2100,Z3572,Z4159⟩,⟨(R (R Z1179 u95 95) u119 119),Z2374,Z3806,(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1190,(R (R Z2379 u109 109) u112 112),Z3830⟩,⟨Z353,(R (R Z1473 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),Z3945⟩,⟨Z612,(R u98 Z1836 98),Z3221,(R Z4050 u96 96)⟩,⟨(R u18 Z896 18),(R u34 Z2125 34),Z3582,Z4167⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1282 u81 81) u90 90),(R u55 Z2595 55),Z3866⟩,⟨(R u1 Z417 1),Z1510,(R (R Z2938 u59 59) u61 61),(R (R Z3966 u79 79) u96 96)⟩,⟨Z650,(R u34 Z1916 34),Z3335,(R Z4073 u96 96)⟩,⟨Z962,Z2166,Z3632,Z962⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1363 u31 31) u59 59),(R u120 (R u84 Z2680 84) 120),(R Z3903 u96 96)⟩,⟨(R Z484 u2 2),(R (R Z1630 u31 31) u64 64),Z2989,(R Z3997 u109 109)⟩,⟨Z719,(R u103 Z1988 103),Z3445,(R Z4118 u107 107)⟩,⟨Z1064,Z2235,Z3716,Z1064⟩⟩,⟨⟨Z282,Z1406,Z2733,Z3924⟩,⟨Z530,(R Z1769 u39 39),(R (R Z3096 u59 59) u64 64),Z4029⟩,⟨Z784,(R u120 (R u103 Z2047 103) 120),Z3498,(R Z4139 u112 112)⟩,⟨(R u55 Z1136 55),Z2330,Z3760,(R u55 Z1136 55)⟩⟩⟩,⟨⟨⟨Z88,(R u120 Z1218 120),(R (R Z2460 u47 47) u64 64),Z3840⟩,⟨Z377,Z1490,(R u120 Z2901 120),(R Z3951 u109 109)⟩,⟨Z618,Z1852,(R (R Z3226 u125 125) u128 128),(R Z4056 u112 112)⟩,⟨Z935,(R u34 Z2134 34),Z3594,Z935⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1290 18),(R u55 Z2613 55),Z3875⟩,⟨(R u1 Z424 1),Z1516,Z2958,(R (R Z3972 u79 79) u112 112)⟩,⟨Z671,(R u34 Z1923 34),Z3355,(R Z4078 u96 96)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2195 u47 47) u59 59),Z3639,(R u84 (R u82 Z999 82) 84)⟩⟩,⟨⟨(R u1 Z213 1),Z1370,(R u120 (R u84 Z2691 84) 120),(R Z3909 u112 112)⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 (R u1 Z1668 1) 34),Z2994,Z4011⟩,⟨Z723,(R u111 (R u103 Z1995 103) 111),Z3460,(R Z4123 u107 107)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2269,Z3722,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨Z305,(R u84 Z1428 84),(R (R Z2748 u119 119) u125 125),(R Z3930 u109 109)⟩,⟨(R (R Z560 u79 79) u107 107),Z1799,(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨Z791,Z2065,Z3525,Z4147⟩,⟨(R u55 Z1148 55),Z2339,Z3765,(R u55 Z1148 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3849⟩,⟨Z401,(R (R Z1499 u95 95) u125 125),(R u120 (R Z2908 u119 119) 120),Z3956⟩,⟨Z622,(R u103 Z1881 103),Z3319,Z4062⟩,⟨(R u84 Z948 84),(R u98 Z2148 98),Z3603,(R u84 Z948 84)⟩⟩,⟨⟨(R (R Z164 u2 2) u20 20),(R u18 Z1302 18),(R (R Z2641 u119 119) u123 123),Z3881⟩,⟨(R u65 Z443 65),Z1536,(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z695,(R u98 Z1942 98),Z3392,Z4091⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2226,Z3651,(R u84 (R u82 Z1010 82) 84)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R u55 Z2701 55),Z3915⟩,⟨Z517,(R u34 (R Z1729 u2 2) 34),(R (R Z3013 u90 90) u114 114),Z4018⟩,⟨(R (R Z749 u31 31) u47 47),Z2011,Z3465,(R Z4128 u109 109)⟩,⟨(R u18 Z1087 18),Z2283,Z3737,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z1443 u90 90) u96 96),(R Z2776 u56 56),Z3935⟩,⟨Z565,(R u34 Z1811 34),(R Z3123 u128 128),(R Z4040 u109 109)⟩,⟨Z814,Z2086,Z3553,Z4155⟩,⟨Z1161,Z2344,Z3793,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1273,(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R u1 Z408 1),Z1503,Z2922,(R Z3961 u79 79)⟩,⟨Z632,Z1905,Z3325,(R (R Z4068 u96 96) u107 107)⟩,⟨(R u84 Z952 84),(R u98 Z2157 98),Z3616,(R u84 Z952 84)⟩⟩,⟨⟨(R u84 Z184 84),(R u18 Z1308 18),Z2647,Z3898⟩,⟨(R u65 Z450 65),Z1620,Z2971,Z3983⟩,⟨Z705,(R u98 Z1949 98),Z3432,Z4101⟩,⟨Z1023,Z2230,Z3691,Z1023⟩⟩,⟨⟨(R u65 Z238 65),Z1398,(R u55 Z2713 55),(R Z3919 u79 79)⟩,⟨Z522,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,(R Z4024 u109 109)⟩,⟨Z780,(R u120 (R u103 Z2040 103) 120),Z3491,(R Z4133 u112 112)⟩,⟨(R u18 Z1094 18),(R (R Z2299 u47 47) u61 61),Z3749,(R u18 Z1094 18)⟩⟩,⟨⟨(R u103 Z333 103),(R Z1468 u31 31),(R u120 Z2793 120),(R Z3940 u79 79)⟩,⟨Z595,(R u34 Z1815 34),(R (R Z3199 u61 61) u64 64),Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3574,Z4160⟩,⟨(R (R Z1180 u95 95) u119 119),Z2375,Z3813,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1196,(R (R Z2456 u47 47) u64 64),Z3833⟩,⟨Z357,Z1478,(R (R u55 (R Z2829 u39 39) 55) u56 56),(R Z3946 u96 96)⟩,⟨Z614,(R u98 Z1837 98),Z3223,Z4051⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),(R u34 Z2128 34),Z3589,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1283 u81 81) u90 90),(R u55 Z2600 55),Z3868⟩,⟨(R u1 Z420 1),Z1513,Z2946,(R Z3967 u79 79)⟩,⟨Z652,(R u34 Z1917 34),Z3337,(R Z4074 u96 96)⟩,⟨Z963,Z2174,Z3633,Z963⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1364 u31 31) u59 59),Z2681,Z3904⟩,⟨Z486,(R (R Z1631 u31 31) u64 64),Z2990,(R Z3999 u112 112)⟩,⟨Z720,(R u111 (R u103 Z1989 103) 111),Z3449,(R Z4119 u107 107)⟩,⟨Z1065,Z2240,Z3718,Z1065⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1407,Z2736,(R Z3925 u96 96)⟩,⟨Z531,(R u103 Z1778 103),(R Z3097 u64 64),Z4031⟩,⟨Z785,(R u120 Z2053 120),Z3505,(R Z4140 u112 112)⟩,⟨(R u55 Z1139 55),Z2331,Z3762,(R u55 Z1139 55)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u120 (R u84 Z1227 84) 120),Z2488,Z3841⟩,⟨Z378,(R (R Z1495 u95 95) u125 125),(R u120 Z2904 120),(R Z3952 u112 112)⟩,⟨Z619,Z1861,(R (R Z3227 u125 125) u128 128),Z4057⟩,⟨(R Z938 u20 20),(R u34 Z2135 34),Z3595,(R Z938 u20 20)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),(R Z2618 u59 59),Z3876⟩,⟨(R u1 Z426 1),Z1519,(R (R Z2959 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨Z674,(R u98 Z1936 98),Z3357,(R Z4081 u107 107)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2196 u47 47) u59 59),Z3641,(R u84 (R u82 Z1000 82) 84)⟩⟩,⟨⟨(R u65 Z225 65),Z1381,(R u120 (R u84 Z2692 84) 120),Z3910⟩,⟨Z512,(R u34 (R u1 Z1669 1) 34),Z2997,Z4013⟩,⟨Z735,(R u111 (R u103 Z1999 103) 111),Z3462,(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3724,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨Z308,(R u84 Z1429 84),(R (R Z2750 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R (R Z561 u79 79) u107 107),(R u34 Z1800 34),(R (R Z3119 u123 123) u128 128),(R Z4035 u96 96)⟩,⟨Z793,Z2076,Z3539,Z4149⟩,⟨(R Z1150 u31 31),Z2341,Z3767,(R Z1150 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1256,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z403,Z1500,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3958⟩,⟨Z628,Z1888,Z3321,Z4063⟩,⟨(R u84 Z949 84),(R u98 Z2151 98),Z3613,(R u84 Z949 84)⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),Z3895⟩,⟨(R u65 Z446 65),(R (R (R Z1548 u86 86) u90 90) u96 96),Z2965,(R Z3979 u79 79)⟩,⟨Z698,(R u98 Z1943 98),Z3395,Z4093⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2227,Z3661,(R u84 (R u82 Z1011 82) 84)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R u55 Z2703 55),Z3916⟩,⟨Z518,(R u98 Z1735 98),(R (R Z3015 u90 90) u114 114),(R Z4019 u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),Z2026,Z3467,(R Z4130 u109 109)⟩,⟨(R u18 Z1088 18),Z2285,Z3739,(R u18 Z1088 18)⟩⟩,⟨⟨Z329,Z1447,(R u120 Z2781 120),Z3937⟩,⟨Z588,(R u34 Z1812 34),Z3177,(R Z4041 u112 112)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z2088,Z3559,Z4156⟩,⟨(R Z1176 u95 95),Z2345,Z3794,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1274,(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R u1 Z411 1),Z1504,(R (R Z2933 u59 59) u61 61),(R Z3963 u79 79)⟩,⟨Z633,(R u34 Z1906 34),Z3327,(R (R Z4069 u96 96) u109 109)⟩,⟨(R u84 Z953 84),(R u98 Z2158 98),Z3618,(R u84 Z953 84)⟩⟩,⟨⟨Z194,Z1341,(R (R Z2670 u20 20) u56 56),Z3900⟩,⟨(R u65 Z452 65),Z1623,Z2972,Z3985⟩,⟨Z710,(R u98 Z1950 98),Z3434,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1038,Z2231,Z3697,Z1038⟩⟩,⟨⟨(R u65 Z239 65),Z1400,(R u55 Z2716 55),Z3920⟩,⟨Z524,Z1746,(R (R Z3092 u59 59) u64 64),(R Z4025 u112 112)⟩,⟨Z781,(R u103 Z2041 103),Z3493,(R Z4135 u112 112)⟩,⟨Z1129,(R (R Z2300 u47 47) u61 61),Z3756,Z1129⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z1469 u31 31) u61 61),(R (R Z2804 u86 86) u114 114),Z3941⟩,⟨Z598,(R u98 Z1826 98),(R (R Z3200 u61 61) u64 64),Z4047⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2116 u97 97) u107 107) u109 109),Z3575,Z4161⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2376 u109 109) u112 112),Z3816,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
