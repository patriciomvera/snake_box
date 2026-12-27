import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2384040 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12416622771) (lf 1612345848116297766) (lf 3473791)) (node (lf 12013723795) (lf 4362575901) (lf 132507057660081) (lf 1884262)) (node (lf 10470228112) (lf 120410416439435) (lf 8658034753) (lf 10470228112)) (node (lf 15906250925) (lf 16443449557) (lf 3293509) (lf 15906250925))) (node (node (lf 13356032135) (lf 101717107859607) (lf 66528037642281) (lf 105563317338136)) (node (lf 47832447000599) (lf 1441222253865271344) (lf 134706483585203) (lf 47832447000599)) (node (lf 56628540137479) (lf 1695823) (lf 3391773) (lf 56628540137479)) (node (lf 96768768655502) (lf 118211594469526) (lf 3490139) (lf 96768768655502))) (node (node (lf 1140973575) (lf 66524279119897) (lf 59930564976683) (lf 105564793733166)) (node (lf 819738705199775878) (lf 127008023060679) (lf 134706416484532) (lf 819738705199775878)) (node (lf 3825541159) (lf 132505178595533) (lf 3359023) (lf 3825541159)) (node (lf 106114751783085) (lf 977398781112287384) (lf 3391851) (lf 106114751783085))) (node (node (lf 783705509597364358) (lf 136902151184565) (lf 7584194637) (lf 126456722931776)) (node (lf 6107127819) (lf 14564335817) (lf 1990891) (lf 6107127819)) (node (lf 10994736874783114616842) (lf 133604958691475) (lf 3211577) (lf 10994736874783114616842)) (node (lf 3691421747) (lf 6376087639) (lf 3252619) (lf 3691421747)))) (node (node (node (lf 9799024774) (lf 12685090997) (lf 128108608413863) (lf 100065222246416)) (node (lf 1220629) (lf 499741) (lf 132506990543024) (lf 2031736)) (node (lf 160532187676712) (lf 1679437) (lf 3195139) (lf 160532187676712)) (node (lf 26941189349391) (lf 1761367) (lf 3342667) (lf 26941189349391))) (node (node (lf 2885902347) (lf 101167352037526) (lf 136905372803303) (lf 128653061865496)) (node (lf 3691175943) (lf 106115490054320) (lf 1099011914909499570) (lf 3691175943)) (node (lf 127005338443943) (lf 12322848423038629232654) (lf 3473695) (lf 127005338443943)) (node (lf 62125695688749) (lf 66526426882121) (lf 3318163) (lf 62125695688749))) (node (node (lf 3154239499) (lf 66524279021593) (lf 1630362445917274154) (lf 105565330604086)) (node (lf 10268893333) (lf 127008023044231) (lf 13872528070710125199416) (lf 10268893333)) (node (lf 12416524455) (lf 132505178595473) (lf 3506479) (lf 12416524455)) (node (lf 132503030849705) (lf 12765570287955625000986) (lf 3244397) (lf 132503030849705))) (node (node (lf 14026940559) (lf 9150418326558640242840) (lf 132507057873069) (lf 136352327729216)) (node (lf 10478164998020038606868) (lf 15638012041) (lf 8657936445) (lf 10478164998020038606868)) (node (lf 95669055742090) (lf 981902380739747986) (lf 3473723) (lf 95669055742090)) (node (lf 7717937171) (lf 778327) (lf 3539321) (lf 7717937171)))) (node (node (node (lf 2617434119) (lf 9002857885867424759956) (lf 127008761233574) (lf 119856431841296)) (node (lf 117110136348821) (lf 106115557073053) (lf 64329148555315) (lf 136354877866086)) (node (lf 12081004712) (lf 7315628109) (lf 3350935) (lf 12081004712)) (node (lf 1360113478899384334) (lf 12617996332616565440534) (lf 3293523) (lf 1360113478899384334))) (node (node (lf 13624270987) (lf 31339772813337) (lf 136904835915945) (lf 105563585773596)) (node (lf 84023517546404981246148614) (lf 1679561) (lf 7852679253) (lf 84023517546404981246148614)) (node (lf 127005875364007) (lf 114363102478534) (lf 3195173) (lf 127005875364007)) (node (lf 35737416622097) (lf 66526426767385) (lf 3359079) (lf 35737416622097))) (node (node (lf 5301985295) (lf 101717107974297) (lf 15772442795) (lf 1490998)) (node (lf 7969822186296669536392) (lf 5973286983) (lf 136905641238713) (lf 7969822186296669536392)) (node (lf 15637881001) (lf 1728595) (lf 3309875) (lf 15637881001)) (node (lf 106114751766673) (lf 14698569931) (lf 3539313) (lf 106114751766673))) (node (node (lf 1204243) (lf 3422904347) (lf 1974385) (lf 131955220676686)) (node (lf 157236471218198) (lf 58829979639883) (lf 1711438234930348092) (lf 157236471218198)) (node (lf 4094009387) (lf 1744981) (lf 3375425) (lf 4094009387)) (node (lf 133602945163411) (lf 194620672491619) (lf 3391869) (lf 133602945163411)))) (node (node (node (lf 11208351879) (lf 1396146674501828630) (lf 62129454243881) (lf 131951059927056)) (node (lf 1677910035) (lf 70922862534705) (lf 1666395641519685682) (lf 136355548954736)) (node (lf 56628540153895) (lf 15906513101) (lf 3547567) (lf 56628540153895)) (node (lf 97318524477583) (lf 118211661586583) (lf 3490135) (lf 97318524477583))) (node (node (lf 7453250302387237781643) (lf 31339772715033) (lf 1080992019110232232) (lf 128653330300956)) (node (lf 118207768879239) (lf 1630279) (lf 13724918087124272185396) (lf 118207768879239)) (node (lf 1035923583082487942) (lf 113813011087502) (lf 3162407) (lf 1035923583082487942)) (node (lf 35737416572945) (lf 119311441666201) (lf 3539303) (lf 35737416572945))) (node (node (lf 113809185431687) (lf 136902151184567) (lf 7584194667) (lf 136351656640566)) (node (lf 1946378259) (lf 7047159881) (lf 136905574121656) (lf 1946378259)) (node (lf 7181017131) (lf 12470404365078758055954) (lf 3424567) (lf 7181017131)) (node (lf 132504104607889) (lf 6241820701) (lf 3473779) (lf 132504104607889))) (node (node (lf 5570256915) (lf 172626681348122) (lf 13577380161132188991536) (lf 1785946)) (node (lf 10537345169) (lf 120410416455883) (lf 1056889) (lf 10537345169)) (node (lf 12684992683) (lf 14564368595) (lf 3522881) (lf 12684992683)) (node (lf 4094074931) (lf 16242229475) (lf 3359103) (lf 4094074931))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 1612345848116068390) (lf 3506559)) (node (lf 14161207443) (lf 532541) (lf 132506789224625) (lf 1917034)) (node (lf 12886179992) (lf 129206509461643) (lf 8657969217) (lf 12886179992)) (node (lf 15906349229) (lf 16443482325) (lf 3342661) (lf 15906349229))) (node (node (lf 900812294115631238) (lf 100617327796375) (lf 13282160193960348811304) (lf 117657945423896)) (node (lf 3691175955) (lf 12953559225) (lf 16309313747) (lf 3691175955)) (node (lf 10847144907794660253702) (lf 12322848423588720623686) (lf 3359007) (lf 10847144907794660253702)) (node (lf 96218677297294) (lf 1777753) (lf 3244381) (lf 96218677297294))) (node (node (lf 3154255887) (lf 35737953443865) (lf 58830516477995) (lf 1425454)) (node (lf 963853893275631750) (lf 127008023109831) (lf 2039929) (lf 963853893275631750)) (node (lf 3825606697) (lf 114912858316945) (lf 3408175) (lf 3825606697)) (node (lf 132503030849709) (lf 1117012018828214424) (lf 3441003) (lf 132503030849709))) (node (node (lf 927820697673220230) (lf 136902151184553) (lf 7584194605) (lf 128655746220096)) (node (lf 745499) (lf 15638077641) (lf 1990875) (lf 745499)) (node (lf 96218878664843) (lf 133605361377491) (lf 3359035) (lf 96218878664843)) (node (lf 7717953587) (lf 6376087631) (lf 3375481) (lf 7717953587)))) (node (node (node (lf 1105927) (lf 12416622741) (lf 127558852821190) (lf 105562780467216)) (node (lf 117108257235091) (lf 4362575925) (lf 132506722107568) (lf 128658296356966)) (node (lf 1417385) (lf 6241755211) (lf 3227907) (lf 1417385)) (node (lf 26941189316623) (lf 12617996333166656897094) (lf 3457359) (lf 26941189316623))) (node (node (lf 9597722763) (lf 100617260679318) (lf 132506789404873) (lf 131951596797976)) (node (lf 5838659591) (lf 630857) (lf 2007157) (lf 5838659591)) (node (lf 100616656707719) (lf 114912858300615) (lf 3490079) (lf 100616656707719)) (node (lf 35737416622121) (lf 48934106505241) (lf 3514795) (lf 35737416622121))) (node (node (lf 5301723147) (lf 94300641405253634983526424) (lf 1630361895557480490) (lf 113261912113206)) (node (lf 101715094462613) (lf 963883583378350214) (lf 13872528070710125068344) (lf 101715094462613)) (node (lf 15637749927) (lf 132505178579089) (lf 3522863) (lf 15637749927)) (node (lf 106114751783057) (lf 12765570287955624935450) (lf 3375473) (lf 106114751783057))) (node (node (lf 114910844559501) (lf 4094058539) (lf 132507057627309) (lf 119860592590926)) (node (lf 1812127759) (lf 8560262142083443769480) (lf 7852630077) (lf 1812127759)) (node (lf 128654404575370) (lf 1089988771796639890) (lf 3506491) (lf 128654404575370)) (node (lf 11289920813158069854226) (lf 778319) (lf 3187075) (lf 11289920813158069854226)))) (node (node (node (lf 9597689991) (lf 1499191) (lf 1908841) (lf 1179664)) (node (lf 810733705035423890) (lf 103915929829532) (lf 64329148424243) (lf 131957099724906)) (node (lf 1368103) (lf 14027432139) (lf 3449251) (lf 1368103)) (node (lf 1360112928808026126) (lf 119311441748167) (lf 3342675) (lf 1360112928808026126))) (node (node (lf 11476885643) (lf 35737953558569) (lf 136905372803273) (lf 119857237147676)) (node (lf 100615582834835) (lf 1745097) (lf 7852679221) (lf 100615582834835)) (node (lf 127005338427527) (lf 936862535504150670) (lf 3227941) (lf 127005338427527)) (node (lf 62126769446959) (lf 136903762043093) (lf 3408231) (lf 62126769446959))) (node (node (lf 81605370723237347941498886) (lf 136901614297269) (lf 15772246187) (lf 126456051843126)) (node (lf 1269787) (lf 7047028807) (lf 136905641107641) (lf 1269787)) (node (lf 15637749897) (lf 63227757764691) (lf 3326259) (lf 15637749897)) (node (lf 132504104607917) (lf 990912328639266970) (lf 3359091) (lf 132504104607917))) (node (node (lf 1812127763) (lf 172627352502314) (lf 62129722695729) (lf 136353267253326)) (node (lf 157236471218190) (lf 58829979607051) (lf 1711438234393477180) (lf 157236471218190)) (node (lf 4094042157) (lf 6241820755) (lf 3440961) (lf 4094042157)) (node (lf 133052988022930) (lf 194621209362531) (lf 3416479) (lf 133052988022930)))) (node (node (node (lf 13355835527) (lf 1396146674501730326) (lf 66527500755017) (lf 133050571571216)) (node (lf 1677910023) (lf 11806492703664571351088) (lf 1666395090623021106) (lf 136355683172466)) (node (lf 30239724199943) (lf 14027432077) (lf 3383707) (lf 30239724199943)) (node (lf 792729753094504590) (lf 118761685926086) (lf 3539287) (lf 792729753094504590))) (node (node (lf 918828892453732493) (lf 66524279136281) (lf 1117020816129196200) (lf 131951865233436)) (node (lf 118209782161559) (lf 56630687948871) (lf 136905641320661) (lf 118209782161559)) (node (lf 1035927981128999046) (lf 1712209) (lf 3211559) (lf 1035927981128999046)) (node (lf 62126769446953) (lf 136903762043033) (lf 3211625) (lf 62126769446953))) (node (node (lf 113811198713999) (lf 136901614297257) (lf 62129722712141) (lf 113262583201856)) (node (lf 6107144219) (lf 14027399367) (lf 136905573990584) (lf 6107144219)) (node (lf 3154468875) (lf 120410953392339) (lf 3473719) (lf 3154468875)) (node (lf 8855234388183685070992) (lf 12839352759550854397980) (lf 3539315) (lf 8855234388183685070992))) (node (node (lf 5570453523) (lf 1548349) (lf 13577380161132188794928) (lf 126458467762266)) (node (lf 12953297049) (lf 129206509478091) (lf 1056881) (lf 12953297049)) (node (lf 15906218155) (lf 16443416787) (lf 3547567) (lf 15906218155)) (node (lf 7852171315) (lf 16242262243) (lf 3383707) (lf 7852171315))))) (node (node (node (node (lf 1204359) (lf 12148170901) (lf 1612345298024710182) (lf 3539327)) (node (lf 12013756563) (lf 499765) (lf 132506990739664) (lf 1966192)) (node (lf 12886179984) (lf 981897982156300426) (lf 3162371) (lf 12886179984)) (node (lf 1433647) (lf 16443416725) (lf 3162443) (lf 1433647))) (node (node (lf 1138699) (lf 101167352135846) (lf 13282196222757367775272) (lf 119856968712216)) (node (lf 5838659603) (lf 12953559217) (lf 16309313715) (lf 5838659603)) (node (lf 10847144912192706764806) (lf 12322848423588720623630) (lf 3408159) (lf 10847144912192706764806)) (node (lf 1450033) (lf 66526426882133) (lf 3293533) (lf 1450033))) (node (node (lf 5301739535) (lf 66524816023593) (lf 1630362445917470794) (lf 131953073193006)) (node (lf 963870385950048390) (lf 118211393151111) (lf 66527500640313) (lf 963870385950048390)) (node (lf 7046897705) (lf 132505178595529) (lf 3440943) (lf 7046897705)) (node (lf 106114751783081) (lf 1794139) (lf 3457387) (lf 106114751783081))) (node (node (lf 44533509398543) (lf 136902151184537) (lf 13429734148749316948012) (lf 131954281152576)) (node (lf 120407060603027) (lf 14027399305) (lf 1925339) (lf 120407060603027)) (node (lf 129204361732267) (lf 120410953375891) (lf 3391803) (lf 129204361732267)) (node (lf 3691405331) (lf 778331) (lf 3424633) (lf 3691405331)))) (node (node (node (lf 1543626759) (lf 16443187381) (lf 127558852821158) (lf 113259361976336)) (node (lf 99516339658901) (lf 4362575901) (lf 1990771) (lf 131956831289446)) (node (lf 1482921) (lf 7315497035) (lf 3293443) (lf 1482921)) (node (lf 1360113478899417126) (lf 12617996333166656897046) (lf 3490127) (lf 1360113478899417126))) (node (node (lf 10403045515) (lf 1515577) (lf 132506789404841) (lf 136349643374616)) (node (lf 5838921751) (lf 696393) (lf 8121131123) (lf 5838921751)) (node (lf 127005875314855) (lf 114912858300559) (lf 3522847) (lf 127005875314855)) (node (lf 26941189333009) (lf 66526426882073) (lf 3162467) (lf 26941189333009))) (node (node (lf 3154239495) (lf 94300641436780481642561560) (lf 15906726091) (lf 117659958689846)) (node (lf 10268893321) (lf 1035941177416278150) (lf 13872528070709319761976) (lf 10268893321)) (node (lf 12416589993) (lf 941365585509941392) (lf 3211569) (lf 12416589993)) (node (lf 132504104607919) (lf 12765570287405265141786) (lf 3457393) (lf 132504104607919))) (node (node (lf 14026940553) (lf 4094058523) (lf 130307833036972) (lf 1687630)) (node (lf 157231907782670) (lf 1663051) (lf 1711438234930479196) (lf 157231907782670)) (node (lf 1417261) (lf 1089990970819895442) (lf 3522875) (lf 1417261)) (node (lf 100617462112403) (lf 1859683) (lf 3219847) (lf 100617462112403)))) (node (node (node (lf 11208302727) (lf 31339772796951) (lf 66528037642343) (lf 126453501706256)) (node (lf 954862087519248530) (lf 1581121) (lf 1666395641519816786) (lf 136355146301546)) (node (lf 30239724216359) (lf 15906480331) (lf 3482023) (lf 30239724216359)) (node (lf 97318524510375) (lf 119311441748119) (lf 3424599) (lf 97318524510375))) (node (node (lf 13624369291) (lf 35737953558553) (lf 136905372803241) (lf 1277980)) (node (lf 118207768879251) (lf 1745101) (lf 8121131093) (lf 118207768879251)) (node (lf 127005875298439) (lf 114363102478478) (lf 3309861) (lf 127005875298439)) (node (lf 62125695688721) (lf 119311441764505) (lf 3424615) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 106115288719529) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 237595) (lf 5973352521) (lf 136904835801273) (lf 237595)) (node (lf 1400875) (lf 63228026216531) (lf 3359031) (lf 1400875)) (node (lf 132504104607913) (lf 1810525) (lf 3391859) (lf 132504104607913))) (node (node (lf 3422740499) (lf 172627352502298) (lf 62129454063665) (lf 1753174)) (node (lf 157236471185422) (lf 12175256455500821782538) (lf 1056863) (lf 157236471185422)) (node (lf 7315267629) (lf 6241853525) (lf 3473729) (lf 7315267629)) (node (lf 1482805) (lf 133606435250403) (lf 3473789) (lf 1482805)))) (node (node (node (lf 11208417415) (lf 1396146124410372118) (lf 66527500754985) (lf 136349106503696)) (node (lf 3691192343) (lf 1441222253865304120) (lf 16443662515) (lf 3691192343)) (node (lf 56628540203047) (lf 15906611405) (lf 3244303) (lf 56628540203047)) (node (lf 96768768688294) (lf 118761685926038) (lf 3359067) (lf 96768768688294))) (node (node (lf 1171471) (lf 35737953542169) (lf 1117024664621220008) (lf 136349911810076)) (node (lf 118209782145171) (lf 118211393167559) (lf 136905641320629) (lf 118209782145171)) (node (lf 1035927981531652230) (lf 62127843434513) (lf 3309863) (lf 1035927981531652230)) (node (lf 62126769446929) (lf 136903762026649) (lf 3342697) (lf 62126769446929))) (node (node (lf 113811198697611) (lf 136901614297241) (lf 62129722712109) (lf 119859653066816)) (node (lf 221203) (lf 14564270279) (lf 1121530463204868280) (lf 221203)) (node (lf 7181033515) (lf 133605092925651) (lf 3506487) (lf 7181033515)) (node (lf 8855301943827363070096) (lf 121510733455517) (lf 3309941) (lf 8855301943827363070096))) (node (node (lf 12013707411) (lf 4362575925) (lf 13577380161131920359472) (lf 131956025983066)) (node (lf 12953297041) (lf 113813212455051) (lf 1056833) (lf 12953297041)) (node (lf 12685025453) (lf 14295916693) (lf 3178821) (lf 12685025453)) (node (lf 4094107701) (lf 1892455) (lf 3408255) (lf 4094107701))))) (node (node (node (node (lf 1204363) (lf 16443154611) (lf 128108608643239) (lf 95667175669776)) (node (lf 14161436819) (lf 499757) (lf 132506990739632) (lf 1982578)) (node (lf 12886147216) (lf 1053962173263995018) (lf 3187075) (lf 12886147216)) (node (lf 26941189349415) (lf 9003002018649834406036) (lf 3244363) (lf 26941189349415))) (node (node (lf 2885804043) (lf 101167352135830) (lf 13282196226605859799080) (lf 1245208)) (node (lf 47832446984211) (lf 12953526449) (lf 16309182643) (lf 47832446984211)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 3440927) (lf 100617059377319)) (node (lf 35737416622125) (lf 48934106603545) (lf 3342685) (lf 35737416622125))) (node (node (lf 43433863553039) (lf 66524816023577) (lf 1630362445917470762) (lf 136351119769646)) (node (lf 1253401) (lf 127007486173319) (lf 13872528070710125199448) (lf 1253401)) (node (lf 11879653543) (lf 114912858284177) (lf 3457327) (lf 11879653543)) (node (lf 97318524493969) (lf 51133398278219) (lf 3539307) (lf 97318524493969))) (node (node (lf 114908697059465) (lf 7084382990303170461848) (lf 132507057873101) (lf 133053792796736)) (node (lf 120407060603019) (lf 15638143177) (lf 16242262234) (lf 120407060603019)) (node (lf 129204361715851) (lf 133605092909203) (lf 3440955) (lf 129204361715851)) (node (lf 7717969971) (lf 6376054863) (lf 3449251) (lf 7717969971)))) (node (node (node (lf 2617368583) (lf 16443220149) (lf 127558852591782) (lf 117657408552976)) (node (lf 117110136316053) (lf 106115557138589) (lf 64329148555347) (lf 133056342933606)) (node (lf 1482925) (lf 6241787981) (lf 3326211) (lf 1482925)) (node (lf 1360113478899417102) (lf 12617996333166656798742) (lf 3162451) (lf 1360113478899417102))) (node (node (lf 11476787339) (lf 35737953558581) (lf 136904835915977) (lf 100066027552796)) (node (lf 47832446984199) (lf 178126521466952) (lf 66528306159669) (lf 47832446984199)) (node (lf 100617059360903) (lf 114912858267791) (lf 3178789) (lf 100617059360903)) (node (lf 62125695688745) (lf 66526426865689) (lf 3309923) (lf 62125695688745))) (node (node (lf 5301723143) (lf 106115288719541) (lf 15906726059) (lf 119858981978166)) (node (lf 14563877015) (lf 1035945575462789254) (lf 136905641238745) (lf 14563877015)) (node (lf 15637815465) (lf 1080978823225868432) (lf 3162419) (lf 15637815465)) (node (lf 132503030849681) (lf 14832853203) (lf 3482023) (lf 132503030849681))) (node (node (lf 14027202705) (lf 4093992987) (lf 131957301805228) (lf 128656685744206)) (node (lf 1288081172219478030) (lf 58829174317131) (lf 1711438234930479164) (lf 1288081172219478030)) (node (lf 3288703019) (lf 1089990970954113170) (lf 3350935) (lf 3288703019)) (node (lf 133602945179827) (lf 63229100089443) (lf 3375485) (lf 133602945179827)))) (node (node (node (lf 10134610055) (lf 1396146674501828646) (lf 62129454243913) (lf 128652524994576)) (node (lf 1237015) (lf 35738222010417) (lf 1666395641519816754) (lf 133057014022256)) (node (lf 56628003282983) (lf 14832771277) (lf 3514795) (lf 56628003282983)) (node (lf 97318524510351) (lf 119311441649815) (lf 3473751) (lf 97318524510351))) (node (node (lf 13624500363) (lf 66524816023607) (lf 1117024664621465768) (lf 126454307012636)) (node (lf 100615582834823) (lf 14228750536) (lf 8121131061) (lf 100615582834823)) (node (lf 819750800968704134) (lf 114363102445710) (lf 3326245) (lf 819750800968704134)) (node (lf 62126769446957) (lf 136903762043081) (lf 3457383) (lf 62126769446957))) (node (node (lf 113809185431691) (lf 106115288719513) (lf 1941613) (lf 131953610063926)) (node (lf 6107144219) (lf 7047094345) (lf 136905574121688) (lf 6107144219)) (node (lf 3154485291) (lf 63228026183699) (lf 3408183) (lf 3154485291)) (node (lf 132503030800529) (lf 6241869853) (lf 3424627) (lf 132503030800529))) (node (node (lf 3422773267) (lf 172627352436762) (lf 13577380161132188991568) (lf 136353804124246)) (node (lf 1288081172219478030) (lf 12175328513094859710474) (lf 25636634718) (lf 1288081172219478030)) (node (lf 11879686315) (lf 7852499029) (lf 3506497) (lf 11879686315)) (node (lf 3825639475) (lf 15705358563) (lf 3539325) (lf 3825639475)))) (node (node (node (lf 13355901063) (lf 101717107957927) (lf 66528037642313) (lf 100065759117336)) (node (lf 5838675991) (lf 1441222253865304112) (lf 134706483716307) (lf 5838675991)) (node (lf 56628003266567) (lf 8707854109071898132620) (lf 3211543) (lf 56628003266567)) (node (lf 96768768688270) (lf 118761685827734) (lf 3391835) (lf 96768768688270))) (node (node (lf 1140973579) (lf 66524816023605) (lf 1925227) (lf 100067235512366)) (node (lf 118209782145159) (lf 127007486189767) (lf 136905641074869) (lf 118209782145159)) (node (lf 3288670247) (lf 62127843385361) (lf 3244331) (lf 3288670247)) (node (lf 91882494582086001678942224) (lf 136903761928345) (lf 3359083) (lf 91882494582086001678942224))) (node (node (lf 113811198697607) (lf 106115288703129) (lf 7315742765) (lf 1572928)) (node (lf 221195) (lf 15638012103) (lf 136904768684216) (lf 221195)) (node (lf 7181000715) (lf 118211795902611) (lf 3522871) (lf 7181000715)) (node (lf 1466419) (lf 121510733389981) (lf 3342709) (lf 1466419))) (node (node (lf 10403111059) (lf 4362575917) (lf 132507057856689) (lf 136354072559706)) (node (lf 12953264273) (lf 129207314800843) (lf 8658034801) (lf 12953264273)) (node (lf 11879686285) (lf 14832836821) (lf 3227973) (lf 11879686285)) (node (lf 7852204085) (lf 1612345848116297798) (lf 3441023) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7630981b50c85 0x19060da81bd0c81 0x190430381b30c15 0x190617082b68c0f) (w 0x1a7e19c82db0669 0x16c2350c043031d 0x17ec29146a38bf6 0x1512352c5710a47)) (q (w 0x1aa62da86a78bce 0x1aae34084150d11 0x3c2356c5fb0ae1 0xd0c19a46af81c6) (w 0x14642bc46b180b6 0xa8428b85768af3 0x179c2f245778a56 0x6f415045738ae6))) (q (q (w 0x1ace1fa840a8bcb 0x15021dcc3b9056d 0x105426346b58bf6 0x146c2fc84f68d6f) (w 0x1ae62fd85e28a37 0x178a35dc5fb0bf1 0x105435b83ff0d46 0x158e2fd85628d7b)) (q (w 0x4242c085a90a69 0x14542db46bf855e 0x178a361c4050d83 0x1b1627b86bb8d76) (w 0x1ab42a046b78d6e 0x1ae635c85548a83 0xcda363c14b0879 0xc4c32046c9802e)))) (q (q (q (w 0x172a366c3370d97 0x1b462fc86cf8bf6 0x1b4e1a18347056d 0x3cc36ac5190a59) (w 0x1b5e27b860501c6 0x172a36cc11d0319 0x6cc15046b58d6a 0x180e30184f68db7)) (q (w 0x14b427b85190c09 0x151c2e785288a5b 0x1b7e140863a8dbb 0x3ca370c097044d) (w 0x1b3419c46e381c6 0x1b961f286788d9b 0x11f2373c15d031d 0x17ac2a744c5898a))) (q (q (w 0x153e08481eb0a5e 0x121a14dc2830535 0xe7a374c48b0632 0x16c2375c2db05c2) (w 0xada2d8c4770d9e 0x1b7407946cf8682 0x1bbe2b185708ddb 0x121a378c0fb0cbd)) (q (w 0x17842bf46f38852 0x15fe1ed82af0b46 0x162a2d1c1310819 0x16ac2c6458b8b9e) (w 0x144e28985588b1b 0x15922cec5fb0b39 0x1bde29286f58be6 0xcc22cec59d0bdd))))) (q (q (q (q (w 0x17fc27b46f98586 0xee61da83b88bff 0x155237dc5150a8d 0x1ae410d45558bf6) (w 0x1bfe2b984ca8dfb 0x14ac10d85170ab9 0x16562f385948e03 0x144c29347038a4e)) (q (w 0x11f428c85d08e0b 0x151c2e786008e0f 0x1c2e0c8870989ee 0x67a386c5190a95) (w 0x4c4115470f82c6 0x1c4e2f985f08e23 0x136a28bc5170a55 0x8dc344452b8776))) (q (q (w 0x14c238ac6510cbe 0x158608485610bda 0xaba38bc1c10221 0x144429b457d8afa) (w 0x71438b45118212 0x1c5e1b2839c8a6f 0x155a38cc1cd0551 0x87413a871b8dea)) (q (w 0x1c7e2f9859e8e3b 0xc9c390c58b0a51 0x1c9627c86888e47 0x3d22acc6a70ab1) (w 0x151e2a385150a52 0xcdc198803100c1 0x1c9e098840e8d4f 0x17e2394c1310345)))) (q (q (q (w 0x17e627b829f0d5a 0x15dc07a46ad851a 0x92e2b0824a8aef 0x1a0a395c3e90ce9) (w 0x1cbe343872d87de 0x64204ac2050129 0xd7c1ce42058a8e 0x10ea2a3c3b506bf)) (q (w 0x1cc6244848705c6 0x1cce103849d03e5 0x122a39ac52d01e9 0xd3a39bc2e105ce) (w 0xce417087398626 0x14542e6473b866e 0x18d41eb86788e7b 0x11be18c846e8e7f))) (q (q (w 0x1d0615982b5069d 0xcda2dfc5fb0b7d 0x57413b4743858e 0x43c13447458512) (w 0x6c415042698216 0x1d2635a84788e8f 0x159c2ebc5e70bad 0x174e2fd85d28e97)) (q (w 0x122c243831908d9 0x155a3a6c1510bf7 0x9d22abc5d50be6 0x64a3a7c29d0dde) (w 0x17ac28245598ab2 0x1d4608480010a5e 0x8623a9c5f30ba9 0x64a2abc4970aae)))))) (q (q (q (q (q (w 0x17cc2d9475582ba 0x150414f47578baa 0x13d40d88283031e 0x141c28280008a83) (w 0x141e16d82ce8a0b 0x8723acc01f066d 0x1c6e0f382730e36 0x1d6e10d86b90999)) (q (w 0x141e19c85070669 0x150a3aec17702d5 0x1d862b2875f8be6 0x1d8e11a82370c59) (w 0x1d960ea82930551 0x191a3b3c10b021a 0xd1415b464782ba 0x1dae08e81928ed3))) (q (q (w 0x13c228cc5190ad9 0x158c2f7456d8512 0x1dbe28a855a8edb 0x13323b8c2370541) (w 0x14542ba4773882a 0x15d61f5866c8a2b 0x63a28ac5150b99 0x13d4321869d0e92)) (q (w 0x163c2f5852e8b9b 0x1d7c2ea458f8212 0x17162e785c48bab 0x5f40cf45cf8ad2) (w 0x51c0cf474982f2 0x16de3b785b68eeb 0x17023b7c1e704e9 0x173c22347778be6)))) (q (q (q (w 0xdec1b545cf84ee 0x1dee12a82a88ef3 0x63a3bec51904e5 0x1d7c2e046b58d6a) (w 0xffa2e0c44b031e 0x17ac2c2475f8826 0x179627a85e48b0b 0x186632281b10c31)) (q (w 0x1862322c1850366 0x13d43b946198c0e 0x1dfe22c84f28ee7 0x11ea3c0c23b0cd1) (w 0x179c2da478388b2 0x4e40a482268b6b 0x1e1616183388bcf 0x18c23c3c02d0669))) (q (q (w 0x1bf426447898512 0x1e2e1bf82b68dfb 0x10ea3c6c2bd0661 0x1e3e2428489029e) (w 0xada3c8c2c50741 0x77c115479385ba 0x137c10684c08f2b 0xfbc331479789ae)) (q (w 0xcac1cd47998cc2 0x100c2db821a8f37 0x136c0a884388b6f 0x1c1c2a5479d89ae) (w 0x179e2f3822a8a97 0x1c1e0f081e50ea1 0x13623cfc15d0b9d 0xb7416547a18826))))) (q (q (q (q (w 0x18fc02186088f47 0xfa404f80f08c7f 0x1e9e12785368f4b 0x1e9c3d4c1ed044d) (w 0x17cc29247a78a6e 0x13dc35d84ca8f57 0x1c7c2fe46bb895a 0xb8c16d840e8f5b)) (q (w 0x1ec637b82768f5f 0x3d23d9c0d50f4a 0xa72382c2190e0a 0x1ed627e828d851a) (w 0x1bfe28086ff0539 0x121a3dbc31d08d9 0x116422247b983aa 0x1ef6214848a8f77))) (q (q (w 0x122a2cfc7ab0b3d 0x6043db47ab8826 0x4423dbc48b090a 0x4cc094800902c6) (w 0xadc18c84548f7f 0x3c23e0c2e10d96 0xb0c1d047c381aa 0x1dd63ba81a28f8b)) (q (w 0x162201ac0350f0d 0x417b850f0ade 0xe3438180f485ef 0x1e1e0a381388e07) (w 0x17f23e3c5fd09ed 0x13dc2f8c5f10be6 0xaba3e4c4ed0bfb 0x16c41ff45838b06)))) (q (q (q (w 0x16662d585988b63 0x17c627b85f109e5 0x13dc13c85190c09 0x157e2bd855e8f97) (w 0x15ee27b82190c0a 0x1f361cd801f0739 0x1f3e19a801b0661 0xb143e8c0170671)) (q (w 0xa2413a47d38f22 0x1f5e2af821c8fab 0x1f363e682cd0735 0x1f6619887cf059d) (w 0x894113801d0271 0x1f7605680f08fb7 0x1032368c6d109ed 0x1f8621887df825a))) (q (q (w 0x102c20680210595 0x1f9616384108fc7 0x1b1e20586c70821 0x15962b285f30f8d) (w 0x10a426b47e784ee 0x1fae00c83368fd3 0x10e23f6c2fb0fb1 0x160415747ef8296)) (q (w 0x16061de84da855f 0x8622d0c5ab0b41 0x159413a45ab815a 0x1fc613d82a88acb) (w 0x1eb627b87ad0791 0x12123f9c2c30735 0x11407947f58852 0x11439180f28fef))))))) (q (q (q (q (q (q (w 0x1fe612c84da8e47 0x186203ec07d0129 0x2d42a34095852a 0x18661f286ae8a8f) (w 0x1c8a357c4ff0d79 0x13f435646bd87d6 0x143628680008d5b 0x2287c50f0001)) (q (w 0x142c00045098a12 0x142e29781088003 0x422297c5310211 0x14d408445318a66) (w 0x14ce30284f68213 0x148227bc60109ed 0x17ac2d645218be6 0x14e62f585388a6b))) (q (q (w 0x14ba284c5ed0a11 0x1784000452f8bda 0x14c62f085308003 0x16922c8c5a90b21) (w 0x16a428645a58b52 0xabe2d482ae8a1b 0x143a2a9c56f0aa5 0x13f414d450f8ade)) (q (w 0x15be1f487dc8537 0xe961d483a5055d 0x604085843b0915 0x16b63c785a988da) (w 0x18622f0c0db0fa9 0x17b62e885eb8daa 0x11e427782970991 0x146c39e87130bc6)))) (q (q (q (w 0x1afa2f9c4f70f8e 0x107435f42d585aa 0x20c2f346018836 0x146c2b845e7800a) (w 0x11ee368847a8c0b 0xc1a391c2f90fb1 0xcdc19887d58062 0x122c0c0846c8fbb)) (q (w 0x29428747fb890a 0x1fa2055c0f50156 0x1b4423b47fd8976 0x200630282a08fff) (w 0x1862401c08306d1 0x3c2402c6030a2e 0x56435f452d8a5a 0x1fc611687f0900f))) (q (q (w 0x89223dc45908f5 0xbe419a4809828e 0xb2616483a09017 0xf22406c7130b65) (w 0x124c1e4459d8b3a 0x22249c4f10bc2 0x77c37045e18032 0xf5c2ce856c8dc3)) (q (w 0x1afa2b6c0d7095a 0x121a230c46308c2 0x12ac26d446388d2 0x203e14185f88b3b) (w 0x124e1eb80db0925 0x179a408c25909bd 0x104c24245e7810e 0x108e0a284229027))))) (q (q (q (q (w 0xdb240ac45909d9 0x205e1cf839b0106 0x102a232c5c908c9 0x102a2e4c2c10856) (w 0xb8c24348198582 0x108c265481b8912 0x1ec1ac4423898e 0xb2203dc497092a)) (q (w 0x25c07842c9817e 0xc441858444903b 0x208628885bc903f 0x34240ac4ad1029) (w 0xb7c206407d80fa 0x204c1ff48238822 0x20962b882a09027 0x205a413c09f0e69))) (q (q (w 0xa72160c2b30582 0x10ac3fd48298506 0xf7415b482b8562 0x14fc0b043df87be) (w 0x96415441618a62 0x102c01081368a7f 0x8040f9482d881a 0x1b2a417c22b0452)) (q (w 0x10cc15b483186f2 0xedc1d982b69067 0x20de217840a906b 0xada40cc42f1031) (w 0x1e5a1dec3bf077a 0xc5c32043bf8706 0x10cc3cb464186fe 0x99426f48398566)))) (q (q (q (w 0x20f6141829e9077 0x20fe2ff85d70929 0x1302420c25309b5 0x4342604843841e) (w 0x101c11448458872 0x12f4420484789aa 0x2126170882a9083 0x136a425c09d01e1)) (q (w 0xa2c14e484d84ba 0xfd61fa88188517 0xada249c2890925 0xb0c205481988ce) (w 0x214607183c8909f 0x1532429c4bf09b5 0xe7a0dfc1bf0a5e 0x4e22a6c2c50d92))) (q (q (w 0x205a364c4350852 0x1f1242ac2b3057a 0x12b42784857817a 0x6dc0dd851090b3) (w 0x217605680f490b7 0x4da2a7c1f70a9d 0x177425c485f8032 0xf419a42af855e)) (q (w 0x218616f83308bbb 0x1da2431c3150909 0x10cc3fd47698682 0x1e32432c2b7068a) (w 0xac43f6478d868a 0x1be43ea83368fdb 0xc542d447d58586 0x218e43187fa8b53)))))) (q (q (q (q (q (w 0x1fea2d4c5a90f1d 0xae417c83ff0826 0x1f923c7c337066a 0xb1c2074867826a) (w 0x20c3f94869826a 0x1b1a435c2c3073e 0x1262436c40b05ce 0xafc41b486f8956)) (q (w 0x21c60a38136906f 0x1c0a439c3550719 0x1cd2381c09f06aa 0x36c1e44875812e) (w 0xf261aa86030b42 0x1e5a382c09d0e09 0x98c26f487789c6 0x21ee1c084c090f3))) (q (q (w 0x83c26c487d89b2 0x22060ac844690ff 0x22441c28909e5 0xe7a442c01d0106) (w 0x91c32c4887858a 0x222e140829e9113 0x223619c8343060d 0xb141cf83790d99)) (q (w 0x108423047918f22 0x14543c1441f883e 0x37406f850e8a2b 0xa2e11f828a911f) (w 0x22460d381ab0a15 0x224e13e823d0539 0x22560d381ab0211 0x21c600c819910e1)))) (q (q (q (w 0x67a44bc1cf033d 0x138c1fd48998386 0x227602e83389137 0x227e3ba813b0345) (w 0x1d760d0875d0345 0x682450c16b0339 0xde440141cf839e 0x228e18983069007)) (q (w 0x1d12452c14b0275 0x6943c148a781b6 0x1c541dd86269153 0x177407648ab846a) (w 0x15d413a856b0a2e 0x190c08981a28bbb 0x1e563ca8650915b 0x1e52457c22b0ca1))) (q (q (w 0x174c0c8849b023a 0x22c62e885cb0e1a 0x22ce1e9807f0011 0x1dfa3cfc2890f3d) (w 0x1db614487450eda 0x15a422b86c11025 0x1a0c39787450f3e 0x204e37284e509c6)) (q (w 0x2245ac1130321 0x1cac45bc0bd017e 0x22ee2da84009173 0x15d439587d31165) (w 0xb41e947d38dca 0xc0419883390c82 0x1f4e32087d29167 0x1e721dfc3bf09ad))))) (q (q (q (q (w 0x22ba3cbc797108a 0x126c08981df03ce 0x172c35185d30802 0x1afa422c4f508ee) (w 0x22457c4b30962 0x137245ec05d00be 0x1c3445a48bf8956 0x230627286e4916b)) (q (w 0xbd40fd85310b0d 0x126c08b845b08ba 0x634223844b092a 0x172c38685bf0ba6) (w 0x22141cf445b8ba2 0x44c3ad45878736 0x226c20584110826 0xecc31386890476))) (q (q (w 0x25c27284f5076a 0x22cc45c86510746 0x1f1437282c30fe6 0x1b922dfc5750e56) (w 0x1f4c37c45d189c6 0x102c17382b705f2 0x22cc2df85d107f6 0xb0c3e287f309ca)) (q (w 0x16fe37285750e56 0x22cc1d087d30661 0x15d4372872b0736 0x1f4e0f382188eb7) (w 0x20d4344823b012e 0xe8445988b90ca2 0x1d6c17c83b90c4e 0x1cac1cd86e50aea)))) (q (q (q (w 0x178c25684ca9137 0x226c1d184f50aaa 0x194441a86890476 0x189c1d088b31172) (w 0xe6c3ad82f90772 0x1cac2ba86e50d0e 0x402265c6e509c6 0x18d440985558692)) (q (w 0x1b942ba80d301ca 0xcae19585a88eb7 0x11b4240817b033d 0x42c0e187308903) (w 0x8b437f865e8b53 0x227c0cf82270f4e 0xcbc24085a902d6 0x18d432182890b5a))) (q (q (w 0xf4c04280e50eb6 0x12b435786850656 0xe8c41a837f0d12 0x1a1c15e82b9073a) (w 0x1a042e8872f056a 0xb1400485470b7e 0x1b9439585750996 0x12b411d85568657)) (q (w 0x135c360875e8477 0x155c10c84ab0ab6 0xffc3ab84968903 0x137c26d84130956) (w 0x8ec3448481045a 0xe5c45c865103ce 0x151c313832b012e 0x132c16282b90012)))))))) (q (q (q (q (q (q (q (w 0x1cbc34385750e56 0x8ee2df86810ba2 0xf7427882890c69 0x120c0cf432b87aa) (w 0x52c3f781390903 0xb40198035044a 0x79c328832b07a6 0xb1427a849703be)) (q (w 0xaf411d83010d0e 0x1d4c372872b0aea 0x104c1ff85b30e26 0x132c15c85d10e5e) (w 0x137c2ce85bf0d02 0x190a2a3c72b0766 0x5540ae8557833e 0xf4c1ee86348b3b))) (q (q (w 0x9da2d6c0d301aa 0x16e428c844709d6 0x1672357c5b30eee 0x190c02e83350906) (w 0xffc3ce86af02ba 0x1b9418086810826 0x67a2cec4ab0aea 0x17d4321873d1152)) (q (w 0x13d422c84ef0f3e 0x22b420245f58512 0x17bc28c86a30e8a 0x10c2a046af8bee) (w 0x74c321865f02ba 0x121c0a681110386 0x184c35784ef08ae 0xa242fa86850692)))) (q (q (q (w 0x39c01a86350676 0x12fc1e9802d0066 0x13d426b83bf0956 0x1a042e8872f0572) (w 0x151c2d683b30b7e 0x1cac2ba84cb0602 0x1506341823b0dca 0x39c10580cb0125)) (q (w 0x1c4c19583d3070e 0x13442ce83ff0b66 0x151c2d685410826 0x1cbc34182b909ea) (w 0x1c2df86810ba2 0x132c15e823b0602 0xecc1ce86e50aea 0x10742c740938e56))) (q (q (w 0xffc03d815903c6 0x1a8c2e9827704ea 0x17dc2f782890a32 0x13d41ee832b0c6a) (w 0xdc437283c507d2 0x10c2e0407b895a 0x161432182f502ba 0x121c2be81a3034a)) (q (w 0x1014209841b0226 0xf142ba832107fe 0x20f432f40cb8dca 0x190c0cf81cd034a) (w 0x16e42bc85190e8a 0x13bc18884570196 0xd2430986af09e2 0xcec14485f50d0a))))) (q (q (q (q (w 0xcc07380350c6a 0x12b403d83d3005a 0xc042d680930d12 0x1a0c397823b004a) (w 0x16fc34086e509ea 0x1a1c2ba84cb0572 0x1b9427283710ba2 0x197c12c8688806b)) (q (w 0x15e42f185e50ee6 0x8b420285b90d46 0x1ee11582270226 0x158c1ea85ef0efd) (w 0x77c042827507a6 0x1aac1ff409389ea 0x15a431386c10776 0x79c2ee8275013a))) (q (q (w 0x24049807b0ca2 0xb1415c833500ba 0x139439786830d0e 0xe8c2df86810ba2) (w 0x1ac43098289073a 0xaf401a82b705f2 0x15d4372872b0996 0x106420b88ae80f7)) (q (w 0xcec19785b10bea 0x173c0aa815900f6 0x1a1c15c84f50512 0x1164340872f0612) (w 0xd415b84e50d06 0x174439584cb057a 0x1ee2ba86e50b7e 0xf4c07380e50011)))) (q (q (q (w 0xadc17c82c507be 0x1cac26582bd006a 0x13ba049c6e50aea 0x1aac25683ff101a) (w 0x1ec1cb87970d12 0x1a1422c879f0c86 0x1a0c34382b909ea 0x1a042e884e50e5e)) (q (w 0x18d414480d50b7e 0x132c15e80350126 0x1ee372872b0aea 0x22e432881e70bb9) (w 0x12b434440cb812e 0x189c2eb83bb092e 0x177413a809d0ace 0xf4a072c72b03ce))) (q (q (w 0x44c3db822b010a 0x2161ff84050826 0x66437484d50875 0x77c1158227024e) (w 0x2142dc851904ea 0x32c1ce80e50ca2 0x204c321805d0012 0xa2403d8341066a)) (q (w 0x1cbc049863501aa 0xd415b82f909ca 0xb1415e85d10d0e 0x15d439584cb0572) (w 0xd62df86810dca 0x13d403dc54b0321 0x190a042c1850d3a 0xcec042809380ba)))))) (q (q (q (q (q (w 0x2417c83310686 0x104c0898019106a 0xf4205841110da 0xd6c1b285750d9a) (w 0xd439583930dca 0x22f4366408588e2 0x1b941ad83650aea 0x32e01a872b0726)) (q (w 0xcec3c1815d08b5 0xc0402b83310d3a 0x15d419084f5004a 0xe4c3438351078a) (w 0x1cbc34180cb0c86 0xd8c1fd80850d02 0x230439586e5006a 0x13d4458878281cb))) (q (q (w 0x190c1ca868706a2 0x214340872f0d06 0x1b9401a836307f6 0x32c34e88c10e56) (w 0xcec1e88330810b 0x2400c8059010a 0xe4c1b2857501ca 0xf439586e5006a)) (q (w 0x1b941ad85750d9a 0x21601a872b0726 0x32e01a83d10dc9 0x32c198878d0d9d) (w 0x15d41c980850d0a 0x1b94395803506b6 0x1e0c0ae86b4810b 0x190c34e86830197)))) (q (q (q (w 0x5c004805d1182 0x13d41cf8339007a 0x1cac372803506ca 0x1a141a1833b010a) (w 0x2112072c5750682 0xd443cb86ab08b2 0xd41b1868706b6 0x1a04342872b0dca)) (q (w 0x1a0446086830e5e 0xd0407282c30732 0x2141b185750676 0x1cac01a835b056e) (w 0x44c3ca40e58dca 0x175c0c9876b0936 0x111c2e385c30e1a 0x1a0c397845702ba))) (q (q (w 0xac4608643063e 0xe64340803d00ba 0xcc437c83350012 0x15d415b80e50a9a) (w 0x1a1c1ad836506a2 0x1cac372803506c6 0x5742e6402b810a 0x21dc42786ab08b2)) (q (w 0x2304321868307f6 0xb8c1a3800900ba 0xcc4342803d002e 0xaf43c6839f0672) (w 0xd8c1b285750056 0x1b94395803506b6 0xf4401a402b810a 0xd41e786e50056))))) (q (q (q (q (w 0xc4c1a6402b8dca 0x2160408008806b 0xe7a072c8a3066d 0x13ba105c3371062) (w 0xb74166423b88be 0x1d4218fc3a1073a 0x145441e417182e2 0x4c4114432b837a)) (q (w 0x10440a581368687 0x57434143718816 0xf3e4558650870f 0x6c434283490c25) (w 0x13941c343dd8366 0x10763b082728833 0xdc222dc2c30821 0x7cc11343718586))) (q (q (w 0x20bc09c810d0292 0x47c08b87508997 0x47e0f38498822f 0x1152199c2ed0665) (w 0xd3a27ac4e107f2 0x1d4c24c4515862e 0x151e386818c8a83 0x1f122a5c1e7042d)) (q (w 0x82e16187850416 0x15361bc83930d99 0xe7a2b1c2c3081d 0x6422b3c2e705be) (w 0x644174569808e 0x10740c945758996 0x6400d8410883b 0x15f60d8883c8037)))) (q (q (q (w 0xd143fd82df066d 0x163e214840c8b0b 0x9ca2cec33b0f55 0x20622d6c1e1050a) (w 0xb7c16745b18e6e 0x16ce22c84ee85bf 0x12122dfc2dd059d 0x10c30645c18866)) (q (w 0xaec19345cd80a2 0x174619e847c8b9f 0x18d22e9c0510e69 0x1df429945dd81aa) (w 0x5aa2fac2830bcb 0xb42f045f782f2 0x15b22f0c19f033a 0x208c165456d86aa))) (q (q (w 0x68c0b2875c8c1b 0x1abe09781a28d47 0xe8235ac5670875 0x12b430d46cf865e) (w 0x1b961f786528c37 0x1ba600b801d0341 0x136c37fc2e70fdd 0x1fbc26f472b89b2)) (q (w 0x1cac26083810566 0x7f418782d48e5f 0x13b423b81730286 0x5ce27d847909de) (w 0x11e216ac2b50699 0x11643ff4477882a 0x57422344ed89f6 0x1d86218840c8eb7))))))) (q (q (q (q (q (q (w 0x197a3b5c2ff0669 0x964112477389fa 0xfbc36184f68efb 0x1e56171843c8d87) (w 0x189a3cfc1830e61 0x7ca1d6c689075a 0x128610384a1010e 0x120617184810871)) (q (w 0x8923d3c3ad0ce9 0xbc0ce47ab840e 0x89404081f28f6f 0x1edc0d047ff8452) (w 0x13641c085b08f6f 0x6822d8c4df0bf6 0xcda0a7c14f0296 0x161216fc2df0902))) (q (q (w 0x10d42fd44818562 0x77c25582108b0b 0x3a413a84f10112 0xa2429086f50e26) (w 0x3a61ca88028113 0x20f21c1c3831085 0x13ec3c1452189fa 0xd161a285c08f07)) (q (w 0x1dfa2e0c4f910b1 0xf84439477f89f6 0x200e0b2889887c3 0x1b8a3fbc3eb0fed) (w 0x13e414546e387ca 0x20361f4885c8517 0x1db21e7c295079d 0x140c195476d89f6)))) (q (q (q (w 0x161608585848657 0x1aea35bc4ff0d6d 0xac439146bb89f2 0x1c0e1f287028e47) (w 0x17ca055c3e90155 0xedc42a43e989f2 0x204e27f88148be7 0x203a2bec4fd0af9)) (q (w 0x13f42fa480f89fa 0x32e27d80ca8beb 0x14a16fc77505bd 0x20ba000c0010a3a) (w 0x13542434053825e 0x17de2fb819a8a3b 0x229240ac3ef0801 0x5aa40cc0210812))) (q (q (w 0x20c60ce87b702f6 0x11b241ec24f0551 0xaec201446d8562 0xf408981a09087) (w 0x7cc0028138908b 0x216610188558ffe 0x6a166c2cd073d 0x5c114485d894a)) (q (w 0x10ee236843a90e7 0x8a4236c1310e55 0x226e01985e090ef 0x10f2451c45107f5) (w 0x19d221ec40d1046 0x16c19b48a98576 0x109641084249157 0x102a410c2b9081d))))) (q (q (q (q (w 0x10a426c48ad87f6 0x184c19e866c915f 0x22e602f87589163 0x89a460c1ed0449) (w 0x1042461c4d9040e 0x7543bd460d8c1a 0x231605d82268ef7 0x1182463c14b0ffd)) (q (w 0x4c421e433f867e 0x232e1bd84c09193 0x19fa34bc4ad0d2d 0x2182466c63d07ae) (w 0xcda430c43905c6 0x7c11448cf8042 0x234e1cb80c291a3 0xe741d082dd0f15))) (q (q (w 0x1e2e00c887285bb 0x21ce17182e109bd 0x89a21dc43b0bf5 0x4c411248d5817a) (w 0xbc01b833491af 0x13e42fe85c0805f 0x10d443e88108b83 0x236643d84de8bfb)) (q (w 0xea426348db89b2 0xea627c8461083e 0x107e129825b0221 0x1b5a46ec48d09cd) (w 0x35431946d7808a 0x20b6214882c91bf 0x175624b85d50319 0x19e238ec0a10e39)))) (q (q (q (w 0x237a178c66d05e2 0x27431148df81c6 0x4742db4623815a 0xc9e1f583268b6f) (w 0x188c30f809f0c99 0x63c36e86e28c9b 0x14ca470c15d0086 0x10c37145478a8e)) (q (w 0x23961a4848a91c7 0x86a473c4fb09ed 0x9c0b848e9815a 0x212a475c191031a) (w 0x6cc14f484b81aa 0x23be0f2821c91db 0x3d2478c0510cd9 0xd5408f48f380a2))) (q (q (w 0x12e42a985de823f 0x8a0fdc1fb03d6 0x1992033c2e500ce 0x1a2a2a9c6450c0e) (w 0x6443738655023a 0x191622c875a8c0f 0x1322400c2371001 0x216c2ef46c58d8a)) (q (w 0x8a20ffc1ff0972 0x12343ff48f5816e 0x23e62d783f291ef 0x492099c1330fc9) (w 0x1f960c6818f001e 0x10f247dc0110245 0x1f920a7c40d029e 0x1d0a3f2c50b0a72)))))) (q (q (q (q (q (w 0x1714223474380b2 0x23fe02e819e91fb 0x2212480c05f0eb9 0xc0419a48858602) (w 0x37c282490380ae 0x1d860948760920b 0x17ea232c53108c9 0x1ff2298c6f302f6)) (q (w 0x11041e549078746 0xa4408843cb89e6 0x242601e81a08883 0x3da220c28f0881) (w 0x136a07bc2770dee 0x1412485c4bd04c2 0x80438c490d8152 0xb94245490f8406))) (q (q (w 0x6445242e585d2 0x244e29c850a9223 0x145634f85150669 0x109a48ac1b3101d) (w 0x1016200840505a6 0x122439b831d056d 0x109e0ec88e4863b 0x245e0c980eb0439)) (q (w 0x142c482c0dd1209 0xa1c08d81151233 0x1f2c13985ad122e 0x14cc28c855f0e1a) (w 0x28e051890c822b 0x179208dc1a5031d 0x12bc24b45e582ba 0xfc62d7810907e2)))) (q (q (q (w 0x12be02680490a19 0xc722d7c1570319 0x1b740c7431d86fe 0x122c235883286ff) (w 0x574139490d8912 0x246e015880e922f 0x9dc13980770a9d 0x153e015860480ef)) (q (w 0x17e248ec0970c31 0x1ba4042491f8056 0x4c41a182250f6e 0x1cac103872e9243) (w 0x22863db88a09247 0x1f7a492c0b30011 0x6cc2fc415182a2 0x80c10482248bf3))) (q (q (w 0x249e02886e28fbf 0x1ffa494c4af1129 0x16c4243492b824e 0x10a40e687da8b63) (w 0x8dc317492d84b2 0x3d436e8192925f 0x24c60d086428dbb 0x69401e81130316)) (q (w 0x24ce117850a8317 0x5f60c1817d0de5 0x8a437c86f09b5 0x3e430942e985d2) (w 0x24de27d8684926b 0xd2421a81d70915 0x1d8c444861e83af 0x1d8c3c086208c3f))))) (q (q (q (q (w 0x1e0608988208ec7 0x71e0e381270341 0x1c2a17bc30b05ed 0x8dc304470b823a) (w 0x35c33e48218c3a 0x22d411448898c76 0x22d639a8533012e 0x1b8a49cc12d0ffd)) (q (w 0x203c3f385170312 0x203e07182830c06 0x1b6a49dc42909bd 0x191c34a493d8c0a) (w 0x2c628f80b08c8f 0x2002157c2d7055d 0x87228fc5010366 0x13f440745598ab2))) (q (q (w 0x17e628185f8901f 0x210a49fc1e70ac9 0x1d7c26f4843823a 0x24be497863c8ebf) (w 0x250632582370ce5 0x250e24381830bf5 0x1362126c5610499 0x60c2434561897a)) (q (w 0x38417983cc928b 0x5de0bb811085e7 0x18d24a3c11d1029 0x354079494981f6) (w 0x25360e981109297 0x253e31e80d50e89 0x32a4a8c15d0d25 0x19b430988b1008e)))) (q (q (q (w 0x2ec03e88c492a7 0x43408781da80fb 0x10760ae841c83b7 0x12224aac09f0f85) (w 0x1f7c3ff49578aaa 0x89c292881c92b3 0xe72044c0d50112 0x22cc004481d8702)) (q (w 0x1f1416187f3017a 0x251415442c98592 0x60c4ab48b383a6 0x21b41cf49458522) (w 0x10c071861092b7 0xf0a4aec0f501e2 0xa3c41e43c3856a 0x253e4a78694907b))) (q (q (w 0x256a4afc0e707a5 0x221437c495b8586 0x1b1c3ca87f30582 0x10f4161884f10da) (w 0x15d446784ca8583 0x43449c46c7905e 0x95408685fc90db 0x2216161839e8bfb)) (q (w 0x1b32467c0e30cd5 0x10b42fd49398586 0x258e08581d512c3 0x1e8a164c3630591) (w 0x1ea21b1c01f072e 0x10a440847a38166 0x76c107853e8f53 0x259e149853e92cb))))))))) (q (q (q (q (q (q (q (q (w 0x4e24b4c72f0ffd 0x21543ed496b8042 0x16ce25685b290ab 0x1a3e346868f0d16) (w 0x18ce3e186190c65 0x63a3e4c4590f91 0x42c3b246ed8dda 0x25b618080088ecb)) (q (w 0x19a4b7c4ad0d6d 0x6142a940138026 0xf9e1f385ce80cf 0x230a179c3e505e5) (w 0x140c36d43e584a6 0x173e21a892c8aa7 0x174a23bc4ff08ed 0x1dac3c743eb87d6))) (q (q (w 0x1406280880089ff 0x1b5a23dc4fb08f5 0xacc16a43e387c6 0x174e0bd811085ab) (w 0x1b5e19b87390671 0x1ad40868255118d 0x1ce622c86828db7 0x12dc25a8249067d)) (q (w 0x131c266847908fa 0x12d62718678867f 0x1a0c2998519114e 0x19b42138612896f) (w 0x18d23b5c0510086 0x27c06a86270de2 0x200607e86128f1f 0x229e30185171295)))) (q (q (q (w 0x145c39a878f01e5 0x184c021878f8c06 0x255431a48c3852a 0x230c07f80fd0c4e) (w 0x230e33a86030a2e 0x5744a881b50c2d 0x11643688476918f 0x24b624986788da3)) (q (w 0x18f433f88cd0791 0x18f61bc83d28793 0x1a24343873f0b81 0x252e22c8476919b) (w 0x32a4a8c33d07cd 0x24ac32140cb867a 0xcf612a88c3021a 0x1a0c34085cb1295))) (q (q (w 0xaa40d2851b0d0a 0x1aec343494b8d12 0x95c3d3822d12e3 0xfec464894b0d12) (w 0x252e4618643067a 0x1a1c342896f0d01 0x18d24b9c7a712df 0x19d434386790ada)) (q (w 0x13944b980fb0adb 0xd0a4b9c94b0d12 0x67401e82a710ea 0x4c421e84510e52) (w 0x230c321894b12e6 0x5cc264494b867a 0x12b422c83d90d6e 0x18d434186ab0b82))))) (q (q (q (q (w 0x17bc34786870d0a 0x110428d85cb0bc6 0x15b2347c68904f6 0xf222b6c44109ca) (w 0x110433b869b09ca 0x25621e4c68f0ada 0x190c1e484418262 0x252c151833d1186)) (q (w 0x95c38c8642867b 0x19dc413862c8793 0x5ec0cf803d12e2 0x8b412787310222) (w 0x1dec3218719039a 0x230c19e83c90f4e 0x1044197860c8793 0x5ec451801b0912))) (q (q (w 0x93c0ce81a10222 0x190c38c8131039a 0xcf4461877b0792 0x10ee21d87308793) (w 0x19d431387b30c69 0x19d22b6c19f02aa 0x15b401e860d8f1e 0x190c152827b052a)) (q (w 0x4422b6c3c91186 0x15b414782911256 0xf2415188c30c86 0xb9617280228adb) (w 0x10ec272873f0be1 0x1d9c39884570306 0x190c220856d01f6 0xf2413d82a3054a)))) (q (q (q (w 0xcfa19ec33d1186 0x189c2e585e30d56 0x72c28d86850c26 0x69446187a70c86) (w 0x14dc32143c98d12 0xbac36b88b08883 0x11f4201833b0572 0x22431d42eb882a)) (q (w 0xbac3e4868a8113 0x17fc2e585b50112 0x84439f84ab0a36 0x33c06484e309c2) (w 0x89c0898199019a 0x69422081ef044a 0x71421b81cb054e 0x3ec461833d0c86))) (q (q (w 0x892044c6890792 0x2244648131094a 0xcf432182a7038a 0x189a044c2a51186) (w 0x18d4301851712aa 0x19427640c98cea 0x189c341833f0f1e 0x32407e86750c26)) (q (w 0x178c2e58295082a 0x1a0434487a70a36 0x19423b40c98d0a 0xcf427080c8819b) (w 0x229c22c80cc8193 0x184c31a868309da 0x146c2e58681082a 0x1a2434280fb01fe)))))) (q (q (q (q (q (w 0x32619e84e10192 0x232425288750455 0x68401e892104aa 0x190c04480c90262) (w 0x10ea044c33d1186 0x73438c87670f3e 0x10ec0a588a08193 0x1832152c5fb019b)) (q (w 0x5ec0cf803d052a 0x190c0e682a50b52 0xcf404484e11186 0x1ba442e822a85d7) (w 0xcfe0e681310342 0xf262f486d501e9 0x25c1e484cd0d11 0x240f8822b0f4e))) (q (q (w 0xf4209822d067e 0x1edc0d084871242 0x190c0e681311062 0x22427088c305d6) (w 0xa4415242eb867a 0x190c0e687190192 0x73449043c989c2 0xbac12b83c90c86)) (q (w 0x226461833d0112 0x1a0434486d10d05 0x1a0a175c1a50d0a 0x17bc34386850b66) (w 0x9ec344833d8a36 0x1aac36244378552 0x1a1c3428689095a 0xbae17584368877)))) (q (q (q (w 0xbae175822d0875 0x184c33c80650dc5 0x220c31a406581fa 0x13b422c80650e7e) (w 0x1b542f7847909c6 0x239c299851b0e7a 0x1a0c20a82eb08b2 0x19634486850d02)) (q (w 0x65e27a81970669 0x1394343892d0c69 0x17bc299851900ca 0xbae3e3871f0a36) (w 0xbaa21bc10b0525 0x24aa175c06509c2 0x7041544441821a 0x11840b944778522))) (q (q (w 0x92412083b1075e 0x1a1c313896f095a 0x1cf420a85ef0876 0x3ec47386810a36) (w 0x194270868505d6 0x52c16040658d12 0x5ce427845b12b6 0x90631a82890679)) (q (w 0x92631a82891199 0x32a120c24109ca 0x12dc31a40cb836a 0x1db4271873e8583) (w 0xbae31a868301aa 0xcf614480d504e9 0x90432184e105d5 0x71421e43b18d0a))))) (q (q (q (q (w 0x4c41128921094a 0x129445b822a8877 0x95415388c90f6e 0x9041d881310876) (w 0x1a12120c0650112 0x14341f842eb85d6 0x56c0ab82710842 0x1b9c0c780f30992)) (q (w 0x1d4c116809b0132 0x1cd438686d50bc6 0x14cc28d87c7116a 0xb2433c4271895a) (w 0x1384341895311c2 0x1a7402182710d0e 0x3ec34286270c26 0x1941fe808901fa))) (q (q (w 0x1a0a120c6430482 0x714490427192a6 0xf8c33642c984aa 0x22dc02e86130cf2) (w 0x67415381cb0686 0xfec22884e50e52 0x22409882c91192 0x22da1d8c24100ca)) (q (w 0x10ec11582a70f6e 0xb2446483b1094a 0x19404482410262 0x1dac07a40658d12) (w 0x1f6c11280970296 0xebc3004241844e 0x95c35d84c90c4e 0x77c0f18241045a)))) (q (q (q (w 0x117c24b844b061a 0x12b41f7815d0eb6 0x178c34086870d06 0x1ddc30185170a36) (w 0x90632187c70ea6 0x1b5407e88e30c25 0x139433c85330492 0x1a2432180650482)) (q (w 0x92420c87e68483 0x190c31a828901aa 0x14f40d681248493 0x1064286818f0326) (w 0x238c079867901be 0x145c38680990136 0x10c30185330e6a 0x3f407d86130c4e))) (q (q (w 0xff410986430492 0xb0432141ad8482 0x43412a87648483 0x6b427082408493) (w 0x145c47184b48483 0x90407e86130c06 0x122a0d6c1ad0c86 0x67c08086db00d2)) (q (w 0x20c40bd82570442 0x92439882a50192 0x15400440c9839a 0x4bc46a88c50202) (w 0x6740cf890f049e 0x324234844f0222 0x6b40e682490e62 0x1b3a064c0650112))))))) (q (q (q (q (q (q (w 0x1bac15b834d06b6 0x67c11086db0916 0x11dc0bd846b1062 0x73427382a50b52) (w 0x92612a84408483 0x904234883d0221 0x92439880c901fa 0x1940d681cd0112)) (q (w 0xd7440e84a88193 0x1ad424586eb056e 0x11ac4188221043e 0xfdc15282550b52) (w 0x22406484e10792 0x1940d681cd030a 0x116c00d80628193 0xd9c42b401b9146))) (q (q (w 0xcfc0048063043f 0x174c24480690036 0x1edc1648921049e 0x324098819d0342) (w 0x22403281ad039a 0x18e40487da8037 0x1eda032c1130eb9 0x2f438b4089824e)) (q (w 0xcd40c0846e8193 0xc0c02e819f09ea 0x21c41741ad82ce 0x201433540878456) (w 0x95630287468483 0xdb415983790599 0xee1a0803a84af 0x198a152c055112d)))) (q (q (q (w 0xa9e33086670d86 0x22212bc257063d 0x179c26540898392 0xb063b483308567) (w 0x2402166c3491205 0x14029430d825e 0x14dc387811080a7 0x1f612e807c867f)) (q (w 0x22076c6f701d9 0x15e4290434d90d6 0x5460a8886c86cf 0x1dba1b6c7450c5d) (w 0x11c06543af8e96 0xdb61b686548197 0x10a420681470b09 0xc1c19c43b1905a))) (q (q (w 0xcae19586088793 0x7721f1c7630c91 0x13f414e43f182fe 0x10ee27c84c88843) (w 0x10f627c84fb0d31 0x201439a80450c21 0x38c32e444f8056 0xac227824088c3)) (q (w 0x167c01588508483 0xac301444f8c32 0x474384819288d7 0x974462446f8056) (w 0x12d639c868488fb 0x3c225bc9270cf1 0x76a264c02b0e02 0x199227cc2a901fa))))) (q (q (q (q (w 0x474304456d8dbe 0x42c4b045a98c2a 0x174e01587088b67 0x195a2f3c02b1279) (w 0x1eb22f4c68d023a 0x3a411345f18056 0x8b40ef874e81d3 0x8ae09883430456)) (q (w 0x3d2078c02b01e1 0xac1c540f58056 0x3ce01580f28717 0xe3a077c02b01dd) (w 0xac1c8438f8056 0xe36015838c8723 0xc921e6c02b0799 0xac19143258056))) (q (q (w 0xca601583288647 0x812300c02b0e69 0xac2bb42058056 0x180e01586ac8aef) (w 0x15ea302c02b0f85 0xac28d457b8056 0xfa601583e88a37 0x17fa299c02b0a65)) (q (w 0xac3e345ff8056 0x13de01584f68c13 0x14b2306c02b0f95 0xac249452d8056) (w 0x17d601585f48927 0x1b0a276c02b09d9 0xac41f46158056 0x18be01586b68c5b)))) (q (q (q (w 0x15922e0c02b0b81 0xac42545658056 0x140601585008cef 0xf2a346c02b11cd) (w 0xac2f243cb8056 0x11ee015847a8bcb 0x452347c02b1229 0xac07b41158056)) (q (w 0x151e015854681ef 0x1f9a34dc02b0e15 0xac40746ab8056 0x147e015851e8d5b) (w 0x17e235ac02b0e09 0xac49f45f98056 0x1aee01586ec8d6f 0x18ca361c02b0db9))) (q (q (w 0xac4ae46338056 0x6e015801a8d8b 0xa9a12ac02b04a9 0xac40242a78056) (w 0xae01588f28d9f 0x1b46457842911b1 0x21e2357c0170d5d 0x98442946db886a)) (q (w 0x98c43e86da8dbb 0x16e236fc10d086a 0x16641c746eb8fae 0x1c160f781108ddb) (w 0x2342074c0e90951 0x57436c47098042 0x156608e85588e17 0x4ea387c8590fb5)))))) (q (q (q (q (q (w 0x13a43ad47178032 0x150c37a877704e6 0x13a61f7815d0dce 0x1cc613182610221) (w 0x1cd60ce8911033d 0x1012307c0430c1d 0x83446544058226 0x99a39cc7e91276)) (q (w 0x1e04193420d841a 0x248432142678322 0x23b414e822d034a 0x1eac26d4747853e) (w 0x1a94079474b84a6 0x23523a7c0d51116 0x2f41af476383da 0x1d9605f888686bf))) (q (q (w 0x235408082a50011 0x4bc147890f118a 0x1d9e03781dc854b 0x10e2035c06b03b9) (w 0x35407945678ace 0x1db60a684408ed7 0xdfe021837f01e9 0x1dee12987ab115d)) (q (w 0x1e0600180070185 0x5c23c7c1410319 0x1cc01480110282 0x3d40798191031e) (w 0x5c60fe86d50e1a 0x1ef23cfc3650f89 0x1bca0c0c7f50302 0x1e3c3f247ab88d2)))) (q (q (q (w 0xa840b8829e8f1f 0x145c07841718af2 0x1ece36a85328f5b 0x18223e1c8110035) (w 0x1c44d47c78e26 0x1f2e2d383da8f93 0x1a82306c15d0c19 0x17400441b5836a)) (q (w 0x1f5e07283388d43 0xee19a803b0071 0x17c23f2c1310821 0xd541e645f186aa) (w 0x47e1d7811e8fcf 0x4421d7c59f0799 0x238434143cd9006 0x1fd43f6459f8c26))) (q (q (w 0x1fb61a28769056e 0x1752401c19d0c85 0xf8a2eac11d03ce 0x36c08f43e38c3e) (w 0x17561f785d4823f 0xc9619287210fed 0x1c8607183af0dc5 0x3ca3fbc51b1049)) (q (w 0xa3431a48058086 0xa72146c7730cbe 0xc1e4454f8a9e 0x17fa1e4c6c90042) (w 0x102a404c4970bae 0x196a407c7e305b6 0x1cf4262481d9282 0x1572262c4f70fee))))) (q (q (q (q (w 0x16641c847ad8f5a 0x209e3e384ee904b 0x144235851701e5 0x15062a086089063) (w 0x21fa41ec3490911 0x9842b042098412 0x135c10684de8ac3 0x20fe2e284f6841b)) (q (w 0x209e22c84fb104d 0x1c5e0cf87170339 0xcda425c58d08d5 0x97c38c485190e2) (w 0x13ce3e384f284bf 0x1f1e0c888c70325 0x9c00681590ea1 0x145c29680f304ee))) (q (q (w 0x1d4630486f508d6 0x11aa192c0450649 0x215e15d86ed8dda 0x13ca42cc1bd1235) (w 0xf2c13b44f38506 0x149437a871f0e26 0x138434982890dc6 0x16d41d1875e90bb)) (q (w 0xaec1f785ff10ae 0x215e3b986088ebf 0x18e2225c83f0895 0x174c0c840d781ae) (w 0x11961888464907f 0x3b2435c6f70679 0xd3a076c33d01aa 0xb9c21c42e185c2)))) (q (q (q (w 0x25a426c810d05cf 0x13bc1bb84b8869f 0x146c2f7828309e6 0x9fc48c80f28873) (w 0x1b54054822f0466 0x14cc30087f7123e 0x142a25cc2950ee6 0x3ac051827504fa)) (q (w 0x15ec482893281d7 0x146438380eb0a5a 0x3ae14a87730a66 0x3aa0bac17508c9) (w 0x8cc436c04b009e 0xa7c15084b904fe 0xa543b9851b0ae2 0x85c135829c8543))) (q (q (w 0xa543b9813f0286 0x12e604e86ce853b 0x249235dc0430d75 0x10c1024871816e) (w 0xc76320831c90eb 0x17fa43cc4e301d1 0x1b54302487d9176 0x44243fc4010b72)) (q (w 0xfbc40448878386 0x1cb639686809013 0x1a0a445c3eb0cd9 0x1d7e34386750ebe) (w 0x14941d1875310dd 0xd5402180f50e06 0x19d431386790c26 0x35c296486f8d0e)))))))) (q (q (q (q (q (q (q (w 0x11aa06bc4fb104e 0x25448f48978ee6 0xfea04ac7730cca 0x226e22d87850606) (w 0x1b8a453c397059d 0x179434148b58f66 0x167e2cf8678916f 0x22ee12984bd115d)) (q (w 0x7bc25e80e91081 0x1cdc1e040e984a6 0x1cde457893b0702 0x190c08484af0c01) (w 0x27c14c81f70286 0xa6449086508533 0xa6611a822d034a 0x248432c87370cad))) (q (q (w 0xa640db81a70c86 0x31c1c48247046a 0x1cea14cc22d034a 0xb7a420c0cf11a6) (w 0x21043e187970be6 0x7409881990396 0x127449145f38036 0x8a411388770686)) (q (w 0x228243bc01b04b2 0x2172461c111024e 0x19f4444863b07ae 0xf4300485d89c6) (w 0x3a446187491113 0x25c27084e307ee 0x6c12c82a91242 0x11b41078968918f)))) (q (q (q (w 0x248415488c712b2 0x1b32463c01b04b2 0x233616f87c30b7e 0x1f0c2f9896d10c1) (w 0x12fc46688d51082 0x11b40ca819912d2 0x96400e82230262 0x17ce0e281cb0036)) (q (w 0x210639d801f1081 0x1d2c42080170d41 0x17cc3be87ff0102 0x17ce0e5801b04b2) (w 0x1df423684bd0a6d 0x7140e085f30e0a 0x96443b866d118e 0xc4c19b41c58036))) (q (q (w 0x102439d45f38672 0x6c12c87f909b2 0x1bb430782048d43 0xe0439d89390572) (w 0x183e04b86430746 0x1f0c21784090dad 0x4440e886a10c1e 0x9640d28063028e)) (q (w 0x10be11181130036 0x183e31a80d50a59 0x25c08882a90522 0x4b400d8259085e) (w 0x1a1434e859e825b 0x236c07e84e109c6 0x1f6c085814b0526 0x96421782a9025a))))) (q (q (q (q (w 0x4b611186430036 0x52e00d89650d41 0x4e40a580fd0c1d 0x7404b812d021a) (w 0x1a1434e8204825b 0x190c01e8113012e 0x3f404b860e8297 0x4b6096814b085f)) (q (w 0x184c341815d06fd 0x18120a5c53f034a 0x10c300459f90d6 0x1ffc270814a8c1f) (w 0x25c12c853f03b6 0x190c096842f0036 0x256427088b68297 0x77c12c814b04f6))) (q (q (w 0x190c096801b0efa 0xa2406d8564825b 0x52e31a84e50cf2 0x150c37a828904e5) (w 0x52c341815d031a 0x744088414b8c6a 0x1384175418d828e 0x3cc01e820b10aa)) (q (w 0x15ac04f85170cea 0x77c321833d0b3e 0x10dc31a80d5044e 0x3f4114818d0552) (w 0x96409680ff0c4e 0x6940a5418d8036 0x3f40c682030a7e 0x89c0ef82290226)))) (q (q (q (w 0x190c00d8259025a 0x1a74021883e8297 0x44c342814b0c26 0x6c12c812d0452) (w 0x13843ff412d8c86 0x714096866c8297 0x1bfc3be412d926e 0x6360f7890b0ac2)) (q (w 0x13d443782fb1069 0x13a40aa84190d06 0x1a1c340804306fe 0x76423f80cf0c26) (w 0x1f7c0f7853f034a 0x1fe4457809703be 0x8a4040873309b2 0x71609682590efa))) (q (q (w 0x74c15480cf1289 0x1ccc3fc81c50222 0x9643be82290102 0x22da0e2c725025a) (w 0x74c270853f04f6 0x2040ef811103e6 0x183c30941d18036 0x7443ef853f03b2)) (q (w 0x9643be8229012e 0x71609681c50036 0xf9445784830d8d 0x88c0f681ef040e) (w 0xe5c35341d184b2 0x76e3b480cf0186 0x18419a844d10c5 0x1da43fa81db000e)))))) (q (q (q (q (q (w 0x743d488af097e 0x74411380630b9e 0x1f6a0e8c25903b2 0x14fc101820f115e) (w 0x4420e8c25903a2 0xf220edc7db02fa 0x1e2c27084e30682 0x60c364870f0912)) (q (w 0x14fc08888b302fa 0x7460e8894d04b2 0x74400dc7250035 0x7160968643038a) (w 0x74609c896b0fd5 0x6c36f84e10b09 0x71609681c503aa 0x19b20f6c0d50d75))) (q (q (w 0x1b842b241c5838a 0x96400d41f38a5a 0x1554455810085d7 0x10cc3fc80cf114e) (w 0x83c147812f044e 0x1c643ef890f0412 0x6c0e682eb1242 0x178403f80d0819f)) (q (w 0x13041c183d3070a 0x1da203fc4e31196 0x1fe403f84e70976 0xd0419684f5077a) (w 0x17c244895705ca 0x5e43a4818300b6 0x6c067811108ee 0x73417589210e32)))) (q (q (q (w 0x49c0a588c280ff 0xbac03f810d0216 0x4b40e2866d039a 0x93c14784f880ff) (w 0x19844048666819f 0xce2096c7730cc6 0x52e02f82c505f2 0x7420e2c4350915)) (q (w 0x9443d1424f8256 0xb9627e882884a3 0x1f2175c50311d9 0x140c3a3407d8776) (w 0xdfe0f78878865b 0x1c621c1c5fd0e1d 0x101c22a42a5854a 0x226401884f5090e))) (q (q (w 0x70c0b2819d08d2 0xa543b9829e8063 0xa9e3b982a6853f 0x13ca1e4c10f0da1) (w 0x12f41bf440789fa 0xe0e12c838286ff 0xc1a20cc4290b61 0x694484442f862a)) (q (w 0x127e24f839a886f 0x3d211dc2870475 0x27c3124287812e 0x1044228875c897f) (w 0x1a742b444518d5e 0xcf431a44e78c26 0x1bec37a84e701fa 0x13ce0ef868d0c12))))) (q (q (q (q (w 0x138434180cb1001 0x3b431a80cf0ffe 0x8a40ef809700a2 0x6c12c807f0efa) (w 0x1fa065c6430d0a 0x24dc321868509e6 0x25c44540cf8226 0x190c06580cf044e)) (q (w 0x6c12c807f0642 0x7c22840cf926e 0x235c1a180850f16 0x21600d82590262) (w 0x14dc399834f0e95 0x33c04284e10dd2 0x9643be82290102 0xb9c26c434f8036))) (q (q (w 0x25a412482070e96 0x1df4067808504b2 0x17dc29f42498036 0x9643c5834f0a6e) (w 0x33c0428249031a 0x8a404080090036 0x92600d82590efa 0x25c42e80d70cf1)) (q (w 0x11dc24e84e3044e 0x9ec10788c30e5e 0x24dc01e81990a7e 0x964124872b0956) (w 0x35e00d80cf010a 0x4440e087490a7d 0x924093801b031a 0x35e06b80cf010a)))) (q (q (q (w 0x2446a875f0d01 0x35c4918227012e 0x21412c807f126e 0x33c124812f0036) (w 0x89c04b824081af 0x72c49b84e51246 0x13844b4820f0552 0x214124872b01ae)) (q (w 0xc84067801b04b2 0x212c4a8408580fe 0x25c2b383e4819f 0x9644b4810d0c02) (w 0xc9206bc9370036 0xc8433c82f101c6 0x35c270868309c6 0x22c402280cf0cea))) (q (q (w 0x24dc34286130d02 0xcfa067c07f0642 0x1543958127041e 0x9640e5853f010a) (w 0xa4a06bc0cf0036 0x35c3ef819b02c6 0x72c02a853f01fa 0x15606780850036)) (q (w 0x25c07e859f0c69 0x9643be822903be 0x3f44b340d78036 0x4e43c3810d0216) (w 0x6c067805501ae 0x174202ac0850006 0x1a1430986790bda 0x104c20883fb09ca))))))) (q (q (q (q (q (q (w 0x1c143a584d906c6 0x7040e585370e66 0x32c49082c9034a 0xc843be8229012e) (w 0x24dc00d825900fe 0x21602a8085000e 0xae44b286b310f5 0x104c19384d91022)) (q (w 0x11c2a4807b0b1a 0x184c458827109ce 0x6c12c83210d3a 0x190c342807f0226) (w 0x24dc02a80850262 0x1a1c249867880f7 0x1c7c38984e109ca 0x1443b585250dea))) (q (q (w 0x1ec07e863500fe 0x15404281310c86 0x12440fd40cb926e 0x1dfc27780d907b2) (w 0x1c4c3a289170c8a 0x33e14486f50eee 0x33c2a180510325 0x32c25a868302ba)) (q (w 0x84c03d80fd0c6a 0x1fc089801b0986 0x21409886430d0a 0x106202ac93700aa) (w 0x13841c1807b82fa 0x6c29f805504b2 0x8242c281da810b 0x154113801d0d92)))) (q (q (q (w 0x32e00d82590a7e 0x77c34180510839 0x9ec0c2807f0196 0x214089801b0a7e) (w 0x139425b40cb830a 0xd8c45640cf80fe 0x18c2e787a91176 0x96403f8321044e)) (q (w 0x74c0ea81110036 0x1cb4200406380aa 0x1a1c45784130d02 0x88c382820707ca) (w 0x16d428b80cf00c6 0x11c0c885450a92 0x1fc0c282590c26 0x4440ec81a50226))) (q (q (w 0x32c02a81d303aa 0x75438240638036 0xaa065c05503a6 0x9ec48b856b0a2e) (w 0x1df40ef80cb0a7e 0x6c12c8229012e 0x174a015c07f00c6 0x69434086e709d2)) (q (w 0x1ffc34382a90ef6 0x77c12c802b12b2 0x35c30980470efa 0x1fc031801b00aa) (w 0x1a0c29480ce8057 0xd5c39040cb8056 0x56c22a811705da 0x6440c7815502ae))))) (q (q (q (q (w 0xfe423f80cb0df6 0x22bc26c81f50d02 0x1ffc34381a50cf2 0x138404284e50e66) (w 0x184c023802b0d06 0x1df4114808101ae 0x96403f818500c6 0x22015c0550036)) (q (w 0x19d43b182a502ce 0x82420984030576 0x734490868100fe 0x13844ac812f0226) (w 0x6c12c80550e32 0xd2031c02b0c86 0x122422a83050696 0x10cc23481650062))) (q (q (w 0x1fc19088db0222 0x13841fc86df09ca 0x190c02a81cd1242 0xc600d82590056) (w 0x89c2dc80970bd5 0x19e4018890f00c6 0x154015864309ca 0x21fa018c01b04b2)) (q (w 0x25c1bf86870e5a 0x44c31a84130ff2 0xa3c104820f044e 0x1a0438c890f0fbe) (w 0x734490803107ee 0x964015864300aa 0x1f445440358036 0x184c08080d50d7a)))) (q (q (q (w 0xcec034801305aa 0x1d240c186350912 0x161401a811108ee 0x1fc19086810062) (w 0x190c0e689210e32 0x6c12c80550056 0x1a1c396887c8027 0x8d42a7401b8d02)) (q (w 0x34407f80228057 0x4dc0a385b28063 0x194425c8626806b 0x27429640558cf2) (w 0x1a62031c6510c4e 0x1a632b8665046e 0xb9203ec0e30d55 0x20633f807f846e))) (q (q (w 0xe2a042c1c9110d 0xef441d40cb8576 0x35e01e8328819f 0x71206cc3bb0739) (w 0x5bc0b041018392 0x49e13a82730052 0x1f42f7871f0795 0x1f6071851b0c12)) (q (w 0x4de31d86030cc9 0x198c32a87710d29 0x55e0ae86aa828f 0x1bd43e987f10edd) (w 0x56e29385130a4a 0x58631282350cb9 0x20e20c6c0e30c9d 0x16bc2854199891a)))))) (q (q (q (q (q (w 0x70611782331122 0x1002053c0a711dd 0x1ef20a2c1450282 0x25320e2c6f30632) (w 0x1b9432a41cb92c6 0x7d63b9853283b7 0xba20fdc2fb0581 0x97447a415382a6)) (q (w 0xb0c181889c8413 0x4c32f4223869a 0x6c402181708483 0x1a0c39687ba8363) (w 0x1a8c08842498d0a 0x96602f812f0006 0x4c12c81c7020d 0x1bc45c41c780be))) (q (q (w 0x17c0d0801303ba 0x4bc1298229021a 0x9640e7810684b3 0x17c09786a30026) (w 0x4bc1048003038e 0x71e0d88532825f 0x12240e7c1a51235 0x136c1c282b684b3)) (q (w 0x17cc1de80d110e6 0x4bc12e80b703a2 0x8409581350032 0x1a1200ac209002a) (w 0x24143d240198d1e 0x18ac44988910043 0x1fdc28b85790366 0x4c3b988970a66)))) (q (q (q (w 0x142a05bc6430016 0x90c2fc827f0042 0x1dcc31386851126 0x90405b800b0026) (w 0x225c28b80150cea 0x14cc2bc812f0c86 0x21a2005c0130ee6 0x8b417240158852)) (q (w 0x1dcc29985790482 0xd9c29940218026 0x90409786430366 0x5434280130ee6) (w 0xb943528618802b 0x4ae00b8758816f 0x218c21a81d10452 0x4bc00a87cf05fe))) (q (q (w 0x10bc12c40218042 0x96c0e8882f09c2 0xc0028241002a 0x4ac3e78021025e) (w 0x141278228800b 0x1609780150256 0x246a00ac6ad0cf5 0x904097864307ba)) (q (w 0x2fc3c84005800a 0x4c0fa402180b2 0x1dcc01086130362 0x2c09786430026) (w 0xc32002c241000a 0x22943db400b8006 0x5e40b585b10006 0x1c640e685850e2e))))) (q (q (q (q (w 0x166141854e8043 0x1b9c36c84af11f1 0x11bc1f9412b82ba 0x142c0848535095e) (w 0x191409581a9035e 0x1d43a8412b82ba 0x159429681b903ee 0x13f4141891b0a9e)) (q (w 0xb6c24f85c8825f 0xadc1fa87fb056e 0x71441a87fd0fd2 0x120c42841358852) (w 0x6a6161884f08b6 0xdc442f801d0f21 0x17cc15b41af88b6 0x1fcc1ae81b18586))) (q (q (w 0x74621480208373 0x12440fac5df0871 0x16b422385f510b6 0x146434685c508b2) (w 0x7de14188270a66 0xb920fac85b03e9 0x14cc2bc8209845e 0xcf407183da849f)) (q (w 0x7d42d381e70ede 0xa0c299851910b6 0x93e1278407061e 0x7dc24882af08f1) (w 0x1cf42d684470bea 0x14cc28c868d0b8a 0xc3c141882706ee 0x201a12cc459080e)))) (q (q (q (w 0x8cc187825905ae 0x1cf414d847b08f2 0xddc29985790d1a 0x11642038283104e) (w 0x19cc0b9867484b3 0x110c24783230716 0x9c624685990b1a 0x1434193800d071d)) (q (w 0xf1c03c82f506b2 0x1a44138849b0f76 0x160c16982d9082e 0x171423585990b1a) (w 0x10f430487530d1a 0xa0c413837708e2 0x16240af8459080e 0xfbc21240798b26))) (q (q (w 0x11d403c82ab103e 0x216c203868d0b8a 0x11c421e845903ea 0x1e60dd81b70212) (w 0xfec03c824f09d9 0x7d424681e70ede 0x14cc28c825903ee 0x209c1bb8471087a)) (q (w 0x1a5422c84070506 0x10f429985790412 0x104482407988e2 0x24620fac0f501e2) (w 0x1f79126 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23575750664013640577925126),(2,136903090692231),(5,1053956124540526727),(9,1581239),(10,1035947767908278319),(12,16106659887),(13,8929278100440655659046),(16,616566985978863318833126883503),(21,576496490458308633),(23,114363102224523),(24,4381495708741934918596408827347078),(26,72846414748439485005226118),(29,40047192331988312521137636160897663115),(41,1089971726882881671),(42,119858982486144),(44,8590467128),(49,100065759723546),(50,1053938529602715687),(51,1080969473349263407),(52,9150666030035837517881),(53,72543260780689007853240461),(59,777460801270943853281802534952),(60,9150638968851023798327),(61,9187564043223831085232),(62,576519582350270524),(63,175929981149239),(64,11807033219734508675127),(66,132503232192687),(67,1089987120582672534),(68,1085468127255666827),(73,113809051181102),(74,8855301942176216121404),(81,213858702778378),(83,1396163716931960851),(85,1842129483595890698),(88,118477903405421912725274630),(91,50032141598742),(100,986407080079843475),(101,12618036865563303231567),(102,614091105900306089422638932140),(103,1121523864255864985),(107,1504280895925338182),(108,1121514518809354390),(114,70730204160228680669446282),(116,9187573047676252905653),(117,19647073908766206983225350),(118,27489737031694),(119,157231907782670),(120,19193348118),(121,19193348110),(122,19193315342),(123,270239069131423758),(128,1121528812326477993),(132,222104838832168),(138,576490992229015594),(139,31131758528153741401669642),(141,1360184397399408654),(143,35063091929836598136856605),(147,777458383419282103826628591656),(149,60153692413914854665727744911776014354),(150,73148646198845036336513074),(151,58828234375185),(153,1040455772629491847),(154,9187573055923462791344),(155,1080969474155085872),(162,1612345298024603689),(163,792356587177400500632945508400),(165,8080642292017880490119),(167,74962256293718159898493070),(168,1089998118584770729),(169,128102769434758),(171,576519580202426394),(173,86747548793258855199096854),(176,8043645190834743615543),(184,15975456864322124636174),(185,74962330121229603585056975),(186,33853944816850376856051752),(187,98967926169768),(190,1121528813870096557),(192,1121528813870252205),(197,3288653839),(198,119858981683227),(203,584378731421040985658298343599),(204,1121528812863561843),(212,72846304045475188767637681),(214,8855495627750747005067),(215,69823804979453883109982376),(216,8523364152535823220878),(218,1360149213027319825),(220,73450766910246507081433230),(223,33851841631294956146851856),(224,117276946628804866067521574),(226,1121528813870227632),(227,70373106638865),(229,8892384612847355068593),(231,1450049),(232,616566985978876829632008994991),(235,1121528812259319953),(237,8634112154473641828406),(246,216198623455846417),(249,828762945340538906),(250,213874204917777),(251,792320313167145954026920812550),(253,8892389106002561704134),(255,297140974715081595626671513649),(258,216198623187353614),(261,1040449725315334286),(262,75264192533143952200892568),(271,8966158069548157690003),(273,71032915271017248731816070),(277,571983612963129092403693584410),(285,1711438234930470957),(288,1499200),(292,13356523701934580719690),(293,36269877760486248263516184),(294,36270136028414079079350296),(296,100617461899411),(298,576496490189807633),(299,599232500292500697545736077446),(300,316948922001091870805723611184),(303,8892199941622327533721),(307,6775072593529606585026371066912782),(308,1116994424628682904),(323,19194372110),(325,175929981149237),(326,175934746624056),(332,571954594684755767989782126610),(333,175926222979120),(334,96725502843260249536028713),(335,175926223011888),(336,43435071823920),(339,73148646198845033249505318),(345,73148498539319109830754438),(352,1085484072322023622),(358,1085487920612253835),(366,995413729243398294),(367,576949579437753854169768378502),(368,1080983221607956624),(370,21475369016),(373,1441214007528095791),(377,1558304301049856011),(379,32039965665507386935296006),(398,132505983983792),(399,8486470663288824971398),(405,55011437963724442934190134),(406,11806956639300933394492),(409,936862535235256395),(414,21072592925),(417,1040432681274695830),(418,1121528814205788361),(431,972895731307700371),(438,94909310735715783997251610),(440,69823804979453883109982342),(451,15703859243),(453,1540279456911474758),(454,1540279456911474710),(455,1540279456911376406),(456,1540278906820018198),(466,1824024375511933004),(468,7626485627525553365355790273511464),(470,136349643120727),(471,1292583126337929242),(472,75264524655623515695136942),(476,119311441690777),(478,136903761952921),(479,1121529363693281496),(481,1117012018358452376),(484,9187568552323835166893),(485,7708172342584394489531290641326106),(486,8892389088408227872910),(487,977399328853729337),(495,121510733349021),(496,12618090910408166268950),(497,1116998272919207993),(499,12322888959833724805134),(500,4464634545524142047297),(501,70374046162966),(504,8855301943827094438029),(514,891425033308082321392344514600),(515,7248511041),(526,3947873475242431397902),(527,136901614297260),(528,175926223011896),(529,7627077366491404415415201427030088),(531,1085495067438227601),(539,96218407903247),(541,1693419988130267192),(544,1089972277175771305),(549,576519582752784426),(551,50583642456086),(557,1040455773166624934),(560,119859652853787),(561,1085496718383251629),(562,33853944816850376856010792),(565,3506304),(566,75264635363083714307678375),(571,869295894897729693),(573,62129588273200),(574,1121514516997619865),(576,1085496166949920910),(592,16443400371),(599,222654258888719),(602,16108044397),(604,70374851534873),(607,981868287690989591),(610,38690090848689662831632432),(612,252231818252861462),(613,73148498413213370851410054),(634,1062978720112394410),(635,3473536),(639,886437913989574825051809439842),(640,66524816007216),(642,213856219643910),(643,8486466158039661658246),(644,216055242899462),(645,213308745809960),(646,222652312666118),(647,224851335921670),(648,224853617901608),(649,3449143),(650,8855432564711244300430),(651,3514655),(652,3547451),(653,3383424),(654,9187564045974489211056),(655,544997681681326127),(656,21475369008),(657,3383583),(661,1121530462063755417),(662,8590147606),(663,216057524879400),(664,75264524655624065786445995),(665,3539072),(668,3186983),(672,576524531696025650),(675,576487143736950822),(677,1396179110161997862),(678,977399330801049742),(679,70373106745400),(681,1441214007528063023),(683,96768432914478),(684,31131869222130632009891854),(687,3547447),(688,1121529913448865973),(689,1044962121573064870),(690,70372771119130),(694,1080969474155085885),(695,157236001693722),(697,3088705),(698,73148498413213370851410063),(699,4722659247634971279374),(700,3547457),(701,576491542320398358),(702,175926222905361),(703,3431499767861029175324),(704,1121530461929537689),(705,224306009833544),(706,1121528814071316649),(707,972895730300936330),(709,3481935),(710,3514703),(711,1121528813870399654),(712,3318099),(714,3449175),(716,3514711),(718,132502963167313),(720,3514715),(721,1044962122311065775),(722,3318109),(724,8486322008206566809616),(725,1396163716999209010),(728,9187564043773251289260),(730,3449191),(731,31435871654542306642878486),(735,1035947225669755014),(736,66528171753532),(738,3481963),(740,1085494518957662409),(742,113259361722383),(746,287236849679589277140624203818),(747,3449203),(750,1277979),(754,576519580202450991),(755,576522879072927791),(756,8855473083357954695207),(760,4722884447410435317786),(762,4362485802),(764,62126769537071),(765,1085496168627437740),(767,3440768),(768,8590114830),(770,19193372694),(771,91282533493058971835424782),(772,3408000),(774,576519579531337754),(778,4722884455657577693222),(780,19193880598),(781,1089950282781990928),(783,1116992773347090489),(785,117657945169943),(790,576524531696156754),(791,544999334170386520),(793,157244793782294),(798,8117553800061904306330),(799,819750799357165583),(800,14832836817),(803,1117021362126258219),(806,117659959230487),(827,157233853997081),(839,7583834159),(843,1090003059340124272),(845,4722830383871055749134),(847,113813011112078),(849,788225053686874250),(850,2629919),(852,2941231),(853,70372771053594),(854,6107439151),(856,932357836364963985),(858,252231819058159630),(859,576523978249003034),(860,3088695),(863,3099395317540793450536),(864,3481959),(865,211692274780913678),(866,1288149349859450902),(869,119311240405195),(870,977397681265098894),(871,8590680086),(873,116562259992721),(874,3547423),(876,11142297321521979711530),(877,1121528812863496361),(878,1121515068766822581),(879,1121529364297031849),(881,19193880590),(883,1360145914559586318),(885,1616822506151526422),(886,576509136654090262),(887,2629947),(888,10537345088),(889,1121528814205984944),(890,3416379),(891,2580767),(892,1040449725382910154),(893,3481903),(894,316949224343213723158590046230),(896,1292563883072208918),(897,4243161012903637884942),(899,2029371555880986820614),(900,109413756493959),(901,11142315362309238030383),(902,3547439),(904,1040432131183337622),(905,3416445),(906,136352328237113),(907,8486322025807343861928),(908,1085473625686343855),(909,4243021383170227748886),(910,26296350433632499542474777),(911,3416411),(912,50033282596878),(913,8486488679886492393677),(914,2031745),(915,1044962120432017583),(916,1040432130981970062),(918,128658296430691),(919,75264561576132708304060583),(920,136902151184556),(922,8597218666330316988586),(923,75264524642103368145567896),(924,9187568552323835429075),(927,14631010397),(928,131955691233424),(929,1040445877024596103),(932,103915594293390),(934,8892384587557446713513),(935,576496489652789262),(936,38689574101144475063762962),(938,1360145914492403726),(939,3039591),(941,1630362445917470767),(942,1053938531213361290),(944,1121523315976298665),(945,968375087236817043),(946,972895730905047175),(947,8855378513267701153960),(948,132505379938511),(949,19193372686),(950,1089971727017304233),(951,1414193508939915290),(953,1572993),(954,96218677321870),(955,3416427),(956,1103514963975757970),(957,9187564043223428407462),(959,1711429987989159996),(960,117657945956491),(961,1657386792460615728),(962,1040449725315760270),(964,105563585773629),(966,1085485721589465289),(967,6125540257300004097690147737665578),(968,968387729405624455),(969,119311240364231),(970,1117024664621293736),(971,75264561576132710451806408),(972,8634112159971199967296),(973,7969961829225159319755),(974,9187577558973267247304),(975,8523382168583599734931),(976,136905573728361),(979,136353804386393),(981,9187564045425672847533),(982,20871069718),(983,127007620407462),(984,157783945461786),(985,2351232),(986,175926222979101),(987,96768768655499),(988,1085497268139204777),(989,1630365194696540234),(990,1121528813870252208),(991,8523206506205483950226),(992,8670987647470515396778),(994,1040449725517127830),(995,91282754871981364071415822),(996,96768768565387),(997,15052962048396000591900),(998,8486475169637500305608),(1000,932356186828890247),(1001,1396179110161997846),(1002,70730683825120790760251596),(1003,8634058125027579117706),(1004,8486466158589753508040),(1006,8634058125577939419334),(1008,1121523315976364201),(1009,8560329705974331457736),(1010,1040455772025577647),(1011,12765664862997775466522),(1014,75264524664632913168072911),(1015,1080992019110232231),(1017,1040450275608510671),(1019,70373106712624),(1025,96768433111086),(1026,157233317101585),(1029,986402681496641678),(1030,157236001693710),(1031,8560329705974331482318),(1033,14020070494803673833564),(1034,13208386729564038815782),(1035,8929206035155875692742),(1036,128106460790951),(1037,132506990485680),(1038,9150512907648506642489),(1039,1630361895557636173),(1040,9150404794861318774800),(1041,127008761258150),(1042,1932092074401251350),(1043,63779258589244),(1045,1085496168560591049),(1046,75264524642109965081100456),(1048,70374046162970),(1049,1121528814004502732),(1050,136903762043084),(1051,1121523315976560841),(1052,1121529364297220297),(1054,1085497266461343889),(1057,108202698242195238399959087),(1058,96768767614991),(1059,75264229494205337832972438),(1060,1085496168560664777),(1062,1121530462130856089),(1063,1044962122311327951),(1065,1121515068766748853),(1067,3408064),(1068,7583834129),(1074,9187564044874642219212),(1075,1040455772629557383),(1078,2914878327861411119119),(1080,100615582834826),(1082,216198623187353617),(1088,1630362445917470765),(1089,1711438234393477149),(1090,1040450275608486038),(1092,9597616150),(1094,579421832554398342737652990090),(1095,27447746566),(1096,1747432393037717551),(1097,1441222253865246745),(1098,1819489987075645487),(1100,1085463729074946190),(1101,73148535450834849361936523),(1102,932356186829086859),(1103,8486322025257252274310),(1104,1053939081573400742),(1105,16242204843),(1106,1049465169229701254),(1111,1121530463808970936),(1114,8590680078),(1117,9187573055923462529205),(1118,113811198722191),(1119,1121523865061097589),(1120,828762948898177171),(1121,8633900484195738050732),(1122,968375087236792473),(1124,74962256293718160435437736),(1127,119860592492571),(1131,1040432681274720431),(1133,1121529363692978356),(1134,15705260147),(1135,14631010331),(1138,1085495067438088337),(1140,1396163716999208998),(1141,6125438744705404038538038238920710),(1144,13824811023),(1147,828762948831068275),(1149,10847144907794660253719),(1150,1914089222441812010),(1151,932341891634380939),(1154,26105569286),(1155,9187573055923462774873),(1157,1121529912375124149),(1158,9187564032779745624237),(1161,162181455118376),(1163,1414189110893363247),(1164,234211372563652614),(1165,532528),(1166,19194372187),(1167,70373106745392),(1168,1040432681274704047),(1172,2398310943704054120463),(1175,9150404801458388541468),(1176,96768164479022),(1178,10537345040),(1179,1966209),(1181,1121528813870317752),(1185,1085496168627544240),(1187,108203104088588605979025455),(1188,12953264156),(1191,11585672299650516713519),(1199,8117553796212875042955),(1201,1085496168560468137),(1204,75264561576132708304085172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2384040,get4 s2384040 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2384040 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea104c4571079 0x1bdc3b5424f832a 0x8043884271867a 0xce401b87d68403) (w 0xaae2148530854b 0xae14a87730055 0x14b42a7826d0af5 0x212157c2950ee6)) (q (w 0x21646b892103de 0x1a1a077c0e301dd 0x138c34342c989c2 0xb5622e888085a7) (w 0x159216bc1df11ad 0xb660f384fb0512 0x8361d1820d0759 0x79c2a5818704e5))) (q (q (w 0x4560ae811485b7 0x79c0f081e50255 0x13dc08a870d0b8a 0x984108412b8a66) (w 0x1b64354894683c3 0x1dcc009865083cb 0x7963d081e48423 0xe82173c0ad0421)) (q (w 0xae41738675094e 0x1a1c2b084130806 0x16d410e809703ca 0x1b6408e85450a26) (w 0x81c45786810422 0x77c392811104c2 0x1dcc0e981d5034a 0x79649b83870d06)))) (q (q (q (w 0x16dc22482b90665 0x1ef420984570d02 0xd24213883d0b8a 0x86433686130ab6) (w 0x27401e80510086 0x1c9449b87730d6a 0x1c9413286270422 0x794154822d0d06)) (q (w 0x7961c381df0ee6 0x442103c4a10739 0x7640eb883d0306 0x144021866d0c26) (w 0x80c0c1c7730e4a 0x5f4340426183ca 0x9ec20e8293023a 0x4420bec2110e4a))) (q (q (w 0x474148868112c6 0x984108841d02fa 0x80c13d81df0ee6 0x5f649b868303ca) (w 0x10a41d8856107f5 0x241c1c741e58026 0x103c3d782b9056e 0x3f431a42038226)) (q (w 0x132402180d50c26 0x994313809d0d86 0x1c943b982a9045a 0x84408e83870422) (w 0x189c04e820484c3 0x12f42ea8686840b 0x81404681e10956 0x44402181ed0c6a))))) (q (q (q (q (w 0x7540ec81d30c26 0x1dcc08e8261034a 0x1c94341817d070e 0x80c474408d8422) (w 0x170c116855f0b2a 0x19d432687370b8e 0x115c09a80cf088e 0x122c1f683fb038a)) (q (w 0xec40f281cb090e 0x5f63b980130852 0x23408e81830d85 0x1a0c392817d0d02) (w 0x189c04e8185070e 0x1ec433b41cb8422 0x1dcc147863501aa 0x72c0eac27b0422))) (q (q (w 0x5f4340808d0c4e 0xe1c34187250422 0x3fc30941cb830a 0x35405680f70086) (w 0xa3c29586350cea 0x72c132827b041e 0x5f4340808d0ee6 0x61434187250422)) (q (w 0x177440240f7870e 0x145c07f80fb0c26 0x3dc0c181930a92 0x1a0408e808d0396) (w 0x1a0c392821102fa 0x24dc1c381850ee6 0x210c0d2859c811b 0x162c360819107ce)))) (q (q (q (w 0x4742cd85970e1a 0x5f60f3821c81ef 0x242c36e8839056d 0x24ec3c9840e8307) (w 0x844089811d0d02 0x13d43cd87cc8323 0x13441bd82a902f2 0x1bcc2448487056e)) (q (w 0x4440e984691036 0x23441a86db0306 0x47c33c41938ee6 0x9ec14884e50c6a) (w 0x12ec0e986870552 0x10d40c182b70222 0x844046843309a2 0x1dcc0c986750956))) (q (q (w 0x1dcc0e98462823f 0x72e39887728307 0x23408f818309be 0x184c0c88874823f) (w 0x189c0d281d90142 0x133c1de81830b62 0x19d408f84d30702 0x1dcc108808d0326)) (q (w 0x17340f380ec823f 0xf0407d87ed0c6a 0x119c15a82b10422 0x12f4343808d023e) (w 0x1b0442140ed8ee6 0x8743f6855b0cda 0x47c23382b503ce 0x84408e8675011a)))))) (q (q (q (q (q (w 0x24ec34084df0826 0x3b40e5867505ce 0x12f4343867505ce 0x72c10782a903b2) (w 0x162c13340ed8ee6 0x125c2ed85d90e1a 0x2343e084f507da 0x1a020c8c6cb0676)) (q (w 0x5544518559105a 0x19b402381e70322 0x4c24284df0682 0xad42558211030a) (w 0x1a1c046811f08ce 0x76430981a5097a 0x4440e5820f0552 0x1bac20141938ee6))) (q (q (w 0x139440b82b903ce 0x133c2148681023a 0x84404681930826 0x12f4343811f056a) (w 0x12620c9c11101da 0xae41a884030eae 0x79c3438817073a 0x10a4340811d09ca)) (q (w 0x8440468413099e 0x1a1c08f82b50956 0xc003825683c3 0x6444518169105a) (w 0x19b402384e503ce 0x78424284df0682 0x184c0768193012e 0x1a1c15481a503b2)))) (q (q (q (w 0x72c08884bd041e 0x1dcc10881850026 0x47c23382b50956 0x138426040ed811a) (w 0x1ee20b4c2b5021e 0x119c0b480ed086a 0x3b63b9808d023e 0x47e07681cb09b1)) (q (w 0xf842cd855f02f9 0x72c4578681023a 0x5a61d1821101da 0x19e20bec4e10119) (w 0x5f4343816909ca 0x1440774169811a 0x8742ae85170cf2 0x3be108811d03ce))) (q (q (w 0xae407781fb0cd9 0x8742ad86c10806 0x1a0408e84e503ce 0x47c2098211115e) (w 0xb2404680ed0396 0x5a433a88350766 0x11c07b40ef811a 0x3fc33680cb0c26)) (q (w 0x19d41e087ed06aa 0x119c1d186810422 0x138427286790d0e 0x22bc08f8433056a) (w 0x1dcc04680ed0396 0x14ac04e8626808f 0x3b40e58211008e 0xef4311404781de))))) (q (q (q (q (w 0x8440778047106a 0x11e07681cb09b6 0x36c33a871d0c4d 0x136c33c8835077a) (w 0x138434384e503ce 0x844340811d01da 0xc4c148863504f6 0x1bcc154817909ea)) (q (w 0x74c04684690912 0x19e2065c773008e 0x284076c4e50c32 0x1a1c2a5855d0a2e) (w 0x474132862709c2 0x11a40e986f30d02 0x1dcc023808d0422 0x232050c0cb045a))) (q (q (w 0x19d41cf809701da 0x145c20182b90142 0x152c2ad855d0d82 0x8b426a84e10d0e) (w 0x104c340811d0196 0x74c23481830de6 0x2343b98211008e 0x3d2023c725126e)) (q (w 0x98c2d8408d8e02 0x4c39a87170216 0x11c32181cd0e4a 0x1ec15440a18ee6) (w 0x149c289821b045a 0x33c313809d01ea 0x1c940508429038a 0x67c01e819d0226)))) (q (q (q (w 0x1dcc0238643039a 0x1c1a03dc9370422 0xbca050c1190242 0x138c254867906a2) (w 0x1a1c13c81df0142 0x14940ad86f50e3e 0x5b40aa80f10992 0x121c268822d0d06)) (q (w 0x5ec37983f70d02 0x189c04e8165039a 0x1ec0bc871904ca 0x8443b980470c86) (w 0x1a8a065c725126e 0x1b0401e88150226 0x1f4c0f3855b0d6a 0x8b40b2868302c6))) (q (q (w 0x1bcc34084870826 0x189c04e81cd02f6 0x1ec0bc871904ca 0x8443b980470c86) (w 0xb4c33c40cf8e4a 0x32c07180cf01db 0x83c08840cb926e 0x72c15484db0db6)) (q (w 0x190c49b81cd0e4a 0x1c6a067c773008e 0x15ac28b880d108a 0x1ec0aa81e704e6) (w 0x11c3218773039a 0x33a077c211015a 0x147438c40cb8196 0x190c3b9817902f6))))))) (q (q (q (q (q (q (w 0x32c03d8725008e 0x1cdc2708020819f 0x190c00980cf0396 0x3de3928773008e) (w 0x9ec06a87b10c09 0x3ec05682a90c6a 0x33c07b82110396 0x1ec0aa8725126e)) (q (w 0x24da07bc7730cea 0x11c3218119839a 0x8207bc0f70ee6 0x73406781350396) (w 0x4c07b893709c2 0x1c943b980470c86 0x189c0ea81108043 0x8406583bb0dbe))) (q (q (w 0x72c154807b02aa 0x1ee3928773019e 0x9ec03d80ef0ce9 0x1dcc06781cb0552) (w 0x24dc01086870e4a 0x1dcc02386430232 0x2222023c7b30043 0x84300407b8042)) (q (w 0x33e01088308197 0x3be06786ad0cd5 0x3de071828304e9 0x50c0f3822f024d) (w 0xc041ef895e8233 0x4860f78686823f 0x13020adc4a90d0d 0x12341fd4169891a)))) (q (q (q (w 0x5f6251868682f7 0x13320c1c4a50d0d 0x8426341918042 0x72e1ae86868327) (w 0xdaa0e9c3610d0d 0x12341b741d5891a 0x78601084ee83b3 0x1a1a0f2c02109e1)) (q (w 0x7c434341ed8976 0x7c6010857683df 0x15ea0fdc48d0ef1 0x123440b42038042) (w 0x83e010851a840b 0x14ca108c0210845 0x842ff42578042 0x98e010860884c3))) (q (q (w 0x13da133c02108d5 0x8429642798042 0xb9e01088928523 0x1e5a174c48d0995) (w 0x12342ba42f1891a 0xbfe24683be85e7 0x1cba182c0210c29 0x84316430d891a)) (q (w 0xc4e246861a861f 0x159218cc48d0d2d 0x841e543238042 0xc9e01085e4864b) (w 0x151a194c021123d 0x8434d43338042 0xcfe01083ea867b 0x1ada1a5c0210d55))))) (q (q (q (q (w 0x12344b4434d8042 0x5ce2468172869f 0x11021abc0211105 0x8412a435d891a) (w 0xa9e24682a684ab 0x1b3a159c48d0565 0x123404343618042 0x5462468150810f)) (q (w 0x1ce2115c0210455 0x12341e44363891a 0x5c6010817086cf 0x1db21b5c0210be1) (w 0x843fb436f891a 0xe0e010874e86ff 0x12e21c2c0210ea1 0x8426243878042))) (q (q (w 0xe8601086fc871f 0x1bb21d8c0210895 0x22ec34343b38042 0xf0624688da877f) (w 0x4b20f9c02103e5 0x123400d412d891a 0x842a0401b8042 0xf26246889a878f)) (q (w 0x1a1a11dc0210475 0x87c34340e981d2 0xf2e010854e843f 0x183203ec02100f9) (w 0x8445a43d98042 0x156010805487bb 0x51a031c02100c5 0x840e341478042)))) (q (q (q (w 0x55e0108156838f 0x9621f0c0210bcd 0x123402942598042 0x6e60dc868680a7) (w 0x1a1a0fbc02103ed 0x2143434135826a 0x1660108058810b 0x4aa08ac0210229)) (q (w 0x5bc14f40218042 0x5be00c865e8257 0x11f405d83bb040d 0xdfa103c25d0a56) (w 0x42c3a643e5837a 0xf9e10785ee8217 0xf5c144832504ed 0x79c10140db81b6))) (q (q (w 0x9e41f788fc84ef 0x1edc45285fa864b 0xf5e0018013039a 0x872127c24f0819) (w 0x3a21f5c1e7015a 0x18da074c3bf07ee 0x76a1dfc639060a 0x79c09643ed83ce)) (q (w 0x251c32443f38c92 0xf621fac6610cc6 0xac41e143f983ce 0xfee11b84208787) (w 0xcf2200c70b0d21 0x140430586610086 0x103e0b188fe867b 0x1082208c7150519)))))) (q (q (q (q (q (w 0x106611b843b0ae6 0x85e10c88fb042d 0xbd220ec0b90011 0x76c192844502be) (w 0xc3a0afc6550ca6 0x1a120edc35306ee 0x2094133435387c2 0x109614187888847)) (q (w 0xc921f3c3e70efd 0x694194442788b2 0x10ce11683ca885f 0xf22029c0bf00a5) (w 0x2fe3ce84db0442 0x25c21ac07b0671 0xebe07183ae8873 0x6e61e487af0371))) (q (q (w 0x41a1d7c3af0c31 0x2205dc0bb0026 0xf2604183950eca 0xd2432183530cbd) (w 0x8b400983370346 0xf2405d80570442 0x88621c83c9006e 0x9842eb872d0935)) (q (w 0xd440dc822503be 0x6a0dcc1cb072a 0x1a243428681082a 0x6e08987ef09ba) (w 0x6e400d80bf02e5 0x72c0bd837b072a 0xcdc3698349068e 0xc0c05d80570442)))) (q (q (q (w 0x237c148401b8872 0x1d9400d80088177 0xe3200dc083072a 0x19d413085950f4e) (w 0xd4404b80c3000a 0x2fe438801b0106 0x30e04b83af0cf1 0x1b120dcc2ed06a2)) (q (w 0x2274110c643008e 0x25c0dc80bb01f2 0x6e00d80bf0f02 0x2fc00d83010871) (w 0x2fe0a888c88037 0xd4404b84230ce9 0x6e00d83990572 0x5c00f83d10671))) (q (q (w 0x6e600d8083018a 0xc19c82c9060d 0x6c0628017003e 0x6e41b482b503b2) (w 0xbb4061401f8106 0x3041cc80170672 0xd4400f80830036 0x241818434802f)) (q (w 0x6e603d83368187 0x25c00b80b90185 0x139400f83990106 0x7c1cc8438802f) (w 0xa940d140b987a2 0x17415288fe8187 0x6a60bd83710352 0x1740ecc2a5113d))))) (q (q (q (q (w 0x6a62c381a9027a 0x6a43a080f90175 0x25c00e80c10fba 0xad400b80830036) (w 0x7c1ca8399040a 0x174061401d8172 0x1b1407c86328177 0x2ec32182670a2e)) (q (w 0x20c04b80030182 0x7c00e80b90732 0x2200ec01b002e 0x20c00e83070fa2) (w 0xe541cc8205056a 0x7600b801f0172 0x190a041c0970371 0x145c01e86c503b2))) (q (q (w 0x2ee00182670196 0x6c4171817d109d 0x72c36980bb00ba 0x25c04186d30442) (w 0x740e580170172 0x6e00d801f0732 0x25c065803d0fad 0x6c00b80b90732)) (q (w 0x25c03d4017803e 0xda40ea82d28037 0xe5c1da86cc803b 0xb241fb815a803f) (w 0x17a40c381b480f7 0x2e6256843a8107 0x86a05dc0db0cf1 0xa4428980df0142)))) (q (q (q (w 0x194434082610406 0x44c04640a182da 0xaac44c819d007a 0x994313809d0142) (w 0x4c328822d0e62 0x7444a1408d839a 0x734009808d0e32 0x7340668942811b)) (q (w 0x5e439a40a1811a 0x4c0e689430142 0xb4c05d40a18e32 0x1bd438f87130177) (w 0x9c43b581e70a4a 0x1d2431a80c3807a 0x4c328868308ee 0x30c0cf40cd8e32))) (q (q (w 0x30c0aa834a8187 0x444147863501aa 0x734328868312c6 0x28438c827b0026) (w 0x12b407640a1819a 0x27426483a101c6 0x104c12f81130c4e 0x19442fd81111142)) (q (w 0x8b404686890026 0x2840e6810b0546 0x19441a682d28187 0x1cfc03e40cd81aa) (w 0x18d414480cd0cf2 0x1a0c061826901f6 0x1f60508013011a 0x48c28583ef05a9)))))))) (q (q (q (q (q (q (q (w 0x1f4c10e82390462 0x142429d82d303ce 0x189c30981f50082 0x19e431a80fb01fa) (w 0x32c30280df01ba 0x4c328829106c2 0x98428982670a2e 0x1a0c34282630eee)) (q (w 0x35416c80ba8083 0x27431386f10c6a 0x168428c85ef0082 0xa541338257041e) (w 0x1a0c34280130ca2 0x18a020c07d030a 0x3f407f863501aa 0xddc0ff40638026))) (q (q (w 0x209c1f383cb0652 0x2361c985be80fb 0x2863f980171109 0x68202fc05f0f21) (w 0x190437c40bb8392 0x10dc07a40c38142 0x3362bc86d50536 0x36e02580e101e5)) (q (w 0xec205dc1290175 0xa42070c43f0f32 0xa6a076c627013a 0xada07dc0f30d4a) (w 0x3c207ec2dd06b6 0x216434240f18f62 0x3c2085c65f0c26 0x2f43cf40f181c6)))) (q (q (q (w 0x195c03f869882b7 0x25c105416d8cca 0xffc168819282f3 0x91c146417d8836) (w 0x230447b41938cbe 0x6a63d68218833b 0xcc41cd805705c1 0x3943c241b18672)) (q (w 0x2841dd817281cb 0x145c0c4876a8373 0x18ec13381370696 0x50c03b41378ada) (w 0x15e428c829f0842 0x1d54494833280ef 0x4520c4c2790df6 0x2d41ce41c983ce))) (q (q (w 0xd601a813c839b 0x11e31880470ed5 0x4f614f826f031d 0x168c3db84830669) (w 0x197a0c7c13100ba 0x4c12b85790afa 0x5ec180818f0c86 0x63e166861305a6)) (q (w 0x141c02e801b05d1 0xc0400380030712 0x25c179401b85a6 0x99c0e8c51701ea) (w 0xb4c003803d00ba 0x64c31341d9831e 0x64e41a83b50d12 0x7fe04b85dd0521))))) (q (q (q (q (w 0x95c2bc8193073a 0xd6c08f801306b6 0x1e3419a87690682 0xc040c7801b0cea) (w 0xa9a00dc4e503b2 0x6b40d281130652 0x1ca43e481a30572 0xb4c0098301113a)) (q (w 0xb601680330036 0x34c00d85f9026d 0x4c212802d0c86 0x55c2728662826f) (w 0xb432181370026 0xb60698013084a 0x11e00985f9008d 0x11c33283830c75))) (q (q (w 0x15c02e864300ce 0x4c212801b007a 0xcd419d847a808f 0x19c2fc81378cc6) (w 0x1eda0c7c013084a 0x53c3f0816303ba 0x64e00987290262 0x6b6009836f03b9)) (q (w 0x44c1df80d50695 0x5540b181ad0f6e 0xfc447f41d98572 0x64c0ec80390eea) (w 0x5ec0098301113a 0x2520c9c2d309ca 0xc040c98643031e 0x139400984250036)))) (q (q (q (w 0x5ba04ac02d008e 0x63e00d86430026 0x64e18080030a0d 0xd6c1e981ff05b9) (w 0x76615b83010326 0x904098842f0f6d 0x63c358869f03b2 0x10940168047012a)) (q (w 0x42a016c0130602 0x4c40c9835b0da6 0xcd408f8017010e 0x4c180805d0d3e) (w 0x11e016801b05a6 0x47c15882bd0361 0x5c15940958602 0x2561698003012a))) (q (q (w 0x64c133803d03a1 0x2561698007012a 0x20dc19887950815 0x15c3e3418f857e) (w 0xe3c32341b1807a 0x190c03381370666 0x3e41d641378676 0x10241c584d7026e)) (q (w 0x6c419c83350572 0x7ec04383790226 0x47c1a8801703aa 0x95c2cc870d031e) (w 0x5ec0a8868504ce 0xc04003867509ca 0x25432182d30026 0x4de00d802d008e)))))) (q (q (q (q (q (w 0x13940bd81b9020d 0x25409b878500ae 0x4c180802d008e 0x192200dc01b05a6) (w 0x227a016c329069a 0xc043c280030066 0x1a22019c01b00ba 0xf5432082ff0b82)) (q (w 0xd6c08f83d3084a 0x1a7c3b4848307ae 0x58c16984e5066a 0x1e1400d8033113e) (w 0x11e02e80030602 0xc0419a806f0a29 0x1e0c0a3409580ba 0x234178804102da))) (q (q (w 0x172c04a83d306b6 0x11c12b820f0af2 0xcec34f889d0006 0x1e1416984e5066a) (w 0x17418080330036 0xaa42084033834a 0x1a7c1ad811f0526 0x4ec0868149061a)) (q (w 0x20642fd82570af2 0x227c0b1889d0f6e 0xb4c27280330006 0x6c02e83010f0a) (w 0x10840de8820808f 0xa0c12b85790652 0x95c2bc816d054e 0xc3402386d30082)))) (q (q (q (w 0x20640a4810d0bf6 0xcc3db81130276 0xb4c272889f02c6 0xcd444e82b90006) (w 0x6c02e83010f0a 0x195419586488067 0x109401640478cae 0x6c16980e701a6)) (q (w 0x139402087c9034a 0x145400e83d2805b 0x23619a80070e82 0xb4019830100ba) (w 0x4362728040812b 0x4de3db88190bf5 0x157c14d88e90c91 0x2b4328413b8af2))) (q (q (w 0x19d42cd81498722 0x8b406883e282a3 0xde41b181510276 0x47c0488351002e) (w 0x93c206803b0226 0x44409b81a50906 0x6c33a889d0572 0x1da427282d302f6)) (q (w 0x141c05d8023066a 0x434001869f0066 0x174180802d059a 0x8c0e1840e8047) (w 0x58c0bf80388047 0xe43ba806a8077 0x18f2035c05d0076 0x10c43b340918c82))))) (q (q (q (q (w 0x1ac0ca840d029e 0xc28383350076 0xc04169817b0066 0x43402e802d09ca) (w 0x8341d9403b8046 0x1ae33a80f90c9a 0x40c047806d01a1 0x197c1e5822d018a)) (q (w 0x1b4c048806b084a 0x206408683350572 0x1efc094889d0036 0xcc28380070f6e) (w 0xb401d819f0006 0x8c04a805d0602 0xb6180808c8047 0x10040a340338712))) (q (q (w 0x11c2a6833d05e2 0x145419d874107a6 0x15e4386869f066a 0x19d43c282d304ae) (w 0x139400d83010066 0xce011864300ce 0xc0434f83df0209 0x198c03f86948077)) (q (w 0x2e430e40478caa 0x83c32f85e304aa 0x54c08380d1045a 0x64c20683630826) (w 0xf4c00b837d06b6 0x24401a817b0076 0xcc19a876905a6 0x190c00d83010006)))) (q (q (q (w 0xc62019c4e50046 0x6d434c403b836a 0xc4c30e403b8076 0xfb41e3403b8076) (w 0xe40aa803b092a 0xbc418d870d0bae 0x1da415b825704c2 0x190c3c2835b0a9a)) (q (w 0x1a7c19a84e50046 0xd4400d82d30602 0x8b405c86888073 0x108c2f1864d0062) (w 0xdf433a8351041e 0x24420683630826 0x740c98963006a 0xc00b8039005a))) (q (q (w 0xcd40198023000e 0xce415c84e502f6 0x6c16983010d3e 0x184c021880c803b) (w 0x19d413385170ca2 0x47c18b81ff01fa 0x8c321801d07a6 0x6c180869f066a)) (q (w 0x12d41ab8634803b 0x47c1ea820f0bde 0x74166830107a6 0x52433a402d89ca) (w 0x1b4c133835b0b32 0xc0419c83350572 0xb41a8801d0036 0x1a2a00ec3010d3e))))))) (q (q (q (q (q (q (w 0x57c17a811d0892 0x61c008850f0b12 0x1d54201868a805b 0x32c0798073005a) (w 0x9842da82670a2e 0x1c3430382630eee 0x20c2d4402d84ae 0xb2018c0570362)) (q (w 0xadc22b84130612 0x1e34244848b0572 0x69401887690582 0xdc412b870d0c0e) (w 0xc841ad84e502f6 0x6c0128003078a 0x7401e80230c86 0xe72012c30105a6))) (q (q (w 0x694018831d050e 0x95c28b870d0c0e 0x13941e980c304ce 0x190c00d8301004a) (w 0x9600e803d0046 0x99c28b880d0ca1 0x9433a801d007a 0xfe430b401d8036)) (q (w 0x145c07988050c7e 0x6c169864304ce 0x8c272801d01a6 0x39c069836c804b) (w 0x6c00e82570a32 0x6e011864309ca 0xd3414080ff0cc5 0x2741fc86390c52)))) (q (q (q (w 0x9416982910036 0x8c32180e701a6 0x1dea00dc01d09ca 0x5c412b401d8262) (w 0x9607180ee8047 0xa6139802904e9 0xb619182150521 0x195a018c15d0cc5)) (q (w 0xd9c2d8403383ce 0x8041a140358852 0x1dbc37783fa8073 0x15e39386428077) (w 0x186402785090161 0x190a033c0db0dc6 0x2d420e406b819e 0x82c00f80a080db))) (q (q (w 0x1ce3ae8642803f 0x6840d1814d02ed 0x2360dd850a8107 0x190a03dc1ed00f5) (w 0x6cc011408f80b6 0x1d0c163888c8047 0x2b41b040038006 0xf4032821c8123)) (q (w 0x19612b80cb0abe 0xb9204ac1c30c85 0x160c17385110486 0x113c291830b0ae2) (w 0x2c604f83af0c32 0x9fc2b8812b01e1 0x197c30c80b10a46 0xa0c015409f813e))))) (q (q (q (q (w 0x2c6141832c8057 0x14f205ac1010c85 0x30e09180bb8a1a 0x462062c0e30cf1) (w 0x1ae42a540db852e 0xb92073c4130322 0x83c2b8891b01b6 0x15ba06dc2630dea)) (q (w 0x99c28b8651018a 0x20c1a140f18cea 0x1f6141807c81f3 0x195a07ec6850d06) (w 0x1f6324865500fa 0x1da07fc913042d 0xa2c4484077834e 0x4c401c80f88203))) (q (q (w 0x3cc04b803d0073 0x3e613385170522 0x1fc328410381c6 0x43632f81058d12) (w 0x466321805107b9 0x15e407180f90219 0x43633c811904ae 0x19a432c82830edd)) (q (w 0x47e04b822a8233 0x2dc07b822d05ad 0x47c30c85250dea 0x5e208fc0e30506) (w 0xbdc3f34123807a 0x82c33a836b014a 0x25c01e8049009a 0x99c1b083dd0b42)))) (q (q (q (w 0x3bc321404981c6 0x43432d88cf01f2 0x40c0248642814b 0x2374052810d087e) (w 0x19cc03f864a814b 0x48c1ee407f8cb6 0x1fc077c0f106c2 0x43405282570af2)) (q (w 0x1ab408f864280ff 0x7ac2578550814b 0x47e052865a81e3 0xa0c08f881d0795) (w 0x1ca2086c10d0cb6 0x2c004805d054a 0x47e052865e80bb 0x1c841a8806d0f89))) (q (q (w 0xf0c17e82ed007a 0x2843ea86f9066e 0x25c05b406d8586 0xee40e583e30f8a) (w 0xb2403683410ed2 0x43403f865f0142 0x2b405b406d823e 0x197c3448651046e)) (q (w 0x1b6036811f0cea 0x176161821f00b9 0x39a036c06d0cf1 0x116c42783a30226) (w 0x8dc02c407f8142 0x40c03540b78c9e 0x3e4321406b81c6 0x40c32140e7819e)))))) (q (q (q (q (q (w 0x142a012c679004a 0x6ec07541038146 0x2a41ee85010096 0x79c01d81a904fe) (w 0x194438a86890d0a 0x9403680e30cda 0x2c433e40258cf2 0xe201dc2570af2)) (q (w 0x15c401e8523123a 0x3ee071829b01f6 0x8fc13f815d0f1d 0x154c17581b30092) (w 0x3e42bc870d0c86 0x84c19083fd04ae 0x1b4344868501c6 0x1b401d4049804a))) (q (q (w 0x3bc01240498092 0x7a012c6790092 0x197a024c3dd007a 0x1b43424025804a) (w 0xe601c864281df 0x1ae33c806b0cd9 0x28c13f827d0119 0x1c5432883cb06fe)) (q (w 0x1ac1ee83610096 0x19fa046c66d01de 0x1ae035808d016e 0xee03680a50075) (w 0x7c07280070181 0xe02d80030416 0x187a003c0250591 0xf94309401f8092)))) (q (q (q (w 0x7c1f086430006 0x24432840038586 0x1ac07780030cea 0x197c33c80070076) (w 0x2414080891a8007 0x11940f04007809a 0xa0c256828b0b82 0x1c09e81ab034e)) (q (w 0x17bc12b870d0af2 0x3fa00fc0cf041e 0x9613f827d0376 0x32c0db81bb10d9) (w 0x144011403b8542 0x13627280028093 0x248432185c1129d 0xf2c28c81a5045a))) (q (q (w 0x13421282570652 0x170408c405b87aa 0xf2c28c892f01aa 0xf5402d842504ae) (w 0x1a0c478875480b7 0x44c32182570e1a 0x5ec21588230b46 0x83c2b8810480d7)) (q (w 0x1ae026806b00db 0x1a12046c0190c85 0x17bc34186891026 0x16c1ef806b041e) (w 0x16e1ea804d0006 0x1d72035c399010d 0x49201bc729006e 0x1b9c09f80110176))))) (q (q (q (q (w 0xcfc3aa80df01ba 0xff400f80e700a2 0x7e12b870d0426 0x624008c0110195) (w 0x22440f48007120a 0x246c14585f50696 0x7c337815d0506 0xda003c20f0ae2)) (q (w 0x19b41e982ed01ae 0x4c406982b900d6 0x1c32180f90fca 0x16c0bd84710d12) (w 0x134133858d0006 0x1f9438482ca803f 0x1c05c8643045a 0x7c3f184130d12))) (q (q (w 0x5ec238820f0bc6 0x203c4154007809a 0x5ec00385c90856 0x8a003c06d009a) (w 0x2fc321868511e2 0x7e003804d02f6 0x8e32c80790d31 0x14e448280cf042d)) (q (w 0x9f4054813f0a16 0xfec157854b04fe 0x195c03480330a02 0x144c10785710ce2) (w 0x941fd403384c2 0x1c5428f850103ce 0x144c01180330ca2 0x7c10782610ae2)))) (q (q (q (w 0x1e02683fd000e 0x7e38a80ad04ed 0x92a003c0070cbd 0xc9c0d381e30532) (w 0x8b40a189210c86 0xa0c48d82e5034a 0x56c33a820f0ae2 0x84c433800900e2)) (q (w 0x1a54001801b02f6 0x1e7c0044023809a 0x6bc10e8133012e 0x213c22d842d0226) (w 0x9ca012c6590036 0x8cc075827f02b2 0x20342d580df001e 0x9433a83eb0ade))) (q (q (w 0x79c28b85130a32 0x1964133826104ae 0x5ec00186950046 0x56c0044023809a) (w 0x842012c8670036 0x16ec06a83db055a 0x14bc1c285a5074a 0x78412283110212)) (q (w 0xb9414585c10476 0x240388283095a 0x219c01286750d06 0x6c0bd83c507fa) (w 0x95c2bc84710006 0x8c10785ef0bc6 0x1fa012c04d000e 0x1942019c651046e))))))))) (q (q (q (q (q (q (q (w 0x940198675003e 0x1c026817b0046 0x7c05f808c803f 0x16aa011c04d02f6) (w 0x8c328871503ce 0x5cc33a82610a26 0x1c026817b003e 0x4c40ce8008800f)) (q (w 0x1e003865e803f 0x354140802d0f69 0xb4a011c20f0ae2 0x3d2001c003000e) (w 0x9140ba40078152 0x246c14581e503c2 0x1a24256828305ca 0x10fc10785710bde))) (q (q (w 0x231433a402588e2 0x49c1d4862703be 0xdd4116823f048e 0x19442f185190376) (w 0x95c48d85c10796 0xa0c1f48419041e 0x64256862f082a 0x9434486810d0a)) (q (w 0x111a00cc003087e 0x1afa012c15908be 0x8ec0a1881f06e6 0xf2c2e0828b02fa) (w 0x178c2f785b50eee 0xa0c48d830f0ae2 0x12b4107826110ae 0x1cb434186890d02)))) (q (q (q (w 0x3ca001c0030032 0x2640fb850d007e 0x142c0df81f50136 0x660a1823d0212) (w 0xc8c03a81e30709 0xc32f40338522 0xde05682ae8007 0x12c0dd81b701d5)) (q (w 0x8b40f9403f8542 0x14602f86428097 0xb4a005c00b0c85 0xc164405b8006) (w 0x12e02583ca8007 0x20202fc283018a 0x193a034c18d01c6 0x9c006800100ce))) (q (q (w 0x3cc0ab802d00ea 0x4bc14883230696 0xb941f180c700d2 0x99c28b83890506) (w 0xc1078571008e 0x15bc328400180be 0x145c000867500d2 0x17c10782670ae2)) (q (w 0x712000c65f00b6 0x162001c2b7039e 0x13c003400d845a 0x9e1298762800f) (w 0x13e06f80dd022d 0x8c02289350c69 0x19e4328805507ba 0xd2022c05f0cda))))) (q (q (q (q (w 0x148417281a5045a 0x66201ac20f0ae2 0x96c1ae4055876e 0x1d540f1804e80b3) (w 0x16f42028228809f 0x145c06580ab012e 0x16e13085b504ce 0x77c1368433044d)) (q (w 0x25c18f83510936 0x99c28b80cb01e6 0x1a12033c2610bae 0x83c2b880350162) (w 0x81c31340698002 0x6623881850032 0x190c478804f122d 0x1cb401980250032))) (q (q (w 0xb940a184e50d06 0x83c2b882831236 0x146438682670a2e 0x66a00cc68104ae) (w 0x8b40aa84ab08da 0xb9421381e1034a 0xf425a82831236 0x1394341872d00ce)) (q (w 0x1a14024864300a6 0x15c433680450032 0x215c3bb820f0bde 0x6600080690d02) (w 0x37c182818b00b5 0x139402586830e5a 0x50c23886810986 0xa0c48d82e5045a)))) (q (q (q (w 0x19d415d820f0ae2 0x15fa019c6810cda 0xffc17781db082e 0x1a0c39682490efe) (w 0xa0c02580d509ca 0x19d415d80330d0a 0x215c2da87770032 0x1a0410785ef04c2)) (q (w 0x402283c500d2 0x6602282d30cda 0x14aa019c15d0be9 0x223c07940498956) (w 0x99c28b8007007e 0xfe1698044800f 0x37410e81410185 0x190a022c1e70fa6))) (q (q (w 0x1602025c0410392 0x1394062404f83da 0x16e031861280a7 0x18e0f18285064d) (w 0x1d40fc80f101e5 0xf640ab82910a2e 0x12c341406784ce 0x12e02980130ca2)) (q (w 0xc8c07682891291 0x4c32881e70096 0x4c16980c48027 0x145c402805a8097) (w 0x12c02082670c86 0x732009c0130592 0x59c321404186ca 0x14e0b286428097)))))) (q (q (q (q (q (w 0x190a02dc18500c1 0x58c32140618262 0x1ae0c2813880d3 0x190a036c6b10c85) (w 0xb7c32140758e52 0x1fe0cb864280f3 0x190a040c0890c85 0xf3432140878ec2)) (q (w 0x23638886428113 0x190a048c7170c85 0x235c32140999186 0x28e0a586428137) (w 0x190a052c2230c85 0x103c3214085810a 0x2ae06686428153 0x190a058c1ad0c85))) (q (q (w 0x20c321401d803a 0x19603286428107 0x190a05bc8bd0c85 0x7c321405980b2) (w 0x17602e8642803f 0x205cc0fb0c85 0x2bc47540018026 0x9ac08e821d014e)) (q (w 0x15bc00789188177 0x22fa05fc80d07d6 0xd4420183c70826 0x25c1cf839d0572) (w 0x16d412b855f043a 0x36a060c3bb04c2 0x4c32f40c3887e 0xa4081821c818b)))) (q (q (q (w 0x4740d381ab045e 0x5448d82e50506 0x15c40f380c309ca 0x95c28c855f041e) (w 0x8cc05d40c3818a 0xca41bf86d903fa 0x2ee12b855f0e1a 0x1222061c0c30591)) (q (w 0x119c1a082fb00fe 0x13c41984de80ff 0x4fc07f404f877a 0xdfc2a5827f04fa) (w 0x79c12b855f0796 0x146416d829a818f 0x32e14185790abe 0x136009804d0185))) (q (q (w 0x10fc00980db0cbd 0x334009816e819b 0x33e3568678819b 0x34e00980350cbd) (w 0xb24066804d0186 0x5c41a839a809b 0x5e02882c50146 0x189a020c3bb0081)) (q (w 0x274032402b8056 0x24020802b0c42 0x134009801703ce 0x142a00bc01b0002) (w 0x16ac48284b30282 0xfcc012856f07d6 0x1b5410986630f32 0x98c3bb82570abe))))) (q (q (q (q (w 0xfbc012402b83ce 0x15bc06f804501d6 0x157c36a80ad101a 0xa74131877704ae) (w 0xac06d891b0bea 0x95c2af820f0ae2 0x2bc032402b83ce 0x5c33a81e70056)) (q (w 0x5e02680130036 0x126c17783730f95 0x1cb41248407000e 0x8c25a86850cda) (w 0x79c1e282630eee 0x197c02682610bae 0x5c32f80db0026 0x3dc33c40078026))) (q (q (w 0x1c12b8519018a 0x11cc3ad400783ce 0x198c3cc83f50e16 0x5e10986610cca) (w 0x47438582970a95 0x5a011c1e7064e 0x16d412b870d0026 0x134131877704c2)) (q (w 0x1a3c3494017800e 0xae00b8007009a 0xac019c1e70065 0x112003c007002e) (w 0x20342b780df001e 0x3e33a83eb015a 0x40a00bc3cf0141 0xa0c01d81b70052)))) (q (q (q (w 0x1464342866d04b2 0x8bc11b81e704ae 0x5c007402b8466 0x157c36a82130056) (w 0xff406380db04ae 0x198a003c007018a 0x1c00986650042 0x454349400f809a)) (q (w 0x1c00781e70d1e 0x130c02680fd009a 0xa2003c0c50002 0x29c05d8505052e) (w 0x7040608675015e 0x474011821d0c52 0x95c28c855f0e1a 0x3e11a822d03ce))) (q (q (w 0x5e33484ad0259 0x27433a80d90c41 0x79c3e985ab012e 0xa4406e83588043) (w 0x42404e83870b22 0x840a2824d017e 0x12cc012849b06a2 0x4b433087990962)) (q (w 0x95c2af86d50cc6 0x130c13187770b6a 0x8613085d703ce 0x6940aa85850121) (w 0x1d6a011c91b0bea 0x4b43cc832709d6 0x79c13187770cc6 0x1a2c00780ca804b))))))) (q (q (q (q (q (q (w 0x79c0108016801f 0x200bc04d0026 0x5c00382130046 0x11a00bc04d03ce) (w 0x4c0128033001e 0x95c10785710426 0x2432007c017009a 0x1243ec4017812a)) (q (w 0x122422b831503c2 0x8602782b10682 0x17bc01082d302c1 0x4c01f822d041e) (w 0x246c0d2800f000e 0xb94141802d01c6 0x314000820f0ae2 0x1da43918864801f))) (q (q (w 0x3c06980068043 0xdc33a40238002 0x1c1bf81a5026a 0x8c0628001001e) (w 0x21240f68002804b 0x94116893b115e 0x3c0038001009a 0x1944001c023018a)) (q (w 0x139402f865e800f 0x42a007c013000e 0x32441a82f900da 0x14009801b0012) (w 0x3c46e80070002 0x96047810a8047 0xa633187990f75 0x155c0b5810f069d)))) (q (q (q (w 0x246c17281a5045a 0x1a14014820f0ae2 0x98c3bb80130036 0x1428382ed11ba) (w 0x8c000800f000e 0xb24007c013004a 0x9605480988047 0x130c01180fd0189)) (q (w 0x7a007c001001e 0x24c4025817704a6 0x8e030805900ea 0x242b180bd108d) (w 0x18400280a508b6 0x7c405c84be8053 0x4440298803034a 0x139401e824100c2))) (q (q (w 0x97412980290cea 0x8c049801f045a 0x3c0038059000a 0x1bc05840238002) (w 0x1cc4988069005e 0x7a014c06100ea 0x8c0148093001a 0x3c00380050482)) (q (w 0x130c03e400d8002 0x400682c90026 0x60c043401f8006 0x97404d81210222) (w 0x1d403980690f02 0xb24169805d0072 0x34007801f00c2 0x2ac12b40238002))))) (q (q (q (q (w 0x26c046822d012e 0x90401180b703de 0x3c00f8061001a 0x20d442982b6801b) (w 0xd7c15b400f80aa 0xada00fc055106a 0xd1426c84df0702 0x141c229844d00f2)) (q (w 0x140448253001e 0x7c004400f80fe 0x1c0068093000a 0x54c04580d08047) (w 0x94405983c102d2 0xa612e83bd109a 0x1c0c1d583a7013d 0xa433a862706aa))) (q (q (w 0x4c00486790046 0xf4272807f000a 0x1640078093011e 0x3e00680070002) (w 0xd24011c029020d 0x4c00f82cf066e 0x237400d80090902 0x3c005800d0002)) (q (w 0xd044054029800e 0x3400788dd0052 0x6c00580088053 0xae003800f11ba) (w 0x442011c0130045 0xd040108017004e 0x23c0158023056a 0x237402c800b0052)))) (q (q (q (w 0x1c0068001001e 0x44404a80248017 0x1ea007c00d0102 0x2d4088402183a6) (w 0x7bc0108769002e 0x2416482d301d2 0xb2416980e9001e 0x340058001000a)) (q (w 0x2543d5400b800e 0x1642c7811102f6 0x1840068001003a 0x602007c0070016) (w 0x107c02b8083065e 0x2140008429003a 0x1c0058061001e 0x4c018400b801a))) (q (q (w 0x3e347800a801b 0x4c331846100cd 0x1a1200bc00b0006 0x2a007c0c5001e) (w 0x7627280c5019e 0x8b40eb806b0339 0x240e382e50c2e 0x1c00280130cc6)) (q (w 0x83c2b8801b001e 0x141a010c0010016 0xd241a0805b003e 0xf408d401f800a) (w 0x115c00f84ff0912 0x384004832505da 0x6c00286610f32 0x9842da82570e1a)))))) (q (q (q (w 0x12bc0088904803f 0x22540c4889102ae 0x1c4031891b0506 0x840ae801f0012) (w 0x3c00380050026 0x6c005801d0002 0x6941048610800b 0x246c356857d064a)) (q (w 0x15c4341815d002a 0x14062800f041e 0x182a002c00b003a 0xccc02181a511ca) (w 0x4c331800d0eaa 0xd412b870d0016 0x10a40bd858f0226 0x3c002801d0002))) (q (w 0xa0c03b891a8003 0x5c12b868302ba 0x400e82d30006 0x6432840018016) (w 0x31400080030026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h29 h31 h48 h55 h59 h62 h79 h80 h112 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2384040 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1316 82),(R (R Z2616 u55 55) u59 59),Z3884⟩,⟨(R u65 Z446 65),(R u29 Z1503 29),Z2901,(R (R Z4135 u48 48) u112 112)⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),Z1893,(R u63 Z3271 63),(R (R u80 (R Z825 u79 79) 80) u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2157 98),Z3639,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1375,Z2665,Z3925⟩,⟨Z522,(R (R Z1631 u16 16) u31 31),Z2948,Z522⟩,⟨Z937,Z1958,Z3452,Z937⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3739,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z305 15),Z1410,Z2710,Z4019⟩,⟨(R Z559 u79 79),Z1780,(R (R Z3016 u114 114) u126 126),(R Z559 u79 79)⟩,⟨(R u18 Z972 18),Z2040,Z3536,(R u18 Z972 18)⟩,⟨Z1210,(R Z2271 u112 112),Z3803,Z1210⟩⟩,⟨⟨(R Z347 u79 79),Z1433,(R u62 Z2767 62),Z4073⟩,⟨(R u15 Z633 15),(R u98 Z1836 98),(R u127 (R u125 Z3161 125) 127),(R u15 Z633 15)⟩,⟨(R Z1046 u17 17),Z2100,Z3582,(R Z1046 u17 17)⟩,⟨(R u29 Z1236 29),(R u63 Z2394 63),Z3854,(R u29 Z1236 29)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1325 82),Z2630,Z3901⟩,⟨Z459,(R u62 (R u29 Z1510 29) 62),(R (R Z2909 u119 119) u128 128),(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1905,Z3319,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1132,Z2170,Z3670,Z1132⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1392 u95 95) u123 123),Z2678,Z3935⟩,⟨(R u15 Z529 15),(R (R Z1654 u95 95) u128 128),(R Z2962 u123 123),(R u15 Z529 15)⟩,⟨Z950,(R Z1984 u55 55),Z3464,Z950⟩,⟨Z1186,Z2231,Z3756,Z1186⟩⟩,⟨⟨(R u15 Z314 15),Z1414,(R (R Z2724 u55 55) u61 61),Z4035⟩,⟨(R u80 Z592 80),Z1792,(R Z3093 u59 59),(R u80 Z592 80)⟩,⟨(R u82 Z998 82),Z2047,Z3542,(R u82 Z998 82)⟩,⟨Z1215,(R Z2299 u61 61),Z3813,Z1215⟩⟩,⟨⟨(R u80 Z388 80),Z1444,Z2783,Z4077⟩,⟨(R Z694 u16 16),(R u98 Z1841 98),(R u62 Z3192 62),(R Z694 u16 16)⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z2112 u97 97),Z3594,(R (R Z1070 u81 81) u93 93)⟩,⟨(R u29 Z1254 29),(R u63 (R u15 Z2401 15) 63),Z3864,(R u29 Z1254 29)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1337,(R (R Z2646 u119 119) u123 123),Z3908⟩,⟨Z504,Z1540,Z2921,Z4156⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),Z3328,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2196 u59 59),Z3704,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z233 65),Z1397,Z2682,Z3946⟩,⟨Z536,(R u98 Z1735 98),(R u62 Z2971 62),Z536⟩,⟨Z961,(R (R Z2005 u111 111) u119 119),Z3489,Z961⟩,⟨Z1190,Z2243,Z3784,Z1190⟩⟩,⟨⟨(R u15 Z320 15),Z1423,(R u125 Z2744 125),(R (R Z4041 u48 48) u112 112)⟩,⟨Z615,(R u34 Z1801 34),Z3112,Z615⟩,⟨(R u82 Z1011 82),Z2064,Z3560,(R u82 Z1011 82)⟩,⟨Z1222,(R u125 Z2319 125),Z3832,Z1222⟩⟩,⟨⟨Z406,(R u29 Z1464 29),Z2859,Z4110⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z1866,(R u62 (R Z3200 u61 61) 62),(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u18 Z1081 18),Z2117,Z3614,(R u18 Z1081 18)⟩,⟨Z1277,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3874,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1364 u31 31) u59 59),Z2654,Z3914⟩,⟨(R u15 Z513 15),Z1624,(R (R Z2935 u59 59) u61 61),Z4163⟩,⟨Z926,(R u98 Z1943 98),Z3339,Z926⟩,⟨Z1161,Z2211,Z3722,Z1161⟩⟩,⟨⟨Z244,Z1402,(R Z2696 u114 114),Z3956⟩,⟨Z547,Z1746,(R Z2989 u50 50),Z547⟩,⟨(R Z966 u81 81),(R (R Z2010 u111 111) u119 119),Z3498,(R Z966 u81 81)⟩,⟨Z1199,Z2258,Z3792,Z1199⟩⟩,⟨⟨Z333,Z1427,(R u62 Z2755 62),Z4048⟩,⟨(R u29 Z624 29),(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),(R u29 Z624 29)⟩,⟨(R u29 Z1032 29),(R Z2086 u33 33),Z3575,(R u29 Z1032 29)⟩,⟨Z1228,(R u62 Z2348 62),Z3839,Z1228⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2881 u55 55),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u80 Z814 80),Z1880,(R u63 (R u62 Z3265 62) 63),(R u80 Z814 80)⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3619,(R u82 Z1107 82)⟩,⟨(R u18 Z1293 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3880,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),(R (R Z2619 u55 55) u59 59),Z3885⟩,⟨(R u65 Z447 65),(R u62 (R u29 Z1504 29) 62),Z2904,(R (R Z4136 u48 48) u112 112)⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),Z1894,(R u63 Z3273 63),(R (R u80 (R Z826 u79 79) 80) u112 112)⟩,⟨(R u82 Z1120 82),(R u98 Z2160 98),Z3641,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1381,(R Z2670 u50 50),Z3929⟩,⟨(R u15 Z524 15),(R u80 Z1644 80),(R u125 Z2955 125),(R u15 Z524 15)⟩,⟨(R Z940 u17 17),(R Z1979 u55 55),Z3460,(R Z940 u17 17)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2223,Z3745,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),Z1411,Z2719,(R (R Z4025 u48 48) u112 112)⟩,⟨(R Z560 u79 79),Z1789,Z3071,(R Z560 u79 79)⟩,⟨(R u18 Z981 18),Z2041,Z3538,(R u18 Z981 18)⟩,⟨Z1212,(R Z2275 u112 112),Z3805,Z1212⟩⟩,⟨⟨(R Z348 u79 79),Z1438,(R u62 Z2768 62),Z4074⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z1837 98),(R u127 (R u125 Z3162 125) 127),(R u29 (R u15 Z634 15) 29)⟩,⟨Z1052,Z2102,Z3589,Z1052⟩,⟨(R u29 Z1242 29),(R u63 Z2396 63),Z3858,(R u29 Z1242 29)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1328 82),(R (R Z2641 u119 119) u123 123),Z3903⟩,⟨Z489,(R u62 Z1513 62),(R (R Z2910 u119 119) u128 128),Z4153⟩,⟨(R u82 Z906 82),(R u34 Z1910 34),Z3321,(R u82 Z906 82)⟩,⟨Z1135,(R Z2191 u59 59),Z3684,Z1135⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1393 u95 95) u123 123),Z2679,Z3936⟩,⟨(R u15 Z530 15),(R u34 Z1719 34),Z2965,(R u15 Z530 15)⟩,⟨Z951,Z1985,Z3465,Z951⟩,⟨Z1187,Z2232,Z3763,Z1187⟩⟩,⟨⟨(R u15 Z315 15),Z1418,(R (R Z2726 u55 55) u61 61),Z4038⟩,⟨Z594,(R Z1794 u97 97),(R Z3094 u59 59),Z594⟩,⟨(R u82 Z1000 82),Z2053,Z3543,(R u82 Z1000 82)⟩,⟨Z1216,(R Z2300 u61 61),Z3826,Z1216⟩⟩,⟨⟨Z395,(R u29 Z1452 29),Z2795,Z4104⟩,⟨(R u15 Z735 15),Z1850,(R u62 Z3195 62),(R u15 Z735 15)⟩,⟨(R (R Z1074 u81 81) u93 93),(R Z2114 u97 97),Z3595,(R (R Z1074 u81 81) u93 93)⟩,⟨(R Z1259 u17 17),(R u63 (R u15 Z2402 15) 63),Z3866,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1341,Z2647,(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z506 u66 66),(R (R Z1551 u93 93) u126 126),Z2922,Z4158⟩,⟨Z917,(R u98 Z1932 98),Z3333,Z917⟩,⟨(R (R Z1155 u31 31) u55 55),Z2198,Z3706,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1399,Z2690,Z3951⟩,⟨Z541,(R u98 Z1736 98),(R u62 Z2972 62),Z541⟩,⟨Z962,(R Z2006 u111 111),Z3491,Z962⟩,⟨Z1191,Z2252,Z3786,Z1191⟩⟩,⟨⟨Z323,Z1424,(R u125 Z2746 125),Z4044⟩,⟨Z618,(R u34 Z1802 34),Z3113,Z618⟩,⟨(R u82 Z1012 82),Z2067,Z3561,(R u82 Z1012 82)⟩,⟨Z1223,(R Z2324 u111 111),Z3833,Z1223⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2872,Z4112⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),Z1872,(R u62 (R Z3201 u61 61) 62),(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u18 Z1087 18),(R u34 Z2122 34),Z3616,(R u18 Z1087 18)⟩,⟨(R (R Z1286 u81 81) u93 93),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3875,(R (R Z1286 u81 81) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1366 u31 31) u59 59),Z2655,Z3915⟩,⟨(R u15 Z517 15),(R Z1628 u31 31),(R (R Z2938 u59 59) u61 61),Z4165⟩,⟨Z934,(R u98 Z1944 98),Z3341,Z934⟩,⟨(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3724,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z299 u66 66),Z1404,(R Z2697 u114 114),Z3957⟩,⟨Z548,Z1763,Z2994,Z548⟩,⟨(R Z967 u81 81),Z2011,Z3500,(R Z967 u81 81)⟩,⟨Z1200,Z2259,Z3794,Z1200⟩⟩,⟨⟨Z336,Z1429,Z2756,Z4067⟩,⟨(R u29 Z628 29),(R u98 Z1826 98),(R (R Z3120 u123 123) u128 128),(R u29 Z628 29)⟩,⟨(R u29 Z1037 29),Z2091,Z3577,(R u29 Z1037 29)⟩,⟨Z1231,(R Z2351 u48 48),Z3841,Z1231⟩⟩,⟨⟨(R u1 Z426 1),Z1500,(R Z2883 u55 55),Z4127⟩,⟨(R u80 Z815 80),Z1881,(R u63 (R u62 Z3266 62) 63),(R u80 Z815 80)⟩,⟨(R u82 Z1109 82),(R u98 Z2151 98),Z3620,(R u82 Z1109 82)⟩,⟨(R u18 Z1297 18),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3881,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1322 82),(R (R Z2620 u55 55) u59 59),Z3886⟩,⟨(R u65 Z449 65),(R u62 (R u29 Z1507 29) 62),(R (R Z2906 u119 119) u128 128),(R (R Z4137 u48 48) u112 112)⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R Z1900 u97 97),Z3317,(R (R u80 (R Z827 u79 79) 80) u112 112)⟩,⟨Z1129,(R u98 Z2163 98),Z3661,Z1129⟩⟩,⟨⟨Z194,(R (R Z1389 u95 95) u123 123),(R Z2671 u50 50),Z3930⟩,⟨(R u15 Z525 15),(R u80 Z1646 80),(R u125 Z2956 125),(R u15 Z525 15)⟩,⟨(R Z941 u17 17),(R Z1982 u55 55),Z3462,(R Z941 u17 17)⟩,⟨Z1182,Z2226,Z3747,Z1182⟩⟩,⟨⟨(R u15 Z309 15),Z1412,(R (R Z2721 u55 55) u61 61),Z4030⟩,⟨(R Z564 u79 79),Z1790,Z3091,(R Z564 u79 79)⟩,⟨(R u18 Z985 18),Z2043,Z3539,(R u18 Z985 18)⟩,⟨Z1213,Z2276,Z3806,Z1213⟩⟩,⟨⟨Z363,Z1439,(R Z2776 u50 50),Z4075⟩,⟨Z651,(R u98 Z1838 98),(R u127 (R u125 Z3164 125) 127),Z651⟩,⟨Z1053,Z2103,Z3591,Z1053⟩,⟨(R u29 Z1247 29),(R u63 (R u15 Z2398 15) 63),Z3860,(R u29 Z1247 29)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1329 82),(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨Z497,(R u62 Z1516 62),Z2912,Z4154⟩,⟨(R u82 Z907 82),(R u34 Z1911 34),Z3325,(R u82 Z907 82)⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z2193 u59 59),Z3686,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z231 65),Z1394,Z2680,Z3938⟩,⟨(R u15 Z531 15),(R u34 Z1720 34),(R u62 Z2966 62),(R u15 Z531 15)⟩,⟨Z952,Z1988,Z3467,Z952⟩,⟨Z1188,Z2233,Z3765,Z1188⟩⟩,⟨⟨(R u15 Z317 15),Z1420,(R u125 Z2734 125),Z4039⟩,⟨(R u80 Z596 80),(R Z1795 u97 97),(R Z3096 u59 59),(R u80 Z596 80)⟩,⟨(R u82 Z1007 82),(R Z2059 u112 112),Z3546,(R u82 Z1007 82)⟩,⟨Z1217,(R Z2302 u61 61),Z3829,Z1217⟩⟩,⟨⟨(R u80 Z397 80),(R u29 Z1453 29),(R (R Z2804 u114 114) u126 126),(R (R Z4105 u48 48) u112 112)⟩,⟨(R (R (R u15 Z745 15) u16 16) u31 31),Z1852,(R u62 (R Z3198 u61 61) 62),(R (R (R u15 Z745 15) u16 16) u31 31)⟩,⟨Z1076,(R Z2115 u97 97),Z3596,Z1076⟩,⟨Z1264,Z2488,Z3868,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1344,Z2652,Z3912⟩,⟨(R Z510 u66 66),Z1606,(R (R Z2933 u59 59) u61 61),Z4160⟩,⟨Z922,(R u98 Z1937 98),Z3335,Z922⟩,⟨Z1156,Z2200,Z3719,Z1156⟩⟩,⟨⟨(R u65 Z238 65),Z1400,Z2691,(R (R Z3952 u48 48) u112 112)⟩,⟨Z542,(R u98 Z1739 98),(R u62 Z2977 62),Z542⟩,⟨Z963,(R (R Z2008 u111 111) u119 119),Z3495,Z963⟩,⟨Z1192,Z2253,Z3787,Z1192⟩⟩,⟨⟨Z329,Z1425,(R Z2749 u119 119),Z4045⟩,⟨(R u29 (R u15 Z621 15) 29),(R u34 Z1810 34),Z3117,(R u29 (R u15 Z621 15) 29)⟩,⟨Z1023,Z2076,Z3572,Z1023⟩,⟨Z1226,Z2329,Z3835,Z1226⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2878,(R (R Z4115 u48 48) u112 112)⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R Z1874 u33 33),(R u63 Z3235 63),(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u18 Z1089 18),(R u34 Z2128 34),Z3617,(R u18 Z1089 18)⟩,⟨Z1288,Z2525,Z3877,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1367 u31 31) u59 59),Z2656,Z3916⟩,⟨(R u15 Z518 15),(R (R Z1629 u16 16) u31 31),(R u125 Z2945 125),(R u15 Z518 15)⟩,⟨Z935,(R u98 Z1948 98),Z3385,Z935⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3733,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1406,(R Z2699 u114 114),Z3959⟩,⟨Z554,Z1777,Z2995,Z554⟩,⟨(R Z969 u81 81),Z2021,Z3505,(R Z969 u81 81)⟩,⟨Z1202,Z2265,Z3800,Z1202⟩⟩,⟨⟨Z342,Z1430,Z2757,Z4069⟩,⟨(R u29 (R u15 Z630 15) 29),(R u98 Z1827 98),(R Z3121 u123 123),(R u29 (R u15 Z630 15) 29)⟩,⟨(R u29 Z1038 29),Z2093,Z3578,(R u29 Z1038 29)⟩,⟨Z1234,Z2362,Z3848,Z1234⟩⟩,⟨⟨(R u65 Z440 65),(R u29 Z1501 29),(R Z2884 u55 55),Z4129⟩,⟨(R u80 Z817 80),Z1882,(R u63 (R u62 Z3268 62) 63),(R u80 Z817 80)⟩,⟨(R u82 Z1113 82),(R u98 Z2152 98),Z3632,(R u82 Z1113 82)⟩,⟨(R u18 Z1299 18),Z2594,Z3882,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),Z2624,Z3900⟩,⟨(R u65 Z452 65),(R u62 (R u29 Z1509 29) 62),(R (R Z2907 u119 119) u128 128),(R (R Z4138 u48 48) u112 112)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R Z1903 u97 97),Z3318,(R (R u80 (R Z828 u79 79) 80) u112 112)⟩,⟨Z1130,Z2166,Z3665,Z1130⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1390 u95 95) u123 123),(R Z2673 u50 50),(R (R Z3931 u48 48) u112 112)⟩,⟨Z528,(R u80 Z1649 80),(R u125 Z2957 125),Z528⟩,⟨Z948,(R Z1983 u55 55),Z3463,Z948⟩,⟨Z1184,Z2227,Z3749,Z1184⟩⟩,⟨⟨Z310,Z1413,(R (R Z2722 u55 55) u61 61),Z4032⟩,⟨Z565,Z1791,(R Z3092 u59 59),Z565⟩,⟨(R u82 Z997 82),Z2044,Z3540,(R u82 Z997 82)⟩,⟨Z1214,Z2281,Z3809,Z1214⟩⟩,⟨⟨Z386,Z1441,Z2782,Z4076⟩,⟨Z653,(R u98 Z1839 98),(R (R u125 (R Z3175 u93 93) 125) u126 126),Z653⟩,⟨Z1065,Z2106,Z3593,Z1065⟩,⟨(R u29 Z1248 29),(R u63 Z2399 63),Z3861,(R u29 Z1248 29)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1332 82),(R (R Z2645 u119 119) u123 123),Z3907⟩,⟨Z501,Z1538,Z2920,Z4155⟩,⟨(R u82 Z910 82),(R u34 Z1916 34),Z3327,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),(R Z2195 u59 59),Z3697,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z232 65),Z1395,Z2681,Z3944⟩,⟨Z532,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2969,Z532⟩,⟨Z960,Z1991,Z3488,Z960⟩,⟨Z1189,Z2239,Z3773,Z1189⟩⟩,⟨⟨(R u15 Z318 15),Z1421,(R u125 Z2735 125),Z4040⟩,⟨(R u80 Z598 80),(R Z1796 u97 97),Z3111,(R u80 Z598 80)⟩,⟨(R u82 Z1009 82),(R Z2063 u112 112),Z3553,(R u82 Z1009 82)⟩,⟨Z1218,(R u125 Z2308 125),Z3830,Z1218⟩⟩,⟨⟨(R u80 Z399 80),(R u29 Z1455 29),(R (R Z2805 u114 114) u126 126),Z4109⟩,⟨(R (R u15 Z746 15) u16 16),Z1855,(R u62 (R Z3199 u61 61) 62),(R (R u15 Z746 15) u16 16)⟩,⟨(R u18 Z1077 18),(R Z2116 u97 97),Z3613,(R u18 Z1077 18)⟩,⟨Z1265,Z2499,Z3873,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1363 u31 31) u59 59),Z2653,Z3913⟩,⟨Z512,Z1617,(R (R Z2934 u59 59) u61 61),Z4162⟩,⟨Z924,(R u98 Z1942 98),Z3337,Z924⟩,⟨Z1158,Z2205,Z3721,Z1158⟩⟩,⟨⟨(R u65 Z239 65),Z1401,(R Z2695 u114 114),Z3955⟩,⟨Z546,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u62 Z2978 62),Z546⟩,⟨(R Z964 u81 81),(R (R Z2009 u111 111) u119 119),Z3496,(R Z964 u81 81)⟩,⟨Z1197,Z2257,Z3789,Z1197⟩⟩,⟨⟨Z330,Z1426,Z2753,Z4046⟩,⟨(R u15 Z622 15),(R u34 Z1811 34),(R (R Z3118 u123 123) u128 128),(R u15 Z622 15)⟩,⟨(R u29 Z1025 29),Z2083,Z3574,(R u29 Z1025 29)⟩,⟨Z1227,(R u62 Z2339 62),Z3837,Z1227⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2880 u55 55),Z4122⟩,⟨(R (R u15 Z750 15) u31 31),(R Z1875 u33 33),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R u15 Z750 15) u31 31)⟩,⟨(R u82 Z1103 82),(R u34 Z2134 34),Z3618,(R u82 Z1103 82)⟩,⟨(R u18 Z1290 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3879,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1369,Z2664,Z3923⟩,⟨(R u15 Z519 15),(R (R Z1630 u16 16) u31 31),Z2946,(R u15 Z519 15)⟩,⟨Z936,Z1955,Z3424,Z936⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3735,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z302 15),Z1407,Z2700,Z4017⟩,⟨Z558,Z1778,Z3007,Z558⟩,⟨(R u18 Z971 18),Z2030,Z3521,(R u18 Z971 18)⟩,⟨Z1205,Z2269,Z3801,Z1205⟩⟩,⟨⟨Z345,Z1432,(R u62 Z2762 62),(R (R Z4070 u48 48) u112 112)⟩,⟨(R u29 (R u15 Z632 15) 29),(R u98 Z1828 98),(R (R Z3122 u123 123) u128 128),(R u29 (R u15 Z632 15) 29)⟩,⟨(R u29 Z1043 29),Z2094,Z3579,(R u29 Z1043 29)⟩,⟨Z1235,Z2364,Z3849,Z1235⟩⟩,⟨⟨(R u65 Z443 65),(R u29 Z1502 29),Z2898,Z4131⟩,⟨(R u80 Z820 80),Z1892,(R u63 Z3269 63),(R u80 Z820 80)⟩,⟨(R u82 Z1114 82),(R u98 Z2154 98),Z3635,(R u82 Z1114 82)⟩,⟨(R u18 Z1303 18),(R (R Z2615 u55 55) u59 59),Z3883,(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
